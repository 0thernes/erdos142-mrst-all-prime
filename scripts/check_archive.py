"""Check citation fields and tracked Git bytes with Python 3.11+."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "CHECKSUMS.sha256"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data, cwd=ROOT)


def inventory():
    # Hash the index blobs to avoid changing evidence with Windows line endings.
    # Check the working tree separately so unstaged edits cannot use a clean index.
    git("diff", "--quiet", "--")
    entries = {}
    for row in git("ls-files", "--stage", "-z").rstrip(b"\0").split(b"\0"):
        meta, raw = row.split(b"\t", 1)
        mode, oid, stage = meta.split()
        check(mode in (b"100644", b"100755") and stage == b"0", "Unexpected Git entry")
        name = raw.decode("utf-8")
        check(name not in entries and "\n" not in name, "Invalid Git path")
        entries[name] = oid
    check(MANIFEST in entries, "Untracked checksum file")
    del entries[MANIFEST]
    blobs = git("cat-file", "--batch", data=b"".join(oid + b"\n" for oid in entries.values()))
    offset = 0
    result = {}
    for name, oid in entries.items():
        stop = blobs.index(b"\n", offset)
        actual, kind, length = blobs[offset:stop].split()
        check(actual == oid and kind == b"blob", "Unexpected Git object")
        start = stop + 1
        offset = start + int(length) + 1
        check(blobs[offset-1:offset] == b"\n", "Truncated blob")
        result[name] = hashlib.sha256(blobs[start:offset-1]).hexdigest()
    check(offset == len(blobs), "Extra Git output")
    return result


def manifest(text, expected):
    seen = {}
    for row in text.splitlines():
        m = re.fullmatch(r"([a-f0-9]{64})  (.+)", row)
        check(m and m[2] not in seen, f"Duplicate or malformed entry {row!r}")
        seen[m[2]] = m[1]
    check(seen.keys() == expected.keys(), f"Path drift {seen.keys() ^ expected.keys()}")
    check(seen == expected, [p for p, h in expected.items() if seen[p] != h])


def field(name):
    values = re.findall("^" + re.escape(name) + r': "([^"\n]+)"\s*$', read("CITATION.cff"), re.M)
    check(len(values) == 1, f"Expected a unique quoted {name}")
    return values[0]


def release():
    zen = json.loads(read(".zenodo.json"))
    version = field("version")
    check(re.fullmatch(r"\d+\.\d+\.\d+", version) and zen["version"] == version, "Version drift")
    if (ROOT / "VERSION").is_file():
        check(read("VERSION").strip().removeprefix("v") == version, "VERSION drift")
    if (ROOT / "lakefile.toml").is_file():
        check(tomllib.loads(read("lakefile.toml"))["version"] == version, "Lake version drift")
    if "publication_date" in zen:
        check(field("date-released") == zen["publication_date"], "Issue date drift")
    check(len(zen["creators"]) == 1, "Review changed author list")
    orcid = "https://orcid.org/" + zen["creators"][0]["orcid"]
    check(read("CITATION.cff").count(orcid) == 1, "ORCID mismatch")
    for ref in zen.get("related_identifiers", []):
        url = ref["identifier"]
        if "/releases/tag/" in url:
            check(url == field("repository-code").rstrip("/") + "/releases/tag/v" + version,
                  "Unexpected release URL")
    return version


def controls():
    sample = {"test": "1" * 64}
    line = sample["test"] + "  test\n"
    manifest(line, sample)
    for wrong in ("", line * 2, line.replace("test", "other"), line.replace("1", "2")):
        try:
            manifest(wrong, sample)
        except ValueError:
            continue
        raise RuntimeError("Invalid checksum list accepted")


if __name__ == "__main__":
    controls()
    version = release()
    expected = inventory()
    manifest(read(MANIFEST), expected)
    print(f"Release {version}, {len(expected)} tracked Git file digests, four negative controls.")
