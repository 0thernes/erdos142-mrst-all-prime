# SPDX-License-Identifier: Apache-2.0
"""Check the seven printed dependency lists and complete theorem headers.

The local header comparison is specific to these files. It does not replace
elaboration by Lean or a comparator run on the two separate environments.
"""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text(encoding="utf8"))
NAMES = CONFIG["theorem_names"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
if len(set(NAMES)) != 7 or len(NAMES) != 7 or set(CONFIG["permitted_axioms"]) != ALLOWED:
    raise ValueError("Unexpected targets or allowed axioms")


def signatures(text):
    # A proof starts at the assignment at end of line, optionally followed
    # by 'by'. The internal let m := p * (p - 1) must stay in the signature.
    result = {}
    for name in NAMES:
        short = name.rsplit(".", 1)[1]
        start = list(re.finditer(r"^theorem " + re.escape(short) + r"\b", text, re.M))
        if len(start) != 1:
            raise ValueError(f"Expected one declaration of {name}")
        tail = text[start[0].start():]
        end = re.search(r"[ \t]+:=(?:[ \t]+by)?[ \t]*$", tail, re.M)
        if not end or "\ntheorem " in tail[:end.start()]:
            raise ValueError(f"Incomplete declaration of {name}")
        result[name] = tail[:end.start()]
    return result


def check_signatures(challenge, solution):
    lhs, rhs = signatures(challenge), signatures(solution)
    for name in NAMES:
        if lhs[name] != rhs[name]:
            raise ValueError(f"Header mismatch for {name}")


def check_reports(text):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    if [key for key, _ in reports] != NAMES:
        raise ValueError("Missing, duplicate, unexpected or reordered axiom reports")
    for key, raw in reports:
        if not {a.strip() for a in raw.split(",")} <= ALLOWED:
            raise ValueError(f"Unapproved dependency for {key}")
    if "sorryAx" in text or "does not depend on any axioms" in text:
        raise ValueError("Unexpected dependency or extra report")


def expect_failure(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("Negative control passed unexpectedly")


def main():
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf8")
    solution = (ROOT / "Solution.lean").read_text(encoding="utf8")
    archived = (ROOT / "audit_artifacts/verify_axioms_output.txt").read_text(encoding="utf8")
    check_signatures(challenge, solution)
    check_reports(archived)
    if len(sys.argv) > 2:
        raise SystemExit("Usage: check_targets.py [fresh-axioms.txt]")
    if len(sys.argv) == 2:
        live = Path(sys.argv[1]).read_text(encoding="utf-8-sig")
        check_reports(live)
        if live.split() != archived.split():
            raise ValueError("Fresh dependencies differ from the published report")
    after_let = solution.index("let m :=", solution.index("theorem mrst_conjecture_4_2_all_prime_ge_29"))
    mutated = solution[:after_let] + solution[after_let:].replace("(m + 3)", "(m + 4)", 1)
    expect_failure(check_signatures, challenge, mutated)
    expect_failure(check_reports, archived.replace("propext", "newAxiom", 1))
    expect_failure(check_reports, archived.split("\n", 1)[1])
    expect_failure(check_reports, archived + "\n" + archived)
    source = "fresh and archived" if len(sys.argv) == 2 else "archived only"
    print(f"PASS. Seven theorem headers, seven dependency lists ({source}), four negative controls.")


if __name__ == "__main__":
    main()
