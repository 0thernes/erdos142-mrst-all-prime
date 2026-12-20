#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Replay the Lean build and optional checkers available on the host."""
from check_targets import check_reports, check_signatures
import shutil

import json
import os
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
def tool(name):
    path = shutil.which(name)
    if path is None:
        home = pathlib.Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
        path = shutil.which(name, path=str(home / "bin"))
    if path is None:
        print(f"SKIPPED unavailable tool {name}")
    return path


ENV = os.environ.copy()
ENV["LEAN_PATH"] = str(ROOT / ".lake" / "build" / "lib" / "lean")
if not __debug__:
    raise SystemExit("Enable Python assertions")
RESULTS = []
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run_step(name, cmd, cwd=ROOT, timeout=600, env=ENV, stdout_file=None):
    t0 = time.time()
    print(f"\n=== [{name}] ===")
    print("CMD:", " ".join(str(c) for c in cmd))
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        stderr_txt = proc.stderr.decode("utf-8", errors="replace")
        stdout_txt = f"<written to {stdout_file} ({os.path.getsize(stdout_file)} bytes)>"
    else:
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
        stdout_txt = proc.stdout.decode("utf-8", errors="replace")
        stderr_txt = proc.stderr.decode("utf-8", errors="replace")
    dt = time.time() - t0
    ok = (proc.returncode == 0)
    print(f"EXIT={proc.returncode} ({dt:.2f}s)")
    if stdout_txt.strip():
        print(stdout_txt[:2500])
    if stderr_txt.strip():
        print("STDERR:", stderr_txt[:2000])
    RESULTS.append({"name": name, "ok": ok, "rc": proc.returncode, "seconds": round(dt, 2)})
    return ok, stdout_txt, stderr_txt


def main():
    export_dir = ROOT / ".lake" / "audit"
    export_dir.mkdir(parents=True, exist_ok=True)

    ok, _, _ = run_step("1. Primary Lean 4.35.0 kernel (lake build)",
                        [tool("lake"), "build", "MRST", "Solution", "VerifyAxioms"])
    assert ok, "Primary lake build failed"

    ok, ax_out, _ = run_step("1b. Verbatim #print axioms audit (lean VerifyAxioms.lean)",
                             [tool("lean"), str(ROOT / "VerifyAxioms.lean")])
    assert ok, "VerifyAxioms.lean failed"
    (export_dir / "verify_axioms_output.txt").write_text(ax_out, encoding="utf-8")
    check_reports(ax_out)
    ax_ok = True
    RESULTS.append({"name": "Axiom Policy Audit (<= [propext, Classical.choice, Quot.sound])",
                    "ok": ax_ok, "rc": 0 if ax_ok else 1, "seconds": 0.0})

    banned = ["sorry", "admit", "native_decide", "bv_decide", "unsafe", "partial"]
    proof_files = sorted(ROOT.glob("MRST/*.lean")) + [ROOT / "MRST.lean", ROOT / "Solution.lean"]
    hygiene_ok = True
    for pf in proof_files:
        txt = pf.read_text(encoding="utf-8")
        lines = []
        in_block = False
        for line in txt.splitlines():
            s = line
            if "/-" in s:
                in_block = True
            if not in_block:
                s = s.split("--", 1)[0]
                lines.append(s)
            if "-/" in line:
                in_block = False
        code = "\n".join(lines)
        for tok in banned:
            if re.search(rf"\b{tok}\b", code):
                print(f"HYGIENE VIOLATION: {tok!r} in {pf}")
                hygiene_ok = False
        for line in lines:
            if line.lstrip().startswith("axiom "):
                print(f"HYGIENE VIOLATION: custom axiom in {pf}: {line}")
                hygiene_ok = False
    print(f"\n=== [Static Hygiene Scan ({len(proof_files)} proof files)] === PASS={hygiene_ok}")
    RESULTS.append({"name": "Static Hygiene Scan", "ok": hygiene_ok, "rc": 0 if hygiene_ok else 1, "seconds": 0.0})
    assert hygiene_ok

    if tool("leanchecker"):
        ok, _, _ = run_step("2. leanchecker --fresh Solution",
                            [tool("leanchecker"), "--fresh", "Solution"], timeout=600)
        assert ok

    if tool("leanchecker-paranoid"):
        ok, _, _ = run_step("3. leanchecker-paranoid --fresh Solution",
                            [tool("leanchecker-paranoid"), "--fresh", "Solution"], timeout=600)
        assert ok

    if tool("lean4lean"):
        ok, _, err = run_step("4. lean4lean --fresh Solution",
                              [tool("lean4lean"), "--fresh", "Solution"], timeout=300)
        if not ok and "incompatible header" not in err:
            assert ok, "lean4lean failed with unexpected error"

    export_path = export_dir / "Solution.export"
    if tool("leanexport"):
        ok, _, _ = run_step("5a. leanexport Solution",
                            [tool("leanexport"), "Solution"],
                            stdout_file=export_path, timeout=600)
        assert ok

        if tool("con-leche"):
            ok, _, _ = run_step("5b. con-leche --verified Solution.export",
                                [tool("con-leche"), "--verified", str(export_path)],
                                timeout=600)
            assert ok

        if tool("con-ron"):
            ok, _, _ = run_step("6. con-ron --verified Solution.export",
                                [tool("con-ron"), "--verified", str(export_path)],
                                timeout=600)
            assert ok

        if tool("nanoda_bin"):
            cfg_path = export_dir / "nanoda_config.json"
            cfg = {
                "export_file_path": str(export_path),
                "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": False,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }
            cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
            ok, _, _ = run_step("7. nanoda_bin Solution.export",
                                [tool("nanoda_bin"), str(cfg_path)],
                                timeout=900)
            assert ok

    ch_txt = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    sol_txt = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    check_signatures(ch_txt, sol_txt)
    RESULTS.append({"name": "Challenge/Solution header comparison", "ok": True, "rc": 0, "seconds": 0.0})

    with tempfile.TemporaryDirectory() as td:
        test = pathlib.Path(td) / "Count.lean"
        for count in (6, 7):
            test.write_text(
                "import Solution\nopen MRST\n"
                f"example : countIcc 22 except5_2 = {count} := by decide\n",
                encoding="utf-8",
            )
            proc = subprocess.run([tool("lean"), str(test)], cwd=ROOT, env=ENV,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
            if count == 6 and proc.returncode:
                raise RuntimeError(proc.stdout.decode("utf-8", "replace"))
            if count == 7 and (proc.returncode != 1 or b"is false" not in proc.stdout):
                raise RuntimeError("Expected a false equality, got " + proc.stdout.decode("utf-8", "replace"))
        RESULTS.append({"name": "Witness count accepted at 6 and rejected at 7", "ok": True, "rc": 0, "seconds": 0.0})

    report_path = export_dir / "six_kernel_report.json"
    report_path.write_text(json.dumps(RESULTS, indent=2), encoding="utf-8")
    print("\n" + "=" * 60)
    print("Recorded execution results, including incompatible checks")
    for r in RESULTS:
        print(f"  [{'PASS' if r['ok'] else 'FAIL'}] {r['name']} ({r['seconds']}s)")


if __name__ == "__main__":
    main()
