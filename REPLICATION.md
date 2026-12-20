# Reproducing release 1.1.0

Use a clean LF checkout, Python 3.10+ with assertions enabled, Git and elan. The file lean-toolchain selects Lean 4.35.0. No Mathlib checkout is required.

~~~sh
sha256sum -c CHECKSUMS.sha256
python3 scripts/check_targets.py
lake build MRST Solution VerifyAxioms
lake env lean VerifyAxioms.lean > fresh.txt
python3 scripts/check_targets.py fresh.txt
python3 scripts/oracle_verify.py
git diff --exit-code -- audit_artifacts/oracle_report.json
~~~

The first header check reads the archived axiom output. The second also compares a fresh report for all seven targets. Four negative controls test a change after a local let binding, an unexpected axiom, a missing report and a duplicate report. Header comparisons are textual. The separate Lean build checks the proofs. SWHIDS.txt lists intrinsic content identifiers without asserting archival ingestion.

The Python oracle checks a finite LCM range, divisor obstructions, two growth inequalities, an exhaustive check at 5 and feasible witnesses at 5 and 7, three non-class exceptions, and explicit enumeration of canonical transversals for 29 and 31. The last counts require the Lean rigidity statement to cover arbitrary transversals.

## Additional SAT checks

~~~sh
python3 -m pip install python-sat==1.9.dev25
python3 scripts/check_intermediate_sat.py
~~~

Expect five matches against the [saved records](audit_artifacts/intermediate_sat.json), each UNSAT on the full interval and SAT below threshold. [Encoding and limitations](LIMITATIONS.md). The pinned PySAT version controls clause generation.

## Optional checks

Run `python3 scripts/verify_six_kernels.py` with elan and any compatible external tools on PATH. It runs the available checks and writes under .lake/audit. A missing optional tool supplies no evidence. The archived 2026 run used leanchecker, leanchecker-paranoid, leanexport, con-leche, con-ron and nanoda_bin. The earlier lean4lean attempt was incompatible. The repository supplies no third-party binaries. See [the recorded results](audit_artifacts/six_kernel_report.json).

Run `cd paper` followed by `tectonic main.tex` to rebuild the manuscript. This may change PDF bytes. Compare the theorem statements and bibliography, then use an unmodified checkout for the distribution hash test.
