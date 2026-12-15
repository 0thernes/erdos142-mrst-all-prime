# Agent Instructions (`erdos142-mrst-all-prime`)

Canonical instructions for AI coding agents working in this repository (Build Standard v1.2.0):

- **Toolchain:** Zero-Mathlib Lean `4.35.0` (`lean-toolchain`). Never add Mathlib dependencies.
- **Verification commands:** `lake build MRST Solution VerifyAxioms`, `lake env lean VerifyAxioms.lean`, `python3 scripts/oracle_verify.py`, `python3 scripts/verify_six_kernels.py`.
- **Hard rules:** Zero `sorry`, `admit`, `native_decide`, `bv_decide`, `unsafe`, `partial`, or custom axioms. Keep `Challenge.lean` zero-import and byte-exact in signature with `Solution.lean`. Never claim `p in {11, 13, 17, 19, 23}` are Lean-kernel proved unless verified inside Lean. Never fabricate DOIs, SWHIDs, or peer review.
- **Git hygiene:** Single `Apache-2.0` `LICENSE`; no git hooks, no branch protection, no commit signing, no Copilot files.
