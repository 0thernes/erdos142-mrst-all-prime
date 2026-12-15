# Replication Protocol (Build Standard B43)

## Prerequisites
- `elan` with `leanprover/lean4:v4.35.0` (auto-selected from `lean-toolchain`)
- Python 3.10+ (standard library only)
- Optional for full five-kernel audit: `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`
- Optional for PDF rebuild: `tectonic`

## Exact Commands

```bash
# 1. Build all zero-Mathlib Lean 4 modules and audit axioms
lake build MRST Solution VerifyAxioms
lake env lean VerifyAxioms.lean

# 2. Run independent exact Python oracle (6 checks)
python3 scripts/oracle_verify.py

# 3. Run full five-kernel + tamper + signature-match audit (when checkers are installed)
python3 scripts/verify_six_kernels.py

# 4. Verify SHA-256 checksums
sha256sum -c CHECKSUMS.sha256

# 5. Rebuild AMS-LaTeX manuscript
cd paper && tectonic -X compile main.tex
```
