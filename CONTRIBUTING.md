# Contributing

Contributions that strengthen proof modularity, eliminate external trust assumptions, add independent kernel or oracle checks, or catch statement-fidelity issues are welcome.

## Standards (Build Standard v1.2.0 & Playbook v1.3)

- Zero `sorry`, `admit`, `native_decide`, `bv_decide`, `unsafe`, `partial`, or custom `axiom` declarations in proof modules.
- Every headline theorem in `Solution.lean` must match `Challenge.lean` byte-for-byte in signature and depend strictly on axioms within `[propext, Classical.choice, Quot.sound]`.
- Keep changes reproducible from a clean clone using pinned `lean-toolchain` (`leanprover/lean4:v4.35.0`) and `lakefile.toml` with zero Mathlib dependencies.
- All contributions are licensed under Apache-2.0 (`LICENSE`).
