# Mixed van der Waerden thresholds for all primes $p \ge 5$

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes/erdos142-mrst-all-prime](https://github.com/0thernes/erdos142-mrst-all-prime)
- **Version:** `v2.0.0` (2026-12-22) · **Status:** *Not peer reviewed* · **License:** **Apache-2.0** (`LICENSE`)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proofs](Solution.lean) · [Replication](REPLICATION.md) · [Claims](CLAIMS.md) · [Limits](LIMITATIONS.md)

## What is proved in `v2.0.0`?

Write $m = p(p-1)$. In a valid two-coloring of $[1, N]$, Red avoids a nonconstant $p$-term arithmetic progression and Blue has size at most $p + 1$. For **every prime $p \ge 5$**, the exact threshold is $w_2(p;\,p+2) = p(p-1) + 3$, with $\tau_p(m+s) = p - 1 + s$ ($0 \le s \le 3$) and $r_p(m+2) = r_p(m+3) = (p-1)^2$. This is [Maran, Reddy, Sharma and Tripathi, Conjecture 4.2](https://doi.org/10.1216/RMJ-2018-48-3-885).

In **`v2.0.0`**, **ALL primes $p \ge 5$ are proved end-to-end inside the pure zero-Mathlib Lean 4.36.0 kernel** — with zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero SAT/DRAT/LRAT dependencies, and axioms strictly within `[propext, Classical.choice, Quot.sound]`:

| Prime domain | Pure-kernel Lean 4.36.0 proof architecture in `v2.0.0` |
|---|---|
| **$p \in \{5, 7\}$** | Pure-kernel `BlockCert` decision-tree refutations (`SmallPrimesCert5`, `SmallPrimesCert7`, 854 & 4,906 DFS nodes) + non-class exceptions at `(5,1)`, `(5,2)`, `(7,2)`. |
| **$p \in \{11, 13\}$** | Pure-kernel `WordTrie` + stride-384 packed big-Nat `fastReject` (`decide +kernel`, zero `native_decide`) across 2 shards (`Cert11`, 66 patterns) and 4 shards (`Cert13`, 91 patterns). |
| **$p \in \{17, 19\}$** | **Algebraic pruning** (`no_transversal_ge9_run_17_19` in `MainTheorem.lean`) eliminates all singleton runs of length $L \ge 9$ (92/153 patterns of $p = 17$, 145/190 patterns of $p = 19$); remaining 61 ($p = 17$) and 45 ($p = 19$) patterns closed via 12+12 pure-kernel `WordTrie` shards (`Cert17`, `Cert19`, `decide +kernel`, zero `native_decide`). |
| **All primes $p \ge 23$** | **100% algebraic proof** (zero search tree, zero SAT): `RunRigidity.lean` (`singleton_run_constant_ge_17`), `DivisorObstruction.lean` (`divisor_obstruction_ge_23`), and `MainTheorem.lean` (`complete_residue_class_all_prime_ge_23`, `mrst_conjecture_4_2_all_prime_ge_23`). |
| **Master theorem ($\forall p \ge 5$)** | `MRST.Palomar.mrst_conjecture_4_2_all_primes` in `Solution.lean` unifies every prime $p \ge 5$ with zero gaps. |

Independent CaDiCaL SAT scripts (`scripts/check_intermediate_sat.py`) and the Python oracle (`scripts/oracle_verify.py`) remain in the repository strictly as external cross-checks. **Honest scope boundary:** These finite-length threshold results leave the fixed-length asymptotic problem [Erdős #142](https://www.erdosproblems.com/142) open.

## Selected Palomar Targets (`comparator.json`, 9 declarations)

All nine theorem proofs in `Solution.lean` compile with zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, and axioms strictly `<= [propext, Classical.choice, Quot.sound]`, matching the isolated zero-import statement file `Challenge.lean` byte-for-byte in signature:

1. `MRST.Palomar.lcm_ge_pow2` — Elementary binomial-LCM lower bound `2^(B - 1) <= M` (`[propext, Quot.sound]`).
2. `MRST.Palomar.divisor_obstruction` — All-prime divisor obstruction (Lemma 4.2) for all primes `p >= 29`.
3. `MRST.Palomar.complete_residue_class_all_prime_ge_29` — Complete residue-class rigidity for all primes `p >= 29`, `0 <= s <= 3`.
4. `MRST.Palomar.mrst_conjecture_4_2_all_prime_ge_29` — MRST Conjecture 4.2 for all primes `p >= 29`.
5. `MRST.Palomar.mrst_exact_extremal_counts_ge_29` — Exact duplicate-free minimum transversal enumeration (`p`, `1 + p(p - 1)`, `2p + (p - 2)p^2`) for all primes `p >= 29`.
6. `MRST.Palomar.mrst_small_primes_5_and_7_exact` — Pure-kernel `BlockCert` refutations `w_2(5; 7) = 23` and `w_2(7; 9) = 45`.
7. `MRST.Palomar.mrst_small_prime_nonclass_exceptions` — Explicit non-class minimal transversal witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)` (`[propext, Quot.sound]`).
8. **`MRST.Palomar.complete_residue_class_all_prime_ge_23`** *(new in v2.0.0)* — Purely algebraic complete residue-class rigidity for all primes `p >= 23` (closing `p = 23` without search or SAT).
9. **`MRST.Palomar.mrst_conjecture_4_2_all_primes`** *(new in v2.0.0)* — **Complete all-prime MRST Conjecture 4.2 for EVERY prime `p >= 5`** (`w_2(p; p+2) = p(p-1) + 3`, `tau_p(m+s) = p - 1 + s` for `0 <= s <= 3`, `r_p(m+2) = r_p(m+3) = (p-1)^2`, zero gaps, pure kernel).

## Reproduce the results

~~~sh
python3 scripts/check_targets.py
lake build MRST Solution VerifyAxioms
lake env lean VerifyAxioms.lean > fresh.txt
python3 scripts/check_targets.py fresh.txt
lake env leanchecker --fresh Solution
python3 scripts/oracle_verify.py
python3 -B -O scripts/check_archive.py
sha256sum --strict -c CHECKSUMS.sha256
~~~

See [Actions](https://github.com/0thernes/erdos142-mrst-all-prime/actions) for live CI status and [REPLICATION.md](REPLICATION.md) for detailed checks and failure modes.
