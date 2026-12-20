#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Independent Exact Python Oracle for Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`).
Verifies:
  1. Binomial-LCM bound `lcm(1, ..., B) >= 2^(B - 1)` for all 1 <= B <= 60.
  2. Exact divisor-obstruction table for all 11 primes 29 <= p < 73 and 6-coprime packing at (29,4),(29,6).
  3. Growth inequalities on 24 <= t <= 199 and 1 <= j <= 199.
  4. Exhaustion at p=5 and explicit feasible witnesses at p=5 and 7.
  5. Exact verification of all three non-class exception witnesses at (5,1), (5,2), and (7,2).
  6. Exact verification of canonical extremal transversal counts `p`, `1+p(p-1)`, `2p+(p-2)p^2` for p=29,31.
"""

import json
import math
import pathlib
from itertools import combinations as comb, combinations_with_replacement as combwr

ROOT = pathlib.Path(__file__).resolve().parent.parent


def is_prime(n):
    if n < 2:
        return False
    return all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def all_p_aps(p, N):
    return [tuple(a + i * d for i in range(p)) for d in range(1, p + 1) for a in range(1, N - (p - 1) * d + 1)]


def is_transversal(p, N, H):
    return all(any(x in H for x in ap) for ap in all_p_aps(p, N))


def has_full_class(p, N, H):
    return any(all(x in H for x in range(1, N + 1) if x % p == u % p) for u in range(1, p + 1))


def canonical_count(p, s):
    """Enumerate all minimum transversals containing a full residue class.

    The rigidity theorem is required for completeness over arbitrary sets.
    Every candidate must also hit each step-p progression (the first s
    columns), with just enough spare sites for one in each missing column.
    Test the resulting sets against the entire incidence matrix.
    """
    from itertools import product
    N = p * (p - 1) + s
    aps = all_p_aps(p, N)
    full = (1 << len(aps)) - 1
    touches = [0] * (N + 1)
    for index, ap in enumerate(aps):
        bit = 1 << index
        for x in ap:
            touches[x] |= bit
    seen = set()
    for u in range(1, p + 1):
        column = range(u, N + 1, p)
        bits = covered = 0
        for x in column:
            covered |= touches[x]
            bits |= 1 << (x - 1)
        choices = [range(v, N + 1, p) for v in range(1, s + 1) if v != u]
        for extra in product(*choices):
            mask = bits
            hits = covered
            for x in extra:
                mask |= 1 << (x - 1)
                hits |= touches[x]
            if hits != full or mask.bit_count() != p - 1 + s or mask in seen:
                raise ValueError(f"Invalid or duplicate candidate {p=} {s=} {u=} {extra=}")
            seen.add(mask)
    return len(seen)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    report = {"pillar": "05_MRST_AllPrime_ZeroMathlib", "checks": []}

    # 1. Binomial-LCM bound for 1 <= B <= 60
    L = 1
    for B in range(1, 61):
        L = math.lcm(L, B)
        assert L >= (1 << (B - 1)), f"Failed at B={B}"
    report["checks"].append({"name": "lcm_ge_pow2_exact_1_to_60", "ok": True})

    # 2. Divisor obstruction table for 29 <= p < 73
    small_p = [p for p in range(29, 73) if is_prime(p)]
    assert small_p == [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
    exceptions = []
    for p in small_p:
        ell = (p - 1) // 3
        for j in range(1, p - ell + 1):
            b0 = ell + j - 1
            e = max(b0, (p + j) // 2 - 1)
            lb0 = math.lcm(*range(1, b0 + 1))
            le = math.lcm(*range(1, e + 1))
            assert lb0 >= j * p * p
            if le < j * j * p ** 3:
                exceptions.append((p, j, e))
    assert exceptions == [(29, 4, 15), (29, 6, 16)]
    cop6 = [5, 7, 8, 9, 11, 13]
    assert all(sum(1 for d in cop6 if x % d == 0) <= 1 for x in range(1, 29))
    assert all(sum(1 for d in cop6 if x % d == 0) <= 2 for x in range(1, 174))
    report["checks"].append({"name": "divisor_obstruction_table_and_coprime6", "ok": True, "exceptions": exceptions})

    # 3. Growth inequalities on finite ranges of t and j
    for t in range(24, 200):
        assert 4 * (3 * t + 3) ** 3 <= (1 << (t - 1))
    for j in range(1, 200):
        assert j * j <= 4 * (1 << (j - 1))
    report["checks"].append({"name": "growth_t24_to_199_j1_to_199", "ok": True})

    # 4. Independent pure hitting-set check for p=5 (N=23, k=6) and witnesses for p=5,7
    w5 = {x for x in range(1, 23) if x % 5 == 0 or x > 20}
    assert len(w5) == 6 and is_transversal(5, 22, w5)
    w7 = {x for x in range(1, 45) if x % 7 == 0 or x > 42}
    assert len(w7) == 8 and is_transversal(7, 44, w7)
    # Brute-force check NO 6-element transversal on [1, 23] using simple block-occupancy enumeration
    aps5_23 = [frozenset(ap) for ap in all_p_aps(5, 23)]
    hits5 = 0
    for x, y in combwr(range(5), 2):
        doms = []
        for k in range(5):
            b = (1 if k < 4 else 0) + (1 if k == x else 0) + (1 if k == y else 0)
            lim = 3 if k == 4 else 5
            doms.append([set(c) for c in comb(range(k * 5 + 1, k * 5 + lim + 1), b)])
        for d0 in doms[0]:
            for d1 in doms[1]:
                s01 = d0 | d1
                if any(ap.issubset(range(1, 11)) and ap.isdisjoint(s01) for ap in aps5_23):
                    continue
                for d2 in doms[2]:
                    s012 = s01 | d2
                    if any(ap.issubset(range(1, 16)) and ap.isdisjoint(s012) for ap in aps5_23):
                        continue
                    for d3 in doms[3]:
                        s0123 = s012 | d3
                        if any(ap.issubset(range(1, 21)) and ap.isdisjoint(s0123) for ap in aps5_23):
                            continue
                        for d4 in doms[4]:
                            full = s0123 | d4
                            if all(not ap.isdisjoint(full) for ap in aps5_23):
                                hits5 += 1
    assert hits5 == 0
    report["checks"].append({"name": "independent_p5_N23_brute_exhaustion_and_p7_witness", "ok": True, "p5_size6_hits": hits5})

    # 5. Non-class exception witnesses at (5,1), (5,2), (7,2)
    ex = [
        (5, 21, {5, 6, 7, 12, 17}, 5),
        (5, 22, {1, 6, 11, 16, 17, 18}, 6),
        (7, 44, {7, 14, 21, 28, 35, 36, 37, 38}, 8),
    ]
    for p, N, S, sz in ex:
        assert len(S) == sz and is_transversal(p, N, S) and not has_full_class(p, N, S)
    report["checks"].append({"name": "nonclass_exception_witnesses_5_1_5_2_7_2", "ok": True})

    # 6. Enumerate actual sets before comparing with the formulas.
    counts = {}
    for p in [29, 31]:
        observed = [canonical_count(p, s) for s in range(3)]
        expected = [p, 1 + p * (p - 1), 2 * p + (p - 2) * p * p]
        if observed != expected:
            raise ValueError(f"Count mismatch at p={p}: {observed} vs {expected}")
        counts[str(p)] = observed
    report["checks"].append({"name": "canonical_transversals", "ok": True, "counts": counts})

    out_dir = ROOT / "audit_artifacts"
    out_dir.mkdir(exist_ok=True)
    out_path = out_dir / "oracle_report.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"ORACLE VERIFICATION PASSED ({len(report['checks'])}/6 checks)! Wrote {out_path}")


if __name__ == "__main__":
    main()
