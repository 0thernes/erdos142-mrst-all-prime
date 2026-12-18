#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the finite MRST block trees with integer arithmetic (Python 3.10+).

Sites are zero-based internally. A counterexample must hit every p-AP and
omit at least one site of each residue class. Each requirement gets one bit.
The audit table records tree sizes, never assumptions used to prune a tree.
"""

import json
from functools import cache, reduce
from itertools import combinations
from math import lcm
from operator import or_
from pathlib import Path


def progressions(p, n):
    for d in range(1, (n - 1) // (p - 1) + 1):
        for a in range(n - (p - 1) * d):
            yield range(a, a + p * d, d)


def can_cover(d, bounds, loads):
    """Can the steps 1..d divide distances strictly below the given bounds?"""
    while d and any(v % d == 0 for v in loads):
        d -= 1
    if not d:
        return True
    for i, bound in enumerate(bounds):
        v = lcm(loads[i], d)
        if v < bound and can_cover(d - 1, bounds, loads[:i] + (v,) + loads[i + 1:]):
            return True
    return False


def forces_class(p, blocks, extra, start, stop):
    """Test every possible first missing block k on either side of a constant run."""
    for k in range(blocks):
        if start <= k < stop:
            continue
        # In a full missing block there is one ordinary hit. The tail has none.
        # In each intervening block the ordinary hit is already on the class.
        bounds = [p] if k < p - 1 else []
        for b in extra:
            if min(start, k) <= b <= max(stop - 1, k):
                bounds.append((abs(k - b) + 1) * p)
        steps = max(stop - 1 - k, k - start)
        if can_cover(steps, bounds, (1,) * len(bounds)):
            return False
    return True


def parts(p, tail, extra):
    """Partition into singleton runs, surplus blocks and the entire tail."""
    start = 0
    for b in sorted({*extra, p - 1}):
        if start < b:
            yield start, b, 1
        if b < p - 1 or tail:
            yield b, b + 1, int(b < p - 1) + extra.count(b)
        start = b + 1


def refute(domains, required):
    """Count visited nodes, failing on any complete counterexample."""
    later = 0
    levels = []
    for masks, accepting, allowed in reversed(domains):
        levels.append((masks, accepting, allowed, later))
        later |= reduce(or_, masks, 0)

    def visit(depth, todo):
        if not depth:
            raise ValueError("found a transversal with no complete residue class")
        masks, accepting, choices, future = levels[depth - 1]
        mandatory = todo & ~future
        nodes = 1
        while choices:
            i = choices.bit_length() - 1
            missed = mandatory & ~masks[i]
            if missed:
                # This requirement can only be met here. Discard all options
                # missing it, including i, in a single intersection.
                choices &= accepting(missed.bit_length() - 1)
            else:
                choices ^= 1 << i
                nodes += visit(depth - 1, todo & ~masks[i])
        return nodes

    return visit(len(levels), required)


def rigidity(p, tail):
    n = p * (p - 1) + tail
    blocks = p - 1 + int(tail > 0)
    edges = list(progressions(p, n))
    hit = [0] * n
    for j, edge in enumerate(edges):
        for site in edge:
            hit[site] |= 1 << j
    required = (1 << (len(edges) + p)) - 1

    @cache
    def runs(length):
        # Translation lets every run start at block zero. Check an AP exactly
        # when its last site enters the interval, without assuming rigidity.
        if not length:
            return [()]
        last = range((length - 1) * p, length * p)
        new = sum(1 << j for j, edge in enumerate(edges) if edge[-1] in last)
        words = []
        for word in runs(length - 1):
            missing = new
            for site in word:
                missing &= ~hit[site]
            words.extend(word + (x,) for x in last if not (missing & ~hit[x]))
        return words

    @cache
    def domain(start, stop, count):
        sites = range(start * p, min(stop * p, n))
        if count == 1 and stop < p:
            options = (tuple(start * p + x for x in w) for w in runs(stop - start))
        else:
            options = combinations(sites, count)
        masks = []
        constant = 0
        for i, option in enumerate(options):
            if option and all(x % p == option[0] % p for x in option):
                constant |= 1 << i
            mask = 0
            for x in sites:
                if x in option:
                    mask |= hit[x]
                else:
                    mask |= 1 << (len(edges) + x % p)
            masks.append(mask)

        @cache
        def accepting(bit):
            return sum(1 << i for i, mask in enumerate(masks) if mask & (1 << bit))

        return masks, accepting, constant

    def tree(extra):
        remaining = list(parts(p, tail, extra))
        run = max((t for t in remaining if t[2] == 1 and t[1] < p),
                  key=lambda t: t[1] - t[0])
        lo, hi, _ = run
        cut = forces_class(p, blocks, extra, lo, hi)
        # Grow a contiguous interval from the longest run, so newly internal
        # progressions become mandatory as early as possible.
        ordered = []
        part = run
        while True:
            remaining.remove(part)
            masks, accepting, constant = domain(*part)
            allowed = (1 << len(masks)) - 1
            if part == run and cut:
                allowed &= ~constant
                if not allowed:
                    return 0
            ordered.append((masks, accepting, allowed))
            if not remaining:
                break
            lo, hi = min(lo, part[0]), max(hi, part[1])
            neighbours = (t for t in remaining if t[0] == hi or t[1] == lo)
            part = min(neighbours, key=lambda t: len(domain(*t)[0]))
        return refute(ordered, required)

    return [[tree((x, y)) for y in range(x, blocks)] for x in range(blocks)]


def check_witness(p, n, sites, *, off_class=False):
    chosen = {x - 1 for x in sites}
    if len(chosen) != p + 1 or not chosen.issubset(range(n)):
        raise ValueError(f"invalid witness size or site at {p}")
    if any(chosen.isdisjoint(e) for e in progressions(p, n)):
        raise ValueError(f"unhit progression at {p}")
    if off_class and any(chosen.issuperset(range(r, n, p)) for r in range(p)):
        raise ValueError("expected an off-class witness")


def main():
    exception = [10, 15, 26, 37, 44, 48, 59, 67, 70, 81, 92, 103]
    check_witness(11, 111, exception, off_class=True)
    results = {}
    for p, tail in [(11, 2), (13, 0), (17, 0), (19, 0), (23, 0)]:
        m = p * (p - 1)
        lower = list(range(p, m + 1, p)) + [m + 1, m + 2]
        check_witness(p, m + 2, lower)
        rows = rigidity(p, tail)
        results[str(p)] = dict(tail=tail, lower=lower, nodes=rows)
        print(f"p={p}  profiles={sum(map(len, rows))}  nodes={sum(map(sum, rows))}  w={m + 3}")

    path = Path(__file__).resolve().parents[1] / "audit_artifacts/intermediate_primes.json"
    # Compare serializations so that a boolean cannot impersonate a node count.
    recorded = json.loads(path.read_text(encoding="utf-8"))
    if json.dumps(results, sort_keys=True) != json.dumps(recorded, sort_keys=True):
        raise ValueError(f"block tree counts or witnesses differ from {path.name}")


if __name__ == "__main__":
    main()
