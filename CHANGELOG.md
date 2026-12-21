# Changelog

## Unreleased metadata correction

The [v1.1.0 source](https://github.com/0thernes/erdos142-mrst-all-prime/tree/f496076d198637ec41c3f5f8b48aeb3c065f3357) retained a 1.0.0 Zenodo template. The working template now uses the version and issue date in the citation. The five intermediate primes use separate SAT evidence. The earlier kernel count combined related execution modes. `formalization.yaml`, `llms.txt` and `repo.yaml` now record those in-repository SAT checks, keep the five cases outside the Lean kernel, and state that Erdős #142 remains open. This change leaves previous deposits, tags, manuscripts and Lean sources intact. When citing the corrections on main include the Git commit.

After a clean checkout, run the following with Python 3.11 or later. The checker validates the release fields, the complete tracked inventory, and the Git blob digests. It rejects missing, duplicate and altered entries. See the [Zenodo documentation](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/) for the template's precedence over CITATION.cff.

~~~sh
python3 -B -O scripts/check_archive.py
~~~

## [1.1.0] - 2026-12-20

- Add direct SAT evidence and endpoint witnesses for five intermediate primes, separate from the proof targets.
- Check complete theorem headers and all seven dependency reports. Add four negative controls. Replace machine-specific paths in the optional replay.
- Enumerate the canonical transversals for 29 and 31 in the Python oracle.
- Correct the paper and claims ledger on checker independence, the statement placeholders and the scope of verification. The seven Lean targets are unchanged.

## Earlier point releases

[1.0.2](https://github.com/0thernes/erdos142-mrst-all-prime/releases/tag/v1.0.2) · [1.0.1](https://github.com/0thernes/erdos142-mrst-all-prime/releases/tag/v1.0.1)

## [1.0.0] - 2026-12-15

- Initial release of the end-to-end, zero-Mathlib Lean 4.35.0 proof of MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`), complete residue-class rigidity (Theorem 2.1), and exact extremal transversal counts (`p`, `1 + p(p-1)`, `2p + (p-2)p^2`) for ALL primes `p >= 29`.
- Added pure-kernel `BlockCert` decision-tree refutations for `p = 5` (854 DFS nodes) and `p = 7` (4,906 DFS nodes) plus explicit non-class witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)`.
- Verified all 7 Palomar targets across six recorded execution modes (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) and a 6-check exact Python oracle.
- Published 5-page AMS-LaTeX preprint (`paper/main.pdf`) and arXiv bundle (`paper/arxiv_submission.tar.gz`).
