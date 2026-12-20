# Independent Replication Guide

## Prerequisites
- Python 3.9+ (standard library only for `verify.py` and `verify_independent.py`)
- Lean 4.35.0 via `elan` (zero Mathlib download required; builds in ~25 seconds)
- Optional: Tectonic (`tectonic -X compile paper/main.tex`) to recompile the 10-page PDF

## Step-by-Step Verification

```bash
# 1. Verify SHA-256 integrity of all primary files
sha256sum -c CHECKSUMS.sha256

# 2. Run primary & blind independent exact-rational Python verifiers + 12 negative controls
python3 verify.py --controls
python3 verify_independent.py --controls

# 3. Build standalone Lean 4.35.0 formalization & run strict axiom audit
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 4. Run six-kernel multi-kernel audit + live sorry tamper test (if export checkers installed)
python3 run_multi_kernel_audit.py
```

## Verify the tracked tree

Use a clean Linux checkout of the revision you intend to test. Run these commands from the repository root before rebuilding any artifacts.

```bash
set -euo pipefail
git ls-files -z -- ':!MANIFEST.sha256' | LC_ALL=C sort -z | xargs -0 -r sha256sum -- | diff -u MANIFEST.sha256 -
```

The comparison includes every tracked file except `MANIFEST.sha256` itself. A missing, duplicate, extra or altered entry changes the output. An empty diff and exit code zero mean that the contents agree. Verify the commit independently to establish provenance. The original `CHECKSUMS.sha256` and the narrower [proof inventory](SOURCE_INTEGRITY.md) remain intact. The new comparison also covers the workflow, documentation and both lists.

## Check the released study and the current verification files

The research release is [v1.0.2](https://github.com/0thernes/erdos-142-beal-order3-jet-windows/releases/tag/v1.0.2) at [`9da0e5062b89`](https://github.com/0thernes/erdos-142-beal-order3-jet-windows/tree/9da0e5062b89d5c33b458b3ad73bc5e037799666).
The checks below were added after that tag. Run them at the repository revision under review, in a clean LF checkout with Python 3.12 and the Lean version selected by `lean/lean-toolchain`. The Lake package uses its own internal version. Record the Git revision with any replay.

```sh
git rev-parse HEAD
work=$(mktemp -d)
git ls-files -z > "$work/paths"
python3 -B scripts/check_evidence.py --tracked "$work/paths"
(
  cd lean &&
  lake build &&
  lake env lean -DwarningAsError=true VerifyAxioms.lean > "$work/axioms"
) &&
python3 -B scripts/check_evidence.py --tracked "$work/paths" --axioms "$work/axioms"
```

The [release checksums](CHECKSUMS.sha256) retain their original scope. The [source inventory](SOURCE_INTEGRITY.md) covers the Lean and paper files. The [complete inventory](MANIFEST.sha256) also binds the workflow, witness, citation and verification scripts.

The first check compares the file list with Git and verifies SHA-256 digests of the checkout, excluding the checksum list itself. In a source archive, omit `--tracked` to verify only the listed files. The second check also requires all 33 distinct named Lean reports, in source order. It permits only `propext`, `Classical.choice` and `Quot.sound` and compares each dependency list to the saved output. Changes in dependencies require review, including changes that remove an axiom. A dependency report alone cannot establish that a formal statement captures its intended mathematical claim.

### Vandermonde count

For each certified triple $(p,k,r)$, the generator selects $r=D+1$ rows or columns from $k$ evaluation points. This gives $\binom{k}{r}$ maximal minors and $2^k$ subsets for the cut calculation.

| $k$ | Values of $r$ | Minors | Cuts |
|---|---|---:|---:|
| 5 | 2, 3 | 20 | 64 |
| 6 | 2, 3, 4 | 50 | 192 |
| 7 | 3, 4 | 70 | 256 |
| 8 | 3, 5 | 112 | 512 |
| **Total** | **9 regimes** | **252** | **1,024** |

The script compares the witness triples to the list in `concrete_vandermonde_mds_minors_certified` and calculates both totals. The determinant evaluation is a separate test in `verify_independent.py`. The Lean proof verifies nonzero Vandermonde products on the selected masks. The finite count alone makes no claim about further regimes.
