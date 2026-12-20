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
