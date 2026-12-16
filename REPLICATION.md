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
