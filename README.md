# Order-3 Prime Cubic-Residue Caps, Order-2 Witt Jet Supermultiplicativity, Logarithmic Circle Windows, and All-Degree Vandermonde Matroid Duality for Erdős Problem #142

**[Research release v1.0.2](https://github.com/0thernes/erdos-142-beal-order3-jet-windows/releases/tag/v1.0.2)** · [Reproduce the checks](REPLICATION.md) · [Dependencies of 33 named declarations](lean/ExpectedAxioms.txt)

The [Zenodo template](.zenodo.json) follows the [cited source edition](https://github.com/0thernes/erdos-142-beal-order3-jet-windows/tree/9da0e5062b89d5c33b458b3ad73bc5e037799666). The [metadata precedence rule](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/) makes this file decisive for automated deposits. Before another release, check the title, version and date together. Existing deposits retain their own labels.

The corrected total is **252 maximal minors** across nine Vandermonde regimes. The same regimes have **1,024 cuts**. The first count sums binomial coefficients and the second sums powers of two. The [release correction](https://github.com/0thernes/erdos-142-beal-order3-jet-windows/releases/tag/v1.0.2) supersedes the earlier prose count. The dated verification receipt records the earlier run. The comparison task in `lean/PalomarChallenge.lean` contains four placeholders. The proofs are in [PalomarSolution.lean](lean/PalomarSolution.lean).

[![License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/Paper%20%26%20Docs-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(zero--Mathlib)-purple.svg)](lean/lean-toolchain)
[![Six-Kernel Audited](https://img.shields.io/badge/Multi--Kernel-6%20Checkers%20%2B%20Tamper%20PASS-brightgreen.svg)](lean/MULTI_KERNEL_AUDIT.json)

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Status:** Independent preprint — *not peer reviewed*. **Erdős Problem #142 remains open.**

---

## Executive Summary

Motivated by two December 2026 preprints from OpenAI — *Arithmetic Tensor Geometry* (`[AT]`) and *Beal's Conjecture and Primes of Order Three* — this repository formalizes and machine-verifies four orthogonal algebraic-combinatorial bridges linking logarithmic frequency windows, order-2 jet rings and Witt carry cocycles, Eisenstein order-3 primes, and uniform Vandermonde MDS rank matroids to arithmetic-progression-free sets in the Erdős Problem #142 ecosystem:

1. **Pillar 1 — Logarithmic Circle Frequency Windows (`BealOrder3.LogCircleWindow`):** Exact scale invariance $W(c\beta, cR) = W(\beta, R)$, exact additivity defect $W(\beta, R) - W(\beta, M) - W(M, R) = (M-\beta)(R-M)/(MR) > 0$, kernel-certified $10^{-8}$ rational enclosure of Beal Fig. 1.1 $W(2,8) = \ln 4 - 3/4 \in (63629436/10^8, 63629437/10^8)$, exact discrete harmonic sum $H(2,8) = 233911/352800$, and a 6-regime window ladder.
2. **Pillar 2 — Order-2 Jet Ring $\mathbb{Z}[\xi]/(\xi^3)$ & Witt $W_2(\mathbb{F}_p)$ Carry-Coupled Caps (`BealOrder3.Order2JetWittCaps`):** Constructive ring axioms, universal order-2 binomial lift $(a+b\xi)^m$, Beal Fig. 4.1 exact $1/3$-share depth-transfer threshold $T \mapsto T/3$, universal Witt $W_2(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ $3$-AP carry-derivative coupling law $c_p \in \{-1, 0, +1\}$, and machine-certified **strict carry-coupling supermultiplicativity**: $r_3(\mathbb{Z}/9\mathbb{Z}) = 4 = 2^2$ (exact), $r_3(\mathbb{Z}/25\mathbb{Z}) = 7 > 4 = 2^2$ (**+75% breakout**), and $r_3(\mathbb{Z}/49\mathbb{Z}) \ge 10 > 9 = 3^2$.
3. **Pillar 3 — Eisenstein Order-3 Primes & Complete Infinite-Prime Classification (`BealOrder3.EisensteinOrder3Primes`):** Constructive Eisenstein ring $\mathbb{Z}[\omega]$ with $N(uv) = N(u)N(v)$ and exact splitting $4p = L^2 + 27M^2 \implies N(\frac{L+3M}{2} + 3M\omega) = p$; universal sum-of-squares Cauchy–Schwarz identity $4(L^2+27M^2)-(L\pm 9M)^2 = 3(L\mp 3M)^2 \ge 0$ proving that for **every prime $p \equiv 1 \pmod 3$**, the cubic residue subgroup $H_3(p) = (\mathbb{F}_p^\times)^3$ is $3$-AP-free **if and only if** $p \in \{7, 13, 19\}$ (sharp threshold $p=19$ vs $p=20$); and proof that **$H_3(13)$ and $H_3(19)$ are the only cubic residue subgroups that are both $3$-AP-free and extremal** ($r_3(\mathbb{Z}/13\mathbb{Z})=4$, $r_3(\mathbb{Z}/19\mathbb{Z})=6$), cross-checked across all 21 order-3 primes $7 \le p \le 199$.
4. **Pillar 4 — All-Degree Uniform Vandermonde Matroid Cut-Rank Duality (`BealOrder3.UniformMatroidCutRank`):** Universal `[AT]` Theorem A.1 formula $\log_p r_{T_{C_{k,D}(\mathbb{F}_p)}}(S) = \min(|S|, k-|S|, D+1, k-D-1)$, exact duality $U_{D+1,k}^* = U_{k-D-1,k}$, symbolic Vandermonde non-vanishing for all $p \ge k$, and exhaustive exact MDS minor certification across 9 $(p,k,r)$ regimes (1,024 cuts, 252 minors).

> **Relation to classical and companion work.** Gauss cubic cyclotomic numbers and MDS duality of Reed–Solomon codes are classical; this repository formalizes them. A same-day companion preprint ([erdos-142-vandermonde-cyclotomic-and-atg-barriers](https://github.com/0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers)) independently proves a Reed–Solomon $D \leftrightarrow k-2-D$ spectral-width duality and a coarser $10^{-5}$ enclosure of $\ln 4 - 3/4$. Contributions specific to this repo: the $10^{-8}$ window ladder with exact discrete harmonic comparison, the Witt $W_2(\mathbb{F}_p)$ carry law and carry-coupled caps, the cubic-residue 3-AP classification, and the explicit cut-rank formula with minor certificates.

---

## Verification Summary (Six Independent Lean Kernels + Dual Zero-Float Python)

| Check | Outcome | Timing / Scope |
|---|---|---|
| `lake build` (Lean 4.35.0, zero-Mathlib) | **PASS** | 19/19 jobs, 0 warnings, 0 errors |
| `VerifyAxioms.lean` (`-DwarningAsError=true`) | **PASS** | 33 decls, strictly `[propext, Classical.choice, Quot.sound]` |
| `leanchecker --fresh` | **PASS** | 43.25s |
| `leanchecker-paranoid --fresh` | **PASS** | 52.15s |
| `con-leche` (independent kernel) | **PASS** | 12.46s (15.43 MB export) |
| `con-ron` (independent kernel) | **PASS** | 7.21s |
| `nanoda_bin` (Rust independent kernel) | **PASS** | 7.97s (3,625 declarations, 0 typechecker errors) |
| Live `sorry` tamper rejection test | **PASS** | Rejected (`rc=1`, 0.63s) |
| `python verify.py --controls` | **PASS** | 0.317s, pure-stdlib `Fraction`, 6/6 negative controls rejected |
| `python verify_independent.py --controls` | **PASS** | 0.011s, zero `import math`, explicit Jacobi sums, 6/6 controls rejected |
| Paper PDF (`paper/main.pdf`, 10 pages) | **PASS** | Tectonic `RC=0`, 0 warnings, 0 overfull/underfull hboxes |

---

## Quick Reproduction

```bash
# 1. Dual zero-float exact-rational Python verification (with 12 negative controls)
python3 verify.py --controls
python3 verify_independent.py --controls

# 2. Standalone Lean 4.35.0 kernel build + strict axiom audit
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 3. Verify SHA-256 manifest
cd ..
sha256sum -c CHECKSUMS.sha256
```

## Preprint & Artifacts

- **Frozen PDF:** [`dist/Donahue_2026_beal_order3_jet_windows.pdf`](dist/Donahue_2026_beal_order3_jet_windows.pdf)
- **Clean-Room arXiv Tarball:** [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **Palomar v0.4 Specification:** [`formalization.yaml`](formalization.yaml), [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean), [`lean/PalomarSolution.lean`](lean/PalomarSolution.lean)
- **Audit Transcripts:** [`lean/MULTI_KERNEL_AUDIT.json`](lean/MULTI_KERNEL_AUDIT.json), [`VERIFICATION_RECEIPT.txt`](VERIFICATION_RECEIPT.txt)
