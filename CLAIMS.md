# Claim-to-Evidence Registry

Every mathematical claim in `paper/main.tex` maps directly to a machine-checked Lean 4.35.0 theorem and an independent exact-rational Python check:

| Claim | Paper Ref. | Lean 4.35.0 Theorem | Python Check | Scope & Boundary |
|---|---|---|---|---|
| Exact scale invariance $W(c\beta,cR)=W(\beta,R)$ | Thm 2.1(1) | `BealOrder3.LogCircleWindow.window_exact_scale_invariance` | `verify.py`, `verify_independent.py` | Universal $\forall c,\beta,R > 0$ |
| Exact additivity defect $(M-\beta)(R-M)/(MR)$ | Thm 2.1(2) | `BealOrder3.LogCircleWindow.window_additivity_defect` | `verify.py`, `verify_independent.py` | Universal $\forall 0<\beta<M<R$ |
| Beal Fig. 1.1 $W(2,8) \in (0.63629436, 0.63629437)$, $H(2,8)=233911/352800$ | Thm 2.1(3)–(4) | `beal_fig1_1_window_2_8_certified`, `multi_window_ladder_certified` | `verify.py`, `verify_independent.py` | Exact $K=12$ rational Taylor enclosure |
| Order-2 jet ring $\mathbb{Z}[\xi]/(\xi^3)$ & binomial lift $(a+b\xi)^m$ | Thm 3.1(1) | `Jet2.mul_comm`, `Jet2.mul_assoc`, `Jet2.left_distrib`, `Jet2.order2_power_lift` | `verify.py`, `verify_independent.py` | Universal $\forall a,b\in\mathbb{Z}, m\in\mathbb{N}$ |
| Beal Fig. 4.1 $1/3$-share depth transfer | Thm 3.1(2) | `beal_fig4_1_third_share_transfer` | `verify.py` | Universal $\forall T,d>0$ |
| Witt $W_2(\mathbb{F}_p)$ $3$-AP carry law $c \in \{-1,0,+1\}$ | Thm 3.1(3) | `witt_w2_3ap_carry_law` | `verify_independent.py` | Universal $\forall p \ge 2$ |
| Witt $W_2$ cap supermultiplicativity ($p=3: 4=4$; $p=5: 7>4$; $p=7: \ge 10>9$) | Thm 3.2 | `witt_w2_exact_caps_and_supermultiplicativity` | `verify.py`, `verify_independent.py` | Exact $r_3(\mathbb{Z}/9\mathbb{Z})=4$ in Lean; exact $r_3(\mathbb{Z}/25\mathbb{Z})=7$ in Python branch-and-bound; lower bounds $7, 10$ in Lean |
| Eisenstein norm $N(uv)=N(u)N(v)$ & splitting $4p=L^2+27M^2$ | Thm 4.1(1) | `Eisenstein.norm_mul`, `Eisenstein.eisenstein_splitting_norm` | `verify.py`, `verify_independent.py` | Universal |
| Universal Cauchy–Schwarz SoS & $p \ge 20$ positivity | Thm 4.1(2)–(3) | `order3_cauchy_schwarz_sos`, `universal_cubic_residue_3ap_positive_ge_20` | `verify.py`, `verify_independent.py` | Universal $\forall p \ge 20$ |
| $H_3(p)$ $3$-AP-free $\iff p \in \{7,13,19\}$; $H_3(13), H_3(19)$ the only 3-AP-free extremal cubic subgroups | Thm 4.1(4) | `order3_primes_and_extremal_H3_13_19_certified` (all 21 primes $p\le 199$, exhaustive $r_3(\mathbb{Z}/13\mathbb{Z})=4$) | `verify.py`, `verify_independent.py` (exact $r_3(\mathbb{Z}/19\mathbb{Z})=6$ + Jacobi sums) | Exact Gauss cyclotomic identities cited from Berndt–Evans–Williams (1998) for $p > 199$ |
| All-degree Vandermonde MDS cut-rank & duality $U_{D+1,k}^*=U_{k-D-1,k}$ | Thm 5.1 | `universal_mds_cut_rank_formula`, `universal_matroid_cut_rank_duality`, `vandermonde_diff_nonzero_mod_p`, `concrete_vandermonde_mds_minors_certified` | `verify.py`, `verify_independent.py` | Universal $\forall p \ge k$ + 9 concrete MDS minor regimes |

## Explicit Non-Claims

- This work does **NOT** solve Erdős Problem #142 (no asymptotic formula for $r_k(N)$ is known; $r_k(N) = o(N/\log N)$ remains open for every $k \ge 4$).
- This work does **NOT** prove Beal's Conjecture.
- This preprint is **NOT** peer reviewed.
