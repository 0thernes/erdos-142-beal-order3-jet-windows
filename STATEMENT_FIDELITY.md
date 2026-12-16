# Statement Fidelity Audit

All four Palomar v0.4 target theorems in `lean/PalomarChallenge.lean` and `lean/PalomarSolution.lean` are type-identical (verified by `lean/comparator.json` and `lean/VerifyAxioms.lean`) and match the paper statements in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms:

- **Zero division-by-zero loopholes:** `BealOrder3.Q` enforces positive denominators `d > 0` by structural proof field `den_pos : 0 < den`.
- **Non-vacuity witnesses (`lean/NonVacuity.lean`):** Concrete instances confirm every universal precondition is satisfiable (`nonvac_window_scale_3`, `nonvac_eisenstein_p31`, etc.).
- **Adversarial refutation tests (`lean/AdversarialTests.lean`):** Kernel-proved refutations confirm over-tight bounds, invalid $\mathbb{Z}/25\mathbb{Z}$ caps containing `{0,1,2}`, positive 3-AP count in $H_3(31)$ (`20 > 0`), and sharpness at $p = 19$ (`16*19 = 304 > 256`) vs $p = 20$ (`16*20 = 320 < 324`).
- **Axiom hygiene:** All 33 declarations checked by `VerifyAxioms.lean` depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
