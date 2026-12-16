module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Pillar 1: Beal Fig. 1.1 Logarithmic Circle Frequency Window
--   W(beta, R) = integral_{beta}^{R} (1 - beta/r) dr/r = ln(R/beta) - (1 - beta/R).
-- Exact scale invariance, additivity defect, certified 10^-8 rational bracket on W(2, 8) = ln 4 - 3/4,
-- and discrete harmonic window comparison (zero Mathlib, zero floats).

public import BealOrder3.RatMath

@[expose] public section

namespace BealOrder3.LogCircleWindow

open BealOrder3
open BealOrder3.Q

/-- Exact rational window lower and upper bounds on W(beta, R) = ln(R/beta) - (1 - beta/R)
    for 0 < beta <= R via N-term range-reduced atanh series. -/
def windowLB (beta R : Nat) (hb : 0 < beta) (hR : 0 < R) (N : Nat := 12) : Q :=
  let ratio : Q := mkQ (Int.ofNat R) beta hb
  let subTerm : Q := mkQ (Int.ofNat R - Int.ofNat beta) R hR
  reduce (sub (lnLB ratio N) subTerm)

def windowUB (beta R : Nat) (hb : 0 < beta) (hR : 0 < R) (N : Nat := 12) : Q :=
  let ratio : Q := mkQ (Int.ofNat R) beta hb
  let subTerm : Q := mkQ (Int.ofNat R - Int.ofNat beta) R hR
  reduce (sub (lnUB ratio N) subTerm)

/-- Exact algebraic scale invariance of the window ratio (c*R)/(c*beta) = R/beta
    and rational subtraction term (1 - (c*beta)/(c*R)) = (1 - beta/R) for ALL c, beta, R > 0! -/
theorem window_exact_scale_invariance (c beta R : Nat) (hc : 0 < c) (hb : 0 < beta) (hR : 0 < R) :
    (mkQ (Int.ofNat (c * R)) (c * beta) (Nat.mul_pos hc hb) ≈q mkQ (Int.ofNat R) beta hb) ∧
    (mkQ (Int.ofNat (c * R) - Int.ofNat (c * beta)) (c * R) (Nat.mul_pos hc hR) ≈q
     mkQ (Int.ofNat R - Int.ofNat beta) R hR) := by
  constructor
  · show Int.ofNat (c * R) * Int.ofNat beta = Int.ofNat R * Int.ofNat (c * beta)
    grind
  · show (Int.ofNat (c * R) - Int.ofNat (c * beta)) * Int.ofNat R =
         (Int.ofNat R - Int.ofNat beta) * Int.ofNat (c * R)
    grind

/-- Exact window additivity defect for 0 < beta <= R1 <= R2:
    the rational subtraction difference (1 - beta/R2) - (1 - beta/R1) = beta*(R2 - R1)/(R1*R2) >= 0. -/
theorem window_additivity_defect (beta R1 R2 : Nat) (h1 : 0 < R1) (h2 : 0 < R2) :
    sub (mkQ (Int.ofNat R2 - Int.ofNat beta) R2 h2) (mkQ (Int.ofNat R1 - Int.ofNat beta) R1 h1) ≈q
    mkQ (Int.ofNat beta * (Int.ofNat R2 - Int.ofNat R1)) (R1 * R2) (Nat.mul_pos h1 h2) := by
  show ((Int.ofNat R2 - Int.ofNat beta) * Int.ofNat R1 - (Int.ofNat R1 - Int.ofNat beta) * Int.ofNat R2) *
       Int.ofNat (R1 * R2) =
       Int.ofNat beta * (Int.ofNat R2 - Int.ofNat R1) * Int.ofNat (R2 * R1)
  grind

/-- Exact discrete harmonic window H(beta, R) = sum_{n = beta+1}^{R} (n - beta) / n^2. -/
def discreteHarmonicWindow (beta R : Nat) : Q :=
  if _h : beta < R then
    let rec go (rem n : Nat) (hn : 0 < n) (acc : Q) : Q :=
      match rem with
      | 0 => acc
      | r + 1 =>
          let term : Q := ⟨Int.ofNat n - Int.ofNat beta, n * n, Nat.mul_pos hn hn⟩
          go r (n + 1) (by omega) (reduce (add acc term))
    go (R - beta) (beta + 1) (by omega) (ofNat 0)
  else ofNat 0

/-- Beal Fig. 1.1 canonical increment certification:
    W(2, 8) = ln(4) - 3/4 strictly lies in (63629436 / 10^8, 63629437 / 10^8),
    and the discrete harmonic window H(2, 8) = 233911 / 352800 satisfies W(2, 8) < H(2, 8)! -/
theorem beal_fig1_1_window_2_8_certified :
    (mkQ 63629436 100000000 <q windowLB 2 8 (by decide) (by decide) 12) ∧
    (windowUB 2 8 (by decide) (by decide) 12 <q mkQ 63629437 100000000) ∧
    (discreteHarmonicWindow 2 8 ≈q mkQ 233911 352800) ∧
    (windowUB 2 8 (by decide) (by decide) 12 <q discreteHarmonicWindow 2 8) := by decide

/-- Multi-window certification across scales: W(1, 4) = W(2, 8) = W(3, 12), W(2, 16), W(2, 32), W(1, 2). -/
theorem multi_window_ladder_certified :
    (mkQ 63629436 100000000 <q windowLB 1 4 (by decide) (by decide) 12) ∧
    (windowUB 1 4 (by decide) (by decide) 12 <q mkQ 63629437 100000000) ∧
    (mkQ 63629436 100000000 <q windowLB 3 12 (by decide) (by decide) 12) ∧
    (windowUB 3 12 (by decide) (by decide) 12 <q mkQ 63629437 100000000) ∧
    (mkQ 120444154 100000000 <q windowLB 2 16 (by decide) (by decide) 12) ∧
    (windowUB 2 16 (by decide) (by decide) 12 <q mkQ 120444155 100000000) ∧
    (mkQ 183508872 100000000 <q windowLB 2 32 (by decide) (by decide) 12) ∧
    (windowUB 2 32 (by decide) (by decide) 12 <q mkQ 183508873 100000000) ∧
    (mkQ 19314718 100000000 <q windowLB 1 2 (by decide) (by decide) 12) ∧
    (windowUB 1 2 (by decide) (by decide) 12 <q mkQ 19314719 100000000) := by decide

end BealOrder3.LogCircleWindow

end
