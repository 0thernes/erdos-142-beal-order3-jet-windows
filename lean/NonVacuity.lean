module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BealOrder3

@[expose] public section

namespace BealOrder3.NonVacuity

open BealOrder3.Q
open BealOrder3.LogCircleWindow
open BealOrder3.Order2JetWittCaps
open BealOrder3.EisensteinOrder3Primes
open BealOrder3.UniformMatroidCutRank

theorem nonvac_window_scale_3 :
    (mkQ (Int.ofNat (3 * 8)) (3 * 2) (by decide) ≈q mkQ (Int.ofNat 8) 2 (by decide)) ∧
    (mkQ (Int.ofNat (3 * 8) - Int.ofNat (3 * 2)) (3 * 8) (by decide) ≈q
     mkQ (Int.ofNat 8 - Int.ofNat 2) 8 (by decide)) :=
  window_exact_scale_invariance 3 2 8 (by decide) (by decide) (by decide)

theorem nonvac_jet2_cube :
    Jet2.pow ⟨2, 3, 0⟩ 3 = ⟨8, 36, 54⟩ := by decide

theorem nonvac_witt_carry_p5 :
    let c := (4 + 4 - 2 * 4) / 5
    c = 0 := by decide

theorem nonvac_eisenstein_p31 :
    Eisenstein.norm ⟨5, 6⟩ = 31 := by decide

theorem nonvac_matroid_dual_k7 :
    mdsCutRankExp 7 3 3 = mdsCutRankExp 7 4 3 :=
  universal_matroid_cut_rank_duality 7 3 3 (by decide) (by decide)

end BealOrder3.NonVacuity

end
