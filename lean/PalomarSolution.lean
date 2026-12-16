module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Palomar v0.4 verified solution module (ZERO sorry, ZERO admit, ZERO native_decide, ZERO custom axioms).

public import BealOrder3

@[expose] public section

namespace BealOrder3.Palomar

open BealOrder3.Q
open BealOrder3.LogCircleWindow
open BealOrder3.Order2JetWittCaps
open BealOrder3.EisensteinOrder3Primes
open BealOrder3.UniformMatroidCutRank

theorem target_beal_fig1_1_log_circle_window :
    (∀ c beta R : Nat, (hc : 0 < c) → (hb : 0 < beta) → (hR : 0 < R) →
      (mkQ (Int.ofNat (c * R)) (c * beta) (Nat.mul_pos hc hb) ≈q mkQ (Int.ofNat R) beta hb) ∧
      (mkQ (Int.ofNat (c * R) - Int.ofNat (c * beta)) (c * R) (Nat.mul_pos hc hR) ≈q
       mkQ (Int.ofNat R - Int.ofNat beta) R hR)) ∧
    (mkQ 63629436 100000000 <q windowLB 2 8 (by decide) (by decide) 12) ∧
    (windowUB 2 8 (by decide) (by decide) 12 <q mkQ 63629437 100000000) ∧
    (discreteHarmonicWindow 2 8 ≈q mkQ 233911 352800) :=
  ⟨window_exact_scale_invariance,
   beal_fig1_1_window_2_8_certified.1,
   beal_fig1_1_window_2_8_certified.2.1,
   beal_fig1_1_window_2_8_certified.2.2.1⟩

theorem target_order2_jet_ring_and_witt_carry_caps :
    (∀ a b : Int, ∀ m : Nat,
      Jet2.pow ⟨a, b, 0⟩ m =
        ⟨a ^ m, Int.ofNat m * a ^ (m - 1) * b, (Int.ofNat m * (Int.ofNat m - 1) / 2) * a ^ (m - 2) * b * b⟩) ∧
    (∀ T d a1 a2 : Int, 0 < T → 0 < d → d < 3 * a1 → d < 3 * a2 →
      (d * T < 3 * (a1 * T)) ∧ (d * T < 3 * (a2 * T)) ∧ (2 * d * T < 3 * ((a1 + a2) * T))) ∧
    (exactMaxCapCert 3 2 [0, 1] = true ∧ exactMaxCapCert 9 4 [0, 1, 3, 4] = true ∧
     exactMaxCapCert 5 2 [0, 1] = true ∧ isValidCapMod 25 [0, 1, 3, 4, 9, 10, 12] = true ∧
     (7 > 2 * 2 ∧ 7 < 5 * 2) ∧ exactMaxCapCert 7 3 [0, 1, 3] = true ∧
     isValidCapMod 49 [0, 1, 3, 4, 9, 11, 34, 35, 39, 41] = true ∧ (10 > 3 * 3 ∧ 10 < 7 * 3)) :=
  ⟨Jet2.order2_power_lift,
   beal_fig4_1_third_share_transfer,
   witt_w2_exact_caps_and_supermultiplicativity⟩

theorem target_eisenstein_order3_prime_3ap_classification :
    (∀ x y : Eisenstein, Eisenstein.norm (Eisenstein.mul x y) = Eisenstein.norm x * Eisenstein.norm y) ∧
    (∀ p L M : Int, 4 * p = L * L + 27 * M * M → (L + 3 * M) % 2 = 0 →
      Eisenstein.norm ⟨(L + 3 * M) / 2, 3 * M⟩ = p) ∧
    (∀ p L M : Int, 20 ≤ p → 4 * p = L * L + 27 * M * M →
      (0 < p - 17 + L ∨ p < 31) ∧ (0 < 2 * p - 22 - L - 9 * M) ∧ (0 < 2 * p - 22 - L + 9 * M)) ∧
    (checkPrimeTable order3Primes21 = true ∧ isValidCapMod 7 [1, 6] = true ∧
     isValidCapMod 13 [1, 5, 8, 12] = true ∧ noCapExceedingZeroFix 13 4 = true ∧
     isValidCapMod 19 [1, 7, 8, 11, 12, 18] = true) :=
  ⟨Eisenstein.norm_mul,
   Eisenstein.eisenstein_splitting_norm,
   universal_cubic_residue_3ap_positive_ge_20,
   order3_primes_and_extremal_H3_13_19_certified⟩

theorem target_uniform_vandermonde_matroid_duality :
    (∀ k r s : Nat, r ≤ k → s ≤ k → mdsCutRankExp k r s = min (min s (k - s)) (min r (k - r))) ∧
    (∀ k r s : Nat, r ≤ k → s ≤ k → mdsCutRankExp k r s = mdsCutRankExp k (k - r) s) ∧
    (∀ p k a b : Nat, k ≤ p → a < b → b < k → (b - a) % p ≠ 0) ∧
    (checkAllVandermondeMinors 5 5 2 = true ∧ checkAllVandermondeMinors 5 5 3 = true ∧
     checkAllVandermondeMinors 7 6 2 = true ∧ checkAllVandermondeMinors 7 6 3 = true ∧
     checkAllVandermondeMinors 7 6 4 = true ∧ checkAllVandermondeMinors 7 7 3 = true ∧
     checkAllVandermondeMinors 7 7 4 = true ∧ checkAllVandermondeMinors 11 8 3 = true ∧
     checkAllVandermondeMinors 11 8 5 = true) :=
  ⟨universal_mds_cut_rank_formula,
   universal_matroid_cut_rank_duality,
   vandermonde_diff_nonzero_mod_p,
   concrete_vandermonde_mds_minors_certified⟩

end BealOrder3.Palomar

end
