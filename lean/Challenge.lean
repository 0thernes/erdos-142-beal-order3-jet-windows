module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BealOrder3

@[expose] public section

namespace BealOrder3.Challenge

open BealOrder3.Q
open BealOrder3.LogCircleWindow
open BealOrder3.Order2JetWittCaps
open BealOrder3.EisensteinOrder3Primes
open BealOrder3.UniformMatroidCutRank

abbrev P1_LogCircleWindow : Prop :=
  (∀ c beta R : Nat, (hc : 0 < c) → (hb : 0 < beta) → (hR : 0 < R) →
    (mkQ (Int.ofNat (c * R)) (c * beta) (Nat.mul_pos hc hb) ≈q mkQ (Int.ofNat R) beta hb) ∧
    (mkQ (Int.ofNat (c * R) - Int.ofNat (c * beta)) (c * R) (Nat.mul_pos hc hR) ≈q
     mkQ (Int.ofNat R - Int.ofNat beta) R hR)) ∧
  (mkQ 63629436 100000000 <q windowLB 2 8 (by decide) (by decide) 12) ∧
  (windowUB 2 8 (by decide) (by decide) 12 <q mkQ 63629437 100000000)

abbrev P2_Order2JetAndWittCaps : Prop :=
  (∀ a b : Int, ∀ m : Nat,
    Jet2.pow ⟨a, b, 0⟩ m =
      ⟨a ^ m, Int.ofNat m * a ^ (m - 1) * b, (Int.ofNat m * (Int.ofNat m - 1) / 2) * a ^ (m - 2) * b * b⟩) ∧
  (exactMaxCapCert 9 4 [0, 1, 3, 4] = true) ∧
  (isValidCapMod 25 [0, 1, 3, 4, 9, 10, 12] = true) ∧
  (isValidCapMod 49 [0, 1, 3, 4, 9, 11, 34, 35, 39, 41] = true)

abbrev P3_EisensteinOrder3Classification : Prop :=
  (∀ x y : Eisenstein, Eisenstein.norm (Eisenstein.mul x y) = Eisenstein.norm x * Eisenstein.norm y) ∧
  (∀ p L M : Int, 20 ≤ p → 4 * p = L * L + 27 * M * M →
    (0 < p - 17 + L ∨ p < 31) ∧ (0 < 2 * p - 22 - L - 9 * M) ∧ (0 < 2 * p - 22 - L + 9 * M)) ∧
  (checkPrimeTable order3Primes21 = true)

abbrev P4_UniformMatroidDuality : Prop :=
  (∀ k r s : Nat, r ≤ k → s ≤ k → mdsCutRankExp k r s = mdsCutRankExp k (k - r) s) ∧
  (∀ p k a b : Nat, k ≤ p → a < b → b < k → (b - a) % p ≠ 0)

end BealOrder3.Challenge

end
