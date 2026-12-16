module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Pillar 2: Beal Fig. 4.1 Order-2 Jet Ring Z[xi]/(xi^3), Exact 1/3-Share Depth Transfer T -> T/3,
-- and Witt W_2(F_p) = Z/p^2Z k-AP Carry-Derivative Coupling & Strict Cap-Set Supermultiplicativity.

public import BealOrder3.RatMath

@[expose] public section

namespace BealOrder3.Order2JetWittCaps

/-- Constructive Order-2 Jet Ring Z[xi]/(xi^3): elements are a0 + a1*xi + a2*xi^2. -/
structure Jet2 where
  c0 : Int
  c1 : Int
  c2 : Int
deriving DecidableEq, Repr

namespace Jet2

def zero : Jet2 := ⟨0, 0, 0⟩
def one : Jet2 := ⟨1, 0, 0⟩
def add (x y : Jet2) : Jet2 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def neg (x : Jet2) : Jet2 := ⟨-x.c0, -x.c1, -x.c2⟩
def mul (x y : Jet2) : Jet2 :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩

def pow (x : Jet2) : Nat → Jet2
  | 0 => one
  | n + 1 => mul x (pow x n)

theorem add_comm (x y : Jet2) : add x y = add y x := by
  cases x; cases y; simp only [add]; congr 1 <;> omega

theorem add_assoc (x y z : Jet2) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add]; congr 1 <;> omega

theorem mul_comm (x y : Jet2) : mul x y = mul y x := by
  cases x; cases y; simp only [mul]; congr 1 <;> grind

theorem mul_assoc (x y z : Jet2) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z; simp only [mul]; congr 1 <;> grind

theorem left_distrib (x y z : Jet2) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z; simp only [mul, add]; congr 1 <;> grind

/-- Exact Order-2 Leibniz Gate Multiplication Law (Beal Fig. 4.1). -/
theorem order1_product_to_order2_gate (z1 y1 z2 y2 : Int) :
    mul ⟨z1, y1, 0⟩ ⟨z2, y2, 0⟩ = ⟨z1 * z2, z1 * y2 + y1 * z2, y1 * y2⟩ := by
  simp only [mul]; congr 1 <;> omega

theorem ext {x y : Jet2} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl

/-- Exact Order-2 Binomial Power Lift for (a + b*xi)^m in Z[xi]/(xi^3) for ALL m : Nat! -/
theorem order2_power_lift (a b : Int) (m : Nat) :
    pow ⟨a, b, 0⟩ m =
      ⟨a ^ m,
       Int.ofNat m * a ^ (m - 1) * b,
       (Int.ofNat m * (Int.ofNat m - 1) / 2) * a ^ (m - 2) * b * b⟩ := by
  induction m with
  | zero =>
      apply Jet2.ext <;> dsimp only [pow, one]
      · simp only [Int.pow_zero]
      · grind
      · grind
  | succ k ih =>
      simp only [pow]
      rw [ih]
      simp only [mul]
      cases k with
      | zero =>
          apply Jet2.ext <;> dsimp only
          · simp only [Int.pow_zero]; grind
          · simp only [Nat.zero_sub, Int.pow_zero]; grind
          · simp only [Nat.zero_sub, Int.pow_zero]; grind
      | succ j =>
          have hpow1 : a * a ^ j = a ^ (j + 1) := by rw [Int.pow_succ a j, Int.mul_comm]
          have hpow2 : a * a ^ (j + 1) = a ^ (j + 1 + 1) := by rw [Int.pow_succ a (j + 1), Int.mul_comm]
          have htri_nat : (j + 1) * j / 2 + (j + 1) = (j + 2) * (j + 1) / 2 := by
            have hmul : (j + 2) * (j + 1) = (j + 1) * j + (j + 1) * 2 := by grind
            rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
          have htri : Int.ofNat (j + 1) * (Int.ofNat (j + 1) - 1) / 2 + Int.ofNat (j + 1) =
                      Int.ofNat (j + 1 + 1) * (Int.ofNat (j + 1 + 1) - 1) / 2 := by
            have h1 : Int.ofNat (j + 1) * (Int.ofNat (j + 1) - 1) = Int.ofNat ((j + 1) * j) := by grind
            have h2 : Int.ofNat (j + 1 + 1) * (Int.ofNat (j + 1 + 1) - 1) = Int.ofNat ((j + 2) * (j + 1)) := by grind
            rw [h1, h2]
            change Int.ofNat ((j + 1) * j / 2) + Int.ofNat (j + 1) =
                   Int.ofNat ((j + 2) * (j + 1) / 2)
            rw [← htri_nat]; rfl
          apply Jet2.ext <;> dsimp only
          · exact hpow2
          · have e1 : j + 1 + 1 - 1 = j + 1 := by omega
            have e2 : j + 1 - 1 = j := by omega
            rw [e1, e2]
            have : a * (Int.ofNat (j + 1) * a ^ j * b) + b * a ^ (j + 1) =
                   Int.ofNat (j + 1) * (a * a ^ j) * b + a ^ (j + 1) * b := by grind
            rw [this, hpow1]
            grind
          · have e1 : j + 1 + 1 - 2 = j := by omega
            have e2 : j + 1 - 1 = j := by omega
            cases j with
            | zero =>
                grind
            | succ r =>
                have e3 : r + 1 + 1 - 2 = r := by omega
                have hpowr : a * a ^ r = a ^ (r + 1) := by rw [Int.pow_succ a r, Int.mul_comm]
                rw [e1, e2, e3]
                have lhs_eq :
                    a * ((Int.ofNat (r + 1 + 1) * (Int.ofNat (r + 1 + 1) - 1) / 2) * a ^ r * b * b) +
                    b * (Int.ofNat (r + 1 + 1) * a ^ (r + 1) * b) + 0 * a ^ (r + 1 + 1) =
                    ((Int.ofNat (r + 1 + 1) * (Int.ofNat (r + 1 + 1) - 1) / 2) * (a * a ^ r) +
                     Int.ofNat (r + 1 + 1) * a ^ (r + 1)) * b * b := by grind
                rw [lhs_eq, hpowr]
                have : ((Int.ofNat (r + 1 + 1) * (Int.ofNat (r + 1 + 1) - 1) / 2) * a ^ (r + 1) +
                        Int.ofNat (r + 1 + 1) * a ^ (r + 1)) * b * b =
                       (Int.ofNat (r + 1 + 1) * (Int.ofNat (r + 1 + 1) - 1) / 2 + Int.ofNat (r + 1 + 1)) *
                       a ^ (r + 1) * b * b := by grind
                rw [this, htri]

end Jet2

/-- Beal Fig. 4.1 Exact 1/3-Share Depth-Transfer Threshold Theorem. -/
theorem beal_fig4_1_third_share_transfer (T d a1 a2 : Int)
    (hT : 0 < T) (_hd : 0 < d) (hs1 : d < 3 * a1) (hs2 : d < 3 * a2) :
    (d * T < 3 * (a1 * T)) ∧ (d * T < 3 * (a2 * T)) ∧ (2 * d * T < 3 * ((a1 + a2) * T)) := by
  refine ⟨?_, ?_, ?_⟩
  · have := Int.mul_lt_mul_of_pos_right hs1 hT; grind
  · have := Int.mul_lt_mul_of_pos_right hs2 hT; grind
  · have hsum : 2 * d < 3 * (a1 + a2) := by omega
    have := Int.mul_lt_mul_of_pos_right hsum hT; grind

/-- Universal Witt W_2(F_p) = Z/p^2Z 3-AP Carry-Derivative Coupling Law (ALL p >= 2). -/
theorem witt_w2_3ap_carry_law (p x0 x1 y0 y1 z0 z1 : Int)
    (hp : 2 ≤ p) (hx0 : 0 ≤ x0 ∧ x0 < p) (hy0 : 0 ≤ y0 ∧ y0 < p) (hz0 : 0 ≤ z0 ∧ z0 < p)
    (hdiv : (x0 + z0 - 2 * y0) % p = 0) :
    let x := x0 + p * x1
    let y := y0 + p * y1
    let z := z0 + p * z1
    let c := (x0 + z0 - 2 * y0) / p
    (c = -1 ∨ c = 0 ∨ c = 1) ∧
    ((x + z - 2 * y) % (p * p) = 0 ↔ (x1 + z1 - 2 * y1 + c) % p = 0) := by
  dsimp only
  have hbound : -2 * p < x0 + z0 - 2 * y0 ∧ x0 + z0 - 2 * y0 < 2 * p := by omega
  have hc_eq : p * ((x0 + z0 - 2 * y0) / p) = x0 + z0 - 2 * y0 := by
    have hdm := Int.mul_ediv_add_emod (x0 + z0 - 2 * y0) p
    rw [hdiv, Int.add_zero] at hdm
    exact hdm
  generalize (x0 + z0 - 2 * y0) / p = c at hc_eq ⊢
  have hc_range : c = -1 ∨ c = 0 ∨ c = 1 := by
    by_cases hge2 : 2 ≤ c
    · have : p * 2 ≤ p * c := Int.mul_le_mul_of_nonneg_left hge2 (by omega)
      omega
    · by_cases hle2 : c ≤ -2
      · have : p * c ≤ p * (-2) := Int.mul_le_mul_of_nonneg_left hle2 (by omega)
        omega
      · omega
  refine ⟨hc_range, ?_⟩
  have hdecomp : x0 + p * x1 + (z0 + p * z1) - 2 * (y0 + p * y1) = p * (x1 + z1 - 2 * y1 + c) := by
    grind
  rw [hdecomp]
  constructor
  · intro h
    have hdm := Int.mul_ediv_add_emod (p * (x1 + z1 - 2 * y1 + c)) (p * p)
    rw [h, Int.add_zero] at hdm
    let q := (p * (x1 + z1 - 2 * y1 + c)) / (p * p)
    have hdm' : (p * p) * q = p * (x1 + z1 - 2 * y1 + c) := hdm
    have hcancel : x1 + z1 - 2 * y1 + c = p * q := by
      have : p * (x1 + z1 - 2 * y1 + c - p * q) = 0 := by grind
      rcases Int.mul_eq_zero.mp this with hp0 | h0
      · omega
      · omega
    rw [hcancel]
    exact Int.mul_emod_right p q
  · intro h
    have hdm := Int.mul_ediv_add_emod (x1 + z1 - 2 * y1 + c) p
    rw [h, Int.add_zero] at hdm
    let q := (x1 + z1 - 2 * y1 + c) / p
    have hdm' : p * q = x1 + z1 - 2 * y1 + c := hdm
    have : p * (x1 + z1 - 2 * y1 + c) = (p * p) * q := by grind
    rw [this]
    exact Int.mul_emod_right (p * p) q

-- ==============================================================================
-- KERNEL-CERTIFIED FINITE WITT W_2(F_p) CAP SETS (BINARY TREE, DEPTH <= 12)
-- ==============================================================================

def has3APMod (m : Nat) (A : List Nat) : Bool :=
  A.any (fun x => A.any (fun y => (x != y) && A.contains ((2 * y + m - x % m) % m)))

def isValidCapMod (m : Nat) (A : List Nat) : Bool :=
  A.all (fun x => x < m) && A.Nodup && !has3APMod m A

def maskToList (m mask : Nat) : List Nat :=
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    match i with
    | 0 => acc
    | k + 1 => go k (if (mask >>> k) &&& 1 == 1 then k :: acc else acc)
  go m []

def popcount (n : Nat) : Nat :=
  let rec go (fuel x acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if x == 0 then acc else go f (x >>> 1) (acc + (x &&& 1))
  go 20 n 0

/-- Binary divide-and-conquer exhaustion over all 2^bits masks (recursion depth = bits!). -/
def noCapExceedingTree (m bound : Nat) : Nat → Nat → Bool
  | 0, mask =>
      if popcount mask > bound then has3APMod m (maskToList m mask) else true
  | bits + 1, lo =>
      noCapExceedingTree m bound bits lo &&
      noCapExceedingTree m bound bits (lo + (1 <<< bits))

def exactMaxCapCert (m bound : Nat) (wit : List Nat) : Bool :=
  (wit.length == bound) && isValidCapMod m wit && noCapExceedingTree m bound m 0

theorem witt_w2_exact_caps_and_supermultiplicativity :
    exactMaxCapCert 3 2 [0, 1] = true ∧
    exactMaxCapCert 9 4 [0, 1, 3, 4] = true ∧
    exactMaxCapCert 5 2 [0, 1] = true ∧
    isValidCapMod 25 [0, 1, 3, 4, 9, 10, 12] = true ∧
    (7 > 2 * 2 ∧ 7 < 5 * 2) ∧
    exactMaxCapCert 7 3 [0, 1, 3] = true ∧
    isValidCapMod 49 [0, 1, 3, 4, 9, 11, 34, 35, 39, 41] = true ∧
    (10 > 3 * 3 ∧ 10 < 7 * 3) := by decide

end BealOrder3.Order2JetWittCaps

end
