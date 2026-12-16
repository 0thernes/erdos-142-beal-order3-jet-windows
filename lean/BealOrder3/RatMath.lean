module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Exact constructive rational arithmetic and range-reduced atanh ln bounds (zero Mathlib, zero floats).

@[expose] public section

namespace BealOrder3

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq, Repr

namespace Q

def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩
def ofInt (n : Int) : Q := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, by decide⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def reduce (a : Q) : Q :=
  let g := Nat.gcd a.num.natAbs a.den
  if hg : 0 < g then
    ⟨a.num / Int.ofNat g, a.den / g,
      Nat.div_pos (Nat.le_of_dvd a.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else a

def invPos (a : Q) (h : 0 < a.num) : Q :=
  ⟨Int.ofNat a.den, a.num.toNat, by omega⟩

def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  reduce (mul a (invPos b hb))

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

infix:50 " ≈q " => eqv
infix:50 " <q " => lt
infix:50 " ≤q " => le

instance (a b : Q) : Decidable (a ≈q b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q) : Decidable (a <q b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
instance (a b : Q) : Decidable (a ≤q b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

def powQ (a : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => reduce (mul a (powQ a n))

def atanhSumLoop (t2 : Q) (N : Nat) : Nat → Q → Q → Q
  | 0, _, acc => acc
  | rem + 1, p, acc =>
      let j := N - 1 - rem
      let denom := 2 * j + 1
      let term : Q := reduce ⟨p.num, p.den * denom, Nat.mul_pos p.den_pos (by omega)⟩
      atanhSumLoop t2 N rem (reduce (mul p t2)) (reduce (add acc term))

def lnUnitLB (m : Q) (N : Nat) : Q :=
  let numT := m.num - Int.ofNat m.den
  let denT := (m.num + Int.ofNat m.den).toNat
  if hd : 0 < denT then
    let t : Q := reduce ⟨numT, denT, hd⟩
    let t2 : Q := reduce (mul t t)
    reduce (mul (ofNat 2) (atanhSumLoop t2 N N t (ofNat 0)))
  else ofNat 0

def lnUnitUB (m : Q) (N : Nat) : Q :=
  let numT := m.num - Int.ofNat m.den
  let denT := (m.num + Int.ofNat m.den).toNat
  if hd : 0 < denT then
    let t : Q := reduce ⟨numT, denT, hd⟩
    let t2 : Q := reduce (mul t t)
    let base := reduce (mul (ofNat 2) (atanhSumLoop t2 N N t (ofNat 0)))
    let pN := reduce (mul t (powQ t2 N))
    let oneMinusT2 := reduce (sub (ofNat 1) t2)
    let denomQ := reduce (mul (ofNat (2 * N + 1)) oneMinusT2)
    if hpos : 0 < denomQ.num then
      let rem := divPos (reduce (mul (ofNat 2) pN)) denomQ hpos
      reduce (add base rem)
    else base
  else ofNat 0

def rangeReduce (fuel : Nat) (x : Q) (e : Nat) : Nat × Q :=
  match fuel with
  | 0 => (e, x)
  | f + 1 =>
      if x.num < 2 * Int.ofNat x.den then (e, x)
      else rangeReduce f (reduce ⟨x.num, 2 * x.den, Nat.mul_pos (by decide) x.den_pos⟩) (e + 1)

def lnLB (x : Q) (N : Nat := 12) : Q :=
  let (e, m) := rangeReduce 64 x 0
  reduce (add (mul (ofNat e) (lnUnitLB (ofNat 2) N)) (lnUnitLB m N))

def lnUB (x : Q) (N : Nat := 12) : Q :=
  let (e, m) := rangeReduce 64 x 0
  reduce (add (mul (ofNat e) (lnUnitUB (ofNat 2) N)) (lnUnitUB m N))

end Q
end BealOrder3
end
