module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BealOrder3

@[expose] public section

namespace BealOrder3.AdversarialTests

open BealOrder3.Q
open BealOrder3.LogCircleWindow
open BealOrder3.Order2JetWittCaps
open BealOrder3.EisensteinOrder3Primes

/-- Refutes over-tight upper bound W(2, 8) < 0.63629436! -/
theorem refutes_over_tight_window_2_8 :
    mkQ 63629436 100000000 <q windowLB 2 8 (by decide) (by decide) 12 := by decide

/-- Refutes a subset of Z/25Z containing a 3-AP {0, 1, 2}! -/
theorem refutes_invalid_z25_cap :
    isValidCapMod 25 [0, 1, 2, 4, 9, 10, 12] = false := by decide

/-- Refutes H_3(31) being 3-AP-free (exact count = |H_3(31)| * N_3(31) = 10 * 2 = 20 > 0)! -/
theorem refutes_H3_31_3ap_free :
    cubicSubgroupSize 31 * count3APsMid1 31 = 20 := by decide

/-- Refutes p = 19 satisfying the p >= 20 Cauchy-Schwarz quadratic inequality (16*19 = 304 > 16^2 = 256: exact sharpness!). -/
theorem refutes_sharpness_boundary_p19 :
    (16 * 19 > (2 * 19 - 22) * (2 * 19 - 22)) ∧ (16 * 20 < (2 * 20 - 22) * (2 * 20 - 22)) := by decide

end BealOrder3.AdversarialTests

end
