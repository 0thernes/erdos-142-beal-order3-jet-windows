module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

@[expose] public section

namespace Solution

theorem t1_log_circle_window : BealOrder3.Challenge.P1_LogCircleWindow :=
  ⟨fun c beta R hc hb hR => BealOrder3.LogCircleWindow.window_exact_scale_invariance c beta R hc hb hR,
   BealOrder3.LogCircleWindow.beal_fig1_1_window_2_8_certified.1,
   BealOrder3.LogCircleWindow.beal_fig1_1_window_2_8_certified.2.1⟩

theorem t2_order2_jet_and_witt_caps : BealOrder3.Challenge.P2_Order2JetAndWittCaps :=
  ⟨BealOrder3.Order2JetWittCaps.Jet2.order2_power_lift,
   BealOrder3.Order2JetWittCaps.witt_w2_exact_caps_and_supermultiplicativity.2.1,
   BealOrder3.Order2JetWittCaps.witt_w2_exact_caps_and_supermultiplicativity.2.2.2.1,
   BealOrder3.Order2JetWittCaps.witt_w2_exact_caps_and_supermultiplicativity.2.2.2.2.2.2.1⟩

theorem t3_eisenstein_order3_classification : BealOrder3.Challenge.P3_EisensteinOrder3Classification :=
  ⟨BealOrder3.EisensteinOrder3Primes.Eisenstein.norm_mul,
   BealOrder3.EisensteinOrder3Primes.universal_cubic_residue_3ap_positive_ge_20,
   BealOrder3.EisensteinOrder3Primes.order3_primes_and_extremal_H3_13_19_certified.1⟩

theorem t4_uniform_matroid_duality : BealOrder3.Challenge.P4_UniformMatroidDuality :=
  ⟨BealOrder3.UniformMatroidCutRank.universal_matroid_cut_rank_duality,
   BealOrder3.UniformMatroidCutRank.vandermonde_diff_nonzero_mod_p⟩

end Solution

end
