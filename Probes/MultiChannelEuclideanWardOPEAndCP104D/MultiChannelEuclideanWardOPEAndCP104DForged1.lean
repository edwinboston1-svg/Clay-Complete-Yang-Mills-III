/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelEuclideanWardOPEAndCP104D

/-!
# Control `Forged1` for `Aperanton.MultiChannelEuclideanWardOPEAndCP104D`

Bends the strict dimension excess `d_a + d_b < d_O` in
`wilsonOPE_const_refutes_highDim_powerLog_bound` to `d_a + d_b ≤ d_O` (mathematically sharp since
at `d_O = d_a + d_b`, `|z|^0 = 1` admits constant `w ≡ 1`). Lean must refuse `hdim_bad` with a
single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelEuclideanWardOPEAndCP104D

theorem forged1_weak_dim_ineq_in_ope_const_foil
    (d_a d_b d_O p : ℕ) (hdim_bad : d_a + d_b ≤ d_O)
    (A r_OPE : ℝ) (hr_OPE : 0 < r_OPE)
    (u : Spacetime4) (hu : euclidNorm4 u = 1) :
    ¬ (∀ z : Spacetime4, 0 < euclidNorm4 z → euclidNorm4 z ≤ r_OPE →
        ‖(1 : ℂ)‖ ≤ A * (euclidNorm4 z) ^ ((d_O : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ p) :=
  @wilsonOPE_const_refutes_highDim_powerLog_bound d_a d_b d_O p hdim_bad A r_OPE hr_OPE u hu

end Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged1
