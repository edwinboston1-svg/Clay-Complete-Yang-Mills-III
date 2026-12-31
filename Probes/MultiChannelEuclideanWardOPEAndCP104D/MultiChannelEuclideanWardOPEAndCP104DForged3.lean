/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelEuclideanWardOPEAndCP104D

/-!
# Control `Forged3` for `Aperanton.MultiChannelEuclideanWardOPEAndCP104D`

Bends the rank hypothesis `3 ≤ N` in `sun_haar_char_re_im_orthog` to `2 ≤ N` (mathematically sharp
since at `N = 2`, `SU(2)` characters are purely real, so `∫ (Im Tr_2)^2 = 0 ≠ 1/2`). Lean must
refuse `hN_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged3

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MultiChannelEuclideanWardOPEAndCP104D

theorem forged3_su2_rank_in_sun_odderon_haar
    (N : ℕ) (hN_bad : 2 ≤ N) :
    (∫ g : SUNGroup N, (((sunFundRep N).char g).im) ^ 2 ∂(probHaar (SUNGroup N))) = 1 / 2 :=
  (@sun_haar_char_re_im_orthog N hN_bad).2.2.2.1

end Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged3
