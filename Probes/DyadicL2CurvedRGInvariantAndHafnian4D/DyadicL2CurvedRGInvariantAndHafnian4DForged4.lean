/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

set_option autoImplicit false

namespace Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D

open Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

/-- Forged probe 4 (`DL2I3` control): drops `-(3 / 8 : ℝ) * β_F < β_A` in
    `s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3.2.1`.
    Must fail with 1 error and `0 ?m`. -/
theorem forged4_drops_kline_lower_bound
    (β_F β_A : ℝ) (hF : 0 < β_F) (hA : β_A ≤ 0) (hdrop : True) :
    InS3MonotoneCone β_F β_A :=
  s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3.2.1 β_F β_A hF hA hdrop

end Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D
