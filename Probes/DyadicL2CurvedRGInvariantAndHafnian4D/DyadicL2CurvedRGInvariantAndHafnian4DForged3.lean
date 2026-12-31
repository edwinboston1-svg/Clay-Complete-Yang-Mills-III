/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

set_option autoImplicit false

namespace Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D

open Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

/-- Forged probe 3 (`DL2I3` control): asserts `#9 BC* (1.48, +0.90)` lies in `InS3MonotoneCone`
    against `s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3.2.2.1`.
    Must fail with 1 error and `0 ?m`. -/
theorem forged3_asserts_bcStar_in_s3_cone :
    InS3MonotoneCone (148 / 100 : ℝ) (90 / 100 : ℝ) :=
  s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3.2.2.1

end Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D
