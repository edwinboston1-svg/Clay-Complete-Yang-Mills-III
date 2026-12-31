/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

/-!
# Forged Control 1 (`linkHaar4D SU2Group (cube4 2)` Weakening `0 < κ_lsi` to `0 ≤ κ_lsi` in `CSHM2`)

Must FAIL with a single Lean type error on `linkHaar4D SU2Group (cube4 2)`.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged1

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

private lemma forged1_su2_linkHaar_nonpos_kappa
    {κ_lsi : ℝ} (hκ_weak : 0 ≤ κ_lsi)
    (hlsi : ∀ s : ℝ,
      s * (∫ _x : Link4D (cube4 2) → SU2Group,
          (0 : ℝ) * Real.exp (s * (0 : ℝ)) ∂(linkHaar4D SU2Group (cube4 2))) -
        (∫ _x : Link4D (cube4 2) → SU2Group,
            Real.exp (s * (0 : ℝ)) ∂(linkHaar4D SU2Group (cube4 2))) *
          Real.log (∫ _x : Link4D (cube4 2) → SU2Group,
            Real.exp (s * (0 : ℝ)) ∂(linkHaar4D SU2Group (cube4 2))) ≤
      ((1 / 2 : ℝ) * ((1 : ℝ) ^ 2 / κ_lsi)) * s ^ 2 *
        (∫ _x : Link4D (cube4 2) → SU2Group,
          Real.exp (s * (0 : ℝ)) ∂(linkHaar4D SU2Group (cube4 2)))) :
    ∫ _x : Link4D (cube4 2) → SU2Group,
        Real.exp (1 * (0 : ℝ)) ∂(linkHaar4D SU2Group (cube4 2)) ≤
      Real.exp ((1 / 2) * ((1 : ℝ) ^ 2 / κ_lsi) * 1 ^ 2) :=
  herbst_lsi_subgaussian_mgf_le (linkHaar4D SU2Group (cube4 2)) aestronglyMeasurable_const
    (B_X := 0) (κ_lsi := κ_lsi) (L_lip := 1) hκ_weak (fun _ ↦ by simp) (by simp) hlsi 1

end Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged1
