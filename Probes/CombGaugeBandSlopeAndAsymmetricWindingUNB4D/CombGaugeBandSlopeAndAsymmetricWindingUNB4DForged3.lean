/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

/-!
# Forged Control 3 (Weaken `1 / (β * L^4)` to `1 / (β * L^3)` in `CGBA2a`) for
# `Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D`

Countermodel (paired with unbent copy & compiled linear-blowup countermodel in
`probe_unbent_forged3_and_cubic_countermodel`): weakens `(L : ℝ) ^ 4` to `(L : ℝ) ^ 3` in
`defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral` on `SUNGroup 3`.
Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Klitys
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

theorem forged_weaken_wrapShift_quartic_to_cubic
    {β C_wrap : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L]
    (c_bulk : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ)
    (hh_forged : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      |ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) su3FundRep) β (boxHalf4D L)
          (fun U ↦ charPlaq (SUNGroup 3) su3FundRep
            (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D L)), pq))) - c_bulk pq| ≤
        C_wrap / (β * (L : ℝ) ^ 3))
    (hf : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      |ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) su3FundRep) β (boxFull4D L)
          (fun U ↦ charPlaq (SUNGroup 3) su3FundRep
            (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D L)), pq))) - c_bulk pq| ≤
        C_wrap / (β * (L : ℝ) ^ 4)) :
    |localShift (charPlaq (SUNGroup 3) su3FundRep) β L| ≤ 12 * C_wrap / (β * (L : ℝ) ^ 4) ∧
    |defectSlope (charPlaq (SUNGroup 3) su3FundRep) β L| ≤ 192 * C_wrap / β := by
  have hs3 := continuous_charPlaq (SUNGroup 3) su3FundRep
  have hb3 : ∀ u : SUNGroup 3, |charPlaq (SUNGroup 3) su3FundRep u| ≤ ((3 : ℕ) : ℝ) :=
    fun u ↦ abs_charPlaq_le_dim (SUNGroup 3) su3FundRep u
  exact (defectSlope_le_inv_beta_of_wrapShift_and_cutSeam_integral hs3 hb3 hβ L).1
    c_bulk hh_forged hf

end Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged3
