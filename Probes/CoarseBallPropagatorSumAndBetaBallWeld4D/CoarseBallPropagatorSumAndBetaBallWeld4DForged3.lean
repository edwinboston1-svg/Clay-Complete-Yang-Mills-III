/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

/-! # Forged control 3 of `CoarseBallPropagatorSumAndBetaBallWeld4D`: `8 ≤ K_ir` is weakened to `4
≤ K_ir`; the application must be refused at `hK`. -/

set_option autoImplicit false

namespace Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged3

open Filter Set Topology Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

theorem forged_kir_four
    {K_ir r L_box : ℝ} (hK : 4 ≤ K_ir) (hr : 0 < r) (hL : K_ir * r ≤ L_box)
    {z : Spacetime4} (hz : euclidNorm4 z ≤ (3 / 2 : ℝ) * r)
    {n : Fin 4 → ℤ} (hn : ∃ μ : Fin 4, (1 : ℤ) ≤ |n μ|) :
    let z_img : Spacetime4 := fun μ ↦ z μ + L_box * (n μ : ℝ)
    (1 / 2 : ℝ) * K_ir * r ≤ euclidNorm4 z_img ∧
      (r / euclidNorm4 z_img) ^ 4 ≤ 16 / K_ir ^ 4
    :=
  torusImageShift_inv_fourth_le_of_kir hK hr hL hz hn

end Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged3
