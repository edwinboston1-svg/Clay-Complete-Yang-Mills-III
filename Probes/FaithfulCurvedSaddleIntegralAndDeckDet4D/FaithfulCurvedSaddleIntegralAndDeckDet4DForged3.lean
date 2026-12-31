/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

/-!
# Negative Forgery 3 for `Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D`

Refuses weakened chart radius `r ≤ 2 * haarChartRadius H hCl` in `faithfulNonTreeSaddlePullback`.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.DressedBlockedTheory4D

local instance instNeZeroTwoMulFCSIForged3 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFullFCSIForged3 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

theorem forged3_oversize_haar_chart_radius
    {L_c : ℕ} [NeZero L_c] (h3 : 2 ≤ 3)
    (W_sad : NonTreeLink4D (boxFull4D L_c) (boxFull4D (2 * L_c)) → SUNGroup 3)
    {Φ : (NonTreeLink4D (boxFull4D L_c) (boxFull4D (2 * L_c)) → SUNGroup 3) → ℝ}
    (hΦ : Continuous Φ) {r : ℝ} (hr0 : 0 < r)
    (hr_bad : r ≤ 2 * haarChartRadius (faithfulRange (sunFaithfulGaugeCarrier 3 h3))
      (isClosed_faithfulRange (sunFaithfulGaugeCarrier 3 h3))) :
    let F := sunFaithfulGaugeCarrier 3 h3
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    (∫ W in { W | ∀ w, faithfulOnto F ((W_sad w)⁻¹ * W w) ∈ expBall H hCl r },
        Φ W ∂(nonTreeHaar4D (SUNGroup 3) (boxFull4D L_c) (boxFull4D (2 * L_c)))) =
      (haarChartConst H hCl) ^
          (Fintype.card (NonTreeLink4D (boxFull4D L_c) (boxFull4D (2 * L_c)))) *
        ∫ ξ in { ξ : (Site4D (boxFull4D L_c) × CellNonTreeIdx) →
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) | ∀ i, ‖ξ i‖ < r },
          Φ (fun w ↦ W_sad w *
            (faithfulHomeomorph F).symm
              (expEucl H hCl (ξ ((nonTreeCellEquiv (boxFull4D_double_eq L_c)).symm w)))) *
            (∏ i, jacEucl H hCl (ξ i)) ∂volume :=
  faithfulNonTreeSaddlePullback (G := SUNGroup 3) (d := 3) (sunFaithfulGaugeCarrier 3 h3)
    (Nc := boxFull4D L_c) (Nf := boxFull4D (2 * L_c)) (boxFull4D_double_eq L_c) W_sad
    (Φ := Φ) hΦ (r := r) hr0 hr_bad

end Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged3
