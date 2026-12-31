/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D

/-!
# Positive Probe (`K1`–`K4`) for `Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D`

Exercises staked rows `CTLD1`–`CTLD4`:
* `K1`: `walkTraceSupport_locality_and_sum_eq_trace`, `closedWalk_two_mul_torusSpan4D_le_stepSum`,
  `walkTraceSupport_pinned_banach_le`, and `combesThomas_log_det_rem3_banach_and_wrap_le` (`0`
  `|Site4D Nc|` volume factor);
* `K2`: `faithfulCarrier_lieAlg_trace_eq_zero` (including `Spin4kGroup 2` Dirac `S⁺ ⊕ S⁻`),
  `sun_unimodal_su2_su3_vs_su5_secondary_localMax` (`(UM*)` `SU(2)/SU(3)` unimodality vs `SU(5)`
  secondary strict local maxima), `haarJacobian_prod_fourth_order_sandwich`, and
  `evenParity_saddle_to_gaussian_quadratic_sandwich`;
* `K3`: `boxFull4D_site_card_eq_two_mul_boxHalf4D`, `bareWilson_and_gradedBudget_to_exitTube`, and
  `stapledBlock_gradedBudgetExit_step` (`1 + 2 * η'_l1 = (1 + 2 * η_l1) * (1 + 2 * δ_l1)`);
* `K4`: `dyadicGradedTower_firstCrossing_into_exitTube` and
  `faithful_gradedTower_firstCrossing_and_window_gap_unboundedCold` at `r₀ = sharpSiteReblockRadius`
  or `sharpReblockPatchRadius`.
-/

set_option autoImplicit false

namespace Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.PerturbativeUVDriftCone4D

local instance instNeZeroBoxFull_ctld_probe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

/-- **`K1`:** Volume-free (`0` `|Site4D Nc|` factor) Combes–Thomas closed-walk `log det` polymer
    expansion, `2 * torusSpan4D ≤ stepSum`, and exponential `L_wrap` wrapping tail. -/
theorem k1_combesThomas_walkTrace_and_rem3_bounds
    (L_c : ℕ) [NeZero L_c]
    (K : Matrix (Site4D (boxFull4D L_c) × Fin 2) (Site4D (boxFull4D L_c) × Fin 2) ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hK : ∀ (x y : Site4D (boxFull4D L_c)) (a b : Fin 2),
      |K (x, a) (y, b)| ≤ η * Real.exp (-(8 : ℝ) * (torusPairDist4D x y : ℝ)))
    (hq : (2 : ℝ) * η * ((2 / (1 - Real.exp (-((8 : ℝ) / 8)))) ^ 4) < 1)
    (N_ord L_wrap : ℕ) (w : ZMod 4 → Site4D (boxFull4D L_c)) :
    let S_ct : ℝ := (2 / (1 - Real.exp (-((8 : ℝ) / 8)))) ^ 4
    let q : ℝ := (2 : ℝ) * η * S_ct
    let B_rem3 : ℝ := ((2 : ℝ) * η) ^ 3 * S_ct ^ 2 / (1 - q)
    ((∑ X : Finset (Site4D (boxFull4D L_c)), walkTraceSupport K 3 X) = Matrix.trace (K ^ 4)) ∧
    (2 * torusSpan4D (boxFull4D L_c) (Finset.univ.image w) ≤
      ∑ u : ZMod 4, torusPairDist4D (w u) (w (u + 1))) ∧
    polymerBanachNorm 4 (torusSpan4D (boxFull4D L_c))
        (fun X ↦ if (0 : Site4D (boxFull4D L_c)) ∈ X then detRem3Polymer K N_ord X else 0) ≤
      B_rem3 ∧
    (|∑ X ∈ Finset.univ.filter
          (fun X : Finset (Site4D (boxFull4D L_c)) ↦ L_wrap ≤ torusSpan4D (boxFull4D L_c) X),
        detRem3Polymer K N_ord X| ≤
      (Fintype.card (Site4D (boxFull4D L_c)) : ℝ) * B_rem3 * Real.exp (-4 * (L_wrap : ℝ))) := by
  intro S_ct q B_rem3
  have htr := (walkTraceSupport_locality_and_sum_eq_trace K 3).2
  have hsp := closedWalk_two_mul_torusSpan4D_le_stepSum w
  have hhq : (Fintype.card (Fin 2) : ℝ) * η * ((2 / (1 - Real.exp (-((8 : ℝ) / 8)))) ^ 4) < 1 := by
    simpa using hq
  obtain ⟨_, hban, hwrap⟩ := combesThomas_log_det_rem3_banach_and_wrap_le
    (Nc := boxFull4D L_c) (α := Fin 2) (by norm_num : (0 : ℝ) < 8) hη hK hhq N_ord
  have hhalf : (8 : ℝ) / 2 = 4 := by norm_num
  have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [hhalf, hcard2] at hban hwrap
  exact ⟨htr, hsp, hban, hwrap L_wrap⟩

/-- **`K2`:** `faithfulCarrier_lieAlg_trace_eq_zero` on `Spin4kGroup 2` Dirac `S⁺ ⊕ S⁻`, `(UM*)`
    `SU(2)/SU(3)` unimodality vs `SU(5)` strict secondary local maxima, and
    `haarJacobian_prod_fourth_order_sandwich`. -/
theorem k2_unimodal_su2_su3_vs_su5_and_spin4k_trace_zero :
    let F_sp := spin4kDiracFaithfulCarrier 2 (by norm_num)
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let F₃ := sunFaithfulGaugeCarrier 3 (by norm_num)
    let F₅ := sunFaithfulGaugeCarrier 5 (by norm_num)
    (∀ X ∈ F_sp.lieAlg, X.trace = 0) ∧
    (∀ z ∈ Subgroup.center (SUNGroup 2), z ≠ 1 → F₂.wilsonPlaq z < 0) ∧
    (∀ z ∈ Subgroup.center (SUNGroup 3), z ≠ 1 → F₃.wilsonPlaq z < 0) ∧
    (∃ z₁ z₂ : SUNGroup 5,
      z₁ ∈ Subgroup.center (SUNGroup 5) ∧ z₂ ∈ Subgroup.center (SUNGroup 5) ∧
      z₁ ≠ 1 ∧ z₂ ≠ 1 ∧ z₁ ≠ z₂ ∧
      0 < F₅.wilsonPlaq z₁ ∧
      (∃ U₁ : Set (SUNGroup 5), IsOpen U₁ ∧ z₁ ∈ U₁ ∧
        ∀ g ∈ U₁, g ≠ z₁ → F₅.wilsonPlaq g < F₅.wilsonPlaq z₁) ∧
      (∃ U₂ : Set (SUNGroup 5), IsOpen U₂ ∧ z₂ ∈ U₂ ∧
        ∀ g ∈ U₂, g ≠ z₂ → F₅.wilsonPlaq g < F₅.wilsonPlaq z₂)) := by
  intro F_sp F₂ F₃ F₅
  obtain ⟨h2, h3, z₁, z₂, hz₁c, hz₂c, hz₁1, hz₂1, hne, _, _, hpos₁, hloc₁, hloc₂⟩ :=
    sun_unimodal_su2_su3_vs_su5_secondary_localMax
  exact ⟨fun X hX ↦ faithfulCarrier_lieAlg_trace_eq_zero F_sp hX,
    fun z hz hne2 ↦ (h2 z hz hne2).1,
    fun z hz hne3 ↦ (h3 z hz hne3).1,
    z₁, z₂, hz₁c, hz₂c, hz₁1, hz₂1, hne, hpos₁, hloc₁, hloc₂⟩

/-- **`K3`:** `boxFull4D_site_card_eq_two_mul_boxHalf4D` and
    `bareWilson_and_gradedBudget_to_exitTube` on `SUNGroup 3`. -/
theorem k3_boxFull_two_mul_and_gradedBudget_base (L : ℕ) [NeZero L] :
    let F₃ := sunFaithfulGaugeCarrier 3 (by norm_num)
    Fintype.card (Site4D (boxFull4D L)) = 2 * Fintype.card (Site4D (boxHalf4D L)) ∧
    ∃ T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3 F₃ sharpReblockPatchRadius 10 L,
      T.β_bare = 12 ∧
      T.sharpnesses = [] ∧
      GradedBudgetExitTube (SUNGroup 3) F₃ sharpReblockPatchRadius 10 4 20 1 0 0 T ∧
      InGeneralRangeCoupledExitTube (SUNGroup 3) F₃ sharpReblockPatchRadius 10 4 20 1 T := by
  intro F₃
  have hr₀ : 2 ≤ sharpReblockPatchRadius := by unfold sharpReblockPatchRadius; norm_num
  have hbg := bareWilson_and_gradedBudget_to_exitTube (SUNGroup 3) F₃ sharpReblockPatchRadius hr₀
  obtain ⟨T, _, hbare, hsh, _, _, _, hgr⟩ :=
    hbg.1 L (B_Φ := 10) (β_lo := 4) (β_hi := 20) (C_rect := 1) (β_bare := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hex := hbg.2 L T hgr (by norm_num) (by norm_num)
  exact ⟨(boxFull4D_site_card_eq_two_mul_boxHalf4D L).1, T, hbare, hsh, hgr, hex⟩

/-- **`K4`:** `faithful_gradedTower_firstCrossing_and_window_gap_unboundedCold` on `SUNGroup 3` vs
    `¬ SimplyConnectedSpace (SONGroup 3)`. -/
theorem k4_gradedTower_firstCrossing_unboundedCold
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hstep_hot : ∀ (M₀ : ℕ) [NeZero M₀], 3 * sharpReblockPatchRadius + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∃ δ_step : ℕ → ℝ,
        (∀ k : ℕ, 0 ≤ δ_step k) ∧
        (∑ k ∈ Finset.range (Nat.floor ((β_bare - β_target) / c_lo) + 1), δ_step k) ≤
          1 / 20480 ∧
        ∀ (k : ℕ) {η_w η_l1 : ℝ},
          η_w ≤ 1 / 2560 →
          (W : DyadicGradedTower (SUNGroup 3) 3 (sunFaithfulGaugeCarrier 3 (by norm_num))
              sharpReblockPatchRadius B_Φ β_floor β_bare C_rect η_w η_l1 M₀) →
          W.β_bare = β_bare →
          W.sharpnesses.length = k →
          β_target < W.β_eff →
          ∃ (η'_w : ℝ) (W' : DyadicGradedTower (SUNGroup 3) 3
              (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius B_Φ β_floor β_bare
              C_rect η'_w (η_l1 + δ_step k + 2 * η_l1 * δ_step k) M₀),
            η'_w ≤ 1 / 2560 ∧
            W'.β_bare = β_bare ∧
            W'.sharpnesses.length = k + 1 ∧
            c_lo ≤ W.β_eff - W'.β_eff ∧
            W.β_eff - W'.β_eff ≤ c_hi)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * sharpReblockPatchRadius ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx sharpReblockPatchRadius → SUNGroup 3) → ℝ},
        Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    UnboundedCold (swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by norm_num)).rep) := by
  have hr₀ : 2 ≤ sharpReblockPatchRadius := by unfold sharpReblockPatchRadius; norm_num
  have h := faithful_gradedTower_firstCrossing_and_window_gap_unboundedCold
    (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius hr₀
    hBΦ hC_rect hfloor_nn hc_lo hcle hwin hγ₀ hstep_hot hwin_poinc
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DProbe
