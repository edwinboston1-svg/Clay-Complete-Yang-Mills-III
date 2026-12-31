import Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

/-! Probe of `GradedDobrushinExitAndProfileStepUnboundedCold4D`: known answers.

Each example has a definite content; a changed definition or theorem of the module makes it fail. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

/-- K1: the smallness inequality holds at concrete constants (a carrier of dimension two, the
    window `[0, 1 / 200]`, no dressing), and the exit X holds there at every side from some
    side `M_min ≥ 16` on. -/
example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G 2) :
    ∃ M_min : ℕ, 16 ≤ M_min ∧
      ∀ (M₀ : ℕ) [NeZero M₀], M_min ≤ M₀ → ExitX G F 2 0 0 0 (1 / 200) M₀ := by
  have hsmall : gradedKPDobrushinAlpha ((2 : ℕ) : ℝ) (1 / 200) 0 (0 / (1 / 2 : ℝ) ^ 2) (1 / 2) ≤
      1 - 1 / 2 := by
    unfold gradedKPDobrushinAlpha
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200), abs_zero]
    norm_num
  obtain ⟨M_min, h8, _, hX⟩ :=
    exists_minSide_exitX_of_gradedDobrushin G F 2 le_rfl (B_Φ := 0) (C_rect := 0)
      (β_floor := 0) (β_target := 1 / 200) (ρ := 1 / 2) (γ₀ := 1 / 2) le_rfl le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsmall
  exact ⟨M_min, by omega, hX⟩

/-- K2: the bare record of a coupling above the window lies in the profile tube of monotone
    profiles that are non-negative at the top of the window. -/
example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (r₀ M₀ : ℕ) [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {β_floor β_target β_bare : ℝ} {Bfun Cfun : ℝ → ℝ}
    (hBmono : Monotone Bfun) (hCmono : Monotone Cfun)
    (hBwin : 0 ≤ Bfun β_target) (hCwin : 0 ≤ Cfun β_target)
    (hfloor_nn : 0 ≤ β_floor) (hfl_t : β_floor ≤ β_target) (hhot : β_target < β_bare) :
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ (Bfun β_target) M₀,
      T.β_bare = β_bare ∧ T.sharpnesses = [] ∧
      InProfileExitTube G F r₀ (Bfun β_target) β_floor β_bare Bfun Cfun T := by
  obtain ⟨T₀, _, hb, hnil, heff, _, htube⟩ :=
    bareWilson_mem_generalRangeCoupledExitTube G F r₀ M₀ hr₀ hBwin hCwin
      ((hfloor_nn.trans hfl_t).trans hhot.le) (hfl_t.trans hhot.le) le_rfl
  have hge : β_target ≤ T₀.β_eff := by
    rw [heff]
    exact hhot.le
  exact ⟨T₀, hb, hnil, profileTube_of_tube G F htube (hBmono hge) (hCmono hge)⟩

/-- K3: at constant profiles the step S of the library gives the profile step. -/
example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo : ℝ} (hBΦ : 0 ≤ B_Φ) (M₀ : ℕ) [NeZero M₀]
    (hS : StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M₀) :
    StepSP G F r₀ B_Φ β_floor β_target c_lo (fun _ ↦ B_Φ) (fun _ ↦ C_rect) M₀ := by
  intro β_bare hhot T hTb hT hgt
  obtain ⟨T', hb', hlen', hT', hlo⟩ :=
    hS hhot T hTb (tube_of_profileTube G F hr₀ hBΦ hT le_rfl le_rfl) hgt
  exact ⟨T', hb', hlen', profileTube_of_tube G F hT' le_rfl le_rfl, hlo⟩

/-- K4: at concrete constants (a carrier of dimension two), Wilson's weight at every coupling
    of the window `[0, 1 / 200]` has a cold box at every side from some side on; no hypothesis
    on the measure is taken. -/
example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G 2) :
    ∃ M_min : ℕ, ∀ (M₀ : ℕ) [NeZero M₀], M_min ≤ M₀ →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 200 → swapDefect4D G F.wilsonPlaq β M₀ ≤ 1 / 80 := by
  have hsmall : gradedKPDobrushinAlpha ((2 : ℕ) : ℝ) (1 / 200) 0 (0 / (1 / 2 : ℝ) ^ 2) (1 / 2) ≤
      1 - 1 / 2 := by
    unfold gradedKPDobrushinAlpha
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200), abs_zero]
    norm_num
  obtain ⟨M_min, _, _, hcold⟩ :=
    exists_minSide_coldBox_of_windowRecord G F 2 le_rfl (B_Φ := 0) (C_rect := 0)
      (β_floor := 0) (β_target := 1 / 200) (ρ := 1 / 2) (γ₀ := 1 / 2) le_rfl le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsmall
  refine ⟨M_min, fun M₀ _ hM β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨T₀, _, hb, hnil, _, _, htube⟩ :=
    bareWilson_mem_generalRangeCoupledExitTube G F 2 M₀ le_rfl (le_refl (0 : ℝ))
      (le_refl (0 : ℝ)) hβ0 hβ0 hβ1
  have h := hcold M₀ hM T₀ htube
  rw [hb, hnil] at h
  simpa using h
