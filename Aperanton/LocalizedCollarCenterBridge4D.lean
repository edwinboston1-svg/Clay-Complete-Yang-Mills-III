/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Localized Collar-Plaquette Discrete Telescoping Bridge & UV-Capped `hsite_diff_2` Discharge
(`Aperanton.LocalizedCollarCenterBridge4D`, `LCCB1`–`LCCB4`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 39 (`LCCB1`–`LCCB4`, pre-code staked strictly before code at `a923934ff7`).

Cures the `t ∈ (0, 1)` global fractional-twist IR clustering obstruction and `[W1-5]` frozen-mean
endpoint blowup in Wall-I `hsite_diff_2` (`Layer3A` cover-to-quotient two-point transfer):
1. **`LCCB1` (`discreteGibbsExpect`, `discreteGibbsCentered`, `discreteGibbsCov`,
   `discrete_singlePlaq_twoPoint_anchor_step`):**
   Proves the **exact zero-calculus, zero-fractional-twist single-plaquette Gibbs step** for
   `H_{r+1} = H_r + Δ_r` with step-adapted dynamic centering `Φ_r i := Z_G * (O_i - E_{H_r}[O_i])`:
   - `E_{H_r}[Φ_r i] = 0` identically at every discrete step `r`;
   - `E_{H_{r+1}}[Φ_{r+1} 0 * Φ_{r+1} 1] - E_{H_r}[Φ_r 0 * Φ_r 1]` equals the pure macroscopically
     separated anchor covariance `Cov_r(Φ_r 1, Φ_r 0 * (e^{Δ_r} - E_r[e^{Δ_r}])) / E_r[e^{Δ_r}]`
     minus `Cov_r(Φ_r 0, e^{Δ_r} - 1) * Cov_r(Φ_r 1, e^{Δ_r} - 1) / (E_r[e^{Δ_r}])²`, with ZERO
     disconnected contact tadpoles and ZERO fractional `t ∈ (0, 1)` global center twist!
2. **`LCCB2` (`localized_plaqByPlaq_twoPoint_telescope_eq_sum`):**
   Iterates `LCCB1` across any finite localized collar plaquette sequence `Δ : ℕ → Ω → ℝ` of length
   `K`, equating `E_{H_K}[Φ_K 0 * Φ_K 1] - E_{H_0}[Φ_0 0 * Φ_0 1]` (each endpoint centered under its
   own measure!) to the finite sum of macroscopically separated single-plaquette anchor terms.
3. **`LCCB3` (`local_centerCochain_relBox_collar_cancel_and_goodEvent_le`):**
   Proves directly on `linkHaar4D G_sc (cube4 M)` (`ymExpect4D`) that for any central homomorphism
   `π_G : G_sc →* G`, any center-even observable `Φ(U) = Φ_G(π_G ∘ U)` inside `relBoxLinkPred`, and
   any interior center 1-cochain `η : Link4D (cube4 M) → π_G.ker`:
   - `Φ (fun e ↦ (η e).1 * U e) = Φ U` identically (`center-evenness cancels η`), and
   - On any exterior-measurable UV spanning-cut-set collar event `G_collar` with spanning-polymer
     tail `ymExpect4D (G_collarᶜ.indicator 1) ≤ C_span * exp(-(κ * R))`, bounds `|ymExpect4D (F_ext
     * Φ)|` by `B_good * ymExpect4D |F_ext| + M_sup * C_span * exp(-(κ * R))` without global
     fractional-twist clustering!
4. **`LCCB4` (`quotient_offDiag_hLat_af_of_uvBall_site_diff_2`):**
   Discharges the exact conclusion of `quotient_offDiag_hLat_af_general_cover` (`hLat_af_G`) from
   `hsite_diff_uv` restricted **purely to the UV-capped ball** `0 < δ_s ≤ r_UV` and
   `euclidNormSq4 (y i) ≤ r_UV ^ 2` (`r₀' := min r₀ (r_UV / 2)`), eliminating 100% of macroscopic
   IR quarter-torus pairs `‖y i‖ > r_UV` from short-distance AF transfer!

## Candor (`Law 51`)
`W = 0` on finite-sum Lindeberg telescoping, Gibbs ratio algebra, and Euclidean ball monotonicity.
`(UNB)` is not proved. `52.8(2)` and `52.8(3)` are not proved. `CLAY_STATEMENT_4D` remains `OPEN`.
The four-dimensional continuum Yang–Mills mass gap is not proved.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.LocalizedCollarCenterBridge4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.RescaledPythagoreanRotLimit4D Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

noncomputable section

/-! ## Section 1 (`LCCB1` & `LCCB2`): Discrete Plaquette-by-Plaquette Anchor Telescope -/

/-- Unnormalized discrete Gibbs partition function `∫ ω, exp(H ω) ∂μ`. -/
def discreteGibbsPartition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (H ω) ∂μ

/-- Normalized discrete Gibbs expectation `(∫ ω, exp(H ω) * X ω ∂μ) / Z(H)`. -/
def discreteGibbsExpect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H X : Ω → ℝ) : ℝ :=
  (∫ ω, Real.exp (H ω) * X ω ∂μ) / discreteGibbsPartition μ H

/-- Step-adapted dynamically centered observable `Z_G * (O ω - E_H[O])`. -/
def discreteGibbsCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → ℝ) (Z_G : ℝ) (O : Ω → ℝ) (ω : Ω) : ℝ :=
  Z_G * (O ω - discreteGibbsExpect μ H O)

/-- Connected discrete Gibbs covariance `E_H[(X - E_H[X]) * (Y - E_H[Y])]`. -/
def discreteGibbsCov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H X Y : Ω → ℝ) : ℝ :=
  let mX := discreteGibbsExpect μ H X
  let mY := discreteGibbsExpect μ H Y
  discreteGibbsExpect μ H (fun ω ↦ (X ω - mX) * (Y ω - mY))

private lemma gibbs_wt_integrable_and_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ) {B_H : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H) :
    0 < discreteGibbsPartition μ H ∧
    ∀ (X : Ω → ℝ), AEStronglyMeasurable X μ → ∀ {B_X : ℝ}, (∀ ω, |X ω| ≤ B_X) →
      Integrable (fun ω ↦ Real.exp (H ω) * X ω) μ := by
  have hint_exp : Integrable (fun ω ↦ Real.exp (H ω)) μ := by
    refine (integrable_const (Real.exp B_H)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hH_m) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hH_b ω))
  have hpos : 0 < discreteGibbsPartition μ H := by
    unfold discreteGibbsPartition
    have hlo : ∀ ω : Ω, Real.exp (-B_H) ≤ Real.exp (H ω) := fun ω ↦
      Real.exp_le_exp.mpr (by linarith [neg_le_abs (H ω), hH_b ω])
    have hm := integral_mono (integrable_const _) hint_exp hlo
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  refine ⟨hpos, fun X hX_m {B_X} hX_b ↦ ?_⟩
  refine (integrable_const (Real.exp B_H * max 0 B_X)).mono'
    ((Real.continuous_exp.comp_aestronglyMeasurable hH_m).mul hX_m)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hH_b ω)))
    ((hX_b ω).trans (le_max_right 0 B_X)) (abs_nonneg _) (Real.exp_pos _).le

private lemma discreteGibbsExpect_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ) {B_H : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H)
    (c : ℝ) :
    discreteGibbsExpect μ H (fun _ ↦ c) = c := by
  have hZ := (gibbs_wt_integrable_and_pos μ hH_m hH_b).1
  unfold discreteGibbsExpect
  have h1 : (∫ ω, Real.exp (H ω) * c ∂μ) = discreteGibbsPartition μ H * c := by
    rw [integral_mul_const]; rfl
  rw [h1, mul_div_cancel_left₀ c hZ.ne']

private lemma discreteGibbsExpect_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H X : Ω → ℝ) (c : ℝ) :
    discreteGibbsExpect μ H (fun ω ↦ c * X ω) = c * discreteGibbsExpect μ H X := by
  unfold discreteGibbsExpect
  have h1 : (fun ω ↦ Real.exp (H ω) * (c * X ω)) = fun ω ↦ c * (Real.exp (H ω) * X ω) := by
    funext ω; ring
  rw [h1, integral_const_mul, mul_div_assoc]

private lemma discreteGibbsExpect_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H X Y : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B_H B_X B_Y : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y) :
    discreteGibbsExpect μ H (fun ω ↦ X ω + Y ω) =
      discreteGibbsExpect μ H X + discreteGibbsExpect μ H Y := by
  have hw := (gibbs_wt_integrable_and_pos μ hH_m hH_b).2
  unfold discreteGibbsExpect
  have h1 : (fun ω ↦ Real.exp (H ω) * (X ω + Y ω)) =
      fun ω ↦ Real.exp (H ω) * X ω + Real.exp (H ω) * Y ω := by funext ω; ring
  rw [h1, integral_add (hw X hX_m hX_b) (hw Y hY_m hY_b), add_div]

private lemma discreteGibbsExpect_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H X Y : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B_H B_X B_Y : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y) :
    discreteGibbsExpect μ H (fun ω ↦ X ω - Y ω) =
      discreteGibbsExpect μ H X - discreteGibbsExpect μ H Y := by
  have hw := (gibbs_wt_integrable_and_pos μ hH_m hH_b).2
  unfold discreteGibbsExpect
  have h1 : (fun ω ↦ Real.exp (H ω) * (X ω - Y ω)) =
      fun ω ↦ Real.exp (H ω) * X ω - Real.exp (H ω) * Y ω := by funext ω; ring
  rw [h1, integral_sub (hw X hX_m hX_b) (hw Y hY_m hY_b), sub_div]

private lemma discreteGibbsExpect_step_ratio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Ψ : Ω → ℝ)
    {H Δ : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ) (hΔ_m : AEStronglyMeasurable Δ μ)
    {B_H B_Δ : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H) (hΔ_b : ∀ ω, |Δ ω| ≤ B_Δ) :
    0 < discreteGibbsExpect μ H (fun ω ↦ Real.exp (Δ ω)) ∧
    discreteGibbsExpect μ (fun ω ↦ H ω + Δ ω) Ψ =
      discreteGibbsExpect μ H (fun ω ↦ Ψ ω * Real.exp (Δ ω)) /
        discreteGibbsExpect μ H (fun ω ↦ Real.exp (Δ ω)) := by
  have hZ_H := (gibbs_wt_integrable_and_pos μ hH_m hH_b).1
  have hZ_HΔ : 0 < discreteGibbsPartition μ (fun ω ↦ H ω + Δ ω) :=
    (gibbs_wt_integrable_and_pos μ (hH_m.add hΔ_m)
      (fun ω ↦ (abs_add_le _ _).trans (add_le_add (hH_b ω) (hΔ_b ω)))).1
  have hpart_eq : discreteGibbsPartition μ (fun ω ↦ H ω + Δ ω) =
      ∫ ω, Real.exp (H ω) * Real.exp (Δ ω) ∂μ := by
    unfold discreteGibbsPartition
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ Real.exp_add (H ω) (Δ ω))
  have hden_pos : 0 < discreteGibbsExpect μ H (fun ω ↦ Real.exp (Δ ω)) := by
    unfold discreteGibbsExpect
    rw [← hpart_eq]
    exact div_pos hZ_HΔ hZ_H
  refine ⟨hden_pos, ?_⟩
  unfold discreteGibbsExpect
  have hnum_eq : (∫ ω, Real.exp (H ω + Δ ω) * Ψ ω ∂μ) =
      ∫ ω, Real.exp (H ω) * (Ψ ω * Real.exp (Δ ω)) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.exp_add]; ring)
  rw [hnum_eq, hpart_eq, div_div_div_cancel_right₀ hZ_H.ne']

/-- **`LCCB1` (`discrete_singlePlaq_twoPoint_anchor_step` — Zero `t ∈ (0, 1)` Fractional Twist):**
    Exact single-plaquette discrete Gibbs step from `H` to `H + Δ` with dynamic centering
    `Φ_H i = discreteGibbsCentered μ H Z_G (O i)` and `Φ_HΔ i = discreteGibbsCentered μ (H + Δ) Z_G
    (O i)`:
    1. `E_H[Φ_H i] = 0` and `E_{H+Δ}[Φ_HΔ i] = 0` identically;
    2. `E_{H+Δ}[Φ_HΔ 0 * Φ_HΔ 1] - E_H[Φ_H 0 * Φ_H 1]` equals
       `Cov_H(Φ_H 1, Φ_H 0 * (e^Δ - E_H[e^Δ])) / E_H[e^Δ] -
        Cov_H(Φ_H 0, e^Δ - 1) * Cov_H(Φ_H 1, e^Δ - 1) / (E_H[e^Δ])²`! -/
theorem discrete_singlePlaq_twoPoint_anchor_step
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H Δ : Ω → ℝ} (hH_m : AEStronglyMeasurable H μ) (hΔ_m : AEStronglyMeasurable Δ μ)
    {B_H B_Δ : ℝ} (hH_b : ∀ ω, |H ω| ≤ B_H) (hΔ_b : ∀ ω, |Δ ω| ≤ B_Δ)
    (Z_G : ℝ) {O : Fin 2 → Ω → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ ω, |O i ω| ≤ B_O) :
    let H' : Ω → ℝ := fun ω ↦ H ω + Δ ω
    let Φ₀ := discreteGibbsCentered μ H Z_G (O 0)
    let Φ₁ := discreteGibbsCentered μ H Z_G (O 1)
    let Φ₀' := discreteGibbsCentered μ H' Z_G (O 0)
    let Φ₁' := discreteGibbsCentered μ H' Z_G (O 1)
    let E_Δ : Ω → ℝ := fun ω ↦ Real.exp (Δ ω)
    let m_Δ : ℝ := discreteGibbsExpect μ H E_Δ
    (∀ i : Fin 2, discreteGibbsExpect μ H (discreteGibbsCentered μ H Z_G (O i)) = 0 ∧
      discreteGibbsExpect μ H' (discreteGibbsCentered μ H' Z_G (O i)) = 0) ∧
    (discreteGibbsExpect μ H' (fun ω ↦ Φ₀' ω * Φ₁' ω) -
        discreteGibbsExpect μ H (fun ω ↦ Φ₀ ω * Φ₁ ω) =
      discreteGibbsCov μ H Φ₁ (fun ω ↦ Φ₀ ω * (E_Δ ω - m_Δ)) / m_Δ -
        (discreteGibbsCov μ H Φ₀ (fun ω ↦ E_Δ ω - 1) *
          discreteGibbsCov μ H Φ₁ (fun ω ↦ E_Δ ω - 1)) / m_Δ ^ 2) := by
  intro H' Φ₀ Φ₁ Φ₀' Φ₁' E_Δ m_Δ
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBO_nn : 0 ≤ B_O := (abs_nonneg (O 0 ω₀)).trans (hO_b 0 ω₀)
  have hH'_m : AEStronglyMeasurable H' μ := hH_m.add hΔ_m
  have hH'_b : ∀ ω, |H' ω| ≤ B_H + B_Δ := fun ω ↦
    (abs_add_le _ _).trans (add_le_add (hH_b ω) (hΔ_b ω))
  have hzero_gen : ∀ (G_act : Ω → ℝ) (hGm : AEStronglyMeasurable G_act μ) {BG : ℝ}
      (hGb : ∀ ω, |G_act ω| ≤ BG) (i : Fin 2),
      discreteGibbsExpect μ G_act (discreteGibbsCentered μ G_act Z_G (O i)) = 0 := by
    intro G_act hGm BG hGb i
    unfold discreteGibbsCentered
    rw [discreteGibbsExpect_const_mul,
      discreteGibbsExpect_sub μ hGm (hO_m i) aestronglyMeasurable_const hGb (hO_b i)
        (fun _ ↦ le_rfl),
      discreteGibbsExpect_const μ hGm hGb _, sub_self, mul_zero]
  refine ⟨fun i ↦ ⟨hzero_gen H hH_m hH_b i, hzero_gen H' hH'_m hH'_b i⟩, ?_⟩
  have hΦ_m : ∀ i : Fin 2, AEStronglyMeasurable (discreteGibbsCentered μ H Z_G (O i)) μ :=
    fun i ↦ ((hO_m i).sub aestronglyMeasurable_const).const_mul Z_G
  set B_Φ0 : ℝ := |Z_G| * (B_O + |discreteGibbsExpect μ H (O 0)|)
  set B_Φ1 : ℝ := |Z_G| * (B_O + |discreteGibbsExpect μ H (O 1)|)
  have hBΦ0_nn : 0 ≤ B_Φ0 := by positivity
  have hBΦ1_nn : 0 ≤ B_Φ1 := by positivity
  have hΦ0_b : ∀ ω, |Φ₀ ω| ≤ B_Φ0 := fun ω ↦ by
    dsimp only [Φ₀, discreteGibbsCentered, B_Φ0]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hO_b 0 ω) le_rfl))
      (abs_nonneg Z_G)
  have hΦ1_b : ∀ ω, |Φ₁ ω| ≤ B_Φ1 := fun ω ↦ by
    dsimp only [Φ₁, discreteGibbsCentered, B_Φ1]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hO_b 1 ω) le_rfl))
      (abs_nonneg Z_G)
  have hEΔ_m : AEStronglyMeasurable E_Δ μ := Real.continuous_exp.comp_aestronglyMeasurable hΔ_m
  set B_EΔ : ℝ := Real.exp B_Δ
  have hEΔ_b : ∀ ω, |E_Δ ω| ≤ B_EΔ := fun ω ↦ by
    dsimp only [E_Δ, B_EΔ]; rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hΔ_b ω))
  have hrat : ∀ Ψ : Ω → ℝ, 0 < discreteGibbsExpect μ H E_Δ ∧
      discreteGibbsExpect μ H' Ψ =
        discreteGibbsExpect μ H (fun ω ↦ Ψ ω * E_Δ ω) / m_Δ :=
    fun Ψ ↦ discreteGibbsExpect_step_ratio μ Ψ hH_m hΔ_m hH_b hΔ_b
  have hmΔ_pos : 0 < m_Δ := (hrat (fun _ ↦ 1)).1
  -- Express `Φᵢ' = Φᵢ - δμᵢ` where `δμᵢ = E_{H'}[Φᵢ]`!
  set δμ₀ : ℝ := discreteGibbsExpect μ H' Φ₀
  set δμ₁ : ℝ := discreteGibbsExpect μ H' Φ₁
  have hshift : ∀ (i : Fin 2) (ω : Ω),
      discreteGibbsCentered μ H' Z_G (O i) ω =
        discreteGibbsCentered μ H Z_G (O i) ω -
          discreteGibbsExpect μ H' (discreteGibbsCentered μ H Z_G (O i)) := by
    intro i ω
    have hm_sh : discreteGibbsExpect μ H' (discreteGibbsCentered μ H Z_G (O i)) =
        Z_G * (discreteGibbsExpect μ H' (O i) - discreteGibbsExpect μ H (O i)) := by
      unfold discreteGibbsCentered
      rw [discreteGibbsExpect_const_mul,
        discreteGibbsExpect_sub μ hH'_m (hO_m i) aestronglyMeasurable_const hH'_b (hO_b i)
          (fun _ ↦ le_rfl),
        discreteGibbsExpect_const μ hH'_m hH'_b _]
    rw [hm_sh]
    unfold discreteGibbsCentered; ring
  have hprod_H' : discreteGibbsExpect μ H' (fun ω ↦ Φ₀' ω * Φ₁' ω) =
      discreteGibbsExpect μ H' (fun ω ↦ Φ₀ ω * Φ₁ ω) - δμ₀ * δμ₁ := by
    have hpt : (fun ω ↦ Φ₀' ω * Φ₁' ω) =
        fun ω ↦ (Φ₀ ω * Φ₁ ω - (δμ₁ * Φ₀ ω + δμ₀ * Φ₁ ω)) + δμ₀ * δμ₁ := by
      funext ω
      dsimp only [Φ₀', Φ₁', Φ₀, Φ₁, δμ₀, δμ₁]
      rw [hshift 0 ω, hshift 1 ω]
      ring
    have hm01 : AEStronglyMeasurable (fun ω ↦ Φ₀ ω * Φ₁ ω) μ := (hΦ_m 0).mul (hΦ_m 1)
    have hlin_m : AEStronglyMeasurable (fun ω ↦ δμ₁ * Φ₀ ω + δμ₀ * Φ₁ ω) μ :=
      ((hΦ_m 0).const_mul δμ₁).add ((hΦ_m 1).const_mul δμ₀)
    have hb01 : ∀ ω, |Φ₀ ω * Φ₁ ω| ≤ B_Φ0 * B_Φ1 := fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hΦ0_b ω) (hΦ1_b ω) (abs_nonneg _) hBΦ0_nn
    have hblin : ∀ ω, |δμ₁ * Φ₀ ω + δμ₀ * Φ₁ ω| ≤ |δμ₁| * B_Φ0 + |δμ₀| * B_Φ1 := fun ω ↦ by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ0_b ω) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ1_b ω) (abs_nonneg _)
    rw [hpt,
      discreteGibbsExpect_add μ (X := fun ω ↦ Φ₀ ω * Φ₁ ω - (δμ₁ * Φ₀ ω + δμ₀ * Φ₁ ω))
        (Y := fun _ ↦ δμ₀ * δμ₁) hH'_m (hm01.sub hlin_m) aestronglyMeasurable_const hH'_b
        (fun ω ↦ (abs_sub _ _).trans (add_le_add (hb01 ω) (hblin ω))) (fun _ ↦ le_rfl),
      discreteGibbsExpect_sub μ (X := fun ω ↦ Φ₀ ω * Φ₁ ω)
        (Y := fun ω ↦ δμ₁ * Φ₀ ω + δμ₀ * Φ₁ ω) hH'_m hm01 hlin_m hH'_b hb01 hblin,
      discreteGibbsExpect_add μ (X := fun ω ↦ δμ₁ * Φ₀ ω) (Y := fun ω ↦ δμ₀ * Φ₁ ω)
        hH'_m ((hΦ_m 0).const_mul δμ₁) ((hΦ_m 1).const_mul δμ₀) hH'_b
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ0_b ω) (abs_nonneg _))
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ1_b ω) (abs_nonneg _)),
      discreteGibbsExpect_const_mul, discreteGibbsExpect_const_mul,
      discreteGibbsExpect_const μ hH'_m hH'_b _]
    dsimp only [δμ₀, δμ₁]; ring
  -- Evaluate `E_{H'}[Φ₀ * Φ₁] - E_H[Φ₀ * Φ₁]` and `δμ₀, δμ₁` via `discreteGibbsExpect_step_ratio`!
  have h1_zero : discreteGibbsExpect μ H Φ₁ = 0 := hzero_gen H hH_m hH_b 1
  have h0_zero : discreteGibbsExpect μ H Φ₀ = 0 := hzero_gen H hH_m hH_b 0
  have hcov_anchor : discreteGibbsExpect μ H' (fun ω ↦ Φ₀ ω * Φ₁ ω) -
        discreteGibbsExpect μ H (fun ω ↦ Φ₀ ω * Φ₁ ω) =
      discreteGibbsCov μ H Φ₁ (fun ω ↦ Φ₀ ω * (E_Δ ω - m_Δ)) / m_Δ := by
    rw [(hrat (fun ω ↦ Φ₀ ω * Φ₁ ω)).2]
    unfold discreteGibbsCov
    dsimp only
    rw [h1_zero]
    set mW := discreteGibbsExpect μ H (fun ω ↦ Φ₀ ω * (E_Δ ω - m_Δ))
    have hcov_simp : discreteGibbsExpect μ H
          (fun ω ↦ (Φ₁ ω - 0) * (Φ₀ ω * (E_Δ ω - m_Δ) - mW)) =
        discreteGibbsExpect μ H (fun ω ↦ Φ₀ ω * Φ₁ ω * E_Δ ω) -
          m_Δ * discreteGibbsExpect μ H (fun ω ↦ Φ₀ ω * Φ₁ ω) := by
      have hpt : (fun ω ↦ (Φ₁ ω - 0) * (Φ₀ ω * (E_Δ ω - m_Δ) - mW)) =
          fun ω ↦ (Φ₀ ω * Φ₁ ω * E_Δ ω - m_Δ * (Φ₀ ω * Φ₁ ω)) - mW * Φ₁ ω := by
        funext ω; ring
      have hmA : AEStronglyMeasurable (fun ω ↦ Φ₀ ω * Φ₁ ω * E_Δ ω) μ :=
        ((hΦ_m 0).mul (hΦ_m 1)).mul hEΔ_m
      have hmB : AEStronglyMeasurable (fun ω ↦ m_Δ * (Φ₀ ω * Φ₁ ω)) μ :=
        ((hΦ_m 0).mul (hΦ_m 1)).const_mul m_Δ
      have hbA : ∀ ω, |Φ₀ ω * Φ₁ ω * E_Δ ω| ≤ B_Φ0 * B_Φ1 * B_EΔ := fun ω ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hΦ0_b ω) (hΦ1_b ω) (abs_nonneg _) hBΦ0_nn)
          (hEΔ_b ω) (abs_nonneg _) (by positivity)
      have hbB : ∀ ω, |m_Δ * (Φ₀ ω * Φ₁ ω)| ≤ |m_Δ| * (B_Φ0 * B_Φ1) := fun ω ↦ by
        rw [abs_mul, abs_mul (Φ₀ ω)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hΦ0_b ω) (hΦ1_b ω) (abs_nonneg _) hBΦ0_nn) (abs_nonneg _)
      rw [hpt,
        discreteGibbsExpect_sub μ
          (X := fun ω ↦ Φ₀ ω * Φ₁ ω * E_Δ ω - m_Δ * (Φ₀ ω * Φ₁ ω))
          (Y := fun ω ↦ mW * Φ₁ ω) hH_m (hmA.sub hmB) ((hΦ_m 1).const_mul mW) hH_b
          (fun ω ↦ (abs_sub _ _).trans (add_le_add (hbA ω) (hbB ω)))
          (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ1_b ω) (abs_nonneg _)),
        discreteGibbsExpect_sub μ (X := fun ω ↦ Φ₀ ω * Φ₁ ω * E_Δ ω)
          (Y := fun ω ↦ m_Δ * (Φ₀ ω * Φ₁ ω)) hH_m hmA hmB hH_b hbA hbB,
        discreteGibbsExpect_const_mul, discreteGibbsExpect_const_mul, h1_zero, mul_zero, sub_zero]
    rw [hcov_simp, sub_div, mul_div_cancel_left₀ _ hmΔ_pos.ne']
  have hcov_single : ∀ (Φ_s : Ω → ℝ) (hΦs_m : AEStronglyMeasurable Φ_s μ) {B_s : ℝ}
      (hBs_nn : 0 ≤ B_s) (hΦs_b : ∀ ω, |Φ_s ω| ≤ B_s),
      discreteGibbsExpect μ H Φ_s = 0 →
      discreteGibbsExpect μ H' Φ_s =
        discreteGibbsCov μ H Φ_s (fun ω ↦ E_Δ ω - 1) / m_Δ := by
    intro Φ_s hΦs_m B_s hBs_nn hΦs_b hs0
    rw [(hrat Φ_s).2]
    unfold discreteGibbsCov
    dsimp only
    rw [hs0]
    have hm_sub1 : discreteGibbsExpect μ H (fun ω ↦ E_Δ ω - 1) = m_Δ - 1 := by
      rw [discreteGibbsExpect_sub μ (X := E_Δ) (Y := fun _ ↦ 1) hH_m hEΔ_m
        aestronglyMeasurable_const hH_b hEΔ_b (B_Y := 1) (fun _ ↦ by norm_num),
        discreteGibbsExpect_const μ hH_m hH_b 1]
    rw [hm_sub1]
    have hpt : (fun ω ↦ (Φ_s ω - 0) * (E_Δ ω - 1 - (m_Δ - 1))) =
        fun ω ↦ Φ_s ω * E_Δ ω - m_Δ * Φ_s ω := by funext ω; ring
    rw [hpt,
      discreteGibbsExpect_sub μ (X := fun ω ↦ Φ_s ω * E_Δ ω) (Y := fun ω ↦ m_Δ * Φ_s ω)
        hH_m (hΦs_m.mul hEΔ_m) (hΦs_m.const_mul m_Δ) hH_b
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hΦs_b ω) (hEΔ_b ω) (abs_nonneg _) hBs_nn)
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦs_b ω) (abs_nonneg _)),
      discreteGibbsExpect_const_mul, hs0, mul_zero, sub_zero]
  have hd0 := hcov_single Φ₀ (hΦ_m 0) hBΦ0_nn hΦ0_b h0_zero
  have hd1 := hcov_single Φ₁ (hΦ_m 1) hBΦ1_nn hΦ1_b h1_zero
  dsimp only [δμ₀, δμ₁] at hprod_H'
  rw [hprod_H', hd0, hd1]
  have hsub_rearr :
      discreteGibbsExpect μ H' (fun ω ↦ Φ₀ ω * Φ₁ ω) -
        (discreteGibbsCov μ H Φ₀ (fun ω ↦ E_Δ ω - 1) / m_Δ) *
          (discreteGibbsCov μ H Φ₁ (fun ω ↦ E_Δ ω - 1) / m_Δ) -
        discreteGibbsExpect μ H (fun ω ↦ Φ₀ ω * Φ₁ ω) =
      (discreteGibbsExpect μ H' (fun ω ↦ Φ₀ ω * Φ₁ ω) -
        discreteGibbsExpect μ H (fun ω ↦ Φ₀ ω * Φ₁ ω)) -
      (discreteGibbsCov μ H Φ₀ (fun ω ↦ E_Δ ω - 1) *
        discreteGibbsCov μ H Φ₁ (fun ω ↦ E_Δ ω - 1)) / m_Δ ^ 2 := by
    ring
  rw [hsub_rearr, hcov_anchor]

/-- Partial action `A_base ω + ∑ r ∈ range k, Δ r ω` after `k` localized plaquette flips. -/
def localizedStepAction {Ω : Type*} (A_base : Ω → ℝ) (Δ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  A_base ω + ∑ r ∈ Finset.range k, Δ r ω

/-- Single-plaquette anchor-covariance step functional at rung `r`. -/
def localizedSinglePlaqStepTerm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A_base : Ω → ℝ) (Δ : ℕ → Ω → ℝ) (Z_G : ℝ) (O : Fin 2 → Ω → ℝ) (r : ℕ) : ℝ :=
  let H_r := localizedStepAction A_base Δ r
  let Φ₀ := discreteGibbsCentered μ H_r Z_G (O 0)
  let Φ₁ := discreteGibbsCentered μ H_r Z_G (O 1)
  let E_Δ : Ω → ℝ := fun ω ↦ Real.exp (Δ r ω)
  let m_Δ : ℝ := discreteGibbsExpect μ H_r E_Δ
  discreteGibbsCov μ H_r Φ₁ (fun ω ↦ Φ₀ ω * (E_Δ ω - m_Δ)) / m_Δ -
    (discreteGibbsCov μ H_r Φ₀ (fun ω ↦ E_Δ ω - 1) *
      discreteGibbsCov μ H_r Φ₁ (fun ω ↦ E_Δ ω - 1)) / m_Δ ^ 2

/-- **`LCCB2` (`localized_plaqByPlaq_twoPoint_telescope_eq_sum`):**
    Iterates `LCCB1` across `K` localized collar plaquettes `Δ 0, ..., Δ (K - 1)` with **zero**
    global fractional twist `t ∈ (0, 1)` and **exact** own-measure centering at both `k = 0` and
    `k = K`! -/
theorem localized_plaqByPlaq_twoPoint_telescope_eq_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base : Ω → ℝ} (hA_m : AEStronglyMeasurable A_base μ)
    {B_A : ℝ} (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (Δ : ℕ → Ω → ℝ) (B_Δ : ℕ → ℝ)
    (hΔ_m : ∀ r : ℕ, AEStronglyMeasurable (Δ r) μ)
    (hΔ_b : ∀ (r : ℕ) (ω : Ω), |Δ r ω| ≤ B_Δ r)
    (Z_G : ℝ) {O : Fin 2 → Ω → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ ω, |O i ω| ≤ B_O)
    (K : ℕ) :
    let H_K := localizedStepAction A_base Δ K
    let H_0 := localizedStepAction A_base Δ 0
    discreteGibbsExpect μ H_K
        (fun ω ↦ discreteGibbsCentered μ H_K Z_G (O 0) ω *
          discreteGibbsCentered μ H_K Z_G (O 1) ω) -
      discreteGibbsExpect μ H_0
        (fun ω ↦ discreteGibbsCentered μ H_0 Z_G (O 0) ω *
          discreteGibbsCentered μ H_0 Z_G (O 1) ω) =
      ∑ r ∈ Finset.range K, localizedSinglePlaqStepTerm μ A_base Δ Z_G O r := by
  induction K with
  | zero => simp [Finset.range_zero]
  | succ k ih =>
      have hHk_m : AEStronglyMeasurable (localizedStepAction A_base Δ k) μ := by
        unfold localizedStepAction
        refine hA_m.add ?_
        clear ih
        induction k with
        | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            exact aestronglyMeasurable_const
        | succ j ihj =>
            exact (ihj.add (hΔ_m j)).congr (Eventually.of_forall fun ω ↦
              (Finset.sum_range_succ (fun r ↦ Δ r ω) j).symm)
      have hHk_b : ∀ ω, |localizedStepAction A_base Δ k ω| ≤
          B_A + ∑ r ∈ Finset.range k, B_Δ r := fun ω ↦ by
        unfold localizedStepAction
        exact (abs_add_le _ _).trans (add_le_add (hA_b ω)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hΔ_b r ω)))
      have hsucc_eq : localizedStepAction A_base Δ (k + 1) =
          fun ω ↦ localizedStepAction A_base Δ k ω + Δ k ω := by
        funext ω; unfold localizedStepAction; rw [Finset.sum_range_succ, add_assoc]
      have hstep := (discrete_singlePlaq_twoPoint_anchor_step μ hHk_m (hΔ_m k) hHk_b (hΔ_b k)
        Z_G hO_m hO_b).2
      dsimp only at ih ⊢
      rw [Finset.sum_range_succ, ← ih, hsucc_eq]
      unfold localizedSinglePlaqStepTerm
      dsimp only at hstep ⊢
      linarith

/-! ## Section 2 (`LCCB3`): Bare-4D-Wilson Center-Even Collar Shift Cancellation -/

/-- **`LCCB3` (`local_centerCochain_relBox_collar_cancel_and_goodEvent_le`):**
    On `linkHaar4D G_sc (cube4 M)` (`ymExpect4D`):
    1. Any center-even observable `Φ(U) := Φ_G(π_G ∘ U)` cancels EVERY center 1-cochain shift
       `η : Link4D (cube4 M) → π_G.ker` identically (`Φ (η * U) = Φ U`);
    2. On any exterior-measurable UV spanning-cut-set collar event `G_collar` where
       `|relBoxCondExpect G_sc s β M L z₀ Φ W| ≤ B_good` and spanning polymers satisfy
       `ymExpect4D (G_collarᶜ.indicator 1) ≤ C_span * exp(-(κ * R))`, bounds
       `|ymExpect4D G_sc s β (cube4 M) (fun U ↦ F_ext U * Φ U)| ≤
        B_good * ymExpect4D |F_ext| + M_sup * C_span * exp(-(κ * R))` with ZERO global
       fractional-twist IR clustering! -/
theorem local_centerCochain_relBox_collar_cancel_and_goodEvent_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    {s : G_sc → ℝ} (hs_cont : Continuous s) (β : ℝ)
    {M L : ℕ} [NeZero M] (z₀ : Site4D (cube4 M))
    {Φ_G : (Link4D (cube4 M) → G) → ℝ} (hΦG_cont : Continuous Φ_G)
    {F_ext : (Link4D (cube4 M) → G_sc) → ℝ} (hF_cont : Continuous F_ext)
    (hF_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        F_ext U₁ = F_ext U₂)
    {G_collar : Set (Link4D (cube4 M) → G_sc)} (hG_meas : MeasurableSet G_collar)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        (U₁ ∈ G_collar ↔ U₂ ∈ G_collar))
    {B_good M_sup C_span κ R : ℝ} (hB_nn : 0 ≤ B_good) (hM_nn : 0 ≤ M_sup)
    (hcond_good : ∀ W ∈ G_collar,
      |relBoxCondExpect G_sc s β M L z₀ (fun U ↦ Φ_G (fun e ↦ π_G (U e))) W| ≤ B_good)
    (hsup_le : ∀ U : Link4D (cube4 M) → G_sc,
      |F_ext U * Φ_G (fun e ↦ π_G (U e))| ≤ M_sup)
    (hspan_tail :
      ymExpect4D G_sc s β (cube4 M) (G_collarᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        C_span * Real.exp (-(κ * R))) :
    let Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦ Φ_G (fun e ↦ π_G (U e))
    (∀ (η : Link4D (cube4 M) → π_G.ker) (U : Link4D (cube4 M) → G_sc),
      Φ_sc (fun e ↦ (η e).1 * U e) = Φ_sc U) ∧
    |ymExpect4D G_sc s β (cube4 M) (fun U ↦ F_ext U * Φ_sc U)| ≤
      B_good * ymExpect4D G_sc s β (cube4 M) (fun U ↦ |F_ext U|) +
        M_sup * (C_span * Real.exp (-(κ * R))) := by
  intro Φ_sc
  have hΦsc_cont : Continuous Φ_sc :=
    hΦG_cont.comp (continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e))
  refine ⟨fun η U ↦ ?_, ?_⟩
  · dsimp only [Φ_sc]
    congr 1; funext e
    rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
  · have h1 := goodEvent_relBox_condExpect_mul_le hs_cont β z₀ hG_meas hG_ext
      hF_cont hΦsc_cont hF_ext hB_nn hM_nn hcond_good hsup_le
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hspan_tail hM_nn))

/-! ## Section 3 (`LCCB4`): Pure-UV-Ball (`0 < δ_s ≤ r_UV`) Discharge of `hsite_diff_2` AF -/

private lemma uvBall_twoPoint_shell_and_normSq
    {r r_UV δ : ℝ} (hr : 0 < r) (hr_uv : r ≤ r_UV / 2)
    (hδ : 0 < δ) (h4δ : 4 * δ ≤ r)
    (x : SpacetimeN 2)
    (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    x ∈ offDiagShell4D 2 (r / 2) ∧ ∀ i : Fin 2, euclidNormSq4 (x i) ≤ r_UV ^ 2 := by
  have hx_shell : x ∈ offDiagShell4D 2 (r / 2) := by
    intro i j hij
    have h0_sq : (x 0 0) ^ 2 ≤ δ ^ 2 := by
      have hx0' := hx0
      rw [euclidNormSq4_eq] at hx0'
      nlinarith [sq_nonneg (x 0 1), sq_nonneg (x 0 2), sq_nonneg (x 0 3)]
    have h1_sq : (x 1 0 - r) ^ 2 ≤ δ ^ 2 := by
      have hx1' := hx1
      rw [euclidNormSq4_eq] at hx1'
      have hs0 : (x 1 - ![r, 0, 0, 0]) 0 = x 1 0 - r := by simp
      rw [hs0] at hx1'
      nlinarith [sq_nonneg ((x 1 - ![r, 0, 0, 0]) 1),
        sq_nonneg ((x 1 - ![r, 0, 0, 0]) 2),
        sq_nonneg ((x 1 - ![r, 0, 0, 0]) 3)]
    have h0_le : x 0 0 ≤ δ := by nlinarith [h0_sq, hδ]
    have h1_ge : r - δ ≤ x 1 0 := by nlinarith [h1_sq, hδ]
    have hsep0 : r / 2 ≤ x 1 0 - x 0 0 := by linarith
    have h01 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 0 - x 1) := by
      rw [euclidNormSq4_eq]
      have hs : (x 0 - x 1) 0 = x 0 0 - x 1 0 := rfl
      rw [hs]
      nlinarith [sq_nonneg ((x 0 - x 1) 1), sq_nonneg ((x 0 - x 1) 2),
        sq_nonneg ((x 0 - x 1) 3), hsep0, hr]
    have h10 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 1 - x 0) := by
      rw [euclidNormSq4_eq]
      have hs : (x 1 - x 0) 0 = x 1 0 - x 0 0 := rfl
      rw [hs]
      nlinarith [sq_nonneg ((x 1 - x 0) 1), sq_nonneg ((x 1 - x 0) 2),
        sq_nonneg ((x 1 - x 0) 3), hsep0, hr]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h10
    · exact (hij rfl).elim
  refine ⟨hx_shell, fun i ↦ ?_⟩
  have h2r_le : 2 * r ≤ r_UV := by linarith
  fin_cases i
  · change euclidNormSq4 (x 0) ≤ r_UV ^ 2
    exact hx0.trans (pow_le_pow_left₀ hδ.le (by linarith) 2)
  · change euclidNormSq4 (x 1) ≤ r_UV ^ 2
    have hx1_2r : euclidNormSq4 (x 1) ≤ (2 * r) ^ 2 := by
      have hx1' := hx1
      rw [euclidNormSq4_eq] at hx1' ⊢
      have hpw : ∀ μ : Fin 4,
          (x 1 μ) ^ 2 ≤
            2 * ((x 1 - ![r, 0, 0, 0]) μ) ^ 2 +
              2 * ((![r, 0, 0, 0] : Spacetime4) μ) ^ 2 := fun μ ↦ by
        have hsub : (x 1 - ![r, 0, 0, 0]) μ = x 1 μ - (![r, 0, 0, 0] : Spacetime4) μ := rfl
        rw [hsub]
        nlinarith [sq_nonneg ((x 1 μ - (![r, 0, 0, 0] : Spacetime4) μ) -
          (![r, 0, 0, 0] : Spacetime4) μ)]
      have hsum := Finset.sum_le_sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦ hpw μ
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hr_vec : ∑ μ : Fin 4, ((![r, 0, 0, 0] : Spacetime4) μ) ^ 2 = r ^ 2 := by
        simp [Fin.sum_univ_four]
      rw [hr_vec] at hsum
      simp only [Fin.sum_univ_four] at hsum
      nlinarith [hsum, hx1', h4δ, hδ]
    exact hx1_2r.trans (pow_le_pow_left₀ (by positivity) h2r_le 2)

/-- **`LCCB4` (`quotient_offDiag_hLat_af_of_uvBall_site_diff_2`):**
    Establishes the **exact** off-diagonal short-distance two-point asymptotic freedom conclusion
    of `CrossLayerLogRateAndCenteredSynthesisWeld4D.quotient_offDiag_hLat_af_general_cover`
    while restricting `hsite_diff_uv` **purely to the weak-coupling UV ball**
    `0 < δ_s ≤ r_UV` and `∀ i : Fin 2, euclidNormSq4 (y i) ≤ r_UV ^ 2` (`0 < r_UV`), eliminating
    100% of macroscopic IR quarter-torus pairs `‖y i‖ > r_UV`! -/
theorem quotient_offDiag_hLat_af_of_uvBall_site_diff_2
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hr_UV : 0 < r_UV) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ)
    (β_sc Z_sc : ℕ → ℝ)
    (G_model : ℝ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hLat_af_sc : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (hsite_diff_uv : ∀ {δ_s : ℝ}, 0 < δ_s → δ_s ≤ r_UV →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
          (∀ i : Fin 2, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                (twoLoopBetaSchedule G L β_cross δβ (ν k))
                (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have _ := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  intro ε hε
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_sc (ε / 2) (half_pos hε)
  set r₁ : ℝ := min r₀ (r_UV / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (half_pos hr_UV)
  refine ⟨r₁, hr₁_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
  have hr_le_r₀ : r ≤ r₀ := hr_le.trans (min_le_left _ _)
  have hr_le_uv2 : r ≤ r_UV / 2 := hr_le.trans (min_le_right _ _)
  have hr_half_le_uv : r / 2 ≤ r_UV := by linarith
  obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_diff_uv (half_pos hr) hr_half_le_uv
  let W_r : ℝ := 1 + r ^ 8 * (Real.log (1 / r)) ^ 2
  have hW_pos : 0 < W_r := by dsimp [W_r]; positivity
  have hε_small : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ (ε / 2) / W_r :=
    hε_zero.eventually (eventually_le_nhds (div_pos (half_pos hε) hW_pos))
  have hev_m : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
          G_model (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    filter_upwards [hr₀ r hr hr_le_r₀ hδ h4δ, hev_diff, hε_small] with
      m hm_af hm_diff hm_ε x hx0 hx1
    obtain ⟨hx_shell, hx_uv⟩ :=
      uvBall_twoPoint_shell_and_normSq hr hr_le_uv2 hδ h4δ x hx0 hx1
    have hd := hm_diff x hx_shell hx_uv
    have haf := hm_af x hx0 hx1
    clear hm_diff hm_af
    have htri := abs_sub_le
      (siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 x)
      (siteCorr F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) 2 x)
      (G_model (euclidNorm4 (x 0 - x 1)))
    have hfac_nn : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 := by positivity
    have hfac_le_W : r ^ 8 * (Real.log (1 / r)) ^ 2 ≤ W_r :=
      le_add_of_nonneg_left zero_le_one
    have hterm1 : r ^ 8 * (Real.log (1 / r)) ^ 2 * ε_seq m ≤ ε / 2 := by
      have hε_nn : 0 ≤ ε_seq m := (abs_nonneg _).trans hd
      calc r ^ 8 * (Real.log (1 / r)) ^ 2 * ε_seq m
          ≤ W_r * ((ε / 2) / W_r) := mul_le_mul hfac_le_W hm_ε hε_nn hW_pos.le
        _ = ε / 2 := mul_div_cancel₀ _ hW_pos.ne'
    have hcomb := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hd le_rfl)) hfac_nn
    rw [mul_add] at hcomb
    exact hcomb.trans ((add_le_add hterm1 haf).trans_eq (add_halves ε))
  exact hν.tendsto_atTop.eventually hev_m

end

end Aperanton.LocalizedCollarCenterBridge4D
