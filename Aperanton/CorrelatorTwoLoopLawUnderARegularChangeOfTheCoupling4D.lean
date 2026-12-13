/-
  Aperanton.CorrelatorTwoLoopLawUnderARegularChangeOfTheCoupling4D
  The two-loop short-distance law in the continuous distance is invariant under a regular change
  of the coupling: a constant shift moves the scale and nothing else. The library's typed law of
  the two-point function follows from the law of any reference coupling of which the correlator
  coupling is a regular change.
-/
import Aperanton.CorrelatorAsymptoticFreedomTarget4D

set_option linter.style.header false

/-!
# The correlator's two-loop law under a regular change of the coupling

The two-loop law at short distance of a coupling `β r` with the scale `Λ` is
`β r − b₀ log (1 / (Λ r)) − b₀ ρ log log (1 / (Λ r)) → 0` as `r → 0⁺`.

* `tendsto_log_add_sub_log`: `log (u + c) − log u → 0` as `u → ∞`.
* `tendsto_logInv_nhdsGT_zero`: `log (1 / (Λ r)) → ∞` as `r → 0⁺`, for `Λ > 0`.
* `twoLoop_of_shift`: if `β` has the two-loop law with the scale `Λ` and `γ r − β r → c₀`, then
  `γ` has the two-loop law with the scale `Λ exp (−c₀ / b₀)`: the shift `c₀` is `b₀` times the
  logarithm of a change of scale, and the double logarithm does not see it.
* `tendsto_atTop_of_twoLoop`: a coupling with the two-loop law tends to `+∞` as `r → 0⁺`.
* `twoLoop_of_regular_change`: if `γ r = φ (β r)` near `0⁺` and `φ b − b → c₀` as `b → ∞`, then
  `γ` has the two-loop law with the scale `Λ exp (−c₀ / b₀)`.
* `corrTwoLoopAsymptotic4D_of_regular_change`: the typed law `CorrTwoLoopAsymptotic4D` of a
  radial two-point function whose coupling `corrBeta4D` is a regular change of a reference
  coupling with the two-loop law of the group's two coefficients.
-/

namespace Aperanton.CorrelatorTwoLoopLawUnderARegularChangeOfTheCoupling4D

open Filter Topology MeasureTheory Matrix BigOperators
open scoped InnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.BalabanUVMultiscale
open Aperanton.VerticalCurvatureConstruct
open Aperanton.GroundedScheduleBundleEmpty4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.BalabanSeamCancellation4D
open Aperanton.TraceRung
open Aperanton.UVSymanzikConeFlow4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.TraceAmplitude
open Aperanton.Hurwitz24CellSphericalDesign
open Aperanton.SymanzikImprovedPropagator4D
open Aperanton.PuncturedBrillouinSOS4D
open Aperanton.ConstructiveCrossoverAndTreeRG4D
open Aperanton.CliffordOverlapIndex4D
open Aperanton.ThetaVacuumAndPredictiveGlueballs
open Aperanton.Chromodynamics
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.SU2HigherSpinHaarEnclosures4D
open Aperanton.TemperedDistributionConeBridge4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-- `log (u + c) − log u → 0` as `u → ∞` -/
theorem tendsto_log_add_sub_log (c : ℝ) :
    Tendsto (fun u : ℝ => Real.log (u + c) - Real.log u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => 1 + c / u) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := c)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h
  have h2 : Tendsto (fun u : ℝ => Real.log (1 + c / u)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp h1
    rwa [Real.log_one] at this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (|c| + 1)] with u hu
  have hc := abs_le.mp (le_refl |c|)
  have hu0 : 0 < u := by linarith [abs_nonneg c]
  have huc : 0 < u + c := by linarith [neg_abs_le c]
  rw [← Real.log_div huc.ne' hu0.ne']
  congr 1
  field_simp

/-- `log (1 / (Λ r)) → ∞` as `r → 0⁺` -/
theorem tendsto_logInv_nhdsGT_zero {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ => Real.log (1 / (Λ * r))) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun r : ℝ => -Real.log Λ - Real.log r) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  rw [one_div, Real.log_inv, Real.log_mul hΛ.ne' hr0.ne']
  ring

/-- the logarithm of the inverse distance at the shifted scale -/
theorem log_shifted_scale {b₀ Λ c₀ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) :
    Real.log (1 / (Λ * Real.exp (-(c₀ / b₀)) * r)) = Real.log (1 / (Λ * r)) + c₀ / b₀ := by
  have he : 0 < Real.exp (-(c₀ / b₀)) := Real.exp_pos _
  rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_mul (by positivity) hr.ne',
    Real.log_mul hΛ.ne' he.ne', Real.log_exp, Real.log_mul hΛ.ne' hr.ne']
  ring

/-- **A shift of the coupling is a change of the scale.** -/
theorem twoLoop_of_shift {b₀ ρ Λ c₀ : ℝ} (hb₀ : 0 < b₀) (hΛ : 0 < Λ) {β γ : ℝ → ℝ}
    (hβ : Tendsto (fun r => β r - b₀ * Real.log (1 / (Λ * r)) -
      b₀ * ρ * Real.log (Real.log (1 / (Λ * r)))) (𝓝[>] 0) (𝓝 0))
    (hγ : Tendsto (fun r => γ r - β r - c₀) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => γ r - b₀ * Real.log (1 / (Λ * Real.exp (-(c₀ / b₀)) * r)) -
      b₀ * ρ * Real.log (Real.log (1 / (Λ * Real.exp (-(c₀ / b₀)) * r)))) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_logInv_nhdsGT_zero hΛ
  have h3 := ((tendsto_log_add_sub_log (c₀ / b₀)).comp ht).const_mul (b₀ * ρ)
  have hsum := (hγ.add hβ).sub h3
  simp only [add_zero, mul_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  rw [log_shifted_scale (b₀ := b₀) (c₀ := c₀) hΛ hr0]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **A coupling with the two-loop law diverges at short distance.** -/
theorem tendsto_atTop_of_twoLoop {b₀ ρ Λ : ℝ} (hb₀ : 0 < b₀) (hΛ : 0 < Λ) {β : ℝ → ℝ}
    (hβ : Tendsto (fun r => β r - b₀ * Real.log (1 / (Λ * r)) -
      b₀ * ρ * Real.log (Real.log (1 / (Λ * r)))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto β (𝓝[>] 0) atTop := by
  have ht := tendsto_logInv_nhdsGT_zero hΛ
  -- `u + ρ log u → ∞`
  have hu : Tendsto (fun u : ℝ => u + ρ * Real.log u) atTop atTop := by
    have hc : (0 : ℝ) < 1 / (2 * (|ρ| + 1)) := by positivity
    have hlo := Real.isLittleO_log_id_atTop.def hc
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hlo, eventually_gt_atTop (0 : ℝ)] with u hu1 hu0
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos hu0] at hu1
    have h1 : |ρ * Real.log u| ≤ u / 2 := by
      rw [abs_mul]
      have h2 : |ρ| * |Real.log u| ≤ |ρ| * (1 / (2 * (|ρ| + 1)) * u) :=
        mul_le_mul_of_nonneg_left hu1 (abs_nonneg ρ)
      have h3 : |ρ| * (1 / (2 * (|ρ| + 1)) * u) ≤ u / 2 := by
        have h4 : |ρ| / (|ρ| + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have h5 : |ρ| * (1 / (2 * (|ρ| + 1)) * u) = |ρ| / (|ρ| + 1) * (u / 2) := by
          field_simp
        rw [h5]
        nlinarith
      linarith
    have := neg_abs_le (ρ * Real.log u)
    change u / 2 ≤ u + ρ * Real.log u
    linarith
  have hmain : Tendsto (fun r => b₀ * (Real.log (1 / (Λ * r)) +
      ρ * Real.log (Real.log (1 / (Λ * r))))) (𝓝[>] 0) atTop :=
    (hu.comp ht).const_mul_atTop hb₀
  have hsum := hmain.atTop_add hβ
  refine hsum.congr' (Filter.Eventually.of_forall fun r => ?_)
  ring

/-- **The two-loop law under a regular change of the coupling.** -/
theorem twoLoop_of_regular_change {b₀ ρ Λ c₀ : ℝ} (hb₀ : 0 < b₀) (hΛ : 0 < Λ)
    {β γ φ : ℝ → ℝ}
    (hβ : Tendsto (fun r => β r - b₀ * Real.log (1 / (Λ * r)) -
      b₀ * ρ * Real.log (Real.log (1 / (Λ * r)))) (𝓝[>] 0) (𝓝 0))
    (hφ : Tendsto (fun b => φ b - b - c₀) atTop (𝓝 0))
    (hγ : ∀ᶠ r in 𝓝[>] 0, γ r = φ (β r)) :
    Tendsto (fun r => γ r - b₀ * Real.log (1 / (Λ * Real.exp (-(c₀ / b₀)) * r)) -
      b₀ * ρ * Real.log (Real.log (1 / (Λ * Real.exp (-(c₀ / b₀)) * r)))) (𝓝[>] 0) (𝓝 0) := by
  refine twoLoop_of_shift hb₀ hΛ hβ ?_
  have h1 := hφ.comp (tendsto_atTop_of_twoLoop hb₀ hΛ hβ)
  refine h1.congr' ?_
  filter_upwards [hγ] with r hr
  simp only [Function.comp_apply]
  rw [hr]

section Lie

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **The typed two-loop law of the two-point function from a regular change.** If a reference
coupling `β` has the two-loop law with the group's two coefficients and the scale `Λ₀`, and the
coupling read from a radial two-point function `tp` is `φ (β r)` near `0⁺` with `φ b − b → c₀`,
then `tp` has the typed two-loop law with the scale `Λ₀ exp (−c₀ / b₀)`. -/
theorem corrTwoLoopAsymptotic4D_of_regular_change (c_AF : ℝ) {Λ₀ c₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (tp : ℝ → ℝ) {β φ : ℝ → ℝ}
    (hβ : Tendsto (fun r => β r - oneLoopBetaSlope4D G L * Real.log (1 / (Λ₀ * r)) -
      oneLoopBetaSlope4D G L * twoLoopRatio4D G L * Real.log (Real.log (1 / (Λ₀ * r))))
      (𝓝[>] 0) (𝓝 0))
    (hφ : Tendsto (fun b => φ b - b - c₀) atTop (𝓝 0))
    (hγ : ∀ᶠ r in 𝓝[>] 0, corrBeta4D G L c_AF tp r = φ (β r)) :
    0 < Λ₀ * Real.exp (-(c₀ / oneLoopBetaSlope4D G L)) ∧
      CorrTwoLoopAsymptotic4D G L c_AF (Λ₀ * Real.exp (-(c₀ / oneLoopBetaSlope4D G L))) tp :=
  ⟨mul_pos hΛ₀ (Real.exp_pos _),
    twoLoop_of_regular_change (oneLoopBetaSlope4D_pos G L) hΛ₀ hβ hφ hγ⟩

end Lie

end Aperanton.CorrelatorTwoLoopLawUnderARegularChangeOfTheCoupling4D
