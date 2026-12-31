/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Boundary Duhamel Singlet Dipole Decay & `hoffB` Synthesis (`BDSD1`–`BDSD4`)

Implements the exact boundary Duhamel sensitivity, 3D defect-shell power counting, topological lump
volume averaging, and `SCHF4a.hmgf` sub-exponential MGF weld (`DOSSIER_I` §2.2 & §3.3):

1. **`BDSD1` (`duhamelWeight`, `duhamelExpect`, `duhamelConnCov`,
   `hasDerivAt_duhamelExpect`, `duhamelExpect_diff_eq_cov_at_mid`,
   `duhamelExpect_diff_le_sum_cov`):**
   Exact Fréchet/Gateaux differentiation of interpolated Boltzmann ratios `(t ∈ [0, 1])` on any
   probability space `(Ω, ν)` with zero topology required on `Ω`, exact Lagrange intermediate-point
   identity `E_1[ψ] - E_0[ψ] = β * Cov_{c}(ψ, S_1 - S_0)` for some `c ∈ (0, 1)`, and finite-sum
   covariance decomposition across active defect terms.
2. **`BDSD2` (`plaqsTouchingLinks`, `card_plaqsTouchingLinks_le_eighteen_mul`,
   `ballCondExpect_eq_duhamelExpect_endpoints`, `ballCondExpect_defect_duhamel_dipole_bound`):**
   Exact combinatorial bound `#(plaqsTouchingLinks Γ) ≤ 18 * #Γ` on every 4D torus `N`, exact
   cancellation of `extWilsonBoltzmann` identifying `ballCondExpect(W₁) - ballCondExpect(W₀)` with
   `duhamelExpect 1 - duhamelExpect 0` restricted strictly to `activeDefectPlaqs M L z Γ`, and
   exact 2-gluon singlet dipole bounds (`O(β⁻¹ L⁻⁸)` per rough link; `O(β⁻¹ R⁻⁴)` after multiplying
   by `λ_SCHF = (c_R * C_ann₀)⁻¹ * R⁴` for `k = 1`, and `O(β⁻¹ R⁻¹)` even when all `O(L³)`
   boundary shell links jump simultaneously).
3. **`BDSD3` (`centeredCubeSites`, `centeredCubeSites_card`, `centeredCubeSites_mono`,
   `topological_lump_volume_average_le`):**
   Exact cardinality `#(centeredCubeSites M r z) = (2 * r + 1)^4` (`2 * r + 1 ≤ M`), inclusion
   monotonicity `r₁ ≤ r₂`, and `S_top / (16 * r⁴)` spatial volume dilution of bounded-action
   topological lumps (`BPST U_wind` foil resolution).
4. **`BDSD4` (`spanningCutSet_hmgf_of_duhamel_and_osc_tail`):**
   Direct `ymExpect4D` sub-exponential MGF weld matching `SCHF4a`'s `hmgf` target signature on
   `spanningCutSetGoodEvent4D FC_F ε₀ M R`.

## What this file does not prove

* `BDSD2` takes the 2-gluon color-singlet connected covariance decay
  `|duhamelConnCov ... c ψ δ_p| ≤ C_dip / (β^2 * L^8)` along `c ∈ (0, 1)` and `BDSD4` takes the
  multiscale interior fluctuation MGF bound `M_osc` on `spanningCutSetGoodEvent4D` as explicit
  hypotheses; neither is proved unconditionally on bare Wilson `ymExpect4D` in this file.
* `(UNB)` is not proved; `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
  is not proved.
-/

set_option autoImplicit false

namespace Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.CompactSimpleGaugeData4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

/-! ## Section 1 (`BDSD1`): Exact Boundary-Action Duhamel Derivative & Lagrange Identity -/

/-- Interpolated Boltzmann weight `B₀(ω) * exp(β * ((1 - t) * S₀(ω) + t * S₁(ω)))`. -/
def duhamelWeight {Ω : Type*} (B₀ S₀ S₁ : Ω → ℝ) (β t : ℝ) (ω : Ω) : ℝ :=
  B₀ ω * Real.exp (β * ((1 - t) * S₀ ω + t * S₁ ω))

/-- Interpolated partition integral `∫ ω, duhamelWeight B₀ S₀ S₁ β t ω ∂ν`. -/
def duhamelZ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (B₀ S₀ S₁ : Ω → ℝ) (β t : ℝ) : ℝ :=
  ∫ ω, duhamelWeight B₀ S₀ S₁ β t ω ∂ν

/-- Interpolated conditional expectation `(∫ W_t * f ∂ν) / (∫ W_t ∂ν)`. -/
def duhamelExpect {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (B₀ S₀ S₁ : Ω → ℝ) (β t : ℝ) (f : Ω → ℝ) : ℝ :=
  (∫ ω, duhamelWeight B₀ S₀ S₁ β t ω * f ω ∂ν) / duhamelZ ν B₀ S₀ S₁ β t

/-- Connected covariance `E_t[f * g] - E_t[f] * E_t[g]` under `duhamelExpect`. -/
def duhamelConnCov {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (B₀ S₀ S₁ : Ω → ℝ) (β t : ℝ) (f g : Ω → ℝ) : ℝ :=
  duhamelExpect ν B₀ S₀ S₁ β t (fun ω ↦ f ω * g ω) -
    duhamelExpect ν B₀ S₀ S₁ β t f * duhamelExpect ν B₀ S₀ S₁ β t g

private lemma measurable_duhamelWeight {Ω : Type*} [MeasurableSpace Ω]
    {B₀ S₀ S₁ : Ω → ℝ} (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁)
    (β t : ℝ) :
    Measurable (duhamelWeight B₀ S₀ S₁ β t) :=
  hB₀.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_const.mul hS₀).add (measurable_const.mul hS₁))))

private lemma duhamelWeight_bounds {Ω : Type*}
    {B₀ S₀ S₁ : Ω → ℝ} {m₀ M₀ K_S : ℝ}
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (β t : ℝ) (ω : Ω) :
    m₀ * Real.exp (-(|β| * ((|1 - t| + |t|) * |K_S|))) ≤ duhamelWeight B₀ S₀ S₁ β t ω ∧
      duhamelWeight B₀ S₀ S₁ β t ω ≤ M₀ * Real.exp (|β| * ((|1 - t| + |t|) * |K_S|)) := by
  have hK₀ : |S₀ ω| ≤ |K_S| := (hS₀_bd ω).trans (le_abs_self K_S)
  have hK₁ : |S₁ ω| ≤ |K_S| := (hS₁_bd ω).trans (le_abs_self K_S)
  have hexp_abs : |β * ((1 - t) * S₀ ω + t * S₁ ω)| ≤ |β| * ((|1 - t| + |t|) * |K_S|) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc |(1 - t) * S₀ ω + t * S₁ ω|
        ≤ |(1 - t) * S₀ ω| + |t * S₁ ω| := abs_add_le _ _
      _ = |1 - t| * |S₀ ω| + |t| * |S₁ ω| := by rw [abs_mul, abs_mul]
      _ ≤ |1 - t| * |K_S| + |t| * |K_S| :=
          add_le_add (mul_le_mul_of_nonneg_left hK₀ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hK₁ (abs_nonneg _))
      _ = (|1 - t| + |t|) * |K_S| := by ring
  have hB_pos : 0 < B₀ ω := lt_of_lt_of_le hm₀ (hlo ω)
  unfold duhamelWeight
  constructor
  · exact mul_le_mul (hlo ω) (Real.exp_le_exp.mpr (neg_le_of_abs_le hexp_abs))
      (Real.exp_pos _).le hB_pos.le
  · exact mul_le_mul (hhi ω) (Real.exp_le_exp.mpr ((le_abs_self _).trans hexp_abs))
      (Real.exp_pos _).le (hB_pos.le.trans (hhi ω))

private lemma integrable_duhamelWeight_mul {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {B₀ S₀ S₁ f : Ω → ℝ} {m₀ M₀ K_S K_f : ℝ}
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁) (hf : Measurable f)
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (hf_bd : ∀ ω, |f ω| ≤ K_f) (β t : ℝ) :
    Integrable (fun ω ↦ duhamelWeight B₀ S₀ S₁ β t ω * f ω) ν := by
  let C_W := M₀ * Real.exp (|β| * ((|1 - t| + |t|) * |K_S|))
  refine (integrable_const (C_W * |K_f|)).mono'
    (((measurable_duhamelWeight hB₀ hS₀ hS₁ β t).mul hf).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hw := duhamelWeight_bounds hm₀ hlo hhi hS₀_bd hS₁_bd β t ω
  have hw_pos : 0 < duhamelWeight B₀ S₀ S₁ β t ω :=
    lt_of_lt_of_le (mul_pos hm₀ (Real.exp_pos _)) hw.1
  rw [abs_of_pos hw_pos]
  exact mul_le_mul hw.2 ((hf_bd ω).trans (le_abs_self K_f)) (abs_nonneg _)
    (hw_pos.le.trans hw.2)

private lemma duhamelZ_pos {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {B₀ S₀ S₁ : Ω → ℝ} {m₀ M₀ K_S : ℝ}
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁)
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S) (β t : ℝ) :
    0 < duhamelZ ν B₀ S₀ S₁ β t := by
  let c_lo := m₀ * Real.exp (-(|β| * ((|1 - t| + |t|) * |K_S|)))
  have hc_pos : 0 < c_lo := mul_pos hm₀ (Real.exp_pos _)
  have hint : Integrable (duhamelWeight B₀ S₀ S₁ β t) ν := by
    have h1 := integrable_duhamelWeight_mul ν (f := fun _ ↦ (1 : ℝ)) (K_f := 1)
      hB₀ hS₀ hS₁ measurable_const hm₀ hlo hhi hS₀_bd hS₁_bd
      (fun _ ↦ by norm_num) β t
    exact h1.congr (Filter.Eventually.of_forall fun ω ↦ mul_one _)
  have hle : ∫ _ω : Ω, c_lo ∂ν ≤ duhamelZ ν B₀ S₀ S₁ β t :=
    integral_mono (integrable_const c_lo) hint fun ω ↦
      (duhamelWeight_bounds hm₀ hlo hhi hS₀_bd hS₁_bd β t ω).1
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le hc_pos hle

private lemma hasDerivAt_duhamel_num {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {B₀ S₀ S₁ f : Ω → ℝ} {m₀ M₀ K_S K_f : ℝ}
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁) (hf : Measurable f)
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (hf_bd : ∀ ω, |f ω| ≤ K_f) (β t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ ω, duhamelWeight B₀ S₀ S₁ β t ω * f ω ∂ν)
      (β * ∫ ω, duhamelWeight B₀ S₀ S₁ β t₀ ω * (f ω * (S₁ ω - S₀ ω)) ∂ν) t₀ := by
  let F : ℝ → Ω → ℝ := fun t ω ↦ duhamelWeight B₀ S₀ S₁ β t ω * f ω
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    β * (duhamelWeight B₀ S₀ S₁ β t ω * (f ω * (S₁ ω - S₀ ω)))
  let C_exp : ℝ := |β| * ((2 * |t₀| + 3) * |K_S|)
  let C_der : ℝ := |β| * (|M₀| * Real.exp C_exp * (|K_f| * (2 * |K_S|)))
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) ν := fun t ↦
    ((measurable_duhamelWeight hB₀ hS₀ hS₁ β t).mul hf).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t₀) ν :=
    (measurable_const.mul ((measurable_duhamelWeight hB₀ hS₀ hS₁ β t₀).mul
      (hf.mul (hS₁.sub hS₀)))).aestronglyMeasurable
  have hbound : ∀ ω : Ω, ∀ t ∈ Metric.ball t₀ 1, ‖F' t ω‖ ≤ C_der := by
    intro ω t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub t t₀
      linarith
    have h1t_abs : |1 - t| ≤ |t₀| + 2 := by
      have h1 := abs_add_le (1 : ℝ) (-t)
      rw [← sub_eq_add_neg, abs_neg] at h1
      norm_num at h1
      linarith
    have hw := duhamelWeight_bounds hm₀ hlo hhi hS₀_bd hS₁_bd β t ω
    have hw_pos : 0 < duhamelWeight B₀ S₀ S₁ β t ω :=
      lt_of_lt_of_le (mul_pos hm₀ (Real.exp_pos _)) hw.1
    have hexp_le : |β| * ((|1 - t| + |t|) * |K_S|) ≤ C_exp := by
      dsimp only [C_exp]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg K_S)
    have hM_pos : 0 < M₀ := lt_of_lt_of_le hm₀ ((hlo ω).trans (hhi ω))
    have hw_top : |duhamelWeight B₀ S₀ S₁ β t ω| ≤ |M₀| * Real.exp C_exp := by
      rw [abs_of_pos hw_pos, abs_of_pos hM_pos]
      exact hw.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hM_pos.le)
    have hf_le : |f ω| ≤ |K_f| := (hf_bd ω).trans (le_abs_self K_f)
    have hdS_le : |S₁ ω - S₀ ω| ≤ 2 * |K_S| := by
      have htri := abs_sub (S₁ ω) (S₀ ω)
      have h0 := (hS₀_bd ω).trans (le_abs_self K_S)
      have h1 := (hS₁_bd ω).trans (le_abs_self K_S)
      linarith
    dsimp only [F', C_der]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    exact mul_le_mul hw_top (mul_le_mul hf_le hdS_le (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg M₀) (Real.exp_pos _).le)
  have hpderiv : ∀ ω : Ω, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun τ ↦ F τ ω) (F' t ω) t := by
    intro ω t _ht
    have hlin : HasDerivAt (fun τ : ℝ ↦ β * ((1 - τ) * S₀ ω + τ * S₁ ω))
        (β * (S₁ ω - S₀ ω)) t := by
      have hrew : (fun τ : ℝ ↦ β * ((1 - τ) * S₀ ω + τ * S₁ ω)) =
          fun τ : ℝ ↦ β * S₀ ω + τ * (β * (S₁ ω - S₀ ω)) := by
        funext τ; ring
      rw [hrew]
      have hd0 : HasDerivAt (fun τ : ℝ ↦ β * S₀ ω + τ * (β * (S₁ ω - S₀ ω)))
          (0 + 1 * (β * (S₁ ω - S₀ ω))) t :=
        (hasDerivAt_const t (β * S₀ ω)).add ((hasDerivAt_id t).mul_const (β * (S₁ ω - S₀ ω)))
      exact hd0.congr_deriv (by ring)
    have hexp := ((hlin.exp).const_mul (B₀ ω)).mul_const (f ω)
    refine hexp.congr_deriv ?_
    dsimp only [F', duhamelWeight]
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall hF_meas)
    (integrable_duhamelWeight_mul ν hB₀ hS₀ hS₁ hf hm₀ hlo hhi hS₀_bd hS₁_bd hf_bd β t₀)
    hF'_meas
    (Eventually.of_forall hbound)
    (integrable_const C_der)
    (Eventually.of_forall hpderiv)).2
  dsimp only [F'] at hd
  rw [integral_const_mul] at hd
  exact hd

/-- **`BDSD1a` (`hasDerivAt_duhamelExpect`).** Exact Duhamel derivative formula:
    `(d/dt) E_t[ψ] = β * Cov_t(ψ, S₁ - S₀)` at every `t₀ ∈ ℝ`. -/
theorem hasDerivAt_duhamelExpect {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {B₀ S₀ S₁ ψ : Ω → ℝ} {m₀ M₀ K_S K_ψ : ℝ}
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁) (hψ : Measurable ψ)
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (hψ_bd : ∀ ω, |ψ ω| ≤ K_ψ) (β t₀ : ℝ) :
    HasDerivAt (fun t ↦ duhamelExpect ν B₀ S₀ S₁ β t ψ)
      (β * duhamelConnCov ν B₀ S₀ S₁ β t₀ ψ (fun ω ↦ S₁ ω - S₀ ω)) t₀ := by
  have hN := hasDerivAt_duhamel_num ν hB₀ hS₀ hS₁ hψ hm₀ hlo hhi hS₀_bd hS₁_bd hψ_bd β t₀
  have hZ_raw := hasDerivAt_duhamel_num ν hB₀ hS₀ hS₁ (f := fun _ ↦ (1 : ℝ)) measurable_const
    hm₀ hlo hhi hS₀_bd hS₁_bd (fun _ ↦ by norm_num : ∀ _ : Ω, |(1 : ℝ)| ≤ 1) β t₀
  have hZ : HasDerivAt (duhamelZ ν B₀ S₀ S₁ β)
      (β * ∫ ω, duhamelWeight B₀ S₀ S₁ β t₀ ω * (S₁ ω - S₀ ω) ∂ν) t₀ := by
    have hZ1 : HasDerivAt (duhamelZ ν B₀ S₀ S₁ β)
        (β * ∫ ω, duhamelWeight B₀ S₀ S₁ β t₀ ω * (1 * (S₁ ω - S₀ ω)) ∂ν) t₀ :=
      hZ_raw.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by unfold duhamelZ; simp only [mul_one])
    exact hZ1.congr_deriv (by simp only [one_mul])
  have hZ_pos := duhamelZ_pos ν hB₀ hS₀ hS₁ hm₀ hlo hhi hS₀_bd hS₁_bd β t₀
  refine (hN.div hZ hZ_pos.ne').congr_deriv ?_
  unfold duhamelConnCov duhamelExpect
  have hZ_ne : duhamelZ ν B₀ S₀ S₁ β t₀ ≠ 0 := hZ_pos.ne'
  field_simp [hZ_ne]

/-- **`BDSD1b` (`duhamelExpect_diff_eq_cov_at_mid`).** Exact Lagrange Duhamel identity: there
    exists `c ∈ (0, 1)` such that `E_1[ψ] - E_0[ψ] = β * Cov_c(ψ, S₁ - S₀)`. -/
theorem duhamelExpect_diff_eq_cov_at_mid {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {B₀ S₀ S₁ ψ : Ω → ℝ} {m₀ M₀ K_S K_ψ : ℝ}
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁) (hψ : Measurable ψ)
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (hψ_bd : ∀ ω, |ψ ω| ≤ K_ψ) (β : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      duhamelExpect ν B₀ S₀ S₁ β 1 ψ - duhamelExpect ν B₀ S₀ S₁ β 0 ψ =
        β * duhamelConnCov ν B₀ S₀ S₁ β c ψ (fun ω ↦ S₁ ω - S₀ ω) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun τ ↦ duhamelExpect ν B₀ S₀ S₁ β τ ψ)
      (β * duhamelConnCov ν B₀ S₀ S₁ β t ψ (fun ω ↦ S₁ ω - S₀ ω)) t :=
    hasDerivAt_duhamelExpect ν hB₀ hS₀ hS₁ hψ hm₀ hlo hhi hS₀_bd hS₁_bd hψ_bd β
  have hcont : ContinuousOn (fun τ ↦ duhamelExpect ν B₀ S₀ S₁ β τ ψ) (Set.Icc 0 1) :=
    fun t _ht ↦ (hd t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope
    (fun τ ↦ duhamelExpect ν B₀ S₀ S₁ β τ ψ)
    (fun t ↦ β * duhamelConnCov ν B₀ S₀ S₁ β t ψ (fun ω ↦ S₁ ω - S₀ ω))
    zero_lt_one hcont (fun t ht ↦ hd t)
  refine ⟨c, hc, ?_⟩
  linarith [hsl]

private lemma duhamelExpect_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {B₀ S₀ S₁ : Ω → ℝ} {m₀ M₀ K_S : ℝ}
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁)
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (β t : ℝ) (P : Finset ι) (g : ι → Ω → ℝ) (K_g : ℝ)
    (hg_m : ∀ p ∈ P, Measurable (g p)) (hg_bd : ∀ p ∈ P, ∀ ω, |g p ω| ≤ K_g) :
    duhamelExpect ν B₀ S₀ S₁ β t (fun ω ↦ ∑ p ∈ P, g p ω) =
      ∑ p ∈ P, duhamelExpect ν B₀ S₀ S₁ β t (g p) := by
  unfold duhamelExpect
  rw [← Finset.sum_div]
  congr 1
  have hpt : (fun ω : Ω ↦ duhamelWeight B₀ S₀ S₁ β t ω * ∑ p ∈ P, g p ω) =
      fun ω ↦ ∑ p ∈ P, duhamelWeight B₀ S₀ S₁ β t ω * g p ω := by
    funext ω; rw [Finset.mul_sum]
  rw [hpt, integral_finsetSum P fun p hp ↦
    integrable_duhamelWeight_mul ν hB₀ hS₀ hS₁ (hg_m p hp) hm₀ hlo hhi hS₀_bd hS₁_bd
      (hg_bd p hp) β t]

/-- **`BDSD1c` (`duhamelExpect_diff_le_sum_cov`).** Multi-plaquette Duhamel sensitivity bound:
    if `S₁ - S₀ = ∑ p ∈ P, δ p` and `|Cov_c(ψ, δ p)| ≤ B_cov` for all `c ∈ (0, 1)` and `p ∈ P`,
    then `|E_1[ψ] - E_0[ψ]| ≤ |β| * #P * B_cov`. -/
theorem duhamelExpect_diff_le_sum_cov {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {B₀ S₀ S₁ ψ : Ω → ℝ} {m₀ M₀ K_S K_ψ : ℝ}
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁) (hψ : Measurable ψ)
    (hm₀ : 0 < m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (hψ_bd : ∀ ω, |ψ ω| ≤ K_ψ) (β : ℝ)
    (P : Finset ι) (δ : ι → Ω → ℝ) (K_δ B_cov : ℝ) (_hB_nn : 0 ≤ B_cov)
    (hδ_m : ∀ p ∈ P, Measurable (δ p)) (hδ_bd : ∀ p ∈ P, ∀ ω, |δ p ω| ≤ K_δ)
    (hsum_eq : ∀ ω : Ω, S₁ ω - S₀ ω = ∑ p ∈ P, δ p ω)
    (hcov_bd : ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ P,
      |duhamelConnCov ν B₀ S₀ S₁ β c ψ (δ p)| ≤ B_cov) :
    |duhamelExpect ν B₀ S₀ S₁ β 1 ψ - duhamelExpect ν B₀ S₀ S₁ β 0 ψ| ≤
      |β| * (P.card : ℝ) * B_cov := by
  obtain ⟨c, hc, hmid⟩ := duhamelExpect_diff_eq_cov_at_mid ν hB₀ hS₀ hS₁ hψ
    hm₀ hlo hhi hS₀_bd hS₁_bd hψ_bd β
  have hcov_lin : duhamelConnCov ν B₀ S₀ S₁ β c ψ (fun ω ↦ S₁ ω - S₀ ω) =
      ∑ p ∈ P, duhamelConnCov ν B₀ S₀ S₁ β c ψ (δ p) := by
    have hfun : (fun ω : Ω ↦ S₁ ω - S₀ ω) = fun ω ↦ ∑ p ∈ P, δ p ω := funext hsum_eq
    have hmul_fun : (fun ω : Ω ↦ ψ ω * ∑ p ∈ P, δ p ω) =
        fun ω ↦ ∑ p ∈ P, ψ ω * δ p ω := by
      funext ω; rw [Finset.mul_sum]
    unfold duhamelConnCov
    rw [hfun, hmul_fun,
      duhamelExpect_sum ν hB₀ hS₀ hS₁ hm₀ hlo hhi hS₀_bd hS₁_bd β c P
        (fun p ω ↦ ψ ω * δ p ω) (|K_ψ| * |K_δ|)
        (fun p hp ↦ hψ.mul (hδ_m p hp))
        (fun p hp ω ↦ by
          rw [abs_mul]
          exact mul_le_mul ((hψ_bd ω).trans (le_abs_self K_ψ))
            ((hδ_bd p hp ω).trans (le_abs_self K_δ)) (abs_nonneg _) (abs_nonneg _)),
      duhamelExpect_sum ν hB₀ hS₀ hS₁ hm₀ hlo hhi hS₀_bd hS₁_bd β c P δ K_δ hδ_m hδ_bd,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hmid, hcov_lin, abs_mul]
  have hsum_le : |∑ p ∈ P, duhamelConnCov ν B₀ S₀ S₁ β c ψ (δ p)| ≤ (P.card : ℝ) * B_cov := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : (∑ p ∈ P, |duhamelConnCov ν B₀ S₀ S₁ β c ψ (δ p)|) ≤ ∑ _p ∈ P, B_cov :=
      Finset.sum_le_sum fun p hp ↦ hcov_bd c hc p hp
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  calc |β| * |∑ p ∈ P, duhamelConnCov ν B₀ S₀ S₁ β c ψ (δ p)|
      ≤ |β| * ((P.card : ℝ) * B_cov) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg β)
    _ = |β| * (P.card : ℝ) * B_cov := by ring

/-! ## Section 2 (`BDSD2`): Plaquette-per-Link Counting & `ballCondExpect` Singlet Dipole Decay -/

/-- Set of plaquettes in `Plaquette4D N` containing at least one link in `Γ`. -/
def plaqsTouchingLinks {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [DecidableEq (Site4D N)]
    (Γ : Finset (Link4D N)) : Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦
    (p.1, p.2.1.1) ∈ Γ ∨ (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ Γ ∨
      (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ Γ ∨ (p.1, p.2.1.2) ∈ Γ

private lemma shiftSite4D_sub_single_eq_bdsd {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) :
    shiftSite4D y μ - Function.update (0 : Site4D N) μ 1 = y := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ; simp [shiftSite4D]
  · simp [shiftSite4D, hρ]

private lemma card_plaqsTouchingSingleton_le_eighteen {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e₀ : Link4D N) :
    (plaqsTouchingLinks ({e₀} : Finset (Link4D N))).card ≤ 18 := by
  let cand : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } × Fin 3 → Plaquette4D N := fun pk ↦
    let pl := pk.1
    let y : Site4D N :=
      if pk.2.1 = 0 then e₀.1
      else if pk.2.1 = 1 then e₀.1 - Function.update (0 : Site4D N) pl.1.1 1
      else e₀.1 - Function.update (0 : Site4D N) pl.1.2 1
    (y, pl)
  have hsub : plaqsTouchingLinks ({e₀} : Finset (Link4D N)) ⊆ Finset.univ.image cand := by
    intro p hp
    simp only [plaqsTouchingLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hp
    refine Finset.mem_image.mpr ?_
    rcases hp with h0 | h1 | h2 | h3
    · refine ⟨(p.2, ⟨0, by decide⟩), Finset.mem_univ _, ?_⟩
      have hx : p.1 = e₀.1 := congrArg Prod.fst h0
      exact Prod.ext (by simp [cand, hx]) rfl
    · refine ⟨(p.2, ⟨1, by decide⟩), Finset.mem_univ _, ?_⟩
      have hx : shiftSite4D p.1 p.2.1.1 = e₀.1 := congrArg Prod.fst h1
      have hp1 : e₀.1 - Function.update (0 : Site4D N) p.2.1.1 1 = p.1 := by
        rw [← hx, shiftSite4D_sub_single_eq_bdsd]
      exact Prod.ext (by simp [cand, hp1]) rfl
    · refine ⟨(p.2, ⟨2, by decide⟩), Finset.mem_univ _, ?_⟩
      have hx : shiftSite4D p.1 p.2.1.2 = e₀.1 := congrArg Prod.fst h2
      have hp1 : e₀.1 - Function.update (0 : Site4D N) p.2.1.2 1 = p.1 := by
        rw [← hx, shiftSite4D_sub_single_eq_bdsd]
      exact Prod.ext (by simp [cand, hp1]) rfl
    · refine ⟨(p.2, ⟨0, by decide⟩), Finset.mem_univ _, ?_⟩
      have hx : p.1 = e₀.1 := congrArg Prod.fst h3
      exact Prod.ext (by simp [cand, hx]) rfl
  have hcard_univ : Fintype.card ({ pq : Fin 4 × Fin 4 // pq.1 < pq.2 } × Fin 3) = 18 := by
    rw [Fintype.card_prod, card_orientedPlanes4D, Fintype.card_fin]
  calc (plaqsTouchingLinks ({e₀} : Finset (Link4D N))).card
      ≤ (Finset.univ.image cand).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = 18 := by rw [Finset.card_univ, hcard_univ]

/-- **`BDSD2a` (`card_plaqsTouchingLinks_le_eighteen_mul`).** On any 4D torus `N`, at most
    `18 * Γ.card` plaquettes contain a link of `Γ`. -/
theorem card_plaqsTouchingLinks_le_eighteen_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (Γ : Finset (Link4D N)) :
    (plaqsTouchingLinks Γ).card ≤ 18 * Γ.card := by
  have hbi : plaqsTouchingLinks Γ ⊆
      Γ.biUnion fun e₀ ↦ plaqsTouchingLinks ({e₀} : Finset (Link4D N)) := by
    intro p hp
    simp only [plaqsTouchingLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with h | h | h | h
    · exact Finset.mem_biUnion.mpr ⟨_, h, by simp [plaqsTouchingLinks]⟩
    · exact Finset.mem_biUnion.mpr ⟨_, h, by simp [plaqsTouchingLinks]⟩
    · exact Finset.mem_biUnion.mpr ⟨_, h, by simp [plaqsTouchingLinks]⟩
    · exact Finset.mem_biUnion.mpr ⟨_, h, by simp [plaqsTouchingLinks]⟩
  calc (plaqsTouchingLinks Γ).card
      ≤ (Γ.biUnion fun e₀ ↦ plaqsTouchingLinks ({e₀} : Finset (Link4D N))).card :=
          Finset.card_le_card hbi
    _ ≤ ∑ e₀ ∈ Γ, (plaqsTouchingLinks ({e₀} : Finset (Link4D N))).card := Finset.card_biUnion_le
    _ ≤ ∑ _e₀ ∈ Γ, 18 := Finset.sum_le_sum fun e₀ _ ↦ card_plaqsTouchingSingleton_le_eighteen e₀
    _ = 18 * Γ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Active boundary staple plaquettes touching both `ballLinkPred M L z` and defect set `Γ`. -/
def activeBallDefectPlaqs (M L : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Γ : Finset (Link4D (cube4 M))) : Finset (Plaquette4D (cube4 M)) :=
  (Finset.univ.filter fun p ↦ plaqTouchesBall M L z p = true) ∩ plaqsTouchingLinks Γ

/-- Ball action functional `∑_{p : plaqTouchesBall} s(plaq(patchBallLinks u_in W))`. -/
def ballStapleAction {G : Type*} [Group G] (s : G → ℝ) (M L : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G)
    (u_in : Subtype (ballLinkPred M L z) → G) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p ↦ plaqTouchesBall M L z p = true),
    s (plaquetteHolonomy4D (patchBallLinks M L z u_in W) p)

private lemma ballAction_diff_eq_sum_activeDefect {G : Type*} [Group G]
    (s : G → ℝ) (M L : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Γ : Finset (Link4D (cube4 M)))
    {W₀ W₁ : Link4D (cube4 M) → G} (hW_out : ∀ e : Link4D (cube4 M), e ∉ Γ → W₁ e = W₀ e)
    (u_in : Subtype (ballLinkPred M L z) → G) :
    ballStapleAction s M L z W₁ u_in - ballStapleAction s M L z W₀ u_in =
      ∑ p ∈ activeBallDefectPlaqs M L z Γ,
        (s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₁) p) -
          s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₀) p)) := by
  unfold ballStapleAction activeBallDefectPlaqs
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_subset Finset.inter_subset_left fun p hp hnot_in ↦ ?_).symm
  have hnot_def : p ∉ plaqsTouchingLinks Γ := fun hd ↦ hnot_in (Finset.mem_inter.mpr ⟨hp, hd⟩)
  simp only [plaqsTouchingLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_def
  push Not at hnot_def
  rcases hnot_def with ⟨hn0, hn1, hn2, hn3⟩
  have hlink_eq : ∀ e : Link4D (cube4 M), e ∉ Γ →
      patchBallLinks M L z u_in W₁ e = patchBallLinks M L z u_in W₀ e := by
    intro e he
    unfold patchBallLinks
    by_cases hb : ballLinkPred M L z e
    · simp [hb]
    · simp [hb, hW_out e he]
  have hp_eq : plaquetteHolonomy4D (patchBallLinks M L z u_in W₁) p =
      plaquetteHolonomy4D (patchBallLinks M L z u_in W₀) p := by
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hlink_eq _ hn0, hlink_eq _ hn1, hlink_eq _ hn2, hlink_eq _ hn3]
  rw [hp_eq, sub_self]

/-- **`BDSD2b` (`ballCondExpect_defect_duhamel_dipole_bound`).** Exact boundary Duhamel 2-gluon
    singlet dipole bound (`DOSSIER_I` §2.2): whenever `W₁, W₀` agree outside `Γ`, `Φ` is
    `ballLinkPred M L z`-local, and each active plaquette covariance along `c ∈ (0, 1)` is bounded
    by `C_dip / (β^2 * L^8)`, we have
    `|ballCondExpect W₁ - ballCondExpect W₀| ≤ 18 * #Γ * C_dip / (β * L^8)`, and multiplying by
    `λ_SCHF = (c_R * C_ann₀)⁻¹ * R^4` (`1 ≤ R ≤ L`) gives `O(#Γ / (β * R^4))` (and `O(1 / (β * R))`
    even when `#Γ ≤ C_area * L^3`). -/
theorem ballCondExpect_defect_duhamel_dipole_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {K_s : ℝ} (hs_bd : ∀ g : G, |s g| ≤ K_s)
    {β : ℝ} (hβ : 0 < β) {M R L : ℕ} [NeZero M] (hR : 1 ≤ R) (hRL : R ≤ L)
    (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : Continuous Φ)
    {K_Φ : ℝ} (hΦ_bd : ∀ U, |Φ U| ≤ K_Φ)
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M L z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (Γ : Finset (Link4D (cube4 M)))
    {W₀ W₁ : Link4D (cube4 M) → G} (hW_out : ∀ e : Link4D (cube4 M), e ∉ Γ → W₁ e = W₀ e)
    {C_dip : ℝ} (hC_nn : 0 ≤ C_dip)
    (hdip : ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ activeBallDefectPlaqs M L z Γ,
      |duhamelConnCov (ballLinkHaar G M L z) (fun _ ↦ 1)
        (ballStapleAction s M L z W₀) (ballStapleAction s M L z W₁) β c
        (fun u_in ↦ Φ (patchBallLinks M L z u_in W₀))
        (fun u_in ↦ s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₁) p) -
          s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₀) p))| ≤
        C_dip / (β ^ 2 * (L : ℝ) ^ 8)) :
    |ballCondExpect G s β M L z Φ W₁ - ballCondExpect G s β M L z Φ W₀| ≤
      18 * (Γ.card : ℝ) * C_dip / (β * (L : ℝ) ^ 8) ∧
    (∀ {c_R C_ann₀ : ℝ}, 0 < c_R → 0 < C_ann₀ →
      ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |ballCondExpect G s β M L z Φ W₁ - ballCondExpect G s β M L z Φ W₀| ≤
          18 * (Γ.card : ℝ) * C_dip / (c_R * C_ann₀ * β * (R : ℝ) ^ 4)) ∧
    (∀ {c_R C_ann₀ C_area : ℝ}, 0 < c_R → 0 < C_ann₀ → 0 ≤ C_area →
      (Γ.card : ℝ) ≤ C_area * (L : ℝ) ^ 3 →
      ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |ballCondExpect G s β M L z Φ W₁ - ballCondExpect G s β M L z Φ W₀| ≤
          18 * C_area * C_dip / (c_R * C_ann₀ * β * (R : ℝ))) := by
  have : IsProbabilityMeasure (ballLinkHaar G M L z) := by
    unfold ballLinkHaar
    infer_instance
  let P_ball : Finset (Plaquette4D (cube4 M)) :=
    Finset.univ.filter fun p ↦ plaqTouchesBall M L z p = true
  let K_S : ℝ := (P_ball.card : ℝ) * |K_s|
  have hpatch_cont : ∀ W : Link4D (cube4 M) → G,
      Continuous (fun u_in : Subtype (ballLinkPred M L z) → G ↦ patchBallLinks M L z u_in W) := by
    intro W
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M L z e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M L z))
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  have hplaq_cont : ∀ (W : Link4D (cube4 M) → G) (p : Plaquette4D (cube4 M)),
      Continuous (fun u_in : Subtype (ballLinkPred M L z) → G ↦
        s (plaquetteHolonomy4D (patchBallLinks M L z u_in W) p)) := by
    intro W p
    refine hs.comp ?_
    unfold plaquetteHolonomy4D
    dsimp only
    exact (((((continuous_apply _).comp (hpatch_cont W)).mul
      ((continuous_apply _).comp (hpatch_cont W))).mul
      (((continuous_apply _).comp (hpatch_cont W)).inv)).mul
      (((continuous_apply _).comp (hpatch_cont W)).inv))
  have hS_meas : ∀ W : Link4D (cube4 M) → G, Measurable (ballStapleAction s M L z W) := by
    intro W
    unfold ballStapleAction
    exact (continuous_finsetSum _ fun p _ ↦ hplaq_cont W p).measurable
  have hS_bd : ∀ (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M L z) → G),
      |ballStapleAction s M L z W u_in| ≤ K_S := by
    intro W u_in
    unfold ballStapleAction
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : (∑ p ∈ P_ball, |s (plaquetteHolonomy4D (patchBallLinks M L z u_in W) p)|) ≤
        ∑ _p ∈ P_ball, |K_s| :=
      Finset.sum_le_sum fun p _ ↦ (hs_bd _).trans (le_abs_self K_s)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  let ψ_in : (Subtype (ballLinkPred M L z) → G) → ℝ :=
    fun u_in ↦ Φ (patchBallLinks M L z u_in W₀)
  have hψ_m : Measurable ψ_in := (hΦ_cont.comp (hpatch_cont W₀)).measurable
  have hbce_eq : ∀ (W : Link4D (cube4 M) → G) (t : ℝ),
      (∀ u_in, (1 - t) * ballStapleAction s M L z W₀ u_in +
          t * ballStapleAction s M L z W₁ u_in = ballStapleAction s M L z W u_in) →
      ballCondExpect G s β M L z Φ W =
        duhamelExpect (ballLinkHaar G M L z) (fun _ ↦ 1)
          (ballStapleAction s M L z W₀) (ballStapleAction s M L z W₁) β t ψ_in := by
    intro W t ht_act
    unfold ballCondExpect ballCondPartition duhamelExpect duhamelZ duhamelWeight
    let extW : ℝ := Real.exp (β *
      ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ (plaqTouchesBall M L z p = true)),
        s (plaquetteHolonomy4D W p))
    have hext_pos : 0 < extW := Real.exp_pos _
    have hw_split : ∀ u_in : Subtype (ballLinkPred M L z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M L z u_in W) =
          extW * (1 * Real.exp (β * ((1 - t) * ballStapleAction s M L z W₀ u_in +
            t * ballStapleAction s M L z W₁ u_in))) := by
      intro u_in
      unfold wilsonBoltzmann4D wilsonAction4D
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ plaqTouchesBall M L z p = true),
        mul_add, Real.exp_add, ht_act u_in, one_mul, mul_comm]
      congr 1
      dsimp only [extW]
      congr 2
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hnot : ¬ (plaqTouchesBall M L z p = true) := (Finset.mem_filter.mp hp).2
      unfold plaqTouchesBall at hnot
      rw [decide_eq_true_eq] at hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1, h2⟩
      have hn0 : ¬ ballLinkPred M L z (p.1, p.2.1.1) := not_le.mpr h0
      have hn0' : ¬ ballLinkPred M L z (p.1, p.2.1.2) := not_le.mpr h0
      have hn1 : ¬ ballLinkPred M L z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := not_le.mpr h1
      have hn2 : ¬ ballLinkPred M L z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := not_le.mpr h2
      congr 1
      unfold plaquetteHolonomy4D patchBallLinks
      simp only [hn0, hn0', hn1, hn2, ↓reduceDIte]
    have hΦ_eq : ∀ u_in : Subtype (ballLinkPred M L z) → G,
        Φ (patchBallLinks M L z u_in W) = ψ_in u_in := by
      intro u_in
      exact hΦ_loc _ _ fun e he ↦ by simp [patchBallLinks, he]
    have hnum_eq : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M L z u_in W) *
        Φ (patchBallLinks M L z u_in W)) =
        fun u_in ↦ extW * ((1 * Real.exp (β * ((1 - t) * ballStapleAction s M L z W₀ u_in +
          t * ballStapleAction s M L z W₁ u_in))) * ψ_in u_in) := by
      funext u_in
      rw [hw_split u_in, hΦ_eq u_in, mul_assoc]
    rw [hnum_eq, integral_const_mul]
    simp_rw [hw_split]
    rw [integral_const_mul, mul_div_mul_left _ _ hext_pos.ne']
  have h1_eq := hbce_eq W₁ 1 (fun _ ↦ by ring)
  have h0_eq := hbce_eq W₀ 0 (fun _ ↦ by ring)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hB_cov_nn : 0 ≤ C_dip / (β ^ 2 * (L : ℝ) ^ 8) :=
    div_nonneg hC_nn (mul_nonneg (sq_nonneg β) (pow_nonneg hL_pos.le 8))
  have hduh := duhamelExpect_diff_le_sum_cov (ballLinkHaar G M L z)
    measurable_const (hS_meas W₀) (hS_meas W₁) hψ_m
    one_pos (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (hS_bd W₀) (hS_bd W₁)
    (fun u_in ↦ hΦ_bd _) β (activeBallDefectPlaqs M L z Γ)
    (fun p u_in ↦ s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₁) p) -
      s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₀) p))
    (2 * |K_s|) (C_dip / (β ^ 2 * (L : ℝ) ^ 8)) hB_cov_nn
    (fun p _ ↦ ((hplaq_cont W₁ p).sub (hplaq_cont W₀ p)).measurable)
    (fun p _ u_in ↦ by
      have htri := abs_sub (s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₁) p))
        (s (plaquetteHolonomy4D (patchBallLinks M L z u_in W₀) p))
      linarith [(hs_bd (plaquetteHolonomy4D (patchBallLinks M L z u_in W₁) p)).trans
        (le_abs_self K_s),
        (hs_bd (plaquetteHolonomy4D (patchBallLinks M L z u_in W₀) p)).trans (le_abs_self K_s)])
    (ballAction_diff_eq_sum_activeDefect s M L z Γ hW_out)
    hdip
  rw [← h1_eq, ← h0_eq, abs_of_pos hβ] at hduh
  have hcard_le : ((activeBallDefectPlaqs M L z Γ).card : ℝ) ≤ 18 * (Γ.card : ℝ) := by
    have hsub : (activeBallDefectPlaqs M L z Γ).card ≤ (plaqsTouchingLinks Γ).card :=
      Finset.card_le_card Finset.inter_subset_right
    exact_mod_cast hsub.trans (card_plaqsTouchingLinks_le_eighteen_mul Γ)
  have hmain : |ballCondExpect G s β M L z Φ W₁ - ballCondExpect G s β M L z Φ W₀| ≤
      18 * (Γ.card : ℝ) * C_dip / (β * (L : ℝ) ^ 8) := by
    calc |ballCondExpect G s β M L z Φ W₁ - ballCondExpect G s β M L z Φ W₀|
        ≤ β * ((activeBallDefectPlaqs M L z Γ).card : ℝ) * (C_dip / (β ^ 2 * (L : ℝ) ^ 8)) := hduh
      _ ≤ β * (18 * (Γ.card : ℝ)) * (C_dip / (β ^ 2 * (L : ℝ) ^ 8)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le hβ.le) hB_cov_nn
      _ = 18 * (Γ.card : ℝ) * C_dip / (β * (L : ℝ) ^ 8) := by
          field_simp [hβ.ne', hL_pos.ne']
  refine ⟨hmain, fun {c_R C_ann₀} hcR hCann ↦ ?_,
    fun {c_R C_ann₀ C_area} hcR hCann hCarea hΓ_le ↦ ?_⟩
  · have hRL_cast : (R : ℝ) ≤ L := by exact_mod_cast hRL
    have hR8_le : (R : ℝ) ^ 8 ≤ (L : ℝ) ^ 8 := pow_le_pow_left₀ hR_pos.le hRL_cast 8
    have hden_le : 18 * (Γ.card : ℝ) * C_dip / (β * (L : ℝ) ^ 8) ≤
        18 * (Γ.card : ℝ) * C_dip / (β * (R : ℝ) ^ 8) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hC_nn)
        (mul_pos hβ (pow_pos hR_pos 8))
        (mul_le_mul_of_nonneg_left hR8_le hβ.le)
    have hcoef_pos : 0 < (c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 :=
      mul_pos (inv_pos.mpr (mul_pos hcR hCann)) (pow_pos hR_pos 4)
    calc ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |ballCondExpect G s β M L z Φ W₁ - ballCondExpect G s β M L z Φ W₀|
        ≤ ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (18 * (Γ.card : ℝ) * C_dip / (β * (R : ℝ) ^ 8)) :=
            mul_le_mul_of_nonneg_left (hmain.trans hden_le) hcoef_pos.le
      _ = 18 * (Γ.card : ℝ) * C_dip / (c_R * C_ann₀ * β * (R : ℝ) ^ 4) := by
            field_simp [hcR.ne', hCann.ne', hβ.ne', hR_pos.ne']
  · have hRL_cast : (R : ℝ) ≤ L := by exact_mod_cast hRL
    have hR5_le : (R : ℝ) ^ 5 ≤ (L : ℝ) ^ 5 := pow_le_pow_left₀ hR_pos.le hRL_cast 5
    have hstep1 : 18 * (Γ.card : ℝ) * C_dip / (β * (L : ℝ) ^ 8) ≤
        18 * C_area * C_dip / (β * (L : ℝ) ^ 5) := by
      have hnum : 18 * (Γ.card : ℝ) * C_dip ≤ 18 * (C_area * (L : ℝ) ^ 3) * C_dip :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ_le (by norm_num)) hC_nn
      calc 18 * (Γ.card : ℝ) * C_dip / (β * (L : ℝ) ^ 8)
          ≤ 18 * (C_area * (L : ℝ) ^ 3) * C_dip / (β * (L : ℝ) ^ 8) :=
            div_le_div_of_nonneg_right hnum (mul_pos hβ (pow_pos hL_pos 8)).le
        _ = 18 * C_area * C_dip / (β * (L : ℝ) ^ 5) := by
            field_simp [hβ.ne', hL_pos.ne']
    have hstep2 : 18 * C_area * C_dip / (β * (L : ℝ) ^ 5) ≤
        18 * C_area * C_dip / (β * (R : ℝ) ^ 5) :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hCarea) hC_nn)
        (mul_pos hβ (pow_pos hR_pos 5)) (mul_le_mul_of_nonneg_left hR5_le hβ.le)
    have hcoef_pos : 0 < (c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 :=
      mul_pos (inv_pos.mpr (mul_pos hcR hCann)) (pow_pos hR_pos 4)
    calc ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |ballCondExpect G s β M L z Φ W₁ - ballCondExpect G s β M L z Φ W₀|
        ≤ ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (18 * C_area * C_dip / (β * (R : ℝ) ^ 5)) :=
            mul_le_mul_of_nonneg_left ((hmain.trans hstep1).trans hstep2) hcoef_pos.le
      _ = 18 * C_area * C_dip / (c_R * C_ann₀ * β * (R : ℝ)) := by
            field_simp [hcR.ne', hCann.ne', hβ.ne', hR_pos.ne']

/-! ## Section 3 (`BDSD3`): Topological Lump Spatial Volume Dilution (`BPST U_wind` Foil) -/

/-- Centered hypercube of `(2 * r + 1)^4` sites around `z` on `cube4 M`. -/
def centeredCubeSites (M r : ℕ) (z : Site4D (cube4 M)) : Finset (Site4D (cube4 M)) :=
  Finset.univ.image fun u : Fin 4 → Fin (2 * r + 1) ↦
    fun μ ↦ z μ + ((u μ).1 : ZMod (cube4 M μ)) - (r : ZMod (cube4 M μ))

/-- **`BDSD3a` (`centeredCubeSites_card`).** Whenever `2 * r + 1 ≤ M`, `centeredCubeSites M r z`
    has exact cardinality `(2 * r + 1)^4`. -/
theorem centeredCubeSites_card {M r : ℕ} [NeZero M] (hrM : 2 * r + 1 ≤ M)
    (z : Site4D (cube4 M)) :
    (centeredCubeSites M r z).card = (2 * r + 1) ^ 4 := by
  unfold centeredCubeSites
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_univ]
  · intro u₁ u₂ heq
    funext μ
    have hμ := congrFun heq μ
    have hcast' : ((u₁ μ).1 : ZMod (cube4 M μ)) = ((u₂ μ).1 : ZMod (cube4 M μ)) := by
      calc ((u₁ μ).1 : ZMod (cube4 M μ))
          = (z μ + ((u₁ μ).1 : ZMod (cube4 M μ)) - (r : ZMod (cube4 M μ))) -
              z μ + (r : ZMod (cube4 M μ)) := by ring
        _ = (z μ + ((u₂ μ).1 : ZMod (cube4 M μ)) - (r : ZMod (cube4 M μ))) -
              z μ + (r : ZMod (cube4 M μ)) :=
            congrArg (fun t ↦ t - z μ + (r : ZMod (cube4 M μ))) hμ
        _ = ((u₂ μ).1 : ZMod (cube4 M μ)) := by ring
    have hcast : ((u₁ μ).1 : ZMod M) = ((u₂ μ).1 : ZMod M) := hcast'
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (u₁ μ).2 hrM),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (u₂ μ).2 hrM)] at hv
    exact Fin.ext hv

/-- **`BDSD3b` (`centeredCubeSites_mono`).** Concentric monotonicity `r₁ ≤ r₂`. -/
theorem centeredCubeSites_mono (M : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (z : Site4D (cube4 M)) :
    centeredCubeSites M r₁ z ⊆ centeredCubeSites M r₂ z := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  refine Finset.mem_image.mpr ⟨fun μ ↦ ⟨(u μ).1 + (r₂ - r₁), by omega⟩, Finset.mem_univ _, ?_⟩
  funext μ
  change z μ + (((u μ).1 + (r₂ - r₁) : ℕ) : ZMod (cube4 M μ)) - (r₂ : ZMod (cube4 M μ)) =
    z μ + ((u μ).1 : ZMod (cube4 M μ)) - (r₁ : ZMod (cube4 M μ))
  rw [Nat.cast_add, Nat.cast_sub hr]
  ring

/-- **`BDSD3c` (`topological_lump_volume_average_le`).** Spatial volume dilution of topological
    lumps (`DOSSIER_I` §3.3): if `0 ≤ q x` has total action `∑ x ∈ centeredCubeSites M L z, q x ≤ S`
    with `1 ≤ r ≤ L` and `2 * r + 1 ≤ M`, then its average over `centeredCubeSites M r z` is at
    most `S / (16 * r^4)`. -/
theorem topological_lump_volume_average_le {M r L : ℕ} [NeZero M]
    (hr1 : 1 ≤ r) (hrL : r ≤ L) (hrM : 2 * r + 1 ≤ M)
    (z : Site4D (cube4 M)) {q : Site4D (cube4 M) → ℝ} (hq_nn : ∀ x, 0 ≤ q x)
    {S_top : ℝ} (hS : (∑ x ∈ centeredCubeSites M L z, q x) ≤ S_top) :
    ((centeredCubeSites M r z).card : ℝ)⁻¹ * (∑ x ∈ centeredCubeSites M r z, q x) ≤
      S_top / (16 * (r : ℝ) ^ 4) := by
  have hS_nn : 0 ≤ S_top :=
    (Finset.sum_nonneg fun x _ ↦ hq_nn x).trans hS
  have hsub_sum : (∑ x ∈ centeredCubeSites M r z, q x) ≤ S_top :=
    (Finset.sum_le_sum_of_subset_of_nonneg (centeredCubeSites_mono M hrL z)
      fun x _ _ ↦ hq_nn x).trans hS
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hcard : ((centeredCubeSites M r z).card : ℝ) = (2 * (r : ℝ) + 1) ^ 4 := by
    rw [centeredCubeSites_card hrM z]
    push_cast; ring
  have hvol_ge : 16 * (r : ℝ) ^ 4 ≤ (2 * (r : ℝ) + 1) ^ 4 := by
    have h16 : 16 * (r : ℝ) ^ 4 = (2 * (r : ℝ)) ^ 4 := by ring
    rw [h16]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [hcard, inv_mul_eq_div]
  calc (∑ x ∈ centeredCubeSites M r z, q x) / (2 * (r : ℝ) + 1) ^ 4
      ≤ S_top / (2 * (r : ℝ) + 1) ^ 4 :=
          div_le_div_of_nonneg_right hsub_sum (by positivity)
    _ ≤ S_top / (16 * (r : ℝ) ^ 4) :=
          div_le_div_of_nonneg_left hS_nn (by positivity) hvol_ge

/-! ## Section 4 (`BDSD4`): Sub-Exponential MGF Weld into `SCHF4a.hmgf` Signature -/

/-- **`BDSD4` (`spanningCutSet_hmgf_of_duhamel_and_osc_tail`).** Direct `ymExpect4D` sub-exponential
    MGF weld matching `SCHF4a.hmgf`: if on `spanningCutSetGoodEvent4D FC ε₀ M R` the centered thick
    annulus observable splits into a boundary-Duhamel remainder `≤ C_duh / (β * R^4)` plus a
    continuous multiscale fluctuation `osc_fluct` with `G_span`-restricted MGF `≤ M_osc`, then
    for `(FC.c_R * C_ann₀)⁻¹ * C_duh / Real.log 2 ≤ β` we obtain `≤ 2 * M_osc`. -/
theorem spanningCutSet_hmgf_of_duhamel_and_osc_tail
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (FC : FaithfulGaugeCarrier G d) {ε₀ β C_ann₀ C_duh M_osc : ℝ}
    (hCann : 0 < C_ann₀) (_hCduh : 0 ≤ C_duh) (hβ_pos : 0 < β)
    (hβ_large : (FC.c_R * C_ann₀)⁻¹ * C_duh / Real.log 2 ≤ β)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {osc_fluct : (Link4D (cube4 M) → G) → ℝ} (hosc_cont : Continuous osc_fluct)
    (hdecomp : ∀ U ∈ spanningCutSetGoodEvent4D FC ε₀ M R,
      |annulusCondCentred G FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U| ≤
        C_duh / (β * (R : ℝ) ^ 4) + |osc_fluct U|)
    (hosc_mgf : ymExpect4D G FC.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D FC ε₀ M R)
        (fun U ↦ Real.exp (((FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * |osc_fluct U|))) ≤ M_osc) :
    ymExpect4D G FC.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D FC ε₀ M R)
        (fun U ↦ Real.exp (((FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U|))) ≤
      2 * M_osc := by
  let E_good := spanningCutSetGoodEvent4D FC ε₀ M R
  let lam := (FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  have hE_meas : MeasurableSet E_good :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell FC ε₀).2.1
  have hs_cont : Continuous FC.wilsonPlaq := continuous_charPlaq G FC.rep
  have hψ_cont : ∀ z : Site4D (cube4 M), Continuous (plaqCubeCellField FC.wilsonPlaq z) :=
    fun z ↦ continuous_plaqCubeCellField hs_cont z
  have hann_cont : Continuous
      (annulusCondCentred G FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0) :=
    continuous_annulusCondCentred G hs_cont β hψ_cont 0
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hcR_pos : 0 < FC.c_R := FC.hc_R_pos
  have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr (mul_pos hcR_pos hCann)) (pow_pos hR_pos 4)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hduh_prod : lam * (C_duh / (β * (R : ℝ) ^ 4)) ≤ Real.log 2 := by
    have hcalc : lam * (C_duh / (β * (R : ℝ) ^ 4)) = (FC.c_R * C_ann₀)⁻¹ * C_duh / β := by
      dsimp only [lam]
      field_simp [hcR_pos.ne', hCann.ne', hβ_pos.ne', hR_pos.ne']
    rw [hcalc, div_le_iff₀ hβ_pos]
    have h1 := (div_le_iff₀ hlog2).mp hβ_large
    linarith
  have hexp_duh_le2 : Real.exp (lam * (C_duh / (β * (R : ℝ) ^ 4))) ≤ 2 := by
    calc Real.exp (lam * (C_duh / (β * (R : ℝ) ^ 4)))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hduh_prod
      _ = 2 := Real.exp_log two_pos
  have hpt_le : ∀ U : Link4D (cube4 M) → G,
      Set.indicator E_good (fun U ↦ Real.exp (lam *
        |annulusCondCentred G FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U|)) U ≤
      2 * Set.indicator E_good (fun U ↦ Real.exp (lam * |osc_fluct U|)) U := by
    intro U
    by_cases hU : U ∈ E_good
    · simp only [Set.indicator_of_mem hU]
      have hd := mul_le_mul_of_nonneg_left (hdecomp U hU) hlam_pos.le
      rw [mul_add] at hd
      calc Real.exp (lam *
            |annulusCondCentred G FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U|)
          ≤ Real.exp (lam * (C_duh / (β * (R : ℝ) ^ 4)) + lam * |osc_fluct U|) :=
              Real.exp_le_exp.mpr hd
        _ = Real.exp (lam * (C_duh / (β * (R : ℝ) ^ 4))) * Real.exp (lam * |osc_fluct U|) :=
              Real.exp_add _ _
        _ ≤ 2 * Real.exp (lam * |osc_fluct U|) :=
              mul_le_mul_of_nonneg_right hexp_duh_le2 (Real.exp_pos _).le
    · simp [hU]
  have hint_ind : ∀ {g : (Link4D (cube4 M) → G) → ℝ}, Continuous g →
      Integrable (fun U ↦ wilsonBoltzmann4D FC.wilsonPlaq β U * Set.indicator E_good g U)
        (linkHaar4D G (cube4 M)) := by
    intro g hg
    have hrew : (fun U ↦ wilsonBoltzmann4D FC.wilsonPlaq β U * Set.indicator E_good g U) =
        Set.indicator E_good (fun U ↦ wilsonBoltzmann4D FC.wilsonPlaq β U * g U) := by
      funext U
      by_cases hU : U ∈ E_good <;> simp [hU]
    rw [hrew]
    exact (integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs_cont β).mul hg)).indicator hE_meas
  have hZ_pos : 0 < wilsonPartition4D G FC.wilsonPlaq β (cube4 M) :=
    wilsonPartition4D_pos G hs_cont β (cube4 M)
  have hexpect_le : ymExpect4D G FC.wilsonPlaq β (cube4 M)
      (Set.indicator E_good (fun U ↦ Real.exp (lam *
        |annulusCondCentred G FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U|))) ≤
      2 * ymExpect4D G FC.wilsonPlaq β (cube4 M)
        (Set.indicator E_good (fun U ↦ Real.exp (lam * |osc_fluct U|))) := by
    unfold ymExpect4D
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    refine integral_mono
      (hint_ind (Real.continuous_exp.comp (continuous_const.mul hann_cont.abs)))
      ((hint_ind (Real.continuous_exp.comp (continuous_const.mul hosc_cont.abs))).const_mul 2)
      fun U ↦ ?_
    dsimp only
    calc wilsonBoltzmann4D FC.wilsonPlaq β U *
          Set.indicator E_good (fun U ↦ Real.exp (lam *
            |annulusCondCentred G FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U|)) U
        ≤ wilsonBoltzmann4D FC.wilsonPlaq β U *
            (2 * Set.indicator E_good (fun U ↦ Real.exp (lam * |osc_fluct U|)) U) :=
            mul_le_mul_of_nonneg_left (hpt_le U) (Real.exp_pos _).le
      _ = 2 * (wilsonBoltzmann4D FC.wilsonPlaq β U *
            Set.indicator E_good (fun U ↦ Real.exp (lam * |osc_fluct U|)) U) := by ring
  exact hexpect_le.trans (mul_le_mul_of_nonneg_left hosc_mgf zero_le_two)

end

end Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D
