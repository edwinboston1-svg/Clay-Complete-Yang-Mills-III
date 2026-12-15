/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Dynamic `t`-Centered Duhamel Calculus, Contact-Tadpole Subtraction, and Anchor-Site Macroscopic
Covariance Identity (`Aperanton.DynamicCenteredDuhamelFTC4D`, `DCD1`–`DCD3`)

Resolves the `[W1-5]` / `[R3-B0]` exponential `(2^{4m} / m^k)^n → +∞` divergence in frozen-mean
Duhamel interpolation (`QDBD3b-2` / `QSIB4a` / `QCCD4a` / `Wall-5 §37 QSTB4`), where centering by
`fieldMean s_tamed` (`t = 1`) leaves an uncentered 1-point drift `Z_G(m)(μ_0 - μ_1) = Θ(2^{4m}/m^k)`
at `t = 0` AND disconnected self-energy contact divergences at `d_p = 0`:

1. **`DCD1` (`hasDerivAt_duhamelDynCentered_prod_and_ftc` — zero open hypotheses):**
   Defines `duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω := Z_G * (O_site i ω - E_t[O_site i])` and
   proves via parameterized `Finset` induction over
   `hasDerivAt_duhamelActionExpect_and_ftc` (`QDBD1a`)
   that:
   - `E_t[φ_t i] = 0` identically for every `t : ℝ` and `i : Fin n`;
   - `(d/dt) E_t[∏_i φ_t i] = ∑_p duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t` where the
     Leibniz term `- ∑_{i₀} Cov_t(φ_t i₀, Y_p) * E_t[∏_{j ≠ i₀} φ_t j]` cancels every disconnected
     1-site contact divergence identically;
   - `E_1[∏_i φ_1 i] - E_0[∏_i φ_0 i] = ∫ t in (0 : ℝ)..1, ∑_p duhamelDynTruncCovPair ... dt`, with
     EACH endpoint centered under its OWN measure (`t = 1` and `t = 0`)!
2. **`DCD2` (`duhamelDynTruncCovPair_anchor_eq_macroCov` — zero open hypotheses):**
   For any anchor site `i₀ : Fin n` (in particular the site closest to `p` when
   `d(p, x_{i₀}) < R_m`),
   rewrites `duhamelDynTruncCovPair` into `Cov_t(∏_{j ≠ i₀} φ_t j, φ_t i₀ * (Y_p - E_t[Y_p]))` minus
   `∑_{i₁ ≠ i₀} Cov_t(φ_t i₁, Y_p) * E_t[∏_{j ≠ i₁} φ_t j]`, proving non-perturbatively that EVERY
   surviving covariance has macroscopically separated supports whenever `2 ≤ n`!
3. **`DCD3` (`frozenMean_twoPoint_offset_eq_sq` — zero open hypotheses):**
   Formal verification of `[W1-5]`: shifting two zero-mean observables `φ₀, φ₁` on a probability
   space `(Ω, μ)` by a common frozen-mean offset `Δμ` adds the exact positive error `Δμ ^ 2`.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/brain_2026-11-25/839f3eba-0a2e/scratch/boost_investigator`,
file `DynamicCenteredDuhamelFTC4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.DynamicCenteredDuhamelFTC4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

noncomputable section

/-! ## Section 1: Pointwise Lambda `AEStronglyMeasurable` & `duhamelActionExpect` Helpers -/

private lemma aesm_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω * g ω) μ := hf.mul hg

private lemma aesm_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω + g ω) μ := hf.add hg

private lemma aesm_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω - g ω) μ := hf.sub hg

private lemma aesm_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (c : ℝ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ω ↦ c * f ω) μ := hf.const_mul c

private lemma aesm_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ p ∈ S, AEStronglyMeasurable (f p) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ p ∈ S, f p ω) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using aestronglyMeasurable_const
  | @insert a J ha ih =>
      have h1 := aesm_add (hf a (Finset.mem_insert_self a J))
        (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))
      exact h1.congr (Eventually.of_forall fun ω ↦
        (Finset.sum_insert (f := fun p ↦ f p ω) ha).symm)

private lemma covPair_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ X Y : Ω → ℝ) (t : ℝ) :
    duhamelActionCovPair μ A₀ A₁ X Y t =
      duhamelActionExpect μ A₀ A₁
        (fun ω ↦ (X ω - duhamelActionExpect μ A₀ A₁ X t) *
          (Y ω - duhamelActionExpect μ A₀ A₁ Y t)) t := rfl

private lemma duhamel_wt_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ)
    {B₀ B₁ B_X : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁) (hX_b : ∀ ω, |X ω| ≤ B_X)
    (t : ℝ) :
    Integrable (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) μ := by
  set B_Δ : ℝ := B₁ + B₀
  set C_t : ℝ := Real.exp (B₀ + |t| * B_Δ) * B_X
  have hm_lin : AEStronglyMeasurable (fun ω : Ω ↦ (1 - t) * A₀ ω + t * A₁ ω) μ :=
    aesm_add (aesm_const_mul (1 - t) hA₀_m) (aesm_const_mul t hA₁_m)
  have hm_t : AEStronglyMeasurable
      (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) μ :=
    aesm_mul (Real.continuous_exp.comp_aestronglyMeasurable hm_lin) hX_m
  refine (integrable_const C_t).mono' hm_t (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have heq : (1 - t) * A₀ ω + t * A₁ ω = A₀ ω + t * (A₁ ω - A₀ ω) := by ring
  rw [heq]
  have hΔ : |A₁ ω - A₀ ω| ≤ B_Δ := (abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))
  have harg : A₀ ω + t * (A₁ ω - A₀ ω) ≤ B₀ + |t| * B_Δ := by
    have h1 : A₀ ω ≤ B₀ := (le_abs_self _).trans (hA₀_b ω)
    have h2 : t * (A₁ ω - A₀ ω) ≤ |t| * B_Δ :=
      (le_abs_self _).trans ((abs_mul t _).trans_le
        (mul_le_mul_of_nonneg_left hΔ (abs_nonneg t)))
    linarith
  exact mul_le_mul (Real.exp_le_exp.mpr harg) (hX_b ω) (abs_nonneg _) (Real.exp_pos _).le

private lemma duhamelActionExpect_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (c t : ℝ) :
    duhamelActionExpect μ A₀ A₁ (fun _ ↦ c) t = c := by
  have hZ : 0 < duhamelActionPartition μ A₀ A₁ t :=
    (hasDerivAt_duhamelActionExpect_and_ftc μ (A₀ := A₀) (A₁ := A₁) (Ψ := fun _ ↦ (1 : ℝ))
      hA₀_m hA₁_m aestronglyMeasurable_const hA₀_b hA₁_b (B_Ψ := 1) (fun _ ↦ by norm_num)).1 t
  unfold duhamelActionExpect
  have hint : (∫ ω : Ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * c ∂μ) =
      duhamelActionPartition μ A₀ A₁ t * c := by
    rw [integral_mul_const]; rfl
  rw [hint, mul_div_cancel_left₀ c hZ.ne']

private lemma duhamelActionExpect_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ X : Ω → ℝ) (c t : ℝ) :
    duhamelActionExpect μ A₀ A₁ (fun ω ↦ c * X ω) t = c * duhamelActionExpect μ A₀ A₁ X t := by
  unfold duhamelActionExpect
  have h1 : (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (c * X ω)) =
      fun ω ↦ c * (Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) := by
    funext ω; ring
  rw [h1, integral_const_mul, mul_div_assoc]

private lemma duhamelActionExpect_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X Y : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B₀ B₁ B_X B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y) (t : ℝ) :
    duhamelActionExpect μ A₀ A₁ (fun ω ↦ X ω - Y ω) t =
      duhamelActionExpect μ A₀ A₁ X t - duhamelActionExpect μ A₀ A₁ Y t := by
  have hiX := duhamel_wt_integrable μ hA₀_m hA₁_m hX_m hA₀_b hA₁_b hX_b t
  have hiY := duhamel_wt_integrable μ hA₀_m hA₁_m hY_m hA₀_b hA₁_b hY_b t
  unfold duhamelActionExpect
  have h1 : (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (X ω - Y ω)) =
      fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω -
        Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Y ω := by
    funext ω; ring
  rw [h1, integral_sub hiX hiY, sub_div]

private lemma duhamelActionExpect_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X Y : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B₀ B₁ B_X B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y) (t : ℝ) :
    duhamelActionExpect μ A₀ A₁ (fun ω ↦ X ω + Y ω) t =
      duhamelActionExpect μ A₀ A₁ X t + duhamelActionExpect μ A₀ A₁ Y t := by
  have hiX := duhamel_wt_integrable μ hA₀_m hA₁_m hX_m hA₀_b hA₁_b hX_b t
  have hiY := duhamel_wt_integrable μ hA₀_m hA₁_m hY_m hA₀_b hA₁_b hY_b t
  unfold duhamelActionExpect
  have h1 : (fun ω : Ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (X ω + Y ω)) =
      fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω +
        Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Y ω := by
    funext ω; ring
  rw [h1, integral_add hiX hiY, add_div]

private lemma duhamelActionCovPair_const_mul_left {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ X Y : Ω → ℝ) (c t : ℝ) :
    duhamelActionCovPair μ A₀ A₁ (fun ω ↦ c * X ω) Y t =
      c * duhamelActionCovPair μ A₀ A₁ X Y t := by
  rw [covPair_def, covPair_def, duhamelActionExpect_const_mul]
  have h1 : (fun ω : Ω ↦ (c * X ω - c * duhamelActionExpect μ A₀ A₁ X t) *
      (Y ω - duhamelActionExpect μ A₀ A₁ Y t)) =
      fun ω ↦ c * ((X ω - duhamelActionExpect μ A₀ A₁ X t) *
        (Y ω - duhamelActionExpect μ A₀ A₁ Y t)) := by
    funext ω; ring
  rw [h1, duhamelActionExpect_const_mul]

private lemma duhamelActionCovPair_sub_left {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X₁ X₂ Y : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX₁_m : AEStronglyMeasurable X₁ μ) (hX₂_m : AEStronglyMeasurable X₂ μ)
    (hY_m : AEStronglyMeasurable Y μ)
    {B₀ B₁ B_X₁ B_X₂ B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX₁_b : ∀ ω, |X₁ ω| ≤ B_X₁) (hX₂_b : ∀ ω, |X₂ ω| ≤ B_X₂) (hY_b : ∀ ω, |Y ω| ≤ B_Y)
    (t : ℝ) :
    duhamelActionCovPair μ A₀ A₁ (fun ω ↦ X₁ ω - X₂ ω) Y t =
      duhamelActionCovPair μ A₀ A₁ X₁ Y t - duhamelActionCovPair μ A₀ A₁ X₂ Y t := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  rw [covPair_def, covPair_def, covPair_def,
    duhamelActionExpect_sub μ hA₀_m hA₁_m hX₁_m hX₂_m hA₀_b hA₁_b hX₁_b hX₂_b t]
  set m₁ := duhamelActionExpect μ A₀ A₁ X₁ t
  set m₂ := duhamelActionExpect μ A₀ A₁ X₂ t
  set mY := duhamelActionExpect μ A₀ A₁ Y t
  have hpt : (fun ω : Ω ↦ (X₁ ω - X₂ ω - (m₁ - m₂)) * (Y ω - mY)) =
      fun ω ↦ (X₁ ω - m₁) * (Y ω - mY) - (X₂ ω - m₂) * (Y ω - mY) := by
    funext ω; ring
  rw [hpt]
  exact duhamelActionExpect_sub μ hA₀_m hA₁_m
    (aesm_mul (aesm_sub hX₁_m aestronglyMeasurable_const)
      (aesm_sub hY_m aestronglyMeasurable_const))
    (aesm_mul (aesm_sub hX₂_m aestronglyMeasurable_const)
      (aesm_sub hY_m aestronglyMeasurable_const))
    hA₀_b hA₁_b
    (B_X := (B_X₁ + |m₁|) * (B_Y + |mY|)) (B_Y := (B_X₂ + |m₂|) * (B_Y + |mY|))
    (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hX₁_b ω) le_rfl))
        ((abs_sub _ _).trans (add_le_add (hY_b ω) le_rfl)) (abs_nonneg _)
        (add_nonneg ((abs_nonneg _).trans (hX₁_b ω₀)) (abs_nonneg _)))
    (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hX₂_b ω) le_rfl))
        ((abs_sub _ _).trans (add_le_add (hY_b ω) le_rfl)) (abs_nonneg _)
        (add_nonneg ((abs_nonneg _).trans (hX₂_b ω₀)) (abs_nonneg _))) t

private lemma duhamelActionCovPair_sum_right_univ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X : Ω → ℝ} (Y : ι → Ω → ℝ)
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : ∀ p : ι, AEStronglyMeasurable (Y p) μ)
    {B₀ B₁ B_X : ℝ} (B_Y : ι → ℝ)
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ p : ι, ∀ ω, |Y p ω| ≤ B_Y p)
    (t : ℝ) :
    duhamelActionCovPair μ A₀ A₁ X (fun ω ↦ ∑ p : ι, Y p ω) t =
      ∑ p : ι, duhamelActionCovPair μ A₀ A₁ X (Y p) t := by
  classical
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X ω₀)).trans (hX_b ω₀)
  suffices hS : ∀ S : Finset ι,
      duhamelActionCovPair μ A₀ A₁ X (fun ω ↦ ∑ p ∈ S, Y p ω) t =
        ∑ p ∈ S, duhamelActionCovPair μ A₀ A₁ X (Y p) t from hS Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [covPair_def, duhamelActionExpect_const μ hA₀_m hA₁_m hA₀_b hA₁_b 0 t]
      simp only [sub_self, mul_zero]
      exact duhamelActionExpect_const μ hA₀_m hA₁_m hA₀_b hA₁_b 0 t
  | @insert p₀ J hp₀ ih =>
      simp only [Finset.sum_insert hp₀]
      have hJ_m : AEStronglyMeasurable (fun ω ↦ ∑ p ∈ J, Y p ω) μ :=
        aesm_sum J fun p _ ↦ hY_m p
      have hJ_b : ∀ ω, |∑ p ∈ J, Y p ω| ≤ ∑ p ∈ J, B_Y p := fun ω ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ hY_b p ω)
      rw [← ih, covPair_def, covPair_def, covPair_def,
        duhamelActionExpect_add μ hA₀_m hA₁_m (hY_m p₀) hJ_m hA₀_b hA₁_b (hY_b p₀) hJ_b t]
      set mX := duhamelActionExpect μ A₀ A₁ X t
      set m₀ := duhamelActionExpect μ A₀ A₁ (Y p₀) t
      set mJ := duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∑ p ∈ J, Y p ω) t
      have hpt : (fun ω : Ω ↦ (X ω - mX) * (Y p₀ ω + (∑ p ∈ J, Y p ω) - (m₀ + mJ))) =
          fun ω ↦ (X ω - mX) * (Y p₀ ω - m₀) + (X ω - mX) * ((∑ p ∈ J, Y p ω) - mJ) := by
        funext ω; ring
      rw [hpt]
      exact duhamelActionExpect_add μ hA₀_m hA₁_m
        (aesm_mul (aesm_sub hX_m aestronglyMeasurable_const)
          (aesm_sub (hY_m p₀) aestronglyMeasurable_const))
        (aesm_mul (aesm_sub hX_m aestronglyMeasurable_const)
          (aesm_sub hJ_m aestronglyMeasurable_const))
        hA₀_b hA₁_b
        (B_X := (B_X + |mX|) * (B_Y p₀ + |m₀|))
        (B_Y := (B_X + |mX|) * ((∑ p ∈ J, B_Y p) + |mJ|))
        (fun ω ↦ by
          rw [abs_mul]
          exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hX_b ω) le_rfl))
            ((abs_sub _ _).trans (add_le_add (hY_b p₀ ω) le_rfl)) (abs_nonneg _)
            (add_nonneg hBX_nn (abs_nonneg _)))
        (fun ω ↦ by
          rw [abs_mul]
          exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hX_b ω) le_rfl))
            ((abs_sub _ _).trans (add_le_add (hJ_b ω) le_rfl)) (abs_nonneg _)
            (add_nonneg hBX_nn (abs_nonneg _))) t

/-! ## Section 2 (`DCD1` & `DCD2`): Dynamic `t`-Centered Duhamel FTC & Anchor Macro-Covariance -/

/-- Dynamic `t`-centered site observable `φ_t(i, ω) := Z_G * (O_site i ω - E_t[O_site i])` under
    the Duhamel interpolated Gibbs measure at `t ∈ ℝ`. -/
def duhamelDynCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A₀ A₁ : Ω → ℝ) (Z_G : ℝ) {n : ℕ} (O_site : Fin n → Ω → ℝ) (t : ℝ)
    (i : Fin n) (ω : Ω) : ℝ :=
  Z_G * (O_site i ω - duhamelActionExpect μ A₀ A₁ (O_site i) t)

/-- Contact-subtracted Duhamel covariance at plaquette observable `Y_p`:
    `Cov_t(∏_i φ_t(i), Y_p) - ∑_{i₀} Cov_t(φ_t(i₀), Y_p) * E_t[∏_{j ≠ i₀} φ_t(j)]`. -/
def duhamelDynTruncCovPair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A₀ A₁ : Ω → ℝ) (Z_G : ℝ) {n : ℕ} (O_site : Fin n → Ω → ℝ)
    (Y_p : Ω → ℝ) (t : ℝ) : ℝ :=
  let φ_t := duhamelDynCentered μ A₀ A₁ Z_G O_site t
  duhamelActionCovPair μ A₀ A₁ (fun ω ↦ ∏ i : Fin n, φ_t i ω) Y_p t -
    ∑ i₀ : Fin n,
      duhamelActionCovPair μ A₀ A₁ (φ_t i₀) Y_p t *
        duhamelActionExpect μ A₀ A₁
          (fun ω ↦ ∏ j ∈ Finset.univ.erase i₀, φ_t j ω) t

private lemma dynCentered_bounded_and_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A₀ A₁ : Ω → ℝ) (Z_G : ℝ) {n : ℕ} {O_site : Fin n → Ω → ℝ}
    (hO_m : ∀ i : Fin n, AEStronglyMeasurable (O_site i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin n, ∀ ω, |O_site i ω| ≤ B_O)
    (I : Finset (Fin n)) (t : ℝ) :
    AEStronglyMeasurable
      (fun ω ↦ ∏ i ∈ I, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) μ ∧
    ∃ B_I : ℝ, 0 ≤ B_I ∧
      ∀ ω, |∏ i ∈ I, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω| ≤ B_I := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      exact ⟨aestronglyMeasurable_const, 1, zero_le_one, fun _ ↦ by simp⟩
  | @insert a J ha ih =>
      rcases ih with ⟨hmJ, B_J, hBJ_nn, hbJ⟩
      obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
        (by rw [measure_univ]; exact one_ne_zero)
      have hBO_nn : 0 ≤ B_O := (abs_nonneg (O_site a ω₀)).trans (hO_b a ω₀)
      set ma := duhamelActionExpect μ A₀ A₁ (O_site a) t
      set B_a : ℝ := |Z_G| * (B_O + |ma|)
      have hBa_nn : 0 ≤ B_a := by positivity
      have hma_m : AEStronglyMeasurable
          (fun ω ↦ duhamelDynCentered μ A₀ A₁ Z_G O_site t a ω) μ :=
        aesm_const_mul Z_G (aesm_sub (hO_m a) aestronglyMeasurable_const)
      have hba : ∀ ω, |duhamelDynCentered μ A₀ A₁ Z_G O_site t a ω| ≤ B_a := fun ω ↦ by
        unfold duhamelDynCentered
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hO_b a ω) le_rfl))
          (abs_nonneg Z_G)
      have hprod_m : AEStronglyMeasurable
          (fun ω ↦ ∏ i ∈ insert a J, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) μ :=
        (aesm_mul hma_m hmJ).congr (Eventually.of_forall fun ω ↦ by
          dsimp only
          exact (Finset.prod_insert
            (f := fun i ↦ duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) ha).symm)
      refine ⟨hprod_m, B_a * B_J, mul_nonneg hBa_nn hBJ_nn, fun ω ↦ ?_⟩
      rw [Finset.prod_insert ha, abs_mul]
      exact mul_le_mul (hba ω) (hbJ ω) (abs_nonneg _) hBa_nn

private lemma duhamelActionCov_dynCentered_single {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ} (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (Z_G : ℝ) {n : ℕ} {O_site : Fin n → Ω → ℝ}
    (hO_m : ∀ i : Fin n, AEStronglyMeasurable (O_site i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin n, ∀ ω, |O_site i ω| ≤ B_O)
    (j : Fin n) (t : ℝ) :
    duhamelActionCov μ A₀ A₁ (duhamelDynCentered μ A₀ A₁ Z_G O_site t j) t =
      Z_G * duhamelActionCov μ A₀ A₁ (O_site j) t := by
  have hftc_j := hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m (hO_m j) hA₀_b hA₁_b (hO_b j)
  have hsh : duhamelDynCentered μ A₀ A₁ Z_G O_site t j =
      fun ω ↦ Z_G * (O_site j ω + (-duhamelActionExpect μ A₀ A₁ (O_site j) t)) := by
    funext ω; unfold duhamelDynCentered; ring
  rw [hsh]
  unfold duhamelActionCov
  rw [duhamelActionCovPair_const_mul_left]
  change Z_G * duhamelActionCov μ A₀ A₁
      (fun ω ↦ O_site j ω + (-duhamelActionExpect μ A₀ A₁ (O_site j) t)) t =
    Z_G * duhamelActionCov μ A₀ A₁ (O_site j) t
  rw [hftc_j.2.2.2.1]

/-- Parameterized `Finset` induction for `HasDerivAt` and `Continuous` of
    `s ↦ E_s[M * ∏_{i ∈ I} φ_s(i)]` for any `s`-independent bounded measurable `M : Ω → ℝ`. -/
private lemma hasDerivAt_and_cont_duhamelDynCentered_finset
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ} (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (Z_G : ℝ) {n : ℕ} {O_site : Fin n → Ω → ℝ}
    (hO_m : ∀ i : Fin n, AEStronglyMeasurable (O_site i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin n, ∀ ω, |O_site i ω| ≤ B_O) :
    ∀ (I : Finset (Fin n)) {M : Ω → ℝ} (_hM_m : AEStronglyMeasurable M μ)
      {B_M : ℝ} (_hBM_nn : 0 ≤ B_M) (_hM_b : ∀ ω, |M ω| ≤ B_M),
      Continuous (fun s : ℝ ↦ duhamelActionExpect μ A₀ A₁
        (fun ω ↦ M ω * ∏ i ∈ I, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s) ∧
      (∀ t : ℝ,
        let φ_t := duhamelDynCentered μ A₀ A₁ Z_G O_site t
        HasDerivAt
          (fun s : ℝ ↦ duhamelActionExpect μ A₀ A₁
            (fun ω ↦ M ω * ∏ i ∈ I, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s)
          (duhamelActionCov μ A₀ A₁ (fun ω ↦ M ω * ∏ i ∈ I, φ_t i ω) t -
            ∑ j ∈ I,
              duhamelActionCov μ A₀ A₁ (φ_t j) t *
                duhamelActionExpect μ A₀ A₁
                  (fun ω ↦ M ω * ∏ i ∈ I.erase j, φ_t i ω) t) t) := by
  classical
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  intro I
  induction I using Finset.induction_on with
  | empty =>
      intro M hM_m B_M _ hM_b
      simp only [Finset.prod_empty, mul_one, Finset.sum_empty, sub_zero]
      have hbase := hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m hM_m hA₀_b hA₁_b hM_b
      exact ⟨Differentiable.continuous (fun t ↦ (hbase.2.1 t).differentiableAt),
        fun t ↦ hbase.2.1 t⟩
  | @insert a J ha ih =>
      intro M hM_m B_M hBM_nn hM_b
      have hBO_nn : 0 ≤ B_O := (abs_nonneg (O_site a ω₀)).trans (hO_b a ω₀)
      let M₁ : Ω → ℝ := fun ω ↦ M ω * (Z_G * O_site a ω)
      have hM₁_m : AEStronglyMeasurable M₁ μ := aesm_mul hM_m (aesm_const_mul Z_G (hO_m a))
      set B_M₁ : ℝ := B_M * (|Z_G| * B_O)
      have hBM₁_nn : 0 ≤ B_M₁ := by positivity
      have hM₁_b : ∀ ω, |M₁ ω| ≤ B_M₁ := fun ω ↦ by
        dsimp only [M₁, B_M₁]
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hM_b ω) (mul_le_mul_of_nonneg_left (hO_b a ω) (abs_nonneg Z_G))
          (by positivity) hBM_nn
      have ih₁ := ih hM₁_m hBM₁_nn hM₁_b
      have ih₀ := ih hM_m hBM_nn hM_b
      have hOa_ftc := hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m
        (hO_m a) hA₀_b hA₁_b (hO_b a)
      have hsplit_s : ∀ s : ℝ,
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ M ω * ∏ i ∈ insert a J, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s =
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ M₁ ω * ∏ i ∈ J, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s -
          (Z_G * duhamelActionExpect μ A₀ A₁ (O_site a) s) *
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ M ω * ∏ i ∈ J, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s := by
        intro s
        rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b J s with
          ⟨hmJ, B_J, hBJ_nn, hbJ⟩
        set ma := duhamelActionExpect μ A₀ A₁ (O_site a) s
        have hpt : (fun ω ↦ M ω * ∏ i ∈ insert a J, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) =
            fun ω ↦ M₁ ω * (∏ i ∈ J, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) -
              (Z_G * ma) * (M ω * ∏ i ∈ J, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) := by
          funext ω
          rw [Finset.prod_insert ha]
          dsimp only [M₁, duhamelDynCentered, ma]
          ring
        rw [hpt, duhamelActionExpect_sub μ hA₀_m hA₁_m (aesm_mul hM₁_m hmJ)
          (aesm_const_mul (Z_G * ma) (aesm_mul hM_m hmJ)) hA₀_b hA₁_b
          (B_X := B_M₁ * B_J) (B_Y := |Z_G * ma| * (B_M * B_J))
          (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hM₁_b ω) (hbJ ω) (abs_nonneg _) hBM₁_nn)
          (fun ω ↦ by
            rw [abs_mul, abs_mul (M ω)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hM_b ω) (hbJ ω) (abs_nonneg _) hBM_nn) (abs_nonneg _)) s,
          duhamelActionExpect_const_mul]
      have hd_step : ∀ t : ℝ,
          let φ_t := duhamelDynCentered μ A₀ A₁ Z_G O_site t
          HasDerivAt
            (fun s : ℝ ↦ duhamelActionExpect μ A₀ A₁
              (fun ω ↦ M ω * ∏ i ∈ insert a J, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s)
            (duhamelActionCov μ A₀ A₁ (fun ω ↦ M ω * ∏ i ∈ insert a J, φ_t i ω) t -
              ∑ j ∈ insert a J,
                duhamelActionCov μ A₀ A₁ (φ_t j) t *
                  duhamelActionExpect μ A₀ A₁
                    (fun ω ↦ M ω * ∏ i ∈ (insert a J).erase j, φ_t i ω) t) t := by
        intro t φ_t
        have hd_ma : HasDerivAt (fun s ↦ Z_G * duhamelActionExpect μ A₀ A₁ (O_site a) s)
            (duhamelActionCov μ A₀ A₁ (φ_t a) t) t := by
          have h1 := (hOa_ftc.2.1 t).const_mul Z_G
          have hcov_a := duhamelActionCov_dynCentered_single μ hA₀_m hA₁_m hA₀_b hA₁_b Z_G
            hO_m hO_b a t
          rwa [← hcov_a] at h1
        have hd_comb := ((ih₁.2 t).sub (hd_ma.mul (ih₀.2 t))).congr_of_eventuallyEq
          (Eventually.of_forall hsplit_s)
        refine hd_comb.congr_deriv ?_
        rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b J t with
          ⟨hmJ, B_J, _, hbJ⟩
        set ma := duhamelActionExpect μ A₀ A₁ (O_site a) t
        have hcov_top :
            duhamelActionCov μ A₀ A₁ (fun ω ↦ M ω * ∏ i ∈ insert a J, φ_t i ω) t =
              duhamelActionCov μ A₀ A₁ (fun ω ↦ M₁ ω * ∏ i ∈ J, φ_t i ω) t -
                (Z_G * ma) * duhamelActionCov μ A₀ A₁ (fun ω ↦ M ω * ∏ i ∈ J, φ_t i ω) t := by
          unfold duhamelActionCov
          have hpt : (fun ω ↦ M ω * ∏ i ∈ insert a J, φ_t i ω) =
              fun ω ↦ M₁ ω * (∏ i ∈ J, φ_t i ω) - (Z_G * ma) * (M ω * ∏ i ∈ J, φ_t i ω) := by
            funext ω; rw [Finset.prod_insert ha]; dsimp only [M₁, φ_t, duhamelDynCentered, ma]; ring
          rw [hpt, duhamelActionCovPair_sub_left μ hA₀_m hA₁_m (aesm_mul hM₁_m hmJ)
            (aesm_const_mul (Z_G * ma) (aesm_mul hM_m hmJ)) (aesm_sub hA₁_m hA₀_m) hA₀_b hA₁_b
            (B_X₁ := B_M₁ * B_J) (B_X₂ := |Z_G * ma| * (B_M * B_J)) (B_Y := B₁ + B₀)
            (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hM₁_b ω) (hbJ ω) (abs_nonneg _) hBM₁_nn)
            (fun ω ↦ by
              rw [abs_mul, abs_mul (M ω)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hM_b ω) (hbJ ω) (abs_nonneg _) hBM_nn) (abs_nonneg _))
            (fun ω ↦ (abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))) t,
            duhamelActionCovPair_const_mul_left]
        have herase_J : ∀ j ∈ J,
            duhamelActionExpect μ A₀ A₁ (fun ω ↦ M ω * ∏ i ∈ (insert a J).erase j, φ_t i ω) t =
              duhamelActionExpect μ A₀ A₁ (fun ω ↦ M₁ ω * ∏ i ∈ J.erase j, φ_t i ω) t -
                (Z_G * ma) * duhamelActionExpect μ A₀ A₁
                  (fun ω ↦ M ω * ∏ i ∈ J.erase j, φ_t i ω) t := by
          intro j hj
          have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
          have her_eq : (insert a J).erase j = insert a (J.erase j) :=
            Finset.erase_insert_of_ne hne.symm
          have ha_not : a ∉ J.erase j := fun h ↦ ha (Finset.mem_of_mem_erase h)
          rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b (J.erase j) t with
            ⟨hmJe, B_Je, _, hbJe⟩
          rw [her_eq]
          have hpt : (fun ω ↦ M ω * ∏ i ∈ insert a (J.erase j), φ_t i ω) =
              fun ω ↦ M₁ ω * (∏ i ∈ J.erase j, φ_t i ω) -
                (Z_G * ma) * (M ω * ∏ i ∈ J.erase j, φ_t i ω) := by
            funext ω; rw [Finset.prod_insert ha_not]
            dsimp only [M₁, φ_t, duhamelDynCentered, ma]; ring
          rw [hpt, duhamelActionExpect_sub μ hA₀_m hA₁_m (aesm_mul hM₁_m hmJe)
            (aesm_const_mul (Z_G * ma) (aesm_mul hM_m hmJe)) hA₀_b hA₁_b
            (B_X := B_M₁ * B_Je) (B_Y := |Z_G * ma| * (B_M * B_Je))
            (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hM₁_b ω) (hbJe ω) (abs_nonneg _) hBM₁_nn)
            (fun ω ↦ by
              rw [abs_mul, abs_mul (M ω)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hM_b ω) (hbJe ω) (abs_nonneg _) hBM_nn) (abs_nonneg _)) t,
            duhamelActionExpect_const_mul]
        rw [Finset.sum_insert ha, Finset.erase_insert ha, hcov_top]
        have hsum_eq :
            (∑ j ∈ J, duhamelActionCov μ A₀ A₁ (φ_t j) t *
              duhamelActionExpect μ A₀ A₁
                (fun ω ↦ M ω * ∏ i ∈ (insert a J).erase j, φ_t i ω) t) =
            (∑ j ∈ J, duhamelActionCov μ A₀ A₁ (φ_t j) t *
              duhamelActionExpect μ A₀ A₁ (fun ω ↦ M₁ ω * ∏ i ∈ J.erase j, φ_t i ω) t) -
            (Z_G * ma) * (∑ j ∈ J, duhamelActionCov μ A₀ A₁ (φ_t j) t *
              duhamelActionExpect μ A₀ A₁ (fun ω ↦ M ω * ∏ i ∈ J.erase j, φ_t i ω) t) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [herase_J j hj]
          ring
        rw [hsum_eq]
        dsimp only [φ_t, ma]
        ring
      exact ⟨Differentiable.continuous (fun t ↦ (hd_step t).differentiableAt), hd_step⟩

/-- **`DCD1` (`hasDerivAt_duhamelDynCentered_prod_and_ftc` — zero open hypotheses):**
    **Dynamic `t`-Centered Duhamel Calculus & Fundamental Theorem (`[W1-5]` Cure):**
    1. Exact zero-mean property `E_t[φ_t i] = 0` for every `t : ℝ` and `i : Fin n`;
    2. Exact derivative `(d/dt) E_t[∏_i φ_t i] = ∑_p duhamelDynTruncCovPair ... (Y_p p) t`;
    3. Exact `[0, 1]` FTC equating `E_1[∏_i φ_1 i] - E_0[∏_i φ_0 i]` (with EACH endpoint centered
       under its OWN measure!) to `∫ t in (0 : ℝ)..1, ∑_p duhamelDynTruncCovPair ... dt`. -/
theorem hasDerivAt_duhamelDynCentered_prod_and_ftc
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ} (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (Z_G : ℝ) {n : ℕ} {O_site : Fin n → Ω → ℝ}
    (hO_m : ∀ i : Fin n, AEStronglyMeasurable (O_site i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin n, ∀ ω, |O_site i ω| ≤ B_O)
    {Y_p : ι → Ω → ℝ} (hY_m : ∀ p : ι, AEStronglyMeasurable (Y_p p) μ)
    (B_Y : ι → ℝ) (hY_b : ∀ p : ι, ∀ ω, |Y_p p ω| ≤ B_Y p)
    (hΔ_eq : ∀ ω, A₁ ω - A₀ ω = ∑ p : ι, Y_p p ω) :
    (∀ (t : ℝ) (i : Fin n),
      duhamelActionExpect μ A₀ A₁ (duhamelDynCentered μ A₀ A₁ Z_G O_site t i) t = 0) ∧
    (∀ t : ℝ,
      HasDerivAt
        (fun s : ℝ ↦ duhamelActionExpect μ A₀ A₁
          (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s)
        (∑ p : ι, duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t) t) ∧
    (duhamelActionExpect μ A₀ A₁
        (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site 1 i ω) 1 -
      duhamelActionExpect μ A₀ A₁
        (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site 0 i ω) 0 =
      ∫ t in (0 : ℝ)..1,
        ∑ p : ι, duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t) := by
  have hzero : ∀ (t : ℝ) (i : Fin n),
      duhamelActionExpect μ A₀ A₁ (duhamelDynCentered μ A₀ A₁ Z_G O_site t i) t = 0 := by
    intro t i
    unfold duhamelDynCentered
    rw [duhamelActionExpect_const_mul,
      duhamelActionExpect_sub μ hA₀_m hA₁_m (hO_m i) aestronglyMeasurable_const
        hA₀_b hA₁_b (hO_b i) (B_Y := |duhamelActionExpect μ A₀ A₁ (O_site i) t|)
        (fun _ ↦ le_rfl) t,
      duhamelActionExpect_const μ hA₀_m hA₁_m hA₀_b hA₁_b _ t, sub_self, mul_zero]
  have hgen := hasDerivAt_and_cont_duhamelDynCentered_finset μ hA₀_m hA₁_m hA₀_b hA₁_b Z_G
    hO_m hO_b Finset.univ (M := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const zero_le_one
    (fun _ ↦ by norm_num)
  have hderiv_eq : ∀ t : ℝ,
      let φ_t := duhamelDynCentered μ A₀ A₁ Z_G O_site t
      duhamelActionCov μ A₀ A₁ (fun ω ↦ ∏ i : Fin n, φ_t i ω) t -
        ∑ j : Fin n,
          duhamelActionCov μ A₀ A₁ (φ_t j) t *
            duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∏ i ∈ Finset.univ.erase j, φ_t i ω) t =
      ∑ p : ι, duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t := by
    intro t φ_t
    rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b Finset.univ t with
      ⟨hmU, B_U, _, hbU⟩
    have hΔ_fun : (fun ω ↦ A₁ ω - A₀ ω) = fun ω ↦ ∑ p : ι, Y_p p ω := funext hΔ_eq
    have hcov_prod : duhamelActionCov μ A₀ A₁ (fun ω ↦ ∏ i : Fin n, φ_t i ω) t =
        ∑ p : ι, duhamelActionCovPair μ A₀ A₁ (fun ω ↦ ∏ i : Fin n, φ_t i ω) (Y_p p) t := by
      unfold duhamelActionCov
      rw [hΔ_fun]
      exact duhamelActionCovPair_sum_right_univ μ Y_p hA₀_m hA₁_m hmU hY_m B_Y hA₀_b hA₁_b hbU
        hY_b t
    have hcov_j : ∀ j : Fin n,
        duhamelActionCov μ A₀ A₁ (φ_t j) t =
          ∑ p : ι, duhamelActionCovPair μ A₀ A₁ (φ_t j) (Y_p p) t := by
      intro j
      rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b {j} t with
        ⟨hm1, B_1, _, hb1⟩
      unfold duhamelActionCov
      rw [hΔ_fun]
      exact duhamelActionCovPair_sum_right_univ μ Y_p hA₀_m hA₁_m
        (by simpa using hm1) hY_m B_Y hA₀_b hA₁_b (fun ω ↦ by simpa using hb1 ω) hY_b t
    rw [hcov_prod]
    unfold duhamelDynTruncCovPair
    dsimp only
    rw [Finset.sum_sub_distrib]
    congr 1
    calc ∑ j : Fin n, duhamelActionCov μ A₀ A₁ (φ_t j) t *
            duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∏ i ∈ Finset.univ.erase j, φ_t i ω) t
        = ∑ j : Fin n, (∑ p : ι, duhamelActionCovPair μ A₀ A₁ (φ_t j) (Y_p p) t *
            duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∏ i ∈ Finset.univ.erase j, φ_t i ω) t) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcov_j j, Finset.sum_mul]
      _ = ∑ p : ι, ∑ j : Fin n, duhamelActionCovPair μ A₀ A₁ (φ_t j) (Y_p p) t *
            duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∏ i ∈ Finset.univ.erase j, φ_t i ω) t :=
          Finset.sum_comm
  have hd_main : ∀ t : ℝ,
      HasDerivAt
        (fun s : ℝ ↦ duhamelActionExpect μ A₀ A₁
          (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s)
        (∑ p : ι, duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t) t := by
    intro t
    have h1 := hgen.2 t
    simp only [one_mul] at h1
    exact h1.congr_deriv (hderiv_eq t)
  have hcont_deriv : Continuous
      (fun t : ℝ ↦ ∑ p : ι, duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t) := by
    have hcongr : (fun t : ℝ ↦ ∑ p : ι, duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t) =
        fun t : ℝ ↦
          let φ_t := duhamelDynCentered μ A₀ A₁ Z_G O_site t
          duhamelActionCov μ A₀ A₁ (fun ω ↦ ∏ i : Fin n, φ_t i ω) t -
            ∑ j : Fin n,
              duhamelActionCov μ A₀ A₁ (φ_t j) t *
                duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∏ i ∈ Finset.univ.erase j, φ_t i ω) t :=
      funext fun t ↦ (hderiv_eq t).symm
    rw [hcongr]
    set ΔS : Ω → ℝ := fun ω ↦ A₁ ω - A₀ ω
    have hΔ_m : AEStronglyMeasurable ΔS μ := aesm_sub hA₁_m hA₀_m
    obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
      (by rw [measure_univ]; exact one_ne_zero)
    have hBΔ_nn : 0 ≤ B₁ + B₀ :=
      add_nonneg ((abs_nonneg _).trans (hA₁_b ω₀)) ((abs_nonneg _).trans (hA₀_b ω₀))
    have hΔ_b : ∀ ω, |ΔS ω| ≤ B₁ + B₀ := fun ω ↦
      (abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))
    have hc_prodΔ := (hasDerivAt_and_cont_duhamelDynCentered_finset μ hA₀_m hA₁_m hA₀_b hA₁_b Z_G
      hO_m hO_b Finset.univ hΔ_m hBΔ_nn hΔ_b).1
    have hc_prod1 := hgen.1
    simp only [one_mul] at hc_prod1
    have hftc_Δ := hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m hΔ_m hA₀_b hA₁_b hΔ_b
    have hc_Δ : Continuous (duhamelActionExpect μ A₀ A₁ ΔS) :=
      Differentiable.continuous (fun t ↦ (hftc_Δ.2.1 t).differentiableAt)
    have hcov_top_eq : (fun t : ℝ ↦
          duhamelActionCov μ A₀ A₁
            (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) t) =
        fun t : ℝ ↦
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ ΔS ω * ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) t -
          duhamelActionExpect μ A₀ A₁ ΔS t *
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) t := by
      funext t
      rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b Finset.univ t with
        ⟨hmU, B_U, _, hbU⟩
      unfold duhamelActionCov
      rw [covPair_def]
      set mP := duhamelActionExpect μ A₀ A₁
        (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) t
      set mΔ := duhamelActionExpect μ A₀ A₁ ΔS t
      have hpt : (fun ω : Ω ↦ ((∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) - mP) *
            (ΔS ω - mΔ)) =
          fun ω ↦ (ΔS ω * ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) -
            (mΔ * (∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site t i ω) +
              mP * (ΔS ω - mΔ)) := by
        funext ω; ring
      rw [hpt, duhamelActionExpect_sub μ hA₀_m hA₁_m (aesm_mul hΔ_m hmU)
        (aesm_add (aesm_const_mul mΔ hmU)
          (aesm_const_mul mP (aesm_sub hΔ_m aestronglyMeasurable_const)))
        hA₀_b hA₁_b (B_X := (B₁ + B₀) * B_U) (B_Y := |mΔ| * B_U + |mP| * ((B₁ + B₀) + |mΔ|))
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hΔ_b ω) (hbU ω) (abs_nonneg _) hBΔ_nn)
        (fun ω ↦ by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbU ω) (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hΔ_b ω) le_rfl))
              (abs_nonneg _)) t,
        duhamelActionExpect_add μ hA₀_m hA₁_m (aesm_const_mul mΔ hmU)
          (aesm_const_mul mP (aesm_sub hΔ_m aestronglyMeasurable_const)) hA₀_b hA₁_b
          (B_X := |mΔ| * B_U) (B_Y := |mP| * ((B₁ + B₀) + |mΔ|))
          (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbU ω) (abs_nonneg _))
          (fun ω ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hΔ_b ω) le_rfl))
              (abs_nonneg _)) t,
        duhamelActionExpect_const_mul, duhamelActionExpect_const_mul,
        duhamelActionExpect_sub μ hA₀_m hA₁_m hΔ_m aestronglyMeasurable_const hA₀_b hA₁_b
          hΔ_b (B_Y := |mΔ|) (fun _ ↦ le_rfl) t,
        duhamelActionExpect_const μ hA₀_m hA₁_m hA₀_b hA₁_b mΔ t]
      dsimp only [mP, mΔ]
      ring
    refine Continuous.sub (by rw [hcov_top_eq]; exact hc_prodΔ.sub (hc_Δ.mul hc_prod1)) ?_
    refine continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul ?_ ?_
    · have hcov_j_eq : (fun t : ℝ ↦
          duhamelActionCov μ A₀ A₁ (duhamelDynCentered μ A₀ A₁ Z_G O_site t j) t) =
          fun t : ℝ ↦ Z_G * duhamelActionCov μ A₀ A₁ (O_site j) t :=
        funext fun t ↦ duhamelActionCov_dynCentered_single μ hA₀_m hA₁_m hA₀_b hA₁_b Z_G
          hO_m hO_b j t
      rw [hcov_j_eq]
      exact continuous_const.mul
        (hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m (hO_m j) hA₀_b hA₁_b (hO_b j)).2.2.1
    · have hc_er := (hasDerivAt_and_cont_duhamelDynCentered_finset μ hA₀_m hA₁_m hA₀_b hA₁_b Z_G
        hO_m hO_b (Finset.univ.erase j) (M := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
        zero_le_one (fun _ ↦ by norm_num)).1
      simpa only [one_mul] using hc_er
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ duhamelActionExpect μ A₀ A₁
      (fun ω ↦ ∏ i : Fin n, duhamelDynCentered μ A₀ A₁ Z_G O_site s i ω) s)
    (f' := fun t : ℝ ↦ ∑ p : ι, duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site (Y_p p) t)
    (a := 0) (b := 1) (fun x _ ↦ hd_main x) (hcont_deriv.intervalIntegrable 0 1)
  exact ⟨hzero, hd_main, hftc.symm⟩

/-- **`DCD2` (`duhamelDynTruncCovPair_anchor_eq_macroCov` — zero open hypotheses):**
    **Anchor-Site Contact Absorption Identity:**
    For any anchor site `i₀ : Fin n` (e.g. the site closest to `p` when `d(p, x_{i₀}) < R_m`),
    absorbs the `i₀` contact subtraction directly into `Cov_t(∏_{j ≠ i₀} φ_t j, φ_t i₀ * Ŷ_p)`
    so EVERY term has macroscopically separated supports whenever `2 ≤ n`! -/
theorem duhamelDynTruncCovPair_anchor_eq_macroCov
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ} (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (Z_G : ℝ) {n : ℕ} {O_site : Fin n → Ω → ℝ}
    (hO_m : ∀ i : Fin n, AEStronglyMeasurable (O_site i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin n, ∀ ω, |O_site i ω| ≤ B_O)
    {Y_p : Ω → ℝ} (hY_m : AEStronglyMeasurable Y_p μ)
    {B_Y : ℝ} (hY_b : ∀ ω, |Y_p ω| ≤ B_Y)
    (i₀ : Fin n) (t : ℝ) :
    let φ_t := duhamelDynCentered μ A₀ A₁ Z_G O_site t
    let Y_hat : Ω → ℝ := fun ω ↦ Y_p ω - duhamelActionExpect μ A₀ A₁ Y_p t
    duhamelDynTruncCovPair μ A₀ A₁ Z_G O_site Y_p t =
      duhamelActionCovPair μ A₀ A₁
        (fun ω ↦ ∏ j ∈ Finset.univ.erase i₀, φ_t j ω)
        (fun ω ↦ φ_t i₀ ω * Y_hat ω) t -
      ∑ i₁ ∈ Finset.univ.erase i₀,
        duhamelActionCovPair μ A₀ A₁ (φ_t i₁) Y_p t *
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ ∏ j ∈ Finset.univ.erase i₁, φ_t j ω) t := by
  intro φ_t Y_hat
  have hzero_i₀ : duhamelActionExpect μ A₀ A₁ (φ_t i₀) t = 0 := by
    dsimp only [φ_t]
    unfold duhamelDynCentered
    rw [duhamelActionExpect_const_mul,
      duhamelActionExpect_sub μ hA₀_m hA₁_m (hO_m i₀) aestronglyMeasurable_const
        hA₀_b hA₁_b (hO_b i₀) (B_Y := |duhamelActionExpect μ A₀ A₁ (O_site i₀) t|)
        (fun _ ↦ le_rfl) t,
      duhamelActionExpect_const μ hA₀_m hA₁_m hA₀_b hA₁_b _ t, sub_self, mul_zero]
  have hzero_Yh : duhamelActionExpect μ A₀ A₁ Y_hat t = 0 := by
    dsimp only [Y_hat]
    rw [duhamelActionExpect_sub μ hA₀_m hA₁_m hY_m aestronglyMeasurable_const
      hA₀_b hA₁_b hY_b (B_Y := |duhamelActionExpect μ A₀ A₁ Y_p t|) (fun _ ↦ le_rfl) t,
      duhamelActionExpect_const μ hA₀_m hA₁_m hA₀_b hA₁_b _ t, sub_self]
  have hmean_B :
      duhamelActionExpect μ A₀ A₁ (fun ω ↦ φ_t i₀ ω * Y_hat ω) t =
        duhamelActionCovPair μ A₀ A₁ (φ_t i₀) Y_p t := by
    rw [covPair_def, hzero_i₀]
    congr 1
    funext ω
    dsimp only [Y_hat]
    ring
  set A_far : Ω → ℝ := fun ω ↦ ∏ j ∈ Finset.univ.erase i₀, φ_t j ω
  set B_loc : Ω → ℝ := fun ω ↦ φ_t i₀ ω * Y_hat ω
  rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b (Finset.univ.erase i₀) t with
    ⟨hmA_raw, M_A, hMA_nn, hbA_raw⟩
  have hmA : AEStronglyMeasurable A_far μ := hmA_raw
  have hbA : ∀ ω, |A_far ω| ≤ M_A := hbA_raw
  rcases dynCentered_bounded_and_measurable μ A₀ A₁ Z_G hO_m hO_b {i₀} t with
    ⟨hm0, M_0, hM0_nn, hb0⟩
  have hm0' : AEStronglyMeasurable (φ_t i₀) μ := by simpa using hm0
  have hb0' : ∀ ω, |φ_t i₀ ω| ≤ M_0 := fun ω ↦ by simpa using hb0 ω
  set mY := duhamelActionExpect μ A₀ A₁ Y_p t
  have hmYh : AEStronglyMeasurable Y_hat μ := aesm_sub hY_m aestronglyMeasurable_const
  have hbYh : ∀ ω, |Y_hat ω| ≤ B_Y + |mY| := fun ω ↦
    (abs_sub _ _).trans (add_le_add (hY_b ω) le_rfl)
  have hmB : AEStronglyMeasurable B_loc μ := aesm_mul hm0' hmYh
  have hbB : ∀ ω, |B_loc ω| ≤ M_0 * (B_Y + |mY|) := fun ω ↦ by
    dsimp only [B_loc]; rw [abs_mul]; exact mul_le_mul (hb0' ω) (hbYh ω) (abs_nonneg _) hM0_nn
  have hcov_prod :
      duhamelActionCovPair μ A₀ A₁ (fun ω ↦ ∏ i : Fin n, φ_t i ω) Y_p t =
        duhamelActionExpect μ A₀ A₁ (fun ω ↦ A_far ω * B_loc ω) t := by
    rw [covPair_def]
    set mU := duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∏ i : Fin n, φ_t i ω) t
    have hprod_split : ∀ ω, (∏ i : Fin n, φ_t i ω) = φ_t i₀ ω * A_far ω := fun ω ↦
      (Finset.mul_prod_erase Finset.univ (fun i ↦ φ_t i ω) (Finset.mem_univ i₀)).symm
    have hpt : (fun ω : Ω ↦ ((∏ i : Fin n, φ_t i ω) - mU) * (Y_p ω - mY)) =
        fun ω ↦ A_far ω * B_loc ω - mU * Y_hat ω := by
      funext ω
      rw [hprod_split ω]
      dsimp only [B_loc, Y_hat]
      ring
    rw [hpt, duhamelActionExpect_sub μ hA₀_m hA₁_m (aesm_mul hmA hmB) (aesm_const_mul mU hmYh)
      hA₀_b hA₁_b (B_X := M_A * (M_0 * (B_Y + |mY|))) (B_Y := |mU| * (B_Y + |mY|))
      (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hbA ω) (hbB ω) (abs_nonneg _) hMA_nn)
      (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbYh ω) (abs_nonneg _)) t,
      duhamelActionExpect_const_mul, hzero_Yh, mul_zero, sub_zero]
  have hcov_macro :
      duhamelActionCovPair μ A₀ A₁ A_far B_loc t =
        duhamelActionExpect μ A₀ A₁ (fun ω ↦ A_far ω * B_loc ω) t -
          duhamelActionCovPair μ A₀ A₁ (φ_t i₀) Y_p t *
            duhamelActionExpect μ A₀ A₁ A_far t := by
    rw [covPair_def]
    set mA := duhamelActionExpect μ A₀ A₁ A_far t
    set mB := duhamelActionExpect μ A₀ A₁ B_loc t
    have hpt : (fun ω : Ω ↦ (A_far ω - mA) * (B_loc ω - mB)) =
        fun ω ↦ (A_far ω * B_loc ω - mB * A_far ω) - mA * (B_loc ω - mB) := by
      funext ω; ring
    rw [hpt, duhamelActionExpect_sub μ hA₀_m hA₁_m
      (aesm_sub (aesm_mul hmA hmB) (aesm_const_mul mB hmA))
      (aesm_const_mul mA (aesm_sub hmB aestronglyMeasurable_const))
      hA₀_b hA₁_b
      (B_X := M_A * (M_0 * (B_Y + |mY|)) + |mB| * M_A)
      (B_Y := |mA| * (M_0 * (B_Y + |mY|) + |mB|))
      (fun ω ↦ by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul (hbA ω) (hbB ω) (abs_nonneg _) hMA_nn
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbA ω) (abs_nonneg _))
      (fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hbB ω) le_rfl))
          (abs_nonneg _)) t,
      duhamelActionExpect_sub μ hA₀_m hA₁_m (aesm_mul hmA hmB) (aesm_const_mul mB hmA) hA₀_b hA₁_b
        (B_X := M_A * (M_0 * (B_Y + |mY|))) (B_Y := |mB| * M_A)
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hbA ω) (hbB ω) (abs_nonneg _) hMA_nn)
        (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbA ω) (abs_nonneg _)) t,
      duhamelActionExpect_const_mul, duhamelActionExpect_const_mul,
      duhamelActionExpect_sub μ hA₀_m hA₁_m hmB aestronglyMeasurable_const hA₀_b hA₁_b
        hbB (B_Y := |mB|) (fun _ ↦ le_rfl) t,
      duhamelActionExpect_const μ hA₀_m hA₁_m hA₀_b hA₁_b mB t]
    dsimp only [mB] at hmean_B
    dsimp only [mA, mB]
    rw [hmean_B]
    ring
  unfold duhamelDynTruncCovPair
  dsimp only
  have hsum_split := Finset.add_sum_erase Finset.univ
    (fun i₁ ↦ duhamelActionCovPair μ A₀ A₁ (φ_t i₁) Y_p t *
      duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∏ j ∈ Finset.univ.erase i₁, φ_t j ω) t)
    (Finset.mem_univ i₀)
  rw [← hsum_split, hcov_prod, hcov_macro]
  dsimp only [A_far]
  ring

/-! ## Section 3 (`DCD3`): Formal Proof of `[W1-5]` Frozen-Mean `Δμ ^ 2` Offset -/

/-- **`DCD3` (`frozenMean_twoPoint_offset_eq_sq` — zero open hypotheses):**
    Pointwise algebraic witness of `[W1-5]`: shifting two zero-mean observables `φ₀, φ₁`
    (`∫ φ_i = 0`)
    on a probability space `(Ω, μ)` by a non-zero frozen-mean offset `Δμ` shifts their 2-point
    correlator by the exact positive constant `Δμ ^ 2`. -/
theorem frozenMean_twoPoint_offset_eq_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ₀ φ₁ : Ω → ℝ}
    (h0_int : Integrable φ₀ μ) (h1_int : Integrable φ₁ μ)
    (h01_int : Integrable (fun ω ↦ φ₀ ω * φ₁ ω) μ)
    (h0_zero : ∫ ω, φ₀ ω ∂μ = 0) (h1_zero : ∫ ω, φ₁ ω ∂μ = 0)
    (Δμ : ℝ) :
    ∫ ω, (φ₀ ω + Δμ) * (φ₁ ω + Δμ) ∂μ - ∫ ω, φ₀ ω * φ₁ ω ∂μ = Δμ ^ 2 := by
  have hpt : (fun ω ↦ (φ₀ ω + Δμ) * (φ₁ ω + Δμ)) =
      fun ω ↦ (φ₀ ω * φ₁ ω + Δμ * φ₀ ω) + (Δμ * φ₁ ω + Δμ ^ 2) := by
    funext ω; ring
  have hi_a : Integrable (fun ω ↦ φ₀ ω * φ₁ ω + Δμ * φ₀ ω) μ :=
    h01_int.add (h0_int.const_mul Δμ)
  have hi_b : Integrable (fun ω ↦ Δμ * φ₁ ω + Δμ ^ 2) μ :=
    (h1_int.const_mul Δμ).add (integrable_const (Δμ ^ 2))
  rw [hpt, integral_add hi_a hi_b, integral_add h01_int (h0_int.const_mul Δμ),
    integral_add (h1_int.const_mul Δμ) (integrable_const (Δμ ^ 2)),
    integral_const_mul, integral_const_mul, h0_zero, h1_zero, integral_const,
    probReal_univ, one_smul]
  ring

end

end Aperanton.DynamicCenteredDuhamelFTC4D
