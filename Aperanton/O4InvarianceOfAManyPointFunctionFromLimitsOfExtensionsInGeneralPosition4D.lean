/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D

/-!
# `O(4)` invariance of a many-point function, from limits of bounded extensions at the
configurations in general position

WHAT IT BINDS. The roots
`RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D` (`scaleCoord`,
`rotPlane`, `AnalyticAlongSines`, `eq_of_analyticAlongSines_of_eq_below`),
`RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D` (`strip`,
`circleCoeff`, `exists_differentiableOn_strip_of_separately`),
`O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D`
(`symmetrySubmonoid`) and
`O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D` (`ReadByWords`,
`permConf`, `scale_exchange`).

WHAT IT PROVES.
* `readByWords_bounded`: THE CONTROL OF `ReadByWords`. A function read by the words of a system
  with the growth bound is bounded in `s` on the whole line, at every `w`. A many-point function
  that is not bounded where two points that differ in the coordinate `0` alone are scaled
  together is therefore not read by words at that configuration: the hypothesis `hread` of
  `o4_invariant_of_words_of_one_direction` is met only by functions bounded at coincidences.
* `exists_periodic_extension_of_tendsto`: THE LIMIT. Functions `Φ n` differentiable on the strip
  of half width `1`, of period `2π`, bounded there by one `M`, that converge at every real point
  to a continuous `P`: then `P` is the restriction of a function differentiable on the strip of
  half width `1 / 4`, of period `2π`, bounded by `M` times the sum of `exp (-|n| / 4)`.
* `analyticAlongSines_of_limits`, `analyticAlongSines_diag_of_limits`: a continuous function
  that on every window `|Im z| < ρ`, `|Re z| < T` is the limit at the real points of functions
  differentiable and bounded by one constant on the window is analytic along sines; the same
  for the diagonal of a function of two variables with such limits in each variable, the bound
  uniform in the other variable on bounded sets.
* `rot_eq_of_general_position`: the turn in the plane `μ`, `ν` is a symmetry of `S` at a
  configuration of distinct points `x`, from analyticity along sines of the scalings AT THE
  CONFIGURATIONS WHOSE COORDINATES ALONG THE SCALED AXIS ARE PAIRWISE DISTINCT, continuity, the
  turn at short separations, and `x` in the closure of the configurations in general position
  whose turn is in general position.
* `mem_closure_genPos`: every configuration of `SpacetimeN k` is in that closure, for the turn of
  cosine `3 / 5` and sine `4 / 5` in the plane of the axes `0`, `1`.
* `o4_invariant_of_limits_in_one_direction`: `S (o4EquivN k Q x) = S x` FOR EVERY `Q` OF `O(4)`
  AND EVERY CONFIGURATION `x` OF DISTINCT POINTS, from `hC` (continuity on the configurations of
  distinct points), `hperm` (the 24 permutations of the axes), `hR` (the one turn at the
  configurations under `r₁`) and `hE`: at every configuration whose coordinates `0` are pairwise
  distinct, on every window, the function `s ↦ S (scaleCoord 0 (exp s) (scaleCoord 1 (exp w) x))`
  is the limit at the real points of functions differentiable and bounded by one constant on the
  window, the constant uniform in `|w| ≤ T`.

THE FIELD IT WORKS TOWARDS. The midpoint conjunct of `CoverSpanningCutSetLayer2AHyp`
(`TestFreeOffDiagMidpointHyp`): the invariance of its kernels under `O(4)`. The hypothesis `hE` is
the form in which the words of bumps of a system of words supply the analyticity: a word of
smeared letters keeps a margin in time between its letters, so a function of points is a limit
of words on each window and is read by them at the configurations whose times are pairwise
distinct.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

namespace Aperanton.O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D

open Set Filter Topology
open scoped Real
open Aperanton.MellinGap (WordSystem)
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4Equiv4 o4EquivN)
open Aperanton.ContinuumO4Restoration4D (rot01Matrix rot01Orthogonal
  closedSubmonoid_perm_and_rot01_eq_top)
open Aperanton.LatticeGroup4D (SignedPerm4)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
open Aperanton.RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
open Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D

noncomputable section

/-! ## The control of `ReadByWords` -/

/-- **The control.** A function read by the words of a system with the growth bound is bounded
    in `s` on the whole line, at every `w`. -/
theorem readByWords_bounded {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Gen Let : Type*} (W : WordSystem K Gen Let) {ord : Let → ℕ} {nu : Let → ℝ} {cG : ℝ}
    {β : ℕ} (hG : W.Growth ord nu cG β) {h : ℝ → ℝ → ℝ} (hread : ReadByWords W ord nu h)
    (w : ℝ) : ∃ B : ℝ, ∀ s : ℝ, |h s w| ≤ B := by
  obtain ⟨r, τ, hτ, hT⟩ := hread
  obtain ⟨U, V, N, hw⟩ := hT |w|
  obtain ⟨a, u, -, -, -, hs⟩ := hw w le_rfl
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s : ℝ,
      ‖W.vec (W.wg r a (fun j ↦ Real.exp s * τ j))‖ ≤ C :=
    ⟨_, fun s ↦ hG.bound r a _ fun j ↦ mul_pos (Real.exp_pos s) (hτ j)⟩
  refine ⟨‖u‖ * C, fun s ↦ ?_⟩
  have h2 : ‖((h s w : ℝ) : ℂ)‖ = |h s w| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← h2, hs s]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC s) (norm_nonneg u))

/-! ## The limit of periodic functions bounded on a strip -/

/-- The norm of a character on a strip. -/
theorem norm_cexp_I_mul_le (m : ℤ) {z : ℂ} {b : ℝ} (hz : z ∈ strip b) :
    ‖Complex.exp (Complex.I * m * z)‖ ≤ Real.exp (b * |(m : ℝ)|) := by
  have hz' : |z.im| < b := hz
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h : (Complex.I * (m : ℂ) * z).re = -((m : ℝ) * z.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    ring
  rw [h]
  have h1 : -((m : ℝ) * z.im) ≤ |(m : ℝ)| * |z.im| := by
    rw [← abs_mul]
    exact neg_le_abs _
  have h2 : |(m : ℝ)| * |z.im| ≤ |(m : ℝ)| * b :=
    mul_le_mul_of_nonneg_left hz'.le (abs_nonneg _)
  linarith [mul_comm b |(m : ℝ)|]

/-- **The limit.** Functions differentiable on the strip of half width `1`, of period `2π`,
    bounded there by one `M`, that converge at every real point to a continuous `P`: then `P`
    is the restriction of a function differentiable on the strip of half width `1 / 4`, of
    period `2π`, bounded by `M` times the sum of `exp (-|n| / 4)`. -/
theorem exists_periodic_extension_of_tendsto {Φ : ℕ → ℂ → ℂ} {P : ℝ → ℂ} {M : ℝ}
    (hΦ : ∀ n, DifferentiableOn ℂ (Φ n) (strip 1))
    (hper : ∀ (n : ℕ) (z : ℂ), Φ n (z + 2 * π) = Φ n z)
    (hM : ∀ n, ∀ z ∈ strip 1, ‖Φ n z‖ ≤ M) (hP : Continuous P)
    (hlim : ∀ x : ℝ, Tendsto (fun n ↦ Φ n x) atTop (𝓝 (P x))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip (1 / 4)) ∧ (∀ z : ℂ, F (z + 2 * π) = F z) ∧
      (∀ z ∈ strip (1 / 4), ‖F z‖ ≤ M * ∑' n : ℤ, Real.exp (-(1 / 4 * |(n : ℝ)|))) ∧
        ∀ x : ℝ, F x = P x := by
  have hPper : Function.Periodic P (2 * π) := by
    intro x
    refine tendsto_nhds_unique (hlim (x + 2 * π)) ?_
    have h1 : (fun n ↦ Φ n ((x + 2 * π : ℝ) : ℂ)) = fun n ↦ Φ n (x : ℂ) := by
      funext n
      have h2 := hper n (x : ℂ)
      push_cast
      exact h2
    rw [h1]
    exact hlim x
  have hΦc : ∀ n, Continuous fun x : ℝ ↦ Φ n x := fun n ↦
    (hΦ n).continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦
      ofReal_mem_strip one_pos x
  have hcoef : ∀ m : ℤ, Tendsto (fun n ↦ circleCoeff (fun x : ℝ ↦ Φ n x) m) atTop
      (𝓝 (circleCoeff P m)) := by
    intro m
    unfold circleCoeff
    refine Tendsto.const_smul ?_ _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Filter.Eventually.of_forall fun n ↦ ?_)
      (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun x _ ↦ ?_)
      intervalIntegrable_const (Filter.Eventually.of_forall fun x _ ↦ ?_)
    · have h1 : Continuous fun x : ℝ ↦ Complex.exp (-(Complex.I * m * x)) * Φ n x :=
        Continuous.mul (by fun_prop) (hΦc n)
      exact h1.aestronglyMeasurable
    · rw [norm_mul, norm_cexp_neg_I_mul, Complex.ofReal_im, mul_zero, Real.exp_zero, one_mul]
      exact hM n _ (ofReal_mem_strip one_pos x)
    · exact (hlim x).const_mul _
  have hcb : ∀ m : ℤ, ‖circleCoeff P m‖ ≤ M * Real.exp (-(1 / 2 * |(m : ℝ)|)) := by
    intro m
    refine le_of_tendsto (hcoef m).norm (Filter.Eventually.of_forall fun n ↦ ?_)
    exact norm_circleCoeff_le_exp (hΦ n) (hper n) (hM n) (by norm_num) (by norm_num) m
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 _ (ofReal_mem_strip one_pos 0))
  have hw2 : Summable fun m : ℤ ↦ Real.exp (-(1 / 2 * |(m : ℝ)|)) :=
    summable_exp_neg_mul_abs (by norm_num)
  have hw4 : Summable fun m : ℤ ↦ Real.exp (-(1 / 4 * |(m : ℝ)|)) :=
    summable_exp_neg_mul_abs (by norm_num)
  have hs : Summable (circleCoeff P) := Summable.of_norm_bounded (hw2.mul_left M) hcb
  have hterm : ∀ (m : ℤ) (z : ℂ), z ∈ strip (1 / 4) →
      ‖circleCoeff P m * Complex.exp (Complex.I * m * z)‖ ≤
        M * Real.exp (-(1 / 4 * |(m : ℝ)|)) := by
    intro m z hz
    rw [norm_mul]
    have h1 := hcb m
    have h2 := norm_cexp_I_mul_le m hz
    have h3 : Real.exp (-(1 / 2 * |(m : ℝ)|)) * Real.exp (1 / 4 * |(m : ℝ)|) =
        Real.exp (-(1 / 4 * |(m : ℝ)|)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖circleCoeff P m‖ * ‖Complex.exp (Complex.I * m * z)‖
        ≤ M * Real.exp (-(1 / 2 * |(m : ℝ)|)) * Real.exp (1 / 4 * |(m : ℝ)|) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hM0 (Real.exp_pos _).le)
      _ = M * Real.exp (-(1 / 4 * |(m : ℝ)|)) := by rw [mul_assoc, h3]
  refine ⟨fun z ↦ ∑' m : ℤ, circleCoeff P m * Complex.exp (Complex.I * m * z), ?_, ?_, ?_, ?_⟩
  · refine Complex.differentiableOn_tsum_of_summable_norm (hw4.mul_left M) (fun m ↦ ?_)
      (isOpen_strip _) (fun m z hz ↦ hterm m z hz)
    have h : Differentiable ℂ fun z : ℂ ↦
        circleCoeff P m * Complex.exp (Complex.I * m * z) := by fun_prop
    exact h.differentiableOn
  · intro z
    refine tsum_congr fun m ↦ ?_
    have h1 : Complex.I * m * (z + 2 * π) =
        Complex.I * m * z + (m : ℂ) * (2 * π * Complex.I) := by ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro z hz
    exact tsum_of_norm_bounded (hw4.hasSum.mul_left M) fun m ↦ hterm m z hz
  · intro x
    exact (hasSum_circleCoeff hP hPper hs x).tsum_eq

/-! ## The windows, and analyticity along sines from limits -/

/-- The window: the points of the strip of half width `ρ` whose real parts are under `T`. -/
def window (ρ T : ℝ) : Set ℂ := {z : ℂ | |z.im| < ρ ∧ |z.re| < T}

/-- The real points under `T` are in the window. -/
theorem ofReal_mem_window {ρ T : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : |s| < T) :
    (s : ℂ) ∈ window ρ T := by
  change |((s : ℂ)).im| < ρ ∧ |((s : ℂ)).re| < T
  rw [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
  exact ⟨hρ, hs⟩

/-- The sine substitution maps the strip of half width `1` into a window. -/
theorem sineMap_mem_window {t₀ a ρ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (haρ : a * Real.exp 1 < ρ) {z : ℂ} (hz : z ∈ strip 1) :
    (t₀ : ℂ) + a * Complex.sin z ∈ window ρ (|t₀| + Real.exp 1 + 1) := by
  have h1 : |((t₀ : ℂ) + a * Complex.sin z).im| < ρ := sineMap_mem_strip ha0 haρ hz
  have h2 := abs_re_sineMap_le (t₀ := t₀) ha0 ha1 hz
  exact ⟨h1, lt_of_le_of_lt h2 (lt_add_one _)⟩

/-- A family on a window, composed with the sine substitution, has a limit that is the
    restriction of a periodic function differentiable and bounded on a strip. -/
theorem exists_sine_extension_of_limits {g : ℝ → ℝ} {ρ t₀ a M : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) (haρ : a * Real.exp 1 < ρ) (hg : Continuous g) {F : ℕ → ℂ → ℂ}
    (hFd : ∀ n, DifferentiableOn ℂ (F n) (window ρ (|t₀| + Real.exp 1 + 1)))
    (hFb : ∀ n, ∀ z ∈ window ρ (|t₀| + Real.exp 1 + 1), ‖F n z‖ ≤ M)
    (hFl : ∀ s : ℝ, |s| < |t₀| + Real.exp 1 + 1 →
      Tendsto (fun n ↦ F n s) atTop (𝓝 ((g s : ℝ) : ℂ))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (strip (1 / 4)) ∧ (∀ z : ℂ, G (z + 2 * π) = G z) ∧
      (∀ z ∈ strip (1 / 4), ‖G z‖ ≤ M * ∑' n : ℤ, Real.exp (-(1 / 4 * |(n : ℝ)|))) ∧
        ∀ φ : ℝ, G φ = ((g (t₀ + a * Real.sin φ) : ℝ) : ℂ) := by
  have hq : Differentiable ℂ fun z : ℂ ↦ (t₀ : ℂ) + a * Complex.sin z := by fun_prop
  have hcast : ∀ φ : ℝ, (t₀ : ℂ) + a * Complex.sin φ = ((t₀ + a * Real.sin φ : ℝ) : ℂ) := by
    intro φ
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sin]
  refine exists_periodic_extension_of_tendsto
    (Φ := fun n z ↦ F n ((t₀ : ℂ) + a * Complex.sin z))
    (P := fun φ : ℝ ↦ ((g (t₀ + a * Real.sin φ) : ℝ) : ℂ))
    (fun n ↦ (hFd n).comp hq.differentiableOn fun z hz ↦ sineMap_mem_window ha0.le ha1 haρ hz)
    (fun n z ↦ ?_) (fun n z hz ↦ hFb n _ (sineMap_mem_window ha0.le ha1 haρ hz)) ?_
    (fun φ ↦ ?_)
  · rw [Complex.sin_add_two_pi]
  · have hin : Continuous fun φ : ℝ ↦ t₀ + a * Real.sin φ := by fun_prop
    exact Complex.continuous_ofReal.comp (hg.comp hin)
  · rw [hcast φ]
    exact hFl _ (lt_of_le_of_lt (abs_sineMap_le ha0.le ha1 φ) (lt_add_one _))

/-- **Analyticity along sines from limits.** A continuous function that on every window is the
    limit at the real points of functions differentiable and bounded by one constant on the
    window is analytic along sines. -/
theorem analyticAlongSines_of_limits {g : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hg : Continuous g)
    (h1 : ∀ T : ℝ, 0 ≤ T → ∃ (M : ℝ) (F : ℕ → ℂ → ℂ),
      (∀ n, DifferentiableOn ℂ (F n) (window ρ T)) ∧ (∀ n, ∀ z ∈ window ρ T, ‖F n z‖ ≤ M) ∧
        ∀ s : ℝ, |s| < T → Tendsto (fun n ↦ F n s) atTop (𝓝 ((g s : ℝ) : ℂ))) :
    AnalyticAlongSines g := by
  intro t₀
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ha₀ : 0 < min 1 (ρ / Real.exp 1) := lt_min one_pos (div_pos hρ he)
  filter_upwards [Ioo_mem_nhdsGT ha₀] with a ha
  have ha0 : 0 < a := ha.1
  have ha1 : a ≤ 1 := (ha.2.trans_le (min_le_left _ _)).le
  have haρ : a * Real.exp 1 < ρ := (lt_div_iff₀ he).mp (ha.2.trans_le (min_le_right _ _))
  have hT0 : 0 ≤ |t₀| + Real.exp 1 + 1 := by positivity
  obtain ⟨M, F, hFd, hFb, hFl⟩ := h1 (|t₀| + Real.exp 1 + 1) hT0
  obtain ⟨G, hGd, -, -, hGr⟩ := exists_sine_extension_of_limits ha0 ha1 haρ hg hFd hFb hFl
  exact analyticOnNhd_of_strip (by norm_num) hGd fun φ ↦ hGr φ

/-- **Analyticity along sines of the diagonal, from limits in each variable.** -/
theorem analyticAlongSines_diag_of_limits {h : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : Continuous fun p : ℝ × ℝ ↦ h p.1 p.2)
    (h1 : ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℕ → ℂ → ℂ,
      (∀ n, DifferentiableOn ℂ (F n) (window ρ T)) ∧ (∀ n, ∀ z ∈ window ρ T, ‖F n z‖ ≤ M) ∧
        ∀ s : ℝ, |s| < T → Tendsto (fun n ↦ F n s) atTop (𝓝 ((h s w : ℝ) : ℂ)))
    (h2 : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → ∃ F : ℕ → ℂ → ℂ,
      (∀ n, DifferentiableOn ℂ (F n) (window ρ T)) ∧ (∀ n, ∀ z ∈ window ρ T, ‖F n z‖ ≤ M) ∧
        ∀ w : ℝ, |w| < T → Tendsto (fun n ↦ F n w) atTop (𝓝 ((h s w : ℝ) : ℂ))) :
    AnalyticAlongSines fun t : ℝ ↦ h t t := by
  intro t₀
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ha₀ : 0 < min 1 (ρ / Real.exp 1) := lt_min one_pos (div_pos hρ he)
  filter_upwards [Ioo_mem_nhdsGT ha₀] with a ha
  have ha0 : 0 < a := ha.1
  have ha1 : a ≤ 1 := (ha.2.trans_le (min_le_left _ _)).le
  have haρ : a * Real.exp 1 < ρ := (lt_div_iff₀ he).mp (ha.2.trans_le (min_le_right _ _))
  obtain ⟨M₁, hM₁⟩ := h1 (|t₀| + Real.exp 1 + 1)
  obtain ⟨M₂, hM₂⟩ := h2 (|t₀| + Real.exp 1 + 1)
  have hT : ∀ φ : ℝ, |t₀ + a * Real.sin φ| ≤ |t₀| + Real.exp 1 + 1 := fun φ ↦
    (abs_sineMap_le ha0.le ha1 φ).trans (le_add_of_nonneg_right zero_le_one)
  have hP1 : ∀ ψ : ℝ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip (1 / 4)) ∧
      (∀ z : ℂ, F (z + 2 * π) = F z) ∧
      (∀ z ∈ strip (1 / 4), ‖F z‖ ≤ max (M₁ * ∑' n : ℤ, Real.exp (-(1 / 4 * |(n : ℝ)|)))
        (M₂ * ∑' n : ℤ, Real.exp (-(1 / 4 * |(n : ℝ)|)))) ∧
        ∀ φ : ℝ, F φ = ((h (t₀ + a * Real.sin φ) (t₀ + a * Real.sin ψ) : ℝ) : ℂ) := by
    intro ψ
    obtain ⟨F, hFd, hFb, hFl⟩ := hM₁ (t₀ + a * Real.sin ψ) (hT ψ)
    have hg : Continuous fun s : ℝ ↦ h s (t₀ + a * Real.sin ψ) :=
      hcont.comp (Continuous.prodMk continuous_id continuous_const)
    obtain ⟨G, hGd, hGp, hGb, hGr⟩ :=
      exists_sine_extension_of_limits ha0 ha1 haρ hg hFd hFb hFl
    exact ⟨G, hGd, hGp, fun z hz ↦ (hGb z hz).trans (le_max_left _ _), hGr⟩
  have hP2 : ∀ φ : ℝ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip (1 / 4)) ∧
      (∀ z : ℂ, F (z + 2 * π) = F z) ∧
      (∀ z ∈ strip (1 / 4), ‖F z‖ ≤ max (M₁ * ∑' n : ℤ, Real.exp (-(1 / 4 * |(n : ℝ)|)))
        (M₂ * ∑' n : ℤ, Real.exp (-(1 / 4 * |(n : ℝ)|)))) ∧
        ∀ ψ : ℝ, F ψ = ((h (t₀ + a * Real.sin φ) (t₀ + a * Real.sin ψ) : ℝ) : ℂ) := by
    intro φ
    obtain ⟨F, hFd, hFb, hFl⟩ := hM₂ (t₀ + a * Real.sin φ) (hT φ)
    have hg : Continuous fun w : ℝ ↦ h (t₀ + a * Real.sin φ) w :=
      hcont.comp (Continuous.prodMk continuous_const continuous_id)
    obtain ⟨G, hGd, hGp, hGb, hGr⟩ :=
      exists_sine_extension_of_limits ha0 ha1 haρ hg hFd hFb hFl
    exact ⟨G, hGd, hGp, fun z hz ↦ (hGb z hz).trans (le_max_right _ _), hGr⟩
  have hPc : Continuous fun p : ℝ × ℝ ↦
      ((h (t₀ + a * Real.sin p.1) (t₀ + a * Real.sin p.2) : ℝ) : ℂ) := by
    have hin : Continuous fun p : ℝ × ℝ ↦
        (t₀ + a * Real.sin p.1, t₀ + a * Real.sin p.2) := by fun_prop
    exact Complex.continuous_ofReal.comp (hcont.comp hin)
  obtain ⟨G, hGd, hGr⟩ := exists_differentiableOn_strip_of_separately
    (P := fun φ ψ ↦ ((h (t₀ + a * Real.sin φ) (t₀ + a * Real.sin ψ) : ℝ) : ℂ))
    (by norm_num : (0 : ℝ) < 1 / 4) hPc hP1 hP2
  exact analyticOnNhd_of_strip (by norm_num) hGd fun φ ↦ hGr φ

/-! ## Configurations in general position -/

variable {ι : Type*} [DecidableEq ι] {κ : Type*}

/-- General position: along every axis the coordinates of the points are pairwise distinct. -/
def GenPos (x : κ → ι → ℝ) : Prop := ∀ j : ι, Function.Injective fun i : κ ↦ x i j

omit [DecidableEq ι] in
/-- Points whose coordinates along one axis are pairwise distinct are distinct. -/
theorem injective_of_coord (j : ι) {x : κ → ι → ℝ}
    (h : Function.Injective fun i : κ ↦ x i j) : Function.Injective x :=
  fun _ _ hii ↦ h (congrFun hii j)

/-- A scaling by a factor that is not zero keeps the coordinates along an axis distinct. -/
theorem coord_scaleCoord_injective {j m : ι} {c : ℝ} (hc : c ≠ 0) {x : κ → ι → ℝ}
    (h : Function.Injective fun i : κ ↦ x i m) :
    Function.Injective fun i : κ ↦ scaleCoord j c x i m := by
  intro i i' hii
  apply h
  change scalePt j c (x i) m = scalePt j c (x i') m at hii
  by_cases hm : m = j
  · subst hm
    rw [scalePt_self, scalePt_self] at hii
    exact mul_left_cancel₀ hc hii
  · rwa [scalePt_of_ne hm, scalePt_of_ne hm] at hii

/-- The turn in a plane keeps the coordinates along an axis outside the plane. -/
theorem coord_rotPlane_injective {μ ν j : ι} (hjμ : j ≠ μ) (hjν : j ≠ ν) (θ : ℝ)
    {x : κ → ι → ℝ} (h : Function.Injective fun i : κ ↦ x i j) :
    Function.Injective fun i : κ ↦ rotPlane μ ν θ x i j := by
  intro i i' hii
  apply h
  change rotPt μ ν θ (x i) j = rotPt μ ν θ (x i') j at hii
  rwa [rotPt_of_ne hjμ hjν, rotPt_of_ne hjμ hjν] at hii

/-- The coordinates outside the plane: where every coordinate outside a finite set `J` of axes
    outside the plane is under `r₁`, the turn is a symmetry at the configurations in general
    position. -/
theorem rot_eq_of_small_outside_genPos [Finite κ] {μ ν : ι} (θ : ℝ)
    {S : (κ → ι → ℝ) → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hA1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ,
      (Function.Injective fun i : κ ↦ x i j) →
        AnalyticAlongSines fun t : ℝ ↦ S (scaleCoord j (Real.exp t) x))
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = S x)
    (J : Finset ι) :
    μ ∉ J → ν ∉ J → ∀ x : κ → ι → ℝ, GenPos x →
      (∀ i m, m ∉ J → |x i m| < r₁) → S (rotPlane μ ν θ x) = S x := by
  have hκ : Fintype κ := Fintype.ofFinite κ
  induction J using Finset.induction_on with
  | empty =>
    intro _ _ x hx hsmall
    exact hR x (injective_of_coord μ (hx μ)) fun i m ↦ hsmall i m (Finset.notMem_empty m)
  | insert j J hj ih =>
    intro hμ hν x hx hsmall
    have hjμ : j ≠ μ := fun h ↦ hμ (h ▸ Finset.mem_insert_self j J)
    have hjν : j ≠ ν := fun h ↦ hν (h ▸ Finset.mem_insert_self j J)
    have hμJ : μ ∉ J := fun h ↦ hμ (Finset.mem_insert_of_mem h)
    have hνJ : ν ∉ J := fun h ↦ hν (Finset.mem_insert_of_mem h)
    obtain ⟨B, hBpos, hle⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, |x i j| ≤ B := by
      refine ⟨∑ i, |x i j| + 1, by positivity, fun i ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun i ↦ |x i j|) (fun i _ ↦ abs_nonneg (x i j))
        (Finset.mem_univ i)
      linarith
    have hh₁ : AnalyticAlongSines
        fun t : ℝ ↦ S (rotPlane μ ν θ (scaleCoord j (Real.exp t) x)) := by
      have h1 := hA1 j hjμ hjν (rotPlane μ ν θ x) (coord_rotPlane_injective hjμ hjν θ (hx j))
      simpa only [rotPlane_scaleCoord hjμ hjν] using h1
    have hh₂ : AnalyticAlongSines fun t : ℝ ↦ S (scaleCoord j (Real.exp t) x) :=
      hA1 j hjμ hjν x (hx j)
    have heq : ∀ t < Real.log (r₁ / B),
        S (rotPlane μ ν θ (scaleCoord j (Real.exp t) x)) =
          S (scaleCoord j (Real.exp t) x) := by
      intro t ht
      have hc : 0 < Real.exp t := Real.exp_pos t
      have hcB : Real.exp t * B < r₁ := by
        have h1 : Real.exp t < r₁ / B := by
          have h2 := Real.exp_lt_exp.mpr ht
          rwa [Real.exp_log (div_pos hr₁ hBpos)] at h2
        exact (lt_div_iff₀ hBpos).mp h1
      refine ih hμJ hνJ (scaleCoord j (Real.exp t) x)
        (fun m ↦ coord_scaleCoord_injective hc.ne' (hx m)) fun i m hm ↦ ?_
      by_cases hmj : m = j
      · rw [hmj]
        change |scalePt j (Real.exp t) (x i) j| < r₁
        rw [scalePt_self, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i) hc.le) hcB
      · change |scalePt j (Real.exp t) (x i) m| < r₁
        rw [scalePt_of_ne hmj]
        refine hsmall i m fun hmem ↦ ?_
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hmj h
        · exact hm h
    have key : S (rotPlane μ ν θ (scaleCoord j (Real.exp 0) x)) =
        S (scaleCoord j (Real.exp 0) x) :=
      eq_of_analyticAlongSines_of_eq_below hh₁ hh₂ heq 0
    simp only [Real.exp_zero, scaleCoord_one] at key
    exact key

/-- **The turn at a configuration of distinct points, from the configurations in general
    position.** Under `hA1`, `hA2` (analyticity along sines of the scalings, asked at the
    configurations whose coordinates along the scaled axes are pairwise distinct), `hC`
    (continuity) and `hR` (the turn at the configurations under `r₁`): the turn by `θ` in the
    plane `μ`, `ν` is a symmetry of `S` at every configuration of distinct points in the
    closure of the configurations in general position whose turn is in general position. -/
theorem rot_eq_of_general_position [Finite κ] [Finite ι] {μ ν : ι} (hμν : μ ≠ ν)
    (θ : ℝ) {S : (κ → ι → ℝ) → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hA1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ,
      (Function.Injective fun i : κ ↦ x i j) →
        AnalyticAlongSines fun t : ℝ ↦ S (scaleCoord j (Real.exp t) x))
    (hA2 : ∀ x : κ → ι → ℝ, (Function.Injective fun i : κ ↦ x i μ) →
      (Function.Injective fun i : κ ↦ x i ν) → AnalyticAlongSines
        (fun t : ℝ ↦ S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) x))))
    (hC : ContinuousOn S {x : κ → ι → ℝ | Function.Injective x})
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = S x)
    {x : κ → ι → ℝ} (hx : Function.Injective x)
    (hdense : x ∈ closure {y : κ → ι → ℝ | GenPos y ∧ GenPos (rotPlane μ ν θ y)}) :
    S (rotPlane μ ν θ x) = S x := by
  have hκ : Fintype κ := Fintype.ofFinite κ
  have hι : Fintype ι := Fintype.ofFinite ι
  -- where the two coordinates of the plane are small
  have hJ : ∀ y : κ → ι → ℝ, GenPos y → (∀ i, |y i μ| < r₁ ∧ |y i ν| < r₁) →
      S (rotPlane μ ν θ y) = S y := by
    intro y hy hsm
    refine rot_eq_of_small_outside_genPos θ hr₁ hA1 hR ((Finset.univ.erase μ).erase ν)
      (fun h ↦ Finset.notMem_erase μ Finset.univ (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase ν _) y hy fun i m hm ↦ ?_
    by_cases hmμ : m = μ
    · rw [hmμ]
      exact (hsm i).1
    · by_cases hmν : m = ν
      · rw [hmν]
        exact (hsm i).2
      · exact absurd
          (Finset.mem_erase.mpr ⟨hmν, Finset.mem_erase.mpr ⟨hmμ, Finset.mem_univ m⟩⟩) hm
  -- at the configurations in general position whose turn is in general position
  have hD : ∀ y : κ → ι → ℝ, GenPos y → GenPos (rotPlane μ ν θ y) →
      S (rotPlane μ ν θ y) = S y := by
    intro y hy hry
    obtain ⟨B, hBpos, hle⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, |y i μ| ≤ B ∧ |y i ν| ≤ B := by
      refine ⟨∑ i, (|y i μ| + |y i ν|) + 1, by positivity, fun i ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun i ↦ |y i μ| + |y i ν|)
        (fun i _ ↦ add_nonneg (abs_nonneg (y i μ)) (abs_nonneg (y i ν))) (Finset.mem_univ i)
      have h2 := abs_nonneg (y i μ)
      have h3 := abs_nonneg (y i ν)
      constructor <;> linarith
    have heq : ∀ t < Real.log (r₁ / B),
        S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) (rotPlane μ ν θ y))) =
          S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) y)) := by
      intro t ht
      have hc : 0 < Real.exp t := Real.exp_pos t
      have hcB : Real.exp t * B < r₁ := by
        have h1 : Real.exp t < r₁ / B := by
          have h2 := Real.exp_lt_exp.mpr ht
          rwa [Real.exp_log (div_pos hr₁ hBpos)] at h2
        exact (lt_div_iff₀ hBpos).mp h1
      rw [← rotPlane_scalePlane hμν]
      refine hJ _ (fun m ↦ coord_scaleCoord_injective hc.ne'
        (coord_scaleCoord_injective hc.ne' (hy m))) fun i ↦ ⟨?_, ?_⟩
      · change |scalePt μ (Real.exp t) (scalePt ν (Real.exp t) (y i)) μ| < r₁
        rw [scalePt_self, scalePt_of_ne hμν, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i).1 hc.le) hcB
      · change |scalePt μ (Real.exp t) (scalePt ν (Real.exp t) (y i)) ν| < r₁
        rw [scalePt_of_ne hμν.symm, scalePt_self, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i).2 hc.le) hcB
    have key : S (scaleCoord μ (Real.exp 0) (scaleCoord ν (Real.exp 0) (rotPlane μ ν θ y))) =
        S (scaleCoord μ (Real.exp 0) (scaleCoord ν (Real.exp 0) y)) :=
      eq_of_analyticAlongSines_of_eq_below (hA2 _ (hry μ) (hry ν)) (hA2 y (hy μ) (hy ν))
        heq 0
    simp only [Real.exp_zero, scaleCoord_one] at key
    exact key
  -- at `x`, by the closure and continuity
  have hopen : IsOpen {x : κ → ι → ℝ | Function.Injective x} := isOpen_setOf_injective
  have hS : ContinuousAt S x := hC.continuousAt (hopen.mem_nhds hx)
  have hSr : ContinuousAt S (rotPlane μ ν θ x) :=
    hC.continuousAt (hopen.mem_nhds (rotPlane_injective hμν θ hx))
  have hΦ : ContinuousAt (fun y : κ → ι → ℝ ↦ S (rotPlane μ ν θ y)) x :=
    hSr.comp_of_eq (continuous_rotPlane μ ν θ).continuousAt rfl
  have hfreq : ∃ᶠ y in 𝓝 x, S (rotPlane μ ν θ y) = S y :=
    (mem_closure_iff_frequently.mp hdense).mono fun y hy ↦ hD y hy.1 hy.2
  exact tendsto_nhds_unique_of_frequently_eq hΦ hS hfreq

/-! ## Every configuration of four dimensions is a limit of configurations in general position -/

/-- A sum `a + b / (n + 1)` with `b ≠ 0` is not zero from an index on. -/
theorem eventually_add_mul_ne_zero {a b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ n : ℕ in atTop, a + b * (1 / ((n : ℝ) + 1)) ≠ 0 := by
  by_cases ha : a = 0
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [ha, zero_add]
    exact mul_ne_zero hb (one_div_ne_zero (by positivity))
  · have h1 : Tendsto (fun n : ℕ ↦ a + b * (1 / ((n : ℝ) + 1))) atTop (𝓝 (a + b * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b)
    rw [mul_zero, add_zero] at h1
    exact h1.eventually_ne ha

/-- The configuration `x` with the point of index `i` moved by `i / (n + 1)` along every axis. -/
def nudge {k : ℕ} (x : SpacetimeN k) (n : ℕ) : SpacetimeN k :=
  fun i m ↦ x i m + ((i : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))

theorem nudge_apply {k : ℕ} (x : SpacetimeN k) (n : ℕ) (i : Fin k) (m : Fin 4) :
    nudge x n i m = x i m + ((i : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) := rfl

/-- The moved configurations converge to the configuration. -/
theorem tendsto_nudge {k : ℕ} (x : SpacetimeN k) : Tendsto (nudge x) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun m ↦ ?_
  have h1 : Tendsto (fun n : ℕ ↦ x i m + ((i : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (x i m + ((i : ℕ) : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, add_zero] at h1
  exact h1

/-- The indices of two distinct points differ. -/
theorem index_sub_ne_zero {k : ℕ} {i i' : Fin k} (hii : i ≠ i') :
    ((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ) ≠ 0 := by
  rw [sub_ne_zero]
  exact fun h ↦ hii (Fin.ext (Nat.cast_injective h))

/-- A family of pairwise distinct values, from an index on, is general position. -/
theorem eventually_genPos_of_pairs {k : ℕ} {y : ℕ → SpacetimeN k}
    (h : ∀ (j : Fin 4) (i i' : Fin k), ∀ᶠ n : ℕ in atTop, i ≠ i' → y n i j ≠ y n i' j) :
    ∀ᶠ n : ℕ in atTop, GenPos (y n) := by
  have h' := Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun i ↦
    Filter.eventually_all.mpr fun i' ↦ h j i i'
  filter_upwards [h'] with n hn j i i' hii
  by_contra hne
  exact hn j i i' hne hii

/-- The moved configurations are in general position from an index on. -/
theorem eventually_genPos_nudge {k : ℕ} (x : SpacetimeN k) :
    ∀ᶠ n : ℕ in atTop, GenPos (nudge x n) := by
  refine eventually_genPos_of_pairs fun j i i' ↦ ?_
  by_cases hii : i = i'
  · exact Filter.Eventually.of_forall fun n h ↦ absurd hii h
  · filter_upwards [eventually_add_mul_ne_zero (a := x i j - x i' j)
      (index_sub_ne_zero hii)] with n hn _ heq
    apply hn
    rw [nudge_apply, nudge_apply] at heq
    linear_combination heq

/-- The turns of the moved configurations are in general position from an index on. -/
theorem eventually_genPos_rot_nudge {k : ℕ} {θ : ℝ} (hcos : Real.cos θ = 3 / 5)
    (hsin : Real.sin θ = 4 / 5) (x : SpacetimeN k) :
    ∀ᶠ n : ℕ in atTop, GenPos (rotPlane (0 : Fin 4) 1 θ (nudge x n)) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  refine eventually_genPos_of_pairs fun j i i' ↦ ?_
  by_cases hii : i = i'
  · exact Filter.Eventually.of_forall fun n h ↦ absurd hii h
  · have hd := index_sub_ne_zero hii
    by_cases hj0 : j = 0
    · subst hj0
      have hb : -(1 / 5 : ℝ) * (((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)) ≠ 0 :=
        mul_ne_zero (by norm_num) hd
      filter_upwards [eventually_add_mul_ne_zero
        (a := 3 / 5 * (x i 0 - x i' 0) - 4 / 5 * (x i 1 - x i' 1)) hb] with n hn _ heq
      apply hn
      change rotPt (0 : Fin 4) 1 θ (nudge x n i) 0 = rotPt (0 : Fin 4) 1 θ (nudge x n i') 0
        at heq
      rw [rotPt_fst, rotPt_fst, hcos, hsin, nudge_apply, nudge_apply, nudge_apply,
        nudge_apply] at heq
      linear_combination heq
    · by_cases hj1 : j = 1
      · subst hj1
        have hb : (7 / 5 : ℝ) * (((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)) ≠ 0 :=
          mul_ne_zero (by norm_num) hd
        filter_upwards [eventually_add_mul_ne_zero
          (a := 4 / 5 * (x i 0 - x i' 0) + 3 / 5 * (x i 1 - x i' 1)) hb] with n hn _ heq
        apply hn
        change rotPt (0 : Fin 4) 1 θ (nudge x n i) 1 = rotPt (0 : Fin 4) 1 θ (nudge x n i') 1
          at heq
        rw [rotPt_snd h01, rotPt_snd h01, hcos, hsin, nudge_apply, nudge_apply, nudge_apply,
          nudge_apply] at heq
        linear_combination heq
      · filter_upwards [eventually_add_mul_ne_zero (a := x i j - x i' j) hd] with n hn _ heq
        apply hn
        change rotPt (0 : Fin 4) 1 θ (nudge x n i) j = rotPt (0 : Fin 4) 1 θ (nudge x n i') j
          at heq
        rw [rotPt_of_ne hj0 hj1, rotPt_of_ne hj0 hj1, nudge_apply, nudge_apply] at heq
        linear_combination heq

/-- **Density.** Every configuration is in the closure of the configurations in general
    position whose turn of cosine `3 / 5` and sine `4 / 5` is in general position. -/
theorem mem_closure_genPos {k : ℕ} {θ : ℝ} (hcos : Real.cos θ = 3 / 5)
    (hsin : Real.sin θ = 4 / 5) (x : SpacetimeN k) :
    x ∈ closure {y : SpacetimeN k | GenPos y ∧ GenPos (rotPlane (0 : Fin 4) 1 θ y)} :=
  mem_closure_of_tendsto (tendsto_nudge x)
    ((eventually_genPos_nudge x).and (eventually_genPos_rot_nudge hcos hsin x))

/-! ## `O(4)` from limits in one direction -/

/-- **`O(4)` invariance of a many-point function from limits of bounded extensions in one
    direction.** Under `hC` (continuity on the configurations of distinct points), `hperm` (the
    permutations of the axes), `hR` (the one turn at the configurations under `r₁`) and `hE` (at
    every configuration whose coordinates `0` are pairwise distinct, on every window, the
    scaling of the axis `0` is the limit at the real points of functions differentiable and
    bounded by one constant on the window, the constant uniform on the bounded sets of the scale
    of the axis `1`): `S` is invariant under `O(4)` at every configuration of distinct points. -/
theorem o4_invariant_of_limits_in_one_direction {k : ℕ} {S : SpacetimeN k → ℝ}
    {r₁ ρ θ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = S x)
    (hE : ∀ x : SpacetimeN k, (Function.Injective fun i : Fin k ↦ x i 0) → ∀ T : ℝ,
      ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℕ → ℂ → ℂ,
        (∀ n, DifferentiableOn ℂ (F n) (window ρ T)) ∧
          (∀ n, ∀ z ∈ window ρ T, ‖F n z‖ ≤ M) ∧ ∀ s : ℝ, |s| < T →
            Tendsto (fun n ↦ F n s) atTop (𝓝 ((S (scaleCoord (0 : Fin 4) (Real.exp s)
              (scaleCoord (1 : Fin 4) (Real.exp w) x)) : ℝ) : ℂ)))
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane (0 : Fin 4) 1 θ x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN k} (hx : Function.Injective x) :
    S (o4EquivN k Q x) = S x := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hp : ∀ (σ : Equiv.Perm (Fin 4)) (y : SpacetimeN k), Function.Injective y →
      S (permConf σ y) = S y := by
    intro σ y hy
    rw [← o4EquivN_ofPerm]
    exact hperm σ y hy
  -- continuity of the scalings
  have hcontS : ∀ y : SpacetimeN k, Function.Injective y → Continuous fun p : ℝ × ℝ ↦
      S (scaleCoord (0 : Fin 4) (Real.exp p.1) (scaleCoord (1 : Fin 4) (Real.exp p.2) y)) :=
    fun y hy ↦ hC.comp_continuous (continuous_scaleCoord_exp_exp 0 1 y) fun p ↦
      scaleCoord_injective (Real.exp_ne_zero _) (scaleCoord_injective (Real.exp_ne_zero _) hy)
  -- the coordinate `0` of an exchanged configuration
  have hswap : ∀ (j : Fin 4) (y : SpacetimeN k), (Function.Injective fun i : Fin k ↦ y i j) →
      Function.Injective fun i : Fin k ↦ permConf (Equiv.swap (0 : Fin 4) j) y i 0 := by
    intro j y hyj
    change Function.Injective fun i : Fin k ↦ y i ((Equiv.swap (0 : Fin 4) j) 0)
    rw [Equiv.swap_apply_left]
    exact hyj
  -- the two axes of the plane
  have hA2 : ∀ y : SpacetimeN k, (Function.Injective fun i : Fin k ↦ y i 0) →
      (Function.Injective fun i : Fin k ↦ y i 1) → AnalyticAlongSines
        (fun t : ℝ ↦ S (scaleCoord (0 : Fin 4) (Real.exp t)
          (scaleCoord (1 : Fin 4) (Real.exp t) y))) := by
    intro y hy0 hy1
    have hy : Function.Injective y := injective_of_coord 0 hy0
    refine analyticAlongSines_diag_of_limits
      (h := fun s w ↦ S (scaleCoord (0 : Fin 4) (Real.exp s)
        (scaleCoord (1 : Fin 4) (Real.exp w) y))) hρ (hcontS y hy) (hE y hy0) fun T ↦ ?_
    obtain ⟨M, hM⟩ := hE (permConf (Equiv.swap (0 : Fin 4) 1) y) (hswap 1 y hy1) T
    refine ⟨M, fun s hs ↦ ?_⟩
    obtain ⟨F, hFd, hFb, hFl⟩ := hM s hs
    refine ⟨F, hFd, hFb, fun w hw ↦ ?_⟩
    have h1 := hFl w hw
    rwa [← scale_exchange hp (Real.exp_ne_zero s) (Real.exp_ne_zero w) hy] at h1
  -- the axes outside the plane
  have hA1 : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → ∀ y : SpacetimeN k,
      (Function.Injective fun i : Fin k ↦ y i j) →
        AnalyticAlongSines fun t : ℝ ↦ S (scaleCoord j (Real.exp t) y) := by
    intro j _ _ y hyj
    have hy : Function.Injective y := injective_of_coord j hyj
    have hval : ∀ s : ℝ, S (scaleCoord (0 : Fin 4) (Real.exp s)
        (scaleCoord (1 : Fin 4) (Real.exp 0) (permConf (Equiv.swap (0 : Fin 4) j) y))) =
        S (scaleCoord j (Real.exp s) y) := by
      intro s
      rw [Real.exp_zero, scaleCoord_one]
      have h1 := hp (Equiv.swap (0 : Fin 4) j) (scaleCoord j (Real.exp s) y)
        (scaleCoord_injective (Real.exp_ne_zero s) hy)
      rw [permConf_scaleCoord, Equiv.symm_swap, Equiv.swap_apply_right] at h1
      exact h1
    refine analyticAlongSines_of_limits hρ ?_ fun T hT ↦ ?_
    · have h1 : Continuous fun s : ℝ ↦ S (scaleCoord (0 : Fin 4) (Real.exp s)
          (scaleCoord (1 : Fin 4) (Real.exp 0) (permConf (Equiv.swap (0 : Fin 4) j) y))) :=
        (hcontS _ (injective_permConf _ hy)).comp
          (Continuous.prodMk continuous_id continuous_const)
      exact h1.congr hval
    · obtain ⟨M, hM⟩ := hE _ (hswap j y hyj) T
      obtain ⟨F, hFd, hFb, hFl⟩ := hM 0 (by rwa [abs_zero])
      refine ⟨M, F, hFd, hFb, fun s hs ↦ ?_⟩
      have h1 := hFl s hs
      rwa [hval s] at h1
  -- the turn
  have hturn : ∀ y : SpacetimeN k, Function.Injective y →
      S (rotPlane (0 : Fin 4) 1 θ y) = S y :=
    fun y hy ↦ rot_eq_of_general_position h01 θ hr₁ hA1 hA2 hC hR hy
      (mem_closure_genPos hcos hsin y)
  have hrot : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ symmetrySubmonoid S := by
    refine mem_symmetrySubmonoid.mpr fun y hy ↦ ?_
    rw [o4EquivN_rot01Orthogonal (by norm_num) hcos hsin y]
    exact hturn y hy
  have hM : symmetrySubmonoid S = ⊤ :=
    closedSubmonoid_perm_and_rot01_eq_top (symmetrySubmonoid S)
      (isClosed_symmetrySubmonoid hC) (fun σ ↦ mem_symmetrySubmonoid.mpr (hperm σ)) hrot
  have hQ : Q ∈ symmetrySubmonoid S := by
    rw [hM]
    exact Submonoid.mem_top Q
  exact mem_symmetrySubmonoid.mp hQ x hx

end

end Aperanton.O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D
