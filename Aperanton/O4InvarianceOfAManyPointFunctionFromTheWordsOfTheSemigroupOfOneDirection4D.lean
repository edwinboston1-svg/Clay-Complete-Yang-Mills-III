/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MellinComplexSemigroup
import Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D

/-!
# `O(4)` invariance of a many-point function, from the words of the semigroup of one direction

WHAT IT BINDS. The Mellin semigroup of the library: `melE T ζ x`, the semigroup `T` at the
complex time `ζ` on the vector `x` (`MellinComplexSemigroup`), and `W.cw r a ζ`, the vector of
the word of the letters `a` of a system of words `W` at the complex gaps `ζ`
(`MellinComplexWords`), with `W.Laws`, `W.AdjInner`, `IsSymm W.T`, `W.Growth ord nu c β` and the
density of the span of the vectors. On the other side the strip hypotheses of the roots
`RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D` and
`O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D`: `strip ρ`,
`scaleCoord`, `rotPlane`, `o4EquivN`, `zeroOnCoincidences`.

WHAT IT PROVES.
* `strip_extension_of_semigroup`: ONE GAP. For a symmetric contraction semigroup `T`, vectors
  `u`, `v` and `τ > 0`, the function `s ↦ ⟪u, T (exp s τ) v⟫` is the restriction to the line of
  `z ↦ ⟪u, melE T (exp z τ) v⟫`, differentiable on `strip ρ` for `ρ < π / 2` and bounded by
  `‖u‖ semigroupBound τ T₀ ρ ‖v‖` at its points with `|Re z| ≤ T₀`.
* `differentiableOn_wordStrip`, `wordStrip_ofReal`, `norm_wordStrip_le`: EVERY NUMBER OF GAPS.
  `wordStrip W r a τ u z = ⟪u, W.cw r a (exp z τ)⟫` is differentiable on `strip ρ` for
  `ρ < π / 2`, at a real `s` it is `⟪u, W.vec (W.wg r a (exp s τ))⟫`, and at the points
  `|Re z| ≤ T` of the strip it is at most `‖u‖ wordBound c β r N τ T ρ V`, where `N` bounds the
  sum of the orders of the letters and `V` the product of their sizes.
* `ReadByWords W ord nu h`: `s ↦ h s w` is such a pairing at every `w`, with the same gaps, and
  with vectors, orders and sizes bounded on the bounded sets of `w`.
  `strip_extension_of_readByWords`: THE STRIP HYPOTHESIS FROM THE WORDS. If `h` is read by the
  words of `W`, then for every `T` there is `M` such that for every `|w| ≤ T` the function
  `s ↦ h s w` is the restriction of a function differentiable on `strip ρ` and bounded by `M`
  at its points with `|Re z| ≤ T`: the hypothesis `hE1` of the two roots.
* `o4_invariant_of_one_direction`: ONE DIRECTION IS ENOUGH. The conclusion of
  `o4_invariant_of_one_turn_at_short_separations` from `hC`, `hperm`, `hR` and the strip
  hypothesis for the axis `0` alone: the hypotheses for the axis `1` (`hE2`) and for the axes
  `2`, `3` (`hA1`) follow from it by the permutations of the axes.
* `o4_invariant_of_words_of_one_direction`: `S (o4EquivN k Q x) = S x` for every `Q` of `O(4)`
  and every configuration `x` of distinct points, from `hC`, `hperm`, `hR` and `hread`: at every
  configuration of distinct points the scaling of the axis `0` is read by the words of `W`,
  uniformly on the bounded sets of the scale of the axis `1`.
  `zeroOnCoincidences_o4_invariant_of_words`: the kernel `zeroOnCoincidences S` is invariant
  under `O(4)` at every configuration.

THE PROOF. `exp z τ_j` has the real part `exp (Re z) cos (Im z) τ_j`, positive for
`|Im z| < π / 2`, and the norm `exp (Re z) τ_j`; so the gaps `exp z τ` lie in the product of
right half-planes on which `W.cw r a` is differentiable (`differentiableOn_cw`), `cw_ofReal`
gives the real points and `norm_cw_le` the bound, in which
`‖ζ_j‖⁻¹ (‖ζ_j‖ / Re ζ_j)^m = (exp (Re z) τ_j)⁻¹ (1 / cos (Im z))^m`. For the permutations:
`permConf σ (scaleCoord j c x) = scaleCoord (σ⁻¹ j) c (permConf σ x)`, so with `σ` the exchange
of the axes `0` and `j` the scaling of the axis `j` is the scaling of the axis `0` at the
permuted configuration.

THE FIELD IT WORKS TOWARDS. The second conjunct of `CoverSpanningCutSetLayer2AHyp` (the midpoint
statement): the invariance of its kernels under `O(4)` now asks, of the analytic side, the
transfer semigroup of ONE direction of the lattice, in the form of a system of words.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D

open Set Filter Topology
open scoped Real
open Aperanton.MellinGap (WordSystem IsSymm IsContrSemi melE cE halfN orthant contK
  melE_ofReal norm_melE_le differentiableOn_melE)
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4Equiv4 o4EquivN)
open Aperanton.LatticeGroup4D (SignedPerm4)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
open Aperanton.RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D

noncomputable section

/-! ## The cosine on the strip -/

theorem cos_pos_of_abs_lt {y ρ : ℝ} (hy : |y| < ρ) (hρ : ρ < π / 2) : 0 < Real.cos y := by
  have h := abs_lt.mp hy
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem cos_le_cos_of_abs_le {y ρ : ℝ} (hy : |y| ≤ ρ) (hρ : ρ ≤ π) :
    Real.cos ρ ≤ Real.cos y := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) hρ hy
  rwa [Real.cos_abs] at h

theorem one_lt_half_pi : (1 : ℝ) < π / 2 := by
  linarith [Real.pi_gt_three]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## One gap: the semigroup at a complex time -/

/-- The bound of the semigroup at the complex times `exp z τ`, `|Re z| ≤ T₀`, `|Im z| < ρ`. -/
def semigroupBound (τ T₀ ρ : ℝ) : ℝ :=
  2 * Real.exp (Real.exp T₀ * τ) *
    (1 / (Real.exp (-T₀) * Real.cos ρ * τ) +
      Real.exp T₀ * τ / (Real.exp (-T₀) * Real.cos ρ * τ) ^ 2)

theorem cE_core_le {A Nn m Mx : ℝ} (hm : 0 < m) (hmA : m ≤ A) (hAM : A ≤ Mx) (hN0 : 0 ≤ Nn)
    (hNM : Nn ≤ Mx) :
    2 * Real.exp A * (1 / A + Nn / A ^ 2) ≤ 2 * Real.exp Mx * (1 / m + Mx / m ^ 2) := by
  have hA : 0 < A := hm.trans_le hmA
  have hMx : 0 ≤ Mx := hN0.trans hNM
  have h1 : 1 / A ≤ 1 / m := one_div_le_one_div_of_le hm hmA
  have h2 : Nn / A ^ 2 ≤ Mx / m ^ 2 := by
    rw [div_eq_mul_one_div Nn, div_eq_mul_one_div Mx]
    exact mul_le_mul hNM
      (one_div_le_one_div_of_le (pow_pos hm 2) (pow_le_pow_left₀ hm.le hmA 2))
      (by positivity) hMx
  have h3 : 2 * Real.exp A ≤ 2 * Real.exp Mx :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hAM) (by norm_num)
  exact mul_le_mul h3 (add_le_add h1 h2) (by positivity) (by positivity)

theorem cE_le_semigroupBound {τ T₀ ρ : ℝ} (hτ : 0 < τ) (hρ0 : 0 < ρ) (hρ : ρ < π / 2) {z : ℂ}
    (hz : z ∈ strip ρ) (hre : |z.re| ≤ T₀) :
    cE (Complex.exp z * (τ : ℂ)) ≤ semigroupBound τ T₀ ρ := by
  have hz' : |z.im| < ρ := hz
  have hx := abs_le.mp hre
  have hcos : 0 < Real.cos z.im := cos_pos_of_abs_lt hz' hρ
  have hcosρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ⟩
  have hcle : Real.cos ρ ≤ Real.cos z.im :=
    cos_le_cos_of_abs_le hz'.le (by linarith [Real.pi_pos])
  have hre_eq : (Complex.exp z * (τ : ℂ)).re = Real.exp z.re * Real.cos z.im * τ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_re]
  have hnorm : ‖Complex.exp z * (τ : ℂ)‖ = Real.exp z.re * τ := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have hlow : Real.exp (-T₀) * Real.cos ρ * τ ≤ Real.exp z.re * Real.cos z.im * τ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (Real.exp_le_exp.mpr hx.1) hcle hcosρ.le (Real.exp_pos _).le) hτ.le
  have hup : Real.exp z.re * Real.cos z.im * τ ≤ Real.exp T₀ * τ := by
    have h2 : Real.exp z.re * Real.cos z.im ≤ Real.exp T₀ * 1 :=
      mul_le_mul (Real.exp_le_exp.mpr hx.2) (Real.cos_le_one _) hcos.le (Real.exp_pos _).le
    rw [mul_one] at h2
    exact mul_le_mul_of_nonneg_right h2 hτ.le
  have hnup : Real.exp z.re * τ ≤ Real.exp T₀ * τ :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) hτ.le
  have hm : 0 < Real.exp (-T₀) * Real.cos ρ * τ :=
    mul_pos (mul_pos (Real.exp_pos _) hcosρ) hτ
  unfold cE semigroupBound
  rw [hre_eq, hnorm]
  exact cE_core_le hm hlow hup (mul_pos (Real.exp_pos _) hτ).le hnup

/-- ONE GAP. A matrix element of a symmetric contraction semigroup at the times `exp s τ` is
    the restriction to the line of a function differentiable on `strip ρ`, `ρ < π / 2`, bounded
    at its points with `|Re z| ≤ T₀`: the semigroup at the complex times `exp z τ`. -/
theorem strip_extension_of_semigroup {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T)
    (u v : K) {τ ρ : ℝ} (hτ : 0 < τ) (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (T₀ : ℝ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
      (∀ s : ℝ, F s = inner ℂ u (T (Real.exp s * τ) v)) ∧
        ∀ z ∈ strip ρ, |z.re| ≤ T₀ → ‖F z‖ ≤ ‖u‖ * (semigroupBound τ T₀ ρ * ‖v‖) := by
  have hre_pos : ∀ z ∈ strip ρ, 0 < (Complex.exp z * (τ : ℂ)).re := by
    intro z hz
    have hz' : |z.im| < ρ := hz
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_re]
    exact mul_pos (mul_pos (Real.exp_pos _) (cos_pos_of_abs_lt hz' hρ)) hτ
  refine ⟨fun z ↦ inner ℂ u (melE T (Complex.exp z * (τ : ℂ)) v), ?_, fun s ↦ ?_,
    fun z hz hre ↦ ?_⟩
  · have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ melE T (Complex.exp z * (τ : ℂ)) v) (strip ρ) :=
      (differentiableOn_melE hT hS v).comp
        (Complex.differentiable_exp.mul_const (τ : ℂ)).differentiableOn
        fun z hz ↦ hre_pos z hz
    exact (innerSL ℂ u).differentiable.comp_differentiableOn h1
  · have h1 : Complex.exp (s : ℂ) * (τ : ℂ) = ((Real.exp s * τ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
    change inner ℂ u (melE T (Complex.exp (s : ℂ) * (τ : ℂ)) v) = _
    rw [h1, melE_ofReal hT hS v (mul_pos (Real.exp_pos s) hτ)]
  · change ‖inner ℂ u (melE T (Complex.exp z * (τ : ℂ)) v)‖ ≤ _
    have h1 := norm_melE_le hT hS v (hre_pos z hz)
    have h2 := cE_le_semigroupBound hτ hρ0 hρ hz hre
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg u))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))

/-! ## The gaps multiplied by `exp z` -/

/-- The gaps `τ` multiplied by `exp z`. -/
def expGaps {r : ℕ} (τ : Fin r → ℝ) (z : ℂ) : Fin r → ℂ :=
  fun j ↦ Complex.exp z * (τ j : ℂ)

theorem expGaps_re {r : ℕ} (τ : Fin r → ℝ) (z : ℂ) (j : Fin r) :
    (expGaps τ z j).re = Real.exp z.re * Real.cos z.im * τ j := by
  unfold expGaps
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_re]

theorem norm_expGaps {r : ℕ} {τ : Fin r → ℝ} (hτ : ∀ j, 0 < τ j) (z : ℂ) (j : Fin r) :
    ‖expGaps τ z j‖ = Real.exp z.re * τ j := by
  unfold expGaps
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hτ j)]

theorem expGaps_mem_halfN {r : ℕ} {τ : Fin r → ℝ} (hτ : ∀ j, 0 < τ j) {z : ℂ} {ρ : ℝ}
    (hz : z ∈ strip ρ) (hρ : ρ < π / 2) : expGaps τ z ∈ halfN r := by
  intro j
  have hz' : |z.im| < ρ := hz
  rw [expGaps_re]
  exact mul_pos (mul_pos (Real.exp_pos _) (cos_pos_of_abs_lt hz' hρ)) (hτ j)

theorem differentiable_expGaps {r : ℕ} (τ : Fin r → ℝ) : Differentiable ℂ (expGaps τ) := by
  rw [differentiable_pi]
  intro j
  exact Complex.differentiable_exp.mul_const _

theorem expGaps_ofReal {r : ℕ} (τ : Fin r → ℝ) (s : ℝ) :
    expGaps τ (s : ℂ) = fun j ↦ ((Real.exp s * τ j : ℝ) : ℂ) := by
  funext j
  unfold expGaps
  rw [Complex.ofReal_mul, Complex.ofReal_exp]

/-! ## Every number of gaps: the pairing with a word -/

variable {Gen ι : Type*}

/-- The pairing of `u` with the vector of the word of the letters `a` at the gaps `exp z τ`. -/
def wordStrip (W : WordSystem K Gen ι) (r : ℕ) (a : Fin (r + 1) → ι) (τ : Fin r → ℝ) (u : K)
    (z : ℂ) : ℂ :=
  inner ℂ u (W.cw r a (expGaps τ z))

theorem differentiableOn_wordStrip (W : WordSystem K Gen ι) (hL : W.Laws) (hA : W.AdjInner)
    (hsym : IsSymm W.T) {ord : ι → ℕ} {nu : ι → ℝ} {cG : ℝ} {β : ℕ}
    (hG : W.Growth ord nu cG β) (r : ℕ) (a : Fin (r + 1) → ι) {τ : Fin r → ℝ}
    (hτ : ∀ j, 0 < τ j) (u : K) {ρ : ℝ} (hρ : ρ < π / 2) :
    DifferentiableOn ℂ (wordStrip W r a τ u) (strip ρ) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ W.cw r a (expGaps τ z)) (strip ρ) :=
    (W.differentiableOn_cw hL hA hsym hG r a).comp (differentiable_expGaps τ).differentiableOn
      fun z hz ↦ expGaps_mem_halfN hτ hz hρ
  exact (innerSL ℂ u).differentiable.comp_differentiableOn h1

theorem wordStrip_ofReal (W : WordSystem K Gen ι) (hL : W.Laws) (hA : W.AdjInner)
    (hsym : IsSymm W.T) {ord : ι → ℕ} {nu : ι → ℝ} {cG : ℝ} {β : ℕ}
    (hG : W.Growth ord nu cG β) (hD : Dense (Submodule.span ℂ (Set.range W.vec) : Set K))
    (r : ℕ) (a : Fin (r + 1) → ι) {τ : Fin r → ℝ} (hτ : ∀ j, 0 < τ j) (u : K) (s : ℝ) :
    wordStrip W r a τ u (s : ℂ) =
      inner ℂ u (W.vec (W.wg r a (fun j ↦ Real.exp s * τ j))) := by
  have ht : (fun j ↦ Real.exp s * τ j) ∈ orthant r :=
    fun j ↦ mul_pos (Real.exp_pos s) (hτ j)
  unfold wordStrip
  rw [expGaps_ofReal, W.cw_ofReal hL hA hsym hG hD r a ht]

/-- The bound of `wordStrip` at the points `|Re z| ≤ T` of the strip `|Im z| < ρ`: `N` bounds
    the sum of the orders of the letters, `V` the product of their sizes. -/
def wordBound (cG : ℝ) (β r N : ℕ) (τ : Fin r → ℝ) (T ρ V : ℝ) : ℝ :=
  (∏ j, Real.exp (Real.exp T * τ j)) *
    ((∑ n ∈ Finset.range (N + 1), |contK cG β r n|) * V *
      ∏ j, ((Real.exp (-T) * τ j)⁻¹ * (1 / Real.cos ρ) ^ (β * N * r + 2)))

theorem wordBound_nonneg (cG : ℝ) (β r N : ℕ) {τ : Fin r → ℝ} (hτ : ∀ j, 0 < τ j) (T : ℝ)
    {ρ V : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (hV : 0 ≤ V) :
    0 ≤ wordBound cG β r N τ T ρ V := by
  have hcosρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ⟩
  unfold wordBound
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun n _ ↦ abs_nonneg _) hV)
      (Finset.prod_nonneg fun j _ ↦ ?_))
  exact mul_nonneg (inv_nonneg.mpr (mul_pos (Real.exp_pos _) (hτ j)).le)
    (pow_nonneg (one_div_pos.mpr hcosρ).le _)

theorem norm_wordStrip_le (W : WordSystem K Gen ι) (hL : W.Laws) (hA : W.AdjInner)
    (hsym : IsSymm W.T) {ord : ι → ℕ} {nu : ι → ℝ} {cG : ℝ} {β : ℕ}
    (hG : W.Growth ord nu cG β) (r : ℕ) (a : Fin (r + 1) → ι) {τ : Fin r → ℝ}
    (hτ : ∀ j, 0 < τ j) (u : K) {T ρ V : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) {N : ℕ}
    (hN : ∑ i, ord (a i) ≤ N) (hV : ∏ i, nu (a i) ≤ V) {z : ℂ} (hz : z ∈ strip ρ)
    (hre : |z.re| ≤ T) :
    ‖wordStrip W r a τ u z‖ ≤ ‖u‖ * wordBound cG β r N τ T ρ V := by
  have hz' : |z.im| < ρ := hz
  have hx := abs_le.mp hre
  have hcos : 0 < Real.cos z.im := cos_pos_of_abs_lt hz' hρ
  have hcosρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ⟩
  have hcle : Real.cos ρ ≤ Real.cos z.im :=
    cos_le_cos_of_abs_le hz'.le (by linarith [Real.pi_pos])
  have hζ : expGaps τ z ∈ halfN r := expGaps_mem_halfN hτ hz hρ
  have h0 := W.norm_cw_le hL hA hsym hG r a hζ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ∑ i, ord (a i) := ⟨_, rfl⟩
  rw [← hn] at h0 hN
  -- the sizes and the constant
  have hnu0 : 0 ≤ ∏ i, nu (a i) := Finset.prod_nonneg fun i _ ↦ hG.nu_nonneg (a i)
  have hV0 : 0 ≤ V := hnu0.trans hV
  have hC0 : 0 ≤ ∑ m ∈ Finset.range (N + 1), |contK cG β r m| :=
    Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  have hC : contK cG β r n ≤ ∑ m ∈ Finset.range (N + 1), |contK cG β r m| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun m ↦ |contK cG β r m|)
      (fun m _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
  -- the exponentials of the real parts
  have hE : ∏ j, Real.exp (expGaps τ z j).re ≤ ∏ j, Real.exp (Real.exp T * τ j) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    rw [expGaps_re]
    have h1 : Real.exp z.re * Real.cos z.im ≤ Real.exp T * 1 :=
      mul_le_mul (Real.exp_le_exp.mpr hx.2) (Real.cos_le_one _) hcos.le (Real.exp_pos _).le
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (hτ j).le
  have hE0 : 0 ≤ ∏ j, Real.exp (expGaps τ z j).re :=
    Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le
  -- the factor of one gap
  have hPj : ∀ j : Fin r,
      ‖expGaps τ z j‖⁻¹ * (‖expGaps τ z j‖ / (expGaps τ z j).re) ^ (β * n * r + 2) ≤
        (Real.exp (-T) * τ j)⁻¹ * (1 / Real.cos ρ) ^ (β * N * r + 2) := by
    intro j
    have hnj : ‖expGaps τ z j‖ = Real.exp z.re * τ j := norm_expGaps hτ z j
    have hlow : 0 < Real.exp (-T) * τ j := mul_pos (Real.exp_pos _) (hτ j)
    have hlowle : Real.exp (-T) * τ j ≤ Real.exp z.re * τ j :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.1) (hτ j).le
    have hinv : (Real.exp z.re * τ j)⁻¹ ≤ (Real.exp (-T) * τ j)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hlow hlowle
    have hratio : Real.exp z.re * τ j / (Real.exp z.re * Real.cos z.im * τ j) =
        1 / Real.cos z.im := by
      rw [div_eq_div_iff (mul_pos (mul_pos (Real.exp_pos _) hcos) (hτ j)).ne' hcos.ne']
      ring
    have h1 : 1 ≤ 1 / Real.cos z.im := one_le_one_div hcos (Real.cos_le_one _)
    have h2 : 1 / Real.cos z.im ≤ 1 / Real.cos ρ := one_div_le_one_div_of_le hcosρ hcle
    have hexp : β * n * r + 2 ≤ β * N * r + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hN) le_rfl) 2
    have hpow : (1 / Real.cos z.im) ^ (β * n * r + 2) ≤ (1 / Real.cos ρ) ^ (β * N * r + 2) :=
      (pow_le_pow_left₀ (zero_le_one.trans h1) h2 _).trans
        (pow_le_pow_right₀ (h1.trans h2) hexp)
    rw [hnj, expGaps_re, hratio]
    exact mul_le_mul hinv hpow (pow_nonneg (zero_le_one.trans h1) _) (inv_nonneg.mpr hlow.le)
  have hPnn : ∀ j : Fin r, 0 ≤
      ‖expGaps τ z j‖⁻¹ * (‖expGaps τ z j‖ / (expGaps τ z j).re) ^ (β * n * r + 2) :=
    fun j ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hζ j).le) _)
  have hP : ∏ j, (‖expGaps τ z j‖⁻¹ *
      (‖expGaps τ z j‖ / (expGaps τ z j).re) ^ (β * n * r + 2)) ≤
        ∏ j, ((Real.exp (-T) * τ j)⁻¹ * (1 / Real.cos ρ) ^ (β * N * r + 2)) :=
    Finset.prod_le_prod₀ (fun j _ ↦ hPnn j) fun j _ ↦ hPj j
  have hP0 : 0 ≤ ∏ j, (‖expGaps τ z j‖⁻¹ *
      (‖expGaps τ z j‖ / (expGaps τ z j).re) ^ (β * n * r + 2)) :=
    Finset.prod_nonneg fun j _ ↦ hPnn j
  -- the product of the three
  have hmid := (mul_le_mul_of_nonneg_right hC hnu0).trans (mul_le_mul_of_nonneg_left hV hC0)
  have hXY := (mul_le_mul_of_nonneg_right hmid hP0).trans
    (mul_le_mul_of_nonneg_left hP (mul_nonneg hC0 hV0))
  have hY0 := mul_nonneg (mul_nonneg hC0 hV0) (hP0.trans hP)
  unfold wordStrip wordBound
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg u))
  exact h0.trans ((mul_le_mul_of_nonneg_left hXY hE0).trans (mul_le_mul_of_nonneg_right hE hY0))

/-! ## The strip hypothesis from the words -/

/-- `h` is read by the words of `W`: at every `w` the function `s ↦ h s w` is the pairing of a
    vector with the vector of a word at the gaps `exp s τ`; the gaps do not depend on `w`, and
    the norm of the vector, the product of the sizes of the letters and the sum of their orders
    are bounded on the bounded sets of `w`. -/
def ReadByWords (W : WordSystem K Gen ι) (ord : ι → ℕ) (nu : ι → ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (τ : Fin r → ℝ), (∀ j, 0 < τ j) ∧
    ∀ T : ℝ, ∃ (U V : ℝ) (N : ℕ), ∀ w : ℝ, |w| ≤ T →
      ∃ (a : Fin (r + 1) → ι) (u : K), ‖u‖ ≤ U ∧ ∏ i, nu (a i) ≤ V ∧ ∑ i, ord (a i) ≤ N ∧
        ∀ s : ℝ, ((h s w : ℝ) : ℂ) =
          inner ℂ u (W.vec (W.wg r a (fun j ↦ Real.exp s * τ j)))

/-- THE STRIP HYPOTHESIS FROM THE WORDS. A function read by the words of a system with its
    laws, its growth and a dense span has, in its first variable, extensions to `strip ρ`
    (`ρ < π / 2`) with bounds uniform on the bounded sets of the two variables. -/
theorem strip_extension_of_readByWords (W : WordSystem K Gen ι) (hL : W.Laws)
    (hA : W.AdjInner) (hsym : IsSymm W.T) {ord : ι → ℕ} {nu : ι → ℝ} {cG : ℝ} {β : ℕ}
    (hG : W.Growth ord nu cG β) (hD : Dense (Submodule.span ℂ (Set.range W.vec) : Set K))
    {h : ℝ → ℝ → ℝ} (hh : ReadByWords W ord nu h) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) :
    ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
      (∀ s : ℝ, F s = h s w) ∧ ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M := by
  obtain ⟨r, τ, hτ, hfam⟩ := hh
  intro T
  obtain ⟨U, V, N, hw⟩ := hfam T
  refine ⟨|U| * wordBound cG β r N τ T ρ V, fun w hwT ↦ ?_⟩
  obtain ⟨a, u, hu, hV, hN, hrep⟩ := hw w hwT
  have hV0 : 0 ≤ V := (Finset.prod_nonneg fun i _ ↦ hG.nu_nonneg (a i)).trans hV
  refine ⟨wordStrip W r a τ u, differentiableOn_wordStrip W hL hA hsym hG r a hτ u hρ,
    fun s ↦ ?_, fun z hz hre ↦ ?_⟩
  · rw [wordStrip_ofReal W hL hA hsym hG hD r a hτ u s, hrep s]
  · exact (norm_wordStrip_le W hL hA hsym hG r a hτ u hρ0 hρ hN hV hz hre).trans
      (mul_le_mul_of_nonneg_right (hu.trans (le_abs_self U))
        (wordBound_nonneg cG β r N hτ T hρ0 hρ hV0))

/-! ## The permutations of the axes -/

/-- The configuration with its axes permuted by `σ`. -/
def permConf {k : ℕ} (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k) : SpacetimeN k :=
  fun i m ↦ x i (σ m)

theorem o4EquivN_ofPerm {k : ℕ} (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k) :
    o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x = permConf σ x := by
  funext i m
  change ((SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)).1.mulVec (x i)) m = x i (σ m)
  rw [SignedPerm4.toOrthogonal_mulVec, SignedPerm4.ofPerm_smul]

theorem injective_permConf {k : ℕ} (σ : Equiv.Perm (Fin 4)) {x : SpacetimeN k}
    (hx : Function.Injective x) : Function.Injective (permConf σ x) := by
  rw [← o4EquivN_ofPerm]
  exact injective_o4EquivN _ hx

/-- A permutation of the axes carries the scaling of the axis `j` to the scaling of the axis
    `σ⁻¹ j`. -/
theorem permConf_scaleCoord {k : ℕ} (σ : Equiv.Perm (Fin 4)) (j : Fin 4) (c : ℝ)
    (x : SpacetimeN k) :
    permConf σ (scaleCoord j c x) = scaleCoord (σ.symm j) c (permConf σ x) := by
  funext i m
  change (if σ m = j then c * x i (σ m) else x i (σ m)) =
    (if m = σ.symm j then c * x i (σ m) else x i (σ m))
  by_cases h : σ m = j
  · have h' : m = σ.symm j := by rw [← h, Equiv.symm_apply_apply]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ m = σ.symm j := fun hm ↦ h (by rw [hm, Equiv.apply_symm_apply])
    rw [ite_eq_right h, ite_eq_right h']

/-- The scalings of two axes commute. -/
theorem scaleCoord_comm {k : ℕ} (j j' : Fin 4) (a b : ℝ) (x : SpacetimeN k) :
    scaleCoord j a (scaleCoord j' b x) = scaleCoord j' b (scaleCoord j a x) := by
  funext i m
  change (if m = j then a * (if m = j' then b * x i m else x i m)
      else (if m = j' then b * x i m else x i m)) =
    (if m = j' then b * (if m = j then a * x i m else x i m)
      else (if m = j then a * x i m else x i m))
  split_ifs <;> ring

/-- The exchange of the axes `0`, `1` exchanges their two scalings. -/
theorem scale_exchange {k : ℕ} {S : SpacetimeN k → ℝ}
    (hp : ∀ (σ : Equiv.Perm (Fin 4)) (y : SpacetimeN k), Function.Injective y →
      S (permConf σ y) = S y)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {y : SpacetimeN k} (hy : Function.Injective y) :
    S (scaleCoord (0 : Fin 4) a (scaleCoord (1 : Fin 4) b y)) =
      S (scaleCoord (0 : Fin 4) b
        (scaleCoord (1 : Fin 4) a (permConf (Equiv.swap (0 : Fin 4) 1) y))) := by
  have h1 := hp (Equiv.swap (0 : Fin 4) 1)
    (scaleCoord (0 : Fin 4) a (scaleCoord (1 : Fin 4) b y))
    (scaleCoord_injective ha (scaleCoord_injective hb hy))
  have e0 : (Equiv.swap (0 : Fin 4) 1).symm 0 = 1 := by
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have e1 : (Equiv.swap (0 : Fin 4) 1).symm 1 = 0 := by
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
  rw [permConf_scaleCoord, permConf_scaleCoord, e0, e1, scaleCoord_comm] at h1
  exact h1.symm

/-! ## One direction is enough -/

/-- ONE DIRECTION IS ENOUGH. `O(4)` invariance at every separation from `hC`, `hperm`, `hR` and
    the strip hypothesis `hE` for the scaling of the axis `0` alone (uniform on the bounded sets
    of the scale of the axis `1`): the hypotheses for the other axes follow by the permutations
    of the axes. -/
theorem o4_invariant_of_one_direction {k : ℕ} {S : SpacetimeN k → ℝ}
    {r₁ ρ θ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = S x)
    (hE : ∀ x : SpacetimeN k, Function.Injective x → ∀ T : ℝ, ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ s : ℝ, F s =
          S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) x))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M)
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane (0 : Fin 4) 1 θ x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN k} (hx : Function.Injective x) :
    S (o4EquivN k Q x) = S x := by
  have hp : ∀ (σ : Equiv.Perm (Fin 4)) (y : SpacetimeN k), Function.Injective y →
      S (permConf σ y) = S y := by
    intro σ y hy
    rw [← o4EquivN_ofPerm]
    exact hperm σ y hy
  -- the strip hypothesis for the axis `1`
  have hE2 : ∀ y : SpacetimeN k, Function.Injective y → ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip ρ) ∧
        (∀ w : ℝ, F w =
          S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) y))) ∧
          ∀ z ∈ strip ρ, |z.re| ≤ T → ‖F z‖ ≤ M := by
    intro y hy T
    obtain ⟨M, hM⟩ := hE (permConf (Equiv.swap (0 : Fin 4) 1) y) (injective_permConf _ hy) T
    refine ⟨M, fun s hs ↦ ?_⟩
    obtain ⟨F, hFd, hFr, hFb⟩ := hM s hs
    refine ⟨F, hFd, fun w ↦ ?_, hFb⟩
    rw [hFr w, scale_exchange hp (Real.exp_ne_zero s) (Real.exp_ne_zero w) hy]
  -- the scaling of the axis `0` is analytic on the half line
  have h0 : ∀ y : SpacetimeN k, Function.Injective y →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord (0 : Fin 4) c y)) (Ioi 0) := by
    intro y hy
    obtain ⟨M, hM⟩ := hE y hy 0
    obtain ⟨F, hFd, hFr, -⟩ := hM 0 abs_zero.le
    have hg : AnalyticOnNhd ℝ (fun s : ℝ ↦ S (scaleCoord (0 : Fin 4) (Real.exp s) y)) univ :=
      analyticOnNhd_of_strip hρ hFd fun s ↦ by
        rw [hFr s, Real.exp_zero, scaleCoord_one]
    have hcomp : AnalyticOnNhd ℝ
        (fun c : ℝ ↦ S (scaleCoord (0 : Fin 4) (Real.exp (Real.log c)) y)) (Ioi 0) :=
      fun c hc ↦ (hg (Real.log c) (mem_univ _)).comp (analyticAt_log hc)
    refine AnalyticOnNhd.congr isOpen_Ioi hcomp fun c hc ↦ ?_
    rw [Real.exp_log hc]
  -- the scaling of the axes `2`, `3`
  have hA1 : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → ∀ y : SpacetimeN k, Function.Injective y →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c y)) (Ioi 0) := by
    intro j _ _ y hy
    refine AnalyticOnNhd.congr isOpen_Ioi
      (h0 (permConf (Equiv.swap (0 : Fin 4) j) y) (injective_permConf _ hy)) fun c hc ↦ ?_
    have hc0 : c ≠ 0 := ne_of_gt hc
    have h1 := hp (Equiv.swap (0 : Fin 4) j) (scaleCoord j c y)
      (scaleCoord_injective hc0 hy)
    rw [permConf_scaleCoord, Equiv.symm_swap, Equiv.swap_apply_right] at h1
    exact h1
  exact o4_invariant_of_one_turn_at_short_separations hr₁ hρ hcos hsin hC hperm hA1 hE hE2 hR
    Q hx

/-! ## From the words of the semigroup of one direction -/

/-- `O(4)` INVARIANCE FROM THE WORDS OF THE SEMIGROUP OF ONE DIRECTION. Under `hC`
    (continuity), `hperm` (the 24 permutations of the axes), `hread` (at every configuration of
    distinct points the scaling of the axis `0` is read by the words of `W`, uniformly on the
    bounded sets of the scale of the axis `1`) and `hR` (one turn at short separations): every
    element of `O(4)` is a symmetry of `S` at every configuration of distinct points. -/
theorem o4_invariant_of_words_of_one_direction {k : ℕ} {S : SpacetimeN k → ℝ}
    (W : WordSystem K Gen ι) (hL : W.Laws) (hA : W.AdjInner) (hsym : IsSymm W.T)
    {ord : ι → ℕ} {nu : ι → ℝ} {cG : ℝ} {β : ℕ} (hG : W.Growth ord nu cG β)
    (hD : Dense (Submodule.span ℂ (Set.range W.vec) : Set K))
    {r₁ θ : ℝ} (hr₁ : 0 < r₁) (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = S x)
    (hread : ∀ x : SpacetimeN k, Function.Injective x → ReadByWords W ord nu
      (fun s w ↦
        S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) x))))
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane (0 : Fin 4) 1 θ x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN k} (hx : Function.Injective x) :
    S (o4EquivN k Q x) = S x :=
  o4_invariant_of_one_direction hr₁ one_pos hcos hsin hC hperm
    (fun y hy ↦ strip_extension_of_readByWords W hL hA hsym hG hD (hread y hy) one_pos
      one_lt_half_pi)
    hR Q hx

/-- THE KERNEL OF THE MIDPOINT STATEMENT, FROM THE WORDS. Under the hypotheses of
    `o4_invariant_of_words_of_one_direction` the function `zeroOnCoincidences S` is invariant
    under `O(4)` at every configuration. -/
theorem zeroOnCoincidences_o4_invariant_of_words {k : ℕ} {S : SpacetimeN k → ℝ}
    (W : WordSystem K Gen ι) (hL : W.Laws) (hA : W.AdjInner) (hsym : IsSymm W.T)
    {ord : ι → ℕ} {nu : ι → ℝ} {cG : ℝ} {β : ℕ} (hG : W.Growth ord nu cG β)
    (hD : Dense (Submodule.span ℂ (Set.range W.vec) : Set K))
    {r₁ θ : ℝ} (hr₁ : 0 < r₁) (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = S x)
    (hread : ∀ x : SpacetimeN k, Function.Injective x → ReadByWords W ord nu
      (fun s w ↦
        S (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) x))))
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane (0 : Fin 4) 1 θ x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k) :
    zeroOnCoincidences S (o4EquivN k Q x) = zeroOnCoincidences S x :=
  zeroOnCoincidences_o4EquivN
    (fun Q' _ hy ↦ o4_invariant_of_words_of_one_direction W hL hA hsym hG hD hr₁ hcos hsin hC
      hperm hread hR Q' hy) Q x

end

end Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D
