/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
import Aperanton.IntraBlockFibreWeld4D
import Aperanton.DyadicRigorousBox

/-!
# The zero-mode commutator potential

The harmonic-oscillator bound, the radial factorization bound, the nine-dimensional ground-state
bound, and the trace bound of a faithful carrier.

## What this file proves

1. **`harmonicOscillator1D_lower_bound`.** For `a > 0`, `b > 0` and every differentiable `f` on
   the line with the stated integrability and decay,
   `a * b * ∫ f² ≤ ∫ (a² (f')² + b² u² f²)`, from the square `(a f' + b u f)² ≥ 0` and one
   integration by parts; the Gaussian `exp (-(b / (2 a)) u²)` attains equality.
2. **`crossProduct3D_transverse_lower_bound`.** For every `X ∈ ℝ³` and every differentiable `f` on
   `ℝ³` with the stated integrability and decay,
   `(1 / (2 √2)) ‖X‖ ∫ f² ≤ ∫ ((1 / 8) ‖∇f‖² + (1 / 4) ‖X × Y‖² f²) dY`; the vector field is
   `Y ↦ Y ‖X‖² - ⟨X, Y⟩ X`, of divergence `2 ‖X‖²`.
3. **`barta_radial_linear_3D_lower_bound`.** With the vector field
   `v_j(x) = θ x_j / √√(‖x‖² + b²)`, `θ = 6 / 5`, for every `b > 0` and every differentiable `ψ`
   on `ℝ³` with the stated integrability and decay,
   `(13 / 12 - (1 / √2 - 9 / 25) b) ∫ ψ² ≤ ∫ ((1 / 4) ‖∇ψ‖² + (1 / √2) ‖x‖ ψ²) dx`, and for
   `b ≤ 1 / 20000` the constant is `13 / 12`. The pointwise step is the polynomial inequality
   `α (u - u₀)² (u + 2 u₀) ≥ 0` with `u₀ = 102 / 100`.
4. **`su2ZeroMode_simon_split_and_ground_bound_4D`.** For the energy
   `su2ZeroModeEnergy9D ψ = ∫ ((1 / 2) ∑ᵢ ‖∇_{Xᵢ} ψ‖² + (1 / 2) ∑_{i<j} ‖Xᵢ × Xⱼ‖² ψ²)` on `(ℝ³)³`
   and every continuous `ψ` with continuous partial gradients that vanish outside a box:
   `∑ᵢ ∫ ((1 / 4) ‖∇_{Xᵢ} ψ‖² + (1 / √2) ‖Xᵢ‖ ψ²) ≤ su2ZeroModeEnergy9D ψ` and
   `(13 / 4) ∫ ψ² ≤ su2ZeroModeEnergy9D ψ`.
5. **`faithfulCarrier_adSq_trace_sqrt_lower_4D`.** For every `FaithfulGaugeCarrier G d`, every
   Frobenius-orthonormal basis `e` of its Lie algebra and every `X` in it, the Gram matrix
   `A_X(a, b) = ⟨[X, e_a], [X, e_b]⟩` is symmetric, `Tr A_X = c_R ‖X‖²`, its eigenvalues lie in
   `[0, 4 ‖X‖²]`, and `(c_R / 2) ‖X‖ ≤ ∑ₐ √λₐ`.
6. **`abelian_zeroMode_infimum_zero_and_candor_4D`.** With no commutator term the energy
   `(1 / 2) ∫ ‖∇ψ‖²` of the Gaussian `exp (-σ ‖x‖²)` on `ℝ³` is `(3 / 2) σ ∫ ψ²`, so the quotient
   of energy and norm takes every positive value below any `ε`; and `SO(3)` is not simply
   connected.

## The hypotheses of the closing theorems

* Items 1 to 3 take the integrability of each integrand and the decay of the boundary term on each
  axis as hypotheses; item 4 discharges them for a continuous `ψ` whose value and partial
  gradients vanish outside a box (`crossProduct3D_compact_slice_zmsb`,
  `barta3D_compact_slice_zmsb`).
* Item 4 bounds the lowest value of `su2ZeroModeEnergy9D ψ / ∫ ψ²` from below by `13 / 4`.
* Item 5 takes the carrier's Killing identity `hKilling_prop`, a field of `FaithfulGaugeCarrier`.
-/

set_option autoImplicit false

namespace Aperanton.ZeroModeCommutatorSimonBartaGap4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`ZMSB1`): 1D Annihilation Square & Coordinate-Free 3D Cross-Product Bound -/

/-- Squared Euclidean norm `x₁² + x₂² + x₃²` on `ℝ × ℝ × ℝ`. -/
def su2Vec3NormSq (x : ℝ × ℝ × ℝ) : ℝ :=
  x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

/-- Standard `su(2) ≅ ℝ³` Lie-bracket cross product `x × y` on `ℝ × ℝ × ℝ`. -/
def su2Vec3Cross (x y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1,
    x.2.2 * y.1 - x.1 * y.2.2,
    x.1 * y.2.1 - x.2.1 * y.1)

private lemma su2Vec3NormSq_nonneg_zmsb (x : ℝ × ℝ × ℝ) : 0 ≤ su2Vec3NormSq x := by
  unfold su2Vec3NormSq
  positivity

private lemma su2Vec3Cross_normSq_comm_zmsb (x y : ℝ × ℝ × ℝ) :
    su2Vec3NormSq (su2Vec3Cross x y) = su2Vec3NormSq (su2Vec3Cross y x) := by
  unfold su2Vec3NormSq su2Vec3Cross
  ring

private lemma integral_prod_vol_zmsb {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    (F : α × β → ℝ) (hF : Integrable F (volume : Measure (α × β))) :
    (∫ z : α × β, F z) = ∫ x : α, ∫ y : β, F (x, y) :=
  MeasureTheory.integral_prod F hF

private lemma integral_prod_symm_vol_zmsb {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    (F : α × β → ℝ) (hF : Integrable F (volume : Measure (α × β))) :
    (∫ z : α × β, F z) = ∫ y : β, ∫ x : α, F (x, y) :=
  MeasureTheory.integral_prod_symm F hF

private lemma annihilation_ibp_1d_zmsb
    {f f' v v' : ℝ → ℝ}
    (hf : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hv : ∀ u : ℝ, HasDerivAt v (v' u) u)
    (hint_kin : Integrable (fun u : ℝ ↦ (f' u) ^ 2) volume)
    (hint_pot : Integrable (fun u : ℝ ↦ (v u) ^ 2 * (f u) ^ 2) volume)
    (hint_div : Integrable (fun u : ℝ ↦ v' u * (f u) ^ 2) volume)
    (hint_cross : Integrable (fun u : ℝ ↦ v u * f u * f' u) volume)
    (hbot : Tendsto (fun u : ℝ ↦ v u * (f u) ^ 2) atBot (nhds 0))
    (htop : Tendsto (fun u : ℝ ↦ v u * (f u) ^ 2) atTop (nhds 0)) :
    (∫ u : ℝ, v' u * (f u) ^ 2) ≤ ∫ u : ℝ, ((f' u) ^ 2 + (v u) ^ 2 * (f u) ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ v u * (f u) ^ 2
  let g' : ℝ → ℝ := fun u ↦ v' u * (f u) ^ 2 + 2 * (v u * f u * f' u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    have hfsq : HasDerivAt (fun t : ℝ ↦ (f t) ^ 2) (2 * f u * f' u) u := by
      convert (hf u).pow 2 using 1
      ring
    convert (hv u).mul hfsq using 1
    dsimp only [g']
    ring
  have hg'_int : Integrable g' volume := hint_div.add (hint_cross.const_mul 2)
  have hg'_zero : (∫ u : ℝ, g' u) = 0 := by
    have h0 := integral_of_hasDerivAt_of_tendsto hg_deriv hg'_int hbot htop
    linarith
  have hpt : ∀ u : ℝ, v' u * (f u) ^ 2 - g' u ≤ (f' u) ^ 2 + (v u) ^ 2 * (f u) ^ 2 := fun u ↦ by
    dsimp only [g']
    have hsq : 0 ≤ (f' u + v u * f u) ^ 2 := sq_nonneg _
    nlinarith
  have hsub : Integrable (fun u : ℝ ↦ v' u * (f u) ^ 2 - g' u) volume := hint_div.sub hg'_int
  have hadd : Integrable (fun u : ℝ ↦ (f' u) ^ 2 + (v u) ^ 2 * (f u) ^ 2) volume :=
    hint_kin.add hint_pot
  have hmono := integral_mono hsub hadd hpt
  rw [integral_sub hint_div hg'_int, hg'_zero, sub_zero] at hmono
  exact hmono

private lemma exp_neg_mul_sq_dom_quad_zmsb {c : ℝ} (hc : 0 < c) (u : ℝ) :
    u ^ 2 * Real.exp (-c * u ^ 2) ≤ (2 / c) * Real.exp (-(c / 2) * u ^ 2) := by
  have h1 : (c / 2) * u ^ 2 ≤ Real.exp ((c / 2) * u ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * u ^ 2)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * u ^ 2)).le
  rw [← Real.exp_add] at h2
  have hexp_arg : (c / 2) * u ^ 2 + -c * u ^ 2 = -(c / 2) * u ^ 2 := by ring
  rw [hexp_arg] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / c)
  have hcancel : (2 / c) * ((c / 2) * u ^ 2 * Real.exp (-c * u ^ 2)) =
      u ^ 2 * Real.exp (-c * u ^ 2) := by
    field_simp [hc.ne']
  linarith

private lemma integrable_sq_mul_exp_neg_zmsb {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-c * u ^ 2)) volume := by
  have hdom : Integrable (fun u : ℝ ↦ (2 / c) * Real.exp (-(c / 2) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (half_pos hc)).const_mul (2 / c)
  have hcont : Continuous (fun u : ℝ ↦ u ^ 2 * Real.exp (-c * u ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
  exact exp_neg_mul_sq_dom_quad_zmsb hc u

private lemma tendsto_id_mul_exp_neg_atTop_zmsb {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-c * u ^ 2)) atTop (nhds 0) := by
  have hbound : ∀ᶠ u : ℝ in atTop,
      ‖u * Real.exp (-c * u ^ 2)‖ ≤ (1 / c) * u⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hu (Real.exp_pos _))]
    have h1 : c * u ^ 2 ≤ Real.exp (c * u ^ 2) := by
      linarith [Real.add_one_le_exp (c * u ^ 2)]
    have h2 : Real.exp (-c * u ^ 2) ≤ (c * u ^ 2)⁻¹ := by
      have heq : -c * u ^ 2 = -(c * u ^ 2) := by ring
      rw [heq, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have h3 := mul_le_mul_of_nonneg_left h2 hu.le
    have h4 : u * (c * u ^ 2)⁻¹ = (1 / c) * u⁻¹ := by
      field_simp [hc.ne', hu.ne']
    linarith
  have hlim : Tendsto (fun u : ℝ ↦ (1 / c) * u⁻¹) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (1 / c)
  exact squeeze_zero_norm' hbound hlim

private lemma tendsto_id_mul_exp_neg_atBot_zmsb {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-c * u ^ 2)) atBot (nhds 0) := by
  have hneg : (fun u : ℝ ↦ u * Real.exp (-c * u ^ 2)) =
      fun u : ℝ ↦ -((-u) * Real.exp (-c * (-u) ^ 2)) := by
    funext u
    simp only [neg_sq]
    ring
  rw [hneg]
  have h1 : Tendsto (fun u : ℝ ↦ (-u) * Real.exp (-c * (-u) ^ 2)) atBot (nhds 0) :=
    (tendsto_id_mul_exp_neg_atTop_zmsb hc).comp tendsto_neg_atBot_atTop
  simpa using h1.neg

/-- **`ZMSB1a` (`harmonicOscillator1D_lower_bound`):**
    Exact 1D harmonic oscillator operator lower bound proved from the annihilation-operator square
    identity `(a f' + b u f)^2 ≥ 0` + `integral_of_hasDerivAt_of_tendsto`:
    1. For every `a > 0, b > 0` and every smooth decaying `(f, f')`,
       `a * b * ∫ f^2 ≤ ∫ (a^2 (f')^2 + b^2 u^2 f^2)`;
    2. Sharp attainment: the Gaussian ground state `g(u) = exp(-(b / (2 a)) u^2)` satisfies
       `0 < ∫ g^2` and achieves exact equality `∫ (a^2 (g')^2 + b^2 u^2 g^2) = a * b * ∫ g^2`. -/
theorem harmonicOscillator1D_lower_bound
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ (f f' : ℝ → ℝ),
      (∀ u : ℝ, HasDerivAt f (f' u) u) →
      Integrable (fun u : ℝ ↦ (f u) ^ 2) volume →
      Integrable (fun u : ℝ ↦ (f' u) ^ 2) volume →
      Integrable (fun u : ℝ ↦ u ^ 2 * (f u) ^ 2) volume →
      Integrable (fun u : ℝ ↦ u * f u * f' u) volume →
      Tendsto (fun u : ℝ ↦ u * (f u) ^ 2) atBot (nhds 0) →
      Tendsto (fun u : ℝ ↦ u * (f u) ^ 2) atTop (nhds 0) →
      a * b * (∫ u : ℝ, (f u) ^ 2) ≤
        ∫ u : ℝ, (a ^ 2 * (f' u) ^ 2 + b ^ 2 * u ^ 2 * (f u) ^ 2)) ∧
    (∃ (g g' : ℝ → ℝ),
      (∀ u : ℝ, HasDerivAt g (g' u) u) ∧
      0 < (∫ u : ℝ, (g u) ^ 2) ∧
      (∫ u : ℝ, (a ^ 2 * (g' u) ^ 2 + b ^ 2 * u ^ 2 * (g u) ^ 2)) =
        a * b * (∫ u : ℝ, (g u) ^ 2)) := by
  have hlb : ∀ (f f' : ℝ → ℝ),
      (∀ u : ℝ, HasDerivAt f (f' u) u) →
      Integrable (fun u : ℝ ↦ (f u) ^ 2) volume →
      Integrable (fun u : ℝ ↦ (f' u) ^ 2) volume →
      Integrable (fun u : ℝ ↦ u ^ 2 * (f u) ^ 2) volume →
      Integrable (fun u : ℝ ↦ u * f u * f' u) volume →
      Tendsto (fun u : ℝ ↦ u * (f u) ^ 2) atBot (nhds 0) →
      Tendsto (fun u : ℝ ↦ u * (f u) ^ 2) atTop (nhds 0) →
      a * b * (∫ u : ℝ, (f u) ^ 2) ≤
        ∫ u : ℝ, (a ^ 2 * (f' u) ^ 2 + b ^ 2 * u ^ 2 * (f u) ^ 2) := by
    intro f f' hf hsq hkin hpot hcross hbot htop
    let v : ℝ → ℝ := fun u ↦ (b / a) * u
    let v' : ℝ → ℝ := fun _ ↦ b / a
    have hv : ∀ u : ℝ, HasDerivAt v (v' u) u := fun u ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (b / a) * y) ((b / a) * 1) u :=
        (hasDerivAt_id' u).const_mul (b / a)
      exact h1.congr_deriv (mul_one _)
    have hv_pot : Integrable (fun u : ℝ ↦ (v u) ^ 2 * (f u) ^ 2) volume := by
      refine (hpot.const_mul ((b / a) ^ 2)).congr (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [v]; ring
    have hv_div : Integrable (fun u : ℝ ↦ v' u * (f u) ^ 2) volume := hsq.const_mul (b / a)
    have hv_cross : Integrable (fun u : ℝ ↦ v u * f u * f' u) volume := by
      refine (hcross.const_mul (b / a)).congr (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [v]; ring
    have hv_bot : Tendsto (fun u : ℝ ↦ v u * (f u) ^ 2) atBot (nhds 0) := by
      have h1 : (fun u : ℝ ↦ v u * (f u) ^ 2) = fun u : ℝ ↦ (b / a) * (u * (f u) ^ 2) := by
        funext u; dsimp only [v]; ring
      rw [h1]
      simpa using hbot.const_mul (b / a)
    have hv_top : Tendsto (fun u : ℝ ↦ v u * (f u) ^ 2) atTop (nhds 0) := by
      have h1 : (fun u : ℝ ↦ v u * (f u) ^ 2) = fun u : ℝ ↦ (b / a) * (u * (f u) ^ 2) := by
        funext u; dsimp only [v]; ring
      rw [h1]
      simpa using htop.const_mul (b / a)
    have hmain := annihilation_ibp_1d_zmsb hf hv hkin hv_pot hv_div hv_cross hv_bot hv_top
    have hmul := mul_le_mul_of_nonneg_left hmain (sq_nonneg a)
    rw [← integral_const_mul, ← integral_const_mul] at hmul
    have hlhs : (∫ u : ℝ, a ^ 2 * (v' u * (f u) ^ 2)) = a * b * (∫ u : ℝ, (f u) ^ 2) := by
      have heq : (fun u : ℝ ↦ a ^ 2 * (v' u * (f u) ^ 2)) =
          fun u : ℝ ↦ (a * b) * (f u) ^ 2 := by
        funext u; dsimp only [v']; field_simp [ha.ne']
      rw [heq, integral_const_mul]
    have hrhs : (∫ u : ℝ, a ^ 2 * ((f' u) ^ 2 + (v u) ^ 2 * (f u) ^ 2)) =
        ∫ u : ℝ, (a ^ 2 * (f' u) ^ 2 + b ^ 2 * u ^ 2 * (f u) ^ 2) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [v]; field_simp [ha.ne']
    linarith
  refine ⟨hlb, ?_⟩
  let c : ℝ := b / a
  have hc : 0 < c := div_pos hb ha
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(c / 2) * u ^ 2)
  let g' : ℝ → ℝ := fun u ↦ -c * u * Real.exp (-(c / 2) * u ^ 2)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    dsimp only [g, g']
    have h1 : HasDerivAt (fun t : ℝ ↦ -(c / 2) * t ^ 2) (-c * u) u := by
      convert ((hasDerivAt_pow 2 u).const_mul (-(c / 2))) using 1
      ring
    convert h1.exp using 1
    ring
  have hgsq_eq : (fun u : ℝ ↦ (g u) ^ 2) = fun u : ℝ ↦ Real.exp (-c * u ^ 2) := by
    funext u; dsimp only [g]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hgsq_pos : 0 < (∫ u : ℝ, (g u) ^ 2) := by
    rw [hgsq_eq, integral_gaussian c]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)
  have hgsq_int : Integrable (fun u : ℝ ↦ (g u) ^ 2) volume := by
    rw [hgsq_eq]
    exact integrable_exp_neg_mul_sq hc
  have hquad_int : Integrable (fun u : ℝ ↦ u ^ 2 * (g u) ^ 2) volume := by
    rw [show (fun u : ℝ ↦ u ^ 2 * (g u) ^ 2) = fun u : ℝ ↦ u ^ 2 * Real.exp (-c * u ^ 2) by
      funext u; rw [show (g u) ^ 2 = Real.exp (-c * u ^ 2) from congrFun hgsq_eq u]]
    exact integrable_sq_mul_exp_neg_zmsb hc
  have hderiv_ug2 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t * (g t) ^ 2)
      ((g u) ^ 2 - 2 * c * u ^ 2 * (g u) ^ 2) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (g t) ^ 2) (2 * g u * g' u) u := by
      convert (hg_deriv u).pow 2 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t * (g t) ^ 2)
        (1 * (g u) ^ 2 + u * (2 * g u * g' u)) u := (hasDerivAt_id' u).mul h1
    refine h2.congr_deriv ?_
    dsimp only [g, g']
    ring
  have hint_d : Integrable (fun u : ℝ ↦ (g u) ^ 2 - 2 * c * u ^ 2 * (g u) ^ 2) volume :=
    hgsq_int.sub (by
      refine (hquad_int.const_mul (2 * c)).congr (Filter.Eventually.of_forall fun u ↦ ?_); ring)
  have hbot_g : Tendsto (fun u : ℝ ↦ u * (g u) ^ 2) atBot (nhds 0) := by
    rw [show (fun u : ℝ ↦ u * (g u) ^ 2) = fun u : ℝ ↦ u * Real.exp (-c * u ^ 2) by
      funext u; rw [show (g u) ^ 2 = Real.exp (-c * u ^ 2) from congrFun hgsq_eq u]]
    exact tendsto_id_mul_exp_neg_atBot_zmsb hc
  have htop_g : Tendsto (fun u : ℝ ↦ u * (g u) ^ 2) atTop (nhds 0) := by
    rw [show (fun u : ℝ ↦ u * (g u) ^ 2) = fun u : ℝ ↦ u * Real.exp (-c * u ^ 2) by
      funext u; rw [show (g u) ^ 2 = Real.exp (-c * u ^ 2) from congrFun hgsq_eq u]]
    exact tendsto_id_mul_exp_neg_atTop_zmsb hc
  have hzero : (∫ u : ℝ, ((g u) ^ 2 - 2 * c * u ^ 2 * (g u) ^ 2)) = 0 := by
    have h0 := integral_of_hasDerivAt_of_tendsto hderiv_ug2 hint_d hbot_g htop_g
    linarith
  have h2c_eq : 2 * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) = ∫ u : ℝ, (g u) ^ 2 := by
    have hq2 : Integrable (fun u : ℝ ↦ 2 * c * u ^ 2 * (g u) ^ 2) volume := by
      refine (hquad_int.const_mul (2 * c)).congr (Filter.Eventually.of_forall fun u ↦ ?_); ring
    have hsub : (∫ u : ℝ, ((g u) ^ 2 - 2 * c * u ^ 2 * (g u) ^ 2)) =
        (∫ u : ℝ, (g u) ^ 2) - ∫ u : ℝ, 2 * c * u ^ 2 * (g u) ^ 2 := integral_sub hgsq_int hq2
    have hpull : (∫ u : ℝ, 2 * c * u ^ 2 * (g u) ^ 2) = 2 * c * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); ring
    linarith
  have heq_e : (∫ u : ℝ, (a ^ 2 * (g' u) ^ 2 + b ^ 2 * u ^ 2 * (g u) ^ 2)) =
      a * b * (∫ u : ℝ, (g u) ^ 2) := by
    have hpt : (fun u : ℝ ↦ a ^ 2 * (g' u) ^ 2 + b ^ 2 * u ^ 2 * (g u) ^ 2) =
        fun u : ℝ ↦ (2 * b ^ 2) * (u ^ 2 * (g u) ^ 2) := by
      funext u
      dsimp only [g, g', c]
      field_simp [ha.ne']
      ring
    rw [hpt, integral_const_mul]
    have hrel : 2 * b ^ 2 = (a * b) * (2 * c) := by
      dsimp only [c]
      field_simp [ha.ne']
    rw [hrel, mul_assoc, h2c_eq]
  exact ⟨g, g', hg_deriv, hgsq_pos, heq_e⟩

/-- **`ZMSB1b` (`crossProduct3D_transverse_lower_bound`):**
    Coordinate-free `3D` transverse cross-product harmonic-oscillator lower bound via
    `Y_⊥ = Y - ⟨Y, X̂⟩ X̂` (`div_Y Y_⊥ = 2`, `‖X × Y‖² = ‖X‖² ‖Y_⊥‖²`):
    for EVERY `X ∈ ℝ³` (including `X = 0`) and every smooth decaying `f : ℝ³ → ℝ` with gradient
    `df = (∂₁ f, ∂₂ f, ∂₃ f)`,
    `(1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X) * ∫ f² ≤
      ∫ ((1 / 8) ‖df‖² + (1 / 4) ‖X × Y‖² f²) dY`. -/
theorem crossProduct3D_transverse_lower_bound
    (X : ℝ × ℝ × ℝ)
    (f : ℝ × ℝ × ℝ → ℝ) (df : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hd1 : ∀ y₂ y₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (u, y₂, y₃)) (df (t, y₂, y₃)).1 t)
    (hd2 : ∀ y₁ y₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (y₁, u, y₃)) (df (y₁, t, y₃)).2.1 t)
    (hd3 : ∀ y₁ y₂ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (y₁, y₂, u)) (df (y₁, y₂, t)).2.2 t)
    (hsq : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (f Y) ^ 2) volume)
    (hkin1 : Integrable (fun Y : ℝ × ℝ × ℝ ↦ ((df Y).1) ^ 2) volume)
    (hkin2 : Integrable (fun Y : ℝ × ℝ × ℝ ↦ ((df Y).2.1) ^ 2) volume)
    (hkin3 : Integrable (fun Y : ℝ × ℝ × ℝ ↦ ((df Y).2.2) ^ 2) volume)
    (hcross1 : Integrable (fun Y : ℝ × ℝ × ℝ ↦
      (Y.1 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.1) *
        f Y * (df Y).1) volume)
    (hcross2 : Integrable (fun Y : ℝ × ℝ × ℝ ↦
      (Y.2.1 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.1) *
        f Y * (df Y).2.1) volume)
    (hcross3 : Integrable (fun Y : ℝ × ℝ × ℝ ↦
      (Y.2.2 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.2) *
        f Y * (df Y).2.2) volume)
    (hpot_c1 : Integrable (fun Y : ℝ × ℝ × ℝ ↦
      (Y.1 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.1) ^ 2 *
        (f Y) ^ 2) volume)
    (hpot_c2 : Integrable (fun Y : ℝ × ℝ × ℝ ↦
      (Y.2.1 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.1) ^ 2 *
        (f Y) ^ 2) volume)
    (hpot_c3 : Integrable (fun Y : ℝ × ℝ × ℝ ↦
      (Y.2.2 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.2) ^ 2 *
        (f Y) ^ 2) volume)
    (hbot1 : ∀ y₂ y₃ : ℝ, Tendsto (fun u : ℝ ↦
      (u * su2Vec3NormSq X - (X.1 * u + X.2.1 * y₂ + X.2.2 * y₃) * X.1) *
        (f (u, y₂, y₃)) ^ 2) atBot (nhds 0))
    (htop1 : ∀ y₂ y₃ : ℝ, Tendsto (fun u : ℝ ↦
      (u * su2Vec3NormSq X - (X.1 * u + X.2.1 * y₂ + X.2.2 * y₃) * X.1) *
        (f (u, y₂, y₃)) ^ 2) atTop (nhds 0))
    (hbot2 : ∀ y₁ y₃ : ℝ, Tendsto (fun u : ℝ ↦
      (u * su2Vec3NormSq X - (X.1 * y₁ + X.2.1 * u + X.2.2 * y₃) * X.2.1) *
        (f (y₁, u, y₃)) ^ 2) atBot (nhds 0))
    (htop2 : ∀ y₁ y₃ : ℝ, Tendsto (fun u : ℝ ↦
      (u * su2Vec3NormSq X - (X.1 * y₁ + X.2.1 * u + X.2.2 * y₃) * X.2.1) *
        (f (y₁, u, y₃)) ^ 2) atTop (nhds 0))
    (hbot3 : ∀ y₁ y₂ : ℝ, Tendsto (fun u : ℝ ↦
      (u * su2Vec3NormSq X - (X.1 * y₁ + X.2.1 * y₂ + X.2.2 * u) * X.2.2) *
        (f (y₁, y₂, u)) ^ 2) atBot (nhds 0))
    (htop3 : ∀ y₁ y₂ : ℝ, Tendsto (fun u : ℝ ↦
      (u * su2Vec3NormSq X - (X.1 * y₁ + X.2.1 * y₂ + X.2.2 * u) * X.2.2) *
        (f (y₁, y₂, u)) ^ 2) atTop (nhds 0)) :
    (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X) *
        (∫ Y : ℝ × ℝ × ℝ, (f Y) ^ 2) ≤
      ∫ Y : ℝ × ℝ × ℝ,
        ((1 / 8 : ℝ) * su2Vec3NormSq (df Y) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X Y) * (f Y) ^ 2) := by
  by_cases hX0 : su2Vec3NormSq X = 0
  · rw [hX0, Real.sqrt_zero, mul_zero, zero_mul]
    exact integral_nonneg fun Y ↦ by
      have h1 := su2Vec3NormSq_nonneg_zmsb (df Y)
      have h2 := su2Vec3NormSq_nonneg_zmsb (su2Vec3Cross X Y)
      positivity
  have hR2_pos : 0 < su2Vec3NormSq X :=
    lt_of_le_of_ne (su2Vec3NormSq_nonneg_zmsb X) (Ne.symm hX0)
  set R2 := su2Vec3NormSq X
  set R := Real.sqrt R2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_sq : R ^ 2 = R2 := Real.sq_sqrt hR2_pos.le
  set c := Real.sqrt 2 / R
  let w1 : ℝ × ℝ × ℝ → ℝ := fun Y ↦
    Y.1 * R2 - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.1
  let w2 : ℝ × ℝ × ℝ → ℝ := fun Y ↦
    Y.2.1 * R2 - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.1
  let w3 : ℝ × ℝ × ℝ → ℝ := fun Y ↦
    Y.2.2 * R2 - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.2
  have hlagrange : ∀ Y : ℝ × ℝ × ℝ,
      c ^ 2 * ((w1 Y) ^ 2 + (w2 Y) ^ 2 + (w3 Y) ^ 2) =
        2 * su2Vec3NormSq (su2Vec3Cross X Y) := fun Y ↦ by
    have hpoly : (w1 Y) ^ 2 + (w2 Y) ^ 2 + (w3 Y) ^ 2 =
        R2 * su2Vec3NormSq (su2Vec3Cross X Y) := by
      dsimp only [w1, w2, w3, R2]
      unfold su2Vec3NormSq su2Vec3Cross
      ring
    rw [hpoly]
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt two_pos.le, hR_sq]
    field_simp [hR2_pos.ne']
  -- Axis 1 bound via Fubini `volume = volume.prod (volume.prod volume)`
  have hax1 : (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.1 ^ 2)) * (f Y) ^ 2) ≤
      ∫ Y : ℝ × ℝ × ℝ, (((df Y).1) ^ 2 + (c * w1 Y) ^ 2 * (f Y) ^ 2) := by
    have hI_div : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * (R2 - X.1 ^ 2)) * (f Y) ^ 2) volume :=
      hsq.const_mul (c * (R2 - X.1 ^ 2))
    have hI_pot : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * w1 Y) ^ 2 * (f Y) ^ 2) volume := by
      refine (hpot_c1.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun Y ↦ ?_)
      dsimp only [w1]; ring
    have hI_cross : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * w1 Y) * f Y * (df Y).1) volume := by
      refine (hcross1.const_mul c).congr (Filter.Eventually.of_forall fun Y ↦ ?_)
      dsimp only [w1]; ring
    have hI_rhs : Integrable (fun Y : ℝ × ℝ × ℝ ↦
        ((df Y).1) ^ 2 + (c * w1 Y) ^ 2 * (f Y) ^ 2) volume := hkin1.add hI_pot
    rw [integral_prod_symm_vol_zmsb _ hI_div, integral_prod_symm_vol_zmsb _ hI_rhs]
    have hae_kin := hkin1.prod_left_ae
    have hae_pot := hI_pot.prod_left_ae
    have hae_div := hI_div.prod_left_ae
    have hae_crs := hI_cross.prod_left_ae
    refine integral_mono_ae hI_div.integral_prod_right hI_rhs.integral_prod_right ?_
    filter_upwards [hae_kin, hae_pot, hae_div, hae_crs] with y23 h1k h1p h1d h1c
    have hv1 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ c * w1 (t, y23))
        (c * (R2 - X.1 ^ 2)) u := fun u ↦ by
      dsimp only [w1]
      have hlin : HasDerivAt (fun t : ℝ ↦
          c * (t * R2 - (X.1 * t + X.2.1 * y23.1 + X.2.2 * y23.2) * X.1))
          (c * (1 * R2 - (X.1 * 1 + 0 + 0) * X.1)) u :=
        ((((hasDerivAt_id u).mul_const R2).sub
          (((((hasDerivAt_id u).const_mul X.1).add (hasDerivAt_const u _)).add
            (hasDerivAt_const u _)).mul_const X.1))).const_mul c
      convert hlin using 1
      ring
    have hbot_c : Tendsto (fun u : ℝ ↦ (c * w1 (u, y23)) * (f (u, y23)) ^ 2) atBot (nhds 0) := by
      have heq : (fun u : ℝ ↦ (c * w1 (u, y23)) * (f (u, y23)) ^ 2) =
          fun u : ℝ ↦ c * (w1 (u, y23) * (f (u, y23)) ^ 2) := by funext u; ring
      rw [heq]
      simpa using (hbot1 y23.1 y23.2).const_mul c
    have htop_c : Tendsto (fun u : ℝ ↦ (c * w1 (u, y23)) * (f (u, y23)) ^ 2) atTop (nhds 0) := by
      have heq : (fun u : ℝ ↦ (c * w1 (u, y23)) * (f (u, y23)) ^ 2) =
          fun u : ℝ ↦ c * (w1 (u, y23) * (f (u, y23)) ^ 2) := by funext u; ring
      rw [heq]
      simpa using (htop1 y23.1 y23.2).const_mul c
    exact annihilation_ibp_1d_zmsb (hd1 y23.1 y23.2) hv1 h1k h1p h1d h1c hbot_c htop_c
  -- Axis 2 bound via `integral_prod` then `integral_prod_symm` on inner `ℝ × ℝ`
  have hax2 : (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.2.1 ^ 2)) * (f Y) ^ 2) ≤
      ∫ Y : ℝ × ℝ × ℝ, (((df Y).2.1) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2) := by
    have hI_div : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * (R2 - X.2.1 ^ 2)) * (f Y) ^ 2) volume :=
      hsq.const_mul (c * (R2 - X.2.1 ^ 2))
    have hI_pot : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * w2 Y) ^ 2 * (f Y) ^ 2) volume := by
      refine (hpot_c2.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun Y ↦ ?_)
      dsimp only [w2]; ring
    have hI_cross : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * w2 Y) * f Y * (df Y).2.1) volume := by
      refine (hcross2.const_mul c).congr (Filter.Eventually.of_forall fun Y ↦ ?_)
      dsimp only [w2]; ring
    have hI_rhs : Integrable (fun Y : ℝ × ℝ × ℝ ↦
        ((df Y).2.1) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2) volume := hkin2.add hI_pot
    rw [integral_prod_vol_zmsb _ hI_div, integral_prod_vol_zmsb _ hI_rhs]
    refine integral_mono_ae hI_div.integral_prod_left hI_rhs.integral_prod_left ?_
    filter_upwards [hkin2.prod_right_ae, hI_pot.prod_right_ae, hI_div.prod_right_ae,
      hI_cross.prod_right_ae, hI_rhs.prod_right_ae] with y1 h2k h2p h2d h2c h2r
    rw [integral_prod_symm_vol_zmsb _ h2d, integral_prod_symm_vol_zmsb _ h2r]
    refine integral_mono_ae h2d.integral_prod_right h2r.integral_prod_right ?_
    filter_upwards [h2k.prod_left_ae, h2p.prod_left_ae, h2d.prod_left_ae, h2c.prod_left_ae] with
      y3 h3k h3p h3d h3c
    have hv2 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ c * w2 (y1, t, y3)) (c * (R2 - X.2.1 ^ 2)) u :=
      fun u ↦ by
        dsimp only [w2]
        have hlin : HasDerivAt (fun t : ℝ ↦
            c * (t * R2 - (X.1 * y1 + X.2.1 * t + X.2.2 * y3) * X.2.1))
            (c * (1 * R2 - (0 + X.2.1 * 1 + 0) * X.2.1)) u :=
          ((((hasDerivAt_id u).mul_const R2).sub
            ((((hasDerivAt_const u _).add ((hasDerivAt_id u).const_mul X.2.1)).add
              (hasDerivAt_const u _)).mul_const X.2.1))).const_mul c
        convert hlin using 1
        ring
    have hbot_c : Tendsto (fun u : ℝ ↦ (c * w2 (y1, u, y3)) * (f (y1, u, y3)) ^ 2)
        atBot (nhds 0) := by
      have heq : (fun u : ℝ ↦ (c * w2 (y1, u, y3)) * (f (y1, u, y3)) ^ 2) =
          fun u : ℝ ↦ c * (w2 (y1, u, y3) * (f (y1, u, y3)) ^ 2) := by funext u; ring
      rw [heq]
      simpa using (hbot2 y1 y3).const_mul c
    have htop_c : Tendsto (fun u : ℝ ↦ (c * w2 (y1, u, y3)) * (f (y1, u, y3)) ^ 2)
        atTop (nhds 0) := by
      have heq : (fun u : ℝ ↦ (c * w2 (y1, u, y3)) * (f (y1, u, y3)) ^ 2) =
          fun u : ℝ ↦ c * (w2 (y1, u, y3) * (f (y1, u, y3)) ^ 2) := by funext u; ring
      rw [heq]
      simpa using (htop2 y1 y3).const_mul c
    exact annihilation_ibp_1d_zmsb (hd2 y1 y3) hv2 h3k h3p h3d h3c hbot_c htop_c
  -- Axis 3 bound via `integral_prod` then `integral_prod` on inner `ℝ × ℝ`
  have hax3 : (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.2.2 ^ 2)) * (f Y) ^ 2) ≤
      ∫ Y : ℝ × ℝ × ℝ, (((df Y).2.2) ^ 2 + (c * w3 Y) ^ 2 * (f Y) ^ 2) := by
    have hI_div : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * (R2 - X.2.2 ^ 2)) * (f Y) ^ 2) volume :=
      hsq.const_mul (c * (R2 - X.2.2 ^ 2))
    have hI_pot : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * w3 Y) ^ 2 * (f Y) ^ 2) volume := by
      refine (hpot_c3.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun Y ↦ ?_)
      dsimp only [w3]; ring
    have hI_cross : Integrable (fun Y : ℝ × ℝ × ℝ ↦ (c * w3 Y) * f Y * (df Y).2.2) volume := by
      refine (hcross3.const_mul c).congr (Filter.Eventually.of_forall fun Y ↦ ?_)
      dsimp only [w3]; ring
    have hI_rhs : Integrable (fun Y : ℝ × ℝ × ℝ ↦
        ((df Y).2.2) ^ 2 + (c * w3 Y) ^ 2 * (f Y) ^ 2) volume := hkin3.add hI_pot
    rw [integral_prod_vol_zmsb _ hI_div, integral_prod_vol_zmsb _ hI_rhs]
    refine integral_mono_ae hI_div.integral_prod_left hI_rhs.integral_prod_left ?_
    filter_upwards [hkin3.prod_right_ae, hI_pot.prod_right_ae, hI_div.prod_right_ae,
      hI_cross.prod_right_ae, hI_rhs.prod_right_ae] with y1 h2k h2p h2d h2c h2r
    rw [integral_prod_vol_zmsb _ h2d, integral_prod_vol_zmsb _ h2r]
    refine integral_mono_ae h2d.integral_prod_left h2r.integral_prod_left ?_
    filter_upwards [h2k.prod_right_ae, h2p.prod_right_ae, h2d.prod_right_ae, h2c.prod_right_ae] with
      y2 h3k h3p h3d h3c
    have hv3 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ c * w3 (y1, y2, t)) (c * (R2 - X.2.2 ^ 2)) u :=
      fun u ↦ by
        dsimp only [w3]
        have hlin : HasDerivAt (fun t : ℝ ↦
            c * (t * R2 - (X.1 * y1 + X.2.1 * y2 + X.2.2 * t) * X.2.2))
            (c * (1 * R2 - (0 + X.2.2 * 1) * X.2.2)) u :=
          ((((hasDerivAt_id u).mul_const R2).sub
            (((hasDerivAt_const u _).add
              ((hasDerivAt_id u).const_mul X.2.2)).mul_const X.2.2))).const_mul c
        convert hlin using 1
        ring
    have hbot_c : Tendsto (fun u : ℝ ↦ (c * w3 (y1, y2, u)) * (f (y1, y2, u)) ^ 2)
        atBot (nhds 0) := by
      have heq : (fun u : ℝ ↦ (c * w3 (y1, y2, u)) * (f (y1, y2, u)) ^ 2) =
          fun u : ℝ ↦ c * (w3 (y1, y2, u) * (f (y1, y2, u)) ^ 2) := by funext u; ring
      rw [heq]
      simpa using (hbot3 y1 y2).const_mul c
    have htop_c : Tendsto (fun u : ℝ ↦ (c * w3 (y1, y2, u)) * (f (y1, y2, u)) ^ 2)
        atTop (nhds 0) := by
      have heq : (fun u : ℝ ↦ (c * w3 (y1, y2, u)) * (f (y1, y2, u)) ^ 2) =
          fun u : ℝ ↦ c * (w3 (y1, y2, u) * (f (y1, y2, u)) ^ 2) := by funext u; ring
      rw [heq]
      simpa using (htop3 y1 y2).const_mul c
    exact annihilation_ibp_1d_zmsb (hd3 y1 y2) hv3 h3k h3p h3d h3c hbot_c htop_c
  -- Sum the 3 axes and multiply by 1 / 8
  have hI_r1 : Integrable (fun Y : ℝ × ℝ × ℝ ↦ ((df Y).1) ^ 2 + (c * w1 Y) ^ 2 * (f Y) ^ 2)
      volume :=
    hkin1.add ((hpot_c1.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun Y ↦ by
      dsimp only [w1]; ring))
  have hI_r2 : Integrable (fun Y : ℝ × ℝ × ℝ ↦ ((df Y).2.1) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2)
      volume :=
    hkin2.add ((hpot_c2.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun Y ↦ by
      dsimp only [w2]; ring))
  have hI_r3 : Integrable (fun Y : ℝ × ℝ × ℝ ↦ ((df Y).2.2) ^ 2 + (c * w3 Y) ^ 2 * (f Y) ^ 2)
      volume :=
    hkin3.add ((hpot_c3.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun Y ↦ by
      dsimp only [w3]; ring))
  have hsum_ineq :
      (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.1 ^ 2)) * (f Y) ^ 2) +
      (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.2.1 ^ 2)) * (f Y) ^ 2) +
      (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.2.2 ^ 2)) * (f Y) ^ 2) ≤
      (∫ Y : ℝ × ℝ × ℝ, (((df Y).1) ^ 2 + (c * w1 Y) ^ 2 * (f Y) ^ 2)) +
      (∫ Y : ℝ × ℝ × ℝ, (((df Y).2.1) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2)) +
      (∫ Y : ℝ × ℝ × ℝ, (((df Y).2.2) ^ 2 + (c * w3 Y) ^ 2 * (f Y) ^ 2)) := by linarith
  have hlhs_eq :
      (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.1 ^ 2)) * (f Y) ^ 2) +
      (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.2.1 ^ 2)) * (f Y) ^ 2) +
      (∫ Y : ℝ × ℝ × ℝ, (c * (R2 - X.2.2 ^ 2)) * (f Y) ^ 2) =
      (2 * Real.sqrt 2 * R) * (∫ Y : ℝ × ℝ × ℝ, (f Y) ^ 2) := by
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hcoeff : c * (R2 - X.1 ^ 2) + c * (R2 - X.2.1 ^ 2) + c * (R2 - X.2.2 ^ 2) =
        2 * Real.sqrt 2 * R := by
      have hsumR2 : R2 - X.1 ^ 2 + (R2 - X.2.1 ^ 2) + (R2 - X.2.2 ^ 2) = 2 * R2 := by
        dsimp only [R2]; unfold su2Vec3NormSq; ring
      have hcR : c * (2 * R2) = 2 * Real.sqrt 2 * R := by
        dsimp only [c]; rw [← hR_sq]; field_simp [hR_pos.ne']
      have hfac : c * (R2 - X.1 ^ 2) + c * (R2 - X.2.1 ^ 2) + c * (R2 - X.2.2 ^ 2) =
          c * (R2 - X.1 ^ 2 + (R2 - X.2.1 ^ 2) + (R2 - X.2.2 ^ 2)) := by ring
      rw [hfac, hsumR2, hcR]
    rw [← add_mul, ← add_mul, hcoeff]
  have hrhs_eq :
      (∫ Y : ℝ × ℝ × ℝ, (((df Y).1) ^ 2 + (c * w1 Y) ^ 2 * (f Y) ^ 2)) +
      (∫ Y : ℝ × ℝ × ℝ, (((df Y).2.1) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2)) +
      (∫ Y : ℝ × ℝ × ℝ, (((df Y).2.2) ^ 2 + (c * w3 Y) ^ 2 * (f Y) ^ 2)) =
      8 * (∫ Y : ℝ × ℝ × ℝ, ((1 / 8 : ℝ) * su2Vec3NormSq (df Y) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X Y) * (f Y) ^ 2)) := by
    have hI_r12 : Integrable (fun Y : ℝ × ℝ × ℝ ↦
        ((df Y).1) ^ 2 + (c * w1 Y) ^ 2 * (f Y) ^ 2 +
          (((df Y).2.1) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2)) volume := hI_r1.add hI_r2
    rw [← integral_add hI_r1 hI_r2, ← integral_add hI_r12 hI_r3, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y ↦ ?_)
    have hlag := hlagrange Y
    have hsum_w : (c * w1 Y) ^ 2 * (f Y) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2 +
        (c * w3 Y) ^ 2 * (f Y) ^ 2 =
        (2 * su2Vec3NormSq (su2Vec3Cross X Y)) * (f Y) ^ 2 := by
      rw [← hlag]; ring
    have hdf : su2Vec3NormSq (df Y) =
        ((df Y).1) ^ 2 + ((df Y).2.1) ^ 2 + ((df Y).2.2) ^ 2 := rfl
    have hgoal : ((df Y).1) ^ 2 + (c * w1 Y) ^ 2 * (f Y) ^ 2 +
        (((df Y).2.1) ^ 2 + (c * w2 Y) ^ 2 * (f Y) ^ 2) +
        (((df Y).2.2) ^ 2 + (c * w3 Y) ^ 2 * (f Y) ^ 2) =
        8 * ((1 / 8 : ℝ) * su2Vec3NormSq (df Y) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X Y) * (f Y) ^ 2) := by
      rw [hdf]; linarith
    exact hgoal
  have h8 : (2 * Real.sqrt 2 * R) * (∫ Y : ℝ × ℝ × ℝ, (f Y) ^ 2) ≤
      8 * (∫ Y : ℝ × ℝ × ℝ, ((1 / 8 : ℝ) * su2Vec3NormSq (df Y) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X Y) * (f Y) ^ 2)) := by linarith
  have hsqrt2 : (2 * Real.sqrt 2 * R) / 8 = (1 / (2 * Real.sqrt 2)) * R := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs2_ne]
    nlinarith
  have hdiv := div_le_div_of_nonneg_right h8 (by norm_num : (0 : ℝ) ≤ 8)
  have hlhs_d : (2 * Real.sqrt 2 * R) * (∫ Y : ℝ × ℝ × ℝ, (f Y) ^ 2) / 8 =
      (1 / (2 * Real.sqrt 2)) * R * (∫ Y : ℝ × ℝ × ℝ, (f Y) ^ 2) := by
    rw [mul_div_right_comm, hsqrt2]
  have hrhs_d : 8 * (∫ Y : ℝ × ℝ × ℝ, ((1 / 8 : ℝ) * su2Vec3NormSq (df Y) +
      (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X Y) * (f Y) ^ 2)) / 8 =
      ∫ Y : ℝ × ℝ × ℝ, ((1 / 8 : ℝ) * su2Vec3NormSq (df Y) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X Y) * (f Y) ^ 2) := by ring
  linarith

/-! ## Section 2 (`ZMSB2`): Smooth 3D Barta Factorization & Algebraic Lower Bound `≥ 13 / 12` -/

/-- Smooth `3D` Barta radial factorization vector field `v_j(x) = θ * x_j / sqrt (sqrt (‖x‖² + b²))`
    on `ℝ × ℝ × ℝ` (regularized smoothly at the origin for `b > 0`). -/
def bartaSmoothRadialField3D (θ b : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let q := Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))
  (θ * x.1 / q, θ * x.2.1 / q, θ * x.2.2 / q)

private lemma inv_sqrt2_bounds_zmsb :
    (7071 / 10000 : ℝ) < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < (7072 / 10000 : ℝ) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  constructor
  · rw [lt_div_iff₀ hs2_pos]
    have hsq : ((7071 / 10000 : ℝ) * Real.sqrt 2) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, hs2_sq]; norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 7071 / 10000) hs2_pos]
  · rw [div_lt_iff₀ hs2_pos]
    have hsq : (1 : ℝ) ^ 2 < ((7072 / 10000 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, hs2_sq]; norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 7072 / 10000) hs2_pos]

private lemma barta_1d_deriv_zmsb {θ C : ℝ} (hC : 0 < C) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ θ * u / Real.sqrt (Real.sqrt (u ^ 2 + C)))
      (θ * (1 / Real.sqrt (Real.sqrt (t ^ 2 + C)) -
        t ^ 2 / (2 * (Real.sqrt (Real.sqrt (t ^ 2 + C))) ^ 5))) t := by
  have harg_pos : 0 < t ^ 2 + C := by positivity
  set s := Real.sqrt (t ^ 2 + C)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr harg_pos
  set q := Real.sqrt s
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hs_pos
  have hq_sq : q ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hd_arg : HasDerivAt (fun u : ℝ ↦ u ^ 2 + C) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).add (hasDerivAt_const t C) using 1
    ring
  have hd_s : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + C)) (t / s) t :=
    (hd_arg.sqrt harg_pos.ne').congr_deriv (mul_div_mul_left t s two_ne_zero)
  have hd_q : HasDerivAt (fun u : ℝ ↦ Real.sqrt (Real.sqrt (u ^ 2 + C)))
      (t / (2 * q ^ 3)) t := by
    refine (hd_s.sqrt hs_pos.ne').congr_deriv ?_
    change t / s / (2 * q) = t / (2 * q ^ 3)
    rw [show q ^ 3 = s * q by rw [← hq_sq]; ring, div_div]
    congr 1
    ring
  have hd_num : HasDerivAt (fun u : ℝ ↦ θ * u) θ t :=
    ((hasDerivAt_id' t).const_mul θ).congr_deriv (mul_one θ)
  convert hd_num.div hd_q hq_pos.ne' using 1
  field_simp [hq_pos.ne']
  ring

private lemma barta_pointwise_potential_lower_zmsb {b : ℝ} (hb : 0 < b) (x : ℝ × ℝ × ℝ) :
    let θ : ℝ := 6 / 5
    let q := Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))
    let v := bartaSmoothRadialField3D θ b x
    let div_v := θ * (3 / q - su2Vec3NormSq x / (2 * q ^ 5))
    3 * (1 / Real.sqrt 2 - 9 / 25) * (102 / 100 : ℝ) ^ 2 - (1 / Real.sqrt 2 - 9 / 25) * b ≤
      (1 / 4 : ℝ) * (div_v - su2Vec3NormSq v) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) := by
  intro θ q v div_v
  have hr2_nn : 0 ≤ su2Vec3NormSq x := su2Vec3NormSq_nonneg_zmsb x
  set r := Real.sqrt (su2Vec3NormSq x)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = su2Vec3NormSq x := Real.sq_sqrt hr2_nn
  set s := Real.sqrt (su2Vec3NormSq x + b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = r ^ 2 + b ^ 2 := by rw [hr_sq]; exact Real.sq_sqrt (by positivity)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hs_pos
  have hq_sq : q ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hq4 : q ^ 4 = r ^ 2 + b ^ 2 := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hq_sq]
      _ = r ^ 2 + b ^ 2 := hs_sq
  have hdiv_ge : 5 * θ / (2 * q) ≤ div_v := by
    dsimp only [div_v]
    have hle : su2Vec3NormSq x ≤ q ^ 4 := by rw [← hr_sq, hq4]; nlinarith
    have hfrac : su2Vec3NormSq x / (2 * q ^ 5) ≤ 1 / (2 * q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc su2Vec3NormSq x * (2 * q) ≤ q ^ 4 * (2 * q) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 1 * (2 * q ^ 5) := by ring
    have hθ_pos : (0 : ℝ) < θ := by dsimp only [θ]; norm_num
    have hid : 5 * θ / (2 * q) = θ * (3 / q - 1 / (2 * q)) := by
      field_simp
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith) hθ_pos.le
  have hv_sq_le : su2Vec3NormSq v ≤ θ ^ 2 * r := by
    have hv_eq : su2Vec3NormSq v = θ ^ 2 * r ^ 2 / s := by
      have hv_unf : su2Vec3NormSq v =
          (θ * x.1 / q) ^ 2 + (θ * x.2.1 / q) ^ 2 + (θ * x.2.2 / q) ^ 2 := rfl
      have hx_unf : su2Vec3NormSq x = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := rfl
      rw [hv_unf, ← hq_sq, hr_sq, hx_unf]
      ring
    rw [hv_eq]
    have hr_le_s : r ≤ s := by
      have hsq : r ^ 2 ≤ s ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith
    rw [div_le_iff₀ hs_pos]
    have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
    nlinarith [mul_nonneg (mul_nonneg hθ2 hr_nn) (sub_nonneg.mpr hr_le_s)]
  have hs_le_rb : s ≤ r + b := by
    have hsq : s ^ 2 ≤ (r + b) ^ 2 := by rw [hs_sq]; nlinarith
    nlinarith
  set u := Real.sqrt (r + b)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = r + b := Real.sq_sqrt (by linarith)
  have hq_le_u : q ≤ u := Real.sqrt_le_sqrt hs_le_rb
  have hinv_le : 1 / u ≤ 1 / q := one_div_le_one_div_of_le hq_pos hq_le_u
  set α : ℝ := 1 / Real.sqrt 2 - 9 / 25
  have ⟨hs2_lo, hs2_hi⟩ := inv_sqrt2_bounds_zmsb
  have hα_lo : (3471 / 10000 : ℝ) < α := by dsimp only [α]; linarith
  have hα_hi : α < (3472 / 10000 : ℝ) := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  let u0 : ℝ := 102 / 100
  have hu0_pos : 0 < u0 := by dsimp only [u0]; norm_num
  have hcub_pos : 0 ≤ α * (u - u0) ^ 2 * (u + 2 * u0) := by positivity
  have hrem_nn : 0 ≤ (3 / 4 : ℝ) - 2 * α * u0 ^ 3 := by dsimp only [u0]; nlinarith
  have hpoly : 3 * α * u0 ^ 2 ≤ (3 / 4 : ℝ) / u + α * u ^ 2 := by
    rw [← sub_nonneg]
    have hident : (3 / 4 : ℝ) / u + α * u ^ 2 - 3 * α * u0 ^ 2 =
        (α * (u - u0) ^ 2 * (u + 2 * u0) + ((3 / 4 : ℝ) - 2 * α * u0 ^ 3)) / u := by
      field_simp [hu_pos.ne']
      ring
    rw [hident]
    exact div_nonneg (add_nonneg hcub_pos hrem_nn) hu_pos.le
  have hstep1 : (1 / 4 : ℝ) * (5 * θ / (2 * q)) + α * r ≤
      (1 / 4 : ℝ) * (div_v - su2Vec3NormSq v) + (1 / Real.sqrt 2) * r := by
    have hθ2_eq : (1 / 4 : ℝ) * θ ^ 2 = 9 / 25 := by dsimp only [θ]; norm_num
    have hvr : (1 / 4 : ℝ) * su2Vec3NormSq v ≤ (9 / 25 : ℝ) * r := by
      calc (1 / 4 : ℝ) * su2Vec3NormSq v ≤ (1 / 4 : ℝ) * (θ ^ 2 * r) :=
            mul_le_mul_of_nonneg_left hv_sq_le (by norm_num)
        _ = ((1 / 4 : ℝ) * θ ^ 2) * r := by ring
        _ = (9 / 25 : ℝ) * r := by rw [hθ2_eq]
    have hαr : α * r = (1 / Real.sqrt 2) * r - (9 / 25 : ℝ) * r := by
      dsimp only [α]; ring
    have hdq : (1 / 4 : ℝ) * (5 * θ / (2 * q)) ≤ (1 / 4 : ℝ) * div_v :=
      mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
    rw [hαr]
    linarith
  have hstep2 : (3 / 4 : ℝ) / u ≤ (1 / 4 : ℝ) * (5 * θ / (2 * q)) := by
    have h5θ : (1 / 4 : ℝ) * (5 * θ / (2 * q)) = (3 / 4 : ℝ) * (1 / q) := by
      dsimp only [θ]; ring
    rw [h5θ, show (3 / 4 : ℝ) / u = (3 / 4 : ℝ) * (1 / u) by ring]
    exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)
  have hstep3 : α * r = α * u ^ 2 - α * b := by rw [hu_sq]; ring
  linarith

/-- **`ZMSB2` (`barta_radial_linear_3D_lower_bound`):**
    Pure-algebraic 3D Barta radial linear-potential ground-state lower bound (zero Airy ODEs!):
    for every `0 < b` and every smooth decaying `ψ : ℝ³ → ℝ` with gradient `dψ`,
    1. `((13 / 12 : ℝ) - (1 / Real.sqrt 2 - 9 / 25) * b) * ∫ ψ² ≤
        ∫ ((1 / 4) ‖dψ‖² + (1 / √2) ‖x‖ ψ²) dx`;
    2. For `b ≤ 1 / 20000`, unconditionally `(13 / 12 : ℝ) * ∫ ψ² ≤
        ∫ ((1 / 4) ‖dψ‖² + (1 / √2) ‖x‖ ψ²) dx`! -/
theorem barta_radial_linear_3D_lower_bound
    {b : ℝ} (hb : 0 < b)
    (ψ : ℝ × ℝ × ℝ → ℝ) (dψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hd1 : ∀ x₂ x₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ ψ (u, x₂, x₃)) (dψ (t, x₂, x₃)).1 t)
    (hd2 : ∀ x₁ x₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ ψ (x₁, u, x₃)) (dψ (x₁, t, x₃)).2.1 t)
    (hd3 : ∀ x₁ x₂ t : ℝ, HasDerivAt (fun u : ℝ ↦ ψ (x₁, x₂, u)) (dψ (x₁, x₂, t)).2.2 t)
    (hsq : Integrable (fun x : ℝ × ℝ × ℝ ↦ (ψ x) ^ 2) volume)
    (hkin1 : Integrable (fun x : ℝ × ℝ × ℝ ↦ ((dψ x).1) ^ 2) volume)
    (hkin2 : Integrable (fun x : ℝ × ℝ × ℝ ↦ ((dψ x).2.1) ^ 2) volume)
    (hkin3 : Integrable (fun x : ℝ × ℝ × ℝ ↦ ((dψ x).2.2) ^ 2) volume)
    (hlin : Integrable (fun x : ℝ × ℝ × ℝ ↦ Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2) volume)
    (hv1_sq : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D (6 / 5) b x).1) ^ 2 * (ψ x) ^ 2) volume)
    (hv2_sq : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D (6 / 5) b x).2.1) ^ 2 * (ψ x) ^ 2) volume)
    (hv3_sq : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D (6 / 5) b x).2.2) ^ 2 * (ψ x) ^ 2) volume)
    (hv1_div : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((6 / 5 : ℝ) * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
        x.1 ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5))) *
        (ψ x) ^ 2) volume)
    (hv2_div : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((6 / 5 : ℝ) * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
        x.2.1 ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5))) *
        (ψ x) ^ 2) volume)
    (hv3_div : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((6 / 5 : ℝ) * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
        x.2.2 ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5))) *
        (ψ x) ^ 2) volume)
    (hv1_crs : Integrable (fun x : ℝ × ℝ × ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b x).1 * ψ x * (dψ x).1) volume)
    (hv2_crs : Integrable (fun x : ℝ × ℝ × ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b x).2.1 * ψ x * (dψ x).2.1) volume)
    (hv3_crs : Integrable (fun x : ℝ × ℝ × ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b x).2.2 * ψ x * (dψ x).2.2) volume)
    (hbot1 : ∀ x₂ x₃ : ℝ, Tendsto (fun u : ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b (u, x₂, x₃)).1 * (ψ (u, x₂, x₃)) ^ 2) atBot (nhds 0))
    (htop1 : ∀ x₂ x₃ : ℝ, Tendsto (fun u : ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b (u, x₂, x₃)).1 * (ψ (u, x₂, x₃)) ^ 2) atTop (nhds 0))
    (hbot2 : ∀ x₁ x₃ : ℝ, Tendsto (fun u : ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b (x₁, u, x₃)).2.1 * (ψ (x₁, u, x₃)) ^ 2) atBot (nhds 0))
    (htop2 : ∀ x₁ x₃ : ℝ, Tendsto (fun u : ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b (x₁, u, x₃)).2.1 * (ψ (x₁, u, x₃)) ^ 2) atTop (nhds 0))
    (hbot3 : ∀ x₁ x₂ : ℝ, Tendsto (fun u : ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b (x₁, x₂, u)).2.2 * (ψ (x₁, x₂, u)) ^ 2) atBot (nhds 0))
    (htop3 : ∀ x₁ x₂ : ℝ, Tendsto (fun u : ℝ ↦
      (bartaSmoothRadialField3D (6 / 5) b (x₁, x₂, u)).2.2 * (ψ (x₁, x₂, u)) ^ 2) atTop (nhds 0)) :
    ((13 / 12 : ℝ) - (1 / Real.sqrt 2 - 9 / 25) * b) * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) ≤
      ∫ x : ℝ × ℝ × ℝ,
        ((1 / 4 : ℝ) * su2Vec3NormSq (dψ x) +
          (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2) ∧
    (b ≤ 1 / 20000 →
      (13 / 12 : ℝ) * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) ≤
        ∫ x : ℝ × ℝ × ℝ,
          ((1 / 4 : ℝ) * su2Vec3NormSq (dψ x) +
            (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2)) := by
  let θ : ℝ := 6 / 5
  let d1 : ℝ × ℝ × ℝ → ℝ := fun x ↦
    θ * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
      x.1 ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5))
  let d2 : ℝ × ℝ × ℝ → ℝ := fun x ↦
    θ * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
      x.2.1 ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5))
  let d3 : ℝ × ℝ × ℝ → ℝ := fun x ↦
    θ * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
      x.2.2 ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5))
  have hax1 : (∫ x : ℝ × ℝ × ℝ, d1 x * (ψ x) ^ 2) ≤
      ∫ x : ℝ × ℝ × ℝ,
        (((dψ x).1) ^ 2 + ((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2) := by
    have hI_rhs : Integrable (fun x : ℝ × ℝ × ℝ ↦
        ((dψ x).1) ^ 2 + ((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2) volume :=
      hkin1.add hv1_sq
    rw [integral_prod_symm_vol_zmsb _ hv1_div, integral_prod_symm_vol_zmsb _ hI_rhs]
    refine integral_mono_ae hv1_div.integral_prod_right hI_rhs.integral_prod_right ?_
    filter_upwards [hkin1.prod_left_ae, hv1_sq.prod_left_ae, hv1_div.prod_left_ae,
      hv1_crs.prod_left_ae] with x23 h1k h1p h1d h1c
    have hC : 0 < x23.1 ^ 2 + x23.2 ^ 2 + b ^ 2 := by positivity
    have hv : ∀ u : ℝ, HasDerivAt
        (fun t : ℝ ↦ (bartaSmoothRadialField3D θ b (t, x23)).1) (d1 (u, x23)) u := fun u ↦ by
      have hN : ∀ t : ℝ, su2Vec3NormSq (t, x23) + b ^ 2 =
          t ^ 2 + (x23.1 ^ 2 + x23.2 ^ 2 + b ^ 2) := fun t ↦ by
        change t ^ 2 + x23.1 ^ 2 + x23.2 ^ 2 + b ^ 2 = t ^ 2 + (x23.1 ^ 2 + x23.2 ^ 2 + b ^ 2)
        ring
      have heq : (fun t : ℝ ↦ (bartaSmoothRadialField3D θ b (t, x23)).1) =
          fun t : ℝ ↦
            θ * t / Real.sqrt (Real.sqrt (t ^ 2 + (x23.1 ^ 2 + x23.2 ^ 2 + b ^ 2))) := by
        funext t
        change θ * t / Real.sqrt (Real.sqrt (su2Vec3NormSq (t, x23) + b ^ 2)) = _
        rw [hN t]
      have hval : d1 (u, x23) =
          θ * (1 / Real.sqrt (Real.sqrt (u ^ 2 + (x23.1 ^ 2 + x23.2 ^ 2 + b ^ 2))) -
            u ^ 2 /
              (2 * (Real.sqrt (Real.sqrt (u ^ 2 + (x23.1 ^ 2 + x23.2 ^ 2 + b ^ 2)))) ^ 5)) := by
        change θ * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq (u, x23) + b ^ 2)) -
          u ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq (u, x23) + b ^ 2))) ^ 5)) = _
        rw [hN u]
      rw [heq, hval]
      exact barta_1d_deriv_zmsb hC u
    exact annihilation_ibp_1d_zmsb (hd1 x23.1 x23.2) hv h1k h1p h1d h1c
      (hbot1 x23.1 x23.2) (htop1 x23.1 x23.2)
  have hax2 : (∫ x : ℝ × ℝ × ℝ, d2 x * (ψ x) ^ 2) ≤
      ∫ x : ℝ × ℝ × ℝ,
        (((dψ x).2.1) ^ 2 + ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2) := by
    have hI_rhs : Integrable (fun x : ℝ × ℝ × ℝ ↦
        ((dψ x).2.1) ^ 2 + ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2) volume :=
      hkin2.add hv2_sq
    rw [integral_prod_vol_zmsb _ hv2_div, integral_prod_vol_zmsb _ hI_rhs]
    refine integral_mono_ae hv2_div.integral_prod_left hI_rhs.integral_prod_left ?_
    filter_upwards [hkin2.prod_right_ae, hv2_sq.prod_right_ae, hv2_div.prod_right_ae,
      hv2_crs.prod_right_ae, hI_rhs.prod_right_ae] with x1 h2k h2p h2d h2c h2r
    rw [integral_prod_symm_vol_zmsb _ h2d, integral_prod_symm_vol_zmsb _ h2r]
    refine integral_mono_ae h2d.integral_prod_right h2r.integral_prod_right ?_
    filter_upwards [h2k.prod_left_ae, h2p.prod_left_ae, h2d.prod_left_ae, h2c.prod_left_ae] with
      x3 h3k h3p h3d h3c
    have hC : 0 < x1 ^ 2 + x3 ^ 2 + b ^ 2 := by positivity
    have hv : ∀ u : ℝ, HasDerivAt
        (fun t : ℝ ↦ (bartaSmoothRadialField3D θ b (x1, t, x3)).2.1) (d2 (x1, u, x3)) u :=
      fun u ↦ by
        have hN : ∀ t : ℝ, su2Vec3NormSq (x1, t, x3) + b ^ 2 =
            t ^ 2 + (x1 ^ 2 + x3 ^ 2 + b ^ 2) := fun t ↦ by
          change x1 ^ 2 + t ^ 2 + x3 ^ 2 + b ^ 2 = t ^ 2 + (x1 ^ 2 + x3 ^ 2 + b ^ 2)
          ring
        have heq : (fun t : ℝ ↦ (bartaSmoothRadialField3D θ b (x1, t, x3)).2.1) =
            fun t : ℝ ↦ θ * t / Real.sqrt (Real.sqrt (t ^ 2 + (x1 ^ 2 + x3 ^ 2 + b ^ 2))) := by
          funext t
          change θ * t / Real.sqrt (Real.sqrt (su2Vec3NormSq (x1, t, x3) + b ^ 2)) = _
          rw [hN t]
        have hval : d2 (x1, u, x3) =
            θ * (1 / Real.sqrt (Real.sqrt (u ^ 2 + (x1 ^ 2 + x3 ^ 2 + b ^ 2))) -
              u ^ 2 / (2 * (Real.sqrt (Real.sqrt (u ^ 2 + (x1 ^ 2 + x3 ^ 2 + b ^ 2)))) ^ 5)) := by
          change θ * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq (x1, u, x3) + b ^ 2)) -
            u ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq (x1, u, x3) + b ^ 2))) ^ 5)) = _
          rw [hN u]
        rw [heq, hval]
        exact barta_1d_deriv_zmsb hC u
    exact annihilation_ibp_1d_zmsb (hd2 x1 x3) hv h3k h3p h3d h3c (hbot2 x1 x3) (htop2 x1 x3)
  have hax3 : (∫ x : ℝ × ℝ × ℝ, d3 x * (ψ x) ^ 2) ≤
      ∫ x : ℝ × ℝ × ℝ,
        (((dψ x).2.2) ^ 2 + ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 * (ψ x) ^ 2) := by
    have hI_rhs : Integrable (fun x : ℝ × ℝ × ℝ ↦
        ((dψ x).2.2) ^ 2 + ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 * (ψ x) ^ 2) volume :=
      hkin3.add hv3_sq
    rw [integral_prod_vol_zmsb _ hv3_div, integral_prod_vol_zmsb _ hI_rhs]
    refine integral_mono_ae hv3_div.integral_prod_left hI_rhs.integral_prod_left ?_
    filter_upwards [hkin3.prod_right_ae, hv3_sq.prod_right_ae, hv3_div.prod_right_ae,
      hv3_crs.prod_right_ae, hI_rhs.prod_right_ae] with x1 h2k h2p h2d h2c h2r
    rw [integral_prod_vol_zmsb _ h2d, integral_prod_vol_zmsb _ h2r]
    refine integral_mono_ae h2d.integral_prod_left h2r.integral_prod_left ?_
    filter_upwards [h2k.prod_right_ae, h2p.prod_right_ae, h2d.prod_right_ae, h2c.prod_right_ae] with
      x2 h3k h3p h3d h3c
    have hC : 0 < x1 ^ 2 + x2 ^ 2 + b ^ 2 := by positivity
    have hv : ∀ u : ℝ, HasDerivAt
        (fun t : ℝ ↦ (bartaSmoothRadialField3D θ b (x1, x2, t)).2.2) (d3 (x1, x2, u)) u :=
      fun u ↦ by
        have hN : ∀ t : ℝ, su2Vec3NormSq (x1, x2, t) + b ^ 2 =
            t ^ 2 + (x1 ^ 2 + x2 ^ 2 + b ^ 2) := fun t ↦ by
          change x1 ^ 2 + x2 ^ 2 + t ^ 2 + b ^ 2 = t ^ 2 + (x1 ^ 2 + x2 ^ 2 + b ^ 2)
          ring
        have heq : (fun t : ℝ ↦ (bartaSmoothRadialField3D θ b (x1, x2, t)).2.2) =
            fun t : ℝ ↦ θ * t / Real.sqrt (Real.sqrt (t ^ 2 + (x1 ^ 2 + x2 ^ 2 + b ^ 2))) := by
          funext t
          change θ * t / Real.sqrt (Real.sqrt (su2Vec3NormSq (x1, x2, t) + b ^ 2)) = _
          rw [hN t]
        have hval : d3 (x1, x2, u) =
            θ * (1 / Real.sqrt (Real.sqrt (u ^ 2 + (x1 ^ 2 + x2 ^ 2 + b ^ 2))) -
              u ^ 2 / (2 * (Real.sqrt (Real.sqrt (u ^ 2 + (x1 ^ 2 + x2 ^ 2 + b ^ 2)))) ^ 5)) := by
          change θ * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq (x1, x2, u) + b ^ 2)) -
            u ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq (x1, x2, u) + b ^ 2))) ^ 5)) = _
          rw [hN u]
        rw [heq, hval]
        exact barta_1d_deriv_zmsb hC u
    exact annihilation_ibp_1d_zmsb (hd3 x1 x2) hv h3k h3p h3d h3c (hbot3 x1 x2) (htop3 x1 x2)
  have hD1 : Integrable (fun x : ℝ × ℝ × ℝ ↦ d1 x * (ψ x) ^ 2) volume := hv1_div
  have hD2 : Integrable (fun x : ℝ × ℝ × ℝ ↦ d2 x * (ψ x) ^ 2) volume := hv2_div
  have hD3 : Integrable (fun x : ℝ × ℝ × ℝ ↦ d3 x * (ψ x) ^ 2) volume := hv3_div
  have hV1 : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2) volume := hv1_sq
  have hV2 : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2) volume := hv2_sq
  have hV3 : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 * (ψ x) ^ 2) volume := hv3_sq
  have hD12 : Integrable (fun x : ℝ × ℝ × ℝ ↦ d1 x * (ψ x) ^ 2 + d2 x * (ψ x) ^ 2) volume :=
    hD1.add hD2
  have hD123 : Integrable (fun x : ℝ × ℝ × ℝ ↦
      d1 x * (ψ x) ^ 2 + d2 x * (ψ x) ^ 2 + d3 x * (ψ x) ^ 2) volume := hD12.add hD3
  have hV12 : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2 +
        ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2) volume := hV1.add hV2
  have hV123 : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2 +
        ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2 +
        ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 * (ψ x) ^ 2) volume := hV12.add hV3
  have hK12 : Integrable (fun x : ℝ × ℝ × ℝ ↦ ((dψ x).1) ^ 2 + ((dψ x).2.1) ^ 2) volume :=
    hkin1.add hkin2
  have hK123 : Integrable (fun x : ℝ × ℝ × ℝ ↦
      ((dψ x).1) ^ 2 + ((dψ x).2.1) ^ 2 + ((dψ x).2.2) ^ 2) volume := hK12.add hkin3
  have hpt_dv : ∀ x : ℝ × ℝ × ℝ,
      (d1 x + d2 x + d3 x - su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) * (ψ x) ^ 2 =
        d1 x * (ψ x) ^ 2 + d2 x * (ψ x) ^ 2 + d3 x * (ψ x) ^ 2 -
          (((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2 +
            ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2 +
            ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 * (ψ x) ^ 2) := fun x ↦ by
    have hN : su2Vec3NormSq (bartaSmoothRadialField3D θ b x) =
        ((bartaSmoothRadialField3D θ b x).1) ^ 2 + ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 +
          ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 := rfl
    rw [hN]; ring
  have hI_diff : Integrable (fun x : ℝ × ℝ × ℝ ↦
      d1 x * (ψ x) ^ 2 + d2 x * (ψ x) ^ 2 + d3 x * (ψ x) ^ 2 -
        (((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2 +
          ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2 +
          ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 * (ψ x) ^ 2)) volume := hD123.sub hV123
  have hI_dv : Integrable (fun x : ℝ × ℝ × ℝ ↦
      (d1 x + d2 x + d3 x - su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) * (ψ x) ^ 2)
      volume :=
    hI_diff.congr (Filter.Eventually.of_forall fun x ↦ (hpt_dv x).symm)
  have hsum_kin :
      (∫ x : ℝ × ℝ × ℝ, (d1 x + d2 x + d3 x -
          su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) * (ψ x) ^ 2) ≤
      ∫ x : ℝ × ℝ × ℝ, su2Vec3NormSq (dψ x) := by
    have hlhs :
        (∫ x : ℝ × ℝ × ℝ, (d1 x + d2 x + d3 x -
          su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) * (ψ x) ^ 2) =
        ((∫ x : ℝ × ℝ × ℝ, d1 x * (ψ x) ^ 2) + (∫ x : ℝ × ℝ × ℝ, d2 x * (ψ x) ^ 2) +
          (∫ x : ℝ × ℝ × ℝ, d3 x * (ψ x) ^ 2)) -
        ((∫ x : ℝ × ℝ × ℝ, ((bartaSmoothRadialField3D θ b x).1) ^ 2 * (ψ x) ^ 2) +
         (∫ x : ℝ × ℝ × ℝ, ((bartaSmoothRadialField3D θ b x).2.1) ^ 2 * (ψ x) ^ 2) +
         (∫ x : ℝ × ℝ × ℝ, ((bartaSmoothRadialField3D θ b x).2.2) ^ 2 * (ψ x) ^ 2)) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt_dv), integral_sub hD123 hV123,
        integral_add hD12 hD3, integral_add hD1 hD2, integral_add hV12 hV3, integral_add hV1 hV2]
    have hrhs :
        (∫ x : ℝ × ℝ × ℝ, su2Vec3NormSq (dψ x)) =
        (∫ x : ℝ × ℝ × ℝ, ((dψ x).1) ^ 2) + (∫ x : ℝ × ℝ × ℝ, ((dψ x).2.1) ^ 2) +
          (∫ x : ℝ × ℝ × ℝ, ((dψ x).2.2) ^ 2) := by
      have hunf : (∫ x : ℝ × ℝ × ℝ, su2Vec3NormSq (dψ x)) =
          ∫ x : ℝ × ℝ × ℝ, (((dψ x).1) ^ 2 + ((dψ x).2.1) ^ 2 + ((dψ x).2.2) ^ 2) := rfl
      rw [hunf, integral_add hK12 hkin3, integral_add hkin1 hkin2]
    have h1 := hax1
    have h2 := hax2
    have h3 := hax3
    rw [integral_add hkin1 hV1] at h1
    rw [integral_add hkin2 hV2] at h2
    rw [integral_add hkin3 hV3] at h3
    rw [hlhs, hrhs]
    linarith
  have hIlin' : Integrable (fun x : ℝ × ℝ × ℝ ↦
      (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2) volume :=
    (hlin.const_mul (1 / Real.sqrt 2)).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hI_eff : Integrable (fun x : ℝ × ℝ × ℝ ↦
      (1 / 4 : ℝ) * ((d1 x + d2 x + d3 x -
        su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) * (ψ x) ^ 2) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2) volume :=
    (hI_dv.const_mul (1 / 4)).add hIlin'
  have hIk : Integrable (fun x : ℝ × ℝ × ℝ ↦ su2Vec3NormSq (dψ x)) volume := hK123
  have hpt_all : ∀ x : ℝ × ℝ × ℝ,
      ((13 / 12 : ℝ) - (1 / Real.sqrt 2 - 9 / 25) * b) * (ψ x) ^ 2 ≤
      (1 / 4 : ℝ) * ((d1 x + d2 x + d3 x -
        su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) * (ψ x) ^ 2) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2 := fun x ↦ by
    have hpt := barta_pointwise_potential_lower_zmsb hb x
    have ⟨hs2_lo, _⟩ := inv_sqrt2_bounds_zmsb
    have h13_le : (13 / 12 : ℝ) ≤ 3 * (1 / Real.sqrt 2 - 9 / 25) * (102 / 100 : ℝ) ^ 2 := by
      nlinarith
    have hsum_d : d1 x + d2 x + d3 x =
        θ * (3 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
          su2Vec3NormSq x / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5)) := by
      dsimp only [d1, d2, d3]
      unfold su2Vec3NormSq
      ring
    have hm := mul_le_mul_of_nonneg_right (by linarith :
      (13 / 12 : ℝ) - (1 / Real.sqrt 2 - 9 / 25) * b ≤
        (1 / 4 : ℝ) * (θ * (3 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
          su2Vec3NormSq x / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5)) -
          su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) +
          (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x)) (sq_nonneg (ψ x))
    rw [← hsum_d] at hm
    linarith
  have hmain_b :
      ((13 / 12 : ℝ) - (1 / Real.sqrt 2 - 9 / 25) * b) * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) ≤
      ∫ x : ℝ × ℝ × ℝ, ((1 / 4 : ℝ) * su2Vec3NormSq (dψ x) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2) := by
    have h1 := integral_mono (hsq.const_mul _) hI_eff hpt_all
    rw [integral_const_mul, integral_add (hI_dv.const_mul (1 / 4)) hIlin',
      integral_const_mul] at h1
    rw [integral_add (hIk.const_mul (1 / 4)) hIlin', integral_const_mul]
    linarith
  refine ⟨hmain_b, fun hb_le ↦ ?_⟩
  have hpt_sharp : ∀ x : ℝ × ℝ × ℝ,
      (13 / 12 : ℝ) * (ψ x) ^ 2 ≤
      (1 / 4 : ℝ) * ((d1 x + d2 x + d3 x -
        su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) * (ψ x) ^ 2) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (ψ x) ^ 2 := fun x ↦ by
    have hpt := barta_pointwise_potential_lower_zmsb hb x
    have ⟨hs2_lo, hs2_hi⟩ := inv_sqrt2_bounds_zmsb
    have hmargin : (13 / 12 : ℝ) ≤
        3 * (1 / Real.sqrt 2 - 9 / 25) * (102 / 100 : ℝ) ^ 2 -
          (1 / Real.sqrt 2 - 9 / 25) * b := by nlinarith
    have hsum_d : d1 x + d2 x + d3 x =
        θ * (3 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
          su2Vec3NormSq x / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5)) := by
      dsimp only [d1, d2, d3]; unfold su2Vec3NormSq; ring
    have hm := mul_le_mul_of_nonneg_right (by linarith :
      (13 / 12 : ℝ) ≤
        (1 / 4 : ℝ) * (θ * (3 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
          su2Vec3NormSq x / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5)) -
          su2Vec3NormSq (bartaSmoothRadialField3D θ b x)) +
          (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x)) (sq_nonneg (ψ x))
    rw [← hsum_d] at hm
    linarith
  have h1 := integral_mono (hsq.const_mul (13 / 12)) hI_eff hpt_sharp
  rw [integral_const_mul, integral_add (hI_dv.const_mul (1 / 4)) hIlin',
    integral_const_mul] at h1
  rw [integral_add (hIk.const_mul (1 / 4)) hIlin', integral_const_mul]
  linarith

/-! ## Section 3 (`ZMSB3`): `9D SU(2)` Lüscher Zero-Mode Hamiltonian Split & `≥ 13 / 4` Floor -/

/-- `9D` `SU(2)` Lüscher zero-mode Dirichlet + commutator energy functional on `(ℝ³)³`:
    `E_L(ψ) = ∫ ((1 / 2) ∑_{i=1}^3 ‖∇_{X_i} ψ‖² + (1 / 2) ∑_{i<j} ‖X_i × X_j‖² ψ²) dX`. -/
def su2ZeroModeEnergy9D
    (ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (g1 g2 g3 : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) : ℝ :=
  ∫ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
    ((1 / 2 : ℝ) * (su2Vec3NormSq (g1 X) + su2Vec3NormSq (g2 X) + su2Vec3NormSq (g3 X)) +
      (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) +
        su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) +
        su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2)) * (ψ X) ^ 2)

private lemma continuous_su2Vec3NormSq_zmsb : Continuous su2Vec3NormSq := by
  unfold su2Vec3NormSq
  exact ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
    ((continuous_snd.comp continuous_snd).pow 2)

private lemma continuous_su2Vec3Cross_zmsb :
    Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ su2Vec3Cross p.1 p.2) := by
  unfold su2Vec3Cross
  have hx1 : Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hx2 : Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hx3 : Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hy1 : Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hy2 : Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hy3 : Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact ((hx2.mul hy3).sub (hx3.mul hy2)).prodMk
    (((hx3.mul hy1).sub (hx1.mul hy3)).prodMk ((hx1.mul hy2).sub (hx2.mul hy1)))

private lemma integrable_of_vanish_box3_zmsb {R : ℝ} (_hR : 0 ≤ R)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F)
    (hvan : ∀ x : ℝ × ℝ × ℝ, (R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2|) → F x = 0) :
    Integrable F volume := by
  refine hF.integrable_of_hasCompactSupport ?_
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
  by_contra hnot
  apply hx
  apply hvan x
  simp only [K, Set.mem_prod, Set.mem_Icc] at hnot
  by_contra hle
  push Not at hle
  rcases hle with ⟨h1, h2, h3⟩
  exact hnot ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩

private lemma integrable_of_vanish_box9_zmsb {R : ℝ} (_hR : 0 ≤ R)
    {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ} (hF : Continuous F)
    (hvan : ∀ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      (R < |X.1.1| ∨ R < |X.1.2.1| ∨ R < |X.1.2.2| ∨
       R < |X.2.1.1| ∨ R < |X.2.1.2.1| ∨ R < |X.2.1.2.2| ∨
       R < |X.2.2.1| ∨ R < |X.2.2.2.1| ∨ R < |X.2.2.2.2|) → F X = 0) :
    Integrable F volume := by
  refine hF.integrable_of_hasCompactSupport ?_
  let B3 : Set (ℝ × ℝ × ℝ) := Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  have hB3 : IsCompact B3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact (B3 ×ˢ (B3 ×ˢ B3)) := hB3.prod (hB3.prod hB3)
  refine HasCompactSupport.of_support_subset_isCompact hK fun X hX ↦ ?_
  by_contra hnot
  apply hX
  apply hvan X
  simp only [B3, Set.mem_prod, Set.mem_Icc] at hnot
  by_contra hle
  push Not at hle
  rcases hle with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact hnot ⟨⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩,
    ⟨abs_le.mp h4, abs_le.mp h5, abs_le.mp h6⟩,
    ⟨abs_le.mp h7, abs_le.mp h8, abs_le.mp h9⟩⟩

private lemma tendsto_zero_of_vanish_1d_zmsb {R : ℝ} {F : ℝ → ℝ}
    (hvan : ∀ u : ℝ, R < |u| → F u = 0) :
    Tendsto F atBot (nhds 0) ∧ Tendsto F atTop (nhds 0) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-max R 0)] with u hu
    symm
    apply hvan u
    have h1 : R ≤ max R 0 := le_max_left R 0
    have h2 : 0 ≤ max R 0 := le_max_right R 0
    rw [abs_of_neg (by linarith)]
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with u hu
    symm
    apply hvan u
    have h1 : R ≤ max R 0 := le_max_left R 0
    have h2 : 0 ≤ max R 0 := le_max_right R 0
    rw [abs_of_pos (by linarith)]
    linarith

private lemma crossProduct3D_compact_slice_zmsb {R : ℝ} (hR : 0 ≤ R)
    (X : ℝ × ℝ × ℝ)
    (f : ℝ × ℝ × ℝ → ℝ) (df : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hf_cont : Continuous f) (hdf_cont : Continuous df)
    (hvan : ∀ Y : ℝ × ℝ × ℝ, (R < |Y.1| ∨ R < |Y.2.1| ∨ R < |Y.2.2|) →
      f Y = 0 ∧ df Y = (0, 0, 0))
    (hd1 : ∀ y₂ y₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (u, y₂, y₃)) (df (t, y₂, y₃)).1 t)
    (hd2 : ∀ y₁ y₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (y₁, u, y₃)) (df (y₁, t, y₃)).2.1 t)
    (hd3 : ∀ y₁ y₂ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (y₁, y₂, u)) (df (y₁, y₂, t)).2.2 t) :
    (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X) *
        (∫ Y : ℝ × ℝ × ℝ, (f Y) ^ 2) ≤
      ∫ Y : ℝ × ℝ × ℝ,
        ((1 / 8 : ℝ) * su2Vec3NormSq (df Y) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X Y) * (f Y) ^ 2) := by
  have hy1 : Continuous (fun Y : ℝ × ℝ × ℝ ↦ Y.1) := continuous_fst
  have hy2 : Continuous (fun Y : ℝ × ℝ × ℝ ↦ Y.2.1) := continuous_fst.comp continuous_snd
  have hy3 : Continuous (fun Y : ℝ × ℝ × ℝ ↦ Y.2.2) := continuous_snd.comp continuous_snd
  have hdot : Continuous (fun Y : ℝ × ℝ × ℝ ↦ X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) :=
    ((continuous_const.mul hy1).add (continuous_const.mul hy2)).add (continuous_const.mul hy3)
  have hw1 : Continuous (fun Y : ℝ × ℝ × ℝ ↦
      Y.1 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.1) :=
    (hy1.mul continuous_const).sub (hdot.mul continuous_const)
  have hw2 : Continuous (fun Y : ℝ × ℝ × ℝ ↦
      Y.2.1 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.1) :=
    (hy2.mul continuous_const).sub (hdot.mul continuous_const)
  have hw3 : Continuous (fun Y : ℝ × ℝ × ℝ ↦
      Y.2.2 * su2Vec3NormSq X - (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2) * X.2.2) :=
    (hy3.mul continuous_const).sub (hdot.mul continuous_const)
  have hvan_f : ∀ Y, (R < |Y.1| ∨ R < |Y.2.1| ∨ R < |Y.2.2|) → f Y = 0 :=
    fun Y h ↦ (hvan Y h).1
  have hvan_df : ∀ Y, (R < |Y.1| ∨ R < |Y.2.1| ∨ R < |Y.2.2|) → df Y = (0, 0, 0) :=
    fun Y h ↦ (hvan Y h).2
  refine crossProduct3D_transverse_lower_bound X f df hd1 hd2 hd3
    (integrable_of_vanish_box3_zmsb hR (hf_cont.pow 2) fun Y h ↦ by simp [hvan_f Y h])
    (integrable_of_vanish_box3_zmsb hR ((continuous_fst.comp hdf_cont).pow 2)
      fun Y h ↦ by simp [hvan_df Y h])
    (integrable_of_vanish_box3_zmsb hR
      ((continuous_fst.comp (continuous_snd.comp hdf_cont)).pow 2)
      fun Y h ↦ by simp [hvan_df Y h])
    (integrable_of_vanish_box3_zmsb hR
      ((continuous_snd.comp (continuous_snd.comp hdf_cont)).pow 2)
      fun Y h ↦ by simp [hvan_df Y h])
    (integrable_of_vanish_box3_zmsb hR ((hw1.mul hf_cont).mul (continuous_fst.comp hdf_cont))
      fun Y h ↦ by simp [hvan_f Y h])
    (integrable_of_vanish_box3_zmsb hR
      ((hw2.mul hf_cont).mul (continuous_fst.comp (continuous_snd.comp hdf_cont)))
      fun Y h ↦ by simp [hvan_f Y h])
    (integrable_of_vanish_box3_zmsb hR
      ((hw3.mul hf_cont).mul (continuous_snd.comp (continuous_snd.comp hdf_cont)))
      fun Y h ↦ by simp [hvan_f Y h])
    (integrable_of_vanish_box3_zmsb hR ((hw1.pow 2).mul (hf_cont.pow 2))
      fun Y h ↦ by simp [hvan_f Y h])
    (integrable_of_vanish_box3_zmsb hR ((hw2.pow 2).mul (hf_cont.pow 2))
      fun Y h ↦ by simp [hvan_f Y h])
    (integrable_of_vanish_box3_zmsb hR ((hw3.pow 2).mul (hf_cont.pow 2))
      fun Y h ↦ by simp [hvan_f Y h])
    (fun y2 y3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (u, y2, y3) (Or.inl hu)]).1)
    (fun y2 y3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (u, y2, y3) (Or.inl hu)]).2)
    (fun y1 y3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (y1, u, y3) (Or.inr (Or.inl hu))]).1)
    (fun y1 y3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (y1, u, y3) (Or.inr (Or.inl hu))]).2)
    (fun y1 y2 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (y1, y2, u) (Or.inr (Or.inr hu))]).1)
    (fun y1 y2 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (y1, y2, u) (Or.inr (Or.inr hu))]).2)

private lemma barta3D_compact_slice_zmsb {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ × ℝ × ℝ → ℝ) (df : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hf_cont : Continuous f) (hdf_cont : Continuous df)
    (hvan : ∀ x : ℝ × ℝ × ℝ, (R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2|) →
      f x = 0 ∧ df x = (0, 0, 0))
    (hd1 : ∀ x₂ x₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (u, x₂, x₃)) (df (t, x₂, x₃)).1 t)
    (hd2 : ∀ x₁ x₃ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (x₁, u, x₃)) (df (x₁, t, x₃)).2.1 t)
    (hd3 : ∀ x₁ x₂ t : ℝ, HasDerivAt (fun u : ℝ ↦ f (x₁, x₂, u)) (df (x₁, x₂, t)).2.2 t) :
    (13 / 12 : ℝ) * (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2) ≤
      ∫ x : ℝ × ℝ × ℝ,
        ((1 / 4 : ℝ) * su2Vec3NormSq (df x) +
          (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq x) * (f x) ^ 2) := by
  let b : ℝ := 1 / 20000
  have hb_pos : 0 < b := by dsimp only [b]; norm_num
  have hb_le : b ≤ 1 / 20000 := le_rfl
  have hq_cont : Continuous (fun x : ℝ × ℝ × ℝ ↦
      Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) :=
    Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
      (continuous_su2Vec3NormSq_zmsb.add continuous_const))
  have hq_ne : ∀ x : ℝ × ℝ × ℝ, Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) ≠ 0 := fun x ↦ by
    have h1 := su2Vec3NormSq_nonneg_zmsb x
    exact (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have hv1_cont : Continuous (fun x : ℝ × ℝ × ℝ ↦ (bartaSmoothRadialField3D (6 / 5) b x).1) :=
    (continuous_const.mul continuous_fst).div hq_cont hq_ne
  have hv2_cont : Continuous (fun x : ℝ × ℝ × ℝ ↦ (bartaSmoothRadialField3D (6 / 5) b x).2.1) :=
    (continuous_const.mul (continuous_fst.comp continuous_snd)).div hq_cont hq_ne
  have hv3_cont : Continuous (fun x : ℝ × ℝ × ℝ ↦ (bartaSmoothRadialField3D (6 / 5) b x).2.2) :=
    (continuous_const.mul (continuous_snd.comp continuous_snd)).div hq_cont hq_ne
  have hd_cont : ∀ (c : ℝ × ℝ × ℝ → ℝ), Continuous c →
      Continuous (fun x : ℝ × ℝ × ℝ ↦
        (6 / 5 : ℝ) * (1 / Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2)) -
          (c x) ^ 2 / (2 * (Real.sqrt (Real.sqrt (su2Vec3NormSq x + b ^ 2))) ^ 5))) :=
    fun c hc ↦ continuous_const.mul
      ((continuous_const.div hq_cont hq_ne).sub
        ((hc.pow 2).div (continuous_const.mul (hq_cont.pow 5))
          fun x ↦ mul_ne_zero two_ne_zero (pow_ne_zero 5 (hq_ne x))))
  have hvan_f : ∀ x, (R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2|) → f x = 0 :=
    fun x h ↦ (hvan x h).1
  have hvan_df : ∀ x, (R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2|) → df x = (0, 0, 0) :=
    fun x h ↦ (hvan x h).2
  exact (barta_radial_linear_3D_lower_bound hb_pos f df hd1 hd2 hd3
    (integrable_of_vanish_box3_zmsb hR (hf_cont.pow 2) fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR ((continuous_fst.comp hdf_cont).pow 2)
      fun x h ↦ by simp [hvan_df x h])
    (integrable_of_vanish_box3_zmsb hR
      ((continuous_fst.comp (continuous_snd.comp hdf_cont)).pow 2)
      fun x h ↦ by simp [hvan_df x h])
    (integrable_of_vanish_box3_zmsb hR
      ((continuous_snd.comp (continuous_snd.comp hdf_cont)).pow 2)
      fun x h ↦ by simp [hvan_df x h])
    (integrable_of_vanish_box3_zmsb hR
      ((Real.continuous_sqrt.comp continuous_su2Vec3NormSq_zmsb).mul (hf_cont.pow 2))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR ((hv1_cont.pow 2).mul (hf_cont.pow 2))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR ((hv2_cont.pow 2).mul (hf_cont.pow 2))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR ((hv3_cont.pow 2).mul (hf_cont.pow 2))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR ((hd_cont _ continuous_fst).mul (hf_cont.pow 2))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR
      ((hd_cont _ (continuous_fst.comp continuous_snd)).mul (hf_cont.pow 2))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR
      ((hd_cont _ (continuous_snd.comp continuous_snd)).mul (hf_cont.pow 2))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR
      ((hv1_cont.mul hf_cont).mul (continuous_fst.comp hdf_cont))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR
      ((hv2_cont.mul hf_cont).mul (continuous_fst.comp (continuous_snd.comp hdf_cont)))
      fun x h ↦ by simp [hvan_f x h])
    (integrable_of_vanish_box3_zmsb hR
      ((hv3_cont.mul hf_cont).mul (continuous_snd.comp (continuous_snd.comp hdf_cont)))
      fun x h ↦ by simp [hvan_f x h])
    (fun x2 x3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (u, x2, x3) (Or.inl hu)]).1)
    (fun x2 x3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (u, x2, x3) (Or.inl hu)]).2)
    (fun x1 x3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (x1, u, x3) (Or.inr (Or.inl hu))]).1)
    (fun x1 x3 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (x1, u, x3) (Or.inr (Or.inl hu))]).2)
    (fun x1 x2 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (x1, x2, u) (Or.inr (Or.inr hu))]).1)
    (fun x1 x2 ↦ (tendsto_zero_of_vanish_1d_zmsb (R := R) fun u hu ↦ by
      simp [hvan_f (x1, x2, u) (Or.inr (Or.inr hu))]).2)).2 hb_le

/-- **`ZMSB3` (`su2ZeroMode_simon_split_and_ground_bound_4D`):**
    The `9D` `SU(2)` zero-mode Hamiltonian
    `H_L = -(1 / 2) Δ_9 + (1 / 2) ∑_{i<j} ‖X_i × X_j‖²` on compactly supported `C¹` wavefunctions
    `ψ : (ℝ³)³ → ℝ` with vector gradients `(g1, g2, g3)`:
    1. Exact Simon 3-vector operator split:
       `∑_{i=1}^3 ∫ ((1 / 4) ‖∇_{X_i} ψ‖² + (1 / √2) ‖X_i‖ ψ²) ≤ su2ZeroModeEnergy9D ψ g1 g2 g3`;
    2. Unconditional ground-state energy lower bound:
       `(13 / 4 : ℝ) * ∫ ψ² ≤ su2ZeroModeEnergy9D ψ g1 g2 g3`
       (`3.25 = 92.7%` of Simon–Airy `3|a₁|/2 = 3.507`, `78.9%` of Lüscher–Münster `4.117`). -/
theorem su2ZeroMode_simon_split_and_ground_bound_4D
    {R : ℝ} (hR : 0 ≤ R)
    (ψ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (g1 g2 g3 : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    (hψ_cont : Continuous ψ)
    (hg1_cont : Continuous g1) (hg2_cont : Continuous g2) (hg3_cont : Continuous g3)
    (hvan : ∀ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      (R < |X.1.1| ∨ R < |X.1.2.1| ∨ R < |X.1.2.2| ∨
       R < |X.2.1.1| ∨ R < |X.2.1.2.1| ∨ R < |X.2.1.2.2| ∨
       R < |X.2.2.1| ∨ R < |X.2.2.2.1| ∨ R < |X.2.2.2.2|) →
      ψ X = 0 ∧ g1 X = (0, 0, 0) ∧ g2 X = (0, 0, 0) ∧ g3 X = (0, 0, 0))
    (hd11 : ∀ x2 x3 X2 X3 t, HasDerivAt (fun u ↦ ψ ((u, x2, x3), X2, X3))
      (g1 ((t, x2, x3), X2, X3)).1 t)
    (hd12 : ∀ x1 x3 X2 X3 t, HasDerivAt (fun u ↦ ψ ((x1, u, x3), X2, X3))
      (g1 ((x1, t, x3), X2, X3)).2.1 t)
    (hd13 : ∀ x1 x2 X2 X3 t, HasDerivAt (fun u ↦ ψ ((x1, x2, u), X2, X3))
      (g1 ((x1, x2, t), X2, X3)).2.2 t)
    (hd21 : ∀ X1 y2 y3 X3 t, HasDerivAt (fun u ↦ ψ (X1, (u, y2, y3), X3))
      (g2 (X1, (t, y2, y3), X3)).1 t)
    (hd22 : ∀ X1 y1 y3 X3 t, HasDerivAt (fun u ↦ ψ (X1, (y1, u, y3), X3))
      (g2 (X1, (y1, t, y3), X3)).2.1 t)
    (hd23 : ∀ X1 y1 y2 X3 t, HasDerivAt (fun u ↦ ψ (X1, (y1, y2, u), X3))
      (g2 (X1, (y1, y2, t), X3)).2.2 t)
    (hd31 : ∀ X1 X2 z2 z3 t, HasDerivAt (fun u ↦ ψ (X1, X2, (u, z2, z3)))
      (g3 (X1, X2, (t, z2, z3))).1 t)
    (hd32 : ∀ X1 X2 z1 z3 t, HasDerivAt (fun u ↦ ψ (X1, X2, (z1, u, z3)))
      (g3 (X1, X2, (z1, t, z3))).2.1 t)
    (hd33 : ∀ X1 X2 z1 z2 t, HasDerivAt (fun u ↦ ψ (X1, X2, (z1, z2, u)))
      (g3 (X1, X2, (z1, z2, t))).2.2 t) :
    ((∫ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        ((1 / 4 : ℝ) * su2Vec3NormSq (g1 X) +
          (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2)) +
      (∫ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        ((1 / 4 : ℝ) * su2Vec3NormSq (g2 X) +
          (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2)) +
      (∫ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        ((1 / 4 : ℝ) * su2Vec3NormSq (g3 X) +
          (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2)) ≤
        su2ZeroModeEnergy9D ψ g1 g2 g3) ∧
    (13 / 4 : ℝ) * (∫ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (ψ X) ^ 2) ≤
      su2ZeroModeEnergy9D ψ g1 g2 g3 := by
  have hX1_cont : Continuous (fun X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ X.1) :=
    continuous_fst
  have hX2_cont : Continuous (fun X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ X.2.1) :=
    continuous_fst.comp continuous_snd
  have hX3_cont : Continuous (fun X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ X.2.2) :=
    continuous_snd.comp continuous_snd
  have hI_sq : Integrable (fun X ↦ (ψ X) ^ 2) volume :=
    integrable_of_vanish_box9_zmsb hR (hψ_cont.pow 2) fun X h ↦ by simp [(hvan X h).1]
  have hI_k1 : Integrable (fun X ↦ su2Vec3NormSq (g1 X)) volume :=
    integrable_of_vanish_box9_zmsb hR (continuous_su2Vec3NormSq_zmsb.comp hg1_cont) fun X h ↦ by
      simp [su2Vec3NormSq, (hvan X h).2.1]
  have hI_k2 : Integrable (fun X ↦ su2Vec3NormSq (g2 X)) volume :=
    integrable_of_vanish_box9_zmsb hR (continuous_su2Vec3NormSq_zmsb.comp hg2_cont) fun X h ↦ by
      simp [su2Vec3NormSq, (hvan X h).2.2.1]
  have hI_k3 : Integrable (fun X ↦ su2Vec3NormSq (g3 X)) volume :=
    integrable_of_vanish_box9_zmsb hR (continuous_su2Vec3NormSq_zmsb.comp hg3_cont) fun X h ↦ by
      simp [su2Vec3NormSq, (hvan X h).2.2.2]
  have hI_r1 : Integrable (fun X ↦ (1 / (2 * Real.sqrt 2)) *
      Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) volume :=
    integrable_of_vanish_box9_zmsb hR
      ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_su2Vec3NormSq_zmsb.comp
        hX1_cont))).mul (hψ_cont.pow 2)) fun X h ↦ by simp [(hvan X h).1]
  have hI_r2 : Integrable (fun X ↦ (1 / (2 * Real.sqrt 2)) *
      Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) volume :=
    integrable_of_vanish_box9_zmsb hR
      ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_su2Vec3NormSq_zmsb.comp
        hX2_cont))).mul (hψ_cont.pow 2)) fun X h ↦ by simp [(hvan X h).1]
  have hI_r3 : Integrable (fun X ↦ (1 / (2 * Real.sqrt 2)) *
      Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) volume :=
    integrable_of_vanish_box9_zmsb hR
      ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_su2Vec3NormSq_zmsb.comp
        hX3_cont))).mul (hψ_cont.pow 2)) fun X h ↦ by simp [(hvan X h).1]
  have hI_p12 : Integrable (fun X ↦ su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) volume :=
    integrable_of_vanish_box9_zmsb hR
      ((continuous_su2Vec3NormSq_zmsb.comp
        (continuous_su2Vec3Cross_zmsb.comp (hX1_cont.prodMk hX2_cont))).mul (hψ_cont.pow 2))
      fun X h ↦ by simp [(hvan X h).1]
  have hI_p13 : Integrable (fun X ↦ su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) volume :=
    integrable_of_vanish_box9_zmsb hR
      ((continuous_su2Vec3NormSq_zmsb.comp
        (continuous_su2Vec3Cross_zmsb.comp (hX1_cont.prodMk hX3_cont))).mul (hψ_cont.pow 2))
      fun X h ↦ by simp [(hvan X h).1]
  have hI_p23 : Integrable (fun X ↦ su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2)
      volume :=
    integrable_of_vanish_box9_zmsb hR
      ((continuous_su2Vec3NormSq_zmsb.comp
        (continuous_su2Vec3Cross_zmsb.comp (hX2_cont.prodMk hX3_cont))).mul (hψ_cont.pow 2))
      fun X h ↦ by simp [(hvan X h).1]
  -- Six directed pair transverse bounds via Fubini
  -- Pair (1 <- 2): integrate in X₂
  have h12 : (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) ≤
      ∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) := by
    have hR_int : Integrable (fun X ↦ (1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) volume :=
      (hI_k2.const_mul (1 / 8)).add ((hI_p12.const_mul (1 / 4)).congr
        (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [integral_prod_vol_zmsb _ hI_r1, integral_prod_vol_zmsb _ hR_int]
    refine integral_mono_ae hI_r1.integral_prod_left hR_int.integral_prod_left ?_
    filter_upwards [hI_r1.prod_right_ae, hR_int.prod_right_ae] with X1 h1l h1r
    rw [integral_prod_symm_vol_zmsb _ h1l, integral_prod_symm_vol_zmsb _ h1r]
    refine integral_mono_ae h1l.integral_prod_right h1r.integral_prod_right
      (Filter.Eventually.of_forall fun X3 ↦ ?_)
    have key := crossProduct3D_compact_slice_zmsb hR X1
      (fun Y ↦ ψ (X1, Y, X3)) (fun Y ↦ g2 (X1, Y, X3))
      (hψ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (hg2_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun Y hY ↦ by
        have h9 := hvan (X1, Y, X3) (by rcases hY with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.2.1⟩)
      (fun y2 y3 t ↦ hd21 X1 y2 y3 X3 t)
      (fun y1 y3 t ↦ hd22 X1 y1 y3 X3 t)
      (fun y1 y2 t ↦ hd23 X1 y1 y2 X3 t)
    rw [← integral_const_mul] at key
    exact key
  -- Pair (1 <- 3): integrate in X₃
  have h13 : (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) ≤
      ∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) := by
    have hR_int : Integrable (fun X ↦ (1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) volume :=
      (hI_k3.const_mul (1 / 8)).add ((hI_p13.const_mul (1 / 4)).congr
        (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [integral_prod_vol_zmsb _ hI_r1, integral_prod_vol_zmsb _ hR_int]
    refine integral_mono_ae hI_r1.integral_prod_left hR_int.integral_prod_left ?_
    filter_upwards [hI_r1.prod_right_ae, hR_int.prod_right_ae] with X1 h1l h1r
    rw [integral_prod_vol_zmsb _ h1l, integral_prod_vol_zmsb _ h1r]
    refine integral_mono_ae h1l.integral_prod_left h1r.integral_prod_left
      (Filter.Eventually.of_forall fun X2 ↦ ?_)
    have key := crossProduct3D_compact_slice_zmsb hR X1
      (fun Z ↦ ψ (X1, X2, Z)) (fun Z ↦ g3 (X1, X2, Z))
      (hψ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (hg3_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (fun Z hZ ↦ by
        have h9 := hvan (X1, X2, Z) (by rcases hZ with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.2.2⟩)
      (fun z2 z3 t ↦ hd31 X1 X2 z2 z3 t)
      (fun z1 z3 t ↦ hd32 X1 X2 z1 z3 t)
      (fun z1 z2 t ↦ hd33 X1 X2 z1 z2 t)
    rw [← integral_const_mul] at key
    exact key
  -- Pair (2 <- 1): integrate in X₁
  have h21 : (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) ≤
      ∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) := by
    have hR_int : Integrable (fun X ↦ (1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) volume :=
      (hI_k1.const_mul (1 / 8)).add ((hI_p12.const_mul (1 / 4)).congr
        (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [integral_prod_symm_vol_zmsb _ hI_r2, integral_prod_symm_vol_zmsb _ hR_int]
    refine integral_mono_ae hI_r2.integral_prod_right hR_int.integral_prod_right
      (Filter.Eventually.of_forall fun X23 ↦ ?_)
    have key := crossProduct3D_compact_slice_zmsb hR X23.1
      (fun X1 ↦ ψ (X1, X23)) (fun X1 ↦ g1 (X1, X23))
      (hψ_cont.comp (continuous_id.prodMk continuous_const))
      (hg1_cont.comp (continuous_id.prodMk continuous_const))
      (fun X1 hX1 ↦ by
        have h9 := hvan (X1, X23) (by rcases hX1 with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.1⟩)
      (fun x2 x3 t ↦ hd11 x2 x3 X23.1 X23.2 t)
      (fun x1 x3 t ↦ hd12 x1 x3 X23.1 X23.2 t)
      (fun x1 x2 t ↦ hd13 x1 x2 X23.1 X23.2 t)
    rw [← integral_const_mul] at key
    have hpt : ∀ X1 : ℝ × ℝ × ℝ,
        (1 / 8 : ℝ) * su2Vec3NormSq (g1 (X1, X23)) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X23.1 X1) * (ψ (X1, X23)) ^ 2 =
        (1 / 8 : ℝ) * su2Vec3NormSq (g1 (X1, X23)) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X1 X23.1) * (ψ (X1, X23)) ^ 2 := fun X1 ↦ by
      rw [su2Vec3Cross_normSq_comm_zmsb X23.1 X1]
    rw [integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hpt)] at key
    exact key
  -- Pair (2 <- 3): integrate in X₃
  have h23 : (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) ≤
      ∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) := by
    have hR_int : Integrable (fun X ↦ (1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) volume :=
      (hI_k3.const_mul (1 / 8)).add ((hI_p23.const_mul (1 / 4)).congr
        (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [integral_prod_vol_zmsb _ hI_r2, integral_prod_vol_zmsb _ hR_int]
    refine integral_mono_ae hI_r2.integral_prod_left hR_int.integral_prod_left ?_
    filter_upwards [hI_r2.prod_right_ae, hR_int.prod_right_ae] with X1 h1l h1r
    rw [integral_prod_vol_zmsb _ h1l, integral_prod_vol_zmsb _ h1r]
    refine integral_mono_ae h1l.integral_prod_left h1r.integral_prod_left
      (Filter.Eventually.of_forall fun X2 ↦ ?_)
    have key := crossProduct3D_compact_slice_zmsb hR X2
      (fun Z ↦ ψ (X1, X2, Z)) (fun Z ↦ g3 (X1, X2, Z))
      (hψ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (hg3_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (fun Z hZ ↦ by
        have h9 := hvan (X1, X2, Z) (by rcases hZ with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.2.2⟩)
      (fun z2 z3 t ↦ hd31 X1 X2 z2 z3 t)
      (fun z1 z3 t ↦ hd32 X1 X2 z1 z3 t)
      (fun z1 z2 t ↦ hd33 X1 X2 z1 z2 t)
    rw [← integral_const_mul] at key
    exact key
  -- Pair (3 <- 1): integrate in X₁
  have h31 : (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) ≤
      ∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) := by
    have hR_int : Integrable (fun X ↦ (1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) volume :=
      (hI_k1.const_mul (1 / 8)).add ((hI_p13.const_mul (1 / 4)).congr
        (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [integral_prod_symm_vol_zmsb _ hI_r3, integral_prod_symm_vol_zmsb _ hR_int]
    refine integral_mono_ae hI_r3.integral_prod_right hR_int.integral_prod_right
      (Filter.Eventually.of_forall fun X23 ↦ ?_)
    have key := crossProduct3D_compact_slice_zmsb hR X23.2
      (fun X1 ↦ ψ (X1, X23)) (fun X1 ↦ g1 (X1, X23))
      (hψ_cont.comp (continuous_id.prodMk continuous_const))
      (hg1_cont.comp (continuous_id.prodMk continuous_const))
      (fun X1 hX1 ↦ by
        have h9 := hvan (X1, X23) (by rcases hX1 with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.1⟩)
      (fun x2 x3 t ↦ hd11 x2 x3 X23.1 X23.2 t)
      (fun x1 x3 t ↦ hd12 x1 x3 X23.1 X23.2 t)
      (fun x1 x2 t ↦ hd13 x1 x2 X23.1 X23.2 t)
    rw [← integral_const_mul] at key
    have hpt : ∀ X1 : ℝ × ℝ × ℝ,
        (1 / 8 : ℝ) * su2Vec3NormSq (g1 (X1, X23)) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X23.2 X1) * (ψ (X1, X23)) ^ 2 =
        (1 / 8 : ℝ) * su2Vec3NormSq (g1 (X1, X23)) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X1 X23.2) * (ψ (X1, X23)) ^ 2 := fun X1 ↦ by
      rw [su2Vec3Cross_normSq_comm_zmsb X23.2 X1]
    rw [integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hpt)] at key
    exact key
  -- Pair (3 <- 2): integrate in X₂
  have h32 : (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) ≤
      ∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) := by
    have hR_int : Integrable (fun X ↦ (1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
        (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) volume :=
      (hI_k2.const_mul (1 / 8)).add ((hI_p23.const_mul (1 / 4)).congr
        (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [integral_prod_vol_zmsb _ hI_r3, integral_prod_vol_zmsb _ hR_int]
    refine integral_mono_ae hI_r3.integral_prod_left hR_int.integral_prod_left ?_
    filter_upwards [hI_r3.prod_right_ae, hR_int.prod_right_ae] with X1 h1l h1r
    rw [integral_prod_symm_vol_zmsb _ h1l, integral_prod_symm_vol_zmsb _ h1r]
    refine integral_mono_ae h1l.integral_prod_right h1r.integral_prod_right
      (Filter.Eventually.of_forall fun X3 ↦ ?_)
    have key := crossProduct3D_compact_slice_zmsb hR X3
      (fun Y ↦ ψ (X1, Y, X3)) (fun Y ↦ g2 (X1, Y, X3))
      (hψ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (hg2_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun Y hY ↦ by
        have h9 := hvan (X1, Y, X3) (by rcases hY with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.2.1⟩)
      (fun y2 y3 t ↦ hd21 X1 y2 y3 X3 t)
      (fun y1 y3 t ↦ hd22 X1 y1 y3 X3 t)
      (fun y1 y2 t ↦ hd23 X1 y1 y2 X3 t)
    rw [← integral_const_mul] at key
    have hpt : ∀ Y : ℝ × ℝ × ℝ,
        (1 / 8 : ℝ) * su2Vec3NormSq (g2 (X1, Y, X3)) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X3 Y) * (ψ (X1, Y, X3)) ^ 2 =
        (1 / 8 : ℝ) * su2Vec3NormSq (g2 (X1, Y, X3)) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross Y X3) * (ψ (X1, Y, X3)) ^ 2 := fun Y ↦ by
      rw [su2Vec3Cross_normSq_comm_zmsb X3 Y]
    rw [integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hpt)] at key
    exact key
  -- Assemble Part 1: exact Simon 3-vector split
  have hI_p12q : Integrable (fun X ↦ (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) *
      (ψ X) ^ 2) volume :=
    (hI_p12.const_mul (1 / 4)).congr (Filter.Eventually.of_forall fun X ↦ by ring)
  have hI_p13q : Integrable (fun X ↦ (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) *
      (ψ X) ^ 2) volume :=
    (hI_p13.const_mul (1 / 4)).congr (Filter.Eventually.of_forall fun X ↦ by ring)
  have hI_p23q : Integrable (fun X ↦ (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) *
      (ψ X) ^ 2) volume :=
    (hI_p23.const_mul (1 / 4)).congr (Filter.Eventually.of_forall fun X ↦ by ring)
  have hE_split :
      su2ZeroModeEnergy9D ψ g1 g2 g3 =
        (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (g1 X)) +
        (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (g2 X)) +
        (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (g3 X)) +
        (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2)) +
        (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2)) +
        (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2)) +
        (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2)) +
        (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2)) +
        (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2)) := by
    have hp12 :
      (∫ X, (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) =
        (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    have hp13 :
      (∫ X, (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) =
        (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    have hp23 :
      (∫ X, (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) =
        (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    have hJ12 :
      (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2)) =
        (1 / 8 : ℝ) * (∫ X, su2Vec3NormSq (g2 X)) +
          (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) := by
      rw [integral_add (hI_k2.const_mul (1 / 8)) hI_p12q, integral_const_mul, hp12]
    have hJ13 :
      (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2)) =
        (1 / 8 : ℝ) * (∫ X, su2Vec3NormSq (g3 X)) +
          (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) := by
      rw [integral_add (hI_k3.const_mul (1 / 8)) hI_p13q, integral_const_mul, hp13]
    have hJ21 :
      (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2)) =
        (1 / 8 : ℝ) * (∫ X, su2Vec3NormSq (g1 X)) +
          (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) := by
      rw [integral_add (hI_k1.const_mul (1 / 8)) hI_p12q, integral_const_mul, hp12]
    have hJ23 :
      (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g3 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2)) =
        (1 / 8 : ℝ) * (∫ X, su2Vec3NormSq (g3 X)) +
          (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) := by
      rw [integral_add (hI_k3.const_mul (1 / 8)) hI_p23q, integral_const_mul, hp23]
    have hJ31 :
      (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g1 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2)) =
        (1 / 8 : ℝ) * (∫ X, su2Vec3NormSq (g1 X)) +
          (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) := by
      rw [integral_add (hI_k1.const_mul (1 / 8)) hI_p13q, integral_const_mul, hp13]
    have hJ32 :
      (∫ X, ((1 / 8 : ℝ) * su2Vec3NormSq (g2 X) +
          (1 / 4 : ℝ) * su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2)) =
        (1 / 8 : ℝ) * (∫ X, su2Vec3NormSq (g2 X)) +
          (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2) := by
      rw [integral_add (hI_k2.const_mul (1 / 8)) hI_p23q, integral_const_mul, hp23]
    have hK1h : Integrable (fun X ↦ (1 / 2 : ℝ) * su2Vec3NormSq (g1 X)) volume :=
      hI_k1.const_mul (1 / 2)
    have hK2h : Integrable (fun X ↦ (1 / 2 : ℝ) * su2Vec3NormSq (g2 X)) volume :=
      hI_k2.const_mul (1 / 2)
    have hK3h : Integrable (fun X ↦ (1 / 2 : ℝ) * su2Vec3NormSq (g3 X)) volume :=
      hI_k3.const_mul (1 / 2)
    have hQ12 : Integrable (fun X ↦
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2)) volume :=
      hI_p12.const_mul (1 / 2)
    have hQ13 : Integrable (fun X ↦
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2)) volume :=
      hI_p13.const_mul (1 / 2)
    have hQ23 : Integrable (fun X ↦
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2)) volume :=
      hI_p23.const_mul (1 / 2)
    have hK12h : Integrable (fun X ↦ (1 / 2 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / 2 : ℝ) * su2Vec3NormSq (g2 X)) volume := hK1h.add hK2h
    have hK123h : Integrable (fun X ↦ (1 / 2 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / 2 : ℝ) * su2Vec3NormSq (g2 X) + (1 / 2 : ℝ) * su2Vec3NormSq (g3 X)) volume :=
      hK12h.add hK3h
    have hQ1213 : Integrable (fun X ↦
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) +
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2)) volume :=
      hQ12.add hQ13
    have hQall : Integrable (fun X ↦
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) +
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) +
        (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2)) volume :=
      hQ1213.add hQ23
    have hE0 : su2ZeroModeEnergy9D ψ g1 g2 g3 =
        ∫ X : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
          (((1 / 2 : ℝ) * su2Vec3NormSq (g1 X) + (1 / 2 : ℝ) * su2Vec3NormSq (g2 X) +
            (1 / 2 : ℝ) * su2Vec3NormSq (g3 X)) +
          ((1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.1) * (ψ X) ^ 2) +
           (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.1 X.2.2) * (ψ X) ^ 2) +
           (1 / 2 : ℝ) * (su2Vec3NormSq (su2Vec3Cross X.2.1 X.2.2) * (ψ X) ^ 2))) := by
      unfold su2ZeroModeEnergy9D
      exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    rw [hJ12, hJ13, hJ21, hJ23, hJ31, hJ32, hE0, integral_add hK123h hQall,
      integral_add hK12h hK3h, integral_add hK1h hK2h, integral_add hQ1213 hQ23,
      integral_add hQ12 hQ13, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hlin1_eq : (∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g1 X) +
      (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2)) =
      (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (g1 X)) +
      2 * (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) := by
    have hI_l : Integrable (fun X ↦ (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2)
        volume :=
      (hI_r1.const_mul 2).congr (Filter.Eventually.of_forall fun X ↦ by ring)
    have h2 : (∫ X, (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) =
        2 * (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    rw [integral_add (hI_k1.const_mul (1 / 4)) hI_l, integral_const_mul, h2]
  have hlin2_eq : (∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g2 X) +
      (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2)) =
      (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (g2 X)) +
      2 * (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) := by
    have hI_l : Integrable (fun X ↦ (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.1) *
        (ψ X) ^ 2) volume :=
      (hI_r2.const_mul 2).congr (Filter.Eventually.of_forall fun X ↦ by ring)
    have h2 : (∫ X, (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) =
        2 * (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    rw [integral_add (hI_k2.const_mul (1 / 4)) hI_l, integral_const_mul, h2]
  have hlin3_eq : (∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g3 X) +
      (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2)) =
      (1 / 4 : ℝ) * (∫ X, su2Vec3NormSq (g3 X)) +
      2 * (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) := by
    have hI_l : Integrable (fun X ↦ (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.2) *
        (ψ X) ^ 2) volume :=
      (hI_r3.const_mul 2).congr (Filter.Eventually.of_forall fun X ↦ by ring)
    have h2 : (∫ X, (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) =
        2 * (∫ X, (1 / (2 * Real.sqrt 2)) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
    rw [integral_add (hI_k3.const_mul (1 / 4)) hI_l, integral_const_mul, h2]
  have hsimon :
      (∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2)) +
      (∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g2 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2)) +
      (∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g3 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2)) ≤
      su2ZeroModeEnergy9D ψ g1 g2 g3 := by
    linarith
  -- Part 2: Apply 3D Barta lower bound `≥ 13 / 12` to each of the 3 outer integrals
  have hB1 : (13 / 12 : ℝ) * (∫ X, (ψ X) ^ 2) ≤
      ∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) := by
    have hI_o : Integrable (fun X ↦ (1 / 4 : ℝ) * su2Vec3NormSq (g1 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.1) * (ψ X) ^ 2) volume :=
      (hI_k1.const_mul (1 / 4)).add
        ((hI_r1.const_mul 2).congr (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [← integral_const_mul, integral_prod_symm_vol_zmsb _ (hI_sq.const_mul (13 / 12)),
      integral_prod_symm_vol_zmsb _ hI_o]
    refine integral_mono_ae (hI_sq.const_mul (13 / 12)).integral_prod_right
      hI_o.integral_prod_right (Filter.Eventually.of_forall fun X23 ↦ ?_)
    have key := barta3D_compact_slice_zmsb hR
      (fun X1 ↦ ψ (X1, X23)) (fun X1 ↦ g1 (X1, X23))
      (hψ_cont.comp (continuous_id.prodMk continuous_const))
      (hg1_cont.comp (continuous_id.prodMk continuous_const))
      (fun X1 hX1 ↦ by
        have h9 := hvan (X1, X23) (by rcases hX1 with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.1⟩)
      (fun x2 x3 t ↦ hd11 x2 x3 X23.1 X23.2 t)
      (fun x1 x3 t ↦ hd12 x1 x3 X23.1 X23.2 t)
      (fun x1 x2 t ↦ hd13 x1 x2 X23.1 X23.2 t)
    rw [← integral_const_mul] at key
    exact key
  have hB2 : (13 / 12 : ℝ) * (∫ X, (ψ X) ^ 2) ≤
      ∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g2 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) := by
    have hI_o : Integrable (fun X ↦ (1 / 4 : ℝ) * su2Vec3NormSq (g2 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.1) * (ψ X) ^ 2) volume :=
      (hI_k2.const_mul (1 / 4)).add
        ((hI_r2.const_mul 2).congr (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [← integral_const_mul, integral_prod_vol_zmsb _ (hI_sq.const_mul (13 / 12)),
      integral_prod_vol_zmsb _ hI_o]
    refine integral_mono_ae (hI_sq.const_mul (13 / 12)).integral_prod_left
      hI_o.integral_prod_left ?_
    filter_upwards [(hI_sq.const_mul (13 / 12)).prod_right_ae, hI_o.prod_right_ae] with X1 h1l h1r
    rw [integral_prod_symm_vol_zmsb _ h1l, integral_prod_symm_vol_zmsb _ h1r]
    refine integral_mono_ae h1l.integral_prod_right h1r.integral_prod_right
      (Filter.Eventually.of_forall fun X3 ↦ ?_)
    have key := barta3D_compact_slice_zmsb hR
      (fun Y ↦ ψ (X1, Y, X3)) (fun Y ↦ g2 (X1, Y, X3))
      (hψ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (hg2_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun Y hY ↦ by
        have h9 := hvan (X1, Y, X3) (by rcases hY with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.2.1⟩)
      (fun y2 y3 t ↦ hd21 X1 y2 y3 X3 t)
      (fun y1 y3 t ↦ hd22 X1 y1 y3 X3 t)
      (fun y1 y2 t ↦ hd23 X1 y1 y2 X3 t)
    rw [← integral_const_mul] at key
    exact key
  have hB3 : (13 / 12 : ℝ) * (∫ X, (ψ X) ^ 2) ≤
      ∫ X, ((1 / 4 : ℝ) * su2Vec3NormSq (g3 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) := by
    have hI_o : Integrable (fun X ↦ (1 / 4 : ℝ) * su2Vec3NormSq (g3 X) +
        (1 / Real.sqrt 2) * Real.sqrt (su2Vec3NormSq X.2.2) * (ψ X) ^ 2) volume :=
      (hI_k3.const_mul (1 / 4)).add
        ((hI_r3.const_mul 2).congr (Filter.Eventually.of_forall fun X ↦ by ring))
    rw [← integral_const_mul, integral_prod_vol_zmsb _ (hI_sq.const_mul (13 / 12)),
      integral_prod_vol_zmsb _ hI_o]
    refine integral_mono_ae (hI_sq.const_mul (13 / 12)).integral_prod_left
      hI_o.integral_prod_left ?_
    filter_upwards [(hI_sq.const_mul (13 / 12)).prod_right_ae, hI_o.prod_right_ae] with X1 h1l h1r
    rw [integral_prod_vol_zmsb _ h1l, integral_prod_vol_zmsb _ h1r]
    refine integral_mono_ae h1l.integral_prod_left h1r.integral_prod_left
      (Filter.Eventually.of_forall fun X2 ↦ ?_)
    have key := barta3D_compact_slice_zmsb hR
      (fun Z ↦ ψ (X1, X2, Z)) (fun Z ↦ g3 (X1, X2, Z))
      (hψ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (hg3_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (fun Z hZ ↦ by
        have h9 := hvan (X1, X2, Z) (by rcases hZ with h | h | h <;> simp [h])
        exact ⟨h9.1, h9.2.2.2⟩)
      (fun z2 z3 t ↦ hd31 X1 X2 z2 z3 t)
      (fun z1 z3 t ↦ hd32 X1 X2 z1 z3 t)
      (fun z1 z2 t ↦ hd33 X1 X2 z1 z2 t)
    rw [← integral_const_mul] at key
    exact key
  exact ⟨hsimon, by linarith⟩

/-! ## Section 4 (`ZMSB4`): the spectral floor of a simple Lie algebra and the abelian case -/

/-- Symmetric positive-semidefinite commutator Gram matrix `A_X(a, b) = ⟨[X, e_a], [X, e_b]⟩_F`
    representing `-ad_X²` on a Frobenius-orthonormal basis `e : Fin k → M_d(ℂ)`. -/
def faithfulCarrier_adSq_matrix {d k : ℕ}
    (e : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ frobInner (X * e a - e a * X) (X * e b - e b * X)

private lemma faithfulCarrier_adSq_isHermitian_zmsb {d k : ℕ}
    (e : Fin k → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (faithfulCarrier_adSq_matrix e X).IsHermitian := by
  ext a b
  change (faithfulCarrier_adSq_matrix e X b a) = faithfulCarrier_adSq_matrix e X a b
  unfold faithfulCarrier_adSq_matrix
  exact frobInner_symm _ _

private lemma faithfulCarrier_adSq_quadForm_eq_zmsb {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin k → ℝ) :
    dotProduct v ((faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X).mulVec v) =
      frobNorm (X * linComb e v - linComb e v * X) ^ 2 := by
  have hcomm_lin : X * linComb e v - linComb e v * X =
      ∑ a : Fin k, v a • (X * (e a).1 - (e a).1 * X) := by
    unfold linComb
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
  rw [← frobInner_self_eq_frobNorm_sq, hcomm_lin, frobInner_sum_left_general]
  have hrow : ∀ a : Fin k,
      frobInner (v a • (X * (e a).1 - (e a).1 * X))
        (∑ b : Fin k, v b • (X * (e b).1 - (e b).1 * X)) =
      v a * ∑ b : Fin k,
        faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X a b * v b := fun a ↦ by
    rw [frobInner_smul_left, frobInner_sum_right_general]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [frobInner_smul_right]
    change v b * frobInner (X * (e a).1 - (e a).1 * X) (X * (e b).1 - (e b).1 * X) =
      frobInner (X * (e a).1 - (e a).1 * X) (X * (e b).1 - (e b).1 * X) * v b
    ring
  change (∑ a : Fin k, v a * ∑ b : Fin k,
      faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X a b * v b) = _
  exact (Finset.sum_congr rfl fun a _ ↦ hrow a).symm

/-- **`ZMSB4a` (`faithfulCarrier_adSq_trace_sqrt_lower_4D`):**
    Universal simple-Lie Simon commutator-potential lower bound for EVERY `FaithfulGaugeCarrier G d`
    (`SU(N)`, `Sp(n)`, `Spin(n)`, `G_2`, `F_4`, `E_6`, `E_7`, `E_8` — zero classification splits!):
    for any Frobenius-orthonormal basis `e` of `F.lieAlg` and any `X ∈ F.lieAlg`:
    1. `A_X := faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X` is symmetric (`IsHermitian`);
    2. Exact Killing trace `Matrix.trace A_X = F.c_R * frobNorm X ^ 2`;
    3. Every eigenvalue satisfies `0 ≤ λ_a ≤ 4 * frobNorm X ^ 2`;
    4. Universal spectral square-root trace lower bound
       `(F.c_R / 2) * frobNorm X ≤ ∑ a, Real.sqrt (hA.eigenvalues a)` and
       `F.c_R / (4 * Real.sqrt 2) * frobNorm X ≤`
       `(1 / (2 * Real.sqrt 2)) * ∑ a, Real.sqrt (hA.eigenvalues a)`. -/
theorem faithfulCarrier_adSq_trace_sqrt_lower_4D
    {G : Type*} [Group G] [TopologicalSpace G]
    {d k : ℕ} (F : FaithfulGaugeCarrier G d)
    (e : Fin k → F.lieAlg) (he : IsFrobOrthonormal e)
    (hspan : ∀ w : F.lieAlg, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ F.lieAlg) :
    let A := faithfulCarrier_adSq_matrix (fun a ↦ (e a).1) X
    ∃ hA : A.IsHermitian,
      Matrix.trace A = F.c_R * frobNorm X ^ 2 ∧
      (∀ a : Fin k, 0 ≤ hA.eigenvalues a ∧ hA.eigenvalues a ≤ 4 * frobNorm X ^ 2) ∧
      (F.c_R / 2) * frobNorm X ≤ ∑ a : Fin k, Real.sqrt (hA.eigenvalues a) ∧
      (F.c_R / (4 * Real.sqrt 2)) * frobNorm X ≤
        (1 / (2 * Real.sqrt 2)) * ∑ a : Fin k, Real.sqrt (hA.eigenvalues a) := by
  intro A
  have hA : A.IsHermitian := faithfulCarrier_adSq_isHermitian_zmsb (fun a ↦ (e a).1) X
  refine ⟨hA, ?_⟩
  have htr : Matrix.trace A = F.c_R * frobNorm X ^ 2 := by
    have hk := F.hKilling_prop e hspan X hX X hX
    rw [killingBilinear_self_eq_adjointCasimirSq, frobInner_self_eq_frobNorm_sq] at hk
    unfold Matrix.trace Matrix.diag A faithfulCarrier_adSq_matrix
    dsimp only [Matrix.of_apply]
    have hsum : (∑ a : Fin k, frobInner (X * (e a).1 - (e a).1 * X)
        (X * (e a).1 - (e a).1 * X)) = adjointCasimirSq e X := by
      unfold adjointCasimirSq
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [frobInner_self_eq_frobNorm_sq, frobNorm_sub_rev]
    rw [hsum, hk]
  obtain ⟨U, hUhU, _, hspec⟩ := Aperanton.ClusterTrace.spectral_data A hA
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hA_diag : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := hUt_eq ▸ hspec
  have htr_eig : Matrix.trace A = ∑ a : Fin k, hA.eigenvalues a := by
    have h1 : Matrix.trace (U * Matrix.diagonal hA.eigenvalues * Uᵀ) =
        ∑ a : Fin k, hA.eigenvalues a := by
      rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    exact (congrArg Matrix.trace hA_diag).trans h1
  have heig_bd : ∀ a : Fin k, 0 ≤ hA.eigenvalues a ∧ hA.eigenvalues a ≤ 4 * frobNorm X ^ 2 := by
    intro a
    let ea : Fin k → ℝ := Pi.single a 1
    let va : Fin k → ℝ := U.mulVec ea
    have hquad_eig : dotProduct va (A.mulVec va) = hA.eigenvalues a := by
      have hmul : A.mulVec va = U.mulVec ((Matrix.diagonal hA.eigenvalues).mulVec ea) := by
        have h0 : A.mulVec (U.mulVec ea) =
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ).mulVec (U.mulVec ea) :=
          congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.mulVec (U.mulVec ea)) hA_diag
        have h1 : (U * Matrix.diagonal hA.eigenvalues * Uᵀ).mulVec (U.mulVec ea) =
            (U * Matrix.diagonal hA.eigenvalues * (Uᵀ * U)).mulVec ea := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have h2 : (U * Matrix.diagonal hA.eigenvalues * (Uᵀ * U)).mulVec ea =
            (U * Matrix.diagonal hA.eigenvalues).mulVec ea := by rw [hUtU, Matrix.mul_one]
        have h3 : (U * Matrix.diagonal hA.eigenvalues).mulVec ea =
            U.mulVec ((Matrix.diagonal hA.eigenvalues).mulVec ea) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        exact h0.trans (h1.trans (h2.trans h3))
      rw [hmul]
      dsimp only [va]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
        Matrix.one_mulVec]
      change Pi.single a (1 : ℝ) ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ Pi.single a 1) =
        hA.eigenvalues a
      rw [single_one_dotProduct, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one]
    have hnorm_va : ∑ i : Fin k, (va i) ^ 2 = 1 := by
      have hdot : dotProduct va va = 1 := by
        dsimp only [va]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
          Matrix.one_mulVec]
        change Pi.single a (1 : ℝ) ⬝ᵥ Pi.single a 1 = 1
        rw [single_one_dotProduct, Pi.single_eq_same]
      rw [← hdot]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hquad_frob : dotProduct va (A.mulVec va) =
        frobNorm (X * linComb e va - linComb e va * X) ^ 2 :=
      faithfulCarrier_adSq_quadForm_eq_zmsb e X va
    have hW_norm : frobNorm (linComb e va) = 1 := by
      have hsq : frobNorm (linComb e va) ^ 2 = 1 := by
        rw [frobNorm_linComb_sq he va, hnorm_va]
      have hnn := frobNorm_nonneg (linComb e va)
      nlinarith
    have hcomm_le : frobNorm (X * linComb e va - linComb e va * X) ≤ 2 * frobNorm X := by
      have hsub := frobNorm_sub_le (X * linComb e va) (linComb e va * X)
      have hm1 := frobNorm_mul_le X (linComb e va)
      have hm2 := frobNorm_mul_le (linComb e va) X
      rw [hW_norm, mul_one] at hm1
      rw [hW_norm, one_mul] at hm2
      linarith
    have hnn_c := frobNorm_nonneg (X * linComb e va - linComb e va * X)
    have hsq_le : frobNorm (X * linComb e va - linComb e va * X) ^ 2 ≤ 4 * frobNorm X ^ 2 := by
      nlinarith [frobNorm_nonneg X]
    exact ⟨by rw [← hquad_eig, hquad_frob]; exact sq_nonneg _,
      by rw [← hquad_eig, hquad_frob]; exact hsq_le⟩
  have hsqrt_sum : (F.c_R / 2) * frobNorm X ≤ ∑ a : Fin k, Real.sqrt (hA.eigenvalues a) := by
    by_cases hX0 : frobNorm X = 0
    · rw [hX0, mul_zero]
      exact Finset.sum_nonneg fun a _ ↦ Real.sqrt_nonneg _
    have hX_pos : 0 < frobNorm X := lt_of_le_of_ne (frobNorm_nonneg X) (Ne.symm hX0)
    have hterm : ∀ a : Fin k, hA.eigenvalues a ≤
        (2 * frobNorm X) * Real.sqrt (hA.eigenvalues a) := fun a ↦ by
      have ⟨h0, h4⟩ := heig_bd a
      have hsq_s : Real.sqrt (hA.eigenvalues a) ≤ 2 * frobNorm X := by
        have h1 : Real.sqrt (hA.eigenvalues a) ≤ Real.sqrt ((2 * frobNorm X) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * frobNorm X)] at h1
      calc hA.eigenvalues a
          = Real.sqrt (hA.eigenvalues a) * Real.sqrt (hA.eigenvalues a) :=
            (Real.mul_self_sqrt h0).symm
        _ ≤ (2 * frobNorm X) * Real.sqrt (hA.eigenvalues a) :=
            mul_le_mul_of_nonneg_right hsq_s (Real.sqrt_nonneg _)
    have hsum_le : F.c_R * frobNorm X ^ 2 ≤
        (2 * frobNorm X) * ∑ a : Fin k, Real.sqrt (hA.eigenvalues a) := by
      rw [← htr, htr_eig, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ hterm a
    have hdiv := div_le_div_of_nonneg_right hsum_le (by positivity : 0 ≤ 2 * frobNorm X)
    have hlhs : F.c_R * frobNorm X ^ 2 / (2 * frobNorm X) = (F.c_R / 2) * frobNorm X := by
      field_simp [hX_pos.ne']
    have hrhs : (2 * frobNorm X) * (∑ a : Fin k, Real.sqrt (hA.eigenvalues a)) /
        (2 * frobNorm X) = ∑ a : Fin k, Real.sqrt (hA.eigenvalues a) := by
      field_simp [hX_pos.ne']
    linarith
  have hsimon_lin : (F.c_R / (4 * Real.sqrt 2)) * frobNorm X ≤
      (1 / (2 * Real.sqrt 2)) * ∑ a : Fin k, Real.sqrt (hA.eigenvalues a) := by
    have hm := mul_le_mul_of_nonneg_left hsqrt_sum (by positivity : 0 ≤ 1 / (2 * Real.sqrt 2))
    have hcoeff : (1 / (2 * Real.sqrt 2)) * ((F.c_R / 2) * frobNorm X) =
        (F.c_R / (4 * Real.sqrt 2)) * frobNorm X := by ring
    linarith
  exact ⟨htr, heig_bd, hsqrt_sum, hsimon_lin⟩

/-- Abelian `U(1)` zero-mode energy functional (`[X, Y] = 0 ⇒ V_comm = 0`): pure free `3D`
    kinetic Dirichlet integral `(1 / 2) ∫ ‖∇ψ‖² dx` on `ℝ × ℝ × ℝ`. -/
def abelianFreeZeroModeEnergy3D
    (dψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : ℝ :=
  ∫ x : ℝ × ℝ × ℝ, (1 / 2 : ℝ) * su2Vec3NormSq (dψ x)

private lemma gauss1d_moment_ratio_zmsb {σ : ℝ} (hσ : 0 < σ) :
    (∫ u : ℝ, u ^ 2 * Real.exp (-(2 * σ) * u ^ 2)) =
      (1 / (4 * σ)) * (∫ u : ℝ, Real.exp (-(2 * σ) * u ^ 2)) := by
  have hc : 0 < 2 * σ := by positivity
  let f : ℝ → ℝ := fun u ↦ u * Real.exp (-(2 * σ) * u ^ 2)
  let f' : ℝ → ℝ := fun u ↦ Real.exp (-(2 * σ) * u ^ 2) -
    4 * σ * (u ^ 2 * Real.exp (-(2 * σ) * u ^ 2))
  have hf_d : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(2 * σ) * t ^ 2))
        (-(4 * σ) * u * Real.exp (-(2 * σ) * u ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * σ) * t ^ 2) (-(4 * σ) * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul (-(2 * σ)) using 1; ring
      convert h1.exp using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-(2 * σ) * t ^ 2))
        (1 * Real.exp (-(2 * σ) * u ^ 2) +
          u * (-(4 * σ) * u * Real.exp (-(2 * σ) * u ^ 2))) u := (hasDerivAt_id' u).mul he
    refine h2.congr_deriv ?_
    change _ = Real.exp (-(2 * σ) * u ^ 2) - 4 * σ * (u ^ 2 * Real.exp (-(2 * σ) * u ^ 2))
    ring
  have hI0 := integrable_exp_neg_mul_sq hc
  have hI2 := integrable_sq_mul_exp_neg_zmsb hc
  have hf'_int : Integrable f' volume := hI0.sub (hI2.const_mul (4 * σ))
  have hzero : (∫ u : ℝ, f' u) = 0 := by
    have h0 := integral_of_hasDerivAt_of_tendsto hf_d hf'_int
      (tendsto_id_mul_exp_neg_atBot_zmsb hc) (tendsto_id_mul_exp_neg_atTop_zmsb hc)
    linarith
  have hsub : (∫ u : ℝ, f' u) = (∫ u : ℝ, Real.exp (-(2 * σ) * u ^ 2)) -
      4 * σ * (∫ u : ℝ, u ^ 2 * Real.exp (-(2 * σ) * u ^ 2)) := by
    dsimp only [f']
    rw [integral_sub hI0 (hI2.const_mul (4 * σ)), integral_const_mul]
  have h4s : 4 * σ * (∫ u : ℝ, u ^ 2 * Real.exp (-(2 * σ) * u ^ 2)) =
      ∫ u : ℝ, Real.exp (-(2 * σ) * u ^ 2) := by linarith
  have h4pos : (4 * σ) ≠ 0 := by positivity
  calc (∫ u : ℝ, u ^ 2 * Real.exp (-(2 * σ) * u ^ 2))
      = (1 / (4 * σ)) * (4 * σ * (∫ u : ℝ, u ^ 2 * Real.exp (-(2 * σ) * u ^ 2))) := by
        rw [← mul_assoc, one_div, inv_mul_cancel₀ h4pos, one_mul]
    _ = (1 / (4 * σ)) * (∫ u : ℝ, Real.exp (-(2 * σ) * u ^ 2)) := by rw [h4s]

private lemma integral_prod3_mul_zmsb (a b c : ℝ → ℝ) :
    (∫ x : ℝ × ℝ × ℝ, a x.1 * (b x.2.1 * c x.2.2)) =
      (∫ u : ℝ, a u) * ((∫ u : ℝ, b u) * (∫ u : ℝ, c u)) := by
  have h23 : (∫ p : ℝ × ℝ, b p.1 * c p.2) = (∫ u : ℝ, b u) * (∫ u : ℝ, c u) :=
    MeasureTheory.integral_prod_mul b c
  have h123 : (∫ x : ℝ × ℝ × ℝ, a x.1 * (fun p : ℝ × ℝ ↦ b p.1 * c p.2) x.2) =
      (∫ u : ℝ, a u) * (∫ p : ℝ × ℝ, b p.1 * c p.2) :=
    MeasureTheory.integral_prod_mul a (fun p : ℝ × ℝ ↦ b p.1 * c p.2)
  rw [← h23]
  exact h123

/-- **`ZMSB4b` (`abelian_zeroMode_infimum_zero_and_candor_4D`):**
    Sharp abelian `U(1)` zero-mode falsifier contrasted against `ZMSB3` & `ZMSB4a`, paired with
    `¬ SimplyConnectedSpace (SONGroup 3)`:
    1. For every `σ > 0`, the `3D` Gaussian `ψ_σ(x) = exp(-σ ‖x‖²)` has strictly positive `L²` norm
       `∫ ψ_σ² = (sqrt (π / (2 σ)))³ > 0` and exact abelian free zero-mode energy
       `abelianFreeZeroModeEnergy3D (∇ψ_σ) = (3 / 2) * σ * ∫ ψ_σ²`;
    2. Consequently, for every `ε > 0` there exists a smooth Gaussian test state `(ψ, dψ)` with
       `0 < ∫ ψ²` and `abelianFreeZeroModeEnergy3D dψ < ε * ∫ ψ²` (infimum `= 0`, NO positive
       zero-mode floor without non-abelian commutator curvature!);
    3. `¬ SimplyConnectedSpace (SONGroup 3)` (periodic `SO(3)` refusal). -/
theorem abelian_zeroMode_infimum_zero_and_candor_4D :
    (∀ {σ : ℝ}, 0 < σ →
      let ψ : ℝ × ℝ × ℝ → ℝ := fun x ↦ Real.exp (-σ * su2Vec3NormSq x)
      let dψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦
        (-2 * σ * x.1 * ψ x, -2 * σ * x.2.1 * ψ x, -2 * σ * x.2.2 * ψ x)
      (∀ x₂ x₃ t, HasDerivAt (fun u ↦ ψ (u, x₂, x₃)) (dψ (t, x₂, x₃)).1 t) ∧
      (∀ x₁ x₃ t, HasDerivAt (fun u ↦ ψ (x₁, u, x₃)) (dψ (x₁, t, x₃)).2.1 t) ∧
      (∀ x₁ x₂ t, HasDerivAt (fun u ↦ ψ (x₁, x₂, u)) (dψ (x₁, x₂, t)).2.2 t) ∧
      0 < (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) ∧
      abelianFreeZeroModeEnergy3D dψ = (3 / 2 : ℝ) * σ * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ (ψ : ℝ × ℝ × ℝ → ℝ) (dψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
        0 < (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) ∧
        abelianFreeZeroModeEnergy3D dψ < ε * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have hgauss : ∀ {σ : ℝ}, 0 < σ →
      let ψ : ℝ × ℝ × ℝ → ℝ := fun x ↦ Real.exp (-σ * su2Vec3NormSq x)
      let dψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦
        (-2 * σ * x.1 * ψ x, -2 * σ * x.2.1 * ψ x, -2 * σ * x.2.2 * ψ x)
      (∀ x₂ x₃ t, HasDerivAt (fun u ↦ ψ (u, x₂, x₃)) (dψ (t, x₂, x₃)).1 t) ∧
      (∀ x₁ x₃ t, HasDerivAt (fun u ↦ ψ (x₁, u, x₃)) (dψ (x₁, t, x₃)).2.1 t) ∧
      (∀ x₁ x₂ t, HasDerivAt (fun u ↦ ψ (x₁, x₂, u)) (dψ (x₁, x₂, t)).2.2 t) ∧
      0 < (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) ∧
      abelianFreeZeroModeEnergy3D dψ = (3 / 2 : ℝ) * σ * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) := by
    intro σ hσ ψ dψ
    have hc : 0 < 2 * σ := by positivity
    let e1 : ℝ → ℝ := fun u ↦ Real.exp (-(2 * σ) * u ^ 2)
    let I0 : ℝ := ∫ u : ℝ, e1 u
    let I2 : ℝ := ∫ u : ℝ, u ^ 2 * e1 u
    have hI0_eq : I0 = Real.sqrt (Real.pi / (2 * σ)) := integral_gaussian (2 * σ)
    have hI0_pos : 0 < I0 := by rw [hI0_eq]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)
    have hI2_eq : I2 = (1 / (4 * σ)) * I0 := gauss1d_moment_ratio_zmsb hσ
    have hIe1 : Integrable e1 volume := integrable_exp_neg_mul_sq hc
    have hIu2 : Integrable (fun u : ℝ ↦ u ^ 2 * e1 u) volume := integrable_sq_mul_exp_neg_zmsb hc
    have hd1 : ∀ x₂ x₃ t, HasDerivAt (fun u ↦ ψ (u, x₂, x₃)) (dψ (t, x₂, x₃)).1 t :=
      fun x₂ x₃ t ↦ by
        dsimp only [ψ, dψ]; unfold su2Vec3NormSq
        have h1 : HasDerivAt (fun u : ℝ ↦ -σ * (u ^ 2 + x₂ ^ 2 + x₃ ^ 2)) (-2 * σ * t) t := by
          convert (((hasDerivAt_pow 2 t).add (hasDerivAt_const t _)).add
            (hasDerivAt_const t _)).const_mul (-σ) using 1; ring
        convert h1.exp using 1; ring
    have hd2 : ∀ x₁ x₃ t, HasDerivAt (fun u ↦ ψ (x₁, u, x₃)) (dψ (x₁, t, x₃)).2.1 t :=
      fun x₁ x₃ t ↦ by
        dsimp only [ψ, dψ]; unfold su2Vec3NormSq
        have h1 : HasDerivAt (fun u : ℝ ↦ -σ * (x₁ ^ 2 + u ^ 2 + x₃ ^ 2)) (-2 * σ * t) t := by
          convert (((hasDerivAt_const t _).add (hasDerivAt_pow 2 t)).add
            (hasDerivAt_const t _)).const_mul (-σ) using 1; ring
        convert h1.exp using 1; ring
    have hd3 : ∀ x₁ x₂ t, HasDerivAt (fun u ↦ ψ (x₁, x₂, u)) (dψ (x₁, x₂, t)).2.2 t :=
      fun x₁ x₂ t ↦ by
        dsimp only [ψ, dψ]; unfold su2Vec3NormSq
        have h1 : HasDerivAt (fun u : ℝ ↦ -σ * (x₁ ^ 2 + x₂ ^ 2 + u ^ 2)) (-2 * σ * t) t := by
          convert ((hasDerivAt_const t _).add (hasDerivAt_pow 2 t)).const_mul (-σ) using 1; ring
        convert h1.exp using 1; ring
    have hψsq_fac : (fun x : ℝ × ℝ × ℝ ↦ (ψ x) ^ 2) =
        fun x ↦ e1 x.1 * (e1 x.2.1 * e1 x.2.2) := by
      funext x
      dsimp only [ψ, e1]; unfold su2Vec3NormSq
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hnorm3 : (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) = I0 * (I0 * I0) := by
      rw [hψsq_fac]
      exact integral_prod3_mul_zmsb e1 e1 e1
    have hnorm3_pos : 0 < (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) := by
      rw [hnorm3]; positivity
    have hmoment_axis1 :
        (∫ x : ℝ × ℝ × ℝ, (x.1 ^ 2 * e1 x.1) * (e1 x.2.1 * e1 x.2.2)) = I2 * (I0 * I0) := by
      exact integral_prod3_mul_zmsb (fun u : ℝ ↦ u ^ 2 * e1 u) e1 e1
    have hmoment_axis2 :
        (∫ x : ℝ × ℝ × ℝ, e1 x.1 * ((x.2.1 ^ 2 * e1 x.2.1) * e1 x.2.2)) = I0 * (I2 * I0) := by
      exact integral_prod3_mul_zmsb e1 (fun u : ℝ ↦ u ^ 2 * e1 u) e1
    have hmoment_axis3 :
        (∫ x : ℝ × ℝ × ℝ, e1 x.1 * (e1 x.2.1 * (x.2.2 ^ 2 * e1 x.2.2))) = I0 * (I0 * I2) := by
      exact integral_prod3_mul_zmsb e1 e1 (fun u : ℝ ↦ u ^ 2 * e1 u)
    have hE_eq : abelianFreeZeroModeEnergy3D dψ =
        (3 / 2 : ℝ) * σ * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) := by
      unfold abelianFreeZeroModeEnergy3D
      have hfun : (fun x : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * su2Vec3NormSq (dψ x)) =
          fun x ↦ (2 * σ ^ 2) *
            ((x.1 ^ 2 * e1 x.1) * (e1 x.2.1 * e1 x.2.2) +
             e1 x.1 * ((x.2.1 ^ 2 * e1 x.2.1) * e1 x.2.2) +
             e1 x.1 * (e1 x.2.1 * (x.2.2 ^ 2 * e1 x.2.2))) := by
        funext x
        have hsq_x : (ψ x) ^ 2 = e1 x.1 * (e1 x.2.1 * e1 x.2.2) := congrFun hψsq_fac x
        dsimp only [dψ]; unfold su2Vec3NormSq
        calc (1 / 2 : ℝ) * ((-2 * σ * x.1 * ψ x) ^ 2 + (-2 * σ * x.2.1 * ψ x) ^ 2 +
                (-2 * σ * x.2.2 * ψ x) ^ 2)
            = (2 * σ ^ 2) * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) * (ψ x) ^ 2 := by ring
          _ = (2 * σ ^ 2) * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) *
                (e1 x.1 * (e1 x.2.1 * e1 x.2.2)) := by rw [hsq_x]
          _ = (2 * σ ^ 2) *
                ((x.1 ^ 2 * e1 x.1) * (e1 x.2.1 * e1 x.2.2) +
                 e1 x.1 * ((x.2.1 ^ 2 * e1 x.2.1) * e1 x.2.2) +
                 e1 x.1 * (e1 x.2.1 * (x.2.2 ^ 2 * e1 x.2.2))) := by ring
      have hI1 : Integrable (fun x : ℝ × ℝ × ℝ ↦
          (x.1 ^ 2 * e1 x.1) * (e1 x.2.1 * e1 x.2.2)) volume := hIu2.mul_prod (hIe1.mul_prod hIe1)
      have hI2' : Integrable (fun x : ℝ × ℝ × ℝ ↦
          e1 x.1 * ((x.2.1 ^ 2 * e1 x.2.1) * e1 x.2.2)) volume := hIe1.mul_prod (hIu2.mul_prod hIe1)
      have hI3 : Integrable (fun x : ℝ × ℝ × ℝ ↦
          e1 x.1 * (e1 x.2.1 * (x.2.2 ^ 2 * e1 x.2.2))) volume := hIe1.mul_prod (hIe1.mul_prod hIu2)
      have hI12 : Integrable (fun x : ℝ × ℝ × ℝ ↦
          (x.1 ^ 2 * e1 x.1) * (e1 x.2.1 * e1 x.2.2) +
            e1 x.1 * ((x.2.1 ^ 2 * e1 x.2.1) * e1 x.2.2)) volume := hI1.add hI2'
      have h4 : (4 * σ) ≠ 0 := by positivity
      have hI2'' : 4 * σ * I2 = I0 := by
        rw [hI2_eq, ← mul_assoc, mul_one_div, div_self h4, one_mul]
      rw [hfun, integral_const_mul, integral_add hI12 hI3, integral_add hI1 hI2',
        hmoment_axis1, hmoment_axis2, hmoment_axis3, hnorm3]
      linear_combination (3 / 2 * σ * I0 ^ 2) * hI2''
    exact ⟨hd1, hd2, hd3, hnorm3_pos, hE_eq⟩
  have hinf : ∀ {ε : ℝ}, 0 < ε →
      ∃ (ψ : ℝ × ℝ × ℝ → ℝ) (dψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
        0 < (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) ∧
        abelianFreeZeroModeEnergy3D dψ < ε * (∫ x : ℝ × ℝ × ℝ, (ψ x) ^ 2) := by
    intro ε hε
    let σ : ℝ := ε / 3
    have hσ : 0 < σ := by dsimp only [σ]; positivity
    obtain ⟨_, _, _, hpos, heq⟩ := hgauss hσ
    refine ⟨fun x ↦ Real.exp (-σ * su2Vec3NormSq x),
      fun x ↦ (-2 * σ * x.1 * Real.exp (-σ * su2Vec3NormSq x),
        -2 * σ * x.2.1 * Real.exp (-σ * su2Vec3NormSq x),
        -2 * σ * x.2.2 * Real.exp (-σ * su2Vec3NormSq x)), hpos, ?_⟩
    rw [heq]
    have hlt : (3 / 2 : ℝ) * σ < ε := by dsimp only [σ]; linarith
    exact mul_lt_mul_of_pos_right hlt hpos
  exact ⟨hgauss, hinf, so3_not_simplyConnectedSpace_and_guard_refusal.1⟩

end

end Aperanton.ZeroModeCommutatorSimonBartaGap4D
