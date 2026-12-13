/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D

/-!
# Local difference norms under rigid and coupled rungs: the contraction norm for one rung
(`Aperanton.LocalDifferenceNormsUnderRigidAndCoupledRungs4D`, `LDN1` to `LDN18`)

A recursion for the response of the pinned block to one coarse link does not close in the
supremum over one link: to each base plaquette through a link correspond sixteen parallel
plaquettes of the next level, each carrying a quarter of its curvature, so a first-order bound
picks up a factor at every rung. The count `96 (θ/4)² = 6 θ²` says where the constant belongs: at
second order. This module makes the count a theorem about norms.

For a function `h` of real coordinates, the LOCAL DIFFERENCE NORM of order `n` bounds the
difference of order `n` with one direction a single coordinate and the others arbitrary, by the
step in that coordinate times the supremum norms of the others. An interpolation `I` from coarse
coordinates to fine ones enters through two numbers: `pc`, a bound of the `ℓ¹` size of the image
of one coarse coordinate (a column), and `q`, its norm in the supremum norms (a row). THE NORM OF
ORDER `n` IS MULTIPLIED BY `pc · q ^ (n − 1)`: for `h ∘ I`, and for the mean of `h (I v + ζ)`
over any law of `ζ` that does not read `v` (a RIGID rung). At the even spreading of one
coordinate over sixteen at a quarter each, `pc = 4` and `q = 1/4`: order one expands by `4`, order
two is unchanged, order three contracts by `1/4`.

A fibre that is not rigid is read through a parametrization `X v ω` of the fine fields over the
coarse field `v`, with one law of `ω`. The second-order constant of the mean is then multiplied
by the mean COST of the four fine fields over a coarse parallelogram, and along a tower of such
rungs by the product of the costs.

## What it proves

1. **`LDN1` (`abs_sub_le_l1_of_coordLipschitz`).** A function that moves by at most `K |t|` when
   one coordinate moves by `t` moves by at most `K ∑ |a i|` along `a`.
2. **`LDN2`, `LDN3` (`coordLipschitz_comp_linear`, `coordLipschitz_average`).** Under `I`, and
   under the mean over a rigid law, the coordinate constant is multiplied by `pc`.
3. **`LDN4`, `LDN5` (`localSecondDiffBound_comp`, `localSecondDiffBound_average`).** ORDER TWO: the
   constant is multiplied by `pc q`.
4. **`LDN6`, `LDN7` (`localThirdDiffBound_comp`, `localThirdDiffBound_average`).** ORDER THREE: the
   constant is multiplied by `pc q²`.
5. **`LDN8` (`localSecondDiffBound_add`).** The constants of a sum add.
6. **`LDN9` (`abs_sub_le_of_localSecondDiffBound_even`).** THE RESPONSE TO ONE COORDINATE IS
   QUADRATIC: for an even `h` with the second-order constant `C`,
   `|h (x + t e_i) − h x| ≤ C |t| (‖x‖ + |t| / 2)`.
7. **`LDN10` (`le_add_mul_of_step`).** A sequence with `C (k + 1) ≤ C k + c` has
   `C k ≤ C 0 + k c`.
8. **`LDN11`, `LDN12` (`evenSpread`, `localSecondDiffBound_evenSpread`,
   `localThirdDiffBound_evenSpread`).** The even spreading has `pc = 4`, `q = 1/4`: the
   second-order constant is unchanged and the third-order constant is divided by four.
9. **`LDN13` (`abs_sub_le_of_localSecondDiffBound_even_vec`).** The quadratic response along a
   vector: `|h (y + d) − h y| ≤ C ‖y + d / 2‖ ∑ |d i|`.
10. **`LDN14` (`couplingCost`, `couplingCost_parallelogram`, `abs_four_point_le_couplingCost`).**
    THE FOUR-POINT BOUND. For an even `h` with the second-order constant `C` and ANY four
    fields, `|h x₁₁ − h x₁₀ − h x₀₁ + h x₀₀|` is at most `C` times their cost
    `‖x₁₀ − x₀₀‖ ∑ |x₀₁ − x₀₀| + ‖x₁₁ − d / 2‖ ∑ |d|`, `d` the defect of the parallelogram.
11. **`LDN15` (`localSecondDiffBound_coupled`, `even_of_coupled`).** ORDER TWO UNDER A COUPLED
    RUNG, rigid or not: the fine field over `v` is `X v ω` with one law of `ω`; if the mean cost
    over every coarse parallelogram is at most `M ‖b‖ |t|`, the constant is multiplied by `M`.
    The rigid rung is the case `X v ω = I v + ζ ω`, of cost `‖I b‖ ∑ |I e|`.
12. **`LDN16`, `LDN17`, `LDN18` (`prod_le_exp_sum_sub_one`, `localSecondDiffBound_tower`,
    `abs_tower_response_le`).** THE LADDER: along a tower of coupled rungs with the costs `M k`,
    an even bottom function with the constant `C₀` has at the level `k` the constant
    `C₀ ∏_{j<k} M j ≤ C₀ exp (∑_{j<k} (M j − 1))`, and its response to one coordinate is at most
    `C₀ exp (∑_{j<k} (M j − 1)) |t| (‖x‖ + |t| / 2)`: bounded at every depth when the excesses
    `M j − 1` are summable.

## Its strength

Statements on real functions of finitely many real coordinates; no smoothness is asked, and in
`LDN15` to `LDN18` no measure is asked to be a probability, a product or a Gibbs law. The
pinned block of a level is the mean of the pinned block one level up over the fibre; `LDN15`
reads the fibre through a parametrization `X v ω` and asks of it one number, the mean cost. A
rigid fibre has the cost of its interpolation; the cost of the stapled fibre of the Wilson
weight is a hypothesis of `LDN15` to `LDN18`. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.LocalDifferenceNormsUnderRigidAndCoupledRungs4D

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F` moves by at most `K |t|` when one coordinate moves by `t`. -/
def CoordLipschitz (F : (ι → ℝ) → ℝ) (K : ℝ) : Prop :=
  ∀ (x : ι → ℝ) (i : ι) (t : ℝ), |F (x + Pi.single i t) - F x| ≤ K * |t|

/-- The first difference of `h` in the direction `b`. -/
def diff1 (h : (ι → ℝ) → ℝ) (b x : ι → ℝ) : ℝ := h (x + b) - h x

/-- The mixed second difference of `h` in the directions `b`, `c`. -/
def diff2 (h : (ι → ℝ) → ℝ) (b c x : ι → ℝ) : ℝ :=
  h (x + b + c) - h (x + b) - h (x + c) + h x

/-- The local difference norm of order two: the first difference in any direction `b` moves by
    at most `C ‖b‖ |t|` when one coordinate moves by `t`. -/
def LocalSecondDiffBound (h : (ι → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ b : ι → ℝ, CoordLipschitz (diff1 h b) (C * ‖b‖)

/-- The local difference norm of order three. -/
def LocalThirdDiffBound (h : (ι → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ b c : ι → ℝ, CoordLipschitz (diff2 h b c) (C * ‖b‖ * ‖c‖)

/-- **`LDN1` (`abs_sub_le_l1_of_coordLipschitz`).** From one coordinate to a vector: the `ℓ¹`
    size of the step. -/
theorem abs_sub_le_l1_of_coordLipschitz {F : (ι → ℝ) → ℝ} {K : ℝ} (hF : CoordLipschitz F K)
    (x a : ι → ℝ) : |F (x + a) - F x| ≤ K * ∑ i, |a i| := by
  have key : ∀ S : Finset ι, ∀ y : ι → ℝ,
      |F (y + ∑ i ∈ S, Pi.single i (a i)) - F y| ≤ K * ∑ i ∈ S, |a i| := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y
      simp
    | insert i S hi ih =>
      intro y
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add]
      have h1 := abs_le.mp (hF (y + ∑ j ∈ S, Pi.single j (a j)) i (a i))
      have h2 := abs_le.mp (ih y)
      have e : y + (Pi.single i (a i) + ∑ j ∈ S, Pi.single j (a j)) =
          y + ∑ j ∈ S, Pi.single j (a j) + Pi.single i (a i) := by abel
      rw [e, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsum : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  have h := key Finset.univ x
  rwa [hsum] at h

section Interpolation

/-- **`LDN2` (`coordLipschitz_comp_linear`).** Under an interpolation whose columns have `ℓ¹`
    size at most `pc |t|`, the coordinate constant is multiplied by `pc`. -/
theorem coordLipschitz_comp_linear {ιc ιf : Type*} [Fintype ιf] [DecidableEq ιc]
    [DecidableEq ιf] {F : (ιf → ℝ) → ℝ} {K pc : ℝ} (hK : 0 ≤ K)
    (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (hcol : ∀ (P : ιc) (t : ℝ), ∑ p, |I (Pi.single P t) p| ≤ pc * |t|)
    (hF : CoordLipschitz F K) : CoordLipschitz (fun v ↦ F (I v)) (K * pc) := by
  intro v P t
  have h1 := abs_sub_le_l1_of_coordLipschitz hF (I v) (I (Pi.single P t))
  have h2 := mul_le_mul_of_nonneg_left (hcol P t) hK
  simp only [map_add]
  calc |F (I v + I (Pi.single P t)) - F (I v)| ≤ K * ∑ p, |I (Pi.single P t) p| := h1
    _ ≤ K * (pc * |t|) := h2
    _ = K * pc * |t| := by ring

/-- **`LDN3` (`coordLipschitz_average`).** The same for the mean of `F (I v + ζ)` over a law of
    `ζ` that does not read `v`. -/
theorem coordLipschitz_average {ιc ιf : Type*} [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {F : (ιf → ℝ) → ℝ} {K pc : ℝ} (hK : 0 ≤ K)
    (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (hcol : ∀ (P : ιc) (t : ℝ), ∑ p, |I (Pi.single P t) p| ≤ pc * |t|)
    (γ : Measure (ιf → ℝ)) [IsProbabilityMeasure γ]
    (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ F (y + ζ)) γ)
    (hF : CoordLipschitz F K) :
    CoordLipschitz (fun v ↦ ∫ ζ, F (I v + ζ) ∂γ) (K * pc) := by
  intro v P t
  have hpt : ∀ ζ : ιf → ℝ,
      ‖F (I v + I (Pi.single P t) + ζ) - F (I v + ζ)‖ ≤ K * (pc * |t|) := fun ζ ↦ by
    have h1 := abs_sub_le_l1_of_coordLipschitz hF (I v + ζ) (I (Pi.single P t))
    have e : I v + ζ + I (Pi.single P t) = I v + I (Pi.single P t) + ζ := by abel
    rw [e] at h1
    rw [Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left (hcol P t) hK)
  have h2 := norm_integral_le_of_norm_le_const (μ := γ)
    (f := fun ζ ↦ F (I v + I (Pi.single P t) + ζ) - F (I v + ζ))
    (Filter.Eventually.of_forall hpt)
  rw [integral_sub (hint _) (hint _), Real.norm_eq_abs] at h2
  simp only [map_add]
  calc |∫ ζ, F (I v + I (Pi.single P t) + ζ) ∂γ - ∫ ζ, F (I v + ζ) ∂γ|
      ≤ K * (pc * |t|) * γ.real Set.univ := h2
    _ = K * pc * |t| := by simp; ring

/-- The first difference of `h ∘ I` is the first difference of `h` in the image direction. -/
theorem diff1_comp_linear {ιc ιf : Type*} (h : (ιf → ℝ) → ℝ) (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (b v : ιc → ℝ) : diff1 (fun v ↦ h (I v)) b v = diff1 h (I b) (I v) := by
  simp only [diff1, map_add]

/-- The second difference of `h ∘ I`. -/
theorem diff2_comp_linear {ιc ιf : Type*} (h : (ιf → ℝ) → ℝ) (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (b c v : ιc → ℝ) : diff2 (fun v ↦ h (I v)) b c v = diff2 h (I b) (I c) (I v) := by
  simp only [diff2, map_add]

/-- **`LDN4` (`localSecondDiffBound_comp`).** ORDER TWO UNDER AN INTERPOLATION: the constant is
    multiplied by `pc q`. -/
theorem localSecondDiffBound_comp {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] [DecidableEq ιc]
    [DecidableEq ιf] {h : (ιf → ℝ) → ℝ} {C pc q : ℝ} (hC : 0 ≤ C) (hpc : 0 ≤ pc)
    (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (hcol : ∀ (P : ιc) (t : ℝ), ∑ p, |I (Pi.single P t) p| ≤ pc * |t|)
    (hrow : ∀ b : ιc → ℝ, ‖I b‖ ≤ q * ‖b‖)
    (hh : LocalSecondDiffBound h C) :
    LocalSecondDiffBound (fun v ↦ h (I v)) (pc * q * C) := by
  intro b v P t
  have hK : 0 ≤ C * ‖I b‖ := mul_nonneg hC (norm_nonneg _)
  have h0 : CoordLipschitz (diff1 h (I b)) (C * ‖I b‖) := hh (I b)
  have h1 : |diff1 h (I b) (I (v + Pi.single P t)) - diff1 h (I b) (I v)| ≤
      C * ‖I b‖ * pc * |t| := coordLipschitz_comp_linear hK I hcol h0 v P t
  have h3 : C * ‖I b‖ * pc * |t| ≤ C * (q * ‖b‖) * pc * |t| := by
    have h4 := mul_le_mul_of_nonneg_left (hrow b) hC
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hpc) (abs_nonneg t)
  have e1 := diff1_comp_linear h I b (v + Pi.single P t)
  have e2 := diff1_comp_linear h I b v
  have e3 : C * (q * ‖b‖) * pc * |t| = pc * q * C * ‖b‖ * |t| := by ring
  have h5 : |diff1 h (I b) (I (v + Pi.single P t)) - diff1 h (I b) (I v)| ≤
      pc * q * C * ‖b‖ * |t| := (h1.trans h3).trans (le_of_eq e3)
  have h6 : |diff1 (fun v ↦ h (I v)) b (v + Pi.single P t) - diff1 (fun v ↦ h (I v)) b v| ≤
      pc * q * C * ‖b‖ * |t| := by
    rw [e1, e2]
    exact h5
  exact h6

/-- **`LDN6` (`localThirdDiffBound_comp`).** ORDER THREE UNDER AN INTERPOLATION: the constant is
    multiplied by `pc q²`. -/
theorem localThirdDiffBound_comp {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] [DecidableEq ιc]
    [DecidableEq ιf] {h : (ιf → ℝ) → ℝ} {C pc q : ℝ} (hC : 0 ≤ C) (hpc : 0 ≤ pc)
    (hq : 0 ≤ q) (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (hcol : ∀ (P : ιc) (t : ℝ), ∑ p, |I (Pi.single P t) p| ≤ pc * |t|)
    (hrow : ∀ b : ιc → ℝ, ‖I b‖ ≤ q * ‖b‖)
    (hh : LocalThirdDiffBound h C) :
    LocalThirdDiffBound (fun v ↦ h (I v)) (pc * q ^ 2 * C) := by
  intro b c v P t
  have hK : 0 ≤ C * ‖I b‖ * ‖I c‖ :=
    mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
  have h0 : CoordLipschitz (diff2 h (I b) (I c)) (C * ‖I b‖ * ‖I c‖) := hh (I b) (I c)
  have h1 : |diff2 h (I b) (I c) (I (v + Pi.single P t)) - diff2 h (I b) (I c) (I v)| ≤
      C * ‖I b‖ * ‖I c‖ * pc * |t| := coordLipschitz_comp_linear hK I hcol h0 v P t
  have h4 : ‖I b‖ * ‖I c‖ ≤ (q * ‖b‖) * (q * ‖c‖) :=
    mul_le_mul (hrow b) (hrow c) (norm_nonneg _) (mul_nonneg hq (norm_nonneg _))
  have h3 : C * ‖I b‖ * ‖I c‖ * pc * |t| ≤ C * ((q * ‖b‖) * (q * ‖c‖)) * pc * |t| := by
    have h5 := mul_le_mul_of_nonneg_left h4 hC
    have h6 : C * ‖I b‖ * ‖I c‖ = C * (‖I b‖ * ‖I c‖) := by ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hpc) (abs_nonneg t)
  have e1 := diff2_comp_linear h I b c (v + Pi.single P t)
  have e2 := diff2_comp_linear h I b c v
  have e3 : C * ((q * ‖b‖) * (q * ‖c‖)) * pc * |t| =
      pc * q ^ 2 * C * ‖b‖ * ‖c‖ * |t| := by ring
  have h7 : |diff2 h (I b) (I c) (I (v + Pi.single P t)) - diff2 h (I b) (I c) (I v)| ≤
      pc * q ^ 2 * C * ‖b‖ * ‖c‖ * |t| := (h1.trans h3).trans (le_of_eq e3)
  have h8 : |diff2 (fun v ↦ h (I v)) b c (v + Pi.single P t) -
      diff2 (fun v ↦ h (I v)) b c v| ≤ pc * q ^ 2 * C * ‖b‖ * ‖c‖ * |t| := by
    rw [e1, e2]
    exact h7
  exact h8

/-- A translate of an integrable translate family is integrable. -/
theorem integrable_translate {ιf : Type*} {h : (ιf → ℝ) → ℝ} (γ : Measure (ιf → ℝ))
    (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ h (y + ζ)) γ) (y w : ιf → ℝ) :
    Integrable (fun ζ ↦ h (y + ζ + w)) γ := by
  have e : (fun ζ : ιf → ℝ ↦ h (y + ζ + w)) = fun ζ ↦ h (y + w + ζ) := by
    funext ζ
    congr 1
    abel
  rw [e]
  exact hint (y + w)

/-- The first difference of a function with integrable translates has integrable translates. -/
theorem integrable_diff1 {ιf : Type*} {h : (ιf → ℝ) → ℝ} (γ : Measure (ιf → ℝ))
    (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ h (y + ζ)) γ) (w y : ιf → ℝ) :
    Integrable (fun ζ ↦ diff1 h w (y + ζ)) γ := by
  have i1 : Integrable (fun ζ ↦ h (y + ζ + w)) γ := integrable_translate γ hint y w
  have i2 : Integrable (fun ζ ↦ h (y + ζ)) γ := hint y
  have e : (fun ζ : ιf → ℝ ↦ diff1 h w (y + ζ)) = fun ζ ↦ h (y + ζ + w) - h (y + ζ) := rfl
  rw [e]
  exact i1.sub i2

/-- The second difference of a function with integrable translates has integrable
    translates. -/
theorem integrable_diff2 {ιf : Type*} {h : (ιf → ℝ) → ℝ} (γ : Measure (ιf → ℝ))
    (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ h (y + ζ)) γ) (w w' y : ιf → ℝ) :
    Integrable (fun ζ ↦ diff2 h w w' (y + ζ)) γ := by
  have i1 : Integrable (fun ζ ↦ h (y + ζ + w + w')) γ := by
    have e : (fun ζ : ιf → ℝ ↦ h (y + ζ + w + w')) = fun ζ ↦ h (y + ζ + (w + w')) := by
      funext ζ
      congr 1
      abel
    rw [e]
    exact integrable_translate γ hint y (w + w')
  have i2 : Integrable (fun ζ ↦ h (y + ζ + w)) γ := integrable_translate γ hint y w
  have i3 : Integrable (fun ζ ↦ h (y + ζ + w')) γ := integrable_translate γ hint y w'
  have i4 : Integrable (fun ζ ↦ h (y + ζ)) γ := hint y
  have e : (fun ζ : ιf → ℝ ↦ diff2 h w w' (y + ζ)) =
      fun ζ ↦ h (y + ζ + w + w') - h (y + ζ + w) - h (y + ζ + w') + h (y + ζ) := rfl
  rw [e]
  exact ((i1.sub i2).sub i3).add i4

/-- The first difference of the mean over a rigid law is the mean of the first difference. -/
theorem diff1_average {ιc ιf : Type*} (h : (ιf → ℝ) → ℝ) (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (γ : Measure (ιf → ℝ)) (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ h (y + ζ)) γ)
    (b w : ιc → ℝ) :
    diff1 (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) b w = ∫ ζ, diff1 h (I b) (I w + ζ) ∂γ := by
  have e : (fun ζ : ιf → ℝ ↦ diff1 h (I b) (I w + ζ)) =
      fun ζ ↦ h (I w + I b + ζ) - h (I w + ζ) := by
    funext ζ
    simp only [diff1]
    congr 2
    abel
  have s1 : ∫ ζ, (h (I w + I b + ζ) - h (I w + ζ)) ∂γ =
      ∫ ζ, h (I w + I b + ζ) ∂γ - ∫ ζ, h (I w + ζ) ∂γ := integral_sub (hint _) (hint _)
  rw [e, s1]
  simp only [diff1, map_add]

/-- The second difference of the mean over a rigid law is the mean of the second difference. -/
theorem diff2_average {ιc ιf : Type*} (h : (ιf → ℝ) → ℝ) (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (γ : Measure (ιf → ℝ)) (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ h (y + ζ)) γ)
    (b c w : ιc → ℝ) :
    diff2 (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) b c w = ∫ ζ, diff2 h (I b) (I c) (I w + ζ) ∂γ := by
  have e : (fun ζ : ιf → ℝ ↦ diff2 h (I b) (I c) (I w + ζ)) =
      fun ζ ↦ h (I w + I b + I c + ζ) - h (I w + I b + ζ) - h (I w + I c + ζ) +
        h (I w + ζ) := by
    funext ζ
    simp only [diff2]
    have e1 : I w + ζ + I b + I c = I w + I b + I c + ζ := by abel
    have e2 : I w + ζ + I b = I w + I b + ζ := by abel
    have e3 : I w + ζ + I c = I w + I c + ζ := by abel
    rw [e1, e2, e3]
  have i1 := hint (I w + I b + I c)
  have i2 := hint (I w + I b)
  have i3 := hint (I w + I c)
  have i4 := hint (I w)
  have i12 : Integrable (fun ζ ↦ h (I w + I b + I c + ζ) - h (I w + I b + ζ)) γ := i1.sub i2
  have i123 : Integrable
      (fun ζ ↦ h (I w + I b + I c + ζ) - h (I w + I b + ζ) - h (I w + I c + ζ)) γ := i12.sub i3
  have s1 : ∫ ζ, (h (I w + I b + I c + ζ) - h (I w + I b + ζ) - h (I w + I c + ζ) +
        h (I w + ζ)) ∂γ =
      ∫ ζ, (h (I w + I b + I c + ζ) - h (I w + I b + ζ) - h (I w + I c + ζ)) ∂γ +
        ∫ ζ, h (I w + ζ) ∂γ := integral_add i123 i4
  have s2 : ∫ ζ, (h (I w + I b + I c + ζ) - h (I w + I b + ζ) - h (I w + I c + ζ)) ∂γ =
      ∫ ζ, (h (I w + I b + I c + ζ) - h (I w + I b + ζ)) ∂γ - ∫ ζ, h (I w + I c + ζ) ∂γ :=
    integral_sub i12 i3
  have s3 : ∫ ζ, (h (I w + I b + I c + ζ) - h (I w + I b + ζ)) ∂γ =
      ∫ ζ, h (I w + I b + I c + ζ) ∂γ - ∫ ζ, h (I w + I b + ζ) ∂γ := integral_sub i1 i2
  rw [e, s1, s2, s3]
  simp only [diff2, map_add]

/-- **`LDN5` (`localSecondDiffBound_average`).** ORDER TWO UNDER A RIGID RUNG: the mean of
    `h (I v + ζ)` over a law of `ζ` that does not read `v` has the constant `pc q C`. -/
theorem localSecondDiffBound_average {ιc ιf : Type*} [Fintype ιc] [Fintype ιf]
    [DecidableEq ιc] [DecidableEq ιf] {h : (ιf → ℝ) → ℝ} {C pc q : ℝ} (hC : 0 ≤ C)
    (hpc : 0 ≤ pc) (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (hcol : ∀ (P : ιc) (t : ℝ), ∑ p, |I (Pi.single P t) p| ≤ pc * |t|)
    (hrow : ∀ b : ιc → ℝ, ‖I b‖ ≤ q * ‖b‖)
    (γ : Measure (ιf → ℝ)) [IsProbabilityMeasure γ]
    (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ h (y + ζ)) γ)
    (hh : LocalSecondDiffBound h C) :
    LocalSecondDiffBound (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) (pc * q * C) := by
  intro b v P t
  have hK : 0 ≤ C * ‖I b‖ := mul_nonneg hC (norm_nonneg _)
  have hintF : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ diff1 h (I b) (y + ζ)) γ :=
    integrable_diff1 γ hint (I b)
  have h0 : CoordLipschitz (diff1 h (I b)) (C * ‖I b‖) := hh (I b)
  have h1 : |∫ ζ, diff1 h (I b) (I (v + Pi.single P t) + ζ) ∂γ -
      ∫ ζ, diff1 h (I b) (I v + ζ) ∂γ| ≤ C * ‖I b‖ * pc * |t| :=
    coordLipschitz_average hK I hcol γ hintF h0 v P t
  have h3 : C * ‖I b‖ * pc * |t| ≤ C * (q * ‖b‖) * pc * |t| := by
    have h4 := mul_le_mul_of_nonneg_left (hrow b) hC
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hpc) (abs_nonneg t)
  have e1 := diff1_average h I γ hint b (v + Pi.single P t)
  have e2 := diff1_average h I γ hint b v
  have e3 : C * (q * ‖b‖) * pc * |t| = pc * q * C * ‖b‖ * |t| := by ring
  have h5 : |∫ ζ, diff1 h (I b) (I (v + Pi.single P t) + ζ) ∂γ -
      ∫ ζ, diff1 h (I b) (I v + ζ) ∂γ| ≤ pc * q * C * ‖b‖ * |t| :=
    (h1.trans h3).trans (le_of_eq e3)
  have h6 : |diff1 (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) b (v + Pi.single P t) -
      diff1 (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) b v| ≤ pc * q * C * ‖b‖ * |t| := by
    rw [e1, e2]
    exact h5
  exact h6

/-- **`LDN7` (`localThirdDiffBound_average`).** ORDER THREE UNDER A RIGID RUNG: the constant is
    multiplied by `pc q²`. -/
theorem localThirdDiffBound_average {ιc ιf : Type*} [Fintype ιc] [Fintype ιf]
    [DecidableEq ιc] [DecidableEq ιf] {h : (ιf → ℝ) → ℝ} {C pc q : ℝ} (hC : 0 ≤ C)
    (hpc : 0 ≤ pc) (hq : 0 ≤ q) (I : (ιc → ℝ) →ₗ[ℝ] (ιf → ℝ))
    (hcol : ∀ (P : ιc) (t : ℝ), ∑ p, |I (Pi.single P t) p| ≤ pc * |t|)
    (hrow : ∀ b : ιc → ℝ, ‖I b‖ ≤ q * ‖b‖)
    (γ : Measure (ιf → ℝ)) [IsProbabilityMeasure γ]
    (hint : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ h (y + ζ)) γ)
    (hh : LocalThirdDiffBound h C) :
    LocalThirdDiffBound (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) (pc * q ^ 2 * C) := by
  intro b c v P t
  have hK : 0 ≤ C * ‖I b‖ * ‖I c‖ :=
    mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
  have hintF : ∀ y : ιf → ℝ, Integrable (fun ζ ↦ diff2 h (I b) (I c) (y + ζ)) γ :=
    integrable_diff2 γ hint (I b) (I c)
  have h0 : CoordLipschitz (diff2 h (I b) (I c)) (C * ‖I b‖ * ‖I c‖) := hh (I b) (I c)
  have h1 : |∫ ζ, diff2 h (I b) (I c) (I (v + Pi.single P t) + ζ) ∂γ -
      ∫ ζ, diff2 h (I b) (I c) (I v + ζ) ∂γ| ≤ C * ‖I b‖ * ‖I c‖ * pc * |t| :=
    coordLipschitz_average hK I hcol γ hintF h0 v P t
  have h4 : ‖I b‖ * ‖I c‖ ≤ (q * ‖b‖) * (q * ‖c‖) :=
    mul_le_mul (hrow b) (hrow c) (norm_nonneg _) (mul_nonneg hq (norm_nonneg _))
  have h3 : C * ‖I b‖ * ‖I c‖ * pc * |t| ≤ C * ((q * ‖b‖) * (q * ‖c‖)) * pc * |t| := by
    have h5 := mul_le_mul_of_nonneg_left h4 hC
    have h6 : C * ‖I b‖ * ‖I c‖ = C * (‖I b‖ * ‖I c‖) := by ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hpc) (abs_nonneg t)
  have e1 := diff2_average h I γ hint b c (v + Pi.single P t)
  have e2 := diff2_average h I γ hint b c v
  have e3 : C * ((q * ‖b‖) * (q * ‖c‖)) * pc * |t| =
      pc * q ^ 2 * C * ‖b‖ * ‖c‖ * |t| := by ring
  have h7 : |∫ ζ, diff2 h (I b) (I c) (I (v + Pi.single P t) + ζ) ∂γ -
      ∫ ζ, diff2 h (I b) (I c) (I v + ζ) ∂γ| ≤ pc * q ^ 2 * C * ‖b‖ * ‖c‖ * |t| :=
    (h1.trans h3).trans (le_of_eq e3)
  have h8 : |diff2 (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) b c (v + Pi.single P t) -
      diff2 (fun v ↦ ∫ ζ, h (I v + ζ) ∂γ) b c v| ≤ pc * q ^ 2 * C * ‖b‖ * ‖c‖ * |t| := by
    rw [e1, e2]
    exact h7
  exact h8

end Interpolation

/-- **`LDN8` (`localSecondDiffBound_add`).** The second-order constants of a sum add. -/
theorem localSecondDiffBound_add {f g : (ι → ℝ) → ℝ} {C C' : ℝ}
    (hf : LocalSecondDiffBound f C) (hg : LocalSecondDiffBound g C') :
    LocalSecondDiffBound (fun x ↦ f x + g x) (C + C') := by
  intro b x i t
  have h1 := abs_le.mp (hf b x i t)
  have h2 := abs_le.mp (hg b x i t)
  simp only [diff1] at h1 h2 ⊢
  have e : (C + C') * ‖b‖ * |t| = C * ‖b‖ * |t| + C' * ‖b‖ * |t| := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`LDN9` (`abs_sub_le_of_localSecondDiffBound_even`).** THE RESPONSE TO ONE COORDINATE IS
    QUADRATIC: an even function with the second-order constant `C` moves by at most
    `C |t| (‖x‖ + |t| / 2)` when one coordinate moves by `t`. -/
theorem abs_sub_le_of_localSecondDiffBound_even {h : (ι → ℝ) → ℝ} {C : ℝ}
    (hh : LocalSecondDiffBound h C) (heven : ∀ x, h (-x) = h x) (x : ι → ℝ) (i : ι) (t : ℝ) :
    |h (x + Pi.single i t) - h x| ≤ C * |t| * (‖x‖ + |t| / 2) := by
  have hA := abs_le.mp (hh x 0 i t)
  have hB := abs_le.mp (hh (Pi.single i t) (-Pi.single i t) i t)
  simp only [diff1, zero_add, neg_add_cancel] at hA hB
  have hev : h (-Pi.single i t) = h (Pi.single i t) := heven _
  rw [hev] at hB
  have hn : ‖(Pi.single i t : ι → ℝ)‖ = |t| := by
    rw [Pi.norm_single, Real.norm_eq_abs]
  rw [hn] at hB
  have e : x + Pi.single i t = Pi.single i t + x := add_comm _ _
  rw [e]
  have e2 : C * |t| * (‖x‖ + |t| / 2) = C * ‖x‖ * |t| + C * |t| * |t| / 2 := by ring
  rw [e2, abs_le]
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

/-- **`LDN10` (`le_add_mul_of_step`).** A constant that grows by at most `c` per rung grows at
    most linearly in the depth. -/
theorem le_add_mul_of_step {C : ℕ → ℝ} {c : ℝ} (hstep : ∀ k, C (k + 1) ≤ C k + c) :
    ∀ k : ℕ, C k ≤ C 0 + (k : ℝ) * c := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep k
    push_cast
    linarith

section Coupled

/-- **`LDN13` (`abs_sub_le_of_localSecondDiffBound_even_vec`).** THE QUADRATIC RESPONSE ALONG A
    VECTOR: an even function with the second-order constant `C` moves along `d` by at most
    `C ‖y + d / 2‖ ∑ |d i|`. -/
theorem abs_sub_le_of_localSecondDiffBound_even_vec {h : (ι → ℝ) → ℝ} {C : ℝ}
    (hh : LocalSecondDiffBound h C) (heven : ∀ x, h (-x) = h x) (y d : ι → ℝ) :
    |h (y + d) - h y| ≤ C * ‖y + (1 / 2 : ℝ) • d‖ * ∑ i, |d i| := by
  have hA := abs_sub_le_l1_of_coordLipschitz (hh (y + (1 / 2 : ℝ) • d)) (-((1 / 2 : ℝ) • d)) d
  have e1 : -((1 / 2 : ℝ) • d) + d + (y + (1 / 2 : ℝ) • d) = y + d := by
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : -((1 / 2 : ℝ) • d) + d = (1 / 2 : ℝ) • d := by
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e3 : -((1 / 2 : ℝ) • d) + (y + (1 / 2 : ℝ) • d) = y := by
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx1 : diff1 h (y + (1 / 2 : ℝ) • d) (-((1 / 2 : ℝ) • d) + d) =
      h (y + d) - h ((1 / 2 : ℝ) • d) := by
    change h (-((1 / 2 : ℝ) • d) + d + (y + (1 / 2 : ℝ) • d)) - h (-((1 / 2 : ℝ) • d) + d) = _
    rw [e1, e2]
  have hx0 : diff1 h (y + (1 / 2 : ℝ) • d) (-((1 / 2 : ℝ) • d)) =
      h y - h ((1 / 2 : ℝ) • d) := by
    change h (-((1 / 2 : ℝ) • d) + (y + (1 / 2 : ℝ) • d)) - h (-((1 / 2 : ℝ) • d)) = _
    rw [e3, heven]
  rw [hx1, hx0] at hA
  have e4 : h (y + d) - h ((1 / 2 : ℝ) • d) - (h y - h ((1 / 2 : ℝ) • d)) =
      h (y + d) - h y := by ring
  rwa [e4] at hA

/-- The cost of four fine fields that stand over the four corners `v`, `v + b`, `v + e`,
    `v + e + b` of a coarse parallelogram: the size of the first side times the `ℓ¹` size of
    the second, and the defect of the fine parallelogram weighted by the size of the field. -/
def couplingCost (x₀₀ x₁₀ x₀₁ x₁₁ : ι → ℝ) : ℝ :=
  ‖x₁₀ - x₀₀‖ * ∑ i, |(x₀₁ - x₀₀) i| +
    ‖x₁₁ - (1 / 2 : ℝ) • (x₁₁ - x₁₀ - x₀₁ + x₀₀)‖ * ∑ i, |(x₁₁ - x₁₀ - x₀₁ + x₀₀) i|

omit [DecidableEq ι] in
/-- A fine parallelogram has the cost of its two sides alone. -/
theorem couplingCost_parallelogram (x β ε : ι → ℝ) :
    couplingCost x (x + β) (x + ε) (x + ε + β) = ‖β‖ * ∑ i, |ε i| := by
  unfold couplingCost
  have e1 : x + β - x = β := by abel
  have e2 : x + ε - x = ε := by abel
  have e3 : x + ε + β - (x + β) - (x + ε) + x = 0 := by abel
  rw [e1, e2, e3]
  simp

/-- **`LDN14` (`abs_four_point_le_couplingCost`).** THE FOUR-POINT BOUND: for an even function
    with the second-order constant `C`, the second difference over ANY four fields is at most
    `C` times their cost. -/
theorem abs_four_point_le_couplingCost {h : (ι → ℝ) → ℝ} {C : ℝ}
    (hh : LocalSecondDiffBound h C) (heven : ∀ x, h (-x) = h x) (x₀₀ x₁₀ x₀₁ x₁₁ : ι → ℝ) :
    |h x₁₁ - h x₁₀ - h x₀₁ + h x₀₀| ≤ C * couplingCost x₀₀ x₁₀ x₀₁ x₁₁ := by
  have h1 := abs_sub_le_l1_of_coordLipschitz (hh (x₁₀ - x₀₀)) x₀₀ (x₀₁ - x₀₀)
  have h2 := abs_sub_le_of_localSecondDiffBound_even_vec hh heven
    (x₁₀ + x₀₁ - x₀₀) (x₁₁ - x₁₀ - x₀₁ + x₀₀)
  have e1 : x₀₀ + (x₀₁ - x₀₀) = x₀₁ := by abel
  have e2 : x₀₁ + (x₁₀ - x₀₀) = x₁₀ + x₀₁ - x₀₀ := by abel
  have e3 : x₀₀ + (x₁₀ - x₀₀) = x₁₀ := by abel
  have e4 : x₁₀ + x₀₁ - x₀₀ + (x₁₁ - x₁₀ - x₀₁ + x₀₀) = x₁₁ := by abel
  have e5 : x₁₀ + x₀₁ - x₀₀ + (1 / 2 : ℝ) • (x₁₁ - x₁₀ - x₀₁ + x₀₀) =
      x₁₁ - (1 / 2 : ℝ) • (x₁₁ - x₁₀ - x₀₁ + x₀₀) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd1 : diff1 h (x₁₀ - x₀₀) (x₀₀ + (x₀₁ - x₀₀)) = h (x₁₀ + x₀₁ - x₀₀) - h x₀₁ := by
    change h (x₀₀ + (x₀₁ - x₀₀) + (x₁₀ - x₀₀)) - h (x₀₀ + (x₀₁ - x₀₀)) = _
    rw [e1, e2]
  have hd0 : diff1 h (x₁₀ - x₀₀) x₀₀ = h x₁₀ - h x₀₀ := by
    change h (x₀₀ + (x₁₀ - x₀₀)) - h x₀₀ = _
    rw [e3]
  rw [hd1, hd0] at h1
  rw [e4, e5] at h2
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  unfold couplingCost
  have e6 : C * (‖x₁₀ - x₀₀‖ * ∑ i, |(x₀₁ - x₀₀) i| +
      ‖x₁₁ - (1 / 2 : ℝ) • (x₁₁ - x₁₀ - x₀₁ + x₀₀)‖ * ∑ i, |(x₁₁ - x₁₀ - x₀₁ + x₀₀) i|) =
      C * ‖x₁₀ - x₀₀‖ * ∑ i, |(x₀₁ - x₀₀) i| +
      C * ‖x₁₁ - (1 / 2 : ℝ) • (x₁₁ - x₁₀ - x₀₁ + x₀₀)‖ *
        ∑ i, |(x₁₁ - x₁₀ - x₀₁ + x₀₀) i| := by ring
  rw [e6, abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- **`LDN15` (`localSecondDiffBound_coupled`).** ORDER TWO UNDER A COUPLED RUNG. The fine field
    over the coarse field `v` is `X v ω`, with one law of `ω` for every `v`; the rung need not be
    rigid. If the mean cost of the four fine fields over every coarse parallelogram with one
    side `b` and the other a step `t` in one coordinate is at most `M ‖b‖ |t|`, the mean of an
    even `h` with the second-order constant `C` has the second-order constant `C M`. -/
theorem localSecondDiffBound_coupled {ιc ιf Ω : Type*} [Fintype ιc] [Fintype ιf]
    [DecidableEq ιc] [DecidableEq ιf] [MeasurableSpace Ω] (μ : Measure Ω)
    {h : (ιf → ℝ) → ℝ} {C M : ℝ} (hC : 0 ≤ C)
    (hh : LocalSecondDiffBound h C) (heven : ∀ x, h (-x) = h x)
    (X : (ιc → ℝ) → Ω → (ιf → ℝ))
    (hint : ∀ v, Integrable (fun ω ↦ h (X v ω)) μ)
    (hcost : ∀ (v b : ιc → ℝ) (P : ιc) (t : ℝ),
      Integrable (fun ω ↦ couplingCost (X v ω) (X (v + b) ω) (X (v + Pi.single P t) ω)
        (X (v + Pi.single P t + b) ω)) μ ∧
      ∫ ω, couplingCost (X v ω) (X (v + b) ω) (X (v + Pi.single P t) ω)
        (X (v + Pi.single P t + b) ω) ∂μ ≤ M * ‖b‖ * |t|) :
    LocalSecondDiffBound (fun v ↦ ∫ ω, h (X v ω) ∂μ) (C * M) := by
  intro b v P t
  obtain ⟨hci, hcb⟩ := hcost v b P t
  have i1 := hint (v + Pi.single P t + b)
  have i2 := hint (v + b)
  have i3 := hint (v + Pi.single P t)
  have i4 := hint v
  have i12 : Integrable (fun ω ↦ h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω)) μ :=
    i1.sub i2
  have i123 : Integrable (fun ω ↦ h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω) -
      h (X (v + Pi.single P t) ω)) μ := i12.sub i3
  have s1 : ∫ ω, (h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω) -
      h (X (v + Pi.single P t) ω) + h (X v ω)) ∂μ =
      ∫ ω, (h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω) -
        h (X (v + Pi.single P t) ω)) ∂μ + ∫ ω, h (X v ω) ∂μ := integral_add i123 i4
  have s2 : ∫ ω, (h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω) -
      h (X (v + Pi.single P t) ω)) ∂μ =
      ∫ ω, (h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω)) ∂μ -
        ∫ ω, h (X (v + Pi.single P t) ω) ∂μ := integral_sub i12 i3
  have s3 : ∫ ω, (h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω)) ∂μ =
      ∫ ω, h (X (v + Pi.single P t + b) ω) ∂μ - ∫ ω, h (X (v + b) ω) ∂μ :=
    integral_sub i1 i2
  have hq : (∫ ω, h (X (v + Pi.single P t + b) ω) ∂μ - ∫ ω, h (X (v + Pi.single P t) ω) ∂μ) -
      (∫ ω, h (X (v + b) ω) ∂μ - ∫ ω, h (X v ω) ∂μ) =
      ∫ ω, (h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω) -
        h (X (v + Pi.single P t) ω) + h (X v ω)) ∂μ := by
    rw [s1, s2, s3]
    ring
  have hpt : ∀ ω, ‖h (X (v + Pi.single P t + b) ω) - h (X (v + b) ω) -
      h (X (v + Pi.single P t) ω) + h (X v ω)‖ ≤
      C * couplingCost (X v ω) (X (v + b) ω) (X (v + Pi.single P t) ω)
        (X (v + Pi.single P t + b) ω) := fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_four_point_le_couplingCost hh heven _ _ _ _
  have h1 := norm_integral_le_of_norm_le (hci.const_mul C) (Filter.Eventually.of_forall hpt)
  rw [Real.norm_eq_abs, integral_const_mul] at h1
  have h2 : C * ∫ ω, couplingCost (X v ω) (X (v + b) ω) (X (v + Pi.single P t) ω)
      (X (v + Pi.single P t + b) ω) ∂μ ≤ C * (M * ‖b‖ * |t|) :=
    mul_le_mul_of_nonneg_left hcb hC
  have e1 : diff1 (fun v ↦ ∫ ω, h (X v ω) ∂μ) b (v + Pi.single P t) =
      ∫ ω, h (X (v + Pi.single P t + b) ω) ∂μ - ∫ ω, h (X (v + Pi.single P t) ω) ∂μ := rfl
  have e2 : diff1 (fun v ↦ ∫ ω, h (X v ω) ∂μ) b v =
      ∫ ω, h (X (v + b) ω) ∂μ - ∫ ω, h (X v ω) ∂μ := rfl
  have h3 : |diff1 (fun v ↦ ∫ ω, h (X v ω) ∂μ) b (v + Pi.single P t) -
      diff1 (fun v ↦ ∫ ω, h (X v ω) ∂μ) b v| ≤ C * M * ‖b‖ * |t| := by
    rw [e1, e2, hq]
    linarith [h1, h2]
  exact h3

/-- The mean of an even function under a parametrization that is symmetric in law is even. -/
theorem even_of_coupled {ιc ιf Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {h : (ιf → ℝ) → ℝ} (heven : ∀ x, h (-x) = h x) (X : (ιc → ℝ) → Ω → (ιf → ℝ))
    (hsym : ∀ v, ∫ ω, h (X (-v) ω) ∂μ = ∫ ω, h (-(X v ω)) ∂μ) (v : ιc → ℝ) :
    ∫ ω, h (X (-v) ω) ∂μ = ∫ ω, h (X v ω) ∂μ := by
  rw [hsym v]
  simp only [heven]

/-- **`LDN16` (`prod_le_exp_sum_sub_one`).** A product of nonnegative factors is at most the
    exponential of the sum of their excesses over one. -/
theorem prod_le_exp_sum_sub_one {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (k : ℕ) :
    ∏ j ∈ Finset.range k, M j ≤ Real.exp (∑ j ∈ Finset.range k, (M j - 1)) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ ↦ hM j) fun j _ ↦ ?_
  have h := Real.add_one_le_exp (M j - 1)
  linarith

/-- **`LDN17` (`localSecondDiffBound_tower`).** THE LADDER. A tower of coupled rungs, the level
    `k + 1` being the mean of the level `k` over the fine fields `X k v ω`: if the rung `k` has
    the mean cost `M k` and the parametrizations are symmetric in law, an even bottom function
    with the second-order constant `C₀` has at the level `k` the second-order constant
    `C₀ ∏_{j < k} M j`, and stays even. -/
theorem localSecondDiffBound_tower {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, (ι (k + 1) → ℝ) → Ω k → (ι k → ℝ)) (Pb : ∀ k, (ι k → ℝ) → ℝ) (M : ℕ → ℝ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hM : ∀ k, 0 ≤ M k)
    (h0 : LocalSecondDiffBound (Pb 0) C₀) (heven0 : ∀ x, Pb 0 (-x) = Pb 0 x)
    (hrec : ∀ k v, Pb (k + 1) v = ∫ ω, Pb k (X k v ω) ∂(μ k))
    (hint : ∀ k v, Integrable (fun ω ↦ Pb k (X k v ω)) (μ k))
    (hsym : ∀ k v, ∫ ω, Pb k (X k (-v) ω) ∂(μ k) = ∫ ω, Pb k (-(X k v ω)) ∂(μ k))
    (hcost : ∀ k (v b : ι (k + 1) → ℝ) (P : ι (k + 1)) (t : ℝ),
      Integrable (fun ω ↦ couplingCost (X k v ω) (X k (v + b) ω) (X k (v + Pi.single P t) ω)
        (X k (v + Pi.single P t + b) ω)) (μ k) ∧
      ∫ ω, couplingCost (X k v ω) (X k (v + b) ω) (X k (v + Pi.single P t) ω)
        (X k (v + Pi.single P t + b) ω) ∂(μ k) ≤ M k * ‖b‖ * |t|) :
    ∀ k, LocalSecondDiffBound (Pb k) (C₀ * ∏ j ∈ Finset.range k, M j) ∧
      ∀ x, Pb k (-x) = Pb k x := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, heven0⟩
    rw [Finset.prod_range_zero, mul_one]
    exact h0
  | succ k ih =>
    have hCk : 0 ≤ C₀ * ∏ j ∈ Finset.range k, M j :=
      mul_nonneg hC₀ (Finset.prod_nonneg fun j _ ↦ hM j)
    have hstep := localSecondDiffBound_coupled (μ k) hCk ih.1 ih.2 (X k) (hint k) (hcost k)
    have e : Pb (k + 1) = fun v ↦ ∫ ω, Pb k (X k v ω) ∂(μ k) := funext (hrec k)
    have ec : C₀ * ∏ j ∈ Finset.range (k + 1), M j =
        (C₀ * ∏ j ∈ Finset.range k, M j) * M k := by
      rw [Finset.prod_range_succ, mul_assoc]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [e, ec]
      exact hstep
    · rw [hrec k (-x), hrec k x]
      exact even_of_coupled (μ k) ih.2 (X k) (hsym k) x

/-- **`LDN18` (`abs_tower_response_le`).** THE RESPONSE OF THE LEVEL `k` TO ONE COORDINATE:
    at most `C₀ exp (∑_{j < k} (M j - 1)) |t| (‖x‖ + |t| / 2)`. Rungs whose costs exceed one by
    a summable amount give a response bounded at every depth. -/
theorem abs_tower_response_le {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
    (X : ∀ k, (ι (k + 1) → ℝ) → Ω k → (ι k → ℝ)) (Pb : ∀ k, (ι k → ℝ) → ℝ) (M : ℕ → ℝ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hM : ∀ k, 0 ≤ M k)
    (h0 : LocalSecondDiffBound (Pb 0) C₀) (heven0 : ∀ x, Pb 0 (-x) = Pb 0 x)
    (hrec : ∀ k v, Pb (k + 1) v = ∫ ω, Pb k (X k v ω) ∂(μ k))
    (hint : ∀ k v, Integrable (fun ω ↦ Pb k (X k v ω)) (μ k))
    (hsym : ∀ k v, ∫ ω, Pb k (X k (-v) ω) ∂(μ k) = ∫ ω, Pb k (-(X k v ω)) ∂(μ k))
    (hcost : ∀ k (v b : ι (k + 1) → ℝ) (P : ι (k + 1)) (t : ℝ),
      Integrable (fun ω ↦ couplingCost (X k v ω) (X k (v + b) ω) (X k (v + Pi.single P t) ω)
        (X k (v + Pi.single P t + b) ω)) (μ k) ∧
      ∫ ω, couplingCost (X k v ω) (X k (v + b) ω) (X k (v + Pi.single P t) ω)
        (X k (v + Pi.single P t + b) ω) ∂(μ k) ≤ M k * ‖b‖ * |t|)
    (k : ℕ) (x : ι k → ℝ) (i : ι k) (t : ℝ) :
    |Pb k (x + Pi.single i t) - Pb k x| ≤
      C₀ * Real.exp (∑ j ∈ Finset.range k, (M j - 1)) * |t| * (‖x‖ + |t| / 2) := by
  obtain ⟨hk, hev⟩ := localSecondDiffBound_tower μ X Pb M hC₀ hM h0 heven0 hrec hint hsym hcost k
  have h1 := abs_sub_le_of_localSecondDiffBound_even hk hev x i t
  have h2 := prod_le_exp_sum_sub_one hM k
  have h3 : 0 ≤ |t| * (‖x‖ + |t| / 2) :=
    mul_nonneg (abs_nonneg t) (add_nonneg (norm_nonneg x) (by positivity))
  have h4 : C₀ * ∏ j ∈ Finset.range k, M j ≤
      C₀ * Real.exp (∑ j ∈ Finset.range k, (M j - 1)) := mul_le_mul_of_nonneg_left h2 hC₀
  have h5 := mul_le_mul_of_nonneg_right h4 h3
  have e1 : (C₀ * ∏ j ∈ Finset.range k, M j) * |t| * (‖x‖ + |t| / 2) =
      (C₀ * ∏ j ∈ Finset.range k, M j) * (|t| * (‖x‖ + |t| / 2)) := by ring
  have e2 : C₀ * Real.exp (∑ j ∈ Finset.range k, (M j - 1)) * |t| * (‖x‖ + |t| / 2) =
      C₀ * Real.exp (∑ j ∈ Finset.range k, (M j - 1)) * (|t| * (‖x‖ + |t| / 2)) := by ring
  rw [e2]
  rw [e1] at h1
  exact h1.trans h5

end Coupled

section EvenSpread

variable {ιc : Type*} [Fintype ιc]

/-- **`LDN11` (`evenSpread`).** The even spreading: each coarse coordinate is spread over sixteen
    fine coordinates at a quarter each. -/
def evenSpread : (ιc → ℝ) →ₗ[ℝ] (ιc × Fin 16 → ℝ) where
  toFun v := fun pj ↦ v pj.1 / 4
  map_add' v w := by
    funext pj
    simp only [Pi.add_apply]
    ring
  map_smul' r v := by
    funext pj
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem evenSpread_col [DecidableEq ιc] (P : ιc) (t : ℝ) :
    ∑ p, |(evenSpread (ιc := ιc)) (Pi.single P t) p| ≤ 4 * |t| := by
  have h1 : ∀ pj : ιc × Fin 16, |(evenSpread (ιc := ιc)) (Pi.single P t) pj| =
      |(Pi.single P t : ιc → ℝ) pj.1| / 4 := fun pj ↦ by
    change |(Pi.single P t : ιc → ℝ) pj.1 / 4| = _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [Finset.sum_congr rfl fun pj _ ↦ h1 pj, Fintype.sum_prod_type]
  have h2 : ∀ P' : ιc, ∑ _j : Fin 16, |(Pi.single P t : ιc → ℝ) P'| / 4 =
      4 * |(Pi.single P t : ιc → ℝ) P'| := fun P' ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun P' _ ↦ h2 P', ← Finset.mul_sum]
  have h3 : ∑ P' : ιc, |(Pi.single P t : ιc → ℝ) P'| = |t| := by
    rw [Finset.sum_eq_single P]
    · rw [Pi.single_eq_same]
    · intro P' _ hne
      rw [Pi.single_eq_of_ne hne, abs_zero]
    · intro hP
      exact absurd (Finset.mem_univ P) hP
  rw [h3]

theorem evenSpread_row (b : ιc → ℝ) : ‖(evenSpread (ιc := ιc)) b‖ ≤ 1 / 4 * ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun pj ↦ ?_
  change ‖b pj.1 / 4‖ ≤ 1 / 4 * ‖b‖
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h := norm_le_pi_norm b pj.1
  rw [Real.norm_eq_abs] at h
  linarith

/-- **`LDN12` (`localSecondDiffBound_evenSpread`).** Under the even spreading the second-order
    constant is unchanged: `4 · (1/4) = 1`. -/
theorem localSecondDiffBound_evenSpread [DecidableEq ιc] {h : (ιc × Fin 16 → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hh : LocalSecondDiffBound h C) :
    LocalSecondDiffBound (fun v ↦ h ((evenSpread (ιc := ιc)) v)) C := by
  have h1 := localSecondDiffBound_comp (pc := 4) (q := 1 / 4) hC (by norm_num)
    (evenSpread (ιc := ιc)) evenSpread_col evenSpread_row hh
  have e : (4 : ℝ) * (1 / 4) * C = C := by ring
  rwa [e] at h1

/-- **`LDN12` (`localThirdDiffBound_evenSpread`).** Under the even spreading the third-order
    constant is divided by four: `4 · (1/4)² = 1/4`. -/
theorem localThirdDiffBound_evenSpread [DecidableEq ιc] {h : (ιc × Fin 16 → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hh : LocalThirdDiffBound h C) :
    LocalThirdDiffBound (fun v ↦ h ((evenSpread (ιc := ιc)) v)) (C / 4) := by
  have h1 := localThirdDiffBound_comp (pc := 4) (q := 1 / 4) hC (by norm_num) (by norm_num)
    (evenSpread (ιc := ιc)) evenSpread_col evenSpread_row hh
  have e : (4 : ℝ) * (1 / 4) ^ 2 * C = C / 4 := by ring
  rwa [e] at h1

end EvenSpread

end

end Aperanton.LocalDifferenceNormsUnderRigidAndCoupledRungs4D
