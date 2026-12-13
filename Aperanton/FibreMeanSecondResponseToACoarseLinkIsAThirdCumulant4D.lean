/-
  Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
  The second response of a fibre mean to a coarse link. The response `a Cov(F, p)` of the
  fibre mean of an observable `F` to the curve of one coarse link has itself the derivative
  `a Cov(F, p₂) + a² κ(F, p, p)`: `a` times the covariance with the pairing with `X²`, plus `a²`
  times the mixed third cumulant of `F` with the pairing with `X` twice.
-/
import Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D

set_option linter.style.header false

/-!
# The second response of a fibre mean to a coarse link is a mixed third cumulant

## What it binds

Wilson's expectation `ymExpect4D` of a fine box, the fibre mean `softFibreMean` under a
continuous positive weight, the stapled kernel `stapledBlockKer`, the curve `coarseCurve` of
one coarse link and the fibre pairing `stapledFibrePair` (roots 978, 979, 986).

## What the module proves

* `FSR0` (`hasDerivAt_softFibreMean_moving_observable`). THE RESPONSE OF THE FIBRE MEAN OF A
  MOVING OBSERVABLE: under the weight `κ₀ exp(a f τ)`, the fibre mean of `g τ` (with the
  derivative `g1` in the parameter, both bounded) has the derivative
  `E[g1] + a (E[g f1] − E[g] E[f1])`.
* `FSR1` (`hasDerivAt_softFibreMean_response`). THE SECOND RESPONSE: for a continuous bounded
  observable `F` the response `a (E_τ[F f1] − E_τ[F] E_τ[f1])` has the derivative
  `a (E[F f2] − E[F] E[f2]) + a² (E[F f1 f1] − 2 E[F f1] E[f1] − E[F] E[f1 f1] + 2 E[F] E[f1]²)`.
* `FSR2` (`hasDerivAt_softFibreMean_weighted_stapled_response`). THE SECOND RESPONSE TO A
  COARSE LINK: under `ω` times the stapled kernel along the curve of one coarse link, the
  response of root 986 has the derivative `a Cov(F, p₂) + a² κ(F, p, p)`, `p` and `p₂` the
  pairings with `X` and with `X²`.

## How it meets the other roots

Root 986 is the first response. Roots 978 and 979 are the case `F = p` of the first response
(the second variation of the free energy). Part (b) of the rung tool (Tasks A4, A5 of the plan
of the seven statements) reads the fibre mean of the fine deficit sum of a region as a
function of the coarse field to the second order: its coefficient in one coarse link is the
value of `FSR2`. The count read from root 961 stays seven.

## Its strength

Identities. `FSR0` takes the bounds of `f`, `f1`, `g`, `g1`; `FSR1` the bounds of `f`, `f1`,
`f2` and of `F`; `FSR2` the continuity and a bound of `F`. No statement of the module bounds
the cumulant.

## The domain of the theorems

`FSR0`, `FSR1` on every compact second countable Hausdorff group with its Haar measure;
`FSR2` on every compact connected simple Lie group in the range of its carrier, every boxes
with nonzero sides, every coupling, every sharpness, every continuous positive `ω`, every
coarse field, coarse link, direction and time.
-/

set_option autoImplicit false

namespace Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ## Section 0 (`FSR0`). The response of the fibre mean of a moving observable -/

/-- **`FSR0` (`hasDerivAt_softFibreMean_moving_observable`).** THE RESPONSE OF THE FIBRE MEAN
    OF A MOVING OBSERVABLE: under the weight `κ₀ exp(a f τ)` the fibre mean of `g τ` has the
    derivative `E[g1] + a (E[g f1] − E[g] E[f1])`. -/
theorem hasDerivAt_softFibreMean_moving_observable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 g g1 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) (hg : ∀ t, Continuous (g t)) (hg1 : ∀ t, Continuous (g1 t))
    {C0 C1 Cg Cg1 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1)
    (hCg : ∀ t U, |g t U| ≤ Cg) (hCg1 : ∀ t U, |g1 t U| ≤ Cg1)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    (hdg : ∀ t U, HasDerivAt (fun τ : ℝ ↦ g τ U) (g1 t U) t) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (g τ))
      (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (g1 t) +
        a * (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U))
              (fun U ↦ g t U * f1 t U) -
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (g t) *
              softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t))) t := by
  have hE : ∀ τ : ℝ, Continuous fun U : Link4D N → G ↦ Real.exp (a * f τ U) := fun τ ↦
    Real.continuous_exp.comp (continuous_const.mul (hf τ))
  have hDpos : 0 < ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) :=
    ymExpect4D_pos_of_pos hs β (hκ.mul (hE t)) (fun U ↦ mul_pos (hκpos U) (Real.exp_pos _))
  have hDne : ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) ≠ 0 := hDpos.ne'
  have hD := hasDerivAt_fibreWeight hs β a hκ hf hf1 hC0 hC1 hd t
  have hbound : ∀ (τ : ℝ) (U : Link4D N → G),
      |Real.exp (a * f τ U) * (a * f1 τ U) * g τ U + Real.exp (a * f τ U) * g1 τ U| ≤
        Real.exp (|a| * C0) * (|a| * C1) * Cg + Real.exp (|a| * C0) * Cg1 := by
    intro τ U
    have he : Real.exp (a * f τ U) ≤ Real.exp (|a| * C0) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC0 τ U) (abs_nonneg a)
    have he0 : 0 ≤ Real.exp (a * f τ U) := (Real.exp_pos _).le
    have h1 : |a * f1 τ U| ≤ |a| * C1 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC1 τ U) (abs_nonneg a)
    have hC1nn : 0 ≤ |a| * C1 := (abs_nonneg _).trans h1
    have hA : |Real.exp (a * f τ U) * (a * f1 τ U) * g τ U| ≤
        Real.exp (|a| * C0) * (|a| * C1) * Cg := by
      rw [abs_mul, abs_mul, abs_of_nonneg he0]
      exact mul_le_mul (mul_le_mul he h1 (abs_nonneg _) (Real.exp_pos _).le) (hCg τ U)
        (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hC1nn)
    have hB : |Real.exp (a * f τ U) * g1 τ U| ≤ Real.exp (|a| * C0) * Cg1 := by
      rw [abs_mul, abs_of_nonneg he0]
      exact mul_le_mul he (hCg1 τ U) (abs_nonneg _) (Real.exp_pos _).le
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  have hN : HasDerivAt
      (fun τ : ℝ ↦ ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f τ U) * g τ U)))
      (ymExpect4D G s β N (fun U ↦ κ₀ U *
        (Real.exp (a * f t U) * (a * f1 t U) * g t U + Real.exp (a * f t U) * g1 t U))) t :=
    hasDerivAt_ymExpect4D_param hs β hκ
      (g := fun τ U ↦ Real.exp (a * f τ U) * g τ U)
      (g' := fun τ U ↦ Real.exp (a * f τ U) * (a * f1 τ U) * g τ U +
        Real.exp (a * f τ U) * g1 τ U)
      (fun τ ↦ (hE τ).mul (hg τ))
      (fun τ ↦ (((hE τ).mul (continuous_const.mul (hf1 τ))).mul (hg τ)).add
        ((hE τ).mul (hg1 τ)))
      (C := Real.exp (|a| * C0) * (|a| * C1) * Cg + Real.exp (|a| * C0) * Cg1)
      hbound
      (fun τ U ↦ (((hd τ U).const_mul a).exp).mul (hdg τ U)) t
  have hq := hN.div hD hDne
  have hfun : (fun τ : ℝ ↦ softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (g τ)) =
      fun τ ↦ ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f τ U) * g τ U)) /
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f τ U)) := by
    funext τ
    unfold softFibreMean
    have e : (fun U : Link4D N → G ↦ κ₀ U * Real.exp (a * f τ U) * g τ U) =
        fun U ↦ κ₀ U * (Real.exp (a * f τ U) * g τ U) := by
      funext U
      ring
    rw [e]
  have hc1 : Continuous fun U : Link4D N → G ↦
      κ₀ U * Real.exp (a * f t U) * (g t U * f1 t U) :=
    (hκ.mul (hE t)).mul ((hg t).mul (hf1 t))
  have hc2 : Continuous fun U : Link4D N → G ↦ κ₀ U * Real.exp (a * f t U) * g1 t U :=
    (hκ.mul (hE t)).mul (hg1 t)
  have hN' : ymExpect4D G s β N (fun U ↦ κ₀ U *
        (Real.exp (a * f t U) * (a * f1 t U) * g t U + Real.exp (a * f t U) * g1 t U)) =
      a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * (g t U * f1 t U)) +
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * g1 t U) := by
    have e : (fun U : Link4D N → G ↦ κ₀ U *
          (Real.exp (a * f t U) * (a * f1 t U) * g t U + Real.exp (a * f t U) * g1 t U)) =
        fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * (g t U * f1 t U)) +
          κ₀ U * Real.exp (a * f t U) * g1 t U := by
      funext U
      ring
    have e1 : ymExpect4D G s β N
          (fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * (g t U * f1 t U)) +
            κ₀ U * Real.exp (a * f t U) * g1 t U) =
        ymExpect4D G s β N (fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * (g t U * f1 t U))) +
          ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * g1 t U) :=
      WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (continuous_const.mul hc1) hc2
    rw [e, e1, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a _]
  have hD' : ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) =
      a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U) := by
    have e : (fun U : Link4D N → G ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) =
        fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * f1 t U) := by
      funext U
      ring
    rw [e, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a _]
  have hNn : ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * g t U)) =
      ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * g t U) := by
    have e : (fun U : Link4D N → G ↦ κ₀ U * (Real.exp (a * f t U) * g t U)) =
        fun U ↦ κ₀ U * Real.exp (a * f t U) * g t U := by
      funext U
      ring
    rw [e]
  rw [hfun]
  refine hq.congr_deriv ?_
  rw [hN', hD', hNn]
  unfold softFibreMean
  field_simp
  ring

/-! ## Section 1 (`FSR1`). The second response -/

/-- **`FSR1` (`hasDerivAt_softFibreMean_response`).** THE SECOND RESPONSE: the response
    `a (E_τ[F f1] − E_τ[F] E_τ[f1])` of the fibre mean of `F` has the derivative
    `a Cov(F, f2) + a²` times the mixed third cumulant of `F`, `f1`, `f1`. -/
theorem hasDerivAt_softFibreMean_response {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 f2 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) (hf2 : ∀ t, Continuous (f2 t)) {C0 C1 C2 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1) (hC2 : ∀ t U, |f2 t U| ≤ C2)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    (hd1 : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f1 τ U) (f2 t U) t)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) {CF : ℝ} (hCF : ∀ U, |F U| ≤ CF) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ a * (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U))
            (fun U ↦ F U * f1 τ U) -
          softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) F *
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (f1 τ)))
      (a * (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U))
            (fun U ↦ F U * f2 t U) -
          softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) F *
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f2 t)) +
        a ^ 2 * (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U))
            (fun U ↦ F U * f1 t U * f1 t U) -
          2 * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U))
              (fun U ↦ F U * f1 t U) *
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t) -
          softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) F *
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U))
              (fun U ↦ f1 t U * f1 t U) +
          2 * softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) F *
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t) ^ 2)) t := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF fun _ ↦ 1)
  have hFf1 := hasDerivAt_softFibreMean_moving_observable hs β a hκ hκpos
    (g := fun τ U ↦ F U * f1 τ U) (g1 := fun τ U ↦ F U * f2 τ U) hf hf1
    (fun τ ↦ hF.mul (hf1 τ)) (fun τ ↦ hF.mul (hf2 τ)) hC0 hC1
    (Cg := CF * C1) (Cg1 := CF * C2)
    (fun τ U ↦ by
      rw [abs_mul]
      exact mul_le_mul (hCF U) (hC1 τ U) (abs_nonneg _) hCF0)
    (fun τ U ↦ by
      rw [abs_mul]
      exact mul_le_mul (hCF U) (hC2 τ U) (abs_nonneg _) hCF0)
    hd (fun τ U ↦ (hd1 τ U).const_mul (F U)) t
  have hf1' := hasDerivAt_softFibreMean_moving_observable hs β a hκ hκpos
    (g := f1) (g1 := f2) hf hf1 hf1 hf2 hC0 hC1 hC1 hC2 hd hd1 t
  have hF' := hasDerivAt_softFibreMean_observable hs β a hκ hκpos hf hf1 hC0 hC1 hd hF t
  refine ((hFf1.sub (hF'.mul hf1')).const_mul a).congr_deriv ?_
  ring

/-! ## Section 2 (`FSR2`). The second response to a coarse link -/

/-- The weight of the fibre along the curve of one coarse link: `ω` times the rest of the
    kernel times the exponential of `a` times the pairing with the identity. -/
def curveFibreWeight (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (ω : (Link4D Nf → carrierRange L) → ℝ) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L)
    (X : rangeTangent L) (τ : ℝ) : (Link4D Nf → carrierRange L) → ℝ :=
  fun U ↦ (ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U) *
    Real.exp (a * stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ U)

/-- The weight of the fibre along the curve is `ω` times the stapled kernel at the point of
    the curve. -/
theorem curveFibreWeight_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (ω : (Link4D Nf → carrierRange L) → ℝ) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L)
    (X : rangeTangent L) (τ : ℝ) :
    curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X τ =
      fun U ↦ ω U *
        stapledBlockKer (carrierRange L) (matrixPlaq L) a U (coarseCurve L ℓ₀ V X τ) :=
  (weighted_stapledBlockKer_coarseCurve L (Nf := Nf) a ω ℓ₀ V X τ).symm

/-- **`FSR2` (`hasDerivAt_softFibreMean_weighted_stapled_response`).** THE SECOND RESPONSE OF A
    FIBRE MEAN TO A COARSE LINK: under the weight of the fibre along the curve of one coarse
    link, the response `a Cov(F, p)` has the derivative `a Cov(F, p₂) + a² κ(F, p, p)`, `p` and
    `p₂` the pairings with `X` and with `X²`. -/
theorem hasDerivAt_softFibreMean_weighted_stapled_response
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) {CF : ℝ}
    (hCF : ∀ U, |F U| ≤ CF) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ a * (softFibreMean (carrierRange L) (matrixPlaq L) β
            (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X τ)
            (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X τ) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X τ)
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)))
      (a * (softFibreMean (carrierRange L) (matrixPlaq L) β
            (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t)
            (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t)
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t)) +
        a ^ 2 * (softFibreMean (carrierRange L) (matrixPlaq L) β
            (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t)
            (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U *
              stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) -
          2 * softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t)
              (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t)
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t) -
          softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t)
              (fun U ↦ stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U *
                stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) +
          2 * softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) a ω ℓ₀ V X t)
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t) ^ 2)) t := by
  have hs := continuous_matrixPlaq L
  have hκ : Continuous fun U : Link4D Nf → carrierRange L ↦
      ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    hω.mul (continuous_stapledBlockRest (Nf := Nf) hs a ℓ₀ V)
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    fun U ↦ mul_pos (hωpos U) (stapledBlockRest_pos (Nf := Nf) hs a ℓ₀ V U)
  unfold curveFibreWeight
  exact hasDerivAt_softFibreMean_response hs β a hκ hκpos
    (f := stapledFibrePair L (Nf := Nf) ℓ₀ V X 1)
    (f1 := stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1))
    (f2 := stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)))
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ)
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) τ)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X 1 τ U)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * 1) τ U)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * (X.1 * 1)) τ U)
    (fun τ U ↦ hasDerivAt_stapledFibrePair L ℓ₀ V X 1 τ U)
    (fun τ U ↦ hasDerivAt_stapledFibrePair L ℓ₀ V X (X.1 * 1) τ U) hF hCF t

end

end Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
