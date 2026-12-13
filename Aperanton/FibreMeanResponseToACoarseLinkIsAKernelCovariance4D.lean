/-
  Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D
  The response of a fibre mean to a coarse link. Under Wilson's measure weighted by a
  continuous positive fine weight times the stapled kernel, the fibre mean of a continuous
  observable `F` of the fine field has, along the curve that moves one coarse link in the
  direction `X`, the derivative `a` times the fibre covariance of `F` with the kernel's
  pairing with `X`.
-/
import Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

set_option linter.style.header false

/-!
# The response of a fibre mean to a coarse link is a covariance with the kernel's pairing

## What it binds

Wilson's expectation `ymExpect4D` of a fine box, the fibre mean `softFibreMean` under a
continuous positive weight, the stapled kernel `stapledBlockKer` of sharpness `a` to a coarse
box, the curve `coarseCurve` that moves one coarse link along `V(ℓ₀) exp(t X)`, and the fibre
pairing `stapledFibrePair` (roots 978, 979).

## What the module proves

* `FMR0` (`hasDerivAt_softFibreMean_observable`). THE RESPONSE OF A FIBRE MEAN: for a
  continuous positive `κ₀`, a family `f τ` with the derivative `f1` in the parameter (both
  bounded) and a continuous observable `F`: the fibre mean of `F` under the weight
  `κ₀ exp(a f τ)` has the derivative `a (E[F f1] − E[F] E[f1])`, the means under the weight at
  `t`.
* `FMR1` (`hasDerivAt_softFibreMean_weighted_stapled_observable`). THE RESPONSE TO A COARSE
  LINK: for a continuous positive fine weight `ω` and a continuous observable `F`, the fibre
  mean of `F` under `ω` times the kernel along the curve of one coarse link has the derivative
  `a (E[F p] − E[F] E[p])`, `p` the pairing with `X`.
* `FMR2` (`abs_softFibreMean_weighted_stapled_response_le`). For `|F| ≤ C_F` that derivative is
  at most `2 |a| C_F entrySum X` in absolute value.

## How it meets the other roots

Roots 978 and 979 are the case `F = p` (the second variation of the free energy: the mean of
the pairing with `X²` plus `a` times the variance of the pairing). Root 981 holds the
derivative of the logarithm of the weight of a coarse field in a dial of the fine weight: the
fibre mean (the pinned block) of the dial's observable. `FMR1` is the derivative of that fibre
mean in a coarse link, so the two together are the mixed second derivative of the free energy
of the integrated slice in a dial and a coarse link: `a` times the fibre covariance of the
dial's observable with the kernel's pairing. Part (b) of the rung tool (Tasks A4, A5 of the
plan of the seven statements) is a statement about that covariance for the fine deficit sum
of a region; root 983 holds the same identity on the chart boxes
(`hasDerivAt_boxProbExpect_observable`). The count read from root 961 stays seven.

## Its strength

`FMR0` and `FMR1` are identities: they take the continuity of the weight and of the
observable and, in `FMR0`, the bounds of `f` and `f1`. `FMR2` is the bound with the supremum
of the observable and the kernel's sharpness; it does not read the fine weight.

## The domain of the theorems

`FMR0` on every compact second countable Hausdorff group with its Haar measure; `FMR1` and
`FMR2` on every compact connected simple Lie group in the range of its carrier, every boxes
with nonzero sides, every coupling, every sharpness, every continuous positive `ω`, every
coarse field, coarse link, direction and time.
-/

set_option autoImplicit false

namespace Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D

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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ## Section 0 (`FMR0`). The response of a fibre mean to a parameter of the weight -/

/-- **`FMR0` (`hasDerivAt_softFibreMean_observable`).** THE RESPONSE OF A FIBRE MEAN: the fibre
    mean of `F` under the weight `κ₀ exp(a f τ)` has the derivative `a` times the fibre
    covariance of `F` and `f1 t`. -/
theorem hasDerivAt_softFibreMean_observable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) {C0 C1 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) F)
      (a * (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U))
            (fun U ↦ F U * f1 t U) -
          softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) F *
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t))) t := by
  have hE : ∀ τ : ℝ, Continuous fun U : Link4D N → G ↦ Real.exp (a * f τ U) := fun τ ↦
    Real.continuous_exp.comp (continuous_const.mul (hf τ))
  have hDpos : 0 < ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) :=
    ymExpect4D_pos_of_pos hs β (hκ.mul (hE t)) (fun U ↦ mul_pos (hκpos U) (Real.exp_pos _))
  have hDne : ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U)) ≠ 0 := hDpos.ne'
  have hD := hasDerivAt_fibreWeight hs β a hκ hf hf1 hC0 hC1 hd t
  have hN := hasDerivAt_fibreWeight hs β a (κ₀ := fun U ↦ κ₀ U * F U) (hκ.mul hF)
    hf hf1 hC0 hC1 hd t
  have hq := hN.div hD hDne
  have hfun : (fun τ : ℝ ↦ softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) F) =
      fun τ ↦ ymExpect4D G s β N (fun U ↦ κ₀ U * F U * Real.exp (a * f τ U)) /
        ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f τ U)) := by
    funext τ
    unfold softFibreMean
    have e : (fun U : Link4D N → G ↦ κ₀ U * Real.exp (a * f τ U) * F U) =
        fun U ↦ κ₀ U * F U * Real.exp (a * f τ U) := by
      funext U
      ring
    rw [e]
  have hN' : ymExpect4D G s β N
        (fun U ↦ κ₀ U * F U * (Real.exp (a * f t U) * (a * f1 t U))) =
      a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * (F U * f1 t U)) := by
    have e : (fun U : Link4D N → G ↦ κ₀ U * F U * (Real.exp (a * f t U) * (a * f1 t U))) =
        fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * (F U * f1 t U)) := by
      funext U
      ring
    rw [e, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a _]
  have hD' : ymExpect4D G s β N (fun U ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) =
      a * ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * f1 t U) := by
    have e : (fun U : Link4D N → G ↦ κ₀ U * (Real.exp (a * f t U) * (a * f1 t U))) =
        fun U ↦ a * (κ₀ U * Real.exp (a * f t U) * f1 t U) := by
      funext U
      ring
    rw [e, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N a _]
  have hNn : ymExpect4D G s β N (fun U ↦ κ₀ U * F U * Real.exp (a * f t U)) =
      ymExpect4D G s β N (fun U ↦ κ₀ U * Real.exp (a * f t U) * F U) := by
    have e : (fun U : Link4D N → G ↦ κ₀ U * F U * Real.exp (a * f t U)) =
        fun U ↦ κ₀ U * Real.exp (a * f t U) * F U := by
      funext U
      ring
    rw [e]
  rw [hfun]
  refine hq.congr_deriv ?_
  rw [hN', hD', hNn]
  unfold softFibreMean
  field_simp

/-! ## Section 1 (`FMR1`, `FMR2`). The response to a coarse link -/

/-- **`FMR1` (`hasDerivAt_softFibreMean_weighted_stapled_observable`).** THE RESPONSE OF A
    FIBRE MEAN TO A COARSE LINK: under `ω` times the stapled kernel along the curve of one
    coarse link, the fibre mean of a continuous observable `F` has the derivative `a` times its
    fibre covariance with the pairing with `X`. -/
theorem hasDerivAt_softFibreMean_weighted_stapled_observable
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ)) F)
      (a * (softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V X t))
            (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                  (coarseCurve L ℓ₀ V X t)) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                  (coarseCurve L ℓ₀ V X t))
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t))) t := by
  have hs := continuous_matrixPlaq L
  have hκ : Continuous fun U : Link4D Nf → carrierRange L ↦
      ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    hω.mul (continuous_stapledBlockRest (Nf := Nf) hs a ℓ₀ V)
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U :=
    fun U ↦ mul_pos (hωpos U) (stapledBlockRest_pos (Nf := Nf) hs a ℓ₀ V U)
  have h := hasDerivAt_softFibreMean_observable hs β a hκ hκpos
    (f := stapledFibrePair L (Nf := Nf) ℓ₀ V X 1)
    (f1 := stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1))
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ)
    (fun τ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X 1 τ U)
    (fun τ U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * 1) τ U)
    (fun τ U ↦ hasDerivAt_stapledFibrePair L ℓ₀ V X 1 τ U) hF t
  have hfun : (fun τ : ℝ ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ)) F) =
      fun τ : ℝ ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ (ω U * stapledBlockRest (carrierRange L) (Nf := Nf) (matrixPlaq L) a ℓ₀ V U) *
          Real.exp (a * stapledFibrePair L (Nf := Nf) ℓ₀ V X 1 τ U)) F := by
    funext τ
    rw [weighted_stapledBlockKer_coarseCurve L (Nf := Nf) a ω ℓ₀ V X τ]
  rw [hfun, weighted_stapledBlockKer_coarseCurve L (Nf := Nf) a ω ℓ₀ V X t]
  exact h

/-- **`FMR2` (`abs_softFibreMean_weighted_stapled_response_le`).** For an observable bounded by
    `C_F` the response of its fibre mean to a coarse link is at most
    `2 |a| C_F entrySum (X * 1)` in absolute value. -/
theorem abs_softFibreMean_weighted_stapled_response_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) {CF : ℝ}
    (hCF : ∀ U, |F U| ≤ CF) (t : ℝ) :
    |a * (softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V X t))
            (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                  (coarseCurve L ℓ₀ V X t)) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                  (coarseCurve L ℓ₀ V X t))
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t))| ≤
      2 * |a| * CF * entrySum (X.1 * 1) := by
  have hs := continuous_matrixPlaq L
  have hκc : Continuous (fun U : Link4D Nf → carrierRange L ↦ ω U *
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t)) :=
    hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a _)
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t) := fun U ↦
    mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U _)
  have hpc := continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t
  have hpb : ∀ U : Link4D Nf → carrierRange L,
      |stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U| ≤ entrySum (X.1 * 1) :=
    fun U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * 1) t U
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF fun _ ↦ 1)
  have h1 := abs_softFibreMean_le hs β hκc hκpos
    (F := fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) (hF.mul hpc)
    (B := CF * entrySum (X.1 * 1))
    (fun U ↦ by
      rw [abs_mul]
      exact mul_le_mul (hCF U) (hpb U) (abs_nonneg _) hCF0)
  have h2 := abs_softFibreMean_le hs β hκc hκpos hF hCF
  have h3 := abs_softFibreMean_le hs β hκc hκpos hpc hpb
  rw [abs_mul]
  have h4 : |softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V X t))
            (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                  (coarseCurve L ℓ₀ V X t)) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                  (coarseCurve L ℓ₀ V X t))
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)| ≤
      2 * (CF * entrySum (X.1 * 1)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h5 := mul_le_mul h2 h3 (abs_nonneg _) hCF0
    linarith
  calc |a| * _ ≤ |a| * (2 * (CF * entrySum (X.1 * 1))) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg a)
    _ = 2 * |a| * CF * entrySum (X.1 * 1) := by ring

end

end Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D
