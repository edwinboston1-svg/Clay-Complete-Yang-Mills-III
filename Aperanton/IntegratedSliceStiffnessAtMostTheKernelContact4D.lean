/-
  Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
  The stiffness of the integrated slice of one block step, along a one-parameter variation of
  one coarse link, is at most the contact term of the kernel: `a` times the entry sum of the
  square of the direction. It holds at every coupling and every coarse field.
-/
import Aperanton.OneLoopBackgroundDetShift4D

/-!
# The stiffness of the integrated slice is at most the kernel's contact term

## What it binds

The coarse weight `coarseBoltzmann4D` of one block step with the stapled kernel
`stapledBlockKer` of sharpness `a` over Wilson's measure at `β`, the curve `coarseCurve` that
moves one coarse link along `V(ℓ₀) · exp(t X)`, the fibre mean `softFibreMean` and the fibre
variance `softFibreVar`, the fibre pairing `stapledFibrePair`, and the two variations of the
library: `OL3a` (`hasDerivAt_log_coarseBoltzmann4D_stapled_oneParam`: the first derivative of
the logarithm of the coarse weight is `a` times the fibre mean of the pairing with `X`) and
`OL3b` (`hasDerivAt_coarse_stapled_first_variation_oneParam`: the derivative of that is `a`
times the fibre mean of the pairing with `X²` plus `a²` times the fibre variance).

## What the module proves

* `ISC1` (`abs_softFibreMean_le`). The fibre mean of a continuous function bounded by `B`,
  under a continuous positive weight, is bounded by `B`.
* `ISC2` (`neg_log_coarse_stapled_second_variation_le`). THE CONTACT BOUND. For `0 ≤ a`: the
  derivative at `t` of minus the first derivative of the logarithm of the coarse weight along
  the curve, the second derivative of the free energy `- log (coarse weight)` in the coarse
  link, is at most `a * entrySum (X * X)`: the variance enters with the sign that lowers it.
  `ISC2'` (`neg_log_coarse_stapled_second_variation_le_zero_sharpness`): at `a = 0` it is at
  most `0`.

## How it meets the other roots

It is the lattice form of the one-mode bed of the plan's section 3 (`oneMode_stiffness_le`:
`a κ / (κ + a) ≤ a`): whatever the coupling of the fine weight, the integrated slice of one
block step is no stiffer in a coarse link than the kernel's contact term. At the chart's
sharpness `a = a_ker β` this is `a_ker β` times a number of the direction; the stiffness of
part (d) of the rung tool is therefore the coefficient on the smooth modes, as the table of
the sharpness says. The count read from root 961 stays seven.

## Its strength

No hypothesis beyond `0 ≤ a`. The statement is on ONE block step over Wilson's weight and on
variations of ONE coarse link; the fibre variance is dropped (it is not negative).

## The domain of the theorems

Every compact connected simple Lie group in the range of its carrier, every pair of boxes
with nonzero sides, every coupling, every coarse field, every coarse link, every direction of
the tangent space of the range, every time `t`.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`ISC1` (`abs_softFibreMean_le`).** The fibre mean of a continuous function bounded by
    `B`, under a continuous positive weight, is bounded by `B`. -/
theorem abs_softFibreMean_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) {B : ℝ} (hB : ∀ U, |F U| ≤ B) :
    |softFibreMean G s β κ F| ≤ B := by
  have hD : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have hκF : Continuous fun U : Link4D N → G ↦ κ U * F U := hκ.mul hF
  have hup : ymExpect4D G s β N (fun U ↦ κ U * F U) ≤ B * ymExpect4D G s β N κ := by
    have h := WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N (F := fun U ↦ κ U * F U)
      (F' := fun U ↦ B * κ U) hκF (continuous_const.mul hκ) (fun U ↦ by
        have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hB U)).2 (hκpos U).le
        change κ U * F U ≤ B * κ U
        linarith)
    rwa [WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N B κ] at h
  have hlo : -(B * ymExpect4D G s β N κ) ≤ ymExpect4D G s β N (fun U ↦ κ U * F U) := by
    have h := WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N (F := fun U ↦ -B * κ U)
      (F' := fun U ↦ κ U * F U) (continuous_const.mul hκ) hκF (fun U ↦ by
        have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hB U)).1 (hκpos U).le
        change -B * κ U ≤ κ U * F U
        linarith)
    rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-B) κ] at h
    linarith
  unfold softFibreMean
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hD]
    linarith
  · rw [div_le_iff₀ hD]
    linarith

/-- **`ISC2` (`neg_log_coarse_stapled_second_variation_le`).** THE CONTACT BOUND: for `0 ≤ a`,
    the second derivative of the free energy of the coarse weight of one block step, along the
    curve that moves one coarse link in the direction `X`, is at most
    `a * entrySum (X * X)`, at every coupling, every coarse field and every time. -/
theorem neg_log_coarse_stapled_second_variation_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 ≤ a)
    (β : ℝ) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D ≤ a * entrySum (X.1 * (X.1 * 1)) := by
  have hs := continuous_matrixPlaq L
  have hκc : Continuous (fun U : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t)) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a _
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t) := fun U ↦
    stapledBlockKer_pos (carrierRange L) hs a U _
  have hvar := softFibreVar_nonneg hs β hκc hκpos
    (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)
  have hmean := abs_softFibreMean_le hs β hκc hκpos
    (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t)
    (fun U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * (X.1 * 1)) t U)
  refine ⟨_, (hasDerivAt_coarse_stapled_first_variation_oneParam L (Nf := Nf) (Nc := Nc)
    a β ℓ₀ V X t).neg, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hmean).1 ha
  have h2 := mul_nonneg (sq_nonneg a) hvar
  linarith [h1, h2]

/-- **`ISC2'` (`neg_log_coarse_stapled_second_variation_le_zero_sharpness`).** At the
    sharpness zero the second derivative is at most `0`. -/
theorem neg_log_coarse_stapled_second_variation_le_zero_sharpness
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (β : ℝ) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -((0 : ℝ) * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) 0 U
            (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D ≤ 0 := by
  obtain ⟨D, hD, hle⟩ := neg_log_coarse_stapled_second_variation_le L (Nf := Nf) (Nc := Nc)
    (le_refl (0 : ℝ)) β ℓ₀ V X t
  exact ⟨D, hD, by simpa using hle⟩

end

end Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
