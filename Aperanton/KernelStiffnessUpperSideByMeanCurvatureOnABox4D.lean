/-
  Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D
  The upper side of the stiffness of the marginal of a box under a Gaussian kernel, along the
  first fine coordinate: `α² (1 − δ)² ≤ (α − G″) (E[∂₀² W] + α)`, the mean of the curvature of
  the fine weight under the fibre and `δ` the face defect. At `δ = 0` it reads
  `G″ ≤ α K / (K + α)` with `K` the MEAN curvature: the parallel sum of the kernel's sharpness
  with the mean curvature of the fine weight.
-/
import Aperanton.BoxCramerRaoWithMeanCurvature4D
import Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

/-!
# The upper side of the stiffness on a chart box: the parallel sum with the mean curvature

## What it binds

The box mean `boxProbExpect`, the block kernel of root 984 at the identity block map with the
line along the first coordinate, the exact virial with its face weights (root 988) and the
bound of the variance of the first coordinate by the mean curvature (root 989).

## What the module proves

* `KSU0` (`blockVariable_id_single_zero`, `sum_single_zero_sq`). Along the first coordinate
  the block variable of the identity block map is `x₀`, and `|c|² = 1`.
* `KSU1` (`firstCoordFibreForce`, `firstCoordFibreCurvature`,
  `hasDerivAt_blockKernelPotential_firstCoord`, `hasDerivAt_firstCoordFibreForce`). THE FIBRE
  POTENTIAL IN THE FIRST COORDINATE: for a fine weight `W` with the derivatives `dW`, `d2W` in
  the first coordinate, the fibre potential `W x + (α / 2) Σ_j (y_j + t c_j − x_j)²`, `c` the
  first unit vector, has the force `dW − α (y₀ + t − x₀)` and the curvature `d2W + α`.
* `KSU2` (`firstCoord_kernel_stiffness_upper_side`). THE UPPER SIDE: FROM the sign of the
  fibre force on the two faces of the first coordinate, the derivative `Dv` of the box mean of
  the kernel force along the line (the stiffness of the marginal of the box) satisfies
  `α² (1 − δ)² ≤ (α − Dv) (E[d2W] + α)`, the mean under the fibre at the point and `δ` the face
  defect of the fibre.

## How it meets the other roots

Roots 848 and 983 hold the lower side `(κ₀ α / (κ₀ + α)) |c|² ≤ G″` with `κ₀` the SMALLEST
curvature of the fine weight (its midpoint modulus). `KSU2` is the upper side with the MEAN
curvature. Between the two sits part (d1) of the rung tool (Task B1 of the plan of the seven
statements) in one fine coordinate: the stiffness of the integrated slice is the parallel sum
of the kernel's sharpness with a curvature of the fine weight between its smallest value and
its mean, up to the face defect. Root 985 is the upper side on the link Haar measure. The
count read from root 961 stays seven.

## Its strength

`KSU2` takes the two derivatives of the fine weight along the first coordinate at every point
and the sign of the fibre force on the two faces as hypotheses; it does not bound the face
defect. It is stated as a product, with no division.

## The domain of the theorems

Every dimension `D + 1`, every box with `a < b`, every sharpness `α`, every `y`, every time.
-/

set_option autoImplicit false

namespace Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.BoxCramerRaoWithMeanCurvature4D

noncomputable section

/-! ## Section 0 (`KSU0`). The first unit vector -/

/-- **`KSU0` (`blockVariable_id_single_zero`).** Along the first coordinate the block variable
    of the identity block map is `x₀`. -/
theorem blockVariable_id_single_zero (D : ℕ) :
    blockVariable (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) = fun x ↦ x 0 := by
  funext x
  unfold blockVariable
  rw [Finset.sum_eq_single (0 : Fin (D + 1))
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]

/-- **`KSU0` (`sum_single_zero_sq`).** The first unit vector has `|c|² = 1`. -/
theorem sum_single_zero_sq (D : ℕ) :
    ∑ j : Fin (D + 1), ((Pi.single (0 : Fin (D + 1)) (1 : ℝ) : Fin (D + 1) → ℝ) j) ^ 2 = 1 := by
  rw [Finset.sum_eq_single (0 : Fin (D + 1))
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_pow two_ne_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_pow]

/-! ## Section 1 (`KSU1`). The fibre potential in the first coordinate -/

/-- The force of the fibre potential along the first coordinate. -/
def firstCoordFibreForce {D : ℕ} (dW : (Fin (D + 1) → ℝ) → ℝ) (α : ℝ)
    (y : Fin (D + 1) → ℝ) (t : ℝ) (x : Fin (D + 1) → ℝ) : ℝ :=
  dW x - α * (y 0 + t - x 0)

/-- The curvature of the fibre potential along the first coordinate. -/
def firstCoordFibreCurvature {D : ℕ} (d2W : (Fin (D + 1) → ℝ) → ℝ) (α : ℝ)
    (x : Fin (D + 1) → ℝ) : ℝ :=
  d2W x + α

/-- **`KSU1` (`hasDerivAt_blockKernelPotential_firstCoord`).** The derivative of the fibre
    potential in the first coordinate is the fibre force. -/
theorem hasDerivAt_blockKernelPotential_firstCoord {D : ℕ}
    {W dW : (Fin (D + 1) → ℝ) → ℝ}
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) (x₀ : ℝ) (xs : Fin D → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t (Fin.cons s xs))
      (firstCoordFibreForce dW α y t (Fin.cons x₀ xs)) x₀ := by
  have hfun : (fun s : ℝ ↦ blockKernelPotential W
        (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t (Fin.cons s xs)) =
      fun s ↦ W (Fin.cons s xs) + (α / 2) * ((y 0 + t - s) * (y 0 + t - s) +
        ∑ j : Fin D, (y j.succ +
          t * (Pi.single (0 : Fin (D + 1)) (1 : ℝ) : Fin (D + 1) → ℝ) j.succ - xs j) ^ 2) := by
    funext s
    unfold blockKernelPotential
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.single_eq_same, mul_one]
    rw [pow_two]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ y 0 + t - s) (-1) x₀ :=
    (hasDerivAt_id' x₀).const_sub (y 0 + t)
  have h2 := ((h1.mul h1).add_const (∑ j : Fin D, (y j.succ +
    t * (Pi.single (0 : Fin (D + 1)) (1 : ℝ) : Fin (D + 1) → ℝ) j.succ - xs j) ^ 2)).const_mul
    (α / 2)
  have h3 := (hWd x₀ xs).add h2
  refine h3.congr_deriv ?_
  unfold firstCoordFibreForce
  rw [Fin.cons_zero]
  ring

/-- **`KSU1` (`hasDerivAt_firstCoordFibreForce`).** The derivative of the fibre force in the
    first coordinate is the fibre curvature. -/
theorem hasDerivAt_firstCoordFibreForce {D : ℕ} {dW d2W : (Fin (D + 1) → ℝ) → ℝ}
    (hdWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ dW (Fin.cons s xs)) (d2W (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) (x₀ : ℝ) (xs : Fin D → ℝ) :
    HasDerivAt (fun s : ℝ ↦ firstCoordFibreForce dW α y t (Fin.cons s xs))
      (firstCoordFibreCurvature d2W α (Fin.cons x₀ xs)) x₀ := by
  have hfun : (fun s : ℝ ↦ firstCoordFibreForce dW α y t (Fin.cons s xs)) =
      fun s ↦ dW (Fin.cons s xs) - α * (y 0 + t - s) := by
    funext s
    unfold firstCoordFibreForce
    rw [Fin.cons_zero]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ α * (y 0 + t - s)) (α * (-1)) x₀ :=
    ((hasDerivAt_id' x₀).const_sub (y 0 + t)).const_mul α
  refine ((hdWd x₀ xs).sub h1).congr_deriv ?_
  unfold firstCoordFibreCurvature
  ring

/-! ## Section 2 (`KSU2`). The upper side -/

/-- **`KSU2` (`firstCoord_kernel_stiffness_upper_side`).** THE UPPER SIDE OF THE STIFFNESS ON A
    CHART BOX: along the first coordinate, FROM the sign of the fibre force on the two faces,
    the stiffness `Dv` of the marginal of the box under the Gaussian kernel satisfies
    `α² (1 − δ)² ≤ (α − Dv) (E[d2W] + α)`. -/
theorem firstCoord_kernel_stiffness_upper_side {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W dW d2W : (Fin (D + 1) → ℝ) → ℝ} (hW : Continuous W) (hdW : Continuous dW)
    (hd2W : Continuous d2W)
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (hdWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ dW (Fin.cons s xs)) (d2W (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ)
    (hb : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) →
      0 ≤ firstCoordFibreForce dW α y t (Fin.cons b xs))
    (ha : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) →
      firstCoordFibreForce dW α y t (Fin.cons a xs) ≤ 0) :
    ∃ Dv : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ)
          (blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ)) Dv t ∧
      α ^ 2 * (1 -
          ((b - boxProbExpect (D + 1) a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0)) *
              faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
            (a - boxProbExpect (D + 1) a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0)) *
              faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x))) ^ 2 ≤
        (α - Dv) * (boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) d2W + α) := by
  have hB : ∀ j : Fin (D + 1), Continuous fun x : Fin (D + 1) → ℝ ↦ x j := fun j ↦
    continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))) hΦ t
  have h2 := blockKernel_boxMarginal_second_variation hlt hW hB α y
    (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t
  have hbv := blockVariable_id_single_zero D
  have hbv' : (fun x : Fin (D + 1) → ℝ ↦
        blockVariable (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) x ^ 2) = fun x ↦ x 0 ^ 2 := by
    funext x
    rw [congrFun hbv x]
  rw [hbv', hbv, sum_single_zero_sq D, mul_one] at h2
  have hforce_c : Continuous (firstCoordFibreForce dW α y t) := by
    unfold firstCoordFibreForce
    exact hdW.sub (continuous_const.mul (continuous_const.sub (continuous_apply 0)))
  have hcurv_c : Continuous (firstCoordFibreCurvature d2W α) := by
    unfold firstCoordFibreCurvature
    exact hd2W.add continuous_const
  have hbcm := boxProbExpect_succ_variance_mul_curvature_ge hlt D
    (u := blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)
    (du := firstCoordFibreForce dW α y t) (d2u := firstCoordFibreCurvature d2W α)
    hU hforce_c hcurv_c
    (hasDerivAt_blockKernelPotential_firstCoord hWd α y t)
    (hasDerivAt_firstCoordFibreForce hdWd α y t) hb ha
  have hcurv : boxProbExpect (D + 1) a b
        (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (firstCoordFibreCurvature d2W α) =
      boxProbExpect (D + 1) a b
        (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) d2W + α := by
    have e : firstCoordFibreCurvature d2W α = fun x ↦ d2W x + α := rfl
    rw [e, boxProbExpect_add (φ := d2W) (ψ := fun _ ↦ α) hU hd2W continuous_const,
      boxProbExpect_const hlt hU α]
  rw [hcurv] at hbcm
  refine ⟨_, h2, ?_⟩
  have h3 := mul_le_mul_of_nonneg_left hbcm (sq_nonneg α)
  exact h3.trans_eq (by ring)

end

end Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D
