/-
  Aperanton.IntegratedSliceStiffnessAlongAnyLiftOfALinearBlockMap4D
  The stiffness of the integrated slice on a chart box, for any linear block map and any lift.
  For a fine weight tied to a coarse line through a linear block map by a Gaussian kernel, and
  any fine direction `w` that the block map carries to the direction `c` of the line, the
  kernel drops out of the joint derivative: the first variation of the integrated slice is the
  fibre mean of the fine force along `w`, and the response of that mean is the fibre mean of
  the fine curvature along `w` minus the fibre variance of the fine force along `w`, each with
  its face terms, with two sides from a midpoint modulus.
-/
import Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D
import Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

/-!
# The stiffness of the integrated slice along any lift, for a linear block map

## What it binds

The box mean `boxProbExpect` and the effective potential `boxMarginalNegLog` of the chart
boxes, the block kernel `blockKernelPotential` with its force `blockKernelForce` (root 984),
and the derivatives of a marginal along a joint direction (root 994).

## What the module proves

* `LBL0` (`linBlock`, `linBlock_update`, `fibreForceCoordLin`,
  `hasDerivAt_blockKernelPotential_coordLin`). THE FIBRE FORCE IN EVERY COORDINATE, FOR A
  LINEAR BLOCK MAP `(M x)_j = Σ_i M j i · x i`: the fibre potential
  `W x + (α / 2) Σ_j (y_j + t c_j − (M x)_j)²` has along the coordinate `i` the derivative
  `∂_i W − α Σ_j M j i (y_j + t c_j − (M x)_j)`.
* `LBL1` (`sum_mul_fibreForceCoordLin`). THE KERNEL DROPS OUT ALONG A LIFT: for a fine
  direction `w` with `M w = c`, the fibre force along `w` is the fine force along `w` minus the
  kernel force, so the joint derivative of the fibre potential along `(1, w)` is the fine
  force `Σ_i w_i ∂_i W` alone.
* `LBL2` (`linBlock_boxMarginal_first_variation_along_lift`). THE FIRST VARIATION: the
  effective potential has in the parameter of the line a derivative `Dv` with
  `(b − a) Dv = (b − a) E[Σ_i w_i ∂_i W] + S₀(w)`, whatever the sharpness.
* `LBL3` (`hasDerivAt_linBlock_fineForce_mean_along_lift`). THE RESPONSE: the fibre mean of the
  fine force along `w` has a derivative `Dv` with
  `(b − a) Dv = (b − a) (E[Σ_i w_i ∂_i g] − Var(g)) − S_g(w) + E[g] S₀(w)`, `g = Σ_i w_i ∂_i W`.
* `LBL4` (`linBlock_fineForce_mean_response_sandwich`). THE TWO SIDES: FROM a midpoint modulus
  `κ` of the fibre potential and an `L`-Lipschitz fine force along `w` on the box, that
  response lies between the value with `Var(g)` replaced by `L² / κ` and the value with it
  replaced by `0`.

## How it meets the other roots

Root 993 is the identity block map, where the lift of `c` is `c`. Root 984 holds the stiffness
of the marginal as `α |c|² − α² Var(h)`, the difference of two terms of the order of the
sharpness. Here the classical term is the fibre mean of the fine curvature along a lift and
the correction is the fibre variance of the fine force along it: the form of part (d1) of the
rung tool (Task B1 of the plan of the seven statements) on a chart box, for the block map of
a Gaussian kernel. For the quadratic fine weight the two terms are the form of the lift and
its Schur correction, whatever the lift. The count read from root 961 stays seven.

## Its strength

Identities, multiplied through by `b − a` (no division), and one variance bound. The fine
weight's derivatives are asked along every coordinate at every point of the line, with
continuous derivatives; the derivative of the fine force along `w` is given as data. `LBL4`
takes the modulus of the fibre potential and the Lipschitz constant of the fine force along
`w` as hypotheses. The face terms are explicit and are not bounded here. The block map of
the lattice's stapled kernel in a chart is not linear: this module is the statement for a
linear block map.

## The domain of the theorems

Every dimension of the fine and of the coarse space, every box with `a < b`, every matrix
`M`, every sharpness, every `y`, `c`, every lift `w` of `c`, every time.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceStiffnessAlongAnyLiftOfALinearBlockMap4D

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
open Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
open Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D

noncomputable section

/-! ## Section 0 (`LBL0`). The fibre force in every coordinate, for a linear block map -/

/-- The linear block map of a matrix `M`: `(M x)_j = Σ_i M j i · x i`. -/
def linBlock {D m : ℕ} (M : Fin m → Fin D → ℝ) (j : Fin m) (x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, M j i * x i

theorem continuous_linBlock {D m : ℕ} (M : Fin m → Fin D → ℝ) (j : Fin m) :
    Continuous (linBlock M j) := by
  unfold linBlock
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- A linear block map along one coordinate: an affine function of the coordinate. -/
theorem linBlock_update {D m : ℕ} (M : Fin m → Fin D → ℝ) (j : Fin m) (x : Fin D → ℝ)
    (i : Fin D) (r : ℝ) :
    linBlock M j (Function.update x i r) = linBlock M j x + M j i * (r - x i) := by
  unfold linBlock
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ M j k * x k) (Finset.mem_univ i),
    Function.update_self]
  have hrest : ∑ k ∈ Finset.univ.erase i, M j k * Function.update x i r k =
      ∑ k ∈ Finset.univ.erase i, M j k * x k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest]
  ring

/-- The force of the fibre potential along the coordinate `i`, for the linear block map of
    `M`. -/
def fibreForceCoordLin {D m : ℕ} (dW : Fin D → (Fin D → ℝ) → ℝ) (M : Fin m → Fin D → ℝ)
    (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) (i : Fin D) (x : Fin D → ℝ) : ℝ :=
  dW i x - α * ∑ j : Fin m, M j i * (y j + t * c j - linBlock M j x)

theorem continuous_fibreForceCoordLin {D m : ℕ} {dW : Fin D → (Fin D → ℝ) → ℝ}
    (hdW : ∀ i, Continuous (dW i)) (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ)
    (i : Fin D) : Continuous (fibreForceCoordLin dW M α y c t i) := by
  unfold fibreForceCoordLin
  exact (hdW i).sub (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_const.sub (continuous_linBlock M j))))

/-- **`LBL0` (`hasDerivAt_blockKernelPotential_coordLin`).** THE FIBRE FORCE IN EVERY
    COORDINATE: the derivative of the fibre potential along the coordinate `i` is the fibre
    force. -/
theorem hasDerivAt_blockKernelPotential_coordLin {D m : ℕ} {W : (Fin D → ℝ) → ℝ}
    {dW : Fin D → (Fin D → ℝ) → ℝ}
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) (i : Fin D) (x : Fin D → ℝ)
    (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ blockKernelPotential W (linBlock M) α y c t (Function.update x i r))
      (fibreForceCoordLin dW M α y c t i (Function.update x i s)) s := by
  have hfun : (fun r : ℝ ↦
        blockKernelPotential W (linBlock M) α y c t (Function.update x i r)) =
      fun r ↦ W (Function.update x i r) + (α / 2) *
        ∑ j : Fin m, (y j + t * c j - linBlock M j x - M j i * (r - x i)) *
          (y j + t * c j - linBlock M j x - M j i * (r - x i)) := by
    funext r
    have hP : blockKernelPotential W (linBlock M) α y c t (Function.update x i r) =
        W (Function.update x i r) + (α / 2) *
          ∑ j : Fin m, (y j + t * c j - linBlock M j (Function.update x i r)) ^ 2 := rfl
    rw [hP]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linBlock_update]
    ring
  rw [hfun]
  have hterm : ∀ j : Fin m, HasDerivAt
      (fun r : ℝ ↦ (y j + t * c j - linBlock M j x - M j i * (r - x i)) *
        (y j + t * c j - linBlock M j x - M j i * (r - x i)))
      (2 * (y j + t * c j - linBlock M j x - M j i * (s - x i)) * (-M j i)) s := by
    intro j
    have h0 : HasDerivAt (fun r : ℝ ↦ M j i * (r - x i)) (M j i) s :=
      (((hasDerivAt_id' s).sub_const (x i)).const_mul (M j i)).congr_deriv (mul_one _)
    have h1 : HasDerivAt (fun r : ℝ ↦ y j + t * c j - linBlock M j x - M j i * (r - x i))
        (-M j i) s := h0.const_sub (y j + t * c j - linBlock M j x)
    exact (h1.mul h1).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun r : ℝ ↦ ∑ j : Fin m, (y j + t * c j - linBlock M j x - M j i * (r - x i)) *
        (y j + t * c j - linBlock M j x - M j i * (r - x i)))
      (∑ j : Fin m, 2 * (y j + t * c j - linBlock M j x - M j i * (s - x i)) * (-M j i)) s :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have h3 := (hWd i x s).add (hsum.const_mul (α / 2))
  refine h3.congr_deriv ?_
  have hrw : ∑ j : Fin m, M j i * (y j + t * c j - linBlock M j (Function.update x i s)) =
      ∑ j : Fin m, M j i * (y j + t * c j - linBlock M j x - M j i * (s - x i)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [linBlock_update]
      ring
  have hsum2 : (α / 2) * ∑ j : Fin m,
        2 * (y j + t * c j - linBlock M j x - M j i * (s - x i)) * (-M j i) =
      -(α * ∑ j : Fin m, M j i * (y j + t * c j - linBlock M j x - M j i * (s - x i))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  unfold fibreForceCoordLin
  rw [hrw, hsum2]
  ring

/-! ## Section 1 (`LBL1`). The kernel drops out along a lift -/

/-- **`LBL1` (`sum_mul_fibreForceCoordLin`).** THE KERNEL DROPS OUT ALONG A LIFT: for a fine
    direction `w` with `M w = c`, the fibre force along `w` is the fine force along `w` minus
    the kernel force. -/
theorem sum_mul_fibreForceCoordLin {D m : ℕ} (dW : Fin D → (Fin D → ℝ) → ℝ)
    (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (w : Fin D → ℝ)
    (hlift : ∀ j : Fin m, ∑ i : Fin D, M j i * w i = c j) (t : ℝ) (x : Fin D → ℝ) :
    ∑ i, w i * fibreForceCoordLin dW M α y c t i x =
      (∑ i, w i * dW i x) - blockKernelForce (linBlock M) α y c t x := by
  have hK : blockKernelForce (linBlock M) α y c t x =
      α * ∑ j : Fin m, c j * (y j + t * c j - linBlock M j x) := rfl
  have hswap : ∑ i : Fin D,
        w i * (α * ∑ j : Fin m, M j i * (y j + t * c j - linBlock M j x)) =
      α * ∑ j : Fin m, c j * (y j + t * c j - linBlock M j x) := by
    have h1 : ∀ i : Fin D,
        w i * (α * ∑ j : Fin m, M j i * (y j + t * c j - linBlock M j x)) =
          ∑ j : Fin m, α * ((M j i * w i) * (y j + t * c j - linBlock M j x)) := fun i ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, hlift j]
  rw [hK, ← hswap]
  unfold fibreForceCoordLin
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ## Section 2 (`LBL2`). The first variation along a lift -/

/-- **`LBL2` (`linBlock_boxMarginal_first_variation_along_lift`).** THE FIRST VARIATION: for a
    lift `w` of `c`, the effective potential has in the parameter of the line a derivative
    `Dv` with `(b − a) Dv = (b − a) E[Σ_i w_i ∂_i W] + S₀(w)`. -/
theorem linBlock_boxMarginal_first_variation_along_lift {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {dW : Fin D → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hdW : ∀ i, Continuous (dW i))
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (w : Fin D → ℝ)
    (hlift : ∀ j : Fin m, ∑ i : Fin D, M j i * w i = c j) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxMarginalNegLog D a b
        (fun x σ ↦ blockKernelPotential W (linBlock M) α y c σ x) τ) Dv t ∧
      (b - a) * Dv =
        (b - a) * boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
            (fun x ↦ ∑ i, w i * dW i x) +
          ∑ i, w i *
            ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                  (-blockKernelPotential W (linBlock M) α y c t (Function.update x i b))) -
                boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                  (-blockKernelPotential W (linBlock M) α y c t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp
                (-blockKernelPotential W (linBlock M) α y c t x))) := by
  have hB : ∀ j : Fin m, Continuous (linBlock M j) := continuous_linBlock M
  obtain ⟨Dv, hD, hEq⟩ := boxMarginal_first_variation_along_joint_direction hlt w
    (Φ := blockKernelPotential W (linBlock M) α y c)
    (Φ₁ := blockKernelForce (linBlock M) α y c)
    (dΦ := fibreForceCoordLin dW M α y c t)
    (continuous_blockKernelPotential hW hB α y c) (continuous_blockKernelForce hB α y c)
    (fun τ x ↦ hasDerivAt_blockKernelPotential W (linBlock M) α y c τ x) t
    (continuous_fibreForceCoordLin hdW M α y c t)
    (hasDerivAt_blockKernelPotential_coordLin hWd M α y c t)
  have efun : (fun x : Fin D → ℝ ↦ blockKernelForce (linBlock M) α y c t x +
        ∑ i, w i * fibreForceCoordLin dW M α y c t i x) = fun x ↦ ∑ i, w i * dW i x := by
    funext x
    rw [sum_mul_fibreForceCoordLin dW M α y c w hlift t x]
    ring
  rw [efun] at hEq
  exact ⟨Dv, hD, hEq⟩

/-! ## Section 3 (`LBL3`). The response of the mean of the fine force along a lift -/

/-- **`LBL3` (`hasDerivAt_linBlock_fineForce_mean_along_lift`).** THE RESPONSE: with
    `g = Σ_i w_i ∂_i W` the fine force along a lift `w` of `c` and `ddw i` its derivative along
    the coordinate `i`, the fibre mean of `g` has a derivative `Dv` with
    `(b − a) Dv = (b − a) (E[Σ_i w_i ddw_i] − Var(g)) − S_g(w) + E[g] S₀(w)`. -/
theorem hasDerivAt_linBlock_fineForce_mean_along_lift {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {dW ddw : Fin D → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hdW : ∀ i, Continuous (dW i)) (hddw : ∀ i, Continuous (ddw i))
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (w : Fin D → ℝ)
    (hlift : ∀ j : Fin m, ∑ i : Fin D, M j i * w i = c j)
    (hgd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ ∑ k, w k * dW k (Function.update x i r))
        (ddw i (Function.update x i s)) s) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b
        (blockKernelPotential W (linBlock M) α y c τ) (fun x ↦ ∑ i, w i * dW i x)) Dv t ∧
      (b - a) * Dv =
        (b - a) *
            (boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
                (fun x ↦ (0 : ℝ) + ∑ i, w i * ddw i x) -
              (boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
                  (fun x ↦ (∑ i, w i * dW i x) ^ 2) -
                boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
                  (fun x ↦ ∑ i, w i * dW i x) ^ 2)) -
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ (∑ k, w k * dW k (Function.update x i b)) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ (∑ k, w k * dW k (Function.update x i a)) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp
                (-blockKernelPotential W (linBlock M) α y c t x))) +
          boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
              (fun x ↦ ∑ i, w i * dW i x) *
            ∑ i, w i *
              ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i b))) -
                  boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i a)))) /
                boxIterIntegral D a b (fun x ↦ Real.exp
                  (-blockKernelPotential W (linBlock M) α y c t x))) := by
  have hB : ∀ j : Fin m, Continuous (linBlock M j) := continuous_linBlock M
  have hg : Continuous fun x : Fin D → ℝ ↦ ∑ i, w i * dW i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdW i)
  exact hasDerivAt_jointDerivative_mean hlt w
    (Φ := blockKernelPotential W (linBlock M) α y c)
    (Φ₁ := blockKernelForce (linBlock M) α y c)
    (J := fun (_ : ℝ) (x : Fin D → ℝ) ↦ ∑ i, w i * dW i x)
    (Jt := fun (_ : ℝ) (_ : Fin D → ℝ) ↦ (0 : ℝ))
    (dΦ := fibreForceCoordLin dW M α y c t) (dJ := ddw)
    (continuous_blockKernelPotential hW hB α y c) (continuous_blockKernelForce hB α y c)
    (hg.comp continuous_snd) continuous_const
    (fun τ x ↦ hasDerivAt_blockKernelPotential W (linBlock M) α y c τ x)
    (fun τ _ ↦ hasDerivAt_const τ _) t
    (continuous_fibreForceCoordLin hdW M α y c t) hddw
    (hasDerivAt_blockKernelPotential_coordLin hWd M α y c t) hgd
    (fun x ↦ by
      rw [sum_mul_fibreForceCoordLin dW M α y c w hlift t x]
      ring)

/-! ## Section 4 (`LBL4`). The two sides of the response -/

/-- **`LBL4` (`linBlock_fineForce_mean_response_sandwich`).** THE TWO SIDES: FROM a midpoint
    modulus `κ > 0` of the fibre potential at the time `t` on the box and an `L`-Lipschitz fine
    force along the lift on the box, the response `Dv` of the mean of the fine force lies
    between the value with the variance replaced by `L² / κ` and the value with it replaced by
    `0`. -/
theorem linBlock_fineForce_mean_response_sandwich {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {dW ddw : Fin D → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hdW : ∀ i, Continuous (dW i)) (hddw : ∀ i, Continuous (ddw i))
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (w : Fin D → ℝ)
    (hlift : ∀ j : Fin m, ∑ i : Fin D, M j i * w i = c j)
    (hgd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ ∑ k, w k * dW k (Function.update x i r))
        (ddw i (Function.update x i s)) s) (t : ℝ)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W (linBlock M) α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W (linBlock M) α y c t x +
            blockKernelPotential W (linBlock M) α y c t x') / 2 -
          (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(∑ i, w i * dW i x) - ∑ i, w i * dW i x'| ≤
        L * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2)) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b
        (blockKernelPotential W (linBlock M) α y c τ) (fun x ↦ ∑ i, w i * dW i x)) Dv t ∧
      (b - a) *
            (boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
                (fun x ↦ (0 : ℝ) + ∑ i, w i * ddw i x) - L ^ 2 / κ) -
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ (∑ k, w k * dW k (Function.update x i b)) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ (∑ k, w k * dW k (Function.update x i a)) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp
                (-blockKernelPotential W (linBlock M) α y c t x))) +
          boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
              (fun x ↦ ∑ i, w i * dW i x) *
            ∑ i, w i *
              ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i b))) -
                  boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i a)))) /
                boxIterIntegral D a b (fun x ↦ Real.exp
                  (-blockKernelPotential W (linBlock M) α y c t x))) ≤
        (b - a) * Dv ∧
      (b - a) * Dv ≤
        (b - a) * boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
            (fun x ↦ (0 : ℝ) + ∑ i, w i * ddw i x) -
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ (∑ k, w k * dW k (Function.update x i b)) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ (∑ k, w k * dW k (Function.update x i a)) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp
                (-blockKernelPotential W (linBlock M) α y c t x))) +
          boxProbExpect D a b (blockKernelPotential W (linBlock M) α y c t)
              (fun x ↦ ∑ i, w i * dW i x) *
            ∑ i, w i *
              ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i b))) -
                  boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (linBlock M) α y c t (Function.update x i a)))) /
                boxIterIntegral D a b (fun x ↦ Real.exp
                  (-blockKernelPotential W (linBlock M) α y c t x))) := by
  have hB : ∀ j : Fin m, Continuous (linBlock M j) := continuous_linBlock M
  have hg : Continuous fun x : Fin D → ℝ ↦ ∑ i, w i * dW i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdW i)
  exact jointDerivative_mean_response_sandwich hlt w
    (Φ := blockKernelPotential W (linBlock M) α y c)
    (Φ₁ := blockKernelForce (linBlock M) α y c)
    (J := fun (_ : ℝ) (x : Fin D → ℝ) ↦ ∑ i, w i * dW i x)
    (Jt := fun (_ : ℝ) (_ : Fin D → ℝ) ↦ (0 : ℝ))
    (dΦ := fibreForceCoordLin dW M α y c t) (dJ := ddw)
    (continuous_blockKernelPotential hW hB α y c) (continuous_blockKernelForce hB α y c)
    (hg.comp continuous_snd) continuous_const
    (fun τ x ↦ hasDerivAt_blockKernelPotential W (linBlock M) α y c τ x)
    (fun τ _ ↦ hasDerivAt_const τ _) t
    (continuous_fibreForceCoordLin hdW M α y c t) hddw
    (hasDerivAt_blockKernelPotential_coordLin hWd M α y c t) hgd
    (fun x ↦ by
      rw [sum_mul_fibreForceCoordLin dW M α y c w hlift t x]
      ring)
    hκ hL hsc hlip

end

end Aperanton.IntegratedSliceStiffnessAlongAnyLiftOfALinearBlockMap4D
