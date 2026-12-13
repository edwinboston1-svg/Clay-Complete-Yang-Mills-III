/-
  Aperanton.IntegratedSliceLiftFormulaInEveryDirectionKernelFree4D
  The lift formula of the integrated slice along EVERY direction `c` of a block, at the identity
  block map: the first variation of the effective potential of a box is the fibre mean of the
  fine force along `c` plus a face term, and the fibre mean of the fine force along `c` has
  along the coarse line the derivative (mean fine curvature along `c`) minus (variance of the
  fine force along `c`) plus face terms. The sharpness of the kernel does not occur.
-/
import Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
import Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

/-!
# The lift formula along every direction of a block: the kernel drops out

## What it binds

The box mean `boxProbExpect`, the effective potential `boxMarginalNegLog`, the block kernel of
root 984 (`blockKernelPotential`, `blockKernelForce`) at the identity block map with a line
along ANY direction `c`, the response of a box mean to a parameter (root 983), and the
Schwinger-Dyson identity of a box along a direction (root 991, `boxProbExpect_dir_ibp`).

## What the module proves

* `LFE0` (`fibreForceCoord`, `continuous_fibreForceCoord`,
  `hasDerivAt_blockKernelPotential_coord`). THE FIBRE FORCE IN EVERY COORDINATE: the fibre
  potential `W x + (α / 2) Σ_j (y_j + t c_j − x_j)²` has along the coordinate `i` the derivative
  `∂_i W − α (y_i + t c_i − x_i)`.
* `LFE1` (`sum_mul_fibreForceCoord`). THE FIBRE FORCE ALONG `c` IS THE FINE FORCE ALONG `c` MINUS
  THE KERNEL FORCE: `Σ_i c_i (fibre force)_i = Σ_i c_i ∂_i W − blockKernelForce`.
* `LFE2` (`dir_kernelForce_mean_eq`). THE MEAN KERNEL FORCE IS THE MEAN FINE FORCE ALONG `c` PLUS
  THE FACE TERM: `(b − a) E[kernel force] = (b − a) E[∂_c W] + S₀`, `S₀` the sum over the
  coordinates of `c_i` times the difference of the two frozen integrals of the weight over the
  normaliser.
* `LFE3` (`dir_boxMarginal_first_variation`). THE FIRST VARIATION OF THE INTEGRATED SLICE ALONG
  `c`: the effective potential of the box has along the line a derivative `Dv` with
  `(b − a) Dv = (b − a) E[∂_c W] + S₀`.
* `LFE4` (`hasDerivAt_dir_fineForce_mean`). THE RESPONSE OF THE MEAN FINE FORCE ALONG `c`: THE
  KERNEL DROPS OUT. FROM the coordinate derivatives of the fine force along `c`: the fibre
  mean of `∂_c W` has along the coarse line a derivative `Dv` with
  `(b − a) Dv = (b − a) (E[∂_c ∂_c W] − Var(∂_c W)) − S_g + E[∂_c W] S₀`,
  `S_g` the face term of the fine force.

## How it meets the other roots

Root 984 holds the first variation as the fibre mean of the kernel force and the stiffness as
`α |c|² − α² Var(h)`. Here the same quantities are read through the FINE weight alone: the
classical term is the mean fine curvature along the lift, the one-loop term is minus the
variance of the fine force along the lift, and the kernel's sharpness is in neither. That is
the form of part (d1) and (d2) of the rung tool (Task B1 of the plan of the seven
statements): the stiffness of the integrated slice in a coarse direction is the fine
stiffness along its lift minus the variance of the fine force. At the identity block map the
lift of `c` is `c`. The count read from root 961 stays seven.

## Its strength

Identities. `LFE0` takes the derivative of the fine weight along every coordinate at every
point. `LFE4` takes the fine force along `c` (`dcW`, equal to `Σ_i c_i ∂_i W` at every point)
and its coordinate derivatives as data; no derivative of a finite sum is formed. The face
terms are explicit and are not bounded here. The identities are multiplied through by
`b − a`: no division occurs.

## The domain of the theorems

Every dimension, every box with `a < b`, every direction `c`, every sharpness `α`, every `y`,
every time; the identity block map.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceLiftFormulaInEveryDirectionKernelFree4D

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

noncomputable section

/-! ## Section 0 (`LFE0`). The fibre force in every coordinate -/

/-- The force of the fibre potential along the coordinate `i`, at the identity block map. -/
def fibreForceCoord {D : ℕ} (dW : Fin D → (Fin D → ℝ) → ℝ) (α : ℝ) (y c : Fin D → ℝ)
    (t : ℝ) (i : Fin D) (x : Fin D → ℝ) : ℝ :=
  dW i x - α * (y i + t * c i - x i)

/-- **`LFE0` (`continuous_fibreForceCoord`).** The fibre force in a coordinate is continuous. -/
theorem continuous_fibreForceCoord {D : ℕ} {dW : Fin D → (Fin D → ℝ) → ℝ}
    (hdW : ∀ i, Continuous (dW i)) (α : ℝ) (y c : Fin D → ℝ) (t : ℝ) (i : Fin D) :
    Continuous (fibreForceCoord dW α y c t i) := by
  unfold fibreForceCoord
  exact (hdW i).sub (continuous_const.mul (continuous_const.sub (continuous_apply i)))

/-- **`LFE0` (`hasDerivAt_blockKernelPotential_coord`).** THE FIBRE FORCE IN EVERY COORDINATE:
    the derivative of the fibre potential along the coordinate `i` is the fibre force. -/
theorem hasDerivAt_blockKernelPotential_coord {D : ℕ} {W : (Fin D → ℝ) → ℝ}
    {dW : Fin D → (Fin D → ℝ) → ℝ}
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (α : ℝ) (y c : Fin D → ℝ) (t : ℝ) (i : Fin D) (x : Fin D → ℝ) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
        (Function.update x i r))
      (fibreForceCoord dW α y c t i (Function.update x i s)) s := by
  have hsplit : ∀ r : ℝ, ∑ j : Fin D, (y j + t * c j - Function.update x i r j) ^ 2 =
      (y i + t * c i - r) ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (y j + t * c j - x j) ^ 2 := by
    intro r
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfun : (fun r : ℝ ↦ blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
        α y c t (Function.update x i r)) =
      fun r ↦ W (Function.update x i r) + (α / 2) *
        ((y i + t * c i - r) * (y i + t * c i - r) +
          ∑ j ∈ Finset.univ.erase i, (y j + t * c j - x j) ^ 2) := by
    funext r
    have hP : blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
          (Function.update x i r) =
        W (Function.update x i r) +
          (α / 2) * ∑ j : Fin D, (y j + t * c j - Function.update x i r j) ^ 2 := rfl
    rw [hP, hsplit r, pow_two]
  rw [hfun]
  have h1 : HasDerivAt (fun r : ℝ ↦ y i + t * c i - r) (-1) s :=
    (hasDerivAt_id' s).const_sub (y i + t * c i)
  have h2 := ((h1.mul h1).add_const
    (∑ j ∈ Finset.univ.erase i, (y j + t * c j - x j) ^ 2)).const_mul (α / 2)
  have h3 := (hWd i x s).add h2
  refine h3.congr_deriv ?_
  unfold fibreForceCoord
  rw [Function.update_self]
  ring

/-! ## Section 1 (`LFE1`). The fibre force along `c` -/

/-- **`LFE1` (`sum_mul_fibreForceCoord`).** THE FIBRE FORCE ALONG `c` IS THE FINE FORCE ALONG `c`
    MINUS THE KERNEL FORCE. -/
theorem sum_mul_fibreForceCoord {D : ℕ} (dW : Fin D → (Fin D → ℝ) → ℝ) (α : ℝ)
    (y c : Fin D → ℝ) (t : ℝ) (x : Fin D → ℝ) :
    ∑ i, c i * fibreForceCoord dW α y c t i x =
      (∑ i, c i * dW i x) -
        blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x := by
  have hK : blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x =
      α * ∑ j : Fin D, c j * (y j + t * c j - x j) := rfl
  rw [hK]
  unfold fibreForceCoord
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ## Section 2 (`LFE2`, `LFE3`). The first variation along `c` -/

/-- **`LFE2` (`dir_kernelForce_mean_eq`).** THE MEAN KERNEL FORCE IS THE MEAN FINE FORCE ALONG
    `c` PLUS THE FACE TERM, multiplied through by `b − a`. -/
theorem dir_kernelForce_mean_eq {a b : ℝ} (hlt : a < b) {D : ℕ}
    {W : (Fin D → ℝ) → ℝ} {dW : Fin D → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hdW : ∀ i, Continuous (dW i))
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (α : ℝ) (y c : Fin D → ℝ) (t : ℝ) :
    (b - a) * boxProbExpect D a b
        (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
        (blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t) =
      (b - a) * boxProbExpect D a b
          (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
          (fun x ↦ ∑ i, c i * dW i x) +
        ∑ i, c i *
          ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                  (Function.update x i b))) -
              boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                  (Function.update x i a)))) /
            boxIterIntegral D a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
                α y c t x))) := by
  have hB : ∀ j : Fin D, Continuous fun z : Fin D → ℝ ↦ z j := fun j ↦ continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y c
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c) hΦ t
  have hfK := continuous_param_slice
    (blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c)
    (continuous_blockKernelForce hB α y c) t
  have hdc : Continuous fun x : Fin D → ℝ ↦ ∑ i, c i * dW i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdW i)
  have hsd : (b - a) * boxProbExpect D a b
        (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
        (fun x ↦ ∑ i, c i * ((0 : ℝ) - 1 * fibreForceCoord dW α y c t i x)) =
      ∑ i, c i *
        ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
              (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                (Function.update x i b))) -
            boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
              (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                (Function.update x i a)))) /
          boxIterIntegral D a b (fun x ↦ Real.exp
            (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x))) :=
    boxProbExpect_dir_ibp hlt c (g := fun _ ↦ 1) (du := fibreForceCoord dW α y c t)
      (dg := fun _ _ ↦ 0) hU (continuous_fibreForceCoord hdW α y c t) continuous_const
      (fun _ ↦ continuous_const) (hasDerivAt_blockKernelPotential_coord hWd α y c t)
      (fun _ _ s ↦ hasDerivAt_const s 1)
  have efun : (fun x : Fin D → ℝ ↦
        ∑ i, c i * ((0 : ℝ) - 1 * fibreForceCoord dW α y c t i x)) =
      fun x ↦ blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x -
        ∑ i, c i * dW i x := by
    funext x
    have hs := sum_mul_fibreForceCoord dW α y c t x
    have e1 : ∑ i, c i * ((0 : ℝ) - 1 * fibreForceCoord dW α y c t i x) =
        -∑ i, c i * fibreForceCoord dW α y c t i x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [e1, hs]
    ring
  rw [efun, boxProbExpect_sub
    (φ := blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
    (ψ := fun x ↦ ∑ i, c i * dW i x) hU hfK hdc] at hsd
  linear_combination hsd

/-- **`LFE3` (`dir_boxMarginal_first_variation`).** THE FIRST VARIATION OF THE INTEGRATED SLICE
    ALONG `c`: the effective potential of the box has along the coarse line a derivative `Dv`
    with `(b − a) Dv = (b − a) E[∂_c W] + S₀`. -/
theorem dir_boxMarginal_first_variation {a b : ℝ} (hlt : a < b) {D : ℕ}
    {W : (Fin D → ℝ) → ℝ} {dW : Fin D → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hdW : ∀ i, Continuous (dW i))
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (α : ℝ) (y c : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ boxMarginalNegLog D a b
          (fun x σ ↦ blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
            α y c σ x) τ) Dv t ∧
      (b - a) * Dv =
        (b - a) * boxProbExpect D a b
            (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
            (fun x ↦ ∑ i, c i * dW i x) +
          ∑ i, c i *
            ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                  (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                    (Function.update x i b))) -
                boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                  (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                    (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp
                (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
                  α y c t x))) :=
  ⟨_, blockKernel_boxMarginal_first_variation hlt hW
      (fun j : Fin D ↦ continuous_apply j) α y c t,
    dir_kernelForce_mean_eq hlt hW hdW hWd α y c t⟩

/-! ## Section 3 (`LFE4`). The response of the mean fine force along `c` -/

/-- **`LFE4` (`hasDerivAt_dir_fineForce_mean`).** THE RESPONSE OF THE MEAN FINE FORCE ALONG `c`:
    THE KERNEL DROPS OUT. The fibre mean of the fine force along `c` has along the coarse line
    a derivative `Dv` with
    `(b − a) Dv = (b − a) (E[∂_c ∂_c W] − Var(∂_c W)) − S_g + E[∂_c W] S₀`. -/
theorem hasDerivAt_dir_fineForce_mean {a b : ℝ} (hlt : a < b) {D : ℕ}
    {W dcW : (Fin D → ℝ) → ℝ} {dW ddcW : Fin D → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hdW : ∀ i, Continuous (dW i))
    (hdcW : Continuous dcW) (hddcW : ∀ i, Continuous (ddcW i))
    (hWd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ W (Function.update x i r)) (dW i (Function.update x i s)) s)
    (c : Fin D → ℝ) (hdc : ∀ x, dcW x = ∑ i, c i * dW i x)
    (hdcd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ dcW (Function.update x i r))
        (ddcW i (Function.update x i s)) s)
    (α : ℝ) (y : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ boxProbExpect D a b
          (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c τ) dcW)
        Dv t ∧
      (b - a) * Dv =
        (b - a) *
            (boxProbExpect D a b
                (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
                (fun x ↦ ∑ i, c i * ddcW i x) -
              (boxProbExpect D a b
                  (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
                  (fun x ↦ dcW x ^ 2) -
                boxProbExpect D a b
                  (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
                  dcW ^ 2)) -
          ∑ i, c i *
            ((boxIterIntegral D a b (fun x ↦ dcW (Function.update x i b) * Real.exp
                  (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                    (Function.update x i b))) -
                boxIterIntegral D a b (fun x ↦ dcW (Function.update x i a) * Real.exp
                  (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                    (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp
                (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
                  α y c t x))) +
          boxProbExpect D a b
              (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t) dcW *
            ∑ i, c i *
              ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                      (Function.update x i b))) -
                  boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                    (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                      (Function.update x i a)))) /
                boxIterIntegral D a b (fun x ↦ Real.exp
                  (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
                    α y c t x))) := by
  have hB : ∀ j : Fin D, Continuous fun z : Fin D → ℝ ↦ z j := fun j ↦ continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y c
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c) hΦ t
  have hfK := continuous_param_slice
    (blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c)
    (continuous_blockKernelForce hB α y c) t
  have hcurv : Continuous fun x : Fin D → ℝ ↦ ∑ i, c i * ddcW i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hddcW i)
  have hresp := hasDerivAt_boxProbExpect_observable hlt D
    (Φ := blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c)
    (Φ₁ := blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c)
    (g := fun _ ↦ dcW) (g₁ := fun _ _ ↦ 0)
    hΦ (continuous_blockKernelForce hB α y c)
    (hdcW.comp continuous_snd) continuous_const
    (hasDerivAt_blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c)
    (fun τ x ↦ hasDerivAt_const τ (dcW x)) t
  have h0 := boxProbExpect_const hlt hU (0 : ℝ)
  have hsd := boxProbExpect_dir_ibp hlt c (g := dcW)
    (du := fibreForceCoord dW α y c t) (dg := ddcW) hU
    (continuous_fibreForceCoord hdW α y c t) hdcW hddcW
    (hasDerivAt_blockKernelPotential_coord hWd α y c t) hdcd
  have efun : (fun x : Fin D → ℝ ↦
        ∑ i, c i * (ddcW i x - dcW x * fibreForceCoord dW α y c t i x)) =
      fun x ↦ (∑ i, c i * ddcW i x) -
        (dcW x ^ 2 - dcW x *
          blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x) := by
    funext x
    have hs := sum_mul_fibreForceCoord dW α y c t x
    have e1 : ∑ i, c i * (ddcW i x - dcW x * fibreForceCoord dW α y c t i x) =
        (∑ i, c i * ddcW i x) - dcW x * ∑ i, c i * fibreForceCoord dW α y c t i x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [e1, hs, ← hdc x]
    ring
  rw [efun, boxProbExpect_sub (φ := fun x ↦ ∑ i, c i * ddcW i x)
      (ψ := fun x ↦ dcW x ^ 2 - dcW x *
        blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x) hU hcurv
      ((hdcW.pow 2).sub (hdcW.mul hfK)),
    boxProbExpect_sub (φ := fun x ↦ dcW x ^ 2)
      (ψ := fun x ↦ dcW x *
        blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x) hU
      (hdcW.pow 2) (hdcW.mul hfK)] at hsd
  have hI2 := dir_kernelForce_mean_eq hlt hW hdW hWd α y c t
  have edc : (fun x : Fin D → ℝ ↦ ∑ i, c i * dW i x) = dcW := by
    funext x
    exact (hdc x).symm
  rw [edc] at hI2
  have key : (b - a) *
        (boxProbExpect D a b
            (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
            (fun _ ↦ (0 : ℝ)) -
          (boxProbExpect D a b
              (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
              (fun x ↦ dcW x *
                blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t x) -
            boxProbExpect D a b
                (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
                dcW *
              boxProbExpect D a b
                (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
                (blockKernelForce (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t))) =
      (b - a) *
          (boxProbExpect D a b
              (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
              (fun x ↦ ∑ i, c i * ddcW i x) -
            (boxProbExpect D a b
                (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
                (fun x ↦ dcW x ^ 2) -
              boxProbExpect D a b
                (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t)
                dcW ^ 2)) -
        ∑ i, c i *
          ((boxIterIntegral D a b (fun x ↦ dcW (Function.update x i b) * Real.exp
                (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                  (Function.update x i b))) -
              boxIterIntegral D a b (fun x ↦ dcW (Function.update x i a) * Real.exp
                (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                  (Function.update x i a)))) /
            boxIterIntegral D a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
                α y c t x))) +
        boxProbExpect D a b
            (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t) dcW *
          ∑ i, c i *
            ((boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                  (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                    (Function.update x i b))) -
                boxIterIntegral D a b (fun x ↦ (1 : ℝ) * Real.exp
                  (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t
                    (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp
                (-blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j)
                  α y c t x))) := by
    rw [h0]
    linear_combination (-1 : ℝ) * hsd +
      boxProbExpect D a b
          (blockKernelPotential W (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c t) dcW *
        hI2
  exact ⟨_, hresp, key⟩

end

end Aperanton.IntegratedSliceLiftFormulaInEveryDirectionKernelFree4D
