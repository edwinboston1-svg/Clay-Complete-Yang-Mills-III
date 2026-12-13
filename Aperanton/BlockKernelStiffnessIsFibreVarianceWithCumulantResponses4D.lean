/-
  Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
  A fine weight on a box tied to a coarse point by a Gaussian kernel through a block map `B`.
  Along a coarse line the stiffness of the marginal of the box is `α |c|² − α² Var(h)`, `h`
  the block variable along the line; its derivative along the line is `−α³` times the third
  cumulant of `h`, and its derivative in a dial of the fine weight is `α²` times the mixed
  third moment of `h`, `h` and the dial's observable.
-/
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

/-!
# The stiffness under a block kernel is a fibre variance; its two cumulant responses

## What it binds

The box mean `boxProbExpect`, the effective potential `boxMarginalNegLog` (root 848), the
responses of a box mean and of a box variance to a parameter (root 983), and the variance
bound of a Lipschitz function under a midpoint convex box density (root 874).

## What the module proves

* `BKS0` (`boxProbExpect_affine`, `boxProbExpect_mul_affine`, `boxCovariance_affine_right`,
  `boxVariance_affine`). AFFINE IMAGES UNDER A BOX MEAN: the mean of `A + B h`; the covariance
  of `g` with `A + B h` is `B` times the covariance with `h`; the variance of `A + B h` is
  `B²` times the variance of `h`.
* `BKS1` (`blockVariable`, `blockKernelPotential`, `blockKernelForce`,
  `blockKernelForce_affine`, `hasDerivAt_blockKernelPotential`,
  `hasDerivAt_blockKernelForce`, `continuous_blockKernelPotential`,
  `continuous_blockKernelForce`). THE BLOCK KERNEL: a fine weight `W` on `ℝ^D`, a block map
  `B : ℝ^D → ℝ^m` (any continuous map), the potential
  `W x + (α / 2) Σ_j (y_j + τ c_j − B_j x)²`; its derivative along the line is the force
  `α (p_τ − h x)`, `h = Σ_j c_j B_j` the block variable and `p_τ = Σ_j c_j (y_j + τ c_j)`.
* `BKS2` (`blockKernel_boxMarginal_first_variation`,
  `blockKernel_boxMarginal_second_variation`). THE STIFFNESS IS A FIBRE VARIANCE: the first
  variation of the marginal of the box along the line is the box mean of the force, and its
  derivative is `α |c|² − α² (E[h²] − E[h]²)`, the means under the fibre at the point.
* `BKS3` (`blockKernel_stiffness_third_variation`). THE THIRD VARIATION: the stiffness
  `α |c|² − α² Var_τ(h)` has along the line the derivative
  `−α³ (E[h³] − 3 E[h²] E[h] + 2 E[h]³)`: minus `α³` times the third cumulant of the block
  variable under the fibre.
* `BKS4` (`dial_stiffness_response`). THE DIAL RESPONSE: for a base potential `V` and a dial
  observable `R`, the stiffness `α S − α² Var_{V + λ R}(h)` has in the dial the derivative
  `α² ((E[h² R] − E[h²] E[R]) − 2 E[h] (E[h R] − E[h] E[R]))`.
* `BKS5` (`blockKernel_stiffness_sandwich`). THE TWO SIDES: FROM the midpoint convexity of the
  fibre potential on the box with a modulus `κ > 0` and an `L`-Lipschitz block variable, the
  stiffness lies between `α |c|² − α² L² / κ` and `α |c|²`.

## How it meets the other roots

Root 983 holds the case of the identity block map, with the parallel sum as the lower end.
Here the block map is any continuous map, so the block average of a chart and its curved
corrections are admitted. Parts (d1) and (d3) of the rung tool (Task B1 of the plan of the
seven statements) are statements about this stiffness: `BKS3` says that the clause of (d1)
on the third derivatives is a bound of the third cumulant of the block variable under the
fibre, at the order `κ / α³`; `BKS4` says that the share of a region of (d3) is the mixed
third moment of the block variable with the region's action. Roots 978 and 979 are the upper
end of `BKS5` for one coarse link of the lattice under Wilson's measure. The count read from
root 961 stays seven.

## Its strength

`BKS1` to `BKS4` take the continuity of the fine weight, of the block map and of the dial
observable, and nothing else: they are identities. `BKS5` takes the modulus of the fibre
potential and the Lipschitz constant of the block variable as hypotheses. No statement of
the module bounds a third cumulant.

## The domain of the theorems

Every dimension `D` of the fine block and `m` of the coarse block, every box with `a < b`,
every sharpness `α` (`BKS5` at every `α`), every `y`, `c`, every parameter value.
-/

set_option autoImplicit false

namespace Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

noncomputable section

/-! ## Section 0 (`BKS0`). Affine images under a box mean -/

/-- **`BKS0` (`boxProbExpect_affine`).** The box mean of `A + B h`. -/
theorem boxProbExpect_affine {a b : ℝ} (hlt : a < b) {D : ℕ} {U h : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hh : Continuous h) (A B : ℝ) :
    boxProbExpect D a b U (fun x ↦ A + B * h x) = A + B * boxProbExpect D a b U h := by
  rw [boxProbExpect_add (φ := fun _ ↦ A) (ψ := fun x ↦ B * h x) hU continuous_const
      (continuous_const.mul hh),
    boxProbExpect_const hlt hU A, boxProbExpect_const_mul hU hh B]

/-- **`BKS0` (`boxProbExpect_mul_affine`).** The box mean of `g (A + B h)`. -/
theorem boxProbExpect_mul_affine {a b : ℝ} {D : ℕ} {U g h : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hg : Continuous g) (hh : Continuous h) (A B : ℝ) :
    boxProbExpect D a b U (fun x ↦ g x * (A + B * h x)) =
      A * boxProbExpect D a b U g + B * boxProbExpect D a b U (fun x ↦ g x * h x) := by
  have hfun : (fun x : Fin D → ℝ ↦ g x * (A + B * h x)) =
      fun x ↦ A * g x + B * (g x * h x) := by
    funext x
    ring
  rw [hfun, boxProbExpect_add (φ := fun x ↦ A * g x) (ψ := fun x ↦ B * (g x * h x)) hU
      (continuous_const.mul hg) (continuous_const.mul (hg.mul hh)),
    boxProbExpect_const_mul hU hg A,
    boxProbExpect_const_mul (φ := fun x ↦ g x * h x) hU (hg.mul hh) B]

/-- **`BKS0` (`boxCovariance_affine_right`).** The covariance of `g` with `A + B h` is `B`
    times the covariance of `g` with `h`. -/
theorem boxCovariance_affine_right {a b : ℝ} (hlt : a < b) {D : ℕ}
    {U g h : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hg : Continuous g) (hh : Continuous h)
    (A B : ℝ) :
    boxProbExpect D a b U (fun x ↦ g x * (A + B * h x)) -
        boxProbExpect D a b U g * boxProbExpect D a b U (fun x ↦ A + B * h x) =
      B * (boxProbExpect D a b U (fun x ↦ g x * h x) -
        boxProbExpect D a b U g * boxProbExpect D a b U h) := by
  rw [boxProbExpect_mul_affine hU hg hh A B, boxProbExpect_affine hlt hU hh A B]
  ring

/-- **`BKS0` (`boxVariance_affine`).** The variance of `A + B h` is `B²` times the variance of
    `h`. -/
theorem boxVariance_affine {a b : ℝ} (hlt : a < b) {D : ℕ} {U h : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hh : Continuous h) (A B : ℝ) :
    boxProbExpect D a b U (fun x ↦ (A + B * h x) ^ 2) -
        boxProbExpect D a b U (fun x ↦ A + B * h x) ^ 2 =
      B ^ 2 * (boxProbExpect D a b U (fun x ↦ h x ^ 2) - boxProbExpect D a b U h ^ 2) := by
  have hfun : (fun x : Fin D → ℝ ↦ (A + B * h x) ^ 2) =
      fun x ↦ A ^ 2 + ((2 * A * B) * h x + B ^ 2 * h x ^ 2) := by
    funext x
    ring
  rw [hfun, boxProbExpect_add (φ := fun _ ↦ A ^ 2)
      (ψ := fun x ↦ (2 * A * B) * h x + B ^ 2 * h x ^ 2) hU continuous_const
      ((continuous_const.mul hh).add (continuous_const.mul (hh.pow 2))),
    boxProbExpect_add (φ := fun x ↦ (2 * A * B) * h x) (ψ := fun x ↦ B ^ 2 * h x ^ 2) hU
      (continuous_const.mul hh) (continuous_const.mul (hh.pow 2)),
    boxProbExpect_const hlt hU (A ^ 2), boxProbExpect_const_mul hU hh (2 * A * B),
    boxProbExpect_const_mul (φ := fun x ↦ h x ^ 2) hU (hh.pow 2) (B ^ 2),
    boxProbExpect_affine hlt hU hh A B]
  ring

/-! ## Section 1 (`BKS1`). The block kernel -/

/-- The block variable along `c`: `Σ_j c_j B_j x`. -/
def blockVariable {D m : ℕ} (B : Fin m → (Fin D → ℝ) → ℝ) (c : Fin m → ℝ)
    (x : Fin D → ℝ) : ℝ :=
  ∑ j : Fin m, c j * B j x

/-- A fine weight `W` tied through the block map `B` to the point `y + τ c` of a coarse line
    by a Gaussian kernel of the sharpness `α`. -/
def blockKernelPotential {D m : ℕ} (W : (Fin D → ℝ) → ℝ) (B : Fin m → (Fin D → ℝ) → ℝ)
    (α : ℝ) (y c : Fin m → ℝ) (τ : ℝ) (x : Fin D → ℝ) : ℝ :=
  W x + (α / 2) * ∑ j : Fin m, (y j + τ * c j - B j x) ^ 2

/-- The derivative of `blockKernelPotential` in the parameter of the line. -/
def blockKernelForce {D m : ℕ} (B : Fin m → (Fin D → ℝ) → ℝ) (α : ℝ) (y c : Fin m → ℝ)
    (τ : ℝ) (x : Fin D → ℝ) : ℝ :=
  α * ∑ j : Fin m, c j * (y j + τ * c j - B j x)

/-- The block variable is continuous for a continuous block map. -/
theorem continuous_blockVariable {D m : ℕ} {B : Fin m → (Fin D → ℝ) → ℝ}
    (hB : ∀ j, Continuous (B j)) (c : Fin m → ℝ) : Continuous (blockVariable B c) := by
  unfold blockVariable
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hB j)

/-- **`BKS1` (`blockKernelForce_affine`).** The force is an affine image of the block
    variable: `α p_τ − α h x`. -/
theorem blockKernelForce_affine {D m : ℕ} (B : Fin m → (Fin D → ℝ) → ℝ) (α : ℝ)
    (y c : Fin m → ℝ) (τ : ℝ) (x : Fin D → ℝ) :
    blockKernelForce B α y c τ x =
      α * ∑ j : Fin m, c j * (y j + τ * c j) + (-α) * blockVariable B c x := by
  unfold blockKernelForce blockVariable
  have h : ∑ j : Fin m, c j * (y j + τ * c j - B j x) =
      ∑ j : Fin m, c j * (y j + τ * c j) - ∑ j : Fin m, c j * B j x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  ring

/-- **`BKS1` (`hasDerivAt_blockKernelPotential`).** The derivative of the block kernel
    potential along the line is the force. -/
theorem hasDerivAt_blockKernelPotential {D m : ℕ} (W : (Fin D → ℝ) → ℝ)
    (B : Fin m → (Fin D → ℝ) → ℝ) (α : ℝ) (y c : Fin m → ℝ) (τ : ℝ) (x : Fin D → ℝ) :
    HasDerivAt (fun σ : ℝ ↦ blockKernelPotential W B α y c σ x)
      (blockKernelForce B α y c τ x) τ :=
  hasDerivAt_kernelLinePotential (fun _ ↦ W x) α y c τ (fun j ↦ B j x)

/-- **`BKS1` (`hasDerivAt_blockKernelForce`).** The derivative of the force along the line is
    the constant `α |c|²`. -/
theorem hasDerivAt_blockKernelForce {D m : ℕ} (B : Fin m → (Fin D → ℝ) → ℝ) (α : ℝ)
    (y c : Fin m → ℝ) (τ : ℝ) (x : Fin D → ℝ) :
    HasDerivAt (fun σ : ℝ ↦ blockKernelForce B α y c σ x) (α * ∑ j : Fin m, c j ^ 2) τ :=
  hasDerivAt_kernelLineForce α y c τ (fun j ↦ B j x)

/-- The block kernel potential is jointly continuous. -/
theorem continuous_blockKernelPotential {D m : ℕ} {W : (Fin D → ℝ) → ℝ}
    {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hB : ∀ j, Continuous (B j))
    (α : ℝ) (y c : Fin m → ℝ) :
    Continuous fun p : ℝ × (Fin D → ℝ) ↦ blockKernelPotential W B α y c p.1 p.2 := by
  unfold blockKernelPotential
  refine (hW.comp continuous_snd).add (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hj : Continuous fun p : ℝ × (Fin D → ℝ) ↦ y j + p.1 * c j - B j p.2 :=
    (continuous_const.add (continuous_fst.mul continuous_const)).sub
      ((hB j).comp continuous_snd)
  exact hj.pow 2

/-- The force is jointly continuous. -/
theorem continuous_blockKernelForce {D m : ℕ} {B : Fin m → (Fin D → ℝ) → ℝ}
    (hB : ∀ j, Continuous (B j)) (α : ℝ) (y c : Fin m → ℝ) :
    Continuous fun p : ℝ × (Fin D → ℝ) ↦ blockKernelForce B α y c p.1 p.2 := by
  unfold blockKernelForce
  refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
  exact continuous_const.mul ((continuous_const.add (continuous_fst.mul continuous_const)).sub
    ((hB j).comp continuous_snd))

/-! ## Section 2 (`BKS2`). The stiffness is a fibre variance -/

/-- **`BKS2` (`blockKernel_boxMarginal_first_variation`).** The first variation of the marginal
    of the box along the line is the box mean of the force. -/
theorem blockKernel_boxMarginal_first_variation {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j)) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxMarginalNegLog D a b (fun x σ ↦ blockKernelPotential W B α y c σ x) τ)
      (boxProbExpect D a b (blockKernelPotential W B α y c t) (blockKernelForce B α y c t)) t :=
  hasDerivAt_boxMarginalNegLog_of_continuous hlt D
    (Φ := blockKernelPotential W B α y c) (Φ₁ := blockKernelForce B α y c)
    (continuous_blockKernelPotential hW hB α y c) (continuous_blockKernelForce hB α y c)
    (hasDerivAt_blockKernelPotential W B α y c) t

/-- **`BKS2` (`blockKernel_boxMarginal_second_variation`).** THE STIFFNESS IS A FIBRE VARIANCE:
    the box mean of the force has along the line the derivative `α |c|² − α² Var(h)`, the
    variance of the block variable under the fibre at the point. -/
theorem blockKernel_boxMarginal_second_variation {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j)) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxProbExpect D a b (blockKernelPotential W B α y c τ)
        (blockKernelForce B α y c τ))
      (α * ∑ j : Fin m, c j ^ 2 -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2)) t := by
  have hΦ := continuous_blockKernelPotential hW hB α y c
  have hU := continuous_param_slice (blockKernelPotential W B α y c) hΦ t
  have hh := continuous_blockVariable hB c
  have h := hasDerivAt_boxProbExpect_potentialDeriv hlt D
    (Φ := blockKernelPotential W B α y c) (Φ₁ := blockKernelForce B α y c)
    (Φ₂ := fun _ _ ↦ α * ∑ j : Fin m, c j ^ 2)
    hΦ (continuous_blockKernelForce hB α y c) continuous_const
    (hasDerivAt_blockKernelPotential W B α y c) (hasDerivAt_blockKernelForce B α y c) t
  have e1 : (fun x : Fin D → ℝ ↦ blockKernelForce B α y c t x ^ 2) =
      fun x ↦ (α * ∑ j : Fin m, c j * (y j + t * c j) + (-α) * blockVariable B c x) ^ 2 := by
    funext x
    rw [blockKernelForce_affine]
  have e2 : blockKernelForce B α y c t =
      fun x ↦ α * ∑ j : Fin m, c j * (y j + t * c j) + (-α) * blockVariable B c x := by
    funext x
    exact blockKernelForce_affine B α y c t x
  have hval : boxProbExpect D a b (blockKernelPotential W B α y c t)
        (fun _ ↦ α * ∑ j : Fin m, c j ^ 2) -
      (boxProbExpect D a b (blockKernelPotential W B α y c t)
          (fun x ↦ blockKernelForce B α y c t x ^ 2) -
        boxProbExpect D a b (blockKernelPotential W B α y c t)
          (blockKernelForce B α y c t) ^ 2) =
      α * ∑ j : Fin m, c j ^ 2 -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
    rw [e1, e2, boxVariance_affine hlt hU hh, boxProbExpect_const hlt hU]
    ring
  exact h.congr_deriv hval

/-! ## Section 3 (`BKS3`). The third variation -/

/-- **`BKS3` (`blockKernel_stiffness_third_variation`).** THE THIRD VARIATION: the stiffness
    `α |c|² − α² Var_τ(h)` has along the line the derivative minus `α³` times the third
    cumulant of the block variable under the fibre. -/
theorem blockKernel_stiffness_third_variation {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j)) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ α * ∑ j : Fin m, c j ^ 2 -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c τ)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c τ) (blockVariable B c) ^ 2))
      (-(α ^ 3 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 3) -
          3 * boxProbExpect D a b (blockKernelPotential W B α y c t)
              (fun x ↦ blockVariable B c x ^ 2) *
            boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) +
          2 * boxProbExpect D a b (blockKernelPotential W B α y c t)
            (blockVariable B c) ^ 3))) t := by
  have hΦ := continuous_blockKernelPotential hW hB α y c
  have hU := continuous_param_slice (blockKernelPotential W B α y c) hΦ t
  have hh := continuous_blockVariable hB c
  have hv := hasDerivAt_boxVariance_param hlt D
    (Φ := blockKernelPotential W B α y c) (Φ₁ := blockKernelForce B α y c)
    hΦ (continuous_blockKernelForce hB α y c)
    (hasDerivAt_blockKernelPotential W B α y c) hh t
  have e3 : (fun x : Fin D → ℝ ↦ blockVariable B c x ^ 2 * blockKernelForce B α y c t x) =
      fun x ↦ blockVariable B c x ^ 2 *
        (α * ∑ j : Fin m, c j * (y j + t * c j) + (-α) * blockVariable B c x) := by
    funext x
    rw [blockKernelForce_affine]
  have e4 : (fun x : Fin D → ℝ ↦ blockVariable B c x * blockKernelForce B α y c t x) =
      fun x ↦ blockVariable B c x *
        (α * ∑ j : Fin m, c j * (y j + t * c j) + (-α) * blockVariable B c x) := by
    funext x
    rw [blockKernelForce_affine]
  have e2 : blockKernelForce B α y c t =
      fun x ↦ α * ∑ j : Fin m, c j * (y j + t * c j) + (-α) * blockVariable B c x := by
    funext x
    exact blockKernelForce_affine B α y c t x
  have e5 : (fun x : Fin D → ℝ ↦ blockVariable B c x ^ 2 * blockVariable B c x) =
      fun x ↦ blockVariable B c x ^ 3 := by
    funext x
    ring
  have e6 : (fun x : Fin D → ℝ ↦ blockVariable B c x * blockVariable B c x) =
      fun x ↦ blockVariable B c x ^ 2 := by
    funext x
    ring
  have c2 := boxCovariance_affine_right hlt hU (g := fun x ↦ blockVariable B c x ^ 2)
    (hh.pow 2) hh
    (α * ∑ j : Fin m, c j * (y j + t * c j)) (-α)
  have c1 := boxCovariance_affine_right hlt hU hh hh
    (α * ∑ j : Fin m, c j * (y j + t * c j)) (-α)
  rw [e5] at c2
  rw [e6] at c1
  refine ((hv.const_mul (α ^ 2)).const_sub (α * ∑ j : Fin m, c j ^ 2)).congr_deriv ?_
  rw [e3, e4, e2, c2, c1]
  ring

/-! ## Section 4 (`BKS4`). The dial response -/

/-- **`BKS4` (`dial_stiffness_response`).** THE DIAL RESPONSE: for a base potential `V`, a dial
    observable `R` and an observable `h`, the stiffness `α S − α² Var_{V + λ R}(h)` has in the
    dial the derivative `α²` times the mixed third moment of `h`, `h` and `R`. -/
theorem dial_stiffness_response {a b : ℝ} (hlt : a < b) (D : ℕ)
    {V R h : (Fin D → ℝ) → ℝ} (hV : Continuous V) (hR : Continuous R) (hh : Continuous h)
    (α S : ℝ) (l : ℝ) :
    HasDerivAt
      (fun lam : ℝ ↦ α * S -
        α ^ 2 * (boxProbExpect D a b (fun x ↦ V x + lam * R x) (fun x ↦ h x ^ 2) -
          boxProbExpect D a b (fun x ↦ V x + lam * R x) h ^ 2))
      (α ^ 2 * ((boxProbExpect D a b (fun x ↦ V x + l * R x) (fun x ↦ h x ^ 2 * R x) -
            boxProbExpect D a b (fun x ↦ V x + l * R x) (fun x ↦ h x ^ 2) *
              boxProbExpect D a b (fun x ↦ V x + l * R x) R) -
          2 * boxProbExpect D a b (fun x ↦ V x + l * R x) h *
            (boxProbExpect D a b (fun x ↦ V x + l * R x) (fun x ↦ h x * R x) -
              boxProbExpect D a b (fun x ↦ V x + l * R x) h *
                boxProbExpect D a b (fun x ↦ V x + l * R x) R))) l := by
  have hv := hasDerivAt_boxVariance_param hlt D
    (Φ := fun lam x ↦ V x + lam * R x) (Φ₁ := fun _ ↦ R)
    ((hV.comp continuous_snd).add (continuous_fst.mul (hR.comp continuous_snd)))
    (hR.comp continuous_snd)
    (fun lam x ↦ by
      have h1 := ((hasDerivAt_id' lam).mul_const (R x)).const_add (V x)
      exact h1.congr_deriv (one_mul _))
    hh l
  refine ((hv.const_mul (α ^ 2)).const_sub (α * S)).congr_deriv ?_
  ring

/-! ## Section 5 (`BKS5`). The two sides -/

/-- **`BKS5` (`blockKernel_stiffness_sandwich`).** THE TWO SIDES: FROM the midpoint convexity
    of the fibre potential on the box with the modulus `κ` and an `L`-Lipschitz block
    variable, the stiffness `α |c|² − α² Var(h)` lies between `α |c|² − α² L² / κ` and
    `α |c|²`. -/
theorem blockKernel_stiffness_sandwich {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j)) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W B α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W B α y c t x + blockKernelPotential W B α y c t x') / 2 -
          (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |blockVariable B c x - blockVariable B c x'| ≤
        L * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2)) :
    α * ∑ j : Fin m, c j ^ 2 - α ^ 2 * (L ^ 2 / κ) ≤
        α * ∑ j : Fin m, c j ^ 2 -
          α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
              (fun x ↦ blockVariable B c x ^ 2) -
            boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) ∧
      α * ∑ j : Fin m, c j ^ 2 -
          α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
              (fun x ↦ blockVariable B c x ^ 2) -
            boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) ≤
        α * ∑ j : Fin m, c j ^ 2 := by
  have hΦ := continuous_blockKernelPotential hW hB α y c
  have hU := continuous_param_slice (blockKernelPotential W B α y c) hΦ t
  have hh := continuous_blockVariable hB c
  have hup := boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL hU hh hsc hlip
  have hlo := boxVariance_nonneg hlt hU hh
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  constructor
  · have := mul_le_mul_of_nonneg_left hup hα2
    linarith
  · have := mul_nonneg hα2 hlo
    linarith

end

end Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
