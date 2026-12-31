/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
import Aperanton.LayerSchurModulusAndExteriorFadingRate4D
import Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

/-!
# The fall of the variance of a mean through a chain of blocks of a box, for any couplings

Namespace `Aperanton.FadingAcrossBlocksOfABoxWithAnyCouplings4D`.

## What it binds

`boxProbExpect D a b U f`: the mean of `f` on the box `[a, b]^D` for the weight `exp (-U)`;
`MidConvexOn`: midpoint convexity with a modulus. For a set `S` of coordinates, `patch S x z` is the
point with the coordinates of `x` on `S` and those of `z` off `S`; `meanOver S a b U f z` the mean
over the coordinates of `S` at the values of `z` off `S`; `varOf`, `covOf` the variance and the
covariance; `CouplingLE S' S a b ℓ U`: the mixed difference of the potential in a change of the
coordinates of `S'` and a change of the coordinates off `S` is at most `ℓ` times the two Euclidean
lengths.

## What it proves

`U` has the modulus `κ` on the box.

1. THE MEAN OVER A SET OF COORDINATES: the tower of the means (`boxProbExpect_meanOver_mul`,
   `meanOver_meanOver_mul`), the law of the total variance (`varOf_eq_add`), the potential of the
   outside keeps the modulus (`potOver_mid`), and THE VARIANCE OF A FUNCTION OF THE OUTSIDE FROM ITS
   LOCAL SLOPES (`varOf_le_of_local_slope`).
2. THE LOCAL SLOPE OF A MEAN OVER A SET (`meanOver_local_slope`): for `S' ⊆ S` and a function `g` of
   the coordinates of `S`, the mean of `g` over `S` changes with the outside at most by the coupling
   `ℓ` of `S` to its outside times the root of the variance over `S` of the mean over `S'`, plus the
   coupling `τ` of `S'` to the outside of `S` times the root of the variance of `g`, both over the
   root of `κ`.
3. ONE BLOCK (`varOf_meanOver_step`): with `v'`, `v` the variances of the means of `g` over `S'` and
   over `S`, `v ≤ 2 (ℓ / κ)² (v' - v) + 2 (τ / κ)² (Var g - v)`.
4. A CHAIN OF BLOCKS (`varOf_meanOver_chain`): for a growing chain `S 1 ⊆ .. ⊆ S n`, each set with
   the coupling at most `ℓ` to its outside and at most `τ` to the outside of the next one, the mean
   over `S n` of a function of the coordinates of `S 1` keeps at most the share `θ ^ n + 2 (τ / κ)²`
   of its variance, `θ = 2 ℓ² / (κ² + 2 ℓ²) < 1`.
5. THE COVARIANCE ACROSS A CHAIN (`abs_covOf_le_of_gradients`): of a function `g` of the first block
   and a function `h` of the coordinates behind the last one, with the constants `Lg`, `Lh` in the
   Euclidean norm: at most `√(θ ^ n + 2 (τ / κ)²) Lg Lh / κ`. `abs_covOf_le_of_chain` has any second
   function, with its constant in the coordinates of `S n` beside the share.
6. THE MEANS OF A NONNEGATIVE FUNCTION OF A BLOCK AT TWO EXTERIORS
   (`mean_of_block_two_exteriors`): two potentials with the modulus `κ` and these couplings round
   a block `Y`, whose difference has the constant `Λ` in the coordinates off the block and `τh` in
   the block and in the chain: the mean of a nonnegative function of the coordinates of `Y` at the
   one is at most `exp (2 c d)` times its mean at the other, `d` the diameter of the box of the
   block and `c = τh + (Λ τ + (τh + √(θ ^ n + 2 (τ / κ)²) Λ) ℓ) / κ` (`blockSlope`).
7. TWO FUNCTIONS OF ALL THE COORDINATES WHOSE CONSTANTS FALL (`abs_covOf_le_covAcross`): `g` with
   the constant `Λg`, and `lg` off the first set, `h` with the constant `Λh`, and `lh` on the last
   set: the covariance is at most `(lg Λh + lh Λg + √(θ ^ n + 2 (τ / κ)²) Λg Λh) / κ`
   (`covAcross`).
8. THE MIXED DIFFERENCE OF THE FREE ENERGY (`abs_mixed_difference_le`) of four potentials with the
   data of 4, whose changes in the two indices have the constants of `g` and of `h` in 7 and whose
   own mixed difference is at most `M`: at most `M + covAcross`. In the form of the four integrals
   (`fourPoint_integrals_le`): `Z₁₁ Z₀₀ ≤ exp (M + covAcross) Z₁₀ Z₀₁`.

## The proof

The mean over `S` is an integral over all coordinates with those off `S` overwritten: the unused
ones cancel, and the exchange of the coordinates of `S` between two points
(`boxIterIntegral_exchange`) gives the tower. The outside of `S` has a potential with the modulus
`κ` (the inequality of Prekopa and Leindler, root 848); with a quadratic well in the coordinates of
`S` it is convex in all of them, so the variance bound with local slopes (root 874) applies. The
slope of the mean over `S` is minus the covariance of `g` with the change of the potential
(`abs_response_le`); this covariance is split by the mean over `S'` (`abs_covOf_le_split`): the
part inside `S'` reads the far coupling, the rest the variance of the mean over `S'`. The law of the
total variance turns the mean of the latter into `v' - v`. For 6 the potential of the block at the
two exteriors differs by the integral, over the potentials between them, of the mean of the change
given the block, whose slope in the block is a covariance across the chain. For 8 the free energy is
differentiated along the first index and the mean it gives along the second one: the second
derivative is the mean of the mixed difference less the covariance of 7.

## The row

Root 866 has the mixed difference of the free energy with `Λg Λh / κ` in the place of `covAcross`:
no distance stands in it. Root 876 has the contraction `ℓ² / (ℓ² + κ²)` for two boxes, and the
roots on chains of layers use it for layers that are coupled to their neighbours alone. Root 925
has layers with couplings that fall like `γ ^ k`: its number of layers for one halving grows at
least like `(1 - γ) ^ (-17/2)`, so that it does not hold for couplings that fall like a power of
the distance on wide layers. Here the couplings are any: `ℓ` is the total coupling of a set to its
outside and `τ` that across one block.

## The constants at the values the hypotheses force

For the quadratic potential of a chain with nearest neighbours `τ = 0`, and the share is `θ ^ n`.
With `ℓ = C κ` the factor is `2 C² / (1 + 2 C²)`, free of `κ`: `n` of the order `C² log κ` blocks
give any power of `κ`. The error `2 (τ / κ)²` holds no factor `κ`. AGAINST THE QUANTITY THEY STAND
BESIDE: the share stands against one, the covariance bound without it is `Lg Lh / κ`.

## The controls

`n = 0`: the share is at least one. `ℓ = τ = 0`: the coordinates of the sets are independent of
the others, the mean over `S 1` of a function of them is constant, and the share of one block is
zero. The forged claim leaves the far coupling out of the share. For three coordinates with
`U = K |x|² / 2 + c x₁ x₃`, `S 1 = {1}`, `S 2 = {1, 2}` on a wide box, the mean of `x₁` given
`x₃` is `-(c / K) x₃`: its share of the variance is `(c / K)²` to the leading order in `c`, while
`θ²` is of the order `(c / K)⁴`.

## The field it works towards

The mixing of a block step across an annulus when the couplings of the weight of a level fall like a
power of the distance: the hypothesis of the chain of regions of root 2738 on one region, which
roots 2616 and 2624 supply for couplings that fall exponentially. It enters the first clause of the
statement on annulus orders (root 2371), the second premise of the end theorem of SU(2) (root 2769),
for the stapled step and for a step with any link kernel.

## The names it supplies

`patch`; `patch_of_mem`; `patch_of_notMem`; `patch_mem_box`; `continuous_patch`;
`continuous_patch_left`; `continuous_patch_right`; `patch_patch_left`; `patch_patch_right`;
`patch_patch_of_subset`; `patch_self`; `patch_empty`; `patch_mid`; `sqDist`; `eDist`;
`sqDist_nonneg`; `eDist_nonneg`; `eDist_sq`; `sqDist_comm`; `eDist_comm`; `sqDist_patch`;
`sqDist_patch_left_le`; `sqDist_patch_right_le`; `eDist_patch_left_le`; `eDist_patch_right_le`;
`boxDiam`; `boxDiam_nonneg`; `eDist_le_boxDiam`; `ReadsOff`; `ReadsOn`; `ReadsOn.mono`; `swapFun`;
`swapFun_swapFun`; `swapEquiv`; `boxIterIntegral_exchange`; `boxVol`; `boxVol_pos`;
`boxIterIntegral_const`; `boxIterIntegral_patch`; `meanOver`; `weightOver`; `continuous_exp_neg`;
`continuous_integralOver`; `continuous_weightOver`; `weightOver_pos`; `meanOver_mul_weightOver`;
`continuous_meanOver`; `readsOff_meanOver`; `meanOver_empty`; `boxProbExpect_meanOver_mul`;
`meanOver_meanOver_mul`; `meanOver_meanOver`; `abs_boxProbExpect_le`; `varOf`; `covOf`;
`covOf_eq_centered`; `varOf_eq_covOf`; `varOf_nonneg`; `varOf_le_mean_sq`; `varOf_le_sq`;
`abs_covOf_le`; `covOf_sub_right`; `covOf_comm`; `covOf_meanOver`; `varOver`; `varOver_eq`;
`continuous_varOver`; `varOver_nonneg`; `readsOff_varOver`; `varOf_eq_add`;
`varOf_meanOver_eq_add`; `potOver`; `exp_neg_potOver`; `continuous_potOver`; `readsOff_potOver`;
`potOver_mid`; `well`; `continuous_well`; `well_patch`; `well_mid`; `wellVol`; `wellVol_pos`;
`boxProbExpect_eq_of_readsOff`; `midConvexOn_potOver_add_well`; `boxProbExpect_potOver_add_well`;
`varOf_le_of_local_slope`; `condPot`; `continuous_condPot`; `midConvexOn_condPot`;
`patch_patch_compl`; `boxProbExpect_condPot`; `varOf_condPot`; `varOver_le_of_lipschitz`;
`abs_response_le`; `varOf_sub_meanOver`; `abs_covOf_le_split`; `CouplingLE`; `sqrt_sq_div`;
`meanOver_local_slope`; `varOf_meanOver_step`; `blockFactor`; `blockFactor_nonneg`;
`blockFactor_lt_one`; `shareAfter`; `shareAfter_nonneg`; `share_step`; `varOf_meanOver_chain`;
`varOf_le_of_lipschitz`; `abs_covOf_le_of_chain`; `abs_covOf_le_of_gradients`; `patch_compl_eq`;
`well_exchange`; `couplingLE_condPot`; `CouplingLE.slice`; `CouplingLE.slice_union`;
`sqrt_varOf_mean_first_block_le`; `blockSlope`; `blockSlope_nonneg`; `BlockChain`; `FarChange`;
`meanOver_block_slope`; `abs_sub_le_of_local_slope`; `linePot`; `linePot_eq`; `CouplingLE.line`;
`midConvexOn_linePot`; `BlockChain.line`; `abs_potOver_sub_le`; `blockDiam`; `blockDiam_nonneg`;
`eDist_patch_compl_le`; `boxProbExpect_potOver`; `boxProbExpect_le_exp_mul`;
`mean_of_block_two_exteriors`; `SetChain`; `SetChain.line`; `FallsOn`; `abs_linePot_sub_le`;
`FallsOn.line`; `covAcross`; `covAcross_nonneg`; `abs_covOf_le_covAcross`; `squarePot`;
`hasDerivAt_affine`; `abs_mixed_difference_le`; `fourPoint_integrals_le`.

## The domain of the statements

Every dimension, every box with `a < b`, continuous functions, any sets of coordinates.
-/

set_option autoImplicit false

namespace Aperanton.FadingAcrossBlocksOfABoxWithAnyCouplings4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D (boxIterIntegral boxProbExpect)
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  (continuous_boxIterIntegral_parameter boxIterIntegral_pos_of_continuous_pos
  boxIterIntegral_const_mul_left boxMarginalNegLog boxMarginalNegLog_midpoint_le)
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
  (boxIterIntegral_reindex boxIterIntegral_append_split)
open Aperanton.LocalLipschitzL2PoincareOnBox4D (boxProbExpect_variance_le_of_local_lipschitz)
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
  (hasDerivAt_boxMarginalNegLog_of_continuous hasDerivAt_boxProbExpect_observable)
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D (boxFreeEnergy)
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D (boxIterIntegral_mono_on_box)

variable {D : ℕ} {a b : ℝ}

/-! ## Section 1. A point with the coordinates of a set replaced -/

/-- The point with the coordinates of `x` on `S` and those of `z` off `S`. -/
def patch (S : Finset (Fin D)) (x z : Fin D → ℝ) : Fin D → ℝ :=
  fun i ↦ if i ∈ S then x i else z i

theorem patch_of_mem {S : Finset (Fin D)} {i : Fin D} (h : i ∈ S) (x z : Fin D → ℝ) :
    patch S x z i = x i := ite_eq_left h

theorem patch_of_notMem {S : Finset (Fin D)} {i : Fin D} (h : i ∉ S) (x z : Fin D → ℝ) :
    patch S x z i = z i := ite_eq_right h

theorem patch_mem_box {S : Finset (Fin D)} {x z : Fin D → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hz : ∀ i, z i ∈ Set.Icc a b) : ∀ i, patch S x z i ∈ Set.Icc a b := fun i ↦ by
  by_cases h : i ∈ S
  · rw [patch_of_mem h]
    exact hx i
  · rw [patch_of_notMem h]
    exact hz i

theorem continuous_patch (S : Finset (Fin D)) :
    Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ patch S p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i ∈ S
  · simp only [patch_of_mem h]
    exact (continuous_apply i).comp continuous_fst
  · simp only [patch_of_notMem h]
    exact (continuous_apply i).comp continuous_snd

theorem continuous_patch_left (S : Finset (Fin D)) (z : Fin D → ℝ) :
    Continuous fun x : Fin D → ℝ ↦ patch S x z :=
  (continuous_patch S).comp (continuous_id.prodMk continuous_const)

theorem continuous_patch_right (S : Finset (Fin D)) (x : Fin D → ℝ) :
    Continuous fun z : Fin D → ℝ ↦ patch S x z :=
  (continuous_patch S).comp (continuous_const.prodMk continuous_id)

theorem patch_patch_left (S : Finset (Fin D)) (x y z : Fin D → ℝ) :
    patch S x (patch S y z) = patch S x z := by
  funext i
  by_cases h : i ∈ S
  · rw [patch_of_mem h, patch_of_mem h]
  · rw [patch_of_notMem h, patch_of_notMem h, patch_of_notMem h]

theorem patch_patch_right (S : Finset (Fin D)) (x y z : Fin D → ℝ) :
    patch S (patch S x y) z = patch S x z := by
  funext i
  by_cases h : i ∈ S
  · rw [patch_of_mem h, patch_of_mem h, patch_of_mem h]
  · rw [patch_of_notMem h, patch_of_notMem h]

theorem patch_patch_of_subset {S T : Finset (Fin D)} (hST : S ⊆ T) (x' x z : Fin D → ℝ) :
    patch S x' (patch T x z) = patch T (patch S x' x) z := by
  funext i
  by_cases h : i ∈ S
  · rw [patch_of_mem h, patch_of_mem (hST h), patch_of_mem h]
  · by_cases h' : i ∈ T
    · rw [patch_of_notMem h, patch_of_mem h', patch_of_mem h', patch_of_notMem h]
    · rw [patch_of_notMem h, patch_of_notMem h', patch_of_notMem h']

theorem patch_self (S : Finset (Fin D)) (z : Fin D → ℝ) : patch S z z = z :=
  funext fun _ ↦ ite_self _

theorem patch_empty (x z : Fin D → ℝ) : patch ∅ x z = z :=
  funext fun i ↦ patch_of_notMem (Finset.notMem_empty i) x z

theorem patch_mid (S : Finset (Fin D)) (x x' z z' : Fin D → ℝ) :
    patch S (fun i ↦ (x i + x' i) / 2) (fun i ↦ (z i + z' i) / 2) =
      fun i ↦ (patch S x z i + patch S x' z' i) / 2 := by
  funext i
  by_cases h : i ∈ S
  · simp only [patch_of_mem h]
  · simp only [patch_of_notMem h]

/-- The squared distance of two points. -/
def sqDist (x y : Fin D → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- The distance of two points. -/
def eDist (x y : Fin D → ℝ) : ℝ := Real.sqrt (sqDist x y)

theorem sqDist_nonneg (x y : Fin D → ℝ) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem eDist_nonneg (x y : Fin D → ℝ) : 0 ≤ eDist x y := Real.sqrt_nonneg _

theorem eDist_sq (x y : Fin D → ℝ) : eDist x y ^ 2 = sqDist x y :=
  Real.sq_sqrt (sqDist_nonneg x y)

theorem sqDist_comm (x y : Fin D → ℝ) : sqDist x y = sqDist y x :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

theorem eDist_comm (x y : Fin D → ℝ) : eDist x y = eDist y x :=
  congrArg Real.sqrt (sqDist_comm x y)

theorem sqDist_patch (S : Finset (Fin D)) (x x' z z' : Fin D → ℝ) :
    sqDist (patch S x z) (patch S x' z') =
      ∑ i ∈ S, (x i - x' i) ^ 2 + ∑ i ∈ Sᶜ, (z i - z' i) ^ 2 := by
  unfold sqDist
  rw [← Finset.sum_add_sum_compl S]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  · rw [patch_of_mem hi, patch_of_mem hi]
  · rw [patch_of_notMem (Finset.mem_compl.mp hi), patch_of_notMem (Finset.mem_compl.mp hi)]

theorem sqDist_patch_left_le (S : Finset (Fin D)) (x x' z : Fin D → ℝ) :
    sqDist (patch S x z) (patch S x' z) ≤ sqDist x x' := by
  rw [sqDist_patch]
  have h : ∑ i ∈ Sᶜ, (z i - z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by ring
  rw [h, add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _

theorem sqDist_patch_right_le (S : Finset (Fin D)) (x z z' : Fin D → ℝ) :
    sqDist (patch S x z) (patch S x z') ≤ sqDist z z' := by
  rw [sqDist_patch]
  have h : ∑ i ∈ S, (x i - x i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by ring
  rw [h, zero_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

theorem eDist_patch_left_le (S : Finset (Fin D)) (x x' z : Fin D → ℝ) :
    eDist (patch S x z) (patch S x' z) ≤ eDist x x' :=
  Real.sqrt_le_sqrt (sqDist_patch_left_le S x x' z)

theorem eDist_patch_right_le (S : Finset (Fin D)) (x z z' : Fin D → ℝ) :
    eDist (patch S x z) (patch S x z') ≤ eDist z z' :=
  Real.sqrt_le_sqrt (sqDist_patch_right_le S x z z')

/-- The diameter of the box. -/
def boxDiam (D : ℕ) (a b : ℝ) : ℝ := Real.sqrt D * (b - a)

theorem boxDiam_nonneg (hab : a ≤ b) : 0 ≤ boxDiam D a b :=
  mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hab)

theorem eDist_le_boxDiam (hab : a ≤ b) {x y : Fin D → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hy : ∀ i, y i ∈ Set.Icc a b) : eDist x y ≤ boxDiam D a b := by
  have h1 : sqDist x y ≤ ∑ _i : Fin D, (b - a) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have h2 : |x i - y i| ≤ b - a := abs_le.mpr
      ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
    calc (x i - y i) ^ 2 = |x i - y i| ^ 2 := (sq_abs _).symm
      _ ≤ (b - a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq (sub_nonneg.mpr hab)]
  rfl

/-- A function that reads the coordinates off `S` alone. -/
def ReadsOff (S : Finset (Fin D)) (h : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ x z : Fin D → ℝ, h (patch S x z) = h z

/-- A function that reads the coordinates of `S` alone. -/
def ReadsOn (S : Finset (Fin D)) (g : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ x z : Fin D → ℝ, g (patch S x z) = g x

theorem ReadsOn.mono {S T : Finset (Fin D)} {g : (Fin D → ℝ) → ℝ} (h : ReadsOn S g)
    (hST : S ⊆ T) : ReadsOn T g := fun x z ↦ by
  have e : patch S x (patch T x z) = patch T x z := by
    rw [patch_patch_of_subset hST, patch_self]
  rw [← e, h]

/-! ## Section 2. The exchange of the coordinates of a set -/

/-- The exchange of the two copies of the coordinates of `S`. -/
def swapFun (S : Finset (Fin D)) : Fin D ⊕ Fin D → Fin D ⊕ Fin D
  | Sum.inl i => if i ∈ S then Sum.inr i else Sum.inl i
  | Sum.inr i => if i ∈ S then Sum.inl i else Sum.inr i

theorem swapFun_swapFun (S : Finset (Fin D)) (s : Fin D ⊕ Fin D) :
    swapFun S (swapFun S s) = s := by
  rcases s with i | i <;> by_cases h : i ∈ S <;> simp [swapFun, h]

/-- The exchange as an equivalence. -/
def swapEquiv (S : Finset (Fin D)) : Fin D ⊕ Fin D ≃ Fin D ⊕ Fin D where
  toFun := swapFun S
  invFun := swapFun S
  left_inv := swapFun_swapFun S
  right_inv := swapFun_swapFun S

/-- **THE EXCHANGE OF THE COORDINATES OF A SET BETWEEN TWO POINTS OF THE BOX** leaves the double
    integral. -/
theorem boxIterIntegral_exchange (hab : a ≤ b) (S : Finset (Fin D))
    {K : (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    (hK : Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ K p.1 p.2) :
    boxIterIntegral D a b
        (fun z ↦ boxIterIntegral D a b fun x ↦ K (patch S x z) (patch S z x)) =
      boxIterIntegral D a b fun z ↦ boxIterIntegral D a b fun x ↦ K z x := by
  obtain ⟨f, hf⟩ : ∃ f : (Fin (D + D) → ℝ) → ℝ, f = fun w ↦
      K (fun i ↦ w (Fin.castAdd D i)) (fun i ↦ w (Fin.natAdd D i)) := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    have h0 : Continuous fun w : Fin (D + D) → ℝ ↦
        ((fun i : Fin D ↦ w (Fin.castAdd D i)), fun i : Fin D ↦ w (Fin.natAdd D i)) :=
      (continuous_pi fun i ↦ continuous_apply _).prodMk
        (continuous_pi fun i ↦ continuous_apply _)
    exact hK.comp h0
  have e1 : ∀ z x : Fin D → ℝ, f (Fin.append z x) = K z x := fun z x ↦ by
    rw [hf]
    simp only [Fin.append_left, Fin.append_right]
  obtain ⟨e, he⟩ : ∃ e : Fin (D + D) ≃ Fin (D + D),
      e = finSumFinEquiv.symm.trans ((swapEquiv S).trans finSumFinEquiv) := ⟨_, rfl⟩
  have hl : ∀ i : Fin D, e.symm (Fin.castAdd D i) =
      finSumFinEquiv (swapFun S (Sum.inl i)) := fun i ↦ by
    rw [he]
    change finSumFinEquiv (swapFun S (finSumFinEquiv.symm (Fin.castAdd D i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
  have hr : ∀ i : Fin D, e.symm (Fin.natAdd D i) =
      finSumFinEquiv (swapFun S (Sum.inr i)) := fun i ↦ by
    rw [he]
    change finSumFinEquiv (swapFun S (finSumFinEquiv.symm (Fin.natAdd D i))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
  have e2 : ∀ z x : Fin D → ℝ, f (fun j ↦ Fin.append z x (e.symm j)) =
      K (patch S x z) (patch S z x) := fun z x ↦ by
    rw [hf]
    refine congrArg₂ K (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · change Fin.append z x (e.symm (Fin.castAdd D i)) = patch S x z i
      rw [hl]
      by_cases h : i ∈ S
      · have e3 : swapFun S (Sum.inl i) = Sum.inr i := by simp [swapFun, h]
        rw [patch_of_mem h, e3, finSumFinEquiv_apply_right]
        exact Fin.append_right z x i
      · have e3 : swapFun S (Sum.inl i) = Sum.inl i := by simp [swapFun, h]
        rw [patch_of_notMem h, e3, finSumFinEquiv_apply_left]
        exact Fin.append_left z x i
    · change Fin.append z x (e.symm (Fin.natAdd D i)) = patch S z x i
      rw [hr]
      by_cases h : i ∈ S
      · have e3 : swapFun S (Sum.inr i) = Sum.inl i := by simp [swapFun, h]
        rw [patch_of_mem h, e3, finSumFinEquiv_apply_left]
        exact Fin.append_left z x i
      · have e3 : swapFun S (Sum.inr i) = Sum.inr i := by simp [swapFun, h]
        rw [patch_of_notMem h, e3, finSumFinEquiv_apply_right]
        exact Fin.append_right z x i
  have h1 := boxIterIntegral_reindex hab e hfc
  have hfe : Continuous fun x : Fin (D + D) → ℝ ↦ f fun j ↦ x (e.symm j) :=
    hfc.comp (continuous_pi fun j ↦ continuous_apply (e.symm j))
  rw [boxIterIntegral_append_split hab D D hfe,
    boxIterIntegral_append_split hab D D hfc] at h1
  simp only [e1, e2] at h1
  exact h1

/-- The volume of the box. -/
def boxVol (D : ℕ) (a b : ℝ) : ℝ := boxIterIntegral D a b fun _ ↦ 1

theorem boxVol_pos (hlt : a < b) : 0 < boxVol D a b :=
  boxIterIntegral_pos_of_continuous_pos hlt D continuous_const fun _ _ ↦ one_pos

theorem boxIterIntegral_const (c : ℝ) :
    boxIterIntegral D a b (fun _ ↦ c) = c * boxVol D a b := by
  have h := boxIterIntegral_const_mul_left D a b c (f := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [mul_one] at h
  exact h

/-- **The integral over the coordinates of `S` and then over the point** is the integral of the
    function, times the volume. -/
theorem boxIterIntegral_patch (hab : a ≤ b) (S : Finset (Fin D)) {G : (Fin D → ℝ) → ℝ}
    (hG : Continuous G) :
    boxIterIntegral D a b (fun z ↦ boxIterIntegral D a b fun x ↦ G (patch S x z)) =
      boxVol D a b * boxIterIntegral D a b G := by
  rw [boxIterIntegral_exchange hab S (K := fun z _ ↦ G z) (hG.comp continuous_fst)]
  simp only [boxIterIntegral_const]
  rw [← boxIterIntegral_const_mul_left D a b _ hG]
  exact congrArg _ (funext fun z ↦ mul_comm _ _)

/-! ## Section 3. The mean over the coordinates of a set -/

/-- The mean of `f` over the coordinates of `S` at the values of `z` off `S`, for the weight
    `exp (-U)`. -/
def meanOver (S : Finset (Fin D)) (a b : ℝ) (U f : (Fin D → ℝ) → ℝ) (z : Fin D → ℝ) : ℝ :=
  boxProbExpect D a b (fun x ↦ U (patch S x z)) fun x ↦ f (patch S x z)

/-- The integral of the weight over the coordinates of `S`. -/
def weightOver (S : Finset (Fin D)) (a b : ℝ) (U : (Fin D → ℝ) → ℝ) (z : Fin D → ℝ) : ℝ :=
  boxIterIntegral D a b fun x ↦ Real.exp (-U (patch S x z))

theorem continuous_exp_neg {U : (Fin D → ℝ) → ℝ} (hU : Continuous U) :
    Continuous fun x ↦ Real.exp (-U x) := Real.continuous_exp.comp hU.neg

theorem continuous_integralOver (S : Finset (Fin D)) {G : (Fin D → ℝ) → ℝ} (hG : Continuous G) :
    Continuous fun z ↦ boxIterIntegral D a b fun x ↦ G (patch S x z) :=
  continuous_boxIterIntegral_parameter D a b (F := fun z x ↦ G (patch S x z))
    (hG.comp ((continuous_patch S).comp (continuous_snd.prodMk continuous_fst)))

theorem continuous_weightOver (S : Finset (Fin D)) {U : (Fin D → ℝ) → ℝ} (hU : Continuous U) :
    Continuous (weightOver S a b U) := continuous_integralOver S (continuous_exp_neg hU)

theorem weightOver_pos (hlt : a < b) (S : Finset (Fin D)) {U : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (z : Fin D → ℝ) : 0 < weightOver S a b U z :=
  boxIterIntegral_pos_of_continuous_pos hlt D
    (continuous_exp_neg (hU.comp (continuous_patch_left S z))) fun _ _ ↦ Real.exp_pos _

theorem meanOver_mul_weightOver (hlt : a < b) (S : Finset (Fin D)) {U : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (f : (Fin D → ℝ) → ℝ) (z : Fin D → ℝ) :
    meanOver S a b U f z * weightOver S a b U z =
      boxIterIntegral D a b fun x ↦ f (patch S x z) * Real.exp (-U (patch S x z)) :=
  div_mul_cancel₀ _ (weightOver_pos hlt S hU z).ne'

theorem continuous_meanOver (hlt : a < b) (S : Finset (Fin D)) {U f : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) : Continuous (meanOver S a b U f) :=
  (continuous_integralOver S (hf.fun_mul (continuous_exp_neg hU))).div (continuous_weightOver S hU)
    fun z ↦ (weightOver_pos hlt S hU z).ne'

theorem readsOff_meanOver (S : Finset (Fin D)) (U f : (Fin D → ℝ) → ℝ) :
    ReadsOff S (meanOver S a b U f) := fun x z ↦ by
  unfold meanOver
  simp only [patch_patch_left]

theorem meanOver_empty (hlt : a < b) {U : (Fin D → ℝ) → ℝ} (f : (Fin D → ℝ) → ℝ) :
    meanOver ∅ a b U f = f := by
  funext z
  unfold meanOver
  simp only [patch_empty]
  exact boxProbExpect_const hlt continuous_const (f z)

/-- **THE MEAN OVER A SET INSIDE THE MEAN**, against a function that reads the coordinates off the
    set alone. -/
theorem boxProbExpect_meanOver_mul (hlt : a < b) (S : Finset (Fin D))
    {U f h : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f) (hh : Continuous h)
    (hr : ReadsOff S h) :
    boxProbExpect D a b U (fun z ↦ meanOver S a b U f z * h z) =
      boxProbExpect D a b U fun z ↦ f z * h z := by
  have hE := continuous_exp_neg hU
  have hm := continuous_meanOver (a := a) (b := b) hlt S hU hf
  have key : boxIterIntegral D a b (fun z ↦ meanOver S a b U f z * h z * Real.exp (-U z)) =
      boxIterIntegral D a b fun z ↦ f z * h z * Real.exp (-U z) := by
    refine mul_left_cancel₀ (boxVol_pos (D := D) hlt).ne' ?_
    rw [← boxIterIntegral_patch hlt.le S ((hm.fun_mul hh).fun_mul hE),
      ← boxIterIntegral_patch hlt.le S ((hf.fun_mul hh).fun_mul hE)]
    refine congrArg _ (funext fun z ↦ ?_)
    have hEz : Continuous fun x ↦ Real.exp (-U (patch S x z)) :=
      hE.comp (continuous_patch_left S z)
    have h1 : (fun x ↦ meanOver S a b U f (patch S x z) * h (patch S x z) *
        Real.exp (-U (patch S x z))) =
        fun x ↦ meanOver S a b U f z * h z * Real.exp (-U (patch S x z)) := by
      funext x
      rw [readsOff_meanOver S U f x z, hr x z]
    have h2 : (fun x ↦ f (patch S x z) * h (patch S x z) * Real.exp (-U (patch S x z))) =
        fun x ↦ h z * (f (patch S x z) * Real.exp (-U (patch S x z))) := by
      funext x
      rw [hr x z]
      ring
    have hfEz : Continuous fun x ↦ f (patch S x z) * Real.exp (-U (patch S x z)) :=
      (hf.comp (continuous_patch_left S z)).fun_mul hEz
    rw [h1, h2, boxIterIntegral_const_mul_left D a b _ hEz,
      boxIterIntegral_const_mul_left D a b _ hfEz, ← meanOver_mul_weightOver hlt S hU f z]
    unfold weightOver
    ring
  exact congrArg (· / boxIterIntegral D a b fun x ↦ Real.exp (-U x)) key

/-- The mean over a set inside the mean over a larger set. -/
theorem meanOver_meanOver_mul (hlt : a < b) {S T : Finset (Fin D)} (hST : S ⊆ T)
    {U f h : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f) (hh : Continuous h)
    (hr : ReadsOff S h) (z : Fin D → ℝ) :
    meanOver T a b U (fun w ↦ meanOver S a b U f w * h w) z =
      meanOver T a b U (fun w ↦ f w * h w) z := by
  have e : ∀ x : Fin D → ℝ, meanOver S a b U f (patch T x z) =
      meanOver S a b (fun x ↦ U (patch T x z)) (fun x ↦ f (patch T x z)) x := fun x ↦ by
    unfold meanOver
    simp only [patch_patch_of_subset hST]
  have hz := continuous_patch_left T z
  have h1 := boxProbExpect_meanOver_mul hlt S (U := fun x ↦ U (patch T x z))
    (f := fun x ↦ f (patch T x z)) (h := fun x ↦ h (patch T x z)) (hU.comp hz) (hf.comp hz)
    (hh.comp hz) fun x' x ↦ by
      change h (patch T (patch S x' x) z) = h (patch T x z)
      rw [← patch_patch_of_subset hST, hr]
  change boxProbExpect D a b (fun x ↦ U (patch T x z))
    (fun x ↦ meanOver S a b U f (patch T x z) * h (patch T x z)) = _
  simp only [e]
  exact h1

theorem meanOver_meanOver (hlt : a < b) {S T : Finset (Fin D)} (hST : S ⊆ T)
    {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f) (z : Fin D → ℝ) :
    meanOver T a b U (meanOver S a b U f) z = meanOver T a b U f z := by
  have h := meanOver_meanOver_mul hlt hST hU hf (h := fun _ ↦ 1) continuous_const
    (fun _ _ ↦ rfl) z
  simp only [mul_one] at h
  exact h

/-! ## Section 4. Variances and covariances -/

theorem abs_boxProbExpect_le (hlt : a < b) {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hf : Continuous f) {B : ℝ} (hB : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |f x| ≤ B) :
    |boxProbExpect D a b U f| ≤ B := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := boxProbExpect_mono hlt hU (φ := fun _ ↦ -B) (ψ := f) continuous_const hf
      fun x hx ↦ (abs_le.mp (hB x hx)).1
    rwa [boxProbExpect_const hlt hU] at h
  · have h := boxProbExpect_mono hlt hU (φ := f) (ψ := fun _ ↦ B) hf continuous_const
      fun x hx ↦ (abs_le.mp (hB x hx)).2
    rwa [boxProbExpect_const hlt hU] at h

/-- The variance of `f` for the weight `exp (-U)`. -/
def varOf (a b : ℝ) (U f : (Fin D → ℝ) → ℝ) : ℝ :=
  boxProbExpect D a b U (fun x ↦ f x ^ 2) - boxProbExpect D a b U f ^ 2

/-- The covariance of `f` and `g` for the weight `exp (-U)`. -/
def covOf (a b : ℝ) (U f g : (Fin D → ℝ) → ℝ) : ℝ :=
  boxProbExpect D a b U (fun x ↦ f x * g x) - boxProbExpect D a b U f * boxProbExpect D a b U g

theorem covOf_eq_centered (hlt : a < b) {U f g : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    covOf a b U f g =
      boxProbExpect D a b U fun x ↦ (f x - boxProbExpect D a b U f) * (g x - c) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b U f := ⟨_, rfl⟩
  have e : (fun x ↦ (f x - m) * (g x - c)) =
      fun x ↦ (f x * g x - m * g x) - (c * f x - c * m) := by
    funext x
    ring
  have h1 : Continuous fun x ↦ f x * g x - m * g x :=
    (hf.fun_mul hg).fun_sub (continuous_const.fun_mul hg)
  have h2 : Continuous fun x ↦ c * f x - c * m :=
    (continuous_const.fun_mul hf).fun_sub continuous_const
  unfold covOf
  rw [← hm, e, boxProbExpect_sub (φ := fun x ↦ f x * g x - m * g x)
      (ψ := fun x ↦ c * f x - c * m) hU h1 h2,
    boxProbExpect_sub (φ := fun x ↦ f x * g x) (ψ := fun x ↦ m * g x) hU (hf.fun_mul hg)
      (continuous_const.fun_mul hg),
    boxProbExpect_sub (φ := fun x ↦ c * f x) (ψ := fun _ ↦ c * m) hU
      (continuous_const.fun_mul hf) continuous_const,
    boxProbExpect_const_mul hU hg, boxProbExpect_const_mul hU hf, boxProbExpect_const hlt hU,
    ← hm]
  ring

theorem varOf_eq_covOf (U f : (Fin D → ℝ) → ℝ) : varOf a b U f = covOf a b U f f := by
  have e : (fun x ↦ f x ^ 2) = fun x ↦ f x * f x := funext fun x ↦ sq (f x)
  unfold varOf covOf
  rw [e, sq]

theorem varOf_nonneg (hlt : a < b) {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hf : Continuous f) : 0 ≤ varOf a b U f := by
  rw [varOf_eq_covOf, covOf_eq_centered hlt hU hf hf (boxProbExpect D a b U f)]
  exact boxProbExpect_nonneg hlt hU
    ((hf.fun_sub continuous_const).fun_mul (hf.fun_sub continuous_const))
    fun x _ ↦ mul_self_nonneg _

/-- The variance is at most the mean square about any number. -/
theorem varOf_le_mean_sq (hlt : a < b) {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hf : Continuous f) (c : ℝ) :
    varOf a b U f ≤ boxProbExpect D a b U fun x ↦ (f x - c) ^ 2 := by
  have e : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - 2 * c * f x) - (-c ^ 2) := by
    funext x
    ring
  have h1 : Continuous fun x ↦ f x ^ 2 - 2 * c * f x :=
    (hf.fun_pow 2).fun_sub (continuous_const.fun_mul hf)
  rw [e, boxProbExpect_sub (φ := fun x ↦ f x ^ 2 - 2 * c * f x) (ψ := fun _ ↦ -c ^ 2) hU h1
      continuous_const,
    boxProbExpect_sub (φ := fun x ↦ f x ^ 2) (ψ := fun x ↦ 2 * c * f x) hU (hf.fun_pow 2)
      (continuous_const.fun_mul hf),
    boxProbExpect_const_mul hU hf, boxProbExpect_const hlt hU]
  unfold varOf
  nlinarith [sq_nonneg (boxProbExpect D a b U f - c)]

theorem varOf_le_sq (hlt : a < b) {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hf : Continuous f) {c s : ℝ}
    (hs : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |f x - c| ≤ s) :
    varOf a b U f ≤ s ^ 2 := by
  refine (varOf_le_mean_sq hlt hU hf c).trans ?_
  have h := boxProbExpect_mono hlt hU (φ := fun x ↦ (f x - c) ^ 2) (ψ := fun _ ↦ s ^ 2)
    ((hf.fun_sub continuous_const).fun_pow 2) continuous_const fun x hx ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs x hx) 2
  rwa [boxProbExpect_const hlt hU] at h

/-- **The covariance is at most the product of the roots of the variances.** -/
theorem abs_covOf_le (hlt : a < b) {U f g : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hf : Continuous f) (hg : Continuous g) :
    |covOf a b U f g| ≤ Real.sqrt (varOf a b U f) * Real.sqrt (varOf a b U g) := by
  have hf' : Continuous fun x ↦ f x - boxProbExpect D a b U f := hf.fun_sub continuous_const
  have hg' : Continuous fun x ↦ g x - boxProbExpect D a b U g := hg.fun_sub continuous_const
  have h := boxProbExpect_mul_sq_le hlt hU hf' hg'
  have e : ∀ {k : (Fin D → ℝ) → ℝ}, Continuous k →
      boxProbExpect D a b U (fun x ↦ (k x - boxProbExpect D a b U k) ^ 2) = varOf a b U k :=
    fun {k} hk ↦ by
      rw [varOf_eq_covOf, covOf_eq_centered hlt hU hk hk (boxProbExpect D a b U k)]
      exact congrArg _ (funext fun x ↦ sq _)
  rw [e hf, e hg, ← covOf_eq_centered hlt hU hf hg (boxProbExpect D a b U g)] at h
  rw [← Real.sqrt_mul (varOf_nonneg hlt hU hf)]
  exact Real.abs_le_sqrt h

theorem covOf_sub_right {U f g₁ g₂ : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    covOf a b U f (fun x ↦ g₁ x - g₂ x) = covOf a b U f g₁ - covOf a b U f g₂ := by
  have e : (fun x ↦ f x * (g₁ x - g₂ x)) = fun x ↦ f x * g₁ x - f x * g₂ x :=
    funext fun x ↦ mul_sub _ _ _
  unfold covOf
  rw [e, boxProbExpect_sub (φ := fun x ↦ f x * g₁ x) (ψ := fun x ↦ f x * g₂ x) hU
      (hf.fun_mul hg₁) (hf.fun_mul hg₂), boxProbExpect_sub hU hg₁ hg₂]
  ring

theorem covOf_comm (U f g : (Fin D → ℝ) → ℝ) : covOf a b U f g = covOf a b U g f := by
  have e : (fun x ↦ f x * g x) = fun x ↦ g x * f x := funext fun x ↦ mul_comm _ _
  unfold covOf
  rw [e, mul_comm (boxProbExpect D a b U f)]

/-- The covariance with a function that reads the coordinates off a set alone reads the mean over
    the set. -/
theorem covOf_meanOver (hlt : a < b) (S : Finset (Fin D)) {U f h : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) (hh : Continuous h) (hr : ReadsOff S h) :
    covOf a b U (meanOver S a b U f) h = covOf a b U f h := by
  have h1 := boxProbExpect_meanOver_mul hlt S hU hf hh hr
  have h2 := boxProbExpect_meanOver_mul hlt S hU hf (h := fun _ ↦ 1) continuous_const
    fun _ _ ↦ rfl
  simp only [mul_one] at h2
  unfold covOf
  rw [h1, h2]

/-- The variance over the coordinates of `S` at the values of `z` off `S`. -/
def varOver (S : Finset (Fin D)) (a b : ℝ) (U f : (Fin D → ℝ) → ℝ) (z : Fin D → ℝ) : ℝ :=
  varOf a b (fun x ↦ U (patch S x z)) fun x ↦ f (patch S x z)

theorem varOver_eq (S : Finset (Fin D)) (U f : (Fin D → ℝ) → ℝ) :
    varOver S a b U f = fun z ↦
      meanOver S a b U (fun x ↦ f x ^ 2) z - meanOver S a b U f z ^ 2 := rfl

theorem continuous_varOver (hlt : a < b) (S : Finset (Fin D)) {U f : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) : Continuous (varOver S a b U f) := by
  rw [varOver_eq]
  exact (continuous_meanOver hlt S hU (hf.fun_pow 2)).fun_sub
    ((continuous_meanOver hlt S hU hf).fun_pow 2)

theorem varOver_nonneg (hlt : a < b) (S : Finset (Fin D)) {U f : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) (z : Fin D → ℝ) : 0 ≤ varOver S a b U f z :=
  varOf_nonneg hlt (hU.comp (continuous_patch_left S z)) (hf.comp (continuous_patch_left S z))

theorem readsOff_varOver (S : Finset (Fin D)) (U f : (Fin D → ℝ) → ℝ) :
    ReadsOff S (varOver S a b U f) := fun x z ↦ by
  unfold varOver
  simp only [patch_patch_left]

/-- **THE LAW OF THE TOTAL VARIANCE** for the coordinates of a set. -/
theorem varOf_eq_add (hlt : a < b) (S : Finset (Fin D)) {U f : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) :
    varOf a b U f = boxProbExpect D a b U (varOver S a b U f) +
      varOf a b U (meanOver S a b U f) := by
  have h1 := boxProbExpect_meanOver_mul hlt S hU (hf.fun_pow 2) (h := fun _ ↦ 1) continuous_const
    fun _ _ ↦ rfl
  have h2 := boxProbExpect_meanOver_mul hlt S hU hf (h := fun _ ↦ 1) continuous_const
    fun _ _ ↦ rfl
  simp only [mul_one] at h1 h2
  have h3 : boxProbExpect D a b U (varOver S a b U f) =
      boxProbExpect D a b U (fun z ↦ meanOver S a b U (fun x ↦ f x ^ 2) z) -
        boxProbExpect D a b U fun z ↦ meanOver S a b U f z ^ 2 :=
    boxProbExpect_sub hU (continuous_meanOver hlt S hU (hf.fun_pow 2))
      ((continuous_meanOver hlt S hU hf).fun_pow 2)
  rw [h3]
  unfold varOf
  rw [h1, h2]
  ring

/-- The mean over a larger set splits the variance of the mean over a set. -/
theorem varOf_meanOver_eq_add (hlt : a < b) {S T : Finset (Fin D)} (hST : S ⊆ T)
    {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f) :
    varOf a b U (meanOver S a b U f) =
      boxProbExpect D a b U (varOver T a b U (meanOver S a b U f)) +
        varOf a b U (meanOver T a b U f) := by
  have e : meanOver T a b U (meanOver S a b U f) = meanOver T a b U f :=
    funext fun z ↦ meanOver_meanOver hlt hST hU hf z
  have h := varOf_eq_add hlt T hU (continuous_meanOver (a := a) (b := b) hlt S hU hf)
  rwa [e] at h

/-! ## Section 5. The variance of a function of the outside -/

/-- The potential of the coordinates off `S`. -/
def potOver (S : Finset (Fin D)) (a b : ℝ) (U : (Fin D → ℝ) → ℝ) (z : Fin D → ℝ) : ℝ :=
  -Real.log (weightOver S a b U z)

theorem exp_neg_potOver (hlt : a < b) (S : Finset (Fin D)) {U : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (z : Fin D → ℝ) :
    Real.exp (-potOver S a b U z) = weightOver S a b U z := by
  unfold potOver
  rw [neg_neg, Real.exp_log (weightOver_pos hlt S hU z)]

theorem continuous_potOver (hlt : a < b) (S : Finset (Fin D)) {U : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) : Continuous (potOver S a b U) :=
  ((continuous_weightOver S hU).log fun z ↦ (weightOver_pos hlt S hU z).ne').neg

theorem readsOff_potOver (S : Finset (Fin D)) (U : (Fin D → ℝ) → ℝ) :
    ReadsOff S (potOver S a b U) := fun x z ↦ by
  unfold potOver weightOver
  simp only [patch_patch_left]

/-- **The potential of the outside keeps the modulus** in the coordinates off the set. -/
theorem potOver_mid (hlt : a < b) (S : Finset (Fin D)) {κ : ℝ} (hκ : 0 ≤ κ)
    {U : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hsc : MidConvexOn D a b U κ) {z z' : Fin D → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc a b) (hz' : ∀ i, z' i ∈ Set.Icc a b) :
    potOver S a b U (fun i ↦ (z i + z' i) / 2) + κ / 8 * ∑ i ∈ Sᶜ, (z i - z' i) ^ 2 ≤
      (potOver S a b U z + potOver S a b U z') / 2 :=
  boxMarginalNegLog_midpoint_le hlt D (Φ := fun x z ↦ U (patch S x z)) (y := z) (y' := z')
    (ym := fun i ↦ (z i + z' i) / 2) (hU.comp (continuous_patch_left S z))
    (hU.comp (continuous_patch_left S z')) (hU.comp (continuous_patch_left S _)) _
    fun x x' hx hx' ↦ by
      have h := hsc (patch S x z) (patch S x' z') (patch_mem_box hx hz) (patch_mem_box hx' hz')
      have e := sqDist_patch S x x' z z'
      unfold sqDist at e
      have h0 : 0 ≤ ∑ i ∈ S, (x i - x' i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [e] at h
      rw [patch_mid]
      nlinarith [mul_nonneg hκ h0]

/-- The quadratic well in the coordinates of `S`. -/
def well (S : Finset (Fin D)) (κ : ℝ) (x : Fin D → ℝ) : ℝ := κ / 2 * ∑ i ∈ S, x i ^ 2

theorem continuous_well (S : Finset (Fin D)) (κ : ℝ) : Continuous (well S κ) :=
  continuous_const.fun_mul (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).fun_pow 2)

theorem well_patch (S : Finset (Fin D)) (κ : ℝ) (x z : Fin D → ℝ) :
    well S κ (patch S x z) = well S κ x := by
  unfold well
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [patch_of_mem hi]]

theorem well_mid (S : Finset (Fin D)) (κ : ℝ) (x y : Fin D → ℝ) :
    well S κ (fun i ↦ (x i + y i) / 2) =
      (well S κ x + well S κ y) / 2 - κ / 8 * ∑ i ∈ S, (x i - y i) ^ 2 := by
  have e : ∑ i ∈ S, ((x i + y i) / 2) ^ 2 =
      (∑ i ∈ S, x i ^ 2 + ∑ i ∈ S, y i ^ 2) / 2 - (∑ i ∈ S, (x i - y i) ^ 2) / 4 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  unfold well
  rw [e]
  ring

/-- The integral of the weight of the well. -/
def wellVol (S : Finset (Fin D)) (a b κ : ℝ) : ℝ :=
  boxIterIntegral D a b fun x ↦ Real.exp (-well S κ x)

theorem wellVol_pos (hlt : a < b) (S : Finset (Fin D)) (κ : ℝ) : 0 < wellVol S a b κ :=
  boxIterIntegral_pos_of_continuous_pos hlt D (continuous_exp_neg (continuous_well S κ))
    fun _ _ ↦ Real.exp_pos _

/-- **Two weights whose integrals over the coordinates of `S` are proportional** give one mean to
    every function that reads the coordinates off `S` alone. -/
theorem boxProbExpect_eq_of_readsOff (hlt : a < b) (S : Finset (Fin D))
    {P Q F : (Fin D → ℝ) → ℝ} (hP : Continuous P) (hQ : Continuous Q) (hF : Continuous F)
    (hr : ReadsOff S F) {C : ℝ} (hC : 0 < C)
    (h : ∀ z, weightOver S a b Q z = C * weightOver S a b P z) :
    boxProbExpect D a b Q F = boxProbExpect D a b P F := by
  have hN : ∀ {R : (Fin D → ℝ) → ℝ}, Continuous R → ∀ {G : (Fin D → ℝ) → ℝ}, Continuous G →
      ReadsOff S G → boxVol D a b * boxIterIntegral D a b (fun z ↦ G z * Real.exp (-R z)) =
        boxIterIntegral D a b fun z ↦ G z * weightOver S a b R z := fun {R} hR {G} hG hGr ↦ by
    rw [← boxIterIntegral_patch hlt.le S (hG.fun_mul (continuous_exp_neg hR))]
    refine congrArg _ (funext fun z ↦ ?_)
    have e : (fun x ↦ G (patch S x z) * Real.exp (-R (patch S x z))) =
        fun x ↦ G z * Real.exp (-R (patch S x z)) := funext fun x ↦ by rw [hGr x z]
    rw [e]
    exact boxIterIntegral_const_mul_left D a b _
      (continuous_exp_neg (hR.comp (continuous_patch_left S z)))
  have hN' : ∀ {G : (Fin D → ℝ) → ℝ}, Continuous G → ReadsOff S G →
      boxIterIntegral D a b (fun z ↦ G z * Real.exp (-Q z)) =
        C * boxIterIntegral D a b fun z ↦ G z * Real.exp (-P z) := fun {G} hG hGr ↦ by
    refine mul_left_cancel₀ (boxVol_pos (D := D) hlt).ne' ?_
    rw [hN hQ hG hGr, mul_left_comm, hN hP hG hGr,
      ← boxIterIntegral_const_mul_left D a b C (hG.fun_mul (continuous_weightOver S hP))]
    exact congrArg _ (funext fun z ↦ by rw [h z, mul_left_comm])
  have h1 := hN' hF hr
  have h2 := hN' (G := fun _ ↦ 1) continuous_const fun _ _ ↦ rfl
  simp only [one_mul] at h2
  unfold boxProbExpect
  rw [h1, h2, mul_div_mul_left _ _ hC.ne']

theorem midConvexOn_potOver_add_well (hlt : a < b) (S : Finset (Fin D)) {κ : ℝ} (hκ : 0 ≤ κ)
    {U : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hsc : MidConvexOn D a b U κ) :
    MidConvexOn D a b (fun z ↦ potOver S a b U z + well S κ z) κ := fun z z' hz hz' ↦ by
  have h := potOver_mid hlt S hκ hU hsc hz hz'
  have h2 := well_mid S κ z z'
  have e := Finset.sum_add_sum_compl S fun i ↦ (z i - z' i) ^ 2
  change potOver S a b U (fun i ↦ (z i + z' i) / 2) + well S κ (fun i ↦ (z i + z' i) / 2) ≤ _
  rw [h2, ← e, mul_add]
  linarith

theorem boxProbExpect_potOver_add_well (hlt : a < b) (S : Finset (Fin D)) (κ : ℝ)
    {U F : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hF : Continuous F) (hr : ReadsOff S F) :
    boxProbExpect D a b (fun z ↦ potOver S a b U z + well S κ z) F =
      boxProbExpect D a b U F := by
  refine boxProbExpect_eq_of_readsOff hlt S hU
    ((continuous_potOver hlt S hU).fun_add (continuous_well S κ)) hF hr (wellVol_pos hlt S κ)
    fun z ↦ ?_
  have e : (fun x ↦ Real.exp (-(potOver S a b U (patch S x z) + well S κ (patch S x z)))) =
      fun x ↦ weightOver S a b U z * Real.exp (-well S κ x) := by
    funext x
    rw [readsOff_potOver S U x z, well_patch, neg_add, Real.exp_add, exp_neg_potOver hlt S hU]
  change boxIterIntegral D a b (fun x ↦
    Real.exp (-(potOver S a b U (patch S x z) + well S κ (patch S x z)))) = _
  rw [e, boxIterIntegral_const_mul_left D a b _ (continuous_exp_neg (continuous_well S κ)),
    mul_comm]
  rfl

/-- **THE VARIANCE OF A FUNCTION OF THE OUTSIDE FROM ITS LOCAL SLOPES**: at most the mean of the
    squared slope over the modulus. -/
theorem varOf_le_of_local_slope (hlt : a < b) (S : Finset (Fin D)) {κ M B : ℝ} (hκ : 0 < κ)
    {U F Γ : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hF : Continuous F) (hΓ : Continuous Γ)
    (hsc : MidConvexOn D a b U κ) (hFr : ReadsOff S F) (hΓr : ReadsOff S Γ)
    (hΓ0 : ∀ z, 0 ≤ Γ z)
    (hloc : ∀ z z' : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) →
      |F z - F z'| ≤ Real.sqrt (Γ z) * eDist z z' + M * sqDist z z')
    (hB : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → |F z| ≤ B) :
    varOf a b U F ≤ boxProbExpect D a b U Γ / κ := by
  have h := boxProbExpect_variance_le_of_local_lipschitz (M := M) (BF := B)
    (V := fun z ↦ potOver S a b U z + well S κ z) hlt hκ
    ((continuous_potOver hlt S hU).fun_add (continuous_well S κ)) hF hΓ hΓ0
    (midConvexOn_potOver_add_well hlt S hκ.le hU hsc) hloc hB
  rw [boxProbExpect_potOver_add_well hlt S κ hU (hF.fun_pow 2) fun x z ↦ by rw [hFr x z],
    boxProbExpect_potOver_add_well hlt S κ hU hF hFr,
    boxProbExpect_potOver_add_well hlt S κ hU hΓ hΓr] at h
  exact h

/-! ## Section 6. The law of the coordinates of a set at an outside -/

/-- The potential of the coordinates of `S` at the values of `z` off `S`, with a well in the other
    coordinates. -/
def condPot (S : Finset (Fin D)) (κ : ℝ) (U : (Fin D → ℝ) → ℝ) (z x : Fin D → ℝ) : ℝ :=
  U (patch S x z) + well Sᶜ κ x

theorem continuous_condPot (S : Finset (Fin D)) (κ : ℝ) {U : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (z : Fin D → ℝ) : Continuous (condPot S κ U z) :=
  (hU.comp (continuous_patch_left S z)).fun_add (continuous_well Sᶜ κ)

theorem midConvexOn_condPot (S : Finset (Fin D)) {κ : ℝ} {U : (Fin D → ℝ) → ℝ}
    (hsc : MidConvexOn D a b U κ) {z : Fin D → ℝ} (hz : ∀ i, z i ∈ Set.Icc a b) :
    MidConvexOn D a b (condPot S κ U z) κ := fun x x' hx hx' ↦ by
  have h := hsc (patch S x z) (patch S x' z) (patch_mem_box hx hz) (patch_mem_box hx' hz)
  have e1 := sqDist_patch S x x' z z
  unfold sqDist at e1
  have h0 : ∑ i ∈ Sᶜ, (z i - z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by ring
  rw [e1, h0, add_zero] at h
  have h2 := well_mid Sᶜ κ x x'
  have e := Finset.sum_add_sum_compl S fun i ↦ (x i - x' i) ^ 2
  have e3 := patch_mid S x x' z z
  have ez : (fun i ↦ (z i + z i) / 2) = z := funext fun i ↦ by ring
  rw [ez] at e3
  change U (patch S (fun i ↦ (x i + x' i) / 2) z) + well Sᶜ κ (fun i ↦ (x i + x' i) / 2) ≤
    (U (patch S x z) + well Sᶜ κ x + (U (patch S x' z) + well Sᶜ κ x')) / 2 - _
  rw [h2, ← e, mul_add, e3]
  linarith

theorem patch_patch_compl (S : Finset (Fin D)) (x x' z : Fin D → ℝ) :
    patch S (patch Sᶜ x' x) z = patch S x z := by
  funext i
  by_cases h : i ∈ S
  · rw [patch_of_mem h, patch_of_mem h, patch_of_notMem fun h' ↦ Finset.mem_compl.mp h' h]
  · rw [patch_of_notMem h, patch_of_notMem h]

/-- The mean over the coordinates of `S` is a mean for the potential with the well. -/
theorem boxProbExpect_condPot (hlt : a < b) (S : Finset (Fin D)) (κ : ℝ)
    {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f) (z : Fin D → ℝ) :
    boxProbExpect D a b (condPot S κ U z) (fun x ↦ f (patch S x z)) = meanOver S a b U f z := by
  have hC : 0 < wellVol Sᶜ a b κ / boxVol D a b :=
    div_pos (wellVol_pos hlt Sᶜ κ) (boxVol_pos hlt)
  refine boxProbExpect_eq_of_readsOff hlt Sᶜ (hU.comp (continuous_patch_left S z))
    (continuous_condPot S κ hU z) (hf.comp (continuous_patch_left S z))
    (fun x' x ↦ by rw [patch_patch_compl]) hC fun w ↦ ?_
  have e1 : (fun x ↦ Real.exp (-condPot S κ U z (patch Sᶜ x w))) =
      fun x ↦ Real.exp (-U (patch S w z)) * Real.exp (-well Sᶜ κ x) := by
    funext x
    unfold condPot
    rw [patch_patch_compl, well_patch, neg_add, Real.exp_add]
  have e2 : (fun x ↦ Real.exp (-U (patch S (patch Sᶜ x w) z))) =
      fun _ ↦ Real.exp (-U (patch S w z)) := by
    funext x
    rw [patch_patch_compl]
  change boxIterIntegral D a b (fun x ↦ Real.exp (-condPot S κ U z (patch Sᶜ x w))) =
    _ * boxIterIntegral D a b fun x ↦ Real.exp (-U (patch S (patch Sᶜ x w) z))
  rw [e1, e2, boxIterIntegral_const,
    boxIterIntegral_const_mul_left D a b _ (continuous_exp_neg (continuous_well Sᶜ κ))]
  have hV := (boxVol_pos (D := D) hlt).ne'
  unfold wellVol
  field_simp

theorem varOf_condPot (hlt : a < b) (S : Finset (Fin D)) (κ : ℝ) {U f : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) (z : Fin D → ℝ) :
    varOf a b (condPot S κ U z) (fun x ↦ f (patch S x z)) = varOver S a b U f z := by
  have h1 := boxProbExpect_condPot hlt S κ hU (hf.fun_pow 2) z
  have h2 := boxProbExpect_condPot hlt S κ hU hf z
  change boxProbExpect D a b (condPot S κ U z) (fun x ↦ f (patch S x z) ^ 2) -
    boxProbExpect D a b (condPot S κ U z) (fun x ↦ f (patch S x z)) ^ 2 = _
  rw [h1, h2]
  rfl

/-- **THE VARIANCE OVER THE COORDINATES OF A SET** of a function with the constant `L` in them. -/
theorem varOver_le_of_lipschitz (hlt : a < b) (S : Finset (Fin D)) {κ L : ℝ} (hκ : 0 < κ)
    (hL : 0 ≤ L) {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f)
    (hsc : MidConvexOn D a b U κ) {z : Fin D → ℝ} (hz : ∀ i, z i ∈ Set.Icc a b)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |f (patch S x z) - f (patch S x' z)| ≤ L * eDist x x') :
    varOver S a b U f z ≤ L ^ 2 / κ := by
  rw [← varOf_condPot hlt S κ hU hf z]
  exact boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL (continuous_condPot S κ hU z)
    (hf.comp (continuous_patch_left S z)) (midConvexOn_condPot S hsc hz) hlip

/-! ## Section 7. The response of a mean to a small change of the potential -/

/-- **THE RESPONSE OF A MEAN TO THE FIRST ORDER**: minus the covariance with the change of the
    potential, up to the square of the oscillation of the change. -/
theorem abs_response_le (hlt : a < b) {P h g : (Fin D → ℝ) → ℝ} (hP : Continuous P)
    (hh : Continuous h) (hg : Continuous g) {G s c : ℝ} (hs : 0 ≤ s)
    (hG : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |g x| ≤ G)
    (hhs : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x - c| ≤ s) :
    |boxProbExpect D a b (fun x ↦ P x + h x) g - boxProbExpect D a b P g + covOf a b P g h| ≤
      18 * G * s ^ 2 := by
  have hPh : Continuous fun x ↦ P x + h x := hP.fun_add hh
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b P g := ⟨_, rfl⟩
  have hmG : |m| ≤ G := by
    rw [hm]
    exact abs_boxProbExpect_le hlt hP hg hG
  have hG0 : 0 ≤ G := (abs_nonneg _).trans hmG
  have hgm : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |g x - m| ≤ 2 * G := fun x hx ↦
    (abs_sub _ _).trans (by linarith [hG x hx])
  have hgc : Continuous fun x ↦ g x - m := hg.fun_sub continuous_const
  have hhc : Continuous fun x ↦ h x - c := hh.fun_sub continuous_const
  obtain ⟨Cv, hCv⟩ : ∃ Cv : ℝ, Cv = boxProbExpect D a b P fun x ↦ (g x - m) * (h x - c) :=
    ⟨_, rfl⟩
  have hcov : covOf a b P g h = Cv := by rw [covOf_eq_centered hlt hP hg hh c, ← hm, hCv]
  have hCvb : |Cv| ≤ 2 * G * s := by
    rw [hCv]
    refine abs_boxProbExpect_le hlt hP (hgc.fun_mul hhc) fun x hx ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hgm x hx) (hhs x hx) (abs_nonneg _) (by linarith)
  rw [← hm, hcov]
  rcases le_or_gt s (1 / 2) with hs1 | hs1
  · obtain ⟨u, hu⟩ : ∃ u : (Fin D → ℝ) → ℝ, ∀ x, u x = Real.exp (-(h x - c)) :=
      ⟨_, fun _ ↦ rfl⟩
    have huc : Continuous u := by
      have e : u = fun x ↦ Real.exp (-(h x - c)) := funext hu
      rw [e]
      exact Real.continuous_exp.comp hhc.neg
    have hsm : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |-(h x - c)| ≤ s := fun x hx ↦ by
      rw [abs_neg]
      exact hhs x hx
    have hub : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |u x - 1| ≤ 2 * s := fun x hx ↦ by
      rw [hu]
      refine (Real.abs_exp_sub_one_le ((hsm x hx).trans (by linarith))).trans ?_
      linarith [hsm x hx]
    have hub2 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |u x - 1 + (h x - c)| ≤ s ^ 2 :=
      fun x hx ↦ by
        have h1 := Real.abs_exp_sub_one_sub_id_le ((hsm x hx).trans (by linarith : s ≤ 1))
        have e : Real.exp (-(h x - c)) - 1 - -(h x - c) = u x - 1 + (h x - c) := by
          rw [hu]
          ring
        rw [e] at h1
        refine h1.trans ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsm x hx) 2
    have hue : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 1 / 2 ≤ u x := fun x hx ↦ by
      have h1 := Real.add_one_le_exp (-(h x - c))
      have h2 := (abs_le.mp (hsm x hx)).1
      rw [hu]
      linarith
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = boxProbExpect D a b P u := ⟨_, rfl⟩
    have hZ1 : 1 / 2 ≤ Z := by
      have h1 := boxProbExpect_mono hlt hP (φ := fun _ ↦ (1 / 2 : ℝ)) (ψ := u) continuous_const
        huc hue
      rwa [boxProbExpect_const hlt hP, ← hZ] at h1
    have hZ2 : |Z - 1| ≤ 2 * s := by
      have h1 := abs_boxProbExpect_le hlt hP (huc.fun_sub continuous_const) hub
      rwa [boxProbExpect_sub (φ := u) (ψ := fun _ ↦ (1 : ℝ)) hP huc continuous_const,
        boxProbExpect_const hlt hP, ← hZ] at h1
    have hE0 : boxProbExpect D a b P (fun x ↦ g x - m) = 0 := by
      rw [boxProbExpect_sub (φ := g) (ψ := fun _ ↦ m) hP hg continuous_const,
        boxProbExpect_const hlt hP, ← hm, sub_self]
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = boxProbExpect D a b P fun x ↦ (g x - m) * u x := ⟨_, rfl⟩
    have a1 : boxProbExpect D a b P (fun x ↦ (g x - m) * (u x - 1)) = T := by
      have e : (fun x ↦ (g x - m) * (u x - 1)) = fun x ↦ (g x - m) * u x - (g x - m) := by
        funext x
        ring
      rw [e, boxProbExpect_sub (φ := fun x ↦ (g x - m) * u x) (ψ := fun x ↦ g x - m) hP
        (hgc.fun_mul huc) hgc, hE0, sub_zero, hT]
    have a2 : boxProbExpect D a b P (fun x ↦ (g x - m) * (u x - 1 + (h x - c))) = T + Cv := by
      have e : (fun x ↦ (g x - m) * (u x - 1 + (h x - c))) =
          fun x ↦ (g x - m) * (u x - 1) + (g x - m) * (h x - c) := by
        funext x
        ring
      rw [e, boxProbExpect_add (φ := fun x ↦ (g x - m) * (u x - 1))
        (ψ := fun x ↦ (g x - m) * (h x - c)) hP (hgc.fun_mul (huc.fun_sub continuous_const))
        (hgc.fun_mul hhc), a1, hCv]
    have hT1 : |T + Cv| ≤ 2 * G * s ^ 2 := by
      rw [← a2]
      refine abs_boxProbExpect_le hlt hP (hgc.fun_mul ((huc.fun_sub continuous_const).fun_add hhc))
        fun x hx ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (hgm x hx) (hub2 x hx) (abs_nonneg _) (by linarith)
    have hT2 : |T| ≤ 4 * G * s := by
      rw [← a1]
      refine (abs_boxProbExpect_le hlt hP (hgc.fun_mul (huc.fun_sub continuous_const))
        (B := 2 * G * (2 * s)) fun x hx ↦ ?_).trans (le_of_eq (by ring))
      rw [abs_mul]
      exact mul_le_mul (hgm x hx) (hub x hx) (abs_nonneg _) (by linarith)
    -- the mean at the changed potential
    have hZ0 : 0 < Z := by linarith
    have hresp : boxProbExpect D a b (fun x ↦ P x + h x) g - m = T / Z := by
      have e1 : ∀ x : Fin D → ℝ, Real.exp (-(P x + h x - P x)) = Real.exp (-c) * u x :=
        fun x ↦ by
          rw [hu, ← Real.exp_add]
          congr 1
          ring
      have e2 : (fun x ↦ g x * Real.exp (-(P x + h x - P x))) =
          fun x ↦ Real.exp (-c) * (g x * u x) := by
        funext x
        rw [e1]
        ring
      have e3 : (fun x ↦ Real.exp (-(P x + h x - P x))) = fun x ↦ Real.exp (-c) * u x :=
        funext e1
      have e4 : (fun x ↦ (g x - m) * u x) = fun x ↦ g x * u x - m * u x := by
        funext x
        ring
      have hT3 : T = boxProbExpect D a b P (fun x ↦ g x * u x) - m * Z := by
        rw [hT, e4, boxProbExpect_sub (φ := fun x ↦ g x * u x) (ψ := fun x ↦ m * u x) hP
          (hg.fun_mul huc) (continuous_const.fun_mul huc), boxProbExpect_const_mul hP huc, ← hZ]
      rw [boxProbExpect_tilt hlt hP (W' := fun x ↦ P x + h x) (φ := g), e2, e3,
        boxProbExpect_const_mul (φ := fun x ↦ g x * u x) hP (hg.fun_mul huc),
        boxProbExpect_const_mul hP huc, ← hZ, mul_div_mul_left _ _ (Real.exp_pos _).ne', hT3,
        sub_div, mul_div_cancel_right₀ _ hZ0.ne']
    have hd : |T / Z - T| ≤ 16 * G * s ^ 2 := by
      have e : T / Z - T = T * (1 - Z) / Z := by
        field_simp
      rw [e, abs_div, abs_mul, abs_of_pos hZ0, div_le_iff₀ hZ0]
      have h1 : |T| * |1 - Z| ≤ 4 * G * s * (2 * s) :=
        mul_le_mul hT2 (by rw [abs_sub_comm]; exact hZ2) (abs_nonneg _) (by positivity)
      have h2 : 16 * G * s ^ 2 * (1 / 2) ≤ 16 * G * s ^ 2 * Z :=
        mul_le_mul_of_nonneg_left hZ1 (by positivity)
      linarith
    have e : boxProbExpect D a b (fun x ↦ P x + h x) g - m + Cv = (T / Z - T) + (T + Cv) := by
      rw [hresp]
      ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · have h1 := abs_boxProbExpect_le hlt hPh hg hG
    have h2 : |boxProbExpect D a b (fun x ↦ P x + h x) g - m + Cv| ≤ G + G + 2 * G * s :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 hmG)) hCvb)
    have h3 : 1 ≤ 4 * s ^ 2 := by nlinarith
    have h4 : s ≤ 2 * s ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 hG0
    have h6 := mul_le_mul_of_nonneg_left h4 hG0
    refine h2.trans ?_
    nlinarith [mul_nonneg hG0 (sq_nonneg s)]

/-- The part of a function that its mean over a set leaves has as its variance the mean of the
    variance over the set. -/
theorem varOf_sub_meanOver (hlt : a < b) (S : Finset (Fin D)) {U f : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) :
    varOf a b U (fun x ↦ f x - meanOver S a b U f x) =
      boxProbExpect D a b U (varOver S a b U f) := by
  have hm := continuous_meanOver (a := a) (b := b) hlt S hU hf
  have h1 := boxProbExpect_meanOver_mul hlt S hU hf hm (readsOff_meanOver S U f)
  have h2 := boxProbExpect_meanOver_mul hlt S hU hf (h := fun _ ↦ 1) continuous_const
    fun _ _ ↦ rfl
  simp only [mul_one] at h2
  have h3 := varOf_eq_add hlt S hU hf
  have e : (fun x ↦ (f x - meanOver S a b U f x) ^ 2) = fun x ↦
      (f x ^ 2 - 2 * (f x * meanOver S a b U f x)) +
        meanOver S a b U f x * meanOver S a b U f x := by
    funext x
    ring
  have e2 : boxProbExpect D a b U (fun x ↦ (f x - meanOver S a b U f x) ^ 2) =
      boxProbExpect D a b U (fun x ↦ f x ^ 2) -
        boxProbExpect D a b U (fun x ↦ f x * meanOver S a b U f x) := by
    rw [e, boxProbExpect_add (φ := fun x ↦ f x ^ 2 - 2 * (f x * meanOver S a b U f x))
        (ψ := fun x ↦ meanOver S a b U f x * meanOver S a b U f x) hU
        ((hf.fun_pow 2).fun_sub (continuous_const.fun_mul (hf.fun_mul hm))) (hm.fun_mul hm),
      boxProbExpect_sub (φ := fun x ↦ f x ^ 2)
        (ψ := fun x ↦ 2 * (f x * meanOver S a b U f x)) hU (hf.fun_pow 2)
        (continuous_const.fun_mul (hf.fun_mul hm)), boxProbExpect_const_mul hU (hf.fun_mul hm), h1]
    ring
  have e3 : boxProbExpect D a b U (fun x ↦ meanOver S a b U f x ^ 2) =
      boxProbExpect D a b U (fun x ↦ f x * meanOver S a b U f x) := by
    rw [← h1]
    exact congrArg _ (funext fun x ↦ sq _)
  have e4 : boxProbExpect D a b U (fun x ↦ f x - meanOver S a b U f x) = 0 := by
    rw [boxProbExpect_sub (φ := f) (ψ := fun x ↦ meanOver S a b U f x) hU hf hm, h2, sub_self]
  unfold varOf at h3 ⊢
  rw [e2, e4]
  rw [e3, h2] at h3
  linarith

/-- **THE COVARIANCE SPLIT BY THE MEAN OVER A SET.** -/
theorem abs_covOf_le_split (hlt : a < b) (S : Finset (Fin D)) {U f g : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hf : Continuous f) (hg : Continuous g) :
    |covOf a b U f g| ≤
      Real.sqrt (varOf a b U f) * Real.sqrt (boxProbExpect D a b U (varOver S a b U g)) +
        Real.sqrt (varOf a b U (meanOver S a b U f)) * Real.sqrt (varOf a b U g) := by
  have hfm := continuous_meanOver (a := a) (b := b) hlt S hU hf
  have hgm := continuous_meanOver (a := a) (b := b) hlt S hU hg
  have h1 := covOf_sub_right (a := a) (b := b) hU hf hg hgm
  have h2 : covOf a b U f (meanOver S a b U g) = covOf a b U (meanOver S a b U f) g := by
    rw [← covOf_meanOver hlt S hU hf hgm (readsOff_meanOver S U g), covOf_comm U _ g,
      ← covOf_meanOver hlt S hU hg hfm (readsOff_meanOver S U f), covOf_comm]
  have e : covOf a b U f g = covOf a b U f (fun x ↦ g x - meanOver S a b U g x) +
      covOf a b U (meanOver S a b U f) g := by
    rw [h1, h2]
    ring
  rw [e, ← varOf_sub_meanOver hlt S hU hg]
  exact (abs_add_le _ _).trans (add_le_add (abs_covOf_le hlt hU hf (hg.fun_sub hgm))
    (abs_covOf_le hlt hU hfm hg))

/-! ## Section 8. The mean over a set as a function of the outside -/

/-- **THE COUPLING OF THE COORDINATES OF `S'` TO THE COORDINATES OFF `S` IS AT MOST `ℓ`**: the
    mixed difference of the potential in a change of the first and a change of the second. -/
def CouplingLE (S' S : Finset (Fin D)) (a b ℓ : ℝ) (U : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ x x' z z' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
    (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) → (∀ i ∉ S', x i = x' i) →
    |(U (patch S x z') - U (patch S x z)) - (U (patch S x' z') - U (patch S x' z))| ≤
      ℓ * eDist z z' * eDist x x'

theorem sqrt_sq_div {c κ : ℝ} (hc : 0 ≤ c) : Real.sqrt (c ^ 2 / κ) = c / Real.sqrt κ := by
  rw [Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc]

/-- **THE LOCAL SLOPE OF A MEAN OVER A SET**, for a function that reads the set alone: the coupling
    of the set to its outside times the variance of the mean over a smaller set, and the coupling of
    the smaller set to the outside times the variance of the function. -/
theorem meanOver_local_slope (hlt : a < b) {S' S : Finset (Fin D)} (hSS : S' ⊆ S)
    {κ ℓ τ G : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) {U g : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hg : Continuous g) (hsc : MidConvexOn D a b U κ)
    (hcr : CouplingLE S S a b ℓ U) (hfar : CouplingLE S' S a b τ U) (hgr : ReadsOn S g)
    (hG : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |g x| ≤ G) {z z' : Fin D → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc a b) (hz' : ∀ i, z' i ∈ Set.Icc a b) :
    |meanOver S a b U g z - meanOver S a b U g z'| ≤
      (ℓ / Real.sqrt κ * Real.sqrt (varOver S a b U (meanOver S' a b U g) z) +
        τ / Real.sqrt κ * Real.sqrt (varOver S a b U g z)) * eDist z z' +
        18 * G * (ℓ * boxDiam D a b) ^ 2 * sqDist z z' := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = eDist z z' := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ eDist_nonneg z z'
  have hcz := continuous_patch_left S z
  have hcz' := continuous_patch_left S z'
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : (Fin D → ℝ) → ℝ, ∀ x, Δ x = U (patch S x z') - U (patch S x z) :=
    ⟨_, fun _ ↦ rfl⟩
  have hΔc : Continuous Δ := by
    have e : Δ = fun x ↦ U (patch S x z') - U (patch S x z) := funext hΔ
    rw [e]
    exact (hU.comp hcz').fun_sub (hU.comp hcz)
  have hΔr : ∀ x w : Fin D → ℝ, Δ (patch S x w) = Δ x := fun x w ↦ by
    rw [hΔ, hΔ, patch_patch_right, patch_patch_right]
  have hP : Continuous fun x ↦ U (patch S x z) := hU.comp hcz
  have hgz : Continuous fun x ↦ g (patch S x z) := hg.comp hcz
  -- the oscillation of the change
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin D → ℝ, x₀ = fun _ ↦ a := ⟨_, rfl⟩
  have hx₀b : ∀ i, x₀ i ∈ Set.Icc a b := fun i ↦ by
    rw [hx₀]
    exact ⟨le_rfl, hlt.le⟩
  have hosc : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      |Δ x - Δ x₀| ≤ ℓ * t * boxDiam D a b := fun x hx ↦ by
    have hx1 := patch_mem_box (S := S) hx hx₀b
    have h1 := hcr (patch S x x₀) x₀ z z' hx1 hx₀b hz hz' fun i hi ↦ patch_of_notMem hi x x₀
    rw [← hΔ, ← hΔ, hΔr, ← ht] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (eDist_le_boxDiam hlt.le hx1 hx₀b)
      (mul_nonneg hℓ ht0))
  have hresp := abs_response_le hlt hP hΔc hgz (G := G)
    (mul_nonneg (mul_nonneg hℓ ht0) (boxDiam_nonneg (D := D) hlt.le))
    (fun x hx ↦ hG _ (patch_mem_box hx hz)) hosc
  have eP : (fun x ↦ U (patch S x z) + Δ x) = fun x ↦ U (patch S x z') := by
    funext x
    rw [hΔ]
    ring
  have eg : (fun x ↦ g (patch S x z)) = fun x ↦ g (patch S x z') := by
    funext x
    rw [hgr, hgr]
  have eM : boxProbExpect D a b (fun x ↦ U (patch S x z')) (fun x ↦ g (patch S x z)) =
      meanOver S a b U g z' := by
    rw [eg]
    rfl
  rw [eP, eM] at hresp
  change |meanOver S a b U g z' - meanOver S a b U g z + _| ≤ _ at hresp
  -- the covariance
  have hsplit := abs_covOf_le_split hlt S' hP hgz hΔc
  have v1 : varOf a b (fun x ↦ U (patch S x z)) Δ ≤ (ℓ * t) ^ 2 / κ := by
    have h1 := varOver_le_of_lipschitz hlt S hκ (mul_nonneg hℓ ht0) hU hΔc hsc hz
      fun x x' hx hx' ↦ by
        have h2 := hcr (patch S x z) (patch S x' z) z z' (patch_mem_box hx hz)
          (patch_mem_box hx' hz) hz hz' fun i hi ↦ by rw [patch_of_notMem hi, patch_of_notMem hi]
        rw [← hΔ, ← hΔ, ← ht] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (eDist_patch_left_le S x x' z)
          (mul_nonneg hℓ ht0))
    have e : (fun x ↦ Δ (patch S x z)) = Δ := funext fun x ↦ hΔr x z
    unfold varOver at h1
    rwa [e] at h1
  have v2 : boxProbExpect D a b (fun x ↦ U (patch S x z))
      (varOver S' a b (fun x ↦ U (patch S x z)) Δ) ≤ (τ * t) ^ 2 / κ := by
    have h1 := boxProbExpect_mono hlt hP
      (φ := varOver S' a b (fun x ↦ U (patch S x z)) Δ) (ψ := fun _ ↦ (τ * t) ^ 2 / κ)
      (continuous_varOver hlt S' hP hΔc) continuous_const fun x hx ↦ by
        have hw := patch_mem_box (S := S) hx hz
        have e : varOver S' a b (fun x ↦ U (patch S x z)) Δ x =
            varOver S' a b U Δ (patch S x z) := by
          unfold varOver
          refine congrArg₂ (varOf a b) (funext fun x' ↦ ?_) (funext fun x' ↦ ?_)
          · rw [patch_patch_of_subset hSS]
          · rw [patch_patch_of_subset hSS, hΔr]
        rw [e]
        refine varOver_le_of_lipschitz hlt S' hκ (mul_nonneg hτ ht0) hU hΔc hsc hw
          fun x₁ x₂ hx₁ hx₂ ↦ ?_
        have h2 := hfar (patch S' x₁ (patch S x z)) (patch S' x₂ (patch S x z)) z z'
          (patch_mem_box hx₁ hw) (patch_mem_box hx₂ hw) hz hz' fun i hi ↦ by
            rw [patch_of_notMem hi, patch_of_notMem hi]
        rw [← hΔ, ← hΔ, ← ht] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (eDist_patch_left_le S' x₁ x₂ _)
          (mul_nonneg hτ ht0))
    rwa [boxProbExpect_const hlt hP] at h1
  have v3 : varOf a b (fun x ↦ U (patch S x z))
      (meanOver S' a b (fun x ↦ U (patch S x z)) fun x ↦ g (patch S x z)) =
      varOver S a b U (meanOver S' a b U g) z := by
    unfold varOver
    refine congrArg _ (funext fun x ↦ ?_)
    unfold meanOver
    simp only [patch_patch_of_subset hSS]
  have r1 := Real.sqrt_le_sqrt v1
  have r2 := Real.sqrt_le_sqrt v2
  rw [sqrt_sq_div (mul_nonneg hℓ ht0)] at r1
  rw [sqrt_sq_div (mul_nonneg hτ ht0)] at r2
  rw [v3] at hsplit
  change |covOf a b (fun x ↦ U (patch S x z)) (fun x ↦ g (patch S x z)) Δ| ≤
    Real.sqrt (varOver S a b U g z) * _ + _ at hsplit
  have hc2 := hsplit.trans (add_le_add
    (mul_le_mul_of_nonneg_left r2 (Real.sqrt_nonneg (varOver S a b U g z)))
    (mul_le_mul_of_nonneg_left r1
      (Real.sqrt_nonneg (varOver S a b U (meanOver S' a b U g) z))))
  rw [← ht, ← eDist_sq, ← ht]
  obtain ⟨Cv, hCv⟩ : ∃ Cv : ℝ,
      Cv = covOf a b (fun x ↦ U (patch S x z)) (fun x ↦ g (patch S x z)) Δ := ⟨_, rfl⟩
  rw [← hCv] at hresp hc2
  have e : meanOver S a b U g z - meanOver S a b U g z' =
      Cv - (meanOver S a b U g z' - meanOver S a b U g z + Cv) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add hc2 hresp).trans (le_of_eq ?_))
  ring

/-! ## Section 9. The fall of the variance from block to block -/

/-- **ONE BLOCK**: the variance of the mean over the larger set, from the part of the variance that
    the larger set takes from the mean over the smaller one and from the far coupling. -/
theorem varOf_meanOver_step (hlt : a < b) {S' S : Finset (Fin D)} (hSS : S' ⊆ S)
    {κ ℓ τ : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) {U g : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hg : Continuous g) (hsc : MidConvexOn D a b U κ)
    (hcr : CouplingLE S S a b ℓ U) (hfar : CouplingLE S' S a b τ U) (hgr : ReadsOn S g) :
    varOf a b U (meanOver S a b U g) ≤
      2 * ℓ ^ 2 / κ ^ 2 * (varOf a b U (meanOver S' a b U g) - varOf a b U (meanOver S a b U g)) +
        2 * τ ^ 2 / κ ^ 2 * (varOf a b U g - varOf a b U (meanOver S a b U g)) := by
  -- a bound of the function on the box
  obtain ⟨G, hG⟩ : ∃ G : ℝ, ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |g x| ≤ G := by
    obtain ⟨G, hG⟩ := (isCompact_univ_pi fun _ : Fin D ↦ isCompact_Icc (a := a)
      (b := b)).exists_bound_of_continuousOn hg.continuousOn
    exact ⟨G, fun x hx ↦ hG x (Set.mem_univ_pi.mpr hx)⟩
  have hM' := continuous_meanOver (a := a) (b := b) hlt S' hU hg
  have hM := continuous_meanOver (a := a) (b := b) hlt S hU hg
  have hV1 := continuous_varOver (a := a) (b := b) hlt S hU hM'
  have hV2 := continuous_varOver (a := a) (b := b) hlt S hU hg
  have n1 := varOver_nonneg (a := a) (b := b) hlt S hU hM'
  have n2 := varOver_nonneg (a := a) (b := b) hlt S hU hg
  have hℓκ : 0 ≤ 2 * (ℓ ^ 2 / κ) := by positivity
  have hτκ : 0 ≤ 2 * (τ ^ 2 / κ) := by positivity
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : (Fin D → ℝ) → ℝ, Γ = fun z ↦
      2 * (ℓ ^ 2 / κ) * varOver S a b U (meanOver S' a b U g) z +
        2 * (τ ^ 2 / κ) * varOver S a b U g z := ⟨_, rfl⟩
  have hΓc : Continuous Γ := by
    rw [hΓ]
    exact (continuous_const.fun_mul hV1).fun_add (continuous_const.fun_mul hV2)
  have hΓ0 : ∀ z, 0 ≤ Γ z := fun z ↦ by
    rw [hΓ]
    exact add_nonneg (mul_nonneg hℓκ (n1 z)) (mul_nonneg hτκ (n2 z))
  have hΓr : ReadsOff S Γ := fun x z ↦ by
    rw [hΓ]
    change _ * varOver S a b U _ (patch S x z) + _ * varOver S a b U g (patch S x z) = _
    rw [readsOff_varOver S U _ x z, readsOff_varOver S U g x z]
  have hroot : ∀ z, ℓ / Real.sqrt κ * Real.sqrt (varOver S a b U (meanOver S' a b U g) z) +
      τ / Real.sqrt κ * Real.sqrt (varOver S a b U g z) ≤ Real.sqrt (Γ z) := fun z ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 : (ℓ / Real.sqrt κ * Real.sqrt (varOver S a b U (meanOver S' a b U g) z)) ^ 2 =
        ℓ ^ 2 / κ * varOver S a b U (meanOver S' a b U g) z := by
      rw [mul_pow, div_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt (n1 z)]
    have e2 : (τ / Real.sqrt κ * Real.sqrt (varOver S a b U g z)) ^ 2 =
        τ ^ 2 / κ * varOver S a b U g z := by
      rw [mul_pow, div_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt (n2 z)]
    rw [hΓ]
    change _ ≤ 2 * (ℓ ^ 2 / κ) * _ + 2 * (τ ^ 2 / κ) * _
    nlinarith [sq_nonneg (ℓ / Real.sqrt κ *
      Real.sqrt (varOver S a b U (meanOver S' a b U g) z) -
        τ / Real.sqrt κ * Real.sqrt (varOver S a b U g z))]
  have h := varOf_le_of_local_slope hlt S (M := 18 * G * (ℓ * boxDiam D a b) ^ 2) (B := G) hκ hU
    hM hΓc hsc (readsOff_meanOver S U g) hΓr hΓ0
    (fun z z' hz hz' ↦ (meanOver_local_slope hlt hSS hκ hℓ hτ hU hg hsc hcr hfar hgr hG hz
      hz').trans (add_le_add (mul_le_mul_of_nonneg_right (hroot z) (eDist_nonneg z z')) le_rfl))
    fun z hz ↦ abs_boxProbExpect_le hlt (hU.comp (continuous_patch_left S z))
      (hg.comp (continuous_patch_left S z)) fun x hx ↦ hG _ (patch_mem_box hx hz)
  have e3 := varOf_meanOver_eq_add hlt hSS hU hg
  have e4 := varOf_eq_add hlt S hU hg
  have e5 : boxProbExpect D a b U Γ =
      2 * (ℓ ^ 2 / κ) * boxProbExpect D a b U (varOver S a b U (meanOver S' a b U g)) +
        2 * (τ ^ 2 / κ) * boxProbExpect D a b U (varOver S a b U g) := by
    rw [hΓ, boxProbExpect_add
        (φ := fun z ↦ 2 * (ℓ ^ 2 / κ) * varOver S a b U (meanOver S' a b U g) z)
        (ψ := fun z ↦ 2 * (τ ^ 2 / κ) * varOver S a b U g z) hU (continuous_const.fun_mul hV1)
        (continuous_const.fun_mul hV2), boxProbExpect_const_mul hU hV1,
      boxProbExpect_const_mul hU hV2]
  rw [e5] at h
  refine h.trans (le_of_eq ?_)
  have e6 : boxProbExpect D a b U (varOver S a b U (meanOver S' a b U g)) =
      varOf a b U (meanOver S' a b U g) - varOf a b U (meanOver S a b U g) := by linarith
  have e7 : boxProbExpect D a b U (varOver S a b U g) =
      varOf a b U g - varOf a b U (meanOver S a b U g) := by linarith
  rw [e6, e7]
  field_simp

/-- **The factor of one block**: `2 ℓ² / (κ² + 2 ℓ²)`, below one at every coupling. -/
def blockFactor (κ ℓ : ℝ) : ℝ := 2 * ℓ ^ 2 / (κ ^ 2 + 2 * ℓ ^ 2)

theorem blockFactor_nonneg (κ ℓ : ℝ) : 0 ≤ blockFactor κ ℓ :=
  div_nonneg (by positivity) (by positivity)

theorem blockFactor_lt_one {κ : ℝ} (hκ : 0 < κ) (ℓ : ℝ) : blockFactor κ ℓ < 1 := by
  unfold blockFactor
  rw [div_lt_one (by positivity)]
  linarith [pow_pos hκ 2]

/-- **THE SHARE OF THE VARIANCE LEFT AFTER `n` BLOCKS**: the factor of one block to the power `n`,
    and twice the square of the far coupling over the modulus. -/
def shareAfter (κ ℓ τ : ℝ) (n : ℕ) : ℝ := blockFactor κ ℓ ^ n + 2 * τ ^ 2 / κ ^ 2

theorem shareAfter_nonneg (κ ℓ τ : ℝ) (n : ℕ) : 0 ≤ shareAfter κ ℓ τ n :=
  add_nonneg (pow_nonneg (blockFactor_nonneg κ ℓ) n) (by positivity)

theorem share_step {κ ℓ τ v v' v₀ : ℝ} {n : ℕ} (hκ : 0 < κ) (hv : 0 ≤ v) (_hv0 : 0 ≤ v₀)
    (h : v ≤ 2 * ℓ ^ 2 / κ ^ 2 * (v' - v) + 2 * τ ^ 2 / κ ^ 2 * (v₀ - v))
    (h' : v' ≤ shareAfter κ ℓ τ n * v₀) : v ≤ shareAfter κ ℓ τ (n + 1) * v₀ := by
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ 2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = κ ^ 2 + 2 * ℓ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  have h1 : v * κ ^ 2 ≤ 2 * ℓ ^ 2 * (v' - v) + 2 * τ ^ 2 * (v₀ - v) := by
    have h2 := mul_le_mul_of_nonneg_right h hκ2.le
    have e : (2 * ℓ ^ 2 / κ ^ 2 * (v' - v) + 2 * τ ^ 2 / κ ^ 2 * (v₀ - v)) * κ ^ 2 =
        2 * ℓ ^ 2 * (v' - v) + 2 * τ ^ 2 * (v₀ - v) := by
      field_simp
    rwa [e] at h2
  have h3 : v * K ≤ 2 * ℓ ^ 2 * v' + 2 * τ ^ 2 * v₀ := by
    have h4 : 0 ≤ 2 * τ ^ 2 * v := by positivity
    rw [hK]
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * τ ^ 2 / κ ^ 2 := ⟨_, rfl⟩
  have hE2 : 2 * τ ^ 2 = E * κ ^ 2 := by
    rw [hE]
    field_simp
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = blockFactor κ ℓ ^ n := ⟨_, rfl⟩
  have hf : blockFactor κ ℓ * K = 2 * ℓ ^ 2 := by
    unfold blockFactor
    rw [← hK, div_mul_cancel₀ _ hK0.ne']
  unfold shareAfter at h' ⊢
  rw [← hE, ← hp] at h'
  rw [← hE, pow_succ, ← hp]
  refine le_of_mul_le_mul_right ?_ hK0
  have h5 : 2 * ℓ ^ 2 * v' ≤ 2 * ℓ ^ 2 * ((p + E) * v₀) :=
    mul_le_mul_of_nonneg_left h' (by positivity)
  have e : (p * blockFactor κ ℓ + E) * v₀ * K =
      p * (blockFactor κ ℓ * K) * v₀ + E * K * v₀ := by ring
  rw [e, hf]
  rw [hE2] at h3
  rw [hK] at h3 ⊢
  nlinarith

/-- **THE FALL OF THE VARIANCE THROUGH A CHAIN OF BLOCKS WITH ANY COUPLINGS.** `S 0 = ∅`, `S 1`,
    `S 2`, .. is a growing chain of sets of coordinates; the potential has the modulus `κ`, the
    coupling of a set to its outside is at most `ℓ`, and the coupling of a set to the outside of the
    next one at most `τ`. The mean over the set `n` of a function of the coordinates of `S 1` has at
    most the share `θ ^ n + 2 (τ / κ)²` of its variance, `θ = 2 ℓ² / (κ² + 2 ℓ²)`. -/
theorem varOf_meanOver_chain (hlt : a < b) {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {κ ℓ τ : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ)
    {U g : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hg : Continuous g)
    (hsc : MidConvexOn D a b U κ) {n : ℕ}
    (hcr : ∀ i < n, CouplingLE (S (i + 1)) (S (i + 1)) a b ℓ U)
    (hfar : ∀ i < n, CouplingLE (S i) (S (i + 1)) a b τ U) (hgr : ReadsOn (S 1) g) :
    varOf a b U (meanOver (S n) a b U g) ≤ shareAfter κ ℓ τ n * varOf a b U g := by
  have hv0 := varOf_nonneg (a := a) (b := b) hlt hU hg
  have hS1 : ∀ i, S 1 ⊆ S (i + 1) := fun i ↦ by
    induction i with
    | zero => exact Finset.Subset.refl _
    | succ i ih => exact ih.trans (hmono (i + 1))
  induction n with
  | zero =>
    rw [hS0, meanOver_empty hlt]
    unfold shareAfter
    rw [pow_zero]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * τ ^ 2 / κ ^ 2) hv0]
  | succ n ih =>
    have h1 := ih (fun i hi ↦ hcr i (hi.trans (Nat.lt_succ_self n)))
      fun i hi ↦ hfar i (hi.trans (Nat.lt_succ_self n))
    have h2 := varOf_meanOver_step hlt (hmono n) hκ hℓ hτ hU hg hsc
      (hcr n (Nat.lt_succ_self n)) (hfar n (Nat.lt_succ_self n)) (hgr.mono (hS1 n))
    exact share_step hκ (varOf_nonneg hlt hU (continuous_meanOver hlt _ hU hg)) hv0 h2 h1

/-! ## Section 10. Covariances across a chain of blocks -/

theorem varOf_le_of_lipschitz (hlt : a < b) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f)
    (hsc : MidConvexOn D a b U κ)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |f x - f x'| ≤ L * eDist x x') : varOf a b U f ≤ L ^ 2 / κ :=
  boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL hU hf hsc hlip

/-- **THE COVARIANCE ACROSS A CHAIN OF BLOCKS**: of a function of the first block and any function,
    from the variances and the constant of the second one in the coordinates of the last set. -/
theorem abs_covOf_le_of_chain (hlt : a < b) {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {κ ℓ τ L : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ)
    (hL : 0 ≤ L) {U g h : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hg : Continuous g)
    (hh : Continuous h) (hsc : MidConvexOn D a b U κ) {n : ℕ}
    (hcr : ∀ i < n, CouplingLE (S (i + 1)) (S (i + 1)) a b ℓ U)
    (hfar : ∀ i < n, CouplingLE (S i) (S (i + 1)) a b τ U) (hgr : ReadsOn (S 1) g)
    (hhl : ∀ x x' z : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      (∀ i, z i ∈ Set.Icc a b) → |h (patch (S n) x z) - h (patch (S n) x' z)| ≤ L * eDist x x') :
    |covOf a b U g h| ≤ Real.sqrt (varOf a b U g) *
      (L / Real.sqrt κ + Real.sqrt (shareAfter κ ℓ τ n) * Real.sqrt (varOf a b U h)) := by
  have h1 := abs_covOf_le_split (a := a) (b := b) hlt (S n) hU hg hh
  have h2 := varOf_meanOver_chain hlt hS0 hmono hκ hℓ hτ hU hg hsc hcr hfar hgr
  have h3 : boxProbExpect D a b U (varOver (S n) a b U h) ≤ L ^ 2 / κ := by
    have h4 := boxProbExpect_mono hlt hU (φ := varOver (S n) a b U h) (ψ := fun _ ↦ L ^ 2 / κ)
      (continuous_varOver hlt (S n) hU hh) continuous_const fun z hz ↦
        varOver_le_of_lipschitz hlt (S n) hκ hL hU hh hsc hz fun x x' hx hx' ↦ hhl x x' z hx hx' hz
    rwa [boxProbExpect_const hlt hU] at h4
  have r3 := Real.sqrt_le_sqrt h3
  rw [sqrt_sq_div hL] at r3
  have r2 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_mul (shareAfter_nonneg κ ℓ τ n)] at r2
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left r3 (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right r2 (Real.sqrt_nonneg _))).trans (le_of_eq ?_))
  ring

/-- **THE COVARIANCE OF A FUNCTION OF THE FIRST BLOCK AND A FUNCTION OF THE COORDINATES BEHIND THE
    LAST ONE**, with their constants in the Euclidean norm: at most the root of the share left after
    `n` blocks times the product of the constants over the modulus. -/
theorem abs_covOf_le_of_gradients (hlt : a < b) {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {κ ℓ τ Lg Lh : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ)
    (hLg : 0 ≤ Lg) (hLh : 0 ≤ Lh) {U g h : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hg : Continuous g) (hh : Continuous h) (hsc : MidConvexOn D a b U κ) {n : ℕ}
    (hcr : ∀ i < n, CouplingLE (S (i + 1)) (S (i + 1)) a b ℓ U)
    (hfar : ∀ i < n, CouplingLE (S i) (S (i + 1)) a b τ U) (hgr : ReadsOn (S 1) g)
    (hhr : ReadsOff (S n) h)
    (hgl : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |g x - g x'| ≤ Lg * eDist x x')
    (hhl : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |h x - h x'| ≤ Lh * eDist x x') :
    |covOf a b U g h| ≤ Real.sqrt (shareAfter κ ℓ τ n) * (Lg * Lh / κ) := by
  have h1 := abs_covOf_le_of_chain (L := 0) hlt hS0 hmono hκ hℓ hτ le_rfl hU hg hh hsc hcr hfar
    hgr fun x x' z _ _ _ ↦ by rw [hhr, hhr, sub_self, abs_zero, zero_mul]
  have r1 := Real.sqrt_le_sqrt (varOf_le_of_lipschitz hlt hκ hLg hU hg hsc hgl)
  have r2 := Real.sqrt_le_sqrt (varOf_le_of_lipschitz hlt hκ hLh hU hh hsc hhl)
  rw [sqrt_sq_div hLg] at r1
  rw [sqrt_sq_div hLh] at r2
  rw [zero_div, zero_add] at h1
  have hs := Real.sqrt_nonneg (shareAfter κ ℓ τ n)
  have hk : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  refine h1.trans ((mul_le_mul r1 (mul_le_mul_of_nonneg_left r2 hs)
    (mul_nonneg hs (Real.sqrt_nonneg _)) (div_nonneg hLg (Real.sqrt_nonneg _))).trans
      (le_of_eq ?_))
  calc Lg / Real.sqrt κ * (Real.sqrt (shareAfter κ ℓ τ n) * (Lh / Real.sqrt κ))
      = Real.sqrt (shareAfter κ ℓ τ n) * (Lg * Lh / (Real.sqrt κ * Real.sqrt κ)) := by
        rw [mul_left_comm, div_mul_div_comm]
    _ = Real.sqrt (shareAfter κ ℓ τ n) * (Lg * Lh / κ) := by rw [hk]

/-! ## Section 11. The mean over the outside of a block as a function of the block -/

theorem patch_compl_eq (S : Finset (Fin D)) (x z : Fin D → ℝ) : patch Sᶜ x z = patch S z x := by
  funext i
  by_cases h : i ∈ S
  · rw [patch_of_mem h, patch_of_notMem fun h' ↦ Finset.mem_compl.mp h' h]
  · rw [patch_of_notMem h, patch_of_mem (Finset.mem_compl.mpr h)]

/-- The mixed difference of a well between two sets of coordinates is zero. -/
theorem well_exchange (T S : Finset (Fin D)) (κ : ℝ) (x x' z z' : Fin D → ℝ) :
    (well T κ (patch S x z') - well T κ (patch S x z)) -
      (well T κ (patch S x' z') - well T κ (patch S x' z)) = 0 := by
  unfold well
  have e : ∑ i ∈ T, patch S x z' i ^ 2 - ∑ i ∈ T, patch S x z i ^ 2 -
      (∑ i ∈ T, patch S x' z' i ^ 2 - ∑ i ∈ T, patch S x' z i ^ 2) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : i ∈ S
    · rw [patch_of_mem h, patch_of_mem h, patch_of_mem h, patch_of_mem h]
      ring
    · rw [patch_of_notMem h, patch_of_notMem h, patch_of_notMem h, patch_of_notMem h]
      ring
  linear_combination κ / 2 * e

theorem couplingLE_condPot {S' S T : Finset (Fin D)} {ℓ κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    {y : Fin D → ℝ} (h : CouplingLE S' S a b ℓ fun x ↦ W (patch T x y)) :
    CouplingLE S' S a b ℓ (condPot T κ W y) := fun x x' z z' hx hx' hz hz' he ↦ by
  have h1 := h x x' z z' hx hx' hz hz' he
  have h2 := well_exchange Tᶜ S κ x x' z z'
  have e : (condPot T κ W y (patch S x z') - condPot T κ W y (patch S x z)) -
      (condPot T κ W y (patch S x' z') - condPot T κ W y (patch S x' z)) =
      (W (patch T (patch S x z') y) - W (patch T (patch S x z) y)) -
        (W (patch T (patch S x' z') y) - W (patch T (patch S x' z) y)) := by
    unfold condPot
    linear_combination h2
  rw [e]
  exact h1

theorem CouplingLE.slice {S' S T : Finset (Fin D)} (hST : S ⊆ T) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {W : (Fin D → ℝ) → ℝ} (h : CouplingLE S' S a b ℓ W) {y : Fin D → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) : CouplingLE S' S a b ℓ fun x ↦ W (patch T x y) :=
  fun x x' z z' hx hx' hz hz' he ↦ by
    have h1 := h x x' (patch T z y) (patch T z' y) hx hx' (patch_mem_box hz hy)
      (patch_mem_box hz' hy) he
    simp only [patch_patch_of_subset hST] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (eDist_patch_left_le T z z' y) hℓ) (eDist_nonneg _ _))

/-- The coupling to the coordinates off a set and off the block, read at a fixed block. -/
theorem CouplingLE.slice_union {S' S Y : Finset (Fin D)} (_hSY : S ⊆ Yᶜ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {W : (Fin D → ℝ) → ℝ} (h : CouplingLE S' (S ∪ Y) a b ℓ W) {y : Fin D → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) : CouplingLE S' S a b ℓ fun x ↦ W (patch Yᶜ x y) :=
  fun x x' z z' hx hx' hz hz' he ↦ by
    have e : ∀ u w : Fin D → ℝ, patch (S ∪ Y) (patch Yᶜ u y) w = patch Yᶜ (patch S u w) y :=
      fun u w ↦ by
        funext i
        by_cases h1 : i ∈ Y
        · rw [patch_of_mem (Finset.mem_union_right S h1),
            patch_of_notMem fun h' ↦ Finset.mem_compl.mp h' h1,
            patch_of_notMem fun h' ↦ Finset.mem_compl.mp h' h1]
        · by_cases h2 : i ∈ S
          · rw [patch_of_mem (Finset.mem_union_left Y h2), patch_of_mem (Finset.mem_compl.mpr h1),
              patch_of_mem (Finset.mem_compl.mpr h1), patch_of_mem h2]
          · rw [patch_of_notMem fun h' ↦ (Finset.mem_union.mp h').elim h2 h1,
              patch_of_mem (Finset.mem_compl.mpr h1), patch_of_notMem h2]
    have h1 := h (patch Yᶜ x y) (patch Yᶜ x' y) z z' (patch_mem_box hx hy) (patch_mem_box hx' hy)
      hz hz' fun i hi ↦ by
        by_cases h1 : i ∈ Yᶜ
        · rw [patch_of_mem h1, patch_of_mem h1, he i hi]
        · rw [patch_of_notMem h1, patch_of_notMem h1]
    rw [e, e, e, e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (eDist_patch_left_le Yᶜ x x' y)
      (mul_nonneg hℓ (eDist_nonneg z z')))

/-- **The mean of a function given the first block has a small variance** when the function reads
    the coordinates in the chain weakly. -/
theorem sqrt_varOf_mean_first_block_le (hlt : a < b) {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {κ ℓ τ L : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ)
    (hL : 0 ≤ L) {U h : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hh : Continuous h)
    (hsc : MidConvexOn D a b U κ) {n : ℕ}
    (hcr : ∀ i < n, CouplingLE (S (i + 1)) (S (i + 1)) a b ℓ U)
    (hfar : ∀ i < n, CouplingLE (S i) (S (i + 1)) a b τ U)
    (hhl : ∀ x x' z : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      (∀ i, z i ∈ Set.Icc a b) → |h (patch (S n) x z) - h (patch (S n) x' z)| ≤ L * eDist x x') :
    Real.sqrt (varOf a b U (meanOver (S 1)ᶜ a b U h)) ≤
      L / Real.sqrt κ + Real.sqrt (shareAfter κ ℓ τ n) * Real.sqrt (varOf a b U h) := by
  have hg := continuous_meanOver (a := a) (b := b) hlt (S 1)ᶜ hU hh
  have hgr : ReadsOn (S 1) (meanOver (S 1)ᶜ a b U h) := fun x z ↦ by
    rw [← patch_compl_eq (S 1) z x, readsOff_meanOver]
  have h1 := abs_covOf_le_of_chain hlt hS0 hmono hκ hℓ hτ hL hU hg hh hsc hcr hfar hgr hhl
  have h2 : covOf a b U (meanOver (S 1)ᶜ a b U h) h = varOf a b U (meanOver (S 1)ᶜ a b U h) := by
    rw [varOf_eq_covOf, covOf_comm, covOf_meanOver hlt (S 1)ᶜ hU hh hg (readsOff_meanOver _ U h)]
  have hv := varOf_nonneg (a := a) (b := b) hlt hU hg
  rw [h2, abs_of_nonneg hv] at h1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (varOf a b U (meanOver (S 1)ᶜ a b U h)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hr2 : varOf a b U (meanOver (S 1)ᶜ a b U h) = r * r := by
    rw [hr, Real.mul_self_sqrt hv]
  rw [← hr, hr2] at h1
  rw [← hr]
  rcases hr0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact add_nonneg (div_nonneg hL (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact le_of_mul_le_mul_left h1 h0

/-- **The constant of the mean over the outside of a block, in the block**, after `n` blocks of the
    chain. -/
def blockSlope (κ ℓ τ Λ τh : ℝ) (n : ℕ) : ℝ :=
  τh + (Λ * τ + (τh + Real.sqrt (shareAfter κ ℓ τ n) * Λ) * ℓ) / κ

theorem blockSlope_nonneg {κ ℓ τ Λ τh : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ)
    (hτh : 0 ≤ τh) (n : ℕ) : 0 ≤ blockSlope κ ℓ τ Λ τh n :=
  add_nonneg hτh (div_nonneg (add_nonneg (mul_nonneg hΛ hτ) (mul_nonneg (add_nonneg hτh
    (mul_nonneg (Real.sqrt_nonneg _) hΛ)) hℓ)) hκ.le)

/-- **THE DATA OF A BLOCK `Y` AND A CHAIN OF SETS ROUND IT**: the potential has the modulus `κ`; the
    coupling of the outside of the block to the block, and of each set of the chain to its outside,
    is at most `ℓ`; the coupling of the coordinates outside the first set to the block, and of each
    set of the chain to the coordinates off the next one and off the block, is at most `τ`. -/
structure BlockChain (Y : Finset (Fin D)) (S : ℕ → Finset (Fin D)) (n : ℕ) (a b κ ℓ τ : ℝ)
    (W : (Fin D → ℝ) → ℝ) : Prop where
  cont : Continuous W
  convex : MidConvexOn D a b W κ
  toBlock : CouplingLE Yᶜ Yᶜ a b ℓ W
  toBlockFar : CouplingLE (Yᶜ \ S 1) Yᶜ a b τ W
  cross : ∀ i < n, CouplingLE (S (i + 1)) (S (i + 1)) a b ℓ W
  far : ∀ i < n, CouplingLE (S i) (S (i + 1) ∪ Y) a b τ W

/-- **THE DATA OF A CHANGE OF THE POTENTIAL FAR FROM THE BLOCK**: its constant in the block and in
    the last set of the chain is at most `τh`, and in all the coordinates off the block at most
    `Λ`. -/
structure FarChange (Y Sn : Finset (Fin D)) (a b Λ τh : ℝ) (h : (Fin D → ℝ) → ℝ) : Prop where
  cont : Continuous h
  block : ∀ x y y' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
    (∀ i, y' i ∈ Set.Icc a b) → |h (patch Yᶜ x y') - h (patch Yᶜ x y)| ≤ τh * eDist y y'
  last : ∀ x x' z : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
    (∀ i, z i ∈ Set.Icc a b) → |h (patch Sn x z) - h (patch Sn x' z)| ≤ τh * eDist x x'
  outside : ∀ x x' y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
    (∀ i, y i ∈ Set.Icc a b) → |h (patch Yᶜ x y) - h (patch Yᶜ x' y)| ≤ Λ * eDist x x'

/-- **THE LOCAL SLOPE IN THE BLOCK OF THE MEAN OVER ITS OUTSIDE** of a far change. -/
theorem meanOver_block_slope (hlt : a < b) {Y : Finset (Fin D)} {S : ℕ → Finset (Fin D)}
    (hS0 : S 0 = ∅) (hmono : ∀ i, S i ⊆ S (i + 1)) (hSY : ∀ i, S i ⊆ Yᶜ) {n : ℕ}
    {κ ℓ τ Λ τh H : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hτh : 0 ≤ τh)
    {W h : (Fin D → ℝ) → ℝ} (hW : BlockChain Y S n a b κ ℓ τ W)
    (hh : FarChange Y (S n) a b Λ τh h)
    (hH : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ H) {y y' : Fin D → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) (hy' : ∀ i, y' i ∈ Set.Icc a b) :
    |meanOver Yᶜ a b W h y - meanOver Yᶜ a b W h y'| ≤
      blockSlope κ ℓ τ Λ τh n * eDist y y' +
        18 * H * (ℓ * boxDiam D a b) ^ 2 * sqDist y y' := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = eDist y y' := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ eDist_nonneg y y'
  have hcy := continuous_patch_left Yᶜ y
  have hcy' := continuous_patch_left Yᶜ y'
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : (Fin D → ℝ) → ℝ, ∀ x, Δ x = W (patch Yᶜ x y') - W (patch Yᶜ x y) :=
    ⟨_, fun _ ↦ rfl⟩
  have hΔc : Continuous Δ := by
    have e : Δ = fun x ↦ W (patch Yᶜ x y') - W (patch Yᶜ x y) := funext hΔ
    rw [e]
    exact (hW.cont.comp hcy').fun_sub (hW.cont.comp hcy)
  have hΔr : ∀ x w : Fin D → ℝ, Δ (patch Yᶜ x w) = Δ x := fun x w ↦ by
    rw [hΔ, hΔ, patch_patch_right, patch_patch_right]
  have hP : Continuous fun x ↦ W (patch Yᶜ x y) := hW.cont.comp hcy
  have hhy : Continuous fun x ↦ h (patch Yᶜ x y) := hh.cont.comp hcy
  have hhy' : Continuous fun x ↦ h (patch Yᶜ x y') := hh.cont.comp hcy'
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin D → ℝ, x₀ = fun _ ↦ a := ⟨_, rfl⟩
  have hx₀b : ∀ i, x₀ i ∈ Set.Icc a b := fun i ↦ by
    rw [hx₀]
    exact ⟨le_rfl, hlt.le⟩
  -- the change reads the outside of the block with the constant `ℓ t`
  have hΔl : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |Δ x - Δ x'| ≤ ℓ * t * eDist x x' := fun x x' hx hx' ↦ by
    have h1 := hW.toBlock (patch Yᶜ x y) (patch Yᶜ x' y) y y' (patch_mem_box hx hy)
      (patch_mem_box hx' hy) hy hy' fun i hi ↦ by rw [patch_of_notMem hi, patch_of_notMem hi]
    rw [← hΔ, ← hΔ, hΔr, hΔr, ← ht] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (eDist_patch_left_le Yᶜ x x' y)
      (mul_nonneg hℓ ht0))
  have hosc : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      |Δ x - Δ x₀| ≤ ℓ * t * boxDiam D a b := fun x hx ↦ (hΔl x x₀ hx hx₀b).trans
    (mul_le_mul_of_nonneg_left (eDist_le_boxDiam hlt.le hx hx₀b) (mul_nonneg hℓ ht0))
  have hresp := abs_response_le hlt hP hΔc hhy (G := H)
    (mul_nonneg (mul_nonneg hℓ ht0) (boxDiam_nonneg (D := D) hlt.le))
    (fun x hx ↦ hH _ (patch_mem_box hx hy)) hosc
  have eP : (fun x ↦ W (patch Yᶜ x y) + Δ x) = fun x ↦ W (patch Yᶜ x y') := by
    funext x
    rw [hΔ]
    ring
  rw [eP] at hresp
  -- the change of the function itself
  have hP' : Continuous fun x ↦ W (patch Yᶜ x y') := hW.cont.comp hcy'
  have hdir : |meanOver Yᶜ a b W h y' -
      boxProbExpect D a b (fun x ↦ W (patch Yᶜ x y')) fun x ↦ h (patch Yᶜ x y)| ≤ τh * t := by
    unfold meanOver
    rw [← boxProbExpect_sub hP' hhy' hhy]
    exact abs_boxProbExpect_le hlt hP' (hhy'.fun_sub hhy) fun x hx ↦ by
      rw [ht]
      exact hh.block x y y' hx hy hy'
  -- the law of the outside, with a well in the coordinates of the block
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin D → ℝ) → ℝ, Q = condPot Yᶜ κ W y := ⟨_, rfl⟩
  have hQc : Continuous Q := by
    rw [hQ]
    exact continuous_condPot Yᶜ κ hW.cont y
  have hQs : MidConvexOn D a b Q κ := by
    rw [hQ]
    exact midConvexOn_condPot Yᶜ hW.convex hy
  have hQr : ∀ i < n, CouplingLE (S (i + 1)) (S (i + 1)) a b ℓ Q := fun i hi ↦ by
    rw [hQ]
    exact couplingLE_condPot ((hW.cross i hi).slice (hSY (i + 1)) hℓ hy)
  have hQf : ∀ i < n, CouplingLE (S i) (S (i + 1)) a b τ Q := fun i hi ↦ by
    rw [hQ]
    exact couplingLE_condPot ((hW.far i hi).slice_union (hSY (i + 1)) hτ hy)
  have hcQ : covOf a b (fun x ↦ W (patch Yᶜ x y)) (fun x ↦ h (patch Yᶜ x y)) Δ =
      covOf a b Q (fun x ↦ h (patch Yᶜ x y)) Δ := by
    have e1 := boxProbExpect_condPot hlt Yᶜ κ hW.cont (hh.cont.fun_mul hΔc) y
    have e2 := boxProbExpect_condPot hlt Yᶜ κ hW.cont hh.cont y
    have e3 := boxProbExpect_condPot hlt Yᶜ κ hW.cont hΔc y
    unfold meanOver at e1 e2 e3
    simp only [hΔr] at e1 e3
    unfold covOf
    rw [hQ, e1, e2, e3]
  have hvΔ := varOf_le_of_lipschitz hlt hκ (mul_nonneg hℓ ht0) hQc hΔc hQs hΔl
  have hvh : varOf a b Q (fun x ↦ h (patch Yᶜ x y)) ≤ Λ ^ 2 / κ :=
    varOf_le_of_lipschitz hlt hκ hΛ hQc hhy hQs fun x x' hx hx' ↦ hh.outside x x' y hx hx' hy
  have hvf : boxProbExpect D a b Q (varOver (S 1)ᶜ a b Q Δ) ≤ (τ * t) ^ 2 / κ := by
    have h1 := boxProbExpect_mono hlt hQc (φ := varOver (S 1)ᶜ a b Q Δ)
      (ψ := fun _ ↦ (τ * t) ^ 2 / κ) (continuous_varOver hlt (S 1)ᶜ hQc hΔc) continuous_const
      fun w hw ↦ varOver_le_of_lipschitz hlt (S 1)ᶜ hκ (mul_nonneg hτ ht0) hQc hΔc hQs hw
        fun x x' hx hx' ↦ by
          have b1 := patch_mem_box (S := (S 1)ᶜ) hx hw
          have b2 := patch_mem_box (S := (S 1)ᶜ) hx' hw
          have h2 := hW.toBlockFar (patch Yᶜ (patch (S 1)ᶜ x w) y) (patch Yᶜ (patch (S 1)ᶜ x' w) y)
            y y' (patch_mem_box b1 hy) (patch_mem_box b2 hy) hy hy' fun i hi ↦ by
              by_cases h3 : i ∈ Yᶜ
              · have h4 : i ∉ (S 1)ᶜ := fun h5 ↦
                  hi (Finset.mem_sdiff.mpr ⟨h3, Finset.mem_compl.mp h5⟩)
                rw [patch_of_mem h3, patch_of_mem h3, patch_of_notMem h4, patch_of_notMem h4]
              · rw [patch_of_notMem h3, patch_of_notMem h3]
          rw [← hΔ, ← hΔ, hΔr, hΔr, ← ht] at h2
          exact h2.trans (mul_le_mul_of_nonneg_left ((eDist_patch_left_le Yᶜ _ _ y).trans
            (eDist_patch_left_le (S 1)ᶜ x x' w)) (mul_nonneg hτ ht0))
    rwa [boxProbExpect_const hlt hQc] at h1
  have hfirst := sqrt_varOf_mean_first_block_le (h := fun x ↦ h (patch Yᶜ x y)) hlt hS0 hmono hκ
    hℓ hτ hτh hQc hhy hQs hQr hQf fun x x' z hx hx' hz ↦ by
      rw [← patch_patch_of_subset (hSY n), ← patch_patch_of_subset (hSY n)]
      exact hh.last x x' (patch Yᶜ z y) hx hx' (patch_mem_box hz hy)
  have hsplit := abs_covOf_le_split hlt (S 1)ᶜ hQc hhy hΔc
  have r1 := Real.sqrt_le_sqrt hvΔ
  have r2 := Real.sqrt_le_sqrt hvh
  have r3 := Real.sqrt_le_sqrt hvf
  rw [sqrt_sq_div (mul_nonneg hℓ ht0)] at r1
  rw [sqrt_sq_div hΛ] at r2
  rw [sqrt_sq_div (mul_nonneg hτ ht0)] at r3
  have hs := Real.sqrt_nonneg (shareAfter κ ℓ τ n)
  have hk0 := Real.sqrt_nonneg κ
  have hk : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  have hfirst' := hfirst.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left r2 hs))
  have hcov : |covOf a b Q (fun x ↦ h (patch Yᶜ x y)) Δ| ≤
      Λ / Real.sqrt κ * (τ * t / Real.sqrt κ) +
        (τh / Real.sqrt κ + Real.sqrt (shareAfter κ ℓ τ n) * (Λ / Real.sqrt κ)) *
          (ℓ * t / Real.sqrt κ) :=
    hsplit.trans (add_le_add
      (mul_le_mul r2 r3 (Real.sqrt_nonneg _) (div_nonneg hΛ hk0))
      (mul_le_mul hfirst' r1 (Real.sqrt_nonneg _) (add_nonneg (div_nonneg hτh hk0)
        (mul_nonneg hs (div_nonneg hΛ hk0)))))
  have ecov : Λ / Real.sqrt κ * (τ * t / Real.sqrt κ) +
      (τh / Real.sqrt κ + Real.sqrt (shareAfter κ ℓ τ n) * (Λ / Real.sqrt κ)) *
        (ℓ * t / Real.sqrt κ) =
      (Λ * τ + (τh + Real.sqrt (shareAfter κ ℓ τ n) * Λ) * ℓ) / κ * t := by
    have e : ∀ u v : ℝ, u / Real.sqrt κ * (v / Real.sqrt κ) = u * v / κ := fun u v ↦ by
      rw [div_mul_div_comm, hk]
    have e2 : τh / Real.sqrt κ + Real.sqrt (shareAfter κ ℓ τ n) * (Λ / Real.sqrt κ) =
        (τh + Real.sqrt (shareAfter κ ℓ τ n) * Λ) / Real.sqrt κ := by ring
    rw [e2, e, e]
    ring
  rw [ecov] at hcov
  rw [hcQ] at hresp
  obtain ⟨Cv, hCv⟩ : ∃ Cv : ℝ, Cv = covOf a b Q (fun x ↦ h (patch Yᶜ x y)) Δ := ⟨_, rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : ℝ, mm = boxProbExpect D a b (fun x ↦ W (patch Yᶜ x y'))
    fun x ↦ h (patch Yᶜ x y) := ⟨_, rfl⟩
  rw [← hCv] at hresp hcov
  rw [← hmm] at hresp hdir
  change |mm - meanOver Yᶜ a b W h y + Cv| ≤ _ at hresp
  rw [← ht, ← eDist_sq, ← ht]
  have e : meanOver Yᶜ a b W h y - meanOver Yᶜ a b W h y' =
      Cv - (mm - meanOver Yᶜ a b W h y + Cv) - (meanOver Yᶜ a b W h y' - mm) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hcov hresp))
    hdir).trans (le_of_eq ?_))
  unfold blockSlope
  ring

/-! ## Section 12. From local slopes to a constant on the box -/

/-- **A function with a local slope at most `c`, up to a square, has the constant `c`** on the
    box. -/
theorem abs_sub_le_of_local_slope {F : (Fin D → ℝ) → ℝ} {c M : ℝ}
    (h : ∀ z z' : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → (∀ i, z' i ∈ Set.Icc a b) →
      |F z - F z'| ≤ c * eDist z z' + M * sqDist z z') {z z' : Fin D → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc a b) (hz' : ∀ i, z' i ∈ Set.Icc a b) :
    |F z - F z'| ≤ c * eDist z z' := by
  have key : ∀ n : ℕ, |F z - F z'| ≤ c * eDist z z' + M * sqDist z z' * (1 / ((n : ℝ) + 1)) :=
    fun n ↦ by
      obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) + 1 := ⟨_, rfl⟩
      have hN0 : 0 < N := by
        rw [hN]
        positivity
      obtain ⟨p, hp⟩ : ∃ p : ℕ → Fin D → ℝ, ∀ k i, p k i = z i + (k : ℝ) / N * (z' i - z i) :=
        ⟨_, fun _ _ ↦ rfl⟩
      have hpb : ∀ k ≤ n + 1, ∀ i, p k i ∈ Set.Icc a b := fun k hk i ↦ by
        have h1 : (k : ℝ) / N ≤ 1 := by
          rw [div_le_one hN0, hN]
          exact_mod_cast hk
        have h0 : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN0.le
        have h2 := hz i
        have h3 := hz' i
        rw [hp]
        constructor
        · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h3.1),
            mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.1)]
        · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h3.2),
            mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.2)]
      have hsq : ∀ k, sqDist (p k) (p (k + 1)) = sqDist z z' * (1 / N) ^ 2 := fun k ↦ by
        unfold sqDist
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hp, hp, Nat.cast_succ]
        field_simp
        ring
      have hed : ∀ k, eDist (p k) (p (k + 1)) = eDist z z' * (1 / N) := fun k ↦ by
        unfold eDist
        rw [hsq, Real.sqrt_mul (sqDist_nonneg z z'), Real.sqrt_sq (by positivity)]
      have h0 : p 0 = z := funext fun i ↦ by
        rw [hp, Nat.cast_zero, zero_div, zero_mul, add_zero]
      have h1 : p (n + 1) = z' := funext fun i ↦ by
        have e : ((n + 1 : ℕ) : ℝ) = N := by
          rw [hN, Nat.cast_succ]
        rw [hp, e, div_self hN0.ne', one_mul, add_sub_cancel]
      have ht : F z' - F z = ∑ k ∈ Finset.range (n + 1), (F (p (k + 1)) - F (p k)) := by
        rw [Finset.sum_range_sub (fun k ↦ F (p k)), h0, h1]
      have hs : |∑ k ∈ Finset.range (n + 1), (F (p (k + 1)) - F (p k))| ≤
          ∑ _k ∈ Finset.range (n + 1),
            (c * (eDist z z' * (1 / N)) + M * (sqDist z z' * (1 / N) ^ 2)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          have h2 := h (p k) (p (k + 1)) (hpb k (by omega)) (hpb (k + 1) (by omega))
          rwa [hed, hsq, abs_sub_comm] at h2)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, ← hN, ← ht,
        abs_sub_comm] at hs
      refine hs.trans (le_of_eq ?_)
      rw [← hN]
      field_simp
  have hlim : Tendsto (fun n : ℕ ↦ c * eDist z z' + M * sqDist z z' * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (c * eDist z z' + M * sqDist z z' * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

/-! ## Section 13. The means of a function of the block at two potentials -/

/-- The potentials between two potentials. -/
def linePot (W₀ W₁ : (Fin D → ℝ) → ℝ) (s : ℝ) (x : Fin D → ℝ) : ℝ := W₀ x + s * (W₁ x - W₀ x)

theorem linePot_eq (W₀ W₁ : (Fin D → ℝ) → ℝ) (s : ℝ) (x : Fin D → ℝ) :
    linePot W₀ W₁ s x = (1 - s) * W₀ x + s * W₁ x := by
  unfold linePot
  ring

theorem CouplingLE.line {S' S : Finset (Fin D)} {ℓ s : ℝ} {W₀ W₁ : (Fin D → ℝ) → ℝ}
    (h₀ : CouplingLE S' S a b ℓ W₀) (h₁ : CouplingLE S' S a b ℓ W₁)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : CouplingLE S' S a b ℓ (linePot W₀ W₁ s) :=
  fun x x' z z' hx hx' hz hz' he ↦ by
    have a0 := h₀ x x' z z' hx hx' hz hz' he
    have a1 := h₁ x x' z z' hx hx' hz hz' he
    have e : (linePot W₀ W₁ s (patch S x z') - linePot W₀ W₁ s (patch S x z)) -
        (linePot W₀ W₁ s (patch S x' z') - linePot W₀ W₁ s (patch S x' z)) =
        (1 - s) * ((W₀ (patch S x z') - W₀ (patch S x z)) -
            (W₀ (patch S x' z') - W₀ (patch S x' z))) +
          s * ((W₁ (patch S x z') - W₁ (patch S x z)) -
            (W₁ (patch S x' z') - W₁ (patch S x' z))) := by
      simp only [linePot_eq]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
    have b0 := mul_le_mul_of_nonneg_left a0 (sub_nonneg.mpr hs.2)
    have b1 := mul_le_mul_of_nonneg_left a1 hs.1
    linarith

theorem midConvexOn_linePot {κ s : ℝ} {W₀ W₁ : (Fin D → ℝ) → ℝ} (h₀ : MidConvexOn D a b W₀ κ)
    (h₁ : MidConvexOn D a b W₁ κ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    MidConvexOn D a b (linePot W₀ W₁ s) κ := fun x y hx hy ↦ by
  have b0 := mul_le_mul_of_nonneg_left (h₀ x y hx hy) (sub_nonneg.mpr hs.2)
  have b1 := mul_le_mul_of_nonneg_left (h₁ x y hx hy) hs.1
  simp only [linePot_eq]
  linarith

theorem BlockChain.line {Y : Finset (Fin D)} {S : ℕ → Finset (Fin D)} {n : ℕ} {κ ℓ τ s : ℝ}
    {W₀ W₁ : (Fin D → ℝ) → ℝ} (h₀ : BlockChain Y S n a b κ ℓ τ W₀)
    (h₁ : BlockChain Y S n a b κ ℓ τ W₁) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    BlockChain Y S n a b κ ℓ τ (linePot W₀ W₁ s) where
  cont := h₀.cont.fun_add (continuous_const.fun_mul (h₁.cont.fun_sub h₀.cont))
  convex := midConvexOn_linePot h₀.convex h₁.convex hs
  toBlock := h₀.toBlock.line h₁.toBlock hs
  toBlockFar := h₀.toBlockFar.line h₁.toBlockFar hs
  cross := fun i hi ↦ (h₀.cross i hi).line (h₁.cross i hi) hs
  far := fun i hi ↦ (h₀.far i hi).line (h₁.far i hi) hs

/-- **THE DIFFERENCE OF THE TWO POTENTIALS OF A BLOCK** has the constant `blockSlope` in the
    block. -/
theorem abs_potOver_sub_le (hlt : a < b) {Y : Finset (Fin D)} {S : ℕ → Finset (Fin D)}
    (hS0 : S 0 = ∅) (hmono : ∀ i, S i ⊆ S (i + 1)) (hSY : ∀ i, S i ⊆ Yᶜ) {n : ℕ}
    {κ ℓ τ Λ τh : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hτh : 0 ≤ τh)
    {W₀ W₁ : (Fin D → ℝ) → ℝ} (h₀ : BlockChain Y S n a b κ ℓ τ W₀)
    (h₁ : BlockChain Y S n a b κ ℓ τ W₁)
    (hh : FarChange Y (S n) a b Λ τh fun x ↦ W₁ x - W₀ x) {y y' : Fin D → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) (hy' : ∀ i, y' i ∈ Set.Icc a b) :
    |(potOver Yᶜ a b W₁ y - potOver Yᶜ a b W₀ y) -
        (potOver Yᶜ a b W₁ y' - potOver Yᶜ a b W₀ y')| ≤
      blockSlope κ ℓ τ Λ τh n * eDist y y' := by
  obtain ⟨h, hhe⟩ : ∃ h : (Fin D → ℝ) → ℝ, h = fun x ↦ W₁ x - W₀ x := ⟨_, rfl⟩
  rw [← hhe] at hh
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ H := by
    obtain ⟨H, hH⟩ := (isCompact_univ_pi fun _ : Fin D ↦ isCompact_Icc (a := a)
      (b := b)).exists_bound_of_continuousOn hh.cont.continuousOn
    exact ⟨H, fun x hx ↦ hH x (Set.mem_univ_pi.mpr hx)⟩
  -- the constant of the mean at every potential between the two
  have hslope : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |meanOver Yᶜ a b (linePot W₀ W₁ s) h y - meanOver Yᶜ a b (linePot W₀ W₁ s) h y'| ≤
        blockSlope κ ℓ τ Λ τh n * eDist y y' := fun s hs ↦
    abs_sub_le_of_local_slope (fun z z' hz hz' ↦ meanOver_block_slope hlt hS0 hmono hSY hκ hℓ hτ
      hΛ hτh (h₀.line h₁ hs) hh hH hz hz') hy hy'
  -- the first variation
  have hder : ∀ w : Fin D → ℝ, ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ potOver Yᶜ a b (linePot W₀ W₁ r) w)
      (meanOver Yᶜ a b (linePot W₀ W₁ s) h w) s := fun w s ↦ by
    have hcw := continuous_patch_left Yᶜ w
    refine hasDerivAt_boxMarginalNegLog_of_continuous hlt D
      (Φ := fun r x ↦ linePot W₀ W₁ r (patch Yᶜ x w)) (Φ₁ := fun _ x ↦ h (patch Yᶜ x w)) ?_ ?_ ?_ s
    · exact ((h₀.cont.comp hcw).comp continuous_snd).fun_add (continuous_fst.mul
        (((h₁.cont.comp hcw).comp continuous_snd).fun_sub ((h₀.cont.comp hcw).comp continuous_snd)))
    · exact (hh.cont.comp hcw).comp continuous_snd
    · intro r x
      have h1 := ((hasDerivAt_id r).mul_const
        (W₁ (patch Yᶜ x w) - W₀ (patch Yᶜ x w))).const_add (W₀ (patch Yᶜ x w))
      rw [one_mul] at h1
      rw [hhe]
      exact h1
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun r : ℝ ↦ potOver Yᶜ a b (linePot W₀ W₁ r) y - potOver Yᶜ a b (linePot W₀ W₁ r) y')
    (f' := fun s ↦ meanOver Yᶜ a b (linePot W₀ W₁ s) h y -
      meanOver Yᶜ a b (linePot W₀ W₁ s) h y')
    (C := blockSlope κ ℓ τ Λ τh n * eDist y y')
    (fun s _ ↦ ((hder y s).fun_sub (hder y' s)).hasDerivWithinAt)
    fun s hs ↦ hslope s ⟨hs.1, hs.2.le⟩
  have e0 : linePot W₀ W₁ 0 = W₀ := funext fun x ↦ by
    rw [linePot_eq]
    ring
  have e1 : linePot W₀ W₁ 1 = W₁ := funext fun x ↦ by
    rw [linePot_eq]
    ring
  simp only [e0, e1, Real.norm_eq_abs] at hbound
  have e : (potOver Yᶜ a b W₁ y - potOver Yᶜ a b W₀ y) -
      (potOver Yᶜ a b W₁ y' - potOver Yᶜ a b W₀ y') =
      potOver Yᶜ a b W₁ y - potOver Yᶜ a b W₁ y' -
        (potOver Yᶜ a b W₀ y - potOver Yᶜ a b W₀ y') := by ring
  rw [e]
  exact hbound

/-- The diameter of the box of a block. -/
def blockDiam (Y : Finset (Fin D)) (a b : ℝ) : ℝ := Real.sqrt (Y.card : ℝ) * (b - a)

theorem blockDiam_nonneg (hab : a ≤ b) (Y : Finset (Fin D)) : 0 ≤ blockDiam Y a b :=
  mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hab)

theorem eDist_patch_compl_le (hab : a ≤ b) (Y : Finset (Fin D)) {y y' : Fin D → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) (hy' : ∀ i, y' i ∈ Set.Icc a b) :
    eDist y (patch Yᶜ y y') ≤ blockDiam Y a b := by
  have h0 : sqDist y (patch Yᶜ y y') = ∑ i ∈ Y, (y i - y' i) ^ 2 := by
    have h1 := sqDist_patch Yᶜ y y y y'
    rw [patch_self, compl_compl] at h1
    rw [h1, Finset.sum_eq_zero fun i _ ↦ by ring, zero_add]
  have h1 : sqDist y (patch Yᶜ y y') ≤ ∑ _i ∈ Y, (b - a) ^ 2 := by
    rw [h0]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2 : |y i - y' i| ≤ b - a := abs_le.mpr
      ⟨by linarith [(hy i).1, (hy' i).2], by linarith [(hy i).2, (hy' i).1]⟩
    calc (y i - y' i) ^ 2 = |y i - y' i| ^ 2 := (sq_abs _).symm
      _ ≤ (b - a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hab)]
  rfl

theorem boxProbExpect_potOver (hlt : a < b) (S : Finset (Fin D)) {U F : (Fin D → ℝ) → ℝ}
    (hU : Continuous U) (hF : Continuous F) (hr : ReadsOff S F) :
    boxProbExpect D a b (potOver S a b U) F = boxProbExpect D a b U F := by
  refine boxProbExpect_eq_of_readsOff (C := boxVol D a b) hlt S hU (continuous_potOver hlt S hU)
    hF hr (boxVol_pos hlt) fun z ↦ ?_
  have e : (fun x ↦ Real.exp (-potOver S a b U (patch S x z))) =
      fun _ ↦ weightOver S a b U z := by
    funext x
    rw [readsOff_potOver S U x z, exp_neg_potOver hlt S hU]
  change boxIterIntegral D a b (fun x ↦ Real.exp (-potOver S a b U (patch S x z))) = _
  rw [e, boxIterIntegral_const, mul_comm]

/-- **THE RATIO OF THE MEANS OF A NONNEGATIVE FUNCTION** at two potentials whose difference
    oscillates by at most `c`. -/
theorem boxProbExpect_le_exp_mul (hlt : a < b) {P₀ P₁ F : (Fin D → ℝ) → ℝ} (h₀ : Continuous P₀)
    (h₁ : Continuous P₁) (hF : Continuous F) {c : ℝ}
    (hc : ∀ y y' : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      |(P₁ y - P₀ y) - (P₁ y' - P₀ y')| ≤ c)
    (hF0 : ∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) → 0 ≤ F y) :
    boxProbExpect D a b P₁ F ≤ Real.exp (2 * c) * boxProbExpect D a b P₀ F := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = P₁ (fun _ ↦ a) - P₀ (fun _ ↦ a) := ⟨_, rfl⟩
  have hosc : ∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) →
      m - c ≤ P₁ y - P₀ y ∧ P₁ y - P₀ y ≤ m + c := fun y hy ↦ by
    have h := abs_le.mp (hc y (fun _ ↦ a) hy fun _ ↦ ⟨le_rfl, hlt.le⟩)
    rw [← hm] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hE₀ := continuous_exp_neg h₀
  have hE₁ := continuous_exp_neg h₁
  have hN : boxIterIntegral D a b (fun y ↦ F y * Real.exp (-P₁ y)) ≤
      Real.exp (c - m) * boxIterIntegral D a b fun y ↦ F y * Real.exp (-P₀ y) := by
    rw [← boxIterIntegral_const_mul_left D a b _ (hF.fun_mul hE₀)]
    refine boxIterIntegral_mono_on_box hlt.le D (hF.fun_mul hE₁)
      (continuous_const.fun_mul (hF.fun_mul hE₀)) fun y hy ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hosc y hy).1]))
      (hF0 y hy)
  have hDn : Real.exp (-c - m) * boxIterIntegral D a b (fun y ↦ Real.exp (-P₀ y)) ≤
      boxIterIntegral D a b fun y ↦ Real.exp (-P₁ y) := by
    rw [← boxIterIntegral_const_mul_left D a b _ hE₀]
    refine boxIterIntegral_mono_on_box hlt.le D (continuous_const.fun_mul hE₀) hE₁ fun y hy ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(hosc y hy).2])
  have hZ₀ := boxIterIntegral_pos_of_continuous_pos hlt D hE₀ fun _ _ ↦ Real.exp_pos _
  have hZ₁ := boxIterIntegral_pos_of_continuous_pos hlt D hE₁ fun _ _ ↦ Real.exp_pos _
  have hN₀ : 0 ≤ boxIterIntegral D a b fun y ↦ F y * Real.exp (-P₀ y) := by
    have h := boxProbExpect_nonneg hlt h₀ hF hF0
    have e : boxIterIntegral D a b (fun y ↦ F y * Real.exp (-P₀ y)) =
        boxProbExpect D a b P₀ F * boxIterIntegral D a b fun y ↦ Real.exp (-P₀ y) :=
      (div_mul_cancel₀ _ hZ₀.ne').symm
    rw [e]
    exact mul_nonneg h hZ₀.le
  unfold boxProbExpect
  rw [mul_div_assoc', div_le_div_iff₀ hZ₁ hZ₀]
  obtain ⟨N₀, hN₀'⟩ : ∃ N₀ : ℝ, N₀ = boxIterIntegral D a b fun y ↦ F y * Real.exp (-P₀ y) :=
    ⟨_, rfl⟩
  obtain ⟨Z₀, hZ₀'⟩ : ∃ Z₀ : ℝ, Z₀ = boxIterIntegral D a b fun y ↦ Real.exp (-P₀ y) := ⟨_, rfl⟩
  rw [← hN₀'] at hN hN₀ ⊢
  rw [← hZ₀'] at hDn hZ₀ ⊢
  refine (mul_le_mul_of_nonneg_right hN hZ₀.le).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hDn (mul_nonneg (Real.exp_pos (2 * c)).le hN₀)
  refine (le_of_eq ?_).trans h1
  have e : Real.exp (c - m) = Real.exp (2 * c) * Real.exp (-c - m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- **THE RATIO OF THE MEANS OF A NONNEGATIVE FUNCTION OF A BLOCK AT TWO EXTERIORS, FOR ANY
    COUPLINGS.** Two potentials with the data `BlockChain` of a block `Y` and of a chain of sets
    round it, whose difference has the data `FarChange`: the mean of a nonnegative function of the
    coordinates of the block at the one is at most `exp (2 blockSlope blockDiam)` times its mean at
    the other. -/
theorem mean_of_block_two_exteriors (hlt : a < b) {Y : Finset (Fin D)}
    {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅) (hmono : ∀ i, S i ⊆ S (i + 1))
    (hSY : ∀ i, S i ⊆ Yᶜ) {n : ℕ} {κ ℓ τ Λ τh : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ)
    (hΛ : 0 ≤ Λ) (hτh : 0 ≤ τh) {W₀ W₁ : (Fin D → ℝ) → ℝ}
    (h₀ : BlockChain Y S n a b κ ℓ τ W₀) (h₁ : BlockChain Y S n a b κ ℓ τ W₁)
    (hh : FarChange Y (S n) a b Λ τh fun x ↦ W₁ x - W₀ x) {F : (Fin D → ℝ) → ℝ}
    (hF : Continuous F) (hFr : ReadsOn Y F)
    (hF0 : ∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) → 0 ≤ F y) :
    boxProbExpect D a b W₁ F ≤
      Real.exp (2 * (blockSlope κ ℓ τ Λ τh n * blockDiam Y a b)) * boxProbExpect D a b W₀ F := by
  have hFr' : ReadsOff Yᶜ F := fun x z ↦ by rw [patch_compl_eq, hFr]
  rw [← boxProbExpect_potOver hlt Yᶜ h₁.cont hF hFr', ← boxProbExpect_potOver hlt Yᶜ h₀.cont hF
    hFr']
  refine boxProbExpect_le_exp_mul hlt (continuous_potOver hlt Yᶜ h₀.cont)
    (continuous_potOver hlt Yᶜ h₁.cont) hF (fun y y' hy hy' ↦ ?_) hF0
  have h1 := abs_potOver_sub_le hlt hS0 hmono hSY hκ hℓ hτ hΛ hτh h₀ h₁ hh hy
    (patch_mem_box (S := Yᶜ) hy hy')
  rw [readsOff_potOver Yᶜ W₁ y y', readsOff_potOver Yᶜ W₀ y y'] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (eDist_patch_compl_le hlt.le Y hy hy')
    (blockSlope_nonneg hκ hℓ hτ hΛ hτh n))

/-! ## Section 14. The covariance of two functions whose constants fall across a chain -/

/-- **THE DATA OF A CHAIN OF SETS FOR A POTENTIAL**: the modulus `κ`, the coupling of each set to
    its outside at most `ℓ`, and the coupling of each set to the outside of the next one at most
    `τ`. -/
structure SetChain (S : ℕ → Finset (Fin D)) (n : ℕ) (a b κ ℓ τ : ℝ) (W : (Fin D → ℝ) → ℝ) :
    Prop where
  cont : Continuous W
  convex : MidConvexOn D a b W κ
  cross : ∀ i < n, CouplingLE (S (i + 1)) (S (i + 1)) a b ℓ W
  far : ∀ i < n, CouplingLE (S i) (S (i + 1)) a b τ W

theorem SetChain.line {S : ℕ → Finset (Fin D)} {n : ℕ} {κ ℓ τ s : ℝ} {W₀ W₁ : (Fin D → ℝ) → ℝ}
    (h₀ : SetChain S n a b κ ℓ τ W₀) (h₁ : SetChain S n a b κ ℓ τ W₁)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : SetChain S n a b κ ℓ τ (linePot W₀ W₁ s) where
  cont := h₀.cont.fun_add (continuous_const.fun_mul (h₁.cont.fun_sub h₀.cont))
  convex := midConvexOn_linePot h₀.convex h₁.convex hs
  cross := fun i hi ↦ (h₀.cross i hi).line (h₁.cross i hi) hs
  far := fun i hi ↦ (h₀.far i hi).line (h₁.far i hi) hs

/-- **THE DATA OF A FUNCTION WHOSE CONSTANT FALLS ON A SET**: the constant `Λ` in all the
    coordinates and the constant `lam` in those of the set `A`. -/
structure FallsOn (A : Finset (Fin D)) (a b Λ lam : ℝ) (h : (Fin D → ℝ) → ℝ) : Prop where
  cont : Continuous h
  whole : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
    |h x - h x'| ≤ Λ * eDist x x'
  part : ∀ x x' z : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
    (∀ i, z i ∈ Set.Icc a b) → |h (patch A x z) - h (patch A x' z)| ≤ lam * eDist x x'

theorem abs_linePot_sub_le {h₀ h₁ : (Fin D → ℝ) → ℝ} {c t : ℝ} {x x' : Fin D → ℝ}
    (e₀ : |h₀ x - h₀ x'| ≤ c) (e₁ : |h₁ x - h₁ x'| ≤ c) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |linePot h₀ h₁ t x - linePot h₀ h₁ t x'| ≤ c := by
  have e : linePot h₀ h₁ t x - linePot h₀ h₁ t x' =
      (1 - t) * (h₀ x - h₀ x') + t * (h₁ x - h₁ x') := by
    simp only [linePot_eq]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  have b0 := mul_le_mul_of_nonneg_left e₀ (sub_nonneg.mpr ht.2)
  have b1 := mul_le_mul_of_nonneg_left e₁ ht.1
  linarith

theorem FallsOn.line {A : Finset (Fin D)} {Λ lam t : ℝ} {h₀ h₁ : (Fin D → ℝ) → ℝ}
    (e₀ : FallsOn A a b Λ lam h₀) (e₁ : FallsOn A a b Λ lam h₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    FallsOn A a b Λ lam (linePot h₀ h₁ t) where
  cont := e₀.cont.fun_add (continuous_const.fun_mul (e₁.cont.fun_sub e₀.cont))
  whole := fun x x' hx hx' ↦ abs_linePot_sub_le (e₀.whole x x' hx hx') (e₁.whole x x' hx hx') ht
  part := fun x x' z hx hx' hz ↦
    abs_linePot_sub_le (e₀.part x x' z hx hx' hz) (e₁.part x x' z hx hx' hz) ht

/-- **The bound of a covariance across `n` blocks**: of a function with the constant `Λg`, and `lg`
    off the first set, and a function with the constant `Λh`, and `lh` on the last set. -/
def covAcross (κ ℓ τ Λg lg Λh lh : ℝ) (n : ℕ) : ℝ :=
  (lg * Λh + lh * Λg + Real.sqrt (shareAfter κ ℓ τ n) * (Λg * Λh)) / κ

theorem covAcross_nonneg {κ Λg lg Λh lh : ℝ} (hκ : 0 < κ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg)
    (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh) (ℓ τ : ℝ) (n : ℕ) : 0 ≤ covAcross κ ℓ τ Λg lg Λh lh n :=
  div_nonneg (add_nonneg (add_nonneg (mul_nonneg hlg hΛh) (mul_nonneg hlh hΛg))
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hΛg hΛh))) hκ.le

/-- **THE COVARIANCE OF TWO FUNCTIONS OF ALL THE COORDINATES WHOSE CONSTANTS FALL ACROSS A CHAIN OF
    BLOCKS.** -/
theorem abs_covOf_le_covAcross (hlt : a < b) {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {n : ℕ} {κ ℓ τ Λg lg Λh lh : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    (hτ : 0 ≤ τ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg) (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh)
    {U g h : (Fin D → ℝ) → ℝ} (hU : SetChain S n a b κ ℓ τ U) (hg : FallsOn (S 1)ᶜ a b Λg lg g)
    (hh : FallsOn (S n) a b Λh lh h) :
    |covOf a b U g h| ≤ covAcross κ ℓ τ Λg lg Λh lh n := by
  have hvg := varOf_le_of_lipschitz hlt hκ hΛg hU.cont hg.cont hU.convex hg.whole
  have hvh := varOf_le_of_lipschitz hlt hκ hΛh hU.cont hh.cont hU.convex hh.whole
  have hvf : boxProbExpect D a b U (varOver (S 1)ᶜ a b U g) ≤ lg ^ 2 / κ := by
    have h2 := boxProbExpect_mono hlt hU.cont (φ := varOver (S 1)ᶜ a b U g)
      (ψ := fun _ ↦ lg ^ 2 / κ) (continuous_varOver hlt (S 1)ᶜ hU.cont hg.cont) continuous_const
      fun w hw ↦ varOver_le_of_lipschitz hlt (S 1)ᶜ hκ hlg hU.cont hg.cont hU.convex hw
        fun x x' hx hx' ↦ hg.part x x' w hx hx' hw
    rwa [boxProbExpect_const hlt hU.cont] at h2
  have hfirst := sqrt_varOf_mean_first_block_le hlt hS0 hmono hκ hℓ hτ hlh hU.cont hh.cont
    hU.convex hU.cross hU.far hh.part
  have hsplit := abs_covOf_le_split hlt (S 1)ᶜ hU.cont hh.cont hg.cont
  rw [covOf_comm] at hsplit
  have r1 := Real.sqrt_le_sqrt hvg
  have r2 := Real.sqrt_le_sqrt hvh
  have r3 := Real.sqrt_le_sqrt hvf
  rw [sqrt_sq_div hΛg] at r1
  rw [sqrt_sq_div hΛh] at r2
  rw [sqrt_sq_div hlg] at r3
  have hs := Real.sqrt_nonneg (shareAfter κ ℓ τ n)
  have hk0 := Real.sqrt_nonneg κ
  have hk : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  have hfirst' := hfirst.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left r2 hs))
  have hcov : |covOf a b U g h| ≤ Λh / Real.sqrt κ * (lg / Real.sqrt κ) +
      (lh / Real.sqrt κ + Real.sqrt (shareAfter κ ℓ τ n) * (Λh / Real.sqrt κ)) *
        (Λg / Real.sqrt κ) :=
    hsplit.trans (add_le_add
      (mul_le_mul r2 r3 (Real.sqrt_nonneg _) (div_nonneg hΛh hk0))
      (mul_le_mul hfirst' r1 (Real.sqrt_nonneg _) (add_nonneg (div_nonneg hlh hk0)
        (mul_nonneg hs (div_nonneg hΛh hk0)))))
  refine hcov.trans (le_of_eq ?_)
  have e : ∀ u v : ℝ, u / Real.sqrt κ * (v / Real.sqrt κ) = u * v / κ := fun u v ↦ by
    rw [div_mul_div_comm, hk]
  have e2 : lh / Real.sqrt κ + Real.sqrt (shareAfter κ ℓ τ n) * (Λh / Real.sqrt κ) =
      (lh + Real.sqrt (shareAfter κ ℓ τ n) * Λh) / Real.sqrt κ := by ring
  rw [e2, e, e]
  unfold covAcross
  ring

/-! ## Section 15. The mixed difference of the free energy across a chain of blocks -/

/-- The potentials of a square between four potentials. -/
def squarePot (W₀₀ W₀₁ W₁₀ W₁₁ : (Fin D → ℝ) → ℝ) (s t : ℝ) : (Fin D → ℝ) → ℝ :=
  linePot (linePot W₀₀ W₀₁ t) (linePot W₁₀ W₁₁ t) s

theorem hasDerivAt_affine (c d t : ℝ) : HasDerivAt (fun σ : ℝ ↦ c + σ * d) d t := by
  have h := ((hasDerivAt_id t).mul_const d).const_add c
  rw [one_mul] at h
  exact h

/-- **THE MIXED DIFFERENCE OF THE FREE ENERGY OF A BOX ACROSS A CHAIN OF BLOCKS, FOR ANY
    COUPLINGS.** Four potentials with the modulus and the couplings of `SetChain`; the change of the
    first index has the constant `Λg`, and `lg` off the first set; the change of the second index
    has the constant `Λh`, and `lh` on the last set; the mixed difference of the potentials is at
    most `M`. The mixed difference of the free energies is at most `M + covAcross`. -/
theorem abs_mixed_difference_le (hlt : a < b) {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {n : ℕ} {κ ℓ τ Λg lg Λh lh M : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    (hτ : 0 ≤ τ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg) (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh)
    {W₀₀ W₀₁ W₁₀ W₁₁ : (Fin D → ℝ) → ℝ} (h₀₀ : SetChain S n a b κ ℓ τ W₀₀)
    (h₀₁ : SetChain S n a b κ ℓ τ W₀₁) (h₁₀ : SetChain S n a b κ ℓ τ W₁₀)
    (h₁₁ : SetChain S n a b κ ℓ τ W₁₁)
    (hg₀ : FallsOn (S 1)ᶜ a b Λg lg fun x ↦ W₁₀ x - W₀₀ x)
    (hg₁ : FallsOn (S 1)ᶜ a b Λg lg fun x ↦ W₁₁ x - W₀₁ x)
    (hh₀ : FallsOn (S n) a b Λh lh fun x ↦ W₀₁ x - W₀₀ x)
    (hh₁ : FallsOn (S n) a b Λh lh fun x ↦ W₁₁ x - W₁₀ x)
    (hm : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      |(W₁₁ x - W₀₁ x) - (W₁₀ x - W₀₀ x)| ≤ M) :
    |(boxFreeEnergy D a b W₁₁ - boxFreeEnergy D a b W₁₀) -
        (boxFreeEnergy D a b W₀₁ - boxFreeEnergy D a b W₀₀)| ≤
      M + covAcross κ ℓ τ Λg lg Λh lh n := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ, Φ = squarePot W₀₀ W₀₁ W₁₀ W₁₁ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → (Fin D → ℝ) → ℝ,
      g = linePot (fun x ↦ W₁₀ x - W₀₀ x) fun x ↦ W₁₁ x - W₀₁ x := ⟨_, rfl⟩
  obtain ⟨h, hhe⟩ : ∃ h : ℝ → (Fin D → ℝ) → ℝ,
      h = linePot (fun x ↦ W₀₁ x - W₀₀ x) fun x ↦ W₁₁ x - W₁₀ x := ⟨_, rfl⟩
  obtain ⟨m, hme⟩ : ∃ m : (Fin D → ℝ) → ℝ, m = fun x ↦ (W₁₁ x - W₀₁ x) - (W₁₀ x - W₀₀ x) :=
    ⟨_, rfl⟩
  have eΦ : ∀ s t x, Φ s t x = (W₀₀ x + s * (W₁₀ x - W₀₀ x)) + t * h s x := fun s t x ↦ by
    rw [hΦ, hhe]
    simp only [squarePot, linePot]
    ring
  have eΦ' : ∀ s t x, Φ s t x = (W₀₀ x + t * (W₀₁ x - W₀₀ x)) + s * g t x := fun s t x ↦ by
    rw [hΦ, hg]
    simp only [squarePot, linePot]
    ring
  have eg : ∀ t x, g t x = (W₁₀ x - W₀₀ x) + t * m x := fun t x ↦ by
    rw [hg, hme]
    rfl
  have c00 := h₀₀.cont.comp (continuous_snd (X := ℝ) (Y := Fin D → ℝ))
  have c01 := h₀₁.cont.comp (continuous_snd (X := ℝ) (Y := Fin D → ℝ))
  have c10 := h₁₀.cont.comp (continuous_snd (X := ℝ) (Y := Fin D → ℝ))
  have cf := continuous_fst (X := ℝ) (Y := Fin D → ℝ)
  have hmc : Continuous m := by
    rw [hme]
    exact (h₁₁.cont.fun_sub h₀₁.cont).fun_sub (h₁₀.cont.fun_sub h₀₀.cont)
  have hgc : Continuous fun p : ℝ × (Fin D → ℝ) ↦ g p.1 p.2 := by
    simp only [eg]
    exact (c10.fun_sub c00).fun_add (cf.fun_mul (hmc.comp continuous_snd))
  have hhc : ∀ s, Continuous (h s) := fun s ↦ by
    rw [hhe]
    exact hh₀.cont.fun_add (continuous_const.fun_mul (hh₁.cont.fun_sub hh₀.cont))
  have hΦt : ∀ s, Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ s p.1 p.2 := fun s ↦ by
    simp only [eΦ]
    exact (c00.fun_add (continuous_const.fun_mul (c10.fun_sub c00))).add
      (cf.fun_mul ((hhc s).comp continuous_snd))
  have hgt : ∀ t, Continuous (g t) := fun t ↦ by
    rw [hg]
    exact hg₀.cont.fun_add (continuous_const.fun_mul (hg₁.cont.fun_sub hg₀.cont))
  have hΦs : ∀ t, Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 t p.2 := fun t ↦ by
    simp only [eΦ']
    exact (c00.fun_add (continuous_const.fun_mul (c01.fun_sub c00))).add
      (cf.fun_mul ((hgt t).comp continuous_snd))
  -- the chain and the two constants at every point of the square
  have hchain : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      SetChain S n a b κ ℓ τ (Φ s t) := fun s hs t ht ↦ by
    rw [hΦ]
    exact (h₀₀.line h₀₁ ht).line (h₁₀.line h₁₁ ht) hs
  -- the mean of the first change along the second index
  have hk : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |boxProbExpect D a b (Φ s 1) (g 1) - boxProbExpect D a b (Φ s 0) (g 0)| ≤
        M + covAcross κ ℓ τ Λg lg Λh lh n := fun s hs ↦ by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ boxProbExpect D a b (Φ s t) (g t))
        (boxProbExpect D a b (Φ s t) m - covOf a b (Φ s t) (g t) (h s)) t := fun t ↦
      hasDerivAt_boxProbExpect_observable hlt D (Φ := Φ s) (Φ₁ := fun _ ↦ h s) (g := g)
        (g₁ := fun _ ↦ m) (hΦt s) ((hhc s).comp continuous_snd) hgc (hmc.comp continuous_snd)
        (fun r x ↦ by
          simp only [eΦ]
          exact hasDerivAt_affine _ _ _)
        (fun r x ↦ by
          simp only [eg]
          exact hasDerivAt_affine _ _ _) t
    have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t : ℝ ↦ boxProbExpect D a b (Φ s t) (g t))
      (f' := fun t ↦ boxProbExpect D a b (Φ s t) m - covOf a b (Φ s t) (g t) (h s))
      (C := M + covAcross κ ℓ τ Λg lg Λh lh n) (fun t _ ↦ (hd t).hasDerivWithinAt)
      fun t ht ↦ by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
        have hc := hchain s hs t ht'
        have b1 := abs_boxProbExpect_le hlt hc.cont hmc fun x hx ↦ by
          rw [hme]
          exact hm x hx
        have b2 := abs_covOf_le_covAcross hlt hS0 hmono hκ hℓ hτ hΛg hlg hΛh hlh hc
          (hg₀.line hg₁ ht') (hh₀.line hh₁ hs)
        rw [← hg, ← hhe] at b2
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add b1 b2)
    rwa [Real.norm_eq_abs] at hb
  -- the free energy along the first index
  have hf : ∀ t s : ℝ, HasDerivAt (fun s : ℝ ↦ boxFreeEnergy D a b (Φ s t))
      (boxProbExpect D a b (Φ s t) (g t)) s := fun t s ↦
    hasDerivAt_boxMarginalNegLog_of_continuous hlt D (Φ := fun r x ↦ Φ r t x)
      (Φ₁ := fun _ x ↦ g t x) (hΦs t) ((hgt t).comp continuous_snd) (fun r x ↦ by
        simp only [eΦ']
        exact hasDerivAt_affine _ _ _) s
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ ↦ boxFreeEnergy D a b (Φ s 1) - boxFreeEnergy D a b (Φ s 0))
    (f' := fun s ↦ boxProbExpect D a b (Φ s 1) (g 1) - boxProbExpect D a b (Φ s 0) (g 0))
    (C := M + covAcross κ ℓ τ Λg lg Λh lh n)
    (fun s _ ↦ ((hf 1 s).fun_sub (hf 0 s)).hasDerivWithinAt) fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hk s ⟨hs.1, hs.2.le⟩
  have e11 : Φ 1 1 = W₁₁ := funext fun x ↦ by
    rw [hΦ]
    simp only [squarePot, linePot]
    ring
  have e10 : Φ 1 0 = W₁₀ := funext fun x ↦ by
    rw [hΦ]
    simp only [squarePot, linePot]
    ring
  have e01 : Φ 0 1 = W₀₁ := funext fun x ↦ by
    rw [hΦ]
    simp only [squarePot, linePot]
    ring
  have e00 : Φ 0 0 = W₀₀ := funext fun x ↦ by
    rw [hΦ]
    simp only [squarePot, linePot]
    ring
  simp only [e11, e10, e01, e00, Real.norm_eq_abs] at hb
  exact hb

/-- **THE FOUR-POINT INEQUALITY OF THE INTEGRALS OF A BOX ACROSS A CHAIN OF BLOCKS**: with the data
    of `abs_mixed_difference_le`, `Z₁₁ Z₀₀ ≤ exp (M + covAcross) Z₁₀ Z₀₁`. -/
theorem fourPoint_integrals_le (hlt : a < b) {S : ℕ → Finset (Fin D)} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {n : ℕ} {κ ℓ τ Λg lg Λh lh M : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    (hτ : 0 ≤ τ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg) (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh)
    {W₀₀ W₀₁ W₁₀ W₁₁ : (Fin D → ℝ) → ℝ} (h₀₀ : SetChain S n a b κ ℓ τ W₀₀)
    (h₀₁ : SetChain S n a b κ ℓ τ W₀₁) (h₁₀ : SetChain S n a b κ ℓ τ W₁₀)
    (h₁₁ : SetChain S n a b κ ℓ τ W₁₁)
    (hg₀ : FallsOn (S 1)ᶜ a b Λg lg fun x ↦ W₁₀ x - W₀₀ x)
    (hg₁ : FallsOn (S 1)ᶜ a b Λg lg fun x ↦ W₁₁ x - W₀₁ x)
    (hh₀ : FallsOn (S n) a b Λh lh fun x ↦ W₀₁ x - W₀₀ x)
    (hh₁ : FallsOn (S n) a b Λh lh fun x ↦ W₁₁ x - W₁₀ x)
    (hm : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      |(W₁₁ x - W₀₁ x) - (W₁₀ x - W₀₀ x)| ≤ M) :
    boxIterIntegral D a b (fun x ↦ Real.exp (-W₁₁ x)) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-W₀₀ x)) ≤
      Real.exp (M + covAcross κ ℓ τ Λg lg Λh lh n) *
        (boxIterIntegral D a b (fun x ↦ Real.exp (-W₁₀ x)) *
          boxIterIntegral D a b fun x ↦ Real.exp (-W₀₁ x)) := by
  have h1 := (abs_le.mp (abs_mixed_difference_le hlt hS0 hmono hκ hℓ hτ hΛg hlg hΛh hlh h₀₀ h₀₁
    h₁₀ h₁₁ hg₀ hg₁ hh₀ hh₁ hm)).1
  have p : ∀ {W : (Fin D → ℝ) → ℝ}, Continuous W →
      0 < boxIterIntegral D a b fun x ↦ Real.exp (-W x) := fun hW ↦
    boxIterIntegral_pos_of_continuous_pos hlt D (continuous_exp_neg hW) fun _ _ ↦ Real.exp_pos _
  unfold boxFreeEnergy at h1
  rw [← Real.exp_log (p h₁₁.cont), ← Real.exp_log (p h₀₀.cont), ← Real.exp_log (p h₁₀.cont),
    ← Real.exp_log (p h₀₁.cont), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end

end Aperanton.FadingAcrossBlocksOfABoxWithAnyCouplings4D
