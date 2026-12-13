/-
  Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
  On a chain of layers with a midpoint convex density, the covariance of a pickup of a fat core
  with a pickup of a block of outer layers is at most the product of their two Lipschitz
  constants over the modulus, times the factor by which the chain contracts through the layers
  between the block and the core.
-/
import Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D

set_option linter.style.header false

/-!
# The covariance of a core pickup and a pickup of an outer block of layers decays

## What it binds

The flat chain of layers (`flatDim`, `flatHead`, `flatTail`, `flatLayeredDensity`,
`FlatChainConvex`), the coalescing of the innermost layers into one fat core
(`coalesceFatDim`, `coalesceFatEquiv`, `coalesceFat_density_and_convex_preserve`) of
`FatCentreCoalescingAndRecursiveRoughTailContraction4D`, and the decay of the box covariance of
a centre pickup and a pickup of the outermost layer of
`BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D`.

## What it proves

* THE CHAIN WHOSE OUTERMOST LAYER IS A BLOCK. `outerBlockDim D j`, `outerBlockCoupling D A j`,
  `outerBlockPot D A B j`: the chain whose layer `0` is the block of the layers `0, …, j` of
  the chain `D`, whose layer `k + 1` is the layer `j + (k + 1)` of `D`, and whose exterior
  potential is the density of the block. Its flat box is the flat box of `D` with the same
  coordinates in the same order (`flatDim_outerBlock`, `outerBlockEquiv`).
* THE TRANSFER. The heads, the tails and the densities agree (`flatHead_outerBlock`,
  `flatTail_outerBlock`, `outerBlockCoupling_head`, `flatLayeredDensity_outerBlock`,
  `outerBlock_density_eq`); the couplings are continuous (`continuous_outerBlockCoupling`) and
  cross-Lipschitz with the same constant (`flatHead_mem_box_of_mem`, `flatHead_sum_sq_le`,
  `outerBlockCoupling_crossLip`); midpoint convexity passes through a relabelling of the
  coordinates (`midConvexOn_of_reindex`), so the chain with the block is midpoint convex with
  the same modulus (`flatChainConvex_outerBlock`).
* `abs_boxCov_centre_outerBlock_le`: on a chain of the layers `0, …, j + (n + 2)`, the
  covariance of an `L_G`-Lipschitz pickup of the centre with an `L_H`-Lipschitz pickup of the
  block of the layers `0, …, j` is at most `(L_G ℓ chainSlopeConst κ ℓ 1 n / κ) L_H / κ`.
* `abs_boxCov_fatCore_outerBlock_le`: THE DECAY BETWEEN A FAT CORE AND AN OUTER BLOCK. The same
  bound for a pickup of a fat core of `r_core + 1` innermost layers, on the flat box of all the
  `j + (n + 2) + r_core + 1` layers.
* WHICH COORDINATES THE TWO PICKUPS READ. `flatDim_zero_le`, `flatOuter_apply_of_val`,
  `flatHead_reindex_apply_of_val`, `flatOuter_reindex_apply_of_val`: under a relabelling that
  keeps the position of every coordinate, the head of a flat vector is its first coordinates
  and its outermost layer is its last coordinates.

## How it meets the other roots

Root 1192 bounds the covariance of a centre pickup with a pickup of the outermost layer. On the
lattice the second pickup has to sit inside the ball, with layers between it and the exterior:
there it is a function of a block of outer layers. The flat vector of a chain lists the layers
from the innermost to the outermost, so the chain whose layer `0` is the block of the layers
`0, …, j` has the same flat vectors as the chain itself, and the theorems of roots 916 and 1192
apply to it as they stand. Root 922 coalesces the innermost layers into a fat core; here the
fat core is formed first and the outer block second, so that the number of layers between them
is `n + 2` in successor form.

## Its strength

The statements are about one flat box with one density. No lattice object is named here. The
number of layers that enter the factor `chainSlopeConst κ ℓ 1 n` is the number of layers
strictly between the block and the core, minus two; the layers of the block and of the core
do not enter it.

## The domain of the theorems

`a < b` are the ends of the box, `D k` the dimension of the layer `k` (the layer `0` is the
outermost one), `A k` couples the layer `k + 1` to the layer `k`, `B t` is the potential of the
exterior on the layer `0`, `J` the own potential of the innermost layer, `j` the index of the
last layer of the outer block.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D

noncomputable section

/-! ## Section 0 (`CPO0`). The chain whose outermost layer is a block of layers -/

/-- **`CPO0` (`outerBlockDim`).** The dimensions of the chain whose layer `0` is the block of
    the layers `0, …, j` of `D` and whose layer `k + 1` is the layer `j + (k + 1)` of `D`. -/
def outerBlockDim (D : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => flatDim D j
  | k + 1 => D (j + (k + 1))

/-- **`CPO0` (`outerBlockCoupling`).** The couplings of the chain with the block: the coupling
    of the layer `j + 1` to the layer `j` read on the head of the block, and the couplings of
    `D` above it. -/
def outerBlockCoupling (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ) (j : ℕ) :
    (k : ℕ) → (Fin (outerBlockDim D j (k + 1)) → ℝ) → (Fin (outerBlockDim D j k) → ℝ) → ℝ
  | 0 => fun y x ↦ A j y (flatHead D j x)
  | k + 1 => A (j + (k + 1))

/-- **`CPO0` (`outerBlockPot`).** The exterior potential of the chain with the block: the
    density of the layers `0, …, j` of `D`. -/
def outerBlockPot (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (j : ℕ) : ℝ → (Fin (outerBlockDim D j 0) → ℝ) → ℝ :=
  fun t x ↦ flatLayeredDensity D A B j t x

/-- **`CPO0` (`flatDim_outerBlock`).** The flat box of the chain with the block has the
    dimension of the flat box of `D`. -/
theorem flatDim_outerBlock (D : ℕ → ℕ) (j : ℕ) :
    ∀ k : ℕ, flatDim (outerBlockDim D j) k = flatDim D (j + k)
  | 0 => rfl
  | k + 1 => by
      change D (j + (k + 1)) + flatDim (outerBlockDim D j) k =
        D (j + (k + 1)) + flatDim D (j + k)
      rw [flatDim_outerBlock D j k]

/-- **`CPO0` (`outerBlockEquiv`).** The relabelling of the coordinates of the flat box of the
    chain with the block onto the flat box of `D`: every coordinate keeps its position. -/
def outerBlockEquiv (D : ℕ → ℕ) (j k : ℕ) :
    Fin (flatDim (outerBlockDim D j) k) ≃ Fin (flatDim D (j + k)) :=
  finCongr (flatDim_outerBlock D j k)

/-! ## Section 1 (`CPO1`). The transfer of the heads, the tails and the densities -/

/-- **`CPO1` (`flatHead_outerBlock`).** The head of the chain with the block is the head of
    `D`. -/
theorem flatHead_outerBlock (D : ℕ → ℕ) (j k : ℕ)
    (z_c : Fin (flatDim (outerBlockDim D j) (k + 1)) → ℝ) :
    flatHead D (j + (k + 1)) (fun i ↦ z_c ((outerBlockEquiv D j (k + 1)).symm i)) =
      flatHead (outerBlockDim D j) (k + 1) z_c := by
  funext i
  change z_c ((outerBlockEquiv D j (k + 1)).symm (Fin.castAdd (flatDim D (j + k)) i)) =
    z_c (Fin.castAdd (flatDim (outerBlockDim D j) k) i)
  exact congrArg z_c (Fin.ext rfl)

/-- **`CPO1` (`flatTail_outerBlock`).** The tail of the chain with the block is the tail of
    `D`. -/
theorem flatTail_outerBlock (D : ℕ → ℕ) (j k : ℕ)
    (z_c : Fin (flatDim (outerBlockDim D j) (k + 1)) → ℝ) :
    flatTail D (j + k) (fun i ↦ z_c ((outerBlockEquiv D j (k + 1)).symm i)) =
      fun i ↦ flatTail (outerBlockDim D j) k z_c ((outerBlockEquiv D j k).symm i) := by
  funext i
  change z_c ((outerBlockEquiv D j (k + 1)).symm (Fin.natAdd (D (j + k + 1)) i)) =
    z_c (Fin.natAdd (outerBlockDim D j (k + 1)) ((outerBlockEquiv D j k).symm i))
  exact congrArg z_c (Fin.ext rfl)

/-- **`CPO1` (`outerBlockCoupling_head`).** The coupling of the chain with the block, read on
    the head of a flat vector, is the coupling of `D`. -/
theorem outerBlockCoupling_head (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ) (j : ℕ) :
    ∀ (k : ℕ) (y : Fin (outerBlockDim D j (k + 1)) → ℝ)
      (w : Fin (flatDim (outerBlockDim D j) k) → ℝ),
      outerBlockCoupling D A j k y (flatHead (outerBlockDim D j) k w) =
        A (j + k) y (flatHead D (j + k) (fun i ↦ w ((outerBlockEquiv D j k).symm i)))
  | 0, _, _ => rfl
  | k + 1, y, w => by
      rw [flatHead_outerBlock D j k w]
      rfl

/-- **`CPO1` (`flatLayeredDensity_outerBlock`).** The density of the chain with the block is
    the density of `D`. -/
theorem flatLayeredDensity_outerBlock (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (j : ℕ) (t : ℝ) :
    ∀ (k : ℕ) (z_c : Fin (flatDim (outerBlockDim D j) k) → ℝ),
      flatLayeredDensity (outerBlockDim D j) (outerBlockCoupling D A j)
          (outerBlockPot D A B j) k t z_c =
        flatLayeredDensity D A B (j + k) t (fun i ↦ z_c ((outerBlockEquiv D j k).symm i))
  | 0, _ => rfl
  | k + 1, z_c => by
      have hT := flatTail_outerBlock D j k z_c
      have hH := flatHead_outerBlock D j k z_c
      have ih := flatLayeredDensity_outerBlock D A B j t k (flatTail (outerBlockDim D j) k z_c)
      have hC := outerBlockCoupling_head D A j k (flatHead (outerBlockDim D j) (k + 1) z_c)
        (flatTail (outerBlockDim D j) k z_c)
      change outerBlockCoupling D A j k (flatHead (outerBlockDim D j) (k + 1) z_c)
            (flatHead (outerBlockDim D j) k (flatTail (outerBlockDim D j) k z_c)) +
          flatLayeredDensity (outerBlockDim D j) (outerBlockCoupling D A j)
            (outerBlockPot D A B j) k t (flatTail (outerBlockDim D j) k z_c) =
        A (j + k)
            (flatHead D (j + (k + 1)) (fun i ↦ z_c ((outerBlockEquiv D j (k + 1)).symm i)))
            (flatHead D (j + k)
              (flatTail D (j + k) (fun i ↦ z_c ((outerBlockEquiv D j (k + 1)).symm i)))) +
          flatLayeredDensity D A B (j + k) t
            (flatTail D (j + k) (fun i ↦ z_c ((outerBlockEquiv D j (k + 1)).symm i)))
      rw [hT, hH, ih, hC]

/-- **`CPO1` (`outerBlock_density_eq`).** The whole density of the chain with the block, with
    the own potential of the innermost layer, is the whole density of `D`. -/
theorem outerBlock_density_eq (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (j : ℕ) (t : ℝ) (K : ℕ)
    (J : (Fin (D (j + (K + 1))) → ℝ) → ℝ)
    (z_c : Fin (flatDim (outerBlockDim D j) (K + 1)) → ℝ) :
    J (flatHead (outerBlockDim D j) (K + 1) z_c) +
        flatLayeredDensity (outerBlockDim D j) (outerBlockCoupling D A j)
          (outerBlockPot D A B j) (K + 1) t z_c =
      J (flatHead D (j + (K + 1)) (fun i ↦ z_c ((outerBlockEquiv D j (K + 1)).symm i))) +
        flatLayeredDensity D A B (j + (K + 1)) t
          (fun i ↦ z_c ((outerBlockEquiv D j (K + 1)).symm i)) := by
  rw [flatLayeredDensity_outerBlock D A B j t (K + 1) z_c, flatHead_outerBlock D j K z_c]

/-- **`CPO1` (`continuous_outerBlockCoupling`).** The couplings of the chain with the block are
    continuous. -/
theorem continuous_outerBlockCoupling {D : ℕ → ℕ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (j K : ℕ)
    (hAc : ∀ k < j + K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2) (k : ℕ) (hk : k < K) :
    Continuous fun p : (Fin (outerBlockDim D j (k + 1)) → ℝ) ×
        (Fin (outerBlockDim D j k) → ℝ) ↦ outerBlockCoupling D A j k p.1 p.2 := by
  cases k with
  | zero =>
      change Continuous fun p : (Fin (D (j + 1)) → ℝ) × (Fin (flatDim D j) → ℝ) ↦
        A j p.1 (flatHead D j p.2)
      exact (hAc j (by omega)).comp
        (continuous_fst.prodMk ((continuous_flatHead D j).comp continuous_snd))
  | succ k => exact hAc (j + (k + 1)) (by omega)

/-- **`CPO1` (`flatHead_mem_box_of_mem`).** The head of a flat vector of the box is in the
    box. -/
theorem flatHead_mem_box_of_mem (D : ℕ → ℕ) {a b : ℝ} :
    ∀ (j : ℕ) {x : Fin (flatDim D j) → ℝ}, (∀ idx, x idx ∈ Set.Icc a b) →
      ∀ i, flatHead D j x i ∈ Set.Icc a b
  | 0, _, hx => hx
  | _ + 1, _, hx => fun i ↦ hx (Fin.castAdd _ i)

/-- **`CPO1` (`flatHead_sum_sq_le`).** The squared distance of the heads of two flat vectors is
    at most the squared distance of the vectors. -/
theorem flatHead_sum_sq_le (D : ℕ → ℕ) :
    ∀ (j : ℕ) (x x' : Fin (flatDim D j) → ℝ),
      (∑ i : Fin (D j), (flatHead D j x i - flatHead D j x' i) ^ 2) ≤
        ∑ idx : Fin (flatDim D j), (x idx - x' idx) ^ 2
  | 0, _, _ => le_refl _
  | j + 1, x, x' => by
      change (∑ i : Fin (D (j + 1)),
          (x (Fin.castAdd (flatDim D j) i) - x' (Fin.castAdd (flatDim D j) i)) ^ 2) ≤
        ∑ idx : Fin (D (j + 1) + flatDim D j), (x idx - x' idx) ^ 2
      rw [Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **`CPO1` (`outerBlockCoupling_crossLip`).** The couplings of the chain with the block are
    cross-Lipschitz with the constant of the couplings of `D`. -/
theorem outerBlockCoupling_crossLip {D : ℕ → ℕ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} {a b ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (j K : ℕ)
    (hX : ∀ k, j ≤ k → k < j + K → ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ i : Fin (D (k + 1)), (y' i - y i) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (k : ℕ) (hk : k < K) :
    ∀ y y' : Fin (outerBlockDim D j (k + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      ∀ x x' : Fin (outerBlockDim D j k) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(outerBlockCoupling D A j k y' x - outerBlockCoupling D A j k y x) -
          (outerBlockCoupling D A j k y' x' - outerBlockCoupling D A j k y x')| ≤
        ℓ * Real.sqrt (∑ i : Fin (outerBlockDim D j (k + 1)), (y' i - y i) ^ 2) *
          Real.sqrt (∑ i : Fin (outerBlockDim D j k), (x i - x' i) ^ 2) := by
  cases k with
  | zero =>
      intro y y' hy hy' x x' hx hx'
      have h := hX j le_rfl (by omega) y y' hy hy' (flatHead D j x) (flatHead D j x')
        (flatHead_mem_box_of_mem D j hx) (flatHead_mem_box_of_mem D j hx')
      have hsq := Real.sqrt_le_sqrt (flatHead_sum_sq_le D j x x')
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hℓ (Real.sqrt_nonneg _))
  | succ k => exact hX (j + (k + 1)) (by omega) (by omega)

/-- **`CPO1` (`midConvexOn_of_reindex`).** Midpoint convexity with a modulus passes through a
    relabelling of the coordinates that carries one function to the other. -/
theorem midConvexOn_of_reindex {D₁ D₂ : ℕ} {a b κ : ℝ} (e : Fin D₁ ≃ Fin D₂)
    {W₁ : (Fin D₁ → ℝ) → ℝ} {W₂ : (Fin D₂ → ℝ) → ℝ}
    (hW : ∀ x : Fin D₁ → ℝ, W₁ x = W₂ (fun i ↦ x (e.symm i)))
    (h₂ : MidConvexOn D₂ a b W₂ κ) : MidConvexOn D₁ a b W₁ κ := by
  intro x y hx hy
  have h := h₂ (fun i ↦ x (e.symm i)) (fun i ↦ y (e.symm i)) (fun i ↦ hx _) (fun i ↦ hy _)
  have hsum : (∑ i : Fin D₂, (x (e.symm i) - y (e.symm i)) ^ 2) =
      ∑ i : Fin D₁, (x i - y i) ^ 2 :=
    Equiv.sum_comp e.symm (fun i ↦ (x i - y i) ^ 2)
  rw [hsum] at h
  rw [hW (fun i ↦ (x i + y i) / 2), hW x, hW y]
  exact h

/-- **`CPO1` (`flatChainConvex_outerBlock`).** The chain with the block is midpoint convex with
    the modulus of `D`. -/
theorem flatChainConvex_outerBlock {D : ℕ → ℕ} {a b κ : ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (j K : ℕ)
    {J : (Fin (D (j + (K + 1))) → ℝ) → ℝ}
    (hfull : FlatChainConvex D a b κ A B t (j + (K + 1)) J) :
    FlatChainConvex (outerBlockDim D j) a b κ (outerBlockCoupling D A j)
      (outerBlockPot D A B j) t (K + 1) J :=
  midConvexOn_of_reindex (outerBlockEquiv D j (K + 1))
    (fun z_c ↦ outerBlock_density_eq D A B j t K J z_c) hfull

/-! ## Section 2 (`CPO2`). The decay of the covariance behind an outer block -/

private lemma abs_sub_mul_le_of_eq_cpo (X Y Z X' Y' Z' C : ℝ) (h1 : X = X') (h2 : Y = Y')
    (h3 : Z = Z') (hC : |X - Y * Z| ≤ C) : |X' - Y' * Z'| ≤ C := by
  rw [← h1, ← h2, ← h3]
  exact hC

/-- **`CPO2` (`abs_boxCov_centre_outerBlock_le`).** On a chain of the layers
    `0, …, j + (n + 2)` whose density is midpoint convex with the modulus `κ` and whose
    couplings from the layer `j` on are cross-Lipschitz with the constant `ℓ`: the covariance of
    an `L_G`-Lipschitz pickup of the centre (the layer `j + (n + 2)`) with an `L_H`-Lipschitz
    pickup of the block of the layers `0, …, j` is at most
    `(L_G ℓ chainSlopeConst κ ℓ 1 n / κ) L_H / κ`. -/
theorem abs_boxCov_centre_outerBlock_le {D : ℕ → ℕ} {a b κ ℓ L_G L_H : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hLG : 0 ≤ L_G) (hLH : 0 ≤ L_H)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (j n : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < j + (n + 2),
      Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2)
    (hX : ∀ k, j ≤ k → k < j + (n + 2) → ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ i : Fin (D (k + 1)), (y' i - y i) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {J G : (Fin (D (j + (n + 2))) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hfull : FlatChainConvex D a b κ A B t (j + (n + 2)) J)
    (hG_lip : ∀ x y : Fin (D (j + (n + 2))) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G x - G y| ≤ L_G * Real.sqrt (∑ i : Fin (D (j + (n + 2))), (x i - y i) ^ 2))
    {H : (Fin (flatDim D j) → ℝ) → ℝ} (hH : Continuous H)
    (hH_lip : ∀ x y : Fin (flatDim D j) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |H x - H y| ≤ L_H * Real.sqrt (∑ i : Fin (flatDim D j), (x i - y i) ^ 2)) :
    |boxProbExpect (flatDim D (j + (n + 2))) a b
          (fun z ↦ J (flatHead D (j + (n + 2)) z) + flatLayeredDensity D A B (j + (n + 2)) t z)
          (fun z ↦
            G (flatHead (outerBlockDim D j) (n + 2)
                (fun i ↦ z (outerBlockEquiv D j (n + 2) i))) *
              H (flatOuter (outerBlockDim D j) (n + 2)
                (fun i ↦ z (outerBlockEquiv D j (n + 2) i)))) -
        boxProbExpect (flatDim D (j + (n + 2))) a b
            (fun z ↦ J (flatHead D (j + (n + 2)) z) +
              flatLayeredDensity D A B (j + (n + 2)) t z)
            (fun z ↦
              G (flatHead (outerBlockDim D j) (n + 2)
                (fun i ↦ z (outerBlockEquiv D j (n + 2) i)))) *
          boxProbExpect (flatDim D (j + (n + 2))) a b
            (fun z ↦ J (flatHead D (j + (n + 2)) z) +
              flatLayeredDensity D A B (j + (n + 2)) t z)
            (fun z ↦
              H (flatOuter (outerBlockDim D j) (n + 2)
                (fun i ↦ z (outerBlockEquiv D j (n + 2) i))))| ≤
      (L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ) * L_H / κ := by
  have hBc' : Continuous (outerBlockPot D A B j t) :=
    continuous_flatLayeredDensity hBc j (fun k hk ↦ hAc k (by omega))
  have hfull' : FlatChainConvex (outerBlockDim D j) a b κ (outerBlockCoupling D A j)
      (outerBlockPot D A B j) t (n + 2) J := flatChainConvex_outerBlock j (n + 1) hfull
  have hthin := abs_boxCov_centre_outer_le (D := outerBlockDim D j)
    (A := outerBlockCoupling D A j) (B := outerBlockPot D A B j) (t := t)
    hlt hκ hℓ hLG hLH n hBc'
    (fun k hk ↦ continuous_outerBlockCoupling j (n + 2) hAc k hk)
    (fun k hk ↦ outerBlockCoupling_crossLip hℓ j (n + 2) hX k hk)
    hJ hG hfull' hG_lip hH hH_lip
  have hΦ_c : Continuous (fun z : Fin (flatDim D (j + (n + 2))) → ℝ ↦
      J (flatHead D (j + (n + 2)) z) + flatLayeredDensity D A B (j + (n + 2)) t z) :=
    (hJ.comp (continuous_flatHead D (j + (n + 2)))).add
      (continuous_flatLayeredDensity hBc (j + (n + 2)) hAc)
  have hGc : Continuous fun z_c : Fin (flatDim (outerBlockDim D j) (n + 2)) → ℝ ↦
      G (flatHead (outerBlockDim D j) (n + 2) z_c) :=
    hG.comp (continuous_flatHead (outerBlockDim D j) (n + 2))
  have hHc : Continuous fun z_c : Fin (flatDim (outerBlockDim D j) (n + 2)) → ℝ ↦
      H (flatOuter (outerBlockDim D j) (n + 2) z_c) :=
    hH.comp (continuous_flatOuter (outerBlockDim D j) (n + 2))
  have hW := fun z_c ↦ outerBlock_density_eq D A B j t (n + 1) J z_c
  have e1 := boxProbExpect_eq_of_reindex_density hlt.le (outerBlockEquiv D j (n + 2))
    (W₂ := fun z ↦ J (flatHead D (j + (n + 2)) z) +
      flatLayeredDensity D A B (j + (n + 2)) t z) hW hΦ_c (hGc.mul hHc)
  have e2 := boxProbExpect_eq_of_reindex_density hlt.le (outerBlockEquiv D j (n + 2))
    (W₂ := fun z ↦ J (flatHead D (j + (n + 2)) z) +
      flatLayeredDensity D A B (j + (n + 2)) t z) hW hΦ_c hGc
  have e3 := boxProbExpect_eq_of_reindex_density hlt.le (outerBlockEquiv D j (n + 2))
    (W₂ := fun z ↦ J (flatHead D (j + (n + 2)) z) +
      flatLayeredDensity D A B (j + (n + 2)) t z) hW hΦ_c hHc
  exact abs_sub_mul_le_of_eq_cpo _ _ _ _ _ _ _ e1 e2 e3 hthin

/-- **`CPO2` (`abs_boxCov_fatCore_outerBlock_le`).** THE DECAY OF THE BOX COVARIANCE BETWEEN A
    FAT CORE AND AN OUTER BLOCK. On a chain of the layers `0, …, j + (n + 1) + 1 + r_core`
    whose density is midpoint convex with the modulus `κ` and whose first `j + (n + 2)`
    couplings are cross-Lipschitz with the constant `ℓ`: the covariance, on the flat box of all
    the layers, of an `L_G`-Lipschitz pickup of the fat core (the `r_core + 1` innermost layers)
    with an `L_H`-Lipschitz pickup of the block of the layers `0, …, j` is at most
    `(L_G ℓ chainSlopeConst κ ℓ 1 n / κ) L_H / κ`. -/
theorem abs_boxCov_fatCore_outerBlock_le {D : ℕ → ℕ} {a b κ ℓ L_G L_H : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hLG : 0 ≤ L_G) (hLH : 0 ≤ L_H)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (j n r_core : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < j + (n + 1) + 1 + r_core,
      Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2)
    (hX : ∀ k < j + (n + 1) + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {J : (Fin (D (j + (n + 1) + 1 + r_core)) → ℝ) → ℝ} (hJ : Continuous J)
    (hfull : FlatChainConvex D a b κ A B t (j + (n + 1) + 1 + r_core) J)
    {G_core : (Fin (coalesceFatDim D (j + (n + 1)) r_core (j + (n + 1) + 1)) → ℝ) → ℝ}
    (hG : Continuous G_core)
    (hG_lip : ∀ x y : Fin (coalesceFatDim D (j + (n + 1)) r_core (j + (n + 1) + 1)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G_core x - G_core y| ≤ L_G * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {H : (Fin (flatDim (coalesceFatDim D (j + (n + 1)) r_core) j) → ℝ) → ℝ}
    (hH : Continuous H)
    (hH_lip : ∀ x y : Fin (flatDim (coalesceFatDim D (j + (n + 1)) r_core) j) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |H x - H y| ≤ L_H * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    |boxProbExpect (flatDim D (j + (n + 1) + 1 + r_core)) a b
          (fun z ↦ J (flatHead D (j + (n + 1) + 1 + r_core) z) +
            flatLayeredDensity D A B (j + (n + 1) + 1 + r_core) t z)
          (fun z ↦
            G_core (flatHead (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)
                (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) r_core
                  (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) r_core) j (n + 2) i)))) *
              H (flatOuter (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)
                (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) r_core
                  (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) r_core) j (n + 2) i))))) -
        boxProbExpect (flatDim D (j + (n + 1) + 1 + r_core)) a b
            (fun z ↦ J (flatHead D (j + (n + 1) + 1 + r_core) z) +
              flatLayeredDensity D A B (j + (n + 1) + 1 + r_core) t z)
            (fun z ↦
              G_core (flatHead (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)
                (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) r_core
                  (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) r_core) j (n + 2) i))))) *
          boxProbExpect (flatDim D (j + (n + 1) + 1 + r_core)) a b
            (fun z ↦ J (flatHead D (j + (n + 1) + 1 + r_core) z) +
              flatLayeredDensity D A B (j + (n + 1) + 1 + r_core) t z)
            (fun z ↦
              H (flatOuter (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)
                (fun i ↦ z (coalesceFatEquiv D (j + (n + 1)) r_core
                  (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) r_core) j (n + 2) i)))))| ≤
      (L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ) * L_H / κ := by
  obtain ⟨hdens, hcont, hconv, hX_fat, _⟩ :=
    coalesceFat_density_and_convex_preserve (κ := κ) (ℓ := ℓ) hlt.le
      (A := A) (B := B) (t := t) (j + (n + 1)) r_core (J := J)
  obtain ⟨hJf_c, hAf_c⟩ := hcont ⟨hJ, hAc⟩
  have hfull₁ := hconv hfull
  have hX₁ := hX_fat hX hℓ
  have hthin := abs_boxCov_centre_outerBlock_le
    (D := coalesceFatDim D (j + (n + 1)) r_core)
    (A := coalesceFatCoupling D A (j + (n + 1)) r_core) (B := B) (t := t)
    hlt hκ hℓ hLG hLH j n hBc hAf_c (fun k _ hk ↦ hX₁ k hk) hJf_c hG hfull₁ hG_lip hH hH_lip
  have hΦ_c : Continuous (fun z : Fin (flatDim D (j + (n + 1) + 1 + r_core)) → ℝ ↦
      J (flatHead D (j + (n + 1) + 1 + r_core) z) +
        flatLayeredDensity D A B (j + (n + 1) + 1 + r_core) t z) :=
    (hJ.comp (continuous_flatHead D (j + (n + 1) + 1 + r_core))).add
      (continuous_flatLayeredDensity hBc (j + (n + 1) + 1 + r_core) hAc)
  have hre : Continuous fun (z₁ : Fin (flatDim (coalesceFatDim D (j + (n + 1)) r_core)
        (j + (n + 2))) → ℝ)
      (i : Fin (flatDim (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2))) ↦
      z₁ (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) r_core) j (n + 2) i) :=
    continuous_pi fun i ↦ continuous_apply _
  have hGc : Continuous fun z₁ : Fin (flatDim (coalesceFatDim D (j + (n + 1)) r_core)
        (j + (n + 2))) → ℝ ↦
      G_core (flatHead (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)
        (fun i ↦ z₁ (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) r_core) j (n + 2) i))) :=
    hG.comp ((continuous_flatHead
      (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)).comp hre)
  have hHc : Continuous fun z₁ : Fin (flatDim (coalesceFatDim D (j + (n + 1)) r_core)
        (j + (n + 2))) → ℝ ↦
      H (flatOuter (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)
        (fun i ↦ z₁ (outerBlockEquiv (coalesceFatDim D (j + (n + 1)) r_core) j (n + 2) i))) :=
    hH.comp ((continuous_flatOuter
      (outerBlockDim (coalesceFatDim D (j + (n + 1)) r_core) j) (n + 2)).comp hre)
  have e1 := boxProbExpect_eq_of_reindex_density hlt.le
    (coalesceFatEquiv D (j + (n + 1)) r_core)
    (W₂ := fun z ↦ J (flatHead D (j + (n + 1) + 1 + r_core) z) +
      flatLayeredDensity D A B (j + (n + 1) + 1 + r_core) t z) hdens hΦ_c (hGc.mul hHc)
  have e2 := boxProbExpect_eq_of_reindex_density hlt.le
    (coalesceFatEquiv D (j + (n + 1)) r_core)
    (W₂ := fun z ↦ J (flatHead D (j + (n + 1) + 1 + r_core) z) +
      flatLayeredDensity D A B (j + (n + 1) + 1 + r_core) t z) hdens hΦ_c hGc
  have e3 := boxProbExpect_eq_of_reindex_density hlt.le
    (coalesceFatEquiv D (j + (n + 1)) r_core)
    (W₂ := fun z ↦ J (flatHead D (j + (n + 1) + 1 + r_core) z) +
      flatLayeredDensity D A B (j + (n + 1) + 1 + r_core) t z) hdens hΦ_c hHc
  exact abs_sub_mul_le_of_eq_cpo _ _ _ _ _ _ _ e1 e2 e3 hthin

/-! ## Section 3 (`CPO3`). Which coordinates the two pickups read -/

/-- **`CPO3` (`flatDim_zero_le`).** The outermost layer is a part of the flat box. -/
theorem flatDim_zero_le (D : ℕ → ℕ) : ∀ K : ℕ, D 0 ≤ flatDim D K
  | 0 => le_refl _
  | K + 1 => (flatDim_zero_le D K).trans (Nat.le_add_left _ _)

/-- **`CPO3` (`flatOuter_apply_of_val`).** The outermost layer of a flat vector is its last
    `D 0` coordinates. -/
theorem flatOuter_apply_of_val (D : ℕ → ℕ) :
    ∀ (K : ℕ) (z : Fin (flatDim D K) → ℝ) (i : Fin (D 0)) (idx : Fin (flatDim D K)),
      idx.val = flatDim D K - D 0 + i.val → flatOuter D K z i = z idx
  | 0, z, i, idx, h => by
      have h0 : flatDim D 0 = D 0 := rfl
      have hval : i.val = idx.val := by omega
      exact congrArg z (Fin.ext hval)
  | K + 1, z, i, idx, h => by
      have hle := flatDim_zero_le D K
      have hsucc : flatDim D (K + 1) = D (K + 1) + flatDim D K := rfl
      have hlt := idx.isLt
      have hidx : idx.val - D (K + 1) < flatDim D K := by omega
      have hrec := flatOuter_apply_of_val D K (flatTail D K z) i
        ⟨idx.val - D (K + 1), hidx⟩
        (by change idx.val - D (K + 1) = flatDim D K - D 0 + i.val; omega)
      change flatOuter D K (flatTail D K z) i = z idx
      rw [hrec]
      change z (Fin.natAdd (D (K + 1)) ⟨idx.val - D (K + 1), hidx⟩) = z idx
      exact congrArg z
        (Fin.ext (by change D (K + 1) + (idx.val - D (K + 1)) = idx.val; omega))

/-- **`CPO3` (`flatHead_reindex_apply_of_val`).** Under a relabelling that keeps the position
    of every coordinate, the head of a flat vector is its first coordinates. -/
theorem flatHead_reindex_apply_of_val (D' : ℕ → ℕ) (K : ℕ) {N : ℕ} (z : Fin N → ℝ)
    (e : Fin (flatDim D' (K + 1)) → Fin N) (he : ∀ i, (e i).val = i.val)
    (i : Fin (D' (K + 1))) (idx : Fin N) (h : idx.val = i.val) :
    flatHead D' (K + 1) (fun i' ↦ z (e i')) i = z idx := by
  change z (e (Fin.castAdd (flatDim D' K) i)) = z idx
  exact congrArg z (Fin.ext ((he _).trans h.symm))

/-- **`CPO3` (`flatOuter_reindex_apply_of_val`).** Under a relabelling that keeps the position
    of every coordinate, the outermost layer of a flat vector is its last coordinates. -/
theorem flatOuter_reindex_apply_of_val (D' : ℕ → ℕ) (K : ℕ) {N : ℕ} (z : Fin N → ℝ)
    (e : Fin (flatDim D' K) → Fin N) (he : ∀ i, (e i).val = i.val)
    (i : Fin (D' 0)) (idx : Fin N) (h : idx.val = flatDim D' K - D' 0 + i.val) :
    flatOuter D' K (fun i' ↦ z (e i')) i = z idx := by
  have hle := flatDim_zero_le D' K
  have hi := i.isLt
  have hlt : flatDim D' K - D' 0 + i.val < flatDim D' K := by omega
  rw [flatOuter_apply_of_val D' K (fun i' ↦ z (e i')) i
    ⟨flatDim D' K - D' 0 + i.val, hlt⟩ rfl]
  exact congrArg z (Fin.ext ((he _).trans h.symm))

end

end Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
