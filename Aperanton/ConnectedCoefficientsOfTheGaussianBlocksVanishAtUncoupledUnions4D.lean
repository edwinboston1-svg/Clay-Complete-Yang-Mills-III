/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D

/-!
# The partition function of two uncoupled sets of blocks of a Gaussian weight is a product, and
# the connected coefficient of their union is zero

Namespace `Aperanton.ConnectedCoefficientsOfTheGaussianBlocksVanishAtUncoupledUnions4D`.

For a Gaussian weight with a factor on every block, two disjoint sets of blocks are uncoupled
when the form has no entry between a coordinate of the one and a coordinate of the other. The
partition function of the union of two uncoupled sets is the product of their partition
functions, and so is the ratio to the product of the partition functions of the single blocks;
the connected coefficient of the ratio at a union of two nonempty uncoupled sets is zero. With
entries of finite range between the blocks, the connected coefficients of the expansion of the
logarithm are those of the sets that do not split into two uncoupled parts.

## The statements
* `partFn_union_of_uncoupled`: `partFn (Y₁ ∪ Y₂) = partFn Y₁ * partFn Y₂` for disjoint uncoupled
  `Y₁`, `Y₂`.
* `partRatio_union_of_uncoupled`: the same for `partRatio`.
* `conn_partRatio_eq_zero_of_uncoupled`: `conn (partRatio) X = 0` when `X` is the union of two
  nonempty disjoint uncoupled sets and `partRatio` is positive on the subsets of `X`.
-/

set_option autoImplicit false

namespace Aperanton.ConnectedCoefficientsOfTheGaussianBlocksVanishAtUncoupledUnions4D

open scoped BigOperators
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
open Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V]

/-- **THE PARTITION FUNCTION OF TWO UNCOUPLED SETS OF BLOCKS IS A PRODUCT.** If `Y₁`, `Y₂` are
    disjoint and the form has no entry between a coordinate of a block of `Y₁` and a coordinate
    of a block of `Y₂`, then `partFn (Y₁ ∪ Y₂) = partFn Y₁ * partFn Y₂`. -/
theorem partFn_union_of_uncoupled (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) (H : Matrix I I ℝ) {Y₁ Y₂ : Finset V} (hdisj : Disjoint Y₁ Y₂)
    (hunc : ∀ i j, blk i ∈ Y₁ → blk j ∈ Y₂ → H i j = 0 ∧ H j i = 0) :
    partFn blk g H (Y₁ ∪ Y₂) = partFn blk g H Y₁ * partFn blk g H Y₂ := by
  have hN : (0 : ℝ) < gaussNorm I := gaussNorm_pos
  have hblock : ∀ i j, (i ∈ coords blk Y₁ ∧ j ∉ coords blk Y₁) ∨
      (i ∉ coords blk Y₁ ∧ j ∈ coords blk Y₁) →
      pinchId (coords blk (Y₁ ∪ Y₂)) H i j = 0 := by
    rintro i j (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · have hne : i ≠ j := fun h ↦ hj (by rw [← h]; exact hi)
      by_cases hj2 : j ∈ coords blk (Y₁ ∪ Y₂)
      · have hjY2 : blk j ∈ Y₂ := by
          rcases Finset.mem_union.mp (mem_coords.mp hj2) with h | h
          · exact absurd (mem_coords.mpr h) hj
          · exact h
        rw [pinchId_in _ _ (coords_mono blk Finset.subset_union_left hi) hj2]
        exact (hunc i j (mem_coords.mp hi) hjY2).1
      · rw [pinchId_out _ _ (fun h ↦ hj2 h.2), Matrix.one_apply_ne hne]
    · have hne : i ≠ j := fun h ↦ hi (by rw [h]; exact hj)
      by_cases hi2 : i ∈ coords blk (Y₁ ∪ Y₂)
      · have hiY2 : blk i ∈ Y₂ := by
          rcases Finset.mem_union.mp (mem_coords.mp hi2) with h | h
          · exact absurd (mem_coords.mpr h) hi
          · exact h
        rw [pinchId_in _ _ hi2 (coords_mono blk Finset.subset_union_left hj)]
        exact (hunc j i (mem_coords.mp hj) hiY2).2
      · rw [pinchId_out _ _ (fun h ↦ hi2 h.1), Matrix.one_apply_ne hne]
  have hF : DepOn (fun v : I → ℝ ↦ ∏ b ∈ Y₁, g b v) (coords blk Y₁) :=
    DepOn.finset_prod Y₁ g fun b hb ↦ (hg.dep b).mono
      (coords_mono blk (Finset.singleton_subset_iff.mpr hb))
  have hG : DepOn (fun v : I → ℝ ↦ ∏ b ∈ Y₂, g b v) (coords blk Y₁)ᶜ :=
    DepOn.finset_prod Y₂ g fun b hb ↦ (hg.dep b).mono (by
      intro i hi
      have hib : blk i = b := Finset.mem_singleton.mp (mem_coords.mp hi)
      refine Finset.mem_compl.mpr fun hi1 ↦ ?_
      exact Finset.disjoint_left.mp hdisj (mem_coords.mp hi1) (by rw [hib]; exact hb))
  have hsplit := integral_gaussWeight_fullSpace_split (pinchId (coords blk (Y₁ ∪ Y₂)) H)
    (coords blk Y₁) hblock (fun v ↦ ∏ b ∈ Y₁, g b v) (fun v ↦ ∏ b ∈ Y₂, g b v) hF hG
  have e1 : pinchId (coords blk Y₁) (pinchId (coords blk (Y₁ ∪ Y₂)) H) =
      pinchId (coords blk Y₁) H :=
    pinchId_congr _ fun i j hi hj ↦
      pinchId_in _ _ (coords_mono blk Finset.subset_union_left hi)
        (coords_mono blk Finset.subset_union_left hj)
  have e2 : pinchId (coords blk Y₁)ᶜ (pinchId (coords blk (Y₁ ∪ Y₂)) H) =
      pinchId (coords blk Y₂) H := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h2 : i ∈ coords blk Y₂ ∧ j ∈ coords blk Y₂
    · have hi1 : i ∈ (coords blk Y₁)ᶜ := Finset.mem_compl.mpr fun h ↦
        Finset.disjoint_left.mp hdisj (mem_coords.mp h) (mem_coords.mp h2.1)
      have hj1 : j ∈ (coords blk Y₁)ᶜ := Finset.mem_compl.mpr fun h ↦
        Finset.disjoint_left.mp hdisj (mem_coords.mp h) (mem_coords.mp h2.2)
      rw [pinchId_in _ _ hi1 hj1, pinchId_in _ _ h2.1 h2.2,
        pinchId_in _ _ (coords_mono blk Finset.subset_union_right h2.1)
          (coords_mono blk Finset.subset_union_right h2.2)]
    · rw [pinchId_out _ _ h2]
      by_cases h1 : i ∈ (coords blk Y₁)ᶜ ∧ j ∈ (coords blk Y₁)ᶜ
      · rw [pinchId_in _ _ h1.1 h1.2]
        refine pinchId_out _ _ fun h3 ↦ h2 ⟨?_, ?_⟩
        · rcases Finset.mem_union.mp (mem_coords.mp h3.1) with h | h
          · exact absurd (mem_coords.mpr h) (Finset.mem_compl.mp h1.1)
          · exact mem_coords.mpr h
        · rcases Finset.mem_union.mp (mem_coords.mp h3.2) with h | h
          · exact absurd (mem_coords.mpr h) (Finset.mem_compl.mp h1.2)
          · exact mem_coords.mpr h
      · rw [pinchId_out _ _ h1]
  rw [e1, e2] at hsplit
  have hprod : ∀ v : I → ℝ, ∏ b ∈ Y₁ ∪ Y₂, g b v = (∏ b ∈ Y₁, g b v) * ∏ b ∈ Y₂, g b v :=
    fun v ↦ Finset.prod_union hdisj
  unfold partFn
  simp only [hprod]
  rw [div_mul_div_comm, div_eq_div_iff hN.ne' (mul_pos hN hN).ne']
  linear_combination (gaussNorm I) * hsplit

/-- The ratio to the product of the partition functions of the single blocks is a product over
    two uncoupled sets of blocks. -/
theorem partRatio_union_of_uncoupled (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) (H : Matrix I I ℝ) {Y₁ Y₂ : Finset V} (hdisj : Disjoint Y₁ Y₂)
    (hunc : ∀ i j, blk i ∈ Y₁ → blk j ∈ Y₂ → H i j = 0 ∧ H j i = 0) :
    partRatio blk g H (Y₁ ∪ Y₂) = partRatio blk g H Y₁ * partRatio blk g H Y₂ := by
  unfold partRatio
  rw [partFn_union_of_uncoupled blk g hg H hdisj hunc, Finset.prod_union hdisj,
    mul_div_mul_comm]

/-- **NO CONNECTED COEFFICIENT AT A UNION OF TWO UNCOUPLED SETS OF BLOCKS.** If `X` is the union
    of two nonempty disjoint sets with no entry of the form between their coordinates, and the
    ratio is positive on the subsets of `X`, then `conn (partRatio) X = 0`. -/
theorem conn_partRatio_eq_zero_of_uncoupled (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) (H : Matrix I I ℝ) {X X₁ X₂ : Finset V} (hX : X = X₁ ∪ X₂)
    (hdisj : Disjoint X₁ X₂) (h1 : X₁.Nonempty) (h2 : X₂.Nonempty)
    (hunc : ∀ i j, blk i ∈ X₁ → blk j ∈ X₂ → H i j = 0 ∧ H j i = 0)
    (hpos : ∀ Y, Y ⊆ X → 0 < partRatio blk g H Y) : conn (partRatio blk g H) X = 0 := by
  refine conn_eq_zero_of_mul_split (partRatio blk g H) hX hdisj h1 h2 hpos fun Y hY ↦ ?_
  have hYe : Y = Y ∩ X₁ ∪ Y ∩ X₂ := by
    rw [← Finset.inter_union_distrib_left, ← hX]
    exact (Finset.inter_eq_left.mpr hY).symm
  have hd : Disjoint (Y ∩ X₁) (Y ∩ X₂) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
  have hu : ∀ i j, blk i ∈ Y ∩ X₁ → blk j ∈ Y ∩ X₂ → H i j = 0 ∧ H j i = 0 :=
    fun i j hi hj ↦ hunc i j (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
  have h3 := partRatio_union_of_uncoupled blk g hg H hd hu
  rw [← hYe] at h3
  exact h3

end

end Aperanton.ConnectedCoefficientsOfTheGaussianBlocksVanishAtUncoupledUnions4D
