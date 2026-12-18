/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaussianBlocksCarriedToACopyOfTheCoordinates4D
import Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D

/-!
# The Gaussian blocks of a double cover with slabs against twice the blocks of its base

Namespace `Aperanton.GaussianBlocksOfADoubleCoverWithSlabsAgainstTwiceTheBase4D`.

Two systems of blocks with Gaussian weights: the blocks `Vf` of the cover lie over the blocks
`Vh` of the base, two over each, in slabs modulo `2 n` over slabs modulo `n`, and the
coordinates of the cover lie over the coordinates of the base in the same way. The factors of
the blocks and the entries of the form of the cover are those of the base inside every window,
and an entry of either form between two blocks is zero unless their slabs are equal or
neighbours. Then the logarithm of the partition function of the cover is twice that of the base
up to the connected coefficients of the sets of at least `n` blocks.

## The statements
* `Coupled`: two blocks with a nonzero entry of the form between their coordinates.
  `conn_empty`. `linked_of_conn_partRatio_ne_zero`: a set of blocks at which the connected
  coefficient of the ratio is not zero is linked by the couplings.
* `CoordCover`: the cover of the coordinates. `exists_copies`: for every slab `c`, a section of
  the blocks and two copies of the coordinates of the base, the first copy over the `n` slabs
  from `c` on.
* `partFn_and_conn_of_window`: the partition function and the connected coefficient of a set
  inside one window are those of its image in the base.
* `abs_log_partFn_cover_sub_two_mul_log_partFn_base_le`: for `n ≥ 2`, positive partition
  functions, and the sums of `|conn|` over the sets of at least `n` blocks through one block at
  most `εh` and `εf`:
  `|log (partFn_f univ) - 2 log (partFn_h univ)| ≤ |Vf| εf + 2 |Vh| εh`.
* `abs_log_partFn_cover_sub_two_mul_log_partFn_base_le_of_pinned_sums`: with the hypotheses of
  `partFn_connected_expansion` for the two systems, the bound is
  `|Vf| lf af / lf ^ n + 2 |Vh| lh ah / lh ^ n`.
* `slabCover_torus`, `coordCover_torus`: the torus of `2 n` slabs, with its coordinates, is a
  double cover with slabs of the torus of `n` slabs.
-/

set_option autoImplicit false

namespace Aperanton.GaussianBlocksOfADoubleCoverWithSlabsAgainstTwiceTheBase4D

open scoped BigOperators
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
open Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D
open Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D
open Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D
open Aperanton.ConnectedCoefficientsOfTheGaussianBlocksVanishAtUncoupledUnions4D
open Aperanton.GaussianBlocksCarriedToACopyOfTheCoordinates4D
open Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D

noncomputable section

/-! ## Section 1. Coupled blocks, and the sets of the nonzero connected coefficients -/

/-- Two blocks are coupled by a form when an entry between their coordinates is not zero. -/
def Coupled {I V : Type*} (blk : I → V) (H : Matrix I I ℝ) (a b : V) : Prop :=
  ∃ i j, blk i = a ∧ blk j = b ∧ H i j ≠ 0

/-- The connected coefficient at the empty set is the logarithm of the value there. -/
theorem conn_empty {V : Type*} [DecidableEq V] (ζ : Finset V → ℝ) :
    conn ζ ∅ = Real.log (ζ ∅) := by
  have h := sum_conn_powerset ζ ∅
  rw [Finset.powerset_empty, Finset.sum_singleton] at h
  exact h

/-- **A set of blocks at which the connected coefficient of the ratio is not zero is linked by
    the couplings of the form**, when the ratio is positive on its subsets. -/
theorem linked_of_conn_partRatio_ne_zero {I : Type*} [Fintype I] [DecidableEq I] {V : Type*}
    [LinearOrder V] (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {X : Finset V} (hpos : ∀ Y, Y ⊆ X → 0 < partRatio blk g H Y)
    (hne : conn (partRatio blk g H) X ≠ 0) : Linked (Coupled blk H) X := by
  intro A hA hAne hrest
  by_contra hno
  apply hne
  refine conn_partRatio_eq_zero_of_uncoupled blk g hg H (X₁ := A) (X₂ := X \ A)
    (Finset.union_sdiff_of_subset hA).symm Finset.disjoint_sdiff hAne hrest ?_ hpos
  intro i j hi hj
  constructor
  · by_contra h0
    exact hno ⟨blk i, hi, blk j, hj, Or.inl ⟨i, j, rfl, rfl, h0⟩⟩
  · by_contra h0
    exact hno ⟨blk i, hi, blk j, hj, Or.inr ⟨j, i, rfl, rfl, h0⟩⟩

/-! ## Section 2. The cover of the coordinates and the two copies of the base -/

/-- **A double cover of the coordinates over a double cover of the blocks.** `πI` maps the
    coordinates `If` of the cover onto the coordinates `Ih` of the base, `τI` exchanges the two
    coordinates over a coordinate of the base, and the blocks of the coordinates follow `π`
    and `τ`. -/
structure CoordCover {Ih If Vh Vf : Type*} (π : Vf → Vh) (τ : Vf → Vf) (blkh : Ih → Vh)
    (blkf : If → Vf) (πI : If → Ih) (τI : If → If) : Prop where
  blk_proj : ∀ i, blkh (πI i) = π (blkf i)
  blk_tau : ∀ i, blkf (τI i) = τ (blkf i)
  proj_tau : ∀ i, πI (τI i) = πI i
  fib : ∀ i i', πI i = πI i' → i' = i ∨ i' = τI i
  sur : Function.Surjective πI

/-- **The two copies of the base for the `n` slabs from a slab on.** For every slab `c` there
    are a section `s` of the blocks into the `n` slabs from `c` on and two copies `e` of the
    coordinates of the base, the first copy being the coordinates whose blocks lie in those
    slabs. -/
theorem exists_copies {Ih If Vh Vf : Type*} {n : ℕ} (hn : 0 < n) {π : Vf → Vh} {τ : Vf → Vf}
    {σb : Vh → ZMod n} {σ : Vf → ZMod (2 * n)} (hcov : SlabCover n π τ σb σ)
    {blkh : Ih → Vh} {blkf : If → Vf} {πI : If → Ih} {τI : If → If}
    (hco : CoordCover π τ blkh blkf πI τI) (c : ZMod (2 * n)) :
    ∃ (s : Vh → Vf) (e : Ih ⊕ Ih ≃ If), Function.Injective s ∧ (∀ x, π (s x) = x) ∧
      (∀ v, InDom n c (σ v) → s (π v) = v) ∧ (∀ x, InDom n c (σ (s x))) ∧
      (∀ i, πI (e (Sum.inl i)) = i) ∧ (∀ i, blkf (e (Sum.inl i)) = s (blkh i)) ∧
      (∀ i, blkf (e (Sum.inr i)) = τ (s (blkh i))) ∧
      (∀ i, InDom n c (σ (blkf i)) → e (Sum.inl (πI i)) = i) := by
  obtain ⟨eB, hB1, hB2, -, hB4⟩ := exists_copyEquiv hcov.proj_tau hcov.fib hcov.sur
    (fun v ↦ InDom n c (σ v)) (fun v ↦ by
      rw [hcov.slab_tau]
      exact inDom_add_iff hn c (σ v))
  obtain ⟨eI, hI1, hI2, hI3, hI4⟩ := exists_copyEquiv hco.proj_tau hco.fib hco.sur
    (fun i ↦ InDom n c (σ (blkf i))) (fun i ↦ by
      rw [hco.blk_tau, hcov.slab_tau]
      exact inDom_add_iff hn c (σ (blkf i)))
  have hblk : ∀ i, blkf (eI (Sum.inl i)) = eB (Sum.inl (blkh i)) := by
    intro i
    have h1 := hB4 (blkf (eI (Sum.inl i))) (hI2 i)
    rw [← hco.blk_proj, hI1] at h1
    exact h1.symm
  refine ⟨fun x ↦ eB (Sum.inl x), eI, ?_, hB1, hB4, hB2, hI1, hblk, ?_, hI4⟩
  · intro x y hxy
    change eB (Sum.inl x) = eB (Sum.inl y) at hxy
    have h1 := congrArg π hxy
    rw [hB1, hB1] at h1
    exact h1
  · intro i
    change blkf (eI (Sum.inr i)) = τ (eB (Sum.inl (blkh i)))
    rw [hI3, hco.blk_tau, hblk]

/-! ## Section 3. A set inside one window and its image in the base -/

section Carry

variable {Ih If : Type*} [Fintype Ih] [DecidableEq Ih] [Fintype If] [DecidableEq If]
  {Vh Vf : Type*} [LinearOrder Vh] [LinearOrder Vf]

/-- **THE PARTITION FUNCTION AND THE CONNECTED COEFFICIENT OF A SET INSIDE ONE WINDOW ARE THOSE
    OF ITS IMAGE IN THE BASE.** The factor of a block of the cover is the factor of its image
    at the vector of the base that it reads, and the entries of the form of the cover between
    the coordinates of the blocks of one window are those of the base. -/
theorem partFn_and_conn_of_window {n : ℕ} (hn : 0 < n) {π : Vf → Vh} {τ : Vf → Vf}
    {σb : Vh → ZMod n} {σ : Vf → ZMod (2 * n)} (hcov : SlabCover n π τ σb σ)
    {blkh : Ih → Vh} {blkf : If → Vf} {πI : If → Ih} {τI : If → If}
    (hco : CoordCover π τ blkh blkf πI τI) (gh : Vh → (Ih → ℝ) → ℝ) (gf : Vf → (If → ℝ) → ℝ)
    (Hh : Matrix Ih Ih ℝ) (Hf : Matrix If If ℝ)
    (hgc : ∀ (v : Vf) (w : If → ℝ) (w' : Ih → ℝ), (∀ i, blkf i = v → w' (πI i) = w i) →
      gf v w = gh (π v) w')
    (hHc : ∀ (c : ZMod (2 * n)) (i j : If), InWin n c (σ (blkf i)) →
      InWin n c (σ (blkf j)) → Hf i j = Hh (πI i) (πI j))
    (c : ZMod (2 * n)) {Y : Finset Vf} (hY : ∀ v ∈ Y, InWin n c (σ v)) :
    partFn blkf gf Hf Y = partFn blkh gh Hh (Y.image π) ∧
      conn (partRatio blkf gf Hf) Y = conn (partRatio blkh gh Hh) (Y.image π) := by
  obtain ⟨s, e, hs, hs1, hs2, hs3, he1, he2, he3, he4⟩ := exists_copies hn hcov hco c
  have hYs : (Y.image π).image s = Y := by
    ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hx
      rw [hs2 v' (hY v' hv').inDom]
      exact hv'
    · intro hv
      exact ⟨π v, Finset.mem_image_of_mem π hv, hs2 v (hY v hv).inDom⟩
  have hwin : ∀ i : Ih, blkh i ∈ Y.image π → InWin n c (σ (blkf (e (Sum.inl i)))) := by
    intro i hi
    obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp hi
    rw [he2, ← hvi, hs2 v (hY v hv).inDom]
    exact hY v hv
  have hout : ∀ i, blkf (e (Sum.inr i)) ∉ (Y.image π).image s := by
    intro i hi
    rw [he3] at hi
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hi
    have h1 := hs3 x
    rw [hx, hcov.slab_tau] at h1
    exact (hs3 (blkh i)).not_add h1
  have hg' : ∀ b ∈ Y.image π, ∀ w, gf (s b) w = gh b (pull₀ e w) := by
    intro b _ w
    have h1 := hgc (s b) w (pull₀ e w) (fun i hi ↦ by
      have h2 : InDom n c (σ (blkf i)) := by
        rw [hi]
        exact hs3 b
      change w (e (Sum.inl (πI i))) = w i
      rw [he4 i h2])
    rw [hs1] at h1
    exact h1
  have hH' : ∀ i j : Ih, blkh i ∈ Y.image π → blkh j ∈ Y.image π →
      Hf (e (Sum.inl i)) (e (Sum.inl j)) = Hh i j := by
    intro i j hi hj
    have h1 := hHc c (e (Sum.inl i)) (e (Sum.inl j)) (hwin i hi) (hwin j hj)
    rw [he1, he1] at h1
    exact h1
  constructor
  · have h1 := partFn_image_of_copy e hs blkh blkf gh gf Hh Hf he2 hout hg' hH'
    rw [hYs] at h1
    exact h1
  · have h1 := conn_partRatio_image_of_copy e hs blkh blkf gh gf Hh Hf he2 hout hg' hH'
    rw [hYs] at h1
    exact h1

end Carry

/-! ## Section 4. The cover against twice the base -/

section Main

variable {Ih If : Type*} [Fintype Ih] [DecidableEq Ih] [Fintype If] [DecidableEq If]
  {Vh Vf : Type*} [LinearOrder Vh] [Fintype Vh] [LinearOrder Vf] [Fintype Vf]

/-- **THE GAUSSIAN BLOCKS OF A DOUBLE COVER WITH SLABS AGAINST TWICE THE BLOCKS OF THE BASE.**
    Let `n ≥ 2`, let the factors and the entries of the form of the cover be those of the base
    inside every window, let an entry of either form between two blocks be zero unless their
    slabs are equal or neighbours, and let the partition functions of all the sets of blocks be
    positive. If the sums of `|conn|` of the ratios over the sets of at least `n` blocks through
    one block are at most `εh` in the base and `εf` in the cover, then
    `|log (partFn_f univ) - 2 log (partFn_h univ)| ≤ |Vf| εf + 2 |Vh| εh`. -/
theorem abs_log_partFn_cover_sub_two_mul_log_partFn_base_le {n : ℕ} (hn : 2 ≤ n)
    {π : Vf → Vh} {τ : Vf → Vf} {σb : Vh → ZMod n} {σ : Vf → ZMod (2 * n)}
    (hcov : SlabCover n π τ σb σ) {blkh : Ih → Vh} {blkf : If → Vf} {πI : If → Ih}
    {τI : If → If} (hco : CoordCover π τ blkh blkf πI τI) (gh : Vh → (Ih → ℝ) → ℝ)
    (gf : Vf → (If → ℝ) → ℝ) (hgh : BlockFactors blkh gh) (hgf : BlockFactors blkf gf)
    (Hh : Matrix Ih Ih ℝ) (Hf : Matrix If If ℝ)
    (hgc : ∀ (v : Vf) (w : If → ℝ) (w' : Ih → ℝ), (∀ i, blkf i = v → w' (πI i) = w i) →
      gf v w = gh (π v) w')
    (hHc : ∀ (c : ZMod (2 * n)) (i j : If), InWin n c (σ (blkf i)) →
      InWin n c (σ (blkf j)) → Hf i j = Hh (πI i) (πI j))
    (hLh : ∀ i j, Hh i j ≠ 0 → Near n (σb (blkh i)) (σb (blkh j)))
    (hLf : ∀ i j, Hf i j ≠ 0 → Near (2 * n) (σ (blkf i)) (σ (blkf j)))
    (hposh : ∀ T, 0 < partFn blkh gh Hh T) (hposf : ∀ T, 0 < partFn blkf gf Hf T)
    {εh εf : ℝ}
    (hh : ∀ b : Vh, ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
      (fun X ↦ b ∈ X ∧ n ≤ X.card), |conn (partRatio blkh gh Hh) X| ≤ εh)
    (hf : ∀ b : Vf, ∑ Y ∈ (Finset.univ : Finset (Finset Vf)).filter
      (fun Y ↦ b ∈ Y ∧ n ≤ Y.card), |conn (partRatio blkf gf Hf) Y| ≤ εf) :
    |Real.log (partFn blkf gf Hf Finset.univ) -
        2 * Real.log (partFn blkh gh Hh Finset.univ)| ≤
      (Fintype.card Vf : ℝ) * εf + 2 * ((Fintype.card Vh : ℝ) * εh) := by
  have hn0 : 0 < n := by omega
  have hrh : ∀ T, 0 < partRatio blkh gh Hh T := by
    intro T
    unfold partRatio
    exact div_pos (hposh T) (Finset.prod_pos fun b _ ↦ hposh {b})
  have hrf : ∀ T, 0 < partRatio blkf gf Hf T := by
    intro T
    unfold partRatio
    exact div_pos (hposf T) (Finset.prod_pos fun b _ ↦ hposf {b})
  have hwinc := fun (c : ZMod (2 * n)) (Y : Finset Vf) (hY : ∀ v ∈ Y, InWin n c (σ v)) ↦
    partFn_and_conn_of_window hn0 hcov hco gh gf Hh Hf hgc hHc c hY
  -- the single blocks
  have hsingle : ∑ b : Vf, Real.log (partFn blkf gf Hf {b}) =
      2 * ∑ b : Vh, Real.log (partFn blkh gh Hh {b}) := by
    have h1 : ∀ v : Vf, partFn blkf gf Hf {v} = partFn blkh gh Hh {π v} := by
      intro v
      have h2 := (hwinc (σ v - 1) {v} (fun v' hv' ↦ by
        rw [Finset.mem_singleton] at hv'
        rw [hv']
        exact ⟨1, by norm_num, by omega, by push_cast; ring⟩)).1
      rw [Finset.image_singleton] at h2
      exact h2
    obtain ⟨eB, hB1, -, hB3, -⟩ := exists_copyEquiv hcov.proj_tau hcov.fib hcov.sur
      (fun v ↦ InDom n 0 (σ v)) (fun v ↦ by
        rw [hcov.slab_tau]
        exact inDom_add_iff hn0 0 (σ v))
    calc ∑ b : Vf, Real.log (partFn blkf gf Hf {b})
        = ∑ b : Vf, Real.log (partFn blkh gh Hh {π b}) :=
          Finset.sum_congr rfl fun b _ ↦ by rw [h1 b]
      _ = ∑ y : Vh ⊕ Vh, Real.log (partFn blkh gh Hh {π (eB y)}) :=
          (Equiv.sum_comp eB fun b ↦ Real.log (partFn blkh gh Hh {π b})).symm
      _ = 2 * ∑ b : Vh, Real.log (partFn blkh gh Hh {b}) := by
          rw [Fintype.sum_sum_type, two_mul]
          congr 1
          · exact Finset.sum_congr rfl fun x _ ↦ by rw [hB1]
          · exact Finset.sum_congr rfl fun x _ ↦ by rw [hB3, hcov.proj_tau, hB1]
  -- the sets inside one window
  have hcarry : ∀ Y ∈ windowSets n σ,
      conn (partRatio blkf gf Hf) Y = conn (partRatio blkh gh Hh) (Y.image π) := by
    intro Y hY
    obtain ⟨c, hc⟩ := mem_windowSets.mp hY
    exact (hwinc c Y hc).2
  -- the count of the sets inside one window over a set of the base
  have hcount : ∀ X : Finset Vh, conn (partRatio blkh gh Hh) X = 0 ∨
      ((windowSets n σ).filter (fun Y ↦ Y.image π = X)).card = 2 ∨
      (n ≤ X.card ∧ ((windowSets n σ).filter (fun Y ↦ Y.image π = X)).card ≤ 2) := by
    intro X
    by_cases h0 : conn (partRatio blkh gh Hh) X = 0
    · exact Or.inl h0
    · right
      have hXne : X.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hX0
        apply h0
        rw [hX0, conn_empty]
        unfold partRatio
        rw [partFn_empty, Finset.prod_empty, div_one, Real.log_one]
      have hlink := linked_of_conn_partRatio_ne_zero blkh gh hgh Hh (fun T _ ↦ hrh T) h0
      exact hcov.card_filter_image hn0 (fun x x' hxx ↦ by
        obtain ⟨i, j, rfl, rfl, hij⟩ := hxx
        exact hLh i j hij) hXne hlink
  -- the sets outside the windows
  have hrest : ∀ Y : Finset Vf, Y ∉ windowSets n σ →
      conn (partRatio blkf gf Hf) Y = 0 ∨ n ≤ Y.card := by
    intro Y hY
    by_cases h0 : conn (partRatio blkf gf Hf) Y = 0
    · exact Or.inl h0
    · right
      have hlink := linked_of_conn_partRatio_ne_zero blkf gf hgf Hf (fun T _ ↦ hrf T) h0
      exact card_ge_of_linked_of_notMem_windowSets hn0 (fun v v' hvv ↦ by
        obtain ⟨i, j, rfl, rfl, hij⟩ := hvv
        exact hLf i j hij) hlink hY
  exact abs_log_partFn_sub_two_mul_log_partFn_le blkh gh Hh blkf gf Hf π (windowSets n σ)
    (by omega : 1 ≤ n) (hposh Finset.univ) (hposf Finset.univ) (fun b ↦ hposh {b})
    (fun b ↦ hposf {b}) hsingle hcarry hcount hrest hh hf

/-- **THE SAME COMPARISON FROM THE PINNED SUMS OF THE ACTIVITIES.** With the hypotheses of
    `partFn_connected_expansion` for the base (constants `ch`, `μh`, `Dh`, `zh`, `lh`, `ah`)
    and for the cover (constants `cf`, `μf`, `Df`, `zf`, `lf`, `af`):
    `|log (partFn_f univ) - 2 log (partFn_h univ)| ≤
      |Vf| lf af / lf ^ n + 2 |Vh| lh ah / lh ^ n`. -/
theorem abs_log_partFn_cover_sub_two_mul_log_partFn_base_le_of_pinned_sums {n : ℕ}
    (hn : 2 ≤ n) {π : Vf → Vh} {τ : Vf → Vf} {σb : Vh → ZMod n} {σ : Vf → ZMod (2 * n)}
    (hcov : SlabCover n π τ σb σ) {blkh : Ih → Vh} {blkf : If → Vf} {πI : If → Ih}
    {τI : If → If} (hco : CoordCover π τ blkh blkf πI τI) (gh : Vh → (Ih → ℝ) → ℝ)
    (gf : Vf → (If → ℝ) → ℝ) (hgh : BlockFactors blkh gh) (hgf : BlockFactors blkf gf)
    {Hh : Matrix Ih Ih ℝ} {Hf : Matrix If If ℝ}
    (hgc : ∀ (v : Vf) (w : If → ℝ) (w' : Ih → ℝ), (∀ i, blkf i = v → w' (πI i) = w i) →
      gf v w = gh (π v) w')
    (hHc : ∀ (c : ZMod (2 * n)) (i j : If), InWin n c (σ (blkf i)) →
      InWin n c (σ (blkf j)) → Hf i j = Hh (πI i) (πI j))
    (hLh : ∀ i j, Hh i j ≠ 0 → Near n (σb (blkh i)) (σb (blkh j)))
    (hLf : ∀ i j, Hf i j ≠ 0 → Near (2 * n) (σ (blkf i)) (σ (blkf j)))
    {ch Λh : ℝ} (hch : 0 < ch) (hch1 : ch ≤ 1) (hΛh : 1 ≤ Λh) (Bh : Vh → ℝ) (kh : Vh → ℕ)
    (hBh : ∀ b v, |gh b v| ≤ Bh b * (1 + bsq blkh b v) ^ (kh b)) (hAh : Adm ch Λh Hh)
    {μh Dh zh : ℝ} (hμh0 : 0 < μh) (hμh1 : μh < 1) (hzh : 0 < zh)
    (hZh : ∀ b, zh ≤ partFn blkh gh Hh {b}) {lh ah : ℝ} (hlh : 1 ≤ lh) (hah : 0 ≤ ah)
    (hrowh : ∀ b : Vh, ∑ u ∈ coords blkh {b}, ∑ w,
      offBlock blkh Hh u w * linkWt blkh ch μh Bh kh (blkh w) ≤ Dh)
    (hsmallh : Real.exp (ah + Real.log lh) / zh * (4 / ch) * Dh ≤ μh)
    (hpinh : ∀ b : Vh, Real.exp (ah + Real.log lh) / zh *
      (Bh b * (Real.exp (ah + Real.log lh) / zh * (4 / ch) * Dh / μh) *
        (blockC blkh ch b (kh b) * (((1 - μh)⁻¹) ^ (kh b + 1) - 1))) ≤ ah)
    {cf Λf : ℝ} (hcf : 0 < cf) (hcf1 : cf ≤ 1) (hΛf : 1 ≤ Λf) (Bf : Vf → ℝ) (kf : Vf → ℕ)
    (hBf : ∀ b v, |gf b v| ≤ Bf b * (1 + bsq blkf b v) ^ (kf b)) (hAf : Adm cf Λf Hf)
    {μf Df zf : ℝ} (hμf0 : 0 < μf) (hμf1 : μf < 1) (hzf : 0 < zf)
    (hZf : ∀ b, zf ≤ partFn blkf gf Hf {b}) {lf af : ℝ} (hlf : 1 ≤ lf) (haf : 0 ≤ af)
    (hrowf : ∀ b : Vf, ∑ u ∈ coords blkf {b}, ∑ w,
      offBlock blkf Hf u w * linkWt blkf cf μf Bf kf (blkf w) ≤ Df)
    (hsmallf : Real.exp (af + Real.log lf) / zf * (4 / cf) * Df ≤ μf)
    (hpinf : ∀ b : Vf, Real.exp (af + Real.log lf) / zf *
      (Bf b * (Real.exp (af + Real.log lf) / zf * (4 / cf) * Df / μf) *
        (blockC blkf cf b (kf b) * (((1 - μf)⁻¹) ^ (kf b + 1) - 1))) ≤ af) :
    |Real.log (partFn blkf gf Hf Finset.univ) -
        2 * Real.log (partFn blkh gh Hh Finset.univ)| ≤
      (Fintype.card Vf : ℝ) * (lf * af / lf ^ n) +
        2 * ((Fintype.card Vh : ℝ) * (lh * ah / lh ^ n)) := by
  obtain ⟨-, -, htailh⟩ := partFn_connected_expansion blkh gh hgh hch hch1 hΛh Bh kh hBh hAh
    hμh0 hμh1 hzh hZh hlh hah hrowh hsmallh hpinh
  obtain ⟨-, -, htailf⟩ := partFn_connected_expansion blkf gf hgf hcf hcf1 hΛf Bf kf hBf hAf
    hμf0 hμf1 hzf hZf hlf haf hrowf hsmallf hpinf
  have hposh : ∀ T, 0 < partFn blkh gh Hh T := fun T ↦
    (partFn_pos_and_exp_bounds blkh gh hgh hch hch1 hΛh Bh kh hBh hAh hμh0 hμh1 hzh hZh
      (add_nonneg hah (Real.log_nonneg hlh)) hrowh hsmallh
      (fun b ↦ (hpinh b).trans (le_add_of_nonneg_right (Real.log_nonneg hlh))) T).1
  have hposf : ∀ T, 0 < partFn blkf gf Hf T := fun T ↦
    (partFn_pos_and_exp_bounds blkf gf hgf hcf hcf1 hΛf Bf kf hBf hAf hμf0 hμf1 hzf hZf
      (add_nonneg haf (Real.log_nonneg hlf)) hrowf hsmallf
      (fun b ↦ (hpinf b).trans (le_add_of_nonneg_right (Real.log_nonneg hlf))) T).1
  refine abs_log_partFn_cover_sub_two_mul_log_partFn_base_le hn hcov hco gh gf hgh hgf Hh Hf
    hgc hHc hLh hLf hposh hposf (fun b ↦ ?_) (fun b ↦ ?_)
  · have h1 := htailh Finset.univ b n (Finset.mem_univ b)
    rw [Finset.powerset_univ] at h1
    exact h1
  · have h1 := htailf Finset.univ b n (Finset.mem_univ b)
    rw [Finset.powerset_univ] at h1
    exact h1

end Main

/-! ## Section 5. The torus of slabs -/

section Torus

/-- The reduction of the residues modulo `2 n` to the residues modulo `n`. -/
def red (n : ℕ) : ZMod (2 * n) →+* ZMod n := ZMod.castHom (dvd_mul_left n 2) (ZMod n)

theorem red_intCast (n : ℕ) (k : ℤ) : red n (k : ZMod (2 * n)) = (k : ZMod n) :=
  map_intCast (red n) k

theorem red_natCast_self (n : ℕ) : red n (n : ZMod (2 * n)) = 0 := by
  rw [map_natCast]
  exact ZMod.natCast_self n

/-- Two residues modulo `2 n` with one residue modulo `n` are equal or differ by `n`. -/
theorem eq_or_eq_add_of_red_eq {n : ℕ} {p q : ZMod (2 * n)} (h : red n p = red n q) :
    q = p ∨ q = p + (n : ZMod (2 * n)) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (q - p)
  have h1 : ((k : ℤ) : ZMod n) = 0 := by
    rw [← red_intCast, hk, map_sub, h, sub_self]
  obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp h1
  rcases Int.even_or_odd' t with ⟨r, rfl | rfl⟩
  · left
    have h2 : q - p = 0 := by
      rw [← hk]
      have e : ((n : ℤ) * (2 * r) : ℤ) = ((2 * n : ℕ) : ℤ) * r := by
        push_cast
        ring
      rw [e, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    exact sub_eq_zero.mp h2
  · right
    have h2 : q - p = (n : ZMod (2 * n)) := by
      rw [← hk]
      have e : ((n : ℤ) * (2 * r + 1) : ℤ) = ((2 * n : ℕ) : ℤ) * r + (n : ℤ) := by
        push_cast
        ring
      rw [e, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add, Int.cast_natCast]
    rw [← h2]
    ring

/-- The projection of the torus of `2 n` slabs onto the torus of `n` slabs. -/
def torusProj (n : ℕ) (W : Type*) : ZMod (2 * n) × W → ZMod n × W := fun v ↦
  (red n v.1, v.2)

/-- The exchange of the two blocks of the torus of `2 n` slabs over a block of the torus of
    `n` slabs. -/
def torusSwap (n : ℕ) (W : Type*) : ZMod (2 * n) × W → ZMod (2 * n) × W := fun v ↦
  (v.1 + (n : ZMod (2 * n)), v.2)

/-- **The torus of `2 n` slabs is a double cover with slabs of the torus of `n` slabs.** -/
theorem slabCover_torus (n : ℕ) (W : Type*) :
    SlabCover n (torusProj n W) (torusSwap n W) Prod.fst Prod.fst where
  proj_tau := fun v ↦ Prod.ext (by
    change red n (v.1 + (n : ZMod (2 * n))) = red n v.1
    rw [map_add, red_natCast_self, add_zero]) rfl
  fib := fun v v' h ↦ by
    have h1 : red n v.1 = red n v'.1 := congrArg Prod.fst h
    have h2 : v.2 = v'.2 :=
      (congrArg Prod.snd h : (torusProj n W v).2 = (torusProj n W v').2)
    rcases eq_or_eq_add_of_red_eq h1 with k | k
    · exact Or.inl (Prod.ext k h2.symm)
    · exact Or.inr (Prod.ext k h2.symm)
  sur := fun x ↦ by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.1
    exact ⟨((k : ZMod (2 * n)), x.2), Prod.ext ((red_intCast n k).trans hk) rfl⟩
  slab_tau := fun _ ↦ rfl
  slab_proj := fun v k h ↦ by
    change red n v.1 = (k : ZMod n)
    rw [h, red_intCast]

/-- **The coordinates of the torus of `2 n` slabs lie over those of the torus of `n` slabs**,
    when the block of a coordinate is its slab with a block of the other directions. -/
theorem coordCover_torus (n : ℕ) {J W : Type*} (w : J → W) :
    CoordCover (torusProj n W) (torusSwap n W) (fun i : ZMod n × J ↦ (i.1, w i.2))
      (fun i : ZMod (2 * n) × J ↦ (i.1, w i.2)) (torusProj n J) (torusSwap n J) where
  blk_proj := fun _ ↦ rfl
  blk_tau := fun _ ↦ rfl
  proj_tau := (slabCover_torus n J).proj_tau
  fib := (slabCover_torus n J).fib
  sur := (slabCover_torus n J).sur

end Torus

end

end Aperanton.GaussianBlocksOfADoubleCoverWithSlabsAgainstTwiceTheBase4D
