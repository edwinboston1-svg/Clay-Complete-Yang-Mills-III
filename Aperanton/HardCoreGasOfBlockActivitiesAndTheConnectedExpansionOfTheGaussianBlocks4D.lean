/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
import Aperanton.RemainingPillarsProved4D

/-!
# The gas of clusters with arbitrary activities, and the connected expansion of the logarithm of
# the partition function of the coupled blocks of a Gaussian weight

Namespace `Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D`.

The module before this one bounds the connected coefficients of a recursion with a pinned sum by
those of a second pair with activities of the opposite sign. This module supplies the second
pair for every choice of activities, as the gas of pairwise disjoint clusters of the library
(`polymerZ`), and so states the bound with no second pair in its hypotheses. It then applies it
to the partition functions of the coupled blocks of a Gaussian weight.

## The statements
* `polymerZ_clique_removal`: for a set `B` of pieces of `Λ` that exclude one another pairwise,
  `Ξ Λ = Ξ (Λ \ B) + ∑ γ ∈ B, z γ Ξ (Λ without the pieces that γ excludes)`.
* `hcZ K T`: the sum, over the families of pairwise disjoint subsets of `T` of at least two
  blocks, of the products of the activities `K`. `hcZ_empty`, `hcZ_rec`: its value at the empty
  set and its recursion at every block; `eq_hcZ_of_rec`: every function with that value and that
  recursion is `hcZ K`.
* `sum_abs_conn_mul_pow_le`: for `ζ ∅ = 1`, the recursion at every block, `lam ≥ 1`, `am ≥ 0` and
  `∑ X ∋ b, |X| ≥ 2, |K X| lam ^ (|X| - 1) exp (am |X|) ≤ am` at every block:
  `∑ X ⊆ S, b ∈ X, |conn ζ X| lam ^ |X| ≤ lam am` for every block `b` of every `S`.
* `partFn_connected_expansion`: for the coupled blocks of a Gaussian weight,
  `log (partFn T) = ∑ b ∈ T, log (partFn {b}) + ∑ X ⊆ T, conn (partRatio) X`, with the same bound
  on the sums of the connected coefficients through one block.
-/

set_option autoImplicit false

namespace Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D

open scoped BigOperators
open Aperanton.RemainingPillarsProved4D (polymerZ closedNbr polymerZ_empty
  polymerZ_deletion_contraction)
open Aperanton.MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
open Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D
open Aperanton.GaussianClusterActivityFromAnyBlockAndThePinnedSum4D
open Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D

noncomputable section

/-! ## Section 1. A set of pieces that exclude one another pairwise -/

/-- **The pieces of a set that exclude one another pairwise are taken out together.** -/
theorem polymerZ_clique_removal {Γ : Type*} [DecidableEq Γ] (incompat : Γ → Γ → Prop)
    [DecidableRel incompat] (hsym : ∀ x y, incompat x y → incompat y x)
    (hrefl : ∀ x, incompat x x) (z : Γ → ℂ) :
    ∀ (B Λ : Finset Γ), B ⊆ Λ → (∀ x ∈ B, ∀ y ∈ B, incompat x y) →
      polymerZ incompat z Λ = polymerZ incompat z (Λ \ B) +
        ∑ γ ∈ B, z γ * polymerZ incompat z (Λ \ closedNbr incompat γ Λ) := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro Λ _ _
    rw [Finset.sdiff_empty, Finset.sum_empty, add_zero]
  | insert γ B hγ ih =>
    intro Λ hsub hcl
    have hγΛ : γ ∈ Λ := hsub (Finset.mem_insert_self γ B)
    have hBΛ : B ⊆ Λ.erase γ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hγ (h ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
    have hcl' : ∀ x ∈ B, ∀ y ∈ B, incompat x y := fun x hx y hy ↦
      hcl x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have h1 := polymerZ_deletion_contraction incompat hsym hrefl z hγΛ
    have h2 := ih (Λ.erase γ) hBΛ hcl'
    have e1 : Λ.erase γ \ B = Λ \ insert γ B := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    have e2 : ∀ γ' ∈ B,
        z γ' * polymerZ incompat z (Λ.erase γ \ closedNbr incompat γ' (Λ.erase γ)) =
          z γ' * polymerZ incompat z (Λ \ closedNbr incompat γ' Λ) := by
      intro γ' hγ'
      have hinc : incompat γ' γ :=
        hcl γ' (Finset.mem_insert_of_mem hγ') γ (Finset.mem_insert_self γ B)
      have e3 : Λ.erase γ \ closedNbr incompat γ' (Λ.erase γ) =
          Λ \ closedNbr incompat γ' Λ := by
        ext x
        simp only [closedNbr, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hne, hx⟩, hnot⟩
          exact ⟨hx, fun hh ↦ hnot ⟨⟨hne, hx⟩, hh.2⟩⟩
        · rintro ⟨hx, hnot⟩
          have hne : x ≠ γ := fun hh ↦ hnot ⟨hx, by rw [hh]; exact hinc⟩
          exact ⟨⟨hne, hx⟩, fun hh ↦ hnot ⟨hx, hh.2⟩⟩
      rw [e3]
    rw [h1, h2, e1, Finset.sum_congr rfl e2, Finset.sum_insert hγ]
    ring

/-! ## Section 2. The gas of clusters of blocks -/

section Gas

variable {V : Type*} [DecidableEq V]

/-- Two sets of blocks exclude one another when they are equal or meet. -/
def blockIncompat (X Y : Finset V) : Prop := X = Y ∨ ¬ Disjoint X Y

instance blockIncompat_decidableRel : DecidableRel (blockIncompat (V := V)) := fun X Y ↦ by
  unfold blockIncompat
  infer_instance

omit [DecidableEq V] in
theorem blockIncompat_symm (X Y : Finset V) (h : blockIncompat X Y) : blockIncompat Y X := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr fun hd ↦ h hd.symm

omit [DecidableEq V] in
theorem blockIncompat_refl (X : Finset V) : blockIncompat X X := Or.inl rfl

/-- The clusters inside `T`: its subsets of at least two blocks. -/
def clustersIn (T : Finset V) : Finset (Finset V) := T.powerset.filter (fun X ↦ 2 ≤ X.card)

omit [DecidableEq V] in
theorem mem_clustersIn {T X : Finset V} : X ∈ clustersIn T ↔ X ⊆ T ∧ 2 ≤ X.card := by
  unfold clustersIn
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem mem_closedNbr_blockIncompat {X Y : Finset V} {Λ : Finset (Finset V)} :
    Y ∈ closedNbr blockIncompat X Λ ↔ Y ∈ Λ ∧ (X = Y ∨ ¬ Disjoint X Y) := by
  unfold closedNbr
  rw [Finset.mem_filter]
  rfl

/-- **The recursion of the gas at a block.** For complex activities `z`. -/
theorem polymerZ_clustersIn_rec (z : Finset V → ℂ) (T : Finset V) (b : V) :
    polymerZ blockIncompat z (clustersIn T) =
      polymerZ blockIncompat z (clustersIn (T.erase b)) +
        ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
          z X * polymerZ blockIncompat z (clustersIn (T \ X)) := by
  have hsub : T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) ⊆ clustersIn T := by
    intro X hX
    obtain ⟨hXT, -, hX2⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨hXT, hX2⟩
  have hcl : ∀ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
      ∀ Y ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), blockIncompat X Y := by
    intro X hX Y hY
    exact Or.inr (Finset.not_disjoint_iff.mpr
      ⟨b, (Finset.mem_filter.mp hX).2.1, (Finset.mem_filter.mp hY).2.1⟩)
  have h1 := polymerZ_clique_removal blockIncompat blockIncompat_symm blockIncompat_refl z
    (T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card)) (clustersIn T) hsub hcl
  have e1 : clustersIn T \ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) =
      clustersIn (T.erase b) := by
    ext Y
    simp only [clustersIn, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_erase]
    tauto
  have e2 : ∀ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
      z X * polymerZ blockIncompat z (clustersIn T \ closedNbr blockIncompat X (clustersIn T)) =
        z X * polymerZ blockIncompat z (clustersIn (T \ X)) := by
    intro X hX
    have hbX : b ∈ X := (Finset.mem_filter.mp hX).2.1
    have e3 : clustersIn T \ closedNbr blockIncompat X (clustersIn T) = clustersIn (T \ X) := by
      ext Y
      rw [Finset.mem_sdiff, mem_closedNbr_blockIncompat, mem_clustersIn, mem_clustersIn,
        Finset.subset_sdiff]
      constructor
      · rintro ⟨⟨hYT, hY2⟩, hnot⟩
        refine ⟨⟨hYT, ?_⟩, hY2⟩
        by_contra hd
        exact hnot ⟨⟨hYT, hY2⟩, Or.inr fun hd' ↦ hd hd'.symm⟩
      · rintro ⟨⟨hYT, hd⟩, hY2⟩
        refine ⟨⟨hYT, hY2⟩, ?_⟩
        rintro ⟨-, hXY | hnd⟩
        · have hbY : b ∈ Y := hXY ▸ hbX
          exact Finset.disjoint_left.mp hd hbY hbX
        · exact hnd hd.symm
    rw [e3]
  rw [h1, e1, Finset.sum_congr rfl e2]

/-- The partition function of the gas of clusters with the real activities `K`: the sum, over
    the families of pairwise disjoint subsets of `T` of at least two blocks, of the products of
    the activities. -/
def hcZ (K : Finset V → ℝ) (T : Finset V) : ℝ :=
  (polymerZ blockIncompat (fun X ↦ ((K X : ℝ) : ℂ)) (clustersIn T)).re

theorem hcZ_empty (K : Finset V → ℝ) : hcZ K ∅ = 1 := by
  have e : clustersIn (∅ : Finset V) = ∅ := by
    ext X
    simp only [clustersIn, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
      Finset.notMem_empty, iff_false, not_and]
    intro hX
    rw [hX, Finset.card_empty]
    omega
  unfold hcZ
  rw [e, polymerZ_empty, Complex.one_re]

/-- **The recursion of the gas of clusters at every block.** -/
theorem hcZ_rec (K : Finset V → ℝ) (T : Finset V) (b : V) :
    hcZ K T = hcZ K (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * hcZ K (T \ X) := by
  unfold hcZ
  rw [polymerZ_clustersIn_rec _ T b, Complex.add_re, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun X _ ↦ Complex.re_ofReal_mul _ _

/-- **Every function with the value `1` at the empty set and the recursion at every block is
    the gas of clusters.** -/
theorem eq_hcZ_of_rec {ζ K : Finset V → ℝ} (h0 : ζ ∅ = 1)
    (hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X)) :
    ∀ T : Finset V, ζ T = hcZ K T := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with hT | ⟨b, hb⟩
    · rw [hT, h0, hcZ_empty]
    · rw [hrec T b hb, hcZ_rec K T b, ih (T.erase b) (Finset.erase_ssubset hb)]
      congr 1
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      obtain ⟨hXT, hbX, -⟩ := Finset.mem_filter.mp hX
      have hss : T \ X ⊂ T :=
        Finset.sdiff_ssubset (Finset.mem_powerset.mp hXT) ⟨b, hbX⟩
      rw [ih (T \ X) hss]

end Gas

/-! ## Section 3. The connected expansion with its bound -/

section Bound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **THE SUM OF THE CONNECTED COEFFICIENTS THROUGH ONE BLOCK, FROM THE ACTIVITIES ALONE.** Let
    `ζ ∅ = 1`, let `ζ` satisfy the recursion at every block with the activities `K`, let
    `lam ≥ 1`, `am ≥ 0`, and let `∑ X ∋ b, |X| ≥ 2, |K X| lam ^ (|X| - 1) exp (am |X|) ≤ am` at
    every block `b`. Then for every set `S` and every block `b` of `S`:
    `∑ X ⊆ S, b ∈ X, |conn ζ X| lam ^ |X| ≤ lam am`. -/
theorem sum_abs_conn_mul_pow_le {ζ K : Finset V → ℝ} {lam am : ℝ} (hl : 1 ≤ lam)
    (ham : 0 ≤ am) (h0 : ζ ∅ = 1)
    (hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X))
    (hpin : ∀ b : V, ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |K X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ)) ≤ am)
    {S : Finset V} {b : V} (hb : b ∈ S) :
    ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X), |conn ζ X| * lam ^ X.card ≤ lam * am := by
  have hl0 : 0 ≤ lam := zero_le_one.trans hl
  have hκ0 : ∀ X : Finset V, 0 ≤ |K X| * lam ^ (X.card - 1) := fun X ↦
    mul_nonneg (abs_nonneg _) (pow_nonneg hl0 _)
  have hm : PinnedRec (hcZ fun X ↦ -(|K X| * lam ^ (X.card - 1)))
      (fun X ↦ -(|K X| * lam ^ (X.card - 1))) am := by
    refine ⟨ham, hcZ_empty _, fun T b _ ↦ hcZ_rec _ T b, fun b ↦ ?_⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) (hpin b)
    show |-(|K X| * lam ^ (X.card - 1))| * Real.exp (am * (X.card : ℝ)) =
      |K X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))
    rw [abs_neg, abs_of_nonneg (hκ0 X)]
  have h : PinnedRec ζ K am := by
    refine ⟨ham, h0, hrec, fun b ↦ ?_⟩
    refine le_trans (Finset.sum_le_sum fun X _ ↦ ?_) (hpin b)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hl)) (Real.exp_pos _).le
  have hK : ∀ X : Finset V,
      |K X| * lam ^ (X.card - 1) ≤ -(-(|K X| * lam ^ (X.card - 1))) := fun X ↦ by
    rw [neg_neg]
  exact sum_abs_conn_le hl h hm hK hb

/-- **The sets of at least `n` blocks.** With the hypotheses of `sum_abs_conn_mul_pow_le`: the
    sum of the absolute values of the connected coefficients of the subsets of `S` of at least
    `n` blocks through a block `b` of `S` is at most `lam am / lam ^ n`. -/
theorem sum_abs_conn_card_ge_le {ζ K : Finset V → ℝ} {lam am : ℝ} (hl : 1 ≤ lam)
    (ham : 0 ≤ am) (h0 : ζ ∅ = 1)
    (hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X))
    (hpin : ∀ b : V, ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |K X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ)) ≤ am)
    {S : Finset V} {b : V} (hb : b ∈ S) (n : ℕ) :
    ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X ∧ n ≤ X.card), |conn ζ X| ≤
      lam * am / lam ^ n := by
  have hlam : 0 < lam := zero_lt_one.trans_le hl
  have hmain := sum_abs_conn_mul_pow_le hl ham h0 hrec hpin hb
  have hsub : S.powerset.filter (fun X ↦ b ∈ X ∧ n ≤ X.card) ⊆
      S.powerset.filter (fun X ↦ b ∈ X) := fun X hX ↦ by
    obtain ⟨hXS, hbX, -⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨hXS, hbX⟩
  rw [le_div_iff₀ (pow_pos hlam n), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun X hX ↦ ?_)
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun X _ _ ↦
      mul_nonneg (abs_nonneg _) (pow_nonneg hlam.le _)).trans hmain)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Finset.mem_filter.mp hX).2.2)
    (abs_nonneg _)

end Bound

/-! ## Section 4. The coupled blocks of a Gaussian weight -/

section Gaussian

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V] [Finite V]

/-- **THE CONNECTED EXPANSION OF THE LOGARITHM OF THE PARTITION FUNCTION OF THE COUPLED BLOCKS.**
    With the hypotheses of `kpMajorant_kpAct_le` at the exponent `am + log lam`, `lam ≥ 1`, and
    its bound at most `am`: the logarithm of the partition function of every set `T` of blocks
    is the sum of the logarithms of the partition functions of its blocks plus the sum of the
    connected coefficients of the ratio over the subsets of `T`; and the sum of the absolute
    values of the connected coefficients of the subsets of `S` through a block `b` of `S`, with
    the weight `lam ^ |X|`, is at most `lam am`. -/
theorem partFn_connected_expansion (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    {H : Matrix I I ℝ} (hH : Adm c Λ H) {μ D z : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hz : 0 < z)
    (hZ : ∀ b, z ≤ partFn blk g H {b}) {lam am : ℝ} (hl : 1 ≤ lam) (ham : 0 ≤ am)
    (hrow : ∀ b : V, ∑ u ∈ coords blk {b}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : Real.exp (am + Real.log lam) / z * (4 / c) * D ≤ μ)
    (hpin : ∀ b : V, Real.exp (am + Real.log lam) / z *
      (Bg b * (Real.exp (am + Real.log lam) / z * (4 / c) * D / μ) *
        (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) ≤ am) :
    (∀ T : Finset V, Real.log (partFn blk g H T) =
        ∑ b ∈ T, Real.log (partFn blk g H {b}) +
          ∑ X ∈ T.powerset, conn (partRatio blk g H) X) ∧
      (∀ (S : Finset V) (b : V), b ∈ S →
        ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X),
          |conn (partRatio blk g H) X| * lam ^ X.card ≤ lam * am) ∧
      ∀ (S : Finset V) (b : V) (n : ℕ), b ∈ S →
        ∑ X ∈ S.powerset.filter (fun X ↦ b ∈ X ∧ n ≤ X.card),
          |conn (partRatio blk g H) X| ≤ lam * am / lam ^ n := by
  have : Fintype V := Fintype.ofFinite V
  have hlam : 0 < lam := zero_lt_one.trans_le hl
  have hlog : 0 ≤ Real.log lam := Real.log_nonneg hl
  have hpos : ∀ b : V, 0 < partFn blk g H {b} := fun b ↦ hz.trans_le (hZ b)
  have ha' : 0 ≤ am + Real.log lam := add_nonneg ham hlog
  have hpin' : ∀ b : V, Real.exp (am + Real.log lam) / z *
      (Bg b * (Real.exp (am + Real.log lam) / z * (4 / c) * D / μ) *
        (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) ≤ am + Real.log lam :=
    fun b ↦ (hpin b).trans (le_add_of_nonneg_right hlog)
  have h0 : partRatio blk g H ∅ = 1 := by
    unfold partRatio
    rw [partFn_empty, Finset.prod_empty, div_one]
  have hpinK : ∀ b : V, ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X), |kpAct blk g H X| * lam ^ (X.card - 1) *
        Real.exp (am * (X.card : ℝ)) ≤ am := by
    intro b
    refine le_trans (Finset.sum_le_sum fun X _ ↦ ?_)
      ((pinned_sum_kpAct_le blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hz hZ (am + Real.log lam)
        hrow hsmall b).trans (hpin b))
    have hexp : Real.exp ((am + Real.log lam) * (X.card : ℝ)) =
        Real.exp (am * (X.card : ℝ)) * lam ^ X.card := by
      rw [add_mul, Real.exp_add, mul_comm (Real.log lam) (X.card : ℝ), Real.exp_nat_mul,
        Real.exp_log hlam]
    have hpw : lam ^ (X.card - 1) ≤ lam ^ X.card := pow_le_pow_right₀ hl (Nat.sub_le _ _)
    rw [hexp]
    calc |kpAct blk g H X| * lam ^ (X.card - 1) * Real.exp (am * (X.card : ℝ))
        = |kpAct blk g H X| * (Real.exp (am * (X.card : ℝ)) * lam ^ (X.card - 1)) := by ring
      _ ≤ |kpAct blk g H X| * (Real.exp (am * (X.card : ℝ)) * lam ^ X.card) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le) (abs_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · intro T
    have hT := (partFn_pos_and_exp_bounds blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hz hZ ha'
      hrow hsmall hpin' T).1
    have hP : (0 : ℝ) < ∏ b ∈ T, partFn blk g H {b} := Finset.prod_pos fun b _ ↦ hpos b
    rw [sum_conn_powerset]
    unfold partRatio
    rw [Real.log_div hT.ne' hP.ne', Real.log_prod fun b _ ↦ (hpos b).ne']
    ring
  · intro S b hb
    exact sum_abs_conn_mul_pow_le hl ham h0
      (fun T b hb ↦ partRatio_rec blk g hg H hc hc1 hΛ hH hpos hb) hpinK hb
  · intro S b n hb
    exact sum_abs_conn_card_ge_le hl ham h0
      (fun T b hb ↦ partRatio_rec blk g hg H hc hc1 hΛ hH hpos hb) hpinK hb n

end Gaussian

end

end Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D
