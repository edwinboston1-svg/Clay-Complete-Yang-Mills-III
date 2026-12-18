/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D
import Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D

/-!
# A gas of clusters on a double cover with slabs against twice the gas on its base

Namespace `Aperanton.GasOfClustersOnADoubleCoverWithSlabsAgainstTwiceTheBase4D`.

Functions of the sets of blocks of a base and of its double cover with slabs: positive, a
product over two disjoint sets with no related blocks, and equal inside every window. The
logarithm at all the blocks of the cover is twice the logarithm at all the blocks of the base
up to the connected coefficients of the sets of at least `n` blocks. For the gas of clusters
with activities that vanish at the sets that are not linked and are equal inside every window,
the bound is geometric in `n`.

## The statements
* `conn_empty`, `linked_of_conn_ne_zero`: a set at which the connected coefficient is not zero
  is linked, for a positive function that is a product over two disjoint sets with no related
  blocks.
* `exists_section_of_window`: a section of the blocks through a set inside one window.
  `conn_of_window`: the connected coefficient of a set inside one window is that of its image.
* `abs_log_cover_sub_two_mul_log_base_le`:
  `|log (ζf univ) - 2 log (ζh univ)| ≤ |Vf| εf + 2 |Vh| εh`.
* `log_cover_sub_two_mul_log_base_eq`: `log (ζf univ) - 2 log (ζh univ)` is the sum of the
  connected coefficients of `ζf` over the sets outside the windows minus twice the sum of the
  connected coefficients of `ζh` over the sets that meet every slab.
* `hcZ_congr`, `hcZ_image`, `hcZ_union_of_no_cluster_across`, `hcZ_union_of_unrelated`: the gas
  of clusters depends on the activities of the subsets, is carried by an injective map of the
  blocks, and is a product over two disjoint sets with no cluster across them.
* `abs_log_hcZ_cover_sub_two_mul_log_hcZ_base_le`: for activities that vanish at the sets that
  are not linked, are equal inside every window, and have pinned sums at most `ah`, `af` with
  the weights `lh`, `lf`:
  `|log (hcZ Kf univ) - 2 log (hcZ Kh univ)| ≤ |Vf| lf af / lf ^ n + 2 |Vh| lh ah / lh ^ n`.
-/

set_option autoImplicit false

namespace Aperanton.GasOfClustersOnADoubleCoverWithSlabsAgainstTwiceTheBase4D

open scoped BigOperators
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D
open Aperanton.ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D
open Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D

/-! ## Section 1. The linked sets of the nonzero connected coefficients -/

section Abstract

variable {V : Type*} [DecidableEq V]

/-- The connected coefficient at the empty set is the logarithm of the value there. -/
theorem conn_empty (ζ : Finset V → ℝ) : conn ζ ∅ = Real.log (ζ ∅) := by
  have h := sum_conn_powerset ζ ∅
  rw [Finset.powerset_empty, Finset.sum_singleton] at h
  exact h

/-- **A set at which the connected coefficient is not zero is linked.** For a function that is
    positive on the subsets of `X` and a product over two disjoint subsets of `X` with no
    related blocks. -/
theorem linked_of_conn_ne_zero (ζ : Finset V → ℝ) (R : V → V → Prop) {X : Finset V}
    (hpos : ∀ Y, Y ⊆ X → 0 < ζ Y)
    (hmul : ∀ Y₁ Y₂ : Finset V, Y₁ ⊆ X → Y₂ ⊆ X → Disjoint Y₁ Y₂ →
      (∀ a ∈ Y₁, ∀ b ∈ Y₂, ¬ (R a b ∨ R b a)) → ζ (Y₁ ∪ Y₂) = ζ Y₁ * ζ Y₂)
    (hne : conn ζ X ≠ 0) : Linked R X := by
  intro A hA hAne hrest
  by_contra hno
  apply hne
  refine conn_eq_zero_of_mul_split ζ (X₁ := A) (X₂ := X \ A)
    (Finset.union_sdiff_of_subset hA).symm Finset.disjoint_sdiff hAne hrest hpos ?_
  intro Y hY
  have hsplit : Y = Y ∩ A ∪ Y ∩ (X \ A) := by
    rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hA,
      Finset.inter_eq_left.mpr hY]
  have h := hmul (Y ∩ A) (Y ∩ (X \ A)) (fun x hx ↦ hY (Finset.mem_inter.mp hx).1)
    (fun x hx ↦ hY (Finset.mem_inter.mp hx).1)
    (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff))
    (fun a ha b hb hab ↦
      hno ⟨a, (Finset.mem_inter.mp ha).2, b, (Finset.mem_inter.mp hb).2, hab⟩)
  rw [← hsplit] at h
  exact h

end Abstract

/-! ## Section 2. The sets inside one window -/

section Window

variable {Vh Vf : Type*}

/-- **A section of the blocks through a set inside one window.** -/
theorem exists_section_of_window [DecidableEq Vh] [Fintype Vf] [DecidableEq Vf] {n : ℕ}
    (hn : 0 < n) {π : Vf → Vh} {τ : Vf → Vf} {σb : Vh → ZMod n} {σ : Vf → ZMod (2 * n)}
    (hcov : SlabCover n π τ σb σ) {Y : Finset Vf} (hY : Y ∈ windowSets n σ) :
    ∃ s : Vh → Vf, Function.Injective s ∧ (Y.image π).image s = Y ∧
      (∀ X : Finset Vh, (X.image s).image π = X) ∧
      ∀ X : Finset Vh, X ⊆ Y.image π → X.image s ∈ windowSets n σ := by
  obtain ⟨c, hc⟩ := mem_windowSets.mp hY
  obtain ⟨eB, hB1, -, -, hB4⟩ := exists_copyEquiv hcov.proj_tau hcov.fib hcov.sur
    (fun v ↦ InDom n c (σ v)) (fun v ↦ by
      rw [hcov.slab_tau]
      exact inDom_add_iff hn c (σ v))
  obtain ⟨s, hsdef⟩ : ∃ s : Vh → Vf, ∀ x, s x = eB (Sum.inl x) := ⟨_, fun _ ↦ rfl⟩
  have hs1 : ∀ x, π (s x) = x := fun x ↦ by rw [hsdef, hB1]
  have hs2 : ∀ v, InDom n c (σ v) → s (π v) = v := fun v hv ↦ by rw [hsdef, hB4 v hv]
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg π hxy
    rw [hs1, hs1] at h1
    exact h1
  · ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hx
      rw [hs2 v' (hc v' hv').inDom]
      exact hv'
    · intro hv
      exact ⟨π v, Finset.mem_image_of_mem π hv, hs2 v (hc v hv).inDom⟩
  · intro X
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      rw [hs1]
      exact hy
    · intro hx
      exact ⟨s x, Finset.mem_image_of_mem s hx, hs1 x⟩
  · intro X hX
    refine mem_windowSets.mpr ⟨c, fun v hv ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (hX hx)
    rw [hs2 v' (hc v' hv').inDom]
    exact hc v' hv'

/-- **The connected coefficient of a set inside one window is that of its image in the base**,
    for two functions that are equal inside every window. -/
theorem conn_of_window [DecidableEq Vh] [Fintype Vf] [DecidableEq Vf] {n : ℕ} (hn : 0 < n)
    {π : Vf → Vh} {τ : Vf → Vf} {σb : Vh → ZMod n} {σ : Vf → ZMod (2 * n)}
    (hcov : SlabCover n π τ σb σ) (ζh : Finset Vh → ℝ) (ζf : Finset Vf → ℝ)
    (hwin : ∀ Y ∈ windowSets n σ, ζf Y = ζh (Y.image π)) {Y : Finset Vf}
    (hY : Y ∈ windowSets n σ) : conn ζf Y = conn ζh (Y.image π) := by
  obtain ⟨s, hs, hYs, himg, hXw⟩ := exists_section_of_window hn hcov hY
  have h := conn_image hs ζh ζf (X := Y.image π) fun X hX ↦ by
    rw [hwin _ (hXw X hX), himg]
  rw [hYs] at h
  exact h

/-- **A FUNCTION OF THE SETS OF BLOCKS OF A DOUBLE COVER WITH SLABS AGAINST TWICE THE FUNCTION
    OF ITS BASE.** Let `ζh` and `ζf` be positive, products over two disjoint sets with no
    related blocks, and equal inside every window (`ζf Y = ζh (π Y)`), with `ζh ∅ = 1`, and let
    related blocks lie in equal or neighbouring slabs. If the sums of `|conn ζh|` and of
    `|conn ζf|` over the sets of at least `n` blocks through one block are at most `εh` and
    `εf`, then `|log (ζf univ) - 2 log (ζh univ)| ≤ |Vf| εf + 2 |Vh| εh`. -/
theorem abs_log_cover_sub_two_mul_log_base_le [Fintype Vh] [DecidableEq Vh] [Fintype Vf]
    [DecidableEq Vf] {n : ℕ} (hn : 0 < n) {π : Vf → Vh} {τ : Vf → Vf} {σb : Vh → ZMod n}
    {σ : Vf → ZMod (2 * n)} (hcov : SlabCover n π τ σb σ) (ζh : Finset Vh → ℝ)
    (ζf : Finset Vf → ℝ) {Rh : Vh → Vh → Prop} {Rf : Vf → Vf → Prop}
    (hRh : ∀ x x', Rh x x' → Near n (σb x) (σb x'))
    (hRf : ∀ v v', Rf v v' → Near (2 * n) (σ v) (σ v'))
    (hposh : ∀ T, 0 < ζh T) (hposf : ∀ T, 0 < ζf T) (h0h : ζh ∅ = 1)
    (hmulh : ∀ X₁ X₂ : Finset Vh, Disjoint X₁ X₂ →
      (∀ a ∈ X₁, ∀ b ∈ X₂, ¬ (Rh a b ∨ Rh b a)) → ζh (X₁ ∪ X₂) = ζh X₁ * ζh X₂)
    (hmulf : ∀ Y₁ Y₂ : Finset Vf, Disjoint Y₁ Y₂ →
      (∀ a ∈ Y₁, ∀ b ∈ Y₂, ¬ (Rf a b ∨ Rf b a)) → ζf (Y₁ ∪ Y₂) = ζf Y₁ * ζf Y₂)
    (hwin : ∀ Y ∈ windowSets n σ, ζf Y = ζh (Y.image π)) {εh εf : ℝ}
    (hh : ∀ b : Vh, ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
      (fun X ↦ b ∈ X ∧ n ≤ X.card), |conn ζh X| ≤ εh)
    (hf : ∀ b : Vf, ∑ Y ∈ (Finset.univ : Finset (Finset Vf)).filter
      (fun Y ↦ b ∈ Y ∧ n ≤ Y.card), |conn ζf Y| ≤ εf) :
    |Real.log (ζf Finset.univ) - 2 * Real.log (ζh Finset.univ)| ≤
      (Fintype.card Vf : ℝ) * εf + 2 * ((Fintype.card Vh : ℝ) * εh) := by
  refine abs_log_sub_two_mul_log_le ζh ζf π (windowSets n σ) (by omega : 1 ≤ n)
    (fun Y hY ↦ conn_of_window hn hcov ζh ζf hwin hY) ?_ ?_ hh hf
  · intro X
    by_cases h0 : conn ζh X = 0
    · exact Or.inl h0
    · right
      have hXne : X.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hX0
        apply h0
        rw [hX0, conn_empty, h0h, Real.log_one]
      exact hcov.card_filter_image hn hRh hXne
        (linked_of_conn_ne_zero ζh Rh (fun T _ ↦ hposh T) (fun Y₁ Y₂ _ _ ↦ hmulh Y₁ Y₂) h0)
  · intro Y hY
    by_cases h0 : conn ζf Y = 0
    · exact Or.inl h0
    · exact Or.inr (card_ge_of_linked_of_notMem_windowSets hn hRf
        (linked_of_conn_ne_zero ζf Rf (fun T _ ↦ hposf T) (fun Y₁ Y₂ _ _ ↦ hmulf Y₁ Y₂) h0)
        hY)

open Classical in
/-- **THE EXACT FORMULA.** With the same hypotheses on `ζh` and the equality inside every
    window, and no bound on the coefficients: `log (ζf univ) - 2 log (ζh univ)` is the sum of the
    connected coefficients of `ζf` over the sets outside the windows, minus twice the sum of
    the connected coefficients of `ζh` over the sets that meet every slab. -/
theorem log_cover_sub_two_mul_log_base_eq [Fintype Vh] [DecidableEq Vh] [Fintype Vf]
    [DecidableEq Vf] {n : ℕ} (hn : 0 < n) {π : Vf → Vh} {τ : Vf → Vf} {σb : Vh → ZMod n}
    {σ : Vf → ZMod (2 * n)} (hcov : SlabCover n π τ σb σ) (ζh : Finset Vh → ℝ)
    (ζf : Finset Vf → ℝ) {Rh : Vh → Vh → Prop}
    (hRh : ∀ x x', Rh x x' → Near n (σb x) (σb x')) (hposh : ∀ T, 0 < ζh T) (h0h : ζh ∅ = 1)
    (hmulh : ∀ X₁ X₂ : Finset Vh, Disjoint X₁ X₂ →
      (∀ a ∈ X₁, ∀ b ∈ X₂, ¬ (Rh a b ∨ Rh b a)) → ζh (X₁ ∪ X₂) = ζh X₁ * ζh X₂)
    (hwin : ∀ Y ∈ windowSets n σ, ζf Y = ζh (Y.image π)) :
    Real.log (ζf Finset.univ) - 2 * Real.log (ζh Finset.univ) =
      ∑ Y ∈ Finset.univ \ windowSets n σ, conn ζf Y -
        2 * ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
          (fun X ↦ ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀), conn ζh X := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset Vh))
    (fun X ↦ ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀)
    (fun X ↦ ((((windowSets n σ).filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) *
      conn ζh X)).symm
  have h1 : ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
      (fun X ↦ ¬ ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀),
      ((((windowSets n σ).filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X = 0 := by
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    rw [Finset.mem_filter] at hX
    by_cases h0 : conn ζh X = 0
    · rw [h0, mul_zero]
    · have hXne : X.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hX0
        apply h0
        rw [hX0, conn_empty, h0h, Real.log_one]
      have hlink := linked_of_conn_ne_zero ζh Rh (fun T _ ↦ hposh T)
        (fun Y₁ Y₂ _ _ ↦ hmulh Y₁ Y₂) h0
      have hmiss : ∃ c₀ : ZMod n, ∀ x ∈ X, σb x ≠ c₀ := by
        by_contra hno
        refine hX.2 fun c₀ ↦ ?_
        by_contra hc
        exact hno ⟨c₀, fun x hx e ↦ hc ⟨x, hx, e⟩⟩
      obtain ⟨c₀, hc₀⟩ := hmiss
      rw [hcov.card_filter_image_eq_two hn hRh hXne hlink hc₀]
      norm_num
  have h2 : ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
      (fun X ↦ ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀),
      ((((windowSets n σ).filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X =
      -(2 * ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
        (fun X ↦ ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀), conn ζh X) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [Finset.mem_filter] at hX
    rw [hcov.filter_image_eq_empty_of_meets_every_slab hX.2, Finset.card_empty]
    norm_num
  rw [log_sub_two_mul_log_eq ζh ζf π (windowSets n σ) fun Y hY ↦
    conn_of_window hn hcov ζh ζf hwin hY, hsplit, h1, h2, add_zero, sub_eq_add_neg]

end Window

/-! ## Section 3. The gas of clusters -/

section Gas

variable {V : Type*} [DecidableEq V]

/-- **The gas of clusters of a set depends on the activities of its subsets only.** -/
theorem hcZ_congr {K K' : Finset V → ℝ} (T : Finset V) :
    (∀ X, X ⊆ T → K X = K' X) → hcZ K T = hcZ K' T := by
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hK
    rcases T.eq_empty_or_nonempty with hT | ⟨b, hb⟩
    · rw [hT, hcZ_empty, hcZ_empty]
    · rw [hcZ_rec K T b, hcZ_rec K' T b]
      have h1 : hcZ K (T.erase b) = hcZ K' (T.erase b) :=
        ih (T.erase b) (Finset.erase_ssubset hb) fun X hX ↦
          hK X (hX.trans (Finset.erase_subset b T))
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hX
      rw [hK X hX.1, ih (T \ X) (Finset.sdiff_ssubset hX.1 ⟨b, hX.2.1⟩) fun Y hY ↦
        hK Y (hY.trans Finset.sdiff_subset)]

/-- **The gas of clusters is carried by an injective map of the blocks.** -/
theorem hcZ_image {V' : Type*} [DecidableEq V'] {s : V → V'} (hs : Function.Injective s)
    (K' : Finset V' → ℝ) (T : Finset V) :
    hcZ K' (T.image s) = hcZ (fun X ↦ K' (X.image s)) T := by
  have key := eq_hcZ_of_rec (ζ := fun T : Finset V ↦ hcZ K' (T.image s))
    (K := fun X ↦ K' (X.image s))
    (by
      show hcZ K' ((∅ : Finset V).image s) = 1
      rw [Finset.image_empty, hcZ_empty])
    (by
      intro T b _
      show hcZ K' (T.image s) = hcZ K' ((T.erase b).image s) +
        ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
          K' (X.image s) * hcZ K' ((T \ X).image s)
      have hset : (T.image s).powerset.filter (fun X' ↦ s b ∈ X' ∧ 2 ≤ X'.card) =
          (T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card)).image (fun X ↦ X.image s) := by
        ext X'
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨hsub, hb', hc⟩
          obtain ⟨X, hXT, rfl⟩ := Finset.subset_image_iff.mp hsub
          obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hb'
          have hbX : b ∈ X := by
            rw [← hs hxb]
            exact hx
          rw [Finset.card_image_of_injective X hs] at hc
          exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXT, hbX, hc⟩, rfl⟩
        · rintro ⟨X, hX, rfl⟩
          rw [Finset.mem_filter, Finset.mem_powerset] at hX
          refine ⟨Finset.image_subset_image hX.1, Finset.mem_image_of_mem s hX.2.1, ?_⟩
          rw [Finset.card_image_of_injective X hs]
          exact hX.2.2
      rw [hcZ_rec K' (T.image s) (s b), hset,
        Finset.sum_image fun X _ Y _ h ↦ Finset.image_injective hs h,
        ← Finset.image_erase hs]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun X _ ↦ ?_)
      rw [Finset.image_sdiff _ _ hs])
  exact key T

/-- **The gas of clusters of two disjoint sets with no cluster across them is the product of
    their gases.** -/
theorem hcZ_union_of_no_cluster_across (K : Finset V → ℝ) (X₁ : Finset V) :
    ∀ X₂ : Finset V, Disjoint X₁ X₂ →
      (∀ X, X ⊆ X₁ ∪ X₂ → (X ∩ X₁).Nonempty → (X ∩ X₂).Nonempty → K X = 0) →
      hcZ K (X₁ ∪ X₂) = hcZ K X₁ * hcZ K X₂ := by
  induction X₁ using Finset.strongInduction with
  | H X₁ ih =>
    intro X₂ hdisj hK
    rcases X₁.eq_empty_or_nonempty with hX₁ | ⟨b, hb⟩
    · rw [hX₁, Finset.empty_union, hcZ_empty, one_mul]
    · have hbX₂ : b ∉ X₂ := Finset.disjoint_left.mp hdisj hb
      have e1 : (X₁ ∪ X₂).erase b = X₁.erase b ∪ X₂ := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hbX₂]
      have h1 : hcZ K ((X₁ ∪ X₂).erase b) = hcZ K (X₁.erase b) * hcZ K X₂ := by
        rw [e1]
        exact ih (X₁.erase b) (Finset.erase_ssubset hb) X₂
          (Finset.disjoint_of_subset_left (Finset.erase_subset b X₁) hdisj) fun X hX k1 k2 ↦
          hK X (hX.trans (Finset.union_subset_union_left (Finset.erase_subset b X₁)))
            (k1.mono (Finset.inter_subset_inter (Finset.Subset.refl X)
              (Finset.erase_subset b X₁))) k2
      have hsub : X₁.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) ⊆
          (X₁ ∪ X₂).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) := by
        intro X hX
        rw [Finset.mem_filter, Finset.mem_powerset] at hX ⊢
        exact ⟨hX.1.trans Finset.subset_union_left, hX.2⟩
      have hvan : ∀ X ∈ (X₁ ∪ X₂).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
          X ∉ X₁.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) →
          K X * hcZ K ((X₁ ∪ X₂) \ X) = 0 := by
        intro X hX hnot
        rw [Finset.mem_filter, Finset.mem_powerset] at hX
        have hnX : ¬ X ⊆ X₁ := fun hsX ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsX, hX.2⟩)
        obtain ⟨x, hxX, hx1⟩ := Finset.not_subset.mp hnX
        have hx2 : x ∈ X₂ := by
          rcases Finset.mem_union.mp (hX.1 hxX) with k | k
          · exact absurd k hx1
          · exact k
        rw [hK X hX.1 ⟨b, Finset.mem_inter.mpr ⟨hX.2.1, hb⟩⟩
          ⟨x, Finset.mem_inter.mpr ⟨hxX, hx2⟩⟩, zero_mul]
      have h2 : ∑ X ∈ (X₁ ∪ X₂).powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
          K X * hcZ K ((X₁ ∪ X₂) \ X) =
          ∑ X ∈ X₁.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
            K X * hcZ K (X₁ \ X) * hcZ K X₂ := by
        rw [← Finset.sum_subset hsub hvan]
        refine Finset.sum_congr rfl fun X hX ↦ ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hX
        have hXd : Disjoint X₂ X := (Finset.disjoint_of_subset_left hX.1 hdisj).symm
        have e2 : (X₁ ∪ X₂) \ X = X₁ \ X ∪ X₂ := by
          rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hXd]
        rw [e2, ih (X₁ \ X) (Finset.sdiff_ssubset hX.1 ⟨b, hX.2.1⟩) X₂
          (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) fun Y hY k1 k2 ↦
          hK Y (hY.trans (Finset.union_subset_union_left Finset.sdiff_subset))
            (k1.mono (Finset.inter_subset_inter (Finset.Subset.refl Y) Finset.sdiff_subset))
            k2, mul_assoc]
      rw [hcZ_rec K (X₁ ∪ X₂) b, h1, h2, hcZ_rec K X₁ b, add_mul, Finset.sum_mul]

/-- **The gas of clusters whose activities vanish at the sets that are not linked is a product
    over two disjoint sets with no related blocks.** -/
theorem hcZ_union_of_unrelated (K : Finset V → ℝ) (R : V → V → Prop)
    (hK : ∀ X, ¬ Linked R X → K X = 0) (X₁ X₂ : Finset V) (hdisj : Disjoint X₁ X₂)
    (hunr : ∀ a ∈ X₁, ∀ b ∈ X₂, ¬ (R a b ∨ R b a)) :
    hcZ K (X₁ ∪ X₂) = hcZ K X₁ * hcZ K X₂ := by
  refine hcZ_union_of_no_cluster_across K X₁ X₂ hdisj fun X hX h1 h2 ↦ hK X fun hlink ↦ ?_
  have hrest : (X \ (X ∩ X₁)).Nonempty := by
    obtain ⟨x, hx⟩ := h2
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx.1, fun k ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp k).2 hx.2⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hlink (X ∩ X₁) Finset.inter_subset_left h1 hrest
  rw [Finset.mem_sdiff] at hb
  have hb2 : b ∈ X₂ := by
    rcases Finset.mem_union.mp (hX hb.1) with k | k
    · exact absurd (Finset.mem_inter.mpr ⟨hb.1, k⟩) hb.2
    · exact k
  exact hunr a (Finset.mem_inter.mp ha).2 b hb2 hab

end Gas

/-! ## Section 4. The gas of clusters of the cover against twice the gas of the base -/

section GasCover

variable {Vh Vf : Type*} [Fintype Vh] [DecidableEq Vh] [Fintype Vf] [DecidableEq Vf]

/-- **THE GAS OF CLUSTERS OF A DOUBLE COVER WITH SLABS AGAINST TWICE THE GAS OF ITS BASE.** Let
    `n > 0`, let related blocks lie in equal or neighbouring slabs, let the activities vanish
    at the sets that are not linked, and let the activity of a set inside one window be that of
    its image in the base. If at every block the sums of `|K X| l ^ (|X| - 1) exp (a |X|)` over
    the clusters through the block are at most `a`, with `(lh, ah)` in the base and `(lf, af)`
    in the cover, then
    `|log (hcZ Kf univ) - 2 log (hcZ Kh univ)| ≤ |Vf| lf af / lf ^ n + 2 |Vh| lh ah / lh ^ n`. -/
theorem abs_log_hcZ_cover_sub_two_mul_log_hcZ_base_le {n : ℕ} (hn : 0 < n) {π : Vf → Vh}
    {τ : Vf → Vf} {σb : Vh → ZMod n} {σ : Vf → ZMod (2 * n)} (hcov : SlabCover n π τ σb σ)
    (Kh : Finset Vh → ℝ) (Kf : Finset Vf → ℝ) {Rh : Vh → Vh → Prop} {Rf : Vf → Vf → Prop}
    (hRh : ∀ x x', Rh x x' → Near n (σb x) (σb x'))
    (hRf : ∀ v v', Rf v v' → Near (2 * n) (σ v) (σ v'))
    (hKh : ∀ X, ¬ Linked Rh X → Kh X = 0) (hKf : ∀ Y, ¬ Linked Rf Y → Kf Y = 0)
    (hKwin : ∀ Y ∈ windowSets n σ, Kf Y = Kh (Y.image π)) {lh ah lf af : ℝ} (hlh : 1 ≤ lh)
    (hah : 0 ≤ ah) (hlf : 1 ≤ lf) (haf : 0 ≤ af)
    (hpinh : ∀ b : Vh, ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |Kh X| * lh ^ (X.card - 1) * Real.exp (ah * (X.card : ℝ)) ≤ ah)
    (hpinf : ∀ b : Vf, ∑ Y ∈ (Finset.univ : Finset (Finset Vf)).filter
      (fun Y ↦ 2 ≤ Y.card ∧ b ∈ Y),
        |Kf Y| * lf ^ (Y.card - 1) * Real.exp (af * (Y.card : ℝ)) ≤ af) :
    |Real.log (hcZ Kf Finset.univ) - 2 * Real.log (hcZ Kh Finset.univ)| ≤
      (Fintype.card Vf : ℝ) * (lf * af / lf ^ n) +
        2 * ((Fintype.card Vh : ℝ) * (lh * ah / lh ^ n)) := by
  have hprh : PinnedRec (hcZ Kh) Kh ah := by
    refine ⟨hah, hcZ_empty _, fun T b _ ↦ hcZ_rec _ T b, fun b ↦ ?_⟩
    refine le_trans (Finset.sum_le_sum fun X _ ↦ ?_) (hpinh b)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hlh)) (Real.exp_pos _).le
  have hprf : PinnedRec (hcZ Kf) Kf af := by
    refine ⟨haf, hcZ_empty _, fun T b _ ↦ hcZ_rec _ T b, fun b ↦ ?_⟩
    refine le_trans (Finset.sum_le_sum fun X _ ↦ ?_) (hpinf b)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hlf)) (Real.exp_pos _).le
  refine abs_log_cover_sub_two_mul_log_base_le hn hcov (hcZ Kh) (hcZ Kf) hRh hRf hprh.pos
    hprf.pos (hcZ_empty Kh) (fun X₁ X₂ hd hu ↦ hcZ_union_of_unrelated Kh Rh hKh X₁ X₂ hd hu)
    (fun Y₁ Y₂ hd hu ↦ hcZ_union_of_unrelated Kf Rf hKf Y₁ Y₂ hd hu) ?_ (fun b ↦ ?_)
    (fun b ↦ ?_)
  · intro Y hY
    obtain ⟨s, hs, hYs, himg, hXw⟩ := exists_section_of_window hn hcov hY
    have h1 := hcZ_image hs Kf (Y.image π)
    rw [hYs] at h1
    rw [h1]
    refine hcZ_congr (Y.image π) fun X hX ↦ ?_
    show Kf (X.image s) = Kh X
    rw [hKwin _ (hXw X hX), himg]
  · have h1 := sum_abs_conn_card_ge_le hlh hah (hcZ_empty Kh) (fun T b _ ↦ hcZ_rec Kh T b)
      hpinh (Finset.mem_univ b) n
    rw [Finset.powerset_univ] at h1
    exact h1
  · have h1 := sum_abs_conn_card_ge_le hlf haf (hcZ_empty Kf) (fun T b _ ↦ hcZ_rec Kf T b)
      hpinf (Finset.mem_univ b) n
    rw [Finset.powerset_univ] at h1
    exact h1

end GasCover

end Aperanton.GasOfClustersOnADoubleCoverWithSlabsAgainstTwiceTheBase4D
