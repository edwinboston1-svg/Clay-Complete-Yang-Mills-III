/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D

/-!
# The activity of a cluster of a Gaussian weight grown from any of its blocks, and the sum of
# the activities of the clusters through one block

Namespace `Aperanton.GaussianClusterActivityFromAnyBlockAndThePinnedSum4D`.

Root 1402 defines the activity `polymerAct X` of a cluster `X` as the iterated integral grown
from the least block of `X`. The module before this one bounds the sum of the activities of the
clusters grown from one block. This module proves that the activity of a cluster is the same
from whichever of its blocks it is grown, and concludes the hypothesis of the criterion of
root 1396 (`bkar_pinned_kp_depth_bound_volume_independent`): the sum, over the clusters of at
least two blocks through a given block, of the activity divided by the partition functions of
the blocks of the cluster, times `exp (a |X|)`.

## The statements
* `eq_of_sum_bkarPartitions_eq`: two functions of the sets of blocks whose sums over the
  partitions of every subset of `S` agree, agree on every nonempty subset of `S`.
* `partFn_peel_root`: for every block `r` of `T`, the partition function of `T` is the sum,
  over the clusters `X ⊆ T` that hold `r`, of the activity of `X` grown from `r` (`rootAct`)
  times the partition function of the blocks of `T` outside `X`.
* `polymerAct_eq_rootAct`: when the partition functions of the single blocks of `X` are
  positive, the activity of `X` is the activity grown from any block `r` of `X`.
* `pinned_sum_kpAct_le`: with `z` a positive lower bound of the partition functions of the
  single blocks, the row sums of the absolute values of the entries of `H` between different
  blocks at most `D`, and `(e^a / z) (4/c) D ≤ μ < 1`: for every block `b`
  `∑ X ∋ b, |X| ≥ 2, |kpAct X| exp (a |X|) ≤
    (e^a / z) Bg b ((e^a / z) (4/c) D / μ) blockC b (kg b) ((1 - μ)^{-(kg b + 1)} - 1)`.
* `kpMajorant_kpAct_le`: when the right side is at most `a` for every block, the majorant of
  root 1396 of every depth is at most `|kpAct X₀| exp (a |X₀|)`.
-/

set_option autoImplicit false

namespace Aperanton.GaussianClusterActivityFromAnyBlockAndThePinnedSum4D

open MeasureTheory Filter Topology
open scoped BigOperators
open Aperanton.BalabanMultiscaleDescent4D (quadFormMat)
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
open Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D
open Aperanton.BrydgesKennedyForestFormulaAndSmallFieldCluster4D (bkarPartitions
  bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum bkarPolymerSystem
  bkar_pinned_kp_depth_bound_volume_independent)

noncomputable section

/-! ## Section 1. A function of the sets of blocks is fixed by its sums over the partitions -/

section Partitions

variable {V : Type*} [DecidableEq V]

/-- The partitions of `S`: nonempty parts, two by two disjoint, with union `S`. -/
theorem mem_bkarPartitions {S : Finset V} {Pt : Finset (Finset V)} :
    Pt ∈ bkarPartitions S ↔ (∀ X ∈ Pt, X.Nonempty) ∧
      (∀ X ∈ Pt, ∀ Y ∈ Pt, X ≠ Y → Disjoint X Y) ∧ Pt.biUnion id = S := by
  unfold bkarPartitions
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [Finset.mem_powerset]
  intro X hX
  rw [Finset.mem_powerset]
  intro y hy
  rw [← h.2.2]
  exact Finset.mem_biUnion.mpr ⟨X, hX, hy⟩

/-- The partition of a nonempty set into one part. -/
theorem singleton_mem_bkarPartitions {S : Finset V} (hS : S.Nonempty) :
    ({S} : Finset (Finset V)) ∈ bkarPartitions S := by
  rw [mem_bkarPartitions]
  refine ⟨fun X hX ↦ ?_, fun X hX Y hY hne ↦ ?_, Finset.singleton_biUnion⟩
  · rw [Finset.mem_singleton.mp hX]
    exact hS
  · exact absurd ((Finset.mem_singleton.mp hX).trans (Finset.mem_singleton.mp hY).symm) hne

/-- A part of a partition of `S` is a subset of `S`. -/
theorem subset_of_mem_bkarPartitions {S : Finset V} {Pt : Finset (Finset V)}
    (hPt : Pt ∈ bkarPartitions S) {Y : Finset V} (hY : Y ∈ Pt) : Y ⊆ S := by
  intro y hy
  rw [← (mem_bkarPartitions.mp hPt).2.2]
  exact Finset.mem_biUnion.mpr ⟨Y, hY, hy⟩

/-- A part of a partition of `S` other than the partition into one part is a proper subset. -/
theorem ssubset_of_mem_bkarPartitions {S : Finset V} {Pt : Finset (Finset V)}
    (hPt : Pt ∈ bkarPartitions S) (hne : Pt ≠ {S}) {Y : Finset V} (hY : Y ∈ Pt) : Y ⊂ S := by
  obtain ⟨hnon, hdisj, _⟩ := mem_bkarPartitions.mp hPt
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_of_mem_bkarPartitions hPt hY, fun hYS ↦ hne ?_⟩
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hYS ▸ hY, fun Z hZ ↦ ?_⟩
  by_contra hZS
  have hZY : Z ≠ Y := fun h ↦ hZS (h.trans hYS)
  obtain ⟨z, hz⟩ := hnon Z hZ
  have hzS : z ∈ S := subset_of_mem_bkarPartitions hPt hZ hz
  exact Finset.disjoint_left.mp (hdisj Z hZ Y hY hZY) hz (hYS ▸ hzS)

/-- **A FUNCTION OF THE SETS OF BLOCKS IS FIXED BY ITS SUMS OVER THE PARTITIONS.** If the sums
    over the partitions of `T` of the products of `A` and of `A'` over the parts agree for
    every subset `T` of `S`, then `A` and `A'` agree on every nonempty subset of `S`. -/
theorem eq_of_sum_bkarPartitions_eq (A A' : Finset V → ℝ) (S : Finset V)
    (h : ∀ T, T ⊆ S → ∑ Pt ∈ bkarPartitions T, ∏ Y ∈ Pt, A Y =
      ∑ Pt ∈ bkarPartitions T, ∏ Y ∈ Pt, A' Y) :
    ∀ T, T ⊆ S → T.Nonempty → A T = A' T := by
  have key : ∀ n : ℕ, ∀ T : Finset V, T.card = n → T ⊆ S → T.Nonempty → A T = A' T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hTS hT
      have hmem := singleton_mem_bkarPartitions hT
      have hrest : ∑ Pt ∈ (bkarPartitions T).erase {T}, ∏ Y ∈ Pt, A Y =
          ∑ Pt ∈ (bkarPartitions T).erase {T}, ∏ Y ∈ Pt, A' Y :=
        Finset.sum_congr rfl fun Pt hPt ↦ Finset.prod_congr rfl fun Y hY ↦ by
          have hPt' := Finset.mem_of_mem_erase hPt
          have hss := ssubset_of_mem_bkarPartitions hPt' (Finset.ne_of_mem_erase hPt) hY
          have hlt : Y.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card hss
          exact ih Y.card hlt Y rfl (hss.subset.trans hTS)
            ((mem_bkarPartitions.mp hPt').1 Y hY)
      have h1 := h T hTS
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem, hrest,
        Finset.prod_singleton, Finset.prod_singleton] at h1
      exact add_right_cancel h1
  exact fun T hTS hT ↦ key T.card T rfl hTS hT

end Partitions

/-! ## Section 2. The activity with no block to join, and the sum over the nonempty sets -/

section Nonempty

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [DecidableEq V]

/-- The activity with no block to join is the value at which the expansion stops. -/
theorem act_empty (blk : I → V) (g : V → (I → ℝ) → ℝ) (n : ℕ) (X : Finset V)
    (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) : act blk g n X F K ∅ = stopVal blk X F K := by
  cases n with
  | zero => exact act_zero blk g X F K ∅
  | succ n => exact act_succ_empty blk g n X F K

/-- **The sum of the activities of the clusters of at least two blocks grown from one
    block.** With the hypotheses of `sum_pow_card_mul_abs_act_root_le`: the sum over the
    nonempty sets `Y` of blocks of `W`. -/
theorem sum_nonempty_pow_card_mul_abs_act_root_le (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    {H : Matrix I I ℝ} (hH : Adm c Λ H) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : x * (4 / c) * D ≤ μ) (b₀ : V) {W : Finset V} (hb₀ : b₀ ∉ W) {n : ℕ}
    (hn : W.card ≤ n) :
    ∑ Y ∈ W.powerset.erase ∅, x ^ Y.card * |act blk g n {b₀} (g b₀) H Y| ≤
      Bg b₀ * (x * (4 / c) * D / μ) *
        (blockC blk c b₀ (kg b₀) * (((1 - μ)⁻¹) ^ (kg b₀ + 1) - 1)) := by
  have h := sum_pow_card_mul_abs_act_root_le blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hx hrow
    hsmall b₀ hb₀ hn
  have e1 : stopVal blk {b₀} (g b₀) H = partFn blk g H {b₀} := by
    unfold stopVal partFn
    simp only [Finset.prod_singleton]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset W), Finset.card_empty, pow_zero,
    one_mul, act_empty, e1] at h
  linarith

end Nonempty

/-! ## Section 3. The activity of a cluster grown from any of its blocks -/

section Rooted

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V] [Fintype V]

/-- The activity of the cluster `X` grown from its block `r`. -/
def rootAct (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) (r : V)
    (X : Finset V) : ℝ :=
  act blk g (Fintype.card V) {r} (g r) H (X.erase r)

/-- **THE PARTITION FUNCTION FROM ANY OF ITS BLOCKS.** For a set `T` of blocks and a block `r`
    of `T`: the partition function of `T` is the sum, over the clusters `X ⊆ T` that hold `r`,
    of the activity of `X` grown from `r` times the partition function of the blocks of `T`
    outside `X`. -/
theorem partFn_peel_root (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (hH : Adm c Λ H)
    {T : Finset V} {r : V} (hr : r ∈ T) :
    partFn blk g H T =
      ∑ X ∈ T.powerset.filter (fun X ↦ r ∈ X),
        rootAct blk g H r X * partFn blk g H (T \ X) := by
  have hdisj : Disjoint ({r} : Finset V) (T.erase r) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase r T)
  have hs1 : ∀ i j, blk i ∉ ({r} : Finset V) → blk j ∉ ({r} : Finset V) →
      pinchId (coords blk T) H i j = pinchId (coords blk (T.erase r)) H i j :=
    fun i j hi hj ↦ pinchId_coords_erase blk H (fun h ↦ hi (Finset.mem_singleton.mpr h))
      (fun h ↦ hj (Finset.mem_singleton.mpr h))
  have hs2 : ∀ i j, blk i ∈ ({r} : Finset V) → blk j ∉ ({r} : Finset V) →
      blk j ∉ T.erase r → pinchId (coords blk T) H i j = 0 := by
    intro i j hi hj hjR
    have hiv : blk i = r := Finset.mem_singleton.mp hi
    have hjv : blk j ≠ r := fun h ↦ hj (Finset.mem_singleton.mpr h)
    have hjT : blk j ∉ T := fun h ↦ hjR (Finset.mem_erase.mpr ⟨hjv, h⟩)
    have hij : i ≠ j := fun h ↦ hjv (h ▸ hiv)
    rw [pinchId_out _ H (fun h ↦ hjT (mem_coords.mp h.2)), Matrix.one_apply_ne hij]
  have hPI := peeling_identity blk g hg H hc hc1 hΛ (Fintype.card V) {r} (T.erase r)
    (g r) (pinchId (coords blk T) H) (Finset.card_le_univ _) hdisj (hg.poly r)
    (hg.dep r) (adm_pinchId hH hc1 hΛ _) hs1 hs2
  have hL : partFn blk g H T =
      (∫ v : I → ℝ, g r v * (∏ b ∈ T.erase r, g b v) *
        Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk T) H) v)) / gaussNorm I := by
    unfold partFn
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change (∏ b ∈ T, g b v) * Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk T) H) v) =
      g r v * (∏ b ∈ T.erase r, g b v) *
        Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk T) H) v)
    rw [Finset.mul_prod_erase T (fun b ↦ g b v) hr]
  rw [hL, hPI, sum_powerset_erase_eq T hr fun Y ↦
    act blk g (Fintype.card V) {r} (g r) (pinchId (coords blk T) H) Y *
      partFn blk g H ((T.erase r) \ Y)]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hXT : X ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  have hrX : r ∈ X := (Finset.mem_filter.mp hX).2
  have hsub : ∀ y, y ∈ ({r} : Finset V) ∪ X.erase r → y ∈ X := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · rw [Finset.mem_singleton.mp h]
      exact hrX
    · exact Finset.mem_of_mem_erase h
  have hact : rootAct blk g H r X =
      act blk g (Fintype.card V) {r} (g r) (pinchId (coords blk T) H) (X.erase r) := by
    unfold rootAct
    refine (act_congr_matrix blk g _ _ _ _ _ _ fun i j hi hj ↦ ?_).symm
    rw [pinchId_in _ H (mem_coords.mpr (hXT (hsub _ hi))) (mem_coords.mpr (hXT (hsub _ hj)))]
  rw [hact, erase_sdiff_erase_of_mem T hrX]

/-- The activity of a single block grown from itself is its partition function. -/
theorem rootAct_singleton (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) (b : V) :
    rootAct blk g H b {b} = partFn blk g H {b} := by
  unfold rootAct
  rw [Finset.erase_singleton, act_empty]
  unfold stopVal partFn
  simp only [Finset.prod_singleton]

/-- **THE ACTIVITY OF A CLUSTER DOES NOT DEPEND ON THE BLOCK IT IS GROWN FROM.** Let the
    partition functions of the single blocks of `X` be positive. Then for every block `r` of
    `X` the activity of `X`, grown from the least block of `X`, is the activity of `X` grown
    from `r`. -/
theorem polymerAct_eq_rootAct (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (hH : Adm c Λ H)
    {X : Finset V} (hpos : ∀ b ∈ X, 0 < partFn blk g H {b}) {r : V} (hr : r ∈ X) :
    polymerAct blk g H X = rootAct blk g H r X := by
  obtain ⟨A', hA'⟩ : ∃ A' : Finset V → ℝ, ∀ Y, A' Y =
      if r ∈ Y then rootAct blk g H r Y else polymerAct blk g H Y := ⟨_, fun _ ↦ rfl⟩
  have hA'in : ∀ Y, r ∈ Y → A' Y = rootAct blk g H r Y := fun Y h ↦ by
    rw [hA', ite_eq_left h]
  have hA'out : ∀ Y, r ∉ Y → A' Y = polymerAct blk g H Y := fun Y h ↦ by
    rw [hA', ite_eq_right h]
  have hsum : ∀ T, T ⊆ X → ∑ Pt ∈ bkarPartitions T, ∏ Y ∈ Pt, polymerAct blk g H Y =
      ∑ Pt ∈ bkarPartitions T, ∏ Y ∈ Pt, A' Y := by
    intro T hT
    have hposT : ∀ b ∈ T, 0 < partFn blk g H {b} := fun b hb ↦ hpos b (hT hb)
    have h1 := (partFn_cluster_expansion blk g hg H hc hc1 hΛ hH T hposT).1
    have hpeel' : ∀ T' : Finset V, T' ⊆ T → T'.Nonempty → ∃ v₀ ∈ T',
        partFn blk g H T' = ∑ Y ∈ T'.powerset.filter (fun Y ↦ v₀ ∈ Y),
          A' Y * partFn blk g H (T' \ Y) := by
      intro T' _ hT'
      by_cases hrT : r ∈ T'
      · refine ⟨r, hrT, ?_⟩
        rw [partFn_peel_root blk g hg H hc hc1 hΛ hH hrT]
        exact Finset.sum_congr rfl fun Y hY ↦ by rw [hA'in Y (Finset.mem_filter.mp hY).2]
      · refine ⟨T'.min' hT', Finset.min'_mem T' hT', ?_⟩
        rw [partFn_peel_at blk g hg H hc hc1 hΛ hH (Finset.min'_mem T' hT')
          fun y hy ↦ Finset.min'_le T' y hy]
        exact Finset.sum_congr rfl fun Y hY ↦ by
          rw [hA'out Y fun h ↦ hrT (Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1 h)]
    have hsingle' : ∀ b ∈ T, A' {b} = partFn blk g H {b} := by
      intro b _
      by_cases hrb : r ∈ ({b} : Finset V)
      · rw [hA'in _ hrb, Finset.mem_singleton.mp hrb]
        exact rootAct_singleton blk g H b
      · rw [hA'out _ hrb]
        exact polymerAct_singleton blk g hg H hc hc1 hΛ hH b
    have h2 := (bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum (partFn blk g H) A'
      (fun b ↦ partFn blk g H {b}) T (partFn_empty blk g H) hpeel' hsingle' hposT).1
    exact h1.symm.trans h2
  have hU := eq_of_sum_bkarPartitions_eq (polymerAct blk g H) A' X hsum X Finset.Subset.rfl
    ⟨r, hr⟩
  rw [hU, hA'in X hr]

/-! ## Section 4. The sum of the activities of the clusters through one block -/

/-- The activity of a cluster divided by the partition functions of its blocks. -/
def kpAct (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) (X : Finset V) : ℝ :=
  polymerAct blk g H X / ∏ b ∈ X, partFn blk g H {b}

/-- **THE SUM OF THE ACTIVITIES OF THE CLUSTERS THROUGH ONE BLOCK.** Let the factors of the
    blocks satisfy `|g b v| ≤ Bg b (1 + ‖v_b‖²) ^ (kg b)`, let `H` be an admitted matrix, let
    `z > 0` be a lower bound of the partition functions of the single blocks, let the row sums
    of the absolute values of the entries of `H` between different blocks, with the weights
    `linkWt`, be at most `D`, and let `(e^a / z) (4/c) D ≤ μ < 1`. Then for every block `b`
    the sum, over the clusters `X` of at least two blocks that hold `b`, of the absolute value
    of the activity of `X` divided by the partition functions of its blocks, times
    `exp (a |X|)`, is at most
    `(e^a / z) Bg b ((e^a / z) (4/c) D / μ) blockC b (kg b) ((1 - μ)^{-(kg b + 1)} - 1)`.
    The bound holds no count of the blocks. -/
theorem pinned_sum_kpAct_le (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (Bg : V → ℝ) (kg : V → ℕ)
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) {H : Matrix I I ℝ}
    (hH : Adm c Λ H) {μ D z : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hz : 0 < z)
    (hZ : ∀ b, z ≤ partFn blk g H {b}) (a : ℝ)
    (hrow : ∀ b : V, ∑ u ∈ coords blk {b}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : Real.exp a / z * (4 / c) * D ≤ μ) (b : V) :
    ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |kpAct blk g H X| * Real.exp (a * (X.card : ℝ)) ≤
      Real.exp a / z * (Bg b * (Real.exp a / z * (4 / c) * D / μ) *
        (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) := by
  have hx : 0 < Real.exp a / z := div_pos (Real.exp_pos a) hz
  have hpos : ∀ b' : V, 0 < partFn blk g H {b'} := fun b' ↦ hz.trans_le (hZ b')
  obtain ⟨f, hf⟩ : ∃ f : Finset V → ℝ, ∀ Y, f Y = (Real.exp a / z) ^ Y.card *
      |act blk g (Fintype.card V) {b} (g b) H Y| := ⟨_, fun _ ↦ rfl⟩
  have hf0 : ∀ Y, 0 ≤ f Y := fun Y ↦ by
    rw [hf]
    exact mul_nonneg (pow_nonneg hx.le _) (abs_nonneg _)
  have hterm : ∀ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
      |kpAct blk g H X| * Real.exp (a * (X.card : ℝ)) ≤
        Real.exp a / z * f (X.erase b) := by
    intro X hX
    have hbX : b ∈ X := (Finset.mem_filter.mp hX).2.2
    have hroot : polymerAct blk g H X =
        act blk g (Fintype.card V) {b} (g b) H (X.erase b) :=
      polymerAct_eq_rootAct blk g hg H hc hc1 hΛ hH (fun b' _ ↦ hpos b') hbX
    have hP : (0 : ℝ) < ∏ b' ∈ X, partFn blk g H {b'} := Finset.prod_pos fun b' _ ↦ hpos b'
    have hzP : z ^ X.card ≤ ∏ b' ∈ X, partFn blk g H {b'} := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hz.le) fun b' _ ↦ hZ b'
    have hzn : (0 : ℝ) < z ^ X.card := pow_pos hz _
    have hexp : Real.exp (a * (X.card : ℝ)) = Real.exp a ^ X.card := by
      rw [mul_comm, Real.exp_nat_mul]
    have hcard : X.card = (X.erase b).card + 1 := (Finset.card_erase_add_one hbX).symm
    unfold kpAct
    rw [abs_div, abs_of_pos hP, hroot, hexp, hf]
    calc |act blk g (Fintype.card V) {b} (g b) H (X.erase b)| /
          (∏ b' ∈ X, partFn blk g H {b'}) * Real.exp a ^ X.card
        ≤ |act blk g (Fintype.card V) {b} (g b) H (X.erase b)| / z ^ X.card *
            Real.exp a ^ X.card :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) hzn hzP)
            (pow_nonneg (Real.exp_pos a).le _)
      _ = Real.exp a / z * ((Real.exp a / z) ^ (X.erase b).card *
            |act blk g (Fintype.card V) {b} (g b) H (X.erase b)|) := by
          rw [hcard]
          ring
  have hinj : Set.InjOn (fun X : Finset V ↦ X.erase b)
      ↑((Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X)) := by
    intro X hX X' hX' h
    have hbX : b ∈ X := (Finset.mem_filter.mp (Finset.mem_coe.mp hX)).2.2
    have hbX' : b ∈ X' := (Finset.mem_filter.mp (Finset.mem_coe.mp hX')).2.2
    calc X = insert b (X.erase b) := (Finset.insert_erase hbX).symm
      _ = insert b (X'.erase b) := congrArg (insert b) h
      _ = X' := Finset.insert_erase hbX'
  have himg : ((Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X)).image (fun X ↦ X.erase b) ⊆
      ((Finset.univ : Finset V).erase b).powerset.erase ∅ := by
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨_, hX2, hbX⟩ := Finset.mem_filter.mp hX
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_,
      Finset.mem_powerset.mpr (Finset.erase_subset_erase b (Finset.subset_univ X))⟩
    have h1 : (X.erase b).card = 0 := by rw [h0, Finset.card_empty]
    have h2 := Finset.card_erase_add_one hbX
    omega
  have hsumle : ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X), f (X.erase b) ≤
      ∑ Y ∈ ((Finset.univ : Finset V).erase b).powerset.erase ∅, f Y := by
    rw [← Finset.sum_image (f := f) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun Y _ _ ↦ hf0 Y
  have hB := sum_nonempty_pow_card_mul_abs_act_root_le blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1
    hx.le hrow hsmall b (Finset.notMem_erase b Finset.univ)
    (Finset.card_le_univ ((Finset.univ : Finset V).erase b))
  calc ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |kpAct blk g H X| * Real.exp (a * (X.card : ℝ))
      ≤ ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
          Real.exp a / z * f (X.erase b) := Finset.sum_le_sum hterm
    _ = Real.exp a / z * ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
          (fun X ↦ 2 ≤ X.card ∧ b ∈ X), f (X.erase b) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp a / z * ∑ Y ∈ ((Finset.univ : Finset V).erase b).powerset.erase ∅, f Y :=
        mul_le_mul_of_nonneg_left hsumle hx.le
    _ ≤ Real.exp a / z * (Bg b * (Real.exp a / z * (4 / c) * D / μ) *
          (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_congr rfl fun Y _ ↦ hf Y).le.trans hB) hx.le

/-- **THE MAJORANT OF THE GAS OF THE CLUSTERS.** With the hypotheses of `pinned_sum_kpAct_le`,
    `a ≥ 0`, and the bound of the sum through one block at most `a` for every block: for every
    depth `k` and every cluster `X₀` the majorant of root 1396 of the activities `kpAct` is at
    most `|kpAct X₀| exp (a |X₀|)`. -/
theorem kpMajorant_kpAct_le (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (Bg : V → ℝ) (kg : V → ℕ)
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) {H : Matrix I I ℝ}
    (hH : Adm c Λ H) {μ D z : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hz : 0 < z)
    (hZ : ∀ b, z ≤ partFn blk g H {b}) {a : ℝ} (ha : 0 ≤ a)
    (hrow : ∀ b : V, ∑ u ∈ coords blk {b}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : Real.exp a / z * (4 / c) * D ≤ μ)
    (hpin : ∀ b : V, Real.exp a / z * (Bg b * (Real.exp a / z * (4 / c) * D / μ) *
      (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) ≤ a)
    (k : ℕ) (X₀ : Finset V) :
    kpMajorant (bkarPolymerSystem ha) (fun X ↦ (kpAct blk g H X : ℂ)) k X₀ ≤
      |kpAct blk g H X₀| * Real.exp (a * (X₀.card : ℝ)) :=
  (bkar_pinned_kp_depth_bound_volume_independent (kpAct blk g H) ha fun b ↦
    (pinned_sum_kpAct_le blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hz hZ a hrow hsmall b).trans
      (hpin b)).1 k X₀

end Rooted

end

end Aperanton.GaussianClusterActivityFromAnyBlockAndThePinnedSum4D
