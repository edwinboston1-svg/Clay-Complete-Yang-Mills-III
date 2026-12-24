/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TimeFollowsFromSpace4D
import Aperanton.SwapDefectTraceRung4D
import Aperanton.ColdCubeVarianceRate4D
import Aperanton.UnboundedColdCouplings4D

/-!
# The reading of a box between the entropies of its levels at its height and at twice its height

Namespace
`Aperanton.ReadingOfABoxBetweenTheEntropiesOfItsLevelsAtItsHeightAndAtTwiceItsHeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The swap defect `swapDefect4D`, the exact and the truncated defect of the axis `0`,
`exactAxis0Defect` and `polyAxis0Defect`, and the limit `tendsto_polyAxis0Defect` (the module
`LatticeGaugeModel4D`); the eigenvalues `gramEig` of the Gram slice of a truncation and
`polyPartition4D_eq_sum_gramEig` (root 138); `swapDefect4D_eq_exactAxis0Defect_cubeRep` of the
module `ColdCubeVarianceRate4D`; the statement `UnboundedCold` of the module
`UnboundedColdCouplings4D`; and, of the module `TimeFollowsFromSpace4D`, the sum `ways` of the
levels of a box, their odds `often`, what a box remembers `left`, the entropy `hidden` and the
theorem `memory_is_hidden`.

## What it proves

1. `polyAxis0Defect_eq_left`: for `0 ≤ β`, the truncated defect at the time `L` over the slice `M`
   is `left` of the levels `level` of the slice, the positive eigenvalues of its Gram slice, at
   the height `L`.
2. `hidden_le_polyAxis0Defect_le_hidden`: THE TRUNCATED DEFECT BETWEEN TWO ENTROPIES. That defect
   is at least the entropy of the levels at the height `2 L` and at most their entropy at the
   height `L`.
3. `eventually_hidden_le_exactAxis0Defect_le_hidden`,
   `eventually_hidden_le_swapDefect4D_le_hidden`: THE READING OF A BOX BETWEEN THE ENTROPIES OF
   ITS LEVELS. For `0 ≤ β` and `0 < ε`, at every large truncation: the swap defect of the box `N`
   is at least the entropy of the levels of the slice `(2 N)³` at the height `2 N` less `ε`, and
   at most their entropy at the height `N` plus `ε`.
4. `swapDefect4D_le_of_frequently_hidden_le`: if at truncations as large as asked the entropy of
   the levels at the height `N` is at most `c`, the swap defect of the box `N` is at most `c`.
   `eventually_hidden_le_of_swapDefect4D_le`: if the swap defect of the box `N` is at most `c`,
   the entropy of the levels at the height `2 N` is at most `c + ε` at every large truncation.
5. `unboundedCold_of_frequently_hidden_le`: FROM couplings `β ≥ B`, `0 ≤ β`, for every `B`, each
   with a side `N` whose levels hide at most `1 / 80` at the height `N` at truncations as large
   as asked: `UnboundedCold (swapDefect4D G (charPlaq G R))`.

## The row

`HalfTimeEntropyAllCouplings4D` (root 466) bounds the entropy of the excited levels at the time
`2 L` by `2 S (P - log S)`, with the excited trace `S` and a truncated defect `P`, and
`GibbsEnergyDefectBound` holds the identity of the energy, the entropy and `log Z` of positive
weights. Here the defect itself stands between two entropies of all the levels, the top level
with them, with no constant and no premise on any box: the statement `memory_is_hidden` of the
module `TimeFollowsFromSpace4D`, on the levels of the slice of the library.

## The constants

For two levels `1` and `q` at a height `t` with `q ^ t = 1 / 2`: the entropy at twice the height
is `0.5004`, the defect is `2 log (3 / 2) - log (5 / 4) = 0.5878`, the entropy at the height is
`0.6365`. For two equal levels all three are `log 2`. The cold bar `1 / 80` of statement 5 is
asked of the upper bound, the entropy at the height of the box.

## The controls

A level that is zero has the odds zero at every height and is left out of `level`: with it in the
family the hypothesis of `memory_is_hidden`, that every level is positive, fails. For a slice
with one level that is not zero the defect and both entropies are zero. Statement 4 asks the
entropy at truncations as large as asked and gives the other entropy at every large truncation:
the exact partition function is the limit of the truncated ones, and no level of the exact
transfer operator is named in this module.

## The field it works towards

The cold boxes at unbounded couplings, `UnboundedCold (swapDefect4D G (charPlaq G R))`: statement
5 concludes it. What it asks is the entropy of the levels of one box, at its own height, at
unbounded couplings.

## The proofs

Statement 1: the truncated partition function at the time `n` is the sum of the `n`-th powers of
the eigenvalues of the Gram slice (`polyPartition4D_eq_sum_gramEig`); an eigenvalue that is zero
adds nothing for `0 < n`, and the power with the exponent `n` cast to the reals is the power with
the exponent `n` (`sum_gramEig_pow_eq_ways`). Statement 2: `memory_is_hidden` at the levels; the
family is not empty since the top eigenvalue is positive (`gramTopEig_pos`). Statement 3: the
truncated defects tend to the exact one (`tendsto_polyAxis0Defect`), and on the cube the swap
defect is the exact defect of the axis `0` over the slice `(2 N)³`. Statements 4 and 5: from 3.
-/

open Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.TraceRung

namespace Aperanton.ReadingOfABoxBetweenTheEntropiesOfItsLevelsAtItsHeightAndAtTwiceItsHeight4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The levels of the slice `M` at the truncation `K` that are not zero: the positive eigenvalues
of the Gram slice. -/
noncomputable def level (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) : {i : SliceMode M d K // 0 < gramEig G M R β K i} → ℝ :=
  fun i ↦ gramEig G M R β K i.1

/-- The sum of the `n`-th powers of the eigenvalues of the Gram slice, `0 < n`, is the sum `ways`
of the levels that are not zero at the height `n`. -/
theorem sum_gramEig_pow_eq_ways (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i : SliceMode M d K, gramEig G M R β K i ^ n =
      TimeFromSpace.ways (level G M R β K) (n : ℝ) := by
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : SliceMode M d K ↦ 0 < gramEig G M R β K i),
      gramEig G M R β K i ^ n = ∑ i : SliceMode M d K, gramEig G M R β K i ^ n := by
    refine Finset.sum_filter_of_ne fun i _ hi ↦ ?_
    rcases (gramEig_nonneg G M R β K i).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h, zero_pow hn.ne']) hi
  calc ∑ i : SliceMode M d K, gramEig G M R β K i ^ n
      = ∑ i ∈ Finset.univ.filter (fun i : SliceMode M d K ↦ 0 < gramEig G M R β K i),
          gramEig G M R β K i ^ n := h1.symm
    _ = ∑ i : {i : SliceMode M d K // 0 < gramEig G M R β K i}, gramEig G M R β K i.1 ^ n :=
        Finset.sum_subtype _ (fun i ↦ by simp) _
    _ = TimeFromSpace.ways (level G M R β K) (n : ℝ) := by
        simp only [TimeFromSpace.ways, level]
        exact Finset.sum_congr rfl fun i _ ↦ (Real.rpow_natCast _ n).symm

/-- **THE TRUNCATED DEFECT IS WHAT IS LEFT OF THE LEVELS.** For `0 ≤ β` the truncated defect of
the axis `0` at the time `L` over the slice `M` is `left` of the levels of the slice that are not
zero, at the height `L`. -/
theorem polyAxis0Defect_eq_left {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ)
    [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    polyAxis0Defect G R β K L M = TimeFromSpace.left (level G M R β K) (L : ℝ) := by
  have hL : 0 < L := NeZero.pos L
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have : NeZero (2 * L) := ⟨h2L.ne'⟩
  have e1 := polyPartition4D_eq_sum_gramEig G R (K := K) hβ M L hL
  have e2 := polyPartition4D_eq_sum_gramEig G R (K := K) hβ M (2 * L) h2L
  have hc : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by norm_num
  unfold polyAxis0Defect TimeFromSpace.left
  rw [e1, e2, sum_gramEig_pow_eq_ways G M R β K hL, sum_gramEig_pow_eq_ways G M R β K h2L, hc]

/-- **THE TRUNCATED DEFECT BETWEEN TWO ENTROPIES.** For `0 ≤ β` the truncated defect at the time
`L` over the slice `M` is at least the entropy of the levels of the slice at the height `2 L` and
at most their entropy at the height `L`. -/
theorem hidden_le_polyAxis0Defect_le_hidden {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    TimeFromSpace.hidden (TimeFromSpace.often (level G M R β K) (2 * (L : ℝ))) ≤
        polyAxis0Defect G R β K L M ∧
      polyAxis0Defect G R β K L M ≤
        TimeFromSpace.hidden (TimeFromSpace.often (level G M R β K) (L : ℝ)) := by
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  have hpos : 0 < gramEig G M R β K i₀ := by
    rw [hi₀]
    exact gramTopEig_pos G R hβ M K
  have : Nonempty {i : SliceMode M d K // 0 < gramEig G M R β K i} := ⟨⟨i₀, hpos⟩⟩
  rw [polyAxis0Defect_eq_left G R hβ L M]
  exact TimeFromSpace.memory_is_hidden (x := level G M R β K) (fun i ↦ i.2) (L : ℝ)

/-- **THE EXACT DEFECT BETWEEN THE ENTROPIES OF THE TRUNCATIONS.** For `0 ≤ β` and `0 < ε`, at
every large truncation `K`: the exact defect of the axis `0` at the time `L` over the slice `M` is
at least the entropy of the levels at the height `2 L` less `ε`, and at most their entropy at the
height `L` plus `ε`. -/
theorem eventually_hidden_le_exactAxis0Defect_le_hidden {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      TimeFromSpace.hidden (TimeFromSpace.often (level G M R β K) (2 * (L : ℝ))) - ε ≤
          exactAxis0Defect G R β L M ∧
        exactAxis0Defect G R β L M ≤
          TimeFromSpace.hidden (TimeFromSpace.often (level G M R β K) (L : ℝ)) + ε := by
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (tendsto_polyAxis0Defect G R hβ L M) ε hε
  filter_upwards [eventually_ge_atTop K₀] with K hK
  have hd : |polyAxis0Defect G R β K L M - exactAxis0Defect G R β L M| < ε := by
    rw [← Real.dist_eq]
    exact hK₀ K hK
  obtain ⟨hd1, hd2⟩ := abs_lt.mp hd
  obtain ⟨h1, h2⟩ := hidden_le_polyAxis0Defect_le_hidden G R (K := K) hβ L M
  exact ⟨by linarith, by linarith⟩

/-- **THE READING OF A BOX BETWEEN THE ENTROPIES OF ITS LEVELS.** For `0 ≤ β`, a side `N` and
`0 < ε`, at every large truncation `K`: the swap defect of the box `N` is at least the entropy of
the levels of the slice `(2 N)³` at the height `2 N` less `ε`, and at most their entropy at the
height `N` plus `ε`. -/
theorem eventually_hidden_le_swapDefect4D_le_hidden {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      TimeFromSpace.hidden (TimeFromSpace.often (level G (fun _ : Fin 3 ↦ 2 * N) R β K)
          (2 * (N : ℝ))) - ε ≤ swapDefect4D G (charPlaq G R) β N ∧
        swapDefect4D G (charPlaq G R) β N ≤
          TimeFromSpace.hidden (TimeFromSpace.often (level G (fun _ : Fin 3 ↦ 2 * N) R β K)
            (N : ℝ)) + ε := by
  rw [ColdCubeVarianceRate4D.swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ N]
  exact eventually_hidden_le_exactAxis0Defect_le_hidden G R hβ N _ hε

/-- **A BOX WHOSE LEVELS HIDE LITTLE AT ITS OWN HEIGHT READS LITTLE.** For `0 ≤ β`: if at
truncations as large as asked the entropy of the levels of the slice `(2 N)³` at the height `N` is
at most `c`, the swap defect of the box `N` is at most `c`. -/
theorem swapDefect4D_le_of_frequently_hidden_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {c : ℝ}
    (h : ∃ᶠ K : ℕ in atTop, TimeFromSpace.hidden
      (TimeFromSpace.often (level G (fun _ : Fin 3 ↦ 2 * N) R β K) (N : ℝ)) ≤ c) :
    swapDefect4D G (charPlaq G R) β N ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hK, hK'⟩ :=
    (h.and_eventually (eventually_hidden_le_swapDefect4D_le_hidden G R hβ N hε)).exists
  linarith [hK'.2]

/-- **THE LEVELS OF A BOX AT TWICE ITS HEIGHT HIDE NO MORE THAN THE BOX READS.** For `0 ≤ β`: if
the swap defect of the box `N` is at most `c`, then for `0 < ε`, at every large truncation, the
entropy of the levels of the slice `(2 N)³` at the height `2 N` is at most `c + ε`. -/
theorem eventually_hidden_le_of_swapDefect4D_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {c : ℝ} (hc : swapDefect4D G (charPlaq G R) β N ≤ c) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, TimeFromSpace.hidden
      (TimeFromSpace.often (level G (fun _ : Fin 3 ↦ 2 * N) R β K) (2 * (N : ℝ))) ≤ c + ε := by
  filter_upwards [eventually_hidden_le_swapDefect4D_le_hidden G R hβ N hε] with K hK
  linarith [hK.1]

/-- **COLD BOXES AT UNBOUNDED COUPLINGS FROM THE ENTROPIES OF THE LEVELS.** If for every `B` there
are a coupling `β ≥ B`, `0 ≤ β`, and a side `N` at which, at truncations as large as asked, the
entropy of the levels of the slice `(2 N)³` at the height `N` is at most `1 / 80`, then the swap
defect has cold boxes at unbounded couplings. -/
theorem unboundedCold_of_frequently_hidden_le {d : ℕ} (R : ContUnitaryRep G d)
    (h : ∀ B : ℝ, ∃ β, B ≤ β ∧ 0 ≤ β ∧ ∃ N : ℕ, ∃ _ : NeZero N, ∃ᶠ K : ℕ in atTop,
      TimeFromSpace.hidden
        (TimeFromSpace.often (level G (fun _ : Fin 3 ↦ 2 * N) R β K) (N : ℝ)) ≤ 1 / 80) :
    UnboundedCold.UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  intro B
  obtain ⟨β, hB, hβ, N, hN, hf⟩ := h B
  exact ⟨β, hB, N, NeZero.pos N, swapDefect4D_le_of_frequently_hidden_le G R hβ N hf⟩

end Aperanton.ReadingOfABoxBetweenTheEntropiesOfItsLevelsAtItsHeightAndAtTwiceItsHeight4D
