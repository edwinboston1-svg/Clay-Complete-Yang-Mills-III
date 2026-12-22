/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExponentOfTheSpinOneHalfTraceWithFamiliesThatCoverAPartOfALength4D
import Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSliceOfSideFourAtTheWindowIsAtMostANumber4D
import Aperanton.FloorOfTheWeightedSecondMomentsOfTheCyclesOfTheLengthsFourSixAndEight4D

/-!
# The spin one half part of the trace on the slice of side four, with the lines and the cycles
of the length eight

Namespace `Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D`.

For SU(2) with Wilson's weight at `0.32956 ≤ β ≤ 0.32957`, on the slice `fun _ ↦ 2 * 2`:

    ∫ halfLayer (spinLevel 1 β) V · spatW V dV   ≤   1.31656 · ∫ spatW V dV

(`halfLayer_side_four_window_le8`), in the place of `1.32257`. The exponent of the trace is taken
with three sets of closed walks, each member with its own ceiling of the second moment:

* at the length four the 192 squares with `1.0747` and the 48 lines around the torus with
  `1 + 3 (0.2035)^4`, in the place of `1.0747` for all the 240;
* at the length six the 2560 cycles with `1 + 3 (0.2035)^k`, `k` the number of the free links;
* at the length eight the 39360 cycles of the list with `1 + 3 (0.2035)^k`, `k = 3, 4, 5`; the
  closed walks of eight steps that are not among their lists are at most
  `762240 / 16 - 39360 = 8280` in the exponent, each with the ceiling `1 + 3 (0.2035)^2`.

The exponent is at most `0.27502` (`exponent8_le`), from `0.1618759 ≤ t ≤ 0.161882` for the level
`t` of the spin one half; the lower end is read at the length eight, where the members replace a
greater term.

* `momentCeiling_of_mem_orbit`: a ceiling of the second moment of a walk is a ceiling of every
  one of its lists. `momentCeiling_free`, `momentCeiling_square`: the ceilings of the lists of a
  member.
* `ceilK`, `ceilW`, `ceilW_walkD`, `sum_ceilW`: the ceiling as a function of the walk.
* `setS`, `mem_setS`: the three sets. `sum_ceil_four`, `sum_ceil_six`, `sum_ceil_eight`.
* `muG`, `expTerm`, `expTerm_four`, `expTerm_six`, `expTerm_eight`, `sum_low8`, `gen_eight`,
  `exponent8_le`, `exp8_le`: the number.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D
open Aperanton.ExponentOfTheTraceWithPartialFamilies4D
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D
  (momentCeiling_generic sum_exponent_from_eight_le card_link_four)
open Aperanton.SpinOneHalfTraceNumberOnTheSliceOfSideFour4D (eq_of_walkD_eq nodup_map_walkD_descsH)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2 (spinLevel_one_nonneg)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.SecondMomentOfAFamily4D (su2_walk_sq_bound)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.ClosedTrailsOfFourSteps4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.CyclesFourSixEightDifferent4D (fam8 fam8_nodup walkD_eq_of_linkSet_eq8)
open Aperanton.FloorOfTheFamilyEight4D (sum_descsO_by_free)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulSH8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The ceilings of the lists of a member -/

section Ceilings

/-- **A ceiling of the second moment of a walk is a ceiling of every one of its lists**: the
character along a list is the character along the walk, and the links are the same. -/
theorem momentCeiling_of_mem_orbit {w : Plane4 → SU2Group → ℝ} {s x : List (Step M4)} {m : ℝ}
    (hx : x ∈ orbit s) (h : MomentCeiling w s m) : MomentCeiling w x m := by
  unfold MomentCeiling at h ⊢
  intro Ψ hΨc hΨ0 hΨf
  have hlinks : ∀ e ∈ s.map Prod.fst, e ∈ x.map Prod.fst := by
    intro e he
    have h1 : e ∈ linkSet s := List.mem_toFinset.mpr he
    rw [← linkSet_of_mem_orbit hx] at h1
    exact List.mem_toFinset.mp h1
  have hchar : ∀ V : Link3D M4 → SU2Group, χ (walkVal x V) = χ (walkVal s V) :=
    fun V ↦ charPlaq_walkVal_of_mem_orbit su2FundRep hx V
  simp only [hchar]
  exact h Ψ hΨc hΨ0 fun e he V y ↦ hΨf e (hlinks e he) V y

/-- Every list of the walk of a descriptor has the ceiling `1 + 3 (0.2035)^k`, with `k` the
number of the free links of the descriptor. -/
theorem momentCeiling_free {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d : Desc} (hg : goodD d = true) {x : List (Step M4)} (hx : x ∈ orbit (walkD d)) :
    MomentCeiling (wilsonP χ β) x (1 + 3 * (2035 / 10000) ^ d.fr.length) := by
  refine momentCeiling_of_mem_orbit hx ?_
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ dvd_mul_right 2 2
  unfold MomentCeiling
  intro Ψ hΨc hΨ0 hΨf
  have hw := su2_walk_sq_bound hM hβ1 hβ2 (mutuallyFree_freeD hg) (nodup_links_walkD hg)
    (fun e he ↦ freeD_subset he) Ψ hΨc hΨ0
    (fun e he V y ↦ hΨf e (freeD_subset he) V y)
  rw [card_freeD hg] at hw
  exact hw

/-- Every list of a square of the family has the ceiling `1.0747`. -/
theorem momentCeiling_square {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d : Desc} (hd : d ∈ descsP) {x : List (Step M4)} (hx : x ∈ orbit (walkD d)) :
    MomentCeiling (wilsonP χ β) x (10747 / 10000) := by
  refine momentCeiling_of_mem_orbit hx ?_
  have hg := good_of_mem (mem_descs_of_mem_descsP hd)
  unfold MomentCeiling
  intro Ψ hΨc hΨ0 hΨf
  exact su2_closed_trail_four_sq_le hβ1 hβ2 (length_walkD_of_mem_descsP hd) (chained_walkD hg)
    (nodup_links_walkD hg) hΨc hΨ0 hΨf

end Ceilings

/-! ## Section 2. The ceiling as a function of the walk -/

section Family

/-- The ceiling by the number of the free links: `1.0747` at one free link, the squares, and
`1 + 3 (0.2035)^k` at another number. -/
def ceilK (k : ℕ) : ℝ := if k = 1 then 10747 / 10000 else 1 + 3 * (2035 / 10000) ^ k

theorem ceilK_one : ceilK 1 = 10747 / 10000 := by simp [ceilK]

theorem ceilK_of_ne_one {k : ℕ} (h : k ≠ 1) : ceilK k = 1 + 3 * (2035 / 10000) ^ k := by
  unfold ceilK
  simp only [h, ↓reduceIte]

theorem ceilK_nonneg (k : ℕ) : 0 ≤ ceilK k := by
  unfold ceilK
  split_ifs
  · norm_num
  · positivity

theorem fr_length_of_mem_descsP {d : Desc} (hd : d ∈ descsP) : d.fr.length = 1 := by
  have h := List.all_eq_true.mp descsP_shape d hd
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem fr_length_of_mem_descsL {d : Desc} (hd : d ∈ descsL) : d.fr.length = 4 := by
  have h := List.all_eq_true.mp descsL_shape d hd
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem mem8_of_mem_descs {d : Desc} (hd : d ∈ descs) : d ∈ descs8 :=
  List.mem_append.mpr (Or.inl hd)

theorem mem8_of_mem_descsO {d : Desc} (hd : d ∈ descsO) : d ∈ descs8 :=
  List.mem_append.mpr (Or.inr hd)

/-- Two members of the lengths four, six and eight with one walk are one member. -/
theorem eq_of_walkD_eq8 {d d' : Desc} (hd : d ∈ descs8) (hd' : d' ∈ descs8)
    (h : walkD d = walkD d') : d = d' :=
  List.inj_on_of_nodup_map fam8_nodup hd hd' h

open Classical in
/-- The ceiling of a walk of the cycles of the lengths four, six and eight: the ceiling of the
number of the free links of its descriptor; zero for a walk that is not of the family. -/
def ceilW (s : List (Step M4)) : ℝ :=
  if h : ∃ d ∈ descs8, walkD d = s then ceilK (Classical.choose h).fr.length else 0

theorem ceilW_walkD {d : Desc} (hd : d ∈ descs8) : ceilW (walkD d) = ceilK d.fr.length := by
  have h : ∃ d' ∈ descs8, walkD d' = walkD d := ⟨d, hd, rfl⟩
  have hc := Classical.choose_spec h
  have e : Classical.choose h = d := eq_of_walkD_eq8 hc.1 hd hc.2
  unfold ceilW
  simp only [h, ↓reduceDIte]
  rw [e]

/-- The sum of the ceilings over the walks of a list of members. -/
theorem sum_ceilW {l : List Desc} (hl : ∀ d ∈ l, d ∈ descs8) (hn : (l.map walkD).Nodup) :
    ∑ s ∈ (l.map walkD).toFinset, ceilW s = (l.map fun d ↦ ceilK d.fr.length).sum := by
  rw [List.sum_toFinset _ hn, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun d hd ↦ ceilW_walkD (hl d hd))

theorem card_toFinset_map {l : List Desc} (hn : (l.map walkD).Nodup) :
    (l.map walkD).toFinset.card = l.length := by
  rw [List.toFinset_card_of_nodup hn, List.length_map]

theorem nodup_map_walkD_descs4 : (descs4.map walkD).Nodup :=
  descs4_nodup.map_on fun _ hx _ hy h ↦
    eq_of_walkD_eq (mem_descs_of_mem_descs4 hx) (mem_descs_of_mem_descs4 hy) h

theorem nodup_map_walkD_descsO : (descsO.map walkD).Nodup := by
  have h := fam8_nodup
  rw [fam8, descs8, List.map_append] at h
  exact List.Nodup.of_append_right h

theorem length_descs4 : descs4.length = 240 := by
  rw [descs4, List.length_append, length_descsP, length_descsL]

/-- The squares and the lines: `192 · 1.0747 + 48 · (1 + 3 (0.2035)^4)`. -/
theorem sum_ceil_four : (descs4.map fun d ↦ ceilK d.fr.length).sum =
    192 * (10747 / 10000) + 48 * (1 + 3 * (2035 / 10000 : ℝ) ^ 4) := by
  have hP : descsP.map (fun d ↦ ceilK d.fr.length) =
      descsP.map fun _ ↦ (10747 / 10000 : ℝ) :=
    List.map_congr_left fun d hd ↦ by rw [fr_length_of_mem_descsP hd, ceilK_one]
  have hL : descsL.map (fun d ↦ ceilK d.fr.length) =
      descsL.map fun _ ↦ (1 + 3 * (2035 / 10000 : ℝ) ^ 4) :=
    List.map_congr_left fun d hd ↦ by
      rw [fr_length_of_mem_descsL hd, ceilK_of_ne_one (k := 4) (by norm_num)]
  rw [descs4, List.map_append, List.sum_append, hP, hL, List.map_const', List.sum_replicate,
    List.map_const', List.sum_replicate, length_descsP, length_descsL]
  simp only [nsmul_eq_mul]
  norm_num

theorem sum_ceil_six : (descsH.map fun d ↦ ceilK d.fr.length).sum =
    1152 * (1 + 3 * (2035 / 10000 : ℝ) ^ 2) + 256 * (1 + 3 * (2035 / 10000 : ℝ) ^ 3) +
      1152 * (1 + 3 * (2035 / 10000 : ℝ) ^ 4) := by
  rw [sum_descsH_by_free ceilK, ceilK_of_ne_one (k := 2) (by norm_num),
    ceilK_of_ne_one (k := 3) (by norm_num), ceilK_of_ne_one (k := 4) (by norm_num)]

theorem sum_ceil_eight : (descsO.map fun d ↦ ceilK d.fr.length).sum =
    8448 * (1 + 3 * (2035 / 10000 : ℝ) ^ 3) + 23232 * (1 + 3 * (2035 / 10000 : ℝ) ^ 4) +
      7680 * (1 + 3 * (2035 / 10000 : ℝ) ^ 5) := by
  rw [sum_descsO_by_free ceilK, ceilK_of_ne_one (k := 3) (by norm_num),
    ceilK_of_ne_one (k := 4) (by norm_num), ceilK_of_ne_one (k := 5) (by norm_num)]

/-- The members at a length: the squares and the lines at four, the cycles of six steps at six,
the 39360 cycles of eight steps at every other length (it is read at eight). -/
def setS (n : ℕ) : Finset (List (Step M4)) :=
  if n = 4 then (descs4.map walkD).toFinset
  else if n = 6 then (descsH.map walkD).toFinset else (descsO.map walkD).toFinset

theorem setS_four : setS 4 = (descs4.map walkD).toFinset := by simp [setS]

theorem setS_six : setS 6 = (descsH.map walkD).toFinset := by simp [setS]

theorem setS_eight : setS 8 = (descsO.map walkD).toFinset := by simp [setS]

/-- A member of the set at one of the three lengths is the walk of a member of the list, of
that length; it is a square, or the number of its free links is not one. -/
theorem mem_setS {n : ℕ} (hn : n ∈ ({4, 6, 8} : Finset ℕ)) {s : List (Step M4)}
    (hs : s ∈ setS n) :
    ∃ d ∈ descs8, walkD d = s ∧ (walkD d).length = n ∧ (d ∈ descsP ∨ d.fr.length ≠ 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · rw [setS_four] at hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    rcases List.mem_append.mp hd with h | h
    · exact ⟨d, mem8_of_mem_descs (mem_descs_of_mem_descsP h), rfl,
        length_walkD_of_mem_descsP h, Or.inl h⟩
    · refine ⟨d, mem8_of_mem_descs (mem_descs_of_mem_descsL h), rfl,
        length_walkD_of_mem_descsL h, Or.inr ?_⟩
      rw [fr_length_of_mem_descsL h]
      norm_num
  · rw [setS_six] at hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    refine ⟨d, mem8_of_mem_descs (mem_descs_of_mem_descsH hd), rfl,
      length_walkD_of_mem_descsH hd, Or.inr ?_⟩
    rcases fr_length_of_mem_descsH hd with h | h | h <;> rw [h] <;> norm_num
  · rw [setS_eight] at hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    refine ⟨d, mem8_of_mem_descsO hd, rfl, length_walkD_of_mem_descsO hd, Or.inr ?_⟩
    rcases (shape_of_mem_descsO hd).2 with h | h | h <;> rw [h] <;> norm_num

end Family

/-! ## Section 3. The number of the exponent -/

section Number

/-- The ceiling of the second moment of a closed trail of the length `n`:
`1 + 3 (0.2035)^⌈n / 4⌉`. -/
def muG (n : ℕ) : ℝ := 1 + 3 * (2035 / 10000) ^ ((n + 3) / 4)

theorem muG_nonneg (n : ℕ) : 0 ≤ muG n := by
  unfold muG
  positivity

/-- The term of the exponent at the length `n`. -/
def expTerm (t : ℝ) (n : ℕ) : ℝ :=
  t ^ n * (if n ∈ ({4, 6, 8} : Finset ℕ) then
      ∑ s ∈ setS n, ceilW s +
        (((closedWalks M4 n).card : ℝ) / (2 * n) - (setS n).card) * muG n
    else ((closedWalks M4 n).card : ℝ) / (2 * n) * muG n)

theorem expTerm_of_not_mem (t : ℝ) {n : ℕ} (h : n ∉ ({4, 6, 8} : Finset ℕ)) :
    expTerm t n = t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) * muG n) := by
  unfold expTerm
  simp only [h, ↓reduceIte]

theorem expTerm_of_mem (t : ℝ) {n : ℕ} (h : n ∈ ({4, 6, 8} : Finset ℕ)) :
    expTerm t n = t ^ n * (∑ s ∈ setS n, ceilW s +
      (((closedWalks M4 n).card : ℝ) / (2 * n) - (setS n).card) * muG n) := by
  unfold expTerm
  simp only [h, ↓reduceIte]

theorem expTerm_eq_zero (t : ℝ) {n : ℕ} (h : n ∉ ({4, 6, 8} : Finset ℕ))
    (hc : (closedWalks M4 n).card = 0) : expTerm t n = 0 := by
  rw [expTerm_of_not_mem t h, hc, Nat.cast_zero, zero_div, zero_mul, mul_zero]

theorem expTerm_zero (t : ℝ) : expTerm t 0 = 0 := by
  rw [expTerm_of_not_mem t (n := 0) (by decide)]
  simp

/-- The length four: the 240 closed trails are the squares and the lines. -/
theorem expTerm_four (t : ℝ) :
    expTerm t 4 = t ^ 4 * (192 * (10747 / 10000) + 48 * (1 + 3 * (2035 / 10000) ^ 4)) := by
  obtain ⟨-, e4, -⟩ := card_closedWalks_four_values
  rw [expTerm_of_mem t (n := 4) (by decide), setS_four,
    sum_ceilW (fun d hd ↦ mem8_of_mem_descs (mem_descs_of_mem_descs4 hd))
      nodup_map_walkD_descs4,
    sum_ceil_four, card_toFinset_map nodup_map_walkD_descs4, length_descs4, e4]
  norm_num

/-- The length six: the 2560 closed trails are the cycles of the family. -/
theorem expTerm_six (t : ℝ) :
    expTerm t 6 = t ^ 6 * (1152 * (1 + 3 * (2035 / 10000) ^ 2) +
      256 * (1 + 3 * (2035 / 10000) ^ 3) + 1152 * (1 + 3 * (2035 / 10000) ^ 4)) := by
  obtain ⟨-, -, e6, -⟩ := card_closedWalks_four_values
  rw [expTerm_of_mem t (n := 6) (by decide), setS_six,
    sum_ceilW (fun d hd ↦ mem8_of_mem_descs (mem_descs_of_mem_descsH hd))
      nodup_map_walkD_descsH,
    sum_ceil_six, card_toFinset_map nodup_map_walkD_descsH, length_descsH, e6]
  norm_num

/-- The length eight: the 39360 cycles of the list with their ceilings, and at most
`47640 - 39360 = 8280` other closed trails with the ceiling `1 + 3 (0.2035)^2`. -/
theorem expTerm_eight (t : ℝ) :
    expTerm t 8 = t ^ 8 * (8448 * (1 + 3 * (2035 / 10000) ^ 3) +
      23232 * (1 + 3 * (2035 / 10000) ^ 4) + 7680 * (1 + 3 * (2035 / 10000) ^ 5) +
      8280 * (1 + 3 * (2035 / 10000) ^ 2)) := by
  obtain ⟨-, -, -, e8, -⟩ := card_closedWalks_four_values
  rw [expTerm_of_mem t (n := 8) (by decide), setS_eight,
    sum_ceilW (fun d hd ↦ mem8_of_mem_descsO hd) nodup_map_walkD_descsO,
    sum_ceil_eight, card_toFinset_map nodup_map_walkD_descsO, length_descsO, e8]
  unfold muG
  norm_num

/-- The lengths below eight: four and six only. -/
theorem sum_low8 (t : ℝ) :
    ∑ n ∈ Finset.range 8, expTerm t n = expTerm t 4 + expTerm t 6 := by
  obtain ⟨e2, -⟩ := card_closedWalks_four_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [expTerm_zero, expTerm_eq_zero t (n := 1) (by decide) (card_closedWalks_four_odd rfl),
    expTerm_eq_zero t (n := 2) (by decide) e2,
    expTerm_eq_zero t (n := 3) (by decide) (card_closedWalks_four_odd rfl),
    expTerm_eq_zero t (n := 5) (by decide) (card_closedWalks_four_odd rfl),
    expTerm_eq_zero t (n := 7) (by decide) (card_closedWalks_four_odd rfl)]
  ring

/-- The term of the length eight with the number of the closed walks alone. -/
theorem gen_eight (t : ℝ) :
    t ^ 8 * (((closedWalks M4 8).card : ℝ) / (2 * ((8 : ℕ) : ℝ)) *
      (1 + 3 * (2035 / 10000) ^ ((8 + 3) / 4))) =
      t ^ 8 * (47640 * (1 + 3 * (2035 / 10000) ^ 2)) := by
  obtain ⟨-, -, -, e8, -⟩ := card_closedWalks_four_values
  rw [e8]
  norm_num

/-- **The number of the exponent.** For `0.1618759 ≤ t ≤ 0.161882`. -/
theorem exponent8_le {t : ℝ} (ht0 : 0 ≤ t) (hlo : 1618759 / 10000000 ≤ t)
    (hhi : t ≤ 161882 / 1000000) :
    ∑ n ∈ Finset.range 193, expTerm t n ≤ 27502 / 100000 := by
  have ht49 : t ≤ 1619 / 10000 := hhi.trans (by norm_num)
  -- the lengths from nine on, with the numbers of the closed walks
  have htail : t ^ 8 * (47640 * (1 + 3 * (2035 / 10000) ^ 2)) +
      ∑ n ∈ Finset.Ico (8 + 1) 193, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
        (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) ≤ 5345 / 100000 := by
    have h := sum_exponent_from_eight_le ht0 ht49
    rw [Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 8 < 193)] at h
    rw [← gen_eight t]
    exact h
  have hcongr : ∑ n ∈ Finset.Ico (8 + 1) 193, expTerm t n =
      ∑ n ∈ Finset.Ico (8 + 1) 193, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
        (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have h9 := (Finset.mem_Ico.mp hn).1
      have hnot : n ∉ ({4, 6, 8} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [expTerm_of_not_mem t hnot]
      rfl
  -- the powers of the level
  have hT4 : t ^ 4 ≤ 686744 / 1000000000 :=
    (pow_le_pow_left₀ ht0 hhi 4).trans (by norm_num)
  have hT6 : t ^ 6 ≤ 179967 / 10000000000 :=
    (pow_le_pow_left₀ ht0 hhi 6).trans (by norm_num)
  have hT8 : (471473 / 1000000000000 : ℝ) ≤ t ^ 8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlo 8)
  have hE4 : expTerm t 4 ≤ 174838 / 1000000 := by
    rw [expTerm_four]
    exact (mul_le_mul_of_nonneg_right hT4 (by norm_num)).trans (by norm_num)
  have hE6 : expTerm t 6 ≤ 48871 / 1000000 := by
    rw [expTerm_six]
    exact (mul_le_mul_of_nonneg_right hT6 (by norm_num)).trans (by norm_num)
  have hE8 : expTerm t 8 - t ^ 8 * (47640 * (1 + 3 * (2035 / 10000) ^ 2)) ≤
      -(214463 / 100000000) := by
    have hD : (45488 / 10 : ℝ) ≤ 47640 * (1 + 3 * (2035 / 10000) ^ 2) -
        (8448 * (1 + 3 * (2035 / 10000) ^ 3) + 23232 * (1 + 3 * (2035 / 10000) ^ 4) +
          7680 * (1 + 3 * (2035 / 10000) ^ 5) + 8280 * (1 + 3 * (2035 / 10000) ^ 2)) := by
      norm_num
    have e : t ^ 8 * (8448 * (1 + 3 * (2035 / 10000) ^ 3) +
          23232 * (1 + 3 * (2035 / 10000) ^ 4) + 7680 * (1 + 3 * (2035 / 10000) ^ 5) +
          8280 * (1 + 3 * (2035 / 10000) ^ 2)) -
        t ^ 8 * (47640 * (1 + 3 * (2035 / 10000) ^ 2)) =
        -(t ^ 8 * (47640 * (1 + 3 * (2035 / 10000) ^ 2) -
          (8448 * (1 + 3 * (2035 / 10000) ^ 3) + 23232 * (1 + 3 * (2035 / 10000) ^ 4) +
            7680 * (1 + 3 * (2035 / 10000) ^ 5) + 8280 * (1 + 3 * (2035 / 10000) ^ 2)))) := by
      ring
    rw [expTerm_eight, e]
    exact neg_le_neg (le_trans (by norm_num)
      (mul_le_mul hT8 hD (by norm_num) (pow_nonneg ht0 8)))
  rw [← Finset.sum_range_add_sum_Ico _ (by norm_num : 8 ≤ 193), sum_low8,
    Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 8 < 193), hcongr]
  generalize t ^ 8 * (47640 * (1 + 3 * (2035 / 10000) ^ 2)) = K8 at hE8 htail
  linarith

theorem exp8_le : Real.exp (27502 / 100000) ≤ 131656 / 100000 := by
  have h := Real.exp_bound' (x := (27502 / 100000 : ℝ)) (by norm_num) (by norm_num) (n := 8)
    (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

end Number

/-! ## Section 4. The statement -/

section Statement

/-- **The spin one half part of the trace of one step on the slice of side four, at the
window of the first rung, with the lines and the cycles of the length eight.** -/
theorem halfLayer_side_four_window_le8 {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) :
    ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      131656 / 100000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have hhi : spinLevel 1 β ≤ 161882 / 1000000 :=
    Aperanton.PairCeilingsFourSix4D.level_one_window_le hβ0 hβ2
  have hlo : 1618759 / 10000000 ≤ spinLevel 1 β :=
    Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge hβ1
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hS : ∀ n ∈ ({4, 6, 8} : Finset ℕ), ∀ s ∈ setS n,
      s.length = n ∧ ClosedNB s ∧ (s.map Prod.fst).Nodup := by
    intro n hn s hs
    obtain ⟨d, hd, rfl, hlen, -⟩ := mem_setS hn hs
    have hg := good_of_mem8 hd
    exact ⟨hlen, closedNB_of_chained (chained_walkD hg) (nodup_links_walkD hg),
      nodup_links_walkD hg⟩
  have hSd : ∀ n ∈ ({4, 6, 8} : Finset ℕ), ∀ s ∈ setS n, ∀ s' ∈ setS n,
      linkSet s = linkSet s' → s = s' := by
    intro n hn s hs s' hs' h
    obtain ⟨d, hd, rfl, -, -⟩ := mem_setS hn hs
    obtain ⟨d', hd', rfl, -, -⟩ := mem_setS hn hs'
    exact walkD_eq_of_linkSet_eq8 hd hd' h
  have hc0 : ∀ n ∈ ({4, 6, 8} : Finset ℕ), ∀ s ∈ setS n, 0 ≤ ceilW s := by
    intro n hn s hs
    obtain ⟨d, hd, rfl, -, -⟩ := mem_setS hn hs
    rw [ceilW_walkD hd]
    exact ceilK_nonneg _
  have hc : ∀ n ∈ ({4, 6, 8} : Finset ℕ), ∀ s ∈ setS n, ∀ x ∈ orbit s,
      MomentCeiling (wilsonP χ β) x (ceilW s) := by
    intro n hn s hs x hx
    obtain ⟨d, hd, rfl, -, hk⟩ := mem_setS hn hs
    rw [ceilW_walkD hd]
    rcases hk with hP | hk
    · rw [fr_length_of_mem_descsP hP, ceilK_one]
      exact momentCeiling_square hβ1 hβ2 hP hx
    · rw [ceilK_of_ne_one hk]
      exact momentCeiling_free hβ1 hβ2 (good_of_mem8 hd) hx
  have h := halfLayer_le_partial_families (M := M4) (fun _ ↦ by norm_num) ht0 hw hw0
    ({4, 6, 8} : Finset ℕ) setS ceilW
    (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega)
    hS hSd hc0 hc
    (fun p ↦ muG p.length) (fun p _ ↦ muG_nonneg p.length)
    (fun p hp ↦ momentCeiling_generic (fun _ ↦ dvd_mul_right 2 2) hβ1 hβ2 hp.2.1)
    muG muG_nonneg (fun p _ ↦ le_rfl)
  rw [card_link_four] at h
  simp only [Nat.reduceAdd] at h
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hq)
  exact (Real.exp_le_exp.mpr (exponent8_le ht0 hlo hhi)).trans exp8_le

end Statement

end

end Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D
