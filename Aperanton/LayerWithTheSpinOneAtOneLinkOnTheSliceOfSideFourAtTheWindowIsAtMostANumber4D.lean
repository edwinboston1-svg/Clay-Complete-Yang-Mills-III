/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LayerWithTheSpinOneAtOneLinkByTheNumbersOfTheWalksThroughTheLink4D
import Aperanton.SpinOneHalfPartOfTheTraceOnTheSliceOfSideFourWithTheLinesAndTheCyclesOfTheLengthEight4D

/-!
# The layer with the spin one at one link on the slice of side four, at the window of the first
rung, is at most a number

Namespace `Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D`.

The statement `wmean_oneLayer_le_counts` bounds the layer with the spin one at one link `e` and
the spins zero and one half at the other links by five series over the numbers of the walks with
no backtracking through `e`. Here the five series are numbers: on the slice `fun _ ↦ 2 * 2` with
`32956 / 100000 ≤ β ≤ 32957 / 100000`.

* `level_two_window_le`, `level_two_nonneg`: the level of the spin one is at most
  `1763 / 100000` on the window and is not negative.
* `nuC k = 1 + 3 (2035 / 10000) ^ ((k + 3) / 4)` and `ceilOff D p`: the ceiling of the second
  moment of a walk `p` against the functions free of its links off `D`; it is `nuC` of the
  number of those links when the walk meets each of them at most once
  (`momentCeilingOff_onceOff`, `momentCeilingOff_ceilOff`).
* `no_double_link`, `oth_far_ne_oth_base`: on the slice of side four a link other than `e` with
  an end at the far end of `e` has no end at the base of `e`, and no site is joined to both ends
  of `e`.
* `nbCount_eq_rdT`: the number of the walks between two steps of the slice of side four is an
  entry of the table of the transfer; `loopTab`, `backTab`, `tables_to_fifty`,
  `nbCount_through`: the numbers of the walks through a link, to the length fifty.
* `countSeries2_le_head_tail`, `series_side_four_le`, `bracket_side_four_le`: the five series,
  each at most a number at every number of links.
* `oneLayerAll t e V`: the layer with the spin one at the link `e` and the spins zero and one
  half at all the other links, `oneLayer t e (Finset.univ \ {e}) V`; `wmean_oneLayerAll_le`: its
  bound by the five series on every slice.
* `oneLayer_side_four_window_le`: THE STATEMENT. For every link `e`, the integral of
  `oneLayerAll (spinLevel 1 β) e V` against the weight of the slice is at most
  `11211 / 10000000` times the total of the weight.
* `lead_side_four_window_le`: the sum over the links `e` of
  `3 * spinLevel 2 β * oneLayerAll (spinLevel 1 β) e V`, against the weight of the slice, is at
  most `1139 / 100000` times the total.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D
open Aperanton.WeightsByTheNumbersOfWalks4D
open Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D (stepSrc_stepB stepDst_stepB)
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (level_one_window_le card_link_four)
open Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D (halfLayer_side_four_window_le8)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP ballot_tab)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree exists_mutuallyFree_subset)
open Aperanton.WalksThatRepeatLinks4D (su2_integral_walk_sq_le_window_rep)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulSOL (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The level of the spin one on the window -/

section Level

/-- The level of the spin one is at most `0.01763` up to `0.32957`. -/
theorem level_two_window_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 32957 / 100000) :
    |spinLevel 2 κ| ≤ 1763 / 100000 :=
  spinLevel_two_le (K := 14) h0 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

/-- The level of the spin one is not negative up to one half. -/
theorem level_two_nonneg {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 1 / 2) : 0 ≤ spinLevel 2 κ := by
  have habs : |κ| = κ := abs_of_nonneg h0
  have hK : 2 * |κ| ≤ (((4 : ℕ) : ℝ) + 1) / 2 := by
    rw [habs]
    push_cast
    linarith
  have h2 := abs_le.mp (abs_tiltB_sub_le 2 (K := 4) (κ := κ) hK)
  rw [habs] at h2
  have hP : tiltPoly 4 2 κ = κ ^ 2 / 2 := by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have h3 := h2.1
  rw [hP, hf] at h3
  have h4 : (2 * κ) ^ 4 = 16 * κ ^ 4 := by ring
  rw [h4] at h3
  have h6 : κ ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  have h7 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have h5 : κ ^ 4 ≤ κ ^ 2 / 4 := by nlinarith [mul_nonneg h7 (sub_nonneg.mpr h6)]
  have hB : 0 ≤ tiltB 2 κ := by linarith
  rw [spinLevel_eq]
  exact div_nonneg hB (mul_nonneg (by positivity) (zero_le_one.trans (one_le_tiltZ κ)))

end Level

/-! ## Section 2. Ceilings of the second moments by the links of a walk off a set -/

section CeilingNumbers

/-- The ceiling by the number of the links of a walk off a set. -/
def nuC (k : ℕ) : ℝ := 1 + 3 * (2035 / 10000) ^ ((k + 3) / 4)

theorem nuC_nonneg (k : ℕ) : 0 ≤ nuC k := by
  unfold nuC
  positivity

theorem nuC_anti (k k' : ℕ) (h : k ≤ k') : nuC k' ≤ nuC k := by
  unfold nuC
  have he : (k + 3) / 4 ≤ (k' + 3) / 4 := by omega
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2035 / 10000) (by norm_num) he
  linarith

theorem nuC_le_two {k : ℕ} (h : 1 ≤ k) : nuC k ≤ 2 := by
  unfold nuC
  have he : 1 ≤ (k + 3) / 4 := by omega
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2035 / 10000) (by norm_num) he
  rw [pow_one] at hp
  linarith

end CeilingNumbers

section CeilingOfAWalk

variable {M : Fin 3 → ℕ}

open Classical in
/-- The ceiling of a walk by its links off `D`: `nuC` of their number when the walk meets each
of them at most once, and four for every other walk. -/
def ceilOff (D : Finset (Link3D M)) (p : List (Step M)) : ℝ :=
  if OnceOff D p then nuC (offLen D p) else 4

theorem ceilOff_of_onceOff {D : Finset (Link3D M)} {p : List (Step M)} (h : OnceOff D p) :
    ceilOff D p = nuC (offLen D p) := by
  unfold ceilOff
  simp only [h, ↓reduceIte]

theorem ceilOff_nonneg (D : Finset (Link3D M)) (p : List (Step M)) : 0 ≤ ceilOff D p := by
  unfold ceilOff
  split_ifs
  · exact nuC_nonneg _
  · norm_num

end CeilingOfAWalk

section Ceilings

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **A ceiling for a walk that meets every link off `D` at most once**, against the functions
free of its links off `D`. On a slice of even sides at the window: a quarter of the links of
the walk off `D` are mutually free. -/
theorem momentCeilingOff_onceOff (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (D : Finset (Link3D M)) {p : List (Step M)}
    (hon : OnceOff D p) : MomentCeilingOff (wilsonP χ β) p D (nuC (offLen D p)) := by
  have hlf : ((p.map Prod.fst).filter fun x ↦ x ∉ D).Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun a ↦ ?_
    by_cases ha : a ∈ D
    · have h0 : ((p.map Prod.fst).filter fun x ↦ x ∉ D).count a = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ of_decide_eq_true (List.mem_filter.mp hmem).2 ha
      rw [h0]
      exact Nat.zero_le 1
    · exact (List.Sublist.count_le a List.filter_sublist).trans (hon a ha)
  obtain ⟨T, hTS, hTfree, hcard⟩ :=
    exists_mutuallyFree_subset hM ((p.map Prod.fst).filter fun x ↦ x ∉ D).toFinset
  have hlen : ((p.map Prod.fst).filter fun x ↦ x ∉ D).toFinset.card = offLen D p :=
    List.toFinset_card_of_nodup hlf
  have hk : (offLen D p + 3) / 4 ≤ T.card := by omega
  have hTl : ∀ e ∈ T, e ∈ p.map Prod.fst ∧ e ∉ D := fun e he ↦
    ⟨(List.mem_filter.mp (List.mem_toFinset.mp (hTS he))).1,
      of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (hTS he))).2⟩
  have hnd : ((p.map Prod.fst).filter (· ∈ T)).Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun a ↦ ?_
    by_cases ha : a ∈ T
    · exact (List.Sublist.count_le a List.filter_sublist).trans (hon a (hTl a ha).2)
    · have h0 : ((p.map Prod.fst).filter (· ∈ T)).count a = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ ha (of_decide_eq_true (List.mem_filter.mp hmem).2)
      rw [h0]
      exact Nat.zero_le 1
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  unfold MomentCeilingOff
  intro Ψ hΨc hΨ0 hΨf
  have h := su2_integral_walk_sq_le_window_rep hM hβ1 hβ2 hTfree hnd (fun e he ↦ (hTl e he).1)
    hΨc (fun e he V x ↦ hΨf e (hTl e he).1 (hTl e he).2 V x) hΨ0
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun V ↦ mul_nonneg (hΨ0 V) (spatW_nonneg SU2Group hw0 V)))
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2035 / 10000) (by norm_num) hk
  unfold nuC
  linarith

/-- Four is a ceiling of the second moment of every walk against every function. -/
theorem momentCeilingOff_four {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ q g, 0 ≤ w q g) (p : List (Step M)) (D : Finset (Link3D M)) :
    MomentCeilingOff w p D 4 := by
  unfold MomentCeilingOff
  intro Ψ hΨc hΨ0 _
  have cχ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p)).pow 2
  rw [← integral_const_mul]
  refine integral_mono (wmean_integrable hw hΨc cχ)
    (integrable_of_continuous_slice
      (continuous_const.mul (hΨc.mul (continuous_spatW SU2Group hw)))) fun V ↦ ?_
  have h2 : χ (walkVal p V) ^ 2 ≤ 4 := by
    have h := abs_charPlaq_le_dim SU2Group su2FundRep (walkVal p V)
    have h' : |χ (walkVal p V)| ≤ 2 := by simpa using h
    obtain ⟨h3, h4⟩ := abs_le.mp h'
    nlinarith
  have h3 : 0 ≤ Ψ V * spatW SU2Group w V := mul_nonneg (hΨ0 V) (spatW_nonneg SU2Group hw0 V)
  calc χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V
      = χ (walkVal p V) ^ 2 * (Ψ V * spatW SU2Group w V) := by ring
    _ ≤ 4 * (Ψ V * spatW SU2Group w V) := mul_le_mul_of_nonneg_right h2 h3

/-- A ceiling against the functions free of the links of the walk off `D` is a ceiling against
the functions free of all the links of the walk. -/
theorem momentCeiling_of_off {w : Plane4 → SU2Group → ℝ} {p : List (Step M)}
    {D : Finset (Link3D M)} {m : ℝ} (h : MomentCeilingOff w p D m) : MomentCeiling w p m := by
  unfold MomentCeilingOff at h
  unfold MomentCeiling
  intro Ψ hΨc hΨ0 hΨf
  exact h Ψ hΨc hΨ0 fun e he _ ↦ hΨf e he

/-- **The ceiling `ceilOff` holds for every walk**, on a slice of even sides at the window. -/
theorem momentCeilingOff_ceilOff (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (D : Finset (Link3D M)) (p : List (Step M)) :
    MomentCeilingOff (wilsonP χ β) p D (ceilOff D p) := by
  by_cases h : OnceOff D p
  · rw [ceilOff_of_onceOff h]
    exact momentCeilingOff_onceOff hM hβ1 hβ2 D h
  · have e : ceilOff D p = 4 := by
      unfold ceilOff
      simp only [h, ↓reduceIte]
    rw [e]
    exact momentCeilingOff_four (fun q ↦ continuous_wilsonP β q)
      (fun q g ↦ (wilsonP_pos β q g).le) p D

/-- The mean against the weight of the slice as an integral. -/
theorem wmean_one_right (w : Plane4 → SU2Group → ℝ) (F : (Link3D M → SU2Group) → ℝ) :
    wmean w (fun _ ↦ 1) F = ∫ V, F V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
  unfold wmean
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change F V * 1 * spatW SU2Group w V = F V * spatW SU2Group w V
  rw [mul_one]

/-- The mean of one is the total of the weight of the slice. -/
theorem wmean_one_one (w : Plane4 → SU2Group → ℝ) :
    wmean w (fun _ ↦ (1 : ℝ)) (fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) =
      ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
  unfold wmean
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change (1 : ℝ) * 1 * spatW SU2Group w V = spatW SU2Group w V
  ring

theorem continuous_oneLayer (t : ℝ) (e : Link3D M) (T : Finset (Link3D M)) :
    Continuous fun V : Link3D M → SU2Group ↦ oneLayer t e T V := by
  have e1 : (fun V : Link3D M → SU2Group ↦ oneLayer t e T V) =
      fun V ↦ ∑ A ∈ T.powerset, oneTerm t e V A := funext fun V ↦ oneLayer_eq_sum t e T V
  rw [e1]
  exact continuous_finsetSum _ fun A _ ↦ continuous_oneTerm t e A

/-- The layer with the spin one at the link `e` and the spins zero and one half at all the
other links. -/
def oneLayerAll (t : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) : ℝ :=
  oneLayer t e (Finset.univ \ {e}) V

theorem oneLayerAll_eq (t : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    oneLayerAll t e V = ∫ τ, (linkF V τ e ^ 2 - 1) *
      ∏ f ∈ Finset.univ \ {e}, (1 + 2 * t * linkF V τ f) ∂(siteHaar3D SU2Group M) := rfl

/-- The same layer with the set of the other links written as the set of all the links with `e`
erased. -/
theorem oneLayerAll_eq_erase (t : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    oneLayerAll t e V = oneLayer t e (Finset.univ.erase e) V :=
  congrArg (fun T ↦ oneLayer t e T V) (Finset.sdiff_singleton_eq_erase e Finset.univ)

theorem continuous_oneLayerAll (t : ℝ) (e : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ oneLayerAll t e V :=
  continuous_oneLayer t e _

/-- **The layer with the spin one at one link and all the other links, by the numbers of the
walks through the link**, on every slice: the statement `wmean_oneLayer_le_counts` on the set of
all the links but `e`, with a ceiling of the spin one half part of the trace. -/
theorem wmean_oneLayerAll_le (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (ν : ℕ → ℝ) (hν0 : ∀ k, 0 ≤ ν k) (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k)
    (m : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p) (hm : ∀ p, MomentCeiling w p (m p))
    (m1 : Finset (Link3D M) → List (Step M) → ℝ) (hm10 : ∀ D p, 0 ≤ m1 D p)
    (hm1 : ∀ D p, MomentCeilingOff w p D (m1 D p)) (e : Link3D M)
    (hmν : ∀ p, OnceOff {e} p → m p ≤ ν (offLen {e} p))
    (hm1ν : ∀ D p, OnceOff D p → m1 D p ≤ ν (offLen D p))
    (hpar : ∀ i : Link3D M, i ≠ e →
      (i.1 = far e ∨ far i = far e) → ¬(i.1 = e.1 ∨ far i = e.1))
    (htri : ∀ U : Finset (Link3D M), ∀ f ∈ atS U (far e), ∀ f' ∈ atS U e.1,
      oth (far e) f ≠ oth e.1 f')
    (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∑ A ∈ (Finset.univ : Finset (Link3D M)).powerset,
      wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤ E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    ∃ N : ℕ, wmean w (fun _ ↦ 1) (fun V ↦ oneLayerAll t e V) ≤
      4 / 9 * (t ^ 4 *
        (countSeries2 (coef t ν 2 2) (e, true) (e, true) N *
            countSeries2 (coef t ν 2 2) (e, true) (e, true) N +
          countSeries2 (coef t ν 4 4) (e, true) (e, true) N *
            countSeries2 (fun j ↦ t ^ j) (e, true) (e, true) N +
          countSeries2 (coef t ν 4 4) (e, false) (e, true) N *
            countSeries2 (fun j ↦ t ^ j) (e, true) (e, false) N)) *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hE' : ∀ U' : Finset (Link3D M), U' ⊆ Finset.univ \ {e} →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1) := by
    intro U' _
    have h1 : ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        ∑ A ∈ (Finset.univ : Finset (Link3D M)).powerset,
          wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powerset_mono.mpr (Finset.subset_univ U'))
        fun A _ _ ↦ wmean_nonneg hw0 (fun _ ↦ zero_le_one)
          fun V ↦ Pt_nonneg_all hloop ht V A
    exact h1.trans hE
  refine ⟨(Finset.univ \ {e} : Finset (Link3D M)).card, ?_⟩
  exact wmean_oneLayer_le_counts hloop ht hw hw0 ν hν0 hνa m hm0 hm m1 hm10 hm1 e hmν hm1ν
    (Finset.univ \ {e}) (fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self e))
    (fun i hi h ↦ hpar i
      (fun hie ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr hie)) h)
    (fun f hf f' hf' ↦ htri (Finset.univ \ {e}) f hf f' hf') E hE0 hE'

end Ceilings

/-! ## Section 3. The links at the two ends of a link of the slice of side four -/

section Ends

theorem far_eq_add {M : Fin 3 → ℕ} (e : Link3D M) :
    far e = e.1 + disp ((e.2, false) : Move) := by
  have h : far e = stepDst (stepAt e.1 ((e.2, false) : Move)) := rfl
  rw [h, stepDst_stepAt]

theorem oth_eq_add {M : Fin 3 → ℕ} {U : Finset (Link3D M)} {c : Site3D M} {f : Link3D M}
    (hf : f ∈ atS U c) : oth c f = c + disp (moveOf ((f, stB c f) : Step M)) := by
  have h1 := stepDst_stepAt (stepSrc ((f, stB c f) : Step M)) (moveOf ((f, stB c f) : Step M))
  rw [stepAt_stepSrc, stepDst_stepB, stepSrc_stepB hf] at h1
  exact h1

theorem parS_far (e : Link3D M4) : parS (far e) = (parS e.1 + 1) % 2 := by
  rw [far_eq_add, parS_add_disp]

theorem parS_oth {U : Finset (Link3D M4)} {c : Site3D M4} {f : Link3D M4}
    (hf : f ∈ atS U c) : parS (oth c f) = (parS c + 1) % 2 := by
  rw [oth_eq_add hf, parS_add_disp]

/-- **No site is joined to both ends of a link.** The other ends of a link at the far end of
`e` and of a link at the base of `e` are different sites: their parities differ. -/
theorem oth_far_ne_oth_base {U : Finset (Link3D M4)} (e : Link3D M4) {f f' : Link3D M4}
    (hf : f ∈ atS U (far e)) (hf' : f' ∈ atS U e.1) : oth (far e) f ≠ oth e.1 f' := by
  intro h
  have h1 := parS_oth hf
  have h2 := parS_oth hf'
  rw [h, h2, parS_far] at h1
  omega

/-- The displacements of two different moves are different. -/
theorem disp_injective : Function.Injective (disp : Move → Site3D M4) := by
  intro m m' h
  have h0 : coord (disp m : Site3D M4) 0 = coord (disp m' : Site3D M4) 0 := by rw [h]
  have h1 : coord (disp m : Site3D M4) 1 = coord (disp m' : Site3D M4) 1 := by rw [h]
  have h2 : coord (disp m : Site3D M4) 2 = coord (disp m' : Site3D M4) 2 := by rw [h]
  rw [coord_disp0, coord_disp0] at h0
  rw [coord_disp1, coord_disp1] at h1
  rw [coord_disp2, coord_disp2] at h2
  have key : ∀ j < 6, ∀ j' < 6, mv 0 j 0 = mv 0 j' 0 → mv 1 j 0 = mv 1 j' 0 →
      mv 2 j 0 = mv 2 j' 0 → j = j' := by decide +kernel
  exact code_injective (key _ (code_lt m) _ (code_lt m') h0 h1 h2)

/-- Two forward moves do not lead back to the site: a forward move raises the sum of the
coordinates by one modulo four. -/
theorem add_disp_add_disp_ne (x : Site3D M4) (a b : Fin 3) :
    x + disp ((a, false) : Move) + disp ((b, false) : Move) ≠ x := by
  intro h
  have key : ∀ j < 6, j % 2 = 0 → ∀ c0 c1 c2 : ℕ,
      (mv 0 j c0 + mv 1 j c1 + mv 2 j c2) % 4 = ((c0 + c1 + c2) % 4 + 1) % 4 := by
    intro j hj hje c0 c1 c2
    interval_cases j <;> simp [mv] <;> omega
  have ca : code ((a, false) : Move) % 2 = 0 := by
    have e : code ((a, false) : Move) = 2 * a.val + 0 := rfl
    omega
  have cb : code ((b, false) : Move) % 2 = 0 := by
    have e : code ((b, false) : Move) = 2 * b.val + 0 := rfl
    omega
  have s1 := key _ (code_lt ((a, false) : Move)) ca (coord x 0) (coord x 1) (coord x 2)
  have s2 := key _ (code_lt ((b, false) : Move)) cb
    (coord (x + disp ((a, false) : Move)) 0) (coord (x + disp ((a, false) : Move)) 1)
    (coord (x + disp ((a, false) : Move)) 2)
  rw [← coord_add_disp0, ← coord_add_disp1, ← coord_add_disp2] at s1 s2
  rw [h] at s2
  omega

/-- **No double link.** On the slice of side four a link other than `e` with an end at the far
end of `e` has no end at the base of `e`. -/
theorem no_double_link {e i : Link3D M4} (hie : i ≠ e) (h : i.1 = far e ∨ far i = far e) :
    ¬(i.1 = e.1 ∨ far i = e.1) := by
  have hloop : far e ≠ e.1 := far_ne_of_two_le (fun _ ↦ by norm_num) e
  rintro (h2 | h2)
  · rcases h with h1 | h1
    · exact hloop (h1.symm.trans h2)
    · rw [far_eq_add, far_eq_add, h2] at h1
      have h3 := disp_injective (add_left_cancel h1)
      exact hie (Prod.ext h2 (congrArg Prod.fst h3))
  · rcases h with h1 | h1
    · rw [far_eq_add, h1, far_eq_add] at h2
      exact add_disp_add_disp_ne e.1 e.2 i.2 h2
    · exact hloop (h1.symm.trans h2)

end Ends

/-! ## Section 4. The numbers of the walks with no backtracking through a link -/

section Tables

theorem src_add_disp {M : Fin 3 → ℕ} (s : Step M) :
    stepSrc s + disp (moveOf s) = stepDst s := by
  have h := stepDst_stepAt (stepSrc s) (moveOf s)
  rw [stepAt_stepSrc] at h
  exact h.symm

/-- **The number of the walks between two steps of the slice of side four** is an entry of the
table of the transfer. -/
theorem nbCount_eq_rdT (s0 s : Step M4) (n : ℕ) :
    nbCount s0 s n = rdT (runT (code (moveOf s0)) n) (code (moveOf s))
      (coord (stepDst s - stepSrc s0) 0) (coord (stepDst s - stepSrc s0) 1)
      (coord (stepDst s - stepSrc s0) 2) := by
  have h1 := sum_closesW_eq s0 n (stepSrc s) (moveOf s)
  rw [stepAt_stepSrc] at h1
  have h2 : sumLists n (pathW s0 (stepSrc s) (moveOf s)) =
      sumLists n (mcloseW (moveOf s0) (moveOf s) (stepDst s - stepSrc s0)) := by
    refine sumLists_congr fun ms ↦ ?_
    have h3 := pathW_stepAt (stepSrc s0) (moveOf s0) ms (stepSrc s) (moveOf s)
    rw [stepAt_stepSrc, src_add_disp] at h3
    exact h3
  unfold nbCount
  rw [h1, h2, sum_mcloseW_eq_rdT]

/-- The closed walks that start with a step. -/
theorem nbCount_loop (s : Step M4) (n : ℕ) : nbCount s s n = startF n (code (moveOf s)) := by
  have hx : stepDst s - stepSrc s = disp (moveOf s) := by
    rw [← src_add_disp]
    exact add_sub_cancel_left _ _
  have h := nbCount_eq_rdT s s n
  rw [hx, coord_disp0, coord_disp1, coord_disp2] at h
  exact h

/-- The numbers of the closed walks with no backtracking that start with a given step, by the
number of the steps after the first: the odd numbers 3 to 49. -/
def loopTab (n : ℕ) : ℕ :=
  if n = 3 then 5 else if n = 5 then 80 else if n = 7 then 1985 else if n = 9 then 50560 else
  if n = 11 then 1275765 else if n = 13 then 31773840 else if n = 15 then 794805345 else
  if n = 17 then 19868097920 else if n = 19 then 496704278725 else
  if n = 21 then 12417632510800 else if n = 23 then 310440890663905 else
  if n = 25 then 7761021228180480 else if n = 27 then 194025538235408885 else
  if n = 29 then 4850638405630754960 else if n = 31 then 121265960230793241665 else
  if n = 33 then 3031649005901701162240 else if n = 35 then 75791225147678892970245 else
  if n = 37 then 1894780628691017606410320 else if n = 39 then 47369515717369853726282625 else
  if n = 41 then 1184237892933414350928387200 else
  if n = 43 then 29605947323337766453104546805 else
  if n = 45 then 740148683083437332431140660880 else
  if n = 47 then 18503717077085935962212863610785 else
  if n = 49 then 462592926927148537817856933279360 else 0

/-- The numbers of the walks with no backtracking from an end of a link back to that end, the
link being the step before the first and the step after the last, by the number of the steps:
the even numbers 4 to 50. -/
def backTab (n : ℕ) : ℕ :=
  if n = 4 then 20 else if n = 6 then 420 else if n = 8 then 10040 else if n = 10 then 252440 else
  if n = 12 then 6365260 else if n = 14 then 158921660 else if n = 16 then 3973829680 else
  if n = 18 then 99341540080 else if n = 20 then 2483524815300 else
  if n = 22 then 62088154119700 else if n = 24 then 1552204333254120 else
  if n = 26 then 38805106578992520 else if n = 28 then 970127685836598140 else
  if n = 30 then 24253192051706010540 else if n = 32 then 606329801181703019360 else
  if n = 34 then 15158245029515319745760 else if n = 36 then 378956125738292170609780 else
  if n = 38 then 9473903143455531278690180 else if n = 40 then 236847578586757071298581400 else
  if n = 42 then 5921189464667442760206455800 else
  if n = 44 then 148029736616688279613450466220 else
  if n = 46 then 3700743415417190727791814974620 else
  if n = 48 then 92518585385429697487810529316240 else
  if n = 50 then 2312964634635742638710480379698640 else 0

set_option maxHeartbeats 16000000 in
-- the kernel evaluates the transfer of the lists of moves through a link to the length fifty
theorem tables_to_fifty : ∀ n < 51,
    (startF n 1 = loopTab n ∧ startF n 3 = loopTab n ∧ startF n 5 = loopTab n) ∧
    (rdT (runT 0 n) 1 0 0 0 = backTab n ∧ rdT (runT 2 n) 3 0 0 0 = backTab n ∧
      rdT (runT 4 n) 5 0 0 0 = backTab n) ∧
    (rdT (runT 1 n) 0 0 0 0 = backTab n ∧ rdT (runT 3 n) 2 0 0 0 = backTab n ∧
      rdT (runT 5 n) 4 0 0 0 = backTab n) := by
  decide +kernel

/-- The tables at the moves along an axis. -/
theorem tables_of_axis (a : Fin 3) {n : ℕ} (hn : n < 51) :
    startF n (code ((a, true) : Move)) = loopTab n ∧
      rdT (runT (code ((a, false) : Move)) n) (code ((a, true) : Move)) 0 0 0 = backTab n ∧
      rdT (runT (code ((a, true) : Move)) n) (code ((a, false) : Move)) 0 0 0 = backTab n := by
  obtain ⟨⟨l1, l3, l5⟩, ⟨i0, i2, i4⟩, o1, o3, o5⟩ := tables_to_fifty n hn
  fin_cases a
  · exact ⟨l1, i0, o1⟩
  · exact ⟨l3, i2, o3⟩
  · exact ⟨l5, i4, o5⟩

/-- **The numbers of the walks with no backtracking through a link of the slice of side four**,
to the length fifty: the closed walks that start with the link, and the walks from an end of the
link back to it. -/
theorem nbCount_through (e : Link3D M4) {n : ℕ} (hn : n < 51) :
    nbCount ((e, true) : Step M4) (e, true) n = loopTab n ∧
      nbCount ((e, false) : Step M4) (e, true) n = backTab n ∧
      nbCount ((e, true) : Step M4) (e, false) n = backTab n := by
  obtain ⟨hl, hi, ho⟩ := tables_of_axis e.2 hn
  refine ⟨?_, ?_, ?_⟩
  · have h := nbCount_loop ((e, true) : Step M4) n
    exact h.trans hl
  · have hx : stepDst ((e, true) : Step M4) - stepSrc ((e, false) : Step M4) = 0 := sub_self _
    have h := nbCount_eq_rdT ((e, false) : Step M4) (e, true) n
    rw [hx, coord_zero, coord_zero, coord_zero] at h
    exact h.trans hi
  · have hx : stepDst ((e, false) : Step M4) - stepSrc ((e, true) : Step M4) = 0 := sub_self _
    have h := nbCount_eq_rdT ((e, true) : Step M4) (e, false) n
    rw [hx, coord_zero, coord_zero, coord_zero] at h
    exact h.trans ho

end Tables

/-! ## Section 5. The five series -/

section Series

theorem tail_le : (8095 / 10000 : ℝ) ^ 49 / (1 - 8095 / 10000) ≤ 16701 / 100000000 := by
  norm_num

/-- **A series over the numbers of the walks between two steps, by a table to the length fifty
and five steps after a step from there on.** -/
theorem countSeries2_le_head_tail {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (c : ℕ → ℝ)
    (hc0 : ∀ j, 0 ≤ c j) (hac : ∀ j, a j ≤ (1619 / 10000 : ℝ) ^ j * c j) {C : ℝ}
    (hC : ∀ j, 49 ≤ j → c j ≤ C) (ρ σ : Step M4) (tab : ℕ → ℕ)
    (htab : ∀ n, n < 51 → nbCount ρ σ n = tab n) {Hd : ℝ}
    (hHd : ∑ j ∈ Finset.range 49, (1619 / 10000 : ℝ) ^ j * c j * (tab (j + 2) : ℝ) ≤ Hd)
    (N : ℕ) :
    countSeries2 a ρ σ N ≤ Hd + 25 * C * (16701 / 100000000) := by
  have hC0 : 0 ≤ C := (hc0 49).trans (hC 49 le_rfl)
  have h25 : (0 : ℝ) ≤ 25 * C := mul_nonneg (by norm_num) hC0
  have hA : ∑ j ∈ Finset.range 49, a j * (nbCount ρ σ (j + 2) : ℝ) ≤ Hd := by
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hHd
    have hj' : j + 2 < 51 := by
      have := Finset.mem_range.mp hj
      omega
    rw [htab _ hj']
    exact mul_le_mul_of_nonneg_right (hac j) (Nat.cast_nonneg _)
  have hB : ∑ j ∈ Finset.Ico 49 (N + 1), a j * (nbCount ρ σ (j + 2) : ℝ) ≤
      25 * C * (16701 / 100000000) := by
    have h1 : ∑ j ∈ Finset.Ico 49 (N + 1), a j * (nbCount ρ σ (j + 2) : ℝ) ≤
        ∑ j ∈ Finset.Ico 49 (N + 1), 25 * C * (8095 / 10000 : ℝ) ^ j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj49 := (Finset.mem_Ico.mp hj).1
      have hn : (nbCount ρ σ (j + 2) : ℝ) ≤ 25 * 5 ^ j := by
        have h' : (nbCount ρ σ (j + 2) : ℝ) ≤ ((5 ^ (j + 2) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (nbCount_le ρ σ (j + 2))
        have e5 : ((5 ^ (j + 2) : ℕ) : ℝ) = 25 * 5 ^ j := by
          push_cast
          ring
        rw [e5] at h'
        exact h'
      have hpj : (0 : ℝ) ≤ (1619 / 10000 : ℝ) ^ j := by positivity
      have h8 : (8095 / 10000 : ℝ) = 5 * (1619 / 10000) := by norm_num
      calc a j * (nbCount ρ σ (j + 2) : ℝ)
          ≤ (1619 / 10000 : ℝ) ^ j * C * (25 * 5 ^ j) :=
            mul_le_mul ((hac j).trans (mul_le_mul_of_nonneg_left (hC j hj49) hpj)) hn
              (Nat.cast_nonneg _) (mul_nonneg hpj hC0)
        _ = 25 * C * (8095 / 10000 : ℝ) ^ j := by
            rw [h8, mul_pow]
            ring
    have h2 : ∑ j ∈ Finset.Ico 49 (N + 1), (8095 / 10000 : ℝ) ^ j ≤
        (8095 / 10000 : ℝ) ^ 49 / (1 - 8095 / 10000) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    rw [← Finset.mul_sum] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 h25).trans
      (mul_le_mul_of_nonneg_left tail_le h25))
  rcases le_total 49 (N + 1) with hN | hN
  · have hsplit : countSeries2 a ρ σ N =
        ∑ j ∈ Finset.range 49, a j * (nbCount ρ σ (j + 2) : ℝ) +
          ∑ j ∈ Finset.Ico 49 (N + 1), a j * (nbCount ρ σ (j + 2) : ℝ) := by
      unfold countSeries2
      exact (Finset.sum_range_add_sum_Ico _ hN).symm
    rw [hsplit]
    exact add_le_add hA hB
  · have h1 : countSeries2 a ρ σ N ≤
        ∑ j ∈ Finset.range 49, a j * (nbCount ρ σ (j + 2) : ℝ) := by
      unfold countSeries2
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
        fun j _ _ ↦ mul_nonneg (ha0 j) (Nat.cast_nonneg _)
    have h0 : (0 : ℝ) ≤ 25 * C * (16701 / 100000000) := mul_nonneg h25 (by norm_num)
    linarith

theorem head_one_le :
    ∑ j ∈ Finset.range 49, (1619 / 10000 : ℝ) ^ j * (nuC (2 + j) / 2) *
      (loopTab (j + 2) : ℝ) ≤ 118497 / 100000 := by
  norm_num [Finset.sum_range_succ, loopTab, nuC]

theorem head_two_le :
    ∑ j ∈ Finset.range 49, (1619 / 10000 : ℝ) ^ j * (nuC (4 + j) / 4) *
      (loopTab (j + 2) : ℝ) ≤ 244039 / 500000 := by
  norm_num [Finset.sum_range_succ, loopTab, nuC]

theorem head_three_le :
    ∑ j ∈ Finset.range 49, (1619 / 10000 : ℝ) ^ j * 1 * (loopTab (j + 2) : ℝ) ≤
      359869 / 200000 := by
  norm_num [Finset.sum_range_succ, loopTab]

theorem head_four_le :
    ∑ j ∈ Finset.range 49, (1619 / 10000 : ℝ) ^ j * (nuC (4 + j) / 4) *
      (backTab (j + 2) : ℝ) ≤ 14503 / 40000 := by
  norm_num [Finset.sum_range_succ, backTab, nuC]

theorem head_five_le :
    ∑ j ∈ Finset.range 49, (1619 / 10000 : ℝ) ^ j * 1 * (backTab (j + 2) : ℝ) ≤
      670501 / 500000 := by
  norm_num [Finset.sum_range_succ, backTab]

/-- **The five series of the walks through a link of the slice of side four**, for
`0 ≤ t ≤ 0.1619`. -/
theorem series_side_four_le (e : Link3D M4) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000)
    (N : ℕ) :
    countSeries2 (coef t nuC 2 2) ((e, true) : Step M4) (e, true) N ≤ 1189146 / 1000000 ∧
    countSeries2 (coef t nuC 4 4) ((e, true) : Step M4) (e, true) N ≤ 490166 / 1000000 ∧
    countSeries2 (fun j ↦ t ^ j) ((e, true) : Step M4) (e, true) N ≤ 1803521 / 1000000 ∧
    countSeries2 (coef t nuC 4 4) ((e, false) : Step M4) (e, true) N ≤ 364663 / 1000000 ∧
    countSeries2 (fun j ↦ t ^ j) ((e, true) : Step M4) (e, false) N ≤ 1345178 / 1000000 := by
  have hL : ∀ n, n < 51 → nbCount ((e, true) : Step M4) (e, true) n = loopTab n :=
    fun n hn ↦ (nbCount_through e hn).1
  have hI : ∀ n, n < 51 → nbCount ((e, false) : Step M4) (e, true) n = backTab n :=
    fun n hn ↦ (nbCount_through e hn).2.1
  have hO : ∀ n, n < 51 → nbCount ((e, true) : Step M4) (e, false) n = backTab n :=
    fun n hn ↦ (nbCount_through e hn).2.2
  have hp : ∀ j : ℕ, t ^ j ≤ (1619 / 10000 : ℝ) ^ j := fun j ↦ pow_le_pow_left₀ ht0 ht j
  have c2 : ∀ j : ℕ, coef t nuC 2 2 j ≤ (1619 / 10000 : ℝ) ^ j * (nuC (2 + j) / 2) := by
    intro j
    change t ^ j * (nuC (2 + j) / 2) ≤ (1619 / 10000 : ℝ) ^ j * (nuC (2 + j) / 2)
    exact mul_le_mul_of_nonneg_right (hp j) (div_nonneg (nuC_nonneg _) (by norm_num))
  have c4 : ∀ j : ℕ, coef t nuC 4 4 j ≤ (1619 / 10000 : ℝ) ^ j * (nuC (4 + j) / 4) := by
    intro j
    change t ^ j * (nuC (4 + j) / 4) ≤ (1619 / 10000 : ℝ) ^ j * (nuC (4 + j) / 4)
    exact mul_le_mul_of_nonneg_right (hp j) (div_nonneg (nuC_nonneg _) (by norm_num))
  have c1 : ∀ j : ℕ, t ^ j ≤ (1619 / 10000 : ℝ) ^ j * 1 := fun j ↦ by
    rw [mul_one]
    exact hp j
  have n2 : ∀ j : ℕ, 0 ≤ nuC (2 + j) / 2 := fun j ↦
    div_nonneg (nuC_nonneg _) (by norm_num)
  have n4 : ∀ j : ℕ, 0 ≤ nuC (4 + j) / 4 := fun j ↦
    div_nonneg (nuC_nonneg _) (by norm_num)
  have k2 : ∀ j : ℕ, 49 ≤ j → nuC (2 + j) / 2 ≤ 1 := fun j _ ↦ by
    have h := nuC_le_two (k := 2 + j) (by omega)
    linarith
  have k4 : ∀ j : ℕ, 49 ≤ j → nuC (4 + j) / 4 ≤ 1 / 2 := fun j _ ↦ by
    have h := nuC_le_two (k := 4 + j) (by omega)
    linarith
  have k1 : ∀ j : ℕ, 49 ≤ j → (1 : ℝ) ≤ 1 := fun _ _ ↦ le_rfl
  have a2 : ∀ j : ℕ, 0 ≤ coef t nuC 2 2 j := fun j ↦
    coef_nonneg ht0 nuC_nonneg 2 (by norm_num) 2 j
  have a4 : ∀ j : ℕ, 0 ≤ coef t nuC 4 4 j := fun j ↦
    coef_nonneg ht0 nuC_nonneg 4 (by norm_num) 4 j
  have a1 : ∀ j : ℕ, 0 ≤ t ^ j := fun j ↦ pow_nonneg ht0 j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (countSeries2_le_head_tail (a := coef t nuC 2 2) a2 (fun j ↦ nuC (2 + j) / 2) n2 c2
      k2 _ _ loopTab hL head_one_le N).trans (by norm_num)
  · exact (countSeries2_le_head_tail (a := coef t nuC 4 4) a4 (fun j ↦ nuC (4 + j) / 4) n4 c4
      k4 _ _ loopTab hL head_two_le N).trans (by norm_num)
  · exact (countSeries2_le_head_tail (a := fun j ↦ t ^ j) a1 (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) c1 k1 _ _ loopTab hL head_three_le N).trans (by norm_num)
  · exact (countSeries2_le_head_tail (a := coef t nuC 4 4) a4 (fun j ↦ nuC (4 + j) / 4) n4 c4
      k4 _ _ backTab hI head_four_le N).trans (by norm_num)
  · exact (countSeries2_le_head_tail (a := fun j ↦ t ^ j) a1 (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) c1 k1 _ _ backTab hO head_five_le N).trans (by norm_num)

/-- The number of the statement from the five numbers of the series. -/
theorem number_of_series {t S1 S2 S3 S4 S5 W : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000)
    (n1 : 0 ≤ S1) (n2 : 0 ≤ S2) (n3 : 0 ≤ S3) (n4 : 0 ≤ S4) (n5 : 0 ≤ S5)
    (h1 : S1 ≤ 1189146 / 1000000) (h2 : S2 ≤ 490166 / 1000000) (h3 : S3 ≤ 1803521 / 1000000)
    (h4 : S4 ≤ 364663 / 1000000) (h5 : S5 ≤ 1345178 / 1000000) (hW : 0 ≤ W) :
    4 / 9 * (t ^ 4 * (S1 * S1 + S2 * S3 + S4 * S5)) * (131656 / 100000 * W) ≤
      11211 / 10000000 * W := by
  have hb : S1 * S1 + S2 * S3 + S4 * S5 ≤
      1189146 / 1000000 * (1189146 / 1000000) + 490166 / 1000000 * (1803521 / 1000000) +
        364663 / 1000000 * (1345178 / 1000000) :=
    add_le_add (add_le_add (mul_le_mul h1 h1 n1 (by norm_num))
      (mul_le_mul h2 h3 n3 (by norm_num))) (mul_le_mul h4 h5 n5 (by norm_num))
  have hb0 : 0 ≤ S1 * S1 + S2 * S3 + S4 * S5 :=
    add_nonneg (add_nonneg (mul_nonneg n1 n1) (mul_nonneg n2 n3)) (mul_nonneg n4 n5)
  have ht4 : t ^ 4 ≤ (1619 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht 4
  have hp : t ^ 4 * (S1 * S1 + S2 * S3 + S4 * S5) ≤ (1619 / 10000 : ℝ) ^ 4 *
      (1189146 / 1000000 * (1189146 / 1000000) + 490166 / 1000000 * (1803521 / 1000000) +
        364663 / 1000000 * (1345178 / 1000000)) :=
    mul_le_mul ht4 hb hb0 (by positivity)
  have hc : 4 / 9 * ((1619 / 10000 : ℝ) ^ 4 *
      (1189146 / 1000000 * (1189146 / 1000000) + 490166 / 1000000 * (1803521 / 1000000) +
        364663 / 1000000 * (1345178 / 1000000))) * (131656 / 100000) ≤ 11211 / 10000000 := by
    norm_num
  have h6 : 4 / 9 * (t ^ 4 * (S1 * S1 + S2 * S3 + S4 * S5)) * (131656 / 100000) ≤
      11211 / 10000000 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
      (by norm_num)) hc
  calc 4 / 9 * (t ^ 4 * (S1 * S1 + S2 * S3 + S4 * S5)) * (131656 / 100000 * W)
      = 4 / 9 * (t ^ 4 * (S1 * S1 + S2 * S3 + S4 * S5)) * (131656 / 100000) * W := by ring
    _ ≤ 11211 / 10000000 * W := mul_le_mul_of_nonneg_right h6 hW

/-- **The number of the bound of the layer with the spin one at a link of the slice of side
four**, at every number `N` of other links, for `0 ≤ t ≤ 0.1619`. -/
theorem bracket_side_four_le (e : Link3D M4) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000)
    (N : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    4 / 9 * (t ^ 4 *
      (countSeries2 (coef t nuC 2 2) ((e, true) : Step M4) (e, true) N *
          countSeries2 (coef t nuC 2 2) ((e, true) : Step M4) (e, true) N +
        countSeries2 (coef t nuC 4 4) ((e, true) : Step M4) (e, true) N *
          countSeries2 (fun j ↦ t ^ j) ((e, true) : Step M4) (e, true) N +
        countSeries2 (coef t nuC 4 4) ((e, false) : Step M4) (e, true) N *
          countSeries2 (fun j ↦ t ^ j) ((e, true) : Step M4) (e, false) N)) *
        (131656 / 100000 * W) ≤ 11211 / 10000000 * W := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := series_side_four_le e ht0 ht N
  have n1 := countSeries2_nonneg (a := coef t nuC 2 2)
    (fun j ↦ coef_nonneg ht0 nuC_nonneg 2 (by norm_num) 2 j) ((e, true) : Step M4) (e, true) N
  have n2 := countSeries2_nonneg (a := coef t nuC 4 4)
    (fun j ↦ coef_nonneg ht0 nuC_nonneg 4 (by norm_num) 4 j) ((e, true) : Step M4) (e, true) N
  have n3 := countSeries2_nonneg (a := fun j ↦ t ^ j)
    (fun j ↦ pow_nonneg ht0 j) ((e, true) : Step M4) (e, true) N
  have n4 := countSeries2_nonneg (a := coef t nuC 4 4)
    (fun j ↦ coef_nonneg ht0 nuC_nonneg 4 (by norm_num) 4 j) ((e, false) : Step M4) (e, true)
    N
  have n5 := countSeries2_nonneg (a := fun j ↦ t ^ j)
    (fun j ↦ pow_nonneg ht0 j) ((e, true) : Step M4) (e, false) N
  exact number_of_series ht0 ht n1 n2 n3 n4 n5 s1 s2 s3 s4 s5 hW

end Series

/-! ## Section 6. The statement -/

section Statement

/-- The layer with the spin one at one link, as a mean against the weight of the slice. -/
theorem wmean_oneLayer_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (e : Link3D M4) :
    wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ oneLayerAll (spinLevel 1 β) e V) ≤
      11211 / 10000000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have ht : spinLevel 1 β ≤ 1619 / 10000 := level_one_window_le hβ0 hβ2
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ dvd_mul_right 2 2
  have hloop : ∀ i : Link3D M4, far i ≠ i.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hW0 : 0 ≤ wmean (wilsonP χ β) (fun _ ↦ (1 : ℝ))
      (fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ)) :=
    wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have e1 : ∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset,
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ Pt (spinLevel 1 β) V A) =
      ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
    rw [← wmean_sum hw continuous_const _ (fun A V ↦ Pt (spinLevel 1 β) V A)
      fun A ↦ continuous_Pt (spinLevel 1 β) A]
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset,
      Pt (spinLevel 1 β) V A) * 1 * spatW SU2Group (wilsonP χ β) V =
        halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
    rw [halfLayer_eq_sum, mul_one]
  have hE : ∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset,
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ Pt (spinLevel 1 β) V A) ≤
      131656 / 100000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [e1, wmean_one_one]
    exact halfLayer_side_four_window_le8 hβ1 hβ2
  obtain ⟨N, hN⟩ := wmean_oneLayerAll_le hloop ht0 hw hw0 nuC nuC_nonneg nuC_anti
    (ceilOff {e}) (ceilOff_nonneg {e})
    (fun p ↦ momentCeiling_of_off (momentCeilingOff_ceilOff hM hβ1 hβ2 {e} p))
    ceilOff ceilOff_nonneg (fun D p ↦ momentCeilingOff_ceilOff hM hβ1 hβ2 D p) e
    (fun p hp ↦ le_of_eq (ceilOff_of_onceOff hp))
    (fun D p hp ↦ le_of_eq (ceilOff_of_onceOff hp))
    (fun i hie h ↦ no_double_link hie h)
    (fun U f hf f' hf' ↦ oth_far_ne_oth_base e hf hf')
    (131656 / 100000) (by norm_num) hE
  exact hN.trans (bracket_side_four_le e ht0 ht N hW0)

/-- **The layer with the spin one at one link on the slice of side four, at the window of the
first rung.** For every link `e`: the integral over the gauge members of the sites of
`(x_e ^ 2 - 1)` times the product over the other links of `1 + 2 t x_f`, with `x_f` the bond of
the link `f` and `t` the level of the spin one half, against the weight of the slice, is at most
`11211 / 10000000` times the total of the weight. -/
theorem oneLayer_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (e : Link3D M4) :
    ∫ V, oneLayerAll (spinLevel 1 β) e V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      11211 / 10000000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have h := wmean_oneLayer_side_four_window_le hβ1 hβ2 e
  rw [wmean_one_one, wmean_one_right] at h
  exact h

/-- **The leading term of the part of the trace of one step with a spin from one on a link**,
on the slice of side four at the window of the first rung: the sum over the links `e` of the
layer with the spin one at `e`, with its level `3 * spinLevel 2 β`, against the weight of the
slice, is at most `1139 / 100000` times the total of the weight. -/
theorem lead_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) :
    ∫ V, (∑ e : Link3D M4, 3 * spinLevel 2 β *
        oneLayerAll (spinLevel 1 β) e V) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      1139 / 100000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ0 : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hs0 : 0 ≤ spinLevel 2 β := level_two_nonneg hβ0 (by linarith)
  have hs : spinLevel 2 β ≤ 1763 / 100000 :=
    (le_abs_self _).trans (level_two_window_le hβ0 hβ2)
  have hW0 : 0 ≤ wmean (wilsonP χ β) (fun _ ↦ (1 : ℝ))
      (fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ)) :=
    wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hper : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ 3 * spinLevel 2 β * oneLayerAll (spinLevel 1 β) e V) ≤
      3 * (1763 / 100000) * (11211 / 10000000) *
        wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
    intro e
    rw [wmean_const_mul (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ oneLayerAll (spinLevel 1 β) e V) (3 * spinLevel 2 β)]
    have h := wmean_oneLayer_side_four_window_le hβ1 hβ2 e
    have hc : 0 ≤ 11211 / 10000000 *
        wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) :=
      mul_nonneg (by norm_num) hW0
    calc 3 * spinLevel 2 β * wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ oneLayerAll (spinLevel 1 β) e V)
        ≤ 3 * spinLevel 2 β * (11211 / 10000000 *
            wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1)) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) hs0)
      _ ≤ 3 * (1763 / 100000) * (11211 / 10000000 *
            wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hc
      _ = 3 * (1763 / 100000) * (11211 / 10000000) *
            wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by ring
  have hsum := wmean_sum hw
    (continuous_const : Continuous fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ))
    (Finset.univ : Finset (Link3D M4))
    (fun e V ↦ 3 * spinLevel 2 β * oneLayerAll (spinLevel 1 β) e V)
    (fun e ↦ continuous_const.mul (continuous_oneLayerAll (spinLevel 1 β) e))
  have hle : ∑ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ 3 * spinLevel 2 β * oneLayerAll (spinLevel 1 β) e V) ≤
      ∑ _e : Link3D M4, 3 * (1763 / 100000) * (11211 / 10000000) *
        wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) :=
    Finset.sum_le_sum fun e _ ↦ hper e
  rw [Finset.sum_const, Finset.card_univ, card_link_four, nsmul_eq_mul] at hle
  have hnum : ((192 : ℕ) : ℝ) * (3 * (1763 / 100000) * (11211 / 10000000) *
      wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1)) ≤
      1139 / 100000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
    have hk : ((192 : ℕ) : ℝ) * (3 * (1763 / 100000) * (11211 / 10000000)) ≤ 1139 / 100000 := by
      norm_num
    calc ((192 : ℕ) : ℝ) * (3 * (1763 / 100000) * (11211 / 10000000) *
          wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1))
        = ((192 : ℕ) : ℝ) * (3 * (1763 / 100000) * (11211 / 10000000)) *
          wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by ring
      _ ≤ 1139 / 100000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) :=
          mul_le_mul_of_nonneg_right hk hW0
  have hall := hsum.le.trans (hle.trans hnum)
  rw [wmean_one_one, wmean_one_right] at hall
  exact hall

end Statement

end

end Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D
