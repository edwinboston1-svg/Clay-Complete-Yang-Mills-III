/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreeBondsThroughALinkOfSU2ByTheSeriesOfTheWalksSummedOverTheLinksAtItsEnds4D
import Aperanton.LayerWithTheSpinOneAtOneLinkOnTheSliceOfSideFourAtTheWindowIsAtMostANumber4D
import Aperanton.LayerOfSU2CutAtTheSpinThreeSplitByTheFirstTwoLinksInARank4D

/-!
# One link at a spin from three halves, summed over the links of the slice of side four

Namespace `Aperanton.OneLinkAtASpinFromThreeHalvesOnTheSliceOfSideFour4D`.

`oneJ β e V` (the split of the cut layer) is the integral over the gauge members of the part of
the weight of the link `e` with the spins three halves to three times the parts of the spins
zero and one half on the other links. On the slice of side four at the window
`0.32956 ≤ β ≤ 0.32957`:

* `sum_oneJ_side_four_window_le`: THE STATEMENT. The sum over the 192 links `e` of the integral
  of `oneJ β e` against the weight of the slice is at most `303 / 1000000` times the total of
  the weight.
* `sum_oneJ_side_four_window_le_halfLayer`: the same against the integral of the spin one half
  part of the trace.
* `oneJ_side_four_window_le`: for every link the integral is at most `1578 / 1000000000` times
  the total.

## What it proves on every slice
* `nbCount_rev`: the number of the walks with no backtracking of `n` steps after the step `s`
  that the step `s0` may follow is the number of those after the reverse of `s0` that the reverse
  of `s` may follow (`followsW_rev`, `countSeries2_rev`).
* `cTT_le`, `cFT_le`, `cTF_le`, `cFF_le`: the four sums of the series between the steps of the
  legs of a bond through `e` are at most the four series of the walks through `e` itself, from a
  direction of `e` to a direction of `e`.
* `rJ_sub_eq`, `oneJ_eq_sum_spins`, `wmean_oneJ_eq`: `oneJ β e V` is the sum over
  `m = 3, 4, 5, 6` of `cJ β m` times the sum over the subsets `A` of the other links of
  `spinS t e V m A ∅`, and its mean against the weight is the sum of `cJ β m` times
  `SP w t e m` at the set of the other links.
* `momentCeilingOff_mono`: a ceiling off a set of links is a ceiling off every smaller set;
  `ceilOff_le_of_off`: `ceilOff` is at most `1.6105` at a walk that meets every link off the set
  at most once and holds one.

## On the slice of side four at the window
* `standing_side_four`: the standing hypotheses of the three bonds through a link hold with
  `ν = 1.6105` and `E = 1.31656` at the set of the links other than `e`.
* `series_back_side_four_le`: the two series from the forward direction of `e`.
* `S6_side_four_le`: `S6 ≤ 12.1351`; `SP_three_side_four_le`: the spin three halves at `e` is
  at most `63938 / 1000000000` of the total; `SP_crude_side_four_le` with `crude_number_four`,
  `crude_number_five`, `SP_six_side_four_le`: the spins two, five halves and three by the bound
  of a bond, at most five other links at each end of `e`.

The field it works towards: the hypothesis `h` of `su2_first_rung_from_tenth_of_rest`
(root 2101): its first sum.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.OneLinkAtASpinFromThreeHalvesOnTheSliceOfSideFour4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D
open Aperanton.WeightsByTheNumbersOfWalks4D
open Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (level_one_window_le card_link_four)
open Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D (halfLayer_side_four_window_le8)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D
open Aperanton.BondsThroughALinkByTheNumbersOfWalks4D
open Aperanton.SpinOfALinkOverTheSetsOfLinks4D
open Aperanton.ThreeBondsThroughALinkByTheSeries4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
  (oneJ oneJ_eq cJ_three_window_le cJ_four_window_le cJ_five_window_le cJ_nonneg)
open Aperanton.CutOfTheSpinsAboveThree4D (cJ rJ cJ_eq)
open Aperanton.ConeOfTheSpinCharacters4D (sP)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The walks in the other direction -/

section Reverse

variable {M : Fin 3 → ℕ}

theorem rev_rev (s : Step M) : revStep (revStep s) = s := by
  rcases s with ⟨l, b⟩
  cases b <;> rfl

/-- A step may follow a step exactly when the reverse of the first may follow the reverse of
the second. -/
theorem followsW_rev (s t : Step M) : followsW (revStep t) (revStep s) = followsW s t := by
  simp only [followsW, stepDst_revStep, stepSrc_revStep, rev_rev]
  exact if_congr ⟨fun h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩,
    fun h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩ rfl rfl

variable [∀ a, NeZero (M a)]

/-- **The walks in the other direction.** -/
theorem nbCount_rev : ∀ (n : ℕ) (s0 s : Step M),
    nbCount (revStep s) (revStep s0) n = nbCount s0 s n
  | 0, s0, s => by
      rw [nbCount_zero, nbCount_zero]
      exact followsW_rev s s0
  | n + 1, s0, s => by
      rw [nbCount_succ_last (revStep s) (revStep s0) n, nbCount_succ s0 s n]
      refine Fintype.sum_equiv (Function.Involutive.toPerm revStep rev_rev) _ _ fun x ↦ ?_
      have h1 : followsW x (revStep s) = followsW s (revStep x) := by
        have h := followsW_rev s (revStep x)
        rwa [rev_rev] at h
      have h2 : nbCount x (revStep s0) n = nbCount s0 (revStep x) n := by
        have h := nbCount_rev n s0 (revStep x)
        rwa [rev_rev] at h
      change followsW x (revStep s) * nbCount x (revStep s0) n =
        followsW s (revStep x) * nbCount s0 (revStep x) n
      rw [h1, h2]

theorem countSeries2_rev (a : ℕ → ℝ) (ρ σ : Step M) (n : ℕ) :
    countSeries2 a (revStep σ) (revStep ρ) n = countSeries2 a ρ σ n := by
  unfold countSeries2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [nbCount_rev]

end Reverse

/-! ## Section 2. The four sums by the series of the walks through the link -/

section FourSums

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem cTT_nonneg {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) :
    0 ≤ cTT t N e I J := by
  unfold cTT
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pS_nonneg ht N _ _

theorem cFT_nonneg {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (e : Link3D M) (J : Finset (Link3D M)) :
    0 ≤ cFT t N e J := by
  unfold cFT
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pS_nonneg ht N _ _

theorem cTF_nonneg {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (e : Link3D M) (I : Finset (Link3D M)) :
    0 ≤ cTF t N e I := by
  unfold cTF
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pS_nonneg ht N _ _

theorem cFF_nonneg {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (e : Link3D M) (I J : Finset (Link3D M)) :
    0 ≤ cFF t N e I J := by
  unfold cFF
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pS_nonneg ht N _ _

/-- The walks from the base of `e` to its far end are among the walks after `e` taken against
its direction that `e` against its direction may follow. -/
theorem cTT_le (e : Link3D M) {t : ℝ} (ht : 0 ≤ t) {U : Finset (Link3D M)} (heU : e ∉ U)
    (N : ℕ) :
    cTT t N e (atS U (far e)) (atS U e.1) ≤
      countSeries2 (fun j ↦ t ^ j) ((e, true) : Step M) (e, true) N := by
  have h := sum_two_ends_le (fun j ↦ t ^ j) (fun j ↦ pow_nonneg ht j) ((e, true) : Step M)
    (e, true) U U heU heU N
  exact h

/-- The walks from the base of `e` back to its base. -/
theorem cFT_le (e : Link3D M) {t : ℝ} (ht : 0 ≤ t) {U : Finset (Link3D M)} (heU : e ∉ U)
    (N : ℕ) :
    cFT t N e (atS U e.1) ≤
      countSeries2 (fun j ↦ t ^ j) ((e, false) : Step M) (e, true) N := by
  have h := sum_two_ends_le (fun j ↦ t ^ j) (fun j ↦ pow_nonneg ht j) ((e, true) : Step M)
    (e, false) U U heU heU N
  unfold cFT
  rw [Finset.sum_comm]
  exact h

/-- The walks from the far end of `e` back to its far end. -/
theorem cTF_le (e : Link3D M) {t : ℝ} (ht : 0 ≤ t) {U : Finset (Link3D M)} (heU : e ∉ U)
    (N : ℕ) :
    cTF t N e (atS U (far e)) ≤
      countSeries2 (fun j ↦ t ^ j) ((e, true) : Step M) (e, false) N := by
  have h := sum_two_ends_le (fun j ↦ t ^ j) (fun j ↦ pow_nonneg ht j) ((e, false) : Step M)
    (e, true) U U heU heU N
  exact h

/-- The walks from the far end of `e` to its base. -/
theorem cFF_le (e : Link3D M) {t : ℝ} (ht : 0 ≤ t) {U : Finset (Link3D M)} (heU : e ∉ U)
    (N : ℕ) :
    cFF t N e (atS U (far e)) (atS U e.1) ≤
      countSeries2 (fun j ↦ t ^ j) ((e, false) : Step M) (e, false) N := by
  have h := sum_two_ends_le (fun j ↦ t ^ j) (fun j ↦ pow_nonneg ht j) ((e, false) : Step M)
    (e, false) U U heU heU N
  unfold cFF
  rw [Finset.sum_comm]
  exact h

end FourSums

/-! ## Section 3. The layer with one link at a spin from three halves, by the spins -/

section BySpins

theorem eval_S_two (x : ℝ) : (Polynomial.Chebyshev.S ℝ ((2 : ℕ) : ℤ)).eval x = x ^ 2 - 1 := by
  have h : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [h, Polynomial.Chebyshev.S_two]
  simp

/-- The part of the weight of a link with the spins one to three, less its part of the spin
one, is the sum of the characters of the spins three halves to three with their coefficients. -/
theorem rJ_sub_eq (β x : ℝ) :
    rJ β x - cJ β 2 * (x ^ 2 - 1) = ∑ m ∈ Finset.Icc 3 6, cJ β m * (sP m).eval x := by
  have e : Finset.Icc 2 6 = insert 2 (Finset.Icc 3 6) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : (2 : ℕ) ∉ Finset.Icc 3 6 := fun h ↦ by
    have h3 := (Finset.mem_Icc.mp h).1
    omega
  have hr : rJ β x = ∑ m ∈ Finset.Icc 2 6, cJ β m * (sP m).eval x := by
    unfold rJ
    exact Finset.sum_congr rfl fun m _ ↦
      (congrArg (fun c ↦ c * (sP m).eval x) (cJ_eq β m)).symm
  have h4 : (sP 2).eval x = x ^ 2 - 1 := eval_S_two x
  rw [hr, e, Finset.sum_insert h2, h4]
  ring

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The layer with one link at a spin from three halves, by the spins and the sets of the
other links.** -/
theorem oneJ_eq_sum_spins (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    oneJ β e V = ∑ m ∈ Finset.Icc 3 6, cJ β m *
      ∑ A ∈ (Finset.univ.erase e).powerset, spinS (spinLevel 1 β) e V m A ∅ := by
  have hI : ∀ (m : ℕ) (A : Finset (Link3D M)), Integrable (fun τ : Site3D M → SU2Group ↦
      (sP m).eval (linkF V τ e) * prodLink (spinLevel 1 β) V A τ) (siteHaar3D SU2Group M) :=
    fun m A ↦ integrable_of_continuous_site
      (((sP m).continuous.comp (continuous_bondF e.1 (far e) (V e))).mul
        (continuous_prodLink (spinLevel 1 β) V A))
  have hs : ∀ (m : ℕ) (A : Finset (Link3D M)), spinS (spinLevel 1 β) e V m A ∅ =
      ∫ τ, (sP m).eval (linkF V τ e) * prodLink (spinLevel 1 β) V A τ
        ∂(siteHaar3D SU2Group M) := fun m A ↦ by
    rw [spinS_eq]
    simp only [Finset.prod_empty, mul_one]
  have h1 : ∀ m : ℕ, cJ β m * ∑ A ∈ (Finset.univ.erase e).powerset,
        spinS (spinLevel 1 β) e V m A ∅ =
      ∫ τ, cJ β m * ∑ A ∈ (Finset.univ.erase e).powerset,
        (sP m).eval (linkF V τ e) * prodLink (spinLevel 1 β) V A τ
        ∂(siteHaar3D SU2Group M) := fun m ↦ by
    rw [integral_const_mul, integral_finsetSum _ fun A _ ↦ hI m A]
    exact congrArg (fun c ↦ cJ β m * c) (Finset.sum_congr rfl fun A _ ↦ hs m A)
  have hI2 : ∀ m : ℕ, Integrable (fun τ : Site3D M → SU2Group ↦
      cJ β m * ∑ A ∈ (Finset.univ.erase e).powerset,
        (sP m).eval (linkF V τ e) * prodLink (spinLevel 1 β) V A τ)
      (siteHaar3D SU2Group M) :=
    fun m ↦ (integrable_finsetSum _ fun A _ ↦ hI m A).const_mul (cJ β m)
  rw [Finset.sum_congr rfl fun m _ ↦ h1 m, ← integral_finsetSum _ fun m _ ↦ hI2 m, oneJ_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (rJ β (linkF V τ e) - cJ β 2 * (linkF V τ e ^ 2 - 1)) *
      ∏ f ∈ Finset.univ.erase e, (1 + 2 * spinLevel 1 β * linkF V τ f) =
    ∑ m ∈ Finset.Icc 3 6, cJ β m * ∑ A ∈ (Finset.univ.erase e).powerset,
      (sP m).eval (linkF V τ e) * prodLink (spinLevel 1 β) V A τ
  rw [rJ_sub_eq, Finset.prod_one_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum, mul_assoc]
  rfl

/-- **The mean of the layer with one link at a spin from three halves, by the spins.** -/
theorem wmean_oneJ_eq {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (β : ℝ)
    (e : Link3D M) :
    wmean w (fun _ ↦ 1) (fun V ↦ oneJ β e V) =
      ∑ m ∈ Finset.Icc 3 6, cJ β m * SP w (spinLevel 1 β) e m (Finset.univ.erase e) ∅ := by
  have hΦ : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have hc : ∀ m : ℕ, Continuous fun V : Link3D M → SU2Group ↦
      ∑ A ∈ (Finset.univ.erase e).powerset, spinS (spinLevel 1 β) e V m A ∅ := fun m ↦
    continuous_finsetSum _ fun A _ ↦ continuous_spinS (spinLevel 1 β) e m A ∅
  have e1 : (fun V : Link3D M → SU2Group ↦ oneJ β e V) = fun V ↦ ∑ m ∈ Finset.Icc 3 6,
      cJ β m * ∑ A ∈ (Finset.univ.erase e).powerset, spinS (spinLevel 1 β) e V m A ∅ :=
    funext fun V ↦ oneJ_eq_sum_spins β e V
  rw [e1, wmean_sum hw hΦ (Finset.Icc 3 6)
    (fun m V ↦ cJ β m * ∑ A ∈ (Finset.univ.erase e).powerset,
      spinS (spinLevel 1 β) e V m A ∅)
    fun m ↦ continuous_const.mul (hc m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [wmean_const_mul w (fun _ ↦ 1)
      (fun V ↦ ∑ A ∈ (Finset.univ.erase e).powerset, spinS (spinLevel 1 β) e V m A ∅)
      (cJ β m),
    wmean_sum hw hΦ (Finset.univ.erase e).powerset
      (fun A V ↦ spinS (spinLevel 1 β) e V m A ∅)
      fun A ↦ continuous_spinS (spinLevel 1 β) e m A ∅]
  rfl

end BySpins

/-! ## Section 4. Ceilings off a set of links -/

section Ceilings

variable {M : Fin 3 → ℕ}

/-- The ceiling `ceilOff` at a walk that meets every link off the set at most once and holds a
link off the set. -/
theorem ceilOff_le_of_off {X : Finset (Link3D M)} {p : List (Step M)} (hon : OnceOff X p)
    (hex : ∃ x ∈ p.map Prod.fst, x ∉ X) : ceilOff X p ≤ 16105 / 10000 := by
  obtain ⟨x, hx, hxX⟩ := hex
  have hmem : x ∈ (p.map Prod.fst).filter fun y ↦ y ∉ X :=
    List.mem_filter.mpr ⟨hx, decide_eq_true hxX⟩
  have hlen : 0 < offLen X p := List.length_pos_of_mem hmem
  rw [ceilOff_of_onceOff hon]
  refine (nuC_anti 1 _ (Nat.succ_le_of_lt hlen)).trans ?_
  unfold nuC
  norm_num

variable [∀ a, NeZero (M a)]

/-- A ceiling against the functions free of the links of the walk off a set is a ceiling
against the functions free of its links off a smaller set. -/
theorem momentCeilingOff_mono {w : Plane4 → SU2Group → ℝ} {p : List (Step M)}
    {D D' : Finset (Link3D M)} {m : ℝ} (hD : D ⊆ D') (h : MomentCeilingOff w p D' m) :
    MomentCeilingOff w p D m := by
  unfold MomentCeilingOff at h ⊢
  intro Ψ hΨc hΨ0 hΨf
  exact h Ψ hΨc hΨ0 fun x hx hxD' ↦ hΨf x hx fun hxD ↦ hxD' (hD hxD)

/-- A link with an end at a site is among the links at the site. -/
theorem mem_atS_univ {f : Link3D M} {c : Site3D M} (h : f.1 = c ∨ far f = c) :
    f ∈ atS (Finset.univ : Finset (Link3D M)) c :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩

/-- The conditions at a link from the three statements on the slice, the third at the links of
every set. -/
theorem linkEnds_of (e : Link3D M) (hloop : ∀ f : Link3D M, far f ≠ f.1)
    (hpar : ∀ i : Link3D M, i ≠ e → (i.1 = far e ∨ far i = far e) →
      ¬(i.1 = e.1 ∨ far i = e.1))
    (htri : ∀ U : Finset (Link3D M), ∀ f ∈ atS U (far e), ∀ f' ∈ atS U e.1,
      oth (far e) f ≠ oth e.1 f') : LinkEnds e :=
  ⟨hloop, hpar, fun f f' hf hf' ↦
    htri Finset.univ f (mem_atS_univ hf) f' (mem_atS_univ hf')⟩

/-- At most five links other than `e` have an end at an end of `e`. -/
theorem card_atS_others_le (e : Link3D M) {c : Site3D M} (hc : e.1 = c ∨ far e = c) :
    (atS (Finset.univ.erase e) c).card ≤ 5 := by
  have hmem : e ∈ atS Finset.univ c := mem_atS_univ hc
  have h := card_atS_le (Finset.univ : Finset (Link3D M)) c
  rw [atS_erase, Finset.card_erase_of_mem hmem]
  omega

/-- The spin one half part of the trace is at least one. -/
theorem one_le_halfLayer (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    (V : Link3D M → SU2Group) : 1 ≤ halfLayer t V := by
  have h := Finset.single_le_sum (f := fun A ↦ Pt t V A)
    (fun A _ ↦ Pt_nonneg_all hloop ht V A)
    (Finset.empty_mem_powerset (Finset.univ : Finset (Link3D M)))
  rw [halfLayer_eq_sum]
  rwa [Pt_empty] at h

end Ceilings

/-! ## Section 5. The numbers -/

section Numbers

/-- The numbers `A1`, `R1`, `S6` from the four sums. -/
theorem six_number {ν a b c d A R S : ℝ} (hν : ν = 16105 / 10000) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha' : a ≤ 1803521 / 1000000) (hb' : b ≤ 1345178 / 1000000)
    (hc' : c ≤ 1345178 / 1000000) (hd' : d ≤ 1803521 / 1000000)
    (hA : A = ν / 2 * (ν / 2) * a * a + 1 / 2 * (ν / 2) * (a * a + b * c))
    (hR : R = ν / 2 * (ν / 2) * a * c + 1 / 2 * (ν / 2) * (a * c + d * c))
    (hS : S = ν / 2 * A * a + 1 / 2 * (A * a + b * R)) :
    0 ≤ S ∧ S ≤ 121351 / 10000 := by
  subst hν
  have hA' : A = 16105 / 20000 * (16105 / 20000) * (a * a) +
      16105 / 40000 * (a * a + b * c) := by
    rw [hA]
    ring
  have hR' : R = 16105 / 20000 * (16105 / 20000) * (a * c) +
      16105 / 40000 * (a * c + d * c) := by
    rw [hR]
    ring
  have hS' : S = 16105 / 20000 * (A * a) + 1 / 2 * (A * a + b * R) := by
    rw [hS]
    ring
  have haa : a * a ≤ 1803521 / 1000000 * (1803521 / 1000000) :=
    mul_le_mul ha' ha' ha (by norm_num)
  have hbc : b * c ≤ 1345178 / 1000000 * (1345178 / 1000000) :=
    mul_le_mul hb' hc' hc (by norm_num)
  have hac : a * c ≤ 1803521 / 1000000 * (1345178 / 1000000) :=
    mul_le_mul ha' hc' hc (by norm_num)
  have hdc : d * c ≤ 1803521 / 1000000 * (1345178 / 1000000) :=
    mul_le_mul hd' hc' hc (by norm_num)
  have haa0 : 0 ≤ a * a := mul_nonneg ha ha
  have hbc0 : 0 ≤ b * c := mul_nonneg hb hc
  have hac0 : 0 ≤ a * c := mul_nonneg ha hc
  have hdc0 : 0 ≤ d * c := mul_nonneg hd hc
  have hA0 : 0 ≤ A := by
    rw [hA']
    linarith
  have hAle : A ≤ 41473 / 10000 := by
    rw [hA']
    linarith
  have hR0 : 0 ≤ R := by
    rw [hR']
    linarith
  have hRle : R ≤ 35268 / 10000 := by
    rw [hR']
    linarith
  have hAa : A * a ≤ 41473 / 10000 * (1803521 / 1000000) :=
    mul_le_mul hAle ha' ha (by norm_num)
  have hbR : b * R ≤ 1345178 / 1000000 * (35268 / 10000) :=
    mul_le_mul hb' hRle hR0 (by norm_num)
  have hAa0 : 0 ≤ A * a := mul_nonneg hA0 ha
  have hbR0 : 0 ≤ b * R := mul_nonneg hb hR0
  rw [hS']
  constructor <;> linarith

/-- The number of the spin three halves. -/
theorem three_number {t S W : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) (hS0 : 0 ≤ S)
    (hS : S ≤ 121351 / 10000) (hW : 0 ≤ W) :
    ((2 : ℝ) ^ 3 / ((3 + 1).factorial : ℝ)) ^ 2 *
        ((t * t) ^ 3 * (2 * S * (131656 / 100000 * W))) ≤ 63938 / 1000000000 * W := by
  have hf : ((2 : ℝ) ^ 3 / ((3 + 1).factorial : ℝ)) ^ 2 = 1 / 9 := by
    norm_num [Nat.factorial]
  have htt : (t * t) ^ 3 ≤ ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg ht0 ht0) (mul_le_mul ht ht ht0 (by norm_num)) 3
  have h1 : (t * t) ^ 3 * (2 * S) ≤
      ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 3 * (2 * (121351 / 10000)) :=
    mul_le_mul htt (by linarith) (by linarith) (by positivity)
  have hc : 1 / 9 * (((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 3 * (2 * (121351 / 10000))) *
      (131656 / 100000) ≤ 63938 / 1000000000 := by norm_num
  rw [hf]
  calc 1 / 9 * ((t * t) ^ 3 * (2 * S * (131656 / 100000 * W)))
      = 1 / 9 * ((t * t) ^ 3 * (2 * S)) * (131656 / 100000) * W := by ring
    _ ≤ 1 / 9 * (((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 3 * (2 * (121351 / 10000))) *
          (131656 / 100000) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)) hW
    _ ≤ 63938 / 1000000000 * W := mul_le_mul_of_nonneg_right hc hW

/-- The number of the spin two, by the bound of a bond. -/
theorem crude_number_four {t W : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) (hW : 0 ≤ W) :
    ((2 : ℝ) ^ 4 / ((4 + 1).factorial : ℝ)) ^ 2 *
        (((Nat.descFactorial 5 4 : ℕ) : ℝ) ^ 2 * (t * t) ^ 4 * 2 ^ 4 *
          (131656 / 100000 * W)) ≤ 25456 / 10000000 * W := by
  have hd : ((Nat.descFactorial 5 4 : ℕ) : ℝ) = 120 := by
    have h : Nat.descFactorial 5 4 = 120 := by decide
    rw [h]
    norm_num
  have hf : ((2 : ℝ) ^ 4 / ((4 + 1).factorial : ℝ)) ^ 2 = 4 / 225 := by
    norm_num [Nat.factorial]
  have htt : (t * t) ^ 4 ≤ ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg ht0 ht0) (mul_le_mul ht ht ht0 (by norm_num)) 4
  have hc : 4 / 225 * ((120 : ℝ) ^ 2 * ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 4 * 2 ^ 4) *
      (131656 / 100000) ≤ 25456 / 10000000 := by norm_num
  rw [hd, hf]
  calc 4 / 225 * ((120 : ℝ) ^ 2 * (t * t) ^ 4 * 2 ^ 4 * (131656 / 100000 * W))
      = 4 / 225 * ((120 : ℝ) ^ 2 * 2 ^ 4) * (131656 / 100000) * W * (t * t) ^ 4 := by ring
    _ ≤ 4 / 225 * ((120 : ℝ) ^ 2 * 2 ^ 4) * (131656 / 100000) * W *
          ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 4 :=
        mul_le_mul_of_nonneg_left htt (by positivity)
    _ = 4 / 225 * ((120 : ℝ) ^ 2 * ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 4 * 2 ^ 4) *
          (131656 / 100000) * W := by ring
    _ ≤ 25456 / 10000000 * W := mul_le_mul_of_nonneg_right hc hW

/-- The number of the spin five halves, by the bound of a bond. -/
theorem crude_number_five {t W : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) (hW : 0 ≤ W) :
    ((2 : ℝ) ^ 5 / ((5 + 1).factorial : ℝ)) ^ 2 *
        (((Nat.descFactorial 5 5 : ℕ) : ℝ) ^ 2 * (t * t) ^ 5 * 2 ^ 5 *
          (131656 / 100000 * W)) ≤ 14828 / 1000000000 * W := by
  have hd : ((Nat.descFactorial 5 5 : ℕ) : ℝ) = 120 := by
    have h : Nat.descFactorial 5 5 = 120 := by decide
    rw [h]
    norm_num
  have hf : ((2 : ℝ) ^ 5 / ((5 + 1).factorial : ℝ)) ^ 2 = 4 / 2025 := by
    norm_num [Nat.factorial]
  have htt : (t * t) ^ 5 ≤ ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 5 :=
    pow_le_pow_left₀ (mul_nonneg ht0 ht0) (mul_le_mul ht ht ht0 (by norm_num)) 5
  have hc : 4 / 2025 * ((120 : ℝ) ^ 2 * ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 5 * 2 ^ 5) *
      (131656 / 100000) ≤ 14828 / 1000000000 := by norm_num
  rw [hd, hf]
  calc 4 / 2025 * ((120 : ℝ) ^ 2 * (t * t) ^ 5 * 2 ^ 5 * (131656 / 100000 * W))
      = 4 / 2025 * ((120 : ℝ) ^ 2 * 2 ^ 5) * (131656 / 100000) * W * (t * t) ^ 5 := by ring
    _ ≤ 4 / 2025 * ((120 : ℝ) ^ 2 * 2 ^ 5) * (131656 / 100000) * W *
          ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 5 :=
        mul_le_mul_of_nonneg_left htt (by positivity)
    _ = 4 / 2025 * ((120 : ℝ) ^ 2 * ((1619 / 10000 : ℝ) * (1619 / 10000)) ^ 5 * 2 ^ 5) *
          (131656 / 100000) * W := by ring
    _ ≤ 14828 / 1000000000 * W := mul_le_mul_of_nonneg_right hc hW

/-- The number of a link from the numbers of its four spins. -/
theorem link_number {c3 c4 c5 c6 s3 s4 s5 s6 W : ℝ} (n3 : 0 ≤ c3) (n4 : 0 ≤ c4)
    (n5 : 0 ≤ c5) (n6 : 0 ≤ c6) (b3 : c3 ≤ 57781 / 10 ^ 7) (b4 : c4 ≤ 47441 / 10 ^ 8)
    (b5 : c5 ≤ 31186 / 10 ^ 9) (h3 : s3 ≤ 63938 / 1000000000 * W)
    (h4 : s4 ≤ 25456 / 10000000 * W) (h5 : s5 ≤ 14828 / 1000000000 * W) (h6 : s6 ≤ 0)
    (hW : 0 ≤ W) :
    c3 * s3 + (c4 * s4 + (c5 * s5 + c6 * s6)) ≤ 1578 / 1000000000 * W := by
  have b3' : c3 ≤ 57781 / 10000000 := b3.trans (by norm_num)
  have b4' : c4 ≤ 47441 / 100000000 := b4.trans (by norm_num)
  have b5' : c5 ≤ 31186 / 1000000000 := b5.trans (by norm_num)
  have t3 : c3 * s3 ≤ 57781 / 10000000 * (63938 / 1000000000 * W) :=
    (mul_le_mul_of_nonneg_left h3 n3).trans
      (mul_le_mul_of_nonneg_right b3' (mul_nonneg (by norm_num) hW))
  have t4 : c4 * s4 ≤ 47441 / 100000000 * (25456 / 10000000 * W) :=
    (mul_le_mul_of_nonneg_left h4 n4).trans
      (mul_le_mul_of_nonneg_right b4' (mul_nonneg (by norm_num) hW))
  have t5 : c5 * s5 ≤ 31186 / 1000000000 * (14828 / 1000000000 * W) :=
    (mul_le_mul_of_nonneg_left h5 n5).trans
      (mul_le_mul_of_nonneg_right b5' (mul_nonneg (by norm_num) hW))
  have t6 : c6 * s6 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos n6 h6
  have hsum : c3 * s3 + (c4 * s4 + (c5 * s5 + c6 * s6)) ≤
      57781 / 10000000 * (63938 / 1000000000 * W) +
        (47441 / 100000000 * (25456 / 10000000 * W) +
          (31186 / 1000000000 * (14828 / 1000000000 * W) + 0)) :=
    add_le_add t3 (add_le_add t4 (add_le_add t5 t6))
  have hnum : (57781 / 10000000 * (63938 / 1000000000) +
      (47441 / 100000000 * (25456 / 10000000) +
        (31186 / 1000000000 * (14828 / 1000000000) + 0)) : ℝ) ≤ 1578 / 1000000000 := by
    norm_num
  refine hsum.trans ?_
  calc 57781 / 10000000 * (63938 / 1000000000 * W) +
        (47441 / 100000000 * (25456 / 10000000 * W) +
          (31186 / 1000000000 * (14828 / 1000000000 * W) + 0))
      = (57781 / 10000000 * (63938 / 1000000000) +
          (47441 / 100000000 * (25456 / 10000000) +
            (31186 / 1000000000 * (14828 / 1000000000) + 0))) * W := by ring
    _ ≤ 1578 / 1000000000 * W := mul_le_mul_of_nonneg_right hnum hW

end Numbers

/-! ## Section 6. The slice of side four at the window -/

section SideFour

/-- The conditions at a link of the slice of side four. -/
theorem linkEnds_side_four (e : Link3D M4) : LinkEnds e :=
  linkEnds_of e (far_ne_of_two_le fun _ ↦ by norm_num) (fun _ hie h ↦ no_double_link hie h)
    (fun _ _ hf _ hf' ↦ oth_far_ne_oth_base e hf hf')

/-- The sums over the subsets of every set of links of the means of the integrals of the
links, on the slice of side four at the window. -/
theorem half_sums_side_four_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (U' : Finset (Link3D M4)) :
    ∑ A ∈ U'.powerset, wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ Pt (spinLevel 1 β) V A) ≤
      131656 / 100000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have hloop : ∀ i : Link3D M4, far i ≠ i.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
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
  have h1 : ∑ A ∈ U'.powerset,
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ Pt (spinLevel 1 β) V A) ≤
      ∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ Pt (spinLevel 1 β) V A) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr (Finset.subset_univ U'))
      fun A _ _ ↦ wmean_nonneg hw0 (fun _ ↦ zero_le_one)
        fun V ↦ Pt_nonneg_all hloop ht0 V A
  exact h1.trans hE

/-- **The standing hypotheses on the slice of side four at the window.** -/
theorem standing_side_four {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (e : Link3D M4) :
    Standing (wilsonP χ β) (spinLevel 1 β) (16105 / 10000) (131656 / 100000)
      (Finset.univ.erase e).card e (Finset.univ.erase e) :=
  { hends := linkEnds_side_four e
    t0 := spinLevel_one_nonneg (by linarith)
    wc := fun q ↦ continuous_wilsonP β q
    w0 := fun q g ↦ (wilsonP_pos β q g).le
    nu0 := by norm_num
    ceil := ⟨fun D p ↦ ceilOff (insert e D) p, fun D p ↦ ceilOff_nonneg (insert e D) p,
      fun D p ↦ momentCeilingOff_mono (Finset.subset_insert e D)
        (momentCeilingOff_ceilOff (fun _ ↦ dvd_mul_right 2 2) hβ1 hβ2 (insert e D) p),
      fun _ _ hon hex ↦ ceilOff_le_of_off hon hex⟩
    eU := Finset.notMem_erase e Finset.univ
    E0 := by norm_num
    Eb := fun U' _ ↦ half_sums_side_four_le hβ1 hβ2 U'
    card := le_rfl }

/-- **The two series of the walks from the forward direction of a link of the slice of side
four**, for `0 ≤ t ≤ 0.1619`. -/
theorem series_back_side_four_le (e : Link3D M4) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1619 / 10000) (N : ℕ) :
    countSeries2 (fun j ↦ t ^ j) ((e, false) : Step M4) (e, true) N ≤ 1345178 / 1000000 ∧
    countSeries2 (fun j ↦ t ^ j) ((e, false) : Step M4) (e, false) N ≤
      1803521 / 1000000 := by
  have hI : ∀ n, n < 51 → nbCount ((e, false) : Step M4) (e, true) n = backTab n :=
    fun n hn ↦ (nbCount_through e hn).2.1
  have hp : ∀ j : ℕ, t ^ j ≤ (1619 / 10000 : ℝ) ^ j := fun j ↦ pow_le_pow_left₀ ht0 ht j
  have c1 : ∀ j : ℕ, t ^ j ≤ (1619 / 10000 : ℝ) ^ j * 1 := fun j ↦ by
    rw [mul_one]
    exact hp j
  have k1 : ∀ j : ℕ, 49 ≤ j → (1 : ℝ) ≤ 1 := fun _ _ ↦ le_rfl
  have a1 : ∀ j : ℕ, 0 ≤ t ^ j := fun j ↦ pow_nonneg ht0 j
  refine ⟨?_, ?_⟩
  · exact (countSeries2_le_head_tail (a := fun j ↦ t ^ j) a1 (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) c1 k1 _ _ backTab hI head_five_le N).trans (by norm_num)
  · have h := (series_side_four_le e ht0 ht N).2.2.1
    have e1 : countSeries2 (fun j ↦ t ^ j) ((e, false) : Step M4) (e, false) N =
        countSeries2 (fun j ↦ t ^ j) ((e, true) : Step M4) (e, true) N :=
      countSeries2_rev (fun j ↦ t ^ j) ((e, true) : Step M4) (e, true) N
    rw [e1]
    exact h

/-- **The sum `S6` on the slice of side four**, for `0 ≤ t ≤ 0.1619`. -/
theorem S6_side_four_le (e : Link3D M4) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000)
    (N : ℕ) :
    0 ≤ S6 t (16105 / 10000) N e (atS (Finset.univ.erase e) (far e))
        (atS (Finset.univ.erase e) e.1) ∧
      S6 t (16105 / 10000) N e (atS (Finset.univ.erase e) (far e))
        (atS (Finset.univ.erase e) e.1) ≤ 121351 / 10000 := by
  have heU : e ∉ (Finset.univ.erase e : Finset (Link3D M4)) :=
    Finset.notMem_erase e Finset.univ
  obtain ⟨-, -, s3, -, s5⟩ := series_side_four_le e ht0 ht N
  obtain ⟨b1, b2⟩ := series_back_side_four_le e ht0 ht N
  exact six_number (ν := 16105 / 10000) rfl (cTT_nonneg ht0 N e _ _) (cFT_nonneg ht0 N e _)
    (cTF_nonneg ht0 N e _) (cFF_nonneg ht0 N e _ _) ((cTT_le e ht0 heU N).trans s3)
    ((cFT_le e ht0 heU N).trans b1) ((cTF_le e ht0 heU N).trans s5)
    ((cFF_le e ht0 heU N).trans b2) (A1_eq t _ N e _ _) (R1_eq t _ N e _ _)
    (S6_eq t _ N e _ _)

/-- **The spin three halves at a link of the slice of side four at the window.** -/
theorem SP_three_side_four_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (e : Link3D M4) :
    SP (wilsonP χ β) (spinLevel 1 β) e 3 (Finset.univ.erase e) ∅ ≤
      63938 / 1000000000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have ht : spinLevel 1 β ≤ 1619 / 10000 := level_one_window_le hβ0 hβ2
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hW0 : 0 ≤ wmean (M := M4) (wilsonP χ β) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  obtain ⟨hS0, hS⟩ := S6_side_four_le e ht0 ht (Finset.univ.erase e).card
  exact (SP_three_le (standing_side_four hβ1 hβ2 e)).trans
    (three_number ht0 ht hS0 hS hW0)

/-- **A spin at a link of the slice of side four at the window, by the bound of a bond.** -/
theorem SP_crude_side_four_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (e : Link3D M4) (k : ℕ) :
    SP (wilsonP χ β) (spinLevel 1 β) e k (Finset.univ.erase e) ∅ ≤
      ((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 *
        (((Nat.descFactorial 5 k : ℕ) : ℝ) ^ 2 * (spinLevel 1 β * spinLevel 1 β) ^ k * 2 ^ k *
          (131656 / 100000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1))) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have ht : spinLevel 1 β ≤ 1619 / 10000 := level_one_window_le hβ0 hβ2
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have heU : e ∉ (Finset.univ.erase e : Finset (Link3D M4)) :=
    Finset.notMem_erase e Finset.univ
  have h1 := SP_le_QS (linkEnds_side_four e) ht0 hw hw0 k (Finset.univ.erase e) ∅
    (thruConfig_empty heU) (atEnds_empty e)
  have h2 := QS_le_crude ht0 (by linarith : 4 * spinLevel 1 β ≤ 1) hw hw0 e
    (T := Finset.univ.erase e) (E := 131656 / 100000) (by norm_num)
    (fun U' _ ↦ half_sums_side_four_le hβ1 hβ2 U') k 5 (Finset.univ.erase e) ∅
    (Finset.Subset.refl _) (card_atS_others_le e (Or.inr rfl))
    (card_atS_others_le e (Or.inl rfl))
  rw [Finset.card_empty, zero_add] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

/-- The spin three at a link of the slice of side four: at most five other links at an end. -/
theorem SP_six_side_four_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (e : Link3D M4) :
    SP (wilsonP χ β) (spinLevel 1 β) e 6 (Finset.univ.erase e) ∅ ≤ 0 := by
  have h := SP_crude_side_four_le hβ1 hβ2 e 6
  have hd : Nat.descFactorial 5 6 = 0 := by decide
  rw [hd] at h
  simpa using h

/-- **The layer with one link at a spin from three halves on the slice of side four at the
window**, as a mean against the weight of the slice. -/
theorem wmean_oneJ_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (e : Link3D M4) :
    wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ oneJ β e V) ≤
      1578 / 1000000000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have ht : spinLevel 1 β ≤ 1619 / 10000 := level_one_window_le hβ0 hβ2
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hW0 : 0 ≤ wmean (M := M4) (wilsonP χ β) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have h3 := SP_three_side_four_le hβ1 hβ2 e
  have h4 := (SP_crude_side_four_le hβ1 hβ2 e 4).trans (crude_number_four ht0 ht hW0)
  have h5 := (SP_crude_side_four_le hβ1 hβ2 e 5).trans (crude_number_five ht0 ht hW0)
  have h6 := SP_six_side_four_le hβ1 hβ2 e
  have eI : Finset.Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [wmean_oneJ_eq hw β e, eI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  exact link_number (cJ_nonneg 3 hβ0) (cJ_nonneg 4 hβ0) (cJ_nonneg 5 hβ0) (cJ_nonneg 6 hβ0)
    (cJ_three_window_le hβ1 hβ2) (cJ_four_window_le hβ1 hβ2) (cJ_five_window_le hβ1 hβ2)
    h3 h4 h5 h6 hW0

/-- **The layer with one link at a spin from three halves on the slice of side four at the
window.** For every link `e`: the integral of `oneJ β e` against the weight of the slice is at
most `1578 / 1000000000` times the total of the weight. -/
theorem oneJ_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (e : Link3D M4) :
    ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      1578 / 1000000000 *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have h := wmean_oneJ_side_four_window_le hβ1 hβ2 e
  rw [wmean_one_one, wmean_one_right] at h
  exact h

/-- **The sum over the links of the layers with one link at a spin from three halves**, on the
slice of side four at the window of the first rung: at most `303 / 1000000` times the total of
the weight of the slice. -/
theorem sum_oneJ_side_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) :
    ∑ e : Link3D M4,
        ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      303 / 1000000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
    have h : 0 ≤ wmean (M := M4) (wilsonP χ β) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
      wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
    rwa [wmean_one_one] at h
  have hle : ∑ e : Link3D M4,
        ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      ∑ _e : Link3D M4, 1578 / 1000000000 *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    Finset.sum_le_sum fun e _ ↦ oneJ_side_four_window_le hβ1 hβ2 e
  rw [Finset.sum_const, Finset.card_univ, card_link_four, nsmul_eq_mul] at hle
  have hk : ((192 : ℕ) : ℝ) * (1578 / 1000000000) ≤ 303 / 1000000 := by norm_num
  refine hle.trans ?_
  calc ((192 : ℕ) : ℝ) * (1578 / 1000000000 *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
      = ((192 : ℕ) : ℝ) * (1578 / 1000000000) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by ring
    _ ≤ 303 / 1000000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
        mul_le_mul_of_nonneg_right hk hq

/-- **The same against the spin one half part of the trace.** -/
theorem sum_oneJ_side_four_window_le_halfLayer {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) :
    ∑ e : Link3D M4,
        ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      303 / 1000000 * ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have hloop : ∀ i : Link3D M4, far i ≠ i.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hΦ : Continuous fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ) := continuous_const
  have hc : Continuous fun V : Link3D M4 → SU2Group ↦ halfLayer (spinLevel 1 β) V := by
    have e : (fun V : Link3D M4 → SU2Group ↦ halfLayer (spinLevel 1 β) V) =
        fun V ↦ ∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset,
          Pt (spinLevel 1 β) V A :=
      funext fun V ↦ halfLayer_eq_sum (spinLevel 1 β) V
    rw [e]
    exact continuous_finsetSum _ fun A _ ↦ continuous_Pt (spinLevel 1 β) A
  have hm := wmean_mono hw hw0 hΦ (fun _ ↦ zero_le_one) hΦ hc
    (fun V ↦ one_le_halfLayer hloop ht0 V)
  rw [wmean_one_one, wmean_one_right] at hm
  exact (sum_oneJ_side_four_window_le hβ1 hβ2).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))

end SideFour

end

end Aperanton.OneLinkAtASpinFromThreeHalvesOnTheSliceOfSideFour4D
