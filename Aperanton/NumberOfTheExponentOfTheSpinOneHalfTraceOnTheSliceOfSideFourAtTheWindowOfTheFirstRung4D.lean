/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExponentOfTheSpinOneHalfTraceWithAFamilyOfClosedTrailsAtTheCoveredLengths4D
import Aperanton.SecondMomentOfAWalkOfSU2ThatMayRepeatTheLinksOffItsFreeSet4D

/-!
# The number of the exponent of the spin one half part of the trace on the slice of side four,
at the window of the first rung

Namespace `Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D`.

For SU(2) with Wilson's weight at `0.32956 ≤ β ≤ 0.32957`, on the slice `fun _ ↦ 2 * 2`, with
`t = spinLevel 1 β`.

* `level_one_window_le`: `spinLevel 1 κ ≤ 0.1619` for `0 ≤ κ ≤ 0.32957`.
* `momentCeiling_generic`: on every slice of even sides, a walk `p` with different links has the
  ceiling `1 + 3 (0.2035) ^ ⌈length p / 4⌉` of its second moment (a quarter of its links are
  mutually free).
* `closedN_values_to_fifty`, `card_closedWalks_four_to_fifty`: the table of the closed walks
  with no backtracking carried from the length 30 to the length 50, by the kernel.
* `Ntab`, `card_closedWalks_eq_Ntab`: the numbers of the lengths 1 to 51 as one table.
* `sum_exponent_from_eight_le`: for `0 ≤ t ≤ 0.1619` the sum over the lengths 8 to 192 of
  `t ^ n * (card (closedWalks M n) / (2 n) * (1 + 3 (0.2035) ^ ⌈n / 4⌉))` is at most `0.05345`.
* `exponent_uniform_le`, `exponent_family_le`: the whole exponent is at most `0.28249` with one
  ceiling `1.0747` at the length four, and at most `0.27957` when the length six enters by a
  family with the sum of its ceilings at most `2715.52`.
* `exp_uniform_le`, `exp_family_le`: `exp 0.28249 ≤ 1.32643`, `exp 0.27957 ≤ 1.32257`.
* `halfLayer_side_four_le`: THE STATEMENT. With the ceiling `1.0747` for every closed trail of
  four steps, the integral of `halfLayer (spinLevel 1 β) V` against the weight of the slice is
  at most `1.32643` times the total of the weight.
* `halfLayer_side_four_le_of_family`: the same with `1.32257`, when a family covers the length
  six with ceilings of sum at most `2715.52`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D
open Aperanton.ExponentOfTheTraceWithFamilies4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP ballot_tab)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree exists_mutuallyFree_subset)
open Aperanton.WalksThatRepeatLinks4D (su2_integral_walk_sq_le_window_rep)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulNES (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The level of the spin one half on the window -/

section Level

theorem level_one_window_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 32957 / 100000) :
    spinLevel 1 κ ≤ 1619 / 10000 :=
  spinLevel_one_le (K := 14) h0 h (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

end Level

/-! ## Section 2. A ceiling of the second moment of every walk with different links -/

section Generic

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **A ceiling for every walk with different links.** On a slice of even sides at the window:
a quarter of the links of the walk are mutually free. -/
theorem momentCeiling_generic (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {p : List (Step M)} (hnd : (p.map Prod.fst).Nodup) :
    MomentCeiling (wilsonP χ β) p (1 + 3 * (2035 / 10000) ^ ((p.length + 3) / 4)) := by
  obtain ⟨T, hTS, hTfree, hcard⟩ := exists_mutuallyFree_subset hM (p.map Prod.fst).toFinset
  have hlen : (p.map Prod.fst).toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hk : (p.length + 3) / 4 ≤ T.card := by omega
  have hTg : ∀ e ∈ T, e ∈ p.map Prod.fst := fun e he ↦ List.mem_toFinset.mp (hTS he)
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  unfold MomentCeiling
  intro Ψ hΨc hΨ0 hΨf
  have h := su2_integral_walk_sq_le_window_rep hM hβ1 hβ2 hTfree (hnd.filter _) hTg hΨc
    (fun e he V x ↦ hΨf e (hTg e he) V x) hΨ0
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun V ↦ mul_nonneg (hΨ0 V) (spatW_nonneg SU2Group hw0 V)))
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2035 / 10000) (by norm_num) hk
  linarith

end Generic

/-! ## Section 3. The table of the closed walks to the length fifty -/

section Table

set_option maxHeartbeats 16000000 in
-- the kernel evaluates the transfer of the closed lists of moves at the lengths 32 to 50
theorem closedN_values_to_fifty :
    closedN 31 = 727595761384759449990 ∧ closedN 33 = 18189894035410206973440 ∧
    closedN 35 = 454747350886073357821470 ∧ closedN 37 = 11368683772146105638461920 ∧
    closedN 39 = 284217094304219122357695750 ∧ closedN 41 = 7105427357600486105570323200 ∧
    closedN 43 = 177635683940026598718627280830 ∧ closedN 45 = 4440892098500623994586843965280 ∧
    closedN 47 = 111022302462515615773277181664710 ∧
    closedN 49 = 2775557561562891226907141599676160 := by
  decide +kernel

/-- **The numbers of the closed walks with no backtracking on the torus of side four**, of the
even lengths 32 to 50. -/
theorem card_closedWalks_four_to_fifty :
    (closedWalks M4 32).card = 46566128728624604799360 ∧
    (closedWalks M4 34).card = 1164153218266253246300160 ∧
    (closedWalks M4 36).card = 29103830456708694900574080 ∧
    (closedWalks M4 38).card = 727595761417350760861562880 ∧
    (closedWalks M4 40).card = 18189894035470023830892528000 ∧
    (closedWalks M4 42).card = 454747350886431110756500684800 ∧
    (closedWalks M4 44).card = 11368683772161702317992145973120 ∧
    (closedWalks M4 46).card = 284217094304039935653558013777920 ∧
    (closedWalks M4 48).card = 7105427357600999409489739626541440 ∧
    (closedWalks M4 50).card = 177635683940025038522057062379274240 := by
  obtain ⟨h31, h33, h35, h37, h39, h41, h43, h45, h47, h49⟩ := closedN_values_to_fifty
  exact ⟨
    card_closedWalks_four_of h31 (by norm_num), card_closedWalks_four_of h33 (by norm_num),
    card_closedWalks_four_of h35 (by norm_num), card_closedWalks_four_of h37 (by norm_num),
    card_closedWalks_four_of h39 (by norm_num), card_closedWalks_four_of h41 (by norm_num),
    card_closedWalks_four_of h43 (by norm_num), card_closedWalks_four_of h45 (by norm_num),
    card_closedWalks_four_of h47 (by norm_num), card_closedWalks_four_of h49 (by norm_num)⟩

/-- The numbers of the closed walks with no backtracking on the torus of side four of the
lengths 1 to 51: the table at the even lengths 4 to 50, and zero elsewhere. -/
def Ntab (n : ℕ) : ℕ :=
  if n = 4 then 1920 else if n = 6 then 30720 else if n = 8 then 762240 else
  if n = 10 then 19415040 else if n = 12 then 489893760 else if n = 14 then 12201154560 else
  if n = 16 then 305205252480 else if n = 18 then 7629349601280 else
  if n = 20 then 190734443030400 else if n = 22 then 4768370884147200 else
  if n = 24 then 119209302014939520 else if n = 26 then 2980232151621304320 else
  if n = 28 then 74505806682397011840 else if n = 30 then 1862645147762209904640 else
  if n = 32 then 46566128728624604799360 else if n = 34 then 1164153218266253246300160 else
  if n = 36 then 29103830456708694900574080 else if n = 38 then 727595761417350760861562880 else
  if n = 40 then 18189894035470023830892528000 else
  if n = 42 then 454747350886431110756500684800 else
  if n = 44 then 11368683772161702317992145973120 else
  if n = 46 then 284217094304039935653558013777920 else
  if n = 48 then 7105427357600999409489739626541440 else
  if n = 50 then 177635683940025038522057062379274240 else 0

theorem card_closedWalks_eq_Ntab {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 51) :
    (closedWalks M4 n).card = Ntab n := by
  obtain ⟨e2, e4, e6, e8, e10, e12, e14, e16, e18, e20, e22, e24, e26, e28, e30⟩ :=
    card_closedWalks_four_values
  obtain ⟨e32, e34, e36, e38, e40, e42, e44, e46, e48, e50⟩ := card_closedWalks_four_to_fifty
  interval_cases n
  · exact card_closedWalks_four_odd (by decide)
  · exact e2
  · exact card_closedWalks_four_odd (by decide)
  · exact e4
  · exact card_closedWalks_four_odd (by decide)
  · exact e6
  · exact card_closedWalks_four_odd (by decide)
  · exact e8
  · exact card_closedWalks_four_odd (by decide)
  · exact e10
  · exact card_closedWalks_four_odd (by decide)
  · exact e12
  · exact card_closedWalks_four_odd (by decide)
  · exact e14
  · exact card_closedWalks_four_odd (by decide)
  · exact e16
  · exact card_closedWalks_four_odd (by decide)
  · exact e18
  · exact card_closedWalks_four_odd (by decide)
  · exact e20
  · exact card_closedWalks_four_odd (by decide)
  · exact e22
  · exact card_closedWalks_four_odd (by decide)
  · exact e24
  · exact card_closedWalks_four_odd (by decide)
  · exact e26
  · exact card_closedWalks_four_odd (by decide)
  · exact e28
  · exact card_closedWalks_four_odd (by decide)
  · exact e30
  · exact card_closedWalks_four_odd (by decide)
  · exact e32
  · exact card_closedWalks_four_odd (by decide)
  · exact e34
  · exact card_closedWalks_four_odd (by decide)
  · exact e36
  · exact card_closedWalks_four_odd (by decide)
  · exact e38
  · exact card_closedWalks_four_odd (by decide)
  · exact e40
  · exact card_closedWalks_four_odd (by decide)
  · exact e42
  · exact card_closedWalks_four_odd (by decide)
  · exact e44
  · exact card_closedWalks_four_odd (by decide)
  · exact e46
  · exact card_closedWalks_four_odd (by decide)
  · exact e48
  · exact card_closedWalks_four_odd (by decide)
  · exact e50
  · exact card_closedWalks_four_odd (by decide)

end Table

/-! ## Section 4. The sum over the lengths from eight on -/

section Tail

/-- The lengths 8 to 51 at `t = 0.1619`, with the table. -/
theorem sum_table_le :
    ∑ n ∈ Finset.Ico 8 52, (1619 / 10000 : ℝ) ^ n * ((Ntab n : ℝ) / (2 * n) *
      (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) ≤ 53316 / 1000000 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Ntab]

/-- A length from 52 on, with the ceiling `64 * 6 * 5 ^ (n - 1)` of the number of the closed
walks. -/
theorem term_crude_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) {n : ℕ} (hn : 52 ≤ n) :
    t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
      (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) ≤ 96 / 65 * (8095 / 10000) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hN : ((closedWalks M4 (k + 1)).card : ℝ) ≤ 384 * 5 ^ k := by
    have h := card_closedWalks_succ_le (M := M4) k
    rw [card_site_four] at h
    have h' : ((closedWalks M4 (k + 1)).card : ℝ) ≤ ((64 * (6 * 5 ^ k) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h
    push_cast at h'
    linarith
  have hN0 : (0 : ℝ) ≤ ((closedWalks M4 (k + 1)).card : ℝ) := Nat.cast_nonneg _
  have he : 1 ≤ (k + 1 + 3) / 4 := by omega
  have hu : (2035 / 10000 : ℝ) ^ ((k + 1 + 3) / 4) ≤ 2035 / 10000 := by
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2035 / 10000) (by norm_num) he
    rwa [pow_one] at h
  have hu0 : (0 : ℝ) ≤ (2035 / 10000 : ℝ) ^ ((k + 1 + 3) / 4) := by positivity
  have hμ : 1 + 3 * (2035 / 10000 : ℝ) ^ ((k + 1 + 3) / 4) ≤ 2 := by linarith
  have hμ0 : (0 : ℝ) ≤ 1 + 3 * (2035 / 10000 : ℝ) ^ ((k + 1 + 3) / 4) := by linarith
  have htn : t ^ (k + 1) ≤ (1619 / 10000 : ℝ) ^ (k + 1) := pow_le_pow_left₀ ht0 ht _
  have hn' : (52 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have h5 : (0 : ℝ) ≤ 384 * 5 ^ k := by positivity
  have hdiv : ((closedWalks M4 (k + 1)).card : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) ≤
      384 * 5 ^ k / 104 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_nonneg h5 (sub_nonneg.mpr (by linarith : (104 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ)))]
  have hcoef : ((closedWalks M4 (k + 1)).card : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) *
      (1 + 3 * (2035 / 10000) ^ ((k + 1 + 3) / 4)) ≤ 384 * 5 ^ k / 104 * 2 :=
    mul_le_mul hdiv hμ hμ0 (by positivity)
  have hcoef0 : (0 : ℝ) ≤ ((closedWalks M4 (k + 1)).card : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) *
      (1 + 3 * (2035 / 10000) ^ ((k + 1 + 3) / 4)) :=
    mul_nonneg (div_nonneg hN0 (by positivity)) hμ0
  have h8 : (8095 / 10000 : ℝ) = 5 * (1619 / 10000) := by norm_num
  calc t ^ (k + 1) * (((closedWalks M4 (k + 1)).card : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) *
        (1 + 3 * (2035 / 10000) ^ ((k + 1 + 3) / 4)))
      ≤ (1619 / 10000 : ℝ) ^ (k + 1) * (384 * 5 ^ k / 104 * 2) :=
        mul_le_mul htn hcoef hcoef0 (by positivity)
    _ = 96 / 65 * (8095 / 10000) ^ (k + 1) := by
        rw [h8, mul_pow, pow_succ (5 : ℝ) k]
        ring

/-- **The lengths from eight on.** For `0 ≤ t ≤ 0.1619`, on the slice of side four. -/
theorem sum_exponent_from_eight_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) :
    ∑ n ∈ Finset.Ico 8 193, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
      (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) ≤ 5345 / 100000 := by
  rw [← Finset.sum_Ico_consecutive _ (by norm_num : 8 ≤ 52) (by norm_num : 52 ≤ 193)]
  have hA : ∑ n ∈ Finset.Ico 8 52, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
      (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) ≤ 53316 / 1000000 := by
    refine le_trans (Finset.sum_le_sum fun n hn ↦ ?_) sum_table_le
    obtain ⟨h8, h52⟩ := Finset.mem_Ico.mp hn
    rw [card_closedWalks_eq_Ntab (by omega) (by omega)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht n) ?_
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)
  have hB : ∑ n ∈ Finset.Ico 52 193, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
      (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) ≤ 13085 / 100000000 := by
    have h1 : ∑ n ∈ Finset.Ico 52 193, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
        (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4))) ≤
        ∑ n ∈ Finset.Ico 52 193, 96 / 65 * (8095 / 10000 : ℝ) ^ n :=
      Finset.sum_le_sum fun n hn ↦ term_crude_le ht0 ht (Finset.mem_Ico.mp hn).1
    have h2 : ∑ n ∈ Finset.Ico 52 193, (8095 / 10000 : ℝ) ^ n ≤
        (8095 / 10000 : ℝ) ^ 52 / (1 - 8095 / 10000) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    rw [← Finset.mul_sum] at h1
    have h3 : (96 / 65 : ℝ) * ((8095 / 10000 : ℝ) ^ 52 / (1 - 8095 / 10000)) ≤
        13085 / 100000000 := by norm_num
    calc ∑ n ∈ Finset.Ico 52 193, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) *
          (1 + 3 * (2035 / 10000) ^ ((n + 3) / 4)))
        ≤ 96 / 65 * ∑ n ∈ Finset.Ico 52 193, (8095 / 10000 : ℝ) ^ n := h1
      _ ≤ 96 / 65 * ((8095 / 10000 : ℝ) ^ 52 / (1 - 8095 / 10000)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 13085 / 100000000 := h3
  linarith

end Tail

/-! ## Section 5. The whole exponent -/

section Exponent

/-- The ceiling by the length: `1.0747` at the length four, `1 + 3 (0.2035) ^ ⌈n / 4⌉` at the
other lengths. -/
def muC (n : ℕ) : ℝ :=
  if n = 4 then 10747 / 10000 else 1 + 3 * (2035 / 10000) ^ ((n + 3) / 4)

theorem muC_nonneg (n : ℕ) : 0 ≤ muC n := by
  unfold muC
  split_ifs
  · norm_num
  · positivity

theorem muC_four : muC 4 = 10747 / 10000 := by
  unfold muC
  simp

theorem muC_six : muC 6 = 1 + 3 * (2035 / 10000) ^ 2 := by
  unfold muC
  norm_num

theorem muC_of_eight_le {n : ℕ} (h : 8 ≤ n) :
    muC n = 1 + 3 * (2035 / 10000) ^ ((n + 3) / 4) := by
  have hne : n ≠ 4 := by omega
  unfold muC
  simp only [hne, ↓reduceIte]

/-- The lengths below eight: four and six only. -/
theorem sum_low_eq (t : ℝ) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.range 8, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) * F n) =
      t ^ 4 * (240 * F 4) + t ^ 6 * (2560 * F 6) := by
  obtain ⟨e2, e4, e6, -⟩ := card_closedWalks_four_values
  have e1 : (closedWalks M4 1).card = 0 := card_closedWalks_four_odd (by norm_num)
  have e3 : (closedWalks M4 3).card = 0 := card_closedWalks_four_odd (by norm_num)
  have e5 : (closedWalks M4 5).card = 0 := card_closedWalks_four_odd (by norm_num)
  have e7 : (closedWalks M4 7).card = 0 := card_closedWalks_four_odd (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e1, e2, e3, e4, e5, e6, e7]
  norm_num

/-- **The exponent with one ceiling at the length four.** For `0 ≤ t ≤ 0.1619`: the ceiling
`1.0747` at the length four and `1 + 3 (0.2035) ^ ⌈n / 4⌉` at the other lengths. -/
theorem exponent_uniform_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) :
    ∑ n ∈ Finset.range 193, t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) * muC n) ≤
      28249 / 100000 := by
  rw [← Finset.sum_range_add_sum_Ico _ (by norm_num : 8 ≤ 193), sum_low_eq, muC_four,
    muC_six]
  have htail : ∑ n ∈ Finset.Ico 8 193,
      t ^ n * (((closedWalks M4 n).card : ℝ) / (2 * n) * muC n) ≤ 5345 / 100000 := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun n hn ↦ ?_)
      (sum_exponent_from_eight_le ht0 ht)
    rw [muC_of_eight_le (Finset.mem_Ico.mp hn).1]
  have c4 : (1619 / 10000 : ℝ) ^ 4 * (240 * (10747 / 10000)) ≤ 17720905 / 100000000 := by
    norm_num
  have c6 : (1619 / 10000 : ℝ) ^ 6 * (2560 * (1 + 3 * (2035 / 10000) ^ 2)) ≤
      5182972 / 100000000 := by norm_num
  have h4 : t ^ 4 * (240 * (10747 / 10000)) ≤ 17720905 / 100000000 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht 4) (by norm_num)).trans c4
  have h6 : t ^ 6 * (2560 * (1 + 3 * (2035 / 10000) ^ 2)) ≤ 5182972 / 100000000 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht 6) (by norm_num)).trans c6
  linarith

/-- **The exponent with a family at the length six.** For `0 ≤ t ≤ 0.1619` and a number `A6`
at most `2715.52` in the place of the count at the length six. -/
theorem exponent_family_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) {A6 : ℝ}
    (hA : A6 ≤ 271552 / 100) :
    ∑ n ∈ Finset.range 193, t ^ n * (if n ∈ ({6} : Finset ℕ) then A6
      else ((closedWalks M4 n).card : ℝ) / (2 * n) * muC n) ≤ 27957 / 100000 := by
  rw [← Finset.sum_range_add_sum_Ico _ (by norm_num : 8 ≤ 193)]
  have htail : ∑ n ∈ Finset.Ico 8 193, t ^ n * (if n ∈ ({6} : Finset ℕ) then A6
      else ((closedWalks M4 n).card : ℝ) / (2 * n) * muC n) ≤ 5345 / 100000 := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun n hn ↦ ?_)
      (sum_exponent_from_eight_le ht0 ht)
    have h8 := (Finset.mem_Ico.mp hn).1
    have hne6 : n ∉ ({6} : Finset ℕ) := by
      rw [Finset.mem_singleton]
      omega
    simp only [hne6, ↓reduceIte]
    rw [muC_of_eight_le h8]
  have hlow : ∑ n ∈ Finset.range 8, t ^ n * (if n ∈ ({6} : Finset ℕ) then A6
      else ((closedWalks M4 n).card : ℝ) / (2 * n) * muC n) =
      t ^ 4 * (240 * (10747 / 10000)) + t ^ 6 * A6 := by
    obtain ⟨e2, e4, -⟩ := card_closedWalks_four_values
    have e1 : (closedWalks M4 1).card = 0 := card_closedWalks_four_odd (by norm_num)
    have e3 : (closedWalks M4 3).card = 0 := card_closedWalks_four_odd (by norm_num)
    have e5 : (closedWalks M4 5).card = 0 := card_closedWalks_four_odd (by norm_num)
    have e7 : (closedWalks M4 7).card = 0 := card_closedWalks_four_odd (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e1, e2, e3, e4, e5, e7,
      Finset.mem_singleton, muC_four]
    norm_num
  rw [hlow]
  have c4 : (1619 / 10000 : ℝ) ^ 4 * (240 * (10747 / 10000)) ≤ 17720905 / 100000000 := by
    norm_num
  have c6 : (1619 / 10000 : ℝ) ^ 6 * (271552 / 100) ≤ 4890285 / 100000000 := by norm_num
  have h4 : t ^ 4 * (240 * (10747 / 10000)) ≤ 17720905 / 100000000 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht 4) (by norm_num)).trans c4
  have h60 : (0 : ℝ) ≤ t ^ 6 := pow_nonneg ht0 6
  have h6 : t ^ 6 * A6 ≤ 4890285 / 100000000 :=
    ((mul_le_mul_of_nonneg_left hA h60).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht 6) (by norm_num))).trans c6
  linarith

theorem exp_uniform_le : Real.exp (28249 / 100000) ≤ 132643 / 100000 := by
  have h := Real.exp_bound' (x := (28249 / 100000 : ℝ)) (by norm_num) (by norm_num) (n := 8)
    (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_family_le : Real.exp (27957 / 100000) ≤ 132257 / 100000 := by
  have h := Real.exp_bound' (x := (27957 / 100000 : ℝ)) (by norm_num) (by norm_num) (n := 8)
    (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

end Exponent

/-! ## Section 6. The statements -/

section Statement

theorem card_link_four : Fintype.card (Link3D M4) = 192 := by
  rw [Fintype.card_prod, card_site_four, Fintype.card_fin]

/-- **The spin one half part of the trace of one step on the slice of side four, at the
window of the first rung.** With the ceiling `1.0747` of the second moment of every closed
trail of four steps. -/
theorem halfLayer_side_four_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000)
    (h4 : ∀ p : List (Step M4), IsClosedTrail p → p.length = 4 →
      MomentCeiling (wilsonP χ β) p (10747 / 10000)) :
    ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      132643 / 100000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have ht : spinLevel 1 β ≤ 1619 / 10000 := level_one_window_le hβ0 hβ2
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hgen : ∀ p : List (Step M4), IsClosedTrail p →
      MomentCeiling (wilsonP χ β) p (muC p.length) := by
    intro p hp
    unfold muC
    split_ifs with h
    · exact h4 p hp h
    · exact momentCeiling_generic (fun _ ↦ dvd_mul_right 2 2) hβ1 hβ2 hp.2.1
  have h := halfLayer_le_families (M := M4) (fun _ ↦ by norm_num) ht0 hw hw0 ∅ (fun _ ↦ ∅)
    (fun _ ↦ 0)
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun n hn ↦ absurd hn (Finset.notMem_empty n))
    (fun p ↦ muC p.length) (fun p _ ↦ muC_nonneg p.length) (fun p hp _ ↦ hgen p hp)
    muC muC_nonneg (fun p _ _ ↦ le_rfl)
  rw [card_link_four] at h
  simp only [Finset.notMem_empty, ↓reduceIte, Nat.reduceAdd] at h
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hq)
  exact (Real.exp_le_exp.mpr (exponent_uniform_le ht0 ht)).trans exp_uniform_le

/-- **The same with a family at the length six.** Every closed walk with no backtracking of
six steps is one of the lists of a member of the finite set `S6`, the members have different
sets of links, `c s` is a ceiling of the second
moment of every list of the member `s`, and the sum of the ceilings is at most `2715.52`. -/
theorem halfLayer_side_four_le_of_family {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000)
    (h4 : ∀ p : List (Step M4), IsClosedTrail p → p.length = 4 →
      MomentCeiling (wilsonP χ β) p (10747 / 10000))
    (S6 : Finset (List (Step M4))) (c : List (Step M4) → ℝ)
    (hcov : ∀ x : List (Step M4), x.length = 6 → ClosedNB x → ∃ s ∈ S6, x ∈ orbit s)
    (hSd : ∀ s ∈ S6, ∀ s' ∈ S6, linkSet s = linkSet s' → s = s')
    (hc0 : ∀ s ∈ S6, 0 ≤ c s)
    (hc : ∀ s ∈ S6, ∀ x ∈ orbit s, MomentCeiling (wilsonP χ β) x (c s))
    (hsum : ∑ s ∈ S6, c s ≤ 271552 / 100) :
    ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      132257 / 100000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ0
  have ht : spinLevel 1 β ≤ 1619 / 10000 := level_one_window_le hβ0 hβ2
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hgen : ∀ p : List (Step M4), IsClosedTrail p →
      MomentCeiling (wilsonP χ β) p (muC p.length) := by
    intro p hp
    unfold muC
    split_ifs with h
    · exact h4 p hp h
    · exact momentCeiling_generic (fun _ ↦ dvd_mul_right 2 2) hβ1 hβ2 hp.2.1
  have hcov6 : ∀ n ∈ ({6} : Finset ℕ), ∀ x ∈ closedWalks M4 n, ∃ s ∈ S6, x ∈ orbit s := by
    intro n hn x hx
    obtain ⟨hlen, hnb⟩ := mem_closedWalks.mp hx
    exact hcov x (hlen.trans (Finset.mem_singleton.mp hn)) hnb
  have h := halfLayer_le_families (M := M4) (fun _ ↦ by norm_num) ht0 hw hw0 {6}
    (fun _ ↦ S6) c hcov6
    (fun _ _ ↦ hSd) (fun _ _ ↦ hc0) (fun _ _ ↦ hc)
    (fun p ↦ muC p.length) (fun p _ ↦ muC_nonneg p.length) (fun p hp _ ↦ hgen p hp)
    muC muC_nonneg (fun p _ _ ↦ le_rfl)
  rw [card_link_four] at h
  simp only [Nat.reduceAdd] at h
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hq)
  exact (Real.exp_le_exp.mpr (exponent_family_le ht0 ht hsum)).trans exp_family_le

end Statement

end

end Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D
