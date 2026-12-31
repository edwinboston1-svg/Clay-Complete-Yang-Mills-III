/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-!
# A uniform initial interval before a signed Wilson crossing

Keep the joint walk estimate at the actual seed coupling before rounding,
then use two different spatial sizes to pay for disjoint coupling increments.
The resulting exclusion holds at every dyadic base. The independent-start
probability uses the original wider slice and the exact vacuum trace.
-/

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.OccupiedStrip4D
open Aperanton.ColdUpToTheFirstRung4D Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.CommonWilsonSeed4D Aperanton.SignedWilsonSchedule4D
open Aperanton.WilsonBetweenBoxes4D Aperanton.WiderColdInterval
open Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D (period scale pairChance)
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D (independent_pair_floor)

namespace Aperanton.WilsonStarInitialInterval4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

private lemma walk_number {T : ℝ} (hl : 1618759 / 10000000 ≤ T) (hu : T ≤ 1619 / 10000) :
    (Real.sqrt (T ^ 8 * (4588 / 100) ^ 2) +
      ((1 + 3 / 10 ^ 4) * (1 + (1:ℝ) ^ 4 * (41305 / 100000)) - 1 -
        240 * (99 / 100) * T ^ 4)) ^ 2 < 0.07943 := by
  have hp : 0 ≤ T := by linarith only [hl]
  have h1 := pow_le_pow_left₀ (by norm_num) hl 4
  have h2 := pow_le_pow_left₀ hp hu 4
  rw [show T ^ 8 * (4588 / 100) ^ 2 = (T ^ 4 * (4588 / 100)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  refine lt_of_le_of_lt (pow_le_pow_left₀ ?_ ?_ 2) (by norm_num : (0.281832:ℝ)^2 < 0.07943)
  · linarith only [h2]
  · linarith only [h1]

/-- Evaluate the trace, joint covariance table and the same floor at the seed. -/
theorem two_at_seed : A 2 0.32957 ≤ 0.15288 := by
  let β : ℝ := 0.32957
  have hβ : 0 ≤ β := by unfold β; norm_num
  have he : β = 32957 / 100000 := by unfold β; norm_num
  have hl : 1618759 / 10000000 ≤ spinLevel 1 β := by
    rw [he]
    exact Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge (by norm_num)
  have hu : spinLevel 1 β ≤ 1619 / 10000 := by
    rw [he]
    exact Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D.level_one_window_le
      (by norm_num) le_rfl
  have ht := trace_le_upto hβ he.le (ρ := 1) zero_le_one le_rfl (by rw [one_mul, he])
  have hc := centred_lt_of_trace_pairs_floor hβ walkG walkStart chained_walkG nodup_walkG
    walkG_ne_nil walkG_differ (ε := 0.07943) (by positivity) ht (pairs_walkG_le hβ he.le)
    (floor_walkG_le hβ he.le) (walk_number hl hu)
  have ha : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) < 0.07943 :=
    projectedTotals_lt_of_centred SU2Group (posLayer_wilsonP SU2Group _ hβ _) (by norm_num) hc
  have hb := eventually_excited_le_of_wilson SU2Group su2FundRep hβ (fun _ : Fin 3 ↦ 2 * 2) ha
  refine swapDefect4D_le_of_eventually_normTrace_le_exp SU2Group su2FundRep hβ 2 ?_
  filter_upwards [hb] with K hK
  have hexp : 1 + 0.07943 ≤ Real.exp (0.15288 / 2) := by
    rw [show (0.15288 : ℝ) / 2 = (8 : ℕ) * (0.15288 / 16) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.15288 / 16)) 8)
  linarith only [hK, hexp]

variable {t : ℝ}

private theorem carry {n : ℕ} (hn : 0 < n) {b c : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
    (hc : 0 ≤ c) (ha : A n b ≤ c ^ 2) :
    A n t ≤ (c + 96 * (n : ℝ)^4 * (t-b)) ^ 2 := by
  have hp := hb.trans ht
  have h : |Real.sqrt (A n t) - Real.sqrt (A n b)| ≤
      48 * ((2 : ℕ) : ℝ) * (n : ℝ)^4 * |t-b| :=
    (wilson_slope_and_sqrt su2GaugeCarrier hn).2 b t hb hp
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h
  push_cast at h
  have hu := Real.sqrt_le_iff.mpr ⟨hc, ha⟩
  have hd : Real.sqrt (A n t) ≤ c + 96 * (n : ℝ)^4 * (t-b) := by
    linarith only [(abs_le.mp h).2, hu]
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
  rwa [Real.sq_sqrt (Aperanton.CommonWilsonSeed4D.wilson_nonneg hp n)] at hs

theorem two_guard (ht : 0.32957 ≤ t) (hu : t ≤ 0.32957175) : A 2 t ≤ 0.154991 := by
  refine le_trans (carry (by norm_num) (by norm_num) ht (by norm_num : (0:ℝ) ≤ 0.391)
    (two_at_seed.trans (by norm_num))) ?_
  push_cast
  refine (pow_le_pow_left₀ ?_ ?_ 2).trans (by norm_num : (0.393688:ℝ)^2 ≤ 0.154991)
  · linarith only [ht]
  · linarith only [hu]

private lemma double_four (ht : 0 ≤ t) (h : A 2 t ≤ 0.154991) : A 4 t ≤ 0.39212^2 := by
  have hs := wilson_powers ht (N := 2) (by linarith only [h]) 1
  norm_num at hs
  have hw := pow_le_pow_left₀ (Aperanton.CommonWilsonSeed4D.wilson_nonneg ht 2) h 2
  linarith only [hw, hs]

/-- The second increment starts only after doubling at the end of the first. -/
theorem four_guard (ht : 0.32957 ≤ t) (hu : t ≤ 0.32957181) : A 4 t < 31/200 := by
  by_cases he : t ≤ 0.32957175
  · have h := double_four (by linarith only [ht]) (two_guard ht he)
    linarith only [h]
  have hs := double_four (by norm_num) (two_guard (by norm_num) le_rfl)
  refine lt_of_le_of_lt (carry (by norm_num) (by norm_num) (le_of_not_ge he)
    (by norm_num : (0:ℝ) ≤ 0.39212) hs) ?_
  push_cast
  refine lt_of_le_of_lt (pow_le_pow_left₀ ?_ ?_ 2) (by norm_num : (0.3936:ℝ)^2 < 31/200)
  · linarith only [he]
  · linarith only [hu]

theorem common_box (ht : 0 ≤ t) (hu : t ≤ 0.32957181) : A 1024 t ≤ 49/6250 := by
  by_cases hb : t ≤ 0.32957
  · have hc := uniform_512 ht (by linarith only [hb])
    exact (stays_cold ht (N := 512) (by linarith only [hc]) 1).trans hc
  have h := four_guard (le_of_not_ge hb) hu
  have ha := wilson_powers ht h 6
  have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32/5)
    (Aperanton.CommonWilsonSeed4D.wilson_nonneg ht 4))
    (by linarith only [h] : 32 / 5 * A 4 t ≤ 124 / 125) (2 ^ 6 : ℕ)
  have hh : 32 / 5 * A 256 t < 64/100 := lt_of_le_of_lt (ha.trans hp) (by norm_num)
  exact wilson_four ht (N := 256) (by linarith only [hh])

theorem scheduled_boxes (j i : ℕ) (ht : 0 ≤ t) (hu : t ≤ 0.32957181) :
    A (side j i) t ≤ 49/6250 := by
  have hc := common_box ht hu
  have he : side j i = 2 ^ (i + (12 + j)) * 1024 := by
    unfold side base
    rw [pow_add, pow_add, pow_add]
    ring
  rw [he]
  exact (stays_cold ht (N := 1024) (by linarith only [hc]) _).trans hc

/-- A uniform exclusion of the lower hit itself, at all sizes. -/
theorem left_endpoint {j i : ℕ} {l u : ℝ} (h : First j i l u) : 0.32957181 < l := by
  by_contra! hl
  have hc := scheduled_boxes j i (by linarith only [h.strip.left]) hl
  rw [h.low] at hc
  norm_num at hc

theorem exact_trace {H : ℕ} [NeZero H] (ht : 0 ≤ t) (hu : t ≤ 0.32957181)
    (hH : 1024 ≤ H) : CubeBound t 1024 H ((28/125)^2) := by
  have hs := common_box ht hu
  exact all_sizes ht (by norm_num) hH (by linarith only [hs]) (by norm_num)
    (by linarith only [hs])

/-- Independent energy-weighted starts on the actual wide slice. -/
theorem independent_starts (ht : 0 ≤ t) (hu : t ≤ 0.32957181)
    (m : ℕ) (hn : 2097152 ≤ scale m) : 0.99999 ≤ pairChance t m := by
  have hp : (8192 : ℝ) ≤ period m := by unfold scale at hn; linarith only [hn]
  have hr := independent_pair_floor ht m (exact_trace (H := period m) ht hu
    (by have : 8192 ≤ period m := by exact_mod_cast hp
        omega))
  have hq : (((28 / 125 : ℝ) ^ 2) ^ ((period m : ℝ) / (1024 : ℕ))) ≤
      ((28 / 125 : ℝ) ^ 2) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast ((28 / 125 : ℝ) ^ 2) 8]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    push_cast at hp ⊢
    linarith only [hp]
  have he : Real.exp (-(0.06 * scale m)) ≤ 1 / 120000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hn, Real.add_one_le_exp (0.06 * scale m)])
  linarith only [hr, hq, he]

end

end Aperanton.WilsonStarInitialInterval4D
