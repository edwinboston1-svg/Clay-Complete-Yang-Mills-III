/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D
import Aperanton.WardExchangeWithTheStarCouplingVaried4D

/-!
# A single Wilson box for the entire closed first interval

Recover the *side* in the centred walk proof, before the existential cold-coupling
conclusion. Keep the defect in Wilson units, including the two different bars
in the mirror theorem. These results have no exchange or schedule hypothesis.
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
open Aperanton.EachZoom4D Aperanton.BarThirtyOneTwoHundredths4D

namespace Aperanton.CommonWilsonSeed4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The side-two estimate with a uniform witness for every coupling, including zero.
The trace, pairs and floor are those of the actual family on the spatial slice of side four. -/
theorem seed_two {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    A 2 β ≤ 1549 / 10000 := by
  obtain ⟨T, hT⟩ : ∃ T, T = spinLevel 1 (32957 / 100000) := ⟨_, rfl⟩
  have hT1 : 1618759 / 10000000 ≤ T := by
    rw [hT]
    exact Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge (by norm_num)
  have hT2 : T ≤ 1619 / 10000 := by
    rw [hT]
    exact Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D.level_one_window_le (by norm_num)
      le_rfl
  have hT0 : 0 < T := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ
  have htT : spinLevel 1 β ≤ T := by
    rw [hT]
    exact spinLevel_one_mono hβ2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = spinLevel 1 β / T := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg ht0 hT0.le
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact (div_le_one hT0).mpr htT
  have hρT : ρ * T = spinLevel 1 β := by
    rw [hρ]
    exact div_mul_cancel₀ _ hT0.ne'
  have htr := trace_le_upto hβ hβ2 hρ0 hρ1 (le_of_eq (by rw [← hT, hρT]))
  have hnum := centred_number_lt hρ0 hρ1 hT1 hT2
  rw [hρT] at hnum
  have hc := centred_lt_of_trace_pairs_floor hβ walkG walkStart chained_walkG nodup_walkG
    walkG_ne_nil walkG_differ (ε := 804 / 10000) (by positivity) htr (pairs_walkG_le hβ hβ2)
    (floor_walkG_le hβ hβ2) hnum
  have hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) < 804 / 10000 :=
    projectedTotals_lt_of_centred SU2Group (posLayer_wilsonP SU2Group _ hβ _) (by norm_num) hc
  have hev := eventually_excited_le_of_wilson SU2Group su2FundRep hβ (fun _ : Fin 3 ↦ 2 * 2) hlt
  refine swapDefect4D_le_of_eventually_normTrace_le_exp SU2Group su2FundRep hβ 2 ?_
  filter_upwards [hev] with K hK
  have h1 : 1 + (1549 : ℝ) / 20000 + (1549 / 20000) ^ 2 / 2 ≤ Real.exp (1549 / 20000) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  rw [show (1549 / 10000 : ℝ) / 2 = 1549 / 20000 by norm_num]
  linarith only [h1, hK]

variable {β : ℝ} {N : ℕ}

theorem wilson_nonneg (hβ : 0 ≤ β) (N : ℕ) : 0 ≤ A N β := by
  unfold A
  rw [← defect_setting χ hβ N]
  exact defect_nonneg (reached_wilson su2FundRep hβ) N

/-- The unrounded contraction factor for a fixed Wilson coupling. -/
theorem wilson_powers (hβ : 0 ≤ β) (h : A N β < 31 / 200) (k : ℕ) :
    32 / 5 * A (2 ^ k * N) β ≤ (32 / 5 * A N β) ^ (2 ^ k) := by
  unfold A at *
  rw [← defect_setting χ hβ N] at h
  rw [← defect_setting χ hβ N, ← defect_setting χ hβ (2 ^ k * N)]
  exact (kept_squares_mirrors (reached_wilson su2FundRep hβ) h k).2

theorem wilson_double (hβ : 0 ≤ β) (h : A N β < 1 / 10) : A (2 * N) β ≤ 0.035 := by
  unfold A at *
  rw [← defect_setting χ hβ N] at h
  rw [← defect_setting χ hβ (2 * N)]
  have ht := (defect_double_mirrors (reached_wilson su2FundRep hβ) N).2 h
  linarith only [ht]

theorem wilson_four (hβ : 0 ≤ β) (h : A N β < 1 / 10) : A (4 * N) β ≤ 49 / 6250 := by
  have hd := wilson_double hβ h
  have hh := wilson_powers hβ (N := 2 * N) (by linarith only [hd]) 1
  rw [pow_one, ← mul_assoc, show (2 : ℕ) * 2 = 4 by rfl] at hh
  have hsq := pow_le_pow_left₀ (show 0 ≤ 32 / 5 * A (2 * N) β from
    mul_nonneg (by norm_num) (wilson_nonneg hβ _))
    (show 32 / 5 * A (2 * N) β ≤ 28 / 125 by linarith only [hd]) 2
  norm_num only [pow_one] at hh
  linarith only [hh, hsq]

theorem uniform_128 (hβ : 0 ≤ β) (hu : β ≤ 32957 / 100000) : A 128 β < 1 / 10 := by
  have hs := seed_two hβ hu
  have ht := wilson_powers hβ (N := 2) (by linarith only [hs]) 6
  have hp : (32 / 5 * A 2 β) ^ 2 ^ 6 ≤ (124 / 125) ^ 2 ^ 6 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (wilson_nonneg hβ 2))
      (by linarith only [hs]) _
  have hnum : ((124 : ℝ) / 125) ^ 2 ^ 6 < 64 / 100 := by norm_num
  have hh : 32 / 5 * A 128 β < 64 / 100 := lt_of_le_of_lt (ht.trans hp) hnum
  linarith only [hh]

/-- A common cold box with a smaller constant than 1/80. -/
theorem uniform_512 (hβ : 0 ≤ β) (hu : β ≤ 32957 / 100000) : A 512 β ≤ 49 / 6250 :=
  wilson_four hβ (uniform_128 hβ hu)

/-- Every dyadic enlargement of a cold box retains its initial bar. -/
theorem stays_cold (hβ : 0 ≤ β) (hc : A N β ≤ 1 / 80) (k : ℕ) :
    A (2 ^ k * N) β ≤ A N β := by
  have hp := wilson_powers hβ (N := N) (by linarith only [hc]) k
  have h0 := wilson_nonneg hβ N
  have hq : (32 / 5 * A N β) ^ (2 ^ k) ≤ (32 / 5 * A N β) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by linarith only [hc]) Nat.one_le_two_pow
  rw [pow_one] at hq
  linarith only [hp, hq]

end

end Aperanton.CommonWilsonSeed4D
