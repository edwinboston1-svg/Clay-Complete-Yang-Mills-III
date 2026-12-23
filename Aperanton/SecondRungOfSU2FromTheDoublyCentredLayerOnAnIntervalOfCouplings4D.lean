/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D

/-!
# The second rung of SU(2) from the doubly centred layer on an interval of couplings

WHAT IT BINDS. `ColdCoupling (swapDefect4D SU2Group F.wilsonPlaq)`, the explicit two-loop step
`carrierTwoLoopStep` of the carrier of SU(2), the doubly centred inequality of the Wilson layer
on the slice `4³` (`kernelSq`, `halfImageSq`, `kernelForm`, `vacLevel`, `halfTotal`), the bar
`49 / 2000` of `coldCoupling_of_eventually_excited_le_bar`, and
`cold_orbit_rungs_iff_coldCouplings`.

WHAT IT PROVES.
* `su2_coldCoupling_of_centred`: AT EVERY COUPLING `β ≥ 0` AND EVERY BAR `0 < ε ≤ 49 / 2000`: if on
  the slice `4³`, at Wilson's weight `w = exp (β χ)`,
  `kernelSq w q² - 2 halfImageSq w q + t² < ε (vacLevel w q²)²`, then `β` has a cold box.
* `su2_carrierTwoLoopStep_twice_tenth_bounds`: THE SECOND STEP FROM THE START `1/10`. The two-loop
  step of SU(2) applied twice to `1/10` lies between `0.48890` and `0.48892`.
* `su2_second_rung_from_tenth_of_centred`: THE SECOND RUNG FROM THE CENTRED INEQUALITY ON AN
  INTERVAL. If the centred inequality at the bar `ε ≤ 49 / 2000` holds at every `β` between
  `0.48890` and `0.48892`, the coupling `x₂ = carrierTwoLoopStep (carrierTwoLoopStep (1/10))` has
  a cold box.
* `su2_rungs_to_two_of_coldCoupling_and_centred`: THE RUNGS UP TO TWO FROM ONE BASE SIDE. If the
  coupling `x₁ = carrierTwoLoopStep (1/10)` has a cold box and the centred inequality holds on
  the interval of `x₂`, there is a base side `M₁ > 0` such that for every `M ≥ M₁` and every
  `k ≤ 2` the box of the side `2 ^ k M` reads at most `1 / 700` at the `k`-th point of the orbit
  of `1/10`.

THE FIELD IT WORKS TOWARDS. The cold schedule of the first premise of the end theorem: one cold
box at the second point of the orbit of the start `1/10`. The hypothesis left is the centred
inequality on the slice of side four at the couplings between `0.48890` and `0.48892`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClayCompleteJaffeWittenTarget4D (killingRatio_su2_eq_four)
open Aperanton.RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D
open Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D

noncomputable section

/-- The carrier of SU(2). -/
local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

/-! ## A cold box from the centred inequality, at every coupling -/

/-- **A cold box of SU(2) from the doubly centred layer on the slice `4³`, at every coupling and
every bar up to `49 / 2000`.** For `β ≥ 0`, `0 < ε ≤ 49 / 2000` and `w` Wilson's weight
`exp (β χ)`: if on the slice `4³`
`kernelSq w q² - 2 halfImageSq w q + t² < ε (vacLevel w q²)²`, the coupling `β` has a cold box. -/
theorem su2_coldCoupling_of_centred {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    (hbar : ε ≤ 49 / 2000) {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group (su2Car).rep) β)
    (h :
      kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
          2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
        kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
      ε *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) β := by
  subst hw
  have hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2)
      (wilsonP (charPlaq SU2Group (su2Car).rep) β) < ε :=
    projectedTotals_lt_of_centred SU2Group (posLayer_wilsonP SU2Group _ hβ _) hε h
  have hev := eventually_excited_le_of_wilson SU2Group (su2Car).rep hβ
    (fun _ : Fin 3 ↦ 2 * 2) hlt
  exact coldCoupling_of_eventually_excited_le_bar SU2Group (su2Car).rep hβ
    (hev.mono fun K hK ↦ hK.trans hbar)

/-! ## The second step from the start `1/10` -/

/-- **The second step of SU(2) from the start `1/10`.** The two-loop step of the carrier of
SU(2) applied twice to `1/10` lies between `0.48890` and `0.48892`. -/
theorem su2_carrierTwoLoopStep_twice_tenth_bounds :
    48890 / 100000 ≤ carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10)) ∧
      carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10)) ≤ 48892 / 100000 := by
  obtain ⟨hy_lo, hy_hi⟩ := su2_carrierTwoLoopStep_tenth_bounds
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = carrierTwoLoopStep su2Car (1 / 10) := ⟨_, rfl⟩
  rw [← hy] at hy_lo hy_hi ⊢
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy_lo
  have hcR : (su2Car).c_R = 4 := killingRatio_su2_eq_four
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hπlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hπhi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hl_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hL0 : 0 ≤ Real.log 2 := le_trans (by norm_num) hl_lo.le
  have hπ2lo : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hπ2hi : Real.pi ^ 2 < 9.86961 := by nlinarith
  have hc : faithfulOneLoopSlope su2Car = 11 / (6 * Real.pi ^ 2) := by
    unfold faithfulOneLoopSlope
    rw [hcR]
    field_simp
    ring
  unfold carrierTwoLoopStep
  rw [hc]
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 11 / (6 * Real.pi ^ 2) := ⟨_, rfl⟩
  rw [← hcd]
  have hc_lo : (0.185755 : ℝ) ≤ c := by
    rw [hcd, le_div_iff₀ (by positivity)]
    linarith
  have hc_hi : c ≤ 0.185756 := by
    rw [hcd, div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc_lo
  have hcL_lo : (0.185755 : ℝ) * 0.6931471803 ≤ c * Real.log 2 :=
    mul_le_mul hc_lo hl_lo.le (by norm_num) hc0
  have hcL_hi : c * Real.log 2 ≤ 0.185756 * 0.6931471808 :=
    mul_le_mul hc_hi hl_hi.le hL0 (by norm_num)
  have hsq_lo : (0.185755 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc_lo 2
  have hsq_hi : c ^ 2 ≤ (0.185756 : ℝ) ^ 2 := pow_le_pow_left₀ hc0 hc_hi 2
  have hq_lo : (0.185755 : ℝ) ^ 2 * 0.6931471803 ≤ c ^ 2 * Real.log 2 :=
    mul_le_mul hsq_lo hl_lo.le (by norm_num) (sq_nonneg c)
  have hq_hi : c ^ 2 * Real.log 2 ≤ (0.185756 : ℝ) ^ 2 * 0.6931471808 :=
    mul_le_mul hsq_hi hl_hi.le hL0 (by norm_num)
  have hq0 : 0 ≤ c ^ 2 * Real.log 2 := mul_nonneg (sq_nonneg c) hL0
  have e3 : (51 / 121 : ℝ) * c ^ 2 * Real.log 2 / y =
      51 / 121 * (c ^ 2 * Real.log 2) / y := by ring
  rw [e3]
  have hT_lo : (51 / 121 : ℝ) * ((0.185755 : ℝ) ^ 2 * 0.6931471803) / (32957 / 100000) ≤
      51 / 121 * (c ^ 2 * Real.log 2) / y :=
    div_le_div₀ (mul_nonneg (by norm_num) hq0)
      (mul_le_mul_of_nonneg_left hq_lo (by norm_num)) hy0 hy_hi
  have hT_hi : (51 / 121 : ℝ) * (c ^ 2 * Real.log 2) / y ≤
      51 / 121 * ((0.185756 : ℝ) ^ 2 * 0.6931471808) / (32956 / 100000) :=
    div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left hq_hi (by norm_num)) (by norm_num)
      hy_lo
  constructor <;> linarith

/-! ## The second rung -/

/-- **The second rung of SU(2) from the start `1/10`, from the doubly centred layer on an
interval of couplings.** For a bar `0 < ε ≤ 49 / 2000`: if on the slice `4³`, at Wilson's weight
`w = exp (β χ)` for every `β` between `0.48890` and `0.48892`,
`kernelSq w q² - 2 halfImageSq w q + t² < ε (vacLevel w q²)²`, then the coupling
`x₂ = carrierTwoLoopStep (carrierTwoLoopStep (1/10))` has a cold box. -/
theorem su2_second_rung_from_tenth_of_centred {ε : ℝ} (hε : 0 < ε) (hbar : ε ≤ 49 / 2000)
    (h : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ, w = wilsonP (charPlaq SU2Group (su2Car).rep) β →
        kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
            2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
        ε *
          (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  obtain ⟨hlo, hhi⟩ := su2_carrierTwoLoopStep_twice_tenth_bounds
  exact su2_coldCoupling_of_centred (le_trans (by norm_num) hlo) hε hbar rfl
    (h _ hlo hhi _ rfl)

/-- **The rungs of SU(2) up to two from one base side.** If the coupling
`x₁ = carrierTwoLoopStep (1/10)` has a cold box, and the centred inequality at a bar
`0 < ε ≤ 49 / 2000` holds on the slice `4³` at every coupling between `0.48890` and `0.48892`,
there is a base side `M₁ > 0` such that for every `M ≥ M₁` and every `k ≤ 2` the box of the side
`2 ^ k M` reads at most `1 / 700` at the `k`-th point of the orbit of `1/10` under the two-loop
step. -/
theorem su2_rungs_to_two_of_coldCoupling_and_centred {ε : ℝ} (hε : 0 < ε)
    (hbar : ε ≤ 49 / 2000)
    (h1 : ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (1 / 10)))
    (h : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ, w = wilsonP (charPlaq SU2Group (su2Car).rep) β →
        kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
            2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
        ε *
          (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M → ∀ k : ℕ, k ≤ 2 →
      swapDefect4D SU2Group (su2Car).wilsonPlaq ((carrierTwoLoopStep su2Car)^[k] (1 / 10))
          (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M k) ≤ 1 / 700 := by
  have hc0 : ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) (1 / 10) := by
    obtain ⟨j, hj⟩ := su2_entry_box_of_decimation (by norm_num : (0 : ℝ) < 1 / 80)
    have h0 : swapDefect4D SU2Group (su2Car).wilsonPlaq (1 / 10) (4 * j + 7 + 1) + 0 ≤
        1 / 80 := hj (1 / 10) (by norm_num) (by norm_num)
    have h0' : swapDefect4D SU2Group (su2Car).wilsonPlaq (1 / 10) (4 * j + 7 + 1) ≤ 1 / 80 := by
      linarith
    exact ⟨4 * j + 7 + 1, by omega, h0'⟩
  have hc2 := su2_second_rung_from_tenth_of_centred hε hbar h
  refine (cold_orbit_rungs_iff_coldCouplings (G := SU2Group) su2Car (1 / 10) 2).mpr
    fun k hk ↦ ?_
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact hc0
  · exact h1
  · exact hc2

end

end Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D
