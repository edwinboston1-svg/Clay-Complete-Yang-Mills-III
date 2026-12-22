/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D

/-!
# The first rung of SU(2) at the bar 49 / 2000, by eight stages of the chain

Namespace
`Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D`.

The chain of the relaxed bar (a longer time on a cubic slice, then its three sides enlarged by
two, one at a time) is run for eight stages: the time `3` on `4³`, the slice `6³`; the time
`4`, the slice `8³`; and so on to the time `10` and the slice `20³`.

* `eventually_side_ten`: if `normTrace(4³; K; 2) - 1 ≤ 49 / 2000` at every large `K`, then
  `normTrace(20³; K; 10) ≤ 1 + 1 / 90` at every large `K`.
* `swapDefect4D_ten_le_of_eventually_excited_le`, `coldCoupling_of_eventually_excited_le_bar`:
  under that hypothesis the box of the side `10` reads at most `1 / 45` and the coupling has a
  cold box.
* `su2_first_rung_of_excited_bar`, `su2_first_rung_of_projected_totals_bar`,
  `su2_first_rung_of_centred_bar`, `su2_first_rung_from_tenth_of_centred_bar`: the first rung of
  SU(2) with `49 / 2000` in the place of `1 / 50`.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D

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
open Aperanton.RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D

noncomputable section

/-! ## Section 1. The chain of eight stages -/

section Truncation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **From the slice `4³` at the time two to the slice `20³` at the time 10.** For `β ≥ 0`:
if the excited trace of the slice `4³` at the time `2` is at most `49 / 2000` at every large
truncation, the normalised trace of the slice `20³` at the time `10` is at most `1 + 1 / 90`
at every large truncation. -/
theorem eventually_side_ten {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 49 / 2000) :
    ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 10) R β K 10 ≤ 1 + 1 / 90 := by
  have e0 : ∀ᶠ K : ℕ in atTop,
      sliceTrace G R β K 2 (fun _ : Fin 3 ↦ 4) ≤ 1 + 24500 / 1000000 := by
    filter_upwards [hev] with K hK
    have h1 := sliceTrace_eq G R β K 2 (fun _ : Fin 3 ↦ 2 * 2)
    have h2 : sliceTrace G R β K 2 (fun _ : Fin 3 ↦ 4) =
        sliceTrace G R β K 2 (fun _ : Fin 3 ↦ 2 * 2) := rfl
    rw [h2, h1]
    linarith
  -- the time 2 → 3 on the slice 4³, then the slice 4³ → 6³ at the time 3
  have p1 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 4) a := fun _ ↦ by norm_num
  have t1 := eventually_longerTime G R hβ p1 (n := 2) (m := 3) (by norm_num) (by norm_num)
    (r := 24500 / 1000000) (τ := 3835 / 1000000) (by norm_num) (by norm_num) e0
  have a1 := eventually_oneSide G R hβ p1 0 (s := 4) (z := 6) (h := 3)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 3835 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 23233 / 1000000)
    (κ₁ := 285344 / 1000000) (ρ₁ := 7338 / 1000000) (κ₂ := 194324 / 1000000)
    (ρ₂ := 6748 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t1
  have p1a := update_pos p1 0 (by norm_num : 0 < 6)
  have b1 := eventually_oneSide G R hβ p1a 1 (s := 4) (z := 6) (h := 3)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 6748 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 41179 / 1000000)
    (κ₁ := 345323 / 1000000) (ρ₁ := 13729 / 1000000) (κ₂ := 239449 / 1000000)
    (ρ₂ := 12386 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a1
  have p1b := update_pos p1a 1 (by norm_num : 0 < 6)
  have c1 := eventually_oneSide G R hβ p1b 2 (s := 4) (z := 6) (h := 3)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 12386 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 76657 / 1000000)
    (κ₁ := 424800 / 1000000) (ρ₁ := 27572 / 1000000) (κ₂ := 302104 / 1000000)
    (ρ₂ := 24223 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b1
  rw [update_three 4 6] at c1
  -- the time 3 → 4 on the slice 6³, then the slice 6³ → 8³ at the time 4
  have p2 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 6) a := fun _ ↦ by norm_num
  have t2 := eventually_longerTime G R hβ p2 (n := 3) (m := 4) (by norm_num) (by norm_num)
    (r := 24223 / 1000000) (τ := 7009 / 1000000) (by norm_num) (by norm_num) c1
  have a2 := eventually_oneSide G R hβ p2 0 (s := 6) (z := 8) (h := 4)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 7009 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 28333 / 1000000)
    (κ₁ := 168325 / 1000000) (ρ₁ := 10552 / 1000000) (κ₂ := 102723 / 1000000)
    (ρ₂ := 10052 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t2
  have p2a := update_pos p2 0 (by norm_num : 0 < 8)
  have b2 := eventually_oneSide G R hβ p2a 1 (s := 6) (z := 8) (h := 4)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 10052 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 40819 / 1000000)
    (κ₁ := 202038 / 1000000) (ρ₁ := 15547 / 1000000) (κ₂ := 124688 / 1000000)
    (ρ₂ := 14660 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a2
  have p2b := update_pos p2a 1 (by norm_num : 0 < 8)
  have c2 := eventually_oneSide G R hβ p2b 2 (s := 6) (z := 8) (h := 4)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 14660 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 59943 / 1000000)
    (κ₁ := 244833 / 1000000) (ρ₁ := 23502 / 1000000) (κ₂ := 153304 / 1000000)
    (ρ₂ := 21873 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b2
  rw [update_three 6 8] at c2
  -- the time 4 → 5 on the slice 8³, then the slice 8³ → 10³ at the time 5
  have p3 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 8) a := fun _ ↦ by norm_num
  have t3 := eventually_longerTime G R hβ p3 (n := 4) (m := 5) (by norm_num) (by norm_num)
    (r := 21873 / 1000000) (τ := 8412 / 1000000) (by norm_num) (by norm_num) c2
  have a3 := eventually_oneSide G R hβ p3 0 (s := 8) (z := 10) (h := 5)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 8412 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 28317 / 1000000)
    (κ₁ := 117823 / 1000000) (ρ₁ := 11373 / 1000000) (κ₂ := 68160 / 1000000)
    (ρ₂ := 11000 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t3
  have p3a := update_pos p3 0 (by norm_num : 0 < 10)
  have b3 := eventually_oneSide G R hβ p3a 1 (s := 8) (z := 10) (h := 5)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 11000 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 37140 / 1000000)
    (κ₁ := 138646 / 1000000) (ρ₁ := 15095 / 1000000) (κ₂ := 80780 / 1000000)
    (ρ₂ := 14512 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a3
  have p3b := update_pos p3a 1 (by norm_num : 0 < 10)
  have c3 := eventually_oneSide G R hβ p3b 2 (s := 8) (z := 10) (h := 5)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 14512 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 49198 / 1000000)
    (κ₁ := 164123 / 1000000) (ρ₁ := 20291 / 1000000) (κ₂ := 96468 / 1000000)
    (ρ₂ := 19362 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b3
  rw [update_three 8 10] at c3
  -- the time 5 → 6 on the slice 10³, then the slice 10³ → 12³ at the time 6
  have p4 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 10) a := fun _ ↦ by norm_num
  have t4 := eventually_longerTime G R hβ p4 (n := 5) (m := 6) (by norm_num) (by norm_num)
    (r := 19362 / 1000000) (τ := 8798 / 1000000) (by norm_num) (by norm_num) c3
  have a4 := eventually_oneSide G R hβ p4 0 (s := 10) (z := 12) (h := 6)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 8798 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 26628 / 1000000)
    (κ₁ := 89172 / 1000000) (ρ₁ := 11171 / 1000000) (κ₂ := 49973 / 1000000)
    (ρ₂ := 10898 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t4
  have p4a := update_pos p4 0 (by norm_num : 0 < 12)
  have b4 := eventually_oneSide G R hβ p4a 1 (s := 10) (z := 12) (h := 6)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 10898 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 33052 / 1000000)
    (κ₁ := 102991 / 1000000) (ρ₁ := 13966 / 1000000) (κ₂ := 57994 / 1000000)
    (ρ₂ := 13571 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a4
  have p4b := update_pos p4a 1 (by norm_num : 0 < 12)
  have c4 := eventually_oneSide G R hβ p4b 2 (s := 10) (z := 12) (h := 6)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 13571 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 41269 / 1000000)
    (κ₁ := 119422 / 1000000) (ρ₁ := 17588 / 1000000) (κ₂ := 67631 / 1000000)
    (ρ₂ := 17009 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b4
  rw [update_three 10 12] at c4
  -- the time 6 → 7 on the slice 12³, then the slice 12³ → 14³ at the time 7
  have p5 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 12) a := fun _ ↦ by norm_num
  have t5 := eventually_longerTime G R hβ p5 (n := 6) (m := 7) (by norm_num) (by norm_num)
    (r := 17009 / 1000000) (τ := 8626 / 1000000) (by norm_num) (by norm_num) c4
  have a5 := eventually_oneSide G R hβ p5 0 (s := 12) (z := 14) (h := 7)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 8626 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 24341 / 1000000)
    (κ₁ := 70370 / 1000000) (ρ₁ := 10507 / 1000000) (κ₂ := 38617 / 1000000)
    (ρ₂ := 10306 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t5
  have p5a := update_pos p5 0 (by norm_num : 0 < 14)
  have b5 := eventually_oneSide G R hβ p5a 1 (s := 12) (z := 14) (h := 7)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 10306 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 29126 / 1000000)
    (κ₁ := 79995 / 1000000) (ρ₁ := 12631 / 1000000) (κ₂ := 44044 / 1000000)
    (ρ₂ := 12356 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a5
  have p5b := update_pos p5a 1 (by norm_num : 0 < 14)
  have c5 := eventually_oneSide G R hβ p5b 2 (s := 12) (z := 14) (h := 7)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 12356 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 34984 / 1000000)
    (κ₁ := 91182 / 1000000) (ρ₁ := 15253 / 1000000) (κ₂ := 50397 / 1000000)
    (ρ₂ := 14874 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b5
  rw [update_three 12 14] at c5
  -- the time 7 → 8 on the slice 14³, then the slice 14³ → 16³ at the time 8
  have p6 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 14) a := fun _ ↦ by norm_num
  have t6 := eventually_longerTime G R hβ p6 (n := 7) (m := 8) (by norm_num) (by norm_num)
    (r := 14874 / 1000000) (τ := 8154 / 1000000) (by norm_num) (by norm_num) c5
  have a6 := eventually_oneSide G R hβ p6 0 (s := 14) (z := 16) (h := 8)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 8154 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 21893 / 1000000)
    (κ₁ := 56916 / 1000000) (ρ₁ := 9641 / 1000000) (κ₂ := 30768 / 1000000)
    (ρ₂ := 9493 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t6
  have p6a := update_pos p6 0 (by norm_num : 0 < 16)
  have b6 := eventually_oneSide G R hβ p6a 1 (s := 14) (z := 16) (h := 8)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 9493 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 25516 / 1000000)
    (κ₁ := 63843 / 1000000) (ρ₁ := 11273 / 1000000) (κ₂ := 34597 / 1000000)
    (ρ₂ := 11078 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a6
  have p6b := update_pos p6a 1 (by norm_num : 0 < 16)
  have c6 := eventually_oneSide G R hβ p6b 2 (s := 14) (z := 16) (h := 8)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 11078 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 29815 / 1000000)
    (κ₁ := 71751 / 1000000) (ρ₁ := 13220 / 1000000) (κ₂ := 38988 / 1000000)
    (ρ₂ := 12964 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b6
  rw [update_three 14 16] at c6
  -- the time 8 → 9 on the slice 16³, then the slice 16³ → 18³ at the time 9
  have p7 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 16) a := fun _ ↦ by norm_num
  have t7 := eventually_longerTime G R hβ p7 (n := 8) (m := 9) (by norm_num) (by norm_num)
    (r := 12964 / 1000000) (τ := 7531 / 1000000) (by norm_num) (by norm_num) c6
  have a7 := eventually_oneSide G R hβ p7 0 (s := 16) (z := 18) (h := 9)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 7531 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 19481 / 1000000)
    (κ₁ := 46741 / 1000000) (ρ₁ := 8708 / 1000000) (κ₂ := 24988 / 1000000)
    (ρ₂ := 8599 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t7
  have p7a := update_pos p7 0 (by norm_num : 0 < 18)
  have b7 := eventually_oneSide G R hβ p7a 1 (s := 16) (z := 18) (h := 9)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 8599 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 22262 / 1000000)
    (κ₁ := 51853 / 1000000) (ρ₁ := 9973 / 1000000) (κ₂ := 27768 / 1000000)
    (ρ₂ := 9835 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a7
  have p7b := update_pos p7a 1 (by norm_num : 0 < 18)
  have c7 := eventually_oneSide G R hβ p7b 2 (s := 16) (z := 18) (h := 9)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 9835 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 25486 / 1000000)
    (κ₁ := 57605 / 1000000) (ρ₁ := 11447 / 1000000) (κ₂ := 30910 / 1000000)
    (ρ₂ := 11270 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b7
  rw [update_three 16 18] at c7
  -- the time 9 → 10 on the slice 18³, then the slice 18³ → 20³ at the time 10
  have p8 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 18) a := fun _ ↦ by norm_num
  have t8 := eventually_longerTime G R hβ p8 (n := 9) (m := 10) (by norm_num) (by norm_num)
    (r := 11270 / 1000000) (τ := 6847 / 1000000) (by norm_num) (by norm_num) c7
  have a8 := eventually_oneSide G R hβ p8 0 (s := 18) (z := 20) (h := 10)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 6847 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 17206 / 1000000)
    (κ₁ := 38775 / 1000000) (ρ₁ := 7780 / 1000000) (κ₂ := 20549 / 1000000)
    (ρ₂ := 7700 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t8
  have p8a := update_pos p8 0 (by norm_num : 0 < 20)
  have b8 := eventually_oneSide G R hβ p8a 1 (s := 18) (z := 20) (h := 10)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 7700 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 19362 / 1000000)
    (κ₁ := 42615 / 1000000) (ρ₁ := 8769 / 1000000) (κ₂ := 22614 / 1000000)
    (ρ₂ := 8670 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a8
  have p8b := update_pos p8a 1 (by norm_num : 0 < 20)
  have c8 := eventually_oneSide G R hβ p8b 2 (s := 18) (z := 20) (h := 10)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 8670 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 21817 / 1000000)
    (κ₁ := 46886 / 1000000) (ρ₁ := 9899 / 1000000) (κ₂ := 24916 / 1000000)
    (ρ₂ := 9775 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b8
  rw [update_three 18 20] at c8
  filter_upwards [c8] with K hK
  have h1 := sliceTrace_eq G R β K 10 (fun _ : Fin 3 ↦ 2 * 10)
  have h2 : sliceTrace G R β K 10 (fun _ : Fin 3 ↦ 20) =
      sliceTrace G R β K 10 (fun _ : Fin 3 ↦ 2 * 10) := rfl
  rw [h2, h1] at hK
  linarith

/-- **The box of the side 10 from the excited trace of the slice `4³` at the time two.** For
the plaquette function of a representation and `β ≥ 0`: if the excited trace of the slice `4³`
at the time `2` is at most `49 / 2000` at every large truncation, the box of the side `10`
reads at most `1 / 45`. -/
theorem swapDefect4D_ten_le_of_eventually_excited_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 49 / 2000) :
    swapDefect4D G (charPlaq G R) β 10 ≤ 1 / 45 := by
  refine swapDefect4D_le_of_eventually_normTrace_le_exp G R hβ 10 ?_
  filter_upwards [eventually_side_ten G R hβ hev] with K hK
  have e : (1 / 45 : ℝ) / 2 = 1 / 90 := by norm_num
  rw [e]
  have h1 := Real.add_one_le_exp (1 / 90 : ℝ)
  linarith

/-- **A cold box from the excited trace of the slice `4³` at the time two, at the bar
`49 / 2000`.** Under the hypothesis of `swapDefect4D_ten_le_of_eventually_excited_le` the
coupling has a cold box (the box of the side `160`). -/
theorem coldCoupling_of_eventually_excited_le_bar {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 49 / 2000) :
    ColdCoupling (swapDefect4D G (charPlaq G R)) β :=
  ⟨16 * 10, by norm_num,
    swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β 10
      (swapDefect4D_ten_le_of_eventually_excited_le G R hβ hev)⟩

end Truncation

/-! ## Section 2. The first rung of SU(2) at the bar `49 / 2000` -/

/-- **The first rung of SU(2) from the excited trace of the slice `4³` at the time two, at the
bar `49 / 2000`.** For `0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`: if at `x₁` the
excited trace of the slice `4³` at the time `2` is at most `49 / 2000` at every large
truncation, then the coupling `x₁` has a cold box, and there is a base side `M₁ > 0` such that
for every `M ≥ M₁` the box of the side `M` at `x₀` reads at most `1 / 700` and
`A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_excited_bar {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (hev : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) K 2 - 1 ≤
        49 / 2000) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  have h5 : swapDefect4D SU2Group
      (charPlaq SU2Group (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) 10 ≤ 1 / 45 :=
    swapDefect4D_ten_le_of_eventually_excited_le SU2Group _ hx1 hev
  have hcold : ColdCoupling
      (swapDefect4D SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).wilsonPlaq)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) :=
    ⟨16 * 10, by norm_num,
      swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep _ 10 h5⟩
  refine ⟨hcold, ?_⟩
  obtain ⟨M₁, hM₁, h⟩ := (su2_first_rung_iff_coldCoupling hx₀ hx₀').mpr hcold
  refine ⟨M₁, hM₁, fun M hM ↦ ⟨(h M hM).1, ?_⟩⟩
  have h0 : 0 ≤ swapDefect4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful).wilsonPlaq x₀ M :=
    (interfaceICrit_swapDefect4D_char SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful).rep).hA_nonneg x₀ M
  have h2 := (h M hM).2
  linarith

/-- **The first rung of SU(2) from the projected totals of the slice `4³`, at the bar
`49 / 2000`.** For `0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀` and `w` Wilson's weight
`exp (x₁ χ)`: if on the slice `4³` `projectedTotals w < 49 / 2000`, the conclusion of
`su2_first_rung_of_excited_bar` holds. -/
theorem su2_first_rung_of_projected_totals_bar {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀' : x₀ ≤ 241 / 2000) {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    (hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) w < 49 / 2000) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  subst hw
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  exact su2_first_rung_of_excited_bar hx₀ hx₀'
    (eventually_excited_le_of_wilson SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) hlt)

/-- **The first rung of SU(2) from the doubly centred layer on the slice `4³`, at the bar
`49 / 2000`.** For `0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀` and `w` Wilson's weight
`exp (x₁ χ)`: if on the slice `4³`
`kernelSq w q² - 2 halfImageSq w q + t² < (49 / 2000) (vacLevel w q²)²`, the conclusion of
`su2_first_rung_of_excited_bar` holds. -/
theorem su2_first_rung_of_centred_bar {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    (h :
      kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
          2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
        kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
      49 / 2000 *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  have hε : (0 : ℝ) < 49 / 2000 := by norm_num
  have hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) w < 49 / 2000 := by
    subst hw
    exact projectedTotals_lt_of_centred SU2Group (posLayer_wilsonP SU2Group _ hx1 _) hε h
  exact su2_first_rung_of_projected_totals_bar hx₀ hx₀' hw hlt

/-- **The first rung of SU(2) from the start `1/10`, from the doubly centred layer on an
interval of couplings, at the bar `49 / 2000`.** If on the slice `4³`, at Wilson's weight
`w = exp (β χ)` for every `β` between `0.32956` and `0.32957`,
`kernelSq w q² - 2 halfImageSq w q + t² < (49 / 2000) (vacLevel w q²)²`, then the coupling
`x₁ = carrierTwoLoopStep (1/10)` has a cold box, and there is a base side `M₁ > 0` such that for
every `M ≥ M₁` the box of the side `M` at `1/10` reads at most `1 / 700` and
`A(x₁; 2M) ≤ A(1/10; M) + 1 / 700`. -/
theorem su2_first_rung_from_tenth_of_centred_bar
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ,
        w = wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) β →
        kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
            2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
        49 / 2000 *
          (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_of_centred_bar (by norm_num) (by norm_num) rfl
    (h _ su2_carrierTwoLoopStep_tenth_bounds.1 su2_carrierTwoLoopStep_tenth_bounds.2 _ rfl)

end

end Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D
