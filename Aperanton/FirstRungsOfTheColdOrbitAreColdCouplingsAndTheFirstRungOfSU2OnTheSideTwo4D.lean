/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FallOfTheTiltAtEqualCouplingsOnColdBoxesAndTheMatchingAlongTheTwoLoopOrbit4D

/-!
# The first rungs of the cold orbit are cold couplings, and the first rung of SU(2) on the
side two

Namespace
`Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D`.

`A(β; N) = swapDefect4D G s β N`; `x_k` is the `k`-th point of the orbit of a coupling `x₀`
under the explicit two-loop step `carrierTwoLoopStep`; `dyadicConfBase M k = 2 ^ k M`.

* `swapDefect4D_far_of_cold_side`: for the plaquette function of a representation, a cold side
  `N > 0` at a coupling `β` and `16 N ≤ M`: every side `2 ^ (k + 1) M` reads at most `1 / 700`
  at `β`.
* `swapDefect4D_far_of_side_under_one_fortyfifth`: the same from a side that reads at most
  `1 / 45`: with `256 N ≤ M`, every side `2 ^ (k + 1) M` reads at most `1 / 700`.
* `cold_orbit_rungs_iff_coldCouplings`: THE FIRST RUNGS OF THE COLD ORBIT ARE COLD COUPLINGS.
  For a faithful carrier, a coupling `x₀` and a number `K`: there is a base side `M₁ > 0` such
  that for every `M ≥ M₁` and every `k ≤ K` the box of the side `2 ^ k M` reads at most `1 / 700`
  at `x_k`, if and only if each of the couplings `x_0, …, x_K` has a cold box.
* `su2_first_rung_iff_coldCoupling`: THE FIRST RUNG OF SU(2). For `0 < x₀ ≤ 241 / 2000`: there
  is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at `x₀` and the
  box of the side `2M` at `x₁ = carrierTwoLoopStep x₀` both read at most `1 / 700`, if and only
  if the coupling `x₁` has a cold box. The box at `x₀` is in the library
  (`su2_entry_box_of_decimation`); by `su2_carrierTwoLoopStep_ge` the coupling `x₁` is at or
  above `8 / 25`.
* `su2_first_rung_of_side_two`: ON THE SIDE TWO. For `0 < x₀ ≤ 241 / 2000`: if the box of the
  side `2` reads at most `1 / 45` at `x₁`, the coupling `x₁` has a cold box and the first rung
  holds: for every large `M`, `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`, with `A(x₀; M) ≤ 1 / 700`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.OneColdBoxAnchor
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FallOfTheTiltAtEqualCouplingsOnColdBoxesAndTheMatchingAlongTheTwoLoopOrbit4D

noncomputable section

section Rep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. From one cold side to every large side -/

/-- **From a cold side to the sides of a rung.** For the plaquette function of a
    representation: if the box of the side `N > 0` is cold at `β` and `16 N ≤ M`, then for every
    `k` the box of the side `2 ^ (k + 1) M` reads at most `1 / 700` at `β`. -/
theorem swapDefect4D_far_of_cold_side {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N : ℕ}
    (hN : 0 < N) (hc : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) {M : ℕ} (hM : 16 * N ≤ M)
    (k : ℕ) :
    swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * M) ≤ 1 / 700 := by
  have h2 : 2 * M ≤ 2 ^ (k + 1) * M := by
    have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_right M (by simpa using h1)
  have hside : 32 * N ≤ 2 ^ (k + 1) * M := by omega
  exact (far_of_laws (interfaceICrit_swapDefect4D_char G R)
    (enlargementLaws_swapDefect4D_char R) β hN hc hside).2

/-- **From a side under `1 / 45` to the sides of a rung.** If the box of the side `N > 0` reads
    at most `1 / 45` at `β` and `256 N ≤ M`, then for every `k` the box of the side
    `2 ^ (k + 1) M` reads at most `1 / 700` at `β`. -/
theorem swapDefect4D_far_of_side_under_one_fortyfifth {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) {N : ℕ} (hN : 0 < N) (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) {M : ℕ}
    (hM : 256 * N ≤ M) (k : ℕ) :
    swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * M) ≤ 1 / 700 :=
  swapDefect4D_far_of_cold_side G R β (Nat.mul_pos (by norm_num) hN)
    (swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β N hA) (by omega) k

/-! ## Section 2. The first rungs of the cold orbit -/

/-- **THE FIRST RUNGS OF THE COLD ORBIT ARE COLD COUPLINGS.** For a faithful carrier `F`, a
    coupling `x₀` and a number `K`, with `x_k` the `k`-th point of the orbit of `x₀` under the
    explicit two-loop step: there is a base side `M₁ > 0` such that for every `M ≥ M₁` and every
    `k ≤ K` the box of the side `2 ^ k M` reads at most `1 / 700` at `x_k`, if and only if each
    of the couplings `x_0, …, x_K` has a cold box. -/
theorem cold_orbit_rungs_iff_coldCouplings {d : ℕ} (F : FaithfulGaugeCarrier G d) (x₀ : ℝ)
    (K : ℕ) :
    (∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M → ∀ k : ℕ, k ≤ K →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) ≤
          1 / 700) ↔
      ∀ k : ℕ, k ≤ K →
        ColdCoupling (swapDefect4D G F.wilsonPlaq) ((carrierTwoLoopStep F)^[k] x₀) := by
  constructor
  · rintro ⟨M₁, hM₁, h⟩ k hk
    exact ⟨dyadicConfBase M₁ k, dyadicConfBase_pos hM₁ k,
      (h M₁ le_rfl k hk).trans (by norm_num)⟩
  · intro hcold
    have hex : ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ (k ≤ K →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) N ≤ 1 / 80) := by
      intro k
      by_cases hk : k ≤ K
      · obtain ⟨N, hN, hc⟩ := hcold k hk
        exact ⟨N, hN, fun _ ↦ hc⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hk⟩
    choose N hNpos hNc using hex
    refine ⟨32 * ∑ k ∈ Finset.range (K + 1), N k, ?_, fun M hM k hk ↦ ?_⟩
    · have h0 : N 0 ≤ ∑ k ∈ Finset.range (K + 1), N k :=
        Finset.single_le_sum (fun i _ ↦ Nat.zero_le (N i)) (Finset.mem_range.mpr (by omega))
      have := hNpos 0
      omega
    · have hk' : N k ≤ ∑ k ∈ Finset.range (K + 1), N k :=
        Finset.single_le_sum (fun i _ ↦ Nat.zero_le (N i)) (Finset.mem_range.mpr (by omega))
      have hside : 32 * N k ≤ dyadicConfBase M k := by
        unfold dyadicConfBase
        calc 32 * N k ≤ 32 * ∑ k ∈ Finset.range (K + 1), N k := Nat.mul_le_mul_left _ hk'
          _ ≤ M := hM
          _ ≤ 2 ^ k * M := Nat.le_mul_of_pos_left _ (pow_pos two_pos k)
      exact (far_of_laws (interfaceICrit_swapDefect4D_char G F.rep)
        (enlargementLaws_swapDefect4D_char F.rep) _ (hNpos k) (hNc k hk) hside).2

end Rep

/-! ## Section 3. The first rung of SU(2) -/

/-- **THE FIRST RUNG OF SU(2) IS A COLD BOX AT THE NEXT POINT OF THE ORBIT.** For
    `0 < x₀ ≤ 241 / 2000`, with `x₁` the image of `x₀` under the explicit two-loop step of
    SU(2): there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M`
    reads at most `1 / 700` at `x₀` and the box of the side `2 M` reads at most `1 / 700` at
    `x₁`, if and only if the coupling `x₁` has a cold box. -/
theorem su2_first_rung_iff_coldCoupling {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000) :
    (∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          1 / 700) ↔
      ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) := by
  constructor
  · rintro ⟨M₁, hM₁, h⟩
    exact ⟨2 * M₁, by omega, (h M₁ le_rfl).2.trans (by norm_num)⟩
  · rintro ⟨N, hN, hc⟩
    obtain ⟨j, hj⟩ := su2_entry_box_of_decimation (by norm_num : (0 : ℝ) < 1 / 80)
    have hc0 : swapDefect4D SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).wilsonPlaq x₀ (4 * j + 7 + 1) + 0 ≤ 1 / 80 :=
      hj x₀ hx₀.le hx₀'
    have hc0' : swapDefect4D SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).wilsonPlaq x₀ (4 * j + 7 + 1) ≤ 1 / 80 := by linarith
    refine ⟨32 * (4 * j + 7 + 1 + N), by omega, fun M hM ↦ ⟨?_, ?_⟩⟩
    · exact (far_of_laws (interfaceICrit_swapDefect4D_char SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep)
        (enlargementLaws_swapDefect4D_char
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) x₀ (by omega : 0 < 4 * j + 7 + 1) hc0'
        (by omega : 32 * (4 * j + 7 + 1) ≤ M)).2
    · exact (far_of_laws (interfaceICrit_swapDefect4D_char SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep)
        (enlargementLaws_swapDefect4D_char
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) _ hN hc
        (by omega : 32 * N ≤ 2 * M)).2

/-- **THE FIRST RUNG OF SU(2) FROM THE BOX OF THE SIDE TWO.** For `0 < x₀ ≤ 241 / 2000`, with
    `x₁` the image of `x₀` under the explicit two-loop step of SU(2): if the box of the side `2`
    reads at most `1 / 45` at `x₁`, then the coupling `x₁` has a cold box, and there is a base
    side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` reads at most `1 / 700`
    at `x₀` and the box of the side `2 M` at `x₁` reads at most the box of the side `M` at `x₀`
    plus `1 / 700`. -/
theorem su2_first_rung_of_side_two {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (h2 : swapDefect4D SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).wilsonPlaq
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) 2 ≤ 1 / 45) :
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
  have hcold : ColdCoupling
      (swapDefect4D SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).wilsonPlaq)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) :=
    ⟨16 * 2, by norm_num,
      swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep _ 2 h2⟩
  refine ⟨hcold, ?_⟩
  obtain ⟨M₁, hM₁, h⟩ := (su2_first_rung_iff_coldCoupling hx₀ hx₀').mpr hcold
  refine ⟨M₁, hM₁, fun M hM ↦ ⟨(h M hM).1, ?_⟩⟩
  have h0 : 0 ≤ swapDefect4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful).wilsonPlaq x₀ M :=
    (interfaceICrit_swapDefect4D_char SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful).rep).hA_nonneg x₀ M
  have := (h M hM).2
  linarith

end

end Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
