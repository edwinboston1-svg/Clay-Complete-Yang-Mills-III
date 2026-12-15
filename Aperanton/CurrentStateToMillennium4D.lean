/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.HardPartsProved4D
import Aperanton.WeitzenbockSplitAndHaarJacobian4D
import Mathlib.Analysis.PSeries

/-!
# A step of one scale above a threshold gives the cold sequence; five routes to a grounded theory

## What it proves
* `CS1` (`IsTerminalHotBoundary`, `isTerminalHotBoundary_sSup`,
  `not_unboundedCold_iff_exists_terminal`, `unboundedCold_of_terminal_sparse_survivors`,
  `HasCumulantRadius`, `part_ne_zero_on_ball_iff_hasCumulantRadius`,
  `unboundedCold_of_uniform_cumulant_radius`,
  `UnboundedColdCriterion4D`, `unboundedCold_of_criterion`). A coupling `x > 0` is a terminal
  hot boundary when no box is cold at `x` or above it. Cold boxes at unbounded couplings fail
  exactly when a terminal hot boundary exists, and the supremum of the cold couplings is then
  one. The count of the surviving zeros of root 1333 is asked at the terminal hot boundaries
  only: if each of them has a disc in which, for every `κ > 0`, the surviving zeros number at
  most `κ L` at infinitely many sides `L`, there are cold boxes at unbounded couplings. A
  coupling with cold boxes above it is asked nothing, so a jump of the first order in the bulk
  below cold couplings does not enter. The responses of a box at a real coupling `β₀` (the
  derivatives in the coupling of the logarithm of its partition function) are within the
  radius `R` when for every `0 < r < R` there is `M ≥ 0` with `|κ n| ≤ n! M r⁻ⁿ` at every
  order `n ≥ 1`; the partition function of the box has no zero in the open disc of radius `R`
  about `β₀` exactly when its responses at `β₀` are within the radius `R`. Four criteria, each
  sufficient alone, in one statement: the count at the terminal hot boundaries; responses of
  the two boxes within one radius at infinitely many dyadic sides about every coupling; discs
  free of zeros at infinitely many dyadic sides about every coupling; slopes of the comparison
  at most linear in the rung under a continuous envelope.
* `CS2` (`UVTwoLoopDyadicStep4D`, `exists_seq_of_step`,
  `exists_coldChain_of_unboundedCold_and_uvStep`, `coldSequence_of_unboundedCold_and_uvStep`,
  `oneLoop_spin_orbital_balance`). THE STEP OF ONE SCALE ABOVE A THRESHOLD: with a constant
  `C_rem ≥ 0`, every cold box `(y, N)` at a coupling `y ≥ β_uv` has a coupling `y'` within
  `C_rem / y²` of the two-loop step of `y` at which the box of the side `2 N` is cold. FROM
  that step and cold boxes at unbounded couplings, for every faithful carrier: a base side
  `M > 0` and couplings `y m ≥ B₀ + m c₁ log 2 / 2` with the box of the side `2 ^ m M` cold at
  `y m`, every step within `C_rem / (y m)²` of the two-loop step, these errors summable (they
  are at most a constant times `1 / (m + 1)²`), and `y m → ∞`; hence
  `ColdSequenceWithSummableTwoLoopSteps` on that base side. The chain is the library's cold
  sequence itself: no statement stands between them.
* `CS3` (`ContinuumCorrelatorClauses4D`, `MillenniumColdRoute4D`,
  `coldSequence_of_millennium_route`, `MillenniumCompletionPremises4D`,
  `millennium_master_assembly_4D`, `millennium_of_terminal_sparse_survivors_and_uv_step`,
  `millennium_of_uniform_cumulant_radius_and_uv_step`,
  `millennium_of_unboundedCold_and_uv_step`, `millennium_of_orbit_width_on_seed_interval`).
  For a compact connected simple Lie group with a faithful carrier, five routes to the cold
  sequence in one statement, each sufficient alone: the reference tests along the two-loop
  orbit; the slice tests along it; cold orbits on every finite stretch; the width test on a
  seed interval; a criterion of `CS1` with the step of one scale. FROM one route and the four
  statements on the fields along cold two-loop schedules at a length `ℓ > 0`: a grounded
  theory `T` with `0 < T.Δ` and `T.Δ = log (20 / 17) / ℓ`.
* `CS4` (`CurrentAperantonState4D`, `currentAperantonState4D`). Nine statements of the library
  that the routes stand on, in one structure, with the theorem that every field holds: the
  doubling of the comparison below the bar; the entry box; the gap of the slices along the last
  cold schedule; cold boxes at unbounded couplings or a first coupling with no cold box; the
  curl form and the gauge-fixing form of a field on the links as the Bochner form and the
  Weitzenböck form (root 1346); the trace of the Weitzenböck matrix against every matrix that
  keeps the direction of a link (root 1346); the logarithm of a determinant relative to the
  matrix; a disc free of zeros against the responses at its centre; the seed interval.

## What it stands on
Root 1333 (the surviving zeros, the orbit, the readings, the tests of one torus, the seed
interval), root 1331 (discs free of zeros), root 1260 (the finish line on the cold sequence and
the four statements), root 1235 (the cold sequence and the two-loop step), root 1340 (an entire
function, real and positive on the axis, has no zero in a disc about a real centre exactly when
the derivatives of its logarithm at the centre are within the radius), and the envelope of the
slopes of `FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`.
-/

set_option autoImplicit false

namespace Aperanton.CurrentStateToMillennium4D

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.Klitys Aperanton.Psychrotes Aperanton.SurvivingZeros
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.ClayMillenniumSpec4D
open Aperanton.FiniteWilsonOrbit Aperanton.ClassicalGluing
open Aperanton.UnboundedCold Aperanton.ZerosAccumulate
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-! ## CS1. Terminal hot boundaries and the criteria for cold boxes at unbounded couplings -/

/-- A coupling `x > 0` is a terminal hot boundary of a carrier when no box is cold at `x` or
    at any coupling above it. -/
def IsTerminalHotBoundary (C : CompactNonAbelianGaugeCarrier G d) (x : ℝ) : Prop :=
  0 < x ∧ ∀ y : ℝ, x ≤ y → y ∉ coldSet C

/-- If the couplings that have a cold box are bounded above, their supremum is a terminal hot
    boundary. -/
theorem isTerminalHotBoundary_sSup (C : CompactNonAbelianGaugeCarrier G d)
    (hbd : BddAbove (coldSet C)) : IsTerminalHotBoundary C (sSup (coldSet C)) := by
  have hd0 : 0 < d := lt_of_lt_of_le (by decide) C.two_le_dim
  have hmem : 1 / (430 * (d : ℝ)) ∈ coldSet C := ⟨1, one_pos, carrier_cold_side_one C le_rfl⟩
  have hx0 : 0 < sSup (coldSet C) := lt_of_lt_of_le (by positivity) (le_csSup hbd hmem)
  refine ⟨hx0, fun y hy hmy ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (carrier_isOpen_coldSet C) y hmy
  have hin : y + δ / 2 ∈ coldSet C := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have := le_csSup hbd hin
  linarith

/-- Cold boxes at unbounded couplings fail exactly when a terminal hot boundary exists. -/
theorem not_unboundedCold_iff_exists_terminal (C : CompactNonAbelianGaugeCarrier G d) :
    ¬ UnboundedCold (swapDefect4D G C.wilsonPlaq) ↔ ∃ x : ℝ, IsTerminalHotBoundary C x := by
  constructor
  · intro hU
    have hU' : ¬ ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
        swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := hU
    obtain ⟨B, hB⟩ := not_forall.mp hU'
    exact ⟨_, isTerminalHotBoundary_sSup C
      ⟨B, fun β hβ ↦ not_lt.mp fun hlt ↦ hB ⟨β, hlt.le, hβ⟩⟩⟩
  · rintro ⟨x, -, hx⟩ hU
    obtain ⟨β, hβ, N, hN, hc⟩ := hU x
    exact hx β hβ ⟨N, hN, hc⟩

/-- **THE SPARSE SURVIVING ZEROS ARE ASKED AT TERMINAL HOT BOUNDARIES ONLY.** If every terminal
    hot boundary `x` has a disc about it in which, for every `κ > 0`, the number of the
    surviving zeros is at most `κ L` at infinitely many sides `L`, then cold boxes exist at
    unbounded couplings. A coupling below which and above which boxes are cold is not asked
    anything. -/
theorem unboundedCold_of_terminal_sparse_survivors (C : CompactNonAbelianGaugeCarrier G d)
    (h : ∀ x : ℝ, IsTerminalHotBoundary C x → ∃ ε : ℝ, 0 < ε ∧ ∀ κ : ℝ, 0 < κ →
      ∃ᶠ L : ℕ in atTop, (survivorCount C L (Metric.ball (x : ℂ) ε) : ℝ) ≤ κ * L) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  by_contra hU
  have hU' : ¬ ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := hU
  obtain ⟨B, hB⟩ := not_forall.mp hU'
  have hbd : BddAbove (coldSet C) :=
    ⟨B, fun β hβ ↦ not_lt.mp fun hlt ↦ hB ⟨β, hlt.le, hβ⟩⟩
  obtain ⟨ε, he, hf⟩ := h _ (isTerminalHotBoundary_sSup C hbd)
  obtain ⟨κ, hκ, hev⟩ := linearly_many_survivors_of_bounded_cold C hbd he
  obtain ⟨L, hle, hlt⟩ := ((hf κ hκ).and_eventually hev).exists
  exact absurd hle (not_le.mpr hlt)

/-- **THE RESPONSES OF A BOX WITHIN A RADIUS.** The responses of the box `N` at the real
    coupling `β₀` (the derivatives in the coupling of the logarithm of its partition function)
    are within the radius `R` when for every `0 < r < R` there is `M ≥ 0` with
    `|κ n| ≤ n! M r⁻ⁿ` at every order `n ≥ 1`. -/
def HasCumulantRadius (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (β₀ R : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
    |Aperanton.EveryOrderOnColdSets.actionResponse C N β₀ n| ≤
      (n.factorial : ℝ) * M * (r⁻¹) ^ n

/-- **A DISC FREE OF ZEROS IS A BOUND ON THE RESPONSES AT ITS CENTRE.** For a carrier, a box
    `N`, a real coupling `β₀` and `R > 0`: the partition function of the box has no zero in the
    open disc of radius `R` about `β₀` exactly when the responses of the box at `β₀` are within
    the radius `R`. -/
theorem part_ne_zero_on_ball_iff_hasCumulantRadius (C : CompactNonAbelianGaugeCarrier G d)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {β₀ R : ℝ} (hR : 0 < R) :
    (∀ z ∈ Metric.ball (β₀ : ℂ) R, part C N z ≠ 0) ↔ HasCumulantRadius C N β₀ R := by
  unfold HasCumulantRadius Aperanton.EveryOrderOnColdSets.actionResponse
  exact Aperanton.HardPartsProved4D.entire_ne_zero_iff_cumulantRadius
    (Z := part C N) (Zr := fun b ↦ wilsonPartition4D G C.wilsonPlaq b N) (part_diff C N)
    (fun b ↦ wilsonPartition4DComplex_ofReal G C.wilsonPlaq b N)
    (fun b ↦ wilsonPartition4D_pos G C.continuous_wilsonPlaq b N) hR

/-- **RESPONSES WITHIN ONE RADIUS AT INFINITELY MANY DYADIC SIDES GIVE COLD BOXES AT UNBOUNDED
    COUPLINGS.** If every coupling `β* > 0` lies in `(β₀, β₀ + r)` for a real centre `β₀` and
    radii `0 < r < R` with `0 ≤ β₀ - r`, a base side `M ≥ 1` and an infinite set `J` of
    exponents such that, for every `k` in `J`, the responses at `β₀` of the half box and of
    the full box of the side `2 ^ k M` are within the radius `R`, then cold boxes exist at
    unbounded couplings. -/
theorem unboundedCold_of_uniform_cumulant_radius (C : CompactNonAbelianGaugeCarrier G d)
    (h : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          HasCumulantRadius C (boxHalf4D (2 ^ k * M)) β₀ R ∧
            HasCumulantRadius C (boxFull4D (2 ^ k * M)) β₀ R) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  refine unboundedCold_of_zeros_away_from_every_coupling C fun β_star hβ ↦ ?_
  obtain ⟨β₀, R, r, M, hM, J, h0, hr, hrR, hmem, hJ, hk⟩ := h β_star hβ
  refine ⟨β₀, R, r, M, hM, J, h0, hr, hrR, hmem, hJ, fun k hkJ z hz ↦ ?_⟩
  have hR : 0 < R := hr.trans hrR
  have : NeZero (2 ^ k * M) := ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
  exact ⟨(part_ne_zero_on_ball_iff_hasCumulantRadius C (boxHalf4D (2 ^ k * M)) hR).mpr
      (hk k hkJ).1 z hz,
    (part_ne_zero_on_ball_iff_hasCumulantRadius C (boxFull4D (2 ^ k * M)) hR).mpr
      (hk k hkJ).2 z hz⟩

/-- **FOUR CRITERIA FOR COLD BOXES AT UNBOUNDED COUPLINGS**, each sufficient alone: sparse
    surviving zeros at the terminal hot boundaries; responses of the two boxes within one
    radius at infinitely many dyadic sides about every coupling; discs free of zeros at
    infinitely many dyadic sides about every coupling; slopes of the comparison at most linear
    in the rung under a continuous envelope. -/
inductive UnboundedColdCriterion4D (L : IsCompactConnectedSimpleLieGroup G) : Prop where
  | terminal_sparse_survivors
      (h : ∀ x : ℝ, IsTerminalHotBoundary L.carrier x → ∃ ε : ℝ, 0 < ε ∧ ∀ κ : ℝ, 0 < κ →
        ∃ᶠ S : ℕ in atTop,
          (survivorCount L.carrier S (Metric.ball (x : ℂ) ε) : ℝ) ≤ κ * S)
  | uniform_cumulant_radius
      (h : ∀ β_star : ℝ, 0 < β_star →
        ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
          0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
          ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
            ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
            HasCumulantRadius L.carrier (boxHalf4D (2 ^ k * M)) β₀ R ∧
              HasCumulantRadius L.carrier (boxFull4D (2 ^ k * M)) β₀ R)
  | zero_free_dyadic_discs
      (h : ∀ β_star : ℝ, 0 < β_star →
        ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
          0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
          ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
            ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
            ∀ z ∈ Metric.ball (β₀ : ℂ) R,
              wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
                wilsonPartition4DComplex G L.carrier.wilsonPlaq z (boxFull4D (2 ^ k * M)) ≠ 0)
  | linear_slope_envelope (M : ℕ) (hM : 0 < M) (env : ℝ → ℝ) (henv : Continuous env)
      (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
        swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
        defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ env β * ((k : ℝ) + 1))

/-- Each criterion gives cold boxes at unbounded couplings. -/
theorem unboundedCold_of_criterion (L : IsCompactConnectedSimpleLieGroup G)
    (hcrit : UnboundedColdCriterion4D L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  rcases hcrit with hsp | hcum | hzf | ⟨M, hM, env, henv, hslope⟩
  · exact unboundedCold_of_terminal_sparse_survivors L.carrier hsp
  · exact unboundedCold_of_uniform_cumulant_radius L.carrier hcum
  · exact unboundedCold_of_zeros_away_from_every_coupling L.carrier hzf
  · exact unboundedCold_of_continuous_envelope_linear_slopes (G := G) (L := L) hM henv hslope

/-! ## CS2. A step of one scale above a threshold gives the cold sequence -/

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The identity of the coefficients `-12 + 1 = -11` at the one-loop slope:
    `-(12 / (24 π²)) c_R log 2 + (1 / (24 π²)) c_R log 2` is minus the one-loop slope times
    `log 2`. -/
theorem oneLoop_spin_orbital_balance (F : FaithfulGaugeCarrier G d) :
    -(12 / (24 * Real.pi ^ 2)) * F.c_R * Real.log 2 +
        (1 / (24 * Real.pi ^ 2)) * F.c_R * Real.log 2 =
      -(faithfulOneLoopSlope F * Real.log 2) := by
  unfold faithfulOneLoopSlope
  ring

/-- **THE STEP OF ONE SCALE ABOVE A THRESHOLD.** With a constant `C_rem ≥ 0`: every cold box
    `(y, N)` at a coupling `y ≥ β_uv` has a coupling `y'` within `C_rem / y²` of the two-loop
    step of `y` at which the box of the doubled side is cold. -/
def UVTwoLoopDyadicStep4D (F : FaithfulGaugeCarrier G d) (β_uv C_rem : ℝ) : Prop :=
  0 ≤ C_rem ∧ ∀ (N : ℕ) (y : ℝ), 0 < N → β_uv ≤ y →
    swapDefect4D G F.wilsonPlaq y N ≤ 1 / 80 →
    ∃ y' : ℝ, |y' - carrierTwoLoopStep F y| ≤ C_rem / y ^ 2 ∧
      swapDefect4D G F.wilsonPlaq y' (2 * N) ≤ 1 / 80

/-- A sequence of reals built one step at a time from a statement that passes from each rung
    to the next. -/
theorem exists_seq_of_step {P : ℕ → ℝ → Prop} {Q : ℕ → ℝ → ℝ → Prop}
    (h0 : ∃ y, P 0 y) (hs : ∀ m y, P m y → ∃ y', P (m + 1) y' ∧ Q m y y') :
    ∃ f : ℕ → ℝ, (∀ m, P m (f m)) ∧ ∀ m, Q m (f m) (f (m + 1)) := by
  obtain ⟨y₀, hy₀⟩ := h0
  let nxt : ∀ m : ℕ, {y : ℝ // P m y} → {y : ℝ // P (m + 1) y} := fun m st ↦
    ⟨Classical.choose (hs m st.1 st.2), (Classical.choose_spec (hs m st.1 st.2)).1⟩
  let g : ∀ m : ℕ, {y : ℝ // P m y} := fun m ↦
    Nat.rec (motive := fun m ↦ {y : ℝ // P m y}) ⟨y₀, hy₀⟩ (fun m st ↦ nxt m st) m
  exact ⟨fun m ↦ (g m).1, fun m ↦ (g m).2,
    fun m ↦ (Classical.choose_spec (hs m (g m).1 (g m).2)).2⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- **FROM COLD BOXES AT UNBOUNDED COUPLINGS AND THE STEP OF ONE SCALE: A COLD CHAIN.** There
    are a base side `M > 0`, a floor `B₀` at or above the one-loop slope, and couplings `y m`
    with `y m ≥ B₀ + m c₁ log 2 / 2`, the box of the side `2 ^ m M` cold at `y m`, every step
    within `C_rem / (y m)²` of the two-loop step, these errors summable, and `y m → ∞`. -/
theorem exists_coldChain_of_unboundedCold_and_uvStep (F : FaithfulGaugeCarrier G d)
    (hunb : UnboundedCold (swapDefect4D G F.wilsonPlaq)) {β_uv C_rem : ℝ}
    (huv : UVTwoLoopDyadicStep4D F β_uv C_rem) :
    ∃ (M : ℕ) (y : ℕ → ℝ) (B₀ : ℝ), 0 < M ∧ faithfulOneLoopSlope F ≤ B₀ ∧
      (∀ m : ℕ, B₀ + (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2 / 2) ≤ y m) ∧
      (∀ m : ℕ, swapDefect4D G F.wilsonPlaq (y m) (2 ^ m * M) ≤ 1 / 80) ∧
      (∀ m : ℕ, |y (m + 1) - carrierTwoLoopStep F (y m)| ≤ C_rem / y m ^ 2) ∧
      Summable (fun m : ℕ ↦ C_rem / y m ^ 2) ∧ Tendsto y atTop atTop := by
  obtain ⟨hC, hstep⟩ := huv
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < faithfulOneLoopSlope F * Real.log 2 := mul_pos hc hl
  have hb : 0 < (51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2 := by positivity
  have hT : ∀ y : ℝ, carrierTwoLoopStep F y = y + faithfulOneLoopSlope F * Real.log 2 +
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y := fun _ ↦ rfl
  obtain ⟨B₀, hB1, hB2, hB3, hB4⟩ : ∃ B₀ : ℝ, β_uv ≤ B₀ ∧ faithfulOneLoopSlope F ≤ B₀ ∧
      faithfulOneLoopSlope F * Real.log 2 / 2 ≤ B₀ ∧
      Real.sqrt (2 * C_rem / (faithfulOneLoopSlope F * Real.log 2)) < B₀ :=
    ⟨max (max β_uv (faithfulOneLoopSlope F)) (max (faithfulOneLoopSlope F * Real.log 2 / 2)
        (Real.sqrt (2 * C_rem / (faithfulOneLoopSlope F * Real.log 2)) + 1)),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hrem : ∀ y : ℝ, B₀ ≤ y → C_rem / y ^ 2 ≤ faithfulOneLoopSlope F * Real.log 2 / 2 := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hc (hB2.trans hy)
    have h1 : 2 * C_rem / (faithfulOneLoopSlope F * Real.log 2) < y ^ 2 :=
      (Real.sqrt_lt' hy0).mp (lt_of_lt_of_le hB4 hy)
    have h2 : 2 * C_rem < y ^ 2 * (faithfulOneLoopSlope F * Real.log 2) :=
      (div_lt_iff₀ ha).mp h1
    rw [div_le_iff₀ (pow_pos hy0 2)]
    linarith
  obtain ⟨y₀, hy₀, M, hM, hcold₀⟩ := hunb B₀
  have hs : ∀ (m : ℕ) (y : ℝ),
      (B₀ + (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2 / 2) ≤ y ∧
        swapDefect4D G F.wilsonPlaq y (2 ^ m * M) ≤ 1 / 80) →
      ∃ y' : ℝ, (B₀ + ((m + 1 : ℕ) : ℝ) * (faithfulOneLoopSlope F * Real.log 2 / 2) ≤ y' ∧
        swapDefect4D G F.wilsonPlaq y' (2 ^ (m + 1) * M) ≤ 1 / 80) ∧
        |y' - carrierTwoLoopStep F y| ≤ C_rem / y ^ 2 := by
    rintro m y ⟨hy, hcold⟩
    have hmnn : 0 ≤ (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2 / 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    have hyB : B₀ ≤ y := by linarith
    have hy0 : 0 < y := lt_of_lt_of_le hc (hB2.trans hyB)
    obtain ⟨y', hy', hc'⟩ := hstep (2 ^ m * M) y (Nat.mul_pos (pow_pos two_pos m) hM)
      (hB1.trans hyB) hcold
    refine ⟨y', ⟨?_, ?_⟩, hy'⟩
    · have h1 := (abs_le.mp hy').1
      have h2 := hrem y hyB
      have h3 : 0 < ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y :=
        div_pos hb hy0
      rw [hT] at h1
      push_cast
      linarith
    · have e : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
      rw [e]
      exact hc'
  obtain ⟨f, hP, hQ⟩ := exists_seq_of_step
    (P := fun m y ↦ B₀ + (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2 / 2) ≤ y ∧
      swapDefect4D G F.wilsonPlaq y (2 ^ m * M) ≤ 1 / 80)
    (Q := fun _ y y' ↦ |y' - carrierTwoLoopStep F y| ≤ C_rem / y ^ 2)
    ⟨y₀, by simpa using hy₀, by simpa using hcold₀⟩ hs
  have hgrow : ∀ m : ℕ, B₀ + (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2 / 2) ≤ f m :=
    fun m ↦ (hP m).1
  have hsum : Summable (fun m : ℕ ↦ C_rem / f m ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hp1 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hp
    have hp2 := hp1.mul_left (C_rem / (faithfulOneLoopSlope F * Real.log 2 / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg hC (sq_nonneg _)) (fun m ↦ ?_) hp2
    have hpos : 0 < faithfulOneLoopSlope F * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      positivity
    have hlin : faithfulOneLoopSlope F * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ) ≤ f m := by
      have h1 := hgrow m
      push_cast
      linarith
    have hsq : (faithfulOneLoopSlope F * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ f m ^ 2 :=
      pow_le_pow_left₀ hpos.le hlin 2
    calc C_rem / f m ^ 2
        ≤ C_rem / (faithfulOneLoopSlope F * Real.log 2 / 2 * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hC (pow_pos hpos 2) hsq
      _ = C_rem / (faithfulOneLoopSlope F * Real.log 2 / 2) ^ 2 *
            (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  have htend : Tendsto f atTop atTop :=
    tendsto_atTop_mono hgrow (tendsto_atTop_add_const_left atTop B₀
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)))
  exact ⟨M, f, B₀, hM, hB2, hgrow, fun m ↦ (hP m).2, hQ, hsum, htend⟩

/-- **THE STEP OF ONE SCALE GIVES THE COLD SEQUENCE.** For a faithful carrier: cold boxes at
    unbounded couplings and the step of one scale above a threshold give a cold sequence with
    summable two-loop steps, on some base side. -/
theorem coldSequence_of_unboundedCold_and_uvStep (F : FaithfulGaugeCarrier G d)
    (hunb : UnboundedCold (swapDefect4D G F.wilsonPlaq)) {β_uv C_rem : ℝ}
    (huv : UVTwoLoopDyadicStep4D F β_uv C_rem) :
    ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M := by
  obtain ⟨M, y, B₀, hM, hB, hgrow, hcold, hstep, hsum, -⟩ :=
    exists_coldChain_of_unboundedCold_and_uvStep F hunb huv
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < faithfulOneLoopSlope F * Real.log 2 := mul_pos hc hl
  refine ⟨M, ?_⟩
  unfold ColdSequenceWithSummableTwoLoopSteps
  refine ⟨hM, y, fun m ↦ C_rem / y m ^ 2, hsum, Filter.Eventually.of_forall fun m ↦ ?_,
    Filter.Eventually.of_forall fun m ↦ ?_, Filter.Eventually.of_forall fun m ↦ hcold m⟩
  · have h1 := hgrow m
    have h2 : 0 ≤ (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2 / 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    linarith
  · have e : y (m + 1) - y m - faithfulOneLoopSlope F * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y m =
        y (m + 1) - carrierTwoLoopStep F (y m) := by
      unfold carrierTwoLoopStep
      ring
    rw [e]
    exact hstep m

/-! ## CS3. Five routes to the cold sequence, and the grounded theory -/

section Assembly

variable (L : IsCompactConnectedSimpleLieGroup G)
  (hfaith : Function.Injective L.carrier.rep.ρ)

/-- The four statements on the fields along cold two-loop schedules, at the length `ℓ`. -/
structure ContinuumCorrelatorClauses4D (ℓ : ℝ) : Prop where
  sign_products : SignProductsAlongColdTwoLoopSchedules
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ
  four_point_floor : FourPointFloorAlongColdTwoLoopSchedules
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ
  test_free_midpoint : TestFreeMidpointAlongColdTwoLoopSchedules
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ
  wilson_two_point_match : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ

/-- **FIVE ROUTES TO THE COLD SEQUENCE**, each sufficient alone: the reference tests along
    the orbit; the slice tests along the orbit; cold orbits on every finite stretch; the
    width test on a seed interval whose orbits keep half of every distance; a criterion for
    cold boxes at unbounded couplings with the step of one scale above a threshold. -/
inductive MillenniumColdRoute4D : Prop where
  | route_reference_slices (M : ℕ) (hM : 13728 ≤ M) (S : Set ℝ) (hk : IsCompact S)
      (hp : S ⊆ Ioi 0) (hS : S ⊆ Iic (dobrushinColdCeiling L.repDim))
      (h : ∀ m : ℕ, ∃ x ∈ S, ∀ j < m,
        (∀ i ≤ j, reading L hfaith M x i ≤ 1 / 80 + 1 / ((m : ℝ) + 1)) →
        let _ : NeZero (dyadicConfBase M j) :=
          ⟨(dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
        ∃ᶠ K : ℕ in atTop,
          referenceTest L.carrier.rep (orbit L hfaith x (j + 1)) (dyadicConfBase M j) K)
  | route_slice_tests (M : ℕ) (hM : 13728 ≤ M) (S : Set ℝ) (hk : IsCompact S)
      (hp : S ⊆ Ioi 0) (hS : S ⊆ Iic (dobrushinColdCeiling L.repDim))
      (h : ∀ m : ℕ, ∃ x ∈ S, ∀ j < m,
        (∀ i ≤ j, reading L hfaith M x i ≤ 1 / 80 + 1 / ((m : ℝ) + 1)) →
        let _ : NeZero (dyadicConfBase M j) :=
          ⟨(dyadicConfBase_pos (by omega : 0 < M) j).ne'⟩
        sliceTest L.carrier.rep (orbit L hfaith x (j + 1)) (dyadicConfBase M j)
          (1 / ((m : ℝ) + 1)))
  | route_finite_stretches (M : ℕ) (hM : 0 < M) (K : Set ℝ) (hk : IsCompact K)
      (hp : K ⊆ Ioi 0)
      (h : ∀ n : ℕ, ∃ x ∈ K, ∀ j ≤ n, reading L hfaith M x j ≤ 1 / 80 + 1 / ((n : ℝ) + 1))
  | route_orbit_width (M : ℕ) (hM : 0 < M) (q : ℝ) (hq : 0 < q)
      (hd : ∀ x ∈ Icc (q / 2) q, ∀ y ∈ Icc (q / 2) q, ∀ n : ℕ,
        |x - y| ≤ 2 * |orbit L hfaith x n - orbit L hfaith y n|)
      (hw : widthTest L hfaith M q)
  | route_crossover_and_uv_step (hcross : UnboundedColdCriterion4D L) (β_uv C_rem : ℝ)
      (huv : UVTwoLoopDyadicStep4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        β_uv C_rem)

/-- Each of the five routes gives a cold sequence with summable two-loop steps on some base
    side. -/
theorem coldSequence_of_millennium_route (hroute : MillenniumColdRoute4D L hfaith) :
    ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M := by
  rcases hroute with ⟨M, hM, S, hk, hp, hS, h⟩ | ⟨M, hM, S, hk, hp, hS, h⟩ |
    ⟨M, hM, K, hk, hp, h⟩ | ⟨M, hM, q, hq, hd, hw⟩ | ⟨hcross, β_uv, C_rem, huv⟩
  · exact ⟨M, sequence_of_referenceTests L hfaith hM hk hp hS h⟩
  · exact ⟨M, sequence_of_sliceTests L hfaith hM hk hp hS h⟩
  · exact ⟨M, cold_sequence_of_finite L hfaith hM hk hp h⟩
  · exact ⟨M, cold_sequence_of_width L hfaith hM hq hd hw⟩
  · exact coldSequence_of_unboundedCold_and_uvStep _ (unboundedCold_of_criterion L hcross) huv

/-- The premises of the finish line: one route to the cold sequence, and the four statements
    on the fields along cold two-loop schedules at the length `ℓ`. -/
structure MillenniumCompletionPremises4D (ℓ : ℝ) : Prop where
  cold_route : MillenniumColdRoute4D L hfaith
  correlator_clauses : ContinuumCorrelatorClauses4D L hfaith ℓ

/-- **FROM ONE ROUTE AND THE FOUR STATEMENTS: A GROUNDED THEORY WITH ITS GAP.** For a compact
    connected simple Lie group with a faithful carrier and a length `ℓ > 0`: FROM one of the
    five routes to the cold sequence and the four statements on the fields along cold
    two-loop schedules, there is a grounded theory `T` with `0 < T.Δ` and
    `T.Δ = log (20 / 17) / ℓ`. -/
theorem millennium_master_assembly_4D {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hprem : MillenniumCompletionPremises4D L hfaith ℓ) :
    ∃ T : GroundedYangMills4D G L, 0 < T.Δ ∧ T.Δ = Real.log (20 / 17) / ℓ := by
  obtain ⟨M, hseq⟩ := coldSequence_of_millennium_route L hfaith hprem.cold_route
  obtain ⟨T, hT⟩ := groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ hseq
    hprem.correlator_clauses.sign_products hprem.correlator_clauses.four_point_floor
    hprem.correlator_clauses.test_free_midpoint hprem.correlator_clauses.wilson_two_point_match
  exact ⟨T, hT ▸ div_pos (Real.log_pos (by norm_num)) hℓ, hT⟩

/-- FROM sparse surviving zeros at the terminal hot boundaries, the step of one scale above a
    threshold and the four statements: a grounded theory with the gap `log (20 / 17) / ℓ`. -/
theorem millennium_of_terminal_sparse_survivors_and_uv_step {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsp : ∀ x : ℝ, IsTerminalHotBoundary L.carrier x → ∃ ε : ℝ, 0 < ε ∧ ∀ κ : ℝ, 0 < κ →
      ∃ᶠ S : ℕ in atTop,
        (survivorCount L.carrier S (Metric.ball (x : ℂ) ε) : ℝ) ≤ κ * S)
    {β_uv C_rem : ℝ}
    (huv : UVTwoLoopDyadicStep4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hcorr : ContinuumCorrelatorClauses4D L hfaith ℓ) :
    ∃ T : GroundedYangMills4D G L, 0 < T.Δ ∧ T.Δ = Real.log (20 / 17) / ℓ :=
  millennium_master_assembly_4D L hfaith hℓ
    ⟨.route_crossover_and_uv_step (.terminal_sparse_survivors hsp) β_uv C_rem huv, hcorr⟩

/-- FROM responses of the two boxes within one radius at infinitely many dyadic sides about
    every coupling, the step of one scale above a threshold and the four statements: a
    grounded theory with the gap `log (20 / 17) / ℓ`. -/
theorem millennium_of_uniform_cumulant_radius_and_uv_step {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcum : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          HasCumulantRadius L.carrier (boxHalf4D (2 ^ k * M)) β₀ R ∧
            HasCumulantRadius L.carrier (boxFull4D (2 ^ k * M)) β₀ R)
    {β_uv C_rem : ℝ}
    (huv : UVTwoLoopDyadicStep4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hcorr : ContinuumCorrelatorClauses4D L hfaith ℓ) :
    ∃ T : GroundedYangMills4D G L, 0 < T.Δ ∧ T.Δ = Real.log (20 / 17) / ℓ :=
  millennium_master_assembly_4D L hfaith hℓ
    ⟨.route_crossover_and_uv_step (.uniform_cumulant_radius hcum) β_uv C_rem huv, hcorr⟩

/-- FROM the step of one scale above a threshold, cold boxes at unbounded couplings and the
    four statements: a grounded theory with the gap `log (20 / 17) / ℓ`. -/
theorem millennium_of_unboundedCold_and_uv_step {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) {β_uv C_rem : ℝ}
    (huv : UVTwoLoopDyadicStep4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hcorr : ContinuumCorrelatorClauses4D L hfaith ℓ) :
    ∃ T : GroundedYangMills4D G L, 0 < T.Δ ∧ T.Δ = Real.log (20 / 17) / ℓ := by
  obtain ⟨M, hseq⟩ := coldSequence_of_unboundedCold_and_uvStep
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hunb huv
  obtain ⟨T, hT⟩ := groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ hseq
    hcorr.sign_products hcorr.four_point_floor hcorr.test_free_midpoint
    hcorr.wilson_two_point_match
  exact ⟨T, hT ▸ div_pos (Real.log_pos (by norm_num)) hℓ, hT⟩

/-- FROM the width test on every seed interval whose orbits keep half of every distance, and
    the four statements: a grounded theory with the gap `log (20 / 17) / ℓ`. The seed interval
    is the one the library holds. -/
theorem millennium_of_orbit_width_on_seed_interval {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (hM : 0 < M)
    (hwidth : ∀ q : ℝ, 0 < q →
      (∀ x ∈ Icc (q / 2) q, ∀ y ∈ Icc (q / 2) q, ∀ n : ℕ,
        |x - y| ≤ 2 * |orbit L hfaith x n - orbit L hfaith y n|) →
      widthTest L hfaith M q)
    (hcorr : ContinuumCorrelatorClauses4D L hfaith ℓ) :
    ∃ T : GroundedYangMills4D G L, 0 < T.Δ ∧ T.Δ = Real.log (20 / 17) / ℓ := by
  obtain ⟨q, hq, -, hd⟩ := seed_interval L hfaith
  exact millennium_master_assembly_4D L hfaith hℓ
    ⟨.route_orbit_width M hM q hq hd (hwidth q hq hd), hcorr⟩

/-! ## CS4. The statements of the library under the routes, in one structure -/

/-- **THE STATEMENTS OF THE LIBRARY UNDER THE ROUTES, IN ONE STRUCTURE.** For a compact
    connected simple Lie group with an injective carrier: the doubling of the comparison below
    the bar; the entry box; the gap of the slices along the last cold schedule; cold boxes at
    unbounded couplings or a first coupling with no cold box; the curl form and the gauge-fixing
    form of a field on the links as the Bochner form and the Weitzenböck form, and the trace of
    the Weitzenböck matrix against a matrix that keeps the direction; the logarithm of a
    determinant relative to the matrix; a disc free of zeros against the responses at its
    centre; the seed interval. -/
structure CurrentAperantonState4D : Prop where
  doubling_4d : ∀ (β : ℝ) (N : ℕ), swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 →
    swapDefect4D G L.carrier.wilsonPlaq β (2 * N) ≤
      68 * (swapDefect4D G L.carrier.wilsonPlaq β N) ^ 2
  strong_coupling_entry : ∀ {β : ℝ}, 0 ≤ β → β ≤ dobrushinColdCeiling L.repDim →
    ∀ {M : ℕ}, 13728 ≤ M → swapDefect4D G L.carrier.wilsonPlaq β M ≤ 1 / 80
  unconditional_ladder_gap : ∀ (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV),
    Aperanton.W4Bridge.OSHasMassGap
      (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
        (lastColdScheduleOf G L M) M ha).datum.toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV))
  unbounded_or_zeros_accumulate :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∨
      ∃ βc : ℝ, 0 < βc ∧ (∀ b : ℝ, b < βc → b ∈ coldSet L.carrier) ∧
        (∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq βc N)
  weitzenbock_split : ∀ (d : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
      (X : Link4D N → Matrix (Fin d) (Fin d) ℂ),
    Aperanton.WeitzenbockSplitAndHaarJacobian4D.totalCurlForm U X +
        Aperanton.WeitzenbockSplitAndHaarJacobian4D.covGaugeFixForm U X =
      Aperanton.WeitzenbockSplitAndHaarJacobian4D.bochnerForm U X +
        Aperanton.WeitzenbockSplitAndHaarJacobian4D.weitzenbockForm U X
  weitzenbock_zero_trace : ∀ (d : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {m : ℕ}
      (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
      (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (D : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ),
    (∀ (x y : Site4D N) (μ ν : Fin 4), μ ≠ ν → ∀ (a b : Fin m),
        D ((x, μ), a) ((y, ν), b) = 0) →
      Matrix.trace
        (D * Aperanton.WeitzenbockSplitAndHaarJacobian4D.wilsonHessMatWeitz U T) = 0
  relative_loewner_logDet : ∀ {I : Type} [Fintype I] [DecidableEq I] {K P : Matrix I I ℝ},
    K.IsSymm → P.IsSymm → (∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v (K.mulVec v)) →
    (∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v ((K + P).mulVec v)) →
    ∀ {κ : ℝ}, 1 ≤ κ →
    (∀ v : I → ℝ, dotProduct v ((K + P).mulVec v) ≤ κ * dotProduct v (K.mulVec v)) →
    (1 / 2 : ℝ) * (Real.log (K + P).det - Real.log K.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (K⁻¹ * P) -
        (1 / (4 * κ)) * Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P))
  cumulant_radius_iff : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {β₀ R : ℝ}, 0 < R →
    ((∀ z ∈ Metric.ball (β₀ : ℂ) R, part L.carrier N z ≠ 0) ↔
      HasCumulantRadius L.carrier N β₀ R)
  seed_interval_exists : ∃ q : ℝ, 0 < q ∧ q ≤ 1 / (24 * (L.repDim : ℝ)) ∧
    ∀ x ∈ Icc (q / 2) q, ∀ y ∈ Icc (q / 2) q, ∀ n : ℕ,
      |x - y| ≤ 2 * |orbit L hfaith x n - orbit L hfaith y n|

/-- Every field of the structure is a theorem of the library. -/
theorem currentAperantonState4D : CurrentAperantonState4D L hfaith where
  doubling_4d := L.carrier.interfaceICrit_swapDefect4D.hdoub
  strong_coupling_entry := by
    intro β hβ hβ' M hM
    have h := simple_entry_box_of_oneLink L hβ hβ' hM
    linarith
  unconditional_ladder_gap := by
    intro M _ a_UV ha
    exact general_slice_gap_along_lastCold L M ha
  unbounded_or_zeros_accumulate := by
    rcases unboundedCold_or_zeros_accumulate L.carrier with hunb | ⟨βc, hpos, hbelow, hhot, -⟩
    · exact Or.inl hunb
    · exact Or.inr ⟨βc, hpos, hbelow, hhot⟩
  weitzenbock_split := by
    intro d N _ U X
    exact Aperanton.WeitzenbockSplitAndHaarJacobian4D.exact_lattice_weitzenbock_bochner_split
      U X
  weitzenbock_zero_trace := by
    intro d N _ m U T D hD
    exact
      Aperanton.WeitzenbockSplitAndHaarJacobian4D.trace_lorentzBlockDiag_mul_weitzenbock_eq_zero
        U T D hD
  relative_loewner_logDet := by
    intro I _ _ K P hK hP hKp hKPp κ hκ hle
    exact (Aperanton.HardPartsProved4D.half_log_det_add_le_trace_sub_relative_sq_mathlib
      hK hP hKp hKPp hκ hle).2.2
  cumulant_radius_iff := by
    intro N _ β₀ R hR
    exact part_ne_zero_on_ball_iff_hasCumulantRadius L.carrier N hR
  seed_interval_exists := seed_interval L hfaith

end Assembly

end

end Aperanton.CurrentStateToMillennium4D
