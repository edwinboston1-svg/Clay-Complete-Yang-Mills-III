/-
  Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
  Reduces S1 with S2, without proving them: root 961's weld of the four structures holds with the
  anchor, the two size conditions and the sandwich by cold tilts deleted and ONE hypothesis in
  their place, a sequence of couplings with summable two-loop steps whose dyadic boxes are cold
  (some cold coupling of each box, not the last one); that hypothesis follows from the four
  deleted ones, and from one box under the bar with a one-sided matching of defects along one
  orbit of the explicit two-loop step.
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
import Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

set_option linter.style.header false

/-
  THE FINISH LINE ON ONE COLD SEQUENCE OF COUPLINGS WITH SUMMABLE TWO-LOOP STEPS, IN THE PLACE
  OF THE FIRST TWO MARKED STATEMENTS (CSQ1 TO CSQ6).

  ITS STRENGTH.  The module REDUCES the first two marked statements: the weld of the four
  structures holds with the anchor, the two size conditions and the sandwich by cold tilts
  deleted from its binders and ONE hypothesis in their place, which they imply. That
  hypothesis is asked by every statement that uses it.

  WHAT IT BINDS.  The swap defect `swapDefect4D` of Wilson's weight of the faithful carrier,
  the dyadic sides `dyadicConfBase`, the one-loop slope `faithfulOneLoopSlope`, the faithful
  two-loop schedules `faithfulTwoLoopBetaSchedule`, the read schedules `ColdReadSchedule`, the
  last cold schedule `dyadicLastColdSchedule`, the sandwich `UVColdTiltTwoLoopSandwichAboveHyp`
  and the four finish-line structures.

  WHAT IT PROVES.
  CSQ1 `ColdSequenceWithSummableTwoLoopSteps F M`: a positive base side `M`, a sequence `y` of
       couplings and a summable `err` with, from some index on, `c₁ ≤ y m`,
       `|y (m+1) - y m - c₁ log 2 - (51/121) c₁² log 2 / y m| ≤ err m`, and the box
       `(y m, 2^m M)` under the bar `1/80`.  It is the step law of root 1170 asked of SOME cold
       coupling of each box and not of the last one: it names no supremum of a cold set.
  CSQ2 `exists_cold_faithfulTwoLoopSchedule_of_coldSequence`.  FROM CSQ1: a faithful two-loop
       schedule all of whose dyadic boxes are cold, on the base `2^m₀ M` (root 936's flow of a
       sequence with summable steps, root 674's reparametrization).
  CSQ3 `coldSequence_of_uvSandwich_and_anchor`.  FROM the anchor, the two size conditions and
       the sandwich by cold tilts: CSQ1 on the base of the anchor (the last cold schedule).
  CSQ4 `carrierTwoLoopStep`, `coldSequence_of_cold_orbit`.  FROM one coupling `x₀ ≥ c₁` whose
       orbit under the explicit step `y + c₁ log 2 + (51/121) c₁² log 2 / y` keeps the boxes
       `2^k M` cold: CSQ1 with `err = 0`.
  CSQ5 `cold_orbit_of_entry_and_oneSided_matching`,
       `coldSequence_of_entry_and_oneSided_matching`.  FROM one box under the bar by `Δ` at
       `x₀ ≥ c₁` and the ONE-SIDED matching of the defects of consecutive boxes along the
       orbit of `x₀`, with losses whose partial sums stay at most `Δ`: the cold orbit, and CSQ1.
  CSQ6 `clayComplete4D_of_coldSequence_and_named_statements_along_read_schedules`.  THE WELD:
       at the arguments of root 961, FROM CSQ1 at one base side for the faithful carrier of
       the group and the statements S3 to S7 exactly as root 961 takes them: the four
       finish-line structures.  The first three are built on the schedule of CSQ2 (root 674);
       the fourth on the last cold schedule, which reads CSQ1 only through the unbounded cold
       couplings (root 941).

  FROM WHICH HYPOTHESES.  CSQ2 to CSQ5: the ones each names.  CSQ6: CSQ1 and S3 to S7.

  DOMAIN.  CSQ1 to CSQ5: every compact second countable Hausdorff group with a faithful
  carrier.  CSQ6: simply connected compact connected simple Lie groups whose carrier is
  injective, `ℓ_conf > 0`, `M₀ ≠ 0`.

  WHAT IT IS NOT.  No cold box above the strong-coupling band is derived.  CSQ1 is a
  hypothesis of CSQ6.  The upper endpoint of the sandwich, the slope of the defect at the bar
  and the window are not asked by CSQ6; S3 to S7 are still asked along the last cold schedule
  for the fourth structure, as in root 961.
-/

namespace Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.ContinuumO4Restoration4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UnboundedCold
open Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D

/-- **CSQ1.** A SEQUENCE OF COUPLINGS WITH SUMMABLE TWO-LOOP STEPS WHOSE DYADIC BOXES ARE COLD
    from some index on, on a positive base side. -/
def ColdSequenceWithSummableTwoLoopSteps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M : ℕ) : Prop :=
  0 < M ∧ ∃ (y err : ℕ → ℝ), Summable err ∧
    (∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F ≤ y m) ∧
    (∀ᶠ m : ℕ in atTop,
      |y (m + 1) - y m - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y m| ≤ err m) ∧
    (∀ᶠ m : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (y m) (dyadicConfBase M m) ≤ 1 / 80)

/-- **CSQ2.** FROM a cold sequence with summable two-loop steps: a faithful two-loop schedule
    all of whose dyadic boxes are cold, on the base `2 ^ m₀ * M`. -/
theorem exists_cold_faithfulTwoLoopSchedule_of_coldSequence
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ}
    (h : ColdSequenceWithSummableTwoLoopSteps F M) :
    ∃ (m₀ : ℕ) (β₀ : ℝ) (δβ : ℕ → ℝ),
      2 * faithfulOneLoopSlope F ≤ β₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) ∧
      Tendsto δβ atTop (𝓝 0) ∧
      ∀ m : ℕ,
        swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₀ δβ m)
          (dyadicConfBase (dyadicConfBase M m₀) m) ≤ 1 / 80 := by
  obtain ⟨hM, y, err, hsum, hfloor, hstep, hcold⟩ := h
  obtain ⟨Λ, ⟨hΛ, hasymp⟩, -⟩ :=
    (exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps F (ℓ_conf := 1) one_pos hM y err
      hfloor hstep hsum).2.2
  obtain ⟨m₀, β₀, δβ, h1, h2, h3, -, -, h6⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F (ℓ_conf := 1) one_pos hM hΛ y hasymp
      hcold
  exact ⟨m₀, β₀, δβ, h1, h2, h3, h6⟩

/-- **CSQ3.** FROM the anchor, the two size conditions and the sandwich by cold tilts: the
    last cold schedule of the base of the anchor is a cold sequence with summable two-loop
    steps. -/
theorem coldSequence_of_uvSandwich_and_anchor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {M₀ : ℕ} [NeZero M₀] {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope F ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    ColdSequenceWithSummableTwoLoopSteps F M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨err, hsum, hfloor, hstep⟩ :=
    summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor L F hanchor_uv_enter hanchor_c1
      hanchor_rem huv_sand
  refine ⟨hM₀, dyadicLastColdSchedule G L M₀, err, hsum, hfloor, hstep,
    Eventually.of_forall fun m => ?_⟩
  rw [hplaq]
  exact Aperanton.SimpleLieMatrixReduction4D.lastColdOf_mem G L
    (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase_pos hM₀ m)

/-- **CSQ4.** The explicit two-loop step of a faithful carrier:
    `y + c₁ log 2 + (51/121) c₁² log 2 / y`. -/
noncomputable def carrierTwoLoopStep {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (y : ℝ) : ℝ :=
  y + faithfulOneLoopSlope F * Real.log 2 +
    ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y

/-- **CSQ4.** From a coupling at or above the one-loop slope, the orbit of the explicit step
    stays at or above it. -/
theorem le_iterate_carrierTwoLoopStep {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {x₀ : ℝ} (hx₀ : faithfulOneLoopSlope F ≤ x₀) (k : ℕ) :
    faithfulOneLoopSlope F ≤ (carrierTwoLoopStep F)^[k] x₀ := by
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    have h1 : (carrierTwoLoopStep F)^[k + 1] x₀ =
        carrierTwoLoopStep F ((carrierTwoLoopStep F)^[k] x₀) :=
      Function.iterate_succ_apply' (carrierTwoLoopStep F) k x₀
    rw [h1]
    generalize (carrierTwoLoopStep F)^[k] x₀ = a at ih ⊢
    have h2 : 0 ≤ ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / a :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le)
        (lt_of_lt_of_le hc ih).le
    have h3 : 0 ≤ faithfulOneLoopSlope F * Real.log 2 := (mul_pos hc hlog2).le
    unfold carrierTwoLoopStep
    linarith [ih, h2, h3]

/-- **CSQ4.** FROM one coupling at or above the one-loop slope whose orbit under the explicit
    two-loop step keeps the dyadic boxes cold: a cold sequence with summable two-loop steps
    (the error is zero). -/
theorem coldSequence_of_cold_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {x₀ : ℝ}
    (hx₀ : faithfulOneLoopSlope F ≤ x₀)
    (hcold : ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) ≤
        1 / 80) :
    ColdSequenceWithSummableTwoLoopSteps F M := by
  have hst : ∀ k : ℕ,
      |(carrierTwoLoopStep F)^[k + 1] x₀ - (carrierTwoLoopStep F)^[k] x₀ -
          faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) /
            (carrierTwoLoopStep F)^[k] x₀| ≤ (0 : ℝ) := by
    intro k
    have h1 : (carrierTwoLoopStep F)^[k + 1] x₀ =
        carrierTwoLoopStep F ((carrierTwoLoopStep F)^[k] x₀) :=
      Function.iterate_succ_apply' (carrierTwoLoopStep F) k x₀
    rw [h1]
    generalize (carrierTwoLoopStep F)^[k] x₀ = a
    unfold carrierTwoLoopStep
    exact le_of_eq (abs_eq_zero.mpr (by ring))
  exact ⟨hM, fun k => (carrierTwoLoopStep F)^[k] x₀, fun _ => 0, summable_zero,
    Eventually.of_forall fun k => le_iterate_carrierTwoLoopStep F hx₀ k,
    Eventually.of_forall hst, Eventually.of_forall hcold⟩

/-- **CSQ5.** FROM one box under the bar by `Δ` and the one-sided matching of the defects of
    consecutive boxes along the orbit of the explicit two-loop step, with losses whose partial
    sums are at most `Δ`: every box of the orbit is cold. -/
theorem cold_orbit_of_entry_and_oneSided_matching
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} {x₀ Δ : ℝ} {δ : ℕ → ℝ}
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hentry : swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) + Δ ≤ 1 / 80)
    (hmatch : ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) +
          δ k) :
    ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) ≤
        1 / 80 := by
  have hsum : ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) ≤
        swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) +
          ∑ j ∈ Finset.range k, δ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hmatch k, ih]
  intro k
  linarith [hsum k, hΔ k, hentry]

/-- **CSQ5.** FROM one box under the bar by `Δ` at a coupling at or above the one-loop slope
    and the one-sided matching along its orbit: a cold sequence with summable two-loop
    steps. -/
theorem coldSequence_of_entry_and_oneSided_matching
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {x₀ Δ : ℝ} {δ : ℕ → ℝ}
    (hx₀ : faithfulOneLoopSlope F ≤ x₀)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hentry : swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) + Δ ≤ 1 / 80)
    (hmatch : ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) +
          δ k) :
    ColdSequenceWithSummableTwoLoopSteps F M :=
  coldSequence_of_cold_orbit F hM hx₀
    (cold_orbit_of_entry_and_oneSided_matching F hΔ hentry hmatch)

/-- **CSQ6.** THE WELD OF THE FOUR STRUCTURES ON ONE COLD SEQUENCE WITH SUMMABLE TWO-LOOP
    STEPS. At the arguments of root 961, with the anchor, the two size conditions and the
    sandwich by cold tilts deleted and the cold sequence in their place; S3 to S7 as root 961
    takes them. -/
theorem clayComplete4D_of_coldSequence_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M_c : ℕ}
    (hseq : ColdSequenceWithSummableTwoLoopSteps
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M_c)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hMc : 0 < M_c := hseq.1
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, hcold⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hseq
  have hMc' : 0 < dyadicConfBase M_c m₀ :=
    Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase_pos hMc m₀
  have hplaq : (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq =
      L.carrier.wilsonPlaq := rfl
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    intro B
    have htop := (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hM₀ hβ₀ hδlo).1
    obtain ⟨m, hm⟩ := (htop.eventually_ge_atTop B).exists
    have hc := hcold m
    rw [hplaq] at hc
    exact ⟨_, hm, dyadicConfBase (dyadicConfBase M_c m₀) m,
      Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase_pos hMc' m, hc⟩
  have hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_sc₁ →
        (∀ m : ℕ,
          -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤
            δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
              β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
          ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0' hcold'
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top := (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hM₁ hβ₁ hδ₁).1
    have hread := coldReadSchedule_of_cold_twoLoop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ hβ₁ hδ₁ hδ0' hcold'
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K _ hK_top hread
    exact (uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ M₁ K hβ_top hC₀ hMm huv
      huv1 hε₀ hmgf' (hUrsHyp (M₁ := M₁) K _ hK_top hread)
      (hmidHyp (M₁ := M₁) K _ hK_top hread) (hmatchHyp (M₁ := M₁) K _ hK_top hread)).2.2
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0' hcold'
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0' hcold'
  have : NeZero (dyadicConfBase M_c m₀) := ⟨hMc'.ne'⟩
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    clayComplete4D_of_eventuallyCold_twoLoop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ
      (M₀ := dyadicConfBase M_c m₀) hβ₀ hδlo hδ0 (Eventually.of_forall hcold)
      hlayer2A_span hlayer3B_cf
  have hread_lc := coldReadSchedule_lastCold L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀
  have hcorr : Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
    clayCompleteCorrelator_of_named_statements L hfaith
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ hM₀
      (fun {B} hB => (unboundedCold_iff_frequent_compact_ceiling_step G L hM₀).mp hunb hB)
      (fun K hK_top _ => hmgf (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ =>
        hUrsHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ =>
        hmidHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ =>
        hmatchHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top hKm => hfb3B_lc K hK_top hKm)
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

end Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
