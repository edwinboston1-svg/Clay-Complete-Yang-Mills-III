import Aperanton.MasterMinimalCoreContinuumGap4D

/-!
# Forged Control 4: the cold boxes of `MMCG3a` bent from every step to step `0`

Rewritten 2026-12-01.  The control found beside the module handed `Nonempty Circle` to a
function that the control itself had typed with `IsCompactConnectedSimpleLieGroup Circle`, so
its refusal did not depend on any library statement; that text is in git at `ff30ded6a4`.
The first rewriting of the same day was a tactic block that left the side `M₀` to be inferred
from the bent hypothesis: its record held a metavariable and a second error of the aborted
block.  Here the side is named and the two applications are terms.
-/

set_option autoImplicit false

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MasterMinimalCoreContinuumGap4D

/-- The unbent application, kept in the same file: `MMCG3a`
(`master_minimalCore_clayCompleteYangMills4D_of_cover`) on `SUNGroup 2` over itself, applied
through its hypothesis `hcold_sc₀` (a cold box at every step of the faithful two-loop schedule)
and left waiting for its last two hypotheses.  Must compile. -/
example
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (SUNGroup 2) d_sc)
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 2))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_all : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (Δβ_1loop : ℝ) : True :=
  have _ := master_minimalCore_clayCompleteYangMills4D_of_cover (M₀ := M₀) F_sc L hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_all Δβ_1loop
  trivial

/-- **Forged4 (one cold box where a cold box at every step is asked).** The same application
with `hcold_sc₀` bent to the box of step `0` alone.  Must be rejected, with one type mismatch
at the bent hypothesis.  Whether the bent statement is false is not argued here: the control
shows that the row asks the cold box at every step of the schedule and does not take the box of
step `0` for it. -/
example
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (SUNGroup 2) d_sc)
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 2))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_bad :
      swapDefect4D (SUNGroup 2) F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) (dyadicConfBase M₀ 0) ≤ 1 / 80)
    (Δβ_1loop : ℝ) : True :=
  have _ := master_minimalCore_clayCompleteYangMills4D_of_cover (M₀ := M₀) F_sc L hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_bad Δβ_1loop
  trivial
