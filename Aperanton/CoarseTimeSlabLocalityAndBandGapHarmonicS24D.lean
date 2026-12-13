/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D
import Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

/-!
# Coarse-Time Markov Slab Factorization, Cold-Slice Spectral-Gap Floor, and Harmonic-Ladder `S2`
(`Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D`, `CTSB1` to `CTSB3`)

Establishes three unconditional structural pillars for the `S2` crossover problem on `4D` lattice
gauge theories and welds them directly into `S2` (`lastColdOf` at `uvTwoLoopEntranceThreshold` and
`dyadicLastColdSchedule`):

1. **Exact coarse-time Markov slab locality and `stapledBlockKer` slab factorization (`CTSB1`:
   `fwdTransPath_congr_of_eta_zero_false`, `fwdTransPath_congr_of_two_times`,
   `stapledLinkAct_spatial_slab_congr`, `stapledLinkKer_spatial_slab_congr`,
   `stapledLinkAct_temporal_slab_congr`, `stapledLinkKer_temporal_slab_congr`,
   `coarseTimeSlabKer`, `stapledBlockKer_eq_prod_coarseTimeSlabs`,
   `unfiltered_eta_zero_true_reads_next_slab_foil`)**:
   * Proves with zero hypotheses that every spatial coarse link `(X, mu)` (`mu != 0`) in
     `stapledLinkAct` and `stapledLinkKer` reads exclusively fine links at the two fine times
     `{t_0, t_0 + 1}` (`t_0 = dblSite4D X 0`), strictly inside coarse slab `X 0`.
   * Proves that because `faceOffsets4D 0` enforces `eta 0 = false`, every temporal coarse link
     `(X, 0)` reads exclusively fine links at `{t_0, t_0 + 1}` together with spatial fine links
     (`e.2 != 0`) on the upper boundary time slice `t_2 = dblSite4D (shiftSite4D X 0) 0`, never
     reading temporal links on `t_2` or any link on `t_2 + 1`.
   * Factors `stapledBlockKer` into the product over coarse time indices `t_c : ZMod (Nc 0)` of
     strictly positive slab kernels `coarseTimeSlabKer`, and proves the sharpness Foil 1A
     (`unfiltered_eta_zero_true_reads_next_slab_foil`) showing that an unfiltered `eta 0 = true`
     wire leaks across `t_2` along temporal links while all `192` filtered wires stay invariant.

2. **Unconditional cold-slice spectral-gap floor `log(75 / 2) / (2 N)` and `Z_2` broken-symmetry
   foil (`CTSB2`: `log_one_add_excitedNormSum_le_tracePowDefect`,
   `nearDegenerate_mode_refutes_cold_tracePowDefect`,
   `gramSlice_cold_excited_gap_floor`)**:
   * Proves for every Hermitian positive-semidefinite transfer matrix `T` and `1 <= L` that
     `log (1 + excitedNormSum hT i_0 (2 * L)) <= tracePowDefect T (2 * L)` holds unconditionally
     (at every defect level, with no `<= log 2` side premise).
   * Deduces Foil 2A: any excited mode with `(eig_i / eig_0)^(2 * L) >= 1 / 2` forces
     `log (3 / 2) <= tracePowDefect T (2 * L)` (strictly above `1 / 75`).
   * Deduces on `gramSlice G (slice4 N) R beta (K := K)` that whenever
     `polyAxis0Defect G R beta K (2 * N) (slice4 N) <= 1 / 75`, **every** positive excited
     eigenmode automatically obeys the strict spectral-gap floor
     `log (75 / 2) / (2 * N) <= log (gramTopEig / gramEig i)`.

3. **Cold additive-excess conversion and budget-free harmonic-schedule `S2` weld (`CTSB3`:
   `gramSliceOneSidedRates_of_cold_additive_excess`,
   `HarmonicLadderLogRatesHyp`, `oneColdBox_S2_of_harmonicLadder_logRates`)**:
   * Converts any additive Rayleigh excess bound `<= Delta_max` (`0 <= Delta_max`) on a cold slice
     (`polyAxis0Defect <= 1 / 75`) into `GramSliceOneSidedRates` across all excited modes with
     rate `(2 * N / log (75 / 2)) * Delta_max`.
   * Welds the budget-free harmonic ladder (`LD4`, where the rate `c * (j + 1)` is permitted to
     grow like `O(log N_j)` along `N_j = 16 * 32 ^ j` with zero half-time budget) directly into
     `UnboundedCold` and both forms of `S2` across all compact connected simple Lie groups.

## Hypotheses and domain

`CTSB1`, `CTSB2`, and `gramSliceOneSidedRates_of_cold_additive_excess` carry zero custom `...Hyp`
inputs and hold across all groups, boxes, couplings, and truncations. Section 3's `S2` weld binds
`swapDefect4D`, `lastColdOf`, `UnboundedCold`, `dyadicLastColdSchedule`, and
`uvTwoLoopEntranceThreshold` across all compact connected simple Lie groups.

GRADE AT ENTRY: CoarseTimeSlabLocalityAndBandGapHarmonicS24D

Written by hand on 2026-12-10 at 02:15 EST, on the operator's order to settle the four staged
modules. The text is the concurrent session's, staged on 2026-12-09 at 19:56 (767 lines,
digest 1768362126 42185), its records LEAN_RC=0 (module), LEAN_RC=0 (probe), LEAN_RC=1
(control). It was compiled again beside the library at HEAD a07d37ecfc with the library's
linter set: LEAN_RC=0, no warning.

READ AT THE LETTER: the header; the statements and proofs of
stapledLinkAct_spatial_slab_congr, stapledLinkAct_temporal_slab_congr, coarseTimeSlabKer and
stapledBlockKer_eq_prod_coarseTimeSlabs; the statement of
unfiltered_eta_zero_true_reads_next_slab_foil; the whole of Sections 2 and 3 (lines 500 to
767); the control and the probe. The two forward-path lemmas and the private lemmas were
read at their statements.

WHAT IT PROVES, with no named hypothesis:
  1. (CTSB1) The stapled paths of a spatial coarse link (X, mu), mu != 0, read fine links at
     the two fine times of the coarse slab of X and no other link. The 192 wires of a
     temporal coarse link (X, 0) read those and the spatial fine links of the first time
     slice of the next slab. The block kernel is the product over the coarse times of the
     slab kernels coarseTimeSlabKer, each positive and unchanged by a change of the fine
     field off its closed slab (stapledBlockKer_eq_prod_coarseTimeSlabs). On the box 6^4
     over 3^4 a wire with eta 0 = true reads the temporal link that leaves the slab (the
     foil).
  2. (CTSB2) For a Hermitian matrix with nonnegative eigenvalues and a positive top one,
     log(1 + excitedNormSum(2L)) <= tracePowDefect T (2L); a mode whose ratio to the top has
     its 2L-th power at least 1/2 puts that defect above log(3/2) > 1/75. ON A SLICE WHOSE
     TRUNCATED DEFECT AT THE TIME 2N IS AT MOST 1/75, every positive excited mode of the Gram
     slice has log(top / eig) >= log(75/2) / (2N) (gramSlice_cold_excited_gap_floor): the
     floor is read off the coldness of that box and falls like 1/N.
  3. (CTSB3a) On such a slice an additive bound Delta_max of the Rayleigh excess of every
     positive excited mode gives the one-sided rates with the rate
     (2N / log(75/2)) Delta_max.

WHAT IT PROVES FROM A NAMED STATEMENT:
  4. (CTSB3b) FROM HarmonicLadderLogRatesHyp (one-sided rates c (j + 1) on the slices of
     side 16 * 32^j along the harmonic schedule, asked where the box is cold at the
     schedule's coupling): (UNB), one cold box above the entrance threshold and a dyadic
     anchor, the two forms of S2. It is root 812's ladder theorem
     (unboundedCold_of_oneSided_rates_ladder_log) with its hypothesis named and S2's forms
     as the conclusion.

ITS STRENGTH. Items 1 to 3 take no named hypothesis; item 2's floor and item 3 take the
coldness of the box as a hypothesis of the statement. Item 4 holds S2 FROM the rates along
the ladder, the statement the line of S2 asks. The count read from root 961 stays seven.

DEGENERATE INSTANCES READ: the fine field equal to the unit in item 1's foil (every wire is
the unit); a matrix with no positive excited mode in item 2 (the floor has no member to
hold on); Delta_max = 0 in item 3 (the rate 0).

THE CONTROL WORKS: its claim (the unfiltered wire's holonomy at the changed field equal to
its holonomy at the unit field, on the group of two elements) is false as typed, the
module's foil proves its negation, and it is rejected with a type mismatch at the claim.
The probe's eighteen axiom sets are inside propext, Classical.choice, Quot.sound.

RELATION TO THE LIBRARY: no slab factorization of the block kernel was on file before this
module (searched by `coarseTimeSlab`, `stapledBlockKer_eq_prod`, `slab_congr`); items 2 and
3 stand on the Gram-slice trace formula (polyPartition4D_eq_trace_pow) and the one-sided
rates of root 811's line; item 4 on roots 812 and 958.
-/

set_option autoImplicit false

namespace Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
open Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

noncomputable section

/-! ## Section 1 (`CTSB1`): Coarse-Time Markov Slab Locality & `stapledBlockKer` Factorization -/

private lemma shiftSite4D_time_of_ne_zero {N : Fin 4 → ℕ}
    (y : Site4D N) {ν : Fin 4} (hν : ν ≠ 0) :
    shiftSite4D y ν 0 = y 0 := by
  unfold shiftSite4D
  exact Function.update_of_ne hν.symm (y ν + 1) y

private lemma shiftSite4D_time_zero {N : Fin 4 → ℕ} (y : Site4D N) :
    shiftSite4D y 0 0 = y 0 + 1 := by
  unfold shiftSite4D
  exact Function.update_self 0 (y 0 + 1) y

private lemma condStepSite_time_of_ne_zero {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) {ν : Fin 4} (hν : ν ≠ 0) (b : Bool) :
    condStepSite y ν b 0 = y 0 := by
  cases b
  · rfl
  · exact shiftSite4D_time_of_ne_zero y hν

private lemma condStepSite_time_dichotomy {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite y ν b 0 = y 0 ∨ condStepSite y ν b 0 = y 0 + 1 := by
  cases b
  · exact Or.inl rfl
  · by_cases hν : ν = 0
    · subst hν
      exact Or.inr (shiftSite4D_time_zero y)
    · exact Or.inl (shiftSite4D_time_of_ne_zero y hν)

private lemma condStepSite_time_mem_pair {Nf : Fin 4 → ℕ}
    {z y : Site4D Nf} {ν : Fin 4} {b : Bool}
    (hy : y 0 = z 0 ∨ y 0 = z 0 + 1) (hno : ν = 0 → y 0 = z 0) :
    condStepSite y ν b 0 = z 0 ∨ condStepSite y ν b 0 = z 0 + 1 := by
  by_cases hν : ν = 0
  · have hy0 : y 0 = z 0 := hno hν
    rcases condStepSite_time_dichotomy y ν b with h1 | h2
    · exact Or.inl (h1.trans hy0)
    · exact Or.inr (by rw [h2, hy0])
  · rwa [condStepSite_time_of_ne_zero y hν b]

private lemma condStepHol_congr {G : Type*} [One G] {Nf : Fin 4 → ℕ}
    {U₁ U₂ : Link4D Nf → G} {y : Site4D Nf} {ν : Fin 4} {b : Bool}
    (h : b = true → U₁ (y, ν) = U₂ (y, ν)) :
    condStepHol U₁ y ν b = condStepHol U₂ y ν b := by
  cases b
  · rfl
  · exact h rfl

/-- **`CTSB1a` (`fwdTransPath_congr_of_eta_zero_false`).**
    When `η 0 = false`, `fwdTransPath U z η σ` stays entirely on the single fine-time slice
    `z 0` and reads exclusively spatial fine links `(y, ν)` with `y 0 = z 0` and `ν ≠ 0`. -/
theorem fwdTransPath_congr_of_eta_zero_false {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    {U₁ U₂ : Link4D Nf → G} (z : Site4D Nf) {η : Fin 4 → Bool}
    (hη0 : η 0 = false) (σ : Equiv.Perm (Fin 4))
    (hU : ∀ e : Link4D Nf, e.1 0 = z 0 ∧ e.2 ≠ 0 → U₁ e = U₂ e) :
    fwdTransPath U₁ z η σ = fwdTransPath U₂ z η σ := by
  have hstep_t : ∀ (y : Site4D Nf) (ν : Fin 4),
      y 0 = z 0 → condStepSite y ν (η ν) 0 = z 0 := by
    intro y ν hy
    by_cases hν : ν = 0
    · subst hν
      rw [hη0]
      exact hy
    · rw [condStepSite_time_of_ne_zero y hν]
      exact hy
  have hstep_h : ∀ (y : Site4D Nf) (ν : Fin 4),
      y 0 = z 0 → condStepHol U₁ y ν (η ν) = condStepHol U₂ y ν (η ν) := by
    intro y ν hy
    refine condStepHol_congr fun hb ↦ hU (y, ν) ⟨hy, ?_⟩
    intro hν0
    dsimp only at hν0
    rw [hν0, hη0] at hb
    exact Bool.noConfusion hb
  set y0 := z
  set y1 := condStepSite y0 (σ 0) (η (σ 0))
  set y2 := condStepSite y1 (σ 1) (η (σ 1))
  set y3 := condStepSite y2 (σ 2) (η (σ 2))
  have ht0 : y0 0 = z 0 := rfl
  have ht1 : y1 0 = z 0 := hstep_t y0 (σ 0) ht0
  have ht2 : y2 0 = z 0 := hstep_t y1 (σ 1) ht1
  have ht3 : y3 0 = z 0 := hstep_t y2 (σ 2) ht2
  unfold fwdTransPath
  dsimp only
  rw [hstep_h y0 (σ 0) ht0, hstep_h y1 (σ 1) ht1, hstep_h y2 (σ 2) ht2, hstep_h y3 (σ 3) ht3]

/-- **`CTSB1b` (`fwdTransPath_congr_of_two_times`).**
    For arbitrary `η : Fin 4 → Bool` and permutation `σ : Equiv.Perm (Fin 4)`, injectivity of `σ`
    limits time steps along axis `0` to at most one unit, so `fwdTransPath U z η σ` reads
    exclusively fine links at fine times `z 0` and `z 0 + 1`. -/
theorem fwdTransPath_congr_of_two_times {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    {U₁ U₂ : Link4D Nf → G} (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (hU : ∀ e : Link4D Nf, (e.1 0 = z 0 ∨ e.1 0 = z 0 + 1) → U₁ e = U₂ e) :
    fwdTransPath U₁ z η σ = fwdTransPath U₂ z η σ := by
  set y0 := z
  set y1 := condStepSite y0 (σ 0) (η (σ 0))
  set y2 := condStepSite y1 (σ 1) (η (σ 1))
  set y3 := condStepSite y2 (σ 2) (η (σ 2))
  have ht0 : y0 0 = z 0 ∨ y0 0 = z 0 + 1 := Or.inl rfl
  have h_all : (y1 0 = z 0 ∨ y1 0 = z 0 + 1) ∧
      (y2 0 = z 0 ∨ y2 0 = z 0 + 1) ∧
      (y3 0 = z 0 ∨ y3 0 = z 0 + 1) := by
    by_cases hs0 : σ 0 = 0
    · have hs1 : σ 1 ≠ 0 := fun h ↦
        absurd (σ.injective (h.trans hs0.symm)) (by decide)
      have hs2 : σ 2 ≠ 0 := fun h ↦
        absurd (σ.injective (h.trans hs0.symm)) (by decide)
      have hy1 : y1 0 = z 0 ∨ y1 0 = z 0 + 1 :=
        condStepSite_time_mem_pair ht0 (fun _ ↦ rfl)
      have hy2 : y2 0 = y1 0 := condStepSite_time_of_ne_zero y1 hs1 (η (σ 1))
      have hy3 : y3 0 = y2 0 := condStepSite_time_of_ne_zero y2 hs2 (η (σ 2))
      exact ⟨hy1, hy2 ▸ hy1, (hy3.trans hy2) ▸ hy1⟩
    · have hy1_eq : y1 0 = z 0 := condStepSite_time_of_ne_zero y0 hs0 (η (σ 0))
      by_cases hs1 : σ 1 = 0
      · have hs2 : σ 2 ≠ 0 := fun h ↦
          absurd (σ.injective (h.trans hs1.symm)) (by decide)
        have hy2 : y2 0 = z 0 ∨ y2 0 = z 0 + 1 :=
          condStepSite_time_mem_pair (Or.inl hy1_eq) (fun _ ↦ hy1_eq)
        have hy3 : y3 0 = y2 0 := condStepSite_time_of_ne_zero y2 hs2 (η (σ 2))
        exact ⟨Or.inl hy1_eq, hy2, hy3 ▸ hy2⟩
      · have hy2_eq : y2 0 = z 0 :=
          (condStepSite_time_of_ne_zero y1 hs1 (η (σ 1))).trans hy1_eq
        have hy3 : y3 0 = z 0 ∨ y3 0 = z 0 + 1 :=
          condStepSite_time_mem_pair (Or.inl hy2_eq) (fun _ ↦ hy2_eq)
        exact ⟨Or.inl hy1_eq, Or.inl hy2_eq, hy3⟩
  unfold fwdTransPath
  dsimp only
  rw [condStepHol_congr (fun _ ↦ hU (y0, σ 0) ht0),
    condStepHol_congr (fun _ ↦ hU (y1, σ 1) h_all.1),
    condStepHol_congr (fun _ ↦ hU (y2, σ 2) h_all.2.1),
    condStepHol_congr (fun _ ↦ hU (y3, σ 3) h_all.2.2)]

private lemma blockSite4D_time_mem_pair {Nc Nf : Fin 4 → ℕ}
    (X : Site4D Nc) (η : Fin 4 → Bool) :
    blockSite4D (Nf := Nf) X η 0 = dblSite4D (Nf := Nf) X 0 ∨
    blockSite4D (Nf := Nf) X η 0 = dblSite4D (Nf := Nf) X 0 + 1 := by
  unfold blockSite4D fineOffset boolStep
  dsimp only [Pi.add_apply]
  cases η 0
  · left
    simp
  · right
    simp

/-- **`CTSB1c` (`stapledLinkAct_spatial_slab_congr`).**
    For any spatial coarse link `(X, μ)` (`μ ≠ 0`), `stapledPathHolonomy` and `stapledLinkAct`
    depend exclusively on fine links at fine times `{t₀, t₀ + 1}` (`t₀ = dblSite4D X 0`). -/
theorem stapledLinkAct_spatial_slab_congr {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (s : G → ℝ) (a : ℝ) {U₁ U₂ : Link4D Nf → G}
    (X : Site4D Nc) {μ : Fin 4} (hμ : μ ≠ 0) (v : G)
    (hU : ∀ e : Link4D Nf,
      (e.1 0 = dblSite4D (Nf := Nf) X 0 ∨ e.1 0 = dblSite4D (Nf := Nf) X 0 + 1) →
        U₁ e = U₂ e) :
    (∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy U₁ (X, μ) η σ = stapledPathHolonomy U₂ (X, μ) η σ) ∧
    stapledLinkAct s a U₁ (X, μ) v = stapledLinkAct s a U₂ (X, μ) v := by
  have hhol : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy U₁ (X, μ) η σ = stapledPathHolonomy U₂ (X, μ) η σ := by
    intro η σ
    unfold stapledPathHolonomy longTwoStep
    dsimp only
    have hf1 := fwdTransPath_congr_of_two_times (dblSite4D (Nf := Nf) X) η σ hU
    have hshX : dblSite4D (Nf := Nf) (shiftSite4D X μ) 0 = dblSite4D (Nf := Nf) X 0 := by
      unfold dblSite4D
      rw [shiftSite4D_time_of_ne_zero X hμ]
    have hf2 := fwdTransPath_congr_of_two_times (dblSite4D (Nf := Nf) (shiftSite4D X μ)) η σ
      (fun e he ↦ hU e (by rwa [hshX] at he))
    have hzb := blockSite4D_time_mem_pair (Nf := Nf) X η
    have hzb_sh : shiftSite4D (blockSite4D (Nf := Nf) X η) μ 0 =
        blockSite4D (Nf := Nf) X η 0 :=
      shiftSite4D_time_of_ne_zero _ hμ
    have hl1 : U₁ (blockSite4D X η, μ) = U₂ (blockSite4D X η, μ) := hU _ hzb
    have hl2 : U₁ (shiftSite4D (blockSite4D X η) μ, μ) =
        U₂ (shiftSite4D (blockSite4D X η) μ, μ) :=
      hU _ (by dsimp only; rwa [hzb_sh])
    rw [hf1, hl1, hl2, hf2]
  refine ⟨hhol, ?_⟩
  rw [stapledLinkAct_def, stapledLinkAct_def]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hhol η σ]

theorem stapledLinkKer_spatial_slab_congr (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) {U₁ U₂ : Link4D Nf → G}
    (X : Site4D Nc) {μ : Fin 4} (hμ : μ ≠ 0) (v : G)
    (hU : ∀ e : Link4D Nf,
      (e.1 0 = dblSite4D (Nf := Nf) X 0 ∨ e.1 0 = dblSite4D (Nf := Nf) X 0 + 1) →
        U₁ e = U₂ e) :
    stapledLinkKer G s a U₁ (X, μ) v = stapledLinkKer G s a U₂ (X, μ) v := by
  unfold stapledLinkKer stapledLinkNorm
  rw [(stapledLinkAct_spatial_slab_congr s a X hμ v hU).2]
  congr 2
  funext w
  rw [(stapledLinkAct_spatial_slab_congr s a X hμ w hU).2]

/-- **`CTSB1d` (`stapledLinkAct_temporal_slab_congr`).**
    Because `η ∈ faceOffsets4D 0` enforces `η 0 = false`, a temporal coarse link `(X, 0)` reads
    exclusively fine links at `{t₀, t₀ + 1}` together with spatial fine links (`e.2 ≠ 0`) on the
    upper boundary time slice `t₂ = dblSite4D (shiftSite4D X 0) 0`, never reading temporal links on
    `t₂` or any link on `t₂ + 1`. -/
theorem stapledLinkAct_temporal_slab_congr {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (s : G → ℝ) (a : ℝ) {U₁ U₂ : Link4D Nf → G}
    (X : Site4D Nc) (v : G)
    (hU : ∀ e : Link4D Nf,
      (e.1 0 = dblSite4D (Nf := Nf) X 0 ∨
       e.1 0 = dblSite4D (Nf := Nf) X 0 + 1 ∨
       (e.1 0 = dblSite4D (Nf := Nf) (shiftSite4D X 0) 0 ∧ e.2 ≠ 0)) →
        U₁ e = U₂ e) :
    (∀ η ∈ faceOffsets4D 0, ∀ σ : Equiv.Perm (Fin 4),
      stapledPathHolonomy U₁ (X, 0) η σ = stapledPathHolonomy U₂ (X, 0) η σ) ∧
    stapledLinkAct s a U₁ (X, 0) v = stapledLinkAct s a U₂ (X, 0) v := by
  have hhol : ∀ η ∈ faceOffsets4D 0, ∀ σ : Equiv.Perm (Fin 4),
      stapledPathHolonomy U₁ (X, 0) η σ = stapledPathHolonomy U₂ (X, 0) η σ := by
    intro η hη σ
    have hη0 : η 0 = false := (Finset.mem_filter.mp hη).2
    unfold stapledPathHolonomy longTwoStep
    dsimp only
    have hf1 := fwdTransPath_congr_of_eta_zero_false (dblSite4D (Nf := Nf) X) hη0 σ
      (fun e he ↦ hU e (Or.inl he.1))
    have hf2 := fwdTransPath_congr_of_eta_zero_false
      (dblSite4D (Nf := Nf) (shiftSite4D X 0)) hη0 σ
      (fun e he ↦ hU e (Or.inr (Or.inr he)))
    have hzb0 : blockSite4D (Nf := Nf) X η 0 = dblSite4D (Nf := Nf) X 0 := by
      unfold blockSite4D fineOffset boolStep
      dsimp only [Pi.add_apply]
      rw [hη0]
      simp
    have hzb1 : shiftSite4D (blockSite4D (Nf := Nf) X η) 0 0 =
        dblSite4D (Nf := Nf) X 0 + 1 := by
      rw [shiftSite4D_time_zero, hzb0]
    have hl1 : U₁ (blockSite4D X η, 0) = U₂ (blockSite4D X η, 0) :=
      hU _ (Or.inl hzb0)
    have hl2 : U₁ (shiftSite4D (blockSite4D X η) 0, 0) =
        U₂ (shiftSite4D (blockSite4D X η) 0, 0) :=
      hU _ (Or.inr (Or.inl hzb1))
    rw [hf1, hl1, hl2, hf2]
  refine ⟨hhol, ?_⟩
  rw [stapledLinkAct_def, stapledLinkAct_def]
  congr 1
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hhol η hη σ]

theorem stapledLinkKer_temporal_slab_congr (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) {U₁ U₂ : Link4D Nf → G}
    (X : Site4D Nc) (v : G)
    (hU : ∀ e : Link4D Nf,
      (e.1 0 = dblSite4D (Nf := Nf) X 0 ∨
       e.1 0 = dblSite4D (Nf := Nf) X 0 + 1 ∨
       (e.1 0 = dblSite4D (Nf := Nf) (shiftSite4D X 0) 0 ∧ e.2 ≠ 0)) →
        U₁ e = U₂ e) :
    stapledLinkKer G s a U₁ (X, 0) v = stapledLinkKer G s a U₂ (X, 0) v := by
  unfold stapledLinkKer stapledLinkNorm
  rw [(stapledLinkAct_temporal_slab_congr s a X v hU).2]
  congr 2
  funext w
  rw [(stapledLinkAct_temporal_slab_congr s a X w hU).2]

/-- Coarse-time slab factor of `stapledBlockKer` grouping all `4 * Nc_1 * Nc_2 * Nc_3` coarse links
    based at coarse time `t_c : ZMod (Nc 0)`. -/
def coarseTimeSlabKer (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) (t_c : ZMod (Nc 0)) : ℝ :=
  ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ ℓ.1 0 = t_c),
    stapledLinkKer G s a U ℓ (V ℓ)

/-- **`CTSB1e` (`stapledBlockKer_eq_prod_coarseTimeSlabs`).**
    Exact coarse-time Markov slab factorization of `stapledBlockKer` across `t_c : ZMod (Nc 0)`,
    together with strict positivity and closed-slab fine-link locality of each slab factor. -/
theorem stapledBlockKer_eq_prod_coarseTimeSlabs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V =
      (∏ t_c : ZMod (Nc 0), coarseTimeSlabKer G s a U V t_c) ∧
    (∀ t_c : ZMod (Nc 0), 0 < coarseTimeSlabKer G s a U V t_c) ∧
    (∀ (t_c : ZMod (Nc 0)) (U₂ : Link4D Nf → G),
      (∀ (X : Site4D Nc), X 0 = t_c → ∀ e : Link4D Nf,
        (e.1 0 = dblSite4D (Nf := Nf) X 0 ∨
         e.1 0 = dblSite4D (Nf := Nf) X 0 + 1 ∨
         (e.1 0 = dblSite4D (Nf := Nf) (shiftSite4D X 0) 0 ∧ e.2 ≠ 0)) →
          U e = U₂ e) →
      coarseTimeSlabKer G s a U V t_c = coarseTimeSlabKer G s a U₂ V t_c) := by
  refine ⟨?_, fun t_c ↦ Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a U ℓ (V ℓ), ?_⟩
  · unfold stapledBlockKer coarseTimeSlabKer
    exact (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun ℓ : Link4D Nc ↦ ℓ.1 0) (fun _ _ ↦ Finset.mem_univ _)
      (fun ℓ ↦ stapledLinkKer G s a U ℓ (V ℓ))).symm
  · intro t_c U₂ hU₂
    unfold coarseTimeSlabKer
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    rcases ℓ with ⟨X, μ⟩
    have hX : X 0 = t_c := (Finset.mem_filter.mp hℓ).2
    by_cases hμ : μ = 0
    · subst hμ
      exact stapledLinkKer_temporal_slab_congr G s a X (V (X, 0)) (hU₂ X hX)
    · exact stapledLinkKer_spatial_slab_congr G s a X hμ (V (X, μ))
        (fun e he ↦ hU₂ X hX e (he.elim Or.inl (fun h1 ↦ Or.inr (Or.inl h1))))

/-- **`CTSB1f` (`unfiltered_eta_zero_true_reads_next_slab_foil`).**
    Foil 1A sharpness theorem (`PoC-1`): on `Nf = cube4 6`, `Nc = cube4 3`, modifying the single
    temporal fine link at fine time `2` (`e_leak = ((2, 0, 0, 0), 0)`, stepping from `t = 2` into
    `t = 3`) to `g₀ ≠ 1` leaves all `192` filtered wires (`η ∈ faceOffsets4D 0`) of coarse link
    `ℓ₀ = ((0, 0, 0, 0), 0)` invariant (`= 1`), whereas the unfiltered wire `η_all = fun _ ↦ true`
    (`η_all 0 = true ∉ faceOffsets4D 0`) along `Equiv.refl (Fin 4)` evaluates to `g₀⁻¹ ≠ 1`. -/
theorem unfiltered_eta_zero_true_reads_next_slab_foil
    {G : Type*} [Group G] {g₀ : G} (hg₀ : g₀ ≠ 1) :
    let z2 : Site4D (cube4 6) := fun μ ↦ if μ = 0 then 2 else 0
    let U_id : Link4D (cube4 6) → G := fun _ ↦ 1
    let U_leak : Link4D (cube4 6) → G := Function.update U_id (z2, (0 : Fin 4)) g₀
    let X₀ : Site4D (cube4 3) := fun _ ↦ 0
    (∀ η ∈ faceOffsets4D 0, ∀ σ : Equiv.Perm (Fin 4),
      stapledPathHolonomy (Nc := cube4 3) U_leak (X₀, 0) η σ = 1) ∧
    stapledPathHolonomy (Nc := cube4 3) U_leak (X₀, 0) (fun _ ↦ true) (Equiv.refl (Fin 4)) =
      g₀⁻¹ ∧
    stapledPathHolonomy (Nc := cube4 3) U_leak (X₀, 0) (fun _ ↦ true) (Equiv.refl (Fin 4)) ≠
      stapledPathHolonomy (Nc := cube4 3) U_id (X₀, 0) (fun _ ↦ true) (Equiv.refl (Fin 4)) := by
  intro z2 U_id U_leak X₀
  have hU_id_hol : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy (Nc := cube4 3) U_id (X₀, 0) η σ = 1 := by
    intro η σ
    unfold stapledPathHolonomy fwdTransPath longTwoStep condStepHol
    dsimp only [U_id]
    cases η (σ 0) <;> cases η (σ 1) <;> cases η (σ 2) <;> cases η (σ 3) <;> simp
  have hslab_agree : ∀ e : Link4D (cube4 6),
      (e.1 0 = dblSite4D (Nf := cube4 6) X₀ 0 ∨
       e.1 0 = dblSite4D (Nf := cube4 6) X₀ 0 + 1 ∨
       (e.1 0 = dblSite4D (Nf := cube4 6) (shiftSite4D X₀ 0) 0 ∧ e.2 ≠ 0)) →
        U_leak e = U_id e := by
    intro e he
    have ht0 : dblSite4D (Nf := cube4 6) X₀ 0 = 0 :=
      (by decide : (dblSite4D (Nf := cube4 6) X₀ 0 : ZMod 6) = 0)
    have hne : e ≠ (z2, (0 : Fin 4)) := by
      intro h_eq
      subst h_eq
      dsimp only at he
      have hz2_0 : z2 0 = 2 := rfl
      rcases he with h1 | h2 | h3
      · rw [hz2_0, ht0] at h1
        exact absurd (show (2 : ZMod 6) = 0 from h1) (by decide)
      · rw [hz2_0, ht0] at h2
        exact absurd (show (2 : ZMod 6) = 0 + 1 from h2) (by decide)
      · exact h3.2 rfl
    exact Function.update_of_ne hne g₀ U_id
  have hfilt : ∀ η ∈ faceOffsets4D 0, ∀ σ : Equiv.Perm (Fin 4),
      stapledPathHolonomy (Nc := cube4 3) U_leak (X₀, 0) η σ = 1 := by
    intro η hη σ
    rw [(stapledLinkAct_temporal_slab_congr (fun _ : G ↦ (0 : ℝ)) 0 X₀ (1 : G)
      hslab_agree).1 η hη σ]
    exact hU_id_hol η σ
  -- Now evaluate the unfiltered `η = fun _ ↦ true` wire along `Equiv.refl (Fin 4)`
  have hunf : stapledPathHolonomy (Nc := cube4 3) U_leak (X₀, 0) (fun _ ↦ true)
      (Equiv.refl (Fin 4)) = g₀⁻¹ := by
    unfold stapledPathHolonomy fwdTransPath longTwoStep condStepHol condStepSite
    dsimp only [Equiv.refl_apply, Bool.cond_true]
    have hdbl_sh : dblSite4D (Nf := cube4 6) (shiftSite4D X₀ 0) = z2 := by
      funext μ
      fin_cases μ
      · exact (by decide : (dblSite4D (Nf := cube4 6) (shiftSite4D X₀ 0) 0 : ZMod 6) = z2 0)
      · exact (by decide : (dblSite4D (Nf := cube4 6) (shiftSite4D X₀ 0) 1 : ZMod 6) = z2 1)
      · exact (by decide : (dblSite4D (Nf := cube4 6) (shiftSite4D X₀ 0) 2 : ZMod 6) = z2 2)
      · exact (by decide : (dblSite4D (Nf := cube4 6) (shiftSite4D X₀ 0) 3 : ZMod 6) = z2 3)
    have hne_ne0 : ∀ {y : Site4D (cube4 6)} {ν : Fin 4}, ν ≠ 0 →
        U_leak (y, ν) = 1 := fun {y ν} hν ↦
      Function.update_of_ne (fun h ↦ hν (congrArg Prod.snd h)) g₀ U_id
    have hne_time : ∀ {y : Site4D (cube4 6)}, y 0 ≠ 2 →
        U_leak (y, 0) = 1 := fun {y} ht ↦
      Function.update_of_ne (fun h ↦ ht (by
        have hy : y = z2 := congrArg Prod.fst h
        rw [hy]; rfl)) g₀ U_id
    have h0_t : (dblSite4D (Nf := cube4 6) X₀) 0 ≠ 2 :=
      (by decide : (dblSite4D (Nf := cube4 6) X₀ 0 : ZMod 6) ≠ 2)
    have hblk0 : (blockSite4D (Nf := cube4 6) X₀ (fun _ ↦ true)) 0 ≠ 2 :=
      (by decide : (blockSite4D (Nf := cube4 6) X₀ (fun _ ↦ true) 0 : ZMod 6) ≠ 2)
    have hblk_ne_z2 : (shiftSite4D (blockSite4D (Nf := cube4 6) X₀ (fun _ ↦ true)) 0,
        (0 : Fin 4)) ≠ (z2, 0) :=
      fun h ↦ absurd
        (show (shiftSite4D (blockSite4D (Nf := cube4 6) X₀ (fun _ ↦ true)) 0 1 : ZMod 6) =
          (z2 1 : ZMod 6) from congrFun (congrArg Prod.fst h) 1)
        (by decide)
    have hU_blk : U_leak (shiftSite4D (blockSite4D (Nf := cube4 6) X₀ (fun _ ↦ true)) 0, 0) = 1 :=
      Function.update_of_ne hblk_ne_z2 g₀ U_id
    have hU_z2 : U_leak (z2, 0) = g₀ :=
      Function.update_self (z2, (0 : Fin 4)) g₀ U_id
    rw [hne_time h0_t,
      hne_ne0 (by decide : (1 : Fin 4) ≠ 0),
      hne_ne0 (by decide : (2 : Fin 4) ≠ 0),
      hne_ne0 (by decide : (3 : Fin 4) ≠ 0),
      hne_time hblk0,
      hU_blk,
      hdbl_sh,
      hU_z2,
      hne_ne0 (by decide : (1 : Fin 4) ≠ 0),
      hne_ne0 (by decide : (2 : Fin 4) ≠ 0),
      hne_ne0 (by decide : (3 : Fin 4) ≠ 0)]
    simp
  refine ⟨hfilt, hunf, ?_⟩
  rw [hunf, hU_id_hol]
  exact inv_ne_one.mpr hg₀

/-! ## Section 2 (`CTSB2`): Unconditional Cold-Slice Spectral-Gap Floor & `Z_2` Foil -/

private lemma exp_sub_one_le_two_mul_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x
        ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  nlinarith

private lemma polyPartition4D_eq_gramSlice_trace_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) [NeZero n] [hdec : DecidableEq (SliceMode M d K)] :
    polyPartition4D G R b K (cons4 n M) = ((gramSlice G M R b (K := K)) ^ n).trace := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact polyPartition4D_eq_trace_pow G R (K := K) hb0 m M

/-- **`CTSB2a` (`log_one_add_excitedNormSum_le_tracePowDefect`).**
    Unconditional defect-to-excited-sum inequality for every Hermitian PSD matrix `T`, top mode
    `i₀`, and `1 ≤ L` (`0` upper bound premise on `tracePowDefect`):
    `log (1 + excitedNormSum hT i₀ (2 * L)) ≤ tracePowDefect T (2 * L)` and
    `excitedNormSum hT i₀ (2 * L) ≤ exp (tracePowDefect T (2 * L)) - 1`. -/
theorem log_one_add_excitedNormSum_le_tracePowDefect {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix I I 𝕜} (hT : T.IsHermitian) (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i)
    {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀)
    (htop : ∀ i : I, hT.eigenvalues i ≤ hT.eigenvalues i₀)
    {L : ℕ} (hL : 1 ≤ L) :
    Real.log (1 + excitedNormSum hT i₀ (2 * L)) ≤ tracePowDefect T (2 * L) ∧
    excitedNormSum hT i₀ (2 * L) ≤ Real.exp (tracePowDefect T (2 * L)) - 1 := by
  obtain ⟨-, -, -, hdef_2L, -⟩ :=
    hasDerivAt_log_trace_pow_and_vacuum_cancel (T := fun _ : ℝ ↦ T) (T' := 0) (β := 0)
      (fun i j ↦ hasDerivAt_const 0 (T i j)) hT hnn hi₀ hL
  set S₂ := excitedNormSum hT i₀ (2 * L)
  set S₄ := excitedNormSum hT i₀ (4 * L)
  have hq0 : ∀ i ∈ excitedPosModes hT i₀, 0 < hT.eigenvalues i / hT.eigenvalues i₀ :=
    fun i hi ↦ div_pos (Finset.mem_filter.mp hi).2 hi₀
  have hq1 : ∀ i ∈ excitedPosModes hT i₀, hT.eigenvalues i / hT.eigenvalues i₀ ≤ 1 :=
    fun i _ ↦ (div_le_one hi₀).mpr (htop i)
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le (2 * L)
  have hS₄_nn : 0 ≤ S₄ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le (4 * L)
  have hS₄_le_S₂ : S₄ ≤ S₂ :=
    Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one (hq0 i hi).le (hq1 i hi) (by omega)
  have hlog_le : Real.log (1 + S₄) ≤ Real.log (1 + S₂) :=
    Real.log_le_log (by linarith) (by linarith)
  have h1 : Real.log (1 + S₂) ≤ tracePowDefect T (2 * L) := by
    rw [hdef_2L]
    linarith
  have h2 : 1 + S₂ ≤ Real.exp (tracePowDefect T (2 * L)) := by
    calc 1 + S₂ = Real.exp (Real.log (1 + S₂)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (tracePowDefect T (2 * L)) := Real.exp_le_exp.mpr h1
  exact ⟨h1, by linarith⟩

/-- **`CTSB2b` (`nearDegenerate_mode_refutes_cold_tracePowDefect`).**
    Foil 2A (`PoC-2`): any excited mode `i ∈ excitedPosModes hT i₀` with
    `1 / 2 ≤ (λ_i / λ_{i₀}) ^ (2 * L)` (e.g. a broken-symmetry or Coulomb near-degenerate mode)
    forces `log (3 / 2) ≤ tracePowDefect T (2 * L)` and strictly violates `≤ 1 / 75`. -/
theorem nearDegenerate_mode_refutes_cold_tracePowDefect {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix I I 𝕜} (hT : T.IsHermitian) (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i)
    {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀)
    (htop : ∀ i : I, hT.eigenvalues i ≤ hT.eigenvalues i₀)
    {L : ℕ} (hL : 1 ≤ L)
    {i : I} (hi : i ∈ excitedPosModes hT i₀)
    (hdeg : (1 / 2 : ℝ) ≤ (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * L)) :
    Real.log (3 / 2) ≤ tracePowDefect T (2 * L) ∧
    (1 / 75 : ℝ) < tracePowDefect T (2 * L) := by
  have hS₂_ge : (1 / 2 : ℝ) ≤ excitedNormSum hT i₀ (2 * L) := by
    refine hdeg.trans ?_
    unfold excitedNormSum
    exact Finset.single_le_sum
      (f := fun j ↦ (hT.eigenvalues j / hT.eigenvalues i₀) ^ (2 * L))
      (fun j hj ↦ pow_nonneg (div_pos (Finset.mem_filter.mp hj).2 hi₀).le (2 * L)) hi
  have hlog := (log_one_add_excitedNormSum_le_tracePowDefect hT hnn hi₀ htop hL).1
  have h32 : Real.log (3 / 2) ≤ Real.log (1 + excitedNormSum hT i₀ (2 * L)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hle : Real.log (3 / 2) ≤ tracePowDefect T (2 * L) := h32.trans hlog
  have hlt : (1 / 75 : ℝ) < Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h3 : (1 : ℝ) - (3 / 2)⁻¹ = 1 / 3 := by norm_num
    rw [h3] at h
    linarith
  exact ⟨hle, lt_of_lt_of_le hlt hle⟩

/-- **`CTSB2c` (`gramSlice_cold_excited_gap_floor`).**
    Unconditional cold-slice spectral-gap floor (`PoC-2`): whenever
    `polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 1 / 75`, **every** positive excited eigenmode
    `i ∈ gramExcitedPosModes G (slice4 N) R β K i₀` satisfies
    `log (75 / 2) / (2 * N) ≤ log (gramTopEig / gramEig i)`. -/
theorem gramSlice_cold_excited_gap_floor (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K N : ℕ)
    [NeZero N] [NeZero (2 * N)]
    {i₀ : SliceMode (slice4 N) d K}
    (hi₀ : gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K)
    (hcold : polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 1 / 75) :
    ∀ i ∈ gramExcitedPosModes G (slice4 N) R β K i₀,
      Real.log (75 / 2) / (2 * (N : ℝ)) ≤
        Real.log (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) := by
  let hdec : DecidableEq (SliceMode (slice4 N) d K) := Classical.decEq _
  have hN_pos : 0 < N := NeZero.pos N
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt hN_pos
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    linarith
  set hT := gramSlice_isHermitian G (slice4 N) R β (K := K)
  have htop_pos : 0 < gramTopEig G (slice4 N) R β K :=
    gramTopEig_pos G R hβ (slice4 N) K
  have hi₀_pos : 0 < hT.eigenvalues i₀ := by
    change 0 < gramEig G (slice4 N) R β K i₀
    rwa [hi₀]
  have hnn : ∀ j : SliceMode (slice4 N) d K, 0 ≤ hT.eigenvalues j :=
    fun j ↦ gramEig_nonneg G (slice4 N) R β K j
  have htop : ∀ j : SliceMode (slice4 N) d K, hT.eigenvalues j ≤ hT.eigenvalues i₀ := by
    intro j
    change gramEig G (slice4 N) R β K j ≤ gramEig G (slice4 N) R β K i₀
    rw [hi₀]
    exact gramEig_le_top G (slice4 N) R β K j
  have htr_eq : polyAxis0Defect G R β K (2 * N) (slice4 N) =
      @tracePowDefect ℝ _ (SliceMode (slice4 N) d K) inferInstance hdec
        (gramSlice G (slice4 N) R β (K := K)) (2 * N) := by
    have : NeZero (2 * (2 * N)) := ⟨by omega⟩
    have hp2 := polyPartition4D_eq_gramSlice_trace_pow (M := slice4 N) (K := K) R hβ (2 * N)
      (hdec := hdec)
    have hp4 := polyPartition4D_eq_gramSlice_trace_pow (M := slice4 N) (K := K) R hβ
      (2 * (2 * N)) (hdec := hdec)
    unfold polyAxis0Defect tracePowDefect
    rw [hp2, hp4, RCLike.re_to_real, RCLike.re_to_real]
  obtain ⟨hlog_le, hS₂_le⟩ :=
    @log_one_add_excitedNormSum_le_tracePowDefect ℝ _ (SliceMode (slice4 N) d K)
      inferInstance hdec _ hT hnn i₀ hi₀_pos htop N hN1
  rw [← htr_eq] at hlog_le hS₂_le
  have hD_nn : 0 ≤ polyAxis0Defect G R β K (2 * N) (slice4 N) := by
    have hS₂_nn : 0 ≤ @excitedNormSum ℝ _ _ inferInstance hdec _ hT i₀ (2 * N) :=
      Finset.sum_nonneg fun j hj ↦
        pow_nonneg (div_pos (Finset.mem_filter.mp hj).2 hi₀_pos).le (2 * N)
    exact (Real.log_nonneg (by linarith)).trans hlog_le
  have hexp_le : Real.exp (polyAxis0Defect G R β K (2 * N) (slice4 N)) - 1 ≤ 2 / 75 := by
    have h1 := exp_sub_one_le_two_mul_of_le_half hD_nn (le_trans hcold (by norm_num))
    linarith
  intro i hi
  have hi_pos : 0 < gramEig G (slice4 N) R β K i := (Finset.mem_filter.mp hi).2
  have hqi_pos : 0 < gramEig G (slice4 N) R β K i / gramTopEig G (slice4 N) R β K :=
    div_pos hi_pos htop_pos
  have hqi_pow_le : (gramEig G (slice4 N) R β K i / gramTopEig G (slice4 N) R β K) ^ (2 * N) ≤
      2 / 75 := by
    have hsingle : (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * N) ≤
        @excitedNormSum ℝ _ _ inferInstance hdec _ hT i₀ (2 * N) :=
      Finset.single_le_sum (f := fun j ↦ (hT.eigenvalues j / hT.eigenvalues i₀) ^ (2 * N))
        (fun j hj ↦ pow_nonneg (div_pos (Finset.mem_filter.mp hj).2 hi₀_pos).le (2 * N)) hi
    have hq_eq : gramEig G (slice4 N) R β K i / gramTopEig G (slice4 N) R β K =
        hT.eigenvalues i / hT.eigenvalues i₀ := by
      rw [← hi₀]
      rfl
    rw [hq_eq]
    exact hsingle.trans (hS₂_le.trans hexp_le)
  have hinv_ge : (75 / 2 : ℝ) ≤
      (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) ^ (2 * N) := by
    have h1 := one_div_le_one_div_of_le (pow_pos hqi_pos (2 * N)) hqi_pow_le
    have hl : (1 : ℝ) / (2 / 75) = 75 / 2 := by norm_num
    have hr : 1 / (gramEig G (slice4 N) R β K i / gramTopEig G (slice4 N) R β K) ^ (2 * N) =
        (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) ^ (2 * N) := by
      rw [one_div, ← inv_pow, inv_div]
    rwa [hl, hr] at h1
  have hlog_pow := Real.log_le_log (by norm_num : (0 : ℝ) < 75 / 2) hinv_ge
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_two] at hlog_pow
  rw [div_le_iff₀ h2N_pos]
  linarith

/-! ## Section 3 (`CTSB3`): Cold Additive-Excess Conversion & Harmonic-Schedule `S2` Weld -/

/-- **`CTSB3a` (`gramSliceOneSidedRates_of_cold_additive_excess`).**
    On any cold slice (`polyAxis0Defect ... (2 * N) (slice4 N) ≤ 1 / 75`), an additive Rayleigh
    excess-action bound `≤ Δ_max` (`0 ≤ Δ_max`) across positive excited modes automatically yields
    `GramSliceOneSidedRates` with rate `(2 * N / log (75 / 2)) * Δ_max` via `CTSB2c`. -/
theorem gramSliceOneSidedRates_of_cold_additive_excess (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K N : ℕ)
    [NeZero N] [NeZero (2 * N)]
    {i₀ : SliceMode (slice4 N) d K}
    (hi₀ : gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K)
    (hcold : polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 1 / 75)
    {Δ_max : ℝ} (hΔ : 0 ≤ Δ_max)
    (hexcess : ∀ i ∈ gramExcitedPosModes G (slice4 N) R β K i₀,
      gramRayleighDiag G (slice4 N) R β K i / gramEig G (slice4 N) R β K i -
        gramRayleighDiag G (slice4 N) R β K i₀ / gramTopEig G (slice4 N) R β K ≤ Δ_max) :
    GramSliceOneSidedRates G (slice4 N) R β K
      ((2 * (N : ℝ) / Real.log (75 / 2)) * Δ_max) := by
  have hfloor := gramSlice_cold_excited_gap_floor G R hβ K N hi₀ hcold
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2N_ne : 2 * (N : ℝ) ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log (75 / 2) := Real.log_pos (by norm_num)
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have hgap := hfloor i hi
  have h1 : (1 : ℝ) ≤ (2 * (N : ℝ) / Real.log (75 / 2)) *
      Real.log (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) := by
    have hm := mul_le_mul_of_nonneg_left hgap
      (div_nonneg (by positivity : 0 ≤ 2 * (N : ℝ)) hlog_pos.le)
    have hcancel : (2 * (N : ℝ) / Real.log (75 / 2)) *
        (Real.log (75 / 2) / (2 * (N : ℝ))) = 1 := by
      field_simp [hlog_pos.ne', h2N_ne]
    rwa [hcancel] at hm
  calc gramRayleighDiag G (slice4 N) R β K i / gramEig G (slice4 N) R β K i -
          gramRayleighDiag G (slice4 N) R β K i₀ / gramTopEig G (slice4 N) R β K
      ≤ Δ_max * 1 := by rw [mul_one]; exact hexcess i hi
    _ ≤ Δ_max * ((2 * (N : ℝ) / Real.log (75 / 2)) *
          Real.log (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i)) :=
        mul_le_mul_of_nonneg_left h1 hΔ
    _ = ((2 * (N : ℝ) / Real.log (75 / 2)) * Δ_max) *
          Real.log (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) := by
        ring

/-- Budget-free harmonic-schedule logarithmic one-sided rate predicate (`LD4` typed on
    `IsCompactConnectedSimpleLieGroup`): asks rate `c * (j + 1)` (`O(log N_j)`) on
    `slice4 (16 * 32 ^ j)` along the harmonic schedule from `1 / (430 * repDim)`, with zero
    half-time defect budget. -/
def HarmonicLadderLogRatesHyp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ j : ℕ, ∀ [NeZero (16 * 32 ^ j)],
      swapDefect4D G L.carrier.wilsonPlaq
        (harmonicSchedule (1 / (430 * (L.repDim : ℝ))) c j) (16 * 32 ^ j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        ∀ β ∈ Set.Icc (harmonicSchedule (1 / (430 * (L.repDim : ℝ))) c j)
            (harmonicSchedule (1 / (430 * (L.repDim : ℝ))) c (j + 1)),
          GramSliceOneSidedRates G (slice4 (16 * 32 ^ j)) L.carrier.rep β K
            (c * ((j : ℝ) + 1))

/-- **`CTSB3b` (`oneColdBox_S2_of_harmonicLadder_logRates`).**
    Discharges `UnboundedCold` and **both** forms of `S2` (Root 958's one cold box at
    `uvTwoLoopEntranceThreshold` and Root 961's dyadic anchor `β_uv ≤ dyadicLastColdSchedule`)
    from `HarmonicLadderLogRatesHyp`, with zero half-time budget and `O(log N_j)` rate growth. -/
theorem oneColdBox_S2_of_harmonicLadder_logRates (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (C_rem β_uv : ℝ)
    (hlad : HarmonicLadderLogRatesHyp G L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃ N₁ : ℕ, 0 < N₁ ∧ uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁) ∧
    (∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor) := by
  obtain ⟨c, hc, hrates⟩ := hlad
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    unboundedCold_of_oneSided_rates_ladder_log G L.carrier hc hrates
  have htend_N := (unboundedCold_iff_tendsto_lastColdOf G L).mp hunb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_atTop.mp htend_N (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem))
  have htend_dyad : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop := by
    unfold dyadicLastColdSchedule
    have h2_ge : ∀ m : ℕ, m ≤ 2 ^ m * M₀ := fun m ↦
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hM₀)
    exact htend_N.comp (tendsto_atTop_mono h2_ge tendsto_id)
  obtain ⟨m_anchor, hm⟩ := (tendsto_atTop.mp htend_dyad β_uv).exists
  exact ⟨hunb, ⟨max 1 N₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀),
    hN₀ (max 1 N₀) (le_max_right 1 N₀)⟩, ⟨m_anchor, hm⟩⟩

end

end Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D
