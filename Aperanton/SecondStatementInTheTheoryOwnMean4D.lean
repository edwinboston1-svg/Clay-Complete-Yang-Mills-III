/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SecondOrderNormOfFunctionsOfGaugeFieldsAndThePinnedBlockSensitivities4D
import Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-!
# The second statement in the theory's own mean
(`Aperanton.SecondStatementInTheTheoryOwnMean4D`, `TOM1` to `TOM10`)

The premises of the second statement on file ask a bound at every base field (roots 1130, 1164,
1168, 1171), or read the ruler (the crossing of `1/80`, a window about it, a floor of the slope:
root 1146). This module types the same content as means under the theory's own measure, with one
window per plaquette, and proves that the second statement is one statement of that kind.

## What it binds

`ymExpect4D`, `defectSlope`, `swapDefect4D`, `plaqSum`, `plaquetteHolonomy4D`; `pinnedBlock`,
`iterStapledBoltzmann4D` and the library's Gibbs mean of a weight; root 1168's `topRungRemainder`;
`lastColdOf`, `UnboundedCold`, `unboundedCold_of_linear_slopes`.

## What it proves

1. **`TOM1` (`ymExpect4D_plaqSum_eq_sum`).** The mean of the plaquette sum is the sum of the means
   of the plaquettes.
2. **`TOM2` (`defectSlope_eq_sum_plaquette_mean_deviations`).** THE SLOPE IN WINDOW FORM: for every
   constant `γ`, the slope is twice the sum over the plaquettes of the half box of (the mean of
   the plaquette minus `γ`) minus the sum over the plaquettes of the full box of (the mean of the
   plaquette minus `γ`). The doubled half box and the full box hold the same number of
   plaquettes, so the bulk constant cancels.
3. **`TOM3` (`defectSlope_le_of_plaquette_mean_windows`).** One-sided: half-box means at most
   `γ + ε_h p` and full-box means at least `γ - ε_f p` give `slope ≤ 2 Σ ε_h + Σ ε_f`.
4. **`TOM4` (`unboundedCold_of_plaquette_mean_windows`).** The walk from the windows.
5. **`TOM5` (`gibbs_sub_le_gibbs_abs_sub`, `sub_gibbs_le_gibbs_abs_sub`,
   `gibbs_abs_sub_le_of_forall`).** A Gibbs mean is within the mean distance of any constant; a
   bound at every field is a bound of the mean.
6. **`TOM6` (`defectSlope_le_of_base_mean_deviations`).** THE PINNED BLOCK IN THE MEAN OVER THE
   BASE FIELD: `slope ≤ (2 γ_h - γ_f) + 2 E_h|P_h - γ_h| + E_f|P_f - γ_f|`, the means under the
   base weights of the two boxes, for any constants.
7. **`TOM7` (`unboundedCold_of_base_mean_deviations`).** The walk from it.
8. **`TOM8` (`ymExpect4D_exp_topRungRemainder_eq`, `meanMatching`,
   `swapDefect4D_oneStep_sub_eq_meanMatching`).** THE ONE-STEP COMPARISON IN THE THEORY'S OWN
   MEAN: `A(βl, 2^(r+1) L_c) - A(βs, 2^r L_c) = 2 log ⟨exp φ⟩_half - log ⟨exp φ⟩_full`, the
   means being Wilson's at `βs` on the lattice of the shorter side, `φ` the top-rung remainder,
   at every width. No ladder below the top rung and no base field enter.
9. **`TOM9` (`ymExpect4D_exp_mul_plaqSum_eq`, `cgfMismatch`,
   `swapDefect4D_add_sub_eq_cgfMismatch`, `unboundedCold_of_cgfMismatch_at_last_cold`).** THE
   GAIN AT ONE COUPLING: `A(β + t, L) - A(β, L) = 2 log ⟨exp (t S)⟩_half - log ⟨exp (t S)⟩_full`;
   if at the last cold coupling of every dyadic side this is at most `1/1200` at a dial `t k`
   whose sums diverge, the cold boxes are unbounded.
10. **`TOM10` (`unboundedCold_of_cold_box_and_one_sided_steps`, `SecondStatementInTheMean`,
    `secondStatementInTheMean_iff_unboundedCold`).** THE SECOND STATEMENT IS ONE STATEMENT IN THE
    MEAN: an unbounded sequence of couplings `≥ 0`, cold at the base side at its first term,
    along which the one-step comparison of `TOM8` is `≤ 0` at every doubling. It is EQUIVALENT to
    the unbounded cold couplings: forward by a one-sided walk with no slope clause, no window
    and no last cold coupling; backward with the last cold schedule, on which the comparison is
    zero.

## Its strength

`TOM1` to `TOM3`, `TOM5`, `TOM6`, `TOM8` and the two identities of `TOM9` take no hypothesis
beyond continuity and couplings `≥ 0`. In `TOM4`, `TOM7` and the walk of `TOM9` the bounds of
the means are hypotheses. `TOM10` is an equivalence: the statement in the mean asks exactly the
second statement. No bound of a mean is derived here. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section TOMGeneral

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

omit [DecidableEq S] in
/-- **`TOM5` (`gibbs_sub_le_gibbs_abs_sub`).** A Gibbs mean exceeds a constant by at most the mean
    distance from it. -/
theorem gibbs_sub_le_gibbs_abs_sub {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (γ : ℝ) :
    gibbs μ W f - γ ≤ gibbs μ W (fun ω ↦ |f ω - γ|) := by
  classical
  have hc : Obs (fun _ : S → G ↦ γ) |γ| := ⟨measurable_const, fun _ ↦ le_refl _⟩
  have hsub : Obs (fun ω ↦ f ω - γ) (K + |γ|) := obs_sub_of_obs hf hc
  have habs : Obs (fun ω ↦ |f ω - γ|) (K + |γ|) := obs_abs_msi hsub
  have e1 : gibbs μ W (fun ω ↦ f ω - γ) = gibbs μ W f - gibbs μ W (fun _ ↦ γ) :=
    gibbs_sub hW hf hc
  rw [gibbs_const_sbr hW γ] at e1
  have h := gibbs_le_gibbs_msi (μ := μ) hW hsub habs (fun ω ↦ le_abs_self _)
  linarith

omit [DecidableEq S] in
/-- **`TOM5` (`sub_gibbs_le_gibbs_abs_sub`).** A constant exceeds a Gibbs mean by at most the mean
    distance from it. -/
theorem sub_gibbs_le_gibbs_abs_sub {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (γ : ℝ) :
    γ - gibbs μ W f ≤ gibbs μ W (fun ω ↦ |f ω - γ|) := by
  classical
  have hc : Obs (fun _ : S → G ↦ γ) |γ| := ⟨measurable_const, fun _ ↦ le_refl _⟩
  have hsub : Obs (fun ω ↦ f ω - γ) (K + |γ|) := obs_sub_of_obs hf hc
  have hsub' : Obs (fun ω ↦ γ - f ω) (|γ| + K) := obs_sub_of_obs hc hf
  have habs : Obs (fun ω ↦ |f ω - γ|) (K + |γ|) := obs_abs_msi hsub
  have e1 : gibbs μ W (fun ω ↦ γ - f ω) = gibbs μ W (fun _ ↦ γ) - gibbs μ W f :=
    gibbs_sub hW hc hf
  rw [gibbs_const_sbr hW γ] at e1
  have h := gibbs_le_gibbs_msi (μ := μ) hW hsub' habs (fun ω ↦ by
    have h0 := neg_le_abs (f ω - γ)
    linarith)
  linarith

omit [DecidableEq S] in
/-- **`TOM5` (`gibbs_abs_sub_le_of_forall`).** A bound at every field is a bound of the mean. -/
theorem gibbs_abs_sub_le_of_forall {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) (γ D : ℝ) (h : ∀ ω, |f ω - γ| ≤ D) :
    gibbs μ W (fun ω ↦ |f ω - γ|) ≤ D := by
  classical
  have hc : Obs (fun _ : S → G ↦ γ) |γ| := ⟨measurable_const, fun _ ↦ le_refl _⟩
  have habs : Obs (fun ω ↦ |f ω - γ|) (K + |γ|) := obs_abs_msi (obs_sub_of_obs hf hc)
  exact gibbs_le_of_le hW habs D h

end TOMGeneral

end

end Aperanton.Measure

namespace Aperanton.SecondStatementInTheTheoryOwnMean4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D
open Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D

noncomputable section

/-! ## The one-sided walk (no group enters) -/

/-- **`TOM10` (`unboundedCold_of_cold_box_and_one_sided_steps`).** THE ONE-SIDED WALK. One cold
    box with a margin `η`, an unbounded sequence of couplings, and at every doubling a box test
    that rises by at most `δ k`, the sums of the `δ k` at most `η`: the cold boxes are unbounded.
    No slope, no window and no last cold coupling enter. -/
theorem unboundedCold_of_cold_box_and_one_sided_steps {A : ℝ → ℕ → ℝ} {M : ℕ} (hM : 0 < M)
    (b : ℕ → ℝ) (hunb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k) {δ : ℕ → ℝ} {η : ℝ}
    (h0 : A (b 0) M + η ≤ 1 / 80) (hδ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ η)
    (hstep : ∀ k : ℕ, A (b (k + 1)) (2 ^ (k + 1) * M) ≤ A (b k) (2 ^ k * M) + δ k) :
    UnboundedCold A := by
  have key : ∀ k : ℕ, A (b k) (2 ^ k * M) ≤ A (b 0) M + ∑ j ∈ Finset.range k, δ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep k]
  intro B
  obtain ⟨k, hk⟩ := hunb B
  exact ⟨b k, hk, 2 ^ k * M, Nat.mul_pos (pow_pos two_pos k) hM, by linarith [key k, hδ k]⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## The slope in window form -/

/-- **`TOM1` (`ymExpect4D_plaqSum_eq_sum`).** The mean of the plaquette sum is the sum of the
    means of the plaquettes. -/
theorem ymExpect4D_plaqSum_eq_sum {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (plaqSum s) =
      ∑ p : Plaquette4D N, ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p)) := by
  unfold ymExpect4D plaqSum
  rw [← Finset.sum_div]
  congr 1
  have hint : ∀ p ∈ (Finset.univ : Finset (Plaquette4D N)),
      Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * s (plaquetteHolonomy4D U p))
        (linkHaar4D G N) := fun p _ ↦
    integrable_continuous_linkHaar4D G ((continuous_wilsonBoltzmann4D G hs β).mul
      (hs.comp (continuous_plaquetteHolonomy4D G p)))
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [Finset.mul_sum]

/-- **`TOM2` (`defectSlope_eq_sum_plaquette_mean_deviations`).** THE SLOPE IN WINDOW FORM. For
    every constant `γ` the slope is twice the sum over the plaquettes of the half box of the
    deviation of the plaquette's mean from `γ`, minus the same sum over the full box. The
    doubled half box and the full box hold the same number of plaquettes. -/
theorem defectSlope_eq_sum_plaquette_mean_deviations {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (γ : ℝ) :
    defectSlope s β L =
      2 * ∑ p : Plaquette4D (boxHalf4D L),
          (ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U p)) - γ) -
        ∑ p : Plaquette4D (boxFull4D L),
          (ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U p)) - γ) := by
  have hL : 0 < L := NeZero.pos L
  have hch : ((48 * L ^ 4 : ℕ) : ℝ) = 48 * (L : ℝ) ^ 4 := by norm_num
  have hcf : ((96 * L ^ 4 : ℕ) : ℝ) = 96 * (L : ℝ) ^ 4 := by norm_num
  have eh : ∑ p : Plaquette4D (boxHalf4D L),
      (ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U p)) - γ) =
      ymExpect4D G s β (boxHalf4D L) (plaqSum s) - 48 * (L : ℝ) ^ 4 * γ := by
    rw [Finset.sum_sub_distrib, ← ymExpect4D_plaqSum_eq_sum hs β (boxHalf4D L), Finset.sum_const,
      Finset.card_univ, card_plaquette4D_half L, nsmul_eq_mul, hch]
  have ef : ∑ p : Plaquette4D (boxFull4D L),
      (ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U p)) - γ) =
      ymExpect4D G s β (boxFull4D L) (plaqSum s) - 96 * (L : ℝ) ^ 4 * γ := by
    rw [Finset.sum_sub_distrib, ← ymExpect4D_plaqSum_eq_sum hs β (boxFull4D L), Finset.sum_const,
      Finset.card_univ, card_plaquette4D_full L, nsmul_eq_mul, hcf]
  have e1 := meanActionHalf_of_pos s β hL
  have e2 := meanActionFull_of_pos s β hL
  unfold defectSlope
  rw [e1, e2, eh, ef]
  ring

/-- **`TOM3` (`defectSlope_le_of_plaquette_mean_windows`).** One-sided, plaquette by plaquette:
    half-box means at most `γ + ε_h p` and full-box means at least `γ - ε_f p` bound the slope
    by `2 Σ ε_h + Σ ε_f`. -/
theorem defectSlope_le_of_plaquette_mean_windows {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (γ : ℝ) (ε_h : Plaquette4D (boxHalf4D L) → ℝ)
    (ε_f : Plaquette4D (boxFull4D L) → ℝ)
    (hh : ∀ p, ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U p)) ≤
      γ + ε_h p)
    (hf : ∀ p, γ - ε_f p ≤
      ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U p))) :
    defectSlope s β L ≤ 2 * ∑ p, ε_h p + ∑ p, ε_f p := by
  rw [defectSlope_eq_sum_plaquette_mean_deviations hs β L γ]
  have h1 : ∑ p : Plaquette4D (boxHalf4D L),
      (ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U p)) - γ) ≤
      ∑ p, ε_h p := Finset.sum_le_sum fun p _ ↦ by linarith [hh p]
  have h2 : ∑ p : Plaquette4D (boxFull4D L), (-ε_f p) ≤
      ∑ p : Plaquette4D (boxFull4D L),
        (ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U p)) - γ) :=
    Finset.sum_le_sum fun p _ ↦ by linarith [hf p]
  rw [Finset.sum_neg_distrib] at h2
  linarith

/-- **`TOM4` (`unboundedCold_of_plaquette_mean_windows`).** THE WALK FROM THE WINDOWS. If at every
    depth, at every coupling above the last cold coupling of a box of the side `2 ^ k M` with
    defect at most `1/75`, there is a constant `γ` such that the plaquette means of the half box
    are at most `γ + ε_h p`, those of the full box at least `γ - ε_f p`, and
    `2 Σ ε_h + Σ ε_f ≤ c (k + 1)`, the cold boxes are unbounded. -/
theorem unboundedCold_of_plaquette_mean_windows (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} [NeZero M] {c : ℝ} (hc : 0 < c)
    (hwin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      ∃ (γ : ℝ) (ε_h : Plaquette4D (boxHalf4D (2 ^ k * M)) → ℝ)
        (ε_f : Plaquette4D (boxFull4D (2 ^ k * M)) → ℝ),
        (∀ p, ymExpect4D G L.carrier.wilsonPlaq β (boxHalf4D (2 ^ k * M))
            (fun U ↦ L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ≤ γ + ε_h p) ∧
        (∀ p, γ - ε_f p ≤ ymExpect4D G L.carrier.wilsonPlaq β (boxFull4D (2 ^ k * M))
            (fun U ↦ L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ∧
        2 * ∑ p, ε_h p + ∑ p, ε_f p ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (NeZero.pos M) hc fun k β hβ hcold ↦ ?_
  obtain ⟨γ, ε_h, ε_f, hh, hf, hsum⟩ := hwin k β hβ hcold
  exact (defectSlope_le_of_plaquette_mean_windows L.carrier.continuous_wilsonPlaq β
    (2 ^ k * M) γ ε_h ε_f hh hf).trans hsum

/-! ## The pinned block in the mean over the base field -/

/-- **`TOM6` (`defectSlope_le_of_base_mean_deviations`).** THE PINNED BLOCK IN THE MEAN OVER THE
    BASE FIELD. For any constants `γ_h`, `γ_f` the slope is at most `2 γ_h - γ_f` plus twice the
    mean distance of the half box's pinned block from `γ_h` plus the mean distance of the full
    box's pinned block from `γ_f`, the means under the base weights of the two boxes. -/
theorem defectSlope_le_of_base_mean_deviations {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) (γ_h γ_f : ℝ) :
    defectSlope s β₀ (2 ^ (r + 1) * L_c) ≤ (2 * γ_h - γ_f) +
      2 * Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (fun V ↦ |pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V - γ_h|) +
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ |pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V - γ_f|) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  obtain ⟨Kh, hKh⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  obtain ⟨Kf, hKf⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxFull4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxFull4D L_c)) hs))
  have h1 := Aperanton.Measure.gibbs_sub_le_gibbs_abs_sub (μ := probHaar G) hWh hKh γ_h
  have h2 := Aperanton.Measure.sub_gibbs_le_gibbs_abs_sub (μ := probHaar G) hWf hKf γ_f
  unfold defectSlope
  rw [meanActionHalf_eq_gibbs_pinnedBlock G hs aSeq β₀ L_c r,
    meanActionFull_eq_gibbs_pinnedBlock G hs aSeq β₀ L_c r]
  linarith

/-- **`TOM7` (`unboundedCold_of_base_mean_deviations`).** THE WALK FROM THE MEANS OVER THE BASE
    FIELD. If at every depth, at every coupling above the last cold coupling of a cold box of
    the side `2 ^ k (2 L_c)`, there are widths and two constants with
    `(2 γ_h - γ_f) + 2 E_h|P_h - γ_h| + E_f|P_f - γ_f| ≤ c (k + 1)`, the cold boxes are
    unbounded. Nothing is asked at any single base field. -/
theorem unboundedCold_of_base_mean_deviations (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (γ_h γ_f : ℝ),
        (2 * γ_h - γ_f) +
          2 * Aperanton.Measure.gibbs (probHaar G)
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1))
              (fun V ↦ |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) V - γ_h|) +
            Aperanton.Measure.gibbs (probHaar G)
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
              (fun V ↦ |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) V - γ_f|) ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, γ_h, γ_f, hsum⟩ := hpin k β hβ hcold
  have h := defectSlope_le_of_base_mean_deviations L.carrier.continuous_wilsonPlaq aSeq β
    L_c k γ_h γ_f
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact h.trans hsum

/-! ## The one-step comparison in the theory's own mean -/

/-- **`TOM8` (`ymExpect4D_exp_topRungRemainder_eq`).** Wilson's mean at `βs`, on the lattice of
    the shorter side, of the exponential of the top-rung remainder is the partition function at
    `βl` of the doubled lattice over the partition function at `βs`. -/
theorem ymExpect4D_exp_topRungRemainder_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (βl βs : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    ymExpect4D G s βs (scaleBox4D r Nc)
        (fun U ↦ Real.exp (topRungRemainder s aSeq βl βs Nc r U)) =
      wilsonPartition4D G s βl (scaleBox4D (r + 1) Nc) /
        wilsonPartition4D G s βs (scaleBox4D r Nc) := by
  have key : ∀ a b : ℝ, a ≠ 0 → a * (b / a) = b := fun a b ha ↦ by field_simp
  have e : ∀ U : Link4D (scaleBox4D r Nc) → G,
      wilsonBoltzmann4D s βs U * Real.exp (topRungRemainder s aSeq βl βs Nc r U) =
        topRungWeight s aSeq βl Nc r U := fun U ↦ by
    rw [exp_topRungRemainder hs aSeq βl βs Nc r U]
    exact key _ _ (wilsonBoltzmann4D_pos s βs U).ne'
  unfold ymExpect4D
  congr 1
  simp_rw [e]
  unfold topRungWeight wilsonPartition4D
  exact integral_stepStapledWeight G hs (aSeq r) (continuous_wilsonBoltzmann4D G hs βl)

/-- **`TOM8` (`meanMatching`).** THE ONE-STEP COMPARISON IN THE THEORY'S OWN MEAN: twice the log
    of Wilson's mean, at `βs` on the half box of the shorter side, of the exponential of the
    top-rung remainder, minus the same on the full box. -/
def meanMatching (s : G → ℝ) (aSeq : ℕ → ℝ) (βl βs : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) : ℝ :=
  2 * Real.log (ymExpect4D G s βs (scaleBox4D r (boxHalf4D L_c))
      (fun U ↦ Real.exp (topRungRemainder s aSeq βl βs (boxHalf4D L_c) r U))) -
    Real.log (ymExpect4D G s βs (scaleBox4D r (boxFull4D L_c))
      (fun U ↦ Real.exp (topRungRemainder s aSeq βl βs (boxFull4D L_c) r U)))

/-- **`TOM8` (`swapDefect4D_oneStep_sub_eq_meanMatching`).** The box test of the doubled side at
    `βl` less the box test of the side at `βs` IS the one-step comparison in the theory's own
    mean, at every width. No ladder below the top rung and no base field enter. -/
theorem swapDefect4D_oneStep_sub_eq_meanMatching {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) {βl βs : ℝ} (hβl : 0 ≤ βl) (hβs : 0 ≤ βs) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    swapDefect4D G s βl (2 ^ (r + 1) * L_c) - swapDefect4D G s βs (2 ^ r * L_c) =
      meanMatching s aSeq βl βs L_c r := by
  unfold meanMatching
  rw [swapDefect4D_two_pow_eq_log_partitions hs hβl L_c (r + 1),
    swapDefect4D_two_pow_eq_log_partitions hs hβs L_c r,
    ymExpect4D_exp_topRungRemainder_eq hs aSeq βl βs (boxHalf4D L_c) r,
    ymExpect4D_exp_topRungRemainder_eq hs aSeq βl βs (boxFull4D L_c) r,
    Real.log_div (wilsonPartition4D_pos G hs βl (scaleBox4D (r + 1) (boxHalf4D L_c))).ne'
      (wilsonPartition4D_pos G hs βs (scaleBox4D r (boxHalf4D L_c))).ne',
    Real.log_div (wilsonPartition4D_pos G hs βl (scaleBox4D (r + 1) (boxFull4D L_c))).ne'
      (wilsonPartition4D_pos G hs βs (scaleBox4D r (boxFull4D L_c))).ne']
  ring

/-! ## The gain at one coupling in the theory's own mean -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`TOM9` (`ymExpect4D_exp_mul_plaqSum_eq`).** Wilson's mean at `β` of `exp (t S)`, `S` the
    plaquette sum, is the partition function at `β + t` over the partition function at `β`. -/
theorem ymExpect4D_exp_mul_plaqSum_eq {s : G → ℝ} (β t : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (fun U ↦ Real.exp (t * plaqSum s U)) =
      wilsonPartition4D G s (β + t) N / wilsonPartition4D G s β N := by
  unfold ymExpect4D
  congr 1
  unfold wilsonPartition4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [wilsonBoltzmann4D_eq_exp_plaqSum]
  rw [← Real.exp_add]
  congr 1
  ring

/-- **`TOM9` (`cgfMismatch`).** The mismatch, between the doubled half box and the full box, of
    the log of Wilson's mean of `exp (t S)` at the coupling `β`. -/
def cgfMismatch (s : G → ℝ) (β t : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (ymExpect4D G s β (boxHalf4D L) (fun U ↦ Real.exp (t * plaqSum s U))) -
    Real.log (ymExpect4D G s β (boxFull4D L) (fun U ↦ Real.exp (t * plaqSum s U)))

/-- **`TOM9` (`swapDefect4D_add_sub_eq_cgfMismatch`).** THE GAIN AT ONE COUPLING: the rise of the
    box test from `β` to `β + t` is the mismatch of the logs of Wilson's means of `exp (t S)` at
    `β`. -/
theorem swapDefect4D_add_sub_eq_cgfMismatch {s : G → ℝ} (hs : Continuous s) {β t : ℝ}
    (hβ : 0 ≤ β) (ht : 0 ≤ t) (L : ℕ) [NeZero L] :
    swapDefect4D G s (β + t) L - swapDefect4D G s β L = cgfMismatch s β t L := by
  have hL : 0 < L := NeZero.pos L
  have e1 := swapDefect4D_of_nonneg G s (add_nonneg hβ ht) hL
  have e2 := swapDefect4D_of_nonneg G s hβ hL
  unfold cgfMismatch
  rw [e1, e2, ymExpect4D_exp_mul_plaqSum_eq β t (boxHalf4D L),
    ymExpect4D_exp_mul_plaqSum_eq β t (boxFull4D L),
    Real.log_div (wilsonPartition4D_pos G hs (β + t) (boxHalf4D L)).ne'
      (wilsonPartition4D_pos G hs β (boxHalf4D L)).ne',
    Real.log_div (wilsonPartition4D_pos G hs (β + t) (boxFull4D L)).ne'
      (wilsonPartition4D_pos G hs β (boxFull4D L)).ne']
  ring

/-- **`TOM9` (`unboundedCold_of_cgfMismatch_at_last_cold`).** If at the last cold coupling of
    every dyadic side the mismatch of the logs of Wilson's means of `exp (t k S)` is at most
    `1/1200`, at dials `t k ≥ 0` whose sums diverge, the cold boxes are unbounded. One coupling
    and one side at each depth, in the theory's own mean. -/
theorem unboundedCold_of_cgfMismatch_at_last_cold (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} [NeZero M] (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k)
    (hdiv : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, t k) atTop atTop)
    (hG : ∀ k : ℕ, cgfMismatch L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M)) (t k)
      (2 ^ k * M) ≤ 1 / 1200) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hM : 0 < M := NeZero.pos M
  have hgain : ∀ k : ℕ,
      lastColdOf G L (2 ^ k * M) + t k ≤ lastColdOf G L (2 * (2 ^ k * M)) := fun k ↦ by
    have hN : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
    refine lastColdOf_add_le_double G L hN ?_
    have h1 := swapDefect4D_add_sub_eq_cgfMismatch L.carrier.continuous_wilsonPlaq
      (lastColdOf_pos G L hN).le (ht k) (2 ^ k * M)
    have h2 := lastColdOf_bar G L hN
    have h3 := hG k
    linarith
  refine unboundedCold_of_dyadic_tendsto G L hM ?_
  exact tendsto_atTop_mono (fun k ↦ lastColdOf_dyadic_ge G L hM t hgain k)
    (tendsto_atTop_add_const_left atTop (lastColdOf G L M) hdiv)

/-! ## The second statement is one statement in the mean -/

/-- **`TOM10` (`SecondStatementInTheMean`).** THE SECOND STATEMENT IN THE THEORY'S OWN MEAN, on
    the base side `L_c`: a sequence of couplings `≥ 0`, unbounded, cold at the base side at its
    first term, along which the one-step comparison in the theory's own mean is `≤ 0` at every
    doubling, at some width. -/
def SecondStatementInTheMean (L : IsCompactConnectedSimpleLieGroup G) (L_c : ℕ) [NeZero L_c] :
    Prop :=
  ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ (∀ B : ℝ, ∃ k : ℕ, B ≤ b k) ∧
    swapDefect4D G L.carrier.wilsonPlaq (b 0) L_c ≤ 1 / 80 ∧
    ∀ k : ℕ, ∃ aSeq : ℕ → ℝ,
      meanMatching L.carrier.wilsonPlaq aSeq (b (k + 1)) (b k) L_c k ≤ 0

/-- **`TOM10` (`unboundedCold_of_secondStatementInTheMean`).** The statement in the mean gives
    the unbounded cold couplings. -/
theorem unboundedCold_of_secondStatementInTheMean (L : IsCompactConnectedSimpleLieGroup G)
    (L_c : ℕ) [NeZero L_c] (h : SecondStatementInTheMean L L_c) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  obtain ⟨b, hb0, hunb, hcold, hstep⟩ := h
  refine unboundedCold_of_cold_box_and_one_sided_steps (NeZero.pos L_c) b hunb
    (δ := fun _ ↦ 0) (η := 0) (by linarith) (fun k ↦ by simp) fun k ↦ ?_
  obtain ⟨aSeq, ha⟩ := hstep k
  have e := swapDefect4D_oneStep_sub_eq_meanMatching L.carrier.continuous_wilsonPlaq aSeq
    (hb0 (k + 1)) (hb0 k) L_c k
  simp only [add_zero]
  linarith

/-- **`TOM10` (`secondStatementInTheMean_of_unboundedCold`).** The unbounded cold couplings give
    the statement in the mean, with the last cold schedule of the base side: along it the
    one-step comparison is zero. -/
theorem secondStatementInTheMean_of_unboundedCold (L : IsCompactConnectedSimpleLieGroup G)
    (L_c : ℕ) [NeZero L_c] (hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    SecondStatementInTheMean L L_c := by
  have hM : 0 < L_c := NeZero.pos L_c
  have hpos : ∀ k : ℕ, 0 < 2 ^ k * L_c := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM
  have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * L_c)) atTop atTop := by
    have h2_ge : ∀ k : ℕ, k ≤ 2 ^ k * L_c := fun k ↦
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hM)
    exact ((unboundedCold_iff_tendsto_lastColdOf G L).mp hunb).comp
      (tendsto_atTop_mono h2_ge tendsto_id)
  refine ⟨fun k ↦ lastColdOf G L (2 ^ k * L_c), fun k ↦ (lastColdOf_pos G L (hpos k)).le,
    fun B ↦ (tendsto_atTop.mp htend B).exists, ?_, fun k ↦ ⟨fun _ ↦ 0, ?_⟩⟩
  · have h := lastColdOf_bar G L (hpos 0)
    simp only [pow_zero, one_mul] at h ⊢
    exact h.le
  · have e := swapDefect4D_oneStep_sub_eq_meanMatching L.carrier.continuous_wilsonPlaq
      (fun _ ↦ 0) (lastColdOf_pos G L (hpos (k + 1))).le (lastColdOf_pos G L (hpos k)).le L_c k
    have h1 := lastColdOf_bar G L (hpos (k + 1))
    have h2 := lastColdOf_bar G L (hpos k)
    change meanMatching L.carrier.wilsonPlaq (fun _ ↦ 0) (lastColdOf G L (2 ^ (k + 1) * L_c))
      (lastColdOf G L (2 ^ k * L_c)) L_c k ≤ 0
    linarith

/-- **`TOM10` (`secondStatementInTheMean_iff_unboundedCold`).** THE SECOND STATEMENT IS ONE
    STATEMENT IN THE MEAN: on every base side, the statement in the mean holds if and only if
    the cold boxes are unbounded. -/
theorem secondStatementInTheMean_iff_unboundedCold (L : IsCompactConnectedSimpleLieGroup G)
    (L_c : ℕ) [NeZero L_c] :
    SecondStatementInTheMean L L_c ↔ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  ⟨unboundedCold_of_secondStatementInTheMean L L_c,
    secondStatementInTheMean_of_unboundedCold L L_c⟩

end

end Aperanton.SecondStatementInTheTheoryOwnMean4D
