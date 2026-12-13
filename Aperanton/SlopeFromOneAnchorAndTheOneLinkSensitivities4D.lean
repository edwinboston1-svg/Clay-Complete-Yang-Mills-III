/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeFromTheOneLinkLawsAlongAForgettingOrder4D

/-!
# The slope of the swap defect from one anchor and the one-link sensitivities
(`Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D`, `OAS1` to `OAS5`)

The slope of the swap defect on the side `2 ^ (r + 1) L_c` is `2 E_h[P_h] - E_f[P_f]`, with
`P_h`, `P_f` the pinned blocks of the plaquette sum on the half box and the full box. A Gibbs
mean of a function is within the sum of its one-site sensitivities of any one of its values. So
the slope is the value `2 P_h(V₀) - P_f(V)` at any one pair of base fields, up to the sums of
the one-link sensitivities of the two pinned blocks.

## What it binds

`gibbs`, `OscBound`, `abs_sub_le_sum_osc`, `le_gibbs_of_le`, `gibbs_le_of_le`; `defectSlope`,
`meanActionHalf_eq_gibbs_pinnedBlock`, `meanActionFull_eq_gibbs_pinnedBlock`, `pinnedBlock`,
`plaqSum`, `iterStapledBoltzmann4D`, `halfProj0`, `halfProj1`;
`unboundedCold_of_linear_slopes`.

## What it proves

1. **`OAS1` (`abs_gibbs_sub_apply_le_sum_osc`).** If one site changes `f` by at most `δ s`, the
   Gibbs mean of `f` under any weight is within `Σ_s δ s` of `f ω₀`, for every `ω₀`.
2. **`OAS2` (`abs_defectSlope_sub_anchor_le`).** FROM one-link sensitivities `δ_h` of the half
   box's pinned block and `δ_f` of the full box's: for every pair of base fields `V₀`, `V`,
   `|slope - (2 P_h(V₀) - P_f(V))| ≤ 2 Σ δ_h + Σ δ_f`.
3. **`OAS3` (`abs_bracket_fst_le_sum_sensitivities`, `abs_bracket_snd_le_sum_sensitivities`).**
   Each bracket `E_h[P_h] - E_f[P_h ∘ π_i]` is at most `Σ δ_h` in absolute value: THE BRACKETS
   FOLLOW FROM THE SENSITIVITIES OF THE HALF BOX ALONE.
4. **`OAS4` (`defectSlope_le_anchor_add_sensitivities`).** The upper side:
   `slope ≤ (2 P_h(V₀) - P_f(V)) + 2 Σ δ_h + Σ δ_f`.
5. **`OAS5` (`unboundedCold_of_linear_anchor_and_sensitivities`).** THE WALK: if at every depth
   `k`, at every coupling above the last cold coupling of a box that is cold, there are kernel
   widths, one-link sensitivities and one pair of base fields with
   `(2 P_h(V₀) - P_f(V)) + 2 Σ δ_h + Σ δ_f ≤ c (k + 1)`, the cold boxes are unbounded.

## Its strength

`OAS1` to `OAS4` take no hypothesis beyond the sensitivities they name. THE ANCHOR IS NOT A
SENSITIVITY: at a bottom width `aSeq 0 = 0` the coarsest weight and the pinned blocks do not
depend on the base field, every sensitivity is zero, and the anchor is the slope itself. In
`OAS5` the sensitivities and the anchor are hypotheses; neither is derived here. The count read
from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section OASGeneral

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`OAS1` (`abs_gibbs_sub_apply_le_sum_osc`).** If one site changes `f` by at most `δ s`,
    the Gibbs mean of `f` is within `Σ_s δ s` of every value of `f`. -/
theorem abs_gibbs_sub_apply_le_sum_osc {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) {δ : S → ℝ}
    (hδ : ∀ s ω g, |f (Function.update ω s g) - f ω| ≤ δ s) (ω₀ : S → G) :
    |gibbs μ W f - f ω₀| ≤ ∑ s, δ s := by
  have hosc : OscBound f δ := by
    intro s ω g g'
    have h := hδ s (Function.update ω s g') g
    rwa [Function.update_idem] at h
  have hall : ∀ ω, |f ω - f ω₀| ≤ ∑ s, δ s := fun ω ↦ abs_sub_le_sum_osc f δ hosc ω ω₀
  have h1 := le_gibbs_of_le (μ := μ) hW hf (f ω₀ - ∑ s, δ s)
    (fun ω ↦ by linarith [(abs_le.mp (hall ω)).1])
  have h2 := gibbs_le_of_le (μ := μ) hW hf (f ω₀ + ∑ s, δ s)
    (fun ω ↦ by linarith [(abs_le.mp (hall ω)).2])
  rw [abs_le]
  constructor <;> linarith

end OASGeneral

end

end Aperanton.Measure

namespace Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D
open Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D
open Aperanton.ForgettingTheOtherHalfFirst4D

noncomputable section

/-- **`OAS2` (`abs_defectSlope_sub_anchor_le`).** The slope is the anchor `2 P_h(V₀) - P_f(V)`
    at any one pair of base fields, up to the sums of the one-link sensitivities of the two
    pinned blocks. -/
theorem abs_defectSlope_sub_anchor_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (δ_h : Link4D (boxHalf4D L_c) → ℝ) (δ_f : Link4D (boxFull4D L_c) → ℝ)
    (hh : ∀ (ℓ : Link4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G) (g : G),
      |pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V| ≤ δ_h ℓ)
    (hf : ∀ (ℓ : Link4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G) (g : G),
      |pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V| ≤ δ_f ℓ)
    (V₀ : Link4D (boxHalf4D L_c) → G) (V : Link4D (boxFull4D L_c) → G) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c) -
        (2 * pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V₀ -
          pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V)| ≤
      2 * (∑ ℓ, δ_h ℓ) + ∑ ℓ, δ_f ℓ := by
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
  have h1 := Aperanton.Measure.abs_gibbs_sub_apply_le_sum_osc (μ := probHaar G) hWh hKh hh V₀
  have h2 := Aperanton.Measure.abs_gibbs_sub_apply_le_sum_osc (μ := probHaar G) hWf hKf hf V
  have e : defectSlope s β₀ (2 ^ (r + 1) * L_c) =
      2 * Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s)) := by
    unfold defectSlope
    rw [meanActionHalf_eq_gibbs_pinnedBlock G hs aSeq β₀ L_c r,
      meanActionFull_eq_gibbs_pinnedBlock G hs aSeq β₀ L_c r]
  rw [e]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **`OAS3` (`abs_bracket_fst_le_sum_sensitivities`).** The first bracket is at most the sum of
    the one-link sensitivities of the half box's pinned block. -/
theorem abs_bracket_fst_le_sum_sensitivities (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) (δ_h : Link4D (boxHalf4D L_c) → ℝ)
    (hh : ∀ (ℓ : Link4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G) (g : G),
      |pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V| ≤ δ_h ℓ) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V))| ≤ ∑ ℓ, δ_h ℓ := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  obtain ⟨Kh, hKh⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  have hpt : ∀ V : Link4D (boxFull4D L_c) → G,
      |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V)| ≤
        ∑ ℓ, δ_h ℓ :=
    fun V ↦ Aperanton.Measure.abs_gibbs_sub_apply_le_sum_osc (μ := probHaar G) hWh hKh hh
      (halfProj0 G L_c V)
  have hobs := obs_comp_halfProj0 G L_c hKh
  generalize Aperanton.Measure.gibbs (probHaar G)
    (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
    (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) = c at hpt ⊢
  have h1 := Aperanton.Measure.le_gibbs_of_le (μ := probHaar G) hWf hobs (c - ∑ ℓ, δ_h ℓ)
    (fun V ↦ by linarith [(abs_le.mp (hpt V)).2])
  have h2 := Aperanton.Measure.gibbs_le_of_le (μ := probHaar G) hWf hobs (c + ∑ ℓ, δ_h ℓ)
    (fun V ↦ by linarith [(abs_le.mp (hpt V)).1])
  rw [abs_le]
  constructor <;> linarith

/-- **`OAS3` (`abs_bracket_snd_le_sum_sensitivities`).** The second bracket is at most the sum
    of the one-link sensitivities of the half box's pinned block. -/
theorem abs_bracket_snd_le_sum_sensitivities (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) (δ_h : Link4D (boxHalf4D L_c) → ℝ)
    (hh : ∀ (ℓ : Link4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G) (g : G),
      |pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V| ≤ δ_h ℓ) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V))| ≤ ∑ ℓ, δ_h ℓ := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  obtain ⟨Kh, hKh⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  have hpt : ∀ V : Link4D (boxFull4D L_c) → G,
      |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj1 G L_c V)| ≤
        ∑ ℓ, δ_h ℓ :=
    fun V ↦ Aperanton.Measure.abs_gibbs_sub_apply_le_sum_osc (μ := probHaar G) hWh hKh hh
      (halfProj1 G L_c V)
  have hobs := obs_comp_halfProj1 G L_c hKh
  generalize Aperanton.Measure.gibbs (probHaar G)
    (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
    (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) = c at hpt ⊢
  have h1 := Aperanton.Measure.le_gibbs_of_le (μ := probHaar G) hWf hobs (c - ∑ ℓ, δ_h ℓ)
    (fun V ↦ by linarith [(abs_le.mp (hpt V)).2])
  have h2 := Aperanton.Measure.gibbs_le_of_le (μ := probHaar G) hWf hobs (c + ∑ ℓ, δ_h ℓ)
    (fun V ↦ by linarith [(abs_le.mp (hpt V)).1])
  rw [abs_le]
  constructor <;> linarith

/-- **`OAS4` (`defectSlope_le_anchor_add_sensitivities`).** The upper side of `OAS2`. -/
theorem defectSlope_le_anchor_add_sensitivities (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (δ_h : Link4D (boxHalf4D L_c) → ℝ) (δ_f : Link4D (boxFull4D L_c) → ℝ)
    (hh : ∀ (ℓ : Link4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G) (g : G),
      |pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V| ≤ δ_h ℓ)
    (hf : ∀ (ℓ : Link4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G) (g : G),
      |pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) (Function.update V ℓ g) -
        pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V| ≤ δ_f ℓ)
    (V₀ : Link4D (boxHalf4D L_c) → G) (V : Link4D (boxFull4D L_c) → G) :
    defectSlope s β₀ (2 ^ (r + 1) * L_c) ≤
      (2 * pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V₀ -
          pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V) +
        2 * (∑ ℓ, δ_h ℓ) + ∑ ℓ, δ_f ℓ := by
  have h := abs_defectSlope_sub_anchor_le G hs aSeq β₀ L_c r δ_h δ_f hh hf V₀ V
  linarith [(abs_le.mp h).2]

/-- **`OAS5` (`unboundedCold_of_linear_anchor_and_sensitivities`).** THE WALK. If at every depth
    `k`, at every coupling above the last cold coupling of a cold box of the side
    `2 ^ k (2 L_c)`, there are kernel widths, one-link sensitivities of the two pinned blocks
    and one pair of base fields with `(2 P_h(V₀) - P_f(V)) + 2 Σ δ_h + Σ δ_f ≤ c (k + 1)`,
    the cold boxes are unbounded. -/
theorem unboundedCold_of_linear_anchor_and_sensitivities {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (δ_h : Link4D (boxHalf4D L_c) → ℝ) (δ_f : Link4D (boxFull4D L_c) → ℝ)
        (V₀ : Link4D (boxHalf4D L_c) → G) (V : Link4D (boxFull4D L_c) → G),
        (∀ (ℓ : Link4D (boxHalf4D L_c)) (V' : Link4D (boxHalf4D L_c) → G) (g : G),
          |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) (Function.update V' ℓ g) -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V'| ≤ δ_h ℓ) ∧
        (∀ (ℓ : Link4D (boxFull4D L_c)) (V' : Link4D (boxFull4D L_c) → G) (g : G),
          |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) (Function.update V' ℓ g) -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V'| ≤ δ_f ℓ) ∧
        (2 * pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V₀ -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V) +
          2 * (∑ ℓ, δ_h ℓ) + (∑ ℓ, δ_f ℓ) ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, δ_h, δ_f, V₀, V, hh, hf, hsum⟩ := hpin k β hβ hcold
  have h := defectSlope_le_anchor_add_sensitivities G L.carrier.continuous_wilsonPlaq aSeq β
    L_c k δ_h δ_f hh hf V₀ V
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact h.trans hsum

end

end Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D
