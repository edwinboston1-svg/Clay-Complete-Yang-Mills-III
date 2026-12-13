/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedBlockChangeIsALadderCovariance4D

/-!
# The slope of the swap defect from the mean-square oscillation of the pinned block
(`Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D`, `MSO1` to `MSO6`)

Root 1078's slope theorem (the paper's Theorem 8.21) takes hypothesis (c) as a bound of the
oscillation of the half box's pinned block at every coarsest field. Root 1064's comparison,
which it calls, asks less: the root mean square deviation of the observable at each link under
the weights of the seam segment. This module states the slope theorem and its walk with (c) in
that mean-square form.

## What it binds

`defectSlope`, `meanActionHalf`, `meanActionFull` and Wilson's mean as the coarsest Gibbs mean
of the pinned block (root 1078's `ymExpect4D_eq_gibbs_pinnedBlock`); root 1064's
`comparison_meanSquare_segment`, `msDev`, `MSOscBound`; root 1066's `KernelRatioCovBoundMS`,
`FibreMeanMatchMS`, `seamSegment`, `abs_sub_condExp_le_of_update`; root 1085's two hypotheses
at a soft bottom rung; `unboundedCold_of_linear_slopes`.

## What it proves

1. **`MSO1` (`meanActionHalf_eq_gibbs_pinnedBlock`, `meanActionFull_eq_gibbs_pinnedBlock`,
   `defectSlope_eq_brackets_add_mismatch`).** THE SLOPE IN THREE BRACKETS, AS AN IDENTITY. The
   mean actions of the two boxes of the side `2 ^ (r + 1) L_c` are the coarsest Gibbs means of
   the pinned blocks of the plaquette sum, and the slope is
   `(E_h[P] - E_f[P ∘ π₀]) + (E_h[P] - E_f[P ∘ π₁]) + (E_f[P ∘ π₀] + E_f[P ∘ π₁] - E_f[P_f])`.
2. **`MSO2` (`sqrt_msDev_le_of_update_le_obs`).** Under any weight, if the change of `f` under
   every update of the site `ℓ` at `ω` is at most `D ω`, `D` an observable, the root mean
   square deviation of `f` at `ℓ` is at most the root mean square of `D`.
3. **`MSO3` (`abs_gibbs_ladder_half_sub_full_le_meanSquareOsc` and `…_snd`).** Root 1066's
   comparison of the half box with the full box, with the observable's oscillation in
   mean-square form under the weights of the seam segment.
4. **`MSO4` (`abs_defectSlope_le_of_meanSquareOsc`, `unboundedCold_of_meanSquareOsc_linear`).**
   THE SLOPE THEOREM AND THE WALK WITH (c) IN MEAN-SQUARE FORM.
5. **`MSO5` (`abs_defectSlope_le_of_bottomWidth_meanSquareOsc`).** At a soft bottom rung, where
   root 1085 gives (a) and (b): the slope is at most `4 |a| b (Σ d₀ + Σ d₁) / (1 - α) + m`
   with `d₀`, `d₁` root mean square deviations.
6. **`MSO6` (`sqrt_msDev_comp_halfProj0_embed1_le_zero`,
   `sqrt_msDev_comp_halfProj1_embed0_le_zero`).** The reading of a half-box observable on one
   half of the full base box has no deviation at the links of the other half, under every
   weight: `d₀` may be taken `0` on the second half and `d₁` on the first.

## Its strength

`MSO1`, `MSO2`, `MSO3`, `MSO6` take no hypothesis beyond continuity. `MSO4` takes (a), (b), the
mean-square form of (c), and (d). A bound of the oscillation at every coarsest field gives the
mean-square form (`msOscBound_of_oscBound`), so `MSO4` contains root 1078's `SMS5`; the
mean-square form is asked on average under the base laws of the segment and not at the
coarsest field where the pinned block moves most. With root 1093: the change of the pinned
block under one link is at most `((exp (4 |a| b) - 1) / 2)` times the standard deviation of the
level-1 block under the ladder's law at that coarsest field, so by `MSO2` the deviation that
`MSO4` asks is bounded by a mean, over the base law, of that variance. The count read from root
961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section MSOGeneral

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`MSO2` (`sqrt_msDev_le_of_update_le_obs`).** THE DEVIATION AT A SITE FROM A BOUND OF THE
    CHANGE THAT MAY DEPEND ON THE CONFIGURATION. If the change of `f` under every update of the
    site `ℓ` at `ω` is at most `D ω`, with `D` an observable, the root mean square deviation of
    `f` at `ℓ` is at most the root mean square of `D`. -/
theorem sqrt_msDev_le_of_update_le_obs {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (ℓ : S)
    {f D : (S → G) → ℝ} {K KD : ℝ} (hf : Obs f K) (hD : Obs D KD)
    (h : ∀ ω g, |f (Function.update ω ℓ g) - f ω| ≤ D ω) :
    Real.sqrt (msDev μ W ℓ f) ≤ Real.sqrt (gibbs μ W (fun ω ↦ D ω ^ 2)) := by
  have hpt : ∀ ω, (f ω - condExp μ W ℓ f ω) ^ 2 ≤ D ω ^ 2 := by
    intro ω
    have h1 := abs_sub_condExp_le_of_update (μ := μ) hW ℓ hf ω (D ω) (h ω)
    exact sq_le_sq' (by linarith [neg_abs_le (f ω - condExp μ W ℓ f ω)])
      (le_trans (le_abs_self _) h1)
  apply Real.sqrt_le_sqrt
  exact gibbs_le_gibbs_msi (μ := μ) hW (obs_dev_sq hW ℓ hf) (obs_sq_of_obs hD) hpt

end MSOGeneral

end

end Aperanton.Measure

namespace Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D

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

noncomputable section

/-! ## Section 1 (`MSO1`). The slope in three brackets -/

/-- Wilson's mean of the plaquette sum on two boxes that are equal. -/
theorem ymExpect4D_plaqSum_congr_box {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂)
    (s : G → ℝ) (β : ℝ) :
    ymExpect4D G s β N₂ (plaqSum s) = ymExpect4D G s β N₁ (plaqSum s) := by
  subst h
  rfl

/-- **`MSO1` (`meanActionHalf_eq_gibbs_pinnedBlock`).** The mean action of the half box of the
    side `2 ^ (r + 1) L_c` is the coarsest Gibbs mean of the pinned block of the plaquette sum
    on the half base box. -/
theorem meanActionHalf_eq_gibbs_pinnedBlock (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    meanActionHalf s β₀ (2 ^ (r + 1) * L_c) =
      Aperanton.Measure.gibbs (probHaar G)
        (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
        (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) := by
  have hL : 0 < 2 ^ (r + 1) * L_c := Nat.mul_pos (pow_pos two_pos _) (NeZero.pos L_c)
  have : NeZero (2 ^ (r + 1) * L_c) := ⟨hL.ne'⟩
  rw [meanActionHalf_of_pos s β₀ hL, ← ymExpect4D_eq_gibbs_pinnedBlock G hs aSeq β₀
    (boxHalf4D L_c) (r + 1) (continuous_plaqSum hs)]
  exact ymExpect4D_plaqSum_congr_box (scaleBox4D_boxHalf4D (r + 1) L_c) s β₀

/-- **`MSO1` (`meanActionFull_eq_gibbs_pinnedBlock`).** The same on the full box. -/
theorem meanActionFull_eq_gibbs_pinnedBlock (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    meanActionFull s β₀ (2 ^ (r + 1) * L_c) =
      Aperanton.Measure.gibbs (probHaar G)
        (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
        (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s)) := by
  have hL : 0 < 2 ^ (r + 1) * L_c := Nat.mul_pos (pow_pos two_pos _) (NeZero.pos L_c)
  have : NeZero (2 ^ (r + 1) * L_c) := ⟨hL.ne'⟩
  rw [meanActionFull_of_pos s β₀ hL, ← ymExpect4D_eq_gibbs_pinnedBlock G hs aSeq β₀
    (boxFull4D L_c) (r + 1) (continuous_plaqSum hs)]
  exact ymExpect4D_plaqSum_congr_box (scaleBox4D_boxFull4D (r + 1) L_c) s β₀

/-- **`MSO1` (`defectSlope_eq_brackets_add_mismatch`).** THE SLOPE IN THREE BRACKETS. The slope
    of the swap defect on the side `2 ^ (r + 1) L_c` IS the sum of the two differences between
    the half box's mean of its pinned block and the full box's mean of that block read on each
    half, and the mismatch of the pinned blocks under the full box's coarsest law. -/
theorem defectSlope_eq_brackets_add_mismatch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    defectSlope s β₀ (2 ^ (r + 1) * L_c) =
      (Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
            (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj0 G L_c V))) +
        (Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
            (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj1 G L_c V))) +
        (Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj0 G L_c V)) +
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
              (halfProj1 G L_c V)) -
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
            (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))) := by
  unfold defectSlope
  rw [meanActionHalf_eq_gibbs_pinnedBlock G hs aSeq β₀ L_c r,
    meanActionFull_eq_gibbs_pinnedBlock G hs aSeq β₀ L_c r]
  ring

/-! ## Section 3 (`MSO3`). The half box against the full box, the observable in mean square -/

/-- **`MSO3` (`abs_gibbs_ladder_half_sub_full_le_meanSquareOsc`).** Root 1066's comparison
    with the oscillation of the observable in mean-square form: FROM root mean square
    deviations `d` of the reading of `g₀` on the first half under every weight of the seam
    segment. -/
theorem abs_gibbs_ladder_half_sub_full_le_meanSquareOsc (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) (hC0 : ∀ ℓ ℓ', 0 ≤ C ℓ ℓ')
    (hC : KernelRatioCovBoundMS G s aSeq β₀ L_c r C) (w : Link4D (boxFull4D L_c) → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα1 : α < 1) (hrow : ∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (b : Link4D (boxFull4D L_c) → ℝ) (hb : FibreMeanMatchMS G s aSeq β₀ L_c r b)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    (d : Link4D (boxFull4D L_c) → ℝ)
    (hfd : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Aperanton.Measure.MSOscBound (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj0 G L_c V)) d)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ ℓ, b ℓ ≤ B * w ℓ) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V))| ≤
      B * (∑ ℓ, w ℓ * d ℓ) / (1 - α) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  have hobs := obs_comp_halfProj0 G L_c hg₀
  rw [← gibbs_splitWeight_fst hWh hg₀]
  exact Aperanton.Measure.comparison_meanSquare_segment hWf hWs hobs C hC0 hC w hw α hα1 hrow d
    hfd b hb B hB0 hbB

/-- **`MSO3` (`abs_gibbs_ladder_half_sub_full_le_meanSquareOsc_snd`).** The same on the second
    half. -/
theorem abs_gibbs_ladder_half_sub_full_le_meanSquareOsc_snd (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) (hC0 : ∀ ℓ ℓ', 0 ≤ C ℓ ℓ')
    (hC : KernelRatioCovBoundMS G s aSeq β₀ L_c r C) (w : Link4D (boxFull4D L_c) → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα1 : α < 1) (hrow : ∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (b : Link4D (boxFull4D L_c) → ℝ) (hb : FibreMeanMatchMS G s aSeq β₀ L_c r b)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    (d : Link4D (boxFull4D L_c) → ℝ)
    (hfd : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Aperanton.Measure.MSOscBound (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj1 G L_c V)) d)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ ℓ, b ℓ ≤ B * w ℓ) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj1 G L_c V))| ≤
      B * (∑ ℓ, w ℓ * d ℓ) / (1 - α) := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  have hobs := obs_comp_halfProj1 G L_c hg₀
  rw [← gibbs_splitWeight_snd hWh hg₀]
  exact Aperanton.Measure.comparison_meanSquare_segment hWf hWs hobs C hC0 hC w hw α hα1 hrow d
    hfd b hb B hB0 hbB

/-! ## Section 4 (`MSO4`). The slope theorem and the walk -/

/-- **`MSO4` (`abs_defectSlope_le_of_meanSquareOsc`).** THE SLOPE THEOREM WITH (c) IN
    MEAN-SQUARE FORM. On the side `2 ^ (r + 1) L_c`, FROM root 1066's two mean-square
    hypotheses, root mean square deviations `d₀`, `d₁` of the half box's pinned block of the
    plaquette sum read on the two halves, under every weight of the seam segment, and a bound
    `m` of the mismatch: `|slope| ≤ B (Σ w d₀)/(1 - α) + B (Σ w d₁)/(1 - α) + m`. -/
theorem abs_defectSlope_le_of_meanSquareOsc (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) (hC0 : ∀ ℓ ℓ', 0 ≤ C ℓ ℓ')
    (hC : KernelRatioCovBoundMS G s aSeq β₀ L_c r C) (w : Link4D (boxFull4D L_c) → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα1 : α < 1) (hrow : ∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (b : Link4D (boxFull4D L_c) → ℝ) (hb : FibreMeanMatchMS G s aSeq β₀ L_c r b)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ ℓ, b ℓ ≤ B * w ℓ)
    (d₀ d₁ : Link4D (boxFull4D L_c) → ℝ)
    (hd₀ : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Aperanton.Measure.MSOscBound (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V : Link4D (boxFull4D L_c) → G ↦
          pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V)) d₀)
    (hd₁ : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Aperanton.Measure.MSOscBound (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V : Link4D (boxFull4D L_c) → G ↦
          pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj1 G L_c V)) d₁)
    {m : ℝ}
    (hmis : |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))| ≤ m) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c)| ≤
      B * (∑ ℓ, w ℓ * d₀ ℓ) / (1 - α) + B * (∑ ℓ, w ℓ * d₁ ℓ) / (1 - α) + m := by
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  have h0 := abs_gibbs_ladder_half_sub_full_le_meanSquareOsc G hs aSeq β₀ L_c r C hC0 hC w hw
    hα1 hrow b hb hK d₀ hd₀ B hB0 hbB
  have h1 := abs_gibbs_ladder_half_sub_full_le_meanSquareOsc_snd G hs aSeq β₀ L_c r C hC0 hC w
    hw hα1 hrow b hb hK d₁ hd₁ B hB0 hbB
  rw [defectSlope_eq_brackets_add_mismatch G hs aSeq β₀ L_c r]
  have e0 := abs_le.mp h0
  have e1 := abs_le.mp h1
  have em := abs_le.mp hmis
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, em.1, em.2]

/-- **`MSO4` (`unboundedCold_of_meanSquareOsc_linear`).** THE WALK. For a compact connected
    simple Lie group: FROM the hypotheses of `abs_defectSlope_le_of_meanSquareOsc` at the side
    `2 ^ k (2 L_c)` at the coupling of every point of the sublevel of that side, with the bound
    at most `c (k + 1)`, `c > 0`: unbounded cold. -/
theorem unboundedCold_of_meanSquareOsc_linear {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ)
        (w b d₀ d₁ : Link4D (boxFull4D L_c) → ℝ) (α B m : ℝ),
        (∀ ℓ ℓ', 0 ≤ C ℓ ℓ') ∧
        KernelRatioCovBoundMS G L.carrier.wilsonPlaq aSeq β L_c k C ∧
        (∀ ℓ, 0 < w ℓ) ∧ α < 1 ∧ (∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ) ∧
        FibreMeanMatchMS G L.carrier.wilsonPlaq aSeq β L_c k b ∧
        0 ≤ B ∧ (∀ ℓ, b ℓ ≤ B * w ℓ) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1,
          Aperanton.Measure.MSOscBound (probHaar G)
            (seamSegment G L.carrier.wilsonPlaq aSeq β L_c k lam)
            (fun V : Link4D (boxFull4D L_c) → G ↦
              pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) (halfProj0 G L_c V)) d₀) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1,
          Aperanton.Measure.MSOscBound (probHaar G)
            (seamSegment G L.carrier.wilsonPlaq aSeq β L_c k lam)
            (fun V : Link4D (boxFull4D L_c) → G ↦
              pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) (halfProj1 G L_c V)) d₁) ∧
        |Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
            (fun V ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) (halfProj0 G L_c V)) +
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
            (fun V ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) (halfProj1 G L_c V)) -
          Aperanton.Measure.gibbs (probHaar G)
            (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
            (pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq))| ≤ m ∧
        B * (∑ ℓ, w ℓ * d₀ ℓ) / (1 - α) + B * (∑ ℓ, w ℓ * d₁ ℓ) / (1 - α) + m ≤
          c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, C, w, b, d₀, d₁, α, B, m, hC0, hC, hw, hα1, hrow, hb, hB0, hbB, hd₀, hd₁, hmis,
    hsum⟩ := hpin k β hβ hcold
  have h := abs_defectSlope_le_of_meanSquareOsc G L.carrier.continuous_wilsonPlaq aSeq β L_c k
    C hC0 hC w hw hα1 hrow b hb B hB0 hbB d₀ d₁ hd₀ hd₁ hmis
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact (le_abs_self _).trans (h.trans hsum)

/-! ## Section 5 (`MSO5`). At a soft bottom rung -/

/-- **`MSO5` (`abs_defectSlope_le_of_bottomWidth_meanSquareOsc`).** For `|s| ≤ b` and a bottom
    width with `|Link4D (boxFull4D L_c)| · c < 1`, `c = ((exp (4 |aSeq 0| b) - 1) / 2) ^ 2`:
    FROM root mean square deviations `d₀`, `d₁` of the half box's pinned block read on the two
    halves, under every weight of the seam segment, and a bound `m` of the mismatch:
    `|slope| ≤ 4 |aSeq 0| b (Σ d₀ + Σ d₁) / (1 - α) + m`, `α = |Link4D (boxFull4D L_c)| · c`. -/
theorem abs_defectSlope_le_of_bottomWidth_meanSquareOsc (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ)
    (hsmall : (Fintype.card (Link4D (boxFull4D L_c)) : ℝ) *
      ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2 < 1)
    (d₀ d₁ : Link4D (boxFull4D L_c) → ℝ)
    (hd₀ : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Aperanton.Measure.MSOscBound (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V : Link4D (boxFull4D L_c) → G ↦
          pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V)) d₀)
    (hd₁ : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Aperanton.Measure.MSOscBound (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V : Link4D (boxFull4D L_c) → G ↦
          pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj1 G L_c V)) d₁)
    {m : ℝ}
    (hmis : |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))| ≤ m) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c)| ≤
      4 * (|aSeq 0| * b) * (∑ ℓ, d₀ ℓ) /
          (1 - (Fintype.card (Link4D (boxFull4D L_c)) : ℝ) *
            ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) +
        4 * (|aSeq 0| * b) * (∑ ℓ, d₁ ℓ) /
          (1 - (Fintype.card (Link4D (boxFull4D L_c)) : ℝ) *
            ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) + m := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hB0 : 0 ≤ 4 * (|aSeq 0| * b) :=
    mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hb0)
  have h := abs_defectSlope_le_of_meanSquareOsc G hs aSeq β₀ L_c r
    (fun _ _ ↦ ((Real.exp (4 * (|aSeq 0| * b)) - 1) / 2) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (kernelRatioCovBoundMS_of_bottomWidth G hs hb aSeq β₀ L_c r)
    (fun _ ↦ 1) (fun _ ↦ one_pos) hsmall
    (fun ℓ ↦ by
      simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_refl _)
    (fun _ ↦ 4 * (|aSeq 0| * b))
    (fibreMeanMatchMS_of_bottomWidth G hs hb aSeq β₀ L_c r)
    (4 * (|aSeq 0| * b)) hB0 (fun _ ↦ le_of_eq (mul_one _).symm) d₀ d₁ hd₀ hd₁ hmis
  simpa only [one_mul] using h

/-! ## Section 6 (`MSO6`). No deviation across the halves -/

/-- **`MSO6` (`sqrt_msDev_comp_halfProj0_embed1_le_zero`).** The reading of a half-box
    observable on the first half of the full base box has no deviation at a link of the second
    half, under every weight. -/
theorem sqrt_msDev_comp_halfProj0_embed1_le_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L_c : ℕ)
    [NeZero L_c] {Wt : (Link4D (boxFull4D L_c) → G) → ℝ} {m M : ℝ}
    (hWt : Aperanton.Measure.Weight Wt m M) {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ}
    (hg₀ : Aperanton.Measure.Obs g₀ K) (e : Link4D (boxHalf4D L_c)) :
    Real.sqrt (Aperanton.Measure.msDev (probHaar G) Wt (embedSite1 L_c e.1, e.2)
      (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj0 G L_c V))) ≤ 0 := by
  have hobs := obs_comp_halfProj0 G L_c hg₀
  refine Aperanton.Measure.sqrt_msDev_le_of_abs_le hWt _ hobs 0 fun V ↦ ?_
  refine Aperanton.Measure.abs_sub_condExp_le_of_update hWt _ hobs V 0 fun g ↦ ?_
  rw [halfProj0_update_embed1, sub_self, abs_zero]

/-- **`MSO6` (`sqrt_msDev_comp_halfProj1_embed0_le_zero`).** The reading on the second half
    has no deviation at a link of the first half. -/
theorem sqrt_msDev_comp_halfProj1_embed0_le_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L_c : ℕ)
    [NeZero L_c] {Wt : (Link4D (boxFull4D L_c) → G) → ℝ} {m M : ℝ}
    (hWt : Aperanton.Measure.Weight Wt m M) {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ}
    (hg₀ : Aperanton.Measure.Obs g₀ K) (e : Link4D (boxHalf4D L_c)) :
    Real.sqrt (Aperanton.Measure.msDev (probHaar G) Wt (embedSite0 L_c e.1, e.2)
      (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj1 G L_c V))) ≤ 0 := by
  have hobs := obs_comp_halfProj1 G L_c hg₀
  refine Aperanton.Measure.sqrt_msDev_le_of_abs_le hWt _ hobs 0 fun V ↦ ?_
  refine Aperanton.Measure.abs_sub_condExp_le_of_update hWt _ hobs V 0 fun g ↦ ?_
  rw [halfProj1_update_embed0, sub_self, abs_zero]

end

end Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D
