/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeFromTheLadderVarianceOfTheLevelOneBlock4D
import Aperanton.SlopeFromTheSecondMomentOfTheSeamDensity4D
import Aperanton.SlopeFromTheOneLinkLawsAlongAForgettingOrder4D
import Aperanton.PinnedBlockIsTheCouplingDerivativeOfTheLogBaseWeight4D
import Aperanton.SlopeChainRuleUnderAMatchingAlongTheCouplingFlow4D
import Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

/-!
# The ways of the slope as declarations of unbounded cold couplings, the anchor at a zero
# bottom width, and the anchor at a doubled field
(`Aperanton.SlopeWaysAsUnboundedColdAndTheAnchorAtZeroWidthAndDoubledField4D`, `SWD1` to `SWD11`)

The paper's section on the slope form of the second statement marks three of its statements as
having no declaration of their own: the remark that at a zero bottom width the pinned blocks do
not read the base field and the anchor is the whole slope; the remark that at a doubled base
field the anchor is the derivative in the coupling of the log of the seam density; and the last
step, from a bound of the slope linear in the depth to the unbounded cold couplings, for five of
the seven ways of bounding the slope. Each is a declaration here.

## What it binds

`iterTrajBoltzmann_zero_bot_congr`, `iterTrajPartition`, `iterTrajExpect`,
`iterTrajPartition_eq_iterStapledBoltzmann4D`, `pinnedBlock`, `plaqSum`,
`iterStapledBoltzmann4D`; `abs_defectSlope_sub_anchor_le` of root 1130;
`hasDerivAt_log_seamDensity`, `abs_defectSlope_le_two_osc_add_sup_mismatch` of root 1132;
`splitConfigEquiv`, `halfProj0`, `halfProj1`; `abs_defectSlope_le_of_ladderVariance`,
`abs_defectSlope_le_of_relDev_full`, `abs_defectSlope_le_of_relDev_split`,
`abs_defectSlope_le_of_forgetTVBound`, `abs_defectSlope_le_of_matching_along_flow`;
`unboundedCold_of_linear_slopes`, `lastColdOf_pos`.

## What it proves

1. **`SWD1` (`iterTrajPartition_zero_bot_congr`, `iterStapledBoltzmann4D_zero_bot_congr`,
   `pinnedBlock_zero_bot_congr`).** AT A ZERO BOTTOM WIDTH, with at least one rung, the weight
   of the coarsest field and the pinned block of every observable are the same at every base
   field.
2. **`SWD2` (`pinnedBlock_update_sub_eq_zero_of_zero_bot`).** Every one-link sensitivity of the
   pinned block vanishes there.
3. **`SWD3` (`defectSlope_eq_anchor_of_zero_bot`).** THE ANCHOR IS THE WHOLE SLOPE: at a zero
   bottom width, `slope = 2 P_h(V₀) - P_f(V)` at every pair of base fields.
4. **`SWD4` (`halfProj0_splitConfigEquiv`, `halfProj1_splitConfigEquiv`,
   `hasDerivAt_anchor_at_doubled_field`).** THE ANCHOR AT A DOUBLED FIELD IS A DERIVATIVE: for
   the field `V₀` on both halves, `2 P_h(V₀) - P_f(V₀, V₀)` is the derivative in the coupling,
   at fixed widths, of `2 log W_h(V₀) - log W_f(V₀, V₀)`.
5. **`SWD5` (`slopeMismatch`).** The mismatch (d) of the slope as one definition.
6. **`SWD6` (`unboundedCold_of_ladderVariance_linear`).** The second way: the interdependence
   matrix, the fibre mean match, the variance of the level-one block along the ladder and the
   mismatch.
7. **`SWD7`, `SWD8` (`unboundedCold_of_relDev_full_linear`,
   `unboundedCold_of_relDev_split_linear`).** The third way, in its two forms: the relative
   deviation of the seam density, the standard deviation of the pinned block and the mismatch.
8. **`SWD9` (`unboundedCold_of_forgetTVBound_linear`).** The fourth way: the one-link distances
   of the full and the split weight along a forgetting order, the range of the pinned block
   and the mismatch.
9. **`SWD10` (`unboundedCold_of_osc_and_sup_mismatch_linear`).** The sixth way: the oscillation
   of the half box's pinned block and the supremum of the integrand of the mismatch.
10. **`SWD11` (`unboundedCold_of_matching_along_flow_linear`).** The seventh way: a matching
    along the coupling flow with one derivative and a bound of the slope at the smaller side.

## Its strength

`SWD1` to `SWD4` take no hypothesis beyond the zero bottom width, continuity and the widths
held fixed in the coupling. In `SWD6` to `SWD11` the bound of each way, linear in the depth at
every coupling above the last cold coupling of a box with defect at most `1 / 75`, is the
hypothesis; each conclusion is the unbounded cold couplings of the Wilson plaquette function of
a compact connected simple Lie group. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SlopeWaysAsUnboundedColdAndTheAnchorAtZeroWidthAndDoubledField4D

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
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.PinnedBlockChangeIsALadderCovariance4D
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D
open Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D
open Aperanton.ForgettingTheOtherHalfFirst4D
open Aperanton.SlopeFromTheLadderVarianceOfTheLevelOneBlock4D
open Aperanton.SlopeFromTheSecondMomentOfTheSeamDensity4D
open Aperanton.SlopeFromTheOneLinkLawsAlongAForgettingOrder4D
open Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D
open Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
open Aperanton.PinnedBlockIsTheCouplingDerivativeOfTheLogBaseWeight4D
open Aperanton.SlopeChainRuleUnderAMatchingAlongTheCouplingFlow4D
open Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## The zero bottom width -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`SWD1` (`iterTrajPartition_zero_bot_congr`).** At a zero bottom width the partition
    function of the trajectories over a coarsest field does not read the field. -/
theorem iterTrajPartition_zero_bot_congr (s : G → ℝ) {aSeq : ℕ → ℝ} (ha0 : aSeq 0 = 0) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V₁ V₂ : Link4D Nc → G) :
    iterTrajPartition G s aSeq β Nc (r + 1) V₁ = iterTrajPartition G s aSeq β Nc (r + 1) V₂ := by
  unfold iterTrajPartition
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    iterTrajBoltzmann_zero_bot_congr G s ha0 β Nc r V₁ V₂ ω)

/-- **`SWD1` (`iterStapledBoltzmann4D_zero_bot_congr`).** At a zero bottom width the weight of
    the coarsest field does not read the field. -/
theorem iterStapledBoltzmann4D_zero_bot_congr {s : G → ℝ} (hs : Continuous s) {aSeq : ℕ → ℝ}
    (ha0 : aSeq 0 = 0) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V₁ V₂ : Link4D Nc → G) :
    iterStapledBoltzmann4D G s aSeq β Nc (r + 1) V₁ =
      iterStapledBoltzmann4D G s aSeq β Nc (r + 1) V₂ := by
  rw [← iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc (r + 1) V₁,
    ← iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc (r + 1) V₂]
  exact iterTrajPartition_zero_bot_congr s ha0 β Nc r V₁ V₂

omit [T2Space G] [SecondCountableTopology G] in
/-- **`SWD1` (`pinnedBlock_zero_bot_congr`).** At a zero bottom width the pinned block of every
    observable is the same at every base field. -/
theorem pinnedBlock_zero_bot_congr (s : G → ℝ) {aSeq : ℕ → ℝ} (ha0 : aSeq 0 = 0) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ) (V₁ V₂ : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc (r + 1) φ V₁ = pinnedBlock s aSeq β Nc (r + 1) φ V₂ := by
  unfold pinnedBlock iterTrajExpect
  rw [iterTrajPartition_zero_bot_congr s ha0 β Nc r V₁ V₂]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hw := iterTrajBoltzmann_zero_bot_congr G s ha0 β Nc r V₁ V₂ ω
  have htop : trajTopConfig V₁ ω = trajTopConfig V₂ ω := rfl
  change iterTrajBoltzmann G s aSeq β Nc (r + 1) V₁ ω * φ (trajTopConfig V₁ ω) = _
  rw [hw, htop]

omit [T2Space G] [SecondCountableTopology G] in
/-- **`SWD2` (`pinnedBlock_update_sub_eq_zero_of_zero_bot`).** At a zero bottom width every
    one-link sensitivity of the pinned block vanishes. -/
theorem pinnedBlock_update_sub_eq_zero_of_zero_bot (s : G → ℝ) {aSeq : ℕ → ℝ}
    (ha0 : aSeq 0 = 0) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    |pinnedBlock s aSeq β Nc (r + 1) φ (Function.update V ℓ g) -
      pinnedBlock s aSeq β Nc (r + 1) φ V| = 0 := by
  rw [pinnedBlock_zero_bot_congr s ha0 β Nc r φ (Function.update V ℓ g) V, sub_self, abs_zero]

/-- **`SWD3` (`defectSlope_eq_anchor_of_zero_bot`).** THE ANCHOR IS THE WHOLE SLOPE. At a zero
    bottom width the slope of the swap defect on the side `2 ^ (r + 1) L_c` is
    `2 P_h(V₀) - P_f(V)` at every pair of base fields. -/
theorem defectSlope_eq_anchor_of_zero_bot {s : G → ℝ} (hs : Continuous s) {aSeq : ℕ → ℝ}
    (ha0 : aSeq 0 = 0) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (V₀ : Link4D (boxHalf4D L_c) → G) (V : Link4D (boxFull4D L_c) → G) :
    defectSlope s β₀ (2 ^ (r + 1) * L_c) =
      2 * pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V₀ -
        pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V := by
  have h := abs_defectSlope_sub_anchor_le G hs aSeq β₀ L_c r
    (fun _ : Link4D (boxHalf4D L_c) ↦ (0 : ℝ)) (fun _ : Link4D (boxFull4D L_c) ↦ (0 : ℝ))
    (fun ℓ V' g ↦ le_of_eq
      (pinnedBlock_update_sub_eq_zero_of_zero_bot s ha0 β₀ (boxHalf4D L_c) r (plaqSum s) V' ℓ g))
    (fun ℓ V' g ↦ le_of_eq
      (pinnedBlock_update_sub_eq_zero_of_zero_bot s ha0 β₀ (boxFull4D L_c) r (plaqSum s) V' ℓ g))
    V₀ V
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at h
  have h' := abs_nonpos_iff.mp h
  linarith

/-! ## The anchor at a doubled field -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- **`SWD4` (`halfProj0_splitConfigEquiv`).** The first half of the field glued from two half
    fields is the first of them. -/
theorem halfProj0_splitConfigEquiv (L : ℕ) [NeZero L] (V₀ V₁ : Link4D (boxHalf4D L) → G) :
    halfProj0 G L (splitConfigEquiv G L (V₀, V₁)) = V₀ := by
  unfold halfProj0
  rw [MeasurableEquiv.symm_apply_apply]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- **`SWD4` (`halfProj1_splitConfigEquiv`).** The second half of the field glued from two half
    fields is the second of them. -/
theorem halfProj1_splitConfigEquiv (L : ℕ) [NeZero L] (V₀ V₁ : Link4D (boxHalf4D L) → G) :
    halfProj1 G L (splitConfigEquiv G L (V₀, V₁)) = V₁ := by
  unfold halfProj1
  rw [MeasurableEquiv.symm_apply_apply]

/-- **`SWD4` (`hasDerivAt_anchor_at_doubled_field`).** THE ANCHOR AT A DOUBLED FIELD IS A
    DERIVATIVE. With the widths held fixed in the coupling, the anchor at the field `V₀` on
    both halves is the derivative in the coupling of `2 log W_h(V₀) - log W_f(V₀, V₀)`, the log
    of the seam density at the doubled field. -/
theorem hasDerivAt_anchor_at_doubled_field {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) (V₀ : Link4D (boxHalf4D L_c) → G) :
    HasDerivAt (fun b : ℝ ↦
        2 * Real.log (iterStapledBoltzmann4D G s aSeq b (boxHalf4D L_c) r V₀) -
          Real.log (iterStapledBoltzmann4D G s aSeq b (boxFull4D L_c) r
            (splitConfigEquiv G L_c (V₀, V₀))))
      (2 * pinnedBlock s aSeq β (boxHalf4D L_c) r (plaqSum s) V₀ -
        pinnedBlock s aSeq β (boxFull4D L_c) r (plaqSum s) (splitConfigEquiv G L_c (V₀, V₀)))
      β := by
  have h := hasDerivAt_log_seamDensity hs aSeq β L_c r (splitConfigEquiv G L_c (V₀, V₀))
  rw [halfProj0_splitConfigEquiv, halfProj1_splitConfigEquiv] at h
  have e1 : (fun b : ℝ ↦
      2 * Real.log (iterStapledBoltzmann4D G s aSeq b (boxHalf4D L_c) r V₀) -
        Real.log (iterStapledBoltzmann4D G s aSeq b (boxFull4D L_c) r
          (splitConfigEquiv G L_c (V₀, V₀)))) =
      fun b : ℝ ↦
        Real.log (iterStapledBoltzmann4D G s aSeq b (boxHalf4D L_c) r V₀) +
          Real.log (iterStapledBoltzmann4D G s aSeq b (boxHalf4D L_c) r V₀) -
        Real.log (iterStapledBoltzmann4D G s aSeq b (boxFull4D L_c) r
          (splitConfigEquiv G L_c (V₀, V₀))) := by
    funext b
    ring
  have e2 : 2 * pinnedBlock s aSeq β (boxHalf4D L_c) r (plaqSum s) V₀ -
      pinnedBlock s aSeq β (boxFull4D L_c) r (plaqSum s) (splitConfigEquiv G L_c (V₀, V₀)) =
      pinnedBlock s aSeq β (boxHalf4D L_c) r (plaqSum s) V₀ +
        pinnedBlock s aSeq β (boxHalf4D L_c) r (plaqSum s) V₀ -
      pinnedBlock s aSeq β (boxFull4D L_c) r (plaqSum s)
        (splitConfigEquiv G L_c (V₀, V₀)) := by ring
  rw [e1, e2]
  exact h

/-! ## The mismatch and the ways of the slope -/

/-- **`SWD5` (`slopeMismatch`).** The mismatch (d) of the slope at the depth `r + 1`: the mean,
    under the full box's coarsest weight, of the half box's pinned block at the two halves,
    less the mean of the full box's pinned block. -/
def slopeMismatch (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) : ℝ :=
  Aperanton.Measure.gibbs (probHaar G)
      (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
      (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
        (halfProj0 G L_c V)) +
    Aperanton.Measure.gibbs (probHaar G)
      (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
      (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
        (halfProj1 G L_c V)) -
    Aperanton.Measure.gibbs (probHaar G)
      (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
      (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))

/-- **`SWD6` (`unboundedCold_of_ladderVariance_linear`).** THE SECOND WAY. If at every depth
    `k`, at every coupling above the last cold coupling of a box of the side `2 ^ k (2 L_c)`
    with defect at most `1 / 75`, the interdependence matrix, the fibre mean match, the
    variance of the level-one block along the ladder and the mismatch give a bound of the
    slope at most `c (k + 1)`, the cold boxes are unbounded. -/
theorem unboundedCold_of_ladderVariance_linear (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ)
        (w b : Link4D (boxFull4D L_c) → ℝ) (α B bs KD δ₀ δ₁ m : ℝ)
        (D₀ : (Link4D (boxHalf4D L_c) → G) → ℝ),
        (∀ g, |L.carrier.wilsonPlaq g| ≤ bs) ∧
        (∀ ℓ ℓ', 0 ≤ C ℓ ℓ') ∧
        KernelRatioCovBoundMS G L.carrier.wilsonPlaq aSeq β L_c k C ∧
        (∀ ℓ, 0 < w ℓ) ∧ α < 1 ∧ (∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ) ∧
        FibreMeanMatchMS G L.carrier.wilsonPlaq aSeq β L_c k b ∧
        0 ≤ B ∧ (∀ ℓ, b ℓ ≤ B * w ℓ) ∧
        Aperanton.Measure.Obs D₀ KD ∧
        (∀ V_h : Link4D (boxHalf4D L_c) → G,
          (Real.exp (4 * (|aSeq 0| * bs)) - 1) / 2 *
            Real.sqrt (trajVar G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1) V_h
              (levelBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1) 1
                (plaqSum L.carrier.wilsonPlaq) V_h)) ≤ D₀ V_h) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1,
          Real.sqrt (Aperanton.Measure.gibbs (probHaar G)
            (seamSegment G L.carrier.wilsonPlaq aSeq β L_c k lam)
            (fun V ↦ D₀ (halfProj0 G L_c V) ^ 2)) ≤ δ₀) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1,
          Real.sqrt (Aperanton.Measure.gibbs (probHaar G)
            (seamSegment G L.carrier.wilsonPlaq aSeq β L_c k lam)
            (fun V ↦ D₀ (halfProj1 G L_c V) ^ 2)) ≤ δ₁) ∧
        |slopeMismatch G L.carrier.wilsonPlaq aSeq β L_c k| ≤ m ∧
        B * ((∑ e : Link4D (boxHalf4D L_c), w (embedSite0 L_c e.1, e.2)) * δ₀) / (1 - α) +
            B * ((∑ e : Link4D (boxHalf4D L_c), w (embedSite1 L_c e.1, e.2)) * δ₁) / (1 - α) +
            m ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, C, w, b, α, B, bs, KD, δ₀, δ₁, m, D₀, hbs, hC0, hC, hw, hα1, hrow, hb, hB0,
    hbB, hD₀, hvar, hδ₀, hδ₁, hmis, hsum⟩ := hpin k β hβ hcold
  have h := abs_defectSlope_le_of_ladderVariance G L.carrier.continuous_wilsonPlaq hbs aSeq β
    L_c k C hC0 hC w hw hα1 hrow b hb B hB0 hbB hD₀ hvar hδ₀ hδ₁ hmis
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact ((le_abs_self _).trans h).trans hsum

/-- **`SWD7` (`unboundedCold_of_relDev_full_linear`).** THE THIRD WAY, under the full box's
    weight: the relative deviation of the split weight from the full weight, the standard
    deviations of the half box's pinned block at the two halves, and the mismatch. -/
theorem unboundedCold_of_relDev_full_linear (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (m : ℝ),
        |slopeMismatch G L.carrier.wilsonPlaq aSeq β L_c k| ≤ m ∧
        Aperanton.Measure.relDev (probHaar G)
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
              (splitWeight
                (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1))) *
            Aperanton.Measure.gibbsSD (probHaar G)
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
              (fun V ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) (halfProj0 G L_c V)) +
          Aperanton.Measure.relDev (probHaar G)
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
              (splitWeight
                (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1))) *
            Aperanton.Measure.gibbsSD (probHaar G)
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1))
              (fun V ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) (halfProj1 G L_c V)) + m ≤
          c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, m, hmis, hsum⟩ := hpin k β hβ hcold
  have h := abs_defectSlope_le_of_relDev_full G L.carrier.continuous_wilsonPlaq aSeq β L_c k
    hmis
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact ((le_abs_self _).trans h).trans hsum

/-- **`SWD8` (`unboundedCold_of_relDev_split_linear`).** THE THIRD WAY, under the split
    weight: the relative deviation of the full weight from the split weight, the standard
    deviation of the half box's pinned block under the half box's weight, and the mismatch. -/
theorem unboundedCold_of_relDev_split_linear (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (m : ℝ),
        |slopeMismatch G L.carrier.wilsonPlaq aSeq β L_c k| ≤ m ∧
        2 * (Aperanton.Measure.relDev (probHaar G)
              (splitWeight
                (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)))
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)) *
            Aperanton.Measure.gibbsSD (probHaar G)
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1))
              (pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq))) + m ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, m, hmis, hsum⟩ := hpin k β hβ hcold
  have h := abs_defectSlope_le_of_relDev_split G L.carrier.continuous_wilsonPlaq aSeq β L_c k
    hmis
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact ((le_abs_self _).trans h).trans hsum

/-- **`SWD9` (`unboundedCold_of_forgetTVBound_linear`).** THE FOURTH WAY: the range `[a, b]` of
    the half box's pinned block, the one-link distances in total variation of the full and the
    split weight along the links of each half with the other half forgotten, and the
    mismatch. -/
theorem unboundedCold_of_forgetTVBound_linear (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (a b m : ℝ) (τ₀ τ₁ : Link4D (boxFull4D L_c) → ℝ),
        (∀ V_h : Link4D (boxHalf4D L_c) → G,
          a ≤ pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
            (plaqSum L.carrier.wilsonPlaq) V_h) ∧
        (∀ V_h : Link4D (boxHalf4D L_c) → G,
          pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
            (plaqSum L.carrier.wilsonPlaq) V_h ≤ b) ∧
        Aperanton.Measure.ForgetTVBound (probHaar G) τ₀ (halfLinks0 L_c)
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
            (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)))
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
            (splitWeight
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)))) ∧
        Aperanton.Measure.ForgetTVBound (probHaar G) τ₁ (halfLinks1 L_c)
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
            (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)))
          (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
            (splitWeight
              (iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)))) ∧
        |slopeMismatch G L.carrier.wilsonPlaq aSeq β L_c k| ≤ m ∧
        ((halfLinks0 L_c).map τ₀).sum * (b - a) + ((halfLinks1 L_c).map τ₁).sum * (b - a) +
          m ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, a, b, m, τ₀, τ₁, hPa, hPb, hτ₀, hτ₁, hmis, hsum⟩ := hpin k β hβ hcold
  have h := abs_defectSlope_le_of_forgetTVBound G L.carrier.continuous_wilsonPlaq aSeq β L_c k
    hPa hPb τ₀ τ₁ hτ₀ hτ₁ hmis
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact ((le_abs_self _).trans h).trans hsum

/-- **`SWD10` (`unboundedCold_of_osc_and_sup_mismatch_linear`).** THE SIXTH WAY: the
    oscillation `o` of the half box's pinned block over the base fields and a bound `μd` of
    the integrand of the mismatch at every base field of the full box, with
    `2 o + μd ≤ c (k + 1)`. -/
theorem unboundedCold_of_osc_and_sup_mismatch_linear (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (o μd : ℝ),
        (∀ V V' : Link4D (boxHalf4D L_c) → G,
          |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V'| ≤ o) ∧
        (∀ V : Link4D (boxFull4D L_c) → G,
          |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) (halfProj0 G L_c V) +
              pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
                (plaqSum L.carrier.wilsonPlaq) (halfProj1 G L_c V) -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V| ≤ μd) ∧
        2 * o + μd ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (Nat.mul_pos two_pos (NeZero.pos L_c)) hc
    fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, o, μd, hosc, hmis, hsum⟩ := hpin k β hβ hcold
  have h := abs_defectSlope_le_two_osc_add_sup_mismatch L.carrier.continuous_wilsonPlaq aSeq β
    L_c k hosc hmis
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact ((le_abs_self _).trans h).trans hsum

/-- **`SWD11` (`unboundedCold_of_matching_along_flow_linear`).** THE SEVENTH WAY. If at every
    depth `k`, at every coupling above the last cold coupling of a box of the side `2 ^ k M`
    with defect at most `1 / 75`, the defect is near that coupling the defect of a side `Ls`
    at an iterate of a map `S` plus an error, with the derivatives of `S` along the orbit
    within `ε j` of one, the error differentiable, a bound `C` of the slope at the side `Ls`,
    and `C exp E + ε_err ≤ c (k + 1)`, the cold boxes are unbounded. -/
theorem unboundedCold_of_matching_along_flow_linear (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hflow : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      ∃ (Ls : ℕ) (S S' err : ℝ → ℝ) (n : ℕ) (ε : ℕ → ℝ) (e' E C ε_err : ℝ),
        0 < Ls ∧
        (∀ j < n, HasDerivAt S (S' (S^[j] β)) (S^[j] β)) ∧ 0 < S^[n] β ∧
        ((fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b (2 ^ k * M)) =ᶠ[𝓝 β]
          fun b ↦ swapDefect4D G L.carrier.wilsonPlaq (S^[n] b) Ls + err b) ∧
        HasDerivAt err e' β ∧
        (∀ j ∈ Finset.range n, |S' (S^[j] β) - 1| ≤ ε j) ∧
        ∑ j ∈ Finset.range n, ε j ≤ E ∧
        |defectSlope L.carrier.wilsonPlaq (S^[n] β) Ls| ≤ C ∧ |e'| ≤ ε_err ∧
        C * Real.exp E + ε_err ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L hM hc fun k β hβ hcold ↦ ?_
  obtain ⟨Ls, S, S', err, n, ε, e', E, C, ε_err, hLs, hS, hpos, hmatch, herr, hstep, hE, hC,
    hε, hsum⟩ := hflow k β hβ hcold
  have hN : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hβpos : 0 < β := lt_of_lt_of_le (lastColdOf_pos G L hN) hβ
  have h := abs_defectSlope_le_of_matching_along_flow L.carrier.continuous_wilsonPlaq hβpos hN
    hLs n ε hS hpos hmatch herr hstep hE hC hε
  exact ((le_abs_self _).trans h).trans hsum

end

end Aperanton.SlopeWaysAsUnboundedColdAndTheAnchorAtZeroWidthAndDoubledField4D
