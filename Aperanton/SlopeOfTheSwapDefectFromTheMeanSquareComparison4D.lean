/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
import Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
import Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D

/-!
# The slope of the swap defect from the mean-square comparison of the two boxes
(`Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D`, `SMS1` to `SMS6`)

The third act named after root 1066 (S2, the operator's plan of 2026-12-10): the weld from the
mismatch of base observables between the half box and the full box (root 1066's `LMS6`) to the
slope of the swap defect in the coupling, and from there the walk to (UNB).

## What it binds

Root 1066's `abs_gibbs_ladder_half_sub_full_le_meanSquare`, `KernelRatioCovBoundMS`,
`FibreMeanMatchMS`; root 970's `pinnedBlock` and `ymExpect4D_eq_coarse_integral_pinnedBlock`;
`integral_iterStapledWeight` (the ladder weight integrates to the finest partition function);
`splitWeight`, `halfProj0`, `halfProj1`, `measurePreserving_splitConfigEquiv`
(`DressedDobrushinColdBase4D`); `defectSlope`, `meanActionHalf_of_pos`, `meanActionFull_of_pos`
(`Klitys`); `unboundedCold_of_linear_slopes` (root 701's second contract).

## What it proves

1. **`SMS1` (`gibbs_splitWeight_snd`, `obs_comp_halfProj1`).** The second marginal of the split
   weight is the half box's weight, and an observable of the half box read on the second half
   of the full box is an observable.
2. **`SMS2` (`abs_gibbs_ladder_half_sub_full_le_meanSquare_snd`).** `LMS6` on the second half:
   the same two mean-square hypotheses (they are statements on one segment of weights, between
   the full box's ladder weight and the split weight, which is symmetric in the two halves).
3. **`SMS3` (`ymExpect4D_eq_gibbs_pinnedBlock`).** Wilson's mean of a continuous function of the
   finest field is the Gibbs mean of its pinned block under the ladder's coarsest weight.
4. **`SMS4` (`continuous_pinnedBlock`).** The pinned block of a continuous function is a
   continuous function of the coarsest field.
5. **`SMS5` (`abs_defectSlope_le_of_meanSquare`).** THE WELD. The pinned block is linear, so no
   cells are needed: with `P` the half box's pinned block of the plaquette sum and `P_f` the full
   box's, the slope `2 E_h[P] - E_f[P_f]` is
   `(E_h[P] - E_f[P ∘ π₀]) + (E_h[P] - E_f[P ∘ π₁]) + (E_f[P ∘ π₀] + E_f[P ∘ π₁] - E_f[P_f])`.
   The first two brackets are root 1066's comparison on the two halves; the third is the
   mismatch of the pinned blocks between the full box and the two half boxes, read under the
   full box's coarsest law. So, FROM the two mean-square hypotheses, the oscillations `d₀`, `d₁`
   of `P ∘ π₀`, `P ∘ π₁` at the links of the full base box, and a bound `m` of that mismatch:
   `|slope| ≤ B (Σ w d₀) / (1 - α) + B (Σ w d₁) / (1 - α) + m` on the side `2 ^ (r + 1) L_c`.
6. **`SMS6` (`unboundedCold_of_meanSquare_linear`).** THE WALK. For a compact connected simple
   Lie group: FROM those hypotheses at the coupling of every point of the sublevel of every
   doubling, with the bound at most `c (k + 1)`: (UNB).

## Its strength

`SMS1` to `SMS4` have no hypothesis beyond continuity. `SMS5` and `SMS6` hold FROM the two
mean-square hypotheses of root 1066, the oscillations of the half box's pinned block, and the
mismatch of the pinned blocks under the full box's coarsest law. Against root 970's reduction
(sup-norm oscillation `K₀` of every cell's pinned block at every coarsest field, entering as
`65536 K₀`), the pinned block here need not be nearly constant: its oscillation at a link enters
weighted by `w`, and the comparison of the two laws carries the rest. THE ACTS AFTER IT, BY
NAME: the mismatch `m` of the pinned blocks (the shield of part (a) of the rung tool read between
the full box and the two half boxes, at the links away from the two time seams, and its seam
part); the oscillation of the half box's pinned block at one coarse link; acts (i) and (ii) of
root 1066. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D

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
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

noncomputable section

/-! ## Section 1 (`SMS1`). The second half of the split weight -/

/-- **`SMS1` (`gibbs_splitWeight_snd`).** Under `splitWeight W_h`, the Gibbs expectation of a
    second-block observable `g₀ ∘ halfProj1` equals `Measure.gibbs (probHaar G) W_h g₀`. -/
theorem gibbs_splitWeight_snd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L]
    {W_h : (Link4D (boxHalf4D L) → G) → ℝ} {m M : ℝ} (hW : Aperanton.Measure.Weight W_h m M)
    {g₀ : (Link4D (boxHalf4D L) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    Aperanton.Measure.gibbs (probHaar G) (splitWeight W_h) (fun V ↦ g₀ (halfProj1 G L V)) =
      Aperanton.Measure.gibbs (probHaar G) W_h g₀ := by
  have _ := hg₀
  have hmp := measurePreserving_splitConfigEquiv G L
  have hZpos : 0 < ∫ U, W_h U ∂(Aperanton.Measure.conf (probHaar G)) :=
    Aperanton.Measure.integral_W_pos hW
  let F₁ : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦ W_h U * g₀ U
  have hnum : (∫ V, splitWeight W_h V * g₀ (halfProj1 G L V)
        ∂(Aperanton.Measure.conf (probHaar G))) =
      (∫ U, W_h U ∂(Aperanton.Measure.conf (probHaar G))) *
        ∫ U, F₁ U ∂(Aperanton.Measure.conf (probHaar G)) := by
    rw [← hmp.integral_comp' (fun V ↦ splitWeight W_h V * g₀ (halfProj1 G L V))]
    have heq : (fun p : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ↦
        splitWeight W_h (splitConfigEquiv G L p) *
          g₀ (halfProj1 G L (splitConfigEquiv G L p))) =
        fun p ↦ W_h p.1 * F₁ p.2 := by
      funext p
      dsimp [F₁]
      unfold splitWeight halfProj0 halfProj1
      rw [MeasurableEquiv.symm_apply_apply]
      ring
    rw [heq]
    exact MeasureTheory.integral_prod_mul (μ := Aperanton.Measure.conf (probHaar G))
      (ν := Aperanton.Measure.conf (probHaar G)) W_h F₁
  have hden : (∫ V, splitWeight W_h V ∂(Aperanton.Measure.conf (probHaar G))) =
      (∫ U, W_h U ∂(Aperanton.Measure.conf (probHaar G))) *
        ∫ U, W_h U ∂(Aperanton.Measure.conf (probHaar G)) := by
    rw [← hmp.integral_comp' (splitWeight W_h)]
    have heq : (fun p : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ↦
        splitWeight W_h (splitConfigEquiv G L p)) =
        fun p ↦ W_h p.1 * W_h p.2 := by
      funext p
      unfold splitWeight halfProj0 halfProj1
      rw [MeasurableEquiv.symm_apply_apply]
    rw [heq]
    exact MeasureTheory.integral_prod_mul (μ := Aperanton.Measure.conf (probHaar G))
      (ν := Aperanton.Measure.conf (probHaar G)) W_h W_h
  unfold Aperanton.Measure.gibbs
  rw [hnum, hden, mul_div_mul_left _ _ hZpos.ne']

/-- **`SMS1` (`obs_comp_halfProj1`).** An observable of the half box read on the second half of
    the full box is an observable of the full box with the same bound. -/
theorem obs_comp_halfProj1 (G : Type*) [MeasurableSpace G] (L_c : ℕ) [NeZero L_c]
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K) :
    Aperanton.Measure.Obs (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj1 G L_c V)) K := by
  have hm1 : Measurable (halfProj1 G L_c) :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (embedSite1 L_c e.1, e.2)
  exact ⟨hg₀.meas.comp hm1, fun V ↦ hg₀.bd (halfProj1 G L_c V)⟩

/-! ## Section 2 (`SMS2`). Root 1066's comparison on the second half -/

/-- **`SMS2` (`abs_gibbs_ladder_half_sub_full_le_meanSquare_snd`).** `LMS6` on the second half
    of the full box, FROM the same two mean-square hypotheses. -/
theorem abs_gibbs_ladder_half_sub_full_le_meanSquare_snd (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) (hC0 : ∀ ℓ ℓ', 0 ≤ C ℓ ℓ')
    (hC : KernelRatioCovBoundMS G s aSeq β₀ L_c r C) (w : Link4D (boxFull4D L_c) → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα1 : α < 1) (hrow : ∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (b : Link4D (boxFull4D L_c) → ℝ) (hb : FibreMeanMatchMS G s aSeq β₀ L_c r b)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    (d : Link4D (boxFull4D L_c) → ℝ)
    (hfd : Aperanton.Measure.OscBound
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
    (fun lam _ ↦ Aperanton.Measure.msOscBound_of_oscBound
      (Aperanton.Measure.weight_tiltW hWf (Aperanton.Measure.obs_log_ratio hWf hWs) lam) hobs
      d hfd)
    b hb B hB0 hbB

/-! ## Section 3 (`SMS3`). Wilson's mean as the coarsest Gibbs mean of the pinned block -/

/-- **`SMS3` (`ymExpect4D_eq_gibbs_pinnedBlock`).** Wilson's mean of a continuous function of
    the finest field is the Gibbs mean of its pinned block under the ladder's coarsest weight. -/
theorem ymExpect4D_eq_gibbs_pinnedBlock (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) :
    ymExpect4D G s β (scaleBox4D r Nc) φ =
      Aperanton.Measure.gibbs (probHaar G) (iterStapledBoltzmann4D G s aSeq β Nc r)
        (pinnedBlock s aSeq β Nc r φ) := by
  rw [ymExpect4D_eq_coarse_integral_pinnedBlock hs aSeq β Nc r hφ]
  unfold Aperanton.Measure.gibbs
  have hden : wilsonPartition4D G s β (scaleBox4D r Nc) =
      ∫ V, iterStapledBoltzmann4D G s aSeq β Nc r V ∂(Aperanton.Measure.conf (probHaar G)) := by
    unfold wilsonPartition4D iterStapledBoltzmann4D
    exact (integral_iterStapledWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β)).symm
  rw [hden]
  rfl

/-! ## Section 4 (`SMS4`). The pinned block is continuous in the coarsest field -/

/-- **`SMS4` (`continuous_pinnedBlock`).** The pinned block of a continuous function of the
    finest field is a continuous function of the coarsest field. -/
theorem continuous_pinnedBlock (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) :
    Continuous (pinnedBlock s aSeq β Nc r φ) := by
  unfold pinnedBlock
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hB := continuous_iterTrajBoltzmann_joint G hs aSeq β Nc r
  have hH : Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      φ (trajTopConfig p.1 p.2)) := hφ.comp (continuous_trajTopConfig_joint G Nc r)
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := trajHaar4D G Nc r)
    (f := fun (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω * φ (trajTopConfig V ω))
    (hB.mul hH) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  have hden_eq : iterTrajPartition G s aSeq β Nc r = iterStapledBoltzmann4D G s aSeq β Nc r :=
    funext (iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r)
  have hden_c : Continuous (iterTrajPartition G s aSeq β Nc r) := by
    rw [hden_eq]
    exact continuous_iterStapledWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β)
  exact hnum_s.div hden_c fun V ↦ by
    rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r V]
    exact (iterStapledWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β)
      (fun _ ↦ Real.exp_pos _) V).ne'

/-! ## Section 5 (`SMS5`). The weld: the slope from the comparison and the mismatch -/

/-- Wilson's mean of the plaquette sum on two boxes that are equal. -/
private lemma ymExpect4D_plaqSum_congr_box_sms {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂)
    (s : G → ℝ) (β : ℝ) :
    ymExpect4D G s β N₂ (plaqSum s) = ymExpect4D G s β N₁ (plaqSum s) := by
  subst h
  rfl

/-- **`SMS5` (`abs_defectSlope_le_of_meanSquare`).** THE WELD. On the side `2 ^ (r + 1) L_c`,
    FROM root 1066's two mean-square hypotheses (`KernelRatioCovBoundMS C` with rows at most
    `α < 1` in the weights `w`, `FibreMeanMatchMS b` with `b ≤ B w`), the oscillations `d₀`, `d₁`
    of the half box's pinned block of the plaquette sum read on the two halves of the full base
    box, and a bound `m` of the mismatch `E_f[P ∘ π₀] + E_f[P ∘ π₁] - E_f[P_f]` of the pinned
    blocks under the full box's coarsest law: the slope of the swap defect is at most
    `B (Σ w d₀) / (1 - α) + B (Σ w d₁) / (1 - α) + m` in absolute value. -/
theorem abs_defectSlope_le_of_meanSquare (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) (hC0 : ∀ ℓ ℓ', 0 ≤ C ℓ ℓ')
    (hC : KernelRatioCovBoundMS G s aSeq β₀ L_c r C) (w : Link4D (boxFull4D L_c) → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα1 : α < 1) (hrow : ∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (b : Link4D (boxFull4D L_c) → ℝ) (hb : FibreMeanMatchMS G s aSeq β₀ L_c r b)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ ℓ, b ℓ ≤ B * w ℓ)
    (d₀ d₁ : Link4D (boxFull4D L_c) → ℝ)
    (hd₀ : Aperanton.Measure.OscBound (fun V : Link4D (boxFull4D L_c) → G ↦
      pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V)) d₀)
    (hd₁ : Aperanton.Measure.OscBound (fun V : Link4D (boxFull4D L_c) → G ↦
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
  have hL : 0 < 2 ^ (r + 1) * L_c := Nat.mul_pos (pow_pos two_pos _) (NeZero.pos L_c)
  have : NeZero (2 ^ (r + 1) * L_c) := ⟨hL.ne'⟩
  have hH : meanActionHalf s β₀ (2 ^ (r + 1) * L_c) =
      Aperanton.Measure.gibbs (probHaar G)
        (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
        (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) := by
    rw [meanActionHalf_of_pos s β₀ hL, ← ymExpect4D_eq_gibbs_pinnedBlock G hs aSeq β₀
      (boxHalf4D L_c) (r + 1) (continuous_plaqSum hs)]
    exact ymExpect4D_plaqSum_congr_box_sms (scaleBox4D_boxHalf4D (r + 1) L_c) s β₀
  have hF : meanActionFull s β₀ (2 ^ (r + 1) * L_c) =
      Aperanton.Measure.gibbs (probHaar G)
        (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
        (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s)) := by
    rw [meanActionFull_of_pos s β₀ hL, ← ymExpect4D_eq_gibbs_pinnedBlock G hs aSeq β₀
      (boxFull4D L_c) (r + 1) (continuous_plaqSum hs)]
    exact ymExpect4D_plaqSum_congr_box_sms (scaleBox4D_boxFull4D (r + 1) L_c) s β₀
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  have h0 := abs_gibbs_ladder_half_sub_full_le_meanSquare G hs aSeq β₀ L_c r C hC0 hC w hw hα1
    hrow b hb hK d₀ hd₀ B hB0 hbB
  have h1 := abs_gibbs_ladder_half_sub_full_le_meanSquare_snd G hs aSeq β₀ L_c r C hC0 hC w hw
    hα1 hrow b hb hK d₁ hd₁ B hB0 hbB
  unfold defectSlope
  rw [hH, hF]
  have e0 := abs_le.mp h0
  have e1 := abs_le.mp h1
  have em := abs_le.mp hmis
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, em.1, em.2]

/-! ## Section 6 (`SMS6`). The walk -/

section Walk

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`SMS6` (`unboundedCold_of_meanSquare_linear`).** THE WALK. For a compact connected simple
    Lie group: FROM the hypotheses of `SMS5` at the side `2 ^ k (2 L_c)` (depth `k + 1` from the
    base side `L_c`) at the coupling of every point of the sublevel of that side, with the bound
    of `SMS5` at most `c (k + 1)`, `c > 0`: unbounded cold. -/
theorem unboundedCold_of_meanSquare_linear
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
        Aperanton.Measure.OscBound (fun V : Link4D (boxFull4D L_c) → G ↦
          pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
            (plaqSum L.carrier.wilsonPlaq) (halfProj0 G L_c V)) d₀ ∧
        Aperanton.Measure.OscBound (fun V : Link4D (boxFull4D L_c) → G ↦
          pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
            (plaqSum L.carrier.wilsonPlaq) (halfProj1 G L_c V)) d₁ ∧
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
  have h := abs_defectSlope_le_of_meanSquare G L.carrier.continuous_wilsonPlaq aSeq β L_c k C
    hC0 hC w hw hα1 hrow b hb B hB0 hbB d₀ d₁ hd₀ hd₁ hmis
  have hside : 2 ^ k * (2 * L_c) = 2 ^ (k + 1) * L_c := by ring
  rw [hside]
  exact (le_abs_self _).trans (h.trans hsum)

end Walk

end

end Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
