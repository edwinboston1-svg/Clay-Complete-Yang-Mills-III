/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D

/-!
# The slope of the swap defect from the ladder's variance of the level-1 block
(`Aperanton.SlopeFromTheLadderVarianceOfTheLevelOneBlock4D`, `LVB1` to `LVB4`)

Root 1093 bounds the change of the pinned block under one coarsest link, at a coarsest field
`V`, by `((exp (4 |a| b) - 1) / 2)` times the standard deviation, under the ladder's law at
`V`, of the level-1 block. Root 1094 asks hypothesis (c) of the slope theorem as root mean
square deviations under the weights of the seam segment. This module joins the two: hypothesis
(c) is replaced by a second moment of the ladder, taken on average over the base law.

## What it binds

Root 1093's `abs_pinnedBlock_update_sub_le_of_trajVar_levelBlock`, `trajVar`, `levelBlock`;
root 1094's `sqrt_msDev_le_of_update_le_obs`, `abs_defectSlope_le_of_meanSquareOsc` and the two
statements of no deviation across the halves; `splitLinkEquiv`, `halfProj0`, `halfProj1` and
the four update identities of the two halves; root 1066's `seamSegment`, `exists_obs_seamLog`.

## What it proves

1. **`LVB1` (`halfWeight0`, `halfWeight1`, `sum_mul_halfWeight0`, `sum_mul_halfWeight1`).** The
   function on the links of the full base box that is `δ` on the links of one half and `0` on
   the other; a weighted sum against it is `δ` times the sum of the weights over that half.
2. **`LVB2` (`msOscBound_comp_halfProj0_of_update_le`, `…halfProj1…`).** Under any weight of
   the full base box: FROM a bound `D₀ V_h` of the change of a half-box observable `g₀` under
   every update of one link at `V_h`, with `D₀` an observable whose root mean square, read on
   one half, is at most `δ`: the reading of `g₀` on that half has root mean square deviations
   at most `δ` at the links of that half and `0` at the links of the other.
3. **`LVB3` (`msOscBound_pinnedBlock_comp_halfProj0_of_ladderVariance`, `…halfProj1…`).** The
   same for the pinned block of a continuous `φ`, with `D₀` any observable above
   `((exp (4 |aSeq 0| b) - 1) / 2)` times the ladder's standard deviation of the level-1 block
   of `φ` at each coarsest field of the half box.
4. **`LVB4` (`abs_defectSlope_le_of_ladderVariance`).** THE SLOPE FROM THE LADDER'S VARIANCE.
   FROM root 1066's two mean-square hypotheses (a), (b), an observable `D₀` above
   `((exp (4 |aSeq 0| b) - 1) / 2)` times the ladder's standard deviation of the level-1 block
   of the plaquette sum, bounds `δ₀`, `δ₁` of its root mean squares read on the two halves
   under every weight of the seam segment, and a bound `m` of the mismatch (d):
   `|slope| ≤ B (Σ_{half 0} w) δ₀ / (1 - α) + B (Σ_{half 1} w) δ₁ / (1 - α) + m`.

## Its strength

`LVB1`, `LVB2`, `LVB3` take no hypothesis beyond continuity and the bound of the plaquette
function. `LVB4` takes (a), (b), the two root mean squares and (d). With `D₀` a constant it
contains root 1093's `PBC5` composed with root 1078's slope theorem. The count read from root
961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SlopeFromTheLadderVarianceOfTheLevelOneBlock4D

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

noncomputable section

/-! ## Section 1 (`LVB1`). A number on the links of one half -/

/-- **`LVB1` (`halfWeight0`).** `δ` on the links of the first half of the full base box, `0` on
    the links of the second. -/
def halfWeight0 (L_c : ℕ) [NeZero L_c] (δ : ℝ) (ℓ : Link4D (boxFull4D L_c)) : ℝ :=
  Sum.elim (fun _ : Link4D (boxHalf4D L_c) ↦ δ) (fun _ : Link4D (boxHalf4D L_c) ↦ 0)
    ((splitLinkEquiv L_c).symm ℓ)

/-- **`LVB1` (`halfWeight1`).** `δ` on the links of the second half, `0` on the first. -/
def halfWeight1 (L_c : ℕ) [NeZero L_c] (δ : ℝ) (ℓ : Link4D (boxFull4D L_c)) : ℝ :=
  Sum.elim (fun _ : Link4D (boxHalf4D L_c) ↦ 0) (fun _ : Link4D (boxHalf4D L_c) ↦ δ)
    ((splitLinkEquiv L_c).symm ℓ)

theorem splitLinkEquiv_symm_embed0 (L_c : ℕ) [NeZero L_c] (e : Link4D (boxHalf4D L_c)) :
    (splitLinkEquiv L_c).symm (embedSite0 L_c e.1, e.2) = Sum.inl e :=
  (Equiv.symm_apply_eq (splitLinkEquiv L_c)).mpr (splitLinkEquiv_inl L_c e).symm

theorem splitLinkEquiv_symm_embed1 (L_c : ℕ) [NeZero L_c] (e : Link4D (boxHalf4D L_c)) :
    (splitLinkEquiv L_c).symm (embedSite1 L_c e.1, e.2) = Sum.inr e :=
  (Equiv.symm_apply_eq (splitLinkEquiv L_c)).mpr (splitLinkEquiv_inr L_c e).symm

theorem halfWeight0_embed0 (L_c : ℕ) [NeZero L_c] (δ : ℝ) (e : Link4D (boxHalf4D L_c)) :
    halfWeight0 L_c δ (embedSite0 L_c e.1, e.2) = δ := by
  simp only [halfWeight0, splitLinkEquiv_symm_embed0, Sum.elim_inl]

theorem halfWeight0_embed1 (L_c : ℕ) [NeZero L_c] (δ : ℝ) (e : Link4D (boxHalf4D L_c)) :
    halfWeight0 L_c δ (embedSite1 L_c e.1, e.2) = 0 := by
  simp only [halfWeight0, splitLinkEquiv_symm_embed1, Sum.elim_inr]

theorem halfWeight1_embed0 (L_c : ℕ) [NeZero L_c] (δ : ℝ) (e : Link4D (boxHalf4D L_c)) :
    halfWeight1 L_c δ (embedSite0 L_c e.1, e.2) = 0 := by
  simp only [halfWeight1, splitLinkEquiv_symm_embed0, Sum.elim_inl]

theorem halfWeight1_embed1 (L_c : ℕ) [NeZero L_c] (δ : ℝ) (e : Link4D (boxHalf4D L_c)) :
    halfWeight1 L_c δ (embedSite1 L_c e.1, e.2) = δ := by
  simp only [halfWeight1, splitLinkEquiv_symm_embed1, Sum.elim_inr]

/-- **`LVB1` (`sum_mul_halfWeight0`).** A weighted sum against `halfWeight0 δ` is `δ` times the
    sum of the weights over the links of the first half. -/
theorem sum_mul_halfWeight0 (L_c : ℕ) [NeZero L_c] (w : Link4D (boxFull4D L_c) → ℝ) (δ : ℝ) :
    ∑ ℓ, w ℓ * halfWeight0 L_c δ ℓ =
      (∑ e : Link4D (boxHalf4D L_c), w (embedSite0 L_c e.1, e.2)) * δ := by
  calc ∑ ℓ, w ℓ * halfWeight0 L_c δ ℓ
      = ∑ x : Link4D (boxHalf4D L_c) ⊕ Link4D (boxHalf4D L_c),
          w (splitLinkEquiv L_c x) * halfWeight0 L_c δ (splitLinkEquiv L_c x) :=
        (Equiv.sum_comp (splitLinkEquiv L_c) (fun ℓ ↦ w ℓ * halfWeight0 L_c δ ℓ)).symm
    _ = (∑ e : Link4D (boxHalf4D L_c), w (embedSite0 L_c e.1, e.2)) * δ := by
        rw [Fintype.sum_sum_type]
        simp only [splitLinkEquiv_inl, splitLinkEquiv_inr, halfWeight0_embed0,
          halfWeight0_embed1, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul]

/-- **`LVB1` (`sum_mul_halfWeight1`).** The same on the second half. -/
theorem sum_mul_halfWeight1 (L_c : ℕ) [NeZero L_c] (w : Link4D (boxFull4D L_c) → ℝ) (δ : ℝ) :
    ∑ ℓ, w ℓ * halfWeight1 L_c δ ℓ =
      (∑ e : Link4D (boxHalf4D L_c), w (embedSite1 L_c e.1, e.2)) * δ := by
  calc ∑ ℓ, w ℓ * halfWeight1 L_c δ ℓ
      = ∑ x : Link4D (boxHalf4D L_c) ⊕ Link4D (boxHalf4D L_c),
          w (splitLinkEquiv L_c x) * halfWeight1 L_c δ (splitLinkEquiv L_c x) :=
        (Equiv.sum_comp (splitLinkEquiv L_c) (fun ℓ ↦ w ℓ * halfWeight1 L_c δ ℓ)).symm
    _ = (∑ e : Link4D (boxHalf4D L_c), w (embedSite1 L_c e.1, e.2)) * δ := by
        rw [Fintype.sum_sum_type]
        simp only [splitLinkEquiv_inl, splitLinkEquiv_inr, halfWeight1_embed0,
          halfWeight1_embed1, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_mul]

/-! ## Section 2 (`LVB2`). The reading on one half, from a bound of the change at a field -/

/-- **`LVB2` (`msOscBound_comp_halfProj0_of_update_le`).** Under any weight of the full base
    box: FROM a bound `D₀ V_h` of the change of `g₀` under every update of one link at `V_h`,
    `D₀` an observable with root mean square at most `δ` when read on the first half: the
    reading of `g₀` on the first half has root mean square deviations at most `δ` at the links
    of the first half and `0` at the links of the second. -/
theorem msOscBound_comp_halfProj0_of_update_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L_c : ℕ)
    [NeZero L_c] {Wt : (Link4D (boxFull4D L_c) → G) → ℝ} {m M : ℝ}
    (hWt : Aperanton.Measure.Weight Wt m M)
    {g₀ D₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K KD : ℝ}
    (hg₀ : Aperanton.Measure.Obs g₀ K) (hD₀ : Aperanton.Measure.Obs D₀ KD)
    (hupd : ∀ (V_h : Link4D (boxHalf4D L_c) → G) (e : Link4D (boxHalf4D L_c)) (g : G),
      |g₀ (Function.update V_h e g) - g₀ V_h| ≤ D₀ V_h)
    {δ : ℝ}
    (hδ : Real.sqrt (Aperanton.Measure.gibbs (probHaar G) Wt
      (fun V ↦ D₀ (halfProj0 G L_c V) ^ 2)) ≤ δ) :
    Aperanton.Measure.MSOscBound (probHaar G) Wt
      (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj0 G L_c V)) (halfWeight0 L_c δ) := by
  intro t
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L_c).surjective t
  rcases x with e | e
  · rw [splitLinkEquiv_inl, halfWeight0_embed0]
    refine le_trans ?_ hδ
    refine Aperanton.Measure.sqrt_msDev_le_of_update_le_obs hWt _
      (obs_comp_halfProj0 G L_c hg₀) (obs_comp_halfProj0 G L_c hD₀) fun V g ↦ ?_
    rw [halfProj0_update_embed0]
    exact hupd (halfProj0 G L_c V) e g
  · rw [splitLinkEquiv_inr, halfWeight0_embed1]
    exact sqrt_msDev_comp_halfProj0_embed1_le_zero G L_c hWt hg₀ e

/-- **`LVB2` (`msOscBound_comp_halfProj1_of_update_le`).** The same on the second half. -/
theorem msOscBound_comp_halfProj1_of_update_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L_c : ℕ)
    [NeZero L_c] {Wt : (Link4D (boxFull4D L_c) → G) → ℝ} {m M : ℝ}
    (hWt : Aperanton.Measure.Weight Wt m M)
    {g₀ D₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K KD : ℝ}
    (hg₀ : Aperanton.Measure.Obs g₀ K) (hD₀ : Aperanton.Measure.Obs D₀ KD)
    (hupd : ∀ (V_h : Link4D (boxHalf4D L_c) → G) (e : Link4D (boxHalf4D L_c)) (g : G),
      |g₀ (Function.update V_h e g) - g₀ V_h| ≤ D₀ V_h)
    {δ : ℝ}
    (hδ : Real.sqrt (Aperanton.Measure.gibbs (probHaar G) Wt
      (fun V ↦ D₀ (halfProj1 G L_c V) ^ 2)) ≤ δ) :
    Aperanton.Measure.MSOscBound (probHaar G) Wt
      (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj1 G L_c V)) (halfWeight1 L_c δ) := by
  intro t
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L_c).surjective t
  rcases x with e | e
  · rw [splitLinkEquiv_inl, halfWeight1_embed0]
    exact sqrt_msDev_comp_halfProj1_embed0_le_zero G L_c hWt hg₀ e
  · rw [splitLinkEquiv_inr, halfWeight1_embed1]
    refine le_trans ?_ hδ
    refine Aperanton.Measure.sqrt_msDev_le_of_update_le_obs hWt _
      (obs_comp_halfProj1 G L_c hg₀) (obs_comp_halfProj1 G L_c hD₀) fun V g ↦ ?_
    rw [halfProj1_update_embed1]
    exact hupd (halfProj1 G L_c V) e g

/-! ## Section 3 (`LVB3`). The pinned block, from the ladder's variance of the level-1 block -/

/-- **`LVB3` (`msOscBound_pinnedBlock_comp_halfProj0_of_ladderVariance`).** For `|s| ≤ b`, under
    any weight of the full base box: FROM an observable `D₀` above
    `((exp (4 |aSeq 0| b) - 1) / 2)` times the ladder's standard deviation of the level-1 block
    of `φ` at each coarsest field of the half box, with root mean square at most `δ` when read
    on the first half: the pinned block of `φ` read on the first half has root mean square
    deviations at most `δ` at the links of the first half and `0` at the links of the
    second. -/
theorem msOscBound_pinnedBlock_comp_halfProj0_of_ladderVariance (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ) {φ : (Link4D (scaleBox4D (r + 1) (boxHalf4D L_c)) → G) → ℝ}
    (hφ : Continuous φ) {Wt : (Link4D (boxFull4D L_c) → G) → ℝ} {m M : ℝ}
    (hWt : Aperanton.Measure.Weight Wt m M)
    {D₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {KD : ℝ} (hD₀ : Aperanton.Measure.Obs D₀ KD)
    (hvar : ∀ V_h : Link4D (boxHalf4D L_c) → G,
      (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 *
        Real.sqrt (trajVar G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h
          (levelBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) 1 φ V_h)) ≤ D₀ V_h)
    {δ : ℝ}
    (hδ : Real.sqrt (Aperanton.Measure.gibbs (probHaar G) Wt
      (fun V ↦ D₀ (halfProj0 G L_c V) ^ 2)) ≤ δ) :
    Aperanton.Measure.MSOscBound (probHaar G) Wt
      (fun V : Link4D (boxFull4D L_c) → G ↦
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) φ (halfProj0 G L_c V))
      (halfWeight0 L_c δ) := by
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1) hφ)
  exact msOscBound_comp_halfProj0_of_update_le G L_c hWt hK hD₀
    (fun V_h e g ↦ (abs_pinnedBlock_update_sub_le_of_trajVar_levelBlock hs hb aSeq β₀
      (boxHalf4D L_c) (r + 1) (Nat.succ_pos r) hφ V_h e g).trans (hvar V_h)) hδ

/-- **`LVB3` (`msOscBound_pinnedBlock_comp_halfProj1_of_ladderVariance`).** The same on the
    second half. -/
theorem msOscBound_pinnedBlock_comp_halfProj1_of_ladderVariance (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ)
    [NeZero L_c] (r : ℕ) {φ : (Link4D (scaleBox4D (r + 1) (boxHalf4D L_c)) → G) → ℝ}
    (hφ : Continuous φ) {Wt : (Link4D (boxFull4D L_c) → G) → ℝ} {m M : ℝ}
    (hWt : Aperanton.Measure.Weight Wt m M)
    {D₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {KD : ℝ} (hD₀ : Aperanton.Measure.Obs D₀ KD)
    (hvar : ∀ V_h : Link4D (boxHalf4D L_c) → G,
      (Real.exp (4 * (|aSeq 0| * b)) - 1) / 2 *
        Real.sqrt (trajVar G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h
          (levelBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) 1 φ V_h)) ≤ D₀ V_h)
    {δ : ℝ}
    (hδ : Real.sqrt (Aperanton.Measure.gibbs (probHaar G) Wt
      (fun V ↦ D₀ (halfProj1 G L_c V) ^ 2)) ≤ δ) :
    Aperanton.Measure.MSOscBound (probHaar G) Wt
      (fun V : Link4D (boxFull4D L_c) → G ↦
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) φ (halfProj1 G L_c V))
      (halfWeight1 L_c δ) := by
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1) hφ)
  exact msOscBound_comp_halfProj1_of_update_le G L_c hWt hK hD₀
    (fun V_h e g ↦ (abs_pinnedBlock_update_sub_le_of_trajVar_levelBlock hs hb aSeq β₀
      (boxHalf4D L_c) (r + 1) (Nat.succ_pos r) hφ V_h e g).trans (hvar V_h)) hδ

/-! ## Section 4 (`LVB4`). The slope from the ladder's variance -/

/-- **`LVB4` (`abs_defectSlope_le_of_ladderVariance`).** THE SLOPE FROM THE LADDER'S VARIANCE OF
    THE LEVEL-1 BLOCK. For `|s| ≤ bs`, on the side `2 ^ (r + 1) L_c`: FROM root 1066's two
    mean-square hypotheses, an observable `D₀` above `((exp (4 |aSeq 0| bs) - 1) / 2)` times the
    ladder's standard deviation of the level-1 block of the plaquette sum at each coarsest
    field of the half box, bounds `δ₀`, `δ₁` of the root mean squares of `D₀` read on the two
    halves under every weight of the seam segment, and a bound `m` of the mismatch:
    `|slope| ≤ B (Σ_{half 0} w) δ₀ / (1 - α) + B (Σ_{half 1} w) δ₁ / (1 - α) + m`. -/
theorem abs_defectSlope_le_of_ladderVariance (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {bs : ℝ}
    (hbs : ∀ g, |s g| ≤ bs) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (C : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ) (hC0 : ∀ ℓ ℓ', 0 ≤ C ℓ ℓ')
    (hC : KernelRatioCovBoundMS G s aSeq β₀ L_c r C) (w : Link4D (boxFull4D L_c) → ℝ)
    (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα1 : α < 1) (hrow : ∀ ℓ, ∑ ℓ', C ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    (b : Link4D (boxFull4D L_c) → ℝ) (hb : FibreMeanMatchMS G s aSeq β₀ L_c r b)
    (B : ℝ) (hB0 : 0 ≤ B) (hbB : ∀ ℓ, b ℓ ≤ B * w ℓ)
    {D₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {KD : ℝ} (hD₀ : Aperanton.Measure.Obs D₀ KD)
    (hvar : ∀ V_h : Link4D (boxHalf4D L_c) → G,
      (Real.exp (4 * (|aSeq 0| * bs)) - 1) / 2 *
        Real.sqrt (trajVar G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h
          (levelBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) 1 (plaqSum s) V_h)) ≤ D₀ V_h)
    {δ₀ δ₁ : ℝ}
    (hδ₀ : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (Aperanton.Measure.gibbs (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V ↦ D₀ (halfProj0 G L_c V) ^ 2)) ≤ δ₀)
    (hδ₁ : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (Aperanton.Measure.gibbs (probHaar G) (seamSegment G s aSeq β₀ L_c r lam)
        (fun V ↦ D₀ (halfProj1 G L_c V) ^ 2)) ≤ δ₁)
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
      B * ((∑ e : Link4D (boxHalf4D L_c), w (embedSite0 L_c e.1, e.2)) * δ₀) / (1 - α) +
        B * ((∑ e : Link4D (boxHalf4D L_c), w (embedSite1 L_c e.1, e.2)) * δ₁) / (1 - α) +
        m := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨K, hK⟩ := exists_obs_seamLog G hs aSeq β₀ L_c r
  have hWt : ∀ lam : ℝ, Aperanton.Measure.Weight (seamSegment G s aSeq β₀ L_c r lam)
      (mf * Real.exp (-(|lam| * K))) (Mf * Real.exp (|lam| * K)) :=
    fun lam ↦ Aperanton.Measure.weight_tiltW hWf hK lam
  have hφ := continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs
  have h := abs_defectSlope_le_of_meanSquareOsc G hs aSeq β₀ L_c r C hC0 hC w hw hα1 hrow b
    hb B hB0 hbB (halfWeight0 L_c δ₀) (halfWeight1 L_c δ₁)
    (fun lam hlam ↦ msOscBound_pinnedBlock_comp_halfProj0_of_ladderVariance G hs hbs aSeq β₀
      L_c r hφ (hWt lam) hD₀ hvar (hδ₀ lam hlam))
    (fun lam hlam ↦ msOscBound_pinnedBlock_comp_halfProj1_of_ladderVariance G hs hbs aSeq β₀
      L_c r hφ (hWt lam) hD₀ hvar (hδ₁ lam hlam))
    hmis
  rw [sum_mul_halfWeight0, sum_mul_halfWeight1] at h
  exact h

end

end Aperanton.SlopeFromTheLadderVarianceOfTheLevelOneBlock4D
