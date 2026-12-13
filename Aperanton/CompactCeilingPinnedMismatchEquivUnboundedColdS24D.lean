/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# The pinned mismatch below a ceiling of the coupling, and one cold box (S2)

## What it binds

The pinned block `pinnedBlock` of the plaquette sum on the half box and on the full box at the top
of the ladders with a soft tail and a top window (`softTailTopWindowSeq`, root 1019), the swap
defect `swapDefect4D`, the last cold coupling `lastColdOf`, the statement `UnboundedCold`, the
compact-ceiling form of (UNB) (root 701) and the one-cold-box statement of S2
(`uvTwoLoopEntranceThreshold`, `dyadicLastColdSchedule`, `CompactWindowColdGainHyp`).

## What it proves

* `CCM1` (`CompactCeilingSoftTailPinnedMismatchHyp`). THE MISMATCH STATEMENT BELOW A CEILING. For
  every ceiling `B > 0` of the coupling there are a base side `M_b`, a depth `J_band` of the top
  window, a base sharpness `a_bot` and a constant `ρ ≥ 0`, ALL ALLOWED TO DEPEND ON `B`, such that
  at every rung count `k` and every coupling `β ≤ B` of the sublevel of the side `2 ^ k * M_b`
  (at or above the last cold coupling, defect at most `1 / 75`) the mismatch of the pinned blocks
  of the plaquette sum between the half box and the full box is at most `ρ * (k + 1)`. Root
  1019's statement `SoftTailTopWindowPinnedMismatchHyp` asks ONE depth `J_band` and one `ρ` for
  every coupling; here the depth may grow with the ceiling.
* `CCM2` (`compactCeiling_of_softTailTopWindow_pinnedMismatch`). Root 1019's statement gives the
  statement below a ceiling (the same witnesses at every ceiling).
* `CCM3` (`unboundedCold_of_compactCeiling_softTailTopWindow_pinnedMismatch`). FROM THE STATEMENT
  BELOW A CEILING: (UNB). If (UNB) failed, the defect would be above `1 / 80` at every coupling
  at or above some `B₀` on every side; a coupling of a sublevel is at most the last cold coupling
  of the doubled side, which is below `B₀`; so the statement at the ceiling `max B₀ 1` is root
  1019's statement, and root 1019's weld gives (UNB).
* `CCM4` (`compactCeiling_softTailTopWindow_pinnedMismatch_of_unboundedCold`,
  `unboundedCold_iff_compactCeiling_softTailTopWindow_pinnedMismatch`). THE CONVERSE, AND THE
  EXACT STRENGTH: (UNB) gives the statement below a ceiling, so the two are EQUIVALENT. From
  (UNB) the last cold couplings of the sides `2 ^ k` pass `B + 1` at some `k₀`; above `k₀` no
  coupling at most `B` is in a sublevel; below `k₀` the mismatch is at most the slope of the
  defect plus the oscillation term of root 1019 (root 977), and the slope on a fixed side is
  bounded by the size of the two boxes.
* `CCM5` (`oneColdBox_S2_of_unboundedCold`,
  `oneColdBox_S2_of_compactCeiling_softTailTopWindow_pinnedMismatch`). FROM (UNB), and so from the
  statement below a ceiling: one cold box above the entrance threshold, the cold gain on the
  compact window, and a dyadic anchor (the one-cold-box statement of S2).

## How it meets the other roots

Root 1019 reduced S2 to `SoftTailTopWindowPinnedMismatchHyp`. The reading of 2026-12-10 (the
operator's paste, its Seam 4) asks the order of the quantifiers changed: the number of rungs of
the top window that carry the running stiffness down to the soft regime grows with the coupling,
so one depth for every coupling is more than the mechanism gives. `CCM3` shows that the weld to
(UNB) and to S2 holds with the ceiling outside, and `CCM4` that the statement below a ceiling is
then exactly (UNB): what is asked of the two-wall argument (a drop of the stiffness on every rung
of a compact band, then the soft tail) is this statement at each ceiling, with a depth of its own.
The count read from root 961 stays seven: S2 is here in an equivalent form, with the depth free.

## Its strength

`CCM2` to `CCM5` take no hypothesis but the named statement or (UNB). The equivalence `CCM4` is
between two open statements: it fixes the form of the target and proves neither.

## The domain of the theorems

Every compact connected simple Lie group `(G, L)`; in `CCM5` every faithful carrier `F_sc`, every
base side `M₀ > 0` and every constant `C_rem`.
-/

set_option autoImplicit false

namespace Aperanton.CompactCeilingPinnedMismatchEquivUnboundedColdS24D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys Aperanton.UnboundedCold Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.SwapDefectEnlargement
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.OneRungMarkovStepAndKernelRatioContraction4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
open Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

/-! ## Section 1 (`CCM1`, `CCM2`). The mismatch statement below a ceiling of the coupling -/

/-- **`CCM1` (`CompactCeilingSoftTailPinnedMismatchHyp`).** THE PINNED MISMATCH BELOW A CEILING OF
    THE COUPLING: for every ceiling `B > 0` there are a base side, a depth of the top window, a
    base sharpness and a constant `ρ ≥ 0` (each may depend on `B`) such that on the sublevel of
    every side `2 ^ k * M_b`, at the couplings at most `B`, the mismatch of the pinned blocks of
    the plaquette sum between the half box and the full box, on ladders with a soft tail and a
    top window, is at most `ρ * (k + 1)`. -/
def CompactCeilingSoftTailPinnedMismatchHyp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ (M_b : ℕ) (_ : NeZero M_b) (J_band : ℕ) (a_bot : ℝ) (ρ : ℝ),
      0 ≤ ρ ∧
      ∀ (k : ℕ) (β : ℝ), β ≤ B →
        lastColdOf G L (2 ^ k * M_b) ≤ β →
        swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M_b) ≤ 1 / 75 →
        ∃ (a_top_h a_top_f : ℕ → ℝ)
          (V₀_h : Link4D (boxHalf4D M_b) → G) (V₀_f : Link4D (boxFull4D M_b) → G),
          |2 * pinnedBlock L.carrier.wilsonPlaq
                (softTailTopWindowSeq (L.repDim : ℝ) J_band a_bot a_top_h k)
                β (boxHalf4D M_b) k (plaqSum L.carrier.wilsonPlaq) V₀_h -
              pinnedBlock L.carrier.wilsonPlaq
                (softTailTopWindowSeq (L.repDim : ℝ) J_band a_bot a_top_f k)
                β (boxFull4D M_b) k (plaqSum L.carrier.wilsonPlaq) V₀_f| ≤
            ρ * ((k : ℝ) + 1)

/-- **`CCM2` (`compactCeiling_of_softTailTopWindow_pinnedMismatch`).** Root 1019's statement
    (one depth and one constant at every coupling) gives the statement below a ceiling. -/
theorem compactCeiling_of_softTailTopWindow_pinnedMismatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hmis : SoftTailTopWindowPinnedMismatchHyp G L) :
    CompactCeilingSoftTailPinnedMismatchHyp G L := by
  intro B _hB
  obtain ⟨M_b, hMb, J_band, a_bot, ρ, hρ, hreg⟩ := hmis
  exact ⟨M_b, hMb, J_band, a_bot, ρ, hρ, fun k β _ hβ hcold ↦ hreg k β hβ hcold⟩

/-! ## Section 2 (`CCM3`). From the statement below a ceiling: (UNB) -/

/-- **`CCM3` (`unboundedCold_of_compactCeiling_softTailTopWindow_pinnedMismatch`).** FROM THE
    PINNED MISMATCH BELOW A CEILING: (UNB). The depth of the top window, the base side and the
    constant may depend on the ceiling. -/
theorem unboundedCold_of_compactCeiling_softTailTopWindow_pinnedMismatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hmis : CompactCeilingSoftTailPinnedMismatchHyp G L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  by_contra hnot
  have hB := hnot
  unfold UnboundedCold at hB
  push Not at hB
  obtain ⟨B₀, hB₀⟩ := hB
  obtain ⟨M_b, hMb, J_band, a_bot, ρ, hρ, hreg⟩ :=
    hmis (max B₀ 1) (lt_of_lt_of_le one_pos (le_max_right B₀ 1))
  refine hnot (unboundedCold_of_softTailTopWindow_pinnedMismatch G L
    ⟨M_b, hMb, J_band, a_bot, ρ, hρ, fun k β hβ hcold ↦ ?_⟩)
  have hpos : 0 < 2 ^ k * M_b := Nat.mul_pos (pow_pos two_pos k) (NeZero.pos M_b)
  have hpos2 : 0 < 2 * (2 ^ k * M_b) := Nat.mul_pos two_pos hpos
  have hle : β ≤ max B₀ 1 := by
    by_contra hgt
    have hB₀β : B₀ ≤ β := (le_max_left B₀ 1).trans (not_le.mp hgt).le
    have h1 : β ≤ lastColdOf G L (2 * (2 ^ k * M_b)) :=
      sublevel_le_lastColdOf_double G L hpos hcold
    have h2 := hB₀ (lastColdOf G L (2 * (2 ^ k * M_b))) (hB₀β.trans h1)
      (2 * (2 ^ k * M_b)) hpos2
    have h3 : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 * (2 ^ k * M_b)))
        (2 * (2 ^ k * M_b)) ≤ 1 / 80 := lastColdOf_mem G L hpos2
    linarith
  exact hreg k β hle hβ hcold

/-! ## Section 3 (`CCM4`). The converse: the statement below a ceiling is (UNB) -/

private lemma abs_meanActionHalf_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g : G, |s g| ≤ b) (hb0 : 0 ≤ b) (β : ℝ) (N : ℕ) :
    |meanActionHalf s β N| ≤ (6 * ∏ μ : Fin 4, ((boxHalf4D N μ : ℕ) : ℝ)) * b := by
  unfold meanActionHalf
  split_ifs with hN
  · have : NeZero N := ⟨hN.ne'⟩
    exact abs_ymExpect4D_plaqSum_le hs hb β (boxHalf4D N)
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _)) hb0

private lemma abs_meanActionFull_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g : G, |s g| ≤ b) (hb0 : 0 ≤ b) (β : ℝ) (N : ℕ) :
    |meanActionFull s β N| ≤ (6 * ∏ μ : Fin 4, ((boxFull4D N μ : ℕ) : ℝ)) * b := by
  unfold meanActionFull
  split_ifs with hN
  · have : NeZero N := ⟨hN.ne'⟩
    exact abs_ymExpect4D_plaqSum_le hs hb β (boxFull4D N)
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _)) hb0

/-- The bound of the slope of the defect on a fixed side by the size of the two boxes. -/
private def slopeSizeBound (b : ℝ) (N : ℕ) : ℝ :=
  2 * ((6 * ∏ μ : Fin 4, ((boxHalf4D N μ : ℕ) : ℝ)) * b) +
    (6 * ∏ μ : Fin 4, ((boxFull4D N μ : ℕ) : ℝ)) * b

private lemma slopeSizeBound_nonneg {b : ℝ} (hb0 : 0 ≤ b) (N : ℕ) : 0 ≤ slopeSizeBound b N := by
  unfold slopeSizeBound
  have h1 : 0 ≤ (6 * ∏ μ : Fin 4, ((boxHalf4D N μ : ℕ) : ℝ)) * b :=
    mul_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _)) hb0
  have h2 : 0 ≤ (6 * ∏ μ : Fin 4, ((boxFull4D N μ : ℕ) : ℝ)) * b :=
    mul_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _)) hb0
  linarith

private lemma abs_defectSlope_le_slopeSizeBound {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g : G, |s g| ≤ b) (hb0 : 0 ≤ b) (β : ℝ) (N : ℕ) :
    |defectSlope s β N| ≤ slopeSizeBound b N := by
  unfold defectSlope slopeSizeBound
  have hh := abs_meanActionHalf_le hs hb hb0 β N
  have hf := abs_meanActionFull_le hs hb hb0 β N
  have h2 : |2 * meanActionHalf s β N| = 2 * |meanActionHalf s β N| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |2 * meanActionHalf s β N - meanActionFull s β N|
      ≤ |2 * meanActionHalf s β N| + |meanActionFull s β N| := abs_sub _ _
    _ ≤ 2 * ((6 * ∏ μ : Fin 4, ((boxHalf4D N μ : ℕ) : ℝ)) * b) +
          (6 * ∏ μ : Fin 4, ((boxFull4D N μ : ℕ) : ℝ)) * b := by
        rw [h2]
        linarith

/-- **`CCM4` (`compactCeiling_softTailTopWindow_pinnedMismatch_of_unboundedCold`).** THE CONVERSE:
    (UNB) gives the pinned mismatch below every ceiling, at the base side `1`, the depth `0` and
    the base sharpness `0`. -/
theorem compactCeiling_softTailTopWindow_pinnedMismatch_of_unboundedCold (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    CompactCeilingSoftTailPinnedMismatchHyp G L := by
  intro B _hB
  have hs := L.carrier.continuous_wilsonPlaq
  have hb : ∀ g : G, |L.carrier.wilsonPlaq g| ≤ (L.repDim : ℝ) := fun g ↦
    abs_charPlaq_le_dim G L.carrier.rep g
  have hd0 : (0 : ℝ) ≤ (L.repDim : ℝ) := Nat.cast_nonneg _
  have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * 1)) atTop atTop := by
    have h2_ge : ∀ k : ℕ, k ≤ 2 ^ k * 1 := fun k ↦
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ one_pos)
    exact ((unboundedCold_iff_tendsto_lastColdOf G L).mp hunb).comp
      (tendsto_atTop_mono h2_ge tendsto_id)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (B + 1))
  set K_h := softTailUniformOscBound (L.repDim : ℝ) 0 0 (boxHalf4D 1) with hK_h
  set K_f := softTailUniformOscBound (L.repDim : ℝ) 0 0 (boxFull4D 1) with hK_f
  set K₀ := max K_h K_f with hK₀
  have hK₀_nn : 0 ≤ K₀ := by
    have hKh_nn : 0 ≤ K_h := by
      rw [hK_h]
      unfold softTailUniformOscBound
      rw [max_eq_left hd0]
      have hV : 0 ≤ ∏ μ : Fin 4, ((boxHalf4D 1 μ : ℕ) : ℝ) :=
        Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _
      positivity
    exact hKh_nn.trans (le_max_left _ _)
  set C : ℕ → ℝ := fun k ↦
    slopeSizeBound (L.repDim : ℝ) (2 ^ k * 1) + ((1 : ℝ) + 1 / 2) * (2 * K₀) with hC
  have hC_nn : ∀ k, 0 ≤ C k := fun k ↦ by
    have h1 := slopeSizeBound_nonneg hd0 (2 ^ k * 1)
    have h2 : 0 ≤ ((1 : ℝ) + 1 / 2) * (2 * K₀) := by positivity
    rw [hC]
    dsimp only
    linarith
  refine ⟨1, inferInstance, 0, 0, ∑ j ∈ Finset.range k₀, C j,
    Finset.sum_nonneg fun j _ ↦ hC_nn j, fun k β hβB hβ _hcold ↦ ?_⟩
  by_cases hk : k₀ ≤ k
  · exfalso
    have h1 := hk₀ k hk
    linarith
  · have hk_lt : k < k₀ := not_le.mp hk
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
    obtain ⟨ι_h, hF_h, φ_h, hc_h, hs_h, hcard_h, ho_h⟩ :=
      baseCellsOsc_softTailTopWindow_unconditional hs hb 0 0 (fun _ ↦ 0) β (boxHalf4D 1) k
    obtain ⟨ι_f, hF_f, φ_f, hc_f, hs_f, hcard_f, ho_f⟩ :=
      baseCellsOsc_softTailTopWindow_unconditional hs hb 0 0 (fun _ ↦ 0) β (boxFull4D 1) k
    have hmis := abs_pinnedBlock_mismatch_le_abs_defectSlope_add_osc hs
      (softTailTopWindowSeq (L.repDim : ℝ) 0 0 (fun _ ↦ 0) k)
      (softTailTopWindowSeq (L.repDim : ℝ) 0 0 (fun _ ↦ 0) k) β (M_b := 1) k
      φ_h φ_f hc_h hc_f hs_h hs_f (K := K₀) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun c ↦ (ho_h c).mono (le_max_left _ _)) (fun c ↦ (ho_f c).mono (le_max_right _ _))
    have hslope := abs_defectSlope_le_slopeSizeBound hs hb hd0 β (2 ^ k * 1)
    have hcardh : (Fintype.card ι_h : ℝ) ≤ 1 := by exact_mod_cast hcard_h
    have hcardf : (Fintype.card ι_f : ℝ) ≤ 1 := by exact_mod_cast hcard_f
    have hcards : ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * (2 * K₀) ≤
        ((1 : ℝ) + 1 / 2) * (2 * K₀) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hCk : |defectSlope L.carrier.wilsonPlaq β (2 ^ k * 1)| +
        ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * (2 * K₀) ≤ C k := by
      rw [hC]
      dsimp only
      linarith
    have hsum : C k ≤ ∑ j ∈ Finset.range k₀, C j :=
      Finset.single_le_sum (fun j _ ↦ hC_nn j) (Finset.mem_range.mpr hk_lt)
    have hρ_nn : 0 ≤ ∑ j ∈ Finset.range k₀, C j := Finset.sum_nonneg fun j _ ↦ hC_nn j
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    calc |2 * pinnedBlock L.carrier.wilsonPlaq
              (softTailTopWindowSeq (L.repDim : ℝ) 0 0 (fun _ ↦ 0) k)
              β (boxHalf4D 1) k (plaqSum L.carrier.wilsonPlaq) (fun _ ↦ 1) -
            pinnedBlock L.carrier.wilsonPlaq
              (softTailTopWindowSeq (L.repDim : ℝ) 0 0 (fun _ ↦ 0) k)
              β (boxFull4D 1) k (plaqSum L.carrier.wilsonPlaq) (fun _ ↦ 1)|
        ≤ |defectSlope L.carrier.wilsonPlaq β (2 ^ k * 1)| +
            ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * (2 * K₀) := hmis
      _ ≤ C k := hCk
      _ ≤ ∑ j ∈ Finset.range k₀, C j := hsum
      _ = (∑ j ∈ Finset.range k₀, C j) * 1 := (mul_one _).symm
      _ ≤ (∑ j ∈ Finset.range k₀, C j) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hk1 hρ_nn

/-- **`CCM4` (`unboundedCold_iff_compactCeiling_softTailTopWindow_pinnedMismatch`).** THE EXACT
    STRENGTH: (UNB) holds if and only if the pinned mismatch is linear in the number of rungs
    below every ceiling of the coupling. -/
theorem unboundedCold_iff_compactCeiling_softTailTopWindow_pinnedMismatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      CompactCeilingSoftTailPinnedMismatchHyp G L :=
  ⟨compactCeiling_softTailTopWindow_pinnedMismatch_of_unboundedCold G L,
    unboundedCold_of_compactCeiling_softTailTopWindow_pinnedMismatch G L⟩

/-! ## Section 4 (`CCM5`). One cold box above the entrance threshold (S2) -/

/-- **`CCM5` (`oneColdBox_S2_of_unboundedCold`).** FROM (UNB): one cold box above the entrance
    threshold, the cold gain on the compact window, and a dyadic anchor. -/
theorem oneColdBox_S2_of_unboundedCold (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (C_rem : ℝ)
    (hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    (∃ N₁ : ℕ, 0 < N₁ ∧
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁) ∧
    CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim)
      (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem) ∧
    (∃ m_anchor : ℕ,
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤
        dyadicLastColdSchedule G L M₀ m_anchor) := by
  set β_uv := uvTwoLoopEntranceThreshold F_sc L.repDim C_rem
  have htend_N := (unboundedCold_iff_tendsto_lastColdOf G L).mp hunb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_N (β_uv + 1))
  set N₁ : ℕ := max 1 N₀
  have hN₁ : 0 < N₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀)
  have hgt : β_uv < lastColdOf G L N₁ :=
    lt_of_lt_of_le (by linarith) (hN₀ N₁ (le_max_right 1 N₀))
  have hgain : CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim) β_uv :=
    compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt L F_sc C_rem hN₁ hgt
  have htend_dyad : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop := by
    unfold dyadicLastColdSchedule
    have h2_ge : ∀ m : ℕ, m ≤ 2 ^ m * M₀ := fun m ↦
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hM₀)
    exact htend_N.comp (tendsto_atTop_mono h2_ge tendsto_id)
  obtain ⟨m_anchor, hm_anchor⟩ := (tendsto_atTop.mp htend_dyad β_uv).exists
  exact ⟨⟨N₁, hN₁, hgt.le⟩, hgain, ⟨m_anchor, hm_anchor⟩⟩

/-- **`CCM5` (`oneColdBox_S2_of_compactCeiling_softTailTopWindow_pinnedMismatch`).** FROM THE
    PINNED MISMATCH BELOW A CEILING: (UNB), one cold box above the entrance threshold, the cold
    gain on the compact window, and a dyadic anchor (the one-cold-box statement of S2). -/
theorem oneColdBox_S2_of_compactCeiling_softTailTopWindow_pinnedMismatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (C_rem : ℝ)
    (hmis : CompactCeilingSoftTailPinnedMismatchHyp G L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃ N₁ : ℕ, 0 < N₁ ∧
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁) ∧
    CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim)
      (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem) ∧
    (∃ m_anchor : ℕ,
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤
        dyadicLastColdSchedule G L M₀ m_anchor) :=
  have hunb := unboundedCold_of_compactCeiling_softTailTopWindow_pinnedMismatch G L hmis
  ⟨hunb, oneColdBox_S2_of_unboundedCold G L F_sc hM₀ C_rem hunb⟩

end

end Aperanton.CompactCeilingPinnedMismatchEquivUnboundedColdS24D
