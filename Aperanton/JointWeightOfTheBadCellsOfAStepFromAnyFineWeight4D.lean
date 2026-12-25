/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

/-!
# The joint weight of the bad cells of a block step from any fine weight

Namespace `Aperanton.JointWeightOfTheBadCellsOfAStepFromAnyFineWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The stapled block kernel `stapledBlockKer` at a sharpness `a_ker β₀`, the bad cells of a step
`cellBadStepEvent` (root 852), their atoms `cellAtomEvent`, the selected sets
`selectedPlaqFinset`, `selectedWireLinkFinset` and the bound of the kernel on a set of
misaligned wires `stapledBlockKer_linkSet_wire_misalignment_le` (root 869); the mean
`iterTowerExpect4D` of the ladder of one step (root 911's module).

## What it defines

`stepPairIntegralW G s a Wf Φ`: the integral of `Φ` over the pairs (coarse field, field of the
level) against the kernel of one step at the sharpness `a` and a fine weight `Wf`;
`wTotal G Wf`: the total of a weight; `wMean G Wf F`: the mean of `F` under the law of the
weight; `stepPairMeanW G s a Wf Φ`: the mean of `Φ` under the law of the pair.

## What it proves

1. `kernel_integral_atomChoice_le`: THE KERNEL ON A CHOICE OF ATOMS. With the constant `C_wire`
   of root 869: at EVERY field `U` of the level, for every set `B` of coarse cells and every
   choice `c` of one atom at each cell of `B`, the integral over the coarse field of the kernel
   times the product of the indicators of the chosen atoms is at most
   `(C_wire exp (-(1/16) a_ker δ_w β₀)) ^ card (selected wires)` times the indicator that every
   selected square of `U` has deficit at least `δ_f`. No weight stands in it.
2. `stepPairIntegralW_badCellSet_le_sum`: THE REDUCTION FOR ANY FINE WEIGHT. For a continuous
   `Wf ≥ 0` the integral of the indicator of `⋂ z ∈ B, cellBadStepEvent z` against the kernel
   and `Wf` is at most the sum over the choices `c` of
   `p_wire ^ card (selected wires)` times the integral of `Wf` over the fields whose selected
   squares all have deficit at least `δ_f`.
3. `stepPairMeanW_badCellSet_le_of_selected_sets`: THE JOINT WEIGHT. If moreover `Wf` has a
   positive total and, for every choice `c`, the mean under `Wf` of the indicator that the
   selected squares all have deficit at least `δ_f` is at most `p_plaq ^ card (selected
   squares)`, then the mean under the law of the pair of the indicator of
   `⋂ z ∈ B, cellBadStepEvent z` is at most `(96 p_plaq + 4 p_wire) ^ card B`.
4. `stepPairMeanW_badCellSet_le_of_plaqSetBound`: the same from the bound for every finite set
   of squares.
5. `iterTowerExpect4D_one_eq_stepPairMeanW`: for Wilson's weight the mean under the law of the
   pair is the mean of the ladder of one step.

## The row

Root 869 proves the joint weight of a set of bad cells of the FIRST block step: its fine weight
is Wilson's, and its proof splits a bad cell into a square of the fine field with a large deficit
or a misaligned wire over a smooth cell, bounds the wires by the kernel alone and the squares by
Wilson's large-field bound (root 863). At a level below the top the fine weight of a step is the
weight of the level, which is not Wilson's. Here the same split is carried for ANY continuous
nonnegative fine weight: the part of the kernel is statement 1, which names no weight, and the
weight enters through one hypothesis, the product bound for the sets of squares with a large
deficit under its own law. That hypothesis for the weight of a level is the member `rough` of
the clause of the rough cells (C4) of the class of a level; with it statement 3 is the member
`joint` for the step from that level.

## The constants at the values the hypotheses force

With `p_wire = C_wire exp (-(1/16) a_ker δ_w β₀)` and `p_plaq = C exp (-c a_ker β₀)` (the form of
the member `rough` at the stiffness `β₀` of the level) the base `96 p_plaq + 4 p_wire` is below
one from `β₀ ≥ max (16 log (8 C_wire) / (a_ker δ_w), log (192 C) / (c a_ker))` on; with
`a_ker ≤ 10^-17` this threshold is of the order `10^18 / δ_w`, a number of the group and of the
thresholds, free of the level and of the side.

## The controls

With `Wf` Wilson's weight statement 5 turns statements 2 to 4 into the two parts of
`iterTowerExpect4D_badCellSet_reduction_and_joint_weight` (root 869). With `B` empty both sides
of statement 3 are one.

## The field it works towards

The clause C4 (the rough cells) of the class of a level, read by the moment clause of the second
premise of the end theorems (the first clause of `CoverAnnulusOrdersLayer2AHyp`, root 2371)
through the weight of the coarse fields with few smooth screens at every level of a ladder.
FROM: the product bound of the sets of squares with a large deficit under the law of the weight
of the level (a hypothesis here; root 2406 holds it for the first block field).

## The names it supplies

`stepPairIntegralW`; `wTotal`; `wMean`; `stepPairMeanW`; `kernel_integral_atomChoice_le`;
`stepPairIntegralW_badCellSet_le_sum`; `stepPairMeanW_badCellSet_le_of_selected_sets`;
`stepPairMeanW_badCellSet_le_of_plaqSetBound`; `iterTowerExpect4D_one_eq_stepPairMeanW`.

## The domain of the statements

Every compact connected simple Lie group `(G, L)`; every pair of lattices with
`Nf μ = 2 * Nc μ`; `0 < a_ker`, `0 < δ_f`, `0 < δ_w`, `512 δ_f ≤ δ_w`, `1 ≤ β₀`; every continuous
nonnegative fine weight (statement 3: with a positive total).
-/

set_option autoImplicit false

namespace Aperanton.JointWeightOfTheBadCellsOfAStepFromAnyFineWeight4D

noncomputable section

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.PlaquetteChessboard4D
open Aperanton.EvenSideChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.PlaquetteArrangementChessboardJointBound4D
open Aperanton.PlaquetteSetJointLargeFieldBound4D
open Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D
open Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

/-! ## Section 0. The integral and the means of one step from a fine weight -/

/-- The integral, over the pairs (coarse field, field of the level), of a function against the
    kernel of one step at the sharpness `a` and a fine weight `Wf`. -/
def stepPairIntegralW (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (Wf : (Link4D Nf → G) → ℝ)
    (Φ : (Link4D Nc → G) × (Link4D Nf → G) → ℝ) : ℝ :=
  ∫ p : (Link4D Nc → G) × (Link4D Nf → G),
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 * Wf p.2 * Φ p
    ∂((linkHaar4D G Nc).prod (linkHaar4D G Nf))

/-- The total of a weight on the fields of a lattice. -/
def wTotal (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (Wf : (Link4D N → G) → ℝ) : ℝ :=
  ∫ U : Link4D N → G, Wf U ∂(linkHaar4D G N)

/-- The mean of a function under the law of a weight. -/
def wMean (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (Wf : (Link4D N → G) → ℝ)
    (F : (Link4D N → G) → ℝ) : ℝ :=
  (∫ U : Link4D N → G, Wf U * F U ∂(linkHaar4D G N)) / wTotal G Wf

/-- The mean of a function of the pair (coarse field, field of the level) under the law of one
    step at the sharpness `a` from the fine weight `Wf`. -/
def stepPairMeanW (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (Wf : (Link4D Nf → G) → ℝ)
    (Φ : (Link4D Nc → G) × (Link4D Nf → G) → ℝ) : ℝ :=
  stepPairIntegralW G s a Wf Φ / wTotal G Wf

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The kernel on a choice of atoms -/

/-- **(1) `kernel_integral_atomChoice_le`.** THE KERNEL ON A CHOICE OF ATOMS, AT EVERY FIELD OF
    THE LEVEL. With the constant of root 869: for every set `B` of coarse cells, every choice
    `c` of one atom at each cell and every field `U` of the level, the integral over the coarse
    field of the kernel times the product of the indicators of the chosen atoms is at most
    `p_wire ^ card (selected wires)` times the indicator that every selected square of `U` has
    deficit at least `δ_f`. -/
theorem kernel_integral_atomChoice_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ (B : Finset (Site4D Nc)) (c : B → CellBadAtom4D) (U : Link4D Nf → G),
          (∫ V : Link4D Nc → G,
              stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β₀) U V *
                ∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator
                  (fun _ ↦ (1 : ℝ)) (V, U) ∂(linkHaar4D G Nc)) ≤
            (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^
                (selectedWireLinkFinset B c).card *
              ({U' : Link4D Nf → G | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
                δ_f ≤ (L.repDim : ℝ) -
                  L.carrier.wilsonPlaq (plaquetteHolonomy4D U' q)}.indicator
                (fun _ ↦ (1 : ℝ)) U) := by
  obtain ⟨C_wire, hCw_pos, hlinkSet⟩ :=
    stapledBlockKer_linkSet_wire_misalignment_le L ha hδf hδw h512
  refine ⟨C_wire, hCw_pos, fun {Nc Nf} _ _ hNf {β₀} hβ1 B c U ↦ ?_⟩
  let s := L.carrier.wilsonPlaq
  let d := L.repDim
  have hp_wire_nn : 0 ≤ C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) :=
    mul_nonneg hCw_pos.le (Real.exp_pos _).le
  have hbranch_eq_ind : ∀ p : (Link4D Nc → G) × (Link4D Nf → G),
      (∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p) =
        (⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p :=
    fun p ↦ by
      by_cases h : p ∈ ⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)
      · rw [Set.indicator_of_mem h]
        simp only [Set.mem_iInter] at h
        exact Finset.prod_eq_one fun z _ ↦ Set.indicator_of_mem (h z) _
      · rw [Set.indicator_of_notMem h]
        simp only [Set.mem_iInter, not_forall] at h
        obtain ⟨z₀, hz₀⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ z₀) (Set.indicator_of_notMem hz₀ _)
  set S_p := selectedPlaqFinset (Nf := Nf) B c
  set K_w := selectedWireLinkFinset B c
  let P_set : Set (Link4D Nf → G) :=
    { U' | ∀ q ∈ S_p, δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U' q) }
  change (∫ V : Link4D Nc → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
        ∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator
          (fun _ ↦ (1 : ℝ)) (V, U) ∂(linkHaar4D G Nc)) ≤
    (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^ K_w.card *
      P_set.indicator (fun _ ↦ (1 : ℝ)) U
  by_cases hU_good : U ∈ P_set ∧
      (∀ ℓ ∈ K_w, ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
        (d : ℝ) - s (plaquetteHolonomy4D U q) < δ_f)
  · rw [Set.indicator_of_mem hU_good.1, mul_one]
    let E_Kw : Set (Link4D Nc → G) :=
      { V' | ∀ ℓ ∈ K_w, δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) }
    have hpt_V : ∀ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
            ∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator
              (fun _ ↦ (1 : ℝ)) (V, U) =
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
            E_Kw.indicator (fun _ ↦ (1 : ℝ)) V := fun V ↦ by
      rw [hbranch_eq_ind (V, U)]
      have hiff : (V, U) ∈ (⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)) ↔ V ∈ E_Kw := by
        simp only [Set.mem_iInter, E_Kw, Set.mem_ofPred]
        constructor
        · intro h ℓ hℓ
          obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hℓ
          cases hcz : c z with
          | inl _ => simp [hcz] at hmem
          | inr μ =>
              simp only [hcz, Finset.mem_singleton] at hmem
              subst hmem
              have hz := h z
              rw [hcz] at hz
              exact hz.2
        · intro hV z
          cases hcz : c z with
          | inl slot =>
              have hq_mem : cellPlaqOfSlot (Nf := Nf) z.1 slot ∈ S_p :=
                Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hcz]⟩
              exact hU_good.1 _ hq_mem
          | inr μ =>
              have hℓ_mem : (z.1, μ) ∈ K_w :=
                Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hcz]⟩
              exact ⟨hU_good.2 (z.1, μ) hℓ_mem, hV (z.1, μ) hℓ_mem⟩
      by_cases hV : V ∈ E_Kw
      · rw [Set.indicator_of_mem (hiff.mpr hV), Set.indicator_of_mem hV]
      · rw [Set.indicator_of_notMem (fun h ↦ hV (hiff.mp h)), Set.indicator_of_notMem hV]
    simp_rw [hpt_V]
    exact hlinkSet hNf hβ1 K_w hU_good.2
  · have hzero : (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
          ∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator
            (fun _ ↦ (1 : ℝ)) (V, U)) = fun _ ↦ 0 := by
      funext V
      rw [hbranch_eq_ind (V, U)]
      have hnot : (V, U) ∉ ⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z) := by
        intro hall
        simp only [Set.mem_iInter] at hall
        refine hU_good ⟨fun q hq ↦ ?_, fun ℓ hℓ q hq ↦ ?_⟩
        · obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hq
          cases hcz : c z with
          | inl slot =>
              simp only [hcz, Finset.mem_singleton] at hmem
              subst hmem
              have hz := hall z
              rw [hcz] at hz
              exact hz
          | inr _ => simp [hcz] at hmem
        · obtain ⟨z, _, hmem⟩ := Finset.mem_biUnion.mp hℓ
          cases hcz : c z with
          | inl _ => simp [hcz] at hmem
          | inr μ =>
              simp only [hcz, Finset.mem_singleton] at hmem
              subst hmem
              have hz := hall z
              rw [hcz] at hz
              exact hz.1 q hq
      rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [hzero, integral_zero]
    have hP_nn : 0 ≤ P_set.indicator (fun _ ↦ (1 : ℝ)) U := by
      by_cases h : U ∈ P_set
      · rw [Set.indicator_of_mem h]
        exact zero_le_one
      · rw [Set.indicator_of_notMem h]
    exact mul_nonneg (pow_nonneg hp_wire_nn _) hP_nn

/-! ## Section 2. The reduction for any fine weight -/

/-- **(2) `stepPairIntegralW_badCellSet_le_sum`.** THE REDUCTION OF THE JOINT WEIGHT OF BAD
    CELLS FOR ANY FINE WEIGHT. For a continuous nonnegative fine weight `Wf`: the integral of
    the indicator of `⋂ z ∈ B, cellBadStepEvent z` against the kernel of the step and `Wf` is
    at most the sum over the choices of atoms of `p_wire ^ card (selected wires)` times the
    integral of `Wf` over the fields whose selected squares all have deficit at least `δ_f`. -/
theorem stepPairIntegralW_badCellSet_le_sum
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ {Wf : (Link4D Nf → G) → ℝ}, Continuous Wf → (∀ U, 0 ≤ Wf U) →
        ∀ (B : Finset (Site4D Nc)),
          stepPairIntegralW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β₀) Wf
              ((⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z).indicator fun _ ↦ (1 : ℝ)) ≤
            ∑ c : (B → CellBadAtom4D),
              (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) ^
                  (selectedWireLinkFinset B c).card *
                ∫ U : Link4D Nf → G, Wf U *
                  ({U' : Link4D Nf → G | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
                    δ_f ≤ (L.repDim : ℝ) -
                      L.carrier.wilsonPlaq (plaquetteHolonomy4D U' q)}.indicator
                    (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G Nf) := by
  obtain ⟨C_wire, hCw_pos, hslice⟩ := kernel_integral_atomChoice_le L ha hδf hδw h512
  refine ⟨C_wire, hCw_pos, fun {Nc Nf} _ _ hNf {β₀} hβ1 {Wf} hWc hW0 B ↦ ?_⟩
  let s := L.carrier.wilsonPlaq
  let d := L.repDim
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  obtain ⟨p_wire, hp_wire⟩ : ∃ p_wire : ℝ,
      p_wire = C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := ⟨_, rfl⟩
  have hp_wire_nn : 0 ≤ p_wire := by
    rw [hp_wire]
    exact mul_nonneg hCw_pos.le (Real.exp_pos _).le
  rw [← hp_wire]
  let Bz : (Link4D Nc → G) × (Link4D Nf → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) p.2 p.1 * Wf p.2
  have hBz_c : Continuous Bz :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs_cont (a_ker * β₀)).comp
      (continuous_snd.prodMk continuous_fst)).mul (hWc.comp continuous_snd)
  have hBz_nn : ∀ p, 0 ≤ Bz p := fun p ↦
    mul_nonneg (stapledBlockKer_pos G hs_cont (a_ker * β₀) p.2 p.1).le (hW0 p.2)
  let E_B : Set ((Link4D Nc → G) × (Link4D Nf → G)) :=
    ⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z
  have hEB_m : MeasurableSet E_B :=
    Finset.measurableSet_biInter _ fun z _ ↦ measurableSet_cellBadStepEvent L hNf δ_f δ_w z
  let branchFn : (B → CellBadAtom4D) → (Link4D Nc → G) × (Link4D Nf → G) → ℝ := fun c p ↦
    ∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p
  have hbranch_m : ∀ c : (B → CellBadAtom4D),
      MeasurableSet (⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)) :=
    fun c ↦ MeasurableSet.iInter fun z ↦ measurableSet_cellAtomEvent L hNf δ_f δ_w z.1 (c z)
  have hbranch_eq_ind : ∀ (c : B → CellBadAtom4D) (p : (Link4D Nc → G) × (Link4D Nf → G)),
      branchFn c p =
        (⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator (fun _ ↦ (1 : ℝ)) p :=
    fun c p ↦ by
      dsimp only [branchFn]
      by_cases h : p ∈ ⋂ z : B, cellAtomEvent L hNf δ_f δ_w z.1 (c z)
      · rw [Set.indicator_of_mem h]
        simp only [Set.mem_iInter] at h
        exact Finset.prod_eq_one fun z _ ↦ Set.indicator_of_mem (h z) _
      · rw [Set.indicator_of_notMem h]
        simp only [Set.mem_iInter, not_forall] at h
        obtain ⟨z₀, hz₀⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ z₀) (Set.indicator_of_notMem hz₀ _)
  have hint_ind : ∀ {A : Set ((Link4D Nc → G) × (Link4D Nf → G))}, MeasurableSet A →
      Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        Bz p * A.indicator (fun _ ↦ (1 : ℝ)) p)
        ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := fun {A} hA ↦ by
    have heq : (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          Bz p * A.indicator (fun _ ↦ (1 : ℝ)) p) = A.indicator Bz := by
      funext p
      by_cases h : p ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hBz_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hA
  have hbranch_le : ∀ c : (B → CellBadAtom4D),
      (∫ p : (Link4D Nc → G) × (Link4D Nf → G), Bz p * branchFn c p
        ∂((linkHaar4D G Nc).prod (linkHaar4D G Nf))) ≤
      p_wire ^ (selectedWireLinkFinset B c).card *
        ∫ U : Link4D Nf → G, Wf U *
          ({U' : Link4D Nf → G | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
            δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U' q)}.indicator
            (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G Nf) := fun c ↦ by
    let P_set : Set (Link4D Nf → G) :=
      { U' | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
        δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U' q) }
    have hPset_m : MeasurableSet P_set := by
      have heq : P_set = ⋂ q ∈ selectedPlaqFinset (Nf := Nf) B c,
          { U' : Link4D Nf → G | δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U' q) } := by
        ext U'
        simp [P_set]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun q _ ↦
        isClosed_Ici.measurableSet.preimage
          (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G q))).measurable
    have hint_c : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        Bz p * branchFn c p) ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
      simp_rw [hbranch_eq_ind c]
      exact hint_ind (hbranch_m c)
    rw [MeasureTheory.integral_prod_symm _ hint_c]
    have hU_slice : ∀ U : Link4D Nf → G,
        (∫ V : Link4D Nc → G, Bz (V, U) * branchFn c (V, U) ∂(linkHaar4D G Nc)) ≤
        p_wire ^ (selectedWireLinkFinset B c).card *
          (Wf U * P_set.indicator (fun _ ↦ (1 : ℝ)) U) := fun U ↦ by
      have h := hslice hNf hβ1 B c U
      rw [← hp_wire] at h
      have heq : (fun V : Link4D Nc → G ↦ Bz (V, U) * branchFn c (V, U)) =
          fun V ↦ Wf U *
            (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
              ∏ z : B, (cellAtomEvent L hNf δ_f δ_w z.1 (c z)).indicator
                (fun _ ↦ (1 : ℝ)) (V, U)) := by
        funext V
        dsimp only [Bz, branchFn]
        ring
      rw [heq, integral_const_mul]
      have hm := mul_le_mul_of_nonneg_left h (hW0 U)
      refine hm.trans_eq ?_
      change Wf U * (p_wire ^ (selectedWireLinkFinset B c).card *
        P_set.indicator (fun _ ↦ (1 : ℝ)) U) = _
      ring
    have hint_P : Integrable
        (fun U : Link4D Nf → G ↦
          p_wire ^ (selectedWireLinkFinset B c).card *
            (Wf U * P_set.indicator (fun _ ↦ (1 : ℝ)) U))
        (linkHaar4D G Nf) := by
      have heq : (fun U : Link4D Nf → G ↦ Wf U * P_set.indicator (fun _ ↦ (1 : ℝ)) U) =
          P_set.indicator Wf := by
        funext U
        by_cases h : U ∈ P_set
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      refine Integrable.const_mul ?_ _
      rw [heq]
      exact (hWc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hPset_m
    have hmono := integral_mono hint_c.swap.integral_prod_left hint_P hU_slice
    rw [integral_const_mul] at hmono
    dsimp only [Function.comp_apply, Prod.swap] at hmono
    exact hmono
  change (∫ p : (Link4D Nc → G) × (Link4D Nf → G),
      Bz p * E_B.indicator (fun _ ↦ (1 : ℝ)) p
      ∂((linkHaar4D G Nc).prod (linkHaar4D G Nf))) ≤ _
  have hint_sum_br : Integrable
      (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        ∑ c : (B → CellBadAtom4D), Bz p * branchFn c p)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    MeasureTheory.integrable_finsetSum _ fun c _ ↦ by
      simp_rw [hbranch_eq_ind c]
      exact hint_ind (hbranch_m c)
  have hsum_int := MeasureTheory.integral_finsetSum (Finset.univ : Finset (B → CellBadAtom4D))
    (f := fun c (p : (Link4D Nc → G) × (Link4D Nf → G)) ↦ Bz p * branchFn c p)
    (μ := (linkHaar4D G Nc).prod (linkHaar4D G Nf))
    (fun c _ ↦ by
      simp_rw [hbranch_eq_ind c]
      exact hint_ind (hbranch_m c))
  have hmono1 : (∫ p : (Link4D Nc → G) × (Link4D Nf → G),
        Bz p * E_B.indicator (fun _ ↦ (1 : ℝ)) p
        ∂((linkHaar4D G Nc).prod (linkHaar4D G Nf))) ≤
      ∑ c : (B → CellBadAtom4D),
        ∫ p : (Link4D Nc → G) × (Link4D Nf → G), Bz p * branchFn c p
          ∂((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
    rw [← hsum_int]
    refine integral_mono (hint_ind hEB_m) hint_sum_br fun p ↦ ?_
    dsimp only
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((cellBadStepEvent_eq_iUnion_and_badCellSet_indicator_le L hNf δ_f δ_w).2 B p)
      (hBz_nn p)
  exact hmono1.trans (Finset.sum_le_sum fun c _ ↦ hbranch_le c)

/-! ## Section 3. The joint weight -/

/-- **(3) `stepPairMeanW_badCellSet_le_of_selected_sets`.** THE JOINT WEIGHT OF A SET OF BAD
    CELLS OF A STEP FROM ANY FINE WEIGHT. If the continuous nonnegative fine weight `Wf` has a
    positive total and, for every choice `c` of atoms, the mean under `Wf` of the indicator that
    the selected squares all have deficit at least `δ_f` is at most
    `p_plaq ^ card (selected squares)`, then the mean under the law of the pair of the indicator
    of `⋂ z ∈ B, cellBadStepEvent z` is at most `(96 p_plaq + 4 p_wire) ^ card B`. -/
theorem stepPairMeanW_badCellSet_le_of_selected_sets
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ {Wf : (Link4D Nf → G) → ℝ}, Continuous Wf → (∀ U, 0 ≤ Wf U) → 0 < wTotal G Wf →
        ∀ (B : Finset (Site4D Nc)) {p_plaq : ℝ},
          (∀ c : (B → CellBadAtom4D),
            wMean G Wf ({U' : Link4D Nf → G | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
                δ_f ≤ (L.repDim : ℝ) -
                  L.carrier.wilsonPlaq (plaquetteHolonomy4D U' q)}.indicator
                fun _ ↦ (1 : ℝ)) ≤
              p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card) →
          stepPairMeanW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β₀) Wf
              ((⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z).indicator fun _ ↦ (1 : ℝ)) ≤
            (96 * p_plaq +
              4 * (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀))) ^ B.card := by
  obtain ⟨C_wire, hCw_pos, hred⟩ := stepPairIntegralW_badCellSet_le_sum L ha hδf hδw h512
  refine ⟨C_wire, hCw_pos,
    fun {Nc Nf} _ _ hNf {β₀} hβ1 {Wf} hWc hW0 hWt B {p_plaq} hplaq ↦ ?_⟩
  have h1 := hred hNf hβ1 hWc hW0 B
  obtain ⟨p_wire, hp_wire⟩ : ∃ p_wire : ℝ,
      p_wire = C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := ⟨_, rfl⟩
  have hp_wire_nn : 0 ≤ p_wire := by
    rw [hp_wire]
    exact mul_nonneg hCw_pos.le (Real.exp_pos _).le
  rw [← hp_wire] at h1 ⊢
  unfold stepPairMeanW
  rw [div_le_iff₀ hWt]
  refine h1.trans ?_
  have hterm : ∀ c : (B → CellBadAtom4D),
      p_wire ^ (selectedWireLinkFinset B c).card *
          ∫ U : Link4D Nf → G, Wf U *
            ({U' : Link4D Nf → G | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
              δ_f ≤ (L.repDim : ℝ) -
                L.carrier.wilsonPlaq (plaquetteHolonomy4D U' q)}.indicator
              (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G Nf) ≤
        p_wire ^ (selectedWireLinkFinset B c).card *
          p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card * wTotal G Wf := fun c ↦ by
    have h := hplaq c
    unfold wMean at h
    rw [div_le_iff₀ hWt] at h
    have hm := mul_le_mul_of_nonneg_left h
      (pow_nonneg hp_wire_nn (selectedWireLinkFinset B c).card)
    refine hm.trans_eq ?_
    ring
  let atomWt : CellBadAtom4D → ℝ
    | Sum.inl _ => p_plaq
    | Sum.inr _ => p_wire
  have hterm_eq : ∀ c : (B → CellBadAtom4D),
      p_wire ^ (selectedWireLinkFinset B c).card *
          p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card =
        ∏ z : B, atomWt (c z) := fun c ↦ by
    obtain ⟨hcp, hcw, _⟩ := card_selectedPlaqFinset_add_wire_eq (Nc := Nc) (Nf := Nf) hNf B c
    rw [hcp, hcw, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun z : B ↦ Sum.isLeft (c z)) (fun z ↦ atomWt (c z))]
    have hL : (∏ z ∈ Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z)), atomWt (c z)) =
        p_plaq ^ (Finset.univ.filter (fun z : B ↦ Sum.isLeft (c z))).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      have hl : Sum.isLeft (c z) = true := (Finset.mem_filter.mp hz).2
      cases hcz : c z <;> simp [hcz, atomWt] at hl ⊢
    have hR : (∏ z ∈ Finset.univ.filter (fun z : B ↦ ¬(Sum.isLeft (c z) = true)),
          atomWt (c z)) =
        p_wire ^ (Finset.univ.filter (fun z : B ↦ Sum.isRight (c z))).card := by
      have hfeq : Finset.univ.filter (fun z : B ↦ ¬(Sum.isLeft (c z) = true)) =
          Finset.univ.filter (fun z : B ↦ Sum.isRight (c z)) := by
        ext z
        cases c z <;> simp
      rw [hfeq, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      have hr : Sum.isRight (c z) = true := (Finset.mem_filter.mp hz).2
      cases hcz : c z <;> simp [hcz, atomWt] at hr ⊢
    rw [hL, hR, mul_comm]
  have hatom_sum : (∑ a : CellBadAtom4D, atomWt a) = 96 * p_plaq + 4 * p_wire := by
    rw [Fintype.sum_sum_type]
    dsimp only [atomWt]
    have hc96 := card_cellPlaqSlot4D_and_atom4D.1
    have hc4 : Fintype.card (Fin 4) = 4 := by decide
    simp only [Finset.sum_const, Finset.card_univ, hc96, hc4, nsmul_eq_mul]
    norm_num
  have hsum : (∑ c : (B → CellBadAtom4D),
        p_wire ^ (selectedWireLinkFinset B c).card *
          p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card) =
      (96 * p_plaq + 4 * p_wire) ^ B.card :=
    calc (∑ c : (B → CellBadAtom4D),
          p_wire ^ (selectedWireLinkFinset B c).card *
            p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card)
        = ∑ c : (B → CellBadAtom4D), ∏ z : B, atomWt (c z) :=
          Finset.sum_congr rfl fun c _ ↦ hterm_eq c
      _ = ∏ _z : B, ∑ a : CellBadAtom4D, atomWt a :=
          (Fintype.prod_sum (fun (_ : B) (a : CellBadAtom4D) ↦ atomWt a)).symm
      _ = (96 * p_plaq + 4 * p_wire) ^ B.card := by
          rw [hatom_sum, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  calc (∑ c : (B → CellBadAtom4D),
          p_wire ^ (selectedWireLinkFinset B c).card *
            ∫ U : Link4D Nf → G, Wf U *
              ({U' : Link4D Nf → G | ∀ q ∈ selectedPlaqFinset (Nf := Nf) B c,
                δ_f ≤ (L.repDim : ℝ) -
                  L.carrier.wilsonPlaq (plaquetteHolonomy4D U' q)}.indicator
                (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G Nf))
      ≤ ∑ c : (B → CellBadAtom4D),
          p_wire ^ (selectedWireLinkFinset B c).card *
            p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card * wTotal G Wf :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (∑ c : (B → CellBadAtom4D),
          p_wire ^ (selectedWireLinkFinset B c).card *
            p_plaq ^ (selectedPlaqFinset (Nf := Nf) B c).card) * wTotal G Wf :=
        (Finset.sum_mul _ _ _).symm
    _ = (96 * p_plaq + 4 * p_wire) ^ B.card * wTotal G Wf := by
        rw [hsum]

/-- **(4) `stepPairMeanW_badCellSet_le_of_plaqSetBound`.** The joint weight of a set of bad
    cells from the bound, under the law of the fine weight, of every finite set of squares with
    deficit at least `δ_f`. -/
theorem stepPairMeanW_badCellSet_le_of_plaqSetBound
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ {Wf : (Link4D Nf → G) → ℝ}, Continuous Wf → (∀ U, 0 ≤ Wf U) → 0 < wTotal G Wf →
        ∀ (B : Finset (Site4D Nc)) {p_plaq : ℝ},
          (∀ S : Finset (Plaquette4D Nf),
            wMean G Wf ({U' : Link4D Nf → G | ∀ q ∈ S,
                δ_f ≤ (L.repDim : ℝ) -
                  L.carrier.wilsonPlaq (plaquetteHolonomy4D U' q)}.indicator
                fun _ ↦ (1 : ℝ)) ≤ p_plaq ^ S.card) →
          stepPairMeanW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β₀) Wf
              ((⋂ z ∈ B, cellBadStepEvent L hNf δ_f δ_w z).indicator fun _ ↦ (1 : ℝ)) ≤
            (96 * p_plaq +
              4 * (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀))) ^ B.card := by
  obtain ⟨C_wire, hCw_pos, h⟩ :=
    stepPairMeanW_badCellSet_le_of_selected_sets L ha hδf hδw h512
  exact ⟨C_wire, hCw_pos,
    fun {Nc Nf} _ _ hNf {β₀} hβ1 {Wf} hWc hW0 hWt B {p_plaq} hplaq ↦
      h hNf hβ1 hWc hW0 hWt B fun c ↦ hplaq (selectedPlaqFinset (Nf := Nf) B c)⟩

/-! ## Section 4. Wilson's weight -/

/-- **(5) `iterTowerExpect4D_one_eq_stepPairMeanW`.** For Wilson's weight the mean under the law
    of the pair is the mean of the ladder of one step. -/
theorem iterTowerExpect4D_one_eq_stepPairMeanW {s : G → ℝ} (hs : Continuous s) (a β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Φ : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G) → ℝ) :
    iterTowerExpect4D G s (fun _ ↦ a) β₀ Nc 1 Φ =
      stepPairMeanW G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s a (wilsonBoltzmann4D s β₀) Φ := by
  have hnum : (∫ tr : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ Nc 1 tr * Φ tr ∂(towerHaar4D G Nc 1)) =
      stepPairIntegralW G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s a (wilsonBoltzmann4D s β₀) Φ := by
    change (∫ p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G),
        iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ Nc 1 p * Φ p
        ∂((linkHaar4D G Nc).prod (linkHaar4D G (scaleBox4D 1 Nc)))) =
      ∫ p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G),
        stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s a p.2 p.1 *
          wilsonBoltzmann4D s β₀ p.2 * Φ p
        ∂((linkHaar4D G Nc).prod (linkHaar4D G (scaleBox4D 1 Nc)))
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    obtain ⟨V, U⟩ := p
    change (1 * stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s a U V) *
        wilsonBoltzmann4D s β₀ U * Φ (V, U) =
      stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s a U V *
        wilsonBoltzmann4D s β₀ U * Φ (V, U)
    rw [one_mul]
  unfold iterTowerExpect4D stepPairMeanW
  rw [hnum, iterTowerBoltzmann4D_partition_eq G hs (fun _ ↦ a) β₀ Nc 1]
  rfl

end

end Aperanton.JointWeightOfTheBadCellsOfAStepFromAnyFineWeight4D
