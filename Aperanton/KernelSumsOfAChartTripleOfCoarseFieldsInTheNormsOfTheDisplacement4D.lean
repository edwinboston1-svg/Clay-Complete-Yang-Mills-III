/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
import Aperanton.QuotientCoverAndUVEquiv4D
import Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
/-!
# The kernel sums of a chart triple of coarse fields in the norms of the displacement

Namespace
`Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The representation `L.carrier.rep` of a compact connected simple Lie group of the library's
structure, the carrier map `carrierOnto L` into the unitary matrices, and three coarse
fields whose carrier matrices at every link are `Vc_bg exp (Mc + Hc)`, `Vc_bg exp (Mc - Hc)`
and `Vc_bg exp Mc` (a chart triple).

## What it proves

1. `frobNorm_rep_inv_mul_sub_one_le_of_chart`: for group elements with the carrier matrices
   `u exp M`, `u exp (M + Y)` and `‖M + Y‖ + ‖M‖ ≤ 1/2`: `‖ρ (g0⁻¹ gp) - 1‖ ≤ 2 ‖Y‖`.
2. `frobNorm_rep_triple_sub_one_le_of_chart`: with a third element of the carrier matrix
   `u exp (M - Y)` and `‖M‖ + ‖Y‖ ≤ 1/4`: `‖ρ (g0⁻¹ gp g0⁻¹ gm) - 1‖ ≤ 8 ‖Y‖²`.
3. `kernel_sums_of_chart_triple`: for a chart triple with `‖Mc ℓ‖ + ‖Hc ℓ‖ ≤ 1/4` at every
   link, the three sums over the coarse links
   `Σ |a| ‖1‖ ‖ρ (V0⁻¹ Vp) - 1‖`, `Σ |a| ‖1‖ ‖ρ (V0⁻¹ Vp) - 1‖²`,
   `Σ |a| ‖1‖ ‖ρ (V0⁻¹ Vp V0⁻¹ Vm) - 1‖` are at most `2 |a| ‖1‖ Σ ‖Hc ℓ‖`,
   `4 |a| ‖1‖ Σ ‖Hc ℓ‖²` and `8 |a| ‖1‖ Σ ‖Hc ℓ‖²`.

## The row

The passage from the box law of a region to the second difference of the regional free
energy at one exterior (the set 1222mn) takes three bounds of the block kernel at the three
coarse fields, at every fine field; for a triple of coarse fields they follow from three
sums over the coarse links (the set 1222mq). Statement 3 gives those sums for the triples of
a chart of the coarse field: the first is of the first order in the displacement, the two
others of the second order.

## The constants at the values the hypotheses force

For SU(2) `‖1‖ = √2`. With the displacement `t X`: `K₁ = 2 √2 |a| t Σ ‖X ℓ‖` and
`K2 + K₃ = 12 √2 |a| t² Σ ‖X ℓ‖²`. The second factor `8 ‖Y‖²` is `4 ‖Y‖²` from the product of
the two first differences and `2 exp ‖M‖ ‖Y‖² ≤ 4 ‖Y‖²` from the second difference of the
exponential at `‖M‖ ≤ 1/2`.

## The controls

`Y = 0`: the three sums are zero and the bounds read `0 ≤ 0`. For `M = 0` the two factors
are `exp Y` and `exp (-Y)`: their product is the unit and the third sum is zero, below the
bound.

## The field it works towards

The stiffness from below of the first integrated slice at the triples of a chart of the
coarse field (the lower half of part (d1) of the rung theorem, the plan of the seven
statements, section 3), on the way to the fields `hrung`, `hpos`, `hneg` of root 2215 at the
rungs below the top (the moment clause of `CoverSpanningCutSetLayer2AHyp`, root 626; the
premise `h2A` of the end theorem, root 1594).

## The names it supplies

`frobNorm_rep_inv_mul_sub_one_le_of_chart`; `frobNorm_rep_triple_sub_one_le_of_chart`;
`kernel_sums_of_chart_triple`.

## The domain of the statements

Every compact connected simple Lie group of the library's structure, every lattice of
coarse links, every sharpness.
-/

set_option autoImplicit false

namespace Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D

noncomputable section


/-! ## Section 1. The representation matrices of a chart triple -/

/-- **THE FIRST FACTOR OF A CHART TRIPLE.** For group elements `g0`, `gp` whose carrier
    matrices are `u exp M` and `u exp (M + Y)` with `‖M + Y‖ + ‖M‖ ≤ 1/2`:
    `‖ρ (g0⁻¹ gp) - 1‖ ≤ 2 ‖Y‖`. -/
theorem frobNorm_rep_inv_mul_sub_one_le_of_chart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (g0 gp : G) (u : carrierRange L)
    (M Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (h0 : (carrierOnto L g0).1.1 = u.1.1 * NormedSpace.exp M)
    (hp : (carrierOnto L gp).1.1 = u.1.1 * NormedSpace.exp (M + Y))
    (hMY : frobNorm (M + Y) + frobNorm M ≤ 1 / 2) :
    frobNorm (L.carrier.rep.ρ (g0⁻¹ * gp) - 1) ≤ 2 * frobNorm Y := by
  have hρ : L.carrier.rep.ρ (g0⁻¹ * gp) =
      ((carrierOnto L g0)⁻¹).1.1 * (carrierOnto L gp).1.1 := by
    rw [← carrierRangeRep_apply_carrierOnto L (g0⁻¹ * gp), map_mul, map_inv]
    rfl
  have hinv : ((carrierOnto L g0)⁻¹).1.1 * (carrierOnto L g0).1.1 = 1 := by
    have h : (carrierOnto L g0)⁻¹ * carrierOnto L g0 = 1 := inv_mul_cancel _
    have h' := congrArg (fun c : carrierRange L ↦ c.1.1) h
    exact h'
  have e : ((carrierOnto L g0)⁻¹).1.1 * (carrierOnto L gp).1.1 - 1 =
      ((carrierOnto L g0)⁻¹).1.1 *
        (u.1.1 * (NormedSpace.exp (M + Y) - NormedSpace.exp M)) := by
    rw [mul_sub, ← hp, ← h0, mul_sub, hinv]
  rw [hρ, e, frobNorm_unitary_mul_left ((carrierOnto L g0)⁻¹).1,
    frobNorm_unitary_mul_left u.1]
  have h := frobNorm_exp_sub_exp_le hMY
  rw [add_sub_cancel_left] at h
  exact h

/-- **THE PRODUCT OF THE TWO FACTORS OF A CHART TRIPLE.** For group elements `g0`, `gp`, `gm`
    whose carrier matrices are `u exp M`, `u exp (M + Y)`, `u exp (M - Y)` with
    `‖M‖ + ‖Y‖ ≤ 1/4`: `‖ρ (g0⁻¹ gp g0⁻¹ gm) - 1‖ ≤ 8 ‖Y‖²`. -/
theorem frobNorm_rep_triple_sub_one_le_of_chart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (g0 gp gm : G) (u : carrierRange L)
    (M Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (h0 : (carrierOnto L g0).1.1 = u.1.1 * NormedSpace.exp M)
    (hp : (carrierOnto L gp).1.1 = u.1.1 * NormedSpace.exp (M + Y))
    (hm : (carrierOnto L gm).1.1 = u.1.1 * NormedSpace.exp (M - Y))
    (hMY : frobNorm M + frobNorm Y ≤ 1 / 4) :
    frobNorm (L.carrier.rep.ρ (g0⁻¹ * gp * (g0⁻¹ * gm)) - 1) ≤ 8 * frobNorm Y ^ 2 := by
  have hM0 := frobNorm_nonneg M
  have hY0 := frobNorm_nonneg Y
  have hρ : L.carrier.rep.ρ (g0⁻¹ * gp * (g0⁻¹ * gm)) =
      ((carrierOnto L g0)⁻¹).1.1 * (carrierOnto L gp).1.1 *
        (((carrierOnto L g0)⁻¹).1.1 * (carrierOnto L gm).1.1) := by
    rw [← carrierRangeRep_apply_carrierOnto L (g0⁻¹ * gp * (g0⁻¹ * gm)), map_mul, map_mul,
      map_mul, map_inv]
    rfl
  have hinv : ((carrierOnto L g0)⁻¹).1.1 * (carrierOnto L g0).1.1 = 1 := by
    have h : (carrierOnto L g0)⁻¹ * carrierOnto L g0 = 1 := inv_mul_cancel _
    have h' := congrArg (fun c : carrierRange L ↦ c.1.1) h
    exact h'
  have hinv' : (carrierOnto L g0).1.1 * ((carrierOnto L g0)⁻¹).1.1 = 1 := by
    have h : carrierOnto L g0 * (carrierOnto L g0)⁻¹ = 1 := mul_inv_cancel _
    have h' := congrArg (fun c : carrierRange L ↦ c.1.1) h
    exact h'
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      A = (carrierOnto L gp).1.1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      B = (carrierOnto L g0).1.1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      C = (carrierOnto L gm).1.1 := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      B' = ((carrierOnto L g0)⁻¹).1.1 := ⟨_, rfl⟩
  rw [← hA, ← hC, ← hB'] at hρ
  rw [← hB, ← hB'] at hinv hinv'
  rw [← hA] at hp
  rw [← hB] at h0
  rw [← hC] at hm
  -- the identity of the four matrices
  have e : B' * A * (B' * C) - 1 =
      B' * ((A - B) * (B' * (C - B)) + ((A - B) + (C - B))) := by
    have h1 : B' * (C - B) = B' * C - 1 := by rw [mul_sub, hinv]
    have h2 : (A - B) * (B' * C - 1) = A * (B' * C) - A - B * B' * C + B := by noncomm_ring
    have h3 : A * (B' * C) - A - C + B + ((A - B) + (C - B)) = A * (B' * C) - B := by abel
    rw [h1, h2, hinv', one_mul, h3, mul_sub, hinv, mul_assoc]
  -- the three differences
  have hAB : A - B = u.1.1 * (NormedSpace.exp (M + Y) - NormedSpace.exp M) := by
    rw [mul_sub, ← hp, ← h0]
  have hCB : C - B = u.1.1 * (NormedSpace.exp (M - Y) - NormedSpace.exp M) := by
    rw [mul_sub, ← hm, ← h0]
  have hsum : (A - B) + (C - B) = u.1.1 * (NormedSpace.exp (M + Y) + NormedSpace.exp (M - Y) -
      (NormedSpace.exp M + NormedSpace.exp M)) := by
    rw [hAB, hCB, ← mul_add]
    congr 1
    abel
  have n1 : frobNorm (A - B) ≤ 2 * frobNorm Y := by
    rw [hAB, frobNorm_unitary_mul_left u.1]
    have hMY1 : frobNorm (M + Y) + frobNorm M ≤ 1 / 2 := by
      have h := frobNorm_add_le M Y
      linarith only [h, hMY, hM0, hY0]
    have h := frobNorm_exp_sub_exp_le hMY1
    rw [add_sub_cancel_left] at h
    exact h
  have n2 : frobNorm (C - B) ≤ 2 * frobNorm Y := by
    rw [hCB, frobNorm_unitary_mul_left u.1]
    have hMY2 : frobNorm (M - Y) + frobNorm M ≤ 1 / 2 := by
      have h := frobNorm_sub_le M Y
      linarith only [h, hMY, hM0, hY0]
    have h := frobNorm_exp_sub_exp_le hMY2
    rw [sub_sub_cancel_left, frobNorm_neg] at h
    exact h
  have n3 : frobNorm ((A - B) + (C - B)) ≤ 4 * frobNorm Y ^ 2 := by
    rw [hsum, frobNorm_unitary_mul_left u.1]
    have h := frobNorm_exp_second_diff_le_sq M Y (by linarith only [hMY, hM0])
    have hexp : Real.exp (frobNorm M) ≤ 2 :=
      exp_le_two_of_le_half (by linarith only [hMY, hY0])
    have h2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg (frobNorm Y))
    linarith only [h, h2]
  have hBu : frobNorm (B' * (C - B)) = frobNorm (C - B) := by
    rw [hB']
    exact frobNorm_unitary_mul_left ((carrierOnto L g0)⁻¹).1 (C - B)
  rw [hρ, e]
  have hout : frobNorm (B' * ((A - B) * (B' * (C - B)) + ((A - B) + (C - B)))) =
      frobNorm ((A - B) * (B' * (C - B)) + ((A - B) + (C - B))) := by
    rw [hB']
    exact frobNorm_unitary_mul_left ((carrierOnto L g0)⁻¹).1 _
  rw [hout]
  have t1 := frobNorm_add_le ((A - B) * (B' * (C - B))) ((A - B) + (C - B))
  have t2 := frobNorm_mul_le (A - B) (B' * (C - B))
  rw [hBu] at t2
  have t3 := mul_le_mul n1 n2 (frobNorm_nonneg _) (by linarith only [hY0])
  linarith only [t1, t2, t3, n3]

/-! ## Section 2. The three kernel sums of a chart triple -/

/-- **THE THREE KERNEL SUMS OF A CHART TRIPLE.** For three coarse fields whose carrier
    matrices at every link are `Vc_bg exp (Mc ± Hc)`, `Vc_bg exp Mc` with
    `‖Mc ℓ‖ + ‖Hc ℓ‖ ≤ 1/4`: the three sums of the kernel bounds at a triple of coarse
    fields are at most `2 |a| ‖1‖ Σ ‖Hc ℓ‖`, `4 |a| ‖1‖ Σ ‖Hc ℓ‖²` and
    `8 |a| ‖1‖ Σ ‖Hc ℓ‖²`. -/
theorem kernel_sums_of_chart_triple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (Vp Vm V0 : Link4D Nc → G) (Vc_bg : Link4D Nc → carrierRange L)
    (Mc Hc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hMH : ∀ ℓ : Link4D Nc, frobNorm (Mc ℓ) + frobNorm (Hc ℓ) ≤ 1 / 4)
    (hVp : ∀ ℓ : Link4D Nc,
      (carrierOnto L (Vp ℓ)).1.1 = (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ + Hc ℓ))
    (hVm : ∀ ℓ : Link4D Nc,
      (carrierOnto L (Vm ℓ)).1.1 = (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ - Hc ℓ))
    (hV0 : ∀ ℓ : Link4D Nc,
      (carrierOnto L (V0 ℓ)).1.1 = (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ)) :
    (∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1)) ≤
      2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        ∑ ℓ : Link4D Nc, frobNorm (Hc ℓ)) ∧
    (∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1) ^ 2) ≤
      4 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        ∑ ℓ : Link4D Nc, frobNorm (Hc ℓ) ^ 2) ∧
    (∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ)) - 1)) ≤
      8 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        ∑ ℓ : Link4D Nc, frobNorm (Hc ℓ) ^ 2) := by
  have ha0 := abs_nonneg a
  have h10 := frobNorm_nonneg (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
  have hc0 : 0 ≤ |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
    mul_nonneg ha0 h10
  have hfirst : ∀ ℓ : Link4D Nc,
      frobNorm (L.carrier.rep.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1) ≤ 2 * frobNorm (Hc ℓ) := fun ℓ ↦ by
    have hH0 := frobNorm_nonneg (Hc ℓ)
    have h := frobNorm_add_le (Mc ℓ) (Hc ℓ)
    exact frobNorm_rep_inv_mul_sub_one_le_of_chart L (V0 ℓ) (Vp ℓ) (Vc_bg ℓ) (Mc ℓ) (Hc ℓ)
      (hV0 ℓ) (hVp ℓ) (by linarith only [h, hMH ℓ, hH0])
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (hfirst ℓ) hc0
    linarith only [h]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) (hfirst ℓ) 2
    have h := mul_le_mul_of_nonneg_left h2 hc0
    linarith only [h]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have h3 := frobNorm_rep_triple_sub_one_le_of_chart L (V0 ℓ) (Vp ℓ) (Vm ℓ) (Vc_bg ℓ)
      (Mc ℓ) (Hc ℓ) (hV0 ℓ) (hVp ℓ) (hVm ℓ) (hMH ℓ)
    have h := mul_le_mul_of_nonneg_left h3 hc0
    linarith only [h]

end

end Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D
