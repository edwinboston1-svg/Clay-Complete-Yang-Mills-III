/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
import Aperanton.OneRungNestedSetsClassTower4D

/-!
# Nested Ball-and-Annulus One-Rung Contraction, Block-Origin Cube-Cell Lipschitz Slope, and
# Coarse-Local Reference Center in 4D

## What this file proves

* NBAC1 (`cubeShiftSite_blockSite4D_zeroParity`, `plaqCubeCellCarrier4D`,
  `plaqCubeCellCarrier4D_carrierOnto_eq`, `plaqCubeCellCarrier4D_laws`).
  At any coarse block origin with zero parity, all 24 boundary 2-faces of the unit hypercube cell
  field have all four oriented links based strictly inside the single coarse block. Its
  matrix-carrier counterpart agrees identically with the group-valued cube cell field under the
  carrier projection, is continuous, bounded by 1, gauge-invariant, local to the single centre
  block, and (6 / sqrt(repDim))-Lipschitz in the regional chart coordinates of the centre block
  when sqrt(blockFibreLieDim) * r_sf <= 1 / 16.
* NBAC2 (`stepSetIntegral_bilinear_of_subset_measurable`, `cleanBallGroupCutoff4D`,
  `cleanBallRefCenter4D`, `cleanBallRefCenter4D_locality_and_bound`,
  `concentricBlockBall_buffered_stepSetCondExpect_centred_allVc`).
  Enlarges any bounded-measurable four-function bilinear one-rung integral inequality from a link
  subset to every decidable superset; defines the canonical buffered clean-ball cutoff and the
  unconditional coarse-dependent reference center at the unit fine configuration (requiring zero
  positivity premise on the cutoff integral); proves the BPsi bound and exact coarse-link locality
  within shell distance n + 3; and proves the beta-free centred one-rung conditional-mean bound
  for every coarse field, every fine configuration, and every superset slice.
* NBAC3 (`nestedBallAnnulusBlockRegion4D`, `nestedBallAnnulusLinkSlice4D`,
  `nestedBallAnnulusLinkSlice4D_mono`, `strideAnnulusGroupCutoff4D`,
  `strideAnnulusGroup_stepSetCondExpect_two_sided`).
  Constructs the increasing family of coarse block regions and fine non-tree link slices for the
  innermost ball group followed by any strictly increasing sequence idx (1 <= idx 0,
  idx k < idx (k + 1)) of stride-(n + 9) concentric annular shell groups, and proves the
  unconditional all-Vc two-sided one-rung conditional ratio on every superset slice for every
  nonnegative bounded measurable pickup whose tree-gauge value reads only the preceding region.
* NBAC4 (`jointRoughGroupProd4D`, `nestedBallAnnulus_oneRung_centred_contraction`,
  `plaqCubeCellField_oneRung_centred_contraction`).
  Welds Root 914's one-rung class tower with NBAC2, Root 912's centred reduction and
  multiplicative rough-group step across K nested stride-(n + 9) annular groups, and NBAC1 to
  bound the centred one-rung conditional mean at every configuration by 2 * eps_1 (beta-free) plus
  the K-group multiplicative rough contraction sum and (K + 1)-fold joint rough-group remainder,
  specialized to the 24-face hypercube cell field at any block origin with BPsi = 1 and
  L_G = 6 / sqrt(repDim).

## Domain of the theorems

`stepSetIntegral_bilinear_of_subset_measurable` holds for every compact topological group with its
Haar probability measure on every doubled 4D torus. All remaining theorems hold for every
compact connected simple Lie group on every doubled 4D torus under the chart and clean-collar
radius conditions of Root 897, for every coarse configuration and every fine configuration.
GRADE AT ENTRY (2026-12-08, the desk; root 921).

WHAT IT BINDS. The 24-face unit hypercube cell field plaqCubeCellField of the finish line's
pickup (FaithfulRescaledCubeField4D) at a block origin; the one-rung objects stepSetIntegral
and stepSetCondExpect at a fixed coarse field (roots 894, 902), root 914's class tower of
nested link sets, root 912's rules of a tower, root 910's centred one-rung mean on a clean
ball, root 913's two-sided ratio on a buffered annulus, the stride groups of root 916, the
canonical coarse background canonicalCoarseBg and root 897's collar conditions.

WHAT IT PROVES.
(1) NBAC1 (cubeShiftSite_blockSite4D_zeroParity, plaqCubeCellCarrier4D,
    plaqCubeCellCarrier4D_carrierOnto_eq, plaqCubeCellCarrier4D_laws). A corner offset
    applied to the origin of a block gives the site of that block with the offset as its
    parity, so every link of the 24 faces of the unit cube at a block origin is based in
    that one block. The cell field on the matrix carrier agrees with the group-valued cell
    field under the carrier projection; it is continuous, at most 1 in absolute value, gauge
    invariant, reads only the links based in the centre block, and for
    sqrt(m) r_sf <= 1/16 it is Lipschitz with the constant 6 / sqrt(d) in the chart
    coordinates of the centre block.
(2) NBAC2 (stepSetIntegral_bilinear_of_subset_measurable, cleanBallGroupCutoff4D,
    cleanBallRefCenter4D, cleanBallRefCenter4D_locality_and_bound,
    concentricBlockBall_buffered_stepSetCondExpect_centred_allVc). A four-function bilinear
    inequality of one-rung integrals of bounded measurable functions passes from a set of
    fine links to every decidable superset. The cutoff of the clean ball of n + 2 shells
    (chart event times the clean lift of its two-block buffer, at the canonical background
    of the coarse field) and the REFERENCE CENTRE of a pickup of the centre block: the ratio
    of the one-rung integrals of pickup times cutoff and of the cutoff at the unit fine
    configuration, 0 when the cutoff's integral vanishes; it is defined at every coarse
    field, is at most B_Psi in absolute value, and depends on the coarse field only through
    the coarse links within n + 3 shells of the centre. ROOT 910 AT EVERY COARSE FIELD: for
    every coarse field (no positivity of the cutoff's integral asked), every fine
    configuration and every decidable superset S of the buffered ball's non-tree links,
    |E_S((Phi - c0) chi0)| <= eps1 = L_G chainSlopeConst kappa l_c lam n / kappa.
(3) NBAC3 (nestedBallAnnulusBlockRegion4D, nestedBallAnnulusLinkSlice4D,
    nestedBallAnnulusLinkSlice4D_mono, strideAnnulusGroupCutoff4D,
    strideAnnulusGroup_stepSetCondExpect_two_sided). The increasing regions (the empty one,
    the ball of radius n + 3, the balls of radius idx k (n + 9) + n + 3 for a strictly
    increasing idx with idx 0 >= 1) and their non-tree link slices; the cutoff of the
    annular group at the stride n + 9; ROOT 913 AT EVERY COARSE FIELD: the cutoff of the
    group k is measurable, has values in [0, 1] and reads the region k + 2 in the tree
    gauge, and for every bounded measurable F >= 0 that reads the region k + 1 there is
    mu >= 0 with e^(-delta) mu E_S chi <= E_S(F chi) <= e^delta mu E_S chi at every fine
    configuration and every decidable superset S of the slice k + 2, delta = 2 Omega_n of
    the group.
(4) NBAC4 (jointRoughGroupProd4D, nestedBallAnnulus_oneRung_centred_contraction,
    plaqCubeCellField_oneRung_centred_contraction). The product
    (1 - chi0) prod_{j < k} (1 - chi_j) of the rough indicators of the ball and of the first
    k groups. THE NESTED STEP ON THE LATTICE: for K groups, K + 2 <= M, a top set S_top that
    holds every slice and a reference configuration U_ref: if 1/2 <= E_top chi_k for k < K,
    then at every fine configuration U at which
    |E_{S M}(1 - chi_k) U - E_top(1 - chi_k) U_ref| <= r_tail k for k < K,
    |E_{S M} Phi U - E_top Phi U_ref| <= 2 eps1
      + sum_{k < K} 2 B_Psi (4 e^(delta_k) (e^(delta_k) - 1) + 2 e^(delta_k) r_tail k)
          E_top(the product at k) U_ref
      + 2 B_Psi (E_{S M}(the product at K) U + E_top(the product at K) U_ref);
    and the same for the cube cell field at a block origin with B_Psi = 1 and
    L_G = 6 / sqrt(d).

HOW IT MEETS THE OTHER ROOTS. It is item (3) of the proof line's 16.30, the nested rough
groups on the lattice: root 912's rules run on root 914's tower with the statements of
roots 910, 913 and 915, at every coarse field, and for the finish line's own cell field at
a block origin. (2) removes the positivity hypothesis of root 915's first statement (the
reference centre is defined at every coarse field), and its locality clause says which
coarse links the level below reads through the centre.

ITS STRENGTH. Three inputs of (4) are hypotheses or terms of the bound: the lower bound 1/2
of the weight of each group's cutoff at the reference configuration; the numbers r_tail k,
bounds of the centred conditional weight of the rough event of the group k at the
configuration U; and the conditional weight of the joint rough event of the ball and all K
groups at U and at the reference. They are what (CW) of 16.30 (d) supplies (roots 917 to
920 hold its pieces). delta_k = 2 chainSlopeConst kappa l_c lam_k n sqrt(D_k (n + 1)) 2 r_sf
with lam_k proportional to beta sqrt(D_k 0), D_k the shell dimensions of the group k. The
cell field is the one at a BLOCK ORIGIN, whose cube lies in one block; the cells at the
other fifteen sites of a block read more than one block (the fat centre of 16.30).

THE DOMAIN OF ITS THEOREMS. The bilinear enlargement: every compact group with its Haar
measure, every continuous s, real a and beta, every pair of lattices. The rest: every
compact connected simple Lie group on its matrix carrier, every doubled 4D torus
Nf = 2 Nc, a_ker in (0, 1 / (10^17 d^2)], beta >= 0, the radius conditions of root 897,
every coarse field and every fine configuration; in (3) and (4) every idx with idx 0 >= 1
and idx j < idx (j + 1), every K and M with K + 2 <= M.

THE CONTROL WORKS: the forged file claims that the origin of the block 0 on the lattice
Nf = 4^4, shifted by the corner offset with every entry true, has the coordinate 0 equal to
0; the coordinate is 1, and the claim is rejected (decide proves the proposition false),
LEAN_RC=1.

Every one of the seventeen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D

noncomputable section

private lemma dite_pos_nbac {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_nbac {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

private lemma ite_pos_nbac {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a b : α) : ite P a b = a := by
  simp only [h, ↓reduceIte]

private lemma ite_neg_nbac {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a b : α) : ite P a b = b := by
  simp only [h, ↓reduceIte]

/-!
## Section 1 (NBAC1): Block-Origin Cube-Cell Single-Block Locality and Chart Slope
-/

/-- **`NBAC1` (`cubeShiftSite_blockSite4D_zeroParity`).**
    Shifting the block origin `blockSite4D z₀ (fun _ ↦ false)` by any binary hypercube vertex
    offset `ε : Fin 4 → Bool` yields the intra-block site `blockSite4D z₀ ε`. -/
theorem cubeShiftSite_blockSite4D_zeroParity {Nc Nf : Fin 4 → ℕ}
    (z₀ : Site4D Nc) (ε : Fin 4 → Bool) :
    cubeShiftSite (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) ε =
      blockSite4D (Nf := Nf) z₀ ε := by
  funext ν
  rw [cubeShiftSite_apply, blockSite4D_zeroParity]
  cases h : ε ν <;> simp [blockSite4D, fineOffset, boolStep, h]

private lemma shiftSite4D_blockSite4D_false_nbac {Nc Nf : Fin 4 → ℕ}
    (z₀ : Site4D Nc) {ε : Fin 4 → Bool} {μ : Fin 4} (hε : ε μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z₀ ε) μ =
      blockSite4D (Nf := Nf) z₀ (Function.update ε μ true) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hε]
  · simp [shiftSite4D, Function.update_of_ne hν, blockSite4D, fineOffset]

/-- **`NBAC1` (`plaqCubeCellCarrier4D`).**
    Matrix-carrier 24-face hypercube boundary cell observable evaluated at the fine block origin
    `blockSite4D z₀ (fun _ ↦ false)`. -/
def plaqCubeCellCarrier4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    (U_H : Link4D Nf → carrierRange L) : ℝ :=
  plaqCubeCellField (matrixPlaq L) (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) U_H

/-- **`NBAC1` (`plaqCubeCellCarrier4D_carrierOnto_eq`).**
    Pulling `plaqCubeCellCarrier4D` back along `carrierOnto L` recovers
    `plaqCubeCellField L.carrier.wilsonPlaq` at `blockSite4D z₀ (fun _ ↦ false)` identically. -/
theorem plaqCubeCellCarrier4D_carrierOnto_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    (U : Link4D Nf → G) :
    plaqCubeCellCarrier4D L hNf z₀ (fun e ↦ carrierOnto L (U e)) =
      plaqCubeCellField L.carrier.wilsonPlaq (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) U := by
  unfold plaqCubeCellCarrier4D plaqCubeCellField
  have h1 : matrixPlaq L 1 = L.carrier.wilsonPlaq 1 := by
    rw [wilsonPlaq_eq_matrixPlaq L 1, map_one]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hhol : plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e))
        (cubeShiftSite (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) f.1.1, f.1.2) =
      carrierOnto L (plaquetteHolonomy4D U
        (cubeShiftSite (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) f.1.1, f.1.2)) := by
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv]
  rw [hhol, ← wilsonPlaq_eq_matrixPlaq L]

private lemma frobNorm_sub_frobNorm_le_nbac {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  have hcs : |frobInner A B| ≤ frobNorm A * frobNorm B := by
    by_cases hA0 : A = 0
    · rw [hA0, frobNorm_zero, zero_mul]; unfold frobInner; simp
    · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
      let t : ℝ := frobInner A B / frobNorm A ^ 2
      have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
        rw [frobInner_self_eq_frobNorm_sq]; positivity
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
        frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
        frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
        frobInner_self_eq_frobNorm_sq] at hnn
      have hsimp : frobNorm B ^ 2 - t * frobInner A B -
            (t * frobInner A B - t * (t * frobNorm A ^ 2)) =
          frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
        dsimp [t]; field_simp [hAp.ne']; ring
      rw [hsimp] at hnn
      have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
      have hdiv : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) * frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (frobInner A B), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]
  have hexp : frobNorm (A - B) ^ 2 = frobNorm A ^ 2 - 2 * frobInner A B + frobNorm B ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_sub_left, frobInner_sub_right,
      frobInner_sub_right, frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq]
    ring
  have hsq : (frobNorm A - frobNorm B) ^ 2 ≤ frobNorm (A - B) ^ 2 := by
    nlinarith [abs_le.mp hcs]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (frobNorm_nonneg (A - B))] at habs

private lemma trace_re_le_sqrt_mul_frobNorm_nbac {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace M).re| ≤ Real.sqrt (d : ℝ) * frobNorm M := by
  by_cases hM0 : M = 0
  · rw [hM0, frobNorm_zero, mul_zero]; simp
  · have hMp : 0 < frobNorm M := frobNorm_pos_iff.mpr hM0
    have hf1 : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
      rw [← frobInner_self_eq_frobNorm_sq]; unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin,
        Complex.natCast_re]
    let t : ℝ := frobInner M 1 / frobNorm M ^ 2
    have hnn : 0 ≤ frobInner ((1 : Matrix (Fin d) (Fin d) ℂ) - t • M)
        ((1 : Matrix (Fin d) (Fin d) ℂ) - t • M) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right,
      frobInner_smul_right, frobInner_symm 1 M, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq, hf1] at hnn
    have hsimp : (d : ℝ) - t * frobInner M 1 -
          (t * frobInner M 1 - t * (t * frobNorm M ^ 2)) =
        (d : ℝ) - (frobInner M 1) ^ 2 / frobNorm M ^ 2 := by
      dsimp [t]; field_simp [hMp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm M))
    have hdiv : ((d : ℝ) - (frobInner M 1) ^ 2 / frobNorm M ^ 2) * frobNorm M ^ 2 =
        (Real.sqrt (d : ℝ) * frobNorm M) ^ 2 - (frobInner M 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp [hMp.ne']
    have heq : (Matrix.trace M).re = frobInner M 1 := by
      rw [frobInner_symm M 1]; unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul]
    rw [heq]
    have hsq : |frobInner M 1| ^ 2 ≤ (Real.sqrt (d : ℝ) * frobNorm M) ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg (frobInner M 1),
      mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (frobNorm_nonneg M)]

private lemma matrixPlaq_one_and_abs_le_nbac
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    matrixPlaq L 1 = (L.repDim : ℝ) ∧
    ∀ u : carrierRange L, |matrixPlaq L u| ≤ matrixPlaq L 1 := by
  have hm1 : matrixPlaq L 1 = (L.repDim : ℝ) := by
    change (Matrix.trace (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)).re = (L.repDim : ℝ)
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  refine ⟨hm1, fun u ↦ ?_⟩
  rw [hm1]
  change |(Matrix.trace u.1.1).re| ≤ (L.repDim : ℝ)
  have htr := trace_re_le_sqrt_mul_frobNorm_nbac u.1.1
  have huu : u.1.1ᴴ * u.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp u.1.2
  have hfn_sq : frobNorm u.1.1 ^ 2 = (L.repDim : ℝ) := by
    rw [← frobInner_self_eq_frobNorm_sq]; unfold frobInner
    rw [huu, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hfn : frobNorm u.1.1 = Real.sqrt (L.repDim : ℝ) := by
    rw [← Real.sqrt_sq (frobNorm_nonneg u.1.1), hfn_sq]
  rw [hfn, Real.mul_self_sqrt (Nat.cast_nonneg _)] at htr
  exact htr

private lemma cubeFace_holonomy_congr_block_nbac {α : Type*} [Group α]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    {U₁ U₂ : Link4D Nf → α}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e)
    (f : CubeFace4D) :
    plaquetteHolonomy4D U₁
        (cubeShiftSite (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) f.1.1, f.1.2) =
      plaquetteHolonomy4D U₂
        (cubeShiftSite (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) f.1.1, f.1.2) := by
  rcases f with ⟨⟨ε, ⟨⟨a, b⟩, hab⟩⟩, hεa, hεb⟩
  have hεa' : ε a = false := hεa
  have hεb' : ε b = false := hεb
  unfold plaquetteHolonomy4D
  dsimp only
  rw [cubeShiftSite_blockSite4D_zeroParity z₀ ε,
    shiftSite4D_blockSite4D_false_nbac z₀ hεa',
    shiftSite4D_blockSite4D_false_nbac z₀ hεb',
    hU _ (fineBlock4D_blockSite4D hNf z₀ ε),
    hU _ (fineBlock4D_blockSite4D hNf z₀ (Function.update ε a true)),
    hU _ (fineBlock4D_blockSite4D hNf z₀ (Function.update ε b true)),
    hU _ (fineBlock4D_blockSite4D hNf z₀ ε)]

private lemma matrixPlaq_chart_lip_nbac
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (y y' : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf)
    (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) :
    |matrixPlaq L
        (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y)) p) -
      matrixPlaq L
        (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y')) p)| ≤
      (6 * Real.sqrt (L.repDim : ℝ)) *
        Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (y j - y' j) ^ 2) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let D_Λ := regBlockFibreDim L hNf Λ
  let U_of : (Fin D_Λ → ℝ) → (Link4D Nf → H) :=
    fun z ↦ blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ z)
  let r_yy : ℝ := Real.sqrt (∑ j : Fin D_Λ, (y j - y' j) ^ 2)
  have hunit_left : ∀ (U : Matrix.unitaryGroup (Fin L.repDim) ℂ)
      (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (U.1 * M) = frobNorm M := fun U M ↦ by
    have hsq : frobNorm (U.1 * M) ^ 2 = frobNorm M ^ 2 := by
      have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U.1ᴴ) U.1 M, huu, Matrix.one_mul]
    nlinarith [frobNorm_nonneg (U.1 * M), frobNorm_nonneg M]
  have hunit_right : ∀ (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (U : Matrix.unitaryGroup (Fin L.repDim) ℂ),
      frobNorm (M * U.1) = frobNorm M := fun M U ↦ by
    rw [← frobNorm_conjTranspose (M * U.1), Matrix.conjTranspose_mul,
      hunit_left ⟨U.1ᴴ, (U⁻¹).2⟩ Mᴴ, frobNorm_conjTranspose]
  have hfrob_sub_mul : ∀ (A₁ A₂ B₁ B₂ : H),
      frobNorm ((A₁ * B₁).1.1 - (A₂ * B₂).1.1) ≤
        frobNorm (A₁.1.1 - A₂.1.1) + frobNorm (B₁.1.1 - B₂.1.1) := fun A₁ A₂ B₁ B₂ ↦ by
    have hid : (A₁ * B₁).1.1 - (A₂ * B₂).1.1 =
        (A₁.1.1 - A₂.1.1) * B₁.1.1 + A₂.1.1 * (B₁.1.1 - B₂.1.1) := by
      change A₁.1.1 * B₁.1.1 - A₂.1.1 * B₂.1.1 = _; noncomm_ring
    have htri := frobNorm_sub_frobNorm_le_nbac
      ((A₁.1.1 - A₂.1.1) * B₁.1.1 + A₂.1.1 * (B₁.1.1 - B₂.1.1))
      (A₂.1.1 * (B₁.1.1 - B₂.1.1))
    rw [add_sub_cancel_right] at htri
    have hle := (abs_le.mp htri).2
    rw [hid]
    linarith [hunit_right (A₁.1.1 - A₂.1.1) B₁.1, hunit_left A₂.1 (B₁.1.1 - B₂.1.1)]
  have hlink_le : ∀ e : Link4D Nf,
      frobNorm (((U_of y e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
        (U_of y' e).1.1) ≤ (3 / 2 : ℝ) * r_yy := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hs : fineBlock4D hNf e.1 ∈ Λ
      · dsimp only [U_of]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        rw [dite_pos_nbac he, dite_pos_nbac he,
          coordBlockSlice_embedRegChartVec_in L hNf Λ y ⟨e, he⟩ hs,
          coordBlockSlice_embedRegChartVec_in L hNf Λ y' ⟨e, he⟩ hs]
        let u : NonTreeIn4D Nc Nf hNf Λ := ⟨⟨e, he⟩, hs⟩
        have hm : ((V_bg e * expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)))).1.1 -
            (V_bg e * expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u)))).1.1) =
            (V_bg e).1.1 * ((expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)))).1.1 -
            (expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u)))).1.1) := by
          change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _; rw [← Matrix.mul_sub]
        rw [hm, hunit_left (V_bg e).1]
        have h10 : ∀ {v : Fin D_Λ → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
            ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf Λ u))‖ ≤ 1 / 10 := by
          intro v hv
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf Λ u))‖ ^ 2 ≤
              (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
            · change (v (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2 ≤ r_sf ^ 2
              have b := hv (annulusCoordPairEquiv4D L hNf Λ (u, r))
              nlinarith [b.1, b.2, hrsf_pos.le]
            · simp [Finset.sum_const, nsmul_eq_mul]
          have habs := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
          exact habs.trans (hr_sf.trans (by norm_num))
        have hbi := (expEucl_biLipschitz_tenth H hCl (h10 hy) (h10 hy')).2
        have hslice_le : ‖WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)) -
              WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u))‖ ≤ r_yy := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          have hpt : ‖WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)) -
                WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u))‖ ^ 2 =
              ∑ r : Fin (blockFibreLieDim L),
                (y (annulusCoordPairEquiv4D L hNf Λ (u, r)) -
                  y' (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; rfl
          rw [hpt, ← Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ)
            (fun j ↦ (y j - y' j) ^ 2), Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun u' : NonTreeIn4D Nc Nf hNf Λ ↦
              ∑ r : Fin (blockFibreLieDim L),
                (y (annulusCoordPairEquiv4D L hNf Λ (u', r)) -
                  y' (annulusCoordPairEquiv4D L hNf Λ (u', r))) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
        exact hbi.trans (mul_le_mul_of_nonneg_left hslice_le (by norm_num))
      · dsimp only [U_of]
        rw [((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg y e hs).2,
          ((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg y' e hs).2,
          sub_self, frobNorm_zero]
        dsimp [r_yy]; positivity
    · dsimp only [U_of]
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_nbac he, dite_neg_nbac he, expEucl_zero, mul_one, sub_self, frobNorm_zero]
      dsimp [r_yy]; positivity
  have hplaq_frob : frobNorm ((plaquetteHolonomy4D (U_of y) p).1.1 -
        (plaquetteHolonomy4D (U_of y') p).1.1) ≤ 6 * r_yy := by
    unfold plaquetteHolonomy4D
    have hinv : ∀ e, frobNorm (((U_of y e)⁻¹).1.1 - ((U_of y' e)⁻¹).1.1) =
        frobNorm ((U_of y e).1.1 - (U_of y' e).1.1) := fun e ↦ by
      change frobNorm ((U_of y e).1.1ᴴ - (U_of y' e).1.1ᴴ) = _
      rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
    have m1 := hfrob_sub_mul
      (U_of y (p.1, p.2.1.1)) (U_of y' (p.1, p.2.1.1))
      (U_of y (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (U_of y' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    have m2 := hfrob_sub_mul
      (U_of y (p.1, p.2.1.1) * U_of y (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      (U_of y' (p.1, p.2.1.1) * U_of y' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      (U_of y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
      (U_of y' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
    have m3 := hfrob_sub_mul
      (U_of y (p.1, p.2.1.1) * U_of y (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U_of y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
      (U_of y' (p.1, p.2.1.1) * U_of y' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U_of y' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
      (U_of y (p.1, p.2.1.2))⁻¹ (U_of y' (p.1, p.2.1.2))⁻¹
    rw [hinv] at m2 m3
    linarith [hlink_le (p.1, p.2.1.1), hlink_le (shiftSite4D p.1 p.2.1.1, p.2.1.2),
      hlink_le (shiftSite4D p.1 p.2.1.2, p.2.1.1), hlink_le (p.1, p.2.1.2)]
  unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
  dsimp only
  rw [← Complex.sub_re, ← Matrix.trace_sub]
  let M_diff := (plaquetteHolonomy4D (U_of y) p).1.1 - (plaquetteHolonomy4D (U_of y') p).1.1
  have htr_le := trace_re_le_sqrt_mul_frobNorm_nbac M_diff
  have hm := mul_le_mul_of_nonneg_left hplaq_frob (Real.sqrt_nonneg (L.repDim : ℝ))
  exact htr_le.trans (by linarith)

/-- **`NBAC1` (`plaqCubeCellCarrier4D_laws`).**
    Complete Root-910 (`CCB2`) pickup package for `plaqCubeCellCarrier4D L hNf z₀`:
    continuity, `|·| ≤ 1`, full gauge invariance, pure single-block `z₀` locality, and explicit
    chart Lipschitz constant `6 / √(L.repDim)` on `embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1)`
    when `√(blockFibreLieDim L) * r_sf ≤ 1 / 16`. -/
theorem plaqCubeCellCarrier4D_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) :
    Continuous (plaqCubeCellCarrier4D L hNf z₀) ∧
    (∀ U_H : Link4D Nf → carrierRange L, |plaqCubeCellCarrier4D L hNf z₀ U_H| ≤ 1) ∧
    (∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      plaqCubeCellCarrier4D L hNf z₀ (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
        plaqCubeCellCarrier4D L hNf z₀ (fun e ↦ carrierOnto L (U e))) ∧
    (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
      plaqCubeCellCarrier4D L hNf z₀ U₁ = plaqCubeCellCarrier4D L hNf z₀ U₂) ∧
    (∀ (n : ℕ) (V_bg : Link4D Nf → carrierRange L) {r_sf : ℝ},
      0 < r_sf → Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 →
      let D_in := annulusShellDim4D L hNf z₀ 0 (n + 1) (n + 1)
      ∀ y y' : Fin D_in → ℝ,
        (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
        |plaqCubeCellCarrier4D L hNf z₀
              (blockFibreGroupField L Nc Nf V_bg
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
            plaqCubeCellCarrier4D L hNf z₀
              (blockFibreGroupField L Nc Nf V_bg
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
          (6 / Real.sqrt (L.repDim : ℝ)) * Real.sqrt (∑ j : Fin D_in, (y j - y' j) ^ 2)) := by
  obtain ⟨hm1, hm_abs⟩ := matrixPlaq_one_and_abs_le_nbac L
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim; exact_mod_cast (by omega : 0 < L.repDim)
  have hm1_pos : 0 < matrixPlaq L 1 := by rw [hm1]; exact hd_pos
  refine ⟨continuous_plaqCubeCellField (continuous_matrixPlaq L) _,
    fun U_H ↦ abs_plaqCubeCellField_le (matrixPlaq L) hm_abs hm1_pos _ U_H,
    fun g U ↦ ?_,
    fun {U₁ U₂} hU ↦ ?_,
    fun n V_bg {r_sf} hrsf hr16 y y' hy hy' ↦ ?_⟩
  · rw [plaqCubeCellCarrier4D_carrierOnto_eq, plaqCubeCellCarrier4D_carrierOnto_eq]
    unfold plaqCubeCellField
    simp only [plaquetteHolonomy4D_gaugeTransform, L.carrier.wilsonPlaq_conj]
  · unfold plaqCubeCellCarrier4D plaqCubeCellField
    congr 1
    exact Finset.sum_congr rfl fun f _ ↦
      congrArg (matrixPlaq L) (cubeFace_holonomy_congr_block_nbac hNf z₀ hU f)
  · let D_in := annulusShellDim4D L hNf z₀ 0 (n + 1) (n + 1)
    unfold plaqCubeCellCarrier4D plaqCubeCellField embedSingleShellVec
    rw [hm1, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 24 * (L.repDim : ℝ)),
      ← Finset.sum_sub_distrib]
    let r_yy := Real.sqrt (∑ j : Fin D_in, (y j - y' j) ^ 2)
    let c_lip := (6 * Real.sqrt (L.repDim : ℝ)) * r_yy
    let g_fn : CubeFace4D → ℝ := fun f ↦
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) y))
          (cubeShiftSite (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) f.1.1, f.1.2)) -
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) y'))
          (cubeShiftSite (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false)) f.1.1, f.1.2))
    have hpt_lip : ∀ f : CubeFace4D, |g_fn f| ≤ c_lip := fun f ↦
      matrixPlaq_chart_lip_nbac L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) V_bg _
        hrsf hr16 y y' hy hy'
    have hsum : |∑ f : CubeFace4D, g_fn f| ≤ 24 * c_lip := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun f _ ↦ hpt_lip f).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      norm_num
    change |∑ f : CubeFace4D, g_fn f| / (24 * (L.repDim : ℝ)) ≤
      (6 / Real.sqrt (L.repDim : ℝ)) * r_yy
    refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
    dsimp only [c_lip]
    have hsd_ne : Real.sqrt (L.repDim : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hsd_ne, hd_pos.ne']
    rw [Real.sq_sqrt hd_pos.le]
    ring

/-!
## Section 2 (NBAC2): Four-Function Bilinear Enlargement, Coarse-Local Ball Center, and
   All-Vc Centred Clean-Ball Reduction
-/

/-- **`NBAC2` (`stepSetIntegral_bilinear_of_subset_measurable`).**
    Enlarges any bounded-measurable four-function bilinear `stepSetIntegral` inequality
    `I_{S₀}(f₁; U₁) * I_{S₀}(g₁; U₂) ≤ I_{S₀}(f₂; U₂) * I_{S₀}(g₂; U₁)` from `S₀` to every
    decidable superset `S`. -/
theorem stepSetIntegral_bilinear_of_subset_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S₀ S : Link4D Nf → Prop) [DecidablePred S₀] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S₀ e → S e)
    {f₁ g₁ f₂ g₂ : (Link4D Nf → G) → ℝ}
    (hf₁_m : Measurable f₁) (hg₁_m : Measurable g₁)
    (hf₂_m : Measurable f₂) (hg₂_m : Measurable g₂)
    {Bf₁ Bg₁ Bf₂ Bg₂ : ℝ}
    (hf₁_b : ∀ U, |f₁ U| ≤ Bf₁) (hg₁_b : ∀ U, |g₁ U| ≤ Bg₁)
    (hf₂_b : ∀ U, |f₂ U| ≤ Bf₂) (hg₂_b : ∀ U, |g₂ U| ≤ Bg₂)
    (Vc : Link4D Nc → G)
    (hfour : ∀ V₁ V₂ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ f₁ Vc V₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ g₁ Vc V₂ ≤
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ f₂ Vc V₂ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ g₂ Vc V₁)
    (U₁ U₂ : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f₁ Vc U₁ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g₁ Vc U₂ ≤
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f₂ Vc U₂ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g₂ Vc U₁ := by
  let S_d : Link4D Nf → Prop := fun e ↦ S e ∧ ¬ S₀ e
  have hdisj : ∀ e : Link4D Nf, S₀ e → ¬ S_d e := fun _ h0 hd ↦ hd.2 h0
  have hiff : ∀ e : Link4D Nf, (S₀ e ∨ S_d e) ↔ S e := fun e ↦
    ⟨fun h ↦ h.elim (hsub e) And.left,
     fun hS ↦ if h0 : S₀ e then Or.inl h0 else Or.inr ⟨hS, h0⟩⟩
  obtain ⟨hi_f₁, he_f₁⟩ := stepSetIntegral_union_eq_of_measurable G hs a β S₀ S_d hdisj
    hf₁_m hf₁_b Vc U₁
  obtain ⟨hi_g₁, he_g₁⟩ := stepSetIntegral_union_eq_of_measurable G hs a β S₀ S_d hdisj
    hg₁_m hg₁_b Vc U₂
  obtain ⟨hi_f₂, he_f₂⟩ := stepSetIntegral_union_eq_of_measurable G hs a β S₀ S_d hdisj
    hf₂_m hf₂_b Vc U₂
  obtain ⟨hi_g₂, he_g₂⟩ := stepSetIntegral_union_eq_of_measurable G hs a β S₀ S_d hdisj
    hg₂_m hg₂_b Vc U₁
  rw [← stepSetIntegral_congr_set G s a β _ S hiff f₁ Vc U₁,
    ← stepSetIntegral_congr_set G s a β _ S hiff g₁ Vc U₂,
    ← stepSetIntegral_congr_set G s a β _ S hiff f₂ Vc U₂,
    ← stepSetIntegral_congr_set G s a β _ S hiff g₂ Vc U₁,
    he_f₁, he_g₁, he_f₂, he_g₂]
  let μ_d := Measure.pi fun _ : Subtype S_d ↦ probHaar G
  have hpi_d : IsProbabilityMeasure μ_d := by unfold μ_d; infer_instance
  have hL := (MeasureTheory.integral_prod_mul (μ := μ_d) (ν := μ_d)
    (fun u_d : Subtype S_d → G ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ f₁ Vc (patchLinks S_d u_d U₁))
    (fun v_d : Subtype S_d → G ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ g₁ Vc (patchLinks S_d v_d U₂))).symm
  have hR : (∫ v_d : Subtype S_d → G,
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ f₂ Vc (patchLinks S_d v_d U₂)
        ∂μ_d) *
      (∫ u_d : Subtype S_d → G,
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ g₂ Vc (patchLinks S_d u_d U₁)
        ∂μ_d) =
      ∫ z : (Subtype S_d → G) × (Subtype S_d → G),
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ g₂ Vc (patchLinks S_d z.1 U₁) *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀ f₂ Vc (patchLinks S_d z.2 U₂)
        ∂(μ_d.prod μ_d) := by
    rw [mul_comm]
    exact (MeasureTheory.integral_prod_mul (μ := μ_d) (ν := μ_d) _ _).symm
  rw [hL, hR]
  refine integral_mono (hi_f₁.mul_prod hi_g₁) (hi_g₂.mul_prod hi_f₂) fun z ↦ ?_
  dsimp only
  rw [mul_comm (stepSetIntegral G s a β S₀ g₂ Vc _)]
  exact hfour (patchLinks S_d z.1 U₁) (patchLinks S_d z.2 U₂)

private def TreeGaugeLocalOn4D
    {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (f : (Link4D Nf → G) → ℝ) : Prop :=
  ∀ {U₁ U₂ : Link4D Nf → G},
    (∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ Λ →
      treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
    f U₁ = f U₂

private lemma treeGaugeLocalOn4D_gaugeInv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ : Finset (Site4D Nc)} {f : (Link4D Nf → G) → ℝ}
    (hf : TreeGaugeLocalOn4D hNf Λ f)
    (γ : Site4D Nf → G) (hγ : coarseGaugeOf (Nc := Nc) γ = 1) (U : Link4D Nf → G) :
    f (gaugeTransform4D γ U) = f U :=
  hf fun w _ ↦ congrFun ((treeGaugeFixedNonTree_props G hNf).2.1 γ hγ U) w

private lemma treeGaugeLocalOn4D_mono
    {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (hsub : Λ₁ ⊆ Λ₂)
    {f : (Link4D Nf → G) → ℝ} (hf : TreeGaugeLocalOn4D hNf Λ₁ f) :
    TreeGaugeLocalOn4D hNf Λ₂ f :=
  fun h ↦ hf fun w hw ↦ h w (hsub hw)

private lemma regNonTree_cutoff_zero_transfers_to_superset
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vc : Link4D Nc → G)
    {χ F : (Link4D Nf → G) → ℝ} (hχ_m : Measurable χ) (hF_m : Measurable F)
    {Bχ BF : ℝ} (hχ_b : ∀ U, |χ U| ≤ Bχ) (hF_b : ∀ U, |F U| ≤ BF)
    (hχ_nn : ∀ U, 0 ≤ χ U) (hχ_loc : TreeGaugeLocalOn4D hNf Λ χ)
    {U₀ : Link4D Nf → G}
    (hzero : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β
      (regNonTreeLinkSet hNf Λ) χ Vc U₀ = 0)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, regNonTreeLinkSet hNf Λ e → S e)
    (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ F U' * χ U') Vc U = 0 ∧
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ F U' * χ U') Vc U = 0 := by
  let S₀ := regNonTreeLinkSet hNf Λ
  have hpi_Λ : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hpi_S₀ : IsProbabilityMeasure (Measure.pi fun _ : Subtype S₀ ↦ probHaar G) :=
    inferInstance
  have hχ_inv := treeGaugeLocalOn4D_gaugeInv hNf hχ_loc
  have hχ_in_indep : ∀ (W_in : NonTreeIn4D Nc Nf hNf Λ → G)
      (W₁ W₂ : NonTreeOut4D Nc Nf hNf Λ → G),
      χ (extendTreeOne (patchNonTree hNf Λ W_in W₁)) =
        χ (extendTreeOne (patchNonTree hNf Λ W_in W₂)) := fun W_in W₁ W₂ ↦
    hχ_loc fun w hw ↦ by
      rw [congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) w,
        congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) w]
      unfold patchNonTree
      rw [dite_pos_nbac hw, dite_pos_nbac hw]
  have htg_zero : regTreeGaugeIntegral G hNf Λ s a β χ Vc (regOutProj hNf Λ U₀) = 0 := by
    rw [← stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ hs hs_conj a β hχ_inv Vc U₀]
    exact hzero
  have hint_tg := integrable_regTreeGauge_of_measurable G hNf Λ hs a β hχ_m hχ_b Vc
    (regOutProj hNf Λ U₀)
  have hae_tg : ∀ᵐ W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ),
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U₀))) Vc *
        wilsonBoltzmann4D s β
          (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U₀))) *
        χ (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U₀))) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun W_in ↦ ?_) hint_tg).mp htg_zero
    exact mul_nonneg (mul_pos (stapledBlockKer_pos G hs a _ Vc)
      (wilsonBoltzmann4D_pos s β _)).le (hχ_nn _)
  have hae_χ_in : ∀ᵐ W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ),
      χ (extendTreeOne (patchNonTree hNf Λ W_in (fun _ ↦ 1))) = 0 := by
    filter_upwards [hae_tg] with W_in hW
    have hw_ne : (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U₀))) Vc *
        wilsonBoltzmann4D s β
          (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U₀)))) ≠ 0 :=
      (mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)).ne'
    have hχ0 : χ (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U₀))) = 0 :=
      (mul_eq_zero.mp hW).resolve_left hw_ne
    rwa [hχ_in_indep W_in (fun _ ↦ 1) (regOutProj hNf Λ U₀)]
  have hS₀_zero : ∀ U' : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S₀
        (fun V ↦ F V * χ V) Vc U' = 0 := fun U' ↦ by
    have hχ_patch_int : (∫ u : Subtype S₀ → G, χ (patchLinks S₀ u U')
        ∂(Measure.pi fun _ : Subtype S₀ ↦ probHaar G)) = 0 := by
      rw [integral_patchLinks_regNonTree_eq_treeGauge G hNf Λ hχ_inv U']
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_χ_in] with W_in hW
      rwa [hχ_in_indep W_in (regOutProj hNf Λ U') (fun _ ↦ 1)]
    have hpatch_c : Continuous (fun u : Subtype S₀ → G ↦ patchLinks S₀ u U') :=
      (continuous_patchLinks_pair G S₀).comp ((continuous_const (y := U')).prodMk continuous_id)
    have hint_u : Integrable (fun u : Subtype S₀ → G ↦ χ (patchLinks S₀ u U'))
        (Measure.pi fun _ : Subtype S₀ ↦ probHaar G) := by
      refine Integrable.mono' (integrable_const (|Bχ|))
        (hχ_m.comp hpatch_c.measurable).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hχ_b _).trans (le_abs_self Bχ)
    have hae_u : ∀ᵐ u ∂(Measure.pi fun _ : Subtype S₀ ↦ probHaar G),
        χ (patchLinks S₀ u U') = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun u ↦ hχ_nn _) hint_u).mp hχ_patch_int
    unfold stepSetIntegral
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_u] with u hu
    change _ * _ * (F (patchLinks S₀ u U') * χ (patchLinks S₀ u U')) = 0
    rw [hu, mul_zero, mul_zero]
  let S_d : Link4D Nf → Prop := fun e ↦ S e ∧ ¬ S₀ e
  have hdisj : ∀ e : Link4D Nf, S₀ e → ¬ S_d e := fun _ h0 hd ↦ hd.2 h0
  have hiff : ∀ e : Link4D Nf, (S₀ e ∨ S_d e) ↔ S e := fun e ↦
    ⟨fun h ↦ h.elim (hsub e) And.left,
     fun hS ↦ if h0 : S₀ e then Or.inl h0 else Or.inr ⟨hS, h0⟩⟩
  have hFχ_b : ∀ V, |F V * χ V| ≤ |BF| * |Bχ| := fun V ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hF_b V).trans (le_abs_self BF)) ((hχ_b V).trans (le_abs_self Bχ))
      (abs_nonneg _) (abs_nonneg _)
  obtain ⟨_, he_u⟩ := stepSetIntegral_union_eq_of_measurable G hs a β S₀ S_d hdisj
    (h := fun U' ↦ F U' * χ U') (hF_m.mul hχ_m) hFχ_b Vc U
  have hIS : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S
      (fun U' ↦ F U' * χ U') Vc U = 0 := by
    rw [← stepSetIntegral_congr_set G s a β _ S hiff (fun U' ↦ F U' * χ U') Vc U, he_u]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun u_d ↦ hS₀_zero _)
  refine ⟨hIS, ?_⟩
  rw [stepSetCondExpect_eq_div, hIS, zero_div]

/-- **`NBAC2` (`cleanBallGroupCutoff4D`).**
    Canonical buffered clean-ball `{0, 1}` cutoff `1_{B₀} * regBufferCleanLift4D` on
    `B₀ = concentricBlockAnnulus4D z₀ 0 (n + 1)` around `canonicalCoarseBg hNf Vc`. -/
def cleanBallGroupCutoff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    (Vc : Link4D Nc → G) (r_sf r_plaq r_align : ℝ) (U : Link4D Nf → G) : ℝ :=
  let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
  let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
    regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U

/-- **`NBAC2` (`cleanBallRefCenter4D`).**
    Unconditional coarse-dependent reference center of a centre-block pickup `Ψ_in` on
    `S₁ = regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀)` at `U₀ = 1` (well-defined for
    every `Vc : Link4D Nc → G`, returning `0` if the cutoff integral vanishes). -/
def cleanBallRefCenter4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    (a_ker β r_sf r_plaq r_align : ℝ)
    (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
    (Vc : Link4D Nc → G) : ℝ :=
  let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
  let S₁ := regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀)
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
  let den := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
    S₁ χ₀ Vc (fun _ ↦ 1)
  if den = 0 then 0
  else
    stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      S₁ (fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e)) * χ₀ U) Vc (fun _ ↦ 1) / den

/-- **`NBAC2` (`cleanBallRefCenter4D_locality_and_bound`).**
    For every `Vc`, `|cleanBallRefCenter4D| ≤ BΨ` whenever `|Ψ_in| ≤ BΨ` (`0 ≤ r_sf < chart`), and
    `cleanBallRefCenter4D` depends on `Vc` exclusively through coarse links `ℓ` with
    `coarseLinkMinShellDist z₀ ℓ ≤ n + 3`. -/
theorem cleanBallRefCenter4D_locality_and_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    (a_ker β r_sf r_plaq r_align : ℝ)
    (hrsf_pos : 0 < r_sf)
    (hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    {Ψ_in : (Link4D Nf → carrierRange L) → ℝ} {BΨ : ℝ}
    (hΨ_c : Continuous Ψ_in)
    (hΨ_bd : ∀ U_H, |Ψ_in U_H| ≤ BΨ)
    (hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G,
        Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
          Ψ_in (fun e ↦ carrierOnto L (U e))) :
    (∀ Vc : Link4D Nc → G,
      |cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc| ≤ BΨ) ∧
    (∀ Vc₁ Vc₂ : Link4D Nc → G,
      (∀ ℓ : Link4D Nc, coarseLinkMinShellDist z₀ ℓ ≤ n + 3 → Vc₁ ℓ = Vc₂ ℓ) →
      cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc₁ =
        cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc₂) := by
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
  let Λ₁ := B₀ ∪ regTwoBlockBuffer4D Nc B₀
  let S₁ := regNonTreeLinkSet hNf Λ₁
  let Φ : (Link4D Nf → G) → ℝ := fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  refine ⟨fun Vc ↦ ?_, fun Vc₁ Vc₂ hV ↦ ?_⟩
  · unfold cleanBallRefCenter4D
    dsimp only
    let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
    let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
    let den := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      S₁ χ₀ Vc (fun _ ↦ 1)
    by_cases hden : den = 0
    · rw [ite_pos_nbac hden, abs_zero]; exact hB0
    · rw [ite_neg_nbac hden]
      have h1B_m : MeasurableSet (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf) :=
        (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf B₀ (a_ker * β) β W_bg
          hrsf_pos hr_lt_chart).1
      obtain ⟨hκh_m, hκh_b, hκ_nn, _, _, _⟩ :=
        regBufferCleanCutoff4D_props L hNf B₀ W_bg Vc r_plaq r_align
      have hχ₀_m : Measurable χ₀ := (measurable_const.indicator h1B_m).mul hκh_m
      have hχ₀_nn : ∀ U, 0 ≤ χ₀ U := fun U ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U) (hκ_nn _)
      have hχ₀_b : ∀ U, |χ₀ U| ≤ 1 := fun U ↦ by
        dsimp only [χ₀, cleanBallGroupCutoff4D]; rw [abs_mul]
        have hi : |(regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U| ≤
            1 := by
          by_cases h : U ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
          · rw [Set.indicator_of_mem h, abs_one]
          · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
        exact (mul_le_of_le_one_right (abs_nonneg _) (hκh_b U)).trans hi
      have hden_nn : 0 ≤ den := by
        have h0 := stepSetIntegral_mono G hs_c (a_ker * β) β S₁ measurable_const hχ₀_m
          (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hχ₀_b hχ₀_nn Vc (fun _ ↦ 1)
        rwa [stepSetIntegral_const, mul_zero] at h0
      have hden_pos : 0 < den := lt_of_le_of_ne hden_nn (Ne.symm hden)
      have hΦχ_b : ∀ U, |Φ U * χ₀ U| ≤ BΨ := fun U ↦ by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U)).trans (hΨ_bd _)
      have hhi := stepSetIntegral_mono G hs_c (a_ker * β) β S₁
        (h₁ := fun U ↦ Φ U * χ₀ U) (h₂ := fun U ↦ BΨ * χ₀ U)
        (hΦ_c.measurable.mul hχ₀_m) (hχ₀_m.const_mul BΨ) hΦχ_b
        (B₂ := BΨ) (fun U ↦ by
          rw [abs_mul, abs_of_nonneg hB0]
          exact (mul_le_of_le_one_right hB0 (hχ₀_b U)))
        (fun U ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΨ_bd _)) (hχ₀_nn U))
        Vc (fun _ ↦ 1)
      rw [stepSetIntegral_const_mul] at hhi
      have hlo := stepSetIntegral_mono G hs_c (a_ker * β) β S₁
        (h₁ := fun U ↦ (-BΨ) * χ₀ U) (h₂ := fun U ↦ Φ U * χ₀ U)
        (hχ₀_m.const_mul (-BΨ)) (hΦ_c.measurable.mul hχ₀_m)
        (B₁ := BΨ) (fun U ↦ by
          rw [abs_mul, abs_neg, abs_of_nonneg hB0]
          exact (mul_le_of_le_one_right hB0 (hχ₀_b U)))
        hΦχ_b
        (fun U ↦ mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hΨ_bd _)) (hχ₀_nn U))
        Vc (fun _ ↦ 1)
      rw [stepSetIntegral_const_mul] at hlo
      change |stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        S₁ (fun U ↦ Φ U * χ₀ U) Vc (fun _ ↦ 1) / den| ≤ BΨ
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hΛ₁_dist : ∀ z ∈ Λ₁, siteInfDist z₀ z ≤ n + 3 := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hB | hbuf
      · have h1 := (Finset.mem_filter.mp hB).2.2; omega
      · obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hbuf
        obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hcol2
        have h1 := (Finset.mem_filter.mp hw).2.2
        have hzw' : siteInfDist w z ≤ 2 := by rwa [siteInfDist_symm]
        have htri := siteInfDist_triangle z₀ w z
        omega
    let W_bg₁ : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc₁ u.1
    let W_bg₂ : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc₂ u.1
    have hWbg_eq : W_bg₁ = W_bg₂ := by
      funext u
      dsimp only [W_bg₁, W_bg₂]
      unfold canonicalCoarseBg
      dsimp only
      cases ((blockSiteEquiv hNf).symm u.1.1.1).2 u.1.1.2
      · rfl
      · dsimp only [Bool.cond_true]
        apply hV
        have hfb : ((blockSiteEquiv hNf).symm u.1.1.1).1 = fineBlock4D hNf u.1.1.1 := rfl
        rw [hfb]
        have hu := (Finset.mem_filter.mp u.2).2.2
        unfold coarseLinkMinShellDist; dsimp only; omega
    have hEV_eq : regBufferCleanEvent4D L hNf B₀ W_bg₁ Vc₁ r_plaq r_align =
        regBufferCleanEvent4D L hNf B₀ W_bg₂ Vc₂ r_plaq r_align := by
      rw [hWbg_eq]
      ext b
      refine and_congr Iff.rfl (forall_congr' fun ℓ ↦ imp_congr_right fun hℓ ↦ ?_)
      have hmin : coarseLinkMinShellDist z₀ ℓ ≤ n + 3 := by
        rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
        · have hd := (Finset.mem_filter.mp h1).2.2
          unfold coarseLinkMinShellDist; omega
        · have hd := (Finset.mem_filter.mp h2).2.2
          unfold coarseLinkMinShellDist; omega
      rw [hV ℓ hmin]
    have hχ_eq : cleanBallGroupCutoff4D L hNf z₀ n Vc₁ r_sf r_plaq r_align =
        cleanBallGroupCutoff4D L hNf z₀ n Vc₂ r_sf r_plaq r_align := by
      funext U
      change (regNonTreeChartEvent4D L hNf B₀ W_bg₁ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
          (regBufferCleanEvent4D L hNf B₀ W_bg₁ Vc₁ r_plaq r_align).indicator (fun _ ↦ (1 : ℝ))
            (fun u ↦ treeGaugeFixedNonTree hNf U u.1) =
        (regNonTreeChartEvent4D L hNf B₀ W_bg₂ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
          (regBufferCleanEvent4D L hNf B₀ W_bg₂ Vc₂ r_plaq r_align).indicator (fun _ ↦ (1 : ℝ))
            (fun u ↦ treeGaugeFixedNonTree hNf U u.1)
      rw [hEV_eq, hWbg_eq]
    have hone_ext : (fun _ : Link4D Nf ↦ (1 : G)) =
        extendTreeOne (fun _ : NonTreeLink4D Nc Nf ↦ (1 : G)) := by
      funext e; unfold extendTreeOne
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) <;> simp [he]
    have hout_one : regOutProj hNf Λ₁ (fun _ : Link4D Nf ↦ (1 : G)) = fun _ ↦ (1 : G) := by
      funext v; unfold regOutProj
      rw [hone_ext, congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) v.1]
    let S_in : Finset (Link4D Nc) :=
      Finset.univ.filter fun ℓ ↦ coarseLinkMinShellDist z₀ ℓ ≤ n + 3
    let S_out : Finset (Link4D Nc) :=
      Finset.univ.filter fun ℓ ↦ ¬ coarseLinkMinShellDist z₀ ℓ ≤ n + 3
    let C_out : (Link4D Nc → G) → ℝ := fun Vc ↦
      ∏ ℓ ∈ S_out,
        stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β) (fun _ : Link4D Nf ↦ (1 : G)) ℓ (Vc ℓ)
    have hCout_pos : ∀ Vc, 0 < C_out Vc := fun Vc ↦
      Finset.prod_pos fun ℓ _ ↦
        stapledLinkKer_pos G hs_c (a_ker * β) (fun _ : Link4D Nf ↦ (1 : G)) ℓ (Vc ℓ)
    have hker_split : ∀ (Vc : Link4D Nc → G) (W_in : NonTreeIn4D Nc Nf hNf Λ₁ → G),
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β)
            (extendTreeOne (patchNonTree hNf Λ₁ W_in (fun _ ↦ 1))) Vc =
          C_out Vc * ∏ ℓ ∈ S_in,
            stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β)
              (extendTreeOne (patchNonTree hNf Λ₁ W_in (fun _ ↦ 1))) ℓ (Vc ℓ) :=
      fun Vc W_in ↦ by
        unfold stapledBlockKer
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun ℓ : Link4D Nc ↦ coarseLinkMinShellDist z₀ ℓ ≤ n + 3), mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
        have hgt : ¬ coarseLinkMinShellDist z₀ ℓ ≤ n + 3 := (Finset.mem_filter.mp hℓ).2
        refine (stapledLinkKer_congr_pair G hNf L.carrier.wilsonPlaq (a_ker * β) ℓ
          (fun ef hef ↦ ?_) (Vc ℓ)).2.2
        have hnot_Λ₁ : fineBlock4D hNf ef.1 ∉ Λ₁ := fun hm ↦ by
          have hd := hΛ₁_dist _ hm
          unfold coarseLinkMinShellDist at hgt
          rcases hef with h1 | h2
          · rw [h1] at hd; omega
          · rw [h2] at hd; omega
        unfold extendTreeOne
        by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_pos_nbac hnt]
          unfold patchNonTree
          rw [dite_neg_nbac hnot_Λ₁]
        · rw [dite_neg_nbac hnt]
    have hχ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
        ∀ U : Link4D Nf → G,
          cleanBallGroupCutoff4D L hNf z₀ n Vc₁ r_sf r_plaq r_align (gaugeTransform4D γ U) =
            cleanBallGroupCutoff4D L hNf z₀ n Vc₁ r_sf r_plaq r_align U := fun γ hγ U ↦ by
      unfold cleanBallGroupCutoff4D
      have htg := (treeGaugeFixedNonTree_props G hNf).2.1 γ hγ U
      have hmem : gaugeTransform4D γ U ∈ regNonTreeChartEvent4D L hNf B₀ W_bg₁ r_sf ↔
          U ∈ regNonTreeChartEvent4D L hNf B₀ W_bg₁ r_sf := by
        unfold regNonTreeChartEvent4D; simp only [Set.mem_ofPred_eq, htg]
      have hi : (regNonTreeChartEvent4D L hNf B₀ W_bg₁ r_sf).indicator (fun _ ↦ (1 : ℝ))
            (gaugeTransform4D γ U) =
          (regNonTreeChartEvent4D L hNf B₀ W_bg₁ r_sf).indicator (fun _ ↦ (1 : ℝ)) U := by
        by_cases hU : U ∈ regNonTreeChartEvent4D L hNf B₀ W_bg₁ r_sf
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hmem.mpr hU)]
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h ↦ hU (hmem.mp h))]
      have hκ := (regBufferCleanCutoff4D_props L hNf B₀ W_bg₁ Vc₁ r_plaq r_align).2.2.2.1 γ hγ U
      dsimp only [B₀, W_bg₁] at hi hκ ⊢
      rw [hi, hκ]
    have hfactor : ∀ (F : (Link4D Nf → G) → ℝ),
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U, F (gaugeTransform4D γ U) = F U) →
        C_out Vc₂ * stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ F Vc₁ (fun _ ↦ 1) =
          C_out Vc₁ * stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ F Vc₂ (fun _ ↦ 1) := fun F hF_inv ↦ by
      rw [stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ₁ hs_c hs_conj
          (a_ker * β) β hF_inv Vc₁ (fun _ ↦ 1),
        stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ₁ hs_c hs_conj
          (a_ker * β) β hF_inv Vc₂ (fun _ ↦ 1),
        hout_one]
      unfold regTreeGaugeIntegral
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun W_in ↦ ?_)
      dsimp only
      rw [hker_split Vc₁ W_in, hker_split Vc₂ W_in]
      have hprod_in : (∏ ℓ ∈ S_in,
            stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β)
              (extendTreeOne (patchNonTree hNf Λ₁ W_in (fun _ ↦ 1))) ℓ (Vc₁ ℓ)) =
          ∏ ℓ ∈ S_in,
            stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β)
              (extendTreeOne (patchNonTree hNf Λ₁ W_in (fun _ ↦ 1))) ℓ (Vc₂ ℓ) :=
        Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [hV ℓ (Finset.mem_filter.mp hℓ).2]
      rw [hprod_in]
      ring
    unfold cleanBallRefCenter4D
    dsimp only [B₀, S₁, Λ₁] at hχ_eq hfactor ⊢
    rw [← hχ_eq]
    let χ₁ := cleanBallGroupCutoff4D L hNf z₀ n Vc₁ r_sf r_plaq r_align
    have hc1_ne := (hCout_pos Vc₁).ne'
    have hc2_ne := (hCout_pos Vc₂).ne'
    let d1 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      S₁ χ₁ Vc₁ (fun _ ↦ 1)
    let d2 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      S₁ χ₁ Vc₂ (fun _ ↦ 1)
    let n1 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      S₁ (fun U ↦ Φ U * χ₁ U) Vc₁ (fun _ ↦ 1)
    let n2 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      S₁ (fun U ↦ Φ U * χ₁ U) Vc₂ (fun _ ↦ 1)
    have hd_rel : C_out Vc₂ * d1 = C_out Vc₁ * d2 := hfactor χ₁ hχ_inv
    have hn_rel : C_out Vc₂ * n1 = C_out Vc₁ * n2 := hfactor (fun U ↦ Φ U * χ₁ U) (fun γ hγ U ↦ by
      dsimp only [Φ, χ₁]; rw [hΨ_inv γ hγ U, hχ_inv γ hγ U])
    change (if d1 = 0 then 0 else n1 / d1) = (if d2 = 0 then 0 else n2 / d2)
    have hd_iff : d1 = 0 ↔ d2 = 0 := by
      constructor
      · intro h0
        have h : C_out Vc₁ * d2 = 0 := by rw [← hd_rel, h0, mul_zero]
        exact (mul_eq_zero.mp h).resolve_left hc1_ne
      · intro h0
        have h : C_out Vc₂ * d1 = 0 := by rw [hd_rel, h0, mul_zero]
        exact (mul_eq_zero.mp h).resolve_left hc2_ne
    by_cases hd1 : d1 = 0
    · rw [ite_pos_nbac hd1, ite_pos_nbac (hd_iff.mp hd1)]
    · have hd2 : d2 ≠ 0 := fun h ↦ hd1 (hd_iff.mpr h)
      rw [ite_neg_nbac hd1, ite_neg_nbac hd2, div_eq_div_iff hd1 hd2]
      have hmul : (C_out Vc₂ * n1) * (C_out Vc₁ * d2) =
          (C_out Vc₁ * n2) * (C_out Vc₂ * d1) := by rw [hn_rel, hd_rel]
      have hsub : (C_out Vc₁ * C_out Vc₂) * (n1 * d2 - n2 * d1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero hc1_ne hc2_ne))

/-- **`NBAC2` (`concentricBlockBall_buffered_stepSetCondExpect_centred_allVc`).**
    All-`Vc` superset-enlarged centred clean-ball reduction: for **every** `Vc : Link4D Nc → G`
    (with zero positivity premise on the cutoff integral), **every** `U : Link4D Nf → G`, and
    **every** decidable superset `S` of `regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀)`,
    `|stepSetCondExpect ... S ((Φ - cleanBallRefCenter4D Vc) * χ₀) Vc U| ≤ ε₁` with `β`-free
    `ε₁ = L_G * chainSlopeConst κ ℓ_c lam n / κ`. -/
theorem concentricBlockBall_buffered_stepSetCondExpect_centred_allVc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 (n + 1))) e →
          S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam n / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
        let c₀ := cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc
        (∀ y y' : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (y j - y' j) ^ 2)) →
        |c₀| ≤ BΨ ∧
        ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
            (fun U' ↦ (Ψ_in (fun e ↦ carrierOnto L (U' e)) - c₀) * χ₀ U') Vc U| ≤ ε₁ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hccb2⟩ :=
    concentricBlockBall_stepSetCondExpect_centred_le L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BΨ L_G Vc Ψ_in S _
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub
    B₀ W_bg D κ ℓ_c lam ε₁ χ₀ c₀ hΨ_lip
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hc₀_bd : |c₀| ≤ BΨ :=
    (cleanBallRefCenter4D_locality_and_bound L hNf z₀ n a_ker β r_sf r_plaq r_align
      hrsf_pos hr_lt_chart hΨ_c hΨ_bd hΨ_inv).1 Vc
  refine ⟨hc₀_bd, fun U ↦ ?_⟩
  let Λ_buf := regTwoBlockBuffer4D Nc B₀
  let K := regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
  let S₁ := regNonTreeLinkSet hNf (B₀ ∪ Λ_buf)
  let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hκ_pos_nn : 0 < κ := by
    have hc : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    have hk : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hbc : 0 ≤ (β / 8) * sharpNonTreeCoercivityConst a_ker :=
      mul_nonneg (by linarith) hc.le
    change 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
    linarith
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hε₁_nn : 0 ≤ ε₁ :=
    div_nonneg (mul_nonneg hLG (chainSlopeConst_nonneg hκ_pos_nn hℓ_nn hlam_nn n)) hκ_pos_nn.le
  have h1B_m : MeasurableSet (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf B₀ (a_ker * β) β W_bg
      hrsf_pos hr_lt_chart).1
  obtain ⟨hκh_m, hκh_b, hκ_nn, _, _, hκ_clean⟩ :=
    regBufferCleanCutoff4D_props L hNf B₀ W_bg Vc r_plaq r_align
  have hχ₀_m : Measurable χ₀ := (measurable_const.indicator h1B_m).mul hκh_m
  have hχ₀_nn : ∀ U', 0 ≤ χ₀ U' := fun U' ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U') (hκ_nn _)
  have hχ₀_le1 : ∀ U', χ₀ U' ≤ 1 := fun U' ↦ by
    dsimp only [χ₀, cleanBallGroupCutoff4D]
    have h1 : (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' ≤ 1 := by
      by_cases h : U' ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact zero_le_one
    have h2 : regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U' ≤ 1 :=
      (le_abs_self _).trans (hκh_b U')
    nlinarith [Set.indicator_nonneg (s := regNonTreeChartEvent4D L hNf B₀ W_bg r_sf)
      (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) U', hκ_nn (fun u ↦ treeGaugeFixedNonTree hNf U' u.1)]
  have hχ₀_b : ∀ U', |χ₀ U'| ≤ 1 := fun U' ↦ by
    rw [abs_of_nonneg (hχ₀_nn U')]; exact hχ₀_le1 U'
  have hχ₀_loc : TreeGaugeLocalOn4D hNf (B₀ ∪ Λ_buf) χ₀ := fun {U₁ U₂} hagree ↦ by
    dsimp only [χ₀, cleanBallGroupCutoff4D]
    have hmem : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf ↔
        U₂ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf := by
      unfold regNonTreeChartEvent4D
      refine forall_congr' fun w ↦ ?_
      rw [hagree w.1 (Finset.mem_union_left _ w.2)]
    have hi : (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₁ =
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₂ := by
      by_cases h1 : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem.mpr h2))]
    have hbuf : regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U₁ =
        regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U₂ := by
      unfold regBufferCleanLift4D
      congr 1; funext u
      exact hagree u.1 (Finset.mem_union_right _ u.2)
    rw [hi, hbuf]
  let den := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
    S₁ χ₀ Vc (fun _ ↦ 1)
  by_cases hden : den = 0
  · have hzero_all := (regNonTree_cutoff_zero_transfers_to_superset G hNf (B₀ ∪ Λ_buf)
      hs_c hs_conj (a_ker * β) β Vc (F := fun U' ↦ Φ U' - c₀)
      hχ₀_m (hΦ_c.sub continuous_const).measurable
      hχ₀_b (BF := 2 * BΨ) (fun U' ↦ (abs_sub _ _).trans
        (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd]))
      hχ₀_nn hχ₀_loc hden S hS_sub U).2
    change |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
      (fun U' ↦ (Φ U' - c₀) * χ₀ U') Vc U| ≤ ε₁
    rw [hzero_all, abs_zero]
    exact hε₁_nn
  · have hden_nn : 0 ≤ den := by
      have h0 := stepSetIntegral_mono G hs_c (a_ker * β) β S₁ measurable_const hχ₀_m
        (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hχ₀_b hχ₀_nn Vc (fun _ ↦ 1)
      rwa [stepSetIntegral_const, mul_zero] at h0
    have hden_pos : 0 < den := lt_of_le_of_ne hden_nn (Ne.symm hden)
    have hK_m := measurableSet_regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
    have hpos_of_mem : ∀ b ∈ K,
        0 < regBufferCleanCutoff4D L hNf B₀ W_bg Vc r_plaq r_align b := fun b hb ↦ by
      unfold regBufferCleanCutoff4D; rw [Set.indicator_of_mem hb]; exact zero_lt_one
    have hccb_inst := (hccb2 hNf z₀ n W_bg Λ_buf (∅ : Finset (Site4D Nc)) K Vc Ψ_in
      (disjoint_regTwoBlockBuffer4D Nc B₀) hK_m
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
      (fun b hb W p hp ↦ (hκ_clean b (hpos_of_mem b hb) W).1 p hp)
      (fun b hb W ℓ hℓ η hη σ ↦ (hκ_clean b (hpos_of_mem b hb) W).2 ℓ hℓ η hη σ)
      hΨ_c hLG hΨ_bd (fun {U₁ U₂} h ↦ hΨ_loc h)
      (Finset.disjoint_empty_right (B₀ ∪ Λ_buf)) hΨ_inv hΨ_lip).1
    rw [Finset.union_empty] at hccb_inst
    have hF₁_eq : (fun U' : Link4D Nf → G ↦
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun V ↦ Φ V) U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) =
        fun U' ↦ Φ U' * χ₀ U' := by
      funext U'
      have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
      rw [hbuf]
      dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
        K, B₀, W_bg, Λ_buf]
      by_cases hU : U' ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; ring
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]; ring
    have hG₁_eq : (fun U' : Link4D Nf → G ↦
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) = χ₀ := by
      funext U'
      have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
      rw [hbuf]
      dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
        K, B₀, W_bg, Λ_buf]
      ring
    rw [hF₁_eq, hG₁_eq] at hccb_inst
    have hbilin_S₁ : ∀ V₁ V₂ : Link4D Nf → G,
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ (fun U' ↦ Φ U' * χ₀ U') Vc V₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ χ₀ Vc V₂ ≤
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ (fun U' ↦ (Φ U' + ε₁) * χ₀ U') Vc V₂ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ χ₀ Vc V₁ := fun V₁ V₂ ↦ by
      have hexp : (fun U' : Link4D Nf → G ↦ (Φ U' + ε₁) * χ₀ U') =
          fun U' ↦ Φ U' * χ₀ U' + ε₁ * χ₀ U' := by funext U'; ring
      rw [hexp, stepSetIntegral_add G hs_c (a_ker * β) β S₁
          (h₁ := fun U' ↦ Φ U' * χ₀ U') (h₂ := fun U' ↦ ε₁ * χ₀ U')
          (hΦ_c.measurable.mul hχ₀_m) (hχ₀_m.const_mul ε₁)
          (B₁ := BΨ) (fun U' ↦ by
            rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans (hΨ_bd _))
          (B₂ := ε₁) (fun U' ↦ by
            rw [abs_mul, abs_of_nonneg hε₁_nn]; exact mul_le_of_le_one_right hε₁_nn (hχ₀_b U'))
          Vc V₂,
        stepSetIntegral_const_mul]
      linarith [hccb_inst V₁ V₂]
    have hΦχ_b : ∀ U', |Φ U' * χ₀ U'| ≤ BΨ := fun U' ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans (hΨ_bd _)
    -- Step 1: evaluate at `(U_var, 1)` and `(1, U_var)` on `S₁`, giving `|(Φ - c₀) χ₀|` mean `≤ ε₁`
    have hc₀_val : c₀ =
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          S₁ (fun U' ↦ Φ U' * χ₀ U') Vc (fun _ ↦ 1) / den := by
      dsimp only [c₀, cleanBallRefCenter4D, B₀, S₁, Λ_buf, χ₀]
      exact ite_neg_nbac hden _ _
    have hS₁_pt : ∀ U_var : Link4D Nf → G,
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
          (fun U' ↦ (Φ U' - c₀) * χ₀ U') Vc U_var| ≤ ε₁ := fun U_var ↦ by
      have hb1 := hbilin_S₁ U_var (fun _ ↦ 1)
      have hb2 := hbilin_S₁ (fun _ ↦ 1) U_var
      have hexp : ∀ V : Link4D Nf → G,
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            (fun U' ↦ (Φ U' + ε₁) * χ₀ U') Vc V =
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            (fun U' ↦ Φ U' * χ₀ U') Vc V +
          ε₁ * stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            χ₀ Vc V := fun V ↦ by
        have hf : (fun U' : Link4D Nf → G ↦ (Φ U' + ε₁) * χ₀ U') =
            fun U' ↦ Φ U' * χ₀ U' + ε₁ * χ₀ U' := by funext U'; ring
        rw [hf, stepSetIntegral_add G hs_c (a_ker * β) β S₁
            (h₁ := fun U' ↦ Φ U' * χ₀ U') (h₂ := fun U' ↦ ε₁ * χ₀ U')
            (hΦ_c.measurable.mul hχ₀_m) (hχ₀_m.const_mul ε₁) hΦχ_b
            (B₂ := ε₁) (fun U' ↦ by
              rw [abs_mul, abs_of_nonneg hε₁_nn]; exact mul_le_of_le_one_right hε₁_nn (hχ₀_b U'))
            Vc V,
          stepSetIntegral_const_mul]
      rw [hexp (fun _ ↦ 1)] at hb1
      rw [hexp U_var] at hb2
      let a_u := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        (fun U' ↦ Φ U' * χ₀ U') Vc U_var
      let g_u := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        χ₀ Vc U_var
      let a_0 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        (fun U' ↦ Φ U' * χ₀ U') Vc (fun _ ↦ 1)
      let P_u := stepSetPartition G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        Vc U_var
      have hPu_pos : 0 < P_u := stepSetPartition_pos G hs_c (a_ker * β) β S₁ Vc U_var
      have hgu_le_Pu : g_u ≤ P_u := by
        dsimp only [g_u, P_u]
        rw [stepSetPartition_eq_stepSetIntegral]
        exact stepSetIntegral_mono G hs_c (a_ker * β) β S₁ hχ₀_m measurable_const
          hχ₀_b (B₂ := 1) (fun _ ↦ le_of_eq abs_one) hχ₀_le1 Vc U_var
      have hsub_fn : (fun U' : Link4D Nf → G ↦ (Φ U' - c₀) * χ₀ U') =
          fun U' ↦ Φ U' * χ₀ U' + (-c₀) * χ₀ U' := by funext U'; ring
      rw [hsub_fn, stepSetCondExpect_add G hs_c (a_ker * β) β S₁
          (h₁ := fun U' ↦ Φ U' * χ₀ U') (h₂ := fun U' ↦ (-c₀) * χ₀ U')
          (hΦ_c.measurable.mul hχ₀_m) (hχ₀_m.const_mul (-c₀)) hΦχ_b
          (B₂ := BΨ) (fun U' ↦ by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans
              ((abs_neg c₀).le.trans hc₀_bd))
          Vc U_var,
        stepSetCondExpect_const_mul, stepSetCondExpect_eq_div, stepSetCondExpect_eq_div]
      change |a_u / P_u + (-c₀) * (g_u / P_u)| ≤ ε₁
      rw [hc₀_val]
      have hid : a_u / P_u + (-(a_0 / den)) * (g_u / P_u) =
          (a_u * den - a_0 * g_u) / (den * P_u) := by
        have hd_ne := hden_pos.ne'
        have hp_ne := hPu_pos.ne'
        field_simp
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos hden_pos hPu_pos),
        div_le_iff₀ (mul_pos hden_pos hPu_pos)]
      have habs : |a_u * den - a_0 * g_u| ≤ ε₁ * (den * g_u) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgu_le_Pu hden_pos.le) hε₁_nn)
    -- Step 2: pass from `S₁` to any superset `S` by `stepSetCondExpect_tower` (Root 914 `NST1`)
    have hg_m : Measurable (fun U' : Link4D Nf → G ↦ (Φ U' - c₀) * χ₀ U') :=
      (hΦ_c.sub continuous_const).measurable.mul hχ₀_m
    have hg_b : ∀ U' : Link4D Nf → G, |(Φ U' - c₀) * χ₀ U'| ≤ 2 * BΨ := fun U' ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans
        ((abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd]))
    rw [← stepSetCondExpect_tower G hs_c (a_ker * β) β S₁ S hS_sub hg_m hg_b Vc U]
    exact abs_stepSetCondExpect_le G hs_c (a_ker * β) β S
      (measurable_stepSetCondExpect G hs_c (a_ker * β) β S₁ hg_m Vc) hS₁_pt Vc U

/-!
## Section 3 (NBAC3): Nested Ball-plus-Stride-Annulus Link Slices and All-Vc Annular Step
-/

/-- **`NBAC3` (`nestedBallAnnulusBlockRegion4D`).**
    Increasing family of coarse block regions around `z₀`: `0 ↦ ∅`,
    `1 ↦ { z | siteInfDist z₀ z ≤ n + 3 }` (covering `B₀ ∪ regTwoBlockBuffer4D Nc B₀`), and
    `k + 2 ↦ { z | siteInfDist z₀ z ≤ idx k * (n + 9) + n + 3 }` for an increasing annular group
    schedule `idx : ℕ → ℕ`. -/
def nestedBallAnnulusBlockRegion4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (idx : ℕ → ℕ) : ℕ → Finset (Site4D Nc)
  | 0 => ∅
  | 1 => Finset.univ.filter fun z ↦ siteInfDist z₀ z ≤ n + 3
  | k + 2 => Finset.univ.filter fun z ↦ siteInfDist z₀ z ≤ idx k * (n + 9) + n + 3

/-- **`NBAC3` (`nestedBallAnnulusLinkSlice4D`).**
    Non-tree fine-link slice `regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m)`. -/
def nestedBallAnnulusLinkSlice4D {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (idx : ℕ → ℕ) (m : ℕ) : Link4D Nf → Prop :=
  regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m)

instance instDecidablePredNestedBallAnnulusLinkSlice4D {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (idx : ℕ → ℕ) (m : ℕ) :
    DecidablePred (nestedBallAnnulusLinkSlice4D hNf z₀ n idx m) :=
  instDecidablePredRegNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m)

private lemma nestedBallAnnulusBlockRegion4D_mono {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
    (h0 : 1 ≤ idx 0) (hinc : ∀ k : ℕ, idx k < idx (k + 1)) (m : ℕ) :
    nestedBallAnnulusBlockRegion4D z₀ n idx m ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (m + 1) := by
  cases m with
  | zero => exact Finset.empty_subset _
  | succ m' =>
      cases m' with
      | zero =>
          intro z hz
          have hd := (Finset.mem_filter.mp hz).2
          have hm := Nat.mul_le_mul_right (n + 9) h0
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
      | succ k =>
          intro z hz
          have hd := (Finset.mem_filter.mp hz).2
          have hm := Nat.mul_le_mul_right (n + 9) (hinc k).le
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩

/-- **`NBAC3` (`nestedBallAnnulusLinkSlice4D_mono`).**
    Whenever `1 ≤ idx 0` and `idx` is strictly increasing, `nestedBallAnnulusLinkSlice4D` grows
    monotonically with `m`. -/
theorem nestedBallAnnulusLinkSlice4D_mono {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
    (h0 : 1 ≤ idx 0) (hinc : ∀ k : ℕ, idx k < idx (k + 1))
    (m : ℕ) (e : Link4D Nf)
    (he : nestedBallAnnulusLinkSlice4D hNf z₀ n idx m e) :
    nestedBallAnnulusLinkSlice4D hNf z₀ n idx (m + 1) e :=
  ⟨he.1, nestedBallAnnulusBlockRegion4D_mono z₀ n h0 hinc m he.2⟩

/-- **`NBAC3` (`strideAnnulusGroupCutoff4D`).**
    Factorized `{0, 1}` chart-and-collar cutoff on the concentric annular shell group
    `Γ = concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1)` around `canonicalCoarseBg hNf Vc`. -/
def strideAnnulusGroupCutoff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n q : ℕ)
    (Vc : Link4D Nc → G) (r_sf r_plaq r_align : ℝ) (U : Link4D Nf → G) : ℝ :=
  let r_in := q * (n + 9)
  let Γ := concentricBlockAnnulus4D z₀ r_in (n + 1)
  let W_bg : NonTreeIn4D Nc Nf hNf Γ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
    annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U *
    annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U

/-- **`NBAC3` (`strideAnnulusGroup_stepSetCondExpect_two_sided`).**
    Unconditional all-`Vc` two-sided one-rung conditional ratio at step `k` (`m = k + 2`) of
    `nestedBallAnnulusLinkSlice4D`: for **every** `Vc` (requiring zero positivity premise on the
    cutoff integral) and every bounded measurable `F ≥ 0` whose tree-gauge value reads only
    `nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1)`, there exists `μ ≥ 0` such that
    `e^{-δ} μ E_{k+2}[χ] ≤ E_{k+2}[F χ] ≤ e^δ μ E_{k+2}[χ]` at every fine configuration `U`,
    with `δ = 2 * Ω_n` of `Γ = concentricBlockAnnulus4D z₀ (idx k * (n + 9)) (n + 1)`. -/
theorem strideAnnulusGroup_stepSetCondExpect_two_sided
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1)) (k : ℕ)
        {a_ker β r_sf r_plaq r_align BF : ℝ}
        (Vc : Link4D Nc → G)
        (F : (Link4D Nf → G) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Measurable F →
        (∀ U' : Link4D Nf → G, |F U'| ≤ BF) →
        (∀ U' : Link4D Nf → G, 0 ≤ F U') →
        (∀ {U₁ U₂ : Link4D Nf → G},
          (∀ w : NonTreeLink4D Nc Nf,
            fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1) →
            treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
          F U₁ = F U₂) →
        (∀ e : Link4D Nf, nestedBallAnnulusLinkSlice4D hNf z₀ n idx (k + 2) e → S e) →
        let r_in := idx k * (n + 9)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ_mod := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let δ := 2 * (chainSlopeConst κ_mod ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf)))
        let χ := strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
        Measurable χ ∧
        (∀ U', 0 ≤ χ U' ∧ χ U' ≤ 1) ∧
        (∀ {U₁ U₂ : Link4D Nf → G},
          (∀ w : NonTreeLink4D Nc Nf,
            fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2) →
            treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
          χ U₁ = χ U₂) ∧
        0 ≤ δ ∧
        ∃ μ : ℝ, 0 ≤ μ ∧
          ∀ U : Link4D Nf → G,
            Real.exp (-δ) * μ *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S χ Vc U ≤
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S (fun U' ↦ F U' * χ U') Vc U ∧
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S (fun U' ↦ F U' * χ U') Vc U ≤
              Real.exp δ * μ *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S χ Vc U := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hafmd5⟩ :=
    concentricBlockAnnulus_buffered_stepSetCondExpect_two_sided L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hinc k a_ker β r_sf r_plaq r_align BF Vc F S _
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hF_m hF_b hF_nn hF_loc_prev hS_sub
    r_in D κ_mod ℓ_c lam δ χ
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  let Γ := concentricBlockAnnulus4D z₀ r_in (n + 1)
  let Λ_i := annulusHoleBlocks4D z₀ r_in
  let Γ_bo := annulusOuterTwoBuffer4D z₀ r_in (n + 1)
  let W_bg : NonTreeIn4D Nc Nf hNf Γ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  let Λ_prev := nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1)
  let Λ_cur := nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2)
  have hprev_sub_hole : Λ_prev ⊆ Λ_i := by
    cases k with
    | zero =>
        intro z hz
        have hd := (Finset.mem_filter.mp hz).2
        have hm := Nat.mul_le_mul_right (n + 9) h0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by dsimp [r_in]; omega⟩
    | succ j =>
        intro z hz
        have hd := (Finset.mem_filter.mp hz).2
        have hm : (idx j + 1) * (n + 9) ≤ idx (j + 1) * (n + 9) :=
          Nat.mul_le_mul_right (n + 9) (hinc j)
        have hexp : (idx j + 1) * (n + 9) = idx j * (n + 9) + (n + 9) :=
          Nat.succ_mul (idx j) (n + 9)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by dsimp [r_in]; omega⟩
  have hΓ_sub_cur : Γ ⊆ Λ_cur := fun z hz ↦ by
    have hd := (Finset.mem_filter.mp hz).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
  have hi_sub_cur : Λ_i ⊆ Λ_cur := fun z hz ↦ by
    have hd := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
  have hbo_sub_cur : Γ_bo ⊆ Λ_cur := fun z hz ↦ by
    obtain ⟨hbuf, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hbuf
    obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hcol2
    have hdw := (Finset.mem_filter.mp hw).2.2
    have hwz : siteInfDist w z ≤ 2 := by rwa [siteInfDist_symm]
    have htri := siteInfDist_triangle z₀ w z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
  have h1Γ_m : MeasurableSet (regNonTreeChartEvent4D L hNf Γ W_bg r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ (a_ker * β) β W_bg
      hrsf_pos hr_lt_chart).1
  obtain ⟨hκin_m, hκout_m, hκin_b, hκout_b, hκin_nn, hκout_nn, _, _, _, _⟩ :=
    annulusInnerOuterCollarCutoff4D_props L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align
  have hχ_m : Measurable χ := ((measurable_const.indicator h1Γ_m).mul hκin_m).mul hκout_m
  have hχ_bounds : ∀ U', 0 ≤ χ U' ∧ χ U' ≤ 1 := fun U' ↦ by
    dsimp only [χ, strideAnnulusGroupCutoff4D]
    have h1_nn : 0 ≤ (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U'
    have h1_le : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' ≤ 1 := by
      by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact zero_le_one
    have h2_nn : 0 ≤ annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U' :=
      hκin_nn _
    have h2_le : annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U' ≤ 1 :=
      (le_abs_self _).trans (hκin_b U')
    have h3_nn : 0 ≤ annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U' :=
      hκout_nn _
    have h3_le : annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U' ≤ 1 :=
      (le_abs_self _).trans (hκout_b U')
    refine ⟨mul_nonneg (mul_nonneg h1_nn h2_nn) h3_nn, ?_⟩
    have h12 : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
        annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U' ≤ 1 :=
      (mul_le_of_le_one_right h1_nn h2_le).trans h1_le
    exact (mul_le_of_le_one_right (mul_nonneg h1_nn h2_nn) h3_le).trans h12
  have hχ_loc_cur : TreeGaugeLocalOn4D hNf Λ_cur χ := fun {U₁ U₂} hagree ↦ by
    dsimp only [χ, strideAnnulusGroupCutoff4D]
    have hmem : U₁ ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf ↔
        U₂ ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf := by
      unfold regNonTreeChartEvent4D
      refine forall_congr' fun w ↦ ?_
      rw [hagree w.1 (hΓ_sub_cur w.2)]
    have h1 : (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₁ =
        (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₂ := by
      by_cases hU : U₁ ∈ regNonTreeChartEvent4D L hNf Γ W_bg r_sf
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hmem.mp hU)]
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h ↦ hU (hmem.mpr h))]
    have h2 : annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U₁ =
        annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U₂ := by
      unfold annulusInnerCollarLift4D; congr 1; funext u
      exact hagree u.1 (hi_sub_cur u.2)
    have h3 : annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U₁ =
        annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg Vc r_plaq r_align U₂ := by
      unfold annulusOuterCollarLift4D; congr 1; funext u
      exact hagree u.1 (hbo_sub_cur u.2)
    dsimp only [r_in, Γ, W_bg] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hκ_pos_nn : 0 < κ_mod := by
    have hc : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    have hk : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hbc : 0 ≤ (β / 8) * sharpNonTreeCoercivityConst a_ker :=
      mul_nonneg (by linarith) hc.le
    change 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
    linarith
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]
    have hcs := chainSlopeConst_nonneg hκ_pos_nn hℓ_nn hlam_nn n
    positivity
  refine ⟨hχ_m, hχ_bounds, hχ_loc_cur, hδ_nn, ?_⟩
  let S_cur := nestedBallAnnulusLinkSlice4D hNf z₀ n idx (k + 2)
  have hχ_b : ∀ U', |χ U'| ≤ 1 := fun U' ↦ by
    rw [abs_of_nonneg (hχ_bounds U').1]; exact (hχ_bounds U').2
  let den_S := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
    S χ Vc (fun _ ↦ 1)
  by_cases hden_pos : 0 < den_S
  · have hF_inv := treeGaugeLocalOn4D_gaugeInv hNf hF_loc_prev
    have hdisj_Γi := (disjoint_annulus_hole_outerBuffer4D z₀ r_in (n + 1)).1
    have hF_afmd_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Γ → G)
        (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
        (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
        F (extendTreeOne (patchNonTree hNf Γ W_m (regGlueOut hNf Γ Λ_i W_i W_o))) =
          F (extendTreeOne (patchNonTree hNf Γ W_m' (regGlueOut hNf Γ Λ_i W_i W_o'))) :=
      fun W_m W_m' W_i W_o W_o' ↦ hF_loc_prev fun w hw ↦ by
        have hi : fineBlock4D hNf w.1.1 ∈ Λ_i := hprev_sub_hole hw
        have hnot_Γ : fineBlock4D hNf w.1.1 ∉ Γ := Finset.disjoint_right.mp hdisj_Γi hi
        rw [congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) w,
          congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) w]
        unfold patchNonTree
        rw [dite_neg_nbac hnot_Γ, dite_neg_nbac hnot_Γ,
          regGlueOut_of_mem hNf Γ Λ_i W_i W_o ⟨w, hnot_Γ⟩ hi,
          regGlueOut_of_mem hNf Γ Λ_i W_i W_o' ⟨w, hnot_Γ⟩ hi]
    have hsub_Γi : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (Γ ∪ Λ_i) e → S e := fun e he ↦
      hS_sub e ⟨he.1, (Finset.mem_union.mp he.2).elim (fun h ↦ hΓ_sub_cur h) (fun h ↦ hi_sub_cur h)⟩
    let μ₀ := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        S (fun U' ↦ F U' * χ U') Vc (fun _ ↦ 1) / den_S
    have hnum_nn : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        S (fun U' ↦ F U' * χ U') Vc (fun _ ↦ 1) := by
      have h0 := stepSetIntegral_mono G hs_c (a_ker * β) β S
        (h₁ := fun _ ↦ (0 : ℝ)) (h₂ := fun U' ↦ F U' * χ U')
        measurable_const (hF_m.mul hχ_m)
        (B₁ := 0) (fun _ ↦ le_of_eq abs_zero)
        (B₂ := |BF|) (fun U' ↦ by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hχ_b U')).trans
            ((hF_b U').trans (le_abs_self BF)))
        (fun U' ↦ mul_nonneg (hF_nn U') (hχ_bounds U').1) Vc (fun _ ↦ 1)
      rwa [stepSetIntegral_const, mul_zero] at h0
    refine ⟨μ₀, div_nonneg hnum_nn hden_pos.le, fun U ↦ ?_⟩
    have h2s := hafmd5 hNf z₀ r_in n W_bg Vc F S
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
      hF_m hF_b hF_nn hF_inv hF_afmd_loc hsub_Γi (fun _ ↦ 1) hden_pos U
    have h2s_hi : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        S (fun U' ↦ F U' * χ U') Vc U ≤
      Real.exp δ * μ₀ *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S χ Vc U :=
      h2s.1
    have h2s_lo : μ₀ *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S χ Vc U ≤
      Real.exp δ *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          S (fun U' ↦ F U' * χ U') Vc U :=
      h2s.2
    refine ⟨?_, h2s_hi⟩
    have hexp_inv := mul_le_mul_of_nonneg_left h2s_lo (Real.exp_pos (-δ)).le
    have hcancel : Real.exp (-δ) * (Real.exp δ *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          (fun U' ↦ F U' * χ U') Vc U) =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          (fun U' ↦ F U' * χ U') Vc U := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  · -- When `den_S ≤ 0`, `den_S = 0`; since `S_cur ⊆ S`, `stepSetIntegral S_cur χ = 0` at some
    -- `u_d`, hence `stepSetCondExpect S (F * χ) Vc U = 0` everywhere, so `μ = 0` works cleanly!
    have hden_nn : 0 ≤ den_S := by
      have h0 := stepSetIntegral_mono G hs_c (a_ker * β) β S measurable_const hχ_m
        (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hχ_b (fun U' ↦ (hχ_bounds U').1) Vc (fun _ ↦ 1)
      rwa [stepSetIntegral_const, mul_zero] at h0
    have hden_eq0 : den_S = 0 := le_antisymm (not_lt.mp hden_pos) hden_nn
    let S_d : Link4D Nf → Prop := fun e ↦ S e ∧ ¬ S_cur e
    have hdisj_d : ∀ e : Link4D Nf, S_cur e → ¬ S_d e := fun _ hc hd ↦ hd.2 hc
    have hiff : ∀ e : Link4D Nf, (S_cur e ∨ S_d e) ↔ S e := fun e ↦
      ⟨fun h ↦ h.elim (hS_sub e) And.left,
       fun hS ↦ if hc : S_cur e then Or.inl hc else Or.inr ⟨hS, hc⟩⟩
    obtain ⟨hi_d, he_d⟩ := stepSetIntegral_union_eq_of_measurable G hs_c (a_ker * β) β S_cur S_d
      hdisj_d hχ_m hχ_b Vc (fun _ ↦ 1)
    have hu_zero : ∫ u_d : Subtype S_d → G,
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S_cur χ Vc
          (patchLinks S_d u_d (fun _ ↦ 1))
        ∂(Measure.pi fun _ : Subtype S_d ↦ probHaar G) = 0 := by
      rw [← he_d, stepSetIntegral_congr_set G L.carrier.wilsonPlaq (a_ker * β) β _ S hiff]
      exact hden_eq0
    have hpi_d : IsProbabilityMeasure (Measure.pi fun _ : Subtype S_d ↦ probHaar G) :=
      inferInstance
    have hae_d : ∀ᵐ u_d ∂(Measure.pi fun _ : Subtype S_d ↦ probHaar G),
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S_cur χ Vc
          (patchLinks S_d u_d (fun _ ↦ 1)) = 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun u_d ↦ ?_) hi_d).mp hu_zero
      have h0 := stepSetIntegral_mono G hs_c (a_ker * β) β S_cur measurable_const hχ_m
        (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hχ_b (fun U' ↦ (hχ_bounds U').1) Vc
        (patchLinks S_d u_d (fun _ ↦ 1))
      rwa [stepSetIntegral_const, mul_zero] at h0
    obtain ⟨u_d₀, hu_d₀⟩ := hae_d.exists
    refine ⟨0, le_rfl, fun U ↦ ?_⟩
    have hzero_Fχ := (regNonTree_cutoff_zero_transfers_to_superset G hNf Λ_cur hs_c hs_conj
      (a_ker * β) β Vc hχ_m hF_m hχ_b hF_b (fun U' ↦ (hχ_bounds U').1) hχ_loc_cur
      hu_d₀ S hS_sub U).2
    rw [hzero_Fχ]
    simp

/-!
## Section 4 (NBAC4): Full 1-Ball + K-Annulus One-Rung Centred Contraction
-/

/-- **`NBAC4` (`jointRoughGroupProd4D`).**
    Cumulative product `(1 - χ₀) * ∏_{j < k} (1 - χ j)` of the rough-group indicators of the
    innermost ball group and the first `k` outer annular groups. -/
def jointRoughGroupProd4D {Ω : Type*}
    (χ₀ : Ω → ℝ) (χ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦ 1 - χ₀ ω
  | k + 1 => fun ω ↦ jointRoughGroupProd4D χ₀ χ k ω * (1 - χ k ω)

private lemma finiteK_rough_contraction_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    (m K : ℕ) {g χ : ℕ → Ω → ℝ} {μ_seq δ r_tail : ℕ → ℝ}
    (hg0a : T.Adm (g 0)) (hχa : ∀ k < K, T.Adm (χ k))
    (hg0 : ∀ ω, 0 ≤ g 0 ω)
    (hstep_def : ∀ k < K, ∀ ω : Ω, g (k + 1) ω = g k ω * (1 - χ k ω))
    (hχ : ∀ k < K, ∀ ω : Ω, 0 ≤ χ k ω ∧ χ k ω ≤ 1)
    (hμ : ∀ k < K, 0 ≤ μ_seq k) (hδ : ∀ k < K, 0 ≤ δ k)
    (hχ_half : ∀ k < K, (1 / 2 : ℝ) ≤ T.globalE (χ k))
    (hlo : ∀ k < K, ∀ ω₀ : Ω,
      Real.exp (-δ k) * μ_seq k * T.E (m + k) (χ k) ω₀ ≤
        T.E (m + k) (fun ω ↦ g k ω * χ k ω) ω₀)
    (hhi : ∀ k < K, ∀ ω₀ : Ω,
      T.E (m + k) (fun ω ↦ g k ω * χ k ω) ω₀ ≤
        Real.exp (δ k) * μ_seq k * T.E (m + k) (χ k) ω₀)
    {M : ℕ} (hM : m + K ≤ M) (ω₀ : Ω)
    (htail : ∀ k < K,
      |T.E M (fun ω ↦ 1 - χ k ω) ω₀ - T.globalE (fun ω ↦ 1 - χ k ω)| ≤ r_tail k) :
    (∀ j ≤ K, T.Adm (g j)) ∧
    |T.E M (g 0) ω₀ - T.globalE (g 0)| ≤
      (∑ k ∈ Finset.range K,
        (4 * Real.exp (δ k) * (Real.exp (δ k) - 1) +
          2 * Real.exp (δ k) * r_tail k) * T.globalE (g k)) +
      |T.E M (g K) ω₀ - T.globalE (g K)| := by
  have hg_adm_nn : ∀ j ≤ K, T.Adm (g j) ∧ ∀ ω, 0 ≤ g j ω := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨hg0a, hg0⟩
    | succ j ih =>
        intro hjK
        have hj_lt : j < K := Nat.lt_of_succ_le hjK
        obtain ⟨hadm_j, hnn_j⟩ := ih (Nat.le_of_lt hj_lt)
        have heq : g (j + 1) = fun ω ↦ g j ω * (1 - χ j ω) := funext (hstep_def j hj_lt)
        rw [heq]
        exact ⟨T.adm_mul hadm_j (T.adm_sub (T.adm_const 1) (hχa j hj_lt)),
          fun ω ↦ mul_nonneg (hnn_j ω) (by linarith [(hχ j hj_lt ω).2])⟩
  refine ⟨fun j hj ↦ (hg_adm_nn j hj).1, ?_⟩
  have hind : ∀ j ≤ K,
      |T.E M (g 0) ω₀ - T.globalE (g 0)| ≤
        (∑ k ∈ Finset.range j,
          (4 * Real.exp (δ k) * (Real.exp (δ k) - 1) +
            2 * Real.exp (δ k) * r_tail k) * T.globalE (g k)) +
        |T.E M (g j) ω₀ - T.globalE (g j)| := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hjK
        have hj_lt : j < K := Nat.lt_of_succ_le hjK
        have prev := ih (Nat.le_of_lt hj_lt)
        have hm_le : m + j ≤ M := by omega
        obtain ⟨hadm_j, hnn_j⟩ := hg_adm_nn j (Nat.le_of_lt hj_lt)
        have hsp := multiplicativeRoughStep_split_bound_on_class T (m + j)
          hadm_j (hχa j hj_lt) (hμ j hj_lt) (hδ j hj_lt) hnn_j (hχ j hj_lt)
          (hχ_half j hj_lt) (hlo j hj_lt) (hhi j hj_lt)
        have hbd := hsp.2 hm_le ω₀
        have hg_next : (fun ω ↦ g j ω * (1 - χ j ω)) = g (j + 1) :=
          funext fun ω ↦ (hstep_def j hj_lt ω).symm
        rw [hg_next] at hbd
        have hrt := htail j hj_lt
        have hge_nn : 0 ≤ T.globalE (g j) := by
          have h := T.globalE_mono (T.adm_const 0) hadm_j hnn_j
          rwa [T.globalE_const] at h
        have hμ_prod : |μ_seq j * (T.E M (fun ω ↦ 1 - χ j ω) ω₀ -
              T.globalE (fun ω ↦ 1 - χ j ω))| ≤
            (2 * Real.exp (δ j) * r_tail j) * T.globalE (g j) := by
          rw [abs_mul, abs_of_nonneg (hμ j hj_lt)]
          have hm1 := mul_le_mul hsp.1 hrt (abs_nonneg _)
            (mul_nonneg (by positivity) hge_nn)
          linarith [show (2 * Real.exp (δ j) * T.globalE (g j)) * r_tail j =
            (2 * Real.exp (δ j) * r_tail j) * T.globalE (g j) by ring]
        set X := T.E M (g j) ω₀ - T.globalE (g j)
        set Y := T.E M (g (j + 1)) ω₀ - T.globalE (g (j + 1))
        set Z := μ_seq j * (T.E M (fun ω ↦ 1 - χ j ω) ω₀ -
          T.globalE (fun ω ↦ 1 - χ j ω))
        have hid : X = (X - (Y - Z)) + Y - Z := by ring
        have htri : |X| ≤ |X - (Y - Z)| + |Y| + |Z| := by
          conv_lhs => rw [hid]
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [Finset.sum_range_succ]
        linarith
  exact hind K le_rfl

/-- **`NBAC4` (`nestedBallAnnulus_oneRung_centred_contraction`).**
    Full `1`-ball + `K`-annulus one-rung conditional-mean contraction on Root 914's
    `stepSetClassTower` (`K + 2 ≤ M`): whenever the `K` selected stride-`(n + 9)` annular groups
    `idx 0 < ... < idx (K - 1)` satisfy `(1 / 2) ≤ stepSetCondExpect S_top (χ k) Vc U_ref`
    (`k < K`), `|stepSetCondExpect S_M Φ Vc U - stepSetCondExpect S_top Φ Vc U_ref|` is bounded
    at **every** fine configuration `U` by `2 * ε₁` (`β`-free!) plus the `K`-group multiplicative
    rough contraction sum and `(K + 1)`-fold joint rough-group remainder. -/
theorem nestedBallAnnulus_oneRung_centred_contraction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1))
        (K M : ℕ) (_hKM : K + 2 ≤ M)
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S_top : Link4D Nf → Prop) [DecidablePred S_top]
        (_htop : ∀ (m : ℕ) (e : Link4D Nf),
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx m e → S_top e)
        (U_ref : Link4D Nf → G)
        (r_tail : ℕ → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let W_bg₀ : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D₀ := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D₀ 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ n / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
        let χ : ℕ → (Link4D Nf → G) → ℝ := fun k ↦
          strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
        let δ_seq : ℕ → ℝ := fun k ↦
          let r_k := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_k (n + 1)
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf)))
        let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ n idx
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        (∀ y y' : Fin (D₀ (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg₀ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg₀ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D₀ (n + 1)), (y j - y' j) ^ 2)) →
        (∀ k < K,
          (1 / 2 : ℝ) ≤
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S_top (χ k) Vc U_ref) →
        ∀ U : Link4D Nf → G,
          (∀ k < K,
            |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (S_seq M) (fun U' ↦ 1 - χ k U') Vc U -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S_top (fun U' ↦ 1 - χ k U') Vc U_ref| ≤ r_tail k) →
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (S_seq M) Φ Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S_top Φ Vc U_ref| ≤
            2 * ε₁ +
            (∑ k ∈ Finset.range K,
              2 * BΨ *
                (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
                  2 * Real.exp (δ_seq k) * r_tail k) *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top (jointRoughGroupProd4D χ₀ χ k) Vc U_ref) +
            2 * BΨ *
              (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (S_seq M) (jointRoughGroupProd4D χ₀ χ K) Vc U +
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top (jointRoughGroupProd4D χ₀ χ K) Vc U_ref) := by
  obtain ⟨r_1, hr1_pos, hr1_lt, hr1_100, hball_thm⟩ :=
    concentricBlockBall_buffered_stepSetCondExpect_centred_allVc L
  obtain ⟨r_2, hr2_pos, hr2_lt, hr2_100, hann_thm⟩ :=
    strideAnnulusGroup_stepSetCondExpect_two_sided L
  refine ⟨min r_1 r_2, lt_min hr1_pos hr2_pos, (min_le_left _ _).trans_lt hr1_lt,
    (min_le_left _ _).trans hr1_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hinc K M hKM
    a_ker β r_sf r_plaq r_align BΨ L_G Vc Ψ_in S_top _ htop U_ref r_tail
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv
    B₀ W_bg₀ D₀ κ ℓ_c lam₀ ε₁ χ₀ χ δ_seq S_seq Φ hΨ_lip hχ_half U htail
  have hrm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_1 :=
    hrm_le.trans (min_le_left _ _)
  have hrm2 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_2 :=
    hrm_le.trans (min_le_right _ _)
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm1 hr1_lt
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  let T := stepSetClassTower G hs_c (a_ker * β) β Vc S_seq
    (nestedBallAnnulusLinkSlice4D_mono hNf z₀ n h0 hinc) S_top htop U_ref
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦ_adm : T.Adm Φ := ⟨hΦ_c.measurable, BΨ, fun U' ↦ hΨ_bd _⟩
  have h1B_m : MeasurableSet (regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf B₀ (a_ker * β) β W_bg₀
      hrsf_pos hr_lt_chart).1
  obtain ⟨hκh_m, hκh_b, hκ_nn, _, _, _⟩ :=
    regBufferCleanCutoff4D_props L hNf B₀ W_bg₀ Vc r_plaq r_align
  have hχ₀_m : Measurable χ₀ := (measurable_const.indicator h1B_m).mul hκh_m
  have hχ₀_bounds : ∀ U', 0 ≤ χ₀ U' ∧ χ₀ U' ≤ 1 := fun U' ↦ by
    dsimp only [χ₀, cleanBallGroupCutoff4D]
    have h1_nn : 0 ≤ (regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf).indicator (fun _ ↦ (1 : ℝ)) U' :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U'
    have h1_le :
        (regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf).indicator (fun _ ↦ (1 : ℝ)) U' ≤ 1 := by
      by_cases h : U' ∈ regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact zero_le_one
    have h2_nn : 0 ≤ regBufferCleanLift4D L hNf B₀ W_bg₀ Vc r_plaq r_align U' := hκ_nn _
    have h2_le : regBufferCleanLift4D L hNf B₀ W_bg₀ Vc r_plaq r_align U' ≤ 1 :=
      (le_abs_self _).trans (hκh_b U')
    exact ⟨mul_nonneg h1_nn h2_nn, (mul_le_of_le_one_right h1_nn h2_le).trans h1_le⟩
  have hχ₀_adm : T.Adm χ₀ :=
    ⟨hχ₀_m, 1, fun U' ↦ by rw [abs_of_nonneg (hχ₀_bounds U').1]; exact (hχ₀_bounds U').2⟩
  have hB₀_buf_sub : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀) e → S_seq 1 e := fun e he ↦ by
    refine ⟨he.1, ?_⟩
    rcases Finset.mem_union.mp he.2 with hB | hbuf
    · have h1 := (Finset.mem_filter.mp hB).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hbuf
      obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hcol2
      have h1 := (Finset.mem_filter.mp hw).2.2
      have hwz : siteInfDist w (fineBlock4D hNf e.1) ≤ 2 := by rwa [siteInfDist_symm]
      have htri := siteInfDist_triangle z₀ w (fineBlock4D hNf e.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨hc₀_bd, hclean_1⟩ := hball_thm hNf z₀ n Vc Ψ_in (S_seq 1)
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm1 hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hB₀_buf_sub hΨ_lip
  let c₀ := cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc
  obtain ⟨hΨ_adm, hΨ_bd_1χ, hred_1⟩ := cleanGroup_centered_reduction_on_class T
    hΦ_adm hχ₀_adm (fun U' ↦ hΨ_bd _) hc₀_bd hχ₀_bounds hclean_1
  let Ψ : (Link4D Nf → G) → ℝ := fun U' ↦ (Φ U' - c₀) * (1 - χ₀ U')
  have h1_le_M : 1 ≤ M := by omega
  have hmain_red := hred_1 h1_le_M U
  -- Decompose `Ψ = Ψ⁺ - Ψ⁻` into two nonnegative bounded measurable functions local on `Λ_grp 1`
  let g_pos : ℕ → (Link4D Nf → G) → ℝ := fun k U' ↦
    max (Φ U' - c₀) 0 * jointRoughGroupProd4D χ₀ χ k U'
  let g_neg : ℕ → (Link4D Nf → G) → ℝ := fun k U' ↦
    max (-(Φ U' - c₀)) 0 * jointRoughGroupProd4D χ₀ χ k U'
  have hΦ_tg_loc : TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Φ :=
    fun {U₁ U₂} hagree ↦ by
      have hrec₁ := (treeGaugeFixedNonTree_props G hNf).2.2.2 U₁
      have hrec₂ := (treeGaugeFixedNonTree_props G hNf).2.2.2 U₂
      have hg₁ : coarseGaugeOf (Nc := Nc) (intraBlockTreeGauge hNf U₁) = 1 :=
        coarseGaugeOf_intraBlockTreeGauge hNf U₁
      have hg₂ : coarseGaugeOf (Nc := Nc) (intraBlockTreeGauge hNf U₂) = 1 :=
        coarseGaugeOf_intraBlockTreeGauge hNf U₂
      have heq1 : Φ U₁ = Φ (extendTreeOne (treeGaugeFixedNonTree hNf U₁)) := by
        dsimp only [Φ]; rw [← hΨ_inv _ hg₁ U₁, hrec₁]
      have heq2 : Φ U₂ = Φ (extendTreeOne (treeGaugeFixedNonTree hNf U₂)) := by
        dsimp only [Φ]; rw [← hΨ_inv _ hg₂ U₂, hrec₂]
      rw [heq1, heq2]
      refine hΨ_loc fun ef hef ↦ ?_
      unfold extendTreeOne
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_nbac hnt, dite_pos_nbac hnt]
        congr 1
        refine hagree ⟨ef, hnt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [hef, siteInfDist_self]; omega
      · rw [dite_neg_nbac hnt, dite_neg_nbac hnt]
  have hχ₀_tg_loc : TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) χ₀ :=
    fun {U₁ U₂} hagree ↦ by
      dsimp only [χ₀, cleanBallGroupCutoff4D]
      have hB₀_sub1 : B₀ ⊆ nestedBallAnnulusBlockRegion4D z₀ n idx 1 := fun z hz ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, by have := (Finset.mem_filter.mp hz).2.2; omega⟩
      have hbuf_sub1 : regTwoBlockBuffer4D Nc B₀ ⊆ nestedBallAnnulusBlockRegion4D z₀ n idx 1 :=
        fun z hz ↦ by
          obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hcol2
          have h1 := (Finset.mem_filter.mp hw).2.2
          have hwz : siteInfDist w z ≤ 2 := by rwa [siteInfDist_symm]
          have htri := siteInfDist_triangle z₀ w z
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
      have hmem : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf ↔
          U₂ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf := by
        unfold regNonTreeChartEvent4D
        refine forall_congr' fun w ↦ ?_
        rw [hagree w.1 (hB₀_sub1 w.2)]
      have hi : (regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf).indicator (fun _ ↦ (1 : ℝ)) U₁ =
          (regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf).indicator (fun _ ↦ (1 : ℝ)) U₂ := by
        by_cases h1 : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg₀ r_sf
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1)]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem.mpr h2))]
      have hbuf : regBufferCleanLift4D L hNf B₀ W_bg₀ Vc r_plaq r_align U₁ =
          regBufferCleanLift4D L hNf B₀ W_bg₀ Vc r_plaq r_align U₂ := by
        unfold regBufferCleanLift4D; congr 1; funext u
        exact hagree u.1 (hbuf_sub1 u.2)
      rw [hi, hbuf]
  -- Basic properties of `χ k` for all `k` (instantiating `hann_thm` at `F = 0`, `S_seq (k + 2)`)
  have hχ_props : ∀ k : ℕ,
      Measurable (χ k) ∧
      (∀ U', 0 ≤ χ k U' ∧ χ k U' ≤ 1) ∧
      TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2)) (χ k) ∧
      0 ≤ δ_seq k := fun k ↦ by
    have h0_inst := hann_thm hNf z₀ n h0 hinc k Vc (fun _ ↦ (0 : ℝ)) (S_seq (k + 2))
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm2 hr_cap hcollar_cap
      measurable_const (BF := 0) (fun _ ↦ le_of_eq abs_zero) (fun _ ↦ le_rfl)
      (fun _ ↦ rfl) (fun _ h ↦ h)
    exact ⟨h0_inst.1, h0_inst.2.1, h0_inst.2.2.1, h0_inst.2.2.2.1⟩
  have hχ_adm : ∀ k : ℕ, T.Adm (χ k) := fun k ↦
    ⟨(hχ_props k).1, 1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_props k).2.1 U').1]; exact ((hχ_props k).2.1 U').2⟩
  have hjr_props : ∀ k : ℕ,
      T.Adm (jointRoughGroupProd4D χ₀ χ k) ∧
      (∀ U', 0 ≤ jointRoughGroupProd4D χ₀ χ k U' ∧ jointRoughGroupProd4D χ₀ χ k U' ≤ 1) ∧
      TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1))
        (jointRoughGroupProd4D χ₀ χ k) := by
    intro k
    induction k with
    | zero =>
        refine ⟨T.adm_sub (T.adm_const 1) hχ₀_adm,
          fun U' ↦ by
            dsimp only [jointRoughGroupProd4D]
            exact ⟨by linarith [(hχ₀_bounds U').2], by linarith [(hχ₀_bounds U').1]⟩,
          fun {U₁ U₂} h ↦ by dsimp [jointRoughGroupProd4D]; rw [hχ₀_tg_loc h]⟩
    | succ k ih =>
        obtain ⟨hadm_k, hb_k, hloc_k⟩ := ih
        have hloc_k' : TreeGaugeLocalOn4D hNf
            (nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2))
            (jointRoughGroupProd4D χ₀ χ k) :=
          treeGaugeLocalOn4D_mono hNf
            (nestedBallAnnulusBlockRegion4D_mono z₀ n h0 hinc (k + 1)) (hf := hloc_k)
        refine ⟨T.adm_mul hadm_k (T.adm_sub (T.adm_const 1) (hχ_adm k)),
          fun U' ↦ ?_,
          fun {U₁ U₂} h ↦ by
            dsimp [jointRoughGroupProd4D]
            rw [hloc_k' h, (hχ_props k).2.2.1 h]⟩
        dsimp [jointRoughGroupProd4D]
        have h1_nn : 0 ≤ 1 - χ k U' := by linarith [((hχ_props k).2.1 U').2]
        have h1_le : 1 - χ k U' ≤ 1 := by linarith [((hχ_props k).2.1 U').1]
        exact ⟨mul_nonneg (hb_k U').1 h1_nn,
          (mul_le_of_le_one_right (hb_k U').1 h1_le).trans (hb_k U').2⟩
  -- Helper applying `finiteK_rough_contraction_on_class` to any base `h_base` (`0 ≤ h_base ≤ 2 BΨ`)
  have hrun_branch : ∀ (h_base : (Link4D Nf → G) → ℝ),
      Measurable h_base →
      (∀ U', 0 ≤ h_base U' ∧ h_base U' ≤ 2 * BΨ) →
      TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) h_base →
      let g_br : ℕ → (Link4D Nf → G) → ℝ := fun k U' ↦
        h_base U' * jointRoughGroupProd4D χ₀ χ k U'
      (∀ k ≤ K, T.Adm (g_br k)) ∧
      |T.E M (g_br 0) U - T.globalE (g_br 0)| ≤
        (∑ k ∈ Finset.range K,
          (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
            2 * Real.exp (δ_seq k) * r_tail k) * T.globalE (g_br k)) +
        |T.E M (g_br K) U - T.globalE (g_br K)| := by
    intro h_base hbase_m hbase_b hbase_loc g_br
    have hg_loc : ∀ k : ℕ,
        TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1)) (g_br k) :=
      fun k {U₁ U₂} h ↦ by
        have h1_sub : nestedBallAnnulusBlockRegion4D z₀ n idx 1 ⊆
            nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1) := by
          clear h
          induction k with
          | zero => exact Finset.Subset.rfl
          | succ j ih => exact ih.trans (nestedBallAnnulusBlockRegion4D_mono z₀ n h0 hinc (j + 1))
        dsimp only [g_br]
        rw [treeGaugeLocalOn4D_mono hNf h1_sub (hf := hbase_loc) h, (hjr_props k).2.2 h]
    have hg_m : ∀ k : ℕ, Measurable (g_br k) :=
      fun k ↦ hbase_m.mul (hjr_props k).1.1
    have hg_b : ∀ (k : ℕ) (U' : Link4D Nf → G), |g_br k U'| ≤ 2 * BΨ := fun k U' ↦ by
      dsimp only [g_br]
      have hnn := mul_nonneg (hbase_b U').1 ((hjr_props k).2.1 U').1
      rw [abs_of_nonneg hnn]
      exact (mul_le_of_le_one_right (hbase_b U').1 ((hjr_props k).2.1 U').2).trans (hbase_b U').2
    have hg_nn : ∀ (k : ℕ) (U' : Link4D Nf → G), 0 ≤ g_br k U' :=
      fun k U' ↦ mul_nonneg (hbase_b U').1 ((hjr_props k).2.1 U').1
    have hex_μ : ∀ k : ℕ, ∃ μ : ℝ, 0 ≤ μ ∧
        ∀ U' : Link4D Nf → G,
          Real.exp (-δ_seq k) * μ * T.E (2 + k) (χ k) U' ≤
            T.E (2 + k) (fun V ↦ g_br k V * χ k V) U' ∧
          T.E (2 + k) (fun V ↦ g_br k V * χ k V) U' ≤
            Real.exp (δ_seq k) * μ * T.E (2 + k) (χ k) U' := fun k ↦ by
      have h2k : 2 + k = k + 2 := Nat.add_comm 2 k
      have hann := (hann_thm hNf z₀ n h0 hinc k Vc (g_br k) (S_seq (k + 2))
        ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm2 hr_cap hcollar_cap
        (hg_m k) (hg_b k) (hg_nn k) (hg_loc k) (fun _ h ↦ h)).2.2.2.2
      obtain ⟨μ, hμ_nn, hμ_bd⟩ := hann
      refine ⟨μ, hμ_nn, fun U' ↦ ?_⟩
      change Real.exp (-δ_seq k) * μ *
            stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β (S_seq (2 + k)) (χ k) Vc U' ≤
          stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β (S_seq (2 + k))
            (fun V ↦ g_br k V * χ k V) Vc U' ∧
        stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β (S_seq (2 + k))
            (fun V ↦ g_br k V * χ k V) Vc U' ≤
          Real.exp (δ_seq k) * μ *
            stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β (S_seq (2 + k)) (χ k) Vc U'
      rw [h2k]
      exact hμ_bd U'
    let μ_seq : ℕ → ℝ := fun k ↦ (hex_μ k).choose
    have hμ_spec : ∀ k : ℕ, 0 ≤ μ_seq k ∧
        ∀ U' : Link4D Nf → G,
          Real.exp (-δ_seq k) * μ_seq k * T.E (2 + k) (χ k) U' ≤
            T.E (2 + k) (fun V ↦ g_br k V * χ k V) U' ∧
          T.E (2 + k) (fun V ↦ g_br k V * χ k V) U' ≤
            Real.exp (δ_seq k) * μ_seq k * T.E (2 + k) (χ k) U' :=
      fun k ↦ (hex_μ k).choose_spec
    exact finiteK_rough_contraction_on_class T 2 K
      ⟨hg_m 0, 2 * BΨ, hg_b 0⟩
      (fun k _ ↦ hχ_adm k)
      (hg_nn 0)
      (fun k _ U' ↦ by dsimp [g_br, jointRoughGroupProd4D]; ring)
      (fun k _ ↦ (hχ_props k).2.1)
      (fun k _ ↦ (hμ_spec k).1)
      (fun k _ ↦ (hχ_props k).2.2.2)
      hχ_half
      (fun k _ U' ↦ ((hμ_spec k).2 U').1)
      (fun k _ U' ↦ ((hμ_spec k).2 U').2)
      (by omega) U htail
  have hb_pos_m : Measurable (fun U' : Link4D Nf → G ↦ max (Φ U' - c₀) 0) :=
    (hΦ_c.sub continuous_const).measurable.max measurable_const
  have hb_neg_m : Measurable (fun U' : Link4D Nf → G ↦ max (-(Φ U' - c₀)) 0) :=
    (hΦ_c.sub continuous_const).neg.measurable.max measurable_const
  have hb_pos_bd : ∀ U' : Link4D Nf → G, 0 ≤ max (Φ U' - c₀) 0 ∧ max (Φ U' - c₀) 0 ≤ 2 * BΨ :=
    fun U' ↦ ⟨le_max_right _ _, max_le ((le_abs_self _).trans
      ((abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])))
      (by positivity)⟩
  have hb_neg_bd : ∀ U' : Link4D Nf → G,
      0 ≤ max (-(Φ U' - c₀)) 0 ∧ max (-(Φ U' - c₀)) 0 ≤ 2 * BΨ :=
    fun U' ↦ ⟨le_max_right _ _, max_le ((le_abs_self _).trans
      ((abs_neg _).trans_le ((abs_sub _ _).trans
        (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd]))))
      (by positivity)⟩
  have hb_pos_loc : TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1)
      (fun U' ↦ max (Φ U' - c₀) 0) :=
    fun h ↦ by dsimp only; rw [hΦ_tg_loc h]
  have hb_neg_loc : TreeGaugeLocalOn4D hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1)
      (fun U' ↦ max (-(Φ U' - c₀)) 0) :=
    fun h ↦ by dsimp only; rw [hΦ_tg_loc h]
  obtain ⟨hadm_pos, hbd_pos⟩ := hrun_branch _ hb_pos_m hb_pos_bd hb_pos_loc
  obtain ⟨hadm_neg, hbd_neg⟩ := hrun_branch _ hb_neg_m hb_neg_bd hb_neg_loc
  have hΨ_split : Ψ = fun U' ↦ g_pos 0 U' - g_neg 0 U' := by
    funext U'
    dsimp only [Ψ, g_pos, g_neg, jointRoughGroupProd4D]
    rcases le_total 0 (Φ U' - c₀) with hnn | hnp
    · rw [max_eq_left hnn, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hnp, max_eq_left (by linarith)]; ring
  have hsum_le_jr : ∀ (k : ℕ) (U' : Link4D Nf → G),
      g_pos k U' + g_neg k U' ≤ 2 * BΨ * jointRoughGroupProd4D χ₀ χ k U' := fun k U' ↦ by
    dsimp only [g_pos, g_neg]
    have habs_max : max (Φ U' - c₀) 0 + max (-(Φ U' - c₀)) 0 = |Φ U' - c₀| := by
      rcases le_total 0 (Φ U' - c₀) with hnn | hnp
      · rw [max_eq_left hnn, max_eq_right (by linarith), abs_of_nonneg hnn, add_zero]
      · rw [max_eq_right hnp, max_eq_left (by linarith), abs_of_nonpos hnp, zero_add]
    have h1 : (max (Φ U' - c₀) 0 + max (-(Φ U' - c₀)) 0) * jointRoughGroupProd4D χ₀ χ k U' ≤
        2 * BΨ * jointRoughGroupProd4D χ₀ χ k U' := by
      rw [habs_max]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd]))
        ((hjr_props k).2.1 U').1
    linarith
  have hgE_sum : ∀ k ≤ K,
      T.globalE (g_pos k) + T.globalE (g_neg k) ≤
        2 * BΨ * T.globalE (jointRoughGroupProd4D χ₀ χ k) := fun k hk ↦ by
    rw [← T.globalE_add (hadm_pos k hk) (hadm_neg k hk),
      ← T.globalE_smul (2 * BΨ) (hjr_props k).1]
    exact T.globalE_mono (T.adm_add (hadm_pos k hk) (hadm_neg k hk))
      (T.adm_smul (2 * BΨ) (hjr_props k).1) (hsum_le_jr k)
  have hEM_sum : T.E M (g_pos K) U + T.E M (g_neg K) U ≤
      2 * BΨ * T.E M (jointRoughGroupProd4D χ₀ χ K) U := by
    rw [← T.E_add M (hadm_pos K le_rfl) (hadm_neg K le_rfl) U,
      ← T.E_smul M (2 * BΨ) (hjr_props K).1 U]
    exact T.E_mono M (T.adm_add (hadm_pos K le_rfl) (hadm_neg K le_rfl))
      (T.adm_smul (2 * BΨ) (hjr_props K).1) (hsum_le_jr K) U
  have hrem_K : |T.E M (g_pos K) U - T.globalE (g_pos K)| +
        |T.E M (g_neg K) U - T.globalE (g_neg K)| ≤
      2 * BΨ * (T.E M (jointRoughGroupProd4D χ₀ χ K) U +
        T.globalE (jointRoughGroupProd4D χ₀ χ K)) := by
    have hp_em_nn : 0 ≤ T.E M (g_pos K) U :=
      T.E_nonneg M (hadm_pos K le_rfl)
        (fun U' ↦ mul_nonneg (hb_pos_bd U').1 ((hjr_props K).2.1 U').1) U
    have hn_em_nn : 0 ≤ T.E M (g_neg K) U :=
      T.E_nonneg M (hadm_neg K le_rfl)
        (fun U' ↦ mul_nonneg (hb_neg_bd U').1 ((hjr_props K).2.1 U').1) U
    have hp_ge_nn : 0 ≤ T.globalE (g_pos K) := by
      have h := T.globalE_mono (T.adm_const 0) (hadm_pos K le_rfl)
        (fun U' ↦ mul_nonneg (hb_pos_bd U').1 ((hjr_props K).2.1 U').1)
      rwa [T.globalE_const] at h
    have hn_ge_nn : 0 ≤ T.globalE (g_neg K) := by
      have h := T.globalE_mono (T.adm_const 0) (hadm_neg K le_rfl)
        (fun U' ↦ mul_nonneg (hb_neg_bd U').1 ((hjr_props K).2.1 U').1)
      rwa [T.globalE_const] at h
    have ha1 : |T.E M (g_pos K) U - T.globalE (g_pos K)| ≤
        T.E M (g_pos K) U + T.globalE (g_pos K) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hp_em_nn, abs_of_nonneg hp_ge_nn])
    have ha2 : |T.E M (g_neg K) U - T.globalE (g_neg K)| ≤
        T.E M (g_neg K) U + T.globalE (g_neg K) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hn_em_nn, abs_of_nonneg hn_ge_nn])
    linarith [hgE_sum K le_rfl]
  have hΨ_diff : |T.E M Ψ U - T.globalE Ψ| ≤
      |T.E M (g_pos 0) U - T.globalE (g_pos 0)| +
      |T.E M (g_neg 0) U - T.globalE (g_neg 0)| := by
    conv_lhs => rw [hΨ_split]
    rw [T.E_sub M (hadm_pos 0 (Nat.zero_le K)) (hadm_neg 0 (Nat.zero_le K)) U,
      T.globalE_sub (hadm_pos 0 (Nat.zero_le K)) (hadm_neg 0 (Nat.zero_le K))]
    have hid : (T.E M (g_pos 0) U - T.E M (g_neg 0) U) -
          (T.globalE (g_pos 0) - T.globalE (g_neg 0)) =
        (T.E M (g_pos 0) U - T.globalE (g_pos 0)) -
          (T.E M (g_neg 0) U - T.globalE (g_neg 0)) := by ring
    rw [hid]
    exact abs_sub _ _
  have hsum_range : (∑ k ∈ Finset.range K,
        (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
          2 * Real.exp (δ_seq k) * r_tail k) * T.globalE (g_pos k)) +
      (∑ k ∈ Finset.range K,
        (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
          2 * Real.exp (δ_seq k) * r_tail k) * T.globalE (g_neg k)) ≤
      ∑ k ∈ Finset.range K,
        2 * BΨ *
          (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
            2 * Real.exp (δ_seq k) * r_tail k) *
          T.globalE (jointRoughGroupProd4D χ₀ χ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hrt_nn : 0 ≤ r_tail k := (abs_nonneg _).trans (htail k hk_lt)
    have hδ_nn := (hχ_props k).2.2.2
    have hexp_ge1 : 1 ≤ Real.exp (δ_seq k) := Real.one_le_exp hδ_nn
    have hcoef_nn : 0 ≤ 4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
        2 * Real.exp (δ_seq k) * r_tail k := by
      have h1 : 0 ≤ Real.exp (δ_seq k) - 1 := by linarith
      positivity
    have hm := mul_le_mul_of_nonneg_left (hgE_sum k (Nat.le_of_lt hk_lt)) hcoef_nn
    linarith
  have hΦ_tri : |T.E M Φ U - T.globalE Φ| ≤
      |((T.E M Φ U - T.globalE Φ) - (T.E M Ψ U - T.globalE Ψ))| +
      |T.E M Ψ U - T.globalE Ψ| := by
    have hid : T.E M Φ U - T.globalE Φ =
        ((T.E M Φ U - T.globalE Φ) - (T.E M Ψ U - T.globalE Ψ)) +
          (T.E M Ψ U - T.globalE Ψ) := by ring
    conv_lhs => rw [hid]
    exact abs_add_le _ _
  have hbd_pos' : |T.E M (g_pos 0) U - T.globalE (g_pos 0)| ≤
      (∑ k ∈ Finset.range K,
        (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
          2 * Real.exp (δ_seq k) * r_tail k) * T.globalE (g_pos k)) +
      |T.E M (g_pos K) U - T.globalE (g_pos K)| := hbd_pos
  have hbd_neg' : |T.E M (g_neg 0) U - T.globalE (g_neg 0)| ≤
      (∑ k ∈ Finset.range K,
        (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
          2 * Real.exp (δ_seq k) * r_tail k) * T.globalE (g_neg k)) +
      |T.E M (g_neg K) U - T.globalE (g_neg K)| := hbd_neg
  have hmain_red' : |(T.E M Φ U - T.globalE Φ) - (T.E M Ψ U - T.globalE Ψ)| ≤ 2 * ε₁ :=
    hmain_red
  have htot : |T.E M Φ U - T.globalE Φ| ≤
      2 * ε₁ +
      (∑ k ∈ Finset.range K,
        2 * BΨ *
          (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
            2 * Real.exp (δ_seq k) * r_tail k) *
          T.globalE (jointRoughGroupProd4D χ₀ χ k)) +
      2 * BΨ * (T.E M (jointRoughGroupProd4D χ₀ χ K) U +
        T.globalE (jointRoughGroupProd4D χ₀ χ K)) := by
    linarith [hΦ_tri, hmain_red', hΨ_diff, hbd_pos', hbd_neg', hsum_range, hrem_K]
  exact htot

/-- **`NBAC4` (`plaqCubeCellField_oneRung_centred_contraction`).**
    Specialization of `nestedBallAnnulus_oneRung_centred_contraction` to the 24-face hypercube
    boundary cell field `plaqCubeCellField L.carrier.wilsonPlaq` at any coarse block origin
    `blockSite4D z₀ (fun _ ↦ false)`, with `BΨ = 1` and explicit chart slope
    `L_G = 6 / √(L.repDim)`. -/
theorem plaqCubeCellField_oneRung_centred_contraction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1))
        (K M : ℕ) (_hKM : K + 2 ≤ M)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (Vc : Link4D Nc → G)
        (S_top : Link4D Nf → Prop) [DecidablePred S_top]
        (_htop : ∀ (m : ℕ) (e : Link4D Nf),
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx m e → S_top e)
        (U_ref : Link4D Nf → G)
        (r_tail : ℕ → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        let D₀ := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D₀ 0 : ℝ)
        let ε₁ := (6 / Real.sqrt (L.repDim : ℝ)) * chainSlopeConst κ ℓ_c lam₀ n / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
        let χ : ℕ → (Link4D Nf → G) → ℝ := fun k ↦
          strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
        let δ_seq : ℕ → ℝ := fun k ↦
          let r_k := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_k (n + 1)
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf)))
        let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ n idx
        let Φ_cell : (Link4D Nf → G) → ℝ :=
          plaqCubeCellField L.carrier.wilsonPlaq (blockSite4D (Nf := Nf) z₀ (fun _ ↦ false))
        (∀ k < K,
          (1 / 2 : ℝ) ≤
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S_top (χ k) Vc U_ref) →
        ∀ U : Link4D Nf → G,
          (∀ k < K,
            |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (S_seq M) (fun U' ↦ 1 - χ k U') Vc U -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S_top (fun U' ↦ 1 - χ k U') Vc U_ref| ≤ r_tail k) →
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (S_seq M) Φ_cell Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S_top Φ_cell Vc U_ref| ≤
            2 * ε₁ +
            (∑ k ∈ Finset.range K,
              2 *
                (4 * Real.exp (δ_seq k) * (Real.exp (δ_seq k) - 1) +
                  2 * Real.exp (δ_seq k) * r_tail k) *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top (jointRoughGroupProd4D χ₀ χ k) Vc U_ref) +
            2 *
              (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (S_seq M) (jointRoughGroupProd4D χ₀ χ K) Vc U +
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top (jointRoughGroupProd4D χ₀ χ K) Vc U_ref) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ :=
    nestedBallAnnulus_oneRung_centred_contraction L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hinc K M hKM
    a_ker β r_sf r_plaq r_align Vc S_top _ htop U_ref r_tail
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    D₀ κ ℓ_c lam₀ ε₁ χ₀ χ δ_seq S_seq Φ_cell hχ_half U htail
  obtain ⟨hΨ_c, hΨ_bd, hΨ_inv_all, hΨ_loc, hΨ_lip⟩ := plaqCubeCellCarrier4D_laws L hNf z₀
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
    hrm_le.trans (hr_0_100.trans (by norm_num))
  have hLG : 0 ≤ 6 / Real.sqrt (L.repDim : ℝ) := by positivity
  have hbd := hmain hNf z₀ n h0 hinc K M hKM Vc (plaqCubeCellCarrier4D L hNf z₀) S_top htop U_ref
    r_tail ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc (fun γ _ U' ↦ hΨ_inv_all γ U')
    (hΨ_lip n _ hrsf_pos hr16) hχ_half U htail
  have hΦ_eq : (fun U' : Link4D Nf → G ↦
      plaqCubeCellCarrier4D L hNf z₀ (fun e ↦ carrierOnto L (U' e))) = Φ_cell :=
    funext (plaqCubeCellCarrier4D_carrierOnto_eq L hNf z₀)
  dsimp only at hbd
  rw [hΦ_eq] at hbd
  simpa only [mul_one] using hbd

end

end Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
