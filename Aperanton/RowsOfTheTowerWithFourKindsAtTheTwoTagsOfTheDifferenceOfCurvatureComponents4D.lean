/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TowerWithTheFourKindsOfCurvatureRowsAndItsLawsAtTheClassWithGrowth4D

/-!
# The rows of the tower with four kinds at the two tags of the difference of curvature components

Namespace `Aperanton.RowsOfTheFourKindTowerAtTheDifferenceTags4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The tower with four-kind curvature rows `withFourKindRows` of the set 1224wn, the centred tower
`riemLoopCenteredRenormTower4D` (which symmetrises the curvature rows over the eight index
symmetries, `riemSymCurvMix`, and subtracts the means), the channel observables
`latticeChannelObs4D` at the curvature tags, and the raw components `latticeCurvQuadRaw` with
their index symmetries (`latticeCurvQuadRaw_gauge_inv_and_symm`).

## What it proves

* `rowSum w X`: the pairing of a row of weights on the 256 components with an array; its
  linearity (`rowSum_mul_left`, `rowSum_mul_add3`, `rowSum_eighth_sum8`) and its three
  exchanges of summation indices (`rowSum_swap12`, `rowSum_swap34`, `rowSum_swapPairs`).
* `IsCurvArray X`: the index symmetries of a curvature array. `rowSum_riemSym`: the pairing of
  a symmetrised row with such an array is the signed mean of the pairings of the eight rows.
* `rowSum_eqInd`, `rowSum_kindPseudoW`: the weights of the totally antisymmetric part pair to
  the mean of the three cyclic arrangements of the last three indices; `kindScalarW_eq_zero`,
  `kindStressW_eq_zero`: the trace weights and the stress weights vanish at a tag whose first
  two indices differ from its last two; `rowSum_fourKindMix_of_distinct`,
  `rowSum_riemSym_fourKindMix_of_distinct`: at such a tag the four-kind row, and its
  symmetrisation against a curvature array, is `a⁻⁴ (ζp - ζW)` times that mean.
* `fourKind_rows_diff`: the symmetrised rows at the tags `(0, 1, 2, 3)` and `(0, 2, 3, 1)`
  differ by `a⁻⁴ ζW (X 0 1 2 3 - X 0 2 3 1)` on every curvature array `X`.
* `centredCurvArray`, `isCurvArray_centredCurvArray`, `curvQuad_obs_withFourKindRows`,
  `curvQuad_channel_diff_withFourKindRows`: the curvature channels `(0, 1, 2, 3)` and
  `(0, 2, 3, 1)` of the centred tower with four-kind rows differ by `a⁻⁴ ζW` times the
  difference of the two centred raw components, at every site and every configuration, for
  every tower the rows are put on.

## Why

Root 693 (`identityCover_weyl_excited_of_reflPair_diff_pos`) concludes the first member of
conjunct 43 of the tower statement from a floor of the reflected pair of the difference of the
two channels. For the tuned tower that difference is `a⁻⁴` times the lattice field
`ivfsWeylCurvDiff`; here it is `a⁻⁴ ζW` times that field: the factor of the fourth kind alone
multiplies it, and the three other factors drop out.

## The controls

The identity uses the index symmetries of the array: `rowSum_riemSym` takes them as a
hypothesis. At a tag with a repeated index (`(0, 1, 0, 1)`) the trace weights do not vanish
and the row is not `a⁻⁴ ζW` times its component. With `ζp = ζW` the rows are `a⁻⁴ ζW` times
the components at every tag of four distinct indices.

## The field it works towards

The tower statement at the class with growth (the argument `hfb` of the end theorems,
retyped): the first member of its conjunct 43, for the tower with four kinds. The floor of the
reflected pair of the difference field with the factor `ζW` is not in this module. It
concludes no clause of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.RowsOfTheFourKindTowerAtTheDifferenceTags4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D

noncomputable section

/-! ## Section 1: the pairing of a row of weights with an array -/

/-- The pairing of a row of weights on the 256 components with an array. -/
def rowSum (w X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, w a b c d' * X a b c d'

theorem rowSum_congr_right {w X Y : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h : ∀ a b c d' : Fin 4, X a b c d' = Y a b c d') : rowSum w X = rowSum w Y := by
  unfold rowSum
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [h a b c d']

theorem rowSum_congr_left {w v X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h : ∀ a b c d' : Fin 4, w a b c d' = v a b c d') : rowSum w X = rowSum v X := by
  unfold rowSum
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [h a b c d']

theorem rowSum_neg_right (w X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum w (fun a b c d' ↦ -X a b c d') = -rowSum w X := by
  unfold rowSum
  simp only [mul_neg, Finset.sum_neg_distrib]

theorem rowSum_mul_left (r : ℝ) (w X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fun a b c d' ↦ r * w a b c d') X = r * rowSum w X := by
  unfold rowSum
  simp only [Finset.mul_sum, mul_assoc]

theorem rowSum_mul_add3 (r : ℝ) (w1 w2 w3 X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fun a b c d' ↦ r * (w1 a b c d' + w2 a b c d' + w3 a b c d')) X =
      r * (rowSum w1 X + rowSum w2 X + rowSum w3 X) := by
  unfold rowSum
  simp only [mul_add, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]

theorem rowSum_eighth_sum8 (w1 w2 w3 w4 w5 w6 w7 w8 X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fun a b c d' ↦ (1 / 8 : ℝ) * (w1 a b c d' + w2 a b c d' + w3 a b c d' +
      w4 a b c d' + w5 a b c d' + w6 a b c d' + w7 a b c d' + w8 a b c d')) X =
      (1 / 8 : ℝ) * (rowSum w1 X + rowSum w2 X + rowSum w3 X + rowSum w4 X + rowSum w5 X +
        rowSum w6 X + rowSum w7 X + rowSum w8 X) := by
  unfold rowSum
  simp only [mul_add, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]

/-- The exchange of the first two summation indices. -/
theorem rowSum_swap12 (w X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fun a b c d' ↦ w b a c d') X = rowSum w (fun a b c d' ↦ X b a c d') := by
  unfold rowSum
  exact Finset.sum_comm

/-- The exchange of the last two summation indices. -/
theorem rowSum_swap34 (w X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fun a b c d' ↦ w a b d' c) X = rowSum w (fun a b c d' ↦ X a b d' c) := by
  unfold rowSum
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

/-- The exchange of the two pairs of summation indices. -/
theorem rowSum_swapPairs (w X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fun a b c d' ↦ w c d' a b) X = rowSum w (fun a b c d' ↦ X c d' a b) := by
  unfold rowSum
  calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, w c d' a b * X a b c d')
      = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d' : Fin 4, w c d' a b * X a b c d' :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d' : Fin 4, w c d' a b * X a b c d' :=
        Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ d' : Fin 4, ∑ b : Fin 4, w c d' a b * X a b c d' :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ d' : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, w c d' a b * X a b c d' :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-! ## Section 2: arrays with the index symmetries of a curvature, and the symmetrised rows -/

/-- The index symmetries of a curvature array: antisymmetric in each pair of indices and
symmetric under the exchange of the two pairs. -/
def IsCurvArray (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ a b c d' : Fin 4, X b a c d' = -X a b c d') ∧
    (∀ a b c d' : Fin 4, X a b d' c = -X a b c d') ∧
      ∀ a b c d' : Fin 4, X c d' a b = X a b c d'

/-- **The symmetrised row against a curvature array.** The pairing of the eight-fold
symmetrisation `riemSymCurvMix M` of a family of rows with an array that has the index
symmetries is the signed mean of the pairings of the eight rows. -/
theorem rowSum_riemSym {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hX : IsCurvArray X)
    (M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j k l : Fin 4) (m : ℕ) :
    rowSum (riemSymCurvMix M i j k l m) X =
      (1 / 8 : ℝ) * (rowSum (M i j k l m) X - rowSum (M j i k l m) X -
        rowSum (M i j l k m) X + rowSum (M j i l k m) X + rowSum (M k l i j m) X -
        rowSum (M l k i j m) X - rowSum (M k l j i m) X + rowSum (M l k j i m) X) := by
  have h8 : rowSum (riemSymCurvMix M i j k l m) X =
      (1 / 8 : ℝ) * (rowSum (M i j k l m) X +
        rowSum (fun a b c d' ↦ M j i k l m b a c d') X +
        rowSum (fun a b c d' ↦ M i j l k m a b d' c) X +
        rowSum (fun a b c d' ↦ M j i l k m b a d' c) X +
        rowSum (fun a b c d' ↦ M k l i j m c d' a b) X +
        rowSum (fun a b c d' ↦ M l k i j m d' c a b) X +
        rowSum (fun a b c d' ↦ M k l j i m c d' b a) X +
        rowSum (fun a b c d' ↦ M l k j i m d' c b a) X) :=
    rowSum_eighth_sum8 (M i j k l m) (fun a b c d' ↦ M j i k l m b a c d')
      (fun a b c d' ↦ M i j l k m a b d' c) (fun a b c d' ↦ M j i l k m b a d' c)
      (fun a b c d' ↦ M k l i j m c d' a b) (fun a b c d' ↦ M l k i j m d' c a b)
      (fun a b c d' ↦ M k l j i m c d' b a) (fun a b c d' ↦ M l k j i m d' c b a) X
  have e2 : rowSum (fun a b c d' ↦ M j i k l m b a c d') X = -rowSum (M j i k l m) X :=
    calc rowSum (fun a b c d' ↦ M j i k l m b a c d') X
        = rowSum (M j i k l m) (fun a b c d' ↦ X b a c d') := rowSum_swap12 (M j i k l m) X
      _ = rowSum (M j i k l m) (fun a b c d' ↦ -X a b c d') :=
          rowSum_congr_right fun a b c d' ↦ hX.1 a b c d'
      _ = -rowSum (M j i k l m) X := rowSum_neg_right _ _
  have e3 : rowSum (fun a b c d' ↦ M i j l k m a b d' c) X = -rowSum (M i j l k m) X :=
    calc rowSum (fun a b c d' ↦ M i j l k m a b d' c) X
        = rowSum (M i j l k m) (fun a b c d' ↦ X a b d' c) := rowSum_swap34 (M i j l k m) X
      _ = rowSum (M i j l k m) (fun a b c d' ↦ -X a b c d') :=
          rowSum_congr_right fun a b c d' ↦ hX.2.1 a b c d'
      _ = -rowSum (M i j l k m) X := rowSum_neg_right _ _
  have e4 : rowSum (fun a b c d' ↦ M j i l k m b a d' c) X = rowSum (M j i l k m) X :=
    calc rowSum (fun a b c d' ↦ M j i l k m b a d' c) X
        = rowSum (fun a b c d' ↦ M j i l k m a b d' c) (fun a b c d' ↦ X b a c d') :=
          rowSum_swap12 (fun a b c d' ↦ M j i l k m a b d' c) X
      _ = rowSum (M j i l k m) (fun a b c d' ↦ X b a d' c) :=
          rowSum_swap34 (M j i l k m) (fun a b c d' ↦ X b a c d')
      _ = rowSum (M j i l k m) X := rowSum_congr_right fun a b c d' ↦ by
          show X b a d' c = X a b c d'
          rw [hX.1 a b d' c, hX.2.1 a b c d', neg_neg]
  have e5 : rowSum (fun a b c d' ↦ M k l i j m c d' a b) X = rowSum (M k l i j m) X :=
    calc rowSum (fun a b c d' ↦ M k l i j m c d' a b) X
        = rowSum (M k l i j m) (fun a b c d' ↦ X c d' a b) := rowSum_swapPairs (M k l i j m) X
      _ = rowSum (M k l i j m) X := rowSum_congr_right fun a b c d' ↦ hX.2.2 a b c d'
  have e6 : rowSum (fun a b c d' ↦ M l k i j m d' c a b) X = -rowSum (M l k i j m) X :=
    calc rowSum (fun a b c d' ↦ M l k i j m d' c a b) X
        = rowSum (fun a b c d' ↦ M l k i j m b a c d') (fun a b c d' ↦ X c d' a b) :=
          rowSum_swapPairs (fun a b c d' ↦ M l k i j m b a c d') X
      _ = rowSum (M l k i j m) (fun a b c d' ↦ X c d' b a) :=
          rowSum_swap12 (M l k i j m) (fun a b c d' ↦ X c d' a b)
      _ = rowSum (M l k i j m) (fun a b c d' ↦ -X a b c d') :=
          rowSum_congr_right fun a b c d' ↦ by
            show X c d' b a = -X a b c d'
            rw [hX.2.1 c d' a b, hX.2.2 a b c d']
      _ = -rowSum (M l k i j m) X := rowSum_neg_right _ _
  have e7 : rowSum (fun a b c d' ↦ M k l j i m c d' b a) X = -rowSum (M k l j i m) X :=
    calc rowSum (fun a b c d' ↦ M k l j i m c d' b a) X
        = rowSum (fun a b c d' ↦ M k l j i m a b d' c) (fun a b c d' ↦ X c d' a b) :=
          rowSum_swapPairs (fun a b c d' ↦ M k l j i m a b d' c) X
      _ = rowSum (M k l j i m) (fun a b c d' ↦ X d' c a b) :=
          rowSum_swap34 (M k l j i m) (fun a b c d' ↦ X c d' a b)
      _ = rowSum (M k l j i m) (fun a b c d' ↦ -X a b c d') :=
          rowSum_congr_right fun a b c d' ↦ by
            show X d' c a b = -X a b c d'
            rw [hX.1 c d' a b, hX.2.2 a b c d']
      _ = -rowSum (M k l j i m) X := rowSum_neg_right _ _
  have e8 : rowSum (fun a b c d' ↦ M l k j i m d' c b a) X = rowSum (M l k j i m) X :=
    calc rowSum (fun a b c d' ↦ M l k j i m d' c b a) X
        = rowSum (fun a b c d' ↦ M l k j i m b a d' c) (fun a b c d' ↦ X c d' a b) :=
          rowSum_swapPairs (fun a b c d' ↦ M l k j i m b a d' c) X
      _ = rowSum (fun a b c d' ↦ M l k j i m a b d' c) (fun a b c d' ↦ X c d' b a) :=
          rowSum_swap12 (fun a b c d' ↦ M l k j i m a b d' c) (fun a b c d' ↦ X c d' a b)
      _ = rowSum (M l k j i m) (fun a b c d' ↦ X d' c b a) :=
          rowSum_swap34 (M l k j i m) (fun a b c d' ↦ X c d' b a)
      _ = rowSum (M l k j i m) X := rowSum_congr_right fun a b c d' ↦ by
          show X d' c b a = X a b c d'
          rw [hX.1 c d' b a, hX.2.1 c d' a b, neg_neg, hX.2.2 a b c d']
  rw [h8, e2, e3, e4, e5, e6, e7, e8]
  ring

/-- The cyclic sum over the last three indices of a curvature array changes sign under the
exchange of the first two indices. -/
theorem cyc_swap12 {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hX : IsCurvArray X)
    (i j k l : Fin 4) :
    X j i k l + X j k l i + X j l i k = -(X i j k l + X i k l j + X i l j k) := by
  have h1 := hX.1 i j k l
  have h2 := hX.2.2 l i j k
  have h3 := hX.1 i l j k
  have h4 := hX.2.2 i k j l
  have h5 := hX.2.1 i k l j
  linarith

/-- The cyclic sum changes sign under the exchange of the last two indices. -/
theorem cyc_swap34 {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hX : IsCurvArray X)
    (i j k l : Fin 4) :
    X i j l k + X i l k j + X i k j l = -(X i j k l + X i k l j + X i l j k) := by
  have h1 := hX.2.1 i j k l
  have h2 := hX.2.1 i l j k
  have h3 := hX.2.1 i k l j
  linarith

/-- The cyclic sum is unchanged under the exchange of the two pairs of indices. -/
theorem cyc_swapPairs {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hX : IsCurvArray X)
    (i j k l : Fin 4) :
    X k l i j + X k i j l + X k j l i = X i j k l + X i k l j + X i l j k := by
  have h1 := hX.2.2 i j k l
  have h2 := hX.2.2 j l k i
  have h3 := hX.1 l j k i
  have h4 := hX.2.1 l j i k
  have h5 := hX.2.2 i k l j
  have h6 := hX.2.2 l i k j
  have h7 := hX.1 i l k j
  have h8 := hX.2.1 i l j k
  linarith

/-! ## Section 3: the pairings of the weights of the kinds -/

private lemma sum_fin4_ite_eq (i₀ : Fin 4) (f : Fin 4 → ℝ) :
    (∑ a : Fin 4, if a = i₀ then f a else 0) = f i₀ := by
  rw [Finset.sum_ite_eq' Finset.univ i₀ f]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The pairing of the indicator of one component with an array is that component. -/
theorem rowSum_eqInd (i₀ j₀ k₀ l₀ : Fin 4) (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fun a b c d' ↦ eqInd (a = i₀ ∧ b = j₀ ∧ c = k₀ ∧ d' = l₀)) X = X i₀ j₀ k₀ l₀ := by
  have h : ∀ a b c d' : Fin 4, eqInd (a = i₀ ∧ b = j₀ ∧ c = k₀ ∧ d' = l₀) * X a b c d' =
      if d' = l₀ then (if c = k₀ then (if b = j₀ then (if a = i₀ then X a b c d' else 0)
        else 0) else 0) else 0 := by
    intro a b c d'
    unfold eqInd
    by_cases ha : a = i₀ <;> by_cases hb : b = j₀ <;> by_cases hc : c = k₀ <;>
      by_cases hd : d' = l₀ <;> simp [ha, hb, hc, hd]
  unfold rowSum
  simp only [h, sum_fin4_ite_eq]

/-- **The pairing of the weights of the totally antisymmetric part**: the mean of the three
cyclic arrangements of the last three indices. -/
theorem rowSum_kindPseudoW (i j k l : Fin 4) (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (kindPseudoW i j k l) X = (X i j k l + X i k l j + X i l j k) / 3 := by
  have h : rowSum (kindPseudoW i j k l) X =
      (1 / 3 : ℝ) * (rowSum (fun a b c d' ↦ eqInd (a = i ∧ b = j ∧ c = k ∧ d' = l)) X +
        rowSum (fun a b c d' ↦ eqInd (a = i ∧ b = k ∧ c = l ∧ d' = j)) X +
        rowSum (fun a b c d' ↦ eqInd (a = i ∧ b = l ∧ c = j ∧ d' = k)) X) :=
    rowSum_mul_add3 (1 / 3 : ℝ) (fun a b c d' ↦ eqInd (a = i ∧ b = j ∧ c = k ∧ d' = l))
      (fun a b c d' ↦ eqInd (a = i ∧ b = k ∧ c = l ∧ d' = j))
      (fun a b c d' ↦ eqInd (a = i ∧ b = l ∧ c = j ∧ d' = k)) X
  rw [h, rowSum_eqInd, rowSum_eqInd, rowSum_eqInd]
  ring

/-- The weights of the trace part vanish at a tag whose first index differs from its third
and its fourth. -/
theorem kindScalarW_eq_zero {i j k l : Fin 4} (h1 : i ≠ k) (h2 : i ≠ l) (a b c d' : Fin 4) :
    kindScalarW i j k l a b c d' = 0 := by
  have e1 : ¬(i = k ∧ j = l ∧ a = c ∧ b = d') := fun h ↦ h1 h.1
  have e2 : ¬(i = l ∧ j = k ∧ a = c ∧ b = d') := fun h ↦ h2 h.1
  unfold kindScalarW eqInd
  simp only [e1, e2, ↓reduceIte]
  norm_num

/-- The weights of the stress part vanish at a tag whose first two indices differ from its
last two. -/
theorem kindStressW_eq_zero {i j k l : Fin 4} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k)
    (h4 : j ≠ l) (a b c d' : Fin 4) : kindStressW i j k l a b c d' = 0 := by
  unfold kindStressW eqInd
  simp only [h1, h2, h3, h4, ↓reduceIte, zero_mul]
  norm_num

/-- **The pairing of a four-kind row at a tag whose first two indices differ from its last
two**: the scalar and the stress weights vanish there, and the row is `a⁻⁴ (ζp - ζW)` times
the mean of the three cyclic arrangements. -/
theorem rowSum_fourKindMix_of_distinct (a_lat ζs ζp ζT ζW : ℕ → ℝ) {i j k l : Fin 4}
    (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k) (h4 : j ≠ l) (m : ℕ)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    rowSum (fourKindMix a_lat ζs ζp ζT ζW i j k l m) X =
      (a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) * ((X i j k l + X i k l j + X i l j k) / 3) := by
  have hpt : ∀ a b c d' : Fin 4, fourKindMix a_lat ζs ζp ζT ζW i j k l m a b c d' =
      (a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) * kindPseudoW i j k l a b c d' := by
    intro a b c d'
    unfold fourKindMix
    rw [kindScalarW_eq_zero h1 h2, kindStressW_eq_zero h1 h2 h3 h4]
    ring
  rw [rowSum_congr_left hpt, rowSum_mul_left, rowSum_kindPseudoW]

/-- **The symmetrised four-kind row at a tag of four distinct pairs**, against a curvature
array: `a⁻⁴ (ζp - ζW)` times the mean of the three cyclic arrangements. -/
theorem rowSum_riemSym_fourKindMix_of_distinct {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hX : IsCurvArray X) (a_lat ζs ζp ζT ζW : ℕ → ℝ) {i j k l : Fin 4}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (m : ℕ) :
    rowSum (riemSymCurvMix (fourKindMix a_lat ζs ζp ζT ζW) i j k l m) X =
      (a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) * ((X i j k l + X i k l j + X i l j k) / 3) := by
  rw [rowSum_riemSym hX,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hik hil hjk hjl m X,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hjk hjl hik hil m X,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hil hik hjl hjk m X,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hjl hjk hil hik m X,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hik.symm hjk.symm hil.symm hjl.symm m X,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hil.symm hjl.symm hik.symm hjk.symm m X,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hjk.symm hik.symm hjl.symm hil.symm m X,
    rowSum_fourKindMix_of_distinct a_lat ζs ζp ζT ζW hjl.symm hil.symm hjk.symm hik.symm m X]
  have c1 := cyc_swap12 hX i j k l
  have c2 := cyc_swap34 hX i j k l
  have c3 := cyc_swap12 hX i j l k
  have c4 := cyc_swapPairs hX i j k l
  have c5 := cyc_swap12 hX k l i j
  have c6 := cyc_swap34 hX k l i j
  have c7 := cyc_swap12 hX k l j i
  linear_combination
    (-((a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) / 3) / 8) * c1 +
    (-((a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) / 3) / 4) * c2 +
    (((a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) / 3) / 8) * c3 +
    (((a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) / 3) / 2) * c4 +
    (-((a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) / 3) / 8) * c5 +
    (-((a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) / 3) / 4) * c6 +
    (((a_lat m)⁻¹ ^ 4 * (ζp m - ζW m) / 3) / 8) * c7

theorem riemSymCurvZ_fourKindZ (a_lat ζW : ℕ → ℝ) (i j k l : Fin 4) (m : ℕ) :
    riemSymCurvZ (fourKindZ a_lat ζW) i j k l m = (a_lat m)⁻¹ ^ 4 * ζW m := by
  unfold riemSymCurvZ fourKindZ
  ring

/-- **THE DIFFERENCE OF THE ROWS AT THE TAGS `(0, 1, 2, 3)` AND `(0, 2, 3, 1)`.** Against an
array with the index symmetries of a curvature, the symmetrised four-kind rows at the two tags
differ by `a⁻⁴ ζW` times the difference of the two components: the scalar and the stress
weights vanish at four distinct indices, and the totally antisymmetric parts of the two tags
agree. -/
theorem fourKind_rows_diff {X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hX : IsCurvArray X)
    (a_lat ζs ζp ζT ζW : ℕ → ℝ) (m : ℕ) :
    (riemSymCurvZ (fourKindZ a_lat ζW) 0 1 2 3 m * X 0 1 2 3 +
        rowSum (riemSymCurvMix (fourKindMix a_lat ζs ζp ζT ζW) 0 1 2 3 m) X) -
      (riemSymCurvZ (fourKindZ a_lat ζW) 0 2 3 1 m * X 0 2 3 1 +
        rowSum (riemSymCurvMix (fourKindMix a_lat ζs ζp ζT ζW) 0 2 3 1 m) X) =
      (a_lat m)⁻¹ ^ 4 * ζW m * (X 0 1 2 3 - X 0 2 3 1) := by
  rw [rowSum_riemSym_fourKindMix_of_distinct hX a_lat ζs ζp ζT ζW (i := 0) (j := 1) (k := 2)
      (l := 3) (by decide) (by decide) (by decide) (by decide) m,
    rowSum_riemSym_fourKindMix_of_distinct hX a_lat ζs ζp ζT ζW (i := 0) (j := 2) (k := 3)
      (l := 1) (by decide) (by decide) (by decide) (by decide) m,
    riemSymCurvZ_fourKindZ, riemSymCurvZ_fourKindZ]
  ring

/-! ## Section 4: the two curvature channels of the centred tower -/

/-- The centred raw components at a site: the 256 raw components of the curvature less their
means under Wilson's weight. -/
def centredCurvArray {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) {M : ℕ} [NeZero M] (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun a b c d' ↦ latticeCurvQuadRaw C.rep a b c d' x U -
    fieldMean C.wilsonPlaq β (cube4 M) (latticeCurvQuadRaw C.rep a b c d')

/-- The centred raw components have the index symmetries of a curvature. -/
theorem isCurvArray_centredCurvArray {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) {M : ℕ} [NeZero M] (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    IsCurvArray (centredCurvArray C β x U) := by
  have hm12 : ∀ a b c d' : Fin 4,
      fieldMean C.wilsonPlaq β (cube4 M) (latticeCurvQuadRaw C.rep b a c d') =
        -fieldMean C.wilsonPlaq β (cube4 M) (latticeCurvQuadRaw C.rep a b c d') := by
    intro a b c d'
    unfold fieldMean
    have hf : latticeCurvQuadRaw C.rep b a c d' (0 : Site4D (cube4 M)) =
        -(latticeCurvQuadRaw C.rep a b c d' (0 : Site4D (cube4 M))) := funext fun V ↦
      (latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' 0 (fun _ ↦ 1) V).2.1
    rw [hf]
    exact ymExpect4D_neg G C.wilsonPlaq β (cube4 M) _
  have hm34 : ∀ a b c d' : Fin 4,
      fieldMean C.wilsonPlaq β (cube4 M) (latticeCurvQuadRaw C.rep a b d' c) =
        -fieldMean C.wilsonPlaq β (cube4 M) (latticeCurvQuadRaw C.rep a b c d') := by
    intro a b c d'
    unfold fieldMean
    have hf : latticeCurvQuadRaw C.rep a b d' c (0 : Site4D (cube4 M)) =
        -(latticeCurvQuadRaw C.rep a b c d' (0 : Site4D (cube4 M))) := funext fun V ↦
      (latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' 0 (fun _ ↦ 1) V).2.2.1
    rw [hf]
    exact ymExpect4D_neg G C.wilsonPlaq β (cube4 M) _
  have hmp : ∀ a b c d' : Fin 4,
      fieldMean C.wilsonPlaq β (cube4 M) (latticeCurvQuadRaw C.rep c d' a b) =
        fieldMean C.wilsonPlaq β (cube4 M) (latticeCurvQuadRaw C.rep a b c d') := by
    intro a b c d'
    unfold fieldMean
    have hf : latticeCurvQuadRaw C.rep c d' a b (0 : Site4D (cube4 M)) =
        latticeCurvQuadRaw C.rep a b c d' (0 : Site4D (cube4 M)) := funext fun V ↦
      (latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' 0 (fun _ ↦ 1) V).2.2.2
    rw [hf]
  refine ⟨fun a b c d' ↦ ?_, fun a b c d' ↦ ?_, fun a b c d' ↦ ?_⟩
  · unfold centredCurvArray
    rw [(latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' x (fun _ ↦ 1) U).2.1,
      hm12 a b c d']
    ring
  · unfold centredCurvArray
    rw [(latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' x (fun _ ↦ 1) U).2.2.1,
      hm34 a b c d']
    ring
  · unfold centredCurvArray
    rw [(latticeCurvQuadRaw_gauge_inv_and_symm C.rep a b c d' x (fun _ ↦ 1) U).2.2.2,
      hmp a b c d']

/-- **A curvature channel of the centred tower with four-kind rows**: the symmetrised
multiplier times the centred component of the tag, plus the pairing of the symmetrised row
with the centred components. -/
theorem curvQuad_obs_withFourKindRows
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (T : CurvatureRenormTower4D) (a_lat ζs ζp ζT ζW : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (hW : ∀ m : ℕ, 0 < ζW m) (i j k l : Fin 4)
    (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G) :
    latticeChannelObs4D C R_aux N_lat φ_0pp
        (riemLoopCenteredRenormTower4D C R_aux N_lat β_lat
          (withFourKindRows T a_lat ζs ζp ζT ζW ha hW))
        (Sum.inl (.curvQuad i j k l)) m x U =
      riemSymCurvZ (fourKindZ a_lat ζW) i j k l m * centredCurvArray C (β_lat m) x U i j k l +
        rowSum (riemSymCurvMix (fourKindMix a_lat ζs ζp ζT ζW) i j k l m)
          (centredCurvArray C (β_lat m) x U) := by
  change riemSymCurvZ (fourKindZ a_lat ζW) i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        riemSymCurvMix (fourKindMix a_lat ζs ζp ζT ζW) i j k l m a b c d' *
          latticeCurvQuadRaw C.rep a b c d' x U) +
      (0 : ℝ) * φ_0pp m x U -
      (riemSymCurvZ (fourKindZ a_lat ζW) i j k l m *
          fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (latticeCurvQuadRaw C.rep i j k l) +
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
          riemSymCurvMix (fourKindMix a_lat ζs ζp ζT ζW) i j k l m a b c d' *
            fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (latticeCurvQuadRaw C.rep a b c d')) = _
  unfold rowSum centredCurvArray
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **THE DIFFERENCE OF THE CURVATURE CHANNELS `(0, 1, 2, 3)` AND `(0, 2, 3, 1)` OF THE CENTRED
TOWER WITH FOUR-KIND ROWS** is `a⁻⁴ ζW` times the difference of the two centred raw
components: the factor of the fourth kind alone multiplies the difference field. -/
theorem curvQuad_channel_diff_withFourKindRows
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (T : CurvatureRenormTower4D) (a_lat ζs ζp ζT ζW : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (hW : ∀ m : ℕ, 0 < ζW m)
    (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G) :
    latticeChannelObs4D C R_aux N_lat φ_0pp
        (riemLoopCenteredRenormTower4D C R_aux N_lat β_lat
          (withFourKindRows T a_lat ζs ζp ζT ζW ha hW))
        (Sum.inl (.curvQuad 0 1 2 3)) m x U -
      latticeChannelObs4D C R_aux N_lat φ_0pp
        (riemLoopCenteredRenormTower4D C R_aux N_lat β_lat
          (withFourKindRows T a_lat ζs ζp ζT ζW ha hW))
        (Sum.inl (.curvQuad 0 2 3 1)) m x U =
      (a_lat m)⁻¹ ^ 4 * ζW m *
        (centredCurvArray C (β_lat m) x U 0 1 2 3 - centredCurvArray C (β_lat m) x U 0 2 3 1) := by
  rw [curvQuad_obs_withFourKindRows C R_aux N_lat β_lat φ_0pp T a_lat ζs ζp ζT ζW ha hW
      0 1 2 3 m x U,
    curvQuad_obs_withFourKindRows C R_aux N_lat β_lat φ_0pp T a_lat ζs ζp ζT ζW ha hW
      0 2 3 1 m x U]
  exact fourKind_rows_diff (isCurvArray_centredCurvArray C (β_lat m) x U) a_lat ζs ζp ζT ζW m

end

end Aperanton.RowsOfTheFourKindTowerAtTheDifferenceTags4D
