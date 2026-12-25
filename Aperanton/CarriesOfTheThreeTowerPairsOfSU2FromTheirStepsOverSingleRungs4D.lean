/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TowerStatementAtABaseExponentForSU2FromThreeCarriesAndItsOtherConjuncts4D
import Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D

/-!
# The carries of the three tower pairs of SU(2) from their steps over single rungs

Namespace `Aperanton.TowerPairRungStepsOfSU2`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The carry `PairCarry` of a pair of root 2530 (a bound from one side, from a level to every
later rung), the carry of a sequence from its steps of root 2435 (`carry_of_steps`), the laws
of the three pairs of SU(2) at one level (the pseudoscalar pair and the pair of the component
`(0, 1)` of the stress field, root 2530; the pair of the difference of two curvature components,
root 2557), and the tower statement for SU(2) from three carries of root 2567.

## What it proves

* `PairRungSteps S a side β cone`: the steps of a pair over single rungs: window sizes `t j`,
  unbounded, admitted by the sides and the couplings from a level on, errors `e j m ≥ 0` with
  partial sums at most `σ j → 0`, and at every rung `m ≥ j`, at the pairs of the window of the
  level `j` with their gap in `cone`: `|S (m + 1) x - S m x| ≤ e j m |S m x|`.
* `pairCarry_of_rungSteps`: the steps and the sign `S j x ≤ 0` at the levels of every admitted
  window sequence give `PairCarry (1 / 2)`.
* `su2_pseudoPair_nonpos_at_levels`, `su2_stressPair_nonpos_at_levels`,
  `su2_diffPair_nonpos_at_levels`: the three pairs of SU(2) are not positive at the levels of
  every admitted window sequence (the last for every factor `ζW`).
* `su2_threeTowerCarries_of_rungSteps`: the steps of the three pairs give their three carries
  with the factor `1 / 2`.
* `su2_towerStatementAtBase_of_three_rungSteps`: the tower statement at a base exponent of
  root 2561 for SU(2) from the steps of the three pairs and the remaining conjuncts of the
  tower with four kinds.

## Why

A carry compares a level with every later rung. A step compares two consecutive rungs, the
form in which the steps of the two-point function (root 2460) and of the smeared numbers of
the four-point member (root 2565) are typed. With this module the three carries of the fifth
hypothesis are in that form too; the sign at the level, which a carry from one side needs, is
a theorem at the scale of the lattice.

## The controls

A carry from one side needs the sign at the level: with `S m = S j > 0` at a pair every step
holds with the error `0` and `S m x ≤ (1 / 2) S j x` fails; the proof names the sign at its one
step (`pairCarry_of_levels`). Errors whose partial sums are not bounded give no carry (root
2435). With `e = 0` the steps say that the pair does not change from the level on.

## The field it works towards

The tower statement with growth at a base exponent (root 2561; the argument `hfb` of the end
theorems, retyped) for SU(2): its three carries from statements on two consecutive rungs. The
steps and the remaining conjuncts are hypotheses; no statement of the library holds them.
-/

set_option autoImplicit false

namespace Aperanton.TowerPairRungStepsOfSU2

noncomputable section

section StepsAndCarries

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D (cubeBump_integral_re_pos)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D (TimePositiveSchwartz4D)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField plaqDualPseudoscalarField_shift
    plaqStressTensorField_shift)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq natAbs_le_infNorm normSq_le)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
  (exists_coord_eq_infNorm abs_coord_eq_infNorm)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq abs_floor_sub_floor_sub_lt)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
  (su2_pseudoscalar_pair_neg su2_offdiag_pair_cone)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
  (canonicalReflWired_threeFloor_obs_and_zero_mean)
open Aperanton.ClayCompleteJaffeWittenTarget4D
  (latticeMixedSchwinger DisplacedPlaqMonomial4D ClosedLoopPoly4D)
open Aperanton.MultiChannelWightmanAndEMT4D (embedTag4D)
open Aperanton.RescaledOffDiagShellBound4D (centredShiftScale)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D (kroneckerThetaSign)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
  (freeBaseRenorm4D tunedHypercubicReflWiredTower4D)
open Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D
  (tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D)
open scoped Real
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
  (su2_curvDiff_pair_cone curvQuadRaw_eq_bilinear)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
  (carry_of_steps tendsto_exp_sub_one)

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The steps of a pair over single rungs, and the carry they give -/

/-- **THE STEPS OF A PAIR OVER SINGLE RUNGS.** For a sequence `S m` of functions of two points,
spacings `a`, sides `side`, couplings `β` and a set `cone` of displacements: there are window
sizes `t j`, unbounded, with `16 (t j)³⁶ ≤ side j` and `(t j)³⁰⁰ ≤ β j` from a level on, errors
`e j m` and bounds `σ j → 0`, such that from a level `j` on: `e j m ≥ 0` at `m ≥ j`, the
partial sums of `e j` from `j` are at most `σ j`, and at every rung `m ≥ j` and every pair
whose cells at the level `j` are between `t j` and `8 t j - 1` apart with their gap in `cone`,
the value at the rung `m + 1` is within `e j m` times the size of the value at the rung `m` of
that value. -/
def PairRungSteps (S : ℕ → SpacetimeN 2 → ℝ) (a : ℕ → ℝ) (side : ℕ → ℕ) (β : ℕ → ℝ)
    (cone : SiteZ4 → Prop) : Prop :=
  ∃ (t : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, 16 * t j ^ 36 ≤ side j) ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        cone (cellGap (a j) x) → |S (m + 1) x - S m x| ≤ e j m * |S m x|

/-- **THE CARRY OF A PAIR FROM ITS STEPS OVER SINGLE RUNGS.** If a pair has the steps
`PairRungSteps` and is not positive at the levels of every admitted window sequence, at the
pairs of the window with their gap in the cone, then it has the carry `PairCarry (1 / 2)`. -/
theorem pairCarry_of_rungSteps {S : ℕ → SpacetimeN 2 → ℝ} {a : ℕ → ℝ} {side : ℕ → ℕ}
    {β : ℕ → ℝ} {cone : SiteZ4 → Prop} (h : PairRungSteps S a side β cone)
    (hneg : ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
      (∀ᶠ j in atTop, 16 * t j ^ 36 ≤ side j) → (∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) →
      ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        cone (cellGap (a j) x) → S j x ≤ 0) :
    PairCarry (1 / 2) S a side β cone := by
  obtain ⟨t, e, σ, httop, hside, hβt, hσ0, hstep⟩ := h
  refine pairCarry_of_levels httop hside hβt (tendsto_exp_sub_one hσ0) ?_
    (hneg t httop hside hβt)
  filter_upwards [hstep] with j hj
  obtain ⟨he, hσ, hst⟩ := hj
  refine Filter.eventually_atTop.mpr ⟨j, fun m hm x hw1 hw2 hw3 => ?_⟩
  exact carry_of_steps (S := S)
    (W := fun y => t j ≤ infNormZ4 (cellGap (a j) y) ∧
      infNormZ4 (cellGap (a j) y) + 1 ≤ 8 * t j ∧ cone (cellGap (a j) y))
    (e := e j) (σ := σ j) he hσ (fun i hi y hy => hst i hi y hy.1 hy.2.1 hy.2.2) m hm x
    ⟨hw1, hw2, hw3⟩

/-! ## Section 2. The sign of the three pairs of SU(2) at the levels -/

/-- **The pseudoscalar pair of SU(2) is not positive at the levels** of every window sequence
that the sides and the couplings admit, at the pairs of the window. -/
theorem su2_pseudoPair_nonpos_at_levels (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (hside : ∀ᶠ j in atTop, 16 * t j ^ 36 ≤ twoLoopTorusSide M₁ K j)
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j) :
    ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      True → pseudoPair ℓ_conf M₁ K β_sc j x ≤ 0 := by
  obtain ⟨T₀, -, hT⟩ := su2_pseudoscalar_level L F_sc hplaq hchi
  filter_upwards [ht.eventually_ge_atTop T₀, hside, hβ] with j htT hs hb x w1 w2 _
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ j :=
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 j
  have h := hT (M := twoLoopTorusSide M₁ K j) (m := 2 ^ K j * dyadicConfBase M₁ j) rfl htT hs
    hb ha x w1 w2
  refine le_trans h (neg_nonpos.mpr ?_)
  positivity

/-- **The pair of the component `(0, 1)` of the stress field of SU(2) is not positive at the
levels** of every window sequence that the sides and the couplings admit, at the pairs of the
window whose gap `n` of cells is in the cone `15 |n|² ≤ 16 n₀²`. -/
theorem su2_stressPair_nonpos_at_levels (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (hside : ∀ᶠ j in atTop, 16 * t j ^ 36 ≤ twoLoopTorusSide M₁ K j)
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j) :
    ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      15 * normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ≤
        16 * ((cellGap (twoLoopSpacing ℓ_conf M₁ j) x 0 : ℤ) : ℝ) ^ 2 →
      stressPair ℓ_conf M₁ K β_sc j x ≤ 0 := by
  obtain ⟨T₀, -, hT⟩ := su2_offdiag_level L F_sc hplaq hchi
  filter_upwards [ht.eventually_ge_atTop T₀, hside, hβ] with j htT hs hb x w1 w2 w3
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ j :=
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 j
  have h := hT (M := twoLoopTorusSide M₁ K j) (m := 2 ^ K j * dyadicConfBase M₁ j) rfl htT hs
    hb ha x w1 w2 w3
  refine le_trans h (neg_nonpos.mpr ?_)
  positivity

/-- **The pair of the difference of two curvature components of SU(2), with any factor `ζW`,
is not positive at the levels** of every window sequence that the sides and the couplings
admit, at the pairs of the window whose gap `n` of cells is in the cone `15 |n|² ≤ 16 n₀²`. -/
theorem su2_diffPair_nonpos_at_levels (L : IsCompactConnectedSimpleLieGroup G₂) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G₂ d_sc) (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = χ) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc ζW : ℕ → ℝ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (hside : ∀ᶠ j in atTop, 16 * t j ^ 36 ≤ twoLoopTorusSide M₁ K j)
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j) :
    ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      15 * normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ≤
        16 * ((cellGap (twoLoopSpacing ℓ_conf M₁ j) x 0 : ℤ) : ℝ) ^ 2 →
      diffPair ζW ℓ_conf M₁ K β_sc j x ≤ 0 := by
  obtain ⟨T₀, -, hT⟩ := su2_curvDiff_level L F_sc hplaq hchi
  filter_upwards [ht.eventually_ge_atTop T₀, hside, hβ] with j htT hs hb x w1 w2 w3
  have hw : 0 ≤ (ζW j) ^ 2 * (twoLoopSpacing ℓ_conf M₁ j)⁻¹ ^ 8 := by positivity
  have h := hT (M := twoLoopTorusSide M₁ K j) (m := 2 ^ K j * dyadicConfBase M₁ j) rfl htT hs
    hb hw x w1 w2 w3
  refine le_trans h (neg_nonpos.mpr ?_)
  positivity

/-! ## Section 3. The three carries from the steps -/

/-- **THE CARRIES OF THE THREE TOWER PAIRS OF SU(2) FROM THEIR STEPS OVER SINGLE RUNGS.** Along
the spacings and the tori of a schedule, for every sequence of couplings and every factor
`ζW`: if the pseudoscalar pair, the pair of the component `(0, 1)` of the stress field and the
pair of the difference field with the factor `ζW²` have the steps `PairRungSteps` (the last two
at the gaps in the cone `15 |n|² ≤ 16 n₀²`), then the first two have the carry
`PairCarry (1 / 2)` of root 2530 and the third the carry `DiffPairCarry (1 / 2)` of root
2557. -/
theorem su2_threeTowerCarries_of_rungSteps (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc ζW : ℕ → ℝ)
    (h0 : PairRungSteps (pseudoPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun _ ↦ True))
    (h1 : PairRungSteps (stressPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungSteps (diffPair ζW ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    PairCarry (1 / 2) (pseudoPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
        (twoLoopTorusSide M₁ K) β_sc (fun _ ↦ True) ∧
      PairCarry (1 / 2) (stressPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
        (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2) ∧
      DiffPairCarry (1 / 2) ζW ℓ_conf M₁ K β_sc :=
  ⟨pairCarry_of_rungSteps h0
      (su2_pseudoPair_nonpos_at_levels L F_sc hplaq hchi hℓ M₁ K β_sc),
    pairCarry_of_rungSteps h1
      (su2_stressPair_nonpos_at_levels L F_sc hplaq hchi hℓ M₁ K β_sc),
    pairCarry_of_rungSteps h2
      (su2_diffPair_nonpos_at_levels L F_sc hplaq hchi ℓ_conf M₁ K β_sc ζW)⟩

end StepsAndCarries

section Weld

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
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
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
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
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Filter Topology MeasureTheory Finset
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
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerStatementWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D (withFourKindRows fourKindGrowth)
open Aperanton.FourKindTowerAtABaseExponent4D
  (withCurvExponent tunedTower_withFourKindRows_classLaws_atBase)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (DiffPairCarry su2_fourKindTower_weyl_excited_of_carry)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D
  (su2_fourKindTower_floors_of_carries)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)

/-! ## Section 4. The tower statement for SU(2) from the steps of the three pairs -/

/-- **THE TOWER STATEMENT AT A BASE EXPONENT FOR SU(2) FROM THE STEPS OF THE THREE PAIRS.** For
a group datum of SU(2) with the fundamental plaquette function, along a two-loop schedule with
positive couplings: IF the pseudoscalar pair, the pair of the component `(0, 1)` of the stress
field and the pair of the difference field with the factor `ζW²` have the steps
`PairRungSteps` over single rungs; the trace mixing has a limit that is not zero; the
couplings, the diagonal stress factor and the word subtractions have polynomial bounds in the
inverse spacing; `fourKindGrowth ^ k * a → 0` for every `k`; AND the remaining conjuncts of
the tower statement hold for the tower with four kinds at the exponents
`withCurvExponent canonicalReflWiredPUV q`, THEN the tower statement with growth at a base
exponent of root 2561 holds along the schedule. -/
theorem su2_towerStatementAtBase_of_three_rungSteps
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    (F_sc : FaithfulGaugeCarrier SU2Group L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ z_diag z_tr ζs ζp ζT ζW : ℕ → ℝ) (K : ℕ → ℕ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule SU2Group L β_cross δβ m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hW : ∀ m : ℕ, 0 < ζW m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |twoLoopBetaSchedule SU2Group L β_cross δβ m| ≤
        C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β)
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_d)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_s)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0))
    (q : ℕ)
    (h0 : PairRungSteps (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ) (fun _ ↦ True))
    (h1 : PairRungSteps (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungSteps
      (diffPair ζW ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (hrem : RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁
      β_cross δβ K
      (fourKindTunedTower L hℓ M₁ β_cross δβ z_diag z_tr ζs ζp ζT ζW polySub hβ_pos hzd_pos hW)
      (withCurvExponent canonicalReflWiredPUV q)) :
    FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K := by
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_rungSteps L F_sc hplaq hchi hℓ M₁ K
    (twoLoopBetaSchedule SU2Group L β_cross δβ) ζW h0 h1 h2
  exact su2_towerStatementAtBase_of_three_carries L F_sc F_faith hplaq hchi hℓ hz_ne M₁
    β_cross δβ z_diag z_tr ζs ζp ζT ζW K polySub hβ_pos hzd_pos hW hZ_tr hβ_poly hzd_poly
    hsub_poly hrate q (by norm_num) (by norm_num) (by norm_num) c0 c1 c2 hrem

end Weld

end

end Aperanton.TowerPairRungStepsOfSU2
