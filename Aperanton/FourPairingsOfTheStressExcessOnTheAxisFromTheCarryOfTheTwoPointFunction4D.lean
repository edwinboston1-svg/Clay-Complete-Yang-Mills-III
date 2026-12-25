/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
import Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D

/-!
# The four pairings of the stress excess on the axis from the carry of the two-point function

Namespace
`Aperanton.FourPairingsOfTheStressExcessOnTheAxisFromTheCarryOfTheTwoPointFunction4D`.

## What it binds

The site two-point function of the rescaled cube field on the torus of a rung, the gap of the
cells of a pair, the carry of the two-point function and its identity with the covariance of
two cube cells (`torusPair`, `cellGap`, `TwoPointCarry`, `siteCorr_two_eq_cov`, root 2391); the
pair of the cube field at two cells of a rung, the pair of a level and its carry cell by cell
(`rungCubePair`, `levelPair`, `CubePairCarried`, `Over`, roots 2532 and 2540); the carries of
the smeared numbers and the pairing from the carry cell by cell (`PairingCarried`,
`StressPairingCarriedUpTo`, `StressThirdCarriedUpTo`, `pairingCarried_of_cubePairCarried`, root
2558); the symbols of the cells of the axis, the carries of their six smeared numbers and the
bundle with them (`axisSym`, `StressExcessSmearedAxisCarry`,
`CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp`, root 2559); the carries of the
two numbers with the stress field from their steps (`stressPairingCarriedUpTo_of_steps`,
`stressThirdCarriedUpTo_of_steps`, root 2565); the steps of the two-point function beyond the
reach of its law and the carry at every size from them (`TwoPointStepsBeyondReach`,
`su2_carry_at_every_size_of_steps_beyond_reach`, `exists_errors_tendsto_zero`, root 2460); the
bundle of the second premise with two free members (`CoverAnnulusOrdersWithLayer2AHyp`,
`su2_coverAnnulusOrdersLayer2AHyp_of_carry_and_floor`,
`fourPointConjunct_of_stressExcessAtLargeRungs`, root 2489).

## What it holds

1. THE MIRROR OF A CELL OF A FINE GRID (`spacing_eq_two_pow_mul`, `floor_mirror`,
   `floor_mirror_self`). The spacing of a level is `2 ^ k` times the spacing of the rung `k`
   steps above it. For spacings `a > 0` and `A = D a`, `D ≥ 1` a natural number: the point at
   the middle of the mirror of the cell of `w` at the spacing `a` has, at the spacing `A`, the
   cell with the index `-⌊w / A⌋ - 1`.
2. THE REFLECTION OF THE SITE OF AN INDEX (`cellRefl0_idxSite_of`). On every torus the
   reflection of the site of an index `k` is the site of every index with the time `-k 0 - 1`
   and the other coordinates of `k`.
3. THE PAIR OF TWO CELLS FROM THE TWO-POINT FUNCTION (`cubePairCarried_of_torusPair`). For
   every group with a faithful carrier, a level `j`, a rung `m ≥ j` and cells `n`, `n'` of the
   level: if at every pair of points whose first point has, at the level `j`, the cell that is
   the mirror of `n` and whose second point has the cell `n'`, the two-point function at the
   rung `m` is within `η` times the size of its value at the level `j` of that value, then the
   pair of the cube field is carried cell by cell within `η` (`CubePairCarried`). The proof
   takes a point `w` of the cell of the rung that is the mirror of `σ` and a point `w'` of the
   cell `τ`, moves the time of `w` to the middle of the mirror of its cell, and reads both
   sides at that pair off `siteCorr_two_eq_cov`.
4. THE CELLS OF THE AXIS (`infNormZ4_gap_ax`, `pairingCarried_axis_of_torusPair`). The gap of a
   pair whose first point lies in the mirror of the cell of the axis at the time `k₁` and
   whose second point lies in the cell at the time `k₂` has the largest coordinate
   `k₁ + k₂ + 1`. If the two-point function is carried within `η` on the window of the gaps
   from `t` to `8 t - 1` and `k₁ + k₂ + 1` lies in it, the pairing of the symbols of the two
   cells is carried within `η`.
5. THE CARRY ON ONE WINDOW (`TwoPointCarryWithStressAxisCarry`,
   `twoPointCarry_of_carryWithStress`, `stressExcessSmearedAxisCarry_of_carryWithStress`). The
   statement: window sizes `t j`, monotone and unbounded, with `(t j)¹⁵⁰⁰ ≤ β j` from a level
   on, errors `η j → 0`, the carry of the two-point function on the window of the level from
   a level on, and at infinitely many levels the carries within one half, up to one positive
   factor, of the pairing of the smeared stress field at the time `t j - 1` and of the third
   cumulant of the reflected pair at the times `t j - 1`, `2 t j - 1` with it. For every group
   with a faithful carrier and every coupling sequence it gives `TwoPointCarry` of root 2391
   and `StressExcessSmearedAxisCarry` of root 2559: the four pairings of the cube field are at
   the gaps `2 t - 1`, `4 t - 1`, `3 t - 1`, `3 t - 1` of the window.
6. THE STEPS ON ONE WINDOW (`eight_window_pow_le`, `TwoPointStepsWithStressAxisSteps`,
   `twoPointStepsBeyondReach_of_stepsWithStress`,
   `su2_twoPointCarryWithStressAxisCarry_of_steps`). The statement: windows as in 5, errors
   `e j m ≥ 0` with partial sums at most `σ j → 0`, from a level on the steps of the two-point
   function over one rung at the pairs of the window beyond the reach of its law, and at
   infinitely many levels the steps over one rung, up to factors `λ j m > 0`, of the two
   numbers with the stress field. For every group it gives `TwoPointStepsBeyondReach` of root
   2460; for SU(2) with the fundamental plaquette function along couplings with the relation
   of one loop it gives the statement of 5.
7. THE SECOND PREMISE OF SU(2)
   (`CoverAnnulusOrdersTwoPointCarryWithStressAxisCarryLayer2AHyp`,
   `CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp`, and six theorems). The
   bundle of root 2489 with the statement of 5, or of 6, as its one further member gives
   `CoverAnnulusOrdersLayer2AHyp`, along couplings with the relation of one loop and along the
   faithful schedules of two loops; the bundle with the statement of 6 gives the bundle of root
   2559, so the end theorems that take that bundle hold with it.

## The constants at the values their hypotheses force

The window exponent is 1500, the exponent of root 2559: the six bounds of root 2551 are at the
window `(t j)⁵` and ask its 300th power below the coupling. `TwoPointCarry` asks the exponent
300 of its own window; a window with the exponent 1500 has it once `t j ≥ 1`. The steps of
root 2460 ask `(8 t j)³⁰⁰ ≤ β j`; from `(t j)¹⁵⁰⁰ ≤ β j` this holds once `t j ≥ 2`, since then
`8 t j ≤ (t j)⁵`. The gaps of the four pairings, `2 t - 1`, `3 t - 1`, `4 t - 1`, lie between
`t` and `8 t - 1` once `t ≥ 1`. The carry of the pairings is within `η j`, at most one half
from a level on; the tolerance of the carries from the steps is `exp (σ j) - 1`, at most one
half from a level on.

## The controls

At `a = A = 1` and `w = 0` statement 1 reads `⌊-1/2⌋ = -1`. At `k₁ = k₂ = 0` the gap of
statement 4 is `1`: the mirror of the cell at the time `0` is the cell at the time `-1`, next
to it. With `η = 0` statement 3 says that equal two-point functions at the pairs of points give
equal pairs of cells. The forged claim offers the index `-⌊w / A⌋` in the place of
`-⌊w / A⌋ - 1` in statement 1.

## The field it works towards

The four-point conjunct of the second premise for SU(2): with the carry of the two-point
function on a window of the exponent 1500, the conjunct follows from the carries, or from the
steps over single rungs, of two numbers with the stress field; the four pairings of the cube
field are read off the two-point function.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.FourPairingsOfTheStressExcessOnTheAxisFromTheCarryOfTheTwoPointFunction4D

noncomputable section

section Axis

open Filter Topology MeasureTheory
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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open scoped Real
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero ax_of_ne cellCentre)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov wCum3)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (wCum3_rotate wCum3_const_mul_right stressFloor stressFloor_pos)
open Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D
  (wCum3_affine_right)
open Aperanton.NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D
  (cubeCubeCov_eq_wCov)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D
  (rungCubePair rungStressPair rungTriple)
open Aperanton.ClaySpecFlatLimit4D (symInt)
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D
  (levelPair levelStressPair levelTriple CubePairCarried)
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D
  (StressPairCarriedUpTo TripleCarriedUpTo
    stressExcessAtLargeRungs_of_level_and_scaled_carries)
open Aperanton.BoundsOfTheSixNumbersOfSingleCellsOfSU2OnTheAxisAndTheComparisonUnderCarries4D
  (carried_comparison su2_axis_six_bounds)
open Aperanton.ExcessOfTheThirdCumulantWithAStressCubeOverThePairsOfSU2AtTheLatticeScale4D
  (cubePairConst cubePairConst_pos stressFloor_sq)
open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D (tripleCost)
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
  (StressExcessAtLargeRungs)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfItsThreeCellNumbersOnTheAxis4D
open Aperanton.ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D
  (PairingCarried StressPairingCarriedUpTo StressThirdCarriedUpTo
    pairingCarried_of_cubePairCarried stressPairingCarriedUpTo_of_cells
    stressThirdCarriedUpTo_of_cells stressExcessAtLargeRungs_of_level_and_smeared_carries)
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D (Over)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (axisSym StressExcessSmearedAxisCarry)
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
  (axisVec infNormZ4_axisVec)

/-! ## Section 1. The spacing of a level and the mirror of a cell of a fine grid -/

/-- The spacing of a level is `2 ^ k` times the spacing of the rung `k` steps above it. -/
theorem spacing_eq_two_pow_mul {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁)
    (j k : ℕ) :
    twoLoopSpacing ℓ_conf M₁ j = (2 : ℝ) ^ k * twoLoopSpacing ℓ_conf M₁ (j + k) := by
  induction k with
  | zero => rw [pow_zero, one_mul, Nat.add_zero]
  | succ k ih =>
    have hhalf := (twoLoopSpacing_properties hℓ hM₁).2.2.1 (j + k)
    have e : j + (k + 1) = j + k + 1 := rfl
    rw [e, hhalf, pow_succ, ih]
    ring

/-- **THE MIRROR OF A CELL OF A FINE GRID LIES IN THE MIRROR OF ITS CELL OF A COARSER GRID.** For
    a spacing `a > 0` and the spacing `A = D a` of a grid `D ≥ 1` times as coarse: the point at
    the middle of the mirror of the cell of `w` at the spacing `a` has, at the spacing `A`, the
    cell with the index `-⌊w / A⌋ - 1`. -/
theorem floor_mirror {a A w : ℝ} {D : ℕ} (ha : 0 < a) (hD : 1 ≤ D) (hA : A = (D : ℝ) * a) :
    ⌊(-((⌊w / a⌋ : ℝ) + 1 / 2) * a) / A⌋ = -⌊w / A⌋ - 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hD)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊w / a⌋ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊w / A⌋ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ w / a := by
    rw [hk]
    exact Int.floor_le _
  have hk2 : w / a < (k : ℝ) + 1 := by
    rw [hk]
    exact Int.lt_floor_add_one _
  have hn1 : (n : ℝ) ≤ w / A := by
    rw [hn]
    exact Int.floor_le _
  have hn2 : w / A < (n : ℝ) + 1 := by
    rw [hn]
    exact Int.lt_floor_add_one _
  have hwa : w / a = (D : ℝ) * (w / A) := by
    rw [hA, mul_div_assoc', mul_div_mul_left _ _ hDpos.ne']
  have h1 : (n : ℝ) * (D : ℝ) ≤ w / a := by
    rw [hwa, mul_comm (n : ℝ) (D : ℝ)]
    exact mul_le_mul_of_nonneg_left hn1 hDpos.le
  have h2 : w / a < ((n : ℝ) + 1) * (D : ℝ) := by
    rw [hwa, mul_comm ((n : ℝ) + 1) (D : ℝ)]
    exact mul_lt_mul_of_pos_left hn2 hDpos
  have i1 : n * (D : ℤ) < k + 1 := by
    have h : (n : ℝ) * (D : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt h1 hk2
    exact_mod_cast h
  have i2 : k < (n + 1) * (D : ℤ) := by
    have h : (k : ℝ) < ((n : ℝ) + 1) * (D : ℝ) := lt_of_le_of_lt hk1 h2
    exact_mod_cast h
  have j1 : n * (D : ℤ) ≤ k := Int.lt_add_one_iff.mp i1
  have j2 : k + 1 ≤ (n + 1) * (D : ℤ) := Int.add_one_le_iff.mpr i2
  have r1 : (n : ℝ) * (D : ℝ) ≤ (k : ℝ) := by exact_mod_cast j1
  have r2 : (k : ℝ) + 1 ≤ ((n : ℝ) + 1) * (D : ℝ) := by exact_mod_cast j2
  have e : (-((k : ℝ) + 1 / 2) * a) / A = -((k : ℝ) + 1 / 2) / (D : ℝ) := by
    rw [hA, mul_div_mul_right _ _ ha.ne']
  rw [← hk, ← hn, e, Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ hDpos]
    linarith only [r2]
  · rw [div_lt_iff₀ hDpos]
    linarith only [r1]

/-- The mirror of a cell of a grid: the point at the middle of the mirror of the cell of `w`
    has the cell with the index `-⌊w / a⌋ - 1`. -/
theorem floor_mirror_self {a w : ℝ} (ha : 0 < a) :
    ⌊(-((⌊w / a⌋ : ℝ) + 1 / 2) * a) / a⌋ = -⌊w / a⌋ - 1 :=
  floor_mirror (D := 1) ha le_rfl (by rw [Nat.cast_one, one_mul])

/-! ## Section 2. The reflection of the site of an index -/

/-- The reflection of the site of an index is the site of the index with the time `-k - 1`. -/
theorem cellRefl0_idxSite_of {N : Fin 4 → ℕ} {k k' : Fin 4 → ℤ} (h0 : k' 0 = -k 0 - 1)
    (hne : ∀ μ : Fin 4, μ ≠ 0 → k' μ = k μ) : cellRefl0 (idxSite N k) = idxSite N k' := by
  funext μ
  unfold cellRefl0
  by_cases hμ : μ = 0
  · subst hμ
    rw [Function.update_self]
    change -((k 0 : ℤ) : ZMod (N 0)) - 1 = ((k' 0 : ℤ) : ZMod (N 0))
    rw [h0, Int.cast_sub, Int.cast_neg, Int.cast_one]
  · rw [Function.update_of_ne hμ]
    change ((k μ : ℤ) : ZMod (N μ)) = ((k' μ : ℤ) : ZMod (N μ))
    rw [hne μ hμ]

/-! ## Section 3. The pair of two cells from the two-point function at pairs of points -/

/-- **THE CARRY OF THE PAIR OF TWO CELLS FROM THE CARRY OF THE TWO-POINT FUNCTION AT THE PAIRS OF
    POINTS OF THE TWO CELLS.** For a level `j`, a rung `m ≥ j` and cells `n`, `n'` of the level:
    if at every pair of points whose first point has, at the level `j`, the cell that is the
    mirror of `n` and whose second point has the cell `n'`, the two-point function of the
    rescaled cube field at the rung `m` is within `η` times the size of its value at the level
    `j` of that value, then the pair of the cube field is carried cell by cell from the level
    to the rung within `η`. -/
theorem cubePairCarried_of_torusPair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {η : ℝ} {j m : ℕ} (hjm : j ≤ m) (n n' : Fin 4 → ℤ)
    (h : ∀ x : SpacetimeN 2,
      cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0 0 = -n 0 - 1 →
      (∀ μ : Fin 4, μ ≠ 0 → cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0 μ = n μ) →
      cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 1 = n' →
      |torusPair F ℓ_conf M₁ K β_sc m x - torusPair F ℓ_conf M₁ K β_sc j x| ≤
        η * |torusPair F ℓ_conf M₁ K β_sc j x|) :
    CubePairCarried F ℓ_conf M₁ K β_sc η j m n n' := by
  have hM : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ham := (twoLoopSpacing_properties hℓ hM).1 m
  have hA : twoLoopSpacing ℓ_conf M₁ j =
      ((2 ^ (m - j) : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h0 := spacing_eq_two_pow_mul hℓ hM j (m - j)
    rw [Nat.add_sub_cancel' hjm] at h0
    have h2 : ((2 ^ (m - j) : ℕ) : ℝ) = (2 : ℝ) ^ (m - j) := by simp
    rw [h2]
    exact h0
  unfold CubePairCarried
  intro σ τ hσ hτ
  unfold Over at hσ hτ
  obtain ⟨w, hw, hwσ⟩ := hσ
  obtain ⟨w', hw', hwτ⟩ := hτ
  obtain ⟨u, hu⟩ : ∃ u : Spacetime4, u = Function.update w 0
      (-((⌊w 0 / twoLoopSpacing ℓ_conf M₁ m⌋ : ℝ) + 1 / 2) * twoLoopSpacing ℓ_conf M₁ m) :=
    ⟨_, rfl⟩
  have hu0 : u 0 =
      -((⌊w 0 / twoLoopSpacing ℓ_conf M₁ m⌋ : ℝ) + 1 / 2) * twoLoopSpacing ℓ_conf M₁ m := by
    rw [hu, Function.update_self]
  have hune : ∀ μ : Fin 4, μ ≠ 0 → u μ = w μ := fun μ hμ ↦ by
    rw [hu, Function.update_of_ne hμ]
  obtain ⟨x, hx⟩ : ∃ x : SpacetimeN 2, x = ![u, w'] := ⟨_, rfl⟩
  have hx0 : x 0 = u := congrFun hx 0
  have hx1 : x 1 = w' := congrFun hx 1
  -- the cells of the pair at the rung `m`
  have f0 : ⌊x 0 0 / twoLoopSpacing ℓ_conf M₁ m⌋ =
      -⌊w 0 / twoLoopSpacing ℓ_conf M₁ m⌋ - 1 := by
    rw [hx0, hu0]
    exact floor_mirror_self ham
  have fne : ∀ μ : Fin 4, μ ≠ 0 → ⌊x 0 μ / twoLoopSpacing ℓ_conf M₁ m⌋ =
      ⌊w μ / twoLoopSpacing ℓ_conf M₁ m⌋ := fun μ hμ ↦ by
    rw [hx0, hune μ hμ]
  have e1 : cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K m))
        (fun μ ↦ ⌊w μ / twoLoopSpacing ℓ_conf M₁ m⌋)) =
      idxSite (cube4 (twoLoopTorusSide M₁ K m))
        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0) :=
    cellRefl0_idxSite_of (k := fun μ ↦ ⌊w μ / twoLoopSpacing ℓ_conf M₁ m⌋)
      (k' := cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0) f0 fne
  have e2 : cellRefl0 (cellSite (cube4 (twoLoopTorusSide M₁ K m))
      (twoLoopSpacing ℓ_conf M₁ m) w) = σ := by
    rw [hwσ, cellRefl0_involutive]
  have cm0 : idxSite (cube4 (twoLoopTorusSide M₁ K m))
      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0) = σ := e1.symm.trans e2
  have cm1 : idxSite (cube4 (twoLoopTorusSide M₁ K m))
      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1) = τ := by
    have e : cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1 =
        fun μ ↦ ⌊w' μ / twoLoopSpacing ℓ_conf M₁ m⌋ := by
      funext μ
      change ⌊x 1 μ / twoLoopSpacing ℓ_conf M₁ m⌋ = ⌊w' μ / twoLoopSpacing ℓ_conf M₁ m⌋
      rw [hx1]
    rw [e]
    exact hwτ
  -- the cells of the pair at the level `j`
  have cj0a : cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0 0 = -n 0 - 1 := by
    change ⌊x 0 0 / twoLoopSpacing ℓ_conf M₁ j⌋ = -n 0 - 1
    rw [hx0, hu0, ← hw 0]
    exact floor_mirror ham Nat.one_le_two_pow hA
  have cj0b : ∀ μ : Fin 4, μ ≠ 0 →
      cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0 μ = n μ := fun μ hμ ↦ by
    change ⌊x 0 μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n μ
    rw [hx0, hune μ hμ]
    exact hw μ
  have cj1 : cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 1 = n' := by
    funext μ
    change ⌊x 1 μ / twoLoopSpacing ℓ_conf M₁ j⌋ = n' μ
    rw [hx1]
    exact hw' μ
  have hcar := h x cj0a cj0b cj1
  have em : torusPair F ℓ_conf M₁ K β_sc m x = rungCubePair F ℓ_conf M₁ K β_sc m σ τ := by
    unfold torusPair rungCubePair
    rw [siteCorr_two_eq_cov, cm0, cm1]
  have ej : torusPair F ℓ_conf M₁ K β_sc j x = levelPair F ℓ_conf M₁ K β_sc j n n' := by
    unfold torusPair levelPair rungCubePair
    rw [siteCorr_two_eq_cov, cj1,
      ← cellRefl0_idxSite_of (N := cube4 (twoLoopTorusSide M₁ K j)) (k := n)
        (k' := cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0) cj0a cj0b]
  rw [em, ej] at hcar
  exact hcar

/-! ## Section 4. The cells of the axis -/

/-- The gap of the cells of a pair of points whose first point lies in the mirror of the cell
    of the axis at the time `k₁` and whose second point lies in the cell of the axis at the
    time `k₂`: its largest coordinate is `k₁ + k₂ + 1`. -/
theorem infNormZ4_gap_ax {a : ℝ} {x : SpacetimeN 2} {k₁ k₂ : ℤ} {g : ℕ}
    (h0 : cellIdx a 2 x 0 0 = -ax k₁ 0 - 1)
    (hne : ∀ μ : Fin 4, μ ≠ 0 → cellIdx a 2 x 0 μ = ax k₁ μ)
    (h1 : cellIdx a 2 x 1 = ax k₂) (hg : k₁ + k₂ + 1 = (g : ℤ)) :
    infNormZ4 (cellGap a x) = g := by
  have e : cellGap a x = ax (g : ℤ) := by
    funext μ
    change cellIdx a 2 x 1 μ - cellIdx a 2 x 0 μ = ax (g : ℤ) μ
    by_cases hμ : μ = 0
    · subst hμ
      rw [h1, h0, ax_zero, ax_zero, ax_zero]
      have := hg
      omega
    · rw [h1, hne μ hμ, ax_of_ne k₂ hμ, ax_of_ne k₁ hμ, ax_of_ne (g : ℤ) hμ, sub_zero]
  rw [e]
  exact infNormZ4_axisVec g

/-- **THE CARRY OF THE PAIRING OF THE SYMBOLS OF TWO CELLS OF THE AXIS FROM THE CARRY OF THE
    TWO-POINT FUNCTION ON A WINDOW.** If the two-point function is carried from the level `j` to
    the rung `m ≥ j` within `η` at every pair whose cells at the level `j` are between `t` and
    `8 t - 1` apart, and `k₁ + k₂ + 1` lies in that range, then the pairing of the symbols of
    the cells of the axis at the times `k₁` and `k₂` of the level `j` is carried within `η`. -/
theorem pairingCarried_axis_of_torusPair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {η : ℝ} {j m : ℕ} (hjm : j ≤ m) {t : ℕ} (k₁ k₂ : ℤ) {g : ℕ}
    (hg : k₁ + k₂ + 1 = (g : ℤ)) (hlo : t ≤ g) (hhi : g + 1 ≤ 8 * t)
    (h : ∀ x : SpacetimeN 2,
      t ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t →
      |torusPair F ℓ_conf M₁ K β_sc m x - torusPair F ℓ_conf M₁ K β_sc j x| ≤
        η * |torusPair F ℓ_conf M₁ K β_sc j x|) :
    PairingCarried F ℓ_conf M₁ K β_sc η j m (axisSym hℓ M₁ j k₁) (axisSym hℓ M₁ j k₂) := by
  have ha := (twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 j
  have hc : CubePairCarried F ℓ_conf M₁ K β_sc η j m (ax k₁) (ax k₂) :=
    cubePairCarried_of_torusPair F hℓ M₁ K β_sc hjm (ax k₁) (ax k₂) (fun x h0 hne h1 ↦ by
      have hgap := infNormZ4_gap_ax h0 hne h1 hg
      refine h x ?_ ?_
      · rw [hgap]
        exact hlo
      · rw [hgap]
        exact hhi)
  have hcell : ∀ k : ℤ, ∀ v : Spacetime4, (axisSym hℓ M₁ j k).1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = ax k μ :=
    fun k _ hv μ ↦ cellSym_cell ha (ax k) hv μ
  have hre : ∀ k : ℤ, ∀ v : Spacetime4, 0 ≤ ((axisSym hℓ M₁ j k).1 v).re :=
    fun k v ↦ cellSym_re_nonneg ha (ax k) v
  exact pairingCarried_of_cubePairCarried F hℓ M₁ K β_sc _ _ (hcell k₁) (hcell k₂) (hre k₁)
    (hre k₂) hc

/-! ## Section 5. The two-point carry with the two carries of the stress field -/

/-- **THE CARRY OF THE TWO-POINT FUNCTION ON A WINDOW WITH THE CARRIES OF THE TWO NUMBERS OF THE
    STRESS FIELD ON THE AXIS.** There are window sizes `t j`, monotone and unbounded, with
    `(t j)¹⁵⁰⁰ ≤ β j` from a level on, and errors `η j → 0`, such that: from a level on, at all
    but finitely many rungs `m`, the two-point function of the rescaled cube field at every
    pair whose cells at the level `j` are between `t j` and `8 t j - 1` apart is within `η j`
    times the size of its value at the level `j` of that value; and at infinitely many levels
    `j`, at all but finitely many rungs `m`, the pairing of the smeared stress field of the
    symbol of the cell of the axis at the time `t j - 1`, and the third cumulant of the
    reflected pair of the symbols at the times `t j - 1` and `2 t j - 1` with it, are carried
    within one half up to one positive factor of the stress field of the rung. -/
def TwoPointCarryWithStressAxisCarry {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (η : ℕ → ℝ), Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 1500 ≤ β_sc j) ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      |torusPair F ℓ_conf M₁ K β_sc m x - torusPair F ℓ_conf M₁ K β_sc j x| ≤
        η j * |torusPair F ℓ_conf M₁ K β_sc j x|) ∧
    ∃ᶠ j in atTop, ∀ᶠ m in atTop, ∃ lamS : ℝ, 0 < lamS ∧
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (1 / 2) lamS j m
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (1 / 2) lamS j m
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1))
        (axisSym hℓ M₁ j ((t j : ℤ) - 1))

/-- **THE CARRY OF THE TWO-POINT FUNCTION OF ROOT 2391 FROM IT.** For every group with a
    faithful carrier and every coupling sequence: a window with `(t j)¹⁵⁰⁰ ≤ β j` has
    `(t j)³⁰⁰ ≤ β j` once `t j ≥ 1`. -/
theorem twoPointCarry_of_carryWithStress {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : TwoPointCarryWithStressAxisCarry F hℓ M₁ K β_sc) :
    TwoPointCarry F ℓ_conf M₁ K β_sc := by
  obtain ⟨t, η, htmono, httop, hβ, hη0, hpair, _⟩ := h
  unfold TwoPointCarry
  refine ⟨t, η, htmono, httop, ?_, hη0, hpair⟩
  filter_upwards [hβ, httop.eventually_ge_atTop 1] with j hj h1
  have h1r : (1 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h1
  exact (pow_le_pow_right₀ h1r (by norm_num : 300 ≤ 1500)).trans hj

/-- **THE SIX CARRIES ON THE AXIS FROM IT.** For every group with a faithful carrier and every
    coupling sequence: the carry of the two-point function on a window with `(t j)¹⁵⁰⁰ ≤ β j`
    and the two carries of the numbers with the stress field give the carries of the six
    smeared numbers of root 2559; the four pairings of the cube field are read off the
    two-point function at the gaps `2 t j - 1`, `4 t j - 1`, `3 t j - 1`, `3 t j - 1`. -/
theorem stressExcessSmearedAxisCarry_of_carryWithStress {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (h : TwoPointCarryWithStressAxisCarry F hℓ M₁ K β_sc) :
    StressExcessSmearedAxisCarry F hℓ M₁ K β_sc := by
  obtain ⟨t, η, _, httop, hβ, hη0, hpair, hfreq⟩ := h
  have hsmall : ∀ᶠ j in atTop, η j ≤ 1 / 2 := by
    filter_upwards [(tendsto_order.1 hη0).2 (1 / 2) (by norm_num)] with j hj using hj.le
  have hev : ∀ᶠ j in atTop, (∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      |torusPair F ℓ_conf M₁ K β_sc m x - torusPair F ℓ_conf M₁ K β_sc j x| ≤
        η j * |torusPair F ℓ_conf M₁ K β_sc j x|) ∧ η j ≤ 1 / 2 ∧ 1 ≤ t j := by
    filter_upwards [hpair, hsmall, httop.eventually_ge_atTop 1] with j h1 h2 h3
    exact ⟨h1, h2, h3⟩
  unfold StressExcessSmearedAxisCarry
  refine ⟨t, httop, hβ, (hfreq.and_eventually hev).mono fun j hj ↦ ?_⟩
  obtain ⟨hstress, hp, hη, ht1⟩ := hj
  filter_upwards [hstress, hp, eventually_ge_atTop j] with m hs hpm hjm
  obtain ⟨lamS, hl, cD, cK⟩ := hs
  have hhalf : ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      |torusPair F ℓ_conf M₁ K β_sc m x - torusPair F ℓ_conf M₁ K β_sc j x| ≤
        1 / 2 * |torusPair F ℓ_conf M₁ K β_sc j x| := fun x h1 h2 ↦
    (hpm x h1 h2).trans (mul_le_mul_of_nonneg_right hη (abs_nonneg _))
  have g1 : ((t j : ℤ) - 1) + ((t j : ℤ) - 1) + 1 = ((2 * t j - 1 : ℕ) : ℤ) := by
    have := ht1
    omega
  have g2 : (2 * (t j : ℤ) - 1) + (2 * (t j : ℤ) - 1) + 1 = ((4 * t j - 1 : ℕ) : ℤ) := by
    have := ht1
    omega
  have g3 : ((t j : ℤ) - 1) + (2 * (t j : ℤ) - 1) + 1 = ((3 * t j - 1 : ℕ) : ℤ) := by
    have := ht1
    omega
  have g4 : (2 * (t j : ℤ) - 1) + ((t j : ℤ) - 1) + 1 = ((3 * t j - 1 : ℕ) : ℤ) := by
    have := ht1
    omega
  have l2 : t j ≤ 2 * t j - 1 ∧ 2 * t j - 1 + 1 ≤ 8 * t j := by
    have := ht1
    omega
  have l3 : t j ≤ 3 * t j - 1 ∧ 3 * t j - 1 + 1 ≤ 8 * t j := by
    have := ht1
    omega
  have l4 : t j ≤ 4 * t j - 1 ∧ 4 * t j - 1 + 1 ≤ 8 * t j := by
    have := ht1
    omega
  exact ⟨lamS, hl,
    pairingCarried_axis_of_torusPair F hℓ M₁ K β_sc hjm _ _ g1 l2.1 l2.2 hhalf,
    pairingCarried_axis_of_torusPair F hℓ M₁ K β_sc hjm _ _ g2 l4.1 l4.2 hhalf,
    pairingCarried_axis_of_torusPair F hℓ M₁ K β_sc hjm _ _ g3 l3.1 l3.2 hhalf,
    pairingCarried_axis_of_torusPair F hℓ M₁ K β_sc hjm _ _ g4 l3.1 l3.2 hhalf,
    cD, cK⟩

end Axis

section SecondPremise

open Filter Topology Function MeasureTheory ProbabilityTheory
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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real

open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (torusPair cellGap)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
  (PairInReach)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_carry_at_every_size_of_steps_beyond_reach exists_errors_tendsto_zero)
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
  (tendsto_exp_sub_one)
open Aperanton.ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D
  (StressPairingCarriedUpTo StressThirdCarriedUpTo)
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (stressPairingCarriedUpTo_mono stressThirdCarriedUpTo_mono
    stressPairingCarriedUpTo_of_steps stressThirdCarriedUpTo_of_steps)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (axisSym StressExcessSmearedAxisCarry su2_stressExcessAtLargeRungs_of_smearedAxisCarry
    CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)

/-! ## Section 6. The steps over single rungs on one window -/

/-- A window with `(t j)¹⁵⁰⁰ ≤ β j` from a level on has `(8 t j)³⁰⁰ ≤ β j` from a level on:
    once `t j ≥ 2`, `8 t j ≤ (t j)⁵`. -/
theorem eight_window_pow_le {t : ℕ → ℕ} {β : ℕ → ℝ} (httop : Tendsto t atTop atTop)
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ 1500 ≤ β j) :
    ∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β j := by
  filter_upwards [hβ, httop.eventually_ge_atTop 2] with j hj h2
  have h2r : (2 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h2
  have h0 : (0 : ℝ) ≤ (t j : ℝ) := by linarith only [h2r]
  have h4 : (16 : ℝ) ≤ (t j : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (t j : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h2r 4
  have h16 : 16 * (t j : ℝ) ≤ (t j : ℝ) ^ 4 * (t j : ℝ) := mul_le_mul_of_nonneg_right h4 h0
  have e5 : (t j : ℝ) ^ 5 = (t j : ℝ) ^ 4 * (t j : ℝ) := pow_succ _ 4
  have h5 : 8 * (t j : ℝ) ≤ (t j : ℝ) ^ 5 := by
    rw [e5]
    linarith only [h16, h0]
  have h8 : ((8 * t j : ℕ) : ℝ) ≤ (t j : ℝ) ^ 5 := by
    push_cast
    exact h5
  calc ((8 * t j : ℕ) : ℝ) ^ 300 ≤ ((t j : ℝ) ^ 5) ^ 300 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h8 300
    _ = (t j : ℝ) ^ (5 * 300) := (pow_mul _ 5 300).symm
    _ = (t j : ℝ) ^ 1500 := by norm_num
    _ ≤ β j := hj

/-- **THE STEPS OF THE TWO-POINT FUNCTION BEYOND THE REACH OF ITS LAW ON A WINDOW WITH THE STEPS
    OF THE TWO NUMBERS OF THE STRESS FIELD ON THE AXIS.** There are window sizes `t j`, monotone
    and unbounded, with `(t j)¹⁵⁰⁰ ≤ β j` from a level on, errors `e j m`, factors `λ j m` and
    bounds `σ j → 0`, such that: from a level `j` on, `e j m ≥ 0` at `m ≥ j`, the partial sums
    of `e j` from `j` are at most `σ j`, and at every rung `m ≥ j` and every pair whose cells
    at the level `j` are between `t j` and `8 t j - 1` apart and which is beyond the reach of
    the law at the rung `m + 1`, the two-point function at the rung `m + 1` is within `e j m`
    times the size of its value at the rung `m` of that value; and at infinitely many levels
    `j` the factors are positive and at every rung `m ≥ j` the pairing of the smeared stress
    field of the symbol of the cell of the axis at the time `t j - 1`, and the third cumulant
    of the reflected pair of the symbols at the times `t j - 1` and `2 t j - 1` with it, are
    carried from the rung `m` to the rung `m + 1` within `e j m` up to the factor `λ j m`. -/
def TwoPointStepsWithStressAxisSteps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (e lam : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 1500 ≤ β_sc j) ∧ Tendsto σ atTop (𝓝 0) ∧
    (∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x →
        |torusPair F ℓ_conf M₁ K β_sc (m + 1) x - torusPair F ℓ_conf M₁ K β_sc m x| ≤
          e j m * |torusPair F ℓ_conf M₁ K β_sc m x|) ∧
    ∃ᶠ j in atTop, (∀ k, 0 < lam j k) ∧ ∀ m, j ≤ m →
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (e j m) (lam j m) m (m + 1)
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (e j m) (lam j m) m (m + 1)
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1))
        (axisSym hℓ M₁ j ((t j : ℤ) - 1))

/-- **THE STEPS OF ROOT 2460 FROM THEM.** For every group with a faithful carrier and every
    coupling sequence, the steps on one window give `TwoPointStepsBeyondReach`. -/
theorem twoPointStepsBeyondReach_of_stepsWithStress {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (h : TwoPointStepsWithStressAxisSteps F hℓ M₁ K β_sc) :
    TwoPointStepsBeyondReach F ℓ_conf M₁ K β_sc := by
  obtain ⟨t, e, _, σ, htmono, httop, hβ, hσ0, hstep, _⟩ := h
  unfold TwoPointStepsBeyondReach
  exact ⟨t, e, σ, htmono, httop, eight_window_pow_le httop hβ, hσ0, hstep⟩

/-- **THE CARRY ON ONE WINDOW FROM THE STEPS ON ONE WINDOW, SU(2).** For SU(2) with the
    fundamental plaquette function, along couplings with the relation of one loop: the steps
    of the two-point function beyond the reach of its law on a window with `(t j)¹⁵⁰⁰ ≤ β j`
    and the steps of the two numbers with the stress field give the carry of the two-point
    function on that window with the carries of the two numbers. -/
theorem su2_twoPointCarryWithStressAxisCarry_of_steps (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : TwoPointStepsWithStressAxisSteps F_sc hℓ M₁ K β_sc) :
    TwoPointCarryWithStressAxisCarry F_sc hℓ M₁ K β_sc := by
  obtain ⟨t, e, lam, σ, htmono, httop, hβ, hσ0, hstep, hfreq⟩ := h
  have hβ8 := eight_window_pow_le httop hβ
  obtain ⟨η, hη0, hη⟩ := exists_errors_tendsto_zero
    (Q := fun j ε => ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        |torusPair F_sc ℓ_conf M₁ K β_sc m x - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
          ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x|)
    (fun j ε ε' hQ hεε' m hm x hw1 hw2 =>
      (hQ m hm x hw1 hw2).trans (mul_le_mul_of_nonneg_right hεε' (abs_nonneg _)))
    (su2_carry_at_every_size_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8 hσ0 hstep)
  have hsmall : ∀ᶠ j in atTop, Real.exp (σ j) - 1 ≤ 1 / 2 := by
    filter_upwards [(tendsto_order.1 (tendsto_exp_sub_one hσ0)).2 (1 / 2) (by norm_num)]
      with j hj using hj.le
  unfold TwoPointCarryWithStressAxisCarry
  refine ⟨t, η, htmono, httop, hβ, hη0, ?_, ?_⟩
  · filter_upwards [hη] with j hj
    exact Filter.eventually_atTop.mpr ⟨j, fun m hm x hw1 hw2 => hj m hm x hw1 hw2⟩
  · refine (hfreq.and_eventually (hstep.and hsmall)).mono fun j hj ↦ ?_
    obtain ⟨⟨hlam, hst⟩, ⟨he, hsum, _⟩, hθ⟩ := hj
    filter_upwards [eventually_ge_atTop j] with m hm
    exact ⟨∏ k ∈ Finset.Ico j m, lam j k, Finset.prod_pos fun k _ ↦ hlam k,
      stressPairingCarriedUpTo_mono F_sc ℓ_conf M₁ K β_sc hθ
        (stressPairingCarriedUpTo_of_steps F_sc ℓ_conf M₁ K β_sc _ he hsum hlam
          (fun i hi ↦ (hst i hi).1) m hm),
      stressThirdCarriedUpTo_mono F_sc ℓ_conf M₁ K β_sc hθ
        (stressThirdCarriedUpTo_of_steps F_sc ℓ_conf M₁ K β_sc _ _ _ he hsum hlam
          (fun i hi ↦ (hst i hi).2) m hm)⟩

/-! ## Section 7. The bundles and the second premise of SU(2) -/

/-- The bundle with the moment bounds of the annulus mean, the midpoint clause, and the carry of
the two-point function on one window with the carries of the two numbers of the stress field,
`TwoPointCarryWithStressAxisCarry`. -/
def CoverAnnulusOrdersTwoPointCarryWithStressAxisCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointCarryWithStressAxisCarry F_sc hℓ M₁ K β_sc) True

/-- The bundle with the moment bounds of the annulus mean, the midpoint clause, and the steps of
the two-point function beyond the reach of its law on one window with the steps of the two
numbers of the stress field, `TwoPointStepsWithStressAxisSteps`. -/
def CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsWithStressAxisSteps F_sc hℓ M₁ K β_sc) True

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE CARRY OF THE TWO-POINT FUNCTION ON ONE WINDOW
WITH THE CARRIES OF THE TWO NUMBERS OF THE STRESS FIELD, SU(2), along couplings with the
relation of one loop. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_twoPointCarry_with_stress_axis_carry
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : CoverAnnulusOrdersTwoPointCarryWithStressAxisCarryLayer2AHyp F_sc hℓ M₁ K β_sc) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  have hc : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  unfold CoverAnnulusOrdersTwoPointCarryWithStressAxisCarryLayer2AHyp at h
  obtain ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, hjoint, _⟩ := h
  exact su2_coverAnnulusOrdersLayer2AHyp_of_carry_and_floor L_sc F_sc hplaq hcR hdim hℓ K hAF
    ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid,
      twoPointCarry_of_carryWithStress F_sc hℓ M₁ K β_sc hjoint,
      fourPointConjunct_of_stressExcessAtLargeRungs F_sc hℓ M₁ K β_sc
        (su2_stressExcessAtLargeRungs_of_smearedAxisCarry F_sc hplaq hℓ K hc hAF
          (stressExcessSmearedAxisCarry_of_carryWithStress F_sc hℓ M₁ K β_sc hjoint))⟩

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE CARRY OF THE TWO-POINT FUNCTION ON ONE WINDOW
WITH THE CARRIES OF THE TWO NUMBERS OF THE STRESS FIELD, SU(2), along a faithful schedule of two
loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_twoPointCarry_with_stress_axis_carry_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersTwoPointCarryWithStressAxisCarryLayer2AHyp F_sc hℓ M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) :=
  su2_coverAnnulusOrdersLayer2AHyp_of_twoPointCarry_with_stress_axis_carry L_sc F_sc hplaq hcR
    hdim hℓ K (su2_one_loop_relation_twoLoop F_sc hcR hℓ (M₁ := M₁) hβc hδ_lo hδ_zero) h

/-- THE BUNDLE WITH THE CARRY ON ONE WINDOW FROM THE BUNDLE WITH THE STEPS ON ONE WINDOW, SU(2),
along couplings with the relation of one loop. -/
theorem su2_twoPointCarryWithStressBundle_of_stepsBundle
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp F_sc hℓ M₁ K β_sc) :
    CoverAnnulusOrdersTwoPointCarryWithStressAxisCarryLayer2AHyp F_sc hℓ M₁ K β_sc := by
  unfold CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp at h
  unfold CoverAnnulusOrdersTwoPointCarryWithStressAxisCarryLayer2AHyp
  exact coverAnnulusOrdersWith_mono h
    (su2_twoPointCarryWithStressAxisCarry_of_steps F_sc hplaq hℓ K hAF) id

/-- THE BUNDLE OF ROOT 2559 FROM THE BUNDLE WITH THE STEPS ON ONE WINDOW, SU(2), along couplings
with the relation of one loop: the steps of the two-point function beyond the reach of its law
are its second member, and the carries of the six smeared numbers on the axis its fourth. -/
theorem su2_smearedAxisCarryBundle_of_twoPointStepsWithStressBundle
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp F_sc hℓ M₁ K β_sc) :
    CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp F_sc hℓ M₁ K β_sc := by
  unfold CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp at h
  unfold CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp
  obtain ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, hjoint, _⟩ := h
  exact ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid,
    twoPointStepsBeyondReach_of_stepsWithStress F_sc hℓ M₁ K β_sc hjoint,
    stressExcessSmearedAxisCarry_of_carryWithStress F_sc hℓ M₁ K β_sc
      (su2_twoPointCarryWithStressAxisCarry_of_steps F_sc hplaq hℓ K hAF hjoint)⟩

/-- THE BUNDLE OF ROOT 2559 FROM THE BUNDLE WITH THE STEPS ON ONE WINDOW, SU(2), along a faithful
schedule of two loops. -/
theorem su2_smearedAxisCarryBundle_of_twoPointStepsWithStressBundle_twoLoop
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp F_sc hℓ M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp F_sc hℓ M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) :=
  su2_smearedAxisCarryBundle_of_twoPointStepsWithStressBundle F_sc hplaq hℓ K
    (su2_one_loop_relation_twoLoop F_sc hcR hℓ (M₁ := M₁) hβc hδ_lo hδ_zero) h

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE STEPS OF THE TWO-POINT FUNCTION BEYOND THE
REACH OF ITS LAW ON ONE WINDOW WITH THE STEPS OF THE TWO NUMBERS OF THE STRESS FIELD, SU(2),
along a faithful schedule of two loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_twoPointSteps_with_stress_axis_steps_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersTwoPointStepsWithStressAxisStepsLayer2AHyp F_sc hℓ M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) :=
  su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop L_sc F_sc
    hplaq hcR hdim hℓ K hβc hδ_lo hδ_zero
    (su2_smearedAxisCarryBundle_of_twoPointStepsWithStressBundle_twoLoop F_sc hplaq hcR hℓ K
      hβc hδ_lo hδ_zero h)

end SecondPremise

end

end Aperanton.FourPairingsOfTheStressExcessOnTheAxisFromTheCarryOfTheTwoPointFunction4D
