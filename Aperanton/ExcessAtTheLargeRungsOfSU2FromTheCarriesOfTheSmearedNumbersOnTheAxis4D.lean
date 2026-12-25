/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D
import Aperanton.EndTheoremsOfTheLibraryAtTheTowerStatementWithGrowingCurvatureMultipliers4D

/-!
# The excess at the large rungs of SU(2) from the carries of the smeared numbers on the axis

Namespace `Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D`.

## What it binds

The carries of the smeared numbers of three symbols and the excess from the cell numbers of
one level with them (`PairingCarried`, `StressPairingCarriedUpTo`, `StressThirdCarriedUpTo`,
`stressExcessAtLargeRungs_of_level_and_smeared_carries`, and the three statements that the
carries cell by cell give them, root 2558); the bump inside a cell, the numbers of the cells of
the axis of SU(2) in the units of the lattice and the carries cell by cell on the axis
(`cellSym`, `su2_rungCubePair_ax`, `su2_rungStressPair_ax`, `su2_rungTriple_ax`,
`StressExcessAxisCarry`, root 2551); the six bounds of single cells of SU(2) on the axis and
the comparison of the scales (`su2_axis_six_bounds`, `carried_comparison`, root 2541); the
bundles of the second premise and the end theorem of SU(2) with the excess
(`CoverAnnulusOrdersWithLayer2AHyp`, `coverAnnulusOrdersWith_mono`,
`CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp`, root 2489; the bundle with the carries
cell by cell, root 2552); the tower statement at the class law with growth and the end theorem
of SU(2) with the excess at that statement (`FreeBaseTowerClassWithGrowthAtScheduleLimitHyp`,
root 2550; root 2555).

## What it holds

1. THE SYMBOLS OF THE CELLS OF THE AXIS AND THE CARRIES OF THEIR SMEARED NUMBERS (`axisSym`,
   `StressExcessSmearedAxisCarry`). The symbol of the cell of the axis at the time `k` of the
   level `j` is the bump of root 2551 inside that cell. The carries: window sizes `t j`,
   unbounded, with `(t j)¹⁵⁰⁰ ≤ β j` from a level on, such that at infinitely many levels `j`,
   at all but finitely many rungs `m`, six numbers of the two symbols at the times `t j - 1`
   and `2 t j - 1` are carried from the level to the rung: the four pairings of the smeared
   cube fields within one half, the pairing of the smeared stress field and the third cumulant
   with it within one half up to one positive factor of the stress field of the rung.
2. THE CARRIES CELL BY CELL GIVE THEM (`stressExcessSmearedAxisCarry_of_axisCarry`). For every
   group with a faithful carrier and every coupling sequence, `StressExcessAxisCarry` of root
   2551 gives `StressExcessSmearedAxisCarry`.
3. THE EXCESS OF SU(2) (`su2_stressExcessAtLargeRungs_of_smearedAxisCarry`). For SU(2) with
   the fundamental plaquette function, along couplings with the one-loop relation
   `log (1 / a m) / β m → 1 / c`, `c > 0`: `StressExcessSmearedAxisCarry` gives
   `StressExcessAtLargeRungs`.
4. THE BUNDLE AND THE END THEOREMS
   (`CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp`,
   `smearedAxisCarryBundle_of_axisCarryBundle`,
   `su2_stressExcessBundle_of_smearedAxisCarryBundle_twoLoop`,
   `su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop`,
   `su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_grow`,
   `su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry`). The
   bundle of root 2489 with the steps of the two-point function and the carries of statement
   1; it follows from the bundle of root 2552; along a faithful schedule of two loops of SU(2)
   it gives the bundle with the excess and the second premise `CoverAnnulusOrdersLayer2AHyp`;
   with a cold schedule of the defining carrier of SU(2) and the tower statement, at the class
   law with growth or as typed in root 937, the three structures of the finish line are
   inhabited.

## The constants at the values their hypotheses force

The window is `(t j)⁵`, the exponent 1500, the tolerance one half and the comparison of the
scales are those of root 2551: the proof of statement 3 is the proof of root 2551 with the
carries cell by cell replaced by the carries of the smeared numbers, through the statement of
root 2558 that takes the cell numbers of one level and the smeared carries. The integrals of
the two symbols are positive and enter no hypothesis: the level numbers are the cell numbers
times these integrals, and the carries are relative. At each pair of a level and a rung the
carries are six inequalities between twelve numbers of two fixed symbols.

## The controls

Statement 2: the hypothesis of this module follows from the hypothesis of root 2551, with the
same window sizes, the same levels, the same rungs and the same factors. The forged claim
offers the bundle with the excess along the schedule whose crossing coupling is raised by one.

## The field it works towards

The four-point conjunct of the second premise for SU(2): in the end theorem its place is taken
by `StressExcessSmearedAxisCarry`, a statement on six smeared numbers of two explicit symbols
at a level and at the later rungs. The carries are the hypotheses.
-/

set_option autoImplicit false

namespace Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D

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

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The symbols of the cells of the axis and the carries of their smeared numbers -/

/-- The symbol of the cell of the axis at the time `k` of the level `j`: the bump of root 2551
    inside that cell. -/
def axisSym {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (j : ℕ) (k : ℤ) : Sym :=
  cellSym (twoLoopSpacing ℓ_conf M₁ j)
    ((twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 j) (ax k)

/-- **THE CARRIES OF THE SMEARED NUMBERS OF THE STRESS EXCESS ON THE AXIS.** There are window
    sizes `t j`, unbounded, with `(t j)¹⁵⁰⁰ ≤ β j` from a level on, such that at infinitely
    many levels `j`: at all but finitely many rungs `m`, for the symbols of the cells of the
    axis at the times `t j - 1` and `2 t j - 1` of the level `j`, the pairing of the smeared
    cube fields (at its four arrangements) is carried from the level `j` to the rung `m`
    within one half, and the pairing of the smeared stress field and the third cumulant with
    it are carried within one half up to one positive factor of the stress field of the
    rung. -/
def StressExcessSmearedAxisCarry {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ (∀ᶠ j in atTop, (t j : ℝ) ^ 1500 ≤ β_sc j) ∧
    ∃ᶠ j in atTop, ∀ᶠ m in atTop, ∃ lamS : ℝ, 0 < lamS ∧
      PairingCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
      PairingCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) ∧
      PairingCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) ∧
      PairingCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (1 / 2) lamS j m
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (1 / 2) lamS j m
        (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1))
        (axisSym hℓ M₁ j ((t j : ℤ) - 1))

/-- **THE CARRIES CELL BY CELL ON THE AXIS GIVE THE CARRIES OF THE SMEARED NUMBERS.** For every
    group with a faithful carrier and every coupling sequence, the carries of the stress
    excess on the axis of root 2551, which speak of every arrangement of cells of the rung over
    the cells of the level, give the carries of the six smeared numbers of the symbols of the
    two cells. -/
theorem stressExcessSmearedAxisCarry_of_axisCarry {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : StressExcessAxisCarry F ℓ_conf M₁ K β_sc) :
    StressExcessSmearedAxisCarry F hℓ M₁ K β_sc := by
  obtain ⟨t, httop, hβt, hfreq⟩ := h
  unfold StressExcessSmearedAxisCarry
  refine ⟨t, httop, hβt, hfreq.mono fun j hj ↦ hj.mono fun m hm ↦ ?_⟩
  obtain ⟨lamS, hl, cA, cB, cC, cC', cD, cK⟩ := hm
  have ha := (twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))).1 j
  have hcell : ∀ k : ℤ, ∀ v : Spacetime4, (axisSym hℓ M₁ j k).1 v ≠ 0 →
      ∀ μ : Fin 4, ⌊v μ / twoLoopSpacing ℓ_conf M₁ j⌋ = ax k μ :=
    fun k _ hv μ ↦ cellSym_cell ha (ax k) hv μ
  have hre : ∀ k : ℤ, ∀ v : Spacetime4, 0 ≤ ((axisSym hℓ M₁ j k).1 v).re :=
    fun k v ↦ cellSym_re_nonneg ha (ax k) v
  have c1 := hcell ((t j : ℤ) - 1)
  have c2 := hcell (2 * (t j : ℤ) - 1)
  have r1 := hre ((t j : ℤ) - 1)
  have r2 := hre (2 * (t j : ℤ) - 1)
  exact ⟨lamS, hl,
    pairingCarried_of_cubePairCarried F hℓ M₁ K β_sc _ _ c1 c1 r1 r1 cA,
    pairingCarried_of_cubePairCarried F hℓ M₁ K β_sc _ _ c2 c2 r2 r2 cB,
    pairingCarried_of_cubePairCarried F hℓ M₁ K β_sc _ _ c1 c2 r1 r2 cC,
    pairingCarried_of_cubePairCarried F hℓ M₁ K β_sc _ _ c2 c1 r2 r1 cC',
    stressPairingCarriedUpTo_of_cells F hℓ M₁ K β_sc _ c1 r1 cD,
    stressThirdCarriedUpTo_of_cells F hℓ M₁ K β_sc _ _ _ c1 c2 c1 r1 r2 r1 cK⟩

/-! ## Section 2. The excess of SU(2) from the carries of the smeared numbers on the axis -/

/-- **THE EXCESS AT THE LARGE RUNGS OF SU(2) FROM THE CARRIES OF THE SMEARED NUMBERS ON THE
    AXIS.** For SU(2) with the fundamental plaquette function, along couplings with the
    one-loop relation `log (1 / a m) / β m → 1 / c`, `c > 0`: the carries of the six smeared
    numbers of the symbols of two cells of the axis give the excess of the third cumulant with
    the stress field at the large rungs. -/
theorem su2_stressExcessAtLargeRungs_of_smearedAxisCarry {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / c)))
    (h : StressExcessSmearedAxisCarry F hℓ M₁ K β_sc) :
    StressExcessAtLargeRungs F ℓ_conf M₁ K β_sc := by
  obtain ⟨t, httop, hβt, hfreq⟩ := h
  obtain ⟨hapos, _, _, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  obtain ⟨T₀, hT₀⟩ := su2_axis_six_bounds
  have hsf := stressFloor_pos
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (972 * tripleCost 1 6 1 1 / stressFloor)
  have hβ' : ∀ᶠ j in atTop, ((t j ^ 5 : ℕ) : ℝ) ^ 300 ≤ β_sc j := by
    filter_upwards [hβt] with j hj
    calc ((t j ^ 5 : ℕ) : ℝ) ^ 300 = ((t j : ℝ) ^ 5) ^ 300 := by rw [Nat.cast_pow]
      _ = (t j : ℝ) ^ (5 * 300) := (pow_mul _ 5 300).symm
      _ = (t j : ℝ) ^ 1500 := by norm_num
      _ ≤ β_sc j := hj
  have hT : Tendsto (fun j => t j ^ 5) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_self_pow (by norm_num) (t j)) httop
  have hfacts := eventually_coupling_spacing hc hapos hAF hβ' hT
  have hside := eventually_side_of_window K hℓ hβ' hT hfacts
  have hwa := tendsto_window_mul_spacing hapos ha0 hfacts
  have hball : ∀ᶠ j in atTop,
      ((t j ^ 5 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ j < ℓ_conf / 6 :=
    (tendsto_order.1 hwa).2 (ℓ_conf / 6) (div_pos hℓ (by norm_num))
  have hev : ∀ᶠ j in atTop, T₀ ≤ t j ∧ n₁ ≤ t j ∧ 100 ≤ t j ∧
      ((t j ^ 5 : ℕ) : ℝ) ^ 300 ≤ β_sc j ∧
      16 * (t j ^ 5) ^ 36 ≤ twoLoopTorusSide M₁ K j ∧ 1 ≤ j ∧
      ((t j ^ 5 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ j < ℓ_conf / 6 := by
    filter_upwards [httop.eventually_ge_atTop T₀, httop.eventually_ge_atTop n₁,
      httop.eventually_ge_atTop 100, hβ', hside, eventually_ge_atTop 1, hball]
      with j h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨j₀, hcar, hT0, hn, ht100, hb, hM, hj1, hballj⟩ :=
    (hfreq.and_eventually hev).exists
  -- the window size of the level
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = t j₀ := ⟨_, rfl⟩
  rw [← hs] at hcar hT0 hn ht100 hb hM hballj
  have hsr : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast ht100
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by linarith
  have ha := hapos j₀
  -- the condition of the triple at the window `s⁵`
  have hwin : 3 * tripleCost 1 6 1 1 *
      ((2 * (s : ℝ) - 1) * (s : ℝ) * (3 * (s : ℝ) - 1)) ^ 4 ≤
        4 * stressFloor * ((s ^ 5 : ℕ) : ℝ) ^ 3 := by
    have htc : 0 ≤ tripleCost 1 6 1 1 := by
      unfold tripleCost
      positivity
    have h1 : 972 * tripleCost 1 6 1 1 ≤ (n₁ : ℝ) * stressFloor := (div_le_iff₀ hsf).mp hn₁
    have h2 : (n₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hn
    have h3 : 972 * tripleCost 1 6 1 1 ≤ (s : ℝ) * stressFloor :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hsf.le)
    have hq0 : 0 ≤ (2 * (s : ℝ) - 1) * (s : ℝ) * (3 * (s : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hs0) (by linarith)
    have hq6 : (2 * (s : ℝ) - 1) * (s : ℝ) * (3 * (s : ℝ) - 1) ≤ 6 * (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 5 * (s : ℝ) - 1)]
    have h4 := pow_le_pow_left₀ hq0 hq6 4
    have e4 : (6 * (s : ℝ) ^ 3) ^ 4 = 1296 * (s : ℝ) ^ 12 := by ring
    rw [e4] at h4
    have e5 : ((s ^ 5 : ℕ) : ℝ) ^ 3 = (s : ℝ) ^ 15 := by
      rw [Nat.cast_pow]
      ring
    rw [e5]
    have hx12 : 0 ≤ (s : ℝ) ^ 12 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) htc)
    have h6 := mul_le_mul_of_nonneg_right h3 hx12
    have h7 : (s : ℝ) ^ 13 ≤ (s : ℝ) ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h8 := mul_le_mul_of_nonneg_left h7 hsf.le
    linarith
  -- the six numbers of the level in the units of the coupling
  obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, hC, hC', ⟨hD1, hD2⟩, hK⟩ :=
    hT₀ (M := twoLoopTorusSide M₁ K j₀) (m := 2 ^ K j₀ * dyadicConfBase M₁ j₀) (t := s)
      (T := s ^ 5) rfl (two_le_half_side K hj1) hT0 (Nat.le_self_pow (by norm_num) s) hM hb
      hwin (idxSite (cube4 (twoLoopTorusSide M₁ K j₀)) (ax (-1)))
  obtain ⟨ua, hua⟩ : ∃ u : ℝ, u = ((2 * (s : ℝ) - 1) ^ 2) ^ 4 := ⟨_, rfl⟩
  obtain ⟨ub, hub⟩ : ∃ u : ℝ, u = ((4 * (s : ℝ) - 1) ^ 2) ^ 4 := ⟨_, rfl⟩
  obtain ⟨uc, huc⟩ : ∃ u : ℝ, u = ((3 * (s : ℝ) - 1) ^ 2) ^ 4 := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ u : ℝ, u = ((2 * (s : ℝ) - 1) * (s : ℝ) * (3 * (s : ℝ) - 1)) ^ 4 :=
    ⟨_, rfl⟩
  rw [← hua] at hA2 hD1 hD2
  rw [← hub] at hB2
  rw [← huc] at hC hC'
  rw [← hPp] at hK
  have hua0 : 0 < ua := by
    rw [hua]
    exact pow_pos (pow_pos (by linarith) 2) 4
  have hub0 : 0 < ub := by
    rw [hub]
    exact pow_pos (pow_pos (by linarith) 2) 4
  have huc0 : 0 < uc := by
    rw [huc]
    exact pow_pos (pow_pos (by linarith) 2) 4
  have hPp0 : 0 < Pp := by
    rw [hPp]
    exact pow_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) 4
  -- the scale of the level against its coupling
  have hs5pos : (0 : ℝ) < ((s ^ 5 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) 5)
  have hβ0 : 0 < β_sc j₀ := lt_of_lt_of_le (pow_pos hs5pos 300) hb
  have hZ0 : 0 < canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j₀ :=
    (canonicalCubeScale_pos_and_scaling_algebra F.hc_R_pos hapos).1 j₀
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ,
      ρ = canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j₀ / β_sc j₀ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact div_pos hZ0 hβ0
  have hZρ : canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j₀ = ρ * β_sc j₀ := by
    rw [hρ, div_mul_cancel₀ _ hβ0.ne']
  have eZ2 : ∀ X : ℝ, canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j₀ ^ 2 * X =
      ρ ^ 2 * (β_sc j₀ ^ 2 * X) := fun X ↦ by
    rw [hZρ]
    ring
  have eZ3 : ∀ X : ℝ, canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j₀ ^ 3 * X =
      ρ ^ 3 * (β_sc j₀ ^ 3 * X) := fun X ↦ by
    rw [hZρ]
    ring
  have eA := (su2_rungCubePair_ax F hplaq ℓ_conf M₁ K β_sc j₀ (s : ℤ) (s : ℤ)).trans (eZ2 _)
  have eB := (su2_rungCubePair_ax F hplaq ℓ_conf M₁ K β_sc j₀ (2 * (s : ℤ))
    (2 * (s : ℤ))).trans (eZ2 _)
  have eC := (su2_rungCubePair_ax F hplaq ℓ_conf M₁ K β_sc j₀ (s : ℤ)
    (2 * (s : ℤ))).trans (eZ2 _)
  have eC' := (su2_rungCubePair_ax F hplaq ℓ_conf M₁ K β_sc j₀ (2 * (s : ℤ))
    (s : ℤ)).trans (eZ2 _)
  have eD := (su2_rungStressPair_ax F hplaq ℓ_conf M₁ K β_sc j₀ (s : ℤ)
    (s : ℤ)).trans (eZ2 _)
  have eK := (su2_rungTriple_ax F hplaq ℓ_conf M₁ K β_sc j₀ (s : ℤ) (2 * (s : ℤ))
    (s : ℤ)).trans (eZ3 _)
  -- the six bounds of the level in the units of the rung
  have lA : 0 ≤ levelPair F ℓ_conf M₁ K β_sc j₀ (ax ((s : ℤ) - 1)) (ax ((s : ℤ) - 1)) ∧
      ua * levelPair F ℓ_conf M₁ K β_sc j₀ (ax ((s : ℤ) - 1)) (ax ((s : ℤ) - 1)) ≤
        101 / 100 * (ρ ^ 2 * cubePairConst) := by
    unfold levelPair
    rw [eA]
    have h := mul_le_mul_of_nonneg_left hA2 (sq_nonneg ρ)
    exact ⟨mul_nonneg (sq_nonneg ρ) hA1, by linarith⟩
  have lB : 0 ≤ levelPair F ℓ_conf M₁ K β_sc j₀ (ax (2 * (s : ℤ) - 1))
        (ax (2 * (s : ℤ) - 1)) ∧
      ub * levelPair F ℓ_conf M₁ K β_sc j₀ (ax (2 * (s : ℤ) - 1)) (ax (2 * (s : ℤ) - 1)) ≤
        101 / 100 * (ρ ^ 2 * cubePairConst) := by
    unfold levelPair
    rw [eB]
    have h := mul_le_mul_of_nonneg_left hB2 (sq_nonneg ρ)
    exact ⟨mul_nonneg (sq_nonneg ρ) hB1, by linarith⟩
  have lC : |uc * levelPair F ℓ_conf M₁ K β_sc j₀ (ax ((s : ℤ) - 1))
      (ax (2 * (s : ℤ) - 1))| ≤ 101 / 100 * (ρ ^ 2 * cubePairConst) := by
    unfold levelPair
    rw [eC]
    obtain ⟨g1, g2⟩ := abs_le.mp hC
    have h1 := mul_le_mul_of_nonneg_left g1 (sq_nonneg ρ)
    have h2 := mul_le_mul_of_nonneg_left g2 (sq_nonneg ρ)
    rw [abs_le]
    constructor <;> linarith
  have lC' : |uc * levelPair F ℓ_conf M₁ K β_sc j₀ (ax (2 * (s : ℤ) - 1))
      (ax ((s : ℤ) - 1))| ≤ 101 / 100 * (ρ ^ 2 * cubePairConst) := by
    unfold levelPair
    rw [eC']
    obtain ⟨g1, g2⟩ := abs_le.mp hC'
    have h1 := mul_le_mul_of_nonneg_left g1 (sq_nonneg ρ)
    have h2 := mul_le_mul_of_nonneg_left g2 (sq_nonneg ρ)
    rw [abs_le]
    constructor <;> linarith
  have lD : ρ ^ 2 * (5 * cubePairConst / ua) ≤
        levelStressPair F ℓ_conf M₁ K β_sc j₀ (ax ((s : ℤ) - 1)) (ax ((s : ℤ) - 1)) ∧
      ua * levelStressPair F ℓ_conf M₁ K β_sc j₀ (ax ((s : ℤ) - 1)) (ax ((s : ℤ) - 1)) ≤
        10 * (ρ ^ 2 * cubePairConst) := by
    unfold levelStressPair
    rw [eD]
    have h := mul_le_mul_of_nonneg_left hD2 (sq_nonneg ρ)
    exact ⟨mul_le_mul_of_nonneg_left hD1 (sq_nonneg ρ), by linarith⟩
  have lK : ρ ^ 3 * stressFloor ≤
      2 * Pp * levelTriple F ℓ_conf M₁ K β_sc j₀ (ax ((s : ℤ) - 1)) (ax (2 * (s : ℤ) - 1))
        (ax ((s : ℤ) - 1)) := by
    unfold levelTriple
    rw [eK]
    have h := mul_le_mul_of_nonneg_left hK (pow_pos hρ0 3).le
    linarith
  -- the constants
  have hαpos : 0 < ρ ^ 2 * cubePairConst := mul_pos (pow_pos hρ0 2) cubePairConst_pos
  have hFl0 : 0 ≤ ρ ^ 3 * stressFloor := (mul_pos (pow_pos hρ0 3) hsf).le
  have hdl : 0 < ρ ^ 2 * (5 * cubePairConst / ua) :=
    mul_pos (pow_pos hρ0 2) (div_pos (mul_pos (by norm_num) cubePairConst_pos) hua0)
  have hδ' : 0 < 1 / uc ^ 2 := one_div_pos.mpr (pow_pos huc0 2)
  have hFl : (ρ ^ 3 * stressFloor) ^ 2 =
      (3 / 36864 * 23000) ^ 2 * (ρ ^ 2 * cubePairConst) ^ 3 := by
    have h := stressFloor_sq
    rw [mul_pow, h]
    ring
  have hκ : 1 / uc ^ 2 * uc ^ 2 = 1 := one_div_mul_cancel (pow_pos huc0 2).ne'
  have hG := carried_comparison (p := 2 * (s : ℝ) - 1) (q := 4 * (s : ℝ) - 1)
    (r := 3 * (s : ℝ) - 1) (s := (s : ℝ)) (ua := ua) (ub := ub) (uc := uc) (w := ua)
    (P := Pp) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [hua]; ring) (by rw [hub]; ring) (by rw [huc]; ring) (by rw [hua]; ring) hPp
  -- the three symbols: bumps inside the cells of the level
  have hk0 : (0 : ℤ) ≤ (s : ℤ) - 1 := by omega
  have hk1 : (0 : ℤ) ≤ 2 * (s : ℤ) - 1 := by omega
  have hne : (s : ℤ) - 1 ≠ 2 * (s : ℤ) - 1 := by omega
  have hb0 : |(((s : ℤ) - 1 : ℤ) : ℝ)| ≤ 2 * (s : ℝ) := by
    have h0 : (0 : ℝ) ≤ (((s : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hk0
    rw [abs_of_nonneg h0]
    push_cast
    linarith
  have hb1 : |((2 * (s : ℤ) - 1 : ℤ) : ℝ)| ≤ 2 * (s : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((2 * (s : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hk1
    rw [abs_of_nonneg h0]
    push_cast
    linarith
  have hRpos : 0 < 2 * (2 * (s : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j₀ :=
    mul_pos (mul_pos two_pos (by linarith)) ha
  have hRℓ : 2 * (2 * (s : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j₀ < ℓ_conf := by
    have h55 : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
    have hs5 : (s : ℝ) ≤ ((s ^ 5 : ℕ) : ℝ) := by exact_mod_cast h55
    have h5 := mul_le_mul_of_nonneg_right hs5 ha.le
    have h6 : 1 * twoLoopSpacing ℓ_conf M₁ j₀ ≤ (s : ℝ) * twoLoopSpacing ℓ_conf M₁ j₀ :=
      mul_le_mul_of_nonneg_right (by linarith) ha.le
    linarith
  exact stressExcessAtLargeRungs_of_level_and_smeared_carries F hℓ M₁ K β_sc (j := j₀)
    (cellSym (twoLoopSpacing ℓ_conf M₁ j₀) ha (ax ((s : ℤ) - 1)))
    (cellSym (twoLoopSpacing ℓ_conf M₁ j₀) ha (ax (2 * (s : ℤ) - 1)))
    (cellSym (twoLoopSpacing ℓ_conf M₁ j₀) ha (ax ((s : ℤ) - 1)))
    (n₀ := ax ((s : ℤ) - 1)) (n₁ := ax (2 * (s : ℤ) - 1)) (n₂ := ax ((s : ℤ) - 1))
    (R := 2 * (2 * (s : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ j₀)
    (t₀ := twoLoopSpacing ℓ_conf M₁ j₀ / 4) (δ₀₁ := twoLoopSpacing ℓ_conf M₁ j₀ / 2)
    hRpos (div_pos ha (by norm_num)) (half_pos ha) hRℓ
    (fun _ hv ↦ cellSym_ball_ax ha hb0 hv) (fun _ hv ↦ cellSym_ball_ax ha hb1 hv)
    (fun _ hv ↦ cellSym_ball_ax ha hb0 hv)
    (fun _ hv ↦ cellSym_time ha hk0 hv) (fun _ hv ↦ cellSym_time ha hk1 hv)
    (fun _ hv ↦ cellSym_time ha hk0 hv)
    (fun _ _ hu hv ↦ cellSym_sep ha hne hu hv)
    (fun _ hv μ ↦ cellSym_cell ha _ hv μ) (fun _ hv μ ↦ cellSym_cell ha _ hv μ)
    (fun _ hv μ ↦ cellSym_cell ha _ hv μ)
    (cellSym_int_pos ha _) (cellSym_int_pos ha _) (cellSym_int_pos ha _)
    (δ' := 1 / uc ^ 2) (κ := 1) (lam := 101 / 100) (α := ρ ^ 2 * cubePairConst)
    (cf := 3 / 36864 * 23000) (ua := ua) (ub := ub) (uc := uc) (w := ua) (P := Pp)
    (Fl := ρ ^ 3 * stressFloor) (dl := ρ ^ 2 * (5 * cubePairConst / ua)) (θ := 1 / 2)
    hua0 hub0 huc0 hua0 hPp0 hαpos (by norm_num) (by norm_num) hFl0 hdl (by norm_num)
    (by norm_num) hδ' hFl hκ lA lB lC lC' lD lK hcar hG

end Axis

section EndTheorems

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

/-! ## Section 3. The bundle with the carries of the smeared numbers, and the end theorems -/

/-- The bundle with the moment bounds of the annulus mean, the midpoint clause, the steps of the
two-point function and the carries of the smeared numbers of the stress excess on the axis,
`StressExcessSmearedAxisCarry`. -/
def CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (StressExcessSmearedAxisCarry F_sc hℓ M₁ K β_sc)

/-- THE BUNDLE WITH THE CARRIES OF THE SMEARED NUMBERS FROM THE BUNDLE WITH THE CARRIES CELL BY
CELL, for every group with a faithful carrier and every coupling sequence. -/
theorem smearedAxisCarryBundle_of_axisCarryBundle
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp F_sc ℓ_conf M₁ K β_sc) :
    CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp F_sc hℓ M₁ K β_sc := by
  unfold CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp at h
  unfold CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp
  exact coverAnnulusOrdersWith_mono h id
    (stressExcessSmearedAxisCarry_of_axisCarry F_sc hℓ M₁ K β_sc)

/-- THE BUNDLE WITH THE EXCESS FROM THE BUNDLE WITH THE CARRIES OF THE SMEARED NUMBERS, SU(2),
along a faithful schedule of two loops. -/
theorem su2_stressExcessBundle_of_smearedAxisCarryBundle_twoLoop
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp F_sc hℓ M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have hAF := su2_one_loop_relation_twoLoop F_sc hcR hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have hc : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  unfold CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp at h
  unfold CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp
  exact coverAnnulusOrdersWith_mono h id
    (su2_stressExcessAtLargeRungs_of_smearedAxisCarry F_sc hplaq hℓ K hc hAF)

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE STEPS AND THE CARRIES OF THE SMEARED NUMBERS
OF THE STRESS EXCESS, SU(2), along a faithful schedule of two loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp F_sc hℓ M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) :=
  su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_excess_twoLoop L_sc F_sc hplaq hcR hdim
    hℓ K hβc hδ_lo hδ_zero
    (su2_stressExcessBundle_of_smearedAxisCarryBundle_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo
      hδ_zero h)

/-- THE END THEOREM AT SU(2) ON THE MOMENT BOUNDS, THE STEPS OF THE TWO-POINT FUNCTION AND THE
CARRIES OF THE SMEARED NUMBERS OF THE STRESS EXCESS ON THE AXIS, AT THE TOWER STATEMENT WITH
GROWTH.
From one cold schedule of the defining carrier of SU(2), the bundle with the moment bounds of
the annulus mean, the midpoint clause, the steps of the two-point function beyond the reach
of its law and the carries `StressExcessSmearedAxisCarry`,
and the tower statement at the class law with a growth of the curvature rows, on the tori of
any `K` with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_grow
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) hℓ M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassWithGrowthAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)) := by
  have hcs' := hcs
  obtain ⟨hb, hlo, h0, _⟩ := hcs'
  exact su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow hℓ hcs K hK
    (su2_stressExcessBundle_of_smearedAxisCarryBundle_twoLoop
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      hℓ K hb hlo h0 h2A) hfb

/-- THE SAME END THEOREM AT THE TOWER STATEMENT AS TYPED IN ROOT 937. -/
theorem su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) hℓ M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)) := by
  have hcs' := hcs
  obtain ⟨hb, hlo, h0, _⟩ := hcs'
  exact su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess hℓ hcs K hK
    (su2_stressExcessBundle_of_smearedAxisCarryBundle_twoLoop
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      hℓ K hb hlo h0 h2A) hfb

end EndTheorems

end

end Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
