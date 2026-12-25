/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D
import Aperanton.BoundsOfTheSixNumbersOfSingleCellsOfSU2OnTheAxisAndTheComparisonUnderCarries4D
import Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D

/-!
# The excess at the large rungs of SU(2) from the carries of its three cell numbers on the axis

Namespace `Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfItsThreeCellNumbersOnTheAxis4D`.

## What it binds

The excess at the large rungs from one level and its carries up to a factor of the stress field
(`stressExcessAtLargeRungs_of_level_and_scaled_carries`, with `StressPairCarriedUpTo`,
`TripleCarriedUpTo`, root 2549); the numbers of a level and the carry of the pair of the cube
field (`levelPair`, `levelStressPair`, `levelTriple`, `CubePairCarried`, root 2540); the six
numbers of single cells of SU(2) on the axis and the comparison under carries within one half
(`su2_axis_six_bounds`, `carried_comparison`, root 2541); the numbers of the cells of a rung
(`rungCubePair`, `rungStressPair`, `rungTriple`, root 2532); the windows along a schedule with
the one-loop relation (`eventually_coupling_spacing`, `eventually_side_of_window`,
`tendsto_window_mul_spacing`, root 2391); the cells of the lattice axis and the centre of a cell
(`ax`, `cellCentre`, root 2416); the third cumulant under an affine map of a field
(`wCum3_affine_right`, `wCum3_const_mul_right`, `wCum3_rotate`); the mean of the stress field on
a torus of equal sides (`ymExpect4D_stress_eq_zero`).

## What it holds

1. THE TRIPLE OF A RUNG IN THE UNITS OF THE LATTICE (`rungTriple_eq`). For every group:
   `rungTriple` at three cells is the cube of the scale of the rung times the third cumulant of
   the cube fields of the first two cells and the stress field `T₀₀` of the third.
2. THE CELLS OF THE AXIS (`idxSite_ax`, `cellRefl0_idxSite_ax`, `sum_abs_ax`). With `w` the
   cell of the axis at the time `-1`: the cell at the time `n` is the cell at the position
   `n + 1` from `w`, and its reflection is the cell at the position `-n` from `w`.
3. A BUMP INSIDE A CELL (`cellBump_cell`, `cellBump_ball`, `cellBump_ball_ax`, `cellBump_time`,
   `cellBump_sep`, `cellBump_int_pos`, `cellSym`, `cellSym_int_pos`, `cellSym_cell`,
   `cellSym_re_nonneg`, `cellSym_ball_ax`, `cellSym_time`, `cellSym_sep`). The bump of the
   radius `a / 4` round the centre of the cell `n` at the spacing `a` is a symbol `cellSym`:
   real, nonnegative, of positive integral, with its support in the cell, in a ball round the
   origin, at times at least `a / 4` for a cell of the axis at a nonnegative time, and at least
   `a / 2` from the support of the bump of a cell of the axis at another time.
4. THE NUMBERS OF THE CELLS OF THE AXIS OF SU(2) (`su2_stress_mean`, `su2_stress_pair_mean`,
   `su2_rungCubePair_ax`, `su2_rungStressPair_ax`, `su2_rungTriple_ax`). The mean of the stress
   field `T₀₀` of SU(2) is zero, so the mean of the product of two stress fields is their
   covariance; at the cells of the axis at the times `i - 1`, `k - 1`, `l - 1` of a level, the
   first cells reflected: `rungCubePair` is `Z²` times the covariance of the cube fields at the
   positions `1 - i`, `k` from `w`; `rungStressPair` is `Z²` times the covariance of the stress
   fields there; `rungTriple` is `Z³` times the third cumulant of the cube fields at `1 - i`,
   `1 - k` and the stress field at `l`.
5. THE CARRIES ON THE AXIS, AND THE EXCESS (`StressExcessAxisCarry`,
   `su2_stressExcessAtLargeRungs_of_axisCarry`). `StressExcessAxisCarry`: there are window
   sizes `t j`, unbounded, with `(t j)¹⁵⁰⁰ ≤ β j` from a level on, such that at infinitely many
   levels `j`, at all but finitely many rungs `m`, from the cells of the axis at the times
   `t j - 1`, `2 t j - 1` of the level `j` to the rung `m`: the pair of the cube field (at its
   four arrangements) is carried within one half, and the pair of the stress field and the
   triple are carried within one half up to one positive factor of the stress field of the
   rung. For SU(2) with the fundamental plaquette function, along couplings with the one-loop
   relation `log (1 / a m) / β m → 1 / c`, `c > 0`: `StressExcessAxisCarry` gives
   `StressExcessAtLargeRungs`.

## The constants at the values their hypotheses force

The window of the level is `T = (t j)⁵`: the six numbers of single cells are taken on the power
window of `T` (`β ≥ T³⁰⁰`, the side at least `16 T³⁶`), where the condition of the triple
`3 tripleCost 1 6 1 1 ((2 t - 1) t (3 t - 1))⁴ ≤ 4 stressFloor T³` holds once
`972 tripleCost 1 6 1 1 ≤ t stressFloor`; hence the exponent `1500 = 5 · 300`. The comparison
under carries within one half holds from `t = 100` on, with the room `8.6`. With `ρ` the scale
of the level over its coupling, the unit of the laws is `α = ρ² cubePairConst` and the constant
of the excess is `α² (∫ x₀ ∫ x₁)² / (3 t - 1)¹⁶`, a positive number of the level. The symbols
are bumps of the radius `a / 4` inside the cells of the level, in the ball of the radius
`2 (2 t + 1) a`, below `ℓ_conf` because `t⁵ a` tends to zero along the levels. The factor of
the stress field of a rung is free: a reading at the desk, with no statement of the kernel
behind it, gives the ratio `β_j / β_m` of the couplings of the level and of the rung, the
stress field at the scale `a⁻⁴` being the conserved tensor times one power of the inverse
coupling.

## The controls

With the carries at zero error and the factor one, every cell number of a later rung is the
number of the level, and the laws of the cells of the rung are the bounds of single cells of
root 2518. The pair of the stress field of a rung is a mean of a product: with a nonzero mean
of `T₀₀` it would exceed the covariance by the square of the mean, and 4 shows the mean is
zero on a torus of equal sides. The statement 5 has no content if the carries fail at all but
finitely many levels: its hypothesis is then false.

## The field it works towards

The four-point conjunct of the second premise for SU(2), in the form of the excess of the
third cumulant with the stress field (the hypothesis `StressExcessAtLargeRungs` of the
end theorem of SU(2), root 2489): it follows here from `StressExcessAxisCarry`, the carry
within one half of a pair of cube fields, and, up to a factor of the stress field, of a pair
of stress fields and of a triple, from infinitely many levels of the window to the later
rungs. The laws of the level are theorems (roots 2354, 2496, 2451, 2518); the carries are
the hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfItsThreeCellNumbersOnTheAxis4D

noncomputable section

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

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "Cb[" w ", " n "]" => plaqCubeCellField χ (atSite w (ax n))
local notation "Tb[" w ", " n "]" => plaqStressTensorField χ 0 0 (atSite w (ax n))

/-! ## Section 1. The triple of a rung in the units of the lattice -/

/-- **THE TRIPLE OF A RUNG IN THE UNITS OF THE LATTICE**: the third cumulant of the rescaled
    cube fields of two cells and the scale times the stress field of a third is the cube of the
    scale times the third cumulant of the two cube fields and the stress field. -/
theorem rungTriple_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (σ τ ρ : Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
    rungTriple F ℓ_conf M₁ K β_sc m σ τ ρ =
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 3 *
        wCum3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField F.wilsonPlaq σ) (plaqCubeCellField F.wilsonPlaq τ)
          (plaqStressTensorField F.wilsonPlaq 0 0 ρ) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m :=
    ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = -fieldMean F.wilsonPlaq (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField F.wilsonPlaq) := ⟨_, rfl⟩
  have hc : ∀ z : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      Continuous (plaqCubeCellField F.wilsonPlaq z) :=
    fun z ↦ continuous_plaqCubeCellField hs z
  have hT : Continuous (plaqStressTensorField F.wilsonPlaq 0 0 ρ) :=
    continuous_plaqStressTensorField hs 0 0 ρ
  have eA : ∀ z : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      faithfulRescaledCubeField F Z (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) z =
        fun U ↦ Z * (plaqCubeCellField F.wilsonPlaq z U + k) := fun z ↦ by
    funext U
    rw [hk]
    change Z * (plaqCubeCellField F.wilsonPlaq z U -
      fieldMean F.wilsonPlaq (β_sc m) _ (plaqCubeCellField F.wilsonPlaq)) = _
    ring
  have hA : ∀ z : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      Continuous (fun U ↦ Z * (plaqCubeCellField F.wilsonPlaq z U + k)) :=
    fun z ↦ continuous_const.mul ((hc z).add continuous_const)
  unfold rungTriple
  rw [← hZ, eA σ, eA τ, wCum3_const_mul_right hs _ _ (hA σ) (hA τ) hT Z, wCum3_rotate,
    wCum3_affine_right hs _ _ hT (hA σ) (hc τ) Z k, wCum3_rotate,
    wCum3_affine_right hs _ _ (hc τ) hT (hc σ) Z k, wCum3_rotate]
  ring

/-! ## Section 2. The cells of the axis -/

/-- The cell of the axis at the time `n` is the cell at the position `n + 1` from the cell at
    the time `-1`. -/
theorem idxSite_ax {M : ℕ} [NeZero M] (n : ℤ) :
    idxSite (cube4 M) (ax n) = atSite (idxSite (cube4 M) (ax (-1))) (ax (n + 1)) := by
  funext μ
  change ((ax n μ : ℤ) : ZMod (cube4 M μ)) =
    ((ax (-1) μ : ℤ) : ZMod (cube4 M μ)) + ((ax (n + 1) μ : ℤ) : ZMod (cube4 M μ))
  by_cases hμ : μ = 0
  · subst hμ
    rw [ax_zero, ax_zero, ax_zero]
    push_cast
    ring
  · rw [ax_of_ne n hμ, ax_of_ne (-1) hμ, ax_of_ne (n + 1) hμ]
    simp

/-- The reflection of the cell of the axis at the time `n` is the cell at the position `-n`
    from the cell at the time `-1`. -/
theorem cellRefl0_idxSite_ax {M : ℕ} [NeZero M] (n : ℤ) :
    cellRefl0 (idxSite (cube4 M) (ax n)) =
      atSite (idxSite (cube4 M) (ax (-1))) (ax (-n)) := by
  funext μ
  unfold cellRefl0
  by_cases hμ : μ = 0
  · subst hμ
    rw [Function.update_self]
    change -((ax n 0 : ℤ) : ZMod (cube4 M 0)) - 1 =
      ((ax (-1) 0 : ℤ) : ZMod (cube4 M 0)) + ((ax (-n) 0 : ℤ) : ZMod (cube4 M 0))
    rw [ax_zero, ax_zero, ax_zero]
    push_cast
    ring
  · rw [Function.update_of_ne hμ]
    change ((ax n μ : ℤ) : ZMod (cube4 M μ)) =
      ((ax (-1) μ : ℤ) : ZMod (cube4 M μ)) + ((ax (-n) μ : ℤ) : ZMod (cube4 M μ))
    rw [ax_of_ne n hμ, ax_of_ne (-1) hμ, ax_of_ne (-n) hμ]
    simp

/-- The sum of the sizes of the coordinates of a cell of the axis. -/
theorem sum_abs_ax (k : ℤ) : ∑ μ : Fin 4, |(ax k μ : ℝ)| = |(k : ℝ)| := by
  rw [Fin.sum_univ_four, ax_zero, ax_of_ne k (by decide : (1 : Fin 4) ≠ 0),
    ax_of_ne k (by decide : (2 : Fin 4) ≠ 0), ax_of_ne k (by decide : (3 : Fin 4) ≠ 0)]
  simp

/-! ## Section 3. A bump inside a cell -/

/-- Every point of the support of the bump of a cell lies in the cell. -/
theorem cellBump_cell {a : ℝ} (ha : 0 < a) (n : Fin 4 → ℤ) {v : Spacetime4}
    (hv : cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a n) v ≠ 0) (μ : Fin 4) :
    ⌊v μ / a⌋ = n μ := by
  have hc : |v μ - cellCentre a n μ| < a / 4 :=
    cubeBump4DRaw_coord_lt_of_ne_zero (div_pos ha (by norm_num)) hv μ
  unfold cellCentre at hc
  rw [abs_lt] at hc
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ ha]
    linarith [hc.1]
  · rw [div_lt_iff₀ ha]
    linarith [hc.2]

/-- The support of the bump of a cell lies in a ball round the origin. -/
theorem cellBump_ball {a : ℝ} (ha : 0 < a) (n : Fin 4 → ℤ) {v : Spacetime4}
    (hv : cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a n) v ≠ 0) :
    euclidNormSq4 v ≤ (2 * ((∑ μ : Fin 4, |(n μ : ℝ)|) + 1) * a) ^ 2 := by
  have hc : ∀ μ : Fin 4, |v μ - cellCentre a n μ| < a / 4 :=
    cubeBump4DRaw_coord_lt_of_ne_zero (div_pos ha (by norm_num)) hv
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ μ : Fin 4, |(n μ : ℝ)| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnB : ∀ μ : Fin 4, |(n μ : ℝ)| ≤ B := fun μ ↦ by
    rw [hB]
    exact Finset.single_le_sum (f := fun ν : Fin 4 ↦ |(n ν : ℝ)|) (fun ν _ ↦ abs_nonneg _)
      (Finset.mem_univ μ)
  rw [← hB]
  have hv_coord : ∀ μ : Fin 4, (v μ) ^ 2 ≤ ((B + 1) * a) ^ 2 := fun μ ↦ by
    have h1 := (hc μ).le
    have h2 : |cellCentre a n μ| ≤ (B + 1 / 2) * a := by
      unfold cellCentre
      rw [abs_mul, abs_of_pos ha]
      refine mul_le_mul_of_nonneg_right ?_ ha.le
      have h3 := hnB μ
      have h4 := abs_add_le ((n μ : ℝ)) (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h4
      linarith
    have h5 : |v μ| ≤ |v μ - cellCentre a n μ| + |cellCentre a n μ| := by
      have h6 := abs_add_le (v μ - cellCentre a n μ) (cellCentre a n μ)
      rwa [sub_add_cancel] at h6
    have habs : |v μ| ≤ (B + 1) * a := by linarith
    exact sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos (by linarith) ha)])
  rw [euclidNormSq4_eq]
  have s0 := hv_coord 0
  have s1 := hv_coord 1
  have s2 := hv_coord 2
  have s3 := hv_coord 3
  nlinarith

/-- The support of the bump of a cell of the axis of a time of size at most `b` lies in the
    ball of the radius `2 (b + 1) a`. -/
theorem cellBump_ball_ax {a : ℝ} (ha : 0 < a) {k : ℤ} {b : ℝ} (hkb : |(k : ℝ)| ≤ b)
    {v : Spacetime4}
    (hv : cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a (ax k)) v ≠ 0) :
    euclidNormSq4 v ≤ (2 * (b + 1) * a) ^ 2 := by
  have h := cellBump_ball ha (ax k) hv
  rw [sum_abs_ax] at h
  have h0 : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have h1 : 2 * (|(k : ℝ)| + 1) * a ≤ 2 * (b + 1) * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have h2 : 0 ≤ 2 * (|(k : ℝ)| + 1) * a :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) ha.le
  exact h.trans (pow_le_pow_left₀ h2 h1 2)

/-- The support of the bump of a cell of the axis at a nonnegative time lies at times at least
    a quarter of the spacing. -/
theorem cellBump_time {a : ℝ} (ha : 0 < a) {k : ℤ} (hk : 0 ≤ k) {v : Spacetime4}
    (hv : cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a (ax k)) v ≠ 0) :
    a / 4 ≤ v 0 := by
  have hc : |v 0 - cellCentre a (ax k) 0| < a / 4 :=
    cubeBump4DRaw_coord_lt_of_ne_zero (div_pos ha (by norm_num)) hv 0
  unfold cellCentre at hc
  rw [ax_zero, abs_lt] at hc
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [hc.1, mul_nonneg hk' ha.le]

/-- The supports of the bumps of two cells of the axis at different times are at least half
    the spacing apart. -/
theorem cellBump_sep {a : ℝ} (ha : 0 < a) {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂) {u v : Spacetime4}
    (hu : cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a (ax k₁)) u ≠ 0)
    (hv : cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a (ax k₂)) v ≠ 0) :
    (a / 2) ^ 2 ≤ euclidNormSq4 (u - v) := by
  have hr : 0 < a / 4 := div_pos ha (by norm_num)
  have hu0 : |u 0 - cellCentre a (ax k₁) 0| < a / 4 :=
    cubeBump4DRaw_coord_lt_of_ne_zero hr hu 0
  have hv0 : |v 0 - cellCentre a (ax k₂) 0| < a / 4 :=
    cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0
  unfold cellCentre at hu0 hv0
  rw [ax_zero] at hu0 hv0
  have hint : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    have h1 : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk
    have h2 : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs h1
    exact_mod_cast h2
  have hctr : a ≤ |((k₁ : ℝ) + 1 / 2) * a - ((k₂ : ℝ) + 1 / 2) * a| := by
    have e : ((k₁ : ℝ) + 1 / 2) * a - ((k₂ : ℝ) + 1 / 2) * a =
        ((k₁ : ℝ) - (k₂ : ℝ)) * a := by ring
    rw [e, abs_mul, abs_of_pos ha]
    calc a = 1 * a := (one_mul a).symm
      _ ≤ |(k₁ : ℝ) - (k₂ : ℝ)| * a := mul_le_mul_of_nonneg_right hint ha.le
  have hgap : a / 2 ≤ |u 0 - v 0| := by
    have htri : |((k₁ : ℝ) + 1 / 2) * a - ((k₂ : ℝ) + 1 / 2) * a| ≤
        |u 0 - v 0| + |u 0 - ((k₁ : ℝ) + 1 / 2) * a| + |v 0 - ((k₂ : ℝ) + 1 / 2) * a| := by
      have e : ((k₁ : ℝ) + 1 / 2) * a - ((k₂ : ℝ) + 1 / 2) * a =
          (u 0 - v 0) - (u 0 - ((k₁ : ℝ) + 1 / 2) * a) + (v 0 - ((k₂ : ℝ) + 1 / 2) * a) := by
        ring
      rw [e]
      calc |(u 0 - v 0) - (u 0 - ((k₁ : ℝ) + 1 / 2) * a) + (v 0 - ((k₂ : ℝ) + 1 / 2) * a)|
          ≤ |(u 0 - v 0) - (u 0 - ((k₁ : ℝ) + 1 / 2) * a)| +
              |v 0 - ((k₂ : ℝ) + 1 / 2) * a| := abs_add_le _ _
        _ ≤ |u 0 - v 0| + |u 0 - ((k₁ : ℝ) + 1 / 2) * a| +
              |v 0 - ((k₂ : ℝ) + 1 / 2) * a| := add_le_add (abs_sub _ _) le_rfl
    linarith
  have hsq : (a / 2) ^ 2 ≤ (u 0 - v 0) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos (half_pos ha)])
  have hle_sum : (u 0 - v 0) ^ 2 ≤ euclidNormSq4 (u - v) :=
    Finset.single_le_sum (fun ν _ ↦ sq_nonneg (u ν - v ν)) (Finset.mem_univ 0)
  exact hsq.trans hle_sum

/-- The integral of the bump of a cell has positive real part. -/
theorem cellBump_int_pos {a : ℝ} (ha : 0 < a) (n : Fin 4 → ℤ) :
    0 < (∫ v : Spacetime4,
      cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a n) v).re := by
  have hr : 0 < a / 4 := div_pos ha (by norm_num)
  have hre_comm := (Complex.reCLM.integral_comp_comm
    ((cubeBump4D (a / 4) hr (cellCentre a n)).integrable (μ := volume))).symm
  dsimp only [Complex.reCLM_apply] at hre_comm
  rw [hre_comm]
  exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero
    (x := cellCentre a n)
    (Complex.continuous_re.comp (cubeBump4D (a / 4) hr (cellCentre a n)).continuous)
    (Complex.reCLM.integrable_comp
      ((cubeBump4D (a / 4) hr (cellCentre a n)).integrable (μ := volume)))
    (fun v ↦ cubeBump4D_re_nonneg (a / 4) hr (cellCentre a n) v)
    (cubeBump4D_re_center_pos (a / 4) hr (cellCentre a n)).ne'

/-- **THE BUMP OF A CELL AS A SYMBOL**: a real nonnegative test function supported inside the
    cell `n` at the spacing `a`. -/
def cellSym (a : ℝ) (ha : 0 < a) (n : Fin 4 → ℤ) : Sym :=
  ⟨cubeBump4D (a / 4) (div_pos ha (by norm_num)) (cellCentre a n),
    fun v ↦ cubeBump4D_im_eq_zero (a / 4) (div_pos ha (by norm_num)) (cellCentre a n) v,
    2 * ((∑ μ : Fin 4, |(n μ : ℝ)|) + 1) * a,
    mul_pos (mul_pos two_pos
      (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos)) ha,
    fun _ hv ↦ cellBump_ball ha n hv⟩

/-- The integral of the bump of a cell is positive. -/
theorem cellSym_int_pos {a : ℝ} (ha : 0 < a) (n : Fin 4 → ℤ) : 0 < symInt (cellSym a ha n) :=
  cellBump_int_pos ha n

/-- Every point of the support of the symbol of a cell lies in the cell. -/
theorem cellSym_cell {a : ℝ} (ha : 0 < a) (n : Fin 4 → ℤ) {v : Spacetime4}
    (hv : (cellSym a ha n).1 v ≠ 0) (μ : Fin 4) : ⌊v μ / a⌋ = n μ :=
  cellBump_cell ha n hv μ

/-- The symbol of a cell has nonnegative real part. -/
theorem cellSym_re_nonneg {a : ℝ} (ha : 0 < a) (n : Fin 4 → ℤ) (v : Spacetime4) :
    0 ≤ ((cellSym a ha n).1 v).re :=
  cubeBump4D_re_nonneg (a / 4) (div_pos ha (by norm_num)) (cellCentre a n) v

/-- The support of the symbol of a cell of the axis lies in a ball round the origin. -/
theorem cellSym_ball_ax {a : ℝ} (ha : 0 < a) {k : ℤ} {b : ℝ} (hkb : |(k : ℝ)| ≤ b)
    {v : Spacetime4} (hv : (cellSym a ha (ax k)).1 v ≠ 0) :
    euclidNormSq4 v ≤ (2 * (b + 1) * a) ^ 2 :=
  cellBump_ball_ax ha hkb hv

/-- The support of the symbol of a cell of the axis at a nonnegative time lies at times at
    least a quarter of the spacing. -/
theorem cellSym_time {a : ℝ} (ha : 0 < a) {k : ℤ} (hk : 0 ≤ k) {v : Spacetime4}
    (hv : (cellSym a ha (ax k)).1 v ≠ 0) : a / 4 ≤ v 0 :=
  cellBump_time ha hk hv

/-- The supports of the symbols of two cells of the axis at different times are at least half
    the spacing apart. -/
theorem cellSym_sep {a : ℝ} (ha : 0 < a) {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂) {u v : Spacetime4}
    (hu : (cellSym a ha (ax k₁)).1 u ≠ 0) (hv : (cellSym a ha (ax k₂)).1 v ≠ 0) :
    (a / 2) ^ 2 ≤ euclidNormSq4 (u - v) :=
  cellBump_sep ha hk hu hv

/-! ## Section 4. The numbers of the cells of the axis of SU(2) in the units of the lattice -/

/-- The mean of the stress field `T₀₀` of SU(2) on a torus of equal sides is zero. -/
theorem su2_stress_mean {M : ℕ} [NeZero M] (β : ℝ) (x : Site4D (cube4 M)) :
    ymExpect4D G₂ χ β (cube4 M) (plaqStressTensorField χ 0 0 x) = 0 :=
  ymExpect4D_stress_eq_zero su2GaugeCarrier β M x 0 0

/-- The mean of the product of two stress fields `T₀₀` of SU(2) is their covariance. -/
theorem su2_stress_pair_mean {M : ℕ} [NeZero M] (β : ℝ) (x y : Site4D (cube4 M)) :
    ymExpect4D G₂ χ β (cube4 M)
        (fun U ↦ plaqStressTensorField χ 0 0 x U * plaqStressTensorField χ 0 0 y U) =
      wCov χ β (cube4 M) (plaqStressTensorField χ 0 0 x)
        (plaqStressTensorField χ 0 0 y) := by
  unfold wCov
  rw [su2_stress_mean β x]
  ring

/-- **The pair of the cube fields of two cells of the axis of a level**, the first reflected,
    in the units of the lattice. -/
theorem su2_rungCubePair_ax {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_sc : ℕ → ℝ) (j : ℕ) (i k : ℤ) :
    rungCubePair F ℓ_conf M₁ K β_sc j
        (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (i - 1))))
        (idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (k - 1))) =
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j ^ 2 *
        wCov χ (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))
          Cb[idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (-1)), 1 - i]
          Cb[idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (-1)), k] := by
  unfold rungCubePair
  rw [cellRefl0_idxSite_ax, idxSite_ax (k - 1), neg_sub, sub_add_cancel, hplaq,
    cubeCubeCov_eq_wCov]

/-- **The pair of the stress fields of two cells of the axis of a level**, the first
    reflected, in the units of the lattice. -/
theorem su2_rungStressPair_ax {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_sc : ℕ → ℝ) (j : ℕ) (i k : ℤ) :
    rungStressPair F ℓ_conf M₁ K β_sc j
        (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (i - 1))))
        (idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (k - 1))) =
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j ^ 2 *
        wCov χ (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))
          Tb[idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (-1)), 1 - i]
          Tb[idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (-1)), k] := by
  unfold rungStressPair
  rw [cellRefl0_idxSite_ax, idxSite_ax (k - 1), neg_sub, sub_add_cancel, hplaq,
    su2_stress_pair_mean]

/-- **The triple of three cells of the axis of a level**, the two cells of the cube fields
    reflected, in the units of the lattice. -/
theorem su2_rungTriple_ax {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_sc : ℕ → ℝ) (j : ℕ) (i k l : ℤ) :
    rungTriple F ℓ_conf M₁ K β_sc j
        (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (i - 1))))
        (cellRefl0 (idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (k - 1))))
        (idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (l - 1))) =
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) j ^ 3 *
        wCum3 χ (β_sc j) (cube4 (twoLoopTorusSide M₁ K j))
          Cb[idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (-1)), 1 - i]
          Cb[idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (-1)), 1 - k]
          Tb[idxSite (cube4 (twoLoopTorusSide M₁ K j)) (ax (-1)), l] := by
  rw [rungTriple_eq, cellRefl0_idxSite_ax (i - 1), cellRefl0_idxSite_ax (k - 1),
    idxSite_ax (l - 1), neg_sub, neg_sub, sub_add_cancel, hplaq]

/-! ## Section 5. The carries on the axis, and the excess of SU(2) from them -/

/-- **THE CARRIES OF THE STRESS EXCESS ON THE AXIS.** There are window sizes `t j`, unbounded,
    with `(t j)¹⁵⁰⁰ ≤ β j` from a level on, such that at infinitely many levels `j`: at all but
    finitely many rungs `m`, from the cells of the axis at the times `t j - 1` and `2 t j - 1`
    of the level `j` to the rung `m`, the pair of the cube field (at its four arrangements) is
    carried within one half, and the pair of the stress field and the triple are carried
    within one half up to one positive factor of the stress field of the rung. -/
def StressExcessAxisCarry {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ (∀ᶠ j in atTop, (t j : ℝ) ^ 1500 ≤ β_sc j) ∧
    ∃ᶠ j in atTop, ∀ᶠ m in atTop, ∃ lamS : ℝ, 0 < lamS ∧
      CubePairCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (ax ((t j : ℤ) - 1)) (ax ((t j : ℤ) - 1)) ∧
      CubePairCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (ax (2 * (t j : ℤ) - 1)) (ax (2 * (t j : ℤ) - 1)) ∧
      CubePairCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (ax ((t j : ℤ) - 1)) (ax (2 * (t j : ℤ) - 1)) ∧
      CubePairCarried F ℓ_conf M₁ K β_sc (1 / 2) j m
        (ax (2 * (t j : ℤ) - 1)) (ax ((t j : ℤ) - 1)) ∧
      StressPairCarriedUpTo F ℓ_conf M₁ K β_sc (1 / 2) lamS j m
        (ax ((t j : ℤ) - 1)) (ax ((t j : ℤ) - 1)) ∧
      TripleCarriedUpTo F ℓ_conf M₁ K β_sc (1 / 2) lamS j m
        (ax ((t j : ℤ) - 1)) (ax (2 * (t j : ℤ) - 1)) (ax ((t j : ℤ) - 1))

/-- **THE EXCESS AT THE LARGE RUNGS OF SU(2) FROM THE CARRIES ON THE AXIS.** For SU(2) with the
    fundamental plaquette function, along couplings with the one-loop relation
    `log (1 / a m) / β m → 1 / c`, `c > 0`: the carries of the stress excess on the axis give
    the excess of the third cumulant with the stress field at the large rungs. -/
theorem su2_stressExcessAtLargeRungs_of_axisCarry {d : ℕ} (F : FaithfulGaugeCarrier G₂ d)
    (hplaq : F.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / c)))
    (h : StressExcessAxisCarry F ℓ_conf M₁ K β_sc) :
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
  exact stressExcessAtLargeRungs_of_level_and_scaled_carries F hℓ M₁ K β_sc (j := j₀)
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
    (fun v ↦ cellSym_re_nonneg ha _ v) (fun v ↦ cellSym_re_nonneg ha _ v)
    (fun v ↦ cellSym_re_nonneg ha _ v)
    (cellSym_int_pos ha _) (cellSym_int_pos ha _) (cellSym_int_pos ha _)
    (δ' := 1 / uc ^ 2) (κ := 1) (lam := 101 / 100) (α := ρ ^ 2 * cubePairConst)
    (cf := 3 / 36864 * 23000) (ua := ua) (ub := ub) (uc := uc) (w := ua) (P := Pp)
    (Fl := ρ ^ 3 * stressFloor) (dl := ρ ^ 2 * (5 * cubePairConst / ua)) (θ := 1 / 2)
    hua0 hub0 huc0 hua0 hPp0 hαpos (by norm_num) (by norm_num) hFl0 hdl (by norm_num)
    (by norm_num) hδ' hFl hκ lA lB lC lC' lD lK hcar hG

end

end Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfItsThreeCellNumbersOnTheAxis4D
