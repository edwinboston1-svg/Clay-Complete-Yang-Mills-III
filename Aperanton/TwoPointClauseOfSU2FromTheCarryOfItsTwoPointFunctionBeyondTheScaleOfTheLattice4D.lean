/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
import Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D

/-!
# The two-point clause of SU(2) from the carry of its two-point function

Namespace
`Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law of a compact group (`ymExpect4D`) through the site two-point function `siteCorr`
of the rescaled cube field `faithfulRescaledCubeField` on the tori
`cube4 (twoLoopTorusSide M₁ K m)` at the spacings `twoLoopSpacing ℓ_conf M₁ m`; the coarse site
two-point function `iterCoarseSiteCorr` and the two-point clause of
`CoverSpanningCutSetLayer2AHyp` (root 626; the second input of the end theorem of root 1594);
for SU(2) the law `su2_cube_pair_law` of root 2354 and the arithmetic of root 2362.

## What it proves

* `iterCoarse_eq_siteCorr_torus`: for every faithful carrier, the coarse site two-point function
  of the clause at the level `m` is the site two-point function of the rescaled cube field on
  the torus of the level `m`.
* `siteCorr_two_eq_cov`: that two-point function is the square of the scale times the connected
  covariance `cubeCubeCov` of the cube fields of the cells of the two points.
* `TwoPointCarry`: THE CARRY, a statement on Wilson's own two-point functions along a schedule.
  There are window sizes `t j → ∞`, monotone, with `(t j)³⁰⁰ ≤ β j` from a level on, and errors
  `η j → 0`, such that from a level on: if the cells of the two points of a pair are between
  `t j` and `8 t j - 1` cells apart at the level `j`, then at all but finitely many levels `m`
  the two-point function of the pair at the level `m` is within `η j` times the size of its
  value at the level `j` of that value.
* `su2_two_point_clause_of_carry`: THE CLAUSE FROM THE CARRY. For SU(2) in the fundamental
  representation (`F.wilsonPlaq = charPlaq SU2Group su2FundRep`, `F.c_R = 4`, the dimension 3
  of the Lie algebra), along any couplings with the one-loop relation
  `log (1 / a m) / β m → 1 / c_1`, `c_1 = (11 / (24 π²)) · 4`: the carry gives the two-point
  clause of `CoverSpanningCutSetLayer2AHyp`, with its weight `r⁸ log² (1 / r)`, its model
  `twoPointRadialAF` and its constant `cAFCube 2 4 3`, for every `aSeq` and every `s₁`. The
  statement is the clause with its two `let`s written out.
* `CoverTwoPointCarryLayer2AHyp`, `su2_coverSpanningCutSetLayer2AHyp_of_carry`: the bundle of
  the second input with the carry in the place of its two-point clause gives
  `CoverSpanningCutSetLayer2AHyp` for SU(2).
* `su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop`: the same along every two-loop schedule
  `faithfulTwoLoopBetaSchedule F β_cross δβ` with `δβ → 0`; the one-loop relation is there a
  theorem (`faithfulTwoLoopBetaSchedule_subseq_asymptotics`).

The constant `cAFCube 2 4 3 = 9 / 7744` and the squared logarithm of the clause are theorems
here: they come from the law of root 2354 at the level at which the pair is `t j` cells apart
and from the one-loop relation at that level. The carry holds neither a constant of the model
nor a logarithm nor a coefficient of the running of the coupling.

## The constant at the values the hypotheses force

No constant of the lattice enters beyond those of root 2354. For a distance `r` the level `j`
of the proof is the first one with `2 t j + 2 ≤ r / a j`; there `r / a j < 4 t j + 4`, the
cells of a pair of the window of the clause are between `t j` and `6 t j + 6` cells apart, and
the squared distance in cells is within `8 N + 4` of the squared norm of the displacement of
the cells (`N` its largest coordinate): a relative error at most `12 / t j`. The weight of the
clause at `r` is at most `1024` times the weight at the true distance of the pair.
The windows of the proof have `t j ≥ 13`, and `(t j)³⁰⁰ ≤ β j`: the rungs of the proof have
couplings at least `13³⁰⁰`, about `1.5 · 10³³⁴`, and the radius `r₀` of the statement is at most
the spacing of such a rung.

## The controls

At `η = 0` the carry says that the two-point function of a pair does not change after the
level at which its cells are `t j` apart; the statement then reads the clause off the law of
root 2354 alone. With windows `t` that stay bounded the proof does not go through: the law of
root 2354 holds as `t → ∞`. The clause asks a relative error `o(1)` at the weight
`r⁸ log² (1 / r)`; the matching at the weight `r⁸ log³` (the two-loop matching,
`WilsonTwoLoopTwoPointMatch`) is a stronger statement and is not concluded here.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594), for SU(2): it is here FROM the carry. The statement it takes: the
carry `TwoPointCarry` of Wilson's two-point function of the cube field along the schedule.
-/


namespace Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D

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
open Aperanton.ColdCubeAllAxisCellCovAndTail4D
  (cubeCubeCov faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
  (exists_coord_eq_infNorm abs_coord_eq_infNorm)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le sq_infNorm_le_normSq natAbs_le_infNorm abs_coord_le_infNorm)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (su2_cube_pair_law cAFCube_su2 cAFCube_su2_value)
open Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D
  (clause_form_bound clause_expression scaled_radius ratio_near tail_le)
open Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D (pairWindow_dist_sandwich)
open scoped Real

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## The boxes -/

/-- The dyadic tower over a cube is a cube. -/
theorem scaleBox_cube (r M : ℕ) : scaleBox4D r (cube4 M) = cube4 (2 ^ r * M) := by
  induction r with
  | zero =>
    change cube4 M = cube4 (2 ^ 0 * M)
    rw [pow_zero, one_mul]
  | succ r ih =>
    funext μ
    change 2 * scaleBox4D r (cube4 M) μ = 2 ^ (r + 1) * M
    rw [ih]
    change 2 * (2 ^ r * M) = 2 ^ (r + 1) * M
    ring

/-- The box of the clause at the level `m` is the torus of the level `m`. -/
theorem clause_box_eq {M₁ : ℕ} (K : ℕ → ℕ) {s₁ m : ℕ} (hsm : s₁ ≤ m) :
    scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)) = cube4 (twoLoopTorusSide M₁ K m) := by
  rw [scaleBox_cube]
  congr 1
  change 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₁))) = 2 * (2 ^ K m * (2 ^ m * M₁))
  have h2 : 2 ^ m = 2 ^ (m - s₁) * 2 ^ s₁ := by rw [← pow_add, Nat.sub_add_cancel hsm]
  rw [h2]
  ring

/-- Half of the side of the torus of a level `j ≥ 1` is at least two. -/
theorem two_le_half_side {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    2 ≤ 2 ^ K j * dyadicConfBase M₁ j := by
  have h1 : 1 ≤ 2 ^ K j := Nat.one_le_two_pow
  have h2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h3 : 1 ≤ M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have h4 : 2 ≤ dyadicConfBase M₁ j := by
    change 2 ≤ 2 ^ j * M₁
    calc 2 = 2 ^ 1 * 1 := by norm_num
      _ ≤ 2 ^ j * M₁ := Nat.mul_le_mul h2 h3
  calc 2 = 1 * 2 := by norm_num
    _ ≤ 2 ^ K j * dyadicConfBase M₁ j := Nat.mul_le_mul h1 h4

/-! ## The site two-point function of the rescaled cube field -/

/-- The site two-point function of the rescaled cube field does not depend on the way its box
is written. -/
theorem siteCorr_box_congr {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β a : ℝ) (x : SpacetimeN 2)
    (N N' : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : N = N') :
    siteCorr F.wilsonPlaq β N a (faithfulRescaledCubeField F Z β N) 2 x =
      siteCorr F.wilsonPlaq β N' a (faithfulRescaledCubeField F Z β N') 2 x := by
  subst h
  rfl

/-- The site two-point function of the rescaled cube field is the square of the scale times the
connected covariance of the cube fields of the cells of the two points. -/
theorem siteCorr_two_eq_cov {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β a : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : SpacetimeN 2) :
    siteCorr F.wilsonPlaq β N a (faithfulRescaledCubeField F Z β N) 2 x =
      Z ^ 2 * cubeCubeCov G F.wilsonPlaq β (idxSite N (cellIdx a 2 x 0))
        (idxSite N (cellIdx a 2 x 1)) := by
  rw [← faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov]
  unfold siteCorr siteCorrSites
  simp only [Fin.prod_univ_two]

/-- The coarse site two-point function of the clause at the level `m` is the site two-point
function of the rescaled cube field on the torus of the level `m`. -/
theorem iterCoarse_eq_siteCorr_torus {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (aSeq : ℕ → ℝ) (β Z a : ℝ) {s₁ m : ℕ} (hsm : s₁ ≤ m) (x : SpacetimeN 2) :
    iterCoarseSiteCorr G F.wilsonPlaq aSeq β (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) a
        (faithfulRescaledCubeField F Z β
          (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x =
      siteCorr F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m)) a
        (faithfulRescaledCubeField F Z β (cube4 (twoLoopTorusSide M₁ K m))) 2 x := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hφ : ∀ z, Continuous (faithfulRescaledCubeField F Z β
      (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))) z) := fun z => by
    change Continuous (fun U => Z * (plaqCubeCellField F.wilsonPlaq z U -
      fieldMean F.wilsonPlaq β _ (plaqCubeCellField F.wilsonPlaq)))
    exact continuous_const.mul ((continuous_plaqCubeCellField hs z).sub continuous_const)
  rw [← (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse G hs aSeq β
    (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) a _ hφ 2 0).1 x]
  exact siteCorr_box_congr F Z β a x _ _ (clause_box_eq K hsm)

/-- The site two-point function of the rescaled cube field on the torus of the level `m`, at
the spacing and the scale of the level. -/
def torusPair {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ) (x : SpacetimeN 2) : ℝ :=
  siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
    (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x

/-! ## The cells of a pair -/

/-- The displacement of the cells of the two points of a pair at the spacing `a`. -/
def cellGap (a : ℝ) (x : SpacetimeN 2) : SiteZ4 :=
  fun μ => cellIdx a 2 x 1 μ - cellIdx a 2 x 0 μ

/-- The site of the second point is the site of the first, displaced by the gap of the cells. -/
theorem idxSite_one_eq {M : ℕ} [NeZero M] (a : ℝ) (x : SpacetimeN 2) :
    idxSite (cube4 M) (cellIdx a 2 x 1) =
      atSite (idxSite (cube4 M) (cellIdx a 2 x 0)) (cellGap a x) := by
  funext μ
  change ((cellIdx a 2 x 1 μ : ℤ) : ZMod (cube4 M μ)) =
    ((cellIdx a 2 x 0 μ : ℤ) : ZMod (cube4 M μ)) +
      ((cellIdx a 2 x 1 μ - cellIdx a 2 x 0 μ : ℤ) : ZMod (cube4 M μ))
  rw [Int.cast_sub]
  ring

/-- Two integer parts differ by the difference of the numbers up to one. -/
theorem abs_floor_sub_floor_sub_lt (u w : ℝ) : |((⌊u⌋ - ⌊w⌋ : ℤ) : ℝ) - (u - w)| < 1 := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le w
  have h4 := Int.lt_floor_add_one w
  rw [abs_lt]
  push_cast
  constructor <;> linarith

theorem sq_coord_le_euclidNormSq4 (v : Spacetime4) (μ : Fin 4) : v μ ^ 2 ≤ euclidNormSq4 v := by
  unfold euclidNormSq4
  exact Finset.single_le_sum (f := fun ν : Fin 4 => v ν ^ 2) (fun ν _ => sq_nonneg _)
    (Finset.mem_univ μ)

theorem abs_coord_le_of_euclidNormSq4_le {v : Spacetime4} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : euclidNormSq4 v ≤ δ ^ 2) (μ : Fin 4) : |v μ| ≤ δ :=
  abs_le.mpr (abs_le_of_sq_le_sq' ((sq_coord_le_euclidNormSq4 v μ).trans h) hδ)

/-- THE WINDOW OF THE CELLS. If the distance `r` of the pair window is between `2 t + 2` and
`4 t + 4` spacings, the cells of the two points are between `t` and `8 t - 1` apart. -/
theorem cellGap_window {a r δ : ℝ} {t : ℕ} (ha : 0 < a) (hδ : 0 < δ) (h4δ : 4 * δ ≤ r)
    (ht : 4 ≤ t) (hlow : 2 * (t : ℝ) + 2 ≤ r / a) (hup : r / a < 4 * (t : ℝ) + 4)
    {x : SpacetimeN 2} (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    t ≤ infNormZ4 (cellGap a x) ∧ infNormZ4 (cellGap a x) + 1 ≤ 8 * t := by
  have hr : 0 < r := by linarith
  have hsand := pairWindow_dist_sandwich hr hδ h4δ hx0 hx1
  have hfl : ∀ μ : Fin 4, |((cellGap a x μ : ℤ) : ℝ) - (x 1 μ / a - x 0 μ / a)| < 1 := fun μ =>
    abs_floor_sub_floor_sub_lt (x 1 μ / a) (x 0 μ / a)
  have hcoord : ∀ μ : Fin 4, |x 1 μ - x 0 μ| ≤ euclidNorm4 (x 0 - x 1) := fun μ => by
    have h : |(x 0 - x 1) μ| ≤ Real.sqrt (euclidNormSq4 (x 0 - x 1)) :=
      Real.abs_le_sqrt (sq_coord_le_euclidNormSq4 (x 0 - x 1) μ)
    have e : (x 0 - x 1) μ = -(x 1 μ - x 0 μ) := by
      simp only [Pi.sub_apply]
      ring
    rw [e, abs_neg] at h
    exact h
  have hupper : ∀ μ : Fin 4, |((cellGap a x μ : ℤ) : ℝ)| < 6 * (t : ℝ) + 7 := fun μ => by
    have h1 := hfl μ
    have h2 : |x 1 μ / a - x 0 μ / a| ≤ 3 / 2 * (r / a) := by
      rw [← sub_div, abs_div, abs_of_pos ha, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((hcoord μ).trans hsand.2) ha.le
    have h3 := abs_sub_abs_le_abs_sub ((cellGap a x μ : ℤ) : ℝ) (x 1 μ / a - x 0 μ / a)
    linarith
  have h00 : |x 0 0| ≤ δ := abs_coord_le_of_euclidNormSq4_le hδ.le hx0 0
  have h10 : |x 1 0 - r| ≤ δ := by
    have h := abs_coord_le_of_euclidNormSq4_le hδ.le hx1 0
    have e : (x 1 - ![r, 0, 0, 0]) 0 = x 1 0 - r := by simp
    rwa [e] at h
  have hgap0 : r / 2 ≤ x 1 0 - x 0 0 := by
    have h1 := (abs_le.mp h00).2
    have h2 := (abs_le.mp h10).1
    linarith
  have hn0 : (t : ℝ) < ((cellGap a x 0 : ℤ) : ℝ) := by
    have h1 := (abs_lt.mp (hfl 0)).1
    have h2 : r / 2 / a ≤ x 1 0 / a - x 0 0 / a := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hgap0 ha.le
    have h3 : r / 2 / a = r / a / 2 := by ring
    linarith
  have hn0' : (t : ℤ) < cellGap a x 0 := by exact_mod_cast hn0
  have hle0 := natAbs_le_infNorm (cellGap a x) 0
  obtain ⟨μ, hμ⟩ := exists_coord_eq_infNorm (cellGap a x)
  have hμu := hupper μ
  rw [abs_coord_eq_infNorm hμ] at hμu
  have hinf : infNormZ4 (cellGap a x) < 6 * t + 7 := by exact_mod_cast hμu
  constructor <;> omega

/-- The squared norm of the gap of the cells against the squared distance of the pair in
spacings. -/
theorem normSq_cellGap_near {a : ℝ} (x : SpacetimeN 2) :
    |normSq (cellGap a x) - euclidNormSq4 (x 0 - x 1) / a ^ 2| ≤
      8 * (infNormZ4 (cellGap a x) : ℝ) + 4 := by
  have hterm : ∀ μ : Fin 4,
      |((cellGap a x μ : ℤ) : ℝ) ^ 2 - (x 1 μ / a - x 0 μ / a) ^ 2| ≤
        2 * (infNormZ4 (cellGap a x) : ℝ) + 1 := fun μ => by
    have h1 : |((cellGap a x μ : ℤ) : ℝ) - (x 1 μ / a - x 0 μ / a)| ≤ 1 :=
      (abs_floor_sub_floor_sub_lt (x 1 μ / a) (x 0 μ / a)).le
    have h2 := abs_coord_le_infNorm (cellGap a x) μ
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have h3 : |((cellGap a x μ : ℤ) : ℝ) + (x 1 μ / a - x 0 μ / a)| ≤
        2 * (infNormZ4 (cellGap a x) : ℝ) + 1 :=
      abs_le.mpr ⟨by linarith [h1'.1, h1'.2, h2'.1, h2'.2],
        by linarith [h1'.1, h1'.2, h2'.1, h2'.2]⟩
    have e : ((cellGap a x μ : ℤ) : ℝ) ^ 2 - (x 1 μ / a - x 0 μ / a) ^ 2 =
        (((cellGap a x μ : ℤ) : ℝ) - (x 1 μ / a - x 0 μ / a)) *
          (((cellGap a x μ : ℤ) : ℝ) + (x 1 μ / a - x 0 μ / a)) := by ring
    rw [e, abs_mul]
    calc |((cellGap a x μ : ℤ) : ℝ) - (x 1 μ / a - x 0 μ / a)| *
          |((cellGap a x μ : ℤ) : ℝ) + (x 1 μ / a - x 0 μ / a)|
        ≤ 1 * (2 * (infNormZ4 (cellGap a x) : ℝ) + 1) :=
          mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
      _ = 2 * (infNormZ4 (cellGap a x) : ℝ) + 1 := one_mul _
  have e : normSq (cellGap a x) - euclidNormSq4 (x 0 - x 1) / a ^ 2 =
      ∑ μ : Fin 4, (((cellGap a x μ : ℤ) : ℝ) ^ 2 - (x 1 μ / a - x 0 μ / a) ^ 2) := by
    unfold normSq euclidNormSq4
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have h : (x 1 μ / a - x 0 μ / a) ^ 2 = (x 0 - x 1) μ ^ 2 / a ^ 2 := by
      rw [← sub_div, div_pow]
      congr 1
      simp only [Pi.sub_apply]
      ring
    rw [h]
  rw [e]
  calc |∑ μ : Fin 4, (((cellGap a x μ : ℤ) : ℝ) ^ 2 - (x 1 μ / a - x 0 μ / a) ^ 2)|
      ≤ ∑ μ : Fin 4, |((cellGap a x μ : ℤ) : ℝ) ^ 2 - (x 1 μ / a - x 0 μ / a) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _μ : Fin 4, (2 * (infNormZ4 (cellGap a x) : ℝ) + 1) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = 8 * (infNormZ4 (cellGap a x) : ℝ) + 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ## The arithmetic of one level -/

/-- The ratio of two squared distances that differ by `8 N + 4`, the smaller at least `N²`. -/
theorem ratio_normSq_near {Q' Qn N θ : ℝ} (hN : 1 ≤ N) (hQn : N ^ 2 ≤ Qn)
    (hnear : |Qn - Q'| ≤ 8 * N + 4) (hθ : 12 / θ < N) (hθ0 : 0 < θ) :
    |Q' / Qn - 1| ≤ θ := by
  have hQnpos : 0 < Qn := lt_of_lt_of_le (pow_pos (by linarith) 2) hQn
  have h12 : 12 < N * θ := (div_lt_iff₀ hθ0).mp hθ
  rw [div_sub_one hQnpos.ne', abs_div, abs_of_pos hQnpos, div_le_iff₀ hQnpos, abs_sub_comm]
  have h1 : 0 ≤ θ * (Qn - N ^ 2) := mul_nonneg hθ0.le (sub_nonneg.mpr hQn)
  have h2 : 0 ≤ (N * θ - 12) * N := mul_nonneg (sub_nonneg.mpr h12.le) (by linarith)
  nlinarith [h1, h2, hnear, hN]

theorem abs_pow_four_sub_one_le {e : ℝ} (he : |e| ≤ 1) : |(1 + e) ^ 4 - 1| ≤ 15 * |e| := by
  have h1 := abs_le.mp he
  have he2 : e ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
  have hu : e ^ 3 ≤ e ^ 2 := by
    have h := mul_nonneg (sq_nonneg e) (sub_nonneg.mpr h1.2)
    nlinarith [h]
  have hl : -(e ^ 2) ≤ e ^ 3 := by
    have h := mul_nonneg (sq_nonneg e) (by linarith [h1.1] : (0 : ℝ) ≤ e + 1)
    nlinarith [h]
  have hfac : (1 + e) ^ 4 - 1 = (4 + 6 * e + 4 * e ^ 2 + e ^ 3) * e := by ring
  rw [hfac, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg e)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg e]

/-- The law at a squared distance close to the squared norm of the displacement. -/
theorem scaled_law_bound {Q' Qn w u L η θ : ℝ} (hL : 0 ≤ L)
    (hu : |u - L| ≤ η) (hθ1 : θ ≤ 1) (hQ : |Q' / Qn - 1| ≤ θ)
    (hw : w = (Q' / Qn) ^ 4 * u) : |w - L| ≤ 15 * θ * (L + η) + η := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hQ
  have hκ : |(Q' / Qn) ^ 4 - 1| ≤ 15 * θ := by
    have h := abs_pow_four_sub_one_le (hQ.trans hθ1)
    have e : 1 + (Q' / Qn - 1) = Q' / Qn := by ring
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))
  have habs : |u| ≤ L + η := by
    have h := abs_add_le (u - L) L
    rw [sub_add_cancel, abs_of_nonneg hL] at h
    linarith
  have e : w - L = ((Q' / Qn) ^ 4 - 1) * u + (u - L) := by
    rw [hw]
    ring
  rw [e]
  have h1 : |((Q' / Qn) ^ 4 - 1) * u| ≤ 15 * θ * (L + η) := by
    rw [abs_mul]
    exact mul_le_mul hκ habs (abs_nonneg _) (by positivity)
  have h2 := abs_add_le (((Q' / Qn) ^ 4 - 1) * u) (u - L)
  linarith

/-- ONE LEVEL: the weighted distance of the scaled covariance to the model at the true distance
of the pair, from the law at the displacement of the cells. -/
theorem level_estimate {a b ρ C Qn L c₁ cA η θ δ' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) (hQn : 0 < Qn) (hc₁ : 0 < c₁) (hL : 0 ≤ L)
    (hcA : 0 ≤ cA) (hrel : cA * c₁ ^ 2 = L / 16)
    (hu : |Qn ^ 4 * (b ^ 2 * C) - L| ≤ η) (hθ1 : θ ≤ 1)
    (hQ : |(ρ / a) ^ 2 / Qn - 1| ≤ θ)
    (hratio : |Real.log (1 / ρ) / b - 1 / c₁| ≤ δ') (hδ' : δ' ≤ 1 / c₁) :
    ρ ^ 8 * Real.log (1 / ρ) ^ 2 * |(4⁻¹ * a⁻¹ ^ 4) ^ 2 * C - twoPointRadialAF cA ρ| ≤
      (4 / c₁ ^ 2 * (15 * θ * (L + η) + η) + L * (3 / c₁ * δ')) / 16 +
        cA / (1 + Real.log (1 / ρ) ^ 2) := by
  have hρ8 : ρ ^ 8 = a ^ 8 * ((ρ / a) ^ 2) ^ 4 := by
    have h : a ^ 8 * ((ρ / a) ^ 2) ^ 4 = (ρ / a * a) ^ 8 := by ring
    rw [h, div_mul_cancel₀ ρ ha.ne']
  rw [clause_expression ha hb hρ hρ8 rfl]
  have hw : ((ρ / a) ^ 2) ^ 4 * (b ^ 2 * C) =
      ((ρ / a) ^ 2 / Qn) ^ 4 * (Qn ^ 4 * (b ^ 2 * C)) := by
    have h : ((ρ / a) ^ 2 / Qn) ^ 4 * (Qn ^ 4 * (b ^ 2 * C)) =
        ((ρ / a) ^ 2 / Qn * Qn) ^ 4 * (b ^ 2 * C) := by ring
    rw [h, div_mul_cancel₀ _ hQn.ne']
  exact clause_form_bound hc₁ hL hcA hrel (scaled_law_bound hL hu hθ1 hQ hw) hratio hδ'

/-- The weight of the clause at the nominal distance against the weight at the true distance. -/
theorem clause_weight_le {r ρ : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (h1 : r / 2 ≤ ρ)
    (h2 : ρ ≤ 3 / 2 * r) :
    r ^ 8 * Real.log (1 / r) ^ 2 ≤ 1024 * (ρ ^ 8 * Real.log (1 / ρ) ^ 2) := by
  have hρ : 0 < ρ := by linarith
  have h8 : r ^ 8 ≤ 256 * ρ ^ 8 := by
    have h := pow_le_pow_left₀ hr.le (by linarith : r ≤ 2 * ρ) 8
    have e : (2 * ρ) ^ 8 = 256 * ρ ^ 8 := by ring
    rwa [e] at h
  have hl0 : 0 ≤ Real.log (1 / r) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr]
    linarith
  have hρ2 : ρ ^ 2 ≤ r := by
    have ha : ρ ^ 2 ≤ (3 / 2 * r) ^ 2 := pow_le_pow_left₀ hρ.le h2 2
    have hb : r * r ≤ r * (1 / 4) := mul_le_mul_of_nonneg_left hr4 hr.le
    nlinarith [ha, hb]
  have hl1 : Real.log (1 / r) ≤ 2 * Real.log (1 / ρ) := by
    have h : 1 / r ≤ (1 / ρ) ^ 2 := by
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) hρ2
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have hl2 : Real.log (1 / r) ^ 2 ≤ 4 * Real.log (1 / ρ) ^ 2 := by
    have h := pow_le_pow_left₀ hl0 hl1 2
    have e : (2 * Real.log (1 / ρ)) ^ 2 = 4 * Real.log (1 / ρ) ^ 2 := by ring
    rwa [e] at h
  calc r ^ 8 * Real.log (1 / r) ^ 2 ≤ (256 * ρ ^ 8) * (4 * Real.log (1 / ρ) ^ 2) :=
        mul_le_mul h8 hl2 (sq_nonneg _) (by positivity)
    _ = 1024 * (ρ ^ 8 * Real.log (1 / ρ) ^ 2) := by ring

/-- The weight at a distance times the model at that distance is at most the constant. -/
theorem weight_mul_model_le {cA ρ : ℝ} (hcA : 0 ≤ cA) (hρ : 0 < ρ) :
    ρ ^ 8 * Real.log (1 / ρ) ^ 2 * |twoPointRadialAF cA ρ| ≤ cA := by
  have hden : 0 < ρ ^ 8 * (1 + Real.log (1 / ρ) ^ 2) := by positivity
  have h8 : 0 ≤ ρ ^ 8 := by positivity
  unfold twoPointRadialAF
  rw [abs_of_nonneg (div_nonneg hcA hden.le), ← mul_div_assoc, div_le_iff₀ hden]
  nlinarith [mul_nonneg h8 hcA]

theorem log_le_half {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < y / 2)
  rw [Real.log_div hy.ne' (by norm_num)] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- The ratio of the logarithm of the inverse distance to the coupling, at the true distance of
the pair. -/
theorem log_ratio_at_distance {a b ρ c₁ δ' tk : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hδ : 0 < δ')
    (htk : 0 < tk) (hb3 : tk ^ 3 ≤ b) (hT : 256 / δ' < tk) (hQlo : 1 ≤ (ρ / a) ^ 2)
    (hQhi : (ρ / a) ^ 2 ≤ 512 * tk ^ 2)
    (hAF : |Real.log (1 / a) / b - 1 / c₁| < δ' / 2) :
    |Real.log (1 / ρ) / b - 1 / c₁| ≤ δ' := by
  have hQ0 : 0 < (ρ / a) ^ 2 := by positivity
  have hlog := (scaled_radius ha hQ0).2
  have hs : a * Real.sqrt ((ρ / a) ^ 2) = ρ := by
    rw [Real.sqrt_sq (by positivity : 0 ≤ ρ / a), mul_comm, div_mul_cancel₀ ρ ha.ne']
  rw [hs] at hlog
  rw [hlog]
  exact ratio_near hδ htk hb3 hT (Real.log_nonneg hQlo)
    ((log_le_half hQ0).trans (by linarith)) hAF

/-- The logarithm of the inverse distance is large when the window is. -/
theorem log_ge_of_ratio {ℓ b c₁ δ' tk B : ℝ} (hc₁ : 0 < c₁) (hb : 0 < b) (htb : tk ≤ b)
    (htk : 0 < tk) (hratio : |ℓ / b - 1 / c₁| ≤ δ') (hδ' : δ' ≤ 1 / (2 * c₁))
    (hB : 2 * c₁ * B < tk) : B ≤ ℓ := by
  have h2c : (0 : ℝ) < 1 / (2 * c₁) := by positivity
  have hlow : 1 / (2 * c₁) ≤ ℓ / b := by
    have h3 := (abs_le.mp hratio).1
    have e : 1 / c₁ = 1 / (2 * c₁) + 1 / (2 * c₁) := by ring
    linarith
  have h1 : 1 / (2 * c₁) * tk ≤ ℓ / b * b := mul_le_mul hlow htb htk.le (h2c.le.trans hlow)
  rw [div_mul_cancel₀ _ hb.ne'] at h1
  have h2 : B ≤ 1 / (2 * c₁) * tk := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (mul_pos two_pos hc₁)]
    linarith
  exact h2.trans h1

theorem eta_two_le {θ L η₁ X : ℝ} (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hη1 : η₁ ≤ 1)
    (hη2 : η₁ ≤ X / 2) (hθ : θ ≤ X / (30 * (L + 1))) : 15 * θ * (L + η₁) + η₁ ≤ X := by
  have hθ' : θ * (30 * (L + 1)) ≤ X := (le_div_iff₀ (by positivity)).mp hθ
  have h : θ * (L + η₁) ≤ θ * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ0
  nlinarith [hθ', h]

/-- The total of one level under the thresholds. -/
theorem level_total {c₁ L cA η₂ δ' ℓ E₀ : ℝ} (hc₁ : 0 < c₁) (hL : 0 < L) (hE₀ : 0 < E₀)
    (hη₂ : η₂ ≤ E₀ * c₁ ^ 2) (hδ' : δ' ≤ E₀ * c₁ / L) (h1 : 2 * cA / E₀ ≤ ℓ) (h2 : 1 ≤ ℓ) :
    (4 / c₁ ^ 2 * η₂ + L * (3 / c₁ * δ')) / 16 + cA / (1 + ℓ ^ 2) ≤ E₀ := by
  have e1 : 4 / c₁ ^ 2 * η₂ ≤ 4 * E₀ := by
    have h := mul_le_mul_of_nonneg_left hη₂ (by positivity : (0 : ℝ) ≤ 4 / c₁ ^ 2)
    have e : 4 / c₁ ^ 2 * (E₀ * c₁ ^ 2) = 4 * E₀ := by
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hc₁.ne')]
      ring
    linarith
  have e2 : L * (3 / c₁ * δ') ≤ 3 * E₀ := by
    have h3 : δ' * L ≤ E₀ * c₁ := (le_div_iff₀ hL).mp hδ'
    have e : L * (3 / c₁ * δ') = 3 * (δ' * L) / c₁ := by ring
    rw [e, div_le_iff₀ hc₁]
    linarith
  have e3 := tail_le hE₀ h1 h2
  linarith

/-- The clause at a later level from the carry and the estimate of the level of the pair. -/
theorem carry_combine {wr wρ Sm Sj mdl η ηs E₀ cA : ℝ} (hwρ : 0 ≤ wρ)
    (hww : wr ≤ 1024 * wρ) (hE₀ : 0 ≤ E₀)
    (hη : η ≤ ηs) (hηs1 : ηs ≤ 1) (hηs0 : 0 ≤ ηs) (hηs2 : ηs * (1 + cA) ≤ E₀)
    (hcar : |Sm - Sj| ≤ η * |Sj|) (hlev : wρ * |Sj - mdl| ≤ E₀) (hmdl : wρ * |mdl| ≤ cA) :
    wr * |Sm - mdl| ≤ 4096 * E₀ := by
  have h1 : |Sm - mdl| ≤ |Sm - Sj| + |Sj - mdl| := abs_sub_le Sm Sj mdl
  have h2 : |Sj| ≤ |Sj - mdl| + |mdl| := by
    have h := abs_add_le (Sj - mdl) mdl
    rwa [sub_add_cancel] at h
  have h3 : |Sm - Sj| ≤ ηs * |Sj| :=
    hcar.trans (mul_le_mul_of_nonneg_right hη (abs_nonneg _))
  have h4 : wρ * |Sj| ≤ E₀ + cA := by
    have h := mul_le_mul_of_nonneg_left h2 hwρ
    rw [mul_add] at h
    linarith
  have h5 : wρ * |Sm - mdl| ≤ ηs * (E₀ + cA) + E₀ := by
    have ha := mul_le_mul_of_nonneg_left h1 hwρ
    rw [mul_add] at ha
    have hb := mul_le_mul_of_nonneg_left h3 hwρ
    have e : wρ * (ηs * |Sj|) = ηs * (wρ * |Sj|) := by ring
    rw [e] at hb
    have hc := mul_le_mul_of_nonneg_left h4 hηs0
    linarith
  have h6 : ηs * (E₀ + cA) ≤ 2 * E₀ := by
    have ha : ηs * E₀ ≤ 1 * E₀ := mul_le_mul_of_nonneg_right hηs1 hE₀
    have hb : ηs * cA ≤ ηs * (1 + cA) := mul_le_mul_of_nonneg_left (by linarith) hηs0
    linarith
  have h7 : wr * |Sm - mdl| ≤ 1024 * wρ * |Sm - mdl| :=
    mul_le_mul_of_nonneg_right hww (abs_nonneg _)
  linarith

/-! ## The level of a distance -/

/-- THE LEVEL OF A DISTANCE. For spacings that halve and windows that are monotone with
`t j · a j → 0`: every small distance `r` has a level `j`, as late as wished, at which `r` is
between `2 t j + 2` and `4 t j + 4` spacings. -/
theorem exists_level {a : ℕ → ℝ} {t : ℕ → ℕ} (ha : ∀ j, 0 < a j)
    (hhalf : ∀ j, a (j + 1) = a j / 2) (ht : Monotone t)
    (hta : Tendsto (fun j => (t j : ℝ) * a j) atTop (𝓝 0)) (ha0 : Tendsto a atTop (𝓝 0))
    (J : ℕ) {r : ℝ} (hr : 0 < r) (hrJ : r < 2 * a J) :
    ∃ j, J ≤ j ∧ 2 * (t j : ℝ) + 2 ≤ r / a j ∧ r / a j < 4 * (t j : ℝ) + 4 := by
  classical
  have hanti : Antitone a := antitone_nat_of_succ_le fun j => by
    rw [hhalf]
    linarith [ha j]
  have hlim : Tendsto (fun j => 2 * ((t j : ℝ) * a j) + 2 * a j) atTop
      (𝓝 (2 * 0 + 2 * 0)) := (hta.const_mul 2).add (ha0.const_mul 2)
  have hex : ∃ j, 2 * (t j : ℝ) + 2 ≤ r / a j := by
    have hpos : (2 : ℝ) * 0 + 2 * 0 < r := by simpa using hr
    obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).2 r hpos).exists
    refine ⟨j, ?_⟩
    rw [le_div_iff₀ (ha j)]
    linarith
  have hsmall : ∀ j, j ≤ J → r / a j < 2 := fun j hj => by
    rw [div_lt_iff₀ (ha j)]
    linarith [hanti hj]
  have hspec := Nat.find_spec hex
  have hJ : J ≤ Nat.find hex := by
    by_contra hlt
    have h1 := hsmall _ (not_le.mp hlt).le
    have h2 : (0 : ℝ) ≤ (t (Nat.find hex) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨Nat.find hex, hJ, hspec, ?_⟩
  have hne : Nat.find hex ≠ 0 := fun h0 => by
    have h1 := hsmall 0 (Nat.zero_le J)
    have h2 : (0 : ℝ) ≤ (t 0 : ℝ) := Nat.cast_nonneg _
    rw [h0] at hspec
    linarith
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero hne
  have hnot : ¬ (2 * (t k : ℝ) + 2 ≤ r / a k) := Nat.find_min hex (by omega)
  have htk : (t k : ℝ) ≤ (t (k + 1) : ℝ) := by exact_mod_cast ht (Nat.le_succ k)
  have e : r / (a k / 2) = 2 * (r / a k) := by
    rw [div_div_eq_mul_div]
    ring
  rw [hk, hhalf, e]
  linarith [not_le.mp hnot]

/-- From a level on the window is at most the coupling, the coupling is positive, and the
coupling times the spacing is at most `4 c` times the square root of the spacing. -/
theorem eventually_coupling_spacing {a β : ℕ → ℝ} {t : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ j, 0 < a j)
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c)))
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) (ht : Tendsto t atTop atTop) :
    ∀ᶠ j in atTop, (t j : ℝ) ≤ β j ∧ 0 < β j ∧ β j * a j ≤ 4 * c * Real.sqrt (a j) := by
  have hhalf : 1 / (2 * c) < 1 / c := one_div_lt_one_div_of_lt hc (by linarith)
  filter_upwards [(tendsto_order.1 hAF).1 _ hhalf, hβ, ht.eventually_ge_atTop 1] with
    j h1 h2 h3
  have ht1 : (1 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h3
  have htβ : (t j : ℝ) ≤ β j := (le_self_pow₀ ht1 (by norm_num : (300 : ℕ) ≠ 0)).trans h2
  have hβpos : 0 < β j := lt_of_lt_of_le (by linarith) htβ
  refine ⟨htβ, hβpos, ?_⟩
  have hs : 0 < Real.sqrt (a j) := Real.sqrt_pos.mpr (ha j)
  have has : Real.sqrt (a j) * Real.sqrt (a j) = a j := Real.mul_self_sqrt (ha j).le
  have hlog : Real.log (1 / a j) ≤ 2 / Real.sqrt (a j) := by
    have e : 1 / a j = (1 / Real.sqrt (a j)) ^ 2 := by
      rw [div_pow, one_pow, sq, has]
    rw [e, Real.log_pow, Nat.cast_ofNat]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / Real.sqrt (a j))
    have e2 : 2 * (1 / Real.sqrt (a j)) = 2 / Real.sqrt (a j) := by ring
    linarith
  have hβle : β j ≤ 2 * c * Real.log (1 / a j) := by
    rw [lt_div_iff₀ hβpos] at h1
    have h := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 2 * c)
    have hc2 : (2 * c) ≠ 0 := by positivity
    have e : 2 * c * (1 / (2 * c) * β j) = β j := by
      rw [← mul_assoc, mul_one_div_cancel hc2, one_mul]
    rwa [e] at h
  have e3 : 2 / Real.sqrt (a j) * a j = 2 * Real.sqrt (a j) := by
    have h := div_mul_cancel₀ (2 : ℝ) hs.ne'
    calc 2 / Real.sqrt (a j) * a j
        = 2 / Real.sqrt (a j) * Real.sqrt (a j) * Real.sqrt (a j) := by rw [mul_assoc, has]
      _ = 2 * Real.sqrt (a j) := by rw [h]
  calc β j * a j ≤ 2 * c * Real.log (1 / a j) * a j :=
        mul_le_mul_of_nonneg_right hβle (ha j).le
    _ ≤ 2 * c * (2 / Real.sqrt (a j)) * a j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (ha j).le
    _ = 2 * c * (2 / Real.sqrt (a j) * a j) := by ring
    _ = 4 * c * Real.sqrt (a j) := by
        rw [e3]
        ring

theorem tendsto_const_mul_sqrt {a : ℕ → ℝ} (c : ℝ) (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => 4 * c * Real.sqrt (a j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => Real.sqrt (a j)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp ha0
  rw [Real.sqrt_zero] at h1
  have h2 := h1.const_mul (4 * c)
  rw [mul_zero] at h2
  exact h2

/-- The window times the spacing tends to zero. -/
theorem tendsto_window_mul_spacing {a β : ℕ → ℝ} {t : ℕ → ℕ} {c : ℝ}
    (ha : ∀ j, 0 < a j) (ha0 : Tendsto a atTop (𝓝 0))
    (hfacts : ∀ᶠ j in atTop,
      (t j : ℝ) ≤ β j ∧ 0 < β j ∧ β j * a j ≤ 4 * c * Real.sqrt (a j)) :
    Tendsto (fun j => (t j : ℝ) * a j) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (Nat.cast_nonneg _) (ha j).le)
    ?_ (tendsto_const_mul_sqrt c ha0)
  filter_upwards [hfacts] with j hj
  exact (mul_le_mul_of_nonneg_right hj.1 (ha j).le).trans hj.2.2

/-- From a level on the torus of the level is as large as the law of the pair asks. -/
theorem eventually_side_of_window {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {β : ℕ → ℝ} {t : ℕ → ℕ} {c : ℝ}
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) (ht : Tendsto t atTop atTop)
    (hfacts : ∀ᶠ j in atTop, (t j : ℝ) ≤ β j ∧ 0 < β j ∧
      β j * twoLoopSpacing ℓ_conf M₁ j ≤ 4 * c * Real.sqrt (twoLoopSpacing ℓ_conf M₁ j)) :
    ∀ᶠ j in atTop, 16 * t j ^ 36 ≤ twoLoopTorusSide M₁ K j := by
  obtain ⟨hapos, haprod, _, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hev := (tendsto_order.1 (tendsto_const_mul_sqrt c ha0)).2 (ℓ_conf / 8) (by positivity)
  filter_upwards [hfacts, hev, hβ, ht.eventually_ge_atTop 1] with j hj hsm h2 h3
  have ht1 : (1 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h3
  have hpow : (t j : ℝ) ^ 36 ≤ β j :=
    (pow_le_pow_right₀ ht1 (by norm_num : 36 ≤ 300)).trans h2
  have hβa : β j * twoLoopSpacing ℓ_conf M₁ j ≤ ℓ_conf / 8 := hj.2.2.trans hsm.le
  have hD := haprod j
  have h16 : 16 * β j * twoLoopSpacing ℓ_conf M₁ j ≤
      2 * (dyadicConfBase M₁ j : ℝ) * twoLoopSpacing ℓ_conf M₁ j := by
    have e1 : 16 * β j * twoLoopSpacing ℓ_conf M₁ j =
        16 * (β j * twoLoopSpacing ℓ_conf M₁ j) := by ring
    have e2 : 2 * (dyadicConfBase M₁ j : ℝ) * twoLoopSpacing ℓ_conf M₁ j = 2 * ℓ_conf := by
      rw [mul_assoc, hD]
    rw [e1, e2]
    linarith
  have h := le_of_mul_le_mul_right h16 (hapos j)
  have hreal : (16 : ℝ) * (t j : ℝ) ^ 36 ≤ 2 * (dyadicConfBase M₁ j : ℝ) := by linarith
  have hnat : 16 * t j ^ 36 ≤ 2 * dyadicConfBase M₁ j := by exact_mod_cast hreal
  have h1 : dyadicConfBase M₁ j ≤ 2 ^ K j * dyadicConfBase M₁ j :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  exact hnat.trans (Nat.mul_le_mul_left 2 h1)

/-! ## One level of SU(2) -/

/-- ONE LEVEL OF SU(2). On a torus of the side `M`, at the spacing `a`, the coupling `β` and the
scale `4⁻¹ a⁻⁴`: if the law of the pair holds at the window `t` with the error `η₁`, and the
cells of the pair `x` are in the window, then the site two-point function of the rescaled cube
field at `x` is within the stated bound of the model at the true distance `ρ` of the pair, and
`log (1 / ρ) / β` is within `δ'` of `1 / c_1`. -/
theorem su2_level_estimate (F_sc : FaithfulGaugeCarrier G₂ 2) (hplaq : F_sc.wilsonPlaq = χ)
    {M t : ℕ} [NeZero M] {a β Z ρ L c₁ cA η₁ θ δ' : ℝ} {x : SpacetimeN 2}
    (hZ : Z = 4⁻¹ * a⁻¹ ^ 4) (ha : 0 < a) (hρ : 0 < ρ)
    (hρ2 : ρ ^ 2 = euclidNormSq4 (x 0 - x 1))
    (hc₁ : 0 < c₁) (hL : 0 ≤ L) (hcA : 0 ≤ cA) (hrel : cA * c₁ ^ 2 = L / 16)
    (ht : 13 ≤ t) (hβ3 : (t : ℝ) ^ 3 ≤ β)
    (hlaw : ∀ (z : Site4D (cube4 M)) {y : SiteZ4}, t ≤ infNormZ4 y → infNormZ4 y + 1 ≤ 8 * t →
      |normSq y ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z y)) - L| ≤ η₁)
    (hw1 : t ≤ infNormZ4 (cellGap a x)) (hw2 : infNormZ4 (cellGap a x) + 1 ≤ 8 * t)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθ : 12 / θ < (t : ℝ))
    (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1 / c₁) (hδ : 256 / δ' < (t : ℝ))
    (hAF : |Real.log (1 / a) / β - 1 / c₁| < δ' / 2) :
    ρ ^ 8 * Real.log (1 / ρ) ^ 2 *
        |siteCorr F_sc.wilsonPlaq β (cube4 M) a
            (faithfulRescaledCubeField F_sc Z β (cube4 M)) 2 x - twoPointRadialAF cA ρ| ≤
      (4 / c₁ ^ 2 * (15 * θ * (L + η₁) + η₁) + L * (3 / c₁ * δ')) / 16 +
        cA / (1 + Real.log (1 / ρ) ^ 2) ∧
    |Real.log (1 / ρ) / β - 1 / c₁| ≤ δ' := by
  have htR : (13 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
  have hNt : (t : ℝ) ≤ (infNormZ4 (cellGap a x) : ℝ) := by exact_mod_cast hw1
  have hN8 : (infNormZ4 (cellGap a x) : ℝ) ≤ 8 * (t : ℝ) := by
    have h : infNormZ4 (cellGap a x) ≤ 8 * t := by omega
    exact_mod_cast h
  have hN13 : (13 : ℝ) ≤ (infNormZ4 (cellGap a x) : ℝ) := htR.trans hNt
  have hβpos : 0 < β := lt_of_lt_of_le (pow_pos htpos 3) hβ3
  have hQn := sq_infNorm_le_normSq (cellGap a x)
  have hnear := normSq_cellGap_near (a := a) x
  have hQ'eq : (ρ / a) ^ 2 = euclidNormSq4 (x 0 - x 1) / a ^ 2 := by rw [div_pow, hρ2]
  rw [← hQ'eq] at hnear
  have hNN : 13 * (infNormZ4 (cellGap a x) : ℝ) ≤ (infNormZ4 (cellGap a x) : ℝ) ^ 2 := by
    nlinarith only [hN13, sq_nonneg ((infNormZ4 (cellGap a x) : ℝ) - 13)]
  have hnear' := abs_le.mp hnear
  have hQnpos : 0 < normSq (cellGap a x) := by linarith only [hQn, hNN, hN13]
  have hratioQ : |(ρ / a) ^ 2 / normSq (cellGap a x) - 1| ≤ θ :=
    ratio_normSq_near (by linarith only [hN13]) hQn hnear (lt_of_lt_of_le hθ hNt) hθ0
  have hQlo : 1 ≤ (ρ / a) ^ 2 := by linarith only [hQn, hnear'.2, hNN, hN13]
  have hN2 : (infNormZ4 (cellGap a x) : ℝ) ^ 2 ≤ 64 * (t : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (infNormZ4 (cellGap a x))) hN8 2
    have e : (8 * (t : ℝ)) ^ 2 = 64 * (t : ℝ) ^ 2 := by ring
    rwa [e] at h
  have ht2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [htR, sq_nonneg ((t : ℝ) - 1)]
  have hQhi : (ρ / a) ^ 2 ≤ 512 * (t : ℝ) ^ 2 := by
    linarith only [hnear'.1, normSq_le (cellGap a x), hN2, hN8, ht2, htR]
  have hrat := log_ratio_at_distance ha hρ hδ0 htpos hβ3 hδ hQlo hQhi hAF
  refine ⟨?_, hrat⟩
  rw [siteCorr_two_eq_cov, hplaq, idxSite_one_eq, hZ]
  exact level_estimate ha hβpos hρ hQnpos hc₁ hL hcA hrel (hlaw _ hw1 hw2) hθ1 hratioQ hrat hδ1

/-! ## The carry, and the clause from it -/

/-- THE CARRY of the two-point function of the rescaled cube field along a schedule. There are
window sizes `t j`, monotone and unbounded, with `(t j)³⁰⁰ ≤ β j` from a level on, and errors
`η j → 0`, such that from a level on: if the cells of the two points of a pair are between `t j`
and `8 t j - 1` apart at the level `j`, then at all but finitely many levels `m` the two-point
function of the pair at the level `m` is within `η j` times the size of its value at the level
`j` of that value. -/
def TwoPointCarry {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (η : ℕ → ℝ), Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      |torusPair F ℓ_conf M₁ K β_sc m x - torusPair F ℓ_conf M₁ K β_sc j x| ≤
        η j * |torusPair F ℓ_conf M₁ K β_sc j x|

/-- THE CLAUSE FROM THE CARRY. For SU(2) in the fundamental representation, along couplings
with the one-loop relation `log (1 / a m) / β m → 1 / c_1`, `c_1 = (11 / (24 π²)) · 4`: the
carry gives the two-point clause of `CoverSpanningCutSetLayer2AHyp` (written here with its two
`let`s carried out), with its weight `r⁸ log² (1 / r)`, its model `twoPointRadialAF` and its
constant `cAFCube 2 4 3`, for every `aSeq` and every `s₁`. -/
theorem su2_two_point_clause_of_carry
    (L_sc : IsCompactConnectedSimpleLieGroup G₂) (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4) (hdim : simpleLieDim L_sc = 3)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (hcarry : TwoPointCarry F_sc ℓ_conf M₁ K β_sc) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G₂ F_sc.wilsonPlaq (aSeq m) (β_sc m)
              (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x -
            twoPointRadialAF (cAFCube 2 F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  intro ε hε
  obtain ⟨t, η, htmono, httop, hβt, hηzero, hcar⟩ := hcarry
  obtain ⟨hapos, _, hahalf, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = 11 / (24 * π ^ 2) * 4 := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by
    rw [hc₁def]
    positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 1 / (16 * π ^ 4) := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLdef]
    positivity
  obtain ⟨cA, hcAdef⟩ : ∃ cA : ℝ, cA = cAFCube 2 4 3 := ⟨_, rfl⟩
  have hcA : 0 ≤ cA := by
    rw [hcAdef, cAFCube_su2_value]
    norm_num
  have hrel : cA * c₁ ^ 2 = L / 16 := by
    rw [hcAdef, hc₁def, hLdef, cAFCube_su2]
    norm_num
  rw [← hc₁def] at hAF
  -- the thresholds
  obtain ⟨E₀, hE₀def⟩ : ∃ E₀ : ℝ, E₀ = ε / 4096 := ⟨_, rfl⟩
  have hE₀ : 0 < E₀ := by
    rw [hE₀def]
    positivity
  obtain ⟨η₁, hη₁def⟩ : ∃ η₁ : ℝ, η₁ = min 1 (E₀ * c₁ ^ 2 / 2) := ⟨_, rfl⟩
  have hη₁ : 0 < η₁ := by
    rw [hη₁def]
    exact lt_min one_pos (by positivity)
  have hη₁1 : η₁ ≤ 1 := by
    rw [hη₁def]
    exact min_le_left _ _
  have hη₁2 : η₁ ≤ E₀ * c₁ ^ 2 / 2 := by
    rw [hη₁def]
    exact min_le_right _ _
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min 1 (E₀ * c₁ ^ 2 / (30 * (L + 1))) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθdef]
    exact lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    exact min_le_left _ _
  have hθ2 : θ ≤ E₀ * c₁ ^ 2 / (30 * (L + 1)) := by
    rw [hθdef]
    exact min_le_right _ _
  have hη₂ : 15 * θ * (L + η₁) + η₁ ≤ E₀ * c₁ ^ 2 :=
    eta_two_le hL.le hθ0.le hη₁1 hη₁2 hθ2
  obtain ⟨δ', hδdef⟩ : ∃ δ' : ℝ, δ' = min (1 / (2 * c₁)) (E₀ * c₁ / L) := ⟨_, rfl⟩
  have h2c : (0 : ℝ) < 1 / (2 * c₁) := by positivity
  have hδ0 : 0 < δ' := by
    rw [hδdef]
    exact lt_min h2c (by positivity)
  have hδ1 : δ' ≤ 1 / (2 * c₁) := by
    rw [hδdef]
    exact min_le_left _ _
  have hδ2 : δ' ≤ E₀ * c₁ / L := by
    rw [hδdef]
    exact min_le_right _ _
  have hδc : δ' ≤ 1 / c₁ :=
    hδ1.trans (one_div_le_one_div_of_le hc₁ (by linarith only [hc₁]))
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max 1 (2 * cA / E₀) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact le_max_left _ _
  have hB2 : 2 * cA / E₀ ≤ B := by
    rw [hBdef]
    exact le_max_right _ _
  have hcA1 : (0 : ℝ) < 1 + cA := by linarith only [hcA]
  obtain ⟨ηs, hηsdef⟩ : ∃ ηs : ℝ, ηs = min 1 (E₀ / (1 + cA)) := ⟨_, rfl⟩
  have hηs0 : 0 < ηs := by
    rw [hηsdef]
    exact lt_min one_pos (div_pos hE₀ hcA1)
  have hηs1 : ηs ≤ 1 := by
    rw [hηsdef]
    exact min_le_left _ _
  have hηs2 : ηs * (1 + cA) ≤ E₀ := by
    have h : ηs ≤ E₀ / (1 + cA) := by
      rw [hηsdef]
      exact min_le_right _ _
    exact (le_div_iff₀ hcA1).mp h
  obtain ⟨T₀, hT₀⟩ := su2_cube_pair_law hη₁
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (max (12 / θ) (max (256 / δ') (2 * c₁ * B)))
  have hT1a : 12 / θ < (T₁ : ℝ) := (le_max_left _ _).trans_lt hT₁
  have hT1b : 256 / δ' < (T₁ : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT₁
  have hT1c : 2 * c₁ * B < (T₁ : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT₁
  -- the levels
  have hfacts := eventually_coupling_spacing hc₁ hapos hAF hβt httop
  have hta := tendsto_window_mul_spacing hapos ha0 hfacts
  have hside := eventually_side_of_window K hℓ hβt httop hfacts
  have hAF' := (Metric.tendsto_nhds.mp hAF) (δ' / 2) (half_pos hδ0)
  have hηev := (tendsto_order.1 hηzero).2 ηs hηs0
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((httop.eventually_ge_atTop (max T₀ (max 13 T₁))).and
      (hβt.and (hside.and (hAF'.and (hηev.and (hcar.and (eventually_ge_atTop 1)))))))
  have hr₀ : 0 < min (1 / 4) (twoLoopSpacing ℓ_conf M₁ J) := lt_min (by norm_num) (hapos J)
  refine ⟨_, hr₀, ?_⟩
  intro r hr hrr₀ δ hδ h4δ
  have hr4 : r ≤ 1 / 4 := hrr₀.trans (min_le_left _ _)
  have hrJ : r < 2 * twoLoopSpacing ℓ_conf M₁ J := by
    have h := hrr₀.trans (min_le_right _ _)
    linarith only [h, hapos J]
  obtain ⟨j, hJj, hlow, hup⟩ := exists_level hapos hahalf htmono hta ha0 J hr hrJ
  obtain ⟨htj, hβj, hsidej, hAFj, hηj, hcarj, hj1⟩ := hJ j hJj
  have hT0j : T₀ ≤ t j := (le_max_left _ _).trans htj
  have h13j : 13 ≤ t j := ((le_max_left _ _).trans (le_max_right _ _)).trans htj
  have hT1j : T₁ ≤ t j := ((le_max_right _ _).trans (le_max_right _ _)).trans htj
  have hT1R : (T₁ : ℝ) ≤ (t j : ℝ) := by exact_mod_cast hT1j
  have h13R : (13 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h13j
  have htpos : (0 : ℝ) < (t j : ℝ) := by linarith only [h13R]
  have hβ3 : (t j : ℝ) ^ 3 ≤ β_sc j :=
    (pow_le_pow_right₀ (by linarith only [h13R]) (by norm_num : 3 ≤ 300)).trans hβj
  have hβ1 : (t j : ℝ) ≤ β_sc j :=
    (le_self_pow₀ (by linarith only [h13R]) (by norm_num : (3 : ℕ) ≠ 0)).trans hβ3
  have hβpos : 0 < β_sc j := lt_of_lt_of_le htpos hβ1
  rw [Real.dist_eq] at hAFj
  filter_upwards [hcarj] with m hm
  intro hsm x hx0 hx1
  -- the pair at the level `j`
  have hsand := pairWindow_dist_sandwich hr hδ h4δ hx0 hx1
  have hρpos : 0 < euclidNorm4 (x 0 - x 1) := by linarith only [hsand.1, hr]
  have hρ2 : euclidNorm4 (x 0 - x 1) ^ 2 = euclidNormSq4 (x 0 - x 1) :=
    Real.sq_sqrt (euclidNormSq4_nonneg _)
  have hwin := cellGap_window (hapos j) hδ h4δ (by omega : 4 ≤ t j) hlow hup hx0 hx1
  obtain ⟨hlev1, hratio⟩ := su2_level_estimate F_sc hplaq
    (M := twoLoopTorusSide M₁ K j) (t := t j) (a := twoLoopSpacing ℓ_conf M₁ j)
    (β := β_sc j) (Z := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) j)
    (η₁ := η₁) (x := x)
    (by
      change F_sc.c_R⁻¹ * (twoLoopSpacing ℓ_conf M₁ j)⁻¹ ^ 4 =
        4⁻¹ * (twoLoopSpacing ℓ_conf M₁ j)⁻¹ ^ 4
      rw [hcR])
    (hapos j) hρpos hρ2 hc₁ hL.le hcA hrel h13j hβ3
    (fun z _ hy1 hy2 => by
      have h := hT₀ (M := twoLoopTorusSide M₁ K j) (m := 2 ^ K j * dyadicConfBase M₁ j) rfl
        (two_le_half_side K hj1) hT0j hsidej hβj z hy1 hy2
      rw [← hLdef] at h
      exact h)
    hwin.1 hwin.2 hθ0 hθ1 (hT1a.trans_le hT1R) hδ0 hδc (hT1b.trans_le hT1R) hAFj
  have hℓB := log_ge_of_ratio hc₁ hβpos hβ1 htpos hratio hδ1 (hT1c.trans_le hT1R)
  have hlevE : euclidNorm4 (x 0 - x 1) ^ 8 * Real.log (1 / euclidNorm4 (x 0 - x 1)) ^ 2 *
      |torusPair F_sc ℓ_conf M₁ K β_sc j x -
        twoPointRadialAF cA (euclidNorm4 (x 0 - x 1))| ≤ E₀ :=
    hlev1.trans (level_total hc₁ hL hE₀ hη₂ hδ2 (hB2.trans hℓB) (hB1.trans hℓB))
  -- the clause at the level `m`
  have hW := iterCoarse_eq_siteCorr_torus F_sc (M₁ := M₁) K (aSeq m) (β_sc m)
    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (twoLoopSpacing ℓ_conf M₁ m)
    hsm x
  have hc : cAFCube 2 F_sc.c_R (simpleLieDim L_sc) = cA := by rw [hcR, hdim, hcAdef]
  rw [hW, hc]
  have hfin := carry_combine (wr := r ^ 8 * Real.log (1 / r) ^ 2)
    (wρ := euclidNorm4 (x 0 - x 1) ^ 8 * Real.log (1 / euclidNorm4 (x 0 - x 1)) ^ 2)
    (Sm := torusPair F_sc ℓ_conf M₁ K β_sc m x) (Sj := torusPair F_sc ℓ_conf M₁ K β_sc j x)
    (mdl := twoPointRadialAF cA (euclidNorm4 (x 0 - x 1))) (by positivity)
    (clause_weight_le hr hr4 hsand.1 hsand.2) hE₀.le hηj.le hηs1 hηs0.le hηs2
    (hm x hwin.1 hwin.2) hlevE (weight_mul_model_le hcA hρpos)
  exact hfin.trans_eq (by
    rw [hE₀def]
    ring)

/-! ## The second input of the end theorem with the carry in the place of its two-point clause -/

/-- The bundle `CoverSpanningCutSetLayer2AHyp` with the carry `TwoPointCarry` in the place of
its two-point clause. The three other clauses are those of `CoverSpanningCutSetLayer2AHyp`. -/
def CoverTwoPointCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧ 0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    TwoPointCarry F_sc ℓ_conf M₁ K β_sc ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- THE SECOND INPUT FROM THE CARRY, SU(2). Along couplings with the one-loop relation, the
bundle with the carry gives `CoverSpanningCutSetLayer2AHyp` for SU(2) in the fundamental
representation. -/
theorem su2_coverSpanningCutSetLayer2AHyp_of_carry
    (L_sc : IsCompactConnectedSimpleLieGroup G₂) (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4) (hdim : simpleLieDim L_sc = 3)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : CoverTwoPointCarryLayer2AHyp F_sc ℓ_conf M₁ K β_sc) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, T₀, δ4, hC₀, hM, huv, huv1, hε₀, hδ4, hmgf, hmid, hcarry,
    hUrs⟩ := h
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, fun _ _ => 0, 0, T₀, δ4, hC₀, hM, huv, huv1, hε₀, hδ4, hmgf,
    hmid, su2_two_point_clause_of_carry L_sc F_sc hplaq hcR hdim hℓ K hAF hcarry
      (fun _ _ => 0) 0, hUrs⟩

/-- The one-loop relation of the spacing and the coupling along a two-loop schedule. -/
theorem one_loop_relation_twoLoop {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) /
      faithfulTwoLoopBetaSchedule F β_cross δβ m) atTop
      (𝓝 ((11 / (24 * π ^ 2))⁻¹ / F.c_R)) := by
  have h0 := (faithfulTwoLoopBetaSchedule_subseq_asymptotics F hℓ
    (Nat.pos_of_ne_zero (NeZero.ne M₁)) hβc hδ_lo hδ_zero strictMono_id).2.2.2.2
  have hp : (11 / (24 * π ^ 2) : ℝ) ≠ 0 := by positivity
  refine ((h0.inv₀ hp).div_const F.c_R).congr fun k => ?_
  change (faithfulTwoLoopBetaSchedule F β_cross δβ k / F.c_R /
      Real.log (1 / twoLoopSpacing ℓ_conf M₁ k))⁻¹ / F.c_R =
    Real.log (1 / twoLoopSpacing ℓ_conf M₁ k) / faithfulTwoLoopBetaSchedule F β_cross δβ k
  rw [inv_div, div_div_eq_mul_div, div_right_comm, mul_div_assoc, div_self F.hc_R_pos.ne',
    mul_one]

/-- THE SECOND INPUT FROM THE CARRY ALONG A TWO-LOOP SCHEDULE, SU(2). Along every two-loop
schedule with `δβ → 0` the bundle with the carry gives `CoverSpanningCutSetLayer2AHyp` for
SU(2) in the fundamental representation. -/
theorem su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup G₂) (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4) (hdim : simpleLieDim L_sc = 3)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverTwoPointCarryLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have h1 := one_loop_relation_twoLoop F_sc hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have e : (11 / (24 * π ^ 2))⁻¹ / F_sc.c_R = 1 / (11 / (24 * π ^ 2) * 4) := by
    rw [hcR, one_div, mul_inv]
    exact div_eq_mul_inv _ _
  rw [e] at h1
  exact su2_coverSpanningCutSetLayer2AHyp_of_carry L_sc F_sc hplaq hcR hdim hℓ K h1 h

end

end Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
