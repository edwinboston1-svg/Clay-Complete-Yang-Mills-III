/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D

/-!
# The carry of the two-point function of SU(2) over any fixed number of rungs, within the reach
of its law

Namespace
`Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The site two-point function `torusPair` of the rescaled cube field of Wilson's SU(2) law at the
levels of a schedule (root 2391), the gap of the cells `cellGap` of a pair of points, the law of
the pair at the scale of the lattice `su2_cube_pair_law` (root 2354), and the spacings
`twoLoopSpacing` and tori `twoLoopTorusSide` of the levels.

## What it proves

* `floor_two_mul_bounds`, `cellIdx_half_bounds`, `cellGap_half_bounds`,
  `infNormZ4_cellGap_half_ge`, `infNormZ4_cellGap_mono`: when the spacing is halved the gap of
  the cells of a pair is the double of the gap up to one in each coordinate, and its largest
  coordinate does not fall; along spacings that halve it does not fall from a level to a later
  level.
* `gap_ratio_near`, `scaled_identity`: for a pair whose cells are at least `13` and more than
  `12 / θ` apart, the squared distance of the pair in spacings is within `θ` of the squared norm
  of the gap in ratio; the expression of the law at the squared distance `D` of the pair,
  `D⁴ c² β² S`, in which the spacing has dropped out.
* `two_levels_close`: if `D⁴ c² b² S` is within `η` of `L > 0` at two levels whose couplings
  have squares with a ratio within `κ` of one, with `η ≤ ε L / 16`, `κ ≤ ε / 8`, `ε ≤ 1`, then
  `|S₂ - S₁| ≤ ε |S₁|`.
* `carry_over_rungs_of_law`: THE CARRY OVER `k` RUNGS FROM THE LAW, for functions alone. For
  functions `S m` of a pair of points, spacings that halve, couplings positive from a level on
  with `β j / β (j + k) → 1`, and a law of the pair with the constant `Lc > 0` at the pairs of
  a level that a predicate `R` admits and whose cells are far enough apart: for every `ε > 0`
  there is `T₁` such that from a level `j` on, at every pair whose cells at the level `j` are at
  least `T₁` apart and which `R` admits at the levels `j` and `j + k`,
  `|S (j + k) x - S j x| ≤ ε |S j x|`.
* `tendsto_log_inv_spacing`, `spacing_add`, `log_inv_spacing_add`, `eventually_coupling_pos`,
  `tendsto_coupling_ratio`: along spacings that halve and tend to zero and couplings with
  `log (1 / a j) / β j → 1 / c_1`, `c_1 > 0`: the couplings are positive from a level on, and
  for every fixed `k`, `β j / β (j + k) → 1`.
* `PairInReach ℓ M₁ K β j x`, THE REACH OF THE LAW at the level `j`: the cells of the pair are
  `n` apart with `|n| ^ 300 ≤ β j` and `16 |n| ^ 36` at most the side of the torus of the
  level, `|n|` the largest coordinate of `n`.
* `su2_law_within_reach`: for every `ε > 0` there is `T₀` such that from the level `1` on, at
  every pair within the reach whose cells are at least `T₀` apart, the two-point function of the
  cube field of Wilson's SU(2) law obeys the law of the pair with the constant `1 / (16 π⁴)`
  within `ε`. It is `su2_cube_pair_law` at the window `t = |n|`.
* `su2_carry_over_rungs_within_reach`: THE CARRY OF SU(2) OVER `k` RUNGS, WITHIN THE REACH OF
  THE LAW. For SU(2) in the fundamental representation, along couplings positive from a level
  on with `β j / β (j + k) → 1`: for every `ε > 0` there is `T₁` such that from a level `j` on,
  at every pair whose cells at the level `j` are at least `T₁` apart and which is within the
  reach at the levels `j` and `j + k`,
  `|torusPair (j + k) x - torusPair j x| ≤ ε |torusPair j x|`. No hypothesis is asked of
  Wilson's law.
* `su2_carry_over_rungs_within_reach_of_one_loop`: the same along couplings with the relation
  of one loop, `log (1 / a_j) / β j → 1 / c_1`, `c_1 = (11 / (24 π²)) 4`, and no other
  hypothesis on the couplings.

## The row

The carry `TwoPointCarry` of root 2391 compares the two-point function of a pair at a level `j`
with its value at ALL later levels. Here the comparison with the level `k` rungs later is a
theorem, for every fixed `k`, at the pairs that the law of the lattice scale reaches at both
levels: the law reads `D⁴ c² β² S` at both levels against one constant, with `D` the squared
distance of the pair, which no level moves, so the two values differ by the ratio of the squares
of the two couplings, which tends to one. The pairs of the window of a level `j` are within the
reach at the level `j + k` for as long as `(2 ^ k 8 t j) ^ 300 ≤ β (j + k)` and the torus
admits them: a number of rungs that grows without bound with the level, at windows that grow
slowly. The hypothesis `TwoPointCarry` asks the comparison at the levels beyond that reach.

## The constant at the values the hypotheses force

For `ε ≤ 1` the proof takes the law within `η = ε Lc / 64`, the geometry within
`θ = ε / 1024` (cells more than `12288 / ε` apart) and the ratio of the squares of the couplings
within `ε / 8`: then `15 θ (Lc + η) + η ≤ 1999 ε Lc / 65536`, below `ε Lc / 16`. Along the
schedule of two loops of SU(2) the coupling rises by about `0.1288` a rung at couplings of the
order of the level, so the ratio of the squares at `k` rungs is within `ε / 8` from the levels
where `0.26 k ≤ (ε / 8) β j` on.

## The controls

With `k = 0` the statement is empty of content: the two levels are one. The reach is needed at
the later level: at a pair beyond it the law of root 2354 is silent, and the statement is not
made there. The ratio `β j / β (j + k) → 1` holds for a fixed `k` and fails along `k` that grow
with the level in proportion to it: the comparison over all later levels is not obtained by
letting `k` grow here.

## The field it works towards

The hypothesis `TwoPointCarry` of the two-point clause (roots 2391, 2408 and 2418), for SU(2):
its comparison of a level with the level `k` rungs later is a theorem within the reach of the
law, for every `k`. What the hypothesis still asks is the comparison beyond the reach.
-/

set_option autoImplicit false

namespace Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D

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
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le sq_infNorm_le_normSq)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (su2_cube_pair_law)
open Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D
  (clause_form_bound tail_le)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
open Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D (pairWindow_dist_sandwich)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (natAbs_le_infNorm)
open Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
open scoped Real

noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## The gap of the cells at a finer level -/

/-- The floor of a doubled real number is the double of its floor, or one more. -/
theorem floor_two_mul_bounds (y : ℝ) : 2 * ⌊y⌋ ≤ ⌊2 * y⌋ ∧ ⌊2 * y⌋ ≤ 2 * ⌊y⌋ + 1 := by
  constructor
  · rw [Int.le_floor]
    push_cast
    have h := Int.floor_le y
    linarith only [h]
  · have h : ⌊2 * y⌋ < 2 * ⌊y⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      have h := Int.lt_floor_add_one y
      linarith only [h]
    omega

/-- The cell index at the halved spacing is the double of the cell index, or one more. -/
theorem cellIdx_half_bounds (a : ℝ) (x : SpacetimeN 2) (i : Fin 2) (μ : Fin 4) :
    2 * cellIdx a 2 x i μ ≤ cellIdx (a / 2) 2 x i μ ∧
      cellIdx (a / 2) 2 x i μ ≤ 2 * cellIdx a 2 x i μ + 1 := by
  have e : x i μ / (a / 2) = 2 * (x i μ / a) := by
    rw [div_div_eq_mul_div]
    ring
  change 2 * ⌊x i μ / a⌋ ≤ ⌊x i μ / (a / 2)⌋ ∧ ⌊x i μ / (a / 2)⌋ ≤ 2 * ⌊x i μ / a⌋ + 1
  rw [e]
  exact floor_two_mul_bounds _

/-- The gap of the cells at the halved spacing is the double of the gap, up to one. -/
theorem cellGap_half_bounds (a : ℝ) (x : SpacetimeN 2) (μ : Fin 4) :
    2 * cellGap a x μ - 1 ≤ cellGap (a / 2) x μ ∧
      cellGap (a / 2) x μ ≤ 2 * cellGap a x μ + 1 := by
  have h1 := cellIdx_half_bounds a x 1 μ
  have h0 := cellIdx_half_bounds a x 0 μ
  change 2 * (cellIdx a 2 x 1 μ - cellIdx a 2 x 0 μ) - 1 ≤
      cellIdx (a / 2) 2 x 1 μ - cellIdx (a / 2) 2 x 0 μ ∧
    cellIdx (a / 2) 2 x 1 μ - cellIdx (a / 2) 2 x 0 μ ≤
      2 * (cellIdx a 2 x 1 μ - cellIdx a 2 x 0 μ) + 1
  omega

/-- The largest coordinate of the gap of the cells does not fall when the spacing is halved. -/
theorem infNormZ4_cellGap_half_ge (a : ℝ) (x : SpacetimeN 2) :
    infNormZ4 (cellGap a x) ≤ infNormZ4 (cellGap (a / 2) x) := by
  change (Finset.univ.sup fun μ : Fin 4 => (cellGap a x μ).natAbs) ≤
    infNormZ4 (cellGap (a / 2) x)
  refine Finset.sup_le fun μ _ => ?_
  have hb := cellGap_half_bounds a x μ
  have h1 : (cellGap a x μ).natAbs ≤ (cellGap (a / 2) x μ).natAbs := by omega
  exact h1.trans (natAbs_le_infNorm (cellGap (a / 2) x) μ)

/-- Along spacings that halve, the largest coordinate of the gap of the cells of a pair does
not fall from a level to a later level. -/
theorem infNormZ4_cellGap_mono {a : ℕ → ℝ} (hhalf : ∀ j, a (j + 1) = a j / 2)
    (x : SpacetimeN 2) (j k : ℕ) :
    infNormZ4 (cellGap (a j) x) ≤ infNormZ4 (cellGap (a (j + k)) x) := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have e : a (j + (k + 1)) = a (j + k) / 2 := hhalf (j + k)
    rw [e]
    exact ih.trans (infNormZ4_cellGap_half_ge (a (j + k)) x)

/-! ## The geometry of a pair at one level -/

/-- For a pair whose cells are at least `13` apart in the largest coordinate, and more than
`12 / θ` apart: the squared norm of the gap is positive and the squared distance of the pair,
in spacings, is within `θ` of it in ratio. -/
theorem gap_ratio_near {a θ : ℝ} {x : SpacetimeN 2} (hθ0 : 0 < θ)
    (h13 : 13 ≤ infNormZ4 (cellGap a x))
    (hθ : 12 / θ < (infNormZ4 (cellGap a x) : ℝ)) :
    0 < normSq (cellGap a x) ∧
      |euclidNormSq4 (x 0 - x 1) / a ^ 2 / normSq (cellGap a x) - 1| ≤ θ := by
  have hN13 : (13 : ℝ) ≤ (infNormZ4 (cellGap a x) : ℝ) := by exact_mod_cast h13
  have hQn := sq_infNorm_le_normSq (cellGap a x)
  have hnear := normSq_cellGap_near (a := a) x
  have hpos : 0 < normSq (cellGap a x) :=
    lt_of_lt_of_le (pow_pos (by linarith only [hN13]) 2) hQn
  exact ⟨hpos, ratio_normSq_near (by linarith only [hN13]) hQn hnear hθ hθ0⟩

/-- The expression of the law at one level, at the squared distance `D` of the pair: the
spacing drops out. -/
theorem scaled_identity {D a Q b c S : ℝ} (ha : a ≠ 0) (hQ : Q ≠ 0) :
    D ^ 4 * (c ^ 2 * (b ^ 2 * S)) =
      (D / a ^ 2 / Q) ^ 4 * (Q ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S))) := by
  have h1 : (D / a ^ 2 / Q) ^ 4 * Q ^ 4 = (D / a ^ 2) ^ 4 := by
    rw [← mul_pow, div_mul_cancel₀ _ hQ]
  have h2 : (D / a ^ 2) ^ 4 * (c * a ^ 4) ^ 2 = D ^ 4 * c ^ 2 := by
    have h : (D / a ^ 2) ^ 4 * (c * a ^ 4) ^ 2 = (D / a ^ 2 * a ^ 2) ^ 4 * c ^ 2 := by ring
    rw [h, div_mul_cancel₀ _ (pow_ne_zero 2 ha)]
  calc D ^ 4 * (c ^ 2 * (b ^ 2 * S)) = D ^ 4 * c ^ 2 * (b ^ 2 * S) := by ring
    _ = (D / a ^ 2) ^ 4 * (c * a ^ 4) ^ 2 * (b ^ 2 * S) := by rw [h2]
    _ = (D / a ^ 2 / Q) ^ 4 * Q ^ 4 * (c * a ^ 4) ^ 2 * (b ^ 2 * S) := by rw [h1]
    _ = (D / a ^ 2 / Q) ^ 4 * (Q ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S))) := by ring

/-! ## Two levels with one law -/

/-- TWO VALUES WITH ONE LAW. If `D⁴ c² b² S` is within `η` of `L > 0` at two levels, with
positive couplings `b₁`, `b₂` whose squares have a ratio within `κ` of one, then for
`η ≤ ε L / 16` and `κ ≤ ε / 8`, `ε ≤ 1`, the second value is within `ε` times the size of the
first of the first. -/
theorem two_levels_close {D c b₁ b₂ S₁ S₂ L η κ ε : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hL : 0 < L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : |D ^ 4 * (c ^ 2 * (b₁ ^ 2 * S₁)) - L| ≤ η)
    (h2 : |D ^ 4 * (c ^ 2 * (b₂ ^ 2 * S₂)) - L| ≤ η)
    (hκ : |b₁ ^ 2 / b₂ ^ 2 - 1| ≤ κ) (hη : η ≤ ε * L / 16) (hκε : κ ≤ ε / 8) :
    |S₂ - S₁| ≤ ε * |S₁| := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = D ^ 4 * c ^ 2 * b₁ ^ 2 := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hA]
    positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = b₁ ^ 2 / b₂ ^ 2 := ⟨_, rfl⟩
  rw [← hq] at hκ
  obtain ⟨v₁, hv₁⟩ : ∃ v : ℝ, v = D ^ 4 * (c ^ 2 * (b₁ ^ 2 * S₁)) := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v : ℝ, v = D ^ 4 * (c ^ 2 * (b₂ ^ 2 * S₂)) := ⟨_, rfl⟩
  rw [← hv₁] at h1
  rw [← hv₂] at h2
  have e1 : A * S₁ = v₁ := by
    rw [hA, hv₁]
    ring
  have e2 : A * S₂ = q * v₂ := by
    rw [hA, hq, hv₂, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hb₂.ne')]
    ring
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hκ' := abs_le.mp hκ
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h1
  have hεL : 0 < ε * L := mul_pos hε0 hL
  have hηL : η ≤ L / 16 := by
    have h := mul_le_mul_of_nonneg_right hε1 hL.le
    linarith only [h, hη]
  have hκ1 : κ ≤ 1 / 8 := by linarith only [hκε, hε1]
  have hv₁pos : 0 < v₁ := by linarith only [h1'.1, hηL, hL]
  have hS₁pos : 0 < S₁ := by
    by_contra hneg
    have hle : S₁ ≤ 0 := not_lt.mp hneg
    have h := mul_nonneg hApos.le (neg_nonneg.mpr hle)
    rw [mul_neg, e1] at h
    linarith only [h, hv₁pos]
  have hq0 : 0 ≤ q := by linarith only [hκ'.1, hκ1]
  have hq2 : q ≤ 2 := by linarith only [hκ'.2, hκ1]
  have t1a := mul_le_mul_of_nonneg_left h2'.2 hq0
  have t1b := mul_le_mul_of_nonneg_left h2'.1 hq0
  have t1c := mul_le_mul_of_nonneg_right hq2 hη0
  have t2a := mul_le_mul_of_nonneg_left hκ'.2 hL.le
  have t2b := mul_le_mul_of_nonneg_left hκ'.1 hL.le
  have hεv : ε * (L - η) ≤ ε * v₁ :=
    mul_le_mul_of_nonneg_left (by linarith only [h1'.1]) hε0.le
  have hLκ := mul_le_mul_of_nonneg_left hκε hL.le
  have hεη := mul_le_mul_of_nonneg_left hηL hε0.le
  have hmain : |q * v₂ - v₁| ≤ ε * v₁ := by
    have hsplit : q * v₂ - v₁ = q * (v₂ - L) + L * (q - 1) + (L - v₁) := by ring
    rw [hsplit, abs_le]
    constructor
    · linarith only [t1b, t1c, t2b, h1'.2, hεv, hLκ, hεη, hη, hεL]
    · linarith only [t1a, t1c, t2a, h1'.1, hεv, hLκ, hεη, hη, hεL]
  have e4 : A * |S₂ - S₁| = |q * v₂ - v₁| := by
    rw [← e1, ← e2, ← mul_sub, abs_mul, abs_of_pos hApos]
  have e5 : A * (ε * |S₁|) = ε * v₁ := by
    rw [abs_of_pos hS₁pos, ← e1]
    ring
  have hfin : A * |S₂ - S₁| ≤ A * (ε * |S₁|) := by
    rw [e4, e5]
    exact hmain
  exact le_of_mul_le_mul_left hfin hApos

/-! ## The carry over a fixed number of rungs, for functions alone -/

/-- THE CARRY OVER `k` RUNGS FROM THE LAW, WHERE THE LAW REACHES BOTH RUNGS. For functions `S m`
of a pair of points, spacings that halve, couplings that are positive from a level on with
`β j / β (j + k) → 1`, and a law of the pair with the constant `Lc > 0` and the scale `c > 0`
at every pair of a level that a predicate `R` admits and whose cells are far enough apart: for
every `ε > 0` there is a threshold `T₁` such that from a level `j` on, at every pair whose cells
at the level `j` are at least `T₁` apart and which `R` admits at the levels `j` and `j + k`,
`|S (j + k) x - S j x| ≤ ε |S j x|`. -/
theorem carry_over_rungs_of_law
    {a β : ℕ → ℝ} {S : ℕ → SpacetimeN 2 → ℝ} {R : ℕ → SpacetimeN 2 → Prop} {c Lc : ℝ} (k : ℕ)
    (hc : 0 < c) (hLc : 0 < Lc)
    (ha : ∀ j, 0 < a j) (hhalf : ∀ j, a (j + 1) = a j / 2)
    (hβpos : ∀ᶠ j in atTop, 0 < β j)
    (hratio : Tendsto (fun j => β j / β (j + k)) atTop (𝓝 1))
    (hlaw : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      T₀ ≤ infNormZ4 (cellGap (a j) x) → R j x →
        |normSq (cellGap (a j) x) ^ 4 * (β j ^ 2 * ((c * a j ^ 4) ^ 2 * S j x)) - Lc| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ T₁ : ℕ, ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      T₁ ≤ infNormZ4 (cellGap (a j) x) → R j x → R (j + k) x →
        |S (j + k) x - S j x| ≤ ε * |S j x| := by
  intro ε hε
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by
    rw [hε'def]
    exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by
    rw [hε'def]
    exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by
    rw [hε'def]
    exact min_le_left _ _
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε' * Lc / 64 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ε' / 1024 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθdef]
    positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    linarith only [hε'1]
  have hθlt : θ < 1 := by
    rw [hθdef]
    linarith only [hε'1]
  have hεL : 0 < ε' * Lc := mul_pos hε'0 hLc
  have hsq : 0 ≤ ε' * Lc * (1 - ε') := mul_nonneg hεL.le (sub_nonneg.mpr hε'1)
  have hη' : 15 * θ * (Lc + η) + η ≤ ε' * Lc / 16 := by
    rw [hθdef, hηdef]
    nlinarith only [hεL, hsq]
  obtain ⟨T₀, hT₀⟩ := hlaw η hη0
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt (12 / θ)
  refine ⟨max T₀ (max 13 T₂), ?_⟩
  have hκev : ∀ᶠ j in atTop, |(β j / β (j + k)) ^ 2 - 1| ≤ ε' / 8 := by
    have h2 := hratio.pow 2
    rw [one_pow] at h2
    have h3 := (Metric.tendsto_nhds.mp h2) (ε' / 8) (by positivity)
    filter_upwards [h3] with j hj
    rw [Real.dist_eq] at hj
    exact hj.le
  have hshift := (tendsto_add_atTop_nat k).eventually hT₀
  have hβshift := (tendsto_add_atTop_nat k).eventually hβpos
  filter_upwards [hT₀, hshift, hβpos, hβshift, hκev] with j hj hjk hbj hbjk hκ x hx hRj hRjk
  have hxT₀ : T₀ ≤ infNormZ4 (cellGap (a j) x) := (le_max_left _ _).trans hx
  have hx13 : 13 ≤ infNormZ4 (cellGap (a j) x) :=
    (le_max_of_le_right (le_max_left 13 T₂)).trans hx
  have hxT₂ : T₂ ≤ infNormZ4 (cellGap (a j) x) :=
    (le_max_of_le_right (le_max_right 13 T₂)).trans hx
  have hmono := infNormZ4_cellGap_mono hhalf x j k
  have hθj : 12 / θ < (infNormZ4 (cellGap (a j) x) : ℝ) :=
    lt_of_lt_of_le hT₂ (by exact_mod_cast hxT₂)
  have hθjk : 12 / θ < (infNormZ4 (cellGap (a (j + k)) x) : ℝ) :=
    lt_of_lt_of_le hθj (by exact_mod_cast hmono)
  obtain ⟨hQj, hrj⟩ := gap_ratio_near hθ0 hx13 hθj
  obtain ⟨hQjk, hrjk⟩ := gap_ratio_near hθ0 (hx13.trans hmono) hθjk
  have huj := hj x hxT₀ hRj
  have hujk := hjk x (hxT₀.trans hmono) hRjk
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = euclidNormSq4 (x 0 - x 1) := ⟨_, rfl⟩
  rw [← hDdef] at hrj hrjk
  have haj := ha j
  have hajk := ha (j + k)
  have hD : 0 < D := by
    have h1 := (abs_le.mp hrj).1
    have h2 : 0 < D / a j ^ 2 / normSq (cellGap (a j) x) := by linarith only [h1, hθlt]
    have h3 : 0 < D / a j ^ 2 := by
      by_contra hneg
      have hle : D / a j ^ 2 ≤ 0 := not_lt.mp hneg
      have h4 := div_nonpos_iff.mpr (Or.inr ⟨hle, hQj.le⟩)
      linarith only [h2, h4]
    by_contra hneg
    have hle : D ≤ 0 := not_lt.mp hneg
    have h4 := div_nonpos_iff.mpr (Or.inr ⟨hle, (pow_pos haj 2).le⟩)
    linarith only [h3, h4]
  have hvj : |D ^ 4 * (c ^ 2 * (β j ^ 2 * S j x)) - Lc| ≤ 15 * θ * (Lc + η) + η :=
    scaled_law_bound hLc.le huj hθ1 hrj (scaled_identity haj.ne' hQj.ne')
  have hvjk : |D ^ 4 * (c ^ 2 * (β (j + k) ^ 2 * S (j + k) x)) - Lc| ≤
      15 * θ * (Lc + η) + η :=
    scaled_law_bound hLc.le hujk hθ1 hrjk (scaled_identity hajk.ne' hQjk.ne')
  have hκ' : |β j ^ 2 / β (j + k) ^ 2 - 1| ≤ ε' / 8 := by
    rw [← div_pow]
    exact hκ
  have hfin := two_levels_close hD hc hbj hbjk hLc hε'0 hε'1 hvj hvjk hκ' hη' (le_refl _)
  exact hfin.trans (mul_le_mul_of_nonneg_right hε'ε (abs_nonneg _))

/-! ## The ratio of the couplings of two levels along the relation of one loop -/

/-- The logarithm of the inverse spacing tends to infinity. -/
theorem tendsto_log_inv_spacing {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => Real.log (1 / a j)) atTop atTop := by
  have h1 : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0, Filter.Eventually.of_forall fun j => ha j⟩
  have h2 : Tendsto (fun j => (a j)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp h1
  have h3 := Real.tendsto_log_atTop.comp h2
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, one_div]

/-- The spacing `k` levels on is the spacing over `2 ^ k`. -/
theorem spacing_add {a : ℕ → ℝ} (hhalf : ∀ j, a (j + 1) = a j / 2) (j k : ℕ) :
    a (j + k) = a j / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a (j + (k + 1)) = a (j + k) / 2 := hhalf (j + k)
    rw [e, ih, pow_succ, div_div]

/-- The logarithm of the inverse spacing `k` levels on. -/
theorem log_inv_spacing_add {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hhalf : ∀ j, a (j + 1) = a j / 2) (j k : ℕ) :
    Real.log (1 / a (j + k)) = Real.log (1 / a j) + (k : ℝ) * Real.log 2 := by
  rw [spacing_add hhalf j k, one_div_div,
    Real.log_div (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)) (ha j).ne', Real.log_pow, one_div,
    Real.log_inv]
  ring

/-- Along the relation of one loop the couplings are positive from a level on. -/
theorem eventually_coupling_pos {a β : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (ha : ∀ j, 0 < a j) (ha0 : Tendsto a atTop (𝓝 0))
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c₁))) :
    ∀ᶠ j in atTop, 0 < β j := by
  have hℓ := tendsto_log_inv_spacing ha ha0
  have hpos : (0 : ℝ) < 1 / c₁ := one_div_pos.mpr hc₁
  filter_upwards [hℓ.eventually_gt_atTop 0, (tendsto_order.1 hAF).1 0 hpos] with j hj hq
  by_contra hneg
  have hle : β j ≤ 0 := not_lt.mp hneg
  have h := div_nonpos_iff.mpr (Or.inl ⟨hj.le, hle⟩)
  linarith only [h, hq]

/-- THE RATIO OF THE COUPLINGS OF TWO LEVELS. Along spacings that halve and tend to zero and
couplings with `log (1 / a j) / β j → 1 / c_1`, `c_1 > 0`: for every fixed `k`,
`β j / β (j + k) → 1`. -/
theorem tendsto_coupling_ratio {a β : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (k : ℕ)
    (ha : ∀ j, 0 < a j) (hhalf : ∀ j, a (j + 1) = a j / 2) (ha0 : Tendsto a atTop (𝓝 0))
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c₁))) :
    Tendsto (fun j => β j / β (j + k)) atTop (𝓝 1) := by
  have hℓ := tendsto_log_inv_spacing ha ha0
  have hne : (1 / c₁ : ℝ) ≠ 0 := (one_div_pos.mpr hc₁).ne'
  have T1 : Tendsto (fun j => β j / Real.log (1 / a j)) atTop (𝓝 c₁) := by
    have h := hAF.inv₀ hne
    rw [one_div, inv_inv] at h
    refine h.congr fun j => ?_
    rw [inv_div]
  have T3 : Tendsto (fun j => Real.log (1 / a (j + k)) / β (j + k)) atTop (𝓝 (1 / c₁)) :=
    hAF.comp (tendsto_add_atTop_nat k)
  have T2 : Tendsto (fun j => Real.log (1 / a j) / Real.log (1 / a (j + k))) atTop (𝓝 1) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (k : ℝ) * Real.log 2 := ⟨_, rfl⟩
    have hsum : Tendsto (fun j => Real.log (1 / a j) + C) atTop atTop :=
      tendsto_atTop_add_const_right _ C hℓ
    have hsmall : Tendsto (fun j => C / (Real.log (1 / a j) + C)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsum
    have h1 : Tendsto (fun j => 1 - C / (Real.log (1 / a j) + C)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hsmall
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hsum.eventually_gt_atTop 0] with j hj
    rw [log_inv_spacing_add ha hhalf j k, ← hC, eq_div_iff hj.ne', sub_mul,
      div_mul_cancel₀ _ hj.ne']
    ring
  have hprod := (T1.mul T2).mul T3
  have e1 : c₁ * 1 * (1 / c₁) = 1 := by
    rw [mul_one, mul_one_div, div_self hc₁.ne']
  rw [e1] at hprod
  refine hprod.congr' ?_
  filter_upwards [hℓ.eventually_gt_atTop 0,
    (tendsto_add_atTop_nat k).eventually (hℓ.eventually_gt_atTop 0)] with j hj hjk0
  have hjk : 0 < Real.log (1 / a (j + k)) := hjk0
  have h1 : β j / Real.log (1 / a j) * (Real.log (1 / a j) / Real.log (1 / a (j + k))) =
      β j / Real.log (1 / a (j + k)) := by
    rw [div_mul_div_comm, mul_comm (β j) (Real.log (1 / a j)), mul_div_mul_left _ _ hj.ne']
  have h2 : β j / Real.log (1 / a (j + k)) * (Real.log (1 / a (j + k)) / β (j + k)) =
      β j / β (j + k) := by
    rw [div_mul_div_comm, mul_comm (β j) (Real.log (1 / a (j + k))),
      mul_div_mul_left _ _ hjk.ne']
  rw [h1, h2]

/-! ## The carry of SU(2) over a fixed number of rungs, within the reach of its law -/

/-- THE REACH OF THE LAW AT A LEVEL. The cells of the pair at the level `j` are `n` apart with
`|n| ^ 300` at most the coupling of the level and `16 |n| ^ 36` at most the side of its torus,
`|n|` the largest coordinate of `n`. -/
def PairInReach (ℓ_conf : ℝ) (M₁ : ℕ) (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (j : ℕ)
    (x : SpacetimeN 2) : Prop :=
  (infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) : ℝ) ^ 300 ≤ β_sc j ∧
    16 * infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ^ 36 ≤ twoLoopTorusSide M₁ K j

/-- THE LAW OF SU(2) AT EVERY PAIR WITHIN ITS REACH. For every `ε > 0` there is a threshold
`T₀` such that from the level `1` on, at every pair within the reach of the law whose cells are
at least `T₀` apart, the two-point function of the cube field of Wilson's SU(2) law obeys the
law of the pair with the constant `1 / (16 π⁴)` within `ε`. -/
theorem su2_law_within_reach (F_sc : FaithfulGaugeCarrier G₂ 2) (hplaq : F_sc.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      T₀ ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      PairInReach ℓ_conf M₁ K β_sc j x →
        |normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ^ 4 *
            (β_sc j ^ 2 * ((F_sc.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2 *
              torusPair F_sc ℓ_conf M₁ K β_sc j x)) - 1 / (16 * π ^ 4)| ≤ ε := by
  intro ε hε
  obtain ⟨hapos, _, _, _⟩ := twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  obtain ⟨T₀, hT₀⟩ := su2_cube_pair_law hε
  refine ⟨max T₀ 1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj1 x hx hR
  obtain ⟨hR1, hR2⟩ := hR
  have ht0 : T₀ ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) :=
    (le_max_left _ _).trans hx
  have ht1 : 1 ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) :=
    (le_max_right _ _).trans hx
  have hw2 : infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤
      8 * infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) := by omega
  have hlawx := hT₀ (M := twoLoopTorusSide M₁ K j) (m := 2 ^ K j * dyadicConfBase M₁ j) rfl
    (two_le_half_side K hj1) ht0 hR2 hR1
    (idxSite (cube4 (twoLoopTorusSide M₁ K j))
      (cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0)) (le_refl _) hw2
  have e : (F_sc.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2 *
      torusPair F_sc ℓ_conf M₁ K β_sc j x =
      cubeCubeCov G₂ χ (β_sc j)
        (idxSite (cube4 (twoLoopTorusSide M₁ K j))
          (cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0))
        (atSite (idxSite (cube4 (twoLoopTorusSide M₁ K j))
          (cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0))
          (cellGap (twoLoopSpacing ℓ_conf M₁ j) x)) := by
    unfold torusPair canonicalCubeScale
    rw [siteCorr_two_eq_cov, hplaq, idxSite_one_eq]
    exact scale_cancel F_sc.hc_R_pos.ne' (hapos j).ne'
  rw [e]
  exact hlawx

/-- THE CARRY OF SU(2) OVER `k` RUNGS, WITHIN THE REACH OF THE LAW. For SU(2) in the
fundamental representation, along couplings that are positive from a level on with
`β j / β (j + k) → 1`: for every `ε > 0` there is a threshold `T₁` such that from a level `j`
on, at every pair of points whose cells at the level `j` are at least `T₁` apart and which is
within the reach of the law at the levels `j` and `j + k`, the two-point function of the cube
field at the level `j + k` is within `ε` times the size of its value at the level `j` of that
value. No hypothesis is asked of Wilson's law. -/
theorem su2_carry_over_rungs_within_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (k : ℕ) (hβpos : ∀ᶠ j in atTop, 0 < β_sc j)
    (hratio : Tendsto (fun j => β_sc j / β_sc (j + k)) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ T₁ : ℕ, ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      T₁ ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      PairInReach ℓ_conf M₁ K β_sc j x → PairInReach ℓ_conf M₁ K β_sc (j + k) x →
        |torusPair F_sc ℓ_conf M₁ K β_sc (j + k) x - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
          ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x| := by
  obtain ⟨hapos, _, hahalf, _⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hL : (0 : ℝ) < 1 / (16 * π ^ 4) := by positivity
  exact carry_over_rungs_of_law (S := torusPair F_sc ℓ_conf M₁ K β_sc)
    (R := PairInReach ℓ_conf M₁ K β_sc) k F_sc.hc_R_pos hL hapos hahalf hβpos hratio
    (su2_law_within_reach F_sc hplaq hℓ K β_sc)

/-- THE CARRY OF SU(2) OVER `k` RUNGS ALONG THE RELATION OF ONE LOOP. Along couplings with
`log (1 / a_j) / β j → 1 / c_1`, `c_1 = (11 / (24 π²)) 4` the slope of one loop of SU(2): the
statement of `su2_carry_over_rungs_within_reach`, with no hypothesis on the couplings beyond
that relation. -/
theorem su2_carry_over_rungs_within_reach_of_one_loop (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (k : ℕ)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4)))) :
    ∀ ε : ℝ, 0 < ε → ∃ T₁ : ℕ, ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      T₁ ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      PairInReach ℓ_conf M₁ K β_sc j x → PairInReach ℓ_conf M₁ K β_sc (j + k) x →
        |torusPair F_sc ℓ_conf M₁ K β_sc (j + k) x - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
          ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x| := by
  obtain ⟨hapos, _, hahalf, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hc₁ : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  exact su2_carry_over_rungs_within_reach F_sc hplaq hℓ K k
    (eventually_coupling_pos hc₁ hapos ha0 hAF)
    (tendsto_coupling_ratio hc₁ k hapos hahalf ha0 hAF)

end

end Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
