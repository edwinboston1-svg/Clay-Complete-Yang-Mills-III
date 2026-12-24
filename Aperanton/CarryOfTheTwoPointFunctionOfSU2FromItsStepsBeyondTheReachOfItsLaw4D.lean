/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D

/-!
# The carry of the two-point function of SU(2) from its steps over one rung beyond the reach
of its law

Namespace
`Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The site two-point function `torusPair` of the rescaled cube field of Wilson's SU(2) law at the
levels of a schedule (root 2391), the gap of the cells `cellGap` of a pair of points, the reach
`PairInReach` of the law of the pair and the law within it `su2_law_within_reach` (root 2439),
the carry `TwoPointCarry` (root 2391) and the bundle `TwoPointLawAndCarry` (root 2408).

## What it proves

* `two_mul_infNormZ4_cellGap_le`, `pow_mul_infNormZ4_cellGap_le`,
  `two_pow_le_infNormZ4_cellGap`: when the spacing is halved the largest coordinate of the gap
  of the cells of a pair at least doubles, less one; a pair whose cells are at least two apart
  has cells at least `2 ^ d` apart `d` levels on.
* `carry_of_comparison_and_steps`: THE CARRY FROM A COMPARISON AND STEPS, for functions alone.
  If at every level `m ≥ j` and every point with `P m x` the value at `m` is within `η` times
  the size of the value at `j` of that value, and at every level `m ≥ j` and every point with
  `P (m + 1) x` false the step from `m` to `m + 1` is at most `e m` times the size of the value
  at `m`, with the partial sums of `e` from `j` at most `σ`, then at every level `m ≥ j` the
  value at `m` is within `(1 + η) exp σ - 1` times the size of the value at `j` of that value.
* `two_levels_within_reach`: for functions with a law of the pair at the pairs a predicate `R`
  admits: for every `ε` in `(0, 1]` there is `T₁` such that from a level `j` on, at EVERY later
  level `j + d` and every pair whose cells at the level `j` are at least `T₁` apart, which `R`
  admits at both levels, and at which the squares of the two couplings have a ratio within
  `ε / 8` of one, `|S (j + d) x - S j x| ≤ ε |S j x|`. The number of rungs is free.
* `eventually_coupling_between`, `level_gap_small_of_reach`, `sq_ratio_close`,
  `coupling_sq_ratio_close_within_reach`: along the relation of one loop, for every `κ > 0`,
  from a level `j` on, for every `d` and every pair whose cells are at least two apart at the
  level `j` and `n` apart at the level `j + d` with `|n| ^ 300 ≤ β (j + d)`, the ratio of the
  squares of the couplings of the two levels is within `κ` of one: within the reach the levels
  are few, `d log 2 ≤ δ log (1 / a_j)`.
* `TwoPointStepsBeyondReach F ℓ M₁ K β`, THE STEPS BEYOND THE REACH: windows `t j`, monotone
  and unbounded, with `(8 t j) ^ 300 ≤ β j` from a level on, errors `e j m ≥ 0` with partial
  sums from `j` at most `σ j → 0`, and at every rung `m ≥ j` and every pair of the window of
  the level `j` that is NOT within the reach at the rung `m + 1`,
  `|torusPair (m + 1) x - torusPair m x| ≤ e j m |torusPair m x|`.
* `window_within_reach`: from a level on the pairs of the window of a level are within the
  reach at the level.
* `su2_carry_at_every_size_of_steps_beyond_reach`: for SU(2) in the fundamental representation,
  along couplings with the relation of one loop, the steps beyond the reach give: for every
  `ε > 0`, from a level `j` on, at EVERY later level `m` and every pair of the window of the
  level `j`, `|torusPair m x - torusPair j x| ≤ ε |torusPair j x|`.
* `su2_twoPointLawAndCarry_of_steps_beyond_reach`: the bundle `TwoPointLawAndCarry` with the
  constant `1 / (16 π⁴)` from the steps beyond the reach.
* `exists_errors_tendsto_zero`: for statements `Q j ε` that pass from a number to every larger
  one: if for every `ε > 0` the statement holds from a level on, there are `η j → 0` with
  `Q j (η j)` from a level on.
* `su2_twoPointCarry_of_steps_beyond_reach`, `su2_twoPointCarry_of_steps_beyond_reach_twoLoop`:
  THE CARRY `TwoPointCarry` OF SU(2) FROM THE STEPS BEYOND THE REACH, along couplings with the
  relation of one loop, and along every faithful schedule of two loops with first coupling at
  least twice the slope of one loop and corrections at least minus that slope tending to zero.

## The row

Root 2435 concludes the carry `TwoPointCarry` from a step over one rung asked at EVERY rung,
and root 2439 proves the comparison of two levels where the law of the pair reaches both. Here
the two are joined: the step is asked at the rungs where the pair is beyond the reach of the
law and nowhere else, and the conclusion is the carry in the form the end theorems take
(roots 2391, 2408, 2418, 2433), with errors `η j → 0`.

## The constant at the values the hypotheses force

For `ε ≤ 1` the comparison within the reach is taken at `ε / 4` and the sum of the errors of
the steps at `exp (σ j) < 1 + ε / 4`: the bound is `(1 + ε / 4)² - 1 ≤ 9 ε / 16`. A pair of the
window of a level `j`, with cells at least `T` apart there, is within the reach `d` rungs on
only if `(2 ^ d T) ^ 300 ≤ β (j + d)`: with `T = 13` one rung within the reach asks a coupling
of at least `26 ^ 300`, above `10 ^ 424`. The rungs within the reach are few, of the order of
`log₂ β / 300`; the steps asked are those at all the other rungs.

## The controls

With no rung beyond the reach the hypothesis on the steps is empty and the statement is the
comparison of root 2439 at every later level within the reach. With the predicate `P` false
at every level but the first, `carry_of_comparison_and_steps` is the statement of root 2435
with the factor `(1 + η)`. The law is asked at the window of a level and at the levels within
the reach alone: beyond the reach the proof reads no law.

## The field it works towards

The hypothesis `TwoPointCarry` of the two-point clause, for SU(2) (roots 2391, 2408, 2418,
2433): it follows from the step over one rung at the rungs beyond the reach of the law of the
pair, with errors whose sums above a level tend to zero. That step is the hypothesis of the
statements of this module.
-/

set_option autoImplicit false

namespace Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D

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
open Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
open scoped Real

noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## The growth of the gap of the cells -/

/-- The double of the largest coordinate of the gap of the cells is at most the largest
coordinate of the gap at the halved spacing, plus one. -/
theorem two_mul_infNormZ4_cellGap_le (a : ℝ) (x : SpacetimeN 2) :
    2 * infNormZ4 (cellGap a x) ≤ infNormZ4 (cellGap (a / 2) x) + 1 := by
  obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun μ : Fin 4 => (cellGap a x μ).natAbs)
  have hsup : infNormZ4 (cellGap a x) = (cellGap a x μ).natAbs := hμ
  have hb := cellGap_half_bounds a x μ
  have h2 := natAbs_le_infNorm (cellGap (a / 2) x) μ
  rw [hsup]
  omega

/-- Along spacings that halve: `2 ^ d` times the largest coordinate of the gap of the cells is
at most the largest coordinate of the gap `d` levels on, plus `2 ^ d - 1`. -/
theorem pow_mul_infNormZ4_cellGap_le {a : ℕ → ℝ} (hhalf : ∀ j, a (j + 1) = a j / 2)
    (x : SpacetimeN 2) (j d : ℕ) :
    2 ^ d * infNormZ4 (cellGap (a j) x) ≤
      infNormZ4 (cellGap (a (j + d)) x) + (2 ^ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : a (j + (d + 1)) = a (j + d) / 2 := hhalf (j + d)
    have h := two_mul_infNormZ4_cellGap_le (a (j + d)) x
    rw [← e] at h
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have key : 2 ^ (d + 1) * infNormZ4 (cellGap (a j) x) =
        2 * (2 ^ d * infNormZ4 (cellGap (a j) x)) := by ring
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [key, hpow]
    generalize 2 ^ d * infNormZ4 (cellGap (a j) x) = Q at ih ⊢
    generalize 2 ^ d = P at ih hp ⊢
    omega

/-- A pair whose cells are at least two apart has cells at least `2 ^ d` apart `d` levels
on. -/
theorem two_pow_le_infNormZ4_cellGap {a : ℕ → ℝ} (hhalf : ∀ j, a (j + 1) = a j / 2)
    {x : SpacetimeN 2} {j : ℕ} (h2 : 2 ≤ infNormZ4 (cellGap (a j) x)) (d : ℕ) :
    2 ^ d ≤ infNormZ4 (cellGap (a (j + d)) x) := by
  have h := pow_mul_infNormZ4_cellGap_le hhalf x j d
  have hm := Nat.mul_le_mul_left (2 ^ d) h2
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  generalize 2 ^ d * infNormZ4 (cellGap (a j) x) = Q at h hm
  generalize 2 ^ d = P at h hm hp ⊢
  omega

/-! ## The carry from a comparison where a predicate holds and steps where it fails -/

/-- THE CARRY FROM A COMPARISON AND STEPS. For functions `S m` on a set `W`, a predicate `P` of
the level and the point, and an index `j`: if at every level `m ≥ j` and every point of `W`
with `P m x` the value at `m` is within `η` times the size of the value at `j` of that value,
and at every level `m ≥ j` and every point of `W` with `P (m + 1) x` false the step from `m` to
`m + 1` is at most `e m` times the size of the value at `m`, with `e m ≥ 0` and the partial
sums of `e` from `j` at most `σ`, then at every level `m ≥ j` and every point of `W` the value
at `m` is within `(1 + η) exp σ - 1` times the size of the value at `j` of that value. -/
theorem carry_of_comparison_and_steps {X : Type*} {S : ℕ → X → ℝ} {W : X → Prop}
    {P : ℕ → X → Prop} {e : ℕ → ℝ} {η σ : ℝ} {j : ℕ} (hη : 0 ≤ η)
    (he : ∀ m, j ≤ m → 0 ≤ e m) (hσ : ∀ M, ∑ m ∈ Finset.Ico j M, e m ≤ σ)
    (hcomp : ∀ m, j ≤ m → ∀ x, W x → P m x → |S m x - S j x| ≤ η * |S j x|)
    (hstep : ∀ m, j ≤ m → ∀ x, W x → ¬ P (m + 1) x →
      |S (m + 1) x - S m x| ≤ e m * |S m x|)
    (m : ℕ) (hm : j ≤ m) (x : X) (hx : W x) :
    |S m x - S j x| ≤ ((1 + η) * Real.exp σ - 1) * |S j x| := by
  have huj : 0 ≤ |S j x| := abs_nonneg _
  have key : ∀ M, j ≤ M →
      |S M x - S j x| ≤ ((1 + η) * Real.exp (∑ i ∈ Finset.Ico j M, e i) - 1) * |S j x| := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty, Real.exp_zero, mul_one, sub_self, abs_zero]
      have e1 : (1 + η - 1) = η := by ring
      rw [e1]
      exact mul_nonneg hη huj
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM, Real.exp_add]
      have hE1 : 1 ≤ Real.exp (∑ i ∈ Finset.Ico j M, e i) :=
        Real.one_le_exp (Finset.sum_nonneg fun i hi => he i (Finset.mem_Ico.mp hi).1)
      obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (∑ i ∈ Finset.Ico j M, e i) := ⟨_, rfl⟩
      rw [← hE] at ih hE1 ⊢
      have h0 := he M hM
      have hexp : 1 + e M ≤ Real.exp (e M) := by
        have h := Real.add_one_le_exp (e M)
        linarith only [h]
      have h4 : 1 ≤ Real.exp (e M) := Real.one_le_exp h0
      by_cases hP : P (M + 1) x
      · have h1 := hcomp (M + 1) (Nat.le_succ_of_le hM) x hx hP
        have h3 : 1 ≤ E * Real.exp (e M) := by nlinarith only [hE1, h4]
        have h5 : 0 ≤ η * (E * Real.exp (e M) - 1) :=
          mul_nonneg hη (by linarith only [h3])
        have h2 : η ≤ (1 + η) * (E * Real.exp (e M)) - 1 := by linarith only [h3, h5]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 huj)
      · have hs := hstep M hM x hx hP
        have hA : |S M x| ≤ |S j x| + |S M x - S j x| := by
          have h := abs_sub_abs_le_abs_sub (S M x) (S j x)
          linarith only [h]
        have hB : |S (M + 1) x - S j x| ≤ |S (M + 1) x - S M x| + |S M x - S j x| :=
          abs_sub_le _ _ _
        have e3 : ((1 + η) * E - 1) * |S j x| = (1 + η) * E * |S j x| - |S j x| := by ring
        rw [e3] at ih
        have hC : |S M x| ≤ (1 + η) * E * |S j x| := by linarith only [hA, ih]
        have hD : e M * |S M x| ≤ e M * ((1 + η) * E * |S j x|) :=
          mul_le_mul_of_nonneg_left hC h0
        have hnn : 0 ≤ (1 + η) * E * |S j x| :=
          mul_nonneg (mul_nonneg (by linarith only [hη]) (by linarith only [hE1])) huj
        have hF : (1 + η) * E * |S j x| * (1 + e M) ≤
            (1 + η) * E * |S j x| * Real.exp (e M) :=
          mul_le_mul_of_nonneg_left hexp hnn
        have e2 : ((1 + η) * (E * Real.exp (e M)) - 1) * |S j x| =
            (1 + η) * E * |S j x| * Real.exp (e M) - |S j x| := by ring
        have e4 : (1 + η) * E * |S j x| * (1 + e M) =
            (1 + η) * E * |S j x| + e M * ((1 + η) * E * |S j x|) := by ring
        rw [e2]
        rw [e4] at hF
        linarith only [hB, hs, ih, hD, hF]
  have h := key m hm
  refine h.trans (mul_le_mul_of_nonneg_right ?_ huj)
  have h5 : Real.exp (∑ i ∈ Finset.Ico j m, e i) ≤ Real.exp σ := Real.exp_le_exp.mpr (hσ m)
  have h6 : (1 + η) * Real.exp (∑ i ∈ Finset.Ico j m, e i) ≤ (1 + η) * Real.exp σ :=
    mul_le_mul_of_nonneg_left h5 (by linarith only [hη])
  linarith only [h6]

/-! ## Two levels within the reach of a law -/

/-- TWO LEVELS WITHIN THE REACH. For functions `S m` of a pair of points, spacings that halve,
couplings positive from a level on, and a law of the pair with the constant `Lc > 0` at the
pairs of a level that a predicate `R` admits and whose cells are far enough apart: for every
`ε` in `(0, 1]` there is a threshold `T₁` such that from a level `j` on, at every later level
`j + d` and every pair whose cells at the level `j` are at least `T₁` apart, which `R` admits
at both levels, and at which the squares of the two couplings have a ratio within `ε / 8` of
one: `|S (j + d) x - S j x| ≤ ε |S j x|`. The number `d` of rungs is free. -/
theorem two_levels_within_reach
    {a β : ℕ → ℝ} {S : ℕ → SpacetimeN 2 → ℝ} {R : ℕ → SpacetimeN 2 → Prop} {c Lc : ℝ}
    (hc : 0 < c) (hLc : 0 < Lc) (ha : ∀ j, 0 < a j) (hhalf : ∀ j, a (j + 1) = a j / 2)
    (hβpos : ∀ᶠ j in atTop, 0 < β j)
    (hlaw : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      T₀ ≤ infNormZ4 (cellGap (a j) x) → R j x →
        |normSq (cellGap (a j) x) ^ 4 * (β j ^ 2 * ((c * a j ^ 4) ^ 2 * S j x)) - Lc| ≤ ε)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T₁ : ℕ, ∀ᶠ j in atTop, ∀ d : ℕ, ∀ x : SpacetimeN 2,
      T₁ ≤ infNormZ4 (cellGap (a j) x) → R j x → R (j + d) x →
      |β j ^ 2 / β (j + d) ^ 2 - 1| ≤ ε / 8 →
        |S (j + d) x - S j x| ≤ ε * |S j x| := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε * Lc / 64 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ε / 1024 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθdef]
    positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    linarith only [hε1]
  have hθlt : θ < 1 := by
    rw [hθdef]
    linarith only [hε1]
  have hεL : 0 < ε * Lc := mul_pos hε0 hLc
  have hsq : 0 ≤ ε * Lc * (1 - ε) := mul_nonneg hεL.le (sub_nonneg.mpr hε1)
  have hη' : 15 * θ * (Lc + η) + η ≤ ε * Lc / 16 := by
    rw [hθdef, hηdef]
    nlinarith only [hεL, hsq]
  obtain ⟨T₀, hT₀⟩ := hlaw η hη0
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt (12 / θ)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hT₀.and hβpos)
  refine ⟨max T₀ (max 13 T₂), Filter.eventually_atTop.mpr ⟨J, ?_⟩⟩
  intro j hj d x hx hRj hRd hκ
  obtain ⟨hlawj, hbj⟩ := hJ j hj
  obtain ⟨hlawd, hbd⟩ := hJ (j + d) (hj.trans (Nat.le_add_right j d))
  have hxT₀ : T₀ ≤ infNormZ4 (cellGap (a j) x) := (le_max_left _ _).trans hx
  have hx13 : 13 ≤ infNormZ4 (cellGap (a j) x) :=
    (le_max_of_le_right (le_max_left 13 T₂)).trans hx
  have hxT₂ : T₂ ≤ infNormZ4 (cellGap (a j) x) :=
    (le_max_of_le_right (le_max_right 13 T₂)).trans hx
  have hmono := infNormZ4_cellGap_mono hhalf x j d
  have hθj : 12 / θ < (infNormZ4 (cellGap (a j) x) : ℝ) :=
    lt_of_lt_of_le hT₂ (by exact_mod_cast hxT₂)
  have hθd : 12 / θ < (infNormZ4 (cellGap (a (j + d)) x) : ℝ) :=
    lt_of_lt_of_le hθj (by exact_mod_cast hmono)
  obtain ⟨hQj, hrj⟩ := gap_ratio_near hθ0 hx13 hθj
  obtain ⟨hQd, hrd⟩ := gap_ratio_near hθ0 (hx13.trans hmono) hθd
  have huj := hlawj x hxT₀ hRj
  have hud := hlawd x (hxT₀.trans hmono) hRd
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = euclidNormSq4 (x 0 - x 1) := ⟨_, rfl⟩
  rw [← hDdef] at hrj hrd
  have haj := ha j
  have had := ha (j + d)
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
  have hvd : |D ^ 4 * (c ^ 2 * (β (j + d) ^ 2 * S (j + d) x)) - Lc| ≤
      15 * θ * (Lc + η) + η :=
    scaled_law_bound hLc.le hud hθ1 hrd (scaled_identity had.ne' hQd.ne')
  exact two_levels_close hD hc hbj hbd hLc hε0 hε1 hvj hvd hκ hη' (le_refl _)

/-! ## The couplings of two levels within the reach, along the relation of one loop -/

/-- Along the relation of one loop, from a level on: the logarithm of the inverse spacing and
the coupling are positive, and the coupling is within the fraction `θ` of `c_1` times that
logarithm. -/
theorem eventually_coupling_between {a β : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (ha : ∀ j, 0 < a j) (ha0 : Tendsto a atTop (𝓝 0))
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c₁)))
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ j in atTop, 0 < Real.log (1 / a j) ∧ 0 < β j ∧
      (1 - θ) * (c₁ * Real.log (1 / a j)) ≤ β j ∧
      β j ≤ (1 + θ) * (c₁ * Real.log (1 / a j)) := by
  have hℓ := tendsto_log_inv_spacing ha ha0
  have hne : (1 / c₁ : ℝ) ≠ 0 := (one_div_pos.mpr hc₁).ne'
  have T1 : Tendsto (fun j => β j / Real.log (1 / a j)) atTop (𝓝 c₁) := by
    have h := hAF.inv₀ hne
    rw [one_div, inv_inv] at h
    refine h.congr fun j => ?_
    rw [inv_div]
  have hθc : 0 < θ * c₁ := mul_pos hθ hc₁
  have hlo : c₁ - θ * c₁ < c₁ := by linarith only [hθc]
  have hhi : c₁ < c₁ + θ * c₁ := by linarith only [hθc]
  filter_upwards [hℓ.eventually_gt_atTop 0, eventually_coupling_pos hc₁ ha ha0 hAF,
    (tendsto_order.1 T1).1 _ hlo, (tendsto_order.1 T1).2 _ hhi] with j hL hb h1 h2
  refine ⟨hL, hb, ?_, ?_⟩
  · have h := (lt_div_iff₀ hL).mp h1
    have e : (1 - θ) * (c₁ * Real.log (1 / a j)) = (c₁ - θ * c₁) * Real.log (1 / a j) := by
      ring
    rw [e]
    exact h.le
  · have h := (div_lt_iff₀ hL).mp h2
    have e : (1 + θ) * (c₁ * Real.log (1 / a j)) = (c₁ + θ * c₁) * Real.log (1 / a j) := by
      ring
    rw [e]
    exact h.le

/-- WITHIN THE REACH THE LEVELS ARE FEW. If the cells of a pair are `g ≥ 2 ^ d` apart at a
level `d` rungs on, `g ^ 300` is at most the coupling `β'` of that level, and
`β' ≤ C₀ (L + d log 2)` with `C₀ (1 + δ) ≤ δ² L`, then `d log 2 ≤ δ L`. -/
theorem level_gap_small_of_reach {L β' C₀ δ : ℝ} {d g : ℕ} (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (hLbig : C₀ * (1 + δ) ≤ δ ^ 2 * L)
    (hg : 2 ^ d ≤ g) (hreach : (g : ℝ) ^ 300 ≤ β')
    (hβ' : β' ≤ C₀ * (L + (d : ℝ) * Real.log 2)) :
    (d : ℝ) * Real.log 2 ≤ δ * L := by
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = (d : ℝ) + 1 := ⟨_, rfl⟩
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hy1 : 1 ≤ y := by
    rw [hydef]
    linarith only [hd0]
  have hy0 : 0 < y := by linarith only [hy1]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hdy : (d : ℝ) * Real.log 2 ≤ y := by
    have h := mul_le_mul_of_nonneg_left hlog2 hd0
    rw [hydef]
    linarith only [h]
  have hyg : y ≤ (g : ℝ) := by
    have h1 : d + 1 ≤ 2 ^ d := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := d))
    have h2 : d + 1 ≤ g := h1.trans hg
    rw [hydef]
    exact_mod_cast h2
  have hy2 : y ^ 2 ≤ β' :=
    ((pow_le_pow_right₀ hy1 (by norm_num : 2 ≤ 300)).trans
      (pow_le_pow_left₀ hy0.le hyg 300)).trans hreach
  by_contra hneg
  have h1 : δ * L < y := lt_of_lt_of_le (not_le.mp hneg) hdy
  have hLy : L + (d : ℝ) * Real.log 2 ≤ L + y := by linarith only [hdy]
  have h2 : y ^ 2 ≤ C₀ * (L + y) :=
    hy2.trans (hβ'.trans (mul_le_mul_of_nonneg_left hLy hC₀.le))
  have h3 : δ * y * y < C₀ * (1 + δ) * y := by
    have ha := mul_le_mul_of_nonneg_left h2 hδ.le
    have hb := mul_lt_mul_of_pos_left h1 hC₀
    linarith only [ha, hb]
  have h4 : δ * y < C₀ * (1 + δ) := lt_of_mul_lt_mul_right h3 hy0.le
  have h5 := mul_lt_mul_of_pos_left h1 hδ
  linarith only [h5, h4, hLbig]

/-- THE SQUARES OF TWO COUPLINGS WITH CLOSE LOGARITHMS. If `b` and `b'` are within the fraction
`e / 4` of `s L` and `s L'`, with `L ≤ L' ≤ (1 + e) L`, `L > 0`, `s > 0` and `0 < e ≤ 1 / 32`,
then the ratio of their squares is within `32 e` of one. -/
theorem sq_ratio_close {b b' s L L' e : ℝ} (hs : 0 < s) (hL : 0 < L) (he0 : 0 < e)
    (he : e ≤ 1 / 32) (hLL : L ≤ L') (hL'L : L' ≤ (1 + e) * L)
    (hb1 : (1 - e / 4) * (s * L) ≤ b) (hb2 : b ≤ (1 + e / 4) * (s * L))
    (hb'1 : (1 - e / 4) * (s * L') ≤ b') (hb'2 : b' ≤ (1 + e / 4) * (s * L')) :
    |b ^ 2 / b' ^ 2 - 1| ≤ 32 * e := by
  have hm : 0 < 1 - e / 4 := by linarith only [he]
  have hp : 0 < 1 + e / 4 := by linarith only [he0]
  have h1e : 0 < 1 + e := by linarith only [he0]
  have hsL : 0 < s * L := mul_pos hs hL
  have hL' : 0 < L' := lt_of_lt_of_le hL hLL
  have hsL' : 0 < s * L' := mul_pos hs hL'
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hm hsL) hb1
  have hb'0 : 0 < b' := lt_of_lt_of_le (mul_pos hm hsL') hb'1
  have hmp : 0 ≤ (1 - e / 4) * (1 + e / 4) := (mul_pos hm hp).le
  have hi : (1 - e / 4) * b ≤ (1 + e / 4) * b' := by
    have h1 := mul_le_mul_of_nonneg_left hb2 hm.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL hs.le) hmp
    have h3 := mul_le_mul_of_nonneg_left hb'1 hp.le
    linarith only [h1, h2, h3]
  have hii : (1 - e / 4) * b' ≤ (1 + e / 4) * ((1 + e) * b) := by
    have h1 := mul_le_mul_of_nonneg_left hb'2 hm.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL'L hs.le) hmp
    have h3 := mul_le_mul_of_nonneg_left hb1 (mul_pos hp h1e).le
    linarith only [h1, h2, h3]
  have hfac : 0 ≤ e * (2 - e) := mul_nonneg he0.le (by linarith only [he])
  have hA1 : b ≤ (1 + e) * b' := by
    have h := mul_nonneg hfac hb'0.le
    have h' : (1 - e / 4) * b ≤ (1 - e / 4) * ((1 + e) * b') := by linarith only [hi, h]
    exact le_of_mul_le_mul_left h' hm
  have hA2 : b' ≤ (1 + e) ^ 2 * b := by
    have h := mul_nonneg (mul_nonneg hfac h1e.le) hb0.le
    have h' : (1 - e / 4) * b' ≤ (1 - e / 4) * ((1 + e) ^ 2 * b) := by
      linarith only [hii, h]
    exact le_of_mul_le_mul_left h' hm
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = b ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = b' ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 < Y := by
    rw [hY]
    exact pow_pos hb'0 2
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact sq_nonneg b
  have hXY : X ≤ (1 + e) ^ 2 * Y := by
    have h := pow_le_pow_left₀ hb0.le hA1 2
    have e6 : ((1 + e) * b') ^ 2 = (1 + e) ^ 2 * b' ^ 2 := by ring
    rw [e6] at h
    rw [hX, hY]
    exact h
  have hYX : Y ≤ (1 + e) ^ 4 * X := by
    have h := pow_le_pow_left₀ hb'0.le hA2 2
    have e5 : ((1 + e) ^ 2 * b) ^ 2 = (1 + e) ^ 4 * b ^ 2 := by ring
    rw [e5] at h
    rw [hX, hY]
    exact h
  have hee : 0 ≤ e * (1 / 32 - e) := mul_nonneg he0.le (sub_nonneg.mpr he)
  have hq2 : (1 + e) ^ 2 ≤ 1 + 3 * e := by nlinarith only [hee, he0]
  have hq4 : (1 + e) ^ 4 ≤ 1 + 15 * e := by
    have hae : |e| ≤ 1 := by
      rw [abs_of_pos he0]
      linarith only [he]
    have h := abs_pow_four_sub_one_le hae
    rw [abs_of_pos he0] at h
    have h' := (abs_le.mp h).2
    linarith only [h']
  have hXY' : X ≤ (1 + 3 * e) * Y := hXY.trans (mul_le_mul_of_nonneg_right hq2 hY0.le)
  have hYX' : Y ≤ (1 + 15 * e) * X := hYX.trans (mul_le_mul_of_nonneg_right hq4 hX0)
  have h13 : 1 + 3 * e ≤ 2 := by linarith only [he]
  have hX2 : X ≤ 2 * Y := hXY'.trans (mul_le_mul_of_nonneg_right h13 hY0.le)
  have heX := mul_le_mul_of_nonneg_left hX2 he0.le
  have heY : 0 ≤ e * Y := mul_nonneg he0.le hY0.le
  rw [← hX, ← hY, div_sub_one hY0.ne', abs_div, abs_of_pos hY0, div_le_iff₀ hY0, abs_le]
  constructor
  · linarith only [hYX', heX, heY]
  · linarith only [hXY', heY]

/-- WITHIN THE REACH THE COUPLINGS OF TWO LEVELS ARE CLOSE. Along spacings that halve and tend to
zero and couplings with `log (1 / a j) / β j → 1 / c_1`, `c_1 > 0`: for every `κ > 0`, from a
level `j` on, for every `d` and every pair of points whose cells are at least two apart at the
level `j` and `n` apart at the level `j + d` with `|n| ^ 300 ≤ β (j + d)`, the ratio of the
squares of the couplings of the two levels is within `κ` of one. -/
theorem coupling_sq_ratio_close_within_reach {a β : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (ha : ∀ j, 0 < a j) (hhalf : ∀ j, a (j + 1) = a j / 2) (ha0 : Tendsto a atTop (𝓝 0))
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c₁)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, ∀ d : ℕ, ∀ x : SpacetimeN 2,
      2 ≤ infNormZ4 (cellGap (a j) x) →
      (infNormZ4 (cellGap (a (j + d)) x) : ℝ) ^ 300 ≤ β (j + d) →
        |β j ^ 2 / β (j + d) ^ 2 - 1| ≤ κ := by
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = min κ 1 / 32 := ⟨_, rfl⟩
  have hmin0 : 0 < min κ 1 := lt_min hκ one_pos
  have hminκ : min κ 1 ≤ κ := min_le_left κ 1
  have hmin1 : min κ 1 ≤ 1 := min_le_right κ 1
  have he0 : 0 < e := by
    rw [hedef]
    linarith only [hmin0]
  have he : e ≤ 1 / 32 := by
    rw [hedef]
    linarith only [hmin1]
  have heκ : 32 * e ≤ κ := by
    rw [hedef]
    linarith only [hminκ]
  have hθ : 0 < e / 4 := by linarith only [he0]
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = (1 + e / 4) * c₁ := ⟨_, rfl⟩
  have hC₀ : 0 < C₀ := by
    rw [hC₀def]
    exact mul_pos (by linarith only [he0]) hc₁
  have hℓ := tendsto_log_inv_spacing ha ha0
  have hbig := hℓ.eventually_ge_atTop (C₀ * (1 + e) / e ^ 2)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    ((eventually_coupling_between hc₁ ha ha0 hAF hθ).and hbig)
  refine Filter.eventually_atTop.mpr ⟨J, ?_⟩
  intro j hj d x h2 hreach
  obtain ⟨⟨hLj, _, hb1, hb2⟩, hLbig⟩ := hJ j hj
  obtain ⟨⟨_, _, hd1, hd2⟩, _⟩ := hJ (j + d) (hj.trans (Nat.le_add_right j d))
  have hLd := log_inv_spacing_add ha hhalf j d
  rw [hLd] at hd1 hd2
  have hLbig' : C₀ * (1 + e) ≤ e ^ 2 * Real.log (1 / a j) := by
    have h := (div_le_iff₀ (pow_pos he0 2)).mp hLbig
    linarith only [h]
  have hg := two_pow_le_infNormZ4_cellGap hhalf h2 d
  have hβ' : β (j + d) ≤ C₀ * (Real.log (1 / a j) + (d : ℝ) * Real.log 2) := by
    rw [hC₀def]
    linarith only [hd2]
  have hsmall := level_gap_small_of_reach hC₀ he0 hLbig' hg hreach hβ'
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdn : 0 ≤ (d : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg d) hlog0
  have hLL : Real.log (1 / a j) ≤ Real.log (1 / a j) + (d : ℝ) * Real.log 2 := by
    linarith only [hdn]
  have hL'L : Real.log (1 / a j) + (d : ℝ) * Real.log 2 ≤ (1 + e) * Real.log (1 / a j) := by
    linarith only [hsmall]
  exact (sq_ratio_close hc₁ hLj he0 he hLL hL'L hb1 hb2 hd1 hd2).trans heκ

/-! ## The steps beyond the reach of the law -/

/-- THE STEPS OF THE TWO-POINT FUNCTION AT THE RUNGS BEYOND THE REACH OF THE LAW. There are
windows `t j`, monotone and unbounded, with `(8 t j) ^ 300 ≤ β j` from a level on, errors
`e j m` and bounds `σ j → 0`, such that from a level `j` on: `e j m ≥ 0` at `m ≥ j`, the partial
sums of `e j` from `j` are at most `σ j`, and at every rung `m ≥ j` and every pair of the
window of the level `j` that is NOT within the reach of the law at the rung `m + 1`, the
two-point function at the rung `m + 1` is within `e j m` times the size of its value at the
rung `m` of that value. -/
def TwoPointStepsBeyondReach {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β_sc j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x →
        |torusPair F ℓ_conf M₁ K β_sc (m + 1) x - torusPair F ℓ_conf M₁ K β_sc m x| ≤
          e j m * |torusPair F ℓ_conf M₁ K β_sc m x|

/-- THE WINDOW OF A LEVEL IS WITHIN THE REACH AT THE LEVEL. Along couplings with the relation
of one loop and windows `t j → ∞` with `(8 t j) ^ 300 ≤ β j` from a level on: from a level `j`
on, every pair whose cells at the level `j` are less than `8 t j` apart is within the reach of
the law at the level `j`. -/
theorem window_within_reach {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / c₁)))
    {t : ℕ → ℕ} (httop : Tendsto t atTop atTop)
    (hβ8 : ∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β_sc j) :
    ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        PairInReach ℓ_conf M₁ K β_sc j x := by
  obtain ⟨hapos, _, _, _⟩ := twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have ht8 : Tendsto (fun j => 8 * t j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left (t j) (by norm_num)) httop
  have hfacts := eventually_coupling_spacing (t := fun j => 8 * t j) hc₁ hapos hAF hβ8 ht8
  have hside := eventually_side_of_window (t := fun j => 8 * t j) K hℓ hβ8 ht8 hfacts
  filter_upwards [hβ8, hside] with j hb hs x hw2
  have hle : infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ≤ 8 * t j := by omega
  have hleR : (infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) : ℝ) ≤
      ((8 * t j : ℕ) : ℝ) := by exact_mod_cast hle
  have hs' : 16 * (8 * t j) ^ 36 ≤ twoLoopTorusSide M₁ K j := hs
  unfold PairInReach
  exact ⟨(pow_le_pow_left₀ (Nat.cast_nonneg _) hleR 300).trans hb,
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hle 36)).trans hs'⟩

/-! ## The carry of SU(2) from the steps beyond the reach -/

/-- THE CARRY OF SU(2) AT EVERY SIZE, FROM THE STEPS BEYOND THE REACH. For SU(2) in the
fundamental representation, along couplings with the relation of one loop, windows `t j → ∞`
with `(8 t j) ^ 300 ≤ β j` from a level on, and steps over one rung at the rungs beyond the
reach of the law with errors whose sums from the level `j` are at most `σ j → 0`: for every
`ε > 0`, from a level `j` on, at EVERY later level `m` and every pair of the window of the
level `j`, the two-point function at the level `m` is within `ε` times the size of its value
at the level `j` of that value. Within the reach no step is asked: there the comparison of two
levels is `two_levels_within_reach`. -/
theorem su2_carry_at_every_size_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    {t : ℕ → ℕ} {e : ℕ → ℕ → ℝ} {σ : ℕ → ℝ} (httop : Tendsto t atTop atTop)
    (hβ8 : ∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β_sc j)
    (hσ0 : Tendsto σ atTop (𝓝 0))
    (hstep : ∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x →
        |torusPair F_sc ℓ_conf M₁ K β_sc (m + 1) x - torusPair F_sc ℓ_conf M₁ K β_sc m x| ≤
          e j m * |torusPair F_sc ℓ_conf M₁ K β_sc m x|) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        |torusPair F_sc ℓ_conf M₁ K β_sc m x - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
          ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x| := by
  intro ε hε
  obtain ⟨hapos, _, hahalf, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hc₁ : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  have hL : (0 : ℝ) < 1 / (16 * π ^ 4) := by positivity
  have hβpos := eventually_coupling_pos hc₁ hapos ha0 hAF
  have hreach0 := window_within_reach hℓ K hc₁ hAF httop hβ8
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
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε' / 4 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    linarith only [hε'0]
  have hη1 : η ≤ 1 := by
    rw [hηdef]
    linarith only [hε'1]
  have hη8 : 0 < η / 8 := by linarith only [hη0]
  obtain ⟨T₁, hT₁⟩ := two_levels_within_reach (S := torusPair F_sc ℓ_conf M₁ K β_sc)
    (R := PairInReach ℓ_conf M₁ K β_sc) F_sc.hc_R_pos hL hapos hahalf hβpos
    (su2_law_within_reach F_sc hplaq hℓ K β_sc) hη0 hη1
  have hclose := coupling_sq_ratio_close_within_reach hc₁ hapos hahalf ha0 hAF hη8
  have hσsmall : ∀ᶠ j in atTop, Real.exp (σ j) < 1 + ε' / 4 := by
    have h := (Real.continuous_exp.tendsto 0).comp hσ0
    rw [Real.exp_zero] at h
    have hlt : (1 : ℝ) < 1 + ε' / 4 := by linarith only [hε'0]
    exact (tendsto_order.1 h).2 _ hlt
  filter_upwards [hT₁, hclose, hstep, hreach0, hσsmall,
    httop.eventually_ge_atTop (max T₁ 2)] with j h2 hc hs hr hσj htj m hm x hw1 hw2
  obtain ⟨he, hsum, hst⟩ := hs
  have hcomp : ∀ m', j ≤ m' → ∀ y : SpacetimeN 2,
      (t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) ∧
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) + 1 ≤ 8 * t j) →
      PairInReach ℓ_conf M₁ K β_sc m' y →
      |torusPair F_sc ℓ_conf M₁ K β_sc m' y - torusPair F_sc ℓ_conf M₁ K β_sc j y| ≤
        η * |torusPair F_sc ℓ_conf M₁ K β_sc j y| := by
    intro m' hm' y hy hP
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    have hP' := hP
    unfold PairInReach at hP'
    have hT : T₁ ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) :=
      ((le_max_left T₁ 2).trans htj).trans hy.1
    have h2y : 2 ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) :=
      ((le_max_right T₁ 2).trans htj).trans hy.1
    exact h2 d y hT (hr y hy.2) hP (hc d y h2y hP'.1)
  have hstep' : ∀ m', j ≤ m' → ∀ y : SpacetimeN 2,
      (t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) ∧
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) + 1 ≤ 8 * t j) →
      ¬ PairInReach ℓ_conf M₁ K β_sc (m' + 1) y →
      |torusPair F_sc ℓ_conf M₁ K β_sc (m' + 1) y - torusPair F_sc ℓ_conf M₁ K β_sc m' y| ≤
        e j m' * |torusPair F_sc ℓ_conf M₁ K β_sc m' y| :=
    fun m' hm' y hy hnP => hst m' hm' y hy.1 hy.2 hnP
  have hfin := carry_of_comparison_and_steps (S := torusPair F_sc ℓ_conf M₁ K β_sc)
    (W := fun y => t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) ∧
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) + 1 ≤ 8 * t j)
    (P := fun m' y => PairInReach ℓ_conf M₁ K β_sc m' y) (e := e j) (η := η) (σ := σ j)
    hη0.le he hsum hcomp hstep' m hm x ⟨hw1, hw2⟩
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have h1 : (1 + η) * Real.exp (σ j) ≤ (1 + η) * (1 + ε' / 4) :=
    mul_le_mul_of_nonneg_left hσj.le (by linarith only [hη0])
  have hsq : 0 ≤ ε' * (1 - ε') := mul_nonneg hε'0.le (sub_nonneg.mpr hε'1)
  rw [hηdef] at h1 ⊢
  linarith only [h1, hsq, hε'ε, hε'0]

/-- THE LAW AND THE CARRY OF SU(2) FROM THE STEPS BEYOND THE REACH. For SU(2) in the fundamental
representation, along couplings with the relation of one loop: the steps of the two-point
function at the rungs beyond the reach of the law, with errors whose sums above a level tend
to zero, give the law and the carry `TwoPointLawAndCarry` with the constant `1 / (16 π⁴)`. -/
theorem su2_twoPointLawAndCarry_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc) :
    TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc (1 / (16 * π ^ 4)) := by
  obtain ⟨t, e, σ, htmono, httop, hβ8, hσ0, hstep⟩ := h
  have hc₁ : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  have hreach0 := window_within_reach hℓ K hc₁ hAF httop hβ8
  have hβ3 : ∀ᶠ j in atTop, (t j : ℝ) ^ 3 ≤ β_sc j := by
    filter_upwards [hβ8, httop.eventually_ge_atTop 1] with j hb h1
    have ht1 : (1 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h1
    have ht0 : (0 : ℝ) ≤ (t j : ℝ) := by linarith only [ht1]
    have h8 : (t j : ℝ) ≤ ((8 * t j : ℕ) : ℝ) := by
      push_cast
      linarith only [ht1]
    exact ((pow_le_pow_right₀ ht1 (by norm_num : 3 ≤ 300)).trans
      (pow_le_pow_left₀ ht0 h8 300)).trans hb
  refine ⟨t, htmono, httop, hβ3, ?_, ?_⟩
  · intro ε hε
    obtain ⟨T₀, hT₀⟩ := su2_law_within_reach F_sc hplaq hℓ (M₁ := M₁) K β_sc ε hε
    filter_upwards [hT₀, hreach0, httop.eventually_ge_atTop T₀] with j hj hr ht x hw1 hw2
    exact hj x (ht.trans hw1) (hr x hw2)
  · intro ε hε
    filter_upwards [su2_carry_at_every_size_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8
      hσ0 hstep ε hε] with j hj
    exact Filter.eventually_atTop.mpr ⟨j, fun m hm x hw1 hw2 => hj m hm x hw1 hw2⟩

/-! ## From errors at every size to errors that tend to zero -/

/-- FROM ERRORS AT EVERY SIZE TO ERRORS THAT TEND TO ZERO. For statements `Q j ε` of a level
and a number that pass from a number to every larger one: if for every `ε > 0` the statement
`Q j ε` holds from a level on, there are numbers `η j → 0` with `Q j (η j)` from a level on. -/
theorem exists_errors_tendsto_zero {Q : ℕ → ℝ → Prop}
    (hmono : ∀ j ε ε', Q j ε → ε ≤ ε' → Q j ε')
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Q j ε) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop, Q j (η j) := by
  have hbdd : ∀ j, BddBelow {ε : ℝ | 0 < ε ∧ Q j ε} := fun j => ⟨0, fun ε hε => hε.1.le⟩
  have hnn : ∀ j, 0 ≤ sInf {ε : ℝ | 0 < ε ∧ Q j ε} := fun j =>
    Real.sInf_nonneg fun ε hε => hε.1.le
  have hrec : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  refine ⟨fun j => sInf {ε : ℝ | 0 < ε ∧ Q j ε} + 1 / ((j : ℝ) + 1), ?_, ?_⟩
  · refine tendsto_order.2 ⟨fun b hb => Filter.Eventually.of_forall fun j => ?_, fun b hb => ?_⟩
    · have h1 := hpos j
      have h2 := hnn j
      linarith only [hb, h1, h2]
    · have hb' : (0 : ℝ) < b / 2 := by linarith only [hb]
      filter_upwards [h (b / 2) hb', (tendsto_order.1 hrec).2 (b / 2) hb'] with j hj1 hj2
      have hmem : b / 2 ∈ {ε : ℝ | 0 < ε ∧ Q j ε} := ⟨hb', hj1⟩
      have h3 : sInf {ε : ℝ | 0 < ε ∧ Q j ε} ≤ b / 2 := csInf_le (hbdd j) hmem
      linarith only [h3, hj2]
  · filter_upwards [h 1 one_pos] with j hj
    have hne : {ε : ℝ | 0 < ε ∧ Q j ε}.Nonempty := ⟨1, one_pos, hj⟩
    have hlt : sInf {ε : ℝ | 0 < ε ∧ Q j ε} <
        sInf {ε : ℝ | 0 < ε ∧ Q j ε} + 1 / ((j : ℝ) + 1) := by
      have h1 := hpos j
      linarith only [h1]
    obtain ⟨ε, hε, hεlt⟩ := exists_lt_of_csInf_lt hne hlt
    exact hmono j ε _ hε.2 hεlt.le

/-! ## The carry `TwoPointCarry` of SU(2) from the steps beyond the reach -/

/-- THE CARRY OF SU(2) FROM THE STEPS BEYOND THE REACH. For SU(2) in the fundamental
representation, along couplings with the relation of one loop: the steps of the two-point
function over one rung at the rungs beyond the reach of the law, with errors whose sums above a
level tend to zero, give the carry `TwoPointCarry` of root 2391. -/
theorem su2_twoPointCarry_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc) :
    TwoPointCarry F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨t, e, σ, htmono, httop, hβ8, hσ0, hstep⟩ := h
  have hβ300 : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j := by
    filter_upwards [hβ8] with j hb
    have ht0 : (0 : ℝ) ≤ (t j : ℝ) := Nat.cast_nonneg _
    have h8 : (t j : ℝ) ≤ ((8 * t j : ℕ) : ℝ) := by
      push_cast
      linarith only [ht0]
    exact (pow_le_pow_left₀ ht0 h8 300).trans hb
  obtain ⟨η, hη0, hη⟩ := exists_errors_tendsto_zero
    (Q := fun j ε => ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        |torusPair F_sc ℓ_conf M₁ K β_sc m x - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
          ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x|)
    (fun j ε ε' hQ hεε' m hm x hw1 hw2 =>
      (hQ m hm x hw1 hw2).trans (mul_le_mul_of_nonneg_right hεε' (abs_nonneg _)))
    (su2_carry_at_every_size_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8 hσ0 hstep)
  refine ⟨t, η, htmono, httop, hβ300, hη0, ?_⟩
  filter_upwards [hη] with j hj
  exact Filter.eventually_atTop.mpr ⟨j, fun m hm x hw1 hw2 => hj m hm x hw1 hw2⟩

/-- THE CARRY OF SU(2) FROM THE STEPS BEYOND THE REACH, ALONG A SCHEDULE OF TWO LOOPS. Along
every faithful schedule of two loops with first coupling at least twice the slope of one loop,
corrections at least minus that slope and tending to zero: the steps beyond the reach of the
law give the carry `TwoPointCarry`. -/
theorem su2_twoPointCarry_of_steps_beyond_reach_twoLoop (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    TwoPointCarry F_sc ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have h1 := one_loop_relation_twoLoop F_sc hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have e : (11 / (24 * π ^ 2))⁻¹ / F_sc.c_R = 1 / (11 / (24 * π ^ 2) * 4) := by
    rw [hcR, one_div, mul_inv]
    exact div_eq_mul_inv _ _
  rw [e] at h1
  exact su2_twoPointCarry_of_steps_beyond_reach F_sc hplaq hℓ K h1 h

end

end Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
