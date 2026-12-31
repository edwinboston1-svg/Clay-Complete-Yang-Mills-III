/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
/-!
# A smooth lift is of the order of the spacing at every link and in its sum over the coarse links

Namespace
`Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`LevelChain`, `gaugedPot` (roots 2773, 2775): the potentials of a chain of block averages with
its currents, in the gauge of the lifts from the coarsest level down; `FieldSizes` (root 2775): the
curl, current and link norms of a field; `powNorm`, `gradPow` (root 2771); `TreeLift`,
`exists_treeLift`, `topCorner` (roots 2798, 2805): the lift of one coarse link in the tree gauge;
`liftAmp`, `liftRate` (root 2780), `chainConst` (root 2773).

## What it proves

1. `abs_linPlaqCurl_le_of_sizes`: THE LARGEST CURL OF A FIELD FROM ITS THREE SIZES: in the Landau
   gauge the increments are small in the fourth power, and the curl reads the increments alone.
   `abs_gaugedPot_succ_le`: the potential of the finer level at a link is half the largest value of
   the coarser one, plus the currents and the curls of the two levels.
2. `abs_gaugedPot_link_le`: THE POTENTIAL OF THE LIFT OF ONE COARSE LINK, `i` LEVELS DOWN, IS AT
   EVERY LINK AT MOST `(1 + i supNum) 2 ^ (-i)`, with the number `supNum` of the sharpnesses alone:
   the order of the spacing, up to the number of the levels. `exists_treeLift_sup`: the lift in the
   tree gauge of root 2805 with this bound of its smooth part.
3. `siteInfDist_topBlock_le`, `siteInfDist_le_topCorner`: the distance of two coarse sites is
   at most the distance of their corners on the fine lattice in the unit of the coarse one,
   plus one. `sum_topCorner_exp_le`: the sum over the coarse links of an exponential of the
   distance to a fine site.
4. `smoothNum S₀ γ s m`, `sum_abs_smooth_le`: THE SUM OF THE SMOOTH LIFTS OF ALL THE COARSE LINKS AT
   ONE FINE LINK is a power of the number of the levels times the spacing.
   `exists_smoothNum_le`: it is at most any `ε > 0` from some number of levels on.

## The row

Root 2780 has the curl, the current and the link norms of the lift of one coarse link through a
chain, each in a power norm, with exponential tails; its value at one link is read there through
the square norm, which is of the order `2 ^ m`. The background of a coarse field through a chain is
the sum of the lifts of all its links, and it enters the exponential at one fine link: here the
value of that sum is of the order `m ^ 5 2 ^ (-m)`.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`pw_const.cjs` beside the module's text in the working folder):
`supNum = 31864 liftAmp + 785 √chainConst / amin = 10 ^ 19.45`; `smoothNum` at `S₀ = √chainConst`,
`γ = liftRate`, `s = supNum` is `10 ^ 73` at `m = 1`, at most `1 / 8` from `m = 288` on, at most
`1 / 16` from `m = 289` on, and `10 ^ (-1042)` at `m = 3765`, the number of steps of root 2804.
AGAINST THE QUANTITY IT IS USED WITH: a coarse field within `r₀` of the unit has a background within
`2 r₀ smoothNum` of the unit at the finest level, against `r₀`: the ratio is at most `1 / 8`.

## The controls

`i = 0`: the bound reads `1`, the value at the link itself. One coarse link alone: the sum is one
lift, at most `(1 + m s) 2 ^ (-m)`. The number of the levels zero is outside `sum_abs_smooth_le`
(`1 ≤ m`).

## The field it works towards

The members `two`, `three` of the class of a level (`LevelBounds`, root 2727; the plan page of the
wall, section 24.83) at every level, with constants free of the level: the background of a coarse
field in the ball of the class stays in a smaller ball, up to a gauge change. Through
`su2_chartModulusOfLevelWeights` (root 2727) this is the chart modulus of the weight of every level
(the ingredient (iii-a) of root 845), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root
2371), the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`abs_le_add_of_sq_le_par`; `sq_le_sq_of_abs_bound`; `sum_mask_le`; `abs_le_powNorm_four`;
`abs_curl_le_four`; `linPlaqCurl_sub_grad`; `abs_increment_le_gradPow`;
`abs_linPlaqCurl_le_gradPow`; `abs_linPlaqCurl_le_of_sizes`; `card_blockPlaq_le`;
`blockCurlSq_le`; `abs_gaugedPot_succ_le`; `supNum`; `supNum_nonneg`; `abs_gaugedPot_link_le`;
`exists_treeLift_sup`; `topBlock`; `siteInfDist_topBlock_le`; `topBlock_topCorner`;
`siteInfDist_le_topCorner`; `sum_topCorner_exp_le`; `sum_abs_tail_le`; `smoothNum`;
`abs_le_smooth_exp`; `sum_abs_smooth_le`; `exists_smoothNum_le`.

## The domain of the statements

Every box, every number of levels, every sequence of sharpnesses between `amin > 0` and `amax`.
-/

set_option autoImplicit false

namespace Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
open Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D scaleBox4D_apply)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_symm)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
  (latticeGrad4D trilinearHalfLinkLift4D shiftSiteByMask maskAnd4D)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
  (gaugedPot gaugeSeq gaugedPot_zero stapAvg_gaugedPot_succ gaugedPot_chain
    linPlaqCurl_gaugedPot)
open Aperanton.GaugeAgainstTheLiftOfTheStapledAverage4D (blockCurlSq exists_gauge_against_lift)
open Aperanton.WeightedGaugeAgainstTheLift4D (lift_sq_le lift_curl_sq_le)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (LevelChain chainConst slopeCap slopeCap_pos)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (link_chain_decay exists_linear_levelChain)
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
  (powNorm powNorm_four gradPow shiftDiffNorm shiftDiffNorm_nonneg)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (coordStep)
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
  (shiftSite4D_eq_add_coordStep)
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
  (linPlaqCurl_sub_fields)
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D
  (FieldSizes exists_landau_gauge_norms)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (tailedLift_gaugedPot liftAmp liftAmp_pos liftRate sum_links_exp_le)
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
  (topCorner)
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
  (TreeLift treeLift_of_levelChain)

/-! ## Section 1. Elementary forms -/

/-- A number whose square is below the sum of two squares with every free parameter is below the
    sum of the two numbers. -/
theorem abs_le_add_of_sq_le_par {z y K : ℝ} (hy : 0 < y) (hK : 0 < K)
    (h : ∀ θ : ℝ, 0 < θ → z ^ 2 ≤ (1 + θ) * y ^ 2 + (1 + 1 / θ) * K ^ 2) : |z| ≤ y + K := by
  have h1 := h (K / y) (div_pos hK hy)
  have e1 : K / y * y ^ 2 = K * y := by
    rw [div_mul_eq_mul_div, div_eq_iff hy.ne']
    ring
  have e2 : 1 / (K / y) * K ^ 2 = y * K := by
    rw [one_div_div, div_mul_eq_mul_div, div_eq_iff hK.ne']
    ring
  rw [add_mul, add_mul, e1, e2] at h1
  refine abs_le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (add_pos hy hK).le
  ring

theorem sq_le_sq_of_abs_bound {x c : ℝ} (h : |x| ≤ c) : x ^ 2 ≤ c ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- A sum over the sixteen masks. -/
theorem sum_mask_le {f : (Fin 4 → Bool) → ℝ} {B : ℝ} (h : ∀ ζ, f ζ ≤ B) :
    ∑ ζ, f ζ ≤ 16 * B := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  refine (Finset.sum_le_card_nsmul _ _ B fun ζ _ ↦ h ζ).trans (le_of_eq ?_)
  rw [Finset.card_univ, hc16, nsmul_eq_mul]
  norm_num

/-- A value of a function is at most its norm in the fourth power. -/
theorem abs_le_powNorm_four {X : Type*} [Fintype X] (f : X → ℝ) (x : X) :
    |f x| ≤ powNorm 4 f := by
  rw [powNorm_four]
  have h1 : f x ^ 4 ≤ ∑ x, f x ^ 4 :=
    Finset.single_le_sum (f := fun x ↦ f x ^ 4) (fun i _ ↦ by positivity) (Finset.mem_univ x)
  refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
  have e : (|f x| ^ 2) ^ 2 = f x ^ 4 := by
    rw [sq_abs]
    ring
  rw [e]
  exact h1

/-! ## Section 2. The largest curl of a field from its three sizes -/

section Curls

variable {N : Fin 4 → ℕ}

/-- The curl of a field whose values are at most `H`. -/
theorem abs_curl_le_four {f : Link4D N → ℝ} {H : ℝ} (hH : ∀ ℓ, |f ℓ| ≤ H) (P : Plaquette4D N) :
    |linPlaqCurl f P| ≤ 4 * H := by
  have a1 := abs_le.mp (hH (P.1, P.2.1.1))
  have a2 := abs_le.mp (hH (shiftSite4D P.1 P.2.1.1, P.2.1.2))
  have a3 := abs_le.mp (hH (shiftSite4D P.1 P.2.1.2, P.2.1.1))
  have a4 := abs_le.mp (hH (P.1, P.2.1.2))
  change |f (P.1, P.2.1.1) + f (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
    f (shiftSite4D P.1 P.2.1.2, P.2.1.1) - f (P.1, P.2.1.2)| ≤ 4 * H
  exact abs_le.mpr ⟨by linarith [a1.1, a2.1, a3.2, a4.2], by linarith [a1.2, a2.2, a3.1, a4.1]⟩

/-- The curl does not change when a gradient is subtracted. -/
theorem linPlaqCurl_sub_grad (v : Link4D N → ℝ) (φ : Site4D N → ℝ) (P : Plaquette4D N) :
    linPlaqCurl (v - latticeGrad4D φ) P = linPlaqCurl v P := by
  have h : shiftSite4D (shiftSite4D P.1 P.2.1.1) P.2.1.2 =
      shiftSite4D (shiftSite4D P.1 P.2.1.2) P.2.1.1 := shiftSite4D_comm P.1 (ne_of_lt P.2.2)
  change (v (P.1, P.2.1.1) - (φ (shiftSite4D P.1 P.2.1.1) - φ P.1)) +
      (v (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
        (φ (shiftSite4D (shiftSite4D P.1 P.2.1.1) P.2.1.2) - φ (shiftSite4D P.1 P.2.1.1))) -
      (v (shiftSite4D P.1 P.2.1.2, P.2.1.1) -
        (φ (shiftSite4D (shiftSite4D P.1 P.2.1.2) P.2.1.1) - φ (shiftSite4D P.1 P.2.1.2))) -
      (v (P.1, P.2.1.2) - (φ (shiftSite4D P.1 P.2.1.2) - φ P.1)) =
    v (P.1, P.2.1.1) + v (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      v (shiftSite4D P.1 P.2.1.2, P.2.1.1) - v (P.1, P.2.1.2)
  rw [h]
  ring

variable [∀ μ, NeZero (N μ)]

/-- An increment of a field is at most the norm of the increments in the fourth power. -/
theorem abs_increment_le_gradPow (Y : Link4D N → ℝ) (x : Site4D N) (μ ν : Fin 4) :
    |Y (shiftSite4D x μ, ν) - Y (x, ν)| ≤ gradPow 4 Y := by
  have h1 : |‖Y (x + coordStep μ, ν) - Y (x, ν)‖| ≤
      powNorm 4 fun x : Site4D N ↦ ‖Y (x + coordStep μ, ν) - Y (x, ν)‖ :=
    abs_le_powNorm_four (fun x : Site4D N ↦ ‖Y (x + coordStep μ, ν) - Y (x, ν)‖) x
  have h2 : shiftDiffNorm 4 (fun x : Site4D N ↦ Y (x, ν)) (coordStep μ) ≤ gradPow 4 Y := by
    have k1 : shiftDiffNorm 4 (fun x : Site4D N ↦ Y (x, ν)) (coordStep μ) ≤
        ∑ μ, shiftDiffNorm 4 (fun x : Site4D N ↦ Y (x, ν)) (coordStep μ) :=
      Finset.single_le_sum
        (f := fun μ ↦ shiftDiffNorm 4 (fun x : Site4D N ↦ Y (x, ν)) (coordStep μ))
        (fun _ _ ↦ shiftDiffNorm_nonneg 4 _ _) (Finset.mem_univ μ)
    have k2 : ∑ μ, shiftDiffNorm 4 (fun x : Site4D N ↦ Y (x, ν)) (coordStep μ) ≤
        ∑ ν, ∑ μ, shiftDiffNorm 4 (fun x : Site4D N ↦ Y (x, ν)) (coordStep μ) :=
      Finset.single_le_sum
        (f := fun ν ↦ ∑ μ, shiftDiffNorm 4 (fun x : Site4D N ↦ Y (x, ν)) (coordStep μ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ shiftDiffNorm_nonneg 4 _ _) (Finset.mem_univ ν)
    exact k1.trans k2
  rw [abs_norm, Real.norm_eq_abs] at h1
  rw [shiftSite4D_eq_add_coordStep]
  exact h1.trans h2

theorem abs_linPlaqCurl_le_gradPow (Y : Link4D N → ℝ) (P : Plaquette4D N) :
    |linPlaqCurl Y P| ≤ 2 * gradPow 4 Y := by
  have h1 := abs_increment_le_gradPow Y P.1 P.2.1.1 P.2.1.2
  have h2 := abs_increment_le_gradPow Y P.1 P.2.1.2 P.2.1.1
  have e : linPlaqCurl Y P = (Y (shiftSite4D P.1 P.2.1.1, P.2.1.2) - Y (P.1, P.2.1.2)) -
      (Y (shiftSite4D P.1 P.2.1.2, P.2.1.1) - Y (P.1, P.2.1.1)) := by
    change Y (P.1, P.2.1.1) + Y (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      Y (shiftSite4D P.1 P.2.1.2, P.2.1.1) - Y (P.1, P.2.1.2) = _
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **THE LARGEST CURL OF A FIELD FROM ITS THREE SIZES**: in the Landau gauge the increments are
    small in the fourth power, and the curl reads the increments alone. -/
theorem abs_linPlaqCurl_le_of_sizes {v : Link4D N → ℝ} {n a b c : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ (N μ : ℝ)) (h : FieldSizes v a b c) (P : Plaquette4D N) :
    |linPlaqCurl v P| ≤ 2 * (4 * a / n + 24 * b) := by
  have hΛ : ∀ μ, (N μ : ℝ) ≤ (∑ μ, (N μ : ℝ)) / n * n := fun μ ↦ by
    rw [div_mul_cancel₀ _ hn.ne']
    exact Finset.single_le_sum (f := fun μ ↦ (N μ : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.mem_univ μ)
  obtain ⟨φ, -, -, -, -, h4⟩ := exists_landau_gauge_norms hn hN hΛ h
  rw [← linPlaqCurl_sub_grad v φ P]
  exact (abs_linPlaqCurl_le_gradPow _ P).trans (mul_le_mul_of_nonneg_left h4 zero_le_two)

end Curls

/-! ## Section 3. One step of the potentials in the gauge of the lifts, at every link -/

section Step

theorem card_blockPlaq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc) :
    (blockPlaqFinset hNf w).card ≤ 96 := by
  let f : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → Plaquette4D Nf :=
    fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
  have hsub : blockPlaqFinset hNf w ⊆ Finset.univ.image f := fun q hq ↦ by
    have hw : ((blockSiteEquiv hNf).symm q.1).1 = w := (Finset.mem_filter.mp hq).2
    refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm q.1).2, q.2),
      Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm q.1).2 = q.1
      rw [← hw]
      exact (blockSiteEquiv hNf).apply_symm_apply q.1
    · rfl
  have hc : Fintype.card ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) = 96 := by
    decide
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))

/-- The squared curls of a block from their largest value. -/
theorem blockCurlSq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (B : Link4D Nf → ℝ) (z : Site4D Nc) {c : ℝ}
    (h : ∀ (ξ : Fin 4 → Bool) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}),
      linPlaqCurl B (blockSite4D (Nf := Nf) z ξ, pq) ^ 2 ≤ c) (hc : 0 ≤ c) :
    blockCurlSq hNf B z ≤ 96 * c := by
  have hq : ∀ q ∈ blockPlaqFinset hNf z, linPlaqCurl B q ^ 2 ≤ c := fun q hq ↦ by
    have hw : ((blockSiteEquiv hNf).symm q.1).1 = z := (Finset.mem_filter.mp hq).2
    have e1 : blockSite4D (Nf := Nf) z ((blockSiteEquiv hNf).symm q.1).2 = q.1 := by
      rw [← hw]
      exact (blockSiteEquiv hNf).apply_symm_apply q.1
    have k := h ((blockSiteEquiv hNf).symm q.1).2 q.2
    rw [e1] at k
    exact k
  unfold blockCurlSq
  refine (Finset.sum_le_card_nsmul _ _ c hq).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_blockPlaq_le hNf z) hc

variable (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]

/-- **THE POTENTIAL OF THE FINER LEVEL AT A LINK IS HALF THE LARGEST VALUE OF THE COARSER ONE, PLUS
    THE CURRENTS AND THE CURLS** of the two levels. -/
theorem abs_gaugedPot_succ_le (u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) {a : ℝ}
    {h : Link4D (scaleBox4D i Nc) → ℝ}
    (hu : u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + a⁻¹ • h) {X H c₁ c₀ : ℝ}
    (hX0 : 0 < X) (hH0 : 0 ≤ H) (hc10 : 0 < c₁) (hc00 : 0 ≤ c₀)
    (hX : ∀ ℓ, |gaugedPot Nc u i ℓ| ≤ X) (hH : ∀ ℓ, |(a⁻¹ • h) ℓ| ≤ H)
    (hc₁ : ∀ P, |linPlaqCurl (u (i + 1)) P| ≤ c₁) (hc₀ : ∀ P, |linPlaqCurl (u i) P| ≤ c₀)
    (e : Link4D (scaleBox4D (i + 1) Nc)) :
    |gaugedPot Nc u (i + 1) e| ≤ (X + H) / 2 + (373 * c₁ + 98 * (c₀ + 4 * H)) := by
  have hNf : ∀ μ : Fin 4, scaleBox4D (i + 1) Nc μ = 2 * scaleBox4D i Nc μ := fun _ ↦ rfl
  obtain ⟨z, hz⟩ : ∃ z, z = ((blockSiteEquiv hNf).symm e.1).1 := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ((blockSiteEquiv hNf).symm e.1).2 := ⟨_, rfl⟩
  have he : (blockSite4D (Nf := scaleBox4D (i + 1) Nc) z ξ, e.2) = e := by
    rw [hz, hξ]
    exact Prod.ext ((blockSiteEquiv hNf).apply_symm_apply e.1) rfl
  obtain ⟨w, hw⟩ : ∃ w : Link4D (scaleBox4D i Nc) → ℝ, w = gaugedPot Nc u i - a⁻¹ • h :=
    ⟨_, rfl⟩
  have hw' : stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + latticeGrad4D (gaugeSeq Nc u i) =
      w := by
    rw [hw, ← stapAvg_gaugedPot_succ, eq_sub_iff_add_eq]
    exact (gaugedPot_chain Nc u i hu).symm
  have key : ∀ θ : ℝ, 0 < θ → gaugedPot Nc u (i + 1) e ^ 2 ≤
      (1 + θ) * trilinearHalfLinkLift4D hNf w e ^ 2 +
        (1 + 1 / θ) * (1444 * blockCurlSq hNf (u (i + 1)) z +
          1572 * blockCurlSq hNf (trilinearHalfLinkLift4D hNf w) z) := fun θ hθ ↦ by
    have k : gaugedPot Nc u (i + 1) (blockSite4D (Nf := scaleBox4D (i + 1) Nc) z ξ, e.2) ^ 2 ≤
        (1 + θ) * trilinearHalfLinkLift4D hNf (stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) +
          latticeGrad4D (gaugeSeq Nc u i))
            (blockSite4D (Nf := scaleBox4D (i + 1) Nc) z ξ, e.2) ^ 2 +
          (1 + 1 / θ) * (1444 * blockCurlSq hNf (u (i + 1)) z +
            1572 * blockCurlSq hNf (trilinearHalfLinkLift4D hNf
              (stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) +
                latticeGrad4D (gaugeSeq Nc u i))) z) :=
      (Classical.choose_spec (exists_gauge_against_lift (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) hNf (u (i + 1)) (gaugeSeq Nc u i))).2.2 z ξ e.2 hθ
    rw [hw', he] at k
    exact k
  have hwb : ∀ ℓ, |w ℓ| ≤ X + H := fun ℓ ↦ by
    rw [hw]
    change |gaugedPot Nc u i ℓ - (a⁻¹ • h) ℓ| ≤ X + H
    exact (abs_sub _ _).trans (add_le_add (hX ℓ) (hH ℓ))
  have l1 : trilinearHalfLinkLift4D hNf w e ^ 2 ≤ ((X + H) / 2) ^ 2 := by
    have k := lift_sq_le hNf w z ξ e.2
    rw [he] at k
    have hs : ∑ ζ : Fin 4 → Bool,
        w (shiftSiteByMask z (maskAnd4D (Function.update ξ e.2 false) ζ), e.2) ^ 2 ≤
          16 * (X + H) ^ 2 := sum_mask_le fun ζ ↦ sq_le_sq_of_abs_bound (hwb _)
    have e1 : ((X + H) / 2) ^ 2 = 1 / 64 * (16 * (X + H) ^ 2) := by ring
    rw [e1]
    exact k.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have l2 : blockCurlSq hNf (u (i + 1)) z ≤ 96 * c₁ ^ 2 :=
    blockCurlSq_le hNf _ z (fun ξ pq ↦ sq_le_sq_of_abs_bound (hc₁ _)) (sq_nonneg _)
  have hwc : ∀ P, |linPlaqCurl w P| ≤ c₀ + 4 * H := fun P ↦ by
    rw [hw, linPlaqCurl_sub_fields, linPlaqCurl_gaugedPot]
    exact (abs_sub _ _).trans (add_le_add (hc₀ P) (abs_curl_le_four hH P))
  have l3 : blockCurlSq hNf (trilinearHalfLinkLift4D hNf w) z ≤
      96 * (1 / 16 * (c₀ + 4 * H) ^ 2) :=
    blockCurlSq_le hNf _ z (fun ξ pq ↦ by
      have hs : ∑ ζ : Fin 4 → Bool, linPlaqCurl w (shiftSiteByMask z (maskAnd4D
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ), pq) ^ 2 ≤
            16 * (c₀ + 4 * H) ^ 2 := sum_mask_le fun ζ ↦ sq_le_sq_of_abs_bound (hwc _)
      refine (lift_curl_sq_le hNf w z ξ pq).trans
        ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans (le_of_eq ?_))
      ring) (by positivity)
  have h3 : 0 ≤ c₀ + 4 * H := by linarith
  have hK : 0 < 373 * c₁ + 98 * (c₀ + 4 * H) := by linarith
  refine abs_le_add_of_sq_le_par (by linarith) hK fun θ hθ ↦ (key θ hθ).trans ?_
  have h1 : 0 ≤ 1 + θ := by linarith
  have h2 : 0 ≤ 1 + 1 / θ := by positivity
  refine add_le_add (mul_le_mul_of_nonneg_left l1 h1) (mul_le_mul_of_nonneg_left ?_ h2)
  have h4 := mul_nonneg hc10.le h3
  have e2 : (373 * c₁ + 98 * (c₀ + 4 * H)) ^ 2 = 139129 * c₁ ^ 2 +
      73108 * (c₁ * (c₀ + 4 * H)) + 9604 * (c₀ + 4 * H) ^ 2 := by ring
  rw [e2]
  linarith [sq_nonneg c₁, sq_nonneg (c₀ + 4 * H)]

/-- The number of the growth of the potential of the lift of one link, in the unit of the spacing,
    from level to level. -/
def supNum (amin amax : ℝ) : ℝ :=
  31864 * liftAmp amin amax + 785 * (√(chainConst amin amax) / amin)

theorem supNum_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) :
    0 ≤ supNum amin amax := by
  have hA := liftAmp_pos h0 h01
  unfold supNum
  positivity

/-- **THE POTENTIAL OF THE LIFT OF ONE COARSE LINK, `i` LEVELS DOWN, IS AT EVERY LINK AT MOST
    `(1 + i s) 2 ^ (-i)`**, with a number `s` of the sharpnesses alone. -/
theorem abs_gaugedPot_link_le {J : ℕ} (hJ : 1 ≤ J) {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (hc : LevelChain Nc J aSeq h u)
    {amin amax : ℝ} (h0 : 0 < amin) (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax)
    {e₀ : Link4D Nc} (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) :
    ∀ i, i ≤ J → ∀ e, |gaugedPot Nc u i e| ≤ (1 + i * supNum amin amax) * (1 / 2) ^ i := by
  have h01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  have hA := liftAmp_pos h0 h01
  have hS := Real.sqrt_nonneg (chainConst amin amax)
  have hsup := supNum_nonneg h0 h01
  have hcap := slopeCap_pos h0 h01
  have hcurl : ∀ i, i ≤ J → ∀ P,
      |linPlaqCurl (u i) P| ≤ 56 * liftAmp amin amax * (1 / 2) ^ i := fun i hi P ↦ by
    have t := (tailedLift_gaugedPot Nc hJ hc h0 ha hi hu0).size
    have hN : ∀ μ, ((2 : ℝ) ^ i) ≤ (scaleBox4D i Nc μ : ℝ) := fun μ ↦ by
      have h1 : 1 ≤ Nc μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Nc μ))
      have h2 : 2 ^ i ≤ 2 ^ i * Nc μ := Nat.le_mul_of_pos_right _ h1
      rw [scaleBox4D_apply]
      exact_mod_cast h2
    have k := abs_linPlaqCurl_le_of_sizes (by positivity) hN t P
    rw [linPlaqCurl_gaugedPot] at k
    refine k.trans (le_of_eq ?_)
    have e1 : ((1 : ℝ) / 2) ^ i = 1 / 2 ^ i := _root_.one_div_pow 2 i
    rw [e1]
    ring
  intro i
  induction i with
  | zero =>
    intro _ e
    rw [gaugedPot_zero, hu0, pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
    by_cases he : e = e₀
    · rw [he, Pi.single_eq_same, abs_one]
    · have e1 : (Pi.single e₀ (1 : ℝ) : Link4D Nc → ℝ) e = 0 := Pi.single_eq_of_ne he _
      refine (congrArg abs e1).le.trans ?_
      rw [abs_zero]
      exact zero_le_one
  | succ i ih =>
    intro hi e
    have hi' : i < J := hi
    have hq : (0 : ℝ) < (1 / 2) ^ i := by positivity
    have hai := ha i hi'
    have ha0 : 0 < aSeq i := h0.trans_le hai.1
    have hH : ∀ ℓ, |((aSeq i)⁻¹ • h i) ℓ| ≤
        √(chainConst amin amax) / amin * (1 / 2) ^ i := fun ℓ ↦ by
      change |(aSeq i)⁻¹ * h i ℓ| ≤ _
      have k1 : |h i ℓ| ≤ (1 / 2) ^ i * √(chainConst amin amax) :=
        (link_chain_decay Nc hJ hc h0 ha e₀ hu0 hi'.le ℓ).1.trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hS
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hq.le)
      have k2 : (aSeq i)⁻¹ ≤ amin⁻¹ := inv_anti₀ h0 hai.1
      rw [abs_mul, abs_of_pos (inv_pos.mpr ha0)]
      refine (mul_le_mul k2 k1 (abs_nonneg _) (inv_pos.mpr h0).le).trans (le_of_eq ?_)
      rw [div_eq_mul_inv]
      ring
    have k := abs_gaugedPot_succ_le Nc u i (hc.rel i hi')
      (X := (1 + i * supNum amin amax) * (1 / 2) ^ i)
      (H := √(chainConst amin amax) / amin * (1 / 2) ^ i)
      (c₁ := 56 * liftAmp amin amax * (1 / 2) ^ (i + 1))
      (c₀ := 56 * liftAmp amin amax * (1 / 2) ^ i) (by positivity) (by positivity)
      (by positivity) (by positivity) (ih hi'.le) hH (hcurl (i + 1) hi) (hcurl i hi'.le) e
    refine k.trans (le_of_eq ?_)
    unfold supNum
    push_cast
    rw [pow_succ]
    ring

end Step

/-- **THE LIFT IN THE TREE GAUGE WITH THE POINTWISE BOUND OF ITS SMOOTH PART.** -/
theorem exists_treeLift_sup {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A : ℕ → Fin 4 → ℕ}
    [∀ i μ, NeZero (A i μ)] (hA : A = fun i ↦ scaleBox4D i Nc) {J : ℕ} (hJ : 1 ≤ J)
    {bSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (e₀ : Link4D (A 0)) :
    ∃ (h v : ∀ i : ℕ, Link4D (A i) → ℝ) (χ : ∀ i : ℕ, Site4D (A i) → ℝ)
      (c : ∀ i : ℕ, Site4D (A i)),
      TreeLift A J bSeq (liftAmp amin amax) √(chainConst amin amax) (liftRate amin amax) e₀
        h v χ c ∧
      ∀ i, i ≤ J → ∀ ℓ, |v i ℓ| ≤ (1 + i * supNum amin amax) * (1 / 2) ^ i := by
  subst hA
  obtain ⟨H, U, hHU⟩ := exists_linear_levelChain Nc (aSeq := fun i ↦ bSeq (J - 1 - i))
    (fun i ↦ h0.trans_le (hb _).1) J
  obtain ⟨hu0, hc⟩ := hHU (Pi.single e₀ (1 : ℝ))
  exact ⟨_, _, _, _, treeLift_of_levelChain Nc hJ h0 hb e₀ hc hu0,
    abs_gaugedPot_link_le Nc hJ hc h0 (fun _ _ ↦ hb _) hu0⟩

/-! ## Section 4. The coarse site below a fine one, and sums over the coarse links -/

section Sums

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- The coarse site of the block that a fine site lies in, `m` levels below. -/
def topBlock (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    (m : ℕ) → Site4D (N (k + m)) → Site4D (N k)
  | 0 => fun x ↦ x
  | m + 1 => fun x ↦ topBlock hN k m (fineBlock4D (hN (k + m)) x)

/-- **THE DISTANCE OF THE COARSE SITES FROM THE DISTANCE ON THE FINE LATTICE** in the unit of the
    coarse one. -/
theorem siteInfDist_topBlock_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    ∀ (m : ℕ) (x : Site4D (N (k + m))) (p : Site4D (N k)),
      (siteInfDist (topBlock N hN k m x) p : ℝ) ≤
        (siteInfDist x (topCorner N k m p) : ℝ) / 2 ^ m + (1 - 1 / 2 ^ m) := by
  intro m
  induction m with
  | zero =>
    intro x p
    change (siteInfDist x p : ℝ) ≤ (siteInfDist x p : ℝ) / 2 ^ 0 + (1 - 1 / 2 ^ 0)
    rw [pow_zero, div_one, div_one, sub_self]
    exact (add_zero _).symm.le
  | succ m ih =>
    intro x p
    have k1 := ih (fineBlock4D (hN (k + m)) x) p
    have k2 := siteInfDist_fineBlock4D_le_half_add_one (hN (k + m)) x
      (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m p))
    rw [fineBlock4D_dblSite4D] at k2
    have k3 : (2 : ℝ) * (siteInfDist (fineBlock4D (hN (k + m)) x) (topCorner N k m p) : ℝ) ≤
        (siteInfDist x (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m p)) : ℝ) + 1 := by
      exact_mod_cast k2
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    have k4 := div_le_div_of_nonneg_right k3 (mul_pos two_pos hp).le
    change (siteInfDist (topBlock N hN k m (fineBlock4D (hN (k + m)) x)) p : ℝ) ≤
      (siteInfDist x (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m p)) : ℝ) / 2 ^ (m + 1) +
        (1 - 1 / 2 ^ (m + 1))
    refine k1.trans ?_
    have e1 : (siteInfDist (fineBlock4D (hN (k + m)) x) (topCorner N k m p) : ℝ) / 2 ^ m =
        2 * (siteInfDist (fineBlock4D (hN (k + m)) x) (topCorner N k m p) : ℝ) /
          (2 * 2 ^ m) := (mul_div_mul_left _ _ two_ne_zero).symm
    have e2 : (1 : ℝ) / 2 ^ m = 2 / (2 * 2 ^ m) := by
      rw [← mul_div_mul_left (1 : ℝ) (2 ^ m) two_ne_zero, mul_one]
    have e3 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    rw [e1, e2, e3]
    rw [add_div] at k4
    have e4 : (2 : ℝ) / (2 * 2 ^ m) = 1 / (2 * 2 ^ m) + 1 / (2 * 2 ^ m) := by
      rw [← add_div]
      norm_num
    rw [e4]
    linarith

/-- The coarse site below the corner of a coarse site is that site. -/
theorem topBlock_topCorner (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    ∀ (m : ℕ) (p : Site4D (N k)), topBlock N hN k m (topCorner N k m p) = p := by
  intro m
  induction m with
  | zero => exact fun _ ↦ rfl
  | succ m ih =>
    intro p
    change topBlock N hN k m (fineBlock4D (hN (k + m))
      (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m p))) = p
    rw [fineBlock4D_dblSite4D]
    exact ih p

/-- The distance of two coarse sites is at most the distance of their corners in the unit of the
    coarse lattice, plus one. -/
theorem siteInfDist_le_topCorner (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (p q : Site4D (N k)) : (siteInfDist p q : ℝ) ≤
      (siteInfDist (topCorner N k m p) (topCorner N k m q) : ℝ) / 2 ^ m + 1 := by
  have h := siteInfDist_topBlock_le N hN k m (topCorner N k m p) q
  rw [topBlock_topCorner] at h
  have hp : (0 : ℝ) < 1 / 2 ^ m := by positivity
  linarith

/-- **THE SUM OVER THE COARSE LINKS OF AN EXPONENTIAL OF THE DISTANCE TO A FINE SITE.** -/
theorem sum_topCorner_exp_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : Site4D (N (k + m))) :
    ∑ ℓ : Link4D (N k), Real.exp (-(δ * ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m))) ≤
      12 * (16 / δ) ^ 4 := by
  have he : Real.exp δ ≤ 3 :=
    (Real.exp_le_exp.mpr hδ1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h1 : ∀ ℓ : Link4D (N k),
      Real.exp (-(δ * ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m))) ≤
        3 * Real.exp (-(δ * ((siteInfDist ℓ.1 (topBlock N hN k m x) : ℝ) / 1))) := fun ℓ ↦ by
    have k1 := siteInfDist_topBlock_le N hN k m x ℓ.1
    have hp : (0 : ℝ) < 1 / 2 ^ m := by positivity
    have k2 : δ * ((siteInfDist ℓ.1 (topBlock N hN k m x) : ℝ) / 1) ≤
        δ + δ * ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m) := by
      rw [div_one, siteInfDist_symm ℓ.1]
      have k3 := mul_le_mul_of_nonneg_left k1 hδ.le
      have k4 := mul_pos hδ hp
      linarith
    calc Real.exp (-(δ * ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m)))
        ≤ Real.exp (δ + -(δ * ((siteInfDist ℓ.1 (topBlock N hN k m x) : ℝ) / 1))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp δ * Real.exp (-(δ * ((siteInfDist ℓ.1 (topBlock N hN k m x) : ℝ) / 1))) :=
          Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(δ * ((siteInfDist ℓ.1 (topBlock N hN k m x) : ℝ) / 1))) :=
          mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun ℓ _ ↦ h1 ℓ).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_links_exp_le hδ hδ1 le_rfl (topBlock N hN k m x))
    (by norm_num)).trans (le_of_eq ?_)
  rw [mul_one]
  ring

/-- Values with an exponential tail in the unit of the coarse lattice: their sum over the coarse
    links. -/
theorem sum_abs_tail_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {k m : ℕ} {γ Q : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) (hQ : 0 ≤ Q) {f : Link4D (N k) → ℝ} {x : Site4D (N (k + m))}
    (h : ∀ ℓ, |f ℓ| ≤ Q * Real.exp (-(4 * γ *
      ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m)))) :
    ∑ ℓ, |f ℓ| ≤ Q * (12 * (16 / (4 * γ)) ^ 4) := by
  refine (Finset.sum_le_sum fun ℓ _ ↦ h ℓ).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_topCorner_exp_le N hN k m (by positivity) (by linarith) x) hQ

/-- The number of the sum of the smooth lifts over the coarse links. -/
def smoothNum (S₀ γ s : ℝ) (m : ℕ) : ℝ :=
  (S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m)) * (12 * (16 * (m / γ + 1)) ^ 4)

/-- **A VALUE SMALL AT EVERY PLACE AND WITH AN EXPONENTIAL TAIL IS UNDER ONE EXPONENTIAL WHOSE
    RANGE GROWS AS THE NUMBER OF THE LEVELS.** -/
theorem abs_le_smooth_exp {m : ℕ} (hm : 1 ≤ m) {S₀ γ s d y : ℝ} (hS : 0 ≤ S₀) (hγ : 0 < γ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (h1 : y ≤ (1 + m * s) * (1 / 2) ^ m)
    (h2 : y ≤ 2 ^ m * S₀ * Real.exp (-(4 * γ * d))) :
    y ≤ (S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m)) *
      Real.exp (-((m / γ + 1)⁻¹ * d)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 < (m : ℝ) / γ + 1 := by positivity
  have hq : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hP : 0 ≤ (1 + m * s) * (1 / 2) ^ m := by positivity
  have hex := Real.exp_pos (-(((m : ℝ) / γ + 1)⁻¹ * d))
  rcases le_total d (m / γ) with hdm | hdm
  · -- near: the exponential is at least a third
    have k1 : ((m : ℝ) / γ + 1)⁻¹ * d ≤ 1 := by
      rw [inv_mul_le_iff₀ hD]
      linarith
    have k2 : (1 : ℝ) ≤ 3 * Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)) := by
      have k3 : Real.exp (-1) ≤ Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)) :=
        Real.exp_le_exp.mpr (neg_le_neg k1)
      have k4 : (1 : ℝ) ≤ 3 * Real.exp (-1) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1), one_mul]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      linarith
    have k5 := le_mul_of_one_le_right hP k2
    have k6 : 0 ≤ S₀ * (1 / 2) ^ m * Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)) := by positivity
    rw [add_mul]
    linarith
  · -- far: half of the tail beats the powers of two
    have k1 : (m : ℝ) ≤ γ * d := by
      rw [div_le_iff₀ hγ] at hdm
      linarith
    have k2 : Real.exp (-(m : ℝ)) ≤ (1 / 2) ^ m := by
      have k3 : (2 : ℝ) ^ m ≤ Real.exp m := by
        have k4 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        have k5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) k4 m
        rwa [← Real.exp_nat_mul, mul_one] at k5
      rw [Real.exp_neg, _root_.one_div_pow, one_div]
      exact inv_anti₀ (by positivity) k3
    have k3 : ((m : ℝ) / γ + 1)⁻¹ * d ≤ γ * d := by
      refine mul_le_mul_of_nonneg_right ?_ hd
      rw [inv_le_comm₀ hD hγ]
      have : γ⁻¹ ≤ (m : ℝ) / γ := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (inv_pos.mpr hγ).le hm1
      linarith
    have k4 : Real.exp (-(4 * γ * d)) ≤
        (1 / 2) ^ m * (1 / 2) ^ m * Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)) := by
      have e1 : -(4 * γ * d) = -(γ * d) + -(γ * d) + -(2 * (γ * d)) := by ring
      rw [e1, Real.exp_add, Real.exp_add]
      have k5 : Real.exp (-(γ * d)) ≤ (1 / 2) ^ m :=
        (Real.exp_le_exp.mpr (neg_le_neg k1)).trans k2
      have k6 : Real.exp (-(2 * (γ * d))) ≤ Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)) := by
        have := mul_nonneg hγ.le hd
        exact Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (mul_le_mul k5 k5 (Real.exp_pos _).le hq.le) k6 (Real.exp_pos _).le
        (mul_nonneg hq.le hq.le)
    have k7 := h2.trans (mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 2 ^ m * S₀))
    have e2 : 2 ^ m * S₀ * ((1 / 2) ^ m * (1 / 2) ^ m *
        Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d))) =
          S₀ * (1 / 2) ^ m * Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)) := by
      have e3 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      calc 2 ^ m * S₀ * ((1 / 2) ^ m * (1 / 2) ^ m * Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)))
          = (2 ^ m * (1 / 2) ^ m) * (S₀ * (1 / 2) ^ m *
              Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d))) := by ring
        _ = S₀ * (1 / 2) ^ m * Real.exp (-(((m : ℝ) / γ + 1)⁻¹ * d)) := by rw [e3, one_mul]
    rw [e2] at k7
    have k8 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hP) hex.le
    rw [add_mul]
    linarith

/-- **THE SUM OF THE SMOOTH LIFTS OF ALL THE COARSE LINKS AT ONE FINE LINK**: a power of the number
    of the levels times the spacing. -/
theorem sum_abs_smooth_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {k m : ℕ} (hm : 1 ≤ m)
    {S₀ γ s : ℝ} (hS : 0 ≤ S₀) (hγ : 0 < γ) (hs : 0 ≤ s) {f : Link4D (N k) → ℝ}
    {x : Site4D (N (k + m))} (h1 : ∀ ℓ, |f ℓ| ≤ (1 + m * s) * (1 / 2) ^ m)
    (h2 : ∀ ℓ, |f ℓ| ≤ 2 ^ m * S₀ * Real.exp (-(4 * γ *
      ((siteInfDist x (topCorner N k m ℓ.1) : ℝ) / 2 ^ m)))) :
    ∑ ℓ, |f ℓ| ≤ smoothNum S₀ γ s m := by
  have hD : 1 ≤ (m : ℝ) / γ + 1 := by
    have : 0 ≤ (m : ℝ) / γ := by positivity
    linarith
  have hD0 : 0 < (m : ℝ) / γ + 1 := zero_lt_one.trans_le hD
  have hC : 0 ≤ S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m) := by positivity
  refine (Finset.sum_le_sum fun ℓ _ ↦ abs_le_smooth_exp hm hS hγ hs
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) (h1 ℓ) (h2 ℓ)).trans ?_
  rw [← Finset.mul_sum]
  unfold smoothNum
  refine mul_le_mul_of_nonneg_left ((sum_topCorner_exp_le N hN k m (inv_pos.mpr hD0)
    (inv_le_one_of_one_le₀ hD) x).trans (le_of_eq ?_)) hC
  rw [div_inv_eq_mul]

/-- **THE SUM GOES TO ZERO AS THE NUMBER OF THE LEVELS GROWS.** -/
theorem exists_smoothNum_le {S₀ γ s ε : ℝ} (hS : 0 ≤ S₀) (hγ : 0 < γ) (hs : 0 ≤ s)
    (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → smoothNum S₀ γ s m ≤ ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = (S₀ + 3 * (1 + s)) * (12 * (16 * (1 / γ + 1)) ^ 4) := ⟨_, rfl⟩
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 5 * (1 / 2) ^ (n + 1))
      Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (n : ℝ) ^ 5 * (1 / 2) ^ n) 1).mpr
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 5 (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num))
  have h2 := h1.const_mul (2 * C)
  rw [mul_zero] at h2
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (h2.eventually (gt_mem_nhds hε))
  refine ⟨m₀, fun m hm ↦ le_trans ?_ (hm₀ m hm).le⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hg : 0 < 1 / γ := one_div_pos.mpr hγ
  have b1 : S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m) ≤
      (S₀ + 3 * (1 + s)) * ((1 + m) * (1 / 2) ^ m) := by
    have k1 : S₀ + 3 * (1 + m * s) ≤ (S₀ + 3 * (1 + s)) * (1 + m) := by
      have t1 := mul_nonneg hS hm0
      linarith
    have k2 := mul_le_mul_of_nonneg_right k1 hq.le
    linarith
  have b2 : (16 * ((m : ℝ) / γ + 1)) ^ 4 ≤ (16 * (1 / γ + 1)) ^ 4 * (1 + m) ^ 4 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have e1 : (m : ℝ) / γ = m * (1 / γ) := by rw [mul_one_div]
    rw [e1]
    linarith
  unfold smoothNum
  calc (S₀ * (1 / 2) ^ m + 3 * ((1 + m * s) * (1 / 2) ^ m)) * (12 * (16 * (m / γ + 1)) ^ 4)
      ≤ (S₀ + 3 * (1 + s)) * ((1 + m) * (1 / 2) ^ m) *
          (12 * ((16 * (1 / γ + 1)) ^ 4 * (1 + m) ^ 4)) :=
        mul_le_mul b1 (mul_le_mul_of_nonneg_left b2 (by norm_num)) (by positivity)
          (by positivity)
    _ = 2 * C * (((m + 1 : ℕ) : ℝ) ^ 5 * (1 / 2) ^ (m + 1)) := by
        rw [hC, pow_succ (1 / 2 : ℝ) m]
        push_cast
        ring

end Sums

end

end Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
