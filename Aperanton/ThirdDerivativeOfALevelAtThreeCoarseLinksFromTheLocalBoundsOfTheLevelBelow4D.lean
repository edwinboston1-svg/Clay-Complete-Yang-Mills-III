/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
import Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
/-!
# The third derivative of a level at three coarse links from the local bounds of the level below

Namespace
`Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`TreeBounds`, `TurnedBase`, `LinkLift`, `abs_third_paramFree_le` (the module of the third derivative
of the free energy of a chain in the tree form): the pointwise class of a level, a point of a
chain, an exact lift at it; `TreeLift`, `exists_lift_near_treeLift`, `liftErr`, `tailNum` (root
2805): the exact lift of one coarse link near its smooth lift in the tree gauge; `ChainBase` (root
2798): a base point of a chain; `siteInfDist_le_topCorner` (the module of the smooth lifts).

## What it proves

1. `abs_three_links_of_unit`: a bound of the third order at three links from the directions of norm
   at most one.
2. `gaugedLift_of_treeLift`, `liftGaugeNum`: THE LIFT IN THE TREE GAUGE IS A LIFT WITH A GAUGE
   FUNCTION in the sense of the tree form (root 2804). `linkLift_of_treeLift`: an exact lift near it
   is a lift in the sense of `LinkLift`.
3. `HasLifts`, `hasLifts_of_chainBase`: THE COARSE LINKS FAR FROM THE FROZEN ONES HAVE LIFTS AT
   EVERY POINT NEAR THE BASE POINT, with the error `liftErr` and the size `1 + tailNum + liftErr`:
   numbers of the sharpnesses and of the number of the levels alone.
4. `abs_third_links_le`: THE THIRD DERIVATIVE OF THE FREE ENERGY OF A CHAIN AT THREE COARSE LINKS
   within `R₀` of the first one is at most

       (thirdMain + thirdRest (1 + R₀) ^ 40) treeW 20

   at their places: the bound `three` of the class `TreeBounds` at the next level, for three links
   at a distance at most `R₀`.

## The row

The third derivative of the free energy of a chain along three directions with exact lifts is in
the module before this one, in the coarse distances of three places of the finest lattice; root 2805
has the exact lift of one coarse link near its smooth lift. Joined here at three links of the
coarse lattice: the statement `three` of the class of a level, at the next level.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`pw_const.cjs`, `pv_const.cjs` beside the module's text in the
working folder): `liftGaugeNum = 10 ^ 61` at `m = 1` and `10 ^ 5730` at `m = 3765`, the number of
steps of root 2804; there `liftErr ≤ 10 ^ (-48161)` for `treeRate D ≥ 7.9 · 10 ^ 5` and rates at
most `10 ^ (-366652) κ`. `R₀` is a power of `1 + log κ`, and `thirdRest` is of the order
`κ ^ (1 / 2)` up to logarithms. AGAINST THE QUANTITY THEY ARE USED WITH, the number `B₃` of the
order `κ`: `thirdMain` holds `B₃` with the factor `treeFactor + treeErr ≤ 1 / 4`, and the
fluctuations fall behind as `κ ^ (-1 / 2)`.

## The controls

`R₀ = 0`: the three links have one place, `treeW = 3`, and the factor of `thirdRest` is `1`.
`thirdRest = 0`: the value at the point of the chain. A coarse link next to a frozen link of the
region has no distance `D` and stands outside `hasLifts_of_chainBase`.

## The field it works towards

The member `three` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
section 24.83) at every level, with constants free of the level: the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root
2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`unitPart`; `inv_norm_mul_norm_le_one`; `norm_unitPart_le`; `norm_smul_unitPart`;
`abs_three_links_of_unit`; `liftGaugeNum`; `gaugedLift_of_treeLift`; `norm_last_sub_le`;
`linkLift_of_treeLift`; `HasLifts`; `liftErr_nonneg`; `hasLifts_of_chainBase`;
`thirdRest_nonneg`; `abs_third_links_le`.

## The domain of the statements

Every compact connected simple Lie group of matrices; for the lifts, the lattices `scaleBox4D j Nc`
over a box `Nc` and the stapled block averages with the links of the trees frozen; for the third
order, the hypotheses of `abs_third_paramFree_le`.
-/

set_option autoImplicit false

namespace Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D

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

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D (chainConst)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn paramFree)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D (SmallWeight)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink atLink_same atLink_ne atLink_mem)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs offDist)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (traceSize traceSize_nonneg rightDers_smul_list)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (liftAmp liftRate liftRate_pos liftRate_le)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
open Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
  (siteInfDist_le_topCorner)

/-! ## Section 1. A bound of the third order at three links from the unit directions -/

section Links

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- A vector over its norm. -/
def unitPart (a : M) : M := ‖a‖⁻¹ • a

omit [NormedAlgebra ℝ M] in
theorem inv_norm_mul_norm_le_one (a : M) : ‖a‖⁻¹ * ‖a‖ ≤ 1 := by
  rcases eq_or_ne ‖a‖ 0 with h | h
  · rw [h, mul_zero]
    exact zero_le_one
  · exact (inv_mul_cancel₀ h).le

theorem norm_unitPart_le (a : M) : ‖unitPart a‖ ≤ 1 := by
  unfold unitPart
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_norm_mul_norm_le_one a

theorem norm_smul_unitPart (a : M) : ‖a‖ • unitPart a = a := by
  unfold unitPart
  rcases eq_or_ne a 0 with h | h
  · rw [h, smul_zero, smul_zero]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) a

/-- **A BOUND OF THE THIRD ORDER AT THREE LINKS FROM THE DIRECTIONS OF NORM AT MOST ONE.** -/
theorem abs_three_links_of_unit {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {e₀ e e' : Link4D N} {τ : ℝ}
    (h : ∀ a₀ ∈ T₀, ∀ a ∈ T₀, ∀ a' ∈ T₀, ‖a₀‖ ≤ 1 → ‖a‖ ≤ 1 → ‖a'‖ ≤ 1 →
      |rightDers [atLink e₀ a₀, atLink e a, atLink e' a'] F U| ≤ τ) :
    ∀ a ∈ T₀, ∀ b ∈ T₀, ∀ c ∈ T₀,
      |rightDers [atLink e₀ a, atLink e b, atLink e' c] F U| ≤ τ * (‖a‖ * (‖b‖ * ‖c‖)) := by
  intro a ha b hb c hc
  have hat : ∀ (e : Link4D N) (a : M), atLink e a = ‖a‖ • atLink e (unitPart a) := fun e a ↦ by
    unfold atLink
    rw [← Pi.single_smul, norm_smul_unitPart]
  have hun : ∀ a ∈ T₀, unitPart a ∈ T₀ := fun a ha ↦ Submodule.smul_mem _ _ ha
  have k := rightDers_smul_list hF [(‖a‖, atLink e₀ (unitPart a)),
    (‖b‖, atLink e (unitPart b)), (‖c‖, atLink e' (unitPart c))] U
  have k1 : rightDers [atLink e₀ a, atLink e b, atLink e' c] F U =
      ‖a‖ * (‖b‖ * (‖c‖ * 1)) * rightDers [atLink e₀ (unitPart a), atLink e (unitPart b),
        atLink e' (unitPart c)] F U := by
    rw [hat e₀ a, hat e b, hat e' c]
    exact k
  have h0 : 0 ≤ ‖a‖ * (‖b‖ * (‖c‖ * 1)) := by positivity
  rw [k1, abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left (h _ (hun _ ha) _ (hun _ hb) _ (hun _ hc)
    (norm_unitPart_le _) (norm_unitPart_le _) (norm_unitPart_le _)) h0).trans (le_of_eq ?_)
  ring

end Links

/-! ## Section 2. The lift of a coarse link as a lift with a gauge function -/

section OneLink

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {k J : ℕ} {bSeq : ℕ → ℝ} {Amp S₀ γ : ℝ}
  {ℓ₀ : Link4D (N k)} {h v : ∀ i : ℕ, Link4D (N (k + i)) → ℝ}
  {χ : ∀ i : ℕ, Site4D (N (k + i)) → ℝ} {c : ∀ i : ℕ, Site4D (N (k + i))}

/-- The bound of the gauge function of a lift in the square norm. -/
def liftGaugeNum (S₀ γ : ℝ) (m : ℕ) : ℝ :=
  8 * S₀ * m * 2 ^ m * (4 * (16 * 2 ^ m / (4 * γ)) ^ 4)

/-- The lift in the tree gauge is a lift with a gauge function in the sense of the tree form. -/
theorem gaugedLift_of_treeLift (hS : 0 ≤ S₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64)
    (t : TreeLift (fun i ↦ N (k + i)) J bSeq Amp S₀ γ ℓ₀ h v χ c) {m : ℕ} (hm : m ≤ J) :
    GaugedLift m Amp (S₀ * (1 + 24 * m)) (liftGaugeNum S₀ γ m) γ (topCorner N k m ℓ₀.1)
      (v m) (χ m) := by
  have hc : c m = topCorner N k m ℓ₀.1 := corner_eq_topCorner t m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨t.size m hm, fun ℓ ↦ ?_, ?_, fun ℓ ↦ ?_⟩
  · have k1 : |v m ℓ| ≤ 2 ^ m * S₀ * Real.exp (-(4 * γ *
        ((siteInfDist ℓ.1 (topCorner N k m ℓ₀.1) : ℝ) / 2 ^ m))) := by
      rw [← hc]
      exact t.tail m hm ℓ
    refine k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Real.exp_pos _).le)
    exact le_mul_of_one_le_right hS (by linarith)
  · have k2 : ∀ y, |χ m y| ≤ 8 * S₀ * m * 2 ^ m * Real.exp (-(4 * γ *
        ((siteInfDist y (topCorner N k m ℓ₀.1) : ℝ) / 2 ^ m))) := fun y ↦ by
      rw [← hc]
      exact t.gauge m hm y
    exact powNorm_two_le_of_tail hγ hγ1 (by positivity) k2
  · have k3 : |(v m + latticeGrad4D (χ m)) ℓ| ≤ S₀ * (1 + 24 * m) * 2 ^ m *
        Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (topCorner N k m ℓ₀.1) : ℝ) / 2 ^ m))) := by
      rw [← hc]
      exact t.whole m hm ℓ
    refine k3.trans (le_of_eq ?_)
    ring

/-- The finest component of a direction of the chain near a multiple of the values on the chain. -/
theorem norm_last_sub_le {d : ℕ} {X : Link4D (N k) → Matrix (Fin d) (Fin d) ℂ}
    {b : Matrix (Fin d) (Fin d) ℂ} {B : ℝ} (w : ∀ i : ℕ, Link4D (N (k + i)) → ℝ) :
    ∀ {m : ℕ} (_ : 1 ≤ m) {Y : ChainIdx N k m → Matrix (Fin d) (Fin d) ℂ}
      {p : Site4D (N (k + m))}
      (_ : ∀ j, ‖Y j - chainOf N k w m j • b‖ ≤ B * chainPow N k m p j) (ℓ : Link4D (N (k + m))),
      ‖lastCLM N k m (X, Y) ℓ - w m ℓ • b‖ ≤ B * pairPow 20 ℓ.1 p
  | 0, hm, _, _, _, _ => absurd hm (by norm_num)
  | m + 1, _, Y, p, hY, ℓ => by
    have k1 : ‖Y (Sum.inr ℓ) - w (m + 1) ℓ • b‖ ≤
        B * ((1 + (siteInfDist p ℓ.1 : ℝ)) ^ 20)⁻¹ := hY (Sum.inr ℓ)
    rw [siteInfDist_symm p] at k1
    exact k1

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- **AN EXACT LIFT NEAR THE LIFT IN THE TREE GAUGE IS A LIFT IN THE SENSE OF THE THIRD ORDER AT
    THE NEXT LEVEL.** -/
theorem linkLift_of_treeLift (hS : 0 ≤ S₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64)
    (t : TreeLift (fun i ↦ N (k + i)) J bSeq Amp S₀ γ ℓ₀ h v χ c) {m : ℕ} (hm : m ≤ J)
    (hm1 : 1 ≤ m) {a : ℕ → ℝ} {S : Finset (ChainIdx N k m)}
    {F : (Link4D (N (k + m)) → 𝓜) → ℝ} {V : Link4D (N k) → carrierRange L}
    {U₁ : ChainIdx N k m → carrierRange L} {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hsize : ∀ i, |chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m i| ≤
      T * chainPow N k m (topCorner N k m ℓ₀.1) i) {b : 𝓜} (hb : b ∈ 𝔤) (hn : ‖b‖ ≤ 1)
    {Y : ChainIdx N k m → 𝓜} (hY : Y ∈ freeDirs L S)
    (hexact : ∀ x ∈ freeDirs L S, rightDers [((0 : Link4D (N k) → 𝓜), x), (atLink ℓ₀ b, Y)]
      (chainPotential N a Rt (matrixHom L) k m F)
        (carrierMatField L V, unitOn S (matrixHom L) U₁) = 0)
    (hnear : ∀ j, ‖Y j - chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m j • b‖ ≤
      η * chainPow N k m (topCorner N k m ℓ₀.1) j) :
    LinkLift L N a k m S F V U₁ Amp (S₀ * (1 + 24 * m)) (liftGaugeNum S₀ γ m) γ η (1 + T + η)
      (topCorner N k m ℓ₀.1) (atLink ℓ₀ b) Y where
  coarse ℓ := atLink_mem ℓ₀ hb ℓ
  free := hY
  exact := hexact
  tail := by
    have hB : 0 ≤ 1 + T + η := by linarith
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · have hp := (pairPow_pos 20 (topCorner N k m ℓ.1) (topCorner N k m ℓ₀.1)).le
      by_cases he : ℓ = ℓ₀
      · have e1 : pairPow 20 (topCorner N k m ℓ.1) (topCorner N k m ℓ₀.1) = 1 := by
          rw [he]
          unfold pairPow
          rw [siteInfDist_self, Nat.cast_zero, add_zero, one_pow, inv_one]
        change ‖atLink ℓ₀ b ℓ‖ ≤ _
        rw [e1, he, atLink_same, mul_one]
        linarith
      · change ‖atLink ℓ₀ b ℓ‖ ≤ _
        rw [atLink_ne he, norm_zero]
        exact mul_nonneg hB hp
    · have hp := (chainPow_pos N k m (topCorner N k m ℓ₀.1) i).le
      have e1 : pairPow 20 (chainCorner N k m i) (topCorner N k m ℓ₀.1) =
          chainPow N k m (topCorner N k m ℓ₀.1) i := by
        unfold pairPow chainPow
        rw [siteInfDist_symm]
      have k1 : ‖chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m i • b‖ ≤
          T * chainPow N k m (topCorner N k m ℓ₀.1) i := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans (hsize i)
      change ‖Y i‖ ≤ _
      rw [e1]
      have k2 := norm_add_le (chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m i • b)
        (Y i - chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m i • b)
      rw [add_sub_cancel] at k2
      have k3 := hnear i
      have k4 : (1 + T + η) * chainPow N k m (topCorner N k m ℓ₀.1) i =
          chainPow N k m (topCorner N k m ℓ₀.1) i +
            T * chainPow N k m (topCorner N k m ℓ₀.1) i +
              η * chainPow N k m (topCorner N k m ℓ₀.1) i := by ring
      rw [k4]
      linarith
  lift := ⟨v m, χ m, b, hb, hn, gaugedLift_of_treeLift hS hγ hγ1 t hm,
    norm_last_sub_le (fun i ↦ v i + latticeGrad4D (χ i)) hm1 hnear⟩

variable (N) in
/-- **A COARSE LINK HAS LIFTS AT THE POINT `U₁` OF THE CHAIN**: every direction of the group of norm
    at most one at the link has an exact lift in the sense of `LinkLift` at the corner of the
    link. -/
def HasLifts (a : ℕ → ℝ) (k m : ℕ) (S : Finset (ChainIdx N k m))
    (F : (Link4D (N (k + m)) → 𝓜) → ℝ) (V : Link4D (N k) → carrierRange L)
    (U₁ : ChainIdx N k m → carrierRange L) (A S₁ G₁ γ η B : ℝ) (ℓ₀ : Link4D (N k)) : Prop :=
  ∀ b ∈ 𝔤, ‖b‖ ≤ 1 → ∃ Y, LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B (topCorner N k m ℓ₀.1)
    (atLink ℓ₀ b) Y

end OneLink

/-! ## Section 3. The lifts of the coarse links of a chain above a field near the unit -/

section Exists

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {bSeq : ℕ → ℝ} {amin amax : ℝ} {k m r : ℕ}
  {κ C b₁ a₀ : ℝ}
  {F : (Link4D (scaleBox4D (k + m) Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {e : Link4D (scaleBox4D (k + m) Nc) → Link4D (scaleBox4D (k + m) Nc) → ℝ}
  {V : Link4D (scaleBox4D k Nc) → carrierRange L}
  {U₀ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L} {ϑ δ : ℝ}

omit [∀ μ, NeZero (Nc μ)] in
theorem liftErr_nonneg (h0 : 0 < amin) (h01 : amin ≤ amax) (hκ : 0 < κ) {Rmax E' : ℝ}
    (hR : 0 ≤ Rmax) (hE' : 0 ≤ E') (D : ℝ) (m : ℕ) : 0 ≤ liftErr amin amax κ Rmax E' D m := by
  have t1 := powGreen_nonneg h0 h01 m
  have t2 := tailNum_nonneg h0 h01 m
  have t3 := (chainRow_pos h0 h01 m).le
  have t4 := (sizeNum_pos m).le
  have t5 : 0 ≤ srcNum m := by
    unfold srcNum
    positivity
  unfold liftErr
  positivity

/-- **THE COARSE LINKS FAR FROM THE FROZEN ONES HAVE LIFTS AT EVERY POINT NEAR THE BASE POINT**,
    with numbers of the sharpnesses and of the number of the levels alone. -/
theorem hasLifts_of_chainBase (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hkm : k + m ≤ r) (hkr : k < r) (hm1 : 1 ≤ m) (hκ : 0 < κ)
    (hB : ChainBase L (fun j ↦ scaleBox4D j Nc) C b₁ a₀ κ (fun j ↦ bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) e V U₀ ϑ δ) {Rmax E E' : ℝ}
    (hR0 : 0 ≤ Rmax) (hR : ∀ j, secondRate C ϑ (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rmax)
    (hE1 : ∀ i, ∑ j, lowMat (fun j ↦ scaleBox4D j Nc) k m e i j ≤ E)
    (hsmall : 88519680 * Rmax * 3 ^ m + E ≤ chainGap amin amax m * κ) (hE'0 : 0 ≤ E')
    (hE' : ∀ p i, ∑ l, lowMat (fun j ↦ scaleBox4D j Nc) k m e i l *
      chainPow (fun j ↦ scaleBox4D j Nc) k m p l ≤
        E' * chainPow (fun j ↦ scaleBox4D j Nc) k m p i)
    (hsmall' : powGreen amin amax m / κ * (sizeNum m * Rmax + E') ≤ 1 / 2)
    (ℓ₀ : Link4D (scaleBox4D k Nc)) {D : ℝ}
    (hD : ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
        D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i))
    {U₁ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L}
    (hU : ∀ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      frobNorm ((U₁ j).1.1 - (U₀ j).1.1) ≤ δ) :
    HasLifts (L := L) (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F V U₁ (liftAmp amin amax)
      (√(chainConst amin amax) * (1 + 24 * m))
      (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax)
      (liftErr amin amax κ Rmax E' D m)
      (1 + tailNum amin amax m + liftErr amin amax κ Rmax E' D m) ℓ₀ := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hη := liftErr_nonneg h0 h01 hκ hR0 hE'0 D m
  obtain ⟨h, v, χ, c, t, hsize, hlift⟩ := exists_lift_near_treeLift (L := L) h0 hb hS hkm hkr hκ
    hB hR hE1 hsmall hE'0 hE' hsmall' ℓ₀ hD
  intro b hbg hn
  obtain ⟨Y, hY1, hY2⟩ := hlift hU hbg
  refine ⟨Y.1, linkLift_of_treeLift (N := fun j ↦ scaleBox4D j Nc) (J := r - k)
    (Real.sqrt_nonneg _) (liftRate_pos h0 h01) (liftRate_le h0 h01) t (by omega) hm1
    (tailNum_nonneg h0 h01 m) hη hsize hbg hn Y.2 (fun x hx ↦ hY1 ⟨x, hx⟩) fun j ↦ ?_⟩
  have hp := (chainPow_pos (fun j ↦ scaleBox4D j Nc) k m
    (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j).le
  have k1 := hY2 j
  rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm] at k1
  exact k1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη hn) hp)

end Exists

/-! ## Section 4. The third derivative of the free energy of the chain at three coarse links -/

section ThreeLinks

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

theorem thirdRest_nonneg {T R M s e : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hM : 0 ≤ M) (hs : 0 ≤ s)
    (he : 0 ≤ e) : 0 ≤ thirdRest T R M s e := by
  unfold thirdRest
  positivity

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY OF A CHAIN AT THREE COARSE LINKS WITHIN `R₀` OF THE
    FIRST ONE, IN THE TREE FORM OF THEIR PLACES**: the main number of the level below plus the
    fluctuations times a power of `1 + R₀`. -/
theorem abs_third_links_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {C b₁ a₀ amax : ℝ} {a : ℕ → ℝ}
    {k m : ℕ} {S : Finset (ChainIdx N k m)} {F : (Link4D (N (k + m)) → 𝓜) → ℝ}
    {r₀ B₂ B₃ Mf : ℝ} {V : Link4D (N k) → carrierRange L}
    {U₁ : ChainIdx N k m → carrierRange L} {ϑ b σ : ℝ} {g : Site4D (N (k + m)) → carrierRange L}
    (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g) (hB₂ : 0 ≤ B₂)
    (hB₃ : 0 ≤ B₃) (hMf : 0 ≤ Mf) (hσ : 0 ≤ σ) {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀) (hm12 : 12 ≤ m)
    (hNf : ∀ μ, 2 ^ m * n₀ ≤ (N (k + m) μ : ℝ))
    (hΛ : ∀ μ, (N (k + m) μ : ℝ) ≤ Λ * (2 ^ m * n₀)) {A S₁ G₁ γ η B : ℝ} (hA : 0 < A)
    (hS : 0 ≤ S₁) (hG : 0 ≤ G₁) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64)
    (hr₀ : r₀ ≤ treeRadius A S₁ G₁ γ Λ m) (hη : 0 ≤ η) (hB : 0 ≤ B) (hbL : b < expSurjDelta L)
    {s e : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L))
      (fun U ↦ chainPotential N a Rt (matrixHom L) k m F
        (carrierMatField L V, unitOn S (matrixHom L) U))
      ({U : ChainIdx N k m → carrierRange L | offDist L S U₁ U ≤ s}ᶜ.indicator
        fun _ ↦ (1 : ℝ)) e 3) {R₀ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : Link4D (N k)}
    (f₂ : (siteInfDist ℓ₁.1 ℓ₂.1 : ℝ) ≤ R₀) (f₃ : (siteInfDist ℓ₁.1 ℓ₃.1 : ℝ) ≤ R₀)
    (l₁ : HasLifts (L := L) N a k m S F V U₁ A S₁ G₁ γ η B ℓ₁)
    (l₂ : HasLifts (L := L) N a k m S F V U₁ A S₁ G₁ γ η B ℓ₂)
    (l₃ : HasLifts (L := L) N a k m S F V U₁ A S₁ G₁ γ η B ℓ₃) {c₁ c₂ c₃ : 𝓜} (hc₁ : c₁ ∈ 𝔤)
    (hc₂ : c₂ ∈ 𝔤) (hc₃ : c₃ ∈ 𝔤) (hn₁ : ‖c₁‖ ≤ 1) (hn₂ : ‖c₂‖ ≤ 1) (hn₃ : ‖c₃‖ ≤ 1) :
    |rightDers [atLink ℓ₁ c₁, atLink ℓ₂ c₂, atLink ℓ₃ c₃] (paramFree
        (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
          (chainPotential N a Rt (matrixHom L) k m F)) (carrierMatField L V)| ≤
      (thirdMain A S₁ G₁ γ Λ η σ B (C * amax) B₂ B₃ m +
        thirdRest (thirdNum C amax B₃) (B * tailSum m)
          (crudeSum (traceSize L * amax) (B * tailSum m) Mf) s e * (1 + R₀) ^ 40) *
        treeW 20 ℓ₁.1 ℓ₂.1 ℓ₃.1 := by
  obtain ⟨Y₁, y₁⟩ := l₁ c₁ hc₁ hn₁
  obtain ⟨Y₂, y₂⟩ := l₂ c₂ hc₂ hn₂
  obtain ⟨Y₃, y₃⟩ := l₃ c₃ hc₃ hn₃
  have tri : ∀ x y z : Site4D (N k),
      (siteInfDist x z : ℝ) ≤ (siteInfDist x y : ℝ) + (siteInfDist y z : ℝ) := fun x y z ↦ by
    exact_mod_cast siteInfDist_triangle x y z
  have n₁₂ : (0 : ℝ) ≤ siteInfDist ℓ₁.1 ℓ₂.1 := Nat.cast_nonneg _
  have n₁₃ : (0 : ℝ) ≤ siteInfDist ℓ₁.1 ℓ₃.1 := Nat.cast_nonneg _
  have n₂₃ : (0 : ℝ) ≤ siteInfDist ℓ₂.1 ℓ₃.1 := Nat.cast_nonneg _
  have t₁₂ : (siteInfDist ℓ₁.1 ℓ₂.1 : ℝ) ≤ siteInfDist ℓ₁.1 ℓ₃.1 + siteInfDist ℓ₂.1 ℓ₃.1 := by
    have := tri ℓ₁.1 ℓ₃.1 ℓ₂.1
    rwa [siteInfDist_symm ℓ₃.1 ℓ₂.1] at this
  have t₂₃ : (siteInfDist ℓ₂.1 ℓ₃.1 : ℝ) ≤ siteInfDist ℓ₁.1 ℓ₂.1 + siteInfDist ℓ₁.1 ℓ₃.1 := by
    have := tri ℓ₂.1 ℓ₁.1 ℓ₃.1
    rwa [siteInfDist_symm ℓ₂.1 ℓ₁.1] at this
  have main := abs_third_paramFree_le hN h hB₂ hB₃ hMf hσ hn₀ hm12 hNf hΛ hA hS hG hγ hγ1 hr₀ hη
    hB n₁₂ n₁₃ n₂₃ t₁₂ (tri ℓ₁.1 ℓ₂.1 ℓ₃.1) t₂₃ (siteInfDist_le_topCorner N hN k m ℓ₁.1 ℓ₂.1)
    (siteInfDist_le_topCorner N hN k m ℓ₁.1 ℓ₃.1) (siteInfDist_le_topCorner N hN k m ℓ₂.1 ℓ₃.1)
    y₁ y₂ y₃ hbL hs hsb hw
  have ham : 0 ≤ amax := (sharp_pos_of_base h 0).le.trans (h.sharp_le 0)
  have hT : 0 ≤ thirdNum C amax B₃ := by
    have := mul_nonneg h.kernel.nonneg ham
    unfold thirdNum
    positivity
  have hR : 0 ≤ B * tailSum m := mul_nonneg hB (zero_le_one.trans (one_le_tailSum m))
  have hM : 0 ≤ crudeSum (traceSize L * amax) (B * tailSum m) Mf := by
    have := crudeNum_nonneg (mul_nonneg (traceSize_nonneg L) ham)
    unfold crudeSum
    positivity
  have hrest := thirdRest_nonneg hT hR hM hs hw.pos.le
  have k1 := mul_le_mul_of_nonneg_left (one_le_pow_mul_treeD n₁₂ n₁₃ n₂₃ f₂ f₃) hrest
  have e1 : treeW 20 ℓ₁.1 ℓ₂.1 ℓ₃.1 =
      treeD (siteInfDist ℓ₁.1 ℓ₂.1) (siteInfDist ℓ₁.1 ℓ₃.1) (siteInfDist ℓ₂.1 ℓ₃.1) := rfl
  rw [e1, add_mul, mul_assoc (thirdRest _ _ _ s e)]
  refine main.trans (add_le_add_right ?_ _)
  rw [mul_one] at k1
  exact k1

end ThreeLinks

end

end Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D
