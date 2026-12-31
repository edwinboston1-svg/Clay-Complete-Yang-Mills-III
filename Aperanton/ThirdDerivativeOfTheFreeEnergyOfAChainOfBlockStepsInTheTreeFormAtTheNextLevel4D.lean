/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
/-!
# The third derivative of the free energy of a chain in the tree form at the next level

Namespace
`Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`GaugeFun`, `BoundTwo`, `BoundThree` (root 2688), `treeW`, `treeD`, `GaugedLift`, `treeRadius`,
`treeFactor`, `treeErr`, `treeLow`, `wholeNum` (root 2804): the local bounds of a level and their
third order in the tree form; `NearLift`, `NearFlat`, `SmallWeight`, `freeDirs`, `offDist` (root
2759): the derivatives of a free energy near the minimum of its potential; `chainPotential` (root
2762), `KernelBounds`, `NearUnit`, `chainPoint` (roots 2793, 2794); `TailDir`, `cubNum`,
`crudeNum`, `tailSum` (the module of the kernels of a chain in the tree form).

## What it proves

1. `TreeBounds L F r₀ B₂ B₃ Mf`: THE LOCAL BOUNDS OF A LEVEL IN THE POINTWISE FORM: `F` is a gauge
   function; at every field within `r₀` of the unit its second derivative at a link has the power
   weight with the number `B₂`, its third derivative the tree form with the number `B₃`; at EVERY
   field of the group the orders one, two and three are at most `Mf` times the products of the sums
   of the norms of the directions.
2. `rightDers_turn`, `siteTurn`, `turn_close_le`, `abs_third_le_sq_of_turn`,
   `abs_third_le_tree_of_turn`: THE DERIVATIVES AT A FIELD THAT A GAUGE TRANSFORMATION NEAR THE
   UNIT BRINGS NEAR THE UNIT are those at the moved field along the turned directions, so the third
   order holds there in the square norms and, along three lifts, in the tree form of the coarse
   distances.
3. `TurnedBase`: A POINT OF A CHAIN ABOVE A COARSE FIELD, NEAR THE UNIT, with a smooth gauge at the
   finest level. `abs_third_near_le`, `abs_any_le`: the third derivative of the potential of the
   chain near the point in square norms, with `thirdNum`, and its three orders at every
   configuration, with `crudeSum`: numbers free of the box and of the number of the free links.
4. `LinkLift`: AN EXACT LIFT OF A COARSE DIRECTION THROUGH A CHAIN AT THE POINT, near a smooth lift
   with its gauge function; `nearLift_of_lift`, `nearFlat_of_lifts`: such lifts are the near lifts
   and the flat second derivatives of root 2759.
5. `abs_third_paramFree_le`: THE THIRD DERIVATIVE OF THE FREE ENERGY OF A CHAIN AT A COARSE FIELD
   NEAR THE UNIT, IN THE TREE FORM OF THE COARSE DISTANCES: along three coarse directions with exact
   lifts it is at most

       thirdMain treeD (D₁₂, D₁₃, D₂₃) + thirdRest,

   `thirdMain` the factor of `B₃` with the errors of the lifts, the lower order `B₂`, and the
   kernels of the steps; `thirdRest` the fluctuations about the point, through the radius `s` of an
   event whose complement has a weight at most `e ^ 3`. `rightDers_chainFree_eq`: the same for the
   free energies of the steps one after the other.

## The row

Root 2759 has the third derivative of a free energy along near lifts from bounds near the minimum
of its potential, root 2804 the contraction of the third order of a level along three lifts in the
tree form, root 2794 the point and its nearness to the unit. Joined here: the free energy of a
chain of `m` steps of block averages of a level with `TreeBounds`, whose third derivative along
three coarse links has the tree form again, with the factor `treeFactor + treeErr` before `B₃`.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2`, `m = 3765` (`pw_const.cjs`, `pv_const.cjs` beside the module's text
in the working folder): `treeFactor ≤ 1 / 8`; the part of the kernels in `thirdMain`, with
`B = 1 + tailNum`, is `10 ^ 140271` times the largest sharpness; `thirdRest`, at `T = thirdNum` of
the order of the sharpness `κ` and `s` of the order `κ ^ (-1 / 2)` up to logarithms, is of the order
`κ ^ (1 / 2)` up to logarithms. AGAINST THE QUANTITY THEY ARE USED WITH, the number `B₃` of the
order `κ`: `(treeFactor + treeErr) B₃` is at most `B₃ / 4`, the kernels are additive at the order
`κ`, and the fluctuations fall behind as `κ ^ (-1 / 2)`.

## The controls

`B₂ = B₃ = 0` and `Mf = 0`: the finest function is constant in the three orders and the bound reads
the kernels of the steps. `e = 0`, `s = 0`: `thirdRest = 0`, the value at the point. `σ = 0`: no
turn. `m` below `12` is outside the hypotheses of root 2804.

## The field it works towards

The member `three` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
section 24.83) at every level, with constants free of the level: the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root
2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`mem_three`; `lieInner`; `inv_val_mul`; `inv_val_of_exp`; `norm_inv_sub_one`; `TreeBounds`;
`ExpSites`; `siteTurn`; `gauge_eq_of_expSites`; `rightDers_turn`; `siteTurn_mem`;
`norm_siteTurn`; `norm_siteTurn_sub_le`; `abs_third_le_sq_of_turn`; `turn_close_le`;
`abs_third_le_tree_of_turn`; `list_prod_le_pow`; `thirdNum`; `crudeSum`; `TurnedBase`;
`sharp_pos_of_base`; `abs_third_near_le`; `abs_any_le`; `LinkLift`; `algDir_of_lift`;
`algDir_zero_left`; `sqrt_dirSq_zero_left`; `nearLift_of_lift`; `nearFlat_of_lifts`;
`thirdMain`; `thirdRest`; `abs_third_paramFree_le`; `rightDers_chainFree_eq`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every family of lattices whose sides double
from level to level, with `2 ^ m n₀ ≤ N ≤ Λ 2 ^ m n₀`, `1 ≤ n₀`, `12 ≤ m`, at the finest one.
-/

set_option autoImplicit false

namespace Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D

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
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers contDiff_rightDers gaugeExp rightDers_gauge_eq)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn paramFree paramMean)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D (SmallWeight)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun BoundTwo BoundThree)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField fieldRoot fieldRoot_nonneg fieldRoot_mul_self)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet groupField_carrier)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs offDist frob_le_offDist NearLift NearFlat abs_third_sub_mean_le sum_abs_mean_le)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential chainFree contDiff_chainPotential chainFree_eq_paramFree)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (distPow powExpConst farConst_nonneg)
open Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D
  (aspect_nonneg)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (traceSize traceSize_nonneg)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
  (heldField point_eq_chainPoint topCorner)
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D

/-! ## Section 1. The local bounds of a level in the pointwise form, and gauge changes -/

theorem mem_three {A : Type*} {P : A → Prop} {W₁ W₂ W₃ : A} (h₁ : P W₁) (h₂ : P W₂)
    (h₃ : P W₃) : ∀ X ∈ [W₁, W₂, W₃], P X := by
  intro X hX
  rcases List.mem_cons.mp hX with h | hX
  · rw [h]
    exact h₁
  rcases List.mem_cons.mp hX with h | hX
  · rw [h]
    exact h₂
  rw [List.mem_singleton.mp hX]
  exact h₃

section Turn

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- The inner product of the Lie algebra whose norm is the Frobenius norm. -/
@[reducible] def lieInner : InnerProductSpace ℝ 𝔤 :=
  { (inferInstance : NormedSpace ℝ 𝔤) with
    inner := fun a b ↦ frobInner a.1 b.1
    norm_sq_eq_re_inner := fun a ↦ by
      change ‖(a.1 : 𝓜)‖ ^ 2 = frobInner a.1 a.1
      rw [frobInner_self_eq_frobNorm_sq, ringNorm_eq_frobNorm]
    conj_inner_symm := fun a b ↦ by
      change frobInner b.1 a.1 = frobInner a.1 b.1
      exact frobInner_symm _ _
    add_left := fun a b c ↦ frobInner_add_left a.1 b.1 c.1
    smul_left := fun a b t ↦ frobInner_smul_left t a.1 b.1 }

theorem inv_val_mul (h : carrierRange L) : (h⁻¹).1.1 * h.1.1 = 1 :=
  congrArg (fun u : carrierRange L ↦ u.1.1) (inv_mul_cancel h)

/-- The inverse of an exponential of a direction of the group. -/
theorem inv_val_of_exp {h : carrierRange L} {a : 𝓜} (ha : a ∈ 𝔤)
    (h1 : h.1.1 = NormedSpace.exp a) : (h⁻¹).1.1 = NormedSpace.exp (-a) := by
  change (h.1.1)ᴴ = _
  rw [h1, ← Matrix.exp_conjTranspose, lieTangent_skew ha]

theorem norm_inv_sub_one (h : carrierRange L) : ‖(h⁻¹).1.1 - 1‖ = ‖h.1.1 - 1‖ := by
  have e1 : (h⁻¹).1.1 - 1 = (h⁻¹).1.1 * (1 - h.1.1) := by
    rw [mul_sub, mul_one, inv_val_mul]
  rw [e1, ringNorm_eq_frobNorm, frobNorm_unitary_mul_left (h⁻¹).1, ← ringNorm_eq_frobNorm,
    norm_sub_rev]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE LOCAL BOUNDS OF A LEVEL IN THE POINTWISE FORM**, the third order in the tree form, for a
    function `F` of the matrix field of a level:

    (gauge) `F` is a gauge function in the sense of root 2688;
    (two, three) at every field of the group within `r₀` of the unit at every link the second and
    the third derivative with one direction at a link are at most `B₂` and `B₃` times the sums of
    the norms of the other directions with the power weight of the distance and with the tree form
    of the three places;
    (crude) at EVERY field of the group the derivatives of the orders one, two and three are at
    most `Mf` times the products of the sums of the norms of the directions. -/
structure TreeBounds (F : (Link4D N → 𝓜) → ℝ) (r₀ B₂ B₃ Mf : ℝ) : Prop where
  gauge : GaugeFun F (carrierSet L) 𝔤
  two : ∀ U : Link4D N → carrierRange L, (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) → ∀ e₀,
    BoundTwo F 𝔤 (carrierMatField L U) e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1)
  three : ∀ U : Link4D N → carrierRange L, (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) → ∀ e₀,
    BoundThree F 𝔤 (carrierMatField L U) e₀ fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1
  crude : ∀ (U : Link4D N → carrierRange L) (l : List (Link4D N → 𝓜)), l ≠ [] →
    l.length ≤ 3 → (∀ W ∈ l, ∀ e, W e ∈ 𝔤) →
      |rightDers l F (carrierMatField L U)| ≤ Mf * (l.map fun W ↦ ∑ e, ‖W e‖).prod

/-- The values of a site field of the group are exponentials of directions of the group. -/
def ExpSites (g : Site4D N → carrierRange L) : Prop :=
  ∀ x, ∃ a ∈ 𝔤, (g x).1.1 = NormedSpace.exp a

/-- A field of directions turned by a site field at the targets of the links. -/
def siteTurn (g : Site4D N → carrierRange L) (X : Link4D N → 𝓜) : Link4D N → 𝓜 :=
  fun e ↦ (g (shiftSite4D e.1 e.2)).1.1 * X e * ((g (shiftSite4D e.1 e.2))⁻¹).1.1

/-- A gauge function does not change under the gauge transformation by such a site field. -/
theorem gauge_eq_of_expSites {F : (Link4D N → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤)
    {g : Site4D N → carrierRange L} (hg : ExpSites L g) (U : Link4D N → carrierRange L) :
    F (carrierMatField L (gaugeTransform4D g U)) = F (carrierMatField L U) := by
  have hg' : ∀ x, ∃ a ∈ 𝔤, (g x).1.1 = NormedSpace.exp a := hg
  choose ψ hψ hgψ using hg'
  have h := hF.inv (carrierMatField L U) (fun e ↦ ⟨U e, rfl⟩) ψ hψ 1
  rw [← h]
  refine congrArg F (funext fun e ↦ ?_)
  change (g e.1).1.1 * (U e).1.1 * ((g (shiftSite4D e.1 e.2))⁻¹).1.1 =
    NormedSpace.exp ((1 : ℝ) • ψ e.1) * (U e).1.1 *
      NormedSpace.exp (-((1 : ℝ) • ψ (shiftSite4D e.1 e.2)))
  rw [one_smul, one_smul, ← hgψ, ← inv_val_of_exp L (hψ _) (hgψ _)]

/-- **THE DERIVATIVES OF A GAUGE FUNCTION AT A FIELD ARE THOSE AT THE MOVED FIELD ALONG THE TURNED
    DIRECTIONS** (root 2684). -/
theorem rightDers_turn {F : (Link4D N → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤)
    {g : Site4D N → carrierRange L} (hg : ExpSites L g) (l : List (Link4D N → 𝓜))
    (hl : ∀ X ∈ l, ∀ e, X e ∈ 𝔤) (U : Link4D N → carrierRange L) :
    rightDers l F (carrierMatField L U) =
      rightDers (l.map (siteTurn L g)) F (carrierMatField L (gaugeTransform4D g U)) :=
  rightDers_gauge_eq hF.smooth (S₀ := carrierSet L) (T₀ := (𝔤 : Set 𝓜)) hF.move
    (g := fun x ↦ (g x).1.1) (g' := fun x ↦ ((g x)⁻¹).1.1) (fun x ↦ inv_val_mul L (g x))
    (fun V hV ↦ by
      choose W hW using hV
      have e1 : V = carrierMatField L W := funext hW
      rw [e1]
      exact gauge_eq_of_expSites L hF hg W) l hl fun e ↦ ⟨U e, rfl⟩

omit [∀ μ, NeZero (N μ)] in
theorem siteTurn_mem {g : Site4D N → carrierRange L} {X : Link4D N → 𝓜}
    (hX : ∀ e, X e ∈ 𝔤) (e : Link4D N) : siteTurn L g X e ∈ 𝔤 :=
  lieTangent_ad_mem (hClosed := isClosed_carrierRange L) (g (shiftSite4D e.1 e.2)).2 (hX e)

omit [∀ μ, NeZero (N μ)] in
theorem norm_siteTurn (g : Site4D N → carrierRange L) (X : Link4D N → 𝓜) (e : Link4D N) :
    ‖siteTurn L g X e‖ = ‖X e‖ := by
  rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
  exact (frobNorm_unitary_mul_right _ ((g (shiftSite4D e.1 e.2))⁻¹).1).trans
    (frobNorm_unitary_mul_left (g (shiftSite4D e.1 e.2)).1 _)

omit [∀ μ, NeZero (N μ)] in
/-- A turn near the unit changes a direction little. -/
theorem norm_siteTurn_sub_le {g : Site4D N → carrierRange L} {σ : ℝ}
    (hσ : ∀ x, ‖(g x).1.1 - 1‖ ≤ σ) (X : Link4D N → 𝓜) (e : Link4D N) :
    ‖siteTurn L g X e - X e‖ ≤ 2 * σ * ‖X e‖ := by
  obtain ⟨h, hh⟩ : ∃ h, h = g (shiftSite4D e.1 e.2) := ⟨_, rfl⟩
  have hs := hσ (shiftSite4D e.1 e.2)
  rw [← hh] at hs
  have e1 : siteTurn L g X e - X e =
      (h.1.1 - 1) * X e * (h⁻¹).1.1 + X e * ((h⁻¹).1.1 - 1) := by
    unfold siteTurn
    rw [← hh]
    noncomm_ring
  have k1 : ‖(h.1.1 - 1) * X e * (h⁻¹).1.1‖ ≤ σ * ‖X e‖ := by
    have k : ‖(h.1.1 - 1) * X e * (h⁻¹).1.1‖ = ‖(h.1.1 - 1) * X e‖ := by
      rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
      exact frobNorm_unitary_mul_right _ (h⁻¹).1
    rw [k]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have k2 : ‖X e * ((h⁻¹).1.1 - 1)‖ ≤ σ * ‖X e‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_inv_sub_one, mul_comm]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  ring

/-- **THE THIRD DERIVATIVE OF THE FUNCTION OF A LEVEL IN SQUARE NORMS**, at a field that a gauge
    transformation brings within `r₀` of the unit. -/
theorem abs_third_le_sq_of_turn {F : (Link4D N → 𝓜) → ℝ} {r₀ B₂ B₃ Mf : ℝ}
    (hF : TreeBounds L F r₀ B₂ B₃ Mf) (hB₃ : 0 ≤ B₃) {g : Site4D N → carrierRange L}
    (hg : ExpSites L g) {U : Link4D N → carrierRange L}
    (hU : ∀ e, ‖(gaugeTransform4D g U e).1.1 - 1‖ ≤ r₀) {W₁ W₂ W₃ : Link4D N → 𝓜}
    (hW₁ : ∀ e, W₁ e ∈ 𝔤) (hW₂ : ∀ e, W₂ e ∈ 𝔤) (hW₃ : ∀ e, W₃ e ∈ 𝔤) :
    |rightDers [W₁, W₂, W₃] F (carrierMatField L U)| ≤ B₃ * (49152 * (√(∑ e, ‖W₁ e‖ ^ 2) *
      (√(∑ e, ‖W₂ e‖ ^ 2) * √(∑ e, ‖W₃ e‖ ^ 2)))) := by
  rw [rightDers_turn L hF.gauge hg [W₁, W₂, W₃]
    (mem_three (P := fun X : Link4D N → 𝓜 ↦ ∀ e, X e ∈ 𝔤) hW₁ hW₂ hW₃) U]
  have h := abs_rightDers_three_le_sq hF.gauge.smooth (by norm_num : 6 ≤ 20) hB₃
    (hF.three _ hU) (siteTurn_mem L (g := g) hW₁) (siteTurn_mem L (g := g) hW₂)
    (siteTurn_mem L (g := g) hW₃)
  simp only [norm_siteTurn] at h
  exact h

/-- A direction near a lift, turned by a site field near the unit, is near the lift. -/
theorem turn_close_le {m : ℕ} {A S₁ G₁ γ : ℝ} (hS : 0 ≤ S₁) (hγ : 0 < γ) {p : Site4D N}
    {v : Link4D N → ℝ} {χ : Site4D N → ℝ} (h : GaugedLift m A S₁ G₁ γ p v χ)
    {g : Site4D N → carrierRange L} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ x, ‖(g x).1.1 - 1‖ ≤ σ)
    {a : 𝓜} (hn : ‖a‖ ≤ 1) {W : Link4D N → 𝓜} {η : ℝ}
    (s : ∀ ℓ, ‖W ℓ - (v ℓ + latticeGrad4D χ ℓ) • a‖ ≤ η * pairPow 20 ℓ.1 p) (ℓ : Link4D N) :
    ‖siteTurn L g W ℓ - (v ℓ + latticeGrad4D χ ℓ) • a‖ ≤
      (η + 2 * σ * (wholeNum S₁ γ m + η)) * pairPow 20 ℓ.1 p := by
  have hT : 0 ≤ 2 ^ m * S₁ := by positivity
  have k1 : ‖(v ℓ + latticeGrad4D χ ℓ) • a‖ ≤ wholeNum S₁ γ m * pairPow 20 ℓ.1 p := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) hn).trans ((h.whole ℓ).trans
      ((mul_le_mul_of_nonneg_left (exp_tail_le_pairPow hγ m ℓ.1 p) hT).trans (le_of_eq ?_)))
    unfold wholeNum
    ring
  have k2 : ‖W ℓ‖ ≤ (wholeNum S₁ γ m + η) * pairPow 20 ℓ.1 p := by
    have e1 : W ℓ = (v ℓ + latticeGrad4D χ ℓ) • a +
        (W ℓ - (v ℓ + latticeGrad4D χ ℓ) • a) := (add_sub_cancel _ _).symm
    rw [e1, add_mul]
    exact (norm_add_le _ _).trans (add_le_add k1 (s ℓ))
  have k3 := (norm_siteTurn_sub_le L hσ W ℓ).trans
    (mul_le_mul_of_nonneg_left k2 (mul_nonneg zero_le_two hσ0))
  have e2 : siteTurn L g W ℓ - (v ℓ + latticeGrad4D χ ℓ) • a =
      (siteTurn L g W ℓ - W ℓ) + (W ℓ - (v ℓ + latticeGrad4D χ ℓ) • a) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add k3 (s ℓ)).trans (le_of_eq ?_))
  ring

/-- **THE THIRD DERIVATIVE OF THE FUNCTION OF A LEVEL ALONG THREE LIFTS IN THE TREE FORM OF THE
    COARSE DISTANCES**, at a field that a gauge transformation near the unit brings within `r₀` of
    the unit. -/
theorem abs_third_le_tree_of_turn {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀) {m : ℕ} (hm12 : 12 ≤ m)
    (hN : ∀ μ, 2 ^ m * n₀ ≤ (N μ : ℝ)) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * (2 ^ m * n₀))
    {A S₁ G₁ γ : ℝ} (hA : 0 < A) (hS : 0 ≤ S₁) (hG : 0 ≤ G₁) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64)
    {p₁ p₂ p₃ : Site4D N} {v₁ v₂ v₃ : Link4D N → ℝ} {χ₁ χ₂ χ₃ : Site4D N → ℝ}
    (h₁ : GaugedLift m A S₁ G₁ γ p₁ v₁ χ₁) (h₂ : GaugedLift m A S₁ G₁ γ p₂ v₂ χ₂)
    (h₃ : GaugedLift m A S₁ G₁ γ p₃ v₃ χ₃) {D₁₂ D₁₃ D₂₃ : ℝ} (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃)
    (n₂₃ : 0 ≤ D₂₃) (t₁₂ : D₁₂ ≤ D₁₃ + D₂₃) (t₁₃ : D₁₃ ≤ D₁₂ + D₂₃) (t₂₃ : D₂₃ ≤ D₁₂ + D₁₃)
    (d₁₂ : D₁₂ ≤ (siteInfDist p₁ p₂ : ℝ) / 2 ^ m + 1)
    (d₁₃ : D₁₃ ≤ (siteInfDist p₁ p₃ : ℝ) / 2 ^ m + 1)
    (d₂₃ : D₂₃ ≤ (siteInfDist p₂ p₃ : ℝ) / 2 ^ m + 1)
    {F : (Link4D N → 𝓜) → ℝ} {r₀ B₂ B₃ Mf : ℝ} (hF : TreeBounds L F r₀ B₂ B₃ Mf)
    (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hr₀ : r₀ ≤ treeRadius A S₁ G₁ γ Λ m)
    {g : Site4D N → carrierRange L} (hg : ExpSites L g) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ x, ‖(g x).1.1 - 1‖ ≤ σ) {U : Link4D N → carrierRange L}
    (hU : ∀ e, ‖(gaugeTransform4D g U e).1.1 - 1‖ ≤ r₀) {a₁ a₂ a₃ : 𝓜} (ha₁ : a₁ ∈ 𝔤)
    (ha₂ : a₂ ∈ 𝔤) (ha₃ : a₃ ∈ 𝔤) (hn₁ : ‖a₁‖ ≤ 1) (hn₂ : ‖a₂‖ ≤ 1) (hn₃ : ‖a₃‖ ≤ 1)
    {W₁ W₂ W₃ : Link4D N → 𝓜} (hW₁ : ∀ e, W₁ e ∈ 𝔤) (hW₂ : ∀ e, W₂ e ∈ 𝔤)
    (hW₃ : ∀ e, W₃ e ∈ 𝔤) {η : ℝ} (hη : 0 ≤ η)
    (s₁ : ∀ ℓ, ‖W₁ ℓ - (v₁ ℓ + latticeGrad4D χ₁ ℓ) • a₁‖ ≤ η * pairPow 20 ℓ.1 p₁)
    (s₂ : ∀ ℓ, ‖W₂ ℓ - (v₂ ℓ + latticeGrad4D χ₂ ℓ) • a₂‖ ≤ η * pairPow 20 ℓ.1 p₂)
    (s₃ : ∀ ℓ, ‖W₃ ℓ - (v₃ ℓ + latticeGrad4D χ₃ ℓ) • a₃‖ ≤ η * pairPow 20 ℓ.1 p₃) :
    |rightDers [W₁, W₂, W₃] F (carrierMatField L U)| ≤
      ((treeFactor A S₁ γ m + treeErr S₁ γ (η + 2 * σ * (wholeNum S₁ γ m + η)) m) * B₃ +
        treeLow A G₁ γ Λ m * B₂) * treeD D₁₂ D₁₃ D₂₃ := by
  have hw := wholeNum_nonneg hS hγ m
  have hη' : 0 ≤ η + 2 * σ * (wholeNum S₁ γ m + η) := by positivity
  rw [rightDers_turn L hF.gauge hg [W₁, W₂, W₃]
    (mem_three (P := fun X : Link4D N → 𝓜 ↦ ∀ e, X e ∈ 𝔤) hW₁ hW₂ hW₃) U]
  change |rightDers [siteTurn L g W₁, siteTurn L g W₂, siteTurn L g W₃] F
    (carrierMatField L (gaugeTransform4D g U))| ≤ _
  let _ := lieInner L
  exact abs_rightDers_three_tree_le (E := 𝔤) hn₀ hm12 hN hΛ hA hS hG hγ hγ1 h₁ h₂ h₃ n₁₂ n₁₃ n₂₃
    t₁₂ t₁₃ t₂₃ d₁₂ d₁₃ d₂₃ hF.gauge (groupField_carrier L (gaugeTransform4D g U))
    (𝔤).subtypeₗᵢ (fun a ↦ a.2) (fun e ↦ (hU e).trans hr₀) hB₂ hB₃ (hF.two _ hU)
    (hF.three _ hU) (c₁ := ⟨a₁, ha₁⟩) (c₂ := ⟨a₂, ha₂⟩) (c₃ := ⟨a₃, ha₃⟩) hn₁ hn₂ hn₃
    (siteTurn_mem L hW₁) (siteTurn_mem L hW₂) (siteTurn_mem L hW₃) hη'
    (turn_close_le L hS hγ h₁ hσ0 hσ hn₁ s₁) (turn_close_le L hS hγ h₂ hσ0 hσ hn₂ s₂)
    (turn_close_le L hS hγ h₃ hσ0 hσ hn₃ s₃)

end Turn

/-! ## Section 2. The potential of a chain near a point, with a gauge change at the finest level -/

/-- A product of terms at most `c`, `1 ≤ c`, over a list of the length at most `n`. -/
theorem list_prod_le_pow {Z : Type*} (f : Z → ℝ) {c : ℝ} (hc : 1 ≤ c) (hf : ∀ z, 0 ≤ f z) :
    ∀ (l : List Z) (n : ℕ), (∀ z ∈ l, f z ≤ c) → l.length ≤ n → (l.map f).prod ≤ c ^ n := by
  intro l
  induction l with
  | nil => exact fun n _ _ ↦ one_le_pow₀ hc
  | cons z l ih =>
    intro n hz hn
    rcases n with _ | n
    · exact absurd hn (Nat.not_succ_le_zero _)
    · rw [List.map_cons, List.prod_cons, pow_succ']
      exact mul_le_mul (hz z List.mem_cons_self)
        (ih n (fun w hw ↦ hz w (List.mem_cons_of_mem _ hw)) (Nat.le_of_succ_le_succ hn))
        (list_prod_nonneg_of f hf l) (zero_le_one.trans hc)

/-- The number of the third derivative in square norms. -/
def thirdNum (C amax B₃ : ℝ) : ℝ := C * amax * 7681 ^ 3 + 49152 * B₃

/-- The number of the derivatives at every field, for directions with the sums at most `R`. -/
def crudeSum (A R Mf : ℝ) : ℝ := 2 * crudeNum A * (15361 * (1 + R)) ^ 3 + Mf * (1 + R) ^ 3

section Base

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- **A POINT `U₁` OF A CHAIN ABOVE THE COARSE FIELD `V`, NEAR THE UNIT, WITH A SMOOTH GAUGE AT THE
    FINEST LEVEL.** The kernels of the steps have the bounds of `KernelBounds` at sharpnesses
    between `a₀` and `amax`; the finest function `F` has the bounds `TreeBounds`; `V` and every
    configuration within `2 b` of `U₁` at the links off `S` are within `ϑ` of the unit; and one
    gauge transformation `g` of the finest level, within `σ` of the unit, brings the finest fields
    of these configurations within `r₀` of the unit. -/
structure TurnedBase (C b₁ a₀ amax : ℝ) (a : ℕ → ℝ) (k m : ℕ) (S : Finset (ChainIdx N k m))
    (F : (Link4D (N (k + m)) → 𝓜) → ℝ) (r₀ B₂ B₃ Mf : ℝ) (V : Link4D (N k) → carrierRange L)
    (U₁ : ChainIdx N k m → carrierRange L) (ϑ b σ : ℝ)
    (g : Site4D (N (k + m)) → carrierRange L) : Prop where
  kernel : KernelBounds L C b₁ a₀
  sharp : ∀ j, a₀ ≤ a j
  sharp_le : ∀ j, a j ≤ amax
  radius_nonneg : 0 ≤ ϑ
  radius : 1920 * ϑ ≤ b₁
  level : TreeBounds L F r₀ B₂ B₃ Mf
  near : ∀ U : ChainIdx N k m → carrierRange L,
    (∀ j ∉ S, frobNorm ((U j).1.1 - (U₁ j).1.1) ≤ 2 * b) → NearUnit L N ϑ V (heldField L S U)
  sites : ExpSites L g
  turn : ∀ x, ‖(g x).1.1 - 1‖ ≤ σ
  moved : ∀ U : ChainIdx N k m → carrierRange L,
    (∀ j ∉ S, frobNorm ((U j).1.1 - (U₁ j).1.1) ≤ 2 * b) →
      ∀ e, ‖(gaugeTransform4D g (lastGroup L N k m V (heldField L S U)) e).1.1 - 1‖ ≤ r₀

variable {L N} {C b₁ a₀ amax : ℝ} {a : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)}
  {F : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} {r₀ B₂ B₃ Mf : ℝ}
  {V : Link4D (N k) → carrierRange L} {U₁ : ChainIdx N k m → carrierRange L} {ϑ b σ : ℝ}
  {g : Site4D (N (k + m)) → carrierRange L}

theorem sharp_pos_of_base (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g)
    (j : ℕ) : 0 < a j := zero_lt_one.trans_le (h.kernel.one_le.trans (h.sharp j))

/-- **THE THIRD DERIVATIVE OF THE POTENTIAL OF A CHAIN NEAR THE POINT, IN SQUARE NORMS**, with a
    number free of the box, of the number of the steps and of the number of the free links. -/
theorem abs_third_near_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g) (hB₃ : 0 ≤ B₃)
    {U : ChainIdx N k m → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₁ j).1.1) ≤ 2 * b)
    {z w v : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)} (hz : AlgDir L N z)
    (hw : AlgDir L N w) (hv : AlgDir L N v) :
    |rightDers [z, w, v] (chainPotential N a Rt (matrixHom L) k m F)
        (carrierMatField L V, unitOn S (matrixHom L) U)| ≤
      thirdNum C amax B₃ *
        (√(dirSq N k m z) * (√(dirSq N k m w) * √(dirSq N k m v))) := by
  have ham : 0 ≤ amax := (sharp_pos_of_base h 0).le.trans (h.sharp_le 0)
  have k1 := (abs_third_chainKernel_le h.kernel h.sharp h.radius_nonneg h.radius k m
    (h.near U hU) hz hw hv).trans (chainCub_le_roots N hN
      (fun j ↦ mul_le_mul_of_nonneg_left (h.sharp_le j) h.kernel.nonneg)
      (mul_nonneg h.kernel.nonneg ham) k m z w v)
  have k2 := abs_third_le_sq_of_turn L h.level hB₃ h.sites (h.moved U hU)
    (algDir_last hz) (algDir_last hw) (algDir_last hv)
  have sz := Real.sqrt_le_sqrt (sum_last_sq_le N k m z)
  have sw := Real.sqrt_le_sqrt (sum_last_sq_le N k m w)
  have sv := Real.sqrt_le_sqrt (sum_last_sq_le N k m v)
  have k3 := mul_le_mul sz (mul_le_mul sw sv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have k4 := k2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3
    (by norm_num : (0 : ℝ) ≤ 49152)) hB₃)
  rw [point_eq_chainPoint, rightDers_chainPotential N a Rt (unitaryHom_matrixHom L).cont k m
    h.level.gauge.smooth, lastCLM_chainPoint]
  refine (abs_add_le _ _).trans ((add_le_add k1 k4).trans (le_of_eq ?_))
  unfold thirdNum
  ring

/-- **THE DERIVATIVES OF THE POTENTIAL OF A CHAIN AT EVERY CONFIGURATION**, orders one, two and
    three, for directions with the sums of the norms at most `R`. -/
theorem abs_any_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g) (hMf : 0 ≤ Mf)
    {R : ℝ} (hR : 0 ≤ R) (U : ChainIdx N k m → carrierRange L)
    (l : List ((Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜))) (hl0 : l ≠ [])
    (hl3 : l.length ≤ 3) (hl : ∀ z ∈ l, AlgDir L N z) (hs : ∀ z ∈ l, dirSum N k m z ≤ R) :
    |rightDers l (chainPotential N a Rt (matrixHom L) k m F)
        (carrierMatField L V, unitOn S (matrixHom L) U)| ≤
      crudeSum (traceSize L * amax) R Mf := by
  have hA : ∀ j, traceSize L * a j ≤ traceSize L * amax := fun j ↦
    mul_le_mul_of_nonneg_left (h.sharp_le j) (traceSize_nonneg L)
  have ham : 0 ≤ amax := (sharp_pos_of_base h 0).le.trans (h.sharp_le 0)
  have hA0 : 0 ≤ traceSize L * amax := mul_nonneg (traceSize_nonneg L) ham
  have k1 := abs_rightDers_chainKernel_le_dirSum L N hN (fun j ↦ (sharp_pos_of_base h j).le) hA
    k m V (heldField L S U) l hl0 hl3
  have p1 : (l.map fun z ↦ 15361 * dirSum N k m z).prod ≤ (15361 * (1 + R)) ^ 3 :=
    list_prod_le_pow _ (by linarith)
      (fun z ↦ mul_nonneg (by norm_num) (dirSum_nonneg N k m z)) l 3
      (fun z hz ↦ mul_le_mul_of_nonneg_left (by linarith [hs z hz]) (by norm_num)) hl3
  have k2 := h.level.crude (lastGroup L N k m V (heldField L S U)) (l.map (lastCLM N k m))
    (fun hn ↦ hl0 (List.map_eq_nil_iff.mp hn)) (by rw [List.length_map]; exact hl3)
    (fun W hW e ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hW
      exact algDir_last (hl z hz) e)
  rw [List.map_map] at k2
  have p2 : (l.map fun z ↦ ∑ e, ‖lastCLM N k m z e‖).prod ≤ (1 + R) ^ 3 :=
    list_prod_le_pow _ (by linarith)
      (fun z ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) l 3
      (fun z hz ↦ (sum_last_le N k m z).trans (by linarith [hs z hz])) hl3
  rw [point_eq_chainPoint, rightDers_chainPotential N a Rt (unitaryHom_matrixHom L).cont k m
    h.level.gauge.smooth, lastCLM_chainPoint]
  unfold crudeSum
  refine (abs_add_le _ _).trans (add_le_add
    (k1.trans (mul_le_mul_of_nonneg_left p1 (mul_nonneg zero_le_two (crudeNum_nonneg hA0))))
    (k2.trans (mul_le_mul_of_nonneg_left p2 hMf)))

variable (L N) in
/-- **AN EXACT LIFT OF A COARSE DIRECTION THROUGH A CHAIN AT THE POINT `U₁`, NEAR A SMOOTH LIFT WITH
    ITS GAUGE FUNCTION.** The direction `X` of the coarse links and `Y` of the free links: the
    derivative of the force of the pair along every direction of the free links vanishes at `U₁`;
    the pair is under the power weight of a place `p` of the finest lattice with the size `B`; and
    at the finest level it is a lift with a gauge function along one vector of the Lie algebra, up
    to `η` times the power weight. -/
structure LinkLift (a : ℕ → ℝ) (k m : ℕ) (S : Finset (ChainIdx N k m))
    (F : (Link4D (N (k + m)) → 𝓜) → ℝ) (V : Link4D (N k) → carrierRange L)
    (U₁ : ChainIdx N k m → carrierRange L) (A S₁ G₁ γ η B : ℝ) (p : Site4D (N (k + m)))
    (X : Link4D (N k) → 𝓜) (Y : ChainIdx N k m → 𝓜) : Prop where
  coarse : ∀ ℓ, X ℓ ∈ 𝔤
  free : Y ∈ freeDirs L S
  exact : ∀ x ∈ freeDirs L S, rightDers [((0 : Link4D (N k) → 𝓜), x), (X, Y)]
    (chainPotential N a Rt (matrixHom L) k m F)
      (carrierMatField L V, unitOn S (matrixHom L) U₁) = 0
  tail : TailDir N k m B p (X, Y)
  lift : ∃ (v : Link4D (N (k + m)) → ℝ) (χ : Site4D (N (k + m)) → ℝ), ∃ c ∈ 𝔤, ‖c‖ ≤ 1 ∧
    GaugedLift m A S₁ G₁ γ p v χ ∧ ∀ ℓ, ‖lastCLM N k m (X, Y) ℓ -
      (v ℓ + latticeGrad4D χ ℓ) • c‖ ≤ η * pairPow 20 ℓ.1 p

variable {A S₁ G₁ γ η B : ℝ} {p : Site4D (N (k + m))}
  {X : Link4D (N k) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
  {Y : ChainIdx N k m → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}

theorem algDir_of_lift (hl : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p X Y) :
    AlgDir L N ((X, Y) : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) :=
  ⟨hl.coarse, hl.free.1⟩

omit [∀ k μ, NeZero (N k μ)] in
theorem algDir_zero_left {x : ChainIdx N k m → 𝓜} (hx : x ∈ freeDirs L S) :
    AlgDir L N (((0 : Link4D (N k) → 𝓜), x) : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) :=
  ⟨fun _ ↦ Submodule.zero_mem _, hx.1⟩

/-- The square norm of a direction of the links of the chain alone. -/
theorem sqrt_dirSq_zero_left (x : ChainIdx N k m → 𝓜) :
    √(dirSq N k m ((0 : Link4D (N k) → 𝓜), x)) = fieldRoot x := by
  have h1 : ∑ ℓ : Link4D (N k), ‖(0 : Link4D (N k) → 𝓜) ℓ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
  have h2 : dirSq N k m ((0 : Link4D (N k) → 𝓜), x) = ∑ i, frobNorm (x i) ^ 2 := by
    change ∑ ℓ : Link4D (N k), ‖(0 : Link4D (N k) → 𝓜) ℓ‖ ^ 2 + ∑ i, ‖x i‖ ^ 2 = _
    rw [h1, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ringNorm_eq_frobNorm]
  rw [h2]
  rfl

/-- **SUCH A LIFT IS A NEAR LIFT IN THE SENSE OF ROOT 2759**, with no residual force at the
    point. -/
theorem nearLift_of_lift (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g) (hB₃ : 0 ≤ B₃)
    (hMf : 0 ≤ Mf) (hB : 0 ≤ B) (hl : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p X Y) :
    NearLift L S (chainPotential N a Rt (matrixHom L) k m F) (carrierMatField L V) U₁ b 0
      (thirdNum C amax B₃ * (B * tailSum m))
      (crudeSum (traceSize L * amax) (B * tailSum m) Mf) X Y where
  free := hl.free
  residual x hx := by
    rw [hl.exact x hx, abs_zero, zero_mul]
  near U hU x hx := by
    have k1 := abs_third_near_le hN h hB₃ hU (algDir_zero_left (N := N) (k := k) hx)
      (algDir_zero_left (N := N) (k := k) hx) (algDir_of_lift hl)
    have k2 := sqrt_dirSq_le_of_tail N hN hB hl.tail
    have hT : 0 ≤ thirdNum C amax B₃ := by
      have ham : 0 ≤ amax := (sharp_pos_of_base h 0).le.trans (h.sharp_le 0)
      have := mul_nonneg h.kernel.nonneg ham
      unfold thirdNum
      positivity
    have hf := fieldRoot_nonneg x
    rw [sqrt_dirSq_zero_left] at k1
    refine k1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left k2 hf) hf) hT).trans (le_of_eq ?_))
    ring
  crude U := by
    refine abs_any_le hN h hMf (mul_nonneg hB (zero_le_one.trans (one_le_tailSum m))) U
      [(X, Y)] (List.cons_ne_nil _ _) (by norm_num) (fun z hz ↦ ?_) fun z hz ↦ ?_
    · rw [List.mem_singleton.mp hz]
      exact algDir_of_lift hl
    · rw [List.mem_singleton.mp hz]
      exact dirSum_le_of_tail N hN hB hl.tail

/-- The second derivative along two such lifts is flat near the point in the sense of root 2759. -/
theorem nearFlat_of_lifts (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g) (hB₃ : 0 ≤ B₃)
    (hMf : 0 ≤ Mf) (hB : 0 ≤ B) {q : Site4D (N (k + m))} {X' : Link4D (N k) → 𝓜}
    {Y' : ChainIdx N k m → 𝓜} (hl : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p X Y)
    (hl' : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B q X' Y') :
    NearFlat L S (rightDers [(X, Y), (X', Y')] (chainPotential N a Rt (matrixHom L) k m F))
      (carrierMatField L V) U₁ b (thirdNum C amax B₃ * (B * tailSum m) ^ 2)
      (crudeSum (traceSize L * amax) (B * tailSum m) Mf) where
  near U hU x hx := by
    have k1 := abs_third_near_le hN h hB₃ hU (algDir_zero_left (N := N) (k := k) hx)
      (algDir_of_lift hl) (algDir_of_lift hl')
    have k2 := sqrt_dirSq_le_of_tail N hN hB hl.tail
    have k3 := sqrt_dirSq_le_of_tail N hN hB hl'.tail
    have hT : 0 ≤ thirdNum C amax B₃ := by
      have ham : 0 ≤ amax := (sharp_pos_of_base h 0).le.trans (h.sharp_le 0)
      have := mul_nonneg h.kernel.nonneg ham
      unfold thirdNum
      positivity
    have hf := fieldRoot_nonneg x
    have hR : 0 ≤ B * tailSum m := mul_nonneg hB (zero_le_one.trans (one_le_tailSum m))
    rw [sqrt_dirSq_zero_left] at k1
    refine k1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul k2 k3 (Real.sqrt_nonneg _) hR) hf) hT).trans (le_of_eq ?_))
    ring
  crude U := by
    refine abs_any_le hN h hMf (mul_nonneg hB (zero_le_one.trans (one_le_tailSum m))) U
      [(X, Y), (X', Y')] (List.cons_ne_nil _ _) (by norm_num) (fun z hz ↦ ?_) fun z hz ↦ ?_
    · rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]
        exact algDir_of_lift hl
      · rw [List.mem_singleton.mp hz]
        exact algDir_of_lift hl'
    · rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]
        exact dirSum_le_of_tail N hN hB hl.tail
      · rw [List.mem_singleton.mp hz]
        exact dirSum_le_of_tail N hN hB hl'.tail

/-- **THE MAIN NUMBER OF THE THIRD ORDER AT THE NEXT LEVEL**: the factor of `B₃` with the errors of
    the lifts, the lower order in `B₂`, and the kernels of the steps. -/
def thirdMain (A S₁ G₁ γ Λ η σ B Cmax B₂ B₃ : ℝ) (m : ℕ) : ℝ :=
  (treeFactor A S₁ γ m + treeErr S₁ γ (η + 2 * σ * (wholeNum S₁ γ m + η)) m) * B₃ +
    treeLow A G₁ γ Λ m * B₂ + Cmax * (cubNum m * (B * (B * B))) * 2 ^ 40

/-- The number of the fluctuations about the point: with the bound `T` of the third order in
    square norms, the size `R` of the lifts, the crude bound `M`, the radius `s` of the event and
    `e ^ 3` the weight of its complement. -/
def thirdRest (T R M s e : ℝ) : ℝ :=
  M * e ^ 3 +
    (6 * ((2 * (T * R ^ 2) * s + e * (2 * M)) * (2 * (T * R) * s ^ 2 + e * (2 * M))) +
      6 * (2 * (T * R) * s ^ 2 + e * (2 * M)) ^ 3)

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY OF A CHAIN OF BLOCK STEPS AT A COARSE FIELD NEAR THE
    UNIT, IN THE TREE FORM OF THE COARSE DISTANCES.** FROM: a point `U₁` of the chain in the sense
    of `TurnedBase`; three coarse directions with exact lifts at `U₁` in the sense of `LinkLift`,
    at places `p₁`, `p₂`, `p₃`; coarse distances `D_ij` with the triangle inequality, at most the
    distances of the places in the unit `2 ^ m` plus one; and the event that the configuration is
    within `s` of `U₁` in the square norm, its complement of the weight at most `e ^ 3`. THEN the
    third derivative along the three directions is at most `thirdMain` times the tree form, plus
    `thirdRest`. -/
theorem abs_third_paramFree_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g) (hB₂ : 0 ≤ B₂)
    (hB₃ : 0 ≤ B₃) (hMf : 0 ≤ Mf) (hσ : 0 ≤ σ) {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀) (hm12 : 12 ≤ m)
    (hNf : ∀ μ, 2 ^ m * n₀ ≤ (N (k + m) μ : ℝ))
    (hΛ : ∀ μ, (N (k + m) μ : ℝ) ≤ Λ * (2 ^ m * n₀)) (hA : 0 < A) (hS : 0 ≤ S₁)
    (hG : 0 ≤ G₁) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) (hr₀ : r₀ ≤ treeRadius A S₁ G₁ γ Λ m)
    (hη : 0 ≤ η) (hB : 0 ≤ B) {p₁ p₂ p₃ : Site4D (N (k + m))} {D₁₂ D₁₃ D₂₃ : ℝ}
    (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃) (n₂₃ : 0 ≤ D₂₃) (t₁₂ : D₁₂ ≤ D₁₃ + D₂₃)
    (t₁₃ : D₁₃ ≤ D₁₂ + D₂₃) (t₂₃ : D₂₃ ≤ D₁₂ + D₁₃)
    (d₁₂ : D₁₂ ≤ (siteInfDist p₁ p₂ : ℝ) / 2 ^ m + 1)
    (d₁₃ : D₁₃ ≤ (siteInfDist p₁ p₃ : ℝ) / 2 ^ m + 1)
    (d₂₃ : D₂₃ ≤ (siteInfDist p₂ p₃ : ℝ) / 2 ^ m + 1)
    {X₁ X₂ X₃ : Link4D (N k) → 𝓜} {Y₁ Y₂ Y₃ : ChainIdx N k m → 𝓜}
    (l₁ : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p₁ X₁ Y₁)
    (l₂ : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p₂ X₂ Y₂)
    (l₃ : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p₃ X₃ Y₃) (hbL : b < expSurjDelta L)
    {s e : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L))
      (fun U ↦ chainPotential N a Rt (matrixHom L) k m F
        (carrierMatField L V, unitOn S (matrixHom L) U))
      ({U : ChainIdx N k m → carrierRange L | offDist L S U₁ U ≤ s}ᶜ.indicator
        fun _ ↦ (1 : ℝ)) e 3) :
    |rightDers [X₁, X₂, X₃] (paramFree
        (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
          (chainPotential N a Rt (matrixHom L) k m F)) (carrierMatField L V)| ≤
      thirdMain A S₁ G₁ γ Λ η σ B (C * amax) B₂ B₃ m * treeD D₁₂ D₁₃ D₂₃ +
        thirdRest (thirdNum C amax B₃) (B * tailSum m)
          (crudeSum (traceSize L * amax) (B * tailSum m) Mf) s e := by
  have hP : ContDiff ℝ ∞ (chainPotential N a Rt (matrixHom L) k m F) :=
    contDiff_chainPotential N a Rt (unitaryHom_matrixHom L).cont k m h.level.gauge.smooth
  have ham : 0 ≤ amax := (sharp_pos_of_base h 0).le.trans (h.sharp_le 0)
  have hCa : 0 ≤ C * amax := mul_nonneg h.kernel.nonneg ham
  have hT : 0 ≤ thirdNum C amax B₃ := by
    unfold thirdNum
    positivity
  have hR : 0 ≤ B * tailSum m := mul_nonneg hB (zero_le_one.trans (one_le_tailSum m))
  have hA0 : 0 ≤ traceSize L * amax := mul_nonneg (traceSize_nonneg L) ham
  have hM : 0 ≤ crudeSum (traceSize L * amax) (B * tailSum m) Mf := by
    have := crudeNum_nonneg hA0
    unfold crudeSum
    positivity
  have t0 := (treeD_pos n₁₂ n₁₃ n₂₃).le
  have hmain : 0 ≤ thirdMain A S₁ G₁ γ Λ η σ B (C * amax) B₂ B₃ m := by
    have hΛ0 : 0 ≤ Λ := aspect_nonneg (mul_pos (by positivity) (zero_lt_one.trans_le hn₀)) hΛ
    have hw0 := wholeNum_nonneg hS hγ m
    have hf0 := farConst_nonneg hS hγ
    have hl0 := treeLowNumber_nonneg hA.le hG (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m) hΛ0
    have hc0 := (treeConv_pos 20).le
    have hq0 := cubNum_nonneg m
    unfold thirdMain treeFactor treeErr treeLow
    positivity
  -- the fluctuations
  have k1 := abs_third_sub_mean_le L hP hbL le_rfl (mul_nonneg hT hR)
    (mul_nonneg hT (sq_nonneg _)) hM hs hsb hw (nearLift_of_lift hN h hB₃ hMf hB l₃)
    (nearLift_of_lift hN h hB₃ hMf hB l₂) (nearLift_of_lift hN h hB₃ hMf hB l₁)
    (nearFlat_of_lifts hN h hB₃ hMf hB l₂ l₃) (nearFlat_of_lifts hN h hB₃ hMf hB l₁ l₃)
    (nearFlat_of_lifts hN h hB₃ hMf hB l₁ l₂)
  -- the mean
  have k2 := sum_abs_mean_le L hP hw (Finset.univ : Finset Unit)
    (T := fun _ ↦ rightDers [(X₁, Y₁), (X₂, Y₂), (X₃, Y₃)]
      (chainPotential N a Rt (matrixHom L) k m F))
    (fun _ _ ↦ contDiff_rightDers hP _) (mul_nonneg hmain t0) hM
    (fun U hU ↦ by
      rw [Fintype.sum_unique]
      have hU' : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₁ j).1.1) ≤ 2 * b := fun j hj ↦ by
        have := frob_le_offDist L U₁ U hj
        linarith
      obtain ⟨v₁, χ₁, c₁, hc₁, hn₁, g₁, s₁⟩ := l₁.lift
      obtain ⟨v₂, χ₂, c₂, hc₂, hn₂, g₂, s₂⟩ := l₂.lift
      obtain ⟨v₃, χ₃, c₃, hc₃, hn₃, g₃, s₃⟩ := l₃.lift
      have i1 := (abs_third_chainKernel_le h.kernel h.sharp h.radius_nonneg h.radius k m
        (h.near U hU') (algDir_of_lift l₁) (algDir_of_lift l₂) (algDir_of_lift l₃)).trans
        (chainCub_le_treeW N hN
          (fun j ↦ mul_le_mul_of_nonneg_left (h.sharp_le j) h.kernel.nonneg) hCa k m hB hB hB
          l₁.tail l₂.tail l₃.tail)
      have i2 := abs_third_le_tree_of_turn L hn₀ hm12 hNf hΛ hA hS hG hγ hγ1 g₁ g₂ g₃ n₁₂ n₁₃
        n₂₃ t₁₂ t₁₃ t₂₃ d₁₂ d₁₃ d₂₃ h.level hB₂ hB₃ hr₀ h.sites hσ h.turn (h.moved U hU') hc₁
        hc₂ hc₃ hn₁ hn₂ hn₃ (algDir_last (algDir_of_lift l₁)) (algDir_last (algDir_of_lift l₂))
        (algDir_last (algDir_of_lift l₃)) hη s₁ s₂ s₃
      have hcub : 0 ≤ C * amax * (cubNum m * (B * (B * B))) :=
        mul_nonneg hCa (mul_nonneg (cubNum_nonneg m) (mul_nonneg hB (mul_nonneg hB hB)))
      have i3 := i1.trans (mul_le_mul_of_nonneg_left
        (treeW_le_treeD n₁₂ n₁₃ n₂₃ d₁₂ d₁₃ d₂₃) hcub)
      rw [point_eq_chainPoint, rightDers_chainPotential N a Rt (unitaryHom_matrixHom L).cont
        k m h.level.gauge.smooth, lastCLM_chainPoint]
      refine (abs_add_le _ _).trans ((add_le_add i3 i2).trans (le_of_eq ?_))
      unfold thirdMain
      ring)
    (fun U ↦ by
      rw [Fintype.sum_unique]
      exact abs_any_le hN h hMf hR U _ (List.cons_ne_nil _ _) (by norm_num)
        (mem_three (algDir_of_lift l₁) (algDir_of_lift l₂) (algDir_of_lift l₃))
        (mem_three (P := fun z ↦ dirSum N k m z ≤ B * tailSum m)
          (dirSum_le_of_tail N hN hB l₁.tail) (dirSum_le_of_tail N hN hB l₂.tail)
          (dirSum_le_of_tail N hN hB l₃.tail)))
  rw [Fintype.sum_unique] at k2
  obtain ⟨x, hx⟩ : ∃ x, x = rightDers [X₁, X₂, X₃] (paramFree
    (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
      (chainPotential N a Rt (matrixHom L) k m F)) (carrierMatField L V) := ⟨_, rfl⟩
  rw [← hx] at k1 ⊢
  have k3 := (abs_sub_abs_le_abs_sub x _).trans k1
  have e0 : ∀ T' R' s' : ℝ, 2 * (0 : ℝ) * s' + 2 * (T' * R') * s' ^ 2 = 2 * (T' * R') * s' ^ 2 :=
    fun T' R' s' ↦ by ring
  rw [e0] at k3
  unfold thirdRest
  linarith

/-- The same for the free energy of the chain, one step after the other. -/
theorem rightDers_chainFree_eq (S' : (j : ℕ) → Finset (Link4D (N j))) (a : ℕ → ℝ) (k m : ℕ)
    {F : (Link4D (N (k + m)) → 𝓜) → ℝ} (hF : ContDiff ℝ ∞ F) (l : List (Link4D (N k) → 𝓜))
    (V : Link4D (N k) → 𝓜) :
    rightDers l (chainFree N S' a Rt (matrixHom L) k m F) V =
      rightDers l (paramFree (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L))
        (unitOn (chainFrozen N S' k m) (matrixHom L))
          (chainPotential N a Rt (matrixHom L) k m F)) V := by
  have e : chainFree N S' a Rt (matrixHom L) k m F =
      paramFree (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L))
        (unitOn (chainFrozen N S' k m) (matrixHom L))
          (chainPotential N a Rt (matrixHom L) k m F) :=
    funext fun W ↦ chainFree_eq_paramFree N S' a Rt (unitaryHom_matrixHom L).cont k m hF W
  rw [e]

end Base

end

end Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
