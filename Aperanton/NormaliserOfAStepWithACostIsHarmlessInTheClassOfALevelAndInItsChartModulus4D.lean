/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D
import Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
import Aperanton.ChartModulusOfAStepWithAnyLinkKernelFromTheBoundsOfItsFineWeightAndOfItsKernel4D

/-!
# The normaliser of a step with a cost is harmless in the class of a level and in its chart modulus

Namespace
`Aperanton.NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D`.

## What it binds

The step with a cost of root 2902: the coarse link `ℓ` has the density
`exp (a φ (A_ℓ(U)* v)) / M_ℓ(U)`, `A` any average over weighted paths of fine links, and every
coarse plaquette has the factor `exp (- lam χ(D_p V))`, `χ` zero up to a threshold `t` of the
deficit `D_p`; `normFree`, minus the logarithm of the normaliser, a smooth function of the fine
matrix field. The fine potential of the step is `F - normFree`, `F` the potential of the level above
(`facFine_costFactor_eq`). The class of a level in the induction on the depth: `TreeBounds` (root
2833) and `RegionStep` (root 2879), with the decay of the weights `(1 + d) ^ (- 20)`, and the
chart modulus of the weight of a level with any link kernel,
`ChartModulusOfLevelWeightsWithAnyKernel` (root 2829).

## What it proves

1. CUMULANTS UNDER TWO CLOSE LAWS (`CloseMeans.cov_le`, `CloseMeans.cum_le`,
   `CloseMeans.third_le`): when two means differ by at most `κ` times the size on the functions of a
   set of links, then their covariances differ by at most `3 κ`, their third cumulants by `13 κ`,
   and the polynomials of the third derivative of a free energy by the sum of these.
2. THE LAW WITH THE COST IS CLOSE TO THE ONE WITHOUT ABOUT THREE PLACES (`closeMeans_three`): on the
   functions of the links of three balls of the radius two, at any distances of each other, within
   `nearConst` times the chance of a rough link, where the fine field is near the unit about every
   coarse site up to the distance `4 n + 2` from the three places, in gauges of their own. Farther
   off nothing is asked.
3. THE FIRST THREE DERIVATIVES OF THE NORMALISER AT ANY FINE LINKS WITH CLEAN SURROUNDINGS
   (`abs_rightDers_normFree_near_le`): each is the difference of ONE polynomial of the scores under
   these two laws, for without a cost the normaliser is one.
4. ONE LINK FAR FROM THE OTHERS (`abs_rightDers_normFree_far_le`): the second and the third
   derivative across a clean wall have the chance of a crossing of the wall.
5. THE TREE FORM (`exists_linkTree_normFree`): with the sharpness `a₀ κ` and the cost `c₀ κ` the
   first three derivatives at fine links are at most `C κ ^ 3 exp (- a₀ r κ / 8)` times the tree
   form of any chosen power of the distances; the constants read neither `κ` nor the box.
6. THE CLASS OF A LEVEL (`exists_treeBounds_normFree`, `regionStep_sub`,
   `exists_regionStep_sub_normFree`): for every compact connected simple group the normaliser has
   `TreeBounds` with numbers exponentially small in `κ`, and a `RegionStep` for `F` is one for
   `F - normFree` with the constants `C₂`, `C₃` and the error of the form each raised by
   `C κ ^ 2 exp (- c₁ κ)` and the power of the crude bound raised by four.
7. THE CHART MODULUS (`chartModulus_with_cost`, `su2_chartModulus_with_cost`): where the weight of a
   level has the modulus `(α / 17408) κ` for a step with any link kernel, it has THE SAME modulus
   for the step with the cost, for kernels with half of the errors allowed without it. For SU(2) it
   holds with no further hypothesis.

## The proof

Given the fine field the coarse links are independent up to the factors of the cost, and the
derivatives of the logarithm of a normaliser are the cumulants of the scores under this law. With no
cost they are zero. Near a place with clean surroundings the two laws are close by root 2885,
which gives item 3; of three links that are not all near each other one is separated from the two
others by a wall of the order of the largest distance, and root 2902 gives item 4. The two
together are the tree form. For the chart modulus the normaliser is moved into the link kernel as
one shared factor (`sharedKernel`), where root 2829 takes it.

## The row

Root 2902 has the normaliser across walls. Roots 2879 and 2829 take the class of the fine
potential of a step and the numbers of its kernel as hypotheses. Here the part of the normaliser in
both is supplied, so a ladder whose steps have an explicit cost has the hypotheses of these roots
from those without one.

## The constants at the values the hypotheses force

`nearConst = 6 · 2 ^ (26245 · 7501)`, its logarithm `1.3646 · 10 ^ 8`. With `a₀ = 1`, `t = 1 / 10`
and the largest charge `c₀ Q = 1 / 10` of a plaquette: `r = 1 / 400`, the rate is `1 / 3200`,
`K = 7681`, the height `n = 2122324`, so the surroundings are clean up to `8489298` coarse
steps, and `nearConst exp (- κ / 3200) ≤ 1` from `κ = 4.4 · 10 ^ 11` on. AGAINST THE QUANTITY IT IS
USED WITH: the class asks a fixed constant and the modulus a fixed multiple of `κ`; both numbers
here are exponentially small in `κ`.

## The controls

No cost: `normFree = 0`, and the derivatives in items 3 to 6 are zero. The member `form` of
`LevelBounds`, a lower bound by the curl alone, is not carried from `F` to `F - normFree`: on the
constant link fields of a torus the curl is zero and the normaliser reads the holonomies around the
torus. The class is carried entry by entry (`NearMat`) and on the directions of a region. The forged
claim leaves the raise of the error of the form out of item 6.

## The field it works towards

The class of a level and the chart modulus of its weight at every level of a ladder whose steps have
an explicit cost of rough plaquettes, for the first clause of the statement on annulus orders (root
2371), the second premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`ClosePair`; `ClosePair.mul_le`; `LocalTest`; `LocalTest.mul`; `covOf`; `cumOf`; `CloseMeans`;
`CloseMeans.cov_le`; `CloseMeans.cum_le`; `thirdOf`; `CloseMeans.third_le`; `costMean_of_one`;
`abs_costMean_le_size`; `ballHeight`; `threeHeight`; `NearThree`; `threeHeight_le_iff`;
`threeLinks`; `mem_threeLinks`; `card_nearThree_le`; `card_threeLinks_le`; `levels_threeHeight`;
`rareRough_three`; `stepLaws`; `rareLaw_three`; `nearConst`; `nearConst_pos`; `closeMeans_three`;
`rightDers_normFree_eq`; `rightDers_normFree_zero`; `localTest_normScore`;
`abs_rightDers_normFree_near_le`; `rightDers_swap`; `rightDers_swap_last`;
`rightDers_first_to_last`; `farFactor`; `farFactor_nonneg`; `abs_rightDers_normFree_far_le`;
`moveSize`; `one_le_moveSize`; `abs_rightDers_normFree_links_le`;
`abs_rightDers_normFree_crude_le`; `halfUp`; `exists_growth_from`; `exists_pow_mul_half_le`;
`farFactor_le`; `exists_farNumber`; `wallFor`; `wallFor_spec`; `three_places`; `LinkTree`;
`LinkTree.mono`; `one_le_pow_mul_pairPow`; `le_treeW`; `weigh_le`; `wallNumbers_change`;
`blockDist`; `blockDist_symm`; `blockDist_triangle`; `ne_of_blockDist`; `isolated_le`;
`anywhere_le`; `linkTree_of_numbers`; `moveSize_le`; `exists_linkTree_normFree`;
`costFactor_gauge`; `normFree_gauge`; `locallyFlat_of_near`; `gaugeFun_normFree`;
`treeBounds_of_linkTree`; `exists_treeBounds_normFree`; `treeBounds_sub`;
`abs_form_one_le_of_treeBounds`; `regionStep_sub`; `exists_regionStep_sub_normFree`;
`exists_linkPairs_normFree`; `sharedKernel`; `kerOf_sharedKernel`; `heldWeight_sharedKernel`;
`exists_linkBounds_normFree`; `nearUnitBounds_sub`; `exists_pow_mul_exp_le`;
`kernelAgainstStapled_shared`; `facFine_costFactor_eq`; `ChartModulusOfLevelWeightsWithCost`;
`chartModulus_with_cost`; `su2_chartModulus_with_cost`.

## The domain of the statements

Items 1 to 5: every compact group with a unitary matrix homomorphism and a functional with the trace
identity, every average over weighted paths, every smooth cost that is zero up to a positive
threshold. Items 6 and 7: every compact connected simple group, with the real trace of its carrier
and the costs of every power of growth.
-/

namespace Aperanton.NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D

open MeasureTheory Finset Function
open scoped ENNReal ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.SimpleLieMatrixReduction4D
  (carrierOnto carrierRange frobNorm isClosed_carrierRange lieTangent)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (NonTreeIn4D NonTreeOut4D fineBlock4D patchNonTree regActiveCoarseLinks regBlockFibreDim
    regCollarBlocks)
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D (blockFibreLieDim)
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D (nonTreeBgToGroupField)
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (AlignedOnActive)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepChartPot)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (brk contDiff_rightDer contDiff_rightDers rightDer rightDer_comm rightDer_zero_dir rightDers
    rightDers_sub_fun)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun atLink atLink_ne boundThree_of_links boundTwo_of_links rightDers_expand sumThree
    sumTwo)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (bddMeas_param paramCov paramCumThree)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
  (rightDers_zero_fun)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom abs_rightDers_paramFree_le carrier_letters matrixHom unitaryHom_matrixHom)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D (reTraceCLM)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (distPow)
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (distPow_sub_eq pairPow pairPow_pos pairPow_symm treeW treeW_pos)
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
  (TreeBounds)
open Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
  (RegionStep)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (LinkBounds carrierSet chartMatFields_near_unit nearUnitBounds_regionDirs regionLinks
    ringNorm_eq_frobNorm)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (NearUnitBounds carrierMatField chartMatFields fieldRoot_mul_self regionDirs)
open Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
  (LevelBounds rightDers_expand_second)
open Aperanton.ChartModulusOfAStepWithAnyLinkKernelFromTheBoundsOfItsFineWeightAndOfItsKernel4D
  (ChartModulusOfLevelWeightsWithAnyKernel KernelAgainstStapled
    su2_chartModulusOfLevelWeightsWithAnyKernel)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (heldWeight kerOf)
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
  (facFine facMass)
open Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
  (avgFactor kerOf_avgFactor_turn)
open Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
  (MoveInvariant gaugeFun_of_moves gaugeMove)
open Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D
  (PathAverage carriesMove_pathMean_gauge pathMean)
open Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D
open Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D
open Aperanton.FreeEnergyOfLinksWithLocalCostsReadsFarDataThroughTheCollarsBetween4D
open Aperanton.NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D

noncomputable section
/-! ### 1. The cumulants of functions of a few links under two laws that are close -/

section Close

/-- **(1) `ClosePair`.** Two numbers of the size at most `X` whose difference is at most `κ X`. -/
def ClosePair (κ X x x' : ℝ) : Prop := |x| ≤ X ∧ |x'| ≤ X ∧ |x - x'| ≤ κ * X

/-- The products of two close pairs. -/
theorem ClosePair.mul_le {κ X Y x x' y y' : ℝ} (h : ClosePair κ X x x') (h' : ClosePair κ Y y y') :
    |x * y - x' * y'| ≤ 2 * κ * (X * Y) := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨k1, -, k3⟩ := h'
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  have b1 : |x - x'| * |y| ≤ κ * X * Y :=
    mul_le_mul h3 k1 (abs_nonneg _) ((abs_nonneg _).trans h3)
  have b2 : |x'| * |y - y'| ≤ X * (κ * Y) :=
    mul_le_mul h2 k3 (abs_nonneg _) ((abs_nonneg _).trans h2)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add b1 b2).trans (le_of_eq (by ring))

variable {ι S : Type*} [MeasurableSpace S]

/-- **(1) `LocalTest`.** A measurable function of the size at most `M` that reads the links of
    `A`. -/
structure LocalTest (A : Finset ι) (M : ℝ) (f : (ι → S) → ℝ) : Prop where
  meas : Measurable f
  le : ∀ V, |f V| ≤ M
  reads : ∀ V V', (∀ i ∈ A, V i = V' i) → f V = f V'

variable {A : Finset ι} {M₁ M₂ M₃ : ℝ} {f g k : (ι → S) → ℝ}

theorem LocalTest.mul (hf : LocalTest A M₁ f) (hg : LocalTest A M₂ g) :
    LocalTest A (M₁ * M₂) fun V ↦ f V * g V where
  meas := hf.meas.mul hg.meas
  le V := by
    rw [abs_mul]
    exact mul_le_mul (hf.le V) (hg.le V) (abs_nonneg _) ((abs_nonneg _).trans (hf.le V))
  reads V V' h := congrArg₂ (· * ·) (hf.reads V V' h) (hg.reads V V' h)

/-- The covariance of two functions under a mean `m`. -/
def covOf (m : ((ι → S) → ℝ) → ℝ) (f g : (ι → S) → ℝ) : ℝ :=
  m (fun V ↦ f V * g V) - m f * m g

/-- The third cumulant of three functions under a mean `m`. -/
def cumOf (m : ((ι → S) → ℝ) → ℝ) (f g k : (ι → S) → ℝ) : ℝ :=
  m (fun V ↦ f V * g V * k V) - m (fun V ↦ f V * g V) * m k - m (fun V ↦ f V * k V) * m g -
    m (fun V ↦ g V * k V) * m f + 2 * m f * m g * m k

/-- **(1) `CloseMeans`.** Two means that are close on the functions of the links of `A`. -/
def CloseMeans (A : Finset ι) (κ : ℝ) (m m' : ((ι → S) → ℝ) → ℝ) : Prop :=
  ∀ (M : ℝ) (f : (ι → S) → ℝ), LocalTest A M f → ClosePair κ M (m f) (m' f)

variable {κ : ℝ} {m m' : ((ι → S) → ℝ) → ℝ}

/-- **(1) The covariances under two close means.** -/
theorem CloseMeans.cov_le (hm : CloseMeans A κ m m') (hf : LocalTest A M₁ f)
    (hg : LocalTest A M₂ g) : |covOf m f g - covOf m' f g| ≤ 3 * κ * (M₁ * M₂) := by
  have h1 := abs_le.1 (hm _ _ (hf.mul hg)).2.2
  have h2 := abs_le.1 ((hm _ _ hf).mul_le (hm _ _ hg))
  unfold covOf
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- **(1) The third cumulants under two close means.** -/
theorem CloseMeans.cum_le (hm : CloseMeans A κ m m') (hf : LocalTest A M₁ f)
    (hg : LocalTest A M₂ g) (hk : LocalTest A M₃ k) :
    |cumOf m f g k - cumOf m' f g k| ≤ 13 * κ * (M₁ * M₂ * M₃) := by
  have hF := hm _ _ hf
  have hG := hm _ _ hg
  have hK := hm _ _ hk
  have h1 := abs_le.1 (hm _ _ ((hf.mul hg).mul hk)).2.2
  have h2 := abs_le.1 ((hm _ _ (hf.mul hg)).mul_le hK)
  have h3 := abs_le.1 ((hm _ _ (hf.mul hk)).mul_le hG)
  have h4 := abs_le.1 ((hm _ _ (hg.mul hk)).mul_le hF)
  have h5 : |m f * m g * m k - m' f * m' g * m' k| ≤ 3 * κ * (M₁ * M₂ * M₃) := by
    have e : m f * m g * m k - m' f * m' g * m' k =
        (m f * m g - m' f * m' g) * m k + m' f * m' g * (m k - m' k) := by ring
    have b0 := hF.mul_le hG
    have b1 : |m f * m g - m' f * m' g| * |m k| ≤ 2 * κ * (M₁ * M₂) * M₃ :=
      mul_le_mul b0 hK.1 (abs_nonneg _) ((abs_nonneg _).trans b0)
    have b2 : |m' f * m' g| ≤ M₁ * M₂ := by
      rw [abs_mul]
      exact mul_le_mul hF.2.1 hG.2.1 (abs_nonneg _) ((abs_nonneg _).trans hF.2.1)
    have b3 : |m' f * m' g| * |m k - m' k| ≤ M₁ * M₂ * (κ * M₃) :=
      mul_le_mul b2 hK.2.2 (abs_nonneg _) ((abs_nonneg _).trans b2)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (m' f * m' g)]
    exact (add_le_add b1 b3).trans (le_of_eq (by ring))
  have h6 := abs_le.1 h5
  unfold cumOf
  exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.2, h4.2, h6.1],
    by linarith [h1.2, h2.1, h3.1, h4.1, h6.2]⟩

/-- The polynomial of the third derivative of a free energy in the means of its scores. -/
def thirdOf (m : ((ι → S) → ℝ) → ℝ) (h₁ h₂ h₃ h₂₁ h₃₁ h₃₂ h₃₂₁ : (ι → S) → ℝ) : ℝ :=
  m h₃₂₁ - covOf m h₂₁ h₃ - (covOf m h₃₁ h₂ + covOf m h₁ h₃₂ - cumOf m h₁ h₂ h₃)

/-- **(1) The third derivatives under two close means.** -/
theorem CloseMeans.third_le (hm : CloseMeans A κ m m')
    {h₁ h₂ h₃ h₂₁ h₃₁ h₃₂ h₃₂₁ : (ι → S) → ℝ} {c₁ c₂ c₃ c₂₁ c₃₁ c₃₂ c₃₂₁ : ℝ}
    (t₁ : LocalTest A c₁ h₁) (t₂ : LocalTest A c₂ h₂) (t₃ : LocalTest A c₃ h₃)
    (t₂₁ : LocalTest A c₂₁ h₂₁) (t₃₁ : LocalTest A c₃₁ h₃₁) (t₃₂ : LocalTest A c₃₂ h₃₂)
    (t₃₂₁ : LocalTest A c₃₂₁ h₃₂₁) :
    |thirdOf m h₁ h₂ h₃ h₂₁ h₃₁ h₃₂ h₃₂₁ - thirdOf m' h₁ h₂ h₃ h₂₁ h₃₁ h₃₂ h₃₂₁| ≤
      κ * (c₃₂₁ + 3 * (c₂₁ * c₃) + 3 * (c₃₁ * c₂) + 3 * (c₁ * c₃₂) + 13 * (c₁ * c₂ * c₃)) := by
  have h1 := abs_le.1 (hm _ _ t₃₂₁).2.2
  have h2 := abs_le.1 (hm.cov_le t₂₁ t₃)
  have h3 := abs_le.1 (hm.cov_le t₃₁ t₂)
  have h4 := abs_le.1 (hm.cov_le t₁ t₃₂)
  have h5 := abs_le.1 (hm.cum_le t₁ t₂ t₃)
  unfold thirdOf
  exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.2, h4.2, h5.1],
    by linarith [h1.2, h2.1, h3.1, h4.1, h5.2]⟩

variable [Fintype ι] {T : Type*} [Fintype T] {rd : T → Finset ι} {ω₀ : ℝ}

/-- **(1) Without a cost the mean is the one of the product law.** -/
theorem costMean_of_one {ν : ι → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
    {E : T → (ι → S) → ℝ} (hE : ∀ t V, E t V = 1) (f : (ι → S) → ℝ) :
    costMean ν E f = ∫ V, f V ∂Measure.pi ν := by
  have h1 : costLaw ν E = Measure.pi ν := by
    unfold costLaw
    have e : (fun V : ι → S ↦ ∏ t, ENNReal.ofReal (E t V)) = 1 := funext fun V ↦
      prod_eq_one fun t _ ↦ by rw [hE, ENNReal.ofReal_one]
    rw [e, withDensity_one]
  unfold costMean
  rw [h1, probReal_univ, div_one]

/-- A mean of links with local costs is at most the size of its function. -/
theorem abs_costMean_le_size {ν : ι → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
    {E : T → (ι → S) → ℝ} (hE : LocalCosts rd E ω₀) (hω : 0 < ω₀) {f : (ι → S) → ℝ}
    {M : ℝ} (hM : ∀ V, |f V| ≤ M) : |costMean ν E f| ≤ M := by
  have : IsFiniteMeasure (costLaw ν E) := hE.isFiniteMeasure
  have h0 : 0 < (costLaw ν E).real Set.univ := hE.costLaw_real_univ_pos hω
  unfold costMean
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun V ↦
    (Real.norm_eq_abs (f V)).trans_le (hM V))

end Close

/-! ### 2. The heights from three small balls, and the law of the coarse field about them -/

section Balls

variable {N : Fin 4 → ℕ}

/-- **(2) `ballHeight`.** The height of a link from the ball of the radius two about the site `x`:
    its distance to the ball in units of four, rounded up. -/
def ballHeight (x : Site4D N) (ℓ : Link4D N) : ℕ := (siteInfDist x ℓ.1 + 1) / 4

/-- **(2) `threeHeight`.** The height of a link from the nearest of three such balls. -/
def threeHeight (x y z : Site4D N) (ℓ : Link4D N) : ℕ :=
  min (ballHeight x ℓ) (min (ballHeight y ℓ) (ballHeight z ℓ))

/-- A site up to the distance `D` from one of three sites. -/
abbrev NearThree (x y z : Site4D N) (D : ℕ) (w : Site4D N) : Prop :=
  siteInfDist x w ≤ D ∨ siteInfDist y w ≤ D ∨ siteInfDist z w ≤ D

theorem threeHeight_le_iff {x y z : Site4D N} {n : ℕ} {ℓ : Link4D N} :
    threeHeight x y z ℓ ≤ n ↔ NearThree x y z (4 * n + 2) ℓ.1 := by
  unfold threeHeight ballHeight NearThree
  omega

variable [∀ μ, NeZero (N μ)]

/-- The links of the three balls. -/
def threeLinks (x y z : Site4D N) : Finset (Link4D N) :=
  univ.filter fun ℓ ↦ NearThree x y z 2 ℓ.1

theorem mem_threeLinks {x y z : Site4D N} {ℓ : Link4D N} :
    ℓ ∈ threeLinks x y z ↔ NearThree x y z 2 ℓ.1 := by
  unfold threeLinks
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- The links based near three sites. -/
theorem card_nearThree_le (x y z : Site4D N) (D : ℕ) :
    (univ.filter fun ℓ : Link4D N ↦ NearThree x y z D ℓ.1).card ≤ 12 * (2 * D + 1) ^ 4 := by
  have h1 : (univ.filter fun ℓ : Link4D N ↦ NearThree x y z D ℓ.1) ⊆
      (univ.filter fun ℓ : Link4D N ↦ siteInfDist x ℓ.1 ≤ D) ∪
        ((univ.filter fun ℓ : Link4D N ↦ siteInfDist y ℓ.1 ≤ D) ∪
          univ.filter fun ℓ : Link4D N ↦ siteInfDist z ℓ.1 ≤ D) := fun ℓ hℓ ↦ by
    rcases (mem_filter.1 hℓ).2 with h | h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
  refine (card_le_card h1).trans ((card_union_le _ _).trans ((add_le_add (card_links_near x D)
    ((card_union_le _ _).trans (add_le_add (card_links_near y D) (card_links_near z D)))).trans
      (le_of_eq ?_)))
  ring

theorem card_threeLinks_le (x y z : Site4D N) : (threeLinks x y z).card ≤ 7500 :=
  (card_nearThree_le x y z 2).trans (by norm_num)

/-- **(2) The heights from three balls** rise by at most one along the neighbours. -/
theorem levels_threeHeight (x y z : Site4D N) :
    Levels nearLinks (threeHeight x y z) (threeLinks x y z) linkDegree where
  self i := mem_nearLinks.2 ((siteInfDist_self i.1).le.trans (Nat.zero_le _))
  step i j hj := by
    have h1 := mem_nearLinks.1 hj
    have h2 := siteInfDist_triangle x i.1 j.1
    have h3 := siteInfDist_triangle y i.1 j.1
    have h4 := siteInfDist_triangle z i.1 j.1
    unfold threeHeight ballHeight
    omega
  zero i hi := by
    have h1 : NearThree x y z 2 i.1 := mem_threeLinks.1 hi
    unfold threeHeight ballHeight
    unfold NearThree at h1
    omega
  card i := (card_links_near i.1 4).trans (by unfold linkDegree; norm_num)

end Balls

section BallLaw

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ} {a lam t Q r η δ : ℝ} {K m n m' n' R' : ℕ}

omit [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [SecondCountableTopology G] P in
/-- **(2) The data of the decay from three balls**, from the numbers of a wall and a height `n` at
    which the growth is above the number of the links up to it. -/
theorem rareRough_three (hw : WallNumbers φ ρ a lam t Q r η δ K m' n' R') (hu : UnitaryHom ρ)
    (hQ : 0 ≤ Q) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hg : (2 * K) ^ (n - m) * (12 * (8 * n + 5) ^ 4) < (2 * K + 1) ^ (n - m))
    (x y z : Site4D Nc) (b : Link4D Nc → M) :
    RareRough plaqReads nearLinks (threeHeight x y z) (threeLinks x y z) 24 n linkDegree K m
      (roughVals φ ρ b r) (Real.exp (-(lam * Q))) δ where
  terms := termsNear_plaqReads
  levels := levels_threeHeight x y z
  meas_bad := measurableSet_roughVals hu b r
  cost_pos := Real.exp_pos _
  cost_le := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hw.cost_nonneg hQ))
  dev_pos := hw.chance_pos
  dev_le := hw.small
  cost_dev := hw.charge
  one_le := hm
  le_height := hmn
  growth := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hg
    have h := card_nearThree_le x y z (4 * n + 2)
    have e : (univ.filter fun i : Link4D Nc ↦ threeHeight x y z i ≤ n) =
        univ.filter fun i : Link4D Nc ↦ NearThree x y z (4 * n + 2) i.1 :=
      filter_congr fun i _ ↦ threeHeight_le_iff
    rw [e]
    refine h.trans (le_of_eq ?_)
    ring

/-- The law of the coarse links of a step over a fine matrix field. -/
abbrev stepLaws (Nc : Fin 4 → ℕ) (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (W : Link4D Nf → M) :
    Link4D Nc → Measure G :=
  linkLaws (probHaar G) (fun W ℓ v ↦ a * linkDev φ ρ (pathMean 1 W ℓ) v + linkShift a φ ρ W ℓ) W

omit [FiniteDimensional ℝ M] in
/-- **(2) THE LAW OF THE COARSE FIELD IS CLEAN AND RARELY ROUGH ABOUT THREE BALLS** where the fine
    field is near the unit about every coarse site up to the height `n`, in gauges of their own.
    Farther off nothing is asked. -/
theorem rareLaw_three (hw : WallNumbers φ ρ a lam t Q r η δ K m' n' R')
    (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {x y z : Site4D Nc} {U : Link4D Nf → G}
    (hflat : ∀ w, NearThree x y z (4 * n + 2) w → LocallyFlat ρ U η w) :
    RareLaw plaqReads (threeHeight x y z) n (roughVals φ ρ (pathMean 1 (matField ρ U)) r)
      (Real.exp (-(lam * Q))) δ (stepLaws Nc a φ ρ (matField ρ U))
      (termCosts (plaqCost φ ρ lam χ)) := by
  have hb : ∀ i : Link4D Nc, threeHeight x y z i ≤ n →
      Framed ρ (pathMean (Nc := Nc) 1 (matField ρ U)) i.1 2 (10 * η) := fun i hi ↦
    (hflat i.1 (threeHeight_le_iff.1 hi)).framed_two hNf h.unitary hw.flat_nonneg
  have h1 := hw.flat
  have h2 := hw.thr
  refine ⟨isProbabilityMeasure_avgLaws h.unitary a (pathMean 1 (matField ρ U))
    (linkShift a φ ρ (matField ρ U)), localCosts_plaqCost h.unitary hχ hw.cost_nonneg,
    fun p V hp hV ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨i, hi, hin⟩ := hp
    exact (hb i hin).cost_eq_one (R := 0) h hχ (by linarith)
      ⟨i, hi, (siteInfDist_self i.1).le⟩ hV
  · exact ((hb i hi).rough_le h hw.flat hw.rough_pos hw.sharp_nonneg
      ((siteInfDist_self i.1).le.trans (Nat.zero_le 2))).trans (ENNReal.ofReal_le_ofReal hw.rare)

/-- **(2) `nearConst`.** The number in front of the chance in the distance of the law of a step with
    a cost to the one without, on functions of the links of three balls. -/
def nearConst : ℝ := 6 * 2 ^ ((linkDegree + 1) * 7500) * 2 ^ (linkDegree + 1)

omit P in
theorem nearConst_pos : 0 < nearConst := by
  unfold nearConst
  positivity

omit [FiniteDimensional ℝ M] in
/-- **(2) `closeMeans_three`: THE LAW WITH THE COST IS CLOSE TO THE ONE WITHOUT ON THE LINKS OF
    THREE BALLS**, at any distances of each other. -/
theorem closeMeans_three (hw : WallNumbers φ ρ a lam t Q r η δ K m' n' R')
    (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hg : (2 * K) ^ (n - m) * (12 * (8 * n + 5) ^ 4) < (2 * K + 1) ^ (n - m))
    {x y z : Site4D Nc} {U : Link4D Nf → G}
    (hflat : ∀ w, NearThree x y z (4 * n + 2) w → LocallyFlat ρ U η w) :
    CloseMeans (threeLinks x y z) (nearConst * δ)
      (costMean (stepLaws Nc a φ ρ (matField ρ U)) (termCosts (plaqCost φ ρ lam χ)))
      (costMean (stepLaws Nc a φ ρ (matField ρ U)) (termCosts (plaqCost φ ρ 0 χ))) := by
  have hQ : 0 ≤ Q := (hχ.nonneg _).trans (hχ.le 1)
  have hL := rareLaw_three hw h hχ hNf hflat
  have := hL.prob
  intro B f hf
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf.le fun _ ↦ 1)
  have e0 : costMean (stepLaws Nc a φ ρ (matField ρ U)) (termCosts (plaqCost φ ρ 0 χ)) f =
      ∫ V, f V ∂Measure.pi (stepLaws Nc a φ ρ (matField ρ U)) :=
    costMean_of_one (fun p V ↦ by
      unfold termCosts plaqCost
      rw [zero_mul, neg_zero, Real.exp_zero]) f
  refine ⟨abs_costMean_le_size hL.costs (Real.exp_pos _) hf.le, ?_, ?_⟩
  · exact abs_costMean_le_size (localCosts_plaqCost h.unitary hχ le_rfl) (Real.exp_pos _) hf.le
  · rw [e0]
    refine ((rareRough_three hw h.unitary hQ hm hmn hg x y z _).abs_costMean_sub_integral_le hL
      hf.meas hf.le hf.reads).trans (mul_le_mul_of_nonneg_right ?_ hB)
    unfold nearConst
    rw [mul_assoc (6 * 2 ^ ((linkDegree + 1) * 7500) : ℝ)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (mul_nonneg (by positivity) hw.chance_pos.le)
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (card_threeLinks_le x y z))

end BallLaw

/-! ### 3. The derivatives of the normaliser at a few fine links with clean surroundings -/

section NearBounds

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ} {a lam t Q r η δ : ℝ} {K m n m' n' R' : ℕ}

/-- **(3) The derivatives of the free energy of the normaliser in the means of the scores.** -/
theorem rightDers_normFree_eq (hu : UnitaryHom ρ)
    (hχ : ChargeShape φ ρ χ t Q) (hlam : 0 ≤ lam) (a : ℝ) (X₁ X₂ X₃ U : Link4D Nf → M) :
    rightDers [X₁] (normFree Nc a lam χ φ ρ) U =
        costMean (stepLaws Nc a φ ρ U) (termCosts (plaqCost φ ρ lam χ))
          (normScore a lam χ φ ρ [X₁] U) ∧
      rightDers [X₂, X₁] (normFree Nc a lam χ φ ρ) U =
        costMean (stepLaws Nc a φ ρ U) (termCosts (plaqCost φ ρ lam χ))
            (normScore a lam χ φ ρ [X₂, X₁] U) -
          covOf (costMean (stepLaws Nc a φ ρ U) (termCosts (plaqCost φ ρ lam χ)))
            (normScore a lam χ φ ρ [X₁] U) (normScore a lam χ φ ρ [X₂] U) ∧
      rightDers [X₃, X₂, X₁] (normFree Nc a lam χ φ ρ) U =
        thirdOf (costMean (stepLaws Nc a φ ρ U) (termCosts (plaqCost φ ρ lam χ)))
          (normScore a lam χ φ ρ [X₁] U) (normScore a lam χ φ ρ [X₂] U)
          (normScore a lam χ φ ρ [X₃] U) (normScore a lam χ φ ρ [X₂, X₁] U)
          (normScore a lam χ φ ρ [X₃, X₁] U) (normScore a lam χ φ ρ [X₃, X₂] U)
          (normScore a lam χ φ ρ [X₃, X₂, X₁] U) := by
  have hS := splitPotential_norm (Nc := Nc) (Nf := Nf) hu hχ hlam a
  obtain ⟨h1, h2, h3⟩ := hS.rightDers_free (lam := probHaar G) X₁ X₂ X₃ U
  refine ⟨h1.trans (hS.paramMean_eq _ U), h2.trans ?_, h3.trans ?_⟩
  · unfold paramCov
    rw [hS.paramMean_eq, hS.paramMean_eq, hS.paramMean_eq, hS.paramMean_eq]
    rfl
  · unfold paramCov paramCumThree
    simp only [hS.paramMean_eq]
    rfl

omit [FiniteDimensional ℝ M] [SecondCountableTopology G] in
/-- **(3) Without the cost the derivatives of the free energy are zero.** -/
theorem rightDers_normFree_zero (hρ : Continuous ρ) (a : ℝ) (χ : ℝ → ℝ) (φ : M →L[ℝ] ℝ)
    (l : List (Link4D Nf → M)) (U : Link4D Nf → M) :
    rightDers l (normFree Nc a 0 χ φ ρ) U = 0 := by
  have e : normFree Nc a 0 χ φ ρ = fun _ : Link4D Nf → M ↦ (0 : ℝ) :=
    funext (normFree_zero hρ a χ φ)
  rw [e]
  exact rightDers_zero_fun l U

/-- The scores at a fine link whose readers lie in a set `A` are functions of the links of `A`. -/
theorem localTest_normScore (hu : UnitaryHom ρ) (hχ : ContDiff ℝ ∞ χ) (b : ℝ)
    {A : Finset (Link4D Nc)} (U : Link4D Nf → G) (e : Link4D Nf) (y : M)
    (l : List (Link4D Nf → M)) (he : ∀ ℓ ∈ readers Nc e, ℓ ∈ A) {B : ℝ}
    (hB : ∀ V : Link4D Nc → G,
      |normScore a b χ φ ρ (atLink e y :: l) (matField ρ U) V| ≤ B) :
    LocalTest A B
      (normScore a b χ φ ρ (atLink e y :: l) (matField ρ U) : (Link4D Nc → G) → ℝ) where
  meas := (bddMeas_param (continuous_matField hu.cont)
    (contDiff_rightDers (contDiff_normPotential hu.cont a b hχ φ)
      ((atLink e y :: l).map (fineDir Nc))).continuous (matField ρ U)).1
  le := hB
  reads _ _ h := normScore_congr hu.cont a b b hχ φ e y l (fun _ _ _ _ ↦ rfl)
    fun ℓ hℓ ↦ h ℓ (he ℓ hℓ)

/-- **(3) `abs_rightDers_normFree_near_le`: THE FIRST THREE DERIVATIVES OF THE LOGARITHM OF THE
    NORMALISER AT ANY FINE LINKS WITH CLEAN SURROUNDINGS.** The fine field is near the unit about
    every coarse site up to the distance `4 n + 2` from the blocks of the moved links, in gauges of
    their own; farther off it is any field. The moved links are at any distances of each other. -/
theorem abs_rightDers_normFree_near_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hw : WallNumbers φ ρ a lam t Q r η δ K m' n' R')
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hg : (2 * K) ^ (n - m) * (12 * (8 * n + 5) ^ 4) < (2 * K + 1) ^ (n - m))
    {U : Link4D Nf → G} (e₁ e₂ e₃ : Link4D Nf)
    (hflat : ∀ w : Site4D Nc, NearThree (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₂.1)
      (fineBlock4D hNf e₃.1) (4 * n + 2) w → LocallyFlat ρ U η w) (x₁ x₂ x₃ : M) :
    |rightDers [atLink e₁ x₁] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
        nearConst * δ * (12500 * (kernelSize a φ * ‖x₁‖)) ∧
      |rightDers [atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
        nearConst * δ * (4 * (12500 ^ 2 * (kernelSize a φ * ‖x₂‖ * (kernelSize a φ * ‖x₁‖)))) ∧
      |rightDers [atLink e₃ x₃, atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ)
          (matField ρ U)| ≤
        nearConst * δ * (23 * (12500 ^ 3 *
          (kernelSize a φ * ‖x₃‖ * (kernelSize a φ * ‖x₂‖ * (kernelSize a φ * ‖x₁‖))))) := by
  have hu := h.unitary
  have hc := closeMeans_three hw h hχ hNf hm hmn hg hflat
  have hK : 0 ≤ kernelSize a φ :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg a φ))
  have p : ∀ y : M, 0 ≤ kernelSize a φ * ‖y‖ := fun y ↦ mul_nonneg hK (norm_nonneg y)
  have hν : 0 ≤ nearConst * δ := mul_nonneg nearConst_pos.le hw.chance_pos.le
  have r₁ : ∀ ℓ ∈ readers Nc e₁, ℓ ∈ threeLinks (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₂.1)
      (fineBlock4D hNf e₃.1) := fun ℓ hℓ ↦ mem_threeLinks.2 (Or.inl (readers_near hNf hℓ))
  have r₂ : ∀ ℓ ∈ readers Nc e₂, ℓ ∈ threeLinks (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₂.1)
      (fineBlock4D hNf e₃.1) := fun ℓ hℓ ↦
    mem_threeLinks.2 (Or.inr (Or.inl (readers_near hNf hℓ)))
  have r₃ : ∀ ℓ ∈ readers Nc e₃, ℓ ∈ threeLinks (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₂.1)
      (fineBlock4D hNf e₃.1) := fun ℓ hℓ ↦
    mem_threeLinks.2 (Or.inr (Or.inr (readers_near hNf hℓ)))
  -- the sizes of the scores, and the scores as functions of the three balls
  have s₁ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ.smooth φ U V e₁ e₂ e₃ x₁ x₂ x₃
  have s₂ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ.smooth φ U V e₂ e₃ e₃ x₂ x₃ x₃
  have s₃ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ.smooth φ U V e₃ e₃ e₃ x₃ x₃ x₃
  have s₃₁ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ.smooth φ U V e₁ e₃ e₃ x₁ x₃ x₃
  have t₁ := localTest_normScore hu hχ.smooth lam U e₁ x₁ [] r₁ fun V ↦ (s₁ V).1
  have t₂ := localTest_normScore hu hχ.smooth lam U e₂ x₂ [] r₂ fun V ↦ (s₂ V).1
  have t₃ := localTest_normScore hu hχ.smooth lam U e₃ x₃ [] r₃ fun V ↦ (s₃ V).1
  have t₂₁ := localTest_normScore hu hχ.smooth lam U e₂ x₂ [atLink e₁ x₁] r₂ fun V ↦ (s₁ V).2.1
  have t₃₁ := localTest_normScore hu hχ.smooth lam U e₃ x₃ [atLink e₁ x₁] r₃ fun V ↦ (s₃₁ V).2.1
  have t₃₂ := localTest_normScore hu hχ.smooth lam U e₃ x₃ [atLink e₂ x₂] r₃ fun V ↦ (s₂ V).2.1
  have t₃₂₁ := localTest_normScore hu hχ.smooth lam U e₃ x₃ [atLink e₂ x₂, atLink e₁ x₁] r₃
    fun V ↦ (s₁ V).2.2
  -- the scores do not read the cost
  have hz : ∀ (e : Link4D Nf) (y : M) (l : List (Link4D Nf → M)),
      (normScore a 0 χ φ ρ (atLink e y :: l) (matField ρ U) : (Link4D Nc → G) → ℝ) =
        normScore a lam χ φ ρ (atLink e y :: l) (matField ρ U) := fun e y l ↦ funext fun V ↦
    normScore_congr hu.cont a 0 lam hχ.smooth φ e y l (fun _ _ _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨d1, d2, d3⟩ := rightDers_normFree_eq (Nc := Nc) hu hχ hw.cost_nonneg a (atLink e₁ x₁)
    (atLink e₂ x₂) (atLink e₃ x₃) (matField ρ U)
  obtain ⟨z1, z2, z3⟩ := rightDers_normFree_eq (Nc := Nc) hu hχ (le_refl (0 : ℝ)) a (atLink e₁ x₁)
    (atLink e₂ x₂) (atLink e₃ x₃) (matField ρ U)
  rw [rightDers_normFree_zero hu.cont] at z1 z2 z3
  simp only [hz] at z1 z2 z3
  refine ⟨?_, ?_, ?_⟩
  · have b1 := (hc _ _ t₁).2.2
    rw [← z1, sub_zero, ← d1] at b1
    exact b1
  · have b1 := abs_le.1 (hc _ _ t₂₁).2.2
    have b2 := abs_le.1 (hc.cov_le t₁ t₂)
    rw [d2]
    have g := mul_nonneg hν (mul_nonneg (p x₂) (p x₁))
    exact abs_le.2 ⟨by linarith [b1.1, b2.2, z2], by linarith [b1.2, b2.1, z2]⟩
  · have b1 := abs_le.1 (hc.third_le t₁ t₂ t₃ t₂₁ t₃₁ t₃₂ t₃₂₁)
    rw [← z3] at b1
    rw [d3]
    have g := mul_nonneg hν (mul_nonneg (p x₃) (mul_nonneg (p x₂) (p x₁)))
    exact abs_le.2 ⟨by linarith [b1.1], by linarith [b1.2]⟩

end NearBounds

/-! ### 4. The derivatives of the normaliser at fine links on the two sides of a clean wall -/

section Swap

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **(4) Moves of different links may be exchanged.** -/
theorem rightDers_swap {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) {e e' : Link4D N}
    (h : e ≠ e') (x y : M) :
    rightDers [atLink e x, atLink e' y] F = rightDers [atLink e' y, atLink e x] F := by
  have hb : brk (atLink e x) (atLink e' y) = (0 : Link4D N → M) := by
    funext i
    change atLink e x i * atLink e' y i - atLink e' y i * atLink e x i = 0
    by_cases hi : i = e
    · have h1 : i ≠ e' := fun h2 ↦ h (hi.symm.trans h2)
      rw [atLink_ne h1, mul_zero, zero_mul, sub_zero]
    · rw [atLink_ne hi, mul_zero, zero_mul, sub_zero]
  funext U
  have h1 := rightDer_comm hF (atLink e x) (atLink e' y) U
  rw [hb, rightDer_zero_dir, add_zero] at h1
  exact h1

/-- The last two of three moves exchanged. -/
theorem rightDers_swap_last {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) {e₂ e₃ : Link4D N}
    (h : e₂ ≠ e₃) (X : Link4D N → M) (y z : M) :
    rightDers [X, atLink e₂ y, atLink e₃ z] F = rightDers [X, atLink e₃ z, atLink e₂ y] F :=
  congrArg (rightDer X) (rightDers_swap hF h y z)

/-- The first of three moves brought to the end. -/
theorem rightDers_first_to_last {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {e₁ e₂ e₃ : Link4D N} (h₂ : e₁ ≠ e₂) (h₃ : e₁ ≠ e₃) (x y z : M) :
    rightDers [atLink e₁ x, atLink e₂ y, atLink e₃ z] F =
      rightDers [atLink e₂ y, atLink e₃ z, atLink e₁ x] F :=
  (rightDers_swap (contDiff_rightDer hF (atLink e₃ z)) h₂ x y).trans
    (congrArg (rightDer (atLink e₂ y)) (rightDers_swap hF h₃ x z))

end Swap

section FarBounds

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ} {a lam t Q r η δ : ℝ} {K m n R : ℕ}

/-- **(4) `farFactor`.** The chance of a crossing of the one wall of the thickness `n` about a
    coarse link and its neighbours. -/
def farFactor (m n : ℕ) (δ : ℝ) : ℝ :=
  4 * (16 * n + 45) ^ 4 * (2 * 2 ^ (linkDegree + 1) * (2 ^ (linkDegree + 1) * δ) ^ m)

omit P in
theorem farFactor_nonneg (m n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ farFactor m n δ := by
  unfold farFactor
  positivity

/-- **(4) `abs_rightDers_normFree_far_le`: A CLEAN WALL ABOUT ONE FINE LINK SEPARATES IT FROM THE
    OTHERS.** The fine field is near the unit about the coarse sites of one wall of the thickness
    `n` about the block of `e₁`, in gauges of their own; the links `e₂` and `e₃` lie outside of the
    wall. Then the second and the third derivative of the logarithm of the normaliser along moves of
    these links are at most the chance of a crossing of the wall times the sizes of the moves. -/
theorem abs_rightDers_normFree_far_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (hw : WallNumbers φ ρ a lam t Q r η δ K m n R) {U : Link4D Nf → G} {e₁ e₂ e₃ : Link4D Nf}
    (hflat : ∀ z, InWall (fineBlock4D hNf e₁.1) 2 n 0 z → LocallyFlat ρ U η z)
    (h₂ : 12 * (n + 2) + 4 < siteInfDist (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₂.1))
    (h₃ : 12 * (n + 2) + 4 < siteInfDist (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₃.1))
    (x₁ x₂ x₃ : M) :
    |rightDers [atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
        farFactor m n δ *
          (2 * (12500 ^ 2 * (kernelSize a φ * ‖x₂‖ * (kernelSize a φ * ‖x₁‖)))) ∧
      |rightDers [atLink e₃ x₃, atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ)
          (matField ρ U)| ≤
        farFactor m n δ * (10 * (12500 ^ 3 *
          (kernelSize a φ * ‖x₃‖ * (kernelSize a φ * ‖x₂‖ * (kernelSize a φ * ‖x₁‖))))) := by
  have hu := h.unitary
  have hQ : 0 ≤ Q := (hχ.nonneg _).trans (hχ.le 1)
  set x : Site4D Nc := fineBlock4D hNf e₁.1 with hx
  have hK : 0 ≤ kernelSize a φ :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg a φ))
  have p : ∀ y : M, 0 ≤ kernelSize a φ * ‖y‖ := fun y ↦ mul_nonneg hK (norm_nonneg y)
  have hS := splitPotential_norm (Nc := Nc) (Nf := Nf) hu hχ hw.cost_nonneg a
  have hC := hw.collarSetting hu hQ x 2 1 (pathMean 1 (matField ρ U))
  have hL := hw.collarLaw (R' := 2) (S := 1) h hχ hNf (x := x) (U := U) (U' := U)
    (fun s hs z hz ↦ by
      obtain rfl : s = 0 := by omega
      exact hflat z hz) fun _ _ _ _ _ _ ↦ rfl
  -- where the readers of the links lie
  have hrad : wallRadius 2 n 0 = 2 + 8 * (n + 2) := by
    unfold wallRadius
    ring
  have hin : ∀ ℓ ∈ readers Nc e₁, ℓ ∈ innLinks x 2 n 0 := fun ℓ hℓ ↦ by
    have h1 : siteInfDist x ℓ.1 ≤ 2 := readers_near hNf hℓ
    refine mem_filter.2 ⟨mem_univ ℓ, ?_⟩
    rw [hrad]
    omega
  have hout : ∀ e : Link4D Nf, 12 * (n + 2) + 4 < siteInfDist x (fineBlock4D hNf e.1) →
      ∀ ℓ ∈ readers Nc e, ℓ ∉ innLinks x 2 n 0 ∪ colLinks x 2 n 0 := fun e he ℓ hℓ h1 ↦ by
    have h2 := readers_near hNf hℓ
    have h3 := siteInfDist_triangle x ℓ.1 (fineBlock4D hNf e.1)
    rw [siteInfDist_symm (fineBlock4D hNf e.1) ℓ.1] at h2
    have h4 : siteInfDist x ℓ.1 ≤ wallRadius 2 n 0 + 4 * (n + 2) := by
      rcases mem_union.1 h1 with h5 | h5
      · exact ((mem_filter.1 h5).2).trans (Nat.le_add_right _ _)
      · exact (mem_filter.1 h5).2.2
    rw [hrad] at h4
    omega
  have hdis : ∀ e : Link4D Nf, 12 * (n + 2) + 4 < siteInfDist x (fineBlock4D hNf e.1) →
      Disjoint (readers Nc e) (readers Nc e₁) := fun e he ↦
    Finset.disjoint_left.2 fun ℓ hℓ hℓ' ↦ hout e he ℓ hℓ (mem_union_left _ (hin ℓ hℓ'))
  -- the scores vanish across the wall
  have z₂₁ : ∀ V : Link4D Nc → G,
      normScore a lam χ φ ρ [atLink e₂ x₂, atLink e₁ x₁] (matField ρ U) V = 0 := fun V ↦
    normScore_eq_zero hu.cont a lam hχ.smooth φ (hdis e₂ h₂) x₂ x₁ List.mem_cons_self _ V
  have z₃₁ : ∀ V : Link4D Nc → G,
      normScore a lam χ φ ρ [atLink e₃ x₃, atLink e₁ x₁] (matField ρ U) V = 0 := fun V ↦
    normScore_eq_zero hu.cont a lam hχ.smooth φ (hdis e₃ h₃) x₃ x₁ List.mem_cons_self _ V
  have z₃₂₁ : ∀ V : Link4D Nc → G,
      normScore a lam χ φ ρ [atLink e₃ x₃, atLink e₂ x₂, atLink e₁ x₁] (matField ρ U) V = 0 :=
    fun V ↦ normScore_eq_zero hu.cont a lam hχ.smooth φ (hdis e₃ h₃) x₃ x₁
      (List.mem_cons_of_mem _ List.mem_cons_self) _ V
  -- the sizes of the scores
  have s₁ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ.smooth φ U V e₁ e₂ e₃ x₁ x₂ x₃
  have s₂ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ.smooth φ U V e₂ e₃ e₃ x₂ x₃ x₃
  have s₃ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ.smooth φ U V e₃ e₃ e₃ x₃ x₃ x₃
  -- what the scores read
  have hI : ReadsInside (range 1) (innLinks x 2 n)
      (normScore a lam χ φ ρ [atLink e₁ x₁] (matField ρ U) : (Link4D Nc → G) → ℝ) :=
    fun s hs V V' hV ↦ by
      obtain rfl : s = 0 := by
        have := mem_range.1 hs
        omega
      exact normScore_congr hu.cont a lam lam hχ.smooth φ e₁ x₁ [] (fun _ _ _ _ ↦ rfl)
        fun ℓ hℓ ↦ hV ℓ (hin ℓ hℓ)
  have hO : ∀ e : Link4D Nf, 12 * (n + 2) + 4 < siteInfDist x (fineBlock4D hNf e.1) →
      ∀ (y : M) (l : List (Link4D Nf → M)), ReadsOutside (range 1) (innLinks x 2 n) (colLinks x 2 n)
        (normScore a lam χ φ ρ (atLink e y :: l) (matField ρ U) : (Link4D Nc → G) → ℝ) :=
    fun e he y l s hs V V' hV ↦ by
      obtain rfl : s = 0 := by
        have := mem_range.1 hs
        omega
      exact normScore_congr hu.cont a lam lam hχ.smooth φ e y l (fun _ _ _ _ ↦ rfl)
        fun ℓ hℓ ↦ hV ℓ (hout e he ℓ hℓ)
  -- the chance of a crossing
  have hchance : ∏ s ∈ range 1, crossChance linkDegree m δ (midLinks x 2 n s).card ≤
      farFactor m n δ := by
    rw [prod_range_one]
    have h1 := card_midLinks_le x 2 n 0
    have e1 : 2 * (wallRadius 2 n 0 + 4) + 1 = 16 * n + 45 := by
      rw [hrad]
      ring
    rw [e1] at h1
    have h2 : ((midLinks x 2 n 0).card : ℝ) ≤ 4 * (16 * n + 45) ^ 4 := by exact_mod_cast h1
    have h3 := hw.chance_pos.le
    unfold crossChance farFactor
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hF0 := farFactor_nonneg m n hw.chance_pos.le
  refine ⟨?_, ?_⟩
  · have b := hS.abs_rightDers_two_free_le (X₁ := atLink e₁ x₁) (X₂ := atLink e₂ x₂) hC hL z₂₁
      (fun V ↦ (s₁ V).1) (fun V ↦ (s₂ V).1) hI (hO e₂ h₂ x₂ [])
    refine (b.trans (mul_le_mul_of_nonneg_left hchance ?_)).trans (le_of_eq (by ring))
    exact mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by norm_num) (p x₁))
      (mul_nonneg (by norm_num) (p x₂)))
  · have b := hS.abs_rightDers_three_free_le (X₁ := atLink e₁ x₁) (X₂ := atLink e₂ x₂)
      (X₃ := atLink e₃ x₃) hC hL z₂₁ z₃₁ z₃₂₁
      (fun V ↦ (s₁ V).1) (fun V ↦ (s₂ V).1) (fun V ↦ (s₃ V).1) (fun V ↦ (s₂ V).2.1) hI
      (hO e₂ h₂ x₂ []) (hO e₃ h₃ x₃ []) (hO e₃ h₃ x₃ [atLink e₂ x₂])
    have g := mul_nonneg hF0 (mul_nonneg (p x₃) (mul_nonneg (p x₂) (p x₁)))
    refine (b.trans (mul_le_mul_of_nonneg_left hchance ?_)).trans ?_
    · positivity
    · linarith

end FarBounds

/-! ### 5. The derivatives of the normaliser at every field -/

section Crude

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ}

/-- The size of one move of the fine field in the derivatives of the normaliser. -/
def moveSize (a : ℝ) (φ : M →L[ℝ] ℝ) : ℝ := 12500 * kernelSize a φ

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] P in
theorem one_le_moveSize (a : ℝ) (φ : M →L[ℝ] ℝ) : 1 ≤ moveSize a φ := by
  have h := exponentSize_nonneg a φ
  unfold moveSize kernelSize
  linarith

/-- **(5) At every field of the group** the first three derivatives of the logarithm of the
    normaliser at fine links are at most `8` times the products of the sizes of the moves. -/
theorem abs_rightDers_normFree_links_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hu : UnitaryHom ρ)
    (a lam : ℝ) (hχ : ContDiff ℝ ∞ χ) (φ : M →L[ℝ] ℝ) (U : Link4D Nf → G) (e₁ e₂ e₃ : Link4D Nf)
    (x₁ x₂ x₃ : M) :
    |rightDers [atLink e₁ x₁] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤ moveSize a φ * ‖x₁‖ ∧
      |rightDers [atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
        2 * (moveSize a φ * ‖x₂‖ * (moveSize a φ * ‖x₁‖)) ∧
      |rightDers [atLink e₃ x₃, atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ)
          (matField ρ U)| ≤
        8 * (moveSize a φ * ‖x₃‖ * (moveSize a φ * ‖x₂‖ * (moveSize a φ * ‖x₁‖))) := by
  have hK : 0 ≤ kernelSize a φ :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg a φ))
  have p : ∀ y : M, 0 ≤ kernelSize a φ * ‖y‖ := fun y ↦ mul_nonneg hK (norm_nonneg y)
  have q : ∀ y y' : M, 0 ≤ 12500 * (kernelSize a φ * ‖y‖ * (kernelSize a φ * ‖y'‖)) :=
    fun y y' ↦ mul_nonneg (by norm_num) (mul_nonneg (p y) (p y'))
  have q1 : ∀ y : M, 0 ≤ 12500 * (kernelSize a φ * ‖y‖) := fun y ↦
    mul_nonneg (by norm_num) (p y)
  have s₁ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ φ U V e₁ e₂ e₃ x₁ x₂ x₃
  have s₂ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ φ U V e₂ e₃ e₃ x₂ x₃ x₃
  have s₃ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ φ U V e₃ e₃ e₃ x₃ x₃ x₃
  have s₃₁ := fun V : Link4D Nc → G ↦
    abs_normScore_le hNf hu a lam hχ φ U V e₁ e₃ e₃ x₁ x₃ x₃
  obtain ⟨r1, r2, r3⟩ := abs_rightDers_paramFree_le (Measure.pi fun _ : Link4D Nc ↦ probHaar G)
    (continuous_matField hu.cont) (contDiff_normPotential (Nc := Nc) (Nf := Nf) hu.cont a lam hχ φ)
    (matField ρ U) (atLink e₁ x₁) (atLink e₂ x₂) (atLink e₃ x₃) (q1 x₁) (q1 x₂) (q1 x₃) (q x₂ x₁)
    (q x₃ x₁) (q x₃ x₂) (fun V ↦ (s₁ V).1) (fun V ↦ (s₂ V).1) (fun V ↦ (s₃ V).1)
    (fun V ↦ (s₁ V).2.1) (fun V ↦ (s₃₁ V).2.1) (fun V ↦ (s₂ V).2.1) fun V ↦ (s₁ V).2.2
  have g2 := mul_nonneg (p x₂) (p x₁)
  have g3 := mul_nonneg (p x₃) (mul_nonneg (p x₂) (p x₁))
  unfold moveSize
  refine ⟨r1.trans (le_of_eq (by ring)), r2.trans ?_, r3.trans ?_⟩
  · linarith
  · linarith

/-- **(5) `abs_rightDers_normFree_crude_le`: THE CRUDE MEMBER.** At every field of the group the
    first three derivatives of the logarithm of the normaliser along any link fields are at most
    `8 (moveSize) ^ 3` times the products of the sums of their norms. -/
theorem abs_rightDers_normFree_crude_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hu : UnitaryHom ρ)
    (a lam : ℝ) (hχ : ContDiff ℝ ∞ χ) (φ : M →L[ℝ] ℝ) (U : Link4D Nf → G)
    (l : List (Link4D Nf → M)) (hl : l ≠ []) (hl3 : l.length ≤ 3) :
    |rightDers l (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
      8 * moveSize a φ ^ 3 * (l.map fun W ↦ ∑ e, ‖W e‖).prod := by
  set N := normFree (Nf := Nf) Nc a lam χ φ ρ with hN
  have hNs : ContDiff ℝ ∞ N := contDiff_normFree hu.cont a lam hχ φ
  have h1 : 1 ≤ moveSize a φ := one_le_moveSize a φ
  have h0 : 0 ≤ moveSize a φ := zero_le_one.trans h1
  have hs : ∀ W : Link4D Nf → M, 0 ≤ ∑ e, ‖W e‖ := fun W ↦ sum_nonneg fun e _ ↦ norm_nonneg _
  have b := fun (e₁ e₂ e₃ : Link4D Nf) (x₁ x₂ x₃ : M) ↦
    abs_rightDers_normFree_links_le (Nc := Nc) hNf hu a lam hχ φ U e₁ e₂ e₃ x₁ x₂ x₃
  rcases l with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, l⟩⟩⟩⟩
  · exact absurd rfl hl
  · have e1 : rightDers [A] N (matField ρ U) =
        ∑ e, rightDers [atLink e (A e)] N (matField ρ U) :=
      congrFun (rightDers_expand hNs [] [] A) _
    have e2 : |rightDers [A] N (matField ρ U)| ≤ moveSize a φ * ∑ e, ‖A e‖ := by
      rw [e1, mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ (b e e e (A e) (A e) (A e)).1)
    have e3 : moveSize a φ ≤ 8 * moveSize a φ ^ 3 := by
      have k1 := pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)
      have k2 := pow_nonneg h0 3
      rw [pow_one] at k1
      linarith
    rw [List.map_singleton, List.prod_singleton]
    exact e2.trans (mul_le_mul_of_nonneg_right e3 (hs A))
  · have e1 : rightDers [A, B] N (matField ρ U) =
        ∑ e, ∑ e', rightDers [atLink e (A e), atLink e' (B e')] N (matField ρ U) := by
      have k1 : rightDers [A, B] N (matField ρ U) =
          ∑ e, rightDers [atLink e (A e), B] N (matField ρ U) :=
        congrFun (rightDers_expand hNs [] [B] A) _
      rw [k1]
      exact sum_congr rfl fun e _ ↦ congrFun (rightDers_expand hNs [atLink e (A e)] [] B) _
    have e2 : |rightDers [A, B] N (matField ρ U)| ≤
        2 * moveSize a φ ^ 2 * ((∑ e, ‖A e‖) * ∑ e, ‖B e‖) := by
      rw [e1, sum_mul_sum, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e' _ ↦ ?_)
      exact ((b e' e e (B e') (A e) (A e)).2.1).trans (le_of_eq (by ring))
    have e3 : 2 * moveSize a φ ^ 2 ≤ 8 * moveSize a φ ^ 3 := by
      have k1 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3)
      have k2 := pow_nonneg h0 3
      linarith
    have e4 : ([A, B].map fun W ↦ ∑ e, ‖W e‖).prod = (∑ e, ‖A e‖) * ∑ e, ‖B e‖ := by
      rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton]
    rw [e4]
    exact e2.trans (mul_le_mul_of_nonneg_right e3 (mul_nonneg (hs A) (hs B)))
  · have e1 : rightDers [A, B, C] N (matField ρ U) = ∑ e, ∑ e', ∑ e'',
        rightDers [atLink e (A e), atLink e' (B e'), atLink e'' (C e'')] N (matField ρ U) := by
      have k1 : rightDers [A, B, C] N (matField ρ U) =
          ∑ e, rightDers [atLink e (A e), B, C] N (matField ρ U) :=
        congrFun (rightDers_expand hNs [] [B, C] A) _
      rw [k1]
      refine sum_congr rfl fun e _ ↦ ?_
      have k2 : rightDers [atLink e (A e), B, C] N (matField ρ U) =
          ∑ e', rightDers [atLink e (A e), atLink e' (B e'), C] N (matField ρ U) :=
        congrFun (rightDers_expand hNs [atLink e (A e)] [C] B) _
      rw [k2]
      exact sum_congr rfl fun e' _ ↦
        congrFun (rightDers_expand hNs [atLink e (A e), atLink e' (B e')] [] C) _
    have e2 : |rightDers [A, B, C] N (matField ρ U)| ≤
        8 * moveSize a φ ^ 3 * ((∑ e, ‖A e‖) * ((∑ e, ‖B e‖) * ∑ e, ‖C e‖)) := by
      rw [e1, sum_mul_sum, sum_mul_sum, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e' _ ↦ ?_)
      rw [mul_sum, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e'' _ ↦ ?_)
      exact ((b e'' e' e (C e'') (B e') (A e)).2.2).trans (le_of_eq (by ring))
    have e4 : ([A, B, C].map fun W ↦ ∑ e, ‖W e‖).prod =
        (∑ e, ‖A e‖) * ((∑ e, ‖B e‖) * ∑ e, ‖C e‖) := by
      rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
        List.prod_singleton]
    rw [e4]
    exact e2
  · simp only [List.length_cons] at hl3
    omega

end Crude

/-! ### 6. Every distance: the derivatives in the tree form of the places of the links -/

section Growth

/-- Half of a height, rounded up. -/
def halfUp (n : ℕ) : ℕ := (n + 1) / 2

/-- **(6) `exists_growth_from`.** Beyond one height the growth along the levels is above any
    polynomial `c (8 n + d) ^ 4` with half of the levels held back for the chance. -/
theorem exists_growth_from (K c d : ℕ) :
    ∃ n₀, ∀ n, n₀ ≤ n → 1 ≤ halfUp n ∧ halfUp n ≤ n ∧
      (2 * K) ^ (n - halfUp n) * (c * (8 * n + d) ^ 4) < (2 * K + 1) ^ (n - halfUp n) := by
  have hK : (0 : ℝ) < 2 * K + 1 := by positivity
  set r : ℝ := 2 * K / (2 * K + 1) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hK]
    exact lt_add_one _
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := r)
    (by rwa [abs_of_nonneg hr0])
  have hc : (0 : ℝ) < 1 / ((c + 1) * (d + 24) ^ 4) := by positivity
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hc))
  refine ⟨2 * j₀ + 2, fun n hn ↦ ?_⟩
  obtain ⟨j, hj, k1, k2, k3, k4, k5⟩ : ∃ j, n - halfUp n = j ∧ 1 ≤ j ∧ j₀ ≤ j ∧ n ≤ 2 * j + 1 ∧
      1 ≤ halfUp n ∧ halfUp n ≤ n := by
    refine ⟨_, rfl, ?_⟩
    unfold halfUp
    omega
  refine ⟨k4, k5, ?_⟩
  rw [hj]
  have hj2 : (1 : ℝ) ≤ j := by exact_mod_cast k1
  have hn2 : (n : ℝ) ≤ 2 * j + 1 := by exact_mod_cast k3
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : 8 * (n : ℝ) + d ≤ (d + 24) * j := by
    nlinarith [mul_nonneg hd (sub_nonneg.2 hj2)]
  have h2 : (j : ℝ) ^ 4 * r ^ j * ((c + 1) * (d + 24) ^ 4) < 1 := by
    have h3 := hj₀ j k2
    rwa [lt_div_iff₀ (by positivity)] at h3
  have h3 : r ^ j * (c * (8 * (n : ℝ) + d) ^ 4) < 1 := by
    refine lt_of_le_of_lt ?_ h2
    have h4 : (8 * (n : ℝ) + d) ^ 4 ≤ ((d + 24) * j) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have h5 : c * (8 * (n : ℝ) + d) ^ 4 ≤ (c + 1) * ((d + 24) * j) ^ 4 :=
      mul_le_mul (by linarith) h4 (by positivity) (by positivity)
    calc r ^ j * (c * (8 * (n : ℝ) + d) ^ 4)
        ≤ r ^ j * ((c + 1) * ((d + 24) * j) ^ 4) :=
          mul_le_mul_of_nonneg_left h5 (pow_nonneg hr0 j)
      _ = (j : ℝ) ^ 4 * r ^ j * ((c + 1) * (d + 24) ^ 4) := by ring
  have h5 : (2 * (K : ℝ)) ^ j = r ^ j * (2 * K + 1) ^ j := by
    rw [← mul_pow, hr, div_mul_cancel₀ _ hK.ne']
  have h6 : (2 * (K : ℝ)) ^ j * (c * (8 * (n : ℝ) + d) ^ 4) < (2 * K + 1) ^ j := by
    rw [h5]
    calc r ^ j * (2 * (K : ℝ) + 1) ^ j * (c * (8 * (n : ℝ) + d) ^ 4)
        = r ^ j * (c * (8 * (n : ℝ) + d) ^ 4) * (2 * K + 1) ^ j := by ring
      _ < 1 * (2 * (K : ℝ) + 1) ^ j := mul_lt_mul_of_pos_right h3 (pow_pos hK j)
      _ = (2 * (K : ℝ) + 1) ^ j := one_mul _
  exact_mod_cast h6

/-- **(6) A power against the powers of one half.** -/
theorem exists_pow_mul_half_le (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ p * (1 / 2) ^ (halfUp n - 1) ≤ B := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one p (r := (1 / 2 : ℝ))
    (by rw [abs_of_nonneg (by norm_num)]; norm_num)
  obtain ⟨B, hB⟩ := h.bddAbove_range
  refine ⟨2 * 3 ^ p * max B 1, by positivity, fun n ↦ ?_⟩
  obtain ⟨j, hj, k1⟩ : ∃ j, halfUp n - 1 = j ∧ n + 1 ≤ 3 * (j + 1) := by
    refine ⟨_, rfl, ?_⟩
    unfold halfUp
    omega
  rw [hj]
  have h2 : (n : ℝ) + 1 ≤ 3 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast k1
  have h3 : ((j + 1 : ℕ) : ℝ) ^ p * (1 / 2) ^ (j + 1) ≤ B := hB (Set.mem_range_self (j + 1))
  calc ((n : ℝ) + 1) ^ p * (1 / 2) ^ j
      ≤ (3 * ((j + 1 : ℕ) : ℝ)) ^ p * (1 / 2) ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 p) (by positivity)
    _ = 2 * 3 ^ p * (((j + 1 : ℕ) : ℝ) ^ p * (1 / 2) ^ (j + 1)) := by
        rw [mul_pow, pow_succ (1 / 2 : ℝ) j]
        ring
    _ ≤ 2 * 3 ^ p * max B 1 :=
        mul_le_mul_of_nonneg_left (h3.trans (le_max_left _ _)) (by positivity)

/-- The chance of a crossing of a wall whose half of the levels is held back. -/
theorem farFactor_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (h : 2 ^ (linkDegree + 1) * δ ≤ 1 / 2)
    (hn : 1 ≤ halfUp n) :
    farFactor (halfUp n) n δ ≤ 8 * 45 ^ 4 * (2 ^ (linkDegree + 1) * 2 ^ (linkDegree + 1)) *
      (((n : ℝ) + 1) ^ 4 * (1 / 2) ^ (halfUp n - 1)) * δ := by
  obtain ⟨j, hj⟩ : ∃ j, halfUp n = j + 1 := ⟨halfUp n - 1, by omega⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (linkDegree + 1) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hj, Nat.add_sub_cancel]
  unfold farFactor
  rw [← hE] at h ⊢
  have h1 : (E * δ) ^ j ≤ (1 / 2) ^ j := pow_le_pow_left₀ (mul_nonneg hE0 hδ) h j
  have h2 : (16 * (n : ℝ) + 45) ^ 4 ≤ (45 * ((n : ℝ) + 1)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [pow_succ (E * δ) j]
  calc 4 * (16 * (n : ℝ) + 45) ^ 4 * (2 * E * ((E * δ) ^ j * (E * δ)))
      ≤ 4 * (45 * ((n : ℝ) + 1)) ^ 4 * (2 * E * ((1 / 2) ^ j * (E * δ))) := by gcongr
    _ = 8 * 45 ^ 4 * (E * E) * (((n : ℝ) + 1) ^ 4 * (1 / 2) ^ j) * δ := by
        rw [mul_pow]
        ring

/-- **(6) `exists_farNumber`.** THE CHANCE OF A CROSSING BEATS EVERY POWER OF THE THICKNESS. -/
theorem exists_farNumber (s : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (δ : ℝ), 1 ≤ halfUp n → 0 ≤ δ →
      2 ^ (linkDegree + 1) * δ ≤ 1 / 2 →
        farFactor (halfUp n) n δ * (162 * ((n : ℝ) + 1)) ^ (2 * s) ≤ B * δ := by
  obtain ⟨B, hB0, hB⟩ := exists_pow_mul_half_le (4 + 2 * s)
  refine ⟨8 * 45 ^ 4 * (2 ^ (linkDegree + 1) * 2 ^ (linkDegree + 1)) * 162 ^ (2 * s) * B,
    by positivity, fun n δ hn hδ h ↦ ?_⟩
  have h1 := farFactor_le hδ h hn
  have h2 : 0 ≤ (162 * ((n : ℝ) + 1)) ^ (2 * s) := by positivity
  refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
  have h3 := hB n
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (linkDegree + 1) * 2 ^ (linkDegree + 1) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  rw [← hE]
  calc 8 * 45 ^ 4 * E * (((n : ℝ) + 1) ^ 4 * (1 / 2) ^ (halfUp n - 1)) * δ *
        (162 * ((n : ℝ) + 1)) ^ (2 * s)
      = 8 * 45 ^ 4 * E * 162 ^ (2 * s) *
          (((n : ℝ) + 1) ^ (4 + 2 * s) * (1 / 2) ^ (halfUp n - 1)) * δ := by
        rw [mul_pow, pow_add]
        ring
    _ ≤ 8 * 45 ^ 4 * E * 162 ^ (2 * s) * B * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hδ

/-- The thickness of a wall that keeps two blocks at the distance `D` apart. -/
def wallFor (D : ℕ) : ℕ := (D - 5) / 12 - 2

theorem wallFor_spec {n₀ D : ℕ} (h : 12 * (n₀ + 2) + 5 ≤ D) :
    n₀ ≤ wallFor D ∧ 12 * (wallFor D + 2) + 4 < D ∧ D ≤ 12 * wallFor D + 40 := by
  unfold wallFor
  omega

/-- **(6) Among three places that are not all near each other one is far from the two others**, at
    a distance that is at least half of its distances to them. -/
theorem three_places {T x y z : ℕ} (h1 : x ≤ y + z) (h2 : y ≤ x + z) (h3 : z ≤ x + y)
    (h : ¬(x ≤ 2 * T ∧ y ≤ 2 * T)) :
    (T ≤ min x y ∧ x ≤ 2 * min x y ∧ y ≤ 2 * min x y) ∨
      (T ≤ min x z ∧ x ≤ 2 * min x z ∧ z ≤ 2 * min x z) ∨
        (T ≤ min y z ∧ y ≤ 2 * min y z ∧ z ≤ 2 * min y z) := by
  omega

end Growth

section TreeForm

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **(6) `LinkTree`.** THE FIRST THREE DERIVATIVES AT LINKS ARE SMALL IN THE TREE FORM of the
    power `s` of the distances of the places of the links, at the field `V`, up to the factor
    `ε`. -/
structure LinkTree (F : (Link4D N → M) → ℝ) (V : Link4D N → M) (ε : ℝ) (s : ℕ) : Prop where
  one : ∀ (e : Link4D N) (x : M), |rightDers [atLink e x] F V| ≤ ε * ‖x‖
  two : ∀ (e e' : Link4D N) (x x' : M),
    |rightDers [atLink e x, atLink e' x'] F V| ≤ ε * pairPow s e.1 e'.1 * (‖x‖ * ‖x'‖)
  three : ∀ (e e' e'' : Link4D N) (x x' x'' : M),
    |rightDers [atLink e x, atLink e' x', atLink e'' x''] F V| ≤
      ε * treeW s e.1 e'.1 e''.1 * (‖x‖ * (‖x'‖ * ‖x''‖))

theorem LinkTree.mono {F : (Link4D N → M) → ℝ} {V : Link4D N → M} {ε ε' : ℝ} {s : ℕ}
    (h : LinkTree F V ε s) (hε : ε ≤ ε') : LinkTree F V ε' s where
  one e x := (h.one e x).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg x))
  two e e' x x' := (h.two e e' x x').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε (pairPow_pos s _ _).le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  three e e' e'' x x' x'' := (h.three e e' e'' x x' x'').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε (treeW_pos s _ _ _).le)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

omit [∀ μ, NeZero (N μ)] in
/-- The weight of two sites whose distance is below a number. -/
theorem one_le_pow_mul_pairPow (s : ℕ) {x y : Site4D N} {D : ℝ}
    (h : 1 + (siteInfDist x y : ℝ) ≤ D) : 1 ≤ D ^ s * pairPow s x y := by
  unfold pairPow
  have h1 : 0 < (1 + (siteInfDist x y : ℝ)) ^ s := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1, one_mul]
  exact pow_le_pow_left₀ (by positivity) h s

omit [∀ μ, NeZero (N μ)] in
/-- The tree form is at least each of its three trees. -/
theorem le_treeW (s : ℕ) (x y z : Site4D N) :
    pairPow s x y * pairPow s x z ≤ treeW s x y z ∧
      pairPow s x y * pairPow s y z ≤ treeW s x y z ∧
        pairPow s x z * pairPow s y z ≤ treeW s x y z := by
  have h1 := mul_pos (pairPow_pos s x y) (pairPow_pos s x z)
  have h2 := mul_pos (pairPow_pos s x y) (pairPow_pos s y z)
  have h3 := mul_pos (pairPow_pos s x z) (pairPow_pos s y z)
  unfold treeW
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A product read at larger factors. -/
theorem weigh_le {v w c c' T y : ℝ} (hv : v ≤ T * w) (hc : c ≤ c') (hc0 : 0 ≤ c)
    (hT : 0 ≤ T * w) (hy : 0 ≤ y) : v * c * y ≤ T * c' * w * y := by
  have h1 : v * c ≤ T * w * c' := mul_le_mul hv hc hc0 hT
  calc v * c * y ≤ T * w * c' * y := mul_le_mul_of_nonneg_right h1 hy
    _ = T * c' * w * y := by ring

end TreeForm

section AllLinks

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ} {a lam t Q r η δ : ℝ} {K m n R m' n' : ℕ}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [NormedStarGroup M]
  [StarModule ℝ M] [FiniteDimensional ℝ M] in
omit P [StarRing M] in
/-- The numbers of a wall at another thickness and another level of deviation. -/
theorem wallNumbers_change [IsTopologicalGroup G] [CompactSpace G]
    (hw : WallNumbers φ ρ a lam t Q r η δ K m n R) {R' : ℕ} (h1 : 1 ≤ m') (h2 : m' ≤ n')
    (h3 : (2 * K) ^ (n' - m') * (4 * (8 * n' + 2 * R' + 1) ^ 4) < (2 * K + 1) ^ (n' - m')) :
    WallNumbers φ ρ a lam t Q r η δ K m' n' R' :=
  { hw with one_le := h1, le_height := h2, growth := h3 }

/-- The distance of the blocks of two fine links. -/
def blockDist (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e e' : Link4D Nf) : ℕ :=
  siteInfDist (fineBlock4D hNf e.1) (fineBlock4D hNf e'.1)

omit P in
theorem blockDist_symm (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e e' : Link4D Nf) :
    blockDist hNf e e' = blockDist hNf e' e := siteInfDist_symm _ _

omit P in
theorem blockDist_triangle (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e e' e'' : Link4D Nf) :
    blockDist hNf e e'' ≤ blockDist hNf e e' + blockDist hNf e' e'' := siteInfDist_triangle _ _ _

omit P in
theorem ne_of_blockDist (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {e e' : Link4D Nf}
    (h : 0 < blockDist hNf e e') : e ≠ e' := by
  rintro rfl
  exact absurd (siteInfDist_self (fineBlock4D hNf e.1)) h.ne'

/-- **(6) `isolated_le`: ONE LINK FAR FROM TWO OTHERS.** The first link is at a distance at least
    `d` from the two others and these are within `2 d` of it; the wall between them has a thickness
    of the order of `d`, and the chance of its crossing beats the weights of the distances. -/
theorem isolated_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {n₀ s : ℕ} {B : ℝ}
    (hw : ∀ n, n₀ ≤ n → WallNumbers φ ρ a lam t Q r η δ K (halfUp n) n 0)
    (hB : ∀ n : ℕ, n₀ ≤ n → farFactor (halfUp n) n δ * (162 * ((n : ℝ) + 1)) ^ (2 * s) ≤ B)
    {U : Link4D Nf → G} (hflat : ∀ z : Site4D Nc, LocallyFlat ρ U η z) {e₁ e₂ e₃ : Link4D Nf}
    {d : ℕ} (hd : 12 * (n₀ + 2) + 5 ≤ d) (h₂ : d ≤ blockDist hNf e₁ e₂)
    (h₃ : d ≤ blockDist hNf e₁ e₃) (h₂' : blockDist hNf e₁ e₂ ≤ 2 * d)
    (h₃' : blockDist hNf e₁ e₃ ≤ 2 * d) (x₁ x₂ x₃ : M) :
    |rightDers [atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
        B * pairPow s e₁.1 e₂.1 * (2 * moveSize a φ ^ 2) * (‖x₂‖ * ‖x₁‖) ∧
      |rightDers [atLink e₃ x₃, atLink e₂ x₂, atLink e₁ x₁] (normFree Nc a lam χ φ ρ)
          (matField ρ U)| ≤
        B * (pairPow s e₁.1 e₂.1 * pairPow s e₁.1 e₃.1) * (10 * moveSize a φ ^ 3) *
          (‖x₃‖ * (‖x₂‖ * ‖x₁‖)) := by
  obtain ⟨k1, k2, k3⟩ := wallFor_spec hd
  obtain ⟨n, hn⟩ : ∃ n, n = wallFor d := ⟨_, rfl⟩
  rw [← hn] at k1 k2 k3
  obtain ⟨b2, b3⟩ := abs_rightDers_normFree_far_le h hχ hNf (hw n k1) (U := U)
    (fun z _ ↦ hflat z) (k2.trans_le h₂) (k2.trans_le h₃) x₁ x₂ x₃
  have hf : 0 ≤ farFactor (halfUp n) n δ := farFactor_nonneg _ _ (hw n k1).chance_pos.le
  have hBn := hB n k1
  have hK : 0 ≤ kernelSize a φ :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (exponentSize_nonneg a φ))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfine : ∀ e : Link4D Nf, blockDist hNf e₁ e ≤ 2 * d →
      1 + (siteInfDist e₁.1 e.1 : ℝ) ≤ 162 * ((n : ℝ) + 1) := fun e he ↦ by
    have q1 : siteInfDist e₁.1 e.1 ≤ 2 * blockDist hNf e₁ e + 1 :=
      siteInfDist_le_two_mul_fineBlock4D_add_one hNf e₁.1 e.1
    have q2 : 1 + siteInfDist e₁.1 e.1 ≤ 162 * (n + 1) := by omega
    exact_mod_cast q2
  have w₂ := one_le_pow_mul_pairPow s (hfine e₂ h₂')
  have w₃ := one_le_pow_mul_pairPow s (hfine e₃ h₃')
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 162 * ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hD] at w₂ w₃ hBn
  have hD1 : 1 ≤ D := by
    rw [hD]
    linarith
  have p₂ := (pairPow_pos s e₁.1 e₂.1).le
  have p₃ := (pairPow_pos s e₁.1 e₃.1).le
  -- the factor against the weights
  have hg : ∀ w : ℝ, 0 ≤ w → 1 ≤ D ^ (2 * s) * w → farFactor (halfUp n) n δ ≤ B * w :=
    fun w hw0 hw1 ↦
    calc farFactor (halfUp n) n δ = farFactor (halfUp n) n δ * 1 := (mul_one _).symm
      _ ≤ farFactor (halfUp n) n δ * (D ^ (2 * s) * w) := mul_le_mul_of_nonneg_left hw1 hf
      _ = farFactor (halfUp n) n δ * D ^ (2 * s) * w := (mul_assoc _ _ _).symm
      _ ≤ B * w := mul_le_mul_of_nonneg_right hBn hw0
  have g2 := hg (pairPow s e₁.1 e₂.1) p₂ (w₂.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (by omega)) p₂))
  have g3 := hg (pairPow s e₁.1 e₂.1 * pairPow s e₁.1 e₃.1) (mul_nonneg p₂ p₃) (by
    refine (one_le_mul_of_one_le_of_one_le w₂ w₃).trans (le_of_eq ?_)
    rw [two_mul, pow_add]
    ring)
  have n₁ := norm_nonneg x₁
  have n₂ := norm_nonneg x₂
  have n₃ := norm_nonneg x₃
  refine ⟨b2.trans ((mul_le_mul_of_nonneg_right g2 (by positivity)).trans (le_of_eq ?_)),
    b3.trans ((mul_le_mul_of_nonneg_right g3 (by positivity)).trans (le_of_eq ?_))⟩
  · unfold moveSize
    ring
  · unfold moveSize
    ring

/-- **(6) `anywhere_le`: ANY THREE LINKS, WITH NO WEIGHT.** -/
theorem anywhere_le (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hw : WallNumbers φ ρ a lam t Q r η δ K m' n' R)
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hg : (2 * K) ^ (n - m) * (12 * (8 * n + 5) ^ 4) < (2 * K + 1) ^ (n - m))
    {U : Link4D Nf → G} (hflat : ∀ z : Site4D Nc, LocallyFlat ρ U η z) (e₁ e₂ e₃ : Link4D Nf)
    (x₁ x₂ x₃ : M) :
    |rightDers [atLink e₁ x₁] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
        nearConst * δ * moveSize a φ * ‖x₁‖ ∧
      |rightDers [atLink e₁ x₁, atLink e₂ x₂] (normFree Nc a lam χ φ ρ) (matField ρ U)| ≤
        nearConst * δ * (4 * moveSize a φ ^ 2) * (‖x₁‖ * ‖x₂‖) ∧
      |rightDers [atLink e₁ x₁, atLink e₂ x₂, atLink e₃ x₃] (normFree Nc a lam χ φ ρ)
          (matField ρ U)| ≤
        nearConst * δ * (23 * moveSize a φ ^ 3) * (‖x₁‖ * (‖x₂‖ * ‖x₃‖)) := by
  have b := fun (e e' e'' : Link4D Nf) (x x' x'' : M) ↦
    abs_rightDers_normFree_near_le h hχ hNf hw hm hmn hg e e' e'' (fun w _ ↦ hflat w) x x' x''
  unfold moveSize
  exact ⟨(b e₁ e₁ e₁ x₁ x₁ x₁).1.trans (le_of_eq (by ring)),
    (b e₂ e₁ e₁ x₂ x₁ x₁).2.1.trans (le_of_eq (by ring)),
    (b e₃ e₂ e₁ x₃ x₂ x₁).2.2.trans (le_of_eq (by ring))⟩

/-- **(6) `linkTree_of_numbers`: THE TREE FORM FROM THE NUMBERS OF THE WALLS.** Three links near
    each other are read with no weight, and otherwise one of them is separated from the two others
    by a clean wall of a thickness of the order of the distances. -/
theorem linkTree_of_numbers (h : TraceNorm φ ρ) (hχ : ChargeShape φ ρ χ t Q)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {n₀ s : ℕ} {B : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hg : (2 * K) ^ (n - m) * (12 * (8 * n + 5) ^ 4) < (2 * K + 1) ^ (n - m))
    (hw : ∀ n, n₀ ≤ n → WallNumbers φ ρ a lam t Q r η δ K (halfUp n) n 0)
    (hB : ∀ n : ℕ, n₀ ≤ n → farFactor (halfUp n) n δ * (162 * ((n : ℝ) + 1)) ^ (2 * s) ≤ B)
    {U : Link4D Nf → G} (hflat : ∀ z : Site4D Nc, LocallyFlat ρ U η z) :
    LinkTree (normFree Nc a lam χ φ ρ) (matField ρ U)
      ((nearConst * δ * (48 * (n₀ : ℝ) + 118) ^ (2 * s) + B) * (23 * moveSize a φ ^ 3)) s := by
  obtain ⟨T, hT⟩ : ∃ T, T = 12 * (n₀ + 2) + 5 := ⟨_, rfl⟩
  have hw₁ := hw n₀ le_rfl
  have hm1 : 1 ≤ moveSize a φ := one_le_moveSize a φ
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = moveSize a φ := ⟨_, rfl⟩
  have hδ := hw₁.chance_pos.le
  obtain ⟨ν, hν⟩ : ∃ ν, ν = nearConst * δ := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact mul_nonneg nearConst_pos.le hδ
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ (hB n₀ le_rfl)
    have q1 := farFactor_nonneg (halfUp n₀) n₀ hδ
    positivity
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 48 * (n₀ : ℝ) + 118 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    rw [hD]
    linarith
  rw [← hD, ← hν]
  have hDs : 1 ≤ D ^ (2 * s) := one_le_pow₀ hD1
  obtain ⟨S, hS⟩ : ∃ S, S = ν * D ^ (2 * s) + B := ⟨_, rfl⟩
  have hS1 : ν * D ^ (2 * s) ≤ S := by
    rw [hS]
    linarith
  have hS2 : B ≤ S := by
    have q1 : 0 ≤ ν * D ^ (2 * s) :=
      mul_nonneg hν0 (zero_le_one.trans hDs)
    rw [hS]
    linarith
  have hS0 : 0 ≤ S := hB0.trans hS2
  rw [← hS]
  -- the near factor against the weights
  have hnear : ∀ w : ℝ, 0 ≤ w → 1 ≤ D ^ (2 * s) * w → ν ≤ S * w := fun w hw0 hw1 ↦
    calc ν = ν * 1 := (mul_one _).symm
      _ ≤ ν * (D ^ (2 * s) * w) := mul_le_mul_of_nonneg_left hw1 hν0
      _ = ν * D ^ (2 * s) * w := (mul_assoc _ _ _).symm
      _ ≤ S * w := mul_le_mul_of_nonneg_right hS1 hw0
  have hfine : ∀ e e' : Link4D Nf, blockDist hNf e e' ≤ 2 * T →
      1 ≤ D ^ s * pairPow s e.1 e'.1 := fun e e' he ↦ by
    refine one_le_pow_mul_pairPow s ?_
    have q1 : siteInfDist e.1 e'.1 ≤ 2 * blockDist hNf e e' + 1 :=
      siteInfDist_le_two_mul_fineBlock4D_add_one hNf e.1 e'.1
    have q2 : 1 + siteInfDist e.1 e'.1 ≤ 48 * n₀ + 118 := by omega
    rw [hD]
    exact_mod_cast q2
  -- the powers of the size of a move
  have c0 : 0 ≤ μ := by
    rw [hμ]
    linarith
  have c3 : 0 ≤ μ ^ 3 := pow_nonneg c0 3
  have c1 : μ ≤ μ ^ 3 := by
    have q1 := pow_le_pow_right₀ (hm1.trans_eq hμ.symm) (by norm_num : 1 ≤ 3)
    rwa [pow_one] at q1
  have c2 : μ ^ 2 ≤ μ ^ 3 := pow_le_pow_right₀ (hm1.trans_eq hμ.symm) (by norm_num)
  have c2' : 0 ≤ μ ^ 2 := pow_nonneg c0 2
  have nn : ∀ x y : M, 0 ≤ ‖x‖ * ‖y‖ := fun x y ↦ mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have nnn : ∀ x y z : M, 0 ≤ ‖x‖ * (‖y‖ * ‖z‖) := fun x y z ↦
    mul_nonneg (norm_nonneg x) (nn y z)
  have hany := anywhere_le h hχ hNf hw₁ hm hmn hg hflat
  rw [← hν, ← hμ] at hany
  refine ⟨fun e x ↦ ?_, fun e₁ e₂ x₁ x₂ ↦ ?_, fun e₁ e₂ e₃ x₁ x₂ x₃ ↦ ?_⟩
  · have b := (hany e e e x x x).1
    rw [← hμ]
    have q := weigh_le (w := 1) (c' := 23 * μ ^ 3)
      (hnear 1 zero_le_one (by rwa [mul_one])) (by linarith) c0 (by rwa [mul_one])
      (norm_nonneg x)
    rw [mul_one] at q
    exact b.trans q
  · rw [← hμ]
    by_cases hc : blockDist hNf e₁ e₂ ≤ 2 * T
    · have b := (hany e₁ e₂ e₂ x₁ x₂ x₂).2.1
      have p := (pairPow_pos s e₁.1 e₂.1).le
      have k := (hfine e₁ e₂ hc).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (by omega : s ≤ 2 * s)) p)
      exact b.trans (weigh_le (c' := 23 * μ ^ 3) (hnear _ p k) (by linarith) (by linarith)
        (mul_nonneg hS0 p) (nn x₁ x₂))
    · have hne : e₁ ≠ e₂ := ne_of_blockDist hNf (by omega)
      have b := (isolated_le h hχ hNf hw hB hflat (e₁ := e₂) (e₂ := e₁) (e₃ := e₁)
        (d := blockDist hNf e₂ e₁) (by rw [blockDist_symm]; omega) le_rfl le_rfl (by omega)
        (by omega) x₂ x₁ x₁).1
      rw [← hμ, pairPow_symm s e₂.1 e₁.1] at b
      have p := (pairPow_pos s e₁.1 e₂.1).le
      exact b.trans (weigh_le (c' := 23 * μ ^ 3) (mul_le_mul_of_nonneg_right hS2 p)
        (by linarith) (by linarith) (mul_nonneg hS0 p) (nn x₁ x₂))
  · rw [← hμ]
    obtain ⟨w1, w2, w3⟩ := le_treeW s e₁.1 e₂.1 e₃.1
    have p := (treeW_pos s e₁.1 e₂.1 e₃.1).le
    by_cases hc : blockDist hNf e₁ e₂ ≤ 2 * T ∧ blockDist hNf e₁ e₃ ≤ 2 * T
    · have b := (hany e₁ e₂ e₃ x₁ x₂ x₃).2.2
      have q1 : 1 ≤ D ^ (2 * s) * treeW s e₁.1 e₂.1 e₃.1 := by
        have q2 := one_le_mul_of_one_le_of_one_le (hfine e₁ e₂ hc.1) (hfine e₁ e₃ hc.2)
        have q3 : D ^ s * pairPow s e₁.1 e₂.1 * (D ^ s * pairPow s e₁.1 e₃.1) =
            D ^ (2 * s) * (pairPow s e₁.1 e₂.1 * pairPow s e₁.1 e₃.1) := by
          rw [two_mul, pow_add]
          ring
        rw [q3] at q2
        exact q2.trans (mul_le_mul_of_nonneg_left w1 (zero_le_one.trans hDs))
      exact b.trans (weigh_le (hnear _ p q1) le_rfl (by linarith) (mul_nonneg hS0 p)
        (nnn x₁ x₂ x₃))
    · -- one place is far from the two others
      have t1 := blockDist_triangle hNf e₁ e₃ e₂
      have t2 := blockDist_triangle hNf e₁ e₂ e₃
      have t3 := blockDist_triangle hNf e₂ e₁ e₃
      rw [blockDist_symm hNf e₃ e₂] at t1
      rw [blockDist_symm hNf e₂ e₁] at t3
      have fin : ∀ {w X Y : ℝ}, X ≤ B * w * (10 * μ ^ 3) * Y → 0 ≤ w →
          w ≤ treeW s e₁.1 e₂.1 e₃.1 → Y = ‖x₁‖ * (‖x₂‖ * ‖x₃‖) →
            X ≤ S * (23 * μ ^ 3) * treeW s e₁.1 e₂.1 e₃.1 * (‖x₁‖ * (‖x₂‖ * ‖x₃‖)) := by
        intro w X Y h1 h2 h3 h4
        rw [h4] at h1
        exact h1.trans (weigh_le (c' := 23 * μ ^ 3) (mul_le_mul hS2 h3 h2 hS0) (by linarith)
          (by linarith) (mul_nonneg hS0 p) (nnn x₁ x₂ x₃))
      have pp : ∀ x y z : Site4D Nf, 0 ≤ pairPow s x y * pairPow s x z := fun x y z ↦
        (mul_pos (pairPow_pos s x y) (pairPow_pos s x z)).le
      have s₂₁ := blockDist_symm hNf e₂ e₁
      have s₃₁ := blockDist_symm hNf e₃ e₁
      have s₃₂ := blockDist_symm hNf e₃ e₂
      have hF : ContDiff ℝ ∞ (normFree (Nf := Nf) Nc a lam χ φ ρ) :=
        contDiff_normFree h.unitary.cont a lam hχ.smooth φ
      rcases three_places t1 t2 t3 hc with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
      · have b := (isolated_le h hχ hNf hw hB hflat (e₁ := e₁) (e₂ := e₃) (e₃ := e₂)
          (d := min (blockDist hNf e₁ e₂) (blockDist hNf e₁ e₃)) (by omega) (by omega) (by omega)
          (by omega) (by omega) x₁ x₃ x₂).2
        rw [← hμ, mul_comm (pairPow s e₁.1 e₃.1)] at b
        rw [rightDers_first_to_last hF (ne_of_blockDist hNf (by omega))
          (ne_of_blockDist hNf (by omega))]
        exact fin b (pp _ _ _) w1 (by ring)
      · have b := (isolated_le h hχ hNf hw hB hflat (e₁ := e₂) (e₂ := e₃) (e₃ := e₁)
          (d := min (blockDist hNf e₁ e₂) (blockDist hNf e₂ e₃)) (by omega) (by omega) (by omega)
          (by omega) (by omega) x₂ x₃ x₁).2
        rw [← hμ] at b
        rw [rightDers_swap_last hF (ne_of_blockDist hNf (by omega))]
        refine fin b (pp _ _ _) (le_trans (le_of_eq ?_) w2) (by ring)
        rw [pairPow_symm s e₂.1 e₁.1, mul_comm]
      · have b := (isolated_le h hχ hNf hw hB hflat (e₁ := e₃) (e₂ := e₂) (e₃ := e₁)
          (d := min (blockDist hNf e₁ e₃) (blockDist hNf e₂ e₃)) (by omega) (by omega) (by omega)
          (by omega) (by omega) x₃ x₂ x₁).2
        rw [← hμ] at b
        refine fin b (pp _ _ _) (le_trans (le_of_eq ?_) w3) rfl
        rw [pairPow_symm s e₃.1 e₁.1, pairPow_symm s e₃.1 e₂.1, mul_comm]

end AllLinks

section LargeSharpness

variable [P : PathAverage] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ}

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] P in
/-- The size of a move is of the order of the sharpness. -/
theorem moveSize_le {a₀ κ : ℝ} (ha₀ : 0 ≤ a₀) (hκ : 1 ≤ κ) (φ : M →L[ℝ] ℝ) :
    moveSize (a₀ * κ) φ ≤ 125000 * (1 + ‖φ‖ * ‖(1 : M)‖ * a₀) * κ := by
  have h1 : 0 ≤ ‖φ‖ * ‖(1 : M)‖ := by positivity
  have h0 : 0 ≤ κ := zero_le_one.trans hκ
  unfold moveSize kernelSize exponentSize
  rw [abs_of_nonneg (mul_nonneg ha₀ h0)]
  nlinarith [mul_nonneg h1 (mul_nonneg ha₀ h0)]

/-- **(6) `exists_linkTree_normFree`: THE NORMALISER OF A STEP WITH AN EXPLICIT COST IS HARMLESS IN
    THE TREE FORM.** With the sharpness `a₀ κ` and the cost `c₀ κ` the first three derivatives of
    the logarithm of the normaliser at any fine links are at most `C κ ^ 3 exp (- a₀ r κ / 8)` times
    the tree form of the power `s` of the distances, at every fine field near the unit about every
    coarse site in gauges of their own. The constants read neither `κ` nor the box. -/
theorem exists_linkTree_normFree (h : TraceNorm φ ρ) {t Q : ℝ} (hχ : ChargeShape φ ρ χ t Q)
    {a₀ c₀ r η : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀) (hr : 0 < r) (hrt : 40 * r ≤ t) (hη : 0 ≤ η)
    (hflat : ‖φ‖ * (10 * η) ≤ r / 4) (s : ℕ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
      [∀ μ, NeZero (Nf μ)], (∀ μ : Fin 4, Nf μ = 2 * Nc μ) → ∀ U : Link4D Nf → G,
        (∀ z : Site4D Nc, LocallyFlat ρ U η z) →
          LinkTree (normFree Nc (a₀ * κ) (c₀ * κ) χ φ ρ) (matField ρ U)
            (C * κ ^ 3 * Real.exp (-(a₀ * r / 8 * κ))) s := by
  have hQ : 0 ≤ Q := (hχ.nonneg _).trans (hχ.le 1)
  obtain ⟨K, n₁, -, κ₀, hκ₀, hw⟩ := exists_wallNumbers h ha₀ hc₀ hQ hr hrt hη hflat 0
  obtain ⟨n₀, hg⟩ := exists_growth_from K 4 1
  obtain ⟨n₂, hg₂⟩ := exists_growth_from K 12 5
  obtain ⟨B, hB0, hB⟩ := exists_farNumber s
  obtain ⟨A, hA⟩ : ∃ A, A = nearConst := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact nearConst_pos
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (48 * (n₀ : ℝ) + 118) ^ (2 * s) := ⟨_, rfl⟩
  have hW0 : 0 < W := by
    rw [hW]
    positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 125000 * (1 + ‖φ‖ * ‖(1 : M)‖ * a₀) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  refine ⟨(A * W + B) * (23 * q ^ 3), κ₀, by positivity, hκ₀,
    fun κ hκ Nc Nf _ _ hNf U hU ↦ ?_⟩
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  have hw' := hw κ hκ
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-(a₀ * r / 8 * κ)) := ⟨_, rfl⟩
  rw [← hδ] at hw' ⊢
  have hδ0 : 0 ≤ δ := hw'.chance_pos.le
  obtain ⟨g1, g2, g3⟩ := hg₂ n₂ le_rfl
  refine (linkTree_of_numbers h hχ hNf g1 g2 g3
    (fun n hn ↦ wallNumbers_change hw' (hg n hn).1 (hg n hn).2.1 (by
      rw [Nat.mul_zero, Nat.add_zero]
      exact (hg n hn).2.2))
    (fun n hn ↦ hB n δ (hg n hn).1 hδ0 hw'.small) hU).mono ?_
  rw [← hA, ← hW]
  have hm := moveSize_le ha₀.le hκ1 φ
  rw [← hq] at hm
  have hm0 : 0 ≤ moveSize (a₀ * κ) φ := zero_le_one.trans (one_le_moveSize _ φ)
  have h1 : moveSize (a₀ * κ) φ ^ 3 ≤ (q * κ) ^ 3 := pow_le_pow_left₀ hm0 hm 3
  calc (A * δ * W + B * δ) * (23 * moveSize (a₀ * κ) φ ^ 3)
      ≤ (A * δ * W + B * δ) * (23 * (q * κ) ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (A * W + B) * (23 * q ^ 3) * κ ^ 3 * δ := by ring

end LargeSharpness

/-! ### 7. The class of a level passes to the potential with the normaliser -/

section Gauge

variable [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type}
  [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ}

omit P [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The factor of the cost does not see a gauge change. -/
theorem costFactor_gauge (h : TraceNorm φ ρ) (lam : ℝ) (χ : ℝ → ℝ) (g : Site4D Nc → G)
    (V : Link4D Nc → G) :
    costFactor φ ρ lam χ (gaugeTransform4D g V) = costFactor φ ρ lam χ V := by
  unfold costFactor termCosts
  exact prod_congr rfl fun p _ ↦ by rw [plaqCost_gauge h]

/-- **(7) The logarithm of the normaliser does not see the gauge changes of the fine field.** -/
theorem normFree_gauge (h : TraceNorm φ ρ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a lam : ℝ)
    (hχ : ContDiff ℝ ∞ χ) (γ : Site4D Nf → G) :
    MoveInvariant ρ (normFree Nc a lam χ φ ρ) (gaugeMove γ) := by
  intro U
  have hc := carriesMove_pathMean_gauge (Nc := Nc) hNf h.unitary.inv a γ
  have key : facMass G (avgFactor φ ρ (pathMean (Nc := Nc) a)) (costFactor φ ρ lam χ)
      ((gaugeMove γ).act U) =
        facMass G (avgFactor φ ρ (pathMean (Nc := Nc) a)) (costFactor φ ρ lam χ) U := by
    unfold facMass
    let me := (gaugeHomeomorph4D G (N := Nc) fun x ↦ γ (dblSite4D x)).toMeasurableEquiv
    have hmp : MeasurePreserving me (linkHaar4D G Nc) (linkHaar4D G Nc) :=
      measurePreserving_gaugeTransform4D G (N := Nc) fun x ↦ γ (dblSite4D x)
    conv_lhs =>
      rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change kerOf (avgFactor φ ρ (pathMean (Nc := Nc) a)) ((gaugeMove γ).act U)
      ((gaugeMove fun x : Site4D Nc ↦ γ (dblSite4D x)).act V) *
        costFactor φ ρ lam χ (gaugeTransform4D (fun x : Site4D Nc ↦ γ (dblSite4D x)) V) = _
    rw [kerOf_avgFactor_turn h.trace h.star_eq h.unitary.inv hc U V, costFactor_gauge h]
  rw [facMass_eq_exp h.unitary a lam hχ, facMass_eq_exp h.unitary a lam hχ] at key
  exact neg_injective (Real.exp_injective key)

omit P [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [StarRing M]
  [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- A fine field near the unit about a coarse site is near the unit there in the gauge of the
    unit. -/
theorem locallyFlat_of_near {U : Link4D Nf → G} {η : ℝ} {y : Site4D Nc}
    (h : ∀ e : Link4D Nf, siteInfDist e.1 (dblSite4D (Nf := Nf) y) ≤ 8 → ‖ρ (U e) - 1‖ ≤ η) :
    LocallyFlat ρ U η y :=
  ⟨fun _ ↦ 1, fun e he ↦ by
    change ‖ρ (1 * U e * (1 : G)⁻¹) - 1‖ ≤ η
    rw [inv_one, mul_one, one_mul]
    exact h e he⟩

end Gauge

section Class

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **(7) The logarithm of the normaliser is a gauge function** on the matrix fields of a compact
    connected simple group. -/
theorem gaugeFun_normFree [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a lam : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    GaugeFun (normFree (Nf := Nf) Nc a lam χ (reTraceCLM L.repDim) (matrixHom L))
      (carrierSet L) 𝔤 := by
  obtain ⟨hS, hT, hbrk⟩ := carrier_letters L
  exact gaugeFun_of_moves (contDiff_normFree (unitaryHom_matrixHom L).cont a lam hχ _)
    (normFree_gauge (traceNorm_matrixHom L) hNf a lam hχ) hS hT hbrk

/-- **(7) The tree form at links gives the local bounds of a level.** -/
theorem treeBounds_of_linkTree {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {F : (Link4D N → 𝓜) → ℝ}
    (hg : GaugeFun F (carrierSet L) 𝔤) {r₀ ε Mf : ℝ}
    (ht : ∀ U : Link4D N → carrierRange L, (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) →
      LinkTree F (carrierMatField L U) ε 20)
    (hc : ∀ (U : Link4D N → carrierRange L) (l : List (Link4D N → 𝓜)), l ≠ [] →
      l.length ≤ 3 → (∀ W ∈ l, ∀ e, W e ∈ 𝔤) →
        |rightDers l F (carrierMatField L U)| ≤ Mf * (l.map fun W ↦ ∑ e, ‖W e‖).prod) :
    TreeBounds L F r₀ ε ε Mf where
  gauge := hg
  two U hU e₀ := boundTwo_of_links hg.smooth fun e a _ b _ ↦ by
    rw [distPow_sub_eq]
    exact (ht U hU).two e₀ e a b
  three U hU e₀ := boundThree_of_links hg.smooth fun e e' a _ b _ c _ ↦
    (ht U hU).three e₀ e e' a b c
  crude := hc

/-- **(7) `exists_treeBounds_normFree`: THE NORMALISER OF A STEP WITH AN EXPLICIT COST HAS THE CLASS
    OF A LEVEL WITH NUMBERS THAT ARE EXPONENTIALLY SMALL IN THE SHARPNESS**, for every compact
    connected simple group and every average over weighted paths. The radius `r₁`, the constants and
    the threshold read neither the sharpness nor the box. -/
theorem exists_treeBounds_normFree [P : PathAverage] {a₀ c₀ t : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀)
    (ht : 0 < t) (j : ℕ) :
    ∃ r₁ C c₁ κ₀ : ℝ, 0 < r₁ ∧ 0 < C ∧ 0 < c₁ ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
          TreeBounds L (normFree (Nf := Nf) Nc (a₀ * κ) (c₀ * κ) (powerCharge t j)
            (reTraceCLM L.repDim) (matrixHom L)) r₁ (C * κ ^ 3 * Real.exp (-(c₁ * κ)))
              (C * κ ^ 3 * Real.exp (-(c₁ * κ))) (C * κ ^ 3) := by
  have h := traceNorm_matrixHom L
  set r : ℝ := t / 40 with hr
  have hr0 : 0 < r := by positivity
  set η : ℝ := r / (40 * (‖reTraceCLM L.repDim‖ + 1)) with hη
  have hφ : 0 ≤ ‖reTraceCLM L.repDim‖ := norm_nonneg _
  have hη0 : 0 < η := by positivity
  have hflat : ‖reTraceCLM L.repDim‖ * (10 * η) ≤ r / 4 := by
    have h1 : (‖reTraceCLM L.repDim‖ + 1) * (10 * η) = r / 4 := by
      rw [hη]
      field_simp
      ring
    have h2 : 0 ≤ 10 * η := by positivity
    nlinarith
  have hχ := chargeShape_power h ht j
  obtain ⟨C, κ₀, hC, hκ₀, hm⟩ := exists_linkTree_normFree h hχ ha₀ hc₀ hr0
    (by rw [hr]; linarith) hη0.le hflat 20
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 125000 * (1 + ‖reTraceCLM L.repDim‖ * ‖(1 : 𝓜)‖ * a₀) :=
    ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  refine ⟨η, C + 8 * q ^ 3, a₀ * r / 8, κ₀, hη0, by positivity, by positivity, hκ₀,
    fun κ hκ Nc Nf _ _ hNf ↦ ?_⟩
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  refine treeBounds_of_linkTree L (gaugeFun_normFree L hNf _ _ hχ.smooth) (fun U hU ↦ ?_)
    fun U l hl hl3 _ ↦ ?_
  · refine (hm κ hκ Nc Nf hNf U fun z ↦ locallyFlat_of_near fun e _ ↦ hU e).mono ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hκ0 3))
      (Real.exp_pos _).le
    have h1 := pow_nonneg hq0.le 3
    linarith
  · refine (abs_rightDers_normFree_crude_le hNf h.unitary _ _ hχ.smooth _ U l hl hl3).trans
      (mul_le_mul_of_nonneg_right ?_ (List.prod_nonneg fun x hx ↦ ?_))
    · have h1 := moveSize_le ha₀.le hκ1 (reTraceCLM L.repDim)
      rw [← hq] at h1
      have h2 := pow_le_pow_left₀ (zero_le_one.trans (one_le_moveSize _ _)) h1 3
      rw [mul_pow] at h2
      have h3 := mul_nonneg hC.le (pow_nonneg hκ0 3)
      linarith
    · obtain ⟨W, -, rfl⟩ := List.mem_map.1 hx
      exact sum_nonneg fun e _ ↦ norm_nonneg _

/-- **(7) The difference of two functions with the local bounds of a level.** -/
theorem treeBounds_sub {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {F K : (Link4D N → 𝓜) → ℝ}
    {r₀ r₁ B₂ B₃ Mf B₂' B₃' Mf' : ℝ} (hF : TreeBounds L F r₀ B₂ B₃ Mf)
    (hK : TreeBounds L K r₁ B₂' B₃' Mf') (hr : r₀ ≤ r₁) :
    TreeBounds L (fun U ↦ F U - K U) r₀ (B₂ + B₂') (B₃ + B₃') (Mf + Mf') where
  gauge :=
    { smooth := hF.gauge.smooth.sub hK.gauge.smooth
      move := hF.gauge.move
      inv := fun U hU ψ hψ s ↦ by
        change F _ - K _ = F U - K U
        rw [hF.gauge.inv U hU ψ hψ s, hK.gauge.inv U hU ψ hψ s]
      brk_mem := hF.gauge.brk_mem }
  two U hU e₀ a ha W hW := by
    have h1 := hF.two U hU e₀ a ha W hW
    have h2 := hK.two U (fun e ↦ (hU e).trans hr) e₀ a ha W hW
    rw [congrFun (rightDers_sub_fun hF.gauge.smooth hK.gauge.smooth [atLink e₀ a, W]) _]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    unfold sumTwo
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun e _ ↦ by ring
  three U hU e₀ a ha W W' hW hW' := by
    have h1 := hF.three U hU e₀ a ha W W' hW hW'
    have h2 := hK.three U (fun e ↦ (hU e).trans hr) e₀ a ha W W' hW hW'
    rw [congrFun (rightDers_sub_fun hF.gauge.smooth hK.gauge.smooth [atLink e₀ a, W, W']) _]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    unfold sumThree
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e' _ ↦ by ring
  crude U l hl hl3 hW := by
    have h1 := hF.crude U l hl hl3 hW
    have h2 := hK.crude U l hl hl3 hW
    rw [congrFun (rightDers_sub_fun hF.gauge.smooth hK.gauge.smooth l) _, add_mul]
    exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **(7) The second derivative at the unit field in the weight of the distances**, from the local
    bounds. -/
theorem abs_form_one_le_of_treeBounds {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {K : (Link4D N → 𝓜) → ℝ} {r₁ B₂ B₃ Mf : ℝ} (hK : TreeBounds L K r₁ B₂ B₃ Mf) (hr : 0 ≤ r₁)
    {x y : Link4D N → 𝓜} (hx : ∀ i, x i ∈ 𝔤) (hy : ∀ i, y i ∈ 𝔤) :
    |rightDers [x, y] K 1| ≤
      ∑ i, ∑ j, B₂ * pairPow 20 i.1 j.1 * (frobNorm (x i) * frobNorm (y j)) := by
  have e1 : carrierMatField L (fun _ : Link4D N ↦ (1 : carrierRange L)) = 1 := rfl
  change |rightDers ([] ++ x :: [y]) K 1| ≤ _
  rw [congrFun (rightDers_expand hK.gauge.smooth [] [y] x) 1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have h1 := hK.two (fun _ ↦ 1) (fun e ↦ by
    change ‖(1 : 𝓜) - 1‖ ≤ r₁
    rwa [sub_self, norm_zero]) i (x i) (hx i) y hy
  rw [e1] at h1
  refine h1.trans (le_of_eq ?_)
  unfold sumTwo
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  change ‖x i‖ * (B₂ * distPow 20 (j.1 - i.1) * ‖y j‖) = _
  rw [distPow_sub_eq]
  simp only [ringNorm_eq_frobNorm]
  ring

/-- **(7) `regionStep_sub`: THE CLASS OF A STEP OF THE INDUCTION PASSES TO A DIFFERENCE** whose
    second function has the local bounds with the numbers `κ ε'`. -/
theorem regionStep_sub {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Λ amin amax κ C₂ C₃ r₀ ε : ℝ} {p A : ℕ} {bSeq : ℕ → ℝ}
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m : ℕ}
    {F K : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ}
    (H : RegionStep L Λ amin amax κ C₂ C₃ r₀ ε p A bSeq S r k m F) {r₁ ε' Mf' : ℝ} {p' : ℕ}
    (hK : TreeBounds L K r₁ (κ * ε') (κ * ε') Mf') (hr₀ : r₀ ≤ r₁) (hr₁ : 0 ≤ r₁)
    (hε : 0 ≤ ε') (hp : κ ^ p + Mf' ≤ κ ^ p') :
    RegionStep L Λ amin amax κ (C₂ + ε') (C₃ + ε') r₀ (ε + ε') p' A bSeq S r k m
      (fun U ↦ F U - K U) where
  sharp := H.sharp
  tree := H.tree
  depth := H.depth
  level := by
    have h1 := treeBounds_sub L H.level hK hr₀
    rw [← mul_add, ← mul_add] at h1
    refine ⟨h1.gauge, h1.two, h1.three, fun U l hl hl3 hW ↦ (h1.crude U l hl hl3 hW).trans
      (mul_le_mul_of_nonneg_right hp (List.prod_nonneg fun x hx ↦ ?_))⟩
    obtain ⟨W, -, rfl⟩ := List.mem_map.1 hx
    exact sum_nonneg fun e _ ↦ norm_nonneg _
  err_nonneg := add_nonneg H.err_nonneg hε
  form x y hx hy := by
    have h1 := H.form x y hx hy
    have h2 := abs_form_one_le_of_treeBounds L hK hr₁ hx hy
    rw [congrFun (rightDers_sub_fun H.level.gauge.smooth hK.gauge.smooth [x, y]) 1]
    rw [sub_right_comm]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  sides := H.sides
  free := H.free

/-- **(7) `exists_regionStep_sub_normFree`: A STEP OF THE INDUCTION WITH AN EXPLICIT COST KEEPS ITS
    CLASS.** The fine potential of the step with the cost is `F` less the logarithm of the
    normaliser. When `F` is in the class of a level with the constants `C₂`, `C₃` and the error
    `ε` of its form, the difference is in the class with these numbers raised by
    `C κ ^ 2 exp (- c₁ κ)` and with the power of the crude bound raised by four. -/
theorem exists_regionStep_sub_normFree [P : PathAverage] {a₀ c₀ t : ℝ} (ha₀ : 0 < a₀)
    (hc₀ : 0 ≤ c₀) (ht : 0 < t) (j : ℕ) :
    ∃ r₁ C c₁ κ₀ : ℝ, 0 < r₁ ∧ 0 < C ∧ 0 < c₁ ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ (Nc Nc' : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nc' μ)] (r k m : ℕ),
        (∀ μ : Fin 4, scaleBox4D (k + m) Nc μ = 2 * Nc' μ) →
          ∀ {Λ amin amax C₂ C₃ r₀ ε : ℝ} {p A : ℕ} {bSeq : ℕ → ℝ}
            {S : (i : ℕ) → Finset (Link4D (scaleBox4D i Nc))}
            {F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ}, r₀ ≤ r₁ →
            RegionStep L Λ amin amax κ C₂ C₃ r₀ ε p A bSeq S r k m F →
              RegionStep L Λ amin amax κ (C₂ + C * κ ^ 2 * Real.exp (-(c₁ * κ)))
                (C₃ + C * κ ^ 2 * Real.exp (-(c₁ * κ))) r₀
                (ε + C * κ ^ 2 * Real.exp (-(c₁ * κ))) (p + 4) A bSeq S r k m
                fun U ↦ F U - normFree Nc' (a₀ * κ) (c₀ * κ) (powerCharge t j)
                  (reTraceCLM L.repDim) (matrixHom L) U := by
  obtain ⟨r₁, C, c₁, κ₀, hr₁, hC, hc₁, hκ₀, h⟩ := exists_treeBounds_normFree L ha₀ hc₀ ht j
  refine ⟨r₁, C, c₁, max κ₀ (1 + C), hr₁, hC, hc₁, hκ₀.trans (le_max_left _ _), ?_⟩
  intro κ hκ Nc Nc' _ _ r k m hN Λ amin amax C₂ C₃ r₀ ε p A bSeq S F hr₀ H
  have hκ1 : 1 ≤ κ := hκ₀.trans ((le_max_left _ _).trans hκ)
  have hκC : 1 + C ≤ κ := (le_max_right _ _).trans hκ
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  have h1 := h κ ((le_max_left _ _).trans hκ) Nc' (scaleBox4D (k + m) Nc) hN
  have e1 : C * κ ^ 3 * Real.exp (-(c₁ * κ)) =
      κ * (C * κ ^ 2 * Real.exp (-(c₁ * κ))) := by ring
  rw [e1] at h1
  refine regionStep_sub L H h1 hr₀ hr₁.le (by positivity) ?_
  have q1 : 1 ≤ κ ^ p := one_le_pow₀ hκ1
  have q2 : 1 ≤ κ ^ 3 := one_le_pow₀ hκ1
  have q3 : κ ^ p * κ ^ 3 * (1 + C) ≤ κ ^ p * κ ^ 3 * κ :=
    mul_le_mul_of_nonneg_left hκC (by positivity)
  have q4 : κ ^ p ≤ κ ^ p * κ ^ 3 := le_mul_of_one_le_right (by positivity) q2
  have q5 : κ ^ 3 ≤ κ ^ p * κ ^ 3 := le_mul_of_one_le_left (by positivity) q1
  have q6 := mul_le_mul_of_nonneg_left q5 hC.le
  have e2 : κ ^ (p + 4) = κ ^ p * κ ^ 3 * κ := by
    rw [pow_add]
    ring
  rw [e2]
  linarith

end Class

/-! ### 8. The chart modulus of a level passes to a step with an explicit cost -/

section Pairs

variable [P : PathAverage] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {φ : M →L[ℝ] ℝ} {ρ : G →* M} {χ : ℝ → ℝ}

/-- **(8) One and two fine links over a field that is near the unit about them**, up to a distance
    that reads neither the sharpness nor the box; farther off it is any field. -/
theorem exists_linkPairs_normFree (h : TraceNorm φ ρ) {t Q : ℝ} (hχ : ChargeShape φ ρ χ t Q)
    {a₀ c₀ r η : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀) (hr : 0 < r) (hrt : 40 * r ≤ t) (hη : 0 ≤ η)
    (hflat : ‖φ‖ * (10 * η) ≤ r / 4) :
    ∃ (W : ℕ) (C κ₀ : ℝ), 0 < C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ (Nc Nf : Fin 4 → ℕ)
      [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (U : Link4D Nf → G) (e₁ e₂ : Link4D Nf),
        (∀ z : Site4D Nc, siteInfDist (fineBlock4D hNf e₁.1) z ≤ W ∨
          siteInfDist (fineBlock4D hNf e₂.1) z ≤ W → LocallyFlat ρ U η z) → ∀ x₁ x₂ : M,
          |rightDers [atLink e₁ x₁] (normFree Nc (a₀ * κ) (c₀ * κ) χ φ ρ) (matField ρ U)| ≤
              C * κ ^ 2 * Real.exp (-(a₀ * r / 8 * κ)) * ‖x₁‖ ∧
            |rightDers [atLink e₁ x₁, atLink e₂ x₂] (normFree Nc (a₀ * κ) (c₀ * κ) χ φ ρ)
              (matField ρ U)| ≤
                C * κ ^ 2 * Real.exp (-(a₀ * r / 8 * κ)) * (‖x₁‖ * ‖x₂‖) := by
  have hQ : 0 ≤ Q := (hχ.nonneg _).trans (hχ.le 1)
  obtain ⟨K, n₁, -, κ₀, hκ₀, hw⟩ := exists_wallNumbers h ha₀ hc₀ hQ hr hrt hη hflat 0
  obtain ⟨n₂, hg₂⟩ := exists_growth_from K 12 5
  obtain ⟨g1, g2, g3⟩ := hg₂ n₂ le_rfl
  obtain ⟨A, hA⟩ : ∃ A, A = nearConst := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact nearConst_pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 125000 * (1 + ‖φ‖ * ‖(1 : M)‖ * a₀) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  refine ⟨4 * n₂ + 2, A * (4 * q ^ 2), κ₀, by positivity, hκ₀,
    fun κ hκ Nc Nf _ _ hNf U e₁ e₂ hU x₁ x₂ ↦ ?_⟩
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  have hw' := hw κ hκ
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-(a₀ * r / 8 * κ)) := ⟨_, rfl⟩
  rw [← hδ] at hw' ⊢
  have hδ0 : 0 ≤ δ := hw'.chance_pos.le
  have hmq := moveSize_le ha₀.le hκ1 φ
  rw [← hq] at hmq
  have hm1 := one_le_moveSize (a₀ * κ) φ
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = moveSize (a₀ * κ) φ := ⟨_, rfl⟩
  rw [← hμ] at hmq hm1
  have hμk : 12500 * kernelSize (a₀ * κ) φ = μ := hμ.symm
  have hμ2 : μ ^ 2 ≤ (q * κ) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hm1) hmq 2
  have hμ1 : μ ≤ μ ^ 2 := by
    have q1 := pow_le_pow_right₀ hm1 (by norm_num : 1 ≤ 2)
    rwa [pow_one] at q1
  have hμ0 : 0 ≤ μ ^ 2 := by positivity
  -- the end of the estimate
  have fin : ∀ {c X y : ℝ}, X ≤ A * δ * c * y → c ≤ 4 * μ ^ 2 → 0 ≤ y →
      X ≤ A * (4 * q ^ 2) * κ ^ 2 * δ * y := by
    intro c X y h1 h2 h3
    have h4 : c ≤ 4 * (q * κ) ^ 2 := by linarith
    have h5 : A * δ * c ≤ A * δ * (4 * (q * κ) ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
    refine h1.trans ((mul_le_mul_of_nonneg_right h5 h3).trans (le_of_eq ?_))
    ring
  have b1 := (abs_rightDers_normFree_near_le h hχ hNf hw' g1 g2 g3 (U := U) e₁ e₁ e₁
    (fun w hz ↦ hU w (Or.inl (by rcases hz with h1 | h1 | h1 <;> exact h1))) x₁ x₁ x₁).1
  have b2 := (abs_rightDers_normFree_near_le h hχ hNf hw' g1 g2 g3 (U := U) e₂ e₁ e₁
    (fun w hz ↦ hU w (by
      rcases hz with h1 | h1 | h1
      exacts [Or.inr h1, Or.inl h1, Or.inl h1])) x₂ x₁ x₁).2.1
  rw [← hA] at b1 b2
  constructor
  · refine fin (c := μ) (b1.trans (le_of_eq ?_)) (by linarith) (norm_nonneg x₁)
    rw [← hμk]
    ring
  · refine fin (c := 4 * μ ^ 2) (b2.trans (le_of_eq ?_)) le_rfl
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← hμk]
    ring

end Pairs

section Shared

variable {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **(8) `sharedKernel`.** The kernel whose link factors share one factor `exp x (U)` of the fine
    field. -/
def sharedKernel (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (x : (Link4D Nf → G) → ℝ) :
    Link4D Nc → (Link4D Nf → G) → G → ℝ :=
  fun ℓ U v ↦ k ℓ U v * Real.exp (x U / Fintype.card (Link4D Nc))

theorem kerOf_sharedKernel (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (x : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    kerOf (sharedKernel k x) U V = kerOf k U V * Real.exp (x U) := by
  have hc : (Fintype.card (Link4D Nc) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : (Fintype.card (Link4D Nc) : ℝ) * (x U / Fintype.card (Link4D Nc)) = x U := by
    field_simp
  unfold kerOf sharedKernel
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_nat_mul, e]

/-- **(8) The weight that holds the shared kernel** is the weight that holds the kernel at the fine
    weight times the shared factor. -/
theorem heldWeight_sharedKernel (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (x W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    heldWeight (sharedKernel k x) W V = heldWeight k (fun U ↦ W U * Real.exp (x U)) V := by
  funext U
  unfold heldWeight
  rw [kerOf_sharedKernel]
  ring

end Shared

section Modulus

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **(8) `exists_linkBounds_normFree`: THE NORMALISER AT THE LINKS OF A REGION.** On the fields
    of a chart box over a background near the unit about the region its first two derivatives at the
    links of the region are at most `C κ ^ 2 exp (- c₁ κ)`. The width `W`, the radius and the
    constants read neither the sharpness nor the box. -/
theorem exists_linkBounds_normFree [P : PathAverage] {a₀ c₀ t : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀)
    (ht : 0 < t) (j : ℕ) :
    ∃ (r₁ : ℝ) (W : ℕ) (C c₁ κ₀ : ℝ), 0 < r₁ ∧ 0 < C ∧ 0 < c₁ ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ →
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r ε : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G),
        0 ≤ r → ε + 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ r₁ →
        ((regionLinks hNf Λ).card : ℝ) ≤ κ ^ 4 →
        (∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ W → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ε) →
        LinkBounds (normFree (Nf := Nf) Nc (a₀ * κ) (c₀ * κ) (powerCharge t j)
            (reTraceCLM L.repDim) (matrixHom L)) (chartMatFields L hNf Λ W_bg W_out r) 𝔤
          (regionLinks hNf Λ) (fun _ _ ↦ C * κ ^ 2 * Real.exp (-(c₁ * κ)))
          (fun _ _ ↦ 2 * (C * κ ^ 2 * Real.exp (-(c₁ * κ)))) (C * κ ^ 2 * Real.exp (-(c₁ * κ)))
          (κ ^ 4 * (C * κ ^ 2 * Real.exp (-(c₁ * κ))))
          (κ ^ 4 * (2 * (C * κ ^ 2 * Real.exp (-(c₁ * κ))))) := by
  have h := traceNorm_matrixHom L
  set r₂ : ℝ := t / 40 with hr₂
  have hr0 : 0 < r₂ := by positivity
  set η : ℝ := r₂ / (40 * (‖reTraceCLM L.repDim‖ + 1)) with hη
  have hφ : 0 ≤ ‖reTraceCLM L.repDim‖ := norm_nonneg _
  have hη0 : 0 < η := by positivity
  have hflat : ‖reTraceCLM L.repDim‖ * (10 * η) ≤ r₂ / 4 := by
    have h1 : (‖reTraceCLM L.repDim‖ + 1) * (10 * η) = r₂ / 4 := by
      rw [hη]
      field_simp
      ring
    have h2 : 0 ≤ 10 * η := by positivity
    nlinarith
  have hχ := chargeShape_power h ht j
  obtain ⟨W, C, κ₀, hC, hκ₀, hm⟩ := exists_linkPairs_normFree h hχ ha₀ hc₀ hr0
    (by rw [hr₂]; linarith) hη0.le hflat
  refine ⟨η, 2 * W + 9, C, a₀ * r₂ / 8, κ₀, hη0, hC, by positivity, hκ₀, ?_⟩
  intro κ hκ Nc Nf _ _ hNf Λ r ε W_bg W_out hr hε hcard hbg
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  have hNs : ContDiff ℝ ∞ (normFree (Nf := Nf) Nc (a₀ * κ) (c₀ * κ) (powerCharge t j)
      (reTraceCLM L.repDim) (matrixHom L)) :=
    contDiff_normFree h.unitary.cont _ _ hχ.smooth _
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = C * κ ^ 2 * Real.exp (-(a₀ * r₂ / 8 * κ)) := ⟨_, rfl⟩
  have hε₁0 : 0 ≤ ε₁ := by
    rw [hε₁]
    positivity
  have hm' := hm κ hκ Nc Nf hNf
  rw [← hε₁] at hm' ⊢
  -- a field near the unit about the links of the region is clean about their blocks
  have hloc : ∀ u : Link4D Nf → carrierRange L,
      (∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ 2 * W + 9 →
        frobNorm ((u e).1.1 - 1) ≤ η) → ∀ e₀ ∈ regionLinks hNf Λ, ∀ z : Site4D Nc,
          siteInfDist (fineBlock4D hNf e₀.1) z ≤ W → LocallyFlat (matrixHom L) u η z :=
    fun u hu e₀ he₀ z hz ↦ locallyFlat_of_near fun e he ↦ by
      have q1 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf e₀.1 (dblSite4D (Nf := Nf) z)
      rw [fineBlock4D_dblSite4D] at q1
      have q2 := siteInfDist_triangle e₀.1 (dblSite4D (Nf := Nf) z) e.1
      rw [siteInfDist_symm (dblSite4D (Nf := Nf) z) e.1] at q2
      rw [ringNorm_eq_frobNorm]
      exact hu e₀ he₀ e (by omega)
  -- the second derivative with one direction at a link and one of the region
  have htwo : ∀ u : Link4D Nf → carrierRange L,
      (∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ 2 * W + 9 →
        frobNorm ((u e).1.1 - 1) ≤ η) → ∀ e₀ ∈ regionLinks hNf Λ,
        ∀ (a : 𝓜) (X : Link4D Nf → 𝓜), (∀ e, e ∉ regionLinks hNf Λ → X e = 0) →
          |rightDers [atLink e₀ a, X] (normFree Nc (a₀ * κ) (c₀ * κ) (powerCharge t j)
            (reTraceCLM L.repDim) (matrixHom L)) (carrierMatField L u)| ≤
              frobNorm a * ∑ e ∈ regionLinks hNf Λ, ε₁ * frobNorm (X e) := by
    intro u hu e₀ he₀ a X hX
    rw [rightDers_expand_second hNs (atLink e₀ a) hX, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he ↦ ?_)
    refine ((hm' u e₀ e (fun z hz ↦ hz.elim (hloc u hu e₀ he₀ z) (hloc u hu e he z)) a
      (X e)).2).trans (le_of_eq ?_)
    simp only [ringNorm_eq_frobNorm]
    ring
  have hchart : ∀ U ∈ chartMatFields L hNf Λ W_bg W_out r,
      ∃ u : Link4D Nf → carrierRange L, U = carrierMatField L u ∧
        ∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ 2 * W + 9 →
          frobNorm ((u e).1.1 - 1) ≤ η := by
    intro U hU
    obtain ⟨u, h1, h2⟩ := chartMatFields_near_unit L hNf Λ W_bg W_out hr
      (B := {e | ∃ e₀ ∈ regionLinks hNf Λ, siteInfDist e₀.1 e.1 ≤ 2 * W + 9})
      (fun e ⟨e₀, he₀, he⟩ ↦ hbg e₀ he₀ e he) hU
    exact ⟨u, h1, fun e₀ he₀ e he ↦ (h2 e ⟨e₀, he₀, he⟩).trans hε⟩
  have hone : carrierMatField L (fun _ : Link4D Nf ↦ (1 : carrierRange L)) = 1 := rfl
  have hunit : ∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ 2 * W + 9 →
      frobNorm (((fun _ : Link4D Nf ↦ (1 : carrierRange L)) e).1.1 - 1) ≤ η := fun e₀ _ e _ ↦ by
    change frobNorm ((1 : 𝓜) - 1) ≤ η
    rw [sub_self, ← ringNorm_eq_frobNorm, norm_zero]
    exact hη0.le
  have hsum : ∀ b : ℝ, 0 ≤ b → ∑ _e ∈ regionLinks hNf Λ, b ≤ κ ^ 4 * b := fun b hb ↦ by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hb
  exact
    { one := fun U hU e₀ he₀ a _ ↦ by
        obtain ⟨u, rfl, hu⟩ := hchart U hU
        have b := (hm' u e₀ e₀ (fun z hz ↦ hz.elim (hloc u hu e₀ he₀ z) (hloc u hu e₀ he₀ z))
          a a).1
        rw [ringNorm_eq_frobNorm] at b
        exact b
      two := fun e₀ he₀ a _ X _ hX ↦ by
        have b := htwo (fun _ ↦ 1) hunit e₀ he₀ a X hX
        rwa [hone] at b
      near := fun U hU e₀ he₀ a _ X _ hX ↦ by
        obtain ⟨u, rfl, hu⟩ := hchart U hU
        have b1 := htwo u hu e₀ he₀ a X hX
        have b2 := htwo (fun _ ↦ 1) hunit e₀ he₀ a X hX
        rw [hone] at b2
        refine (abs_sub _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
        rw [← mul_add, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun e _ ↦ by ring
      h_nonneg := fun _ _ _ _ ↦ hε₁0
      η_nonneg := fun _ _ _ _ ↦ mul_nonneg zero_le_two hε₁0
      h_row := fun _ _ ↦ hsum _ hε₁0
      h_col := fun _ _ ↦ hsum _ hε₁0
      η_row := fun _ _ ↦ hsum _ (mul_nonneg zero_le_two hε₁0)
      η_col := fun _ _ ↦ hsum _ (mul_nonneg zero_le_two hε₁0) }

/-- The bounds of the first two derivatives of a difference of two functions of matrix fields. -/
theorem nearUnitBounds_sub {J : Type*} [Fintype J] {d : ℕ}
    {F K : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ} (hF : ContDiff ℝ ∞ F) (hK : ContDiff ℝ ∞ K)
    {S : Set (J → Matrix (Fin d) (Fin d) ℂ)}
    {T : Submodule ℝ (J → Matrix (Fin d) (Fin d) ℂ)} {D₁ D₂ D₃ D₁' D₂' D₃' : ℝ}
    (h : NearUnitBounds F S T D₁ D₂ D₃) (h' : NearUnitBounds K S T D₁' D₂' D₃') :
    NearUnitBounds (fun U ↦ F U - K U) S T (D₁ + D₁') (D₂ + D₂') (D₃ + D₃') where
  one U hU Z hZ := by
    have e := congrFun (rightDers_sub_fun hF hK [Z]) U
    change rightDer Z (fun U ↦ F U - K U) U = rightDer Z F U - rightDer Z K U at e
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.one U hU Z hZ) (h'.one U hU Z hZ))
  two Y hY Y' hY' := by
    rw [congrFun (rightDers_sub_fun hF hK [Y, Y']) 1, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.two Y hY Y' hY') (h'.two Y hY Y' hY'))
  near U hU Y hY Y' hY' := by
    rw [congrFun (rightDers_sub_fun hF hK [Y, Y']) U, congrFun (rightDers_sub_fun hF hK [Y, Y']) 1,
      sub_sub_sub_comm, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.near U hU Y hY Y' hY') (h'.near U hU Y hY Y' hY'))

/-- A power of the sharpness against its exponential. -/
theorem exists_pow_mul_exp_le {c₁ b : ℝ} (hc₁ : 0 < c₁) (hb : 0 < b) (p : ℕ) :
    ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → κ ^ p * Real.exp (-(c₁ * κ)) ≤ b := by
  have hf : (0 : ℝ) < (p + 1).factorial := by exact_mod_cast Nat.factorial_pos (p + 1)
  refine ⟨max 1 ((p + 1).factorial / (c₁ ^ (p + 1) * b)), le_max_left _ _, fun κ hκ ↦ ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκ0 : 0 < κ := by linarith
  have h1 : ((p + 1).factorial : ℝ) ≤ κ * (c₁ ^ (p + 1) * b) :=
    (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hκ)
  have h2 := Real.pow_div_factorial_le_exp (c₁ * κ) (by positivity) (p + 1)
  rw [div_le_iff₀ hf, mul_pow] at h2
  have hE := Real.exp_pos (c₁ * κ)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE]
  have hc : 0 < c₁ ^ (p + 1) * κ := by positivity
  have h3 : c₁ ^ (p + 1) * κ * κ ^ p ≤ c₁ ^ (p + 1) * κ * (b * Real.exp (c₁ * κ)) := by
    calc c₁ ^ (p + 1) * κ * κ ^ p = c₁ ^ (p + 1) * κ ^ (p + 1) := by
          rw [pow_succ κ p]
          ring
      _ ≤ Real.exp (c₁ * κ) * (p + 1).factorial := h2
      _ ≤ Real.exp (c₁ * κ) * (κ * (c₁ ^ (p + 1) * b)) := mul_le_mul_of_nonneg_left h1 hE.le
      _ = c₁ ^ (p + 1) * κ * (b * Real.exp (c₁ * κ)) := by ring
  exact le_of_mul_le_mul_left h3 hc

end Modulus

section WithCost

open scoped Matrix Matrix.Norms.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **(8) `kernelAgainstStapled_shared`.** A kernel with the numbers of a link kernel against the
    stapled one, divided by a normaliser with small derivatives at the links of the region, has
    these numbers raised by the derivatives of the normaliser. -/
theorem kernelAgainstStapled_shared {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)} {a : ℝ}
    {k : Link4D Nc → (Link4D Nf → carrierRange L) → carrierRange L → ℝ} {V : Link4D Nc → G}
    {K H : (Link4D Nf → 𝓜) → ℝ} {S : Set (Link4D Nf → 𝓜)} {D₁ D₂ D₃ q E D₁' D₂' D₃' : ℝ}
    (hK : KernelAgainstStapled L hNf Λ a k V K S D₁ D₂ D₃ q E) (hH : ContDiff ℝ ∞ H)
    (hb : NearUnitBounds H S (regionDirs L hNf Λ) D₁' D₂' D₃') :
    KernelAgainstStapled L hNf Λ a (sharedKernel k fun U ↦ H (carrierMatField L U)) V
      (fun U ↦ K U - H U) S (D₁ + D₁') (D₂ + D₂') (D₃ + D₃') q (E + D₂') where
  smooth := hK.smooth.sub hH
  eq U := by
    rw [kerOf_sharedKernel, hK.eq U, neg_sub, sub_eq_add_neg, add_comm, Real.exp_add]
    ring
  near := nearUnitBounds_sub hK.smooth hH hK.near hb
  form Y hY := by
    have h1 := hK.form Y hY
    have h2 := (abs_le.1 (hb.two Y hY Y hY)).2
    rw [fieldRoot_mul_self] at h2
    rw [congrFun (rightDers_sub_fun hK.smooth hH [Y, Y]) 1, add_mul]
    linarith

/-- **(8) `facFine_costFactor_eq`.** The fine weight that the step with the cost takes is the
    weight over the normaliser: `W` times `exp (normFree)`. -/
theorem facFine_costFactor_eq [P : PathAverage] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (a lam : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (W : (Link4D Nf → carrierRange L) → ℝ) :
    facFine (carrierRange L) (avgFactor (reTraceCLM L.repDim) (matrixHom L)
        (pathMean (Nc := Nc) a)) (costFactor (reTraceCLM L.repDim) (matrixHom L) lam χ) W =
      fun U ↦ W U * Real.exp (normFree Nc a lam χ (reTraceCLM L.repDim) (matrixHom L)
        (carrierMatField L U)) := by
  funext U
  unfold facFine
  rw [facMass_eq_exp (unitaryHom_matrixHom L) a lam hχ, Real.exp_neg, div_inv_eq_mul]
  rfl

/-- **(8) THE STATEMENT: THE CHART MODULUS OF THE WEIGHT OF A LEVEL FOR A STEP WITH AN EXPLICIT
    COST OF ITS ROUGH PLAQUETTES.** It is `ChartModulusOfLevelWeightsWithAnyKernel` with the
    normaliser of the cost in the fine weight: the fine weight of the step is `W` over the
    normaliser `exp (- normFree)`, with the sharpness `a₀ κ`, the cost `c₀ κ` and the charge
    `powerCharge t j`. The errors of the kernel are at most half of what they may be without the
    cost, and the background is near the unit about the region up to a width `R` above a number
    `R₀` that reads neither the sharpness nor the box. The modulus `(α / 17408) κ` is the same. -/
def ChartModulusOfLevelWeightsWithCost [P : PathAverage] (a₀ c₀ t : ℝ) (j : ℕ) : Prop :=
  ∀ {α c q C₂ C₃ m S r₀ : ℝ}, 0 < α → 746560 * α + q ≤ c → 0 ≤ C₂ → 0 ≤ C₃ → 0 ≤ m → 0 ≤ S →
    0 < r₀ →
    ∃ (ε κ₀ : ℝ) (R₀ : ℕ), 0 < ε ∧ 1 ≤ κ₀ ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {R : ℕ} {κ r : ℝ}
        {w : Link4D Nf → Link4D Nf → ℝ} (F : (Link4D Nf → 𝓜) → ℝ)
        (W : (Link4D Nf → carrierRange L) → ℝ)
        (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G)
        (k : Link4D Nc → (Link4D Nf → carrierRange L) → carrierRange L → ℝ)
        (K : (Link4D Nf → 𝓜) → ℝ) {D₁ D₂ D₃ E : ℝ},
        κ₀ ≤ κ → R₀ ≤ R → (∀ e e', 0 ≤ w e e') → (∀ e, ∑ e', w e e' ≤ S) →
        (∀ e', ∑ e, w e e' ≤ S) →
        LevelBounds F (carrierSet L) 𝔤 w R r₀ (κ * C₂) (κ * C₃) (m * κ ^ 2) (m * κ ^ 3)
          (κ ^ 28)⁻¹ (κ * c) →
        (∀ U, W U = Real.exp (-F (carrierMatField L U))) →
        ((regionLinks hNf Λ).card : ℝ) ≤ κ ^ 4 →
        (∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ R + R → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ε) →
        (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ε) →
        (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤ 2 * ε) →
        AlignedOnActive L hNf Λ W_bg W_out ε V →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ε) →
        0 ≤ r → 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ ε →
        KernelAgainstStapled L hNf Λ (α * κ) k V K (chartMatFields L hNf Λ W_bg W_out r)
          D₁ D₂ D₃ (q * κ) E →
        0 ≤ D₁ → 0 ≤ D₂ → 0 ≤ D₃ →
        (D₃ + 10 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) * D₂ + 4 * D₁ + E) / 2 ≤
          α / 69632 * κ →
        MidConvexOn (regBlockFibreDim L hNf Λ) (-r) r
          (stepChartPot L hNf Λ 0 (heldWeight k (fun U ↦ W U * Real.exp
            (normFree Nc (a₀ * κ) (c₀ * κ) (powerCharge t j) (reTraceCLM L.repDim) (matrixHom L)
              (carrierMatField L U))) fun ℓ ↦ carrierOnto L (V ℓ)) W_bg W_out V)
          (α / 17408 * κ)

/-- **(8) `chartModulus_with_cost`: THE CHART MODULUS PASSES TO THE STEP WITH THE COST** for every
    group for which it holds without a cost, every average over weighted paths, every coefficient
    `c₀` of the cost and every power `j` of its charge: the normaliser takes from the modulus a
    number that is exponentially small in the sharpness. -/
theorem chartModulus_with_cost [P : PathAverage] (hCM : ChartModulusOfLevelWeightsWithAnyKernel L)
    {a₀ c₀ t : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀) (ht : 0 < t) (j : ℕ) :
    ChartModulusOfLevelWeightsWithCost L a₀ c₀ t j := by
  intro α c q C₂ C₃ m S r₀ hα hαc hC₂ hC₃ hm hS hr₀
  obtain ⟨ε₂, κ₂, hε₂, hκ₂, hcm⟩ := hCM hα hαc hC₂ hC₃ hm hS hr₀
  obtain ⟨r₁, R₀, C, c₁, κ₁, hr₁, hC, hc₁, hκ₁, hn⟩ := exists_linkBounds_normFree L ha₀ hc₀ ht j
  obtain ⟨κ₃, hκ₃, hpow⟩ := exists_pow_mul_exp_le hc₁
    (b := α / 69632 / (9 * C)) (by positivity) 6
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ε₂ (r₁ / 2)) 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min hε₂ (by linarith)) one_pos
  have hε2 : ε ≤ ε₂ := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r₁ / 2 := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact min_le_right _ _
  refine ⟨ε, max κ₂ (max κ₁ κ₃), R₀, hε0, hκ₂.trans (le_max_left _ _), ?_⟩
  intro Nc Nf _ _ hNf Λ R κ r w F W W_bg W_out V k K D₁ D₂ D₃ E hκ hR hw hSr hSc hL hW hcard hbg
    hcol hplaq hal hV hr hrε hK hD₁ hD₂ hD₃ hnum
  have hκa : κ₂ ≤ κ := (le_max_left _ _).trans hκ
  have hκb : κ₁ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκc : κ₃ ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hκ1 : 1 ≤ κ := hκ₂.trans hκa
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  have hlb := hn κ hκb hNf Λ W_bg W_out hr (by linarith) hcard
    fun e₀ he₀ e he ↦ hbg e₀ he₀ e (by omega)
  have hHs : ContDiff ℝ ∞ (normFree (Nf := Nf) Nc (a₀ * κ) (c₀ * κ) (powerCharge t j)
      (reTraceCLM L.repDim) (matrixHom L)) :=
    contDiff_normFree (unitaryHom_matrixHom L).cont _ _
      (chargeShape_power (traceNorm_matrixHom L) ht j).smooth _
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = C * κ ^ 2 * Real.exp (-(c₁ * κ)) := ⟨_, rfl⟩
  have hε₁0 : 0 ≤ ε₁ := by
    rw [hε₁]
    positivity
  rw [← hε₁] at hlb
  have hκ4 : 1 ≤ κ ^ 4 := one_le_pow₀ hκ1
  obtain ⟨B, hB⟩ : ∃ B, B = κ ^ 4 * ε₁ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have hεB : ε₁ ≤ B := by
    rw [hB]
    exact le_mul_of_one_le_left hε₁0 hκ4
  have hBs : 9 * B ≤ α / 69632 * κ := by
    have q1 := mul_le_mul_of_nonneg_left (hpow κ hκc) (by positivity : 0 ≤ 9 * C)
    rw [mul_div_cancel₀ _ (by positivity : 9 * C ≠ 0)] at q1
    have q2 : 9 * B = 9 * C * (κ ^ 6 * Real.exp (-(c₁ * κ))) := by
      rw [hB, hε₁]
      ring
    rw [q2]
    exact q1.trans (le_mul_of_one_le_right (by positivity) hκ1)
  have e2 : κ ^ 4 * (2 * ε₁) = 2 * B := by
    rw [hB]
    ring
  rw [← hB, e2] at hlb
  have hnb := nearUnitBounds_regionDirs L hNf Λ hHs hlb hB0 (by linarith) hε₁0
  have hK' := kernelAgainstStapled_shared L hK hHs hnb
  have key := hcm hNf Λ F W W_bg W_out V
    (sharedKernel k fun U ↦ normFree Nc (a₀ * κ) (c₀ * κ) (powerCharge t j) (reTraceCLM L.repDim)
      (matrixHom L) (carrierMatField L U)) _ hκa hw hSr hSc hL hW hcard
    (fun e₀ he₀ e he ↦ (hbg e₀ he₀ e he).trans hε2) (fun e he ↦ (hcol e he).trans hε2)
    (fun p hp ↦ (hplaq p hp).trans (by linarith))
    (fun ℓ hℓ o ho σ ↦ (hal ℓ hℓ o ho σ).trans (by linarith))
    (fun ℓ hℓ ↦ (hV ℓ hℓ).trans hε2) hr (hrε.trans hε2) hK' (add_nonneg hD₁ hε₁0)
    (add_nonneg hD₂ hB0) (add_nonneg hD₃ (by linarith)) ?_
  · rwa [heldWeight_sharedKernel] at key
  · obtain ⟨s, hs⟩ : ∃ s, s = 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := ⟨_, rfl⟩
    rw [← hs] at hnum hrε ⊢
    have h1 : s * B ≤ 1 * B := mul_le_mul_of_nonneg_right (hrε.trans hε1) hB0
    have h2 : 10 * s * (D₂ + B) = 10 * s * D₂ + 10 * (s * B) := by ring
    rw [h2]
    linarith

/-- **(8) `su2_chartModulus_with_cost`: FOR SU(2).** -/
theorem su2_chartModulus_with_cost [P : PathAverage] {a₀ c₀ t : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀)
    (ht : 0 < t) (j : ℕ) :
    ChartModulusOfLevelWeightsWithCost su2IsCompactConnectedSimpleLieGroup a₀ c₀ t j :=
  chartModulus_with_cost su2IsCompactConnectedSimpleLieGroup
    su2_chartModulusOfLevelWeightsWithAnyKernel ha₀ hc₀ ht j

end WithCost

end

end Aperanton.NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D
