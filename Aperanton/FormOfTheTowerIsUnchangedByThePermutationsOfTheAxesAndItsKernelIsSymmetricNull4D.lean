/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
import Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
/-!
# The form of the tower is unchanged by the permutations of the axes: a symmetric null kernel

Namespace
`Aperanton.FormOfTheTowerIsUnchangedByThePermutationsOfTheAxesAndItsKernelIsSymmetricNull4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`blockSchurStepForm4D`, `iterBlockSchurForm4D` (root 872): the form of a block step, the infimum
over the fine fields of a multiple of the square distance of the stapled average plus the fine
form, and the form of `J` such steps; `stapAvg` (root 2477), `coarseCurlForm` (root 2466),
`linkNormSq` (root 2417); `iterBlockSchurForm4D_shiftField` (root 2545): the shifts of the
lattice; `blockSchurStepForm4D_stapAvg_add_le` (root 2499); `towerKernel` (root 2786): the kernel
of the form of `J` steps; `SymNullKernel`, `margCurl`, `margAniso`, `kerForm` (root 2782): a
symmetric kernel of the links that vanishes on the gradients and is unchanged by the shifts and
by the permutations of the axes, with its two marginal numbers.

## What it proves

1. `axesSite`, `axesLink`, `axesField`: THE PERMUTATIONS OF THE AXES OF A CUBIC TORUS on its sites,
   its links and its link fields. `linStapledPath_axesField`: a path of a coarse link in the
   permuted fine field is a path of the permuted coarse link in the field, its offsets and the
   order of its steps moved by the permutation. `stapAvg_axesField`: THE STAPLED AVERAGE OF A
   FIELD WITH THE AXES PERMUTED IS THE STAPLED AVERAGE WITH THE AXES PERMUTED.
2. `coarseCurlForm_axesField`, `linkNormSq_axesField`: the curl form and the square norm are
   unchanged. `blockSchurStepForm4D_axesField`: THE FORM OF A BLOCK STEP IS UNCHANGED, for a
   nonnegative fine form unchanged by the gradients and by the permutations.
   `iterBlockSchurForm4D_axesField`: THE FORM OF `J` BLOCK STEPS IS UNCHANGED at every depth.
3. `towerKernel_move`, `symNullKernel_towerKernel`: THE KERNEL OF THE FORM OF `J` BLOCK STEPS ON A
   CUBIC TORUS IS A SYMMETRIC NULL KERNEL, at every depth and at every sequence of positive
   sharpnesses.
4. `symNullKernel_combo`, `margCurl_combo`, `margAniso_combo`: a linear combination of two symmetric
   null kernels is one, and its two marginal numbers are the combinations of theirs.

## The row

Root 2782 reads the form of a level along the lifts of two coarse links from the five properties
of its kernel that `SymNullKernel` names; root 2545 has the shifts of the form of `J` steps. Here
the permutations of the axes are added at every depth, so the kernel of the classical tower has
the five properties, and so has its difference from the kernel of any level that has them.

## The constants at the values the hypotheses force

The statements are identities: they carry no constant. The sharpnesses are positive numbers, one
for each level, and the depth is any natural number.

## The controls

`J = 0`: the form is the curl form and `coarseCurlForm_axesField` is the statement. The identity
permutation leaves every field as it stands. The combination with the numbers `1` and `0` gives
back the first kernel.

## The field it works towards

The member `form` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
sections 24.80 and 24.83): the second derivative of a level at the unit field is a multiple of the
form of the tower plus an error whose kernel has the five properties, so that root 2782 brings the
error back smaller at the next level. With it the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727), for the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`site_congr`; `axesSite`; `axesSite_apply`; `axesLink`; `axesField`; `axesField_at`;
`axesField_symm`; `axesSite_shift`; `axesSite_condStep`; `linCondStep_axesField`;
`linFwdTrans_axesField`; `linLongTwoStep_axesField`; `linStapledPath_axesField`;
`stapAvg_axesField`; `coarseCurlForm_axesField`; `linkNormSq_axesField`;
`blockSchurStepForm4D_axesField_le`; `blockSchurStepForm4D_axesField`;
`iterBlockSchurForm4D_axesField`; `towerKernel_move`; `symNullKernel_towerKernel`;
`stiffTensor_combo`; `symNullKernel_combo`; `margCurl_combo`; `margAniso_combo`.

## The domain of the statements

Every cubic torus of four dimensions whose side doubles from level to level; link fields with
values in a real inner product space, real values for the kernel; every depth; every sequence of
positive sharpnesses; every permutation of the four axes.
-/

set_option autoImplicit false

namespace Aperanton.FormOfTheTowerIsUnchangedByThePermutationsOfTheAxesAndItsKernelIsSymmetricNull4D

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

open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (blockSchurStepForm4D_stapAvg_add_le iterBlockSchurForm4D_succ_eq linkNormSq_smul)
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D (polarOf)
open Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
  (iterBlockSchurForm4D_shiftField)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
  (kerForm SymNullKernel margCurl margAniso)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (crossKernel)
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D (stiffTensor)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord)

/-! ## Section 1. The permutations of the axes on the link fields of a cubic torus -/

section Axes

variable {E : Type*} {m : ℕ}

/-- The coordinates of a site of a cubic torus at two equal directions. -/
theorem site_congr (x : Site4D (cube4 m)) {a b : Fin 4} (h : a = b) :
    (x a : ZMod m) = (x b : ZMod m) := by
  subst h
  rfl

/-- The sites of a cubic torus with the axes permuted: the coordinate `a` of the new site is the
    coordinate `π a` of the old one. -/
def axesSite (π : Equiv.Perm (Fin 4)) : Site4D (cube4 m) ≃ Site4D (cube4 m) where
  toFun x := fun a ↦ x (π a)
  invFun x := fun a ↦ x (π.symm a)
  left_inv x := funext fun a ↦ site_congr x (π.apply_symm_apply a)
  right_inv x := funext fun a ↦ site_congr x (π.symm_apply_apply a)

theorem axesSite_apply (π : Equiv.Perm (Fin 4)) (x : Site4D (cube4 m)) (a : Fin 4) :
    axesSite π x a = x (π a) := rfl

/-- The links of a cubic torus with the axes permuted. -/
def axesLink (π : Equiv.Perm (Fin 4)) : Link4D (cube4 m) ≃ Link4D (cube4 m) :=
  (axesSite π).prodCongr π.symm

/-- **A link field with the axes permuted.** -/
def axesField (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 m) → E) : Link4D (cube4 m) → E :=
  fun e ↦ A (axesLink π e)

/-- The field with the axes permuted at the link of the direction `π a` from `x` is the field at the
    link of the direction `a` from the permuted site. -/
theorem axesField_at (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 m) → E) (x : Site4D (cube4 m))
    (a : Fin 4) : axesField π A (x, π a) = A (axesSite π x, a) :=
  congrArg (fun b : Fin 4 ↦ A (axesSite π x, b)) (π.symm_apply_apply a)

/-- The permutation `π⁻¹` undoes the permutation `π`. -/
theorem axesField_symm (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 m) → E) :
    axesField π.symm (axesField π A) = A := by
  funext e
  obtain ⟨x, μ⟩ := e
  refine congrArg A (Prod.ext (funext fun a ↦ ?_) ?_)
  · exact site_congr x (π.symm_apply_apply a)
  · exact π.symm_apply_apply μ

/-- A step in the direction `π a` is a step of the permuted site in the direction `a`. -/
theorem axesSite_shift (π : Equiv.Perm (Fin 4)) (y : Site4D (cube4 m)) (a : Fin 4) :
    axesSite π (shiftSite4D y (π a)) = shiftSite4D (axesSite π y) a := by
  funext κ
  rw [axesSite_apply]
  unfold shiftSite4D
  by_cases h : κ = a
  · subst h
    rw [Function.update_self, Function.update_self]
    rfl
  · have h' : π κ ≠ π a := fun e ↦ h (π.injective e)
    rw [Function.update_of_ne h', Function.update_of_ne h, axesSite_apply]

theorem axesSite_condStep (π : Equiv.Perm (Fin 4)) (y : Site4D (cube4 m)) (a : Fin 4) (b : Bool) :
    axesSite π (condStepSite y (π a) b) = condStepSite (axesSite π y) a b := by
  cases b
  · rfl
  · exact axesSite_shift π y a

theorem linCondStep_axesField [Zero E] (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 m) → E)
    (y : Site4D (cube4 m)) (a : Fin 4) (b : Bool) :
    linCondStep (axesField π A) y (π a) b = linCondStep A (axesSite π y) a b := by
  cases b
  · rfl
  · exact axesField_at π A y a

/-- The path of the offsets `η` in the order `π σ` in the permuted field is the path of the offsets
    `η ∘ π` in the order `σ` in the field, from the permuted site. -/
theorem linFwdTrans_axesField [AddCommGroup E] (π : Equiv.Perm (Fin 4))
    (A : Link4D (cube4 m) → E) (z : Site4D (cube4 m)) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (axesField π A) z η (π * σ) =
      linFwdTrans A (axesSite π z) (fun κ ↦ η (π κ)) σ := by
  unfold linFwdTrans
  simp only [Equiv.Perm.mul_apply, linCondStep_axesField, axesSite_condStep]

theorem linLongTwoStep_axesField [Add E] (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 m) → E)
    (z : Site4D (cube4 m)) (a : Fin 4) :
    linLongTwoStep (axesField π A) z (π a) = linLongTwoStep A (axesSite π z) a := by
  unfold linLongTwoStep
  rw [axesField_at, axesField_at, axesSite_shift]

/-- A path of the coarse link of the direction `π a` in the permuted fine field is the path of the
    coarse link of the direction `a` from the permuted site in the field. -/
theorem linStapledPath_axesField [AddCommGroup E] {Lf : ℕ} (π : Equiv.Perm (Fin 4))
    (A : Link4D (cube4 Lf) → E) (x : Site4D (cube4 m)) (a : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linStapledPath (Nc := cube4 m) (axesField π A) (x, π a) η (π * σ) =
      linStapledPath (Nc := cube4 m) A (axesSite π x, a) (fun κ ↦ η (π κ)) σ := by
  have h1 : axesSite π (dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) x) =
      dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) (axesSite π x) := rfl
  have h2 : axesSite π (blockSite4D (Nc := cube4 m) (Nf := cube4 Lf) x η) =
      blockSite4D (Nc := cube4 m) (Nf := cube4 Lf) (axesSite π x) (fun κ ↦ η (π κ)) := rfl
  have h3 : axesSite π (dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) (shiftSite4D x (π a))) =
      dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) (shiftSite4D (axesSite π x) a) := by
    rw [← axesSite_shift]
    rfl
  change linFwdTrans (axesField π A) (dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) x) η (π * σ) +
      linLongTwoStep (axesField π A) (blockSite4D (Nc := cube4 m) (Nf := cube4 Lf) x η) (π a) -
      linFwdTrans (axesField π A)
        (dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) (shiftSite4D x (π a))) η (π * σ) =
    linFwdTrans A (dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) (axesSite π x))
        (fun κ ↦ η (π κ)) σ +
      linLongTwoStep A
        (blockSite4D (Nc := cube4 m) (Nf := cube4 Lf) (axesSite π x) fun κ ↦ η (π κ)) a -
      linFwdTrans A (dblSite4D (Nc := cube4 m) (Nf := cube4 Lf) (shiftSite4D (axesSite π x) a))
        (fun κ ↦ η (π κ)) σ
  rw [linFwdTrans_axesField, linLongTwoStep_axesField, linFwdTrans_axesField, h1, h2, h3]

/-- **THE STAPLED AVERAGE OF A FIELD WITH THE AXES PERMUTED IS THE STAPLED AVERAGE WITH THE AXES
    PERMUTED.** -/
theorem stapAvg_axesField [AddCommGroup E] [Module ℝ E] {Lf : ℕ} (π : Equiv.Perm (Fin 4))
    (A : Link4D (cube4 Lf) → E) :
    stapAvg (Nc := cube4 m) (axesField π A) = axesField π (stapAvg (Nc := cube4 m) A) := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨a, rfl⟩ := π.surjective μ
  rw [axesField_at]
  change linStapledAvg (Nc := cube4 m) (axesField π A) (x, π a) =
    linStapledAvg (Nc := cube4 m) A (axesSite π x, a)
  unfold linStapledAvg
  refine congrArg (fun S : E ↦ (1 / 192 : ℝ) • S) ?_
  refine Finset.sum_nbij' (fun η κ ↦ η (π κ)) (fun η' κ ↦ η' (π.symm κ)) ?_ ?_ ?_ ?_ ?_
  · intro η hη
    simp only [faceOffsets4D, Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
    exact hη
  · intro η' hη'
    simp only [faceOffsets4D, Finset.mem_filter, Finset.mem_univ, true_and] at hη' ⊢
    exact (congrArg η' (π.symm_apply_apply a)).trans hη'
  · intro η _
    funext κ
    exact congrArg η (π.apply_symm_apply κ)
  · intro η' _
    funext κ
    exact congrArg η' (π.symm_apply_apply κ)
  · intro η _
    exact (Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ ↦
      (linStapledPath_axesField π A x a η σ).symm).symm

end Axes

/-! ## Section 2. The curl form and the norm of a field with the axes permuted -/

section Norms

variable {E : Type*} [NormedAddCommGroup E] {m : ℕ} [NeZero m]

theorem coarseCurlForm_axesField (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 m) → E) :
    coarseCurlForm (axesField π A) = coarseCurlForm A := by
  unfold coarseCurlForm
  refine Fintype.sum_equiv ((axesSite π).prodCongr (permPlane4D π.symm)) _ _ fun P ↦ ?_
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := P
  obtain ⟨a, rfl⟩ := π.surjective μ
  obtain ⟨b, rfl⟩ := π.surjective ν
  have e1 : linPlaqCurl (axesField π A) (x, ⟨(π a, π b), hμν⟩) =
      A (axesSite π x, a) + A (shiftSite4D (axesSite π x) a, b) -
        A (shiftSite4D (axesSite π x) b, a) - A (axesSite π x, b) := by
    change axesField π A (x, π a) + axesField π A (shiftSite4D x (π a), π b) -
      axesField π A (shiftSite4D x (π b), π a) - axesField π A (x, π b) = _
    rw [axesField_at, axesField_at, axesField_at, axesField_at, axesSite_shift, axesSite_shift]
  rw [e1]
  change _ = ‖linPlaqCurl A (axesSite π x, permPlane4D π.symm ⟨(π a, π b), hμν⟩)‖ ^ 2
  by_cases h : a < b
  · have e2 : permPlane4D π.symm ⟨(π a, π b), hμν⟩ = ⟨(a, b), h⟩ := by
      simp [permPlane4D, h]
    rw [e2]
    rfl
  · have hba : b < a :=
      lt_of_le_of_ne (not_lt.mp h) fun e ↦ (ne_of_lt hμν) (congrArg π e.symm)
    have e2 : permPlane4D π.symm ⟨(π a, π b), hμν⟩ = ⟨(b, a), hba⟩ := by
      simp [permPlane4D, h]
    have e3 : linPlaqCurl A (axesSite π x, ⟨(b, a), hba⟩) =
        -(A (axesSite π x, a) + A (shiftSite4D (axesSite π x) a, b) -
          A (shiftSite4D (axesSite π x) b, a) - A (axesSite π x, b)) := by
      change A (axesSite π x, b) + A (shiftSite4D (axesSite π x) b, a) -
        A (shiftSite4D (axesSite π x) a, b) - A (axesSite π x, a) = _
      abel
    rw [e2, e3, norm_neg]

theorem linkNormSq_axesField (π : Equiv.Perm (Fin 4)) (Y : Link4D (cube4 m) → E) :
    linkNormSq (axesField π Y) = linkNormSq Y := by
  unfold linkNormSq
  exact Fintype.sum_equiv (axesLink π) _ _ fun _ ↦ rfl

end Norms

/-! ## Section 3. The form of a block step and of `J` block steps -/

section Forms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The form of a block step at a field with the axes permuted is at most the form at the field: the
    fine field of the infimum with the axes permuted is a field of the comparison of root 2499. -/
theorem blockSchurStepForm4D_axesField_le {Lc Lf : ℕ} [NeZero Lc] [NeZero Lf]
    (hNf : ∀ μ : Fin 4, cube4 Lf μ = 2 * cube4 Lc μ) {a : ℝ} (ha : 0 < a)
    {q : (Link4D (cube4 Lf) → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_gauge : ∀ (A : Link4D (cube4 Lf) → E) (φ : Site4D (cube4 Lf) → E),
      q (A + latticeGrad4D φ) = q A)
    (hq_axes : ∀ (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 Lf) → E), q (axesField π A) = q A)
    (π : Equiv.Perm (Fin 4)) (Y : Link4D (cube4 Lc) → E) :
    blockSchurStepForm4D hNf a q (axesField π Y) ≤ blockSchurStepForm4D hNf a q Y := by
  have ha0 : a ≠ 0 := ha.ne'
  change blockSchurStepForm4D hNf a q (axesField π Y) ≤
    ⨅ X : NonTreeLink4D (cube4 Lc) (cube4 Lf) → E, q (extendTreeZero X) +
      a * ∑ ℓ : Link4D (cube4 Lc),
        ‖linStapledAvg (Nc := cube4 Lc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2
  refine le_ciInf fun X ↦ ?_
  have hfield : stapAvg (Nc := cube4 Lc) (axesField π (extendTreeZero X)) +
      a⁻¹ • (a • axesField π (Y - stapAvg (Nc := cube4 Lc) (extendTreeZero X))) =
        axesField π Y := by
    rw [smul_smul, inv_mul_cancel₀ ha0, one_smul, stapAvg_axesField π (extendTreeZero X)]
    funext ℓ
    change stapAvg (Nc := cube4 Lc) (extendTreeZero X) (axesLink π ℓ) +
      (Y (axesLink π ℓ) - stapAvg (Nc := cube4 Lc) (extendTreeZero X) (axesLink π ℓ)) =
        Y (axesLink π ℓ)
    abel
  have hsum : linkNormSq (Y - stapAvg (Nc := cube4 Lc) (extendTreeZero X)) =
      ∑ ℓ : Link4D (cube4 Lc),
        ‖linStapledAvg (Nc := cube4 Lc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 := by
    unfold linkNormSq
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change ‖Y ℓ - linStapledAvg (Nc := cube4 Lc) (extendTreeZero X) ℓ‖ ^ 2 = _
    rw [norm_sub_rev]
  have h1 := blockSchurStepForm4D_stapAvg_add_le hNf ha hq_nn hq_gauge
    (a • axesField π (Y - stapAvg (Nc := cube4 Lc) (extendTreeZero X)))
    (axesField π (extendTreeZero X))
  rw [hfield, hq_axes, linkNormSq_smul, linkNormSq_axesField, hsum, pow_two a, mul_assoc,
    mul_div_assoc, mul_div_cancel_left₀ _ ha0] at h1
  exact h1

/-- **THE FORM OF A BLOCK STEP IS UNCHANGED BY THE PERMUTATIONS OF THE AXES** of the coarse cube,
    for a nonnegative fine form unchanged by the gradients and by the permutations of the axes of
    the fine cube. -/
theorem blockSchurStepForm4D_axesField {Lc Lf : ℕ} [NeZero Lc] [NeZero Lf]
    (hNf : ∀ μ : Fin 4, cube4 Lf μ = 2 * cube4 Lc μ) {a : ℝ} (ha : 0 < a)
    {q : (Link4D (cube4 Lf) → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_gauge : ∀ (A : Link4D (cube4 Lf) → E) (φ : Site4D (cube4 Lf) → E),
      q (A + latticeGrad4D φ) = q A)
    (hq_axes : ∀ (π : Equiv.Perm (Fin 4)) (A : Link4D (cube4 Lf) → E), q (axesField π A) = q A)
    (π : Equiv.Perm (Fin 4)) (Y : Link4D (cube4 Lc) → E) :
    blockSchurStepForm4D hNf a q (axesField π Y) = blockSchurStepForm4D hNf a q Y := by
  refine le_antisymm (blockSchurStepForm4D_axesField_le hNf ha hq_nn hq_gauge hq_axes π Y) ?_
  have h := blockSchurStepForm4D_axesField_le hNf ha hq_nn hq_gauge hq_axes π.symm (axesField π Y)
  rwa [axesField_symm] at h

/-- **THE FORM OF `J` BLOCK STEPS ON A CUBIC TORUS IS UNCHANGED BY THE PERMUTATIONS OF THE AXES**,
    at every depth, for positive sharpnesses. -/
theorem iterBlockSchurForm4D_axesField {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J m : ℕ) [NeZero m] (π : Equiv.Perm (Fin 4)) (Y : Link4D (cube4 m) → E),
      iterBlockSchurForm4D E aSeq J (cube4 m) (axesField π Y) =
        iterBlockSchurForm4D E aSeq J (cube4 m) Y := by
  intro J
  induction J with
  | zero =>
    intro m _ π Y
    exact coarseCurlForm_axesField π Y
  | succ J ih =>
    intro m _ π Y
    have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
    have hfine := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E)
      (fun k ↦ (ha k).le) J (cube4 (2 * m))
    have e : iterBlockSchurForm4D E aSeq (J + 1) (cube4 m) =
        blockSchurStepForm4D (Nc := cube4 m) (Nf := cube4 (2 * m)) (fun _ ↦ rfl) (aSeq J)
          (iterBlockSchurForm4D E aSeq J (cube4 (2 * m))) :=
      iterBlockSchurForm4D_succ_eq (E := E) aSeq J (cube4 m)
    rw [e]
    exact blockSchurStepForm4D_axesField (fun _ ↦ rfl) (ha J) hfine.2.1 hfine.2.2.2.1
      (fun π' A ↦ ih (2 * m) π' A) π Y

end Forms

/-! ## Section 4. The kernel of the form of `J` block steps -/

section Kernel

/-- A bijection of the links that leaves the form unchanged leaves its kernel unchanged. -/
theorem towerKernel_move {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {aSeq : ℕ → ℝ} {J : ℕ}
    (σ : Link4D N ≃ Link4D N)
    (h : ∀ Y : Link4D N → ℝ, iterBlockSchurForm4D ℝ aSeq J N (fun e ↦ Y (σ e)) =
      iterBlockSchurForm4D ℝ aSeq J N Y) (l l' : Link4D N) :
    towerKernel aSeq J N (σ l) (σ l') = towerKernel aSeq J N l l' := by
  have hs : ∀ i k : Link4D N, (Pi.single (σ i) (1 : ℝ) : Link4D N → ℝ) (σ k) =
      (Pi.single i (1 : ℝ) : Link4D N → ℝ) k := fun i k ↦ by
    by_cases hk : k = i
    · rw [hk, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne fun h' ↦ hk (σ.injective h')]
  have e1 : (fun e ↦ (Pi.single (σ l) (1 : ℝ) + Pi.single (σ l') (1 : ℝ) : Link4D N → ℝ)
      (σ e)) = (Pi.single l (1 : ℝ) : Link4D N → ℝ) + Pi.single l' (1 : ℝ) := funext fun e ↦ by
    rw [Pi.add_apply, Pi.add_apply, hs, hs]
  have e2 : (fun e ↦ (Pi.single (σ l) (1 : ℝ) - Pi.single (σ l') (1 : ℝ) : Link4D N → ℝ)
      (σ e)) = (Pi.single l (1 : ℝ) : Link4D N → ℝ) - Pi.single l' (1 : ℝ) := funext fun e ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, hs, hs]
  have h1 := h ((Pi.single (σ l) (1 : ℝ) : Link4D N → ℝ) + Pi.single (σ l') (1 : ℝ))
  have h2 := h ((Pi.single (σ l) (1 : ℝ) : Link4D N → ℝ) - Pi.single (σ l') (1 : ℝ))
  rw [e1] at h1
  rw [e2] at h2
  unfold towerKernel polarOf
  rw [← h1, ← h2]

/-- **THE KERNEL OF THE FORM OF `J` BLOCK STEPS ON A CUBIC TORUS IS A SYMMETRIC NULL KERNEL**, at
    every depth, for positive sharpnesses: it vanishes on the gradients, it is symmetric, and it is
    unchanged by the shifts and by the permutations of the axes. -/
theorem symNullKernel_towerKernel {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J m : ℕ) [NeZero m] :
    SymNullKernel (towerKernel aSeq J (cube4 m)) := by
  have hform := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
    (fun k ↦ (ha k).le) J (cube4 m)
  have hp : ∀ (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (z : Site4D (cube4 m)),
      crossKernel (towerKernel aSeq J (cube4 m)) (π μ) (π ν) z =
        crossKernel (towerKernel aSeq J (cube4 m)) μ ν (axesSite π z) := by
    intro π μ ν z
    have h := towerKernel_move (axesLink π) (fun Y ↦ iterBlockSchurForm4D_axesField ha J m π Y)
      ((0 : Site4D (cube4 m)), π μ) (z, π ν)
    have e0 : axesLink π ((0 : Site4D (cube4 m)), π μ) = ((0 : Site4D (cube4 m)), μ) :=
      Prod.ext rfl (π.symm_apply_apply μ)
    have e1 : axesLink π (z, π ν) = (axesSite π z, ν) := Prod.ext rfl (π.symm_apply_apply ν)
    rw [e0, e1] at h
    exact h.symm
  refine ⟨fun φ e' ↦ ?_, towerKernel_symm ha J (cube4 m), fun z x y μ ν ↦ ?_,
    fun π μ ν α γ ↦ ?_, fun π μ ν α ↦ ?_⟩
  · have h1 := polarOf_tower_eq_kerForm ha J (cube4 m) (Pi.single e' (1 : ℝ)) (latticeGrad4D φ)
    have h2 : polarOf (iterBlockSchurForm4D ℝ aSeq J (cube4 m)) (Pi.single e' (1 : ℝ))
        (latticeGrad4D φ) = 0 := by
      have e1 : (Pi.single e' (1 : ℝ) : Link4D (cube4 m) → ℝ) - latticeGrad4D φ =
          Pi.single e' (1 : ℝ) + latticeGrad4D (-φ) := funext fun e ↦ by
        change (Pi.single e' (1 : ℝ) : Link4D (cube4 m) → ℝ) e -
            (φ (shiftSite4D e.1 e.2) - φ e.1) =
          (Pi.single e' (1 : ℝ) : Link4D (cube4 m) → ℝ) e +
            (-φ (shiftSite4D e.1 e.2) - -φ e.1)
        ring
      unfold polarOf
      rw [e1, hform.2.2.2.1, hform.2.2.2.1, sub_self, zero_div]
    have h3 : kerForm (towerKernel aSeq J (cube4 m)) (Pi.single e' (1 : ℝ)) (latticeGrad4D φ) =
        ∑ e, towerKernel aSeq J (cube4 m) e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) := by
      unfold kerForm
      rw [Finset.sum_eq_single e' (fun e _ he ↦ ?_)
        fun h ↦ absurd (Finset.mem_univ e') h]
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Pi.single_eq_same, mul_one]
        rfl
      · refine Finset.sum_eq_zero fun e'' _ ↦ ?_
        rw [Pi.single_eq_of_ne he, mul_zero, zero_mul]
    rw [← h3, ← h1, h2]
  · exact towerKernel_move ((Equiv.addRight z).prodCongr (Equiv.refl (Fin 4)))
      (fun Y ↦ iterBlockSchurForm4D_shiftField ha J (cube4 m) z Y) (x, μ) (y, ν)
  · unfold stiffTensor
    refine congrArg (fun t : ℝ ↦ -(1 / 2) * t) ?_
    refine Fintype.sum_equiv (axesSite π) _ _ fun z ↦ ?_
    rw [hp]
    rfl
  · refine Fintype.sum_equiv (axesSite π) _ _ fun z ↦ ?_
    rw [hp]
    rfl

end Kernel

/-! ## Section 5. Combinations of symmetric null kernels and their two marginal numbers -/

section Combinations

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem stiffTensor_combo (k k' : Site4D N → ℝ) (c c' : ℝ) (α γ : Fin 4) :
    stiffTensor (fun z ↦ c * k z + c' * k' z) α γ =
      c * stiffTensor k α γ + c' * stiffTensor k' α γ := by
  unfold stiffTensor
  have e : ∑ z : Site4D N, (c * k z + c' * k' z) * centredCoord (z α) * centredCoord (z γ) =
      c * ∑ z : Site4D N, k z * centredCoord (z α) * centredCoord (z γ) +
        c' * ∑ z : Site4D N, k' z * centredCoord (z α) * centredCoord (z γ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e]
  ring

/-- **A linear combination of two symmetric null kernels is a symmetric null kernel.** -/
theorem symNullKernel_combo {q q' : Link4D N → Link4D N → ℝ} (h : SymNullKernel q)
    (h' : SymNullKernel q') (c c' : ℝ) :
    SymNullKernel fun e e' ↦ c * q e e' + c' * q' e e' := by
  refine ⟨fun φ e' ↦ ?_, fun e e' ↦ ?_, fun z x y μ ν ↦ ?_, fun τ μ ν α γ ↦ ?_,
    fun τ μ ν α ↦ ?_⟩
  · have e1 : ∑ e, (c * q e' e + c' * q' e' e) * (φ (shiftSite4D e.1 e.2) - φ e.1) =
        c * ∑ e, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) +
          c' * ∑ e, q' e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    exact e1.trans (by rw [h.gaugeNull, h'.gaugeNull, mul_zero, mul_zero, add_zero])
  · exact congrArg₂ (fun s t : ℝ ↦ c * s + c' * t) (h.symm e e') (h'.symm e e')
  · exact congrArg₂ (fun s t : ℝ ↦ c * s + c' * t) (h.translation z x y μ ν)
      (h'.translation z x y μ ν)
  · have e1 := stiffTensor_combo (crossKernel q (τ μ) (τ ν)) (crossKernel q' (τ μ) (τ ν)) c c'
      (τ α) (τ γ)
    have e2 := stiffTensor_combo (crossKernel q μ ν) (crossKernel q' μ ν) c c' α γ
    rw [h.perm2, h'.perm2] at e1
    exact e1.trans e2.symm
  · have e0 : ∀ (k k' : Site4D N → ℝ) (β : Fin 4),
        ∑ z : Site4D N, (c * k z + c' * k' z) * centredCoord (z β) =
          c * ∑ z : Site4D N, k z * centredCoord (z β) +
            c' * ∑ z : Site4D N, k' z * centredCoord (z β) := fun k k' β ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    have e1 := e0 (crossKernel q (τ μ) (τ ν)) (crossKernel q' (τ μ) (τ ν)) (τ α)
    have e2 := e0 (crossKernel q μ ν) (crossKernel q' μ ν) α
    rw [h.perm1, h'.perm1] at e1
    exact e1.trans e2.symm

theorem margCurl_combo (q q' : Link4D N → Link4D N → ℝ) (c c' : ℝ) :
    margCurl (fun e e' ↦ c * q e e' + c' * q' e e') = c * margCurl q + c' * margCurl q' := by
  have e1 := stiffTensor_combo (crossKernel q 0 0) (crossKernel q' 0 0) c c' 1 1
  have e2 := stiffTensor_combo (crossKernel q 0 1) (crossKernel q' 0 1) c c' 1 2
  unfold margCurl
  refine (congrArg₂ (fun s t : ℝ ↦ s + 4 * t) e1 e2).trans ?_
  ring

theorem margAniso_combo (q q' : Link4D N → Link4D N → ℝ) (c c' : ℝ) :
    margAniso (fun e e' ↦ c * q e e' + c' * q' e e') = c * margAniso q + c' * margAniso q' := by
  have e2 := stiffTensor_combo (crossKernel q 0 1) (crossKernel q' 0 1) c c' 1 2
  unfold margAniso
  refine (congrArg (fun t : ℝ ↦ 2 * t) e2).trans ?_
  ring

end Combinations

end

end Aperanton.FormOfTheTowerIsUnchangedByThePermutationsOfTheAxesAndItsKernelIsSymmetricNull4D
