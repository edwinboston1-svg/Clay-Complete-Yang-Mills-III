/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
import Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
import Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
/-!
# The Landau gauge of a link field, its gradients from its curls and its Maxwell current

Namespace `Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`maxwellCur`, `coarseCurlForm`, `eq_maxwellCur`, the squared norm of the Maxwell current as the
sum of the squared differences of the curls (root 2600); `linkPair`, `curlPair`, `IsPotential`
(root 2499); `ParaLaw`, `form_add_of_isPotential`, `linkPair_sq_le_of_isPotential` (root 2516);
`shiftField`, `iterBlockSchurForm4D_shiftField` (root 2545); `iterBlockSchurForm4D_ge_curl`, the
form of a tower from below by the curl form at every depth (root 2486); `powNorm`, `siteTotal`,
`gradPow`, `gradGradPow` and the bounds of the fourth-power norms by the square norms (root 2697).

## What it proves

1. `linkDiv Y`: the divergence of a link field at the sites; `linkLap Y`: minus the Laplacian.
   `linkLap_eq`: THE LAPLACIAN IS THE MAXWELL CURRENT MINUS THE GRADIENT OF THE DIVERGENCE.
   `sum_linkPair_diffField`: the pairings of the four first differences of two fields add up to the
   pairing of their curls plus the pairing of their divergences.
2. `IsLandau Y`: the divergence is zero. `linkGradSq_of_isLandau`, `linkGradGradSq_of_isLandau`: IN
   THE LANDAU GAUGE the squared norm of the first differences IS the curl form, and the squared
   norm of the second differences IS the squared norm of the Maxwell current.
3. `exists_landau_gauge`: EVERY LINK FIELD WITH VALUES IN A FINITE-DIMENSIONAL SPACE HAS A LANDAU
   GAUGE: a function `φ` of the sites such that `Y - ∇φ` has divergence zero, its first and second
   differences have the squared norms `coarseCurlForm Y` and `|maxwellCur Y|²` of the field itself,
   and its squared norm is the least one among all the fields `Y + ∇ψ`.
4. `norms_of_isLandau`: on a torus with sides at least `n` a field `Z` in the Landau gauge has
   `gradPow 2 Z ≤ 4 √curl`, `powNorm 4 (siteTotal Z) ≤ 8 √(|Z|²)/n + 12 √curl` and
   `gradPow 4 Z ≤ 4 √curl / n + 24 √(|maxwellCur Z|²)`: the norms that the third derivative of a
   gauge-invariant function reads.
5. `maxwellCur_le_current`: A CURRENT IS AT LEAST THE MAXWELL CURRENT OF ITS POTENTIAL: for a form
   `q` with the parallelogram law, homogeneous, unchanged by the shifts and at least `c` times the
   curl form, and a current `h` with the potential `u` that pairs to zero with the gradients:
   `c² |maxwellCur u|² ≤ |h|²`. `linkNormSq_current_le`: `|h|² ≤ a d` for `q ≤ a |·|²` and the
   value `d` of the current.
6. `maxwellCur_le_current_real`, `maxwellCur_le_current_euclidean`: 5 FOR THE FORM OF `J` BLOCK
   STEPS AT EVERY DEPTH `J`, with one constant `curlTowerConst amin amax t` free of `J` and of the
   sides. `iterBlockSchurForm4D_succ_le_norm`: the form of a tower is at most the last sharpness
   times the squared norm.

## The row

The identity curl energy plus divergence energy equals gradient energy stands for real fields on a
cubic torus (`hodge_lorenz_4d_cross_cancellation`, the module HopfLiouvilleBianchi4D). Root 2600
holds the second differences of a curl and the current of a link field; root 2697 reads the third
derivative of a gauge-invariant function in the norms of the fields and of their differences. This
module gives those norms, for a field in its Landau gauge, from the curls and the Maxwell current,
which are the two quantities that contract along a chain of block steps.

## The constants at the values the hypotheses force

At `amin = amax = α` and `t = 21066 α` the constant `curlTowerConst` is the smaller one of `1/4` and
`(19/36) α / (1 + 21066 α) / 48`, about `5 · 10⁻⁷` for every `α ≥ 1`: a positive number free of the
depth and of the lattice. IT IS COMPARED WITH the powers `4^(-m)` of the contraction of the
curls over `m` block steps: a number `m` of steps takes it, chosen once for every level.

## The controls

A gradient: its curls are zero and its Landau gauge is the zero field, by the least norm. A
constant link field: it is in the Landau gauge, its first differences and its curls are both
zero, and its fourth-power norm is of the order of `√(|Z|²)/n`: the term `8 √(|Z|²)/n` of 4 is
the whole bound. The form `q = c · curl` with the current `h = c · maxwellCur u`: 5 is an
equality.

## The field it works towards

The member of the order three of the class of a level at the next level: the third derivative of a
level along the lifts of three coarse directions through `m` block steps, in square norms (the plan
page of the wall, sections 24.81 and 24.82), for the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727), for the first
clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`linkDiv`; `linkLap`; `linkLap_eq`; `diffField`; `linkPair_shiftField`; `linkPair_shift_right`;
`linkPair_sub_first`; `linkLap_eq_sum`; `linkPair_diffField`; `linkPair_sum_first`;
`linkPair_linkLap`; `linkPair_latticeGrad`; `sum_linkPair_diffField`; `linkGradSq`;
`linkGradGradSq`; `linkGradSq_eq`; `IsLandau`; `linkPair_latticeGrad_of_isLandau`;
`isLandau_diffField`; `linkGradSq_of_isLandau`; `sum_coarseCurlForm_diffField`;
`linkGradGradSq_of_isLandau`; `gradLin`; `exists_isLandau_sub`; `linkNormSq_add_latticeGrad`;
`linkNormSq_le_of_isLandau`; `maxwellCur_sub_latticeGrad`; `coarseCurlForm_sub_latticeGrad`;
`exists_landau_gauge`; `sum_sqrt_le_sqrt`; `coordStep_eq_unitSite`; `powNorm_two_siteTotal_le`;
`gradPow_two_le_sqrt`; `gradGradPow_le_sqrt`; `norms_of_isLandau`; `form_diffField_eq`;
`maxwellCur_le_current`; `linkNormSq_current_le`; `iterBlockSchurForm4D_succ_le_norm`;
`curlTowerConst`; `curlTowerConst_pos`; `curlTowerConst_mul_curl_le_real`;
`maxwellCur_le_current_of_ge`; `maxwellCur_le_current_real`; `maxwellCur_le_current_euclidean`.

## The domain of the statements

Sections 1 to 5: every four-dimensional torus with sides `N μ ≥ 1`, cubic or not, every real
inner product space of values; finite-dimensional in `exists_isLandau_sub` and
`exists_landau_gauge`. Section 6: every sequence of sharpnesses in `[amin, amax]`, `0 < amin`,
every depth `J`, every coarse torus; real values and values in a Euclidean space.
-/

set_option autoImplicit false

namespace Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (coordStep)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (linkPair_comm)
open Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
  (stapContracts_real)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D

open scoped BigOperators
open scoped InnerProductSpace

/-! ## Section 1. The divergence and the Laplacian of a link field -/

/-- **The divergence of a link field** at a site: the sum over the four directions of the value
    at the link that leaves the site less the value at the link that arrives. -/
def linkDiv {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (Y : Link4D N → E) : Site4D N → E :=
  fun x ↦ ∑ k : Fin 4, (Y (x, k) - Y (x - unitSite k, k))

/-- **The Laplacian of a link field**, with the sign that makes it nonnegative: the sum over
    the four steps of twice the value less the values at the two neighbours. -/
def linkLap {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (Y : Link4D N → E) : Link4D N → E :=
  fun e ↦ ∑ k : Fin 4, ((Y e - Y (e.1 + unitSite k, e.2)) + (Y e - Y (e.1 - unitSite k, e.2)))

/-- **THE LAPLACIAN IS THE MAXWELL CURRENT LESS THE GRADIENT OF THE DIVERGENCE**, at every
    link. -/
theorem linkLap_eq {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (Y : Link4D N → E) :
    linkLap Y = maxwellCur Y - latticeGrad4D (linkDiv Y) := by
  funext e
  obtain ⟨y, ν⟩ := e
  have h1 : latticeGrad4D (linkDiv Y) (y, ν) =
      ∑ k : Fin 4, ((Y (y + unitSite ν, k) - Y (y + unitSite ν - unitSite k, k)) -
        (Y (y, k) - Y (y - unitSite k, k))) := by
    change linkDiv Y (shiftSite4D y ν) - linkDiv Y y = _
    rw [shiftSite4D_eq_add_unitSite]
    unfold linkDiv
    rw [← Finset.sum_sub_distrib]
  change (∑ k : Fin 4, ((Y (y, ν) - Y (y + unitSite k, ν)) +
    (Y (y, ν) - Y (y - unitSite k, ν)))) =
      (∑ k : Fin 4, curlBack Y ν k y) - latticeGrad4D (linkDiv Y) (y, ν)
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold curlBack
  rw [linOrientedCurl_eq_add, linOrientedCurl_eq_add]
  have e1 : y - unitSite k + unitSite k = y := sub_add_cancel _ _
  have e2 : y - unitSite k + unitSite ν = y + unitSite ν - unitSite k := by abel
  rw [e1, e2]
  abel

/-! ## Section 2. The pairings of the first differences -/

section Pairings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
  [∀ μ, NeZero (N μ)]

/-- The first difference of a link field along the step `k`. -/
def diffField {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (k : Fin 4) (Y : Link4D N → E) :
    Link4D N → E := shiftField (unitSite k) Y - Y

theorem linkPair_shiftField (v : Site4D N) (h Y : Link4D N → E) :
    linkPair (shiftField v h) (shiftField v Y) = linkPair h Y := by
  unfold linkPair
  exact Fintype.sum_equiv ((Equiv.addRight v).prodCongr (Equiv.refl _)) _ _ fun _ ↦ rfl

/-- A shift of the second field is the opposite shift of the first. -/
theorem linkPair_shift_right (v : Site4D N) (h Y : Link4D N → E) :
    linkPair h (shiftField v Y) = linkPair (shiftField (-v) h) Y := by
  have h1 := linkPair_shiftField (-v) h (shiftField v Y)
  rw [shiftField_neg_shiftField] at h1
  exact h1.symm

theorem linkPair_sub_first (h h' Y : Link4D N → E) :
    linkPair (h - h') Y = linkPair h Y - linkPair h' Y := by
  rw [linkPair_comm, linkPair_sub_right, linkPair_comm Y h, linkPair_comm Y h']

/-- The Laplacian as a sum of shifts. -/
theorem linkLap_eq_sum {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (Y : Link4D N → E) :
    linkLap Y = ∑ k : Fin 4,
      ((Y - shiftField (unitSite k) Y) + (Y - shiftField (-unitSite k) Y)) := by
  funext e
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = (Y e - Y (e.1 + unitSite k, e.2)) + (Y e - Y (e.1 + -unitSite k, e.2))
  rw [← sub_eq_add_neg]

theorem linkPair_diffField (k : Fin 4) (Y Z : Link4D N → E) :
    linkPair (diffField k Y) (diffField k Z) =
      linkPair (Y - shiftField (unitSite k) Y) Z +
        linkPair (Y - shiftField (-unitSite k) Y) Z := by
  unfold diffField
  rw [linkPair_sub_first, linkPair_sub_right, linkPair_sub_right, linkPair_shiftField,
    linkPair_shift_right, linkPair_sub_first, linkPair_sub_first]
  ring

theorem linkPair_sum_first (F : Fin 4 → Link4D N → E) (Z : Link4D N → E) :
    linkPair (∑ k, F k) Z = ∑ k, linkPair (F k) Z := by
  unfold linkPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_apply, sum_inner]

/-- **THE SUMMATION BY PARTS.** The pairing of the Laplacian of a link field with another is
    the sum of the pairings of their first differences. -/
theorem linkPair_linkLap (Y Z : Link4D N → E) :
    linkPair (linkLap Y) Z = ∑ k : Fin 4, linkPair (diffField k Y) (diffField k Z) := by
  rw [linkLap_eq_sum, linkPair_sum_first]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [linkPair_diffField, linkPair_comm, linkPair_add_right,
    linkPair_comm Z (Y - shiftField (unitSite k) Y),
    linkPair_comm Z (Y - shiftField (-unitSite k) Y)]

/-- **THE PAIRING WITH A GRADIENT IS MINUS THE PAIRING OF THE DIVERGENCE.** -/
theorem linkPair_latticeGrad (h : Link4D N → E) (φ : Site4D N → E) :
    linkPair h (latticeGrad4D φ) = -∑ x : Site4D N, ⟪linkDiv h x, φ x⟫_ℝ := by
  have h1 : linkPair h (latticeGrad4D φ) =
      ∑ k : Fin 4, ∑ x : Site4D N, ⟪h (x, k), φ (x + unitSite k) - φ x⟫_ℝ := by
    unfold linkPair
    rw [Fintype.sum_prod_type]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun x _ ↦ ?_)
    change ⟪h (x, k), φ (shiftSite4D x k) - φ x⟫_ℝ = _
    rw [shiftSite4D_eq_add_unitSite]
  have h2 : ∑ x : Site4D N, ⟪linkDiv h x, φ x⟫_ℝ =
      ∑ k : Fin 4, ∑ x : Site4D N, ⟪h (x, k) - h (x - unitSite k, k), φ x⟫_ℝ := by
    unfold linkDiv
    simp only [sum_inner]
    exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h3 := sum_inner_sub_eq_sum_inner_add (fun x : Site4D N ↦ h (x, k)) φ (unitSite k)
  simp only [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  rw [h3]
  ring

/-- **THE FIRST DIFFERENCES, THE CURLS AND THE DIVERGENCES OF TWO LINK FIELDS.** The sum over
    the four steps of the pairings of the first differences is the pairing of the curls plus
    the pairing of the divergences. -/
theorem sum_linkPair_diffField (Y Z : Link4D N → E) :
    ∑ k : Fin 4, linkPair (diffField k Y) (diffField k Z) =
      curlPair Y Z + ∑ x : Site4D N, ⟪linkDiv Y x, linkDiv Z x⟫_ℝ := by
  rw [← linkPair_linkLap, linkLap_eq, linkPair_sub_first, linkPair_maxwellCur,
    linkPair_comm (latticeGrad4D (linkDiv Y)) Z, linkPair_latticeGrad, sub_neg_eq_add]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ real_inner_comm _ _

end Pairings

/-! ## Section 3. The Landau gauge of a link field -/

section Landau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
  [∀ μ, NeZero (N μ)]

/-- The sum of the squared first differences of a link field. -/
def linkGradSq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (Y : Link4D N → E) : ℝ := ∑ k : Fin 4, linkNormSq (diffField k Y)

/-- The sum of the squared second differences of a link field. -/
def linkGradGradSq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (Y : Link4D N → E) : ℝ := ∑ l : Fin 4, linkGradSq (diffField l Y)

/-- **THE SQUARED FIRST DIFFERENCES ARE THE CURL FORM PLUS THE SQUARED DIVERGENCE.** -/
theorem linkGradSq_eq (Y : Link4D N → E) :
    linkGradSq Y = coarseCurlForm Y + ∑ x : Site4D N, ‖linkDiv Y x‖ ^ 2 := by
  have h := sum_linkPair_diffField Y Y
  simp only [linkPair_self, curlPair_self, real_inner_self_eq_norm_sq] at h
  exact h

/-- **A link field in the Landau gauge**: its divergence is zero at every site. -/
def IsLandau {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (Y : Link4D N → E) : Prop :=
  ∀ x, linkDiv Y x = 0

/-- A field in the Landau gauge pairs to zero with every gradient. -/
theorem linkPair_latticeGrad_of_isLandau {Z : Link4D N → E} (hZ : IsLandau Z)
    (φ : Site4D N → E) : linkPair Z (latticeGrad4D φ) = 0 := by
  rw [linkPair_latticeGrad, neg_eq_zero]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [hZ x, inner_zero_left]

theorem isLandau_diffField {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} {Z : Link4D N → E}
    (hZ : IsLandau Z) (k : Fin 4) : IsLandau (diffField k Z) := by
  intro x
  have h1 : linkDiv (diffField k Z) x = linkDiv Z (x + unitSite k) - linkDiv Z x := by
    unfold linkDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (Z (x + unitSite k, j) - Z (x, j)) -
      (Z (x - unitSite j + unitSite k, j) - Z (x - unitSite j, j)) = _
    have e : x - unitSite j + unitSite k = x + unitSite k - unitSite j := by abel
    rw [e]
    abel
  rw [h1, hZ, hZ, sub_zero]

/-- **IN THE LANDAU GAUGE THE SQUARED FIRST DIFFERENCES ARE THE CURL FORM.** -/
theorem linkGradSq_of_isLandau {Z : Link4D N → E} (hZ : IsLandau Z) :
    linkGradSq Z = coarseCurlForm Z := by
  rw [linkGradSq_eq, add_eq_left]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [hZ x, norm_zero, zero_pow two_ne_zero]

/-- The sum over the four steps of the curl forms of the first differences is the squared norm
    of the Maxwell current. -/
theorem sum_coarseCurlForm_diffField (Y : Link4D N → E) :
    ∑ k : Fin 4, coarseCurlForm (diffField k Y) = linkNormSq (maxwellCur Y) := by
  rw [linkNormSq_eq_gradCurlPlaq fun B ↦ linkPair_maxwellCur Y B]
  unfold gradCurlPlaq coarseCurlForm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun pq _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : linPlaqCurl (diffField k Y) (y, pq) =
      linPlaqCurl Y (y + unitSite k, pq) - linPlaqCurl Y (y, pq) := by
    unfold diffField
    rw [linPlaqCurl_sub_fields, linPlaqCurl_shiftField]
  rw [h1]

/-- **IN THE LANDAU GAUGE THE SQUARED SECOND DIFFERENCES ARE THE SQUARED MAXWELL CURRENT.** -/
theorem linkGradGradSq_of_isLandau {Z : Link4D N → E} (hZ : IsLandau Z) :
    linkGradGradSq Z = linkNormSq (maxwellCur Z) := by
  unfold linkGradGradSq
  rw [← sum_coarseCurlForm_diffField]
  exact Finset.sum_congr rfl fun k _ ↦ linkGradSq_of_isLandau (isLandau_diffField hZ k)

/-- The gradient of the site functions as a linear map. -/
def gradLin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : Fin 4 → ℕ) :
    (Site4D N → E) →ₗ[ℝ] (Link4D N → E) where
  toFun := fun φ ↦ latticeGrad4D φ
  map_add' := fun φ ψ ↦ funext fun e ↦ by
    change φ (shiftSite4D e.1 e.2) + ψ (shiftSite4D e.1 e.2) - (φ e.1 + ψ e.1) =
      (φ (shiftSite4D e.1 e.2) - φ e.1) + (ψ (shiftSite4D e.1 e.2) - ψ e.1)
    abel
  map_smul' := fun c φ ↦ funext fun e ↦ by
    change c • φ (shiftSite4D e.1 e.2) - c • φ e.1 =
      c • (φ (shiftSite4D e.1 e.2) - φ e.1)
    rw [smul_sub]

/-- **EVERY LINK FIELD HAS A LANDAU GAUGE.** For a finite-dimensional space of values there is a
    site function whose gradient, taken off the field, leaves a field in the Landau gauge. -/
theorem exists_isLandau_sub [FiniteDimensional ℝ E] (Y : Link4D N → E) :
    ∃ φ : Site4D N → E, IsLandau (Y - latticeGrad4D φ) := by
  obtain ⟨φ, hφ⟩ := exists_normal_solution (gradLin E N) (fun x ↦ -linkDiv Y x) (by
    intro ψ hψ
    have h1 := linkPair_latticeGrad Y ψ
    have h2 : latticeGrad4D ψ = 0 := hψ
    rw [h2] at h1
    have h3 : linkPair Y (0 : Link4D N → E) = 0 := by
      unfold linkPair
      exact Finset.sum_eq_zero fun e _ ↦ inner_zero_right _
    rw [h3] at h1
    simp only [inner_neg_left, Finset.sum_neg_distrib]
    exact h1.symm)
  refine ⟨φ, fun x ↦ ?_⟩
  have h1 : ∀ ψ : Site4D N → E, linkPair (Y - latticeGrad4D φ) (latticeGrad4D ψ) = 0 := by
    intro ψ
    have h2 := hφ ψ
    have h3 := linkPair_latticeGrad Y ψ
    simp only [inner_neg_left, Finset.sum_neg_distrib] at h2
    rw [linkPair_sub_first, h3, h2]
    exact sub_self _
  have h4 := h1 (linkDiv (Y - latticeGrad4D φ))
  rw [linkPair_latticeGrad, neg_eq_zero] at h4
  simp only [real_inner_self_eq_norm_sq] at h4
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    sq_nonneg ‖linkDiv (Y - latticeGrad4D φ) x‖).mp h4 x (Finset.mem_univ x)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)

/-- A field in the Landau gauge and a gradient are orthogonal: their squared norms add. -/
theorem linkNormSq_add_latticeGrad {Z : Link4D N → E} (hZ : IsLandau Z) (φ : Site4D N → E) :
    linkNormSq (Z + latticeGrad4D φ) = linkNormSq Z + linkNormSq (latticeGrad4D φ) := by
  rw [← linkPair_self (Z + latticeGrad4D φ), linkPair_add_right,
    linkPair_comm (Z + latticeGrad4D φ) Z,
    linkPair_comm (Z + latticeGrad4D φ) (latticeGrad4D φ), linkPair_add_right,
    linkPair_add_right, linkPair_self, linkPair_self,
    linkPair_comm (latticeGrad4D φ) Z, linkPair_latticeGrad_of_isLandau hZ]
  ring

/-- **THE LANDAU GAUGE HAS THE LEAST SQUARE NORM** among the fields that differ from it by a
    gradient. -/
theorem linkNormSq_le_of_isLandau {Z : Link4D N → E} (hZ : IsLandau Z) (φ : Site4D N → E) :
    linkNormSq Z ≤ linkNormSq (Z + latticeGrad4D φ) := by
  rw [linkNormSq_add_latticeGrad hZ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The Maxwell current is unchanged by a gradient. -/
theorem maxwellCur_sub_latticeGrad (Y : Link4D N → E) (φ : Site4D N → E) :
    maxwellCur (Y - latticeGrad4D φ) = maxwellCur Y := by
  refine (eq_maxwellCur fun B ↦ ?_).symm
  rw [linkPair_maxwellCur]
  unfold curlPair
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have h1 : linPlaqCurl (latticeGrad4D φ) P = 0 := by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ ↦
      sq_nonneg ‖linPlaqCurl (latticeGrad4D φ) P‖).mp
        (coarseCurlForm_latticeGrad_eq_zero φ) P (Finset.mem_univ P)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
  rw [linPlaqCurl_sub_fields, h1, sub_zero]

omit [InnerProductSpace ℝ E] in
/-- The curl form is unchanged by a gradient taken off. -/
theorem coarseCurlForm_sub_latticeGrad (Y : Link4D N → E) (φ : Site4D N → E) :
    coarseCurlForm (Y - latticeGrad4D φ) = coarseCurlForm Y := by
  unfold coarseCurlForm
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ ↦
    sq_nonneg ‖linPlaqCurl (latticeGrad4D φ) P‖).mp
      (coarseCurlForm_latticeGrad_eq_zero φ) P (Finset.mem_univ P)
  rw [linPlaqCurl_sub_fields, norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2), sub_zero]

/-- **THE LANDAU GAUGE OF A LINK FIELD: ITS GRADIENTS ARE THE CURLS, ITS SECOND DIFFERENCES THE
    MAXWELL CURRENT, ITS SQUARE NORM THE LEAST.** For every link field `Y` with values in a
    finite-dimensional space there is a site function `φ` such that `Z = Y - ∇φ` is in the
    Landau gauge, the sum of its squared first differences is the curl form of `Y`, the sum of
    its squared second differences is the squared norm of the Maxwell current of `Y`, and its
    squared norm is at most that of `Y + ∇ψ` for every `ψ`. -/
theorem exists_landau_gauge [FiniteDimensional ℝ E] (Y : Link4D N → E) :
    ∃ φ : Site4D N → E, IsLandau (Y - latticeGrad4D φ) ∧
      linkGradSq (Y - latticeGrad4D φ) = coarseCurlForm Y ∧
      linkGradGradSq (Y - latticeGrad4D φ) = linkNormSq (maxwellCur Y) ∧
      ∀ ψ : Site4D N → E,
        linkNormSq (Y - latticeGrad4D φ) ≤ linkNormSq (Y + latticeGrad4D ψ) := by
  obtain ⟨φ, hφ⟩ := exists_isLandau_sub Y
  refine ⟨φ, hφ, ?_, ?_, fun ψ ↦ ?_⟩
  · rw [linkGradSq_of_isLandau hφ, coarseCurlForm_sub_latticeGrad]
  · rw [linkGradGradSq_of_isLandau hφ, maxwellCur_sub_latticeGrad]
  · have h1 := linkNormSq_le_of_isLandau hφ (φ + ψ)
    have h2 : latticeGrad4D (φ + ψ) = latticeGrad4D φ + latticeGrad4D ψ :=
      (gradLin E N).map_add φ ψ
    have h3 : Y - latticeGrad4D φ + latticeGrad4D (φ + ψ) = Y + latticeGrad4D ψ := by
      rw [h2]
      abel
    rwa [h3] at h1

end Landau

/-! ## Section 4. The norms of the third derivative of a gauge-invariant function -/

section Norms

variable {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- A sum of square roots of nonnegative numbers over a finite set of indices. -/
theorem sum_sqrt_le_sqrt {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (hcard : (Fintype.card ι : ℝ) ≤ c ^ 2) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, √(a i) ≤ c * √(∑ i, a i) := by
  have h0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ ha i
  have h1 : (∑ i, √(a i)) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, a i := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ))
      fun i ↦ √(a i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (ha _)] at h2
    exact h2
  have h3 : (∑ i, √(a i)) ^ 2 ≤ (c * √(∑ i, a i)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0]
    exact h1.trans (mul_le_mul_of_nonneg_right hcard h0)
  exact le_of_sq_le_sq h3 (mul_nonneg hc (Real.sqrt_nonneg _))

omit [∀ μ, NeZero (N μ)] in
theorem coordStep_eq_unitSite (k : Fin 4) : (coordStep k : Site4D N) = unitSite k := by
  funext j
  unfold coordStep unitSite
  by_cases h : j = k
  · subst h
    rw [Pi.single_eq_same, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne h, ite_eq_right h]

/-- **The square norm of the size at the sites** is at most twice the norm over the links. -/
theorem powNorm_two_siteTotal_le (Y : Link4D N → E) :
    powNorm 2 (siteTotal Y) ≤ 2 * √(linkNormSq Y) := by
  have h1 : powNorm 2 (siteTotal Y) = √(∑ x, siteTotal Y x ^ 2) := powNorm_two _
  have h2 : ∑ x, siteTotal Y x ^ 2 ≤ 2 ^ 2 * linkNormSq Y := by
    unfold linkNormSq
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (fun _ ↦ (1 : ℝ))
      fun μ ↦ ‖Y (x, μ)‖
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h3
    unfold siteTotal
    refine h3.trans (le_of_eq ?_)
    norm_num
  rw [h1]
  have h4 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two] at h4

/-- **The norm of the increments in the power two** is at most four times the root of the sum of
    the squared first differences. -/
theorem gradPow_two_le_sqrt (Y : Link4D N → E) : gradPow 2 Y ≤ 4 * √(linkGradSq Y) := by
  have h1 : ∀ ν μ : Fin 4, shiftDiffNorm 2 (fun x ↦ Y (x, ν)) (coordStep μ) =
      √(∑ x : Site4D N, ‖diffField μ Y (x, ν)‖ ^ 2) := by
    intro ν μ
    unfold shiftDiffNorm
    rw [powNorm_two, coordStep_eq_unitSite]
    rfl
  have h2 : gradPow 2 Y =
      ∑ p : Fin 4 × Fin 4, √(∑ x : Site4D N, ‖diffField p.1 Y (x, p.2)‖ ^ 2) := by
    unfold gradPow
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ h1 ν μ
  have h3 : linkGradSq Y =
      ∑ p : Fin 4 × Fin 4, ∑ x : Site4D N, ‖diffField p.1 Y (x, p.2)‖ ^ 2 := by
    unfold linkGradSq linkNormSq
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ Fintype.sum_prod_type_right _
  rw [h2, h3]
  refine sum_sqrt_le_sqrt (by norm_num) (le_of_eq ?_) fun p ↦
    Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  rw [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **The norm of the second increments in the power two** is at most eight times the root of
    the sum of the squared second differences. -/
theorem gradGradPow_le_sqrt (Y : Link4D N → E) :
    gradGradPow Y ≤ 8 * √(linkGradGradSq Y) := by
  have h1 : ∀ ν μ l : Fin 4,
      shiftDiffNorm 2 (fun x ↦ Y (x + coordStep μ, ν) - Y (x, ν)) (coordStep l) =
        √(∑ x : Site4D N, ‖diffField l (diffField μ Y) (x, ν)‖ ^ 2) := by
    intro ν μ l
    unfold shiftDiffNorm
    rw [powNorm_two, coordStep_eq_unitSite, coordStep_eq_unitSite]
    rfl
  have h2 : gradGradPow Y = ∑ p : Fin 4 × Fin 4 × Fin 4,
      √(∑ x : Site4D N, ‖diffField p.2.1 (diffField p.1 Y) (x, p.2.2)‖ ^ 2) := by
    unfold gradGradPow
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ν _ ↦ h1 ν μ l
  have h3 : linkGradGradSq Y = ∑ p : Fin 4 × Fin 4 × Fin 4,
      ∑ x : Site4D N, ‖diffField p.2.1 (diffField p.1 Y) (x, p.2.2)‖ ^ 2 := by
    unfold linkGradGradSq linkGradSq linkNormSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ ↦ Fintype.sum_prod_type_right _
  rw [h2, h3]
  refine sum_sqrt_le_sqrt (by norm_num) (le_of_eq ?_) fun p ↦
    Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **THE NORMS OF A FIELD IN THE LANDAU GAUGE FROM ITS CURLS AND ITS MAXWELL CURRENT.** On a
    torus with sides at least `n`: the increments in the power two from the root of the curl
    form; the size in the power four from the same root and the norm over the side; the
    increments in the power four from the root of the squared Maxwell current and the root of
    the curl form over the side. -/
theorem norms_of_isLandau [InnerProductSpace ℝ E] {n : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    {Z : Link4D N → E} (hZ : IsLandau Z) :
    gradPow 2 Z ≤ 4 * √(coarseCurlForm Z) ∧
      powNorm 4 (siteTotal Z) ≤ 8 * √(linkNormSq Z) / n + 12 * √(coarseCurlForm Z) ∧
      gradPow 4 Z ≤ 4 * √(coarseCurlForm Z) / n + 24 * √(linkNormSq (maxwellCur Z)) := by
  have h1 := gradPow_two_le_sqrt Z
  have h2 := gradGradPow_le_sqrt Z
  rw [linkGradSq_of_isLandau hZ] at h1
  rw [linkGradGradSq_of_isLandau hZ] at h2
  have h3 := powNorm_four_siteTotal_le hn hN Z
  have h4 := gradPow_four_le hn hN Z
  have h5 := powNorm_two_siteTotal_le Z
  refine ⟨h1, ?_, ?_⟩
  · have h6 : 4 * powNorm 2 (siteTotal Z) / n ≤ 8 * √(linkNormSq Z) / n :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    linarith
  · have h6 : gradPow 2 Z / n ≤ 4 * √(coarseCurlForm Z) / n :=
      div_le_div_of_nonneg_right h1 hn.le
    linarith

end Norms

/-! ## Section 5. A current from below by the Maxwell current of its potential -/

section Current

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
  [∀ μ, NeZero (N μ)]

/-- The form of a first difference of a potential is the pairing of the current with the second
    difference of the potential along the same step. -/
theorem form_diffField_eq {q : (Link4D N → E) → ℝ} (hq : ParaLaw q)
    (hq_hom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A)
    (hq_shift : ∀ (w : Site4D N) (A : Link4D N → E), q (shiftField w A) = q A)
    {h u : Link4D N → E} {d : ℝ} (hp : IsPotential q h u d) (k : Fin 4) :
    q (diffField k u) = linkPair h
      ((u - shiftField (unitSite k) u) + (u - shiftField (-unitSite k) u)) := by
  have key : ∀ w : Site4D N, q (shiftField w u - u) = 2 * linkPair h (u - shiftField w u) := by
    intro w
    have h1 := form_add_of_isPotential hq hq_hom hp (shiftField w u - u)
    have e : u + (shiftField w u - u) = shiftField w u := by abel
    rw [e, hq_shift, hp.2.1] at h1
    rw [linkPair_sub_right] at h1 ⊢
    linarith
  have hneg : ∀ A : Link4D N → E, q (-A) = q A := by
    intro A
    have h1 := hq_hom (-1) A
    rw [neg_one_smul] at h1
    rw [h1]
    ring
  have h2 : q (shiftField (-unitSite k) u - u) = q (diffField k u) := by
    have h3 := hq_shift (-unitSite k) (diffField k u)
    have h4 : shiftField (-unitSite k) (diffField k u) =
        -(shiftField (-unitSite k) u - u) := by
      have h5 : shiftField (-unitSite k) (diffField k u) =
          shiftField (-unitSite k) (shiftField (unitSite k) u) - shiftField (-unitSite k) u :=
        rfl
      rw [h5, shiftField_neg_shiftField]
      abel
    rw [h4, hneg] at h3
    exact h3
  have h6 := key (unitSite k)
  have h7 := key (-unitSite k)
  rw [h2] at h7
  have h8 : q (diffField k u) = 2 * linkPair h (u - shiftField (unitSite k) u) := h6
  rw [linkPair_add_right]
  linarith

/-- **A CURRENT IS AT LEAST THE MAXWELL CURRENT OF ITS POTENTIAL, TIMES THE CONSTANT OF THE FORM
    FROM BELOW.** FROM a form of the link fields with the parallelogram law, homogeneous of the
    degree two, unchanged by the shifts and at least `c` times the curl form, `0 < c`; a
    potential `u` of a current `h` that pairs to zero with the gradients. THEN
    `c² |K u|² ≤ |h|²` with `K u` the Maxwell current of `u`. -/
theorem maxwellCur_le_current {q : (Link4D N → E) → ℝ} (hq : ParaLaw q)
    (hq_hom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A)
    (hq_shift : ∀ (w : Site4D N) (A : Link4D N → E), q (shiftField w A) = q A) {c : ℝ}
    (hc : 0 < c) (hq_ge : ∀ A : Link4D N → E, c * coarseCurlForm A ≤ q A)
    {h u : Link4D N → E} {d : ℝ} (hp : IsPotential q h u d)
    (hh : ∀ φ : Site4D N → E, linkPair h (latticeGrad4D φ) = 0) :
    c ^ 2 * linkNormSq (maxwellCur u) ≤ linkNormSq h := by
  have h1 : ∑ k : Fin 4, q (diffField k u) = linkPair h (maxwellCur u) := by
    have h2 : linkPair h (linkLap u) = ∑ k : Fin 4, q (diffField k u) := by
      rw [linkLap_eq_sum, linkPair_comm, linkPair_sum_first]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [linkPair_comm, form_diffField_eq hq hq_hom hq_shift hp k]
    rw [← h2, linkLap_eq, linkPair_sub_right, hh, sub_zero]
  have h3 : c * linkNormSq (maxwellCur u) ≤ linkPair h (maxwellCur u) := by
    rw [← h1, ← sum_coarseCurlForm_diffField, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hq_ge _
  have h4 := two_linkPair_le (inv_pos.mpr hc) h (maxwellCur u)
  rw [div_inv_eq_mul] at h4
  have h5 : c * linkNormSq (maxwellCur u) ≤ c⁻¹ * linkNormSq h := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hc.le
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h6
  rwa [pow_two]

/-- **THE SQUARED NORM OF A CURRENT FROM ITS VALUE**, for a nonnegative form, homogeneous of the
    degree two, that is at most `a` times the squared norm. -/
theorem linkNormSq_current_le {q : (Link4D N → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_hom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A) {a : ℝ}
    (hq_le : ∀ A : Link4D N → E, q A ≤ a * linkNormSq A) {h u : Link4D N → E} {d : ℝ}
    (hp : IsPotential q h u d) : linkNormSq h ≤ a * d := by
  have hd : 0 ≤ d := hp.2.1 ▸ hq_nn u
  have h1 := linkPair_sq_le_of_isPotential hq_nn hq_hom hp h
  rw [linkPair_self] at h1
  have h2 := mul_le_mul_of_nonneg_left (hq_le h) hd
  have hn : 0 ≤ linkNormSq h := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0]
    by_contra hlt
    rw [not_le] at hlt
    have h3 := hq_le u
    rw [hp.2.1] at h3
    have hu : 0 ≤ linkNormSq u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ha : a < 0 := by
      by_contra ha
      rw [not_lt] at ha
      exact absurd (mul_nonneg ha hd) (not_le.mpr hlt)
    have hd0 : d ≤ 0 := h3.trans (mul_nonpos_of_nonpos_of_nonneg ha.le hu)
    rw [le_antisymm hd0 hd, mul_zero] at hlt
    exact lt_irrefl _ hlt
  · have h4 : linkNormSq h * linkNormSq h ≤ (a * d) * linkNormSq h := by
      rw [← pow_two]
      refine h1.trans (h2.trans (le_of_eq ?_))
      ring
    exact le_of_mul_le_mul_right h4 h0

end Current

/-! ## Section 6. The form of `J` block steps -/

/-- The form of a tower with one step at least is at most the last sharpness times the squared
    norm: the zero field is a field of the infimum. -/
theorem iterBlockSchurForm4D_succ_le_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → E) :
    iterBlockSchurForm4D E aSeq (J + 1) Nc Y ≤ aSeq J * linkNormSq Y := by
  have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E)
    (fun k ↦ (ha k).le) J (scaleBox4D 1 Nc)
  have h1 := blockSchurStepForm4D_stapAvg_add_le (Nc := Nc) (Nf := scaleBox4D 1 Nc)
    (fun _ ↦ rfl) (ha J) hprops.2.1 hprops.2.2.2.1 (aSeq J • Y) 0
  have h2 : stapAvg (Nc := Nc) (0 : Link4D (scaleBox4D 1 Nc) → E) = 0 :=
    (stapMapLin E Nc (scaleBox4D 1 Nc)).map_zero
  have h3 : iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc) 0 = 0 := by
    have h4 := hprops.2.2.1 0 0
    rw [zero_smul] at h4
    rw [h4]
    ring
  rw [h2, zero_add, smul_smul, inv_mul_cancel₀ (ha J).ne', one_smul, h3, zero_add,
    linkNormSq_smul] at h1
  rw [iterBlockSchurForm4D_succ_eq]
  refine h1.trans (le_of_eq ?_)
  have h5 : aSeq J ≠ 0 := (ha J).ne'
  field_simp

/-- The constant of the form of a tower from below by the curl form, for sharpnesses in
    `[amin, amax]` and a number `t` above `10533 amax`. -/
def curlTowerConst (amin amax t : ℝ) : ℝ :=
  min ((1 - 10533 * amax / t) / 2) (19 / 36 * amin / (1 + t) / 48)

theorem curlTowerConst_pos {amin amax t : ℝ} (hamin : 0 < amin) (ht : 0 < t)
    (hc : 10533 * amax / t < 1) : 0 < curlTowerConst amin amax t := by
  unfold curlTowerConst
  refine lt_min ?_ ?_
  · linarith
  · positivity

/-- The form of a tower on real fields is at least `curlTowerConst` times the curl form, at every
    depth. -/
theorem curlTowerConst_mul_curl_le_real {aSeq : ℕ → ℝ} {amin amax t : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t)
    (hc : 10533 * amax / t < 1) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Y : Link4D Nc → ℝ) :
    curlTowerConst amin amax t * coarseCurlForm Y ≤ iterBlockSchurForm4D ℝ aSeq J Nc Y := by
  have h := iterBlockSchurForm4D_ge_curl (E := ℝ) (b := 17 / 36) (θ := 1 / 2) (Mc := 10533)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun M _ ↦ stapContracts_real (fun _ ↦ rfl)) hamin ha ha' ht hc.le J Nc Y
  have e : amin * (1 - 17 / 36) / (1 + t) / 48 = 19 / 36 * amin / (1 + t) / 48 := by ring
  rw [e] at h
  exact h

/-- **A CURRENT OF THE TOWER IS AT LEAST THE MAXWELL CURRENT OF ITS POTENTIAL**, from a constant
    of the form from below. -/
theorem maxwellCur_le_current_of_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {c : ℝ} (hc : 0 < c)
    (hge : ∀ Y : Link4D Nc → E, c * coarseCurlForm Y ≤ iterBlockSchurForm4D E aSeq J Nc Y)
    {h u : Link4D Nc → E} {d : ℝ} (hp : IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d)
    (hcl : ClosedNull h) : c ^ 2 * linkNormSq (maxwellCur u) ≤ linkNormSq h :=
  maxwellCur_le_current (paraLaw_iterBlockSchurForm4D (fun k ↦ (ha k).le) J Nc)
    (iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) (fun k ↦ (ha k).le) J
      Nc).2.2.1 (iterBlockSchurForm4D_shiftField ha J Nc) hc hge hp
    (linkPair_latticeGrad_of_closedNull hcl)

/-- **A CURRENT OF THE TOWER IS AT LEAST THE MAXWELL CURRENT OF ITS POTENTIAL, WITH ONE CONSTANT
    AT EVERY DEPTH**, for real fields: `c² |K u|² ≤ |h|²` with
    `c = curlTowerConst amin amax t`. -/
theorem maxwellCur_le_current_real {aSeq : ℕ → ℝ} {amin amax t : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t)
    (hc : 10533 * amax / t < 1) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h u : Link4D Nc → ℝ} {d : ℝ} (hp : IsPotential (iterBlockSchurForm4D ℝ aSeq J Nc) h u d)
    (hcl : ClosedNull h) :
    curlTowerConst amin amax t ^ 2 * linkNormSq (maxwellCur u) ≤ linkNormSq h :=
  maxwellCur_le_current_of_ge (fun k ↦ hamin.trans_le (ha k)) J Nc
    (curlTowerConst_pos hamin ht hc) (curlTowerConst_mul_curl_le_real hamin ha ha' ht hc J Nc)
    hp hcl

/-- **THE SAME FOR FIELDS WITH VALUES IN A EUCLIDEAN SPACE.** -/
theorem maxwellCur_le_current_euclidean {ι : Type*} [Fintype ι] {aSeq : ℕ → ℝ}
    {amin amax t : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k)
    (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t) (hc : 10533 * amax / t < 1) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {h u : Link4D Nc → EuclideanSpace ℝ ι} {d : ℝ}
    (hp : IsPotential (iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc) h u d)
    (hcl : ClosedNull h) :
    curlTowerConst amin amax t ^ 2 * linkNormSq (maxwellCur u) ≤ linkNormSq h :=
  maxwellCur_le_current_of_ge (fun k ↦ hamin.trans_le (ha k)) J Nc
    (curlTowerConst_pos hamin ht hc)
    (iterBlockSchurForm4D_ge_curl_euclidean hamin ha ha' ht hc.le J Nc) hp hcl

end

end Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
