/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
import Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
import Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D
import Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
import Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
import Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
import Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
/-!
# Wilson's weight has the local bounds of a level at the sharpness of its coupling

Namespace `Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`wilsonFieldPotential`, `bounds_wilsonFieldPotential`, `gaugeFun_wilsonFieldPotential`,
`rightDers_two_wilson_one`, `wilsonFieldPotential_group` (root 2702): Wilson's action on matrix
fields with its derivatives in units of the coupling; `LevelBounds`, `MixedLe`, `ExchangeFour` (the
module `ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D`): the local bounds
of the weight of a level; `carrierSet` (the module
`BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D`); `carrierMatField`
(root 2724); `siteInfDist` (UVCurvedFibreAndCoarseCumulant4D); `wilsonBoltzmann4D`, `matrixPlaq`.

## What it proves

1. `siteInfDist_eq_zero_sub`, `siteInfDist_sides_le`: the sup distance of two sites reads their
   difference; two sides of a plaquette have sources at the sup distance at most two.
2. `mixedLe_wilsonFieldPotential`: THE MIXED DIFFERENCE OF WILSON'S ACTION ACROSS EVERY ANNULUS OF
   THE WIDTH TWO IS ZERO, with any values inside and outside.
   `levelBounds_wilsonFieldPotential`: on a normed algebra with an involution, for a linear function
   with the property of a trace that is at most `-c₀ |a|²` on the squares of the directions,
   Wilson's action has `LevelBounds` at every radius `r₀`, every width `R ≥ 2`, every weight `g` of
   the sup distance with `w₀ ≤ g` up to the distance two and `g ≤ 1`: the derivatives of the second
   and the third order in units of `β`, the form `β c₀`.
3. `reTraceCLM`: the real part of the trace as a continuous linear function for the norm of the ring
   of matrices; `exp_neg_wilsonFieldPotential`: Wilson's weight of a compact simple group with its
   carrier is `exp` of minus the potential on matrix fields.
4. `exists_levelBounds_wilson`: ONE NUMBER `C` OF THE GROUP AND OF `w₀` SERVES THE LOCAL BOUNDS OF
   WILSON'S WEIGHT AT EVERY COUPLING `β ≥ 1`, on every torus, with `κ = β`: `b₂ = b₃ = β C`,
   `m₂ = C β²`, `m₃ = C β³`, `δ = β^(-28)`, the form `β` times the curl form.

## The row

`su2_chartModulusOfLevelWeights` takes the local bounds of the weight of a level in units of its
sharpness; this module is their first case, the finest level of the ladder, whose weight is Wilson's
(root 845: `towerLevelWeight` at the top).

## The constants at the values the hypotheses force

`C = K (4 / w₀) + K (4 / w₀)²` with `K = 24 |Re tr| |1|`: a number of the group. With `g = 1` up to
the distance two and zero beyond, the sums of the weights are at most `4 · 5⁴ = 2500`; with
`g (n) = exp (-θ n)`, `w₀ = exp (-2 θ)`. AGAINST THE QUANTITY THEY ARE DIVIDED BY: the form at the
unit field is `β` with the factor one, so `746560 α ≤ 1` is the condition on the kernel sharpness
`α β` in the chart modulus.

## The controls

`β = 0`: the potential is zero and every bound is zero. An annulus of the width one: a plaquette may
have one side inside and one outside, and the mixed difference is then of the size of `β`: the width
two is what the statement takes. The curl form at the unit field with `Y` a gradient: both sides of
the form are zero.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts (d1),
(d2) of the rung theorem, the plan of the seven statements, section 3), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`siteInfDist_eq_zero_sub`; `siteInfDist_sides_le`; `sumTwo_atLink`; `sumThree_atLink`;
`wordFun_plaquette_congr`; `mixedLe_wilsonFieldPotential`; `levelBounds_wilsonFieldPotential`;
`finiteForm`; `reTraceCLM`; `reTraceCLM_apply`; `exp_neg_wilsonFieldPotential`;
`exists_levelBounds_wilson`.

## The domain of the statements

Sections 1 and 2: every four-dimensional torus, every complete normed algebra with an isometric
involution. Section 3: every compact connected simple Lie group with its carrier, every coupling
`β ≥ 1`, every torus.
-/

set_option autoImplicit false

namespace Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D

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

noncomputable section

open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers brk)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink atLink_same atLink_ne atLink_mem sumTwo sumThree BoundTwo BoundThree)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (wilsonFieldPotential bounds_wilsonFieldPotential gaugeFun_wilsonFieldPotential
    rightDers_two_wilson_one wilsonFieldPotential_group plaqLinkAt plaquetteWord wordFun wordsFun
    fieldWordVal_plaquetteWord)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet)
open Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
  (ExchangeFour MixedLe LevelBounds)

/-! ## Section 1. The sup distance of the sides of a plaquette -/

section Distance

variable {N : Fin 4 → ℕ}

/-- The sup distance of two sites is the one of their difference from the origin. -/
theorem siteInfDist_eq_zero_sub (x y : Site4D N) : siteInfDist x y = siteInfDist 0 (y - x) := by
  unfold siteInfDist
  refine Finset.sup_congr rfl fun μ _ ↦ ?_
  unfold RescaledOffDiagShellBound4D.torusCoordDist
  have h1 : (0 : Site4D N) μ - (y - x) μ = x μ - y μ := by
    change 0 - (y μ - x μ) = x μ - y μ
    rw [zero_sub, neg_sub]
  have h2 : (y - x) μ - (0 : Site4D N) μ = y μ - x μ := by
    change y μ - x μ - 0 = y μ - x μ
    rw [sub_zero]
  rw [h1, h2]

/-- Two sides of a plaquette have sources at the sup distance at most two. -/
theorem siteInfDist_sides_le [∀ μ, NeZero (N μ)] (p : Plaquette4D N) (i j : Fin 4) :
    siteInfDist (plaqLinkAt p i).1 (plaqLinkAt p j).1 ≤ 2 := by
  have h : ∀ k : Fin 4, siteInfDist p.1 (plaqLinkAt p k).1 ≤ 1 := fun k ↦ by
    fin_cases k
    · exact (le_of_eq (siteInfDist_self p.1)).trans zero_le_one
    · exact siteInfDist_shiftSite4D_le_one p.1 _
    · exact siteInfDist_shiftSite4D_le_one p.1 _
    · exact (le_of_eq (siteInfDist_self p.1)).trans zero_le_one
  have t := siteInfDist_triangle (plaqLinkAt p i).1 p.1 (plaqLinkAt p j).1
  have s := siteInfDist_symm (plaqLinkAt p i).1 p.1
  have h1 := h i
  have h2 := h j
  omega

end Distance

/-! ## Section 2. The local bounds of Wilson's action on matrix fields -/

section Local

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

omit [NormedAlgebra ℝ M] in
theorem sumTwo_atLink (h : Link4D N → ℝ) (e : Link4D N) (a : M) :
    (sumTwo h fun e' ↦ ‖atLink e a e'‖) = h e * ‖a‖ := by
  unfold sumTwo
  rw [Finset.sum_eq_single e (fun e' _ he ↦ by
      change h e' * ‖atLink e a e'‖ = 0
      rw [atLink_ne he, norm_zero, mul_zero]) fun hn ↦ absurd (Finset.mem_univ e) hn]
  change h e * ‖atLink e a e‖ = h e * ‖a‖
  rw [atLink_same]

omit [NormedAlgebra ℝ M] in
theorem sumThree_atLink (τ : Link4D N → Link4D N → ℝ) (e e' : Link4D N) (a b : M) :
    (sumThree τ (fun x ↦ ‖atLink e a x‖) fun x ↦ ‖atLink e' b x‖) = τ e e' * (‖a‖ * ‖b‖) := by
  have h1 : ∀ x, (∑ y, τ x y * (‖atLink e a x‖ * ‖atLink e' b y‖)) =
      ‖atLink e a x‖ * (τ x e' * ‖b‖) := fun x ↦ by
    have h2 := sumTwo_atLink (τ x) e' b
    unfold sumTwo at h2
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  unfold sumThree
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_eq_single e (fun x _ hx ↦ by
      rw [atLink_ne hx, norm_zero, zero_mul]) fun hn ↦ absurd (Finset.mem_univ e) hn, atLink_same]
  ring

variable [StarRing M] [NormedStarGroup M] [StarModule ℝ M]

omit [∀ μ, NeZero (N μ)] [NormedStarGroup M] [StarModule ℝ M] in
/-- The value of the word of a plaquette reads the four links of the plaquette alone. -/
theorem wordFun_plaquette_congr (φ : M →L[ℝ] ℝ) (p : Plaquette4D N) {U U' : Link4D N → M}
    (h : ∀ i, U (plaqLinkAt p i) = U' (plaqLinkAt p i)) :
    wordFun φ (plaquetteWord p) U = wordFun φ (plaquetteWord p) U' := by
  unfold wordFun
  rw [fieldWordVal_plaquetteWord, fieldWordVal_plaquetteWord]
  have h0 : U (p.1, p.2.1.1) = U' (p.1, p.2.1.1) := h 0
  have h1 : U (shiftSite4D p.1 p.2.1.1, p.2.1.2) = U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) := h 1
  have h2 : U (shiftSite4D p.1 p.2.1.2, p.2.1.1) = U' (shiftSite4D p.1 p.2.1.2, p.2.1.1) := h 2
  have h3 : U (p.1, p.2.1.2) = U' (p.1, p.2.1.2) := h 3
  rw [h0, h1, h2, h3]

omit [NormedStarGroup M] [StarModule ℝ M] in
/-- **THE MIXED DIFFERENCE OF WILSON'S ACTION ACROSS AN ANNULUS OF THE WIDTH TWO IS ZERO**: every
    plaquette lies within the outer radius or outside the inner one. -/
theorem mixedLe_wilsonFieldPotential (β : ℝ) (φ : M →L[ℝ] ℝ) (S₀ : Set M) (z : Site4D N)
    {R₁ R₂ : ℕ} (hR : R₁ + 2 ≤ R₂) (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    MixedLe (wilsonFieldPotential β φ) S₀ z R₁ R₂ r δ := by
  intro U₁₁ U₁₀ U₀₁ U₀₀ h
  have hz : wilsonFieldPotential β φ U₁₁ - wilsonFieldPotential β φ U₁₀ -
      (wilsonFieldPotential β φ U₀₁ - wilsonFieldPotential β φ U₀₀) = 0 := by
    unfold wilsonFieldPotential wordsFun
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : ∀ i, siteInfDist z (plaqLinkAt p i).1 ≤ R₂
    · rw [wordFun_plaquette_congr φ p fun i ↦ (h.inner _ (hp i)).1,
        wordFun_plaquette_congr φ p fun i ↦ (h.inner _ (hp i)).2]
      ring
    · obtain ⟨j, hj⟩ := not_forall.mp hp
      have hout : ∀ i, R₁ < siteInfDist z (plaqLinkAt p i).1 := fun i ↦ by
        have t := siteInfDist_triangle z (plaqLinkAt p i).1 (plaqLinkAt p j).1
        have s := siteInfDist_sides_le p i j
        omega
      rw [wordFun_plaquette_congr φ p fun i ↦ (h.outer _ (hout i)).1,
        wordFun_plaquette_congr φ p fun i ↦ (h.outer _ (hout i)).2]
      ring
  rw [hz, abs_zero]
  exact hδ

/-- **WILSON'S ACTION HAS THE LOCAL BOUNDS OF A LEVEL** in units of its coupling `β`, for a linear
    function `φ` with the property of a trace, at most `-c₀ |a|²` on the squares of the directions,
    values that do not raise a norm, and every weight `g` of the sup distance of the links with
    `w₀ ≤ g` up to the distance two and `g ≤ 1`. The mixed difference is at most every `δ ≥ 0`. -/
theorem levelBounds_wilsonFieldPotential [CompleteSpace M] {β : ℝ} (hβ : 0 ≤ β)
    {φ : M →L[ℝ] ℝ} (hφ : ∀ a b, φ (a * b) = φ (b * a)) {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hcon : ∀ u ∈ S₀, ∀ a : M, ‖u * a‖ ≤ ‖a‖ ∧ ‖star u * a‖ ≤ ‖a‖)
    (hmove : ∀ u ∈ S₀, ∀ a ∈ (T₀ : Set M), ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (hskew : ∀ a ∈ T₀, star a = -a) (hbrk : ∀ a ∈ T₀, ∀ b ∈ T₀, brk a b ∈ T₀) {c₀ : ℝ}
    (hsq : ∀ a ∈ T₀, φ (a * a) ≤ -(c₀ * ‖a‖ ^ 2)) {g : ℕ → ℝ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hg : ∀ n, 0 ≤ g n) (hg1 : ∀ n, g n ≤ 1) (hg2 : ∀ n ≤ 2, w₀ ≤ g n) {R : ℕ} (hR : 2 ≤ R)
    (r₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    LevelBounds (wilsonFieldPotential (N := N) β φ) S₀ T₀
      (fun e e' ↦ g (siteInfDist e.1 e'.1)) R r₀
      (β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀))) (β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀) ^ 2))
      (β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀))) (β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀) ^ 2)) δ
      (β * c₀) := by
  have hb : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → ∀ e₀,
      (BoundTwo (wilsonFieldPotential β φ) T₀ U e₀ fun e ↦
        β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀)) * g (siteInfDist e₀.1 e.1)) ∧
      BoundThree (wilsonFieldPotential β φ) T₀ U e₀ fun e e' ↦
        β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀) ^ 2) *
          (g (siteInfDist e₀.1 e.1) * g (siteInfDist e₀.1 e'.1)) := by
    intro U hU e₀
    have h := bounds_wilsonFieldPotential β φ T₀ (U := U) (fun e a ↦ hcon (U e) (hU e) a)
      (w := fun y ↦ g (siteInfDist 0 y)) hw₀ (fun _ ↦ hg _) (fun p i j ↦ hg2 _ (by
        rw [← siteInfDist_eq_zero_sub]
        exact siteInfDist_sides_le p i j)) e₀
    simp only [← siteInfDist_eq_zero_sub, abs_of_nonneg hβ] at h
    exact ⟨h.1, h.2.1⟩
  have hK : 0 ≤ 24 * (‖φ‖ * ‖(1 : M)‖) := by positivity
  have hK2 : 0 ≤ β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀)) := by positivity
  have hK3 : 0 ≤ β * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀) ^ 2) := by positivity
  refine ⟨gaugeFun_wilsonFieldPotential β hφ hmove hskew hbrk, fun U hU _ e ↦ (hb U hU e).1,
    fun U hU _ e ↦ (hb U hU e).2, fun U hU e a ha ↦ ?_, fun U hU e e' a ha b hb' ↦ ?_,
    fun z ρ _ ↦ mixedLe_wilsonFieldPotential β φ S₀ z (Nat.add_le_add_left hR ρ) r₀ hδ,
    fun Y hY ↦ ?_⟩
  · have h := (hb U hU e).1 a ha (atLink e a) (atLink_mem e ha)
    rw [sumTwo_atLink] at h
    refine h.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hg1 (siteInfDist e.1 e.1)) hK2
    rw [mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a‖)
    refine le_trans (le_of_eq ?_) h2
    ring
  · have h := (hb U hU e).2 a ha (atLink e a) (atLink e' b) (atLink_mem e ha) (atLink_mem e' hb')
    rw [sumThree_atLink] at h
    refine h.trans ?_
    have h0 : g (siteInfDist e.1 e.1) * g (siteInfDist e.1 e'.1) ≤ 1 :=
      (mul_le_mul (hg1 _) (hg1 _) (hg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have h1 := mul_le_mul_of_nonneg_left h0 hK3
    rw [mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ‖a‖) (norm_nonneg b))
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · ring
    · ring
  · rw [rightDers_two_wilson_one β hφ fun e ↦ hskew _ (hY e), neg_mul, mul_assoc,
      ← mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hβ
    have hm : linPlaqCurl Y p ∈ T₀ :=
      T₀.sub_mem (T₀.sub_mem (T₀.add_mem (hY _) (hY _)) (hY _)) (hY _)
    linarith [hsq _ hm]

end Local

/-! ## Section 3. Wilson's weight of a compact simple group -/

section Carrier

/-- An additive and homogeneous real function on a normed algebra of finite dimension as a
    continuous linear function. -/
def finiteForm {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (f : M → ℝ)
    (h₁ : ∀ A B, f (A + B) = f A + f B) (h₂ : ∀ (c : ℝ) (A : M), f (c • A) = c * f A) :
    M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := h₁, map_smul' := h₂ }

/-- The real part of the trace, a continuous real linear function of the matrix, for the norm of
    the ring of matrices. -/
def reTraceCLM (d : ℕ) :=
  finiteForm (M := Matrix (Fin d) (Fin d) ℂ) (fun A ↦ (Matrix.trace A).re)
    (fun A B ↦ by
      change (Matrix.trace (A + B)).re = _
      rw [Matrix.trace_add, Complex.add_re])
    fun c A ↦ by
      change (Matrix.trace (c • A)).re = _
      rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem reTraceCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    reTraceCLM d A = (Matrix.trace A).re := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **Wilson's weight is the exponential of minus the potential on matrix fields.** -/
theorem exp_neg_wilsonFieldPotential (β : ℝ) (U : Link4D N → carrierRange L) :
    Real.exp (-wilsonFieldPotential β (reTraceCLM L.repDim) (carrierMatField L U)) =
      wilsonBoltzmann4D (matrixPlaq L) β U := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : carrierRange L →* Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      ∀ h, ρ h = h.1.1 :=
    ⟨{ toFun := fun h ↦ h.1.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩
  have h := wilsonFieldPotential_group β (reTraceCLM L.repDim) ρ (fun g ↦ by
    rw [hρ, hρ]
    rfl) U
  have e1 : (fun e ↦ ρ (U e)) = carrierMatField L U := funext fun e ↦ hρ (U e)
  have e2 : (fun g ↦ reTraceCLM L.repDim (ρ g)) = matrixPlaq L := funext fun g ↦ by
    rw [hρ]
    rfl
  rw [e1, e2] at h
  rw [h, neg_neg]
  rfl

/-- **WILSON'S WEIGHT HAS THE LOCAL BOUNDS OF A LEVEL AT THE SHARPNESS `β`**: one number `C` of the
    group and of `w₀` serves the second and the third derivative near the unit and at every field,
    the mixed difference is below `β^(-28)`, and the form at the unit field is the curl form with
    the factor `β`. -/
theorem exists_levelBounds_wilson {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : ℝ}, 1 ≤ β →
      ∀ {g : ℕ → ℝ}, (∀ n, 0 ≤ g n) → (∀ n, g n ≤ 1) → (∀ n ≤ 2, w₀ ≤ g n) →
      ∀ {R : ℕ}, 2 ≤ R → ∀ r₀ : ℝ,
        LevelBounds (wilsonFieldPotential (N := N) β (reTraceCLM L.repDim)) (carrierSet L)
          (lieTangent (carrierRange L) (isClosed_carrierRange L))
          (fun e e' ↦ g (siteInfDist e.1 e'.1)) R r₀ (β * C) (β * C) (C * β ^ 2) (C * β ^ 3)
          (β ^ 28)⁻¹ (β * 1) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 24 * (‖reTraceCLM L.repDim‖ *
    ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have h2 : 0 ≤ K * (4 / w₀) := by positivity
  have h3 : 0 ≤ K * (4 / w₀) ^ 2 := by positivity
  refine ⟨K * (4 / w₀) + K * (4 / w₀) ^ 2, add_nonneg h2 h3, ?_⟩
  intro N _ β hβ g hg hg1 hg2 R hR r₀
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hmain := levelBounds_wilsonFieldPotential (N := N) (S₀ := carrierSet L)
    (T₀ := lieTangent (carrierRange L) (isClosed_carrierRange L)) hβ0
    (φ := reTraceCLM L.repDim) (fun a b ↦ by
      rw [reTraceCLM_apply, reTraceCLM_apply, Matrix.trace_mul_comm])
    (fun u hu a ↦ by
      obtain ⟨h, rfl⟩ := hu
      simp only [ringNorm_eq_frobNorm]
      exact ⟨le_of_eq (frobNorm_unitary_mul_left h.1 a),
        le_of_eq (frobNorm_unitary_mul_left (h⁻¹).1 a)⟩)
    (fun u hu a ha t ↦ by
      obtain ⟨h, rfl⟩ := hu
      exact ⟨h * ⟨expUnitary (t • a) (skew_real_smul t ha.1), ha.2 t⟩, rfl⟩)
    (fun a ha ↦ lieTangent_skew ha) (fun a ha b hb ↦ lieTangent_commutator_mem ha hb) (c₀ := 1)
    (fun a ha ↦ by
      have h1 := frobInner_self_eq_frobNorm_sq a
      unfold frobInner at h1
      rw [lieTangent_skew ha, neg_mul, Matrix.trace_neg, Complex.neg_re] at h1
      rw [ringNorm_eq_frobNorm, reTraceCLM_apply, one_mul]
      linarith)
    hw₀ hg hg1 hg2 hR r₀ (δ := (β ^ 28)⁻¹) (by positivity)
  rw [← hK] at hmain
  have hβ2 : β ≤ β ^ 2 := le_self_pow₀ hβ two_ne_zero
  have hβ3 : β ≤ β ^ 3 := le_self_pow₀ hβ three_ne_zero
  have b2 : β * (K * (4 / w₀)) ≤ β * (K * (4 / w₀) + K * (4 / w₀) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ0
  have b3 : β * (K * (4 / w₀) ^ 2) ≤ β * (K * (4 / w₀) + K * (4 / w₀) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ0
  have c2 : β * (K * (4 / w₀)) ≤ (K * (4 / w₀) + K * (4 / w₀) ^ 2) * β ^ 2 := by
    have k := mul_le_mul_of_nonneg_left hβ2 (add_nonneg h2 h3)
    linarith
  have c3 : β * (K * (4 / w₀) ^ 2) ≤ (K * (4 / w₀) + K * (4 / w₀) ^ 2) * β ^ 3 := by
    have k := mul_le_mul_of_nonneg_left hβ3 (add_nonneg h2 h3)
    linarith
  refine ⟨hmain.gauge, fun U hU hn e a ha W hW ↦ (hmain.two U hU hn e a ha W hW).trans ?_,
    fun U hU hn e a ha W W' hW hW' ↦ (hmain.three U hU hn e a ha W W' hW hW').trans ?_,
    fun U hU e a ha ↦ (hmain.crude_two U hU e a ha).trans
      (mul_le_mul_of_nonneg_right c2 (sq_nonneg _)),
    fun U hU e e' a ha b hb ↦ (hmain.crude_three U hU e e' a ha b hb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c3 (sq_nonneg _)) (norm_nonneg _)),
    hmain.mixed, hmain.form⟩
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e' _ ↦ ?_) (norm_nonneg a)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b2 (hg _)) (norm_nonneg _)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e' _ ↦ Finset.sum_le_sum fun e'' _ ↦ ?_)
      (norm_nonneg a)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b3
      (mul_nonneg (hg _) (hg _))) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end Carrier

end

end Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
