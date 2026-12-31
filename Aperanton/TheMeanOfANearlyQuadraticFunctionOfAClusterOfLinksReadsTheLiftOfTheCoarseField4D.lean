/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PlaquetteBCHSymanzikExpansion4D
import Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
import Aperanton.EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D
import Aperanton.TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D

/-!
# The mean of a nearly quadratic function of a cluster of links reads the lift of the coarse field

Namespace
`Aperanton.TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D`.

## What it binds

`LinkChart`, `linkLog`, `SetFrame`, `movedDir`, `shiftOf`, `moveOf`, `farPot`, `nearOn`,
`linkLaw`, `movedGlue` (the module LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D):
a few sets of links with their lifts under the law of all links; `NearMoves`, `hess`, `backNum`,
`selfPot` (the module PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D);
`MoveFrame`, `EvenFrame`, `tiltErr`, `quadErr`, `restOf`, `linPart`, `quadPart`,
`abs_mean_nearQuadratic_le` (the module
TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D): the mean of a nearly quadratic
function of a cluster in a background; `linkLog_conj`, `rotField`, `setsNear`,
`integral_mul_co_eq_zero` (the module
EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D); `exp_biLipschitz_tenth`,
`frobNorm_exp_sub_one_sub_self_le`.

## What it holds

1. ONE LINK NEAR THE UNIT: the logarithm of the inverse is minus the logarithm, and the logarithm of
   the link multiplied on both sides with elements near the unit is the sum of the three logarithms,
   within the square of their size (`norm_linkLog_sub_le`, `abs_co_sub_le`, `dirOf`,
   `frobInner_dirOf`, `dirOf_mem`, `norm_dirOf_sq`, `abs_le_norm_dirOf`, `linkLog_eq_dirOf`,
   `norm_inv_sub_one`, `exp_neg_mul_exp`, `rho_inv_eq_exp_neg`, `linkLog_inv`, `co_inv`,
   `exp_mul_exp_sub_le`, `norm_mul_rho`, `norm_mul_sub_one_le`, `norm_linkLog_mul_mul_sub_le`).
2. A CLUSTER WITH A NEAR SET CUT BY LINEAR FORMS OF THE LOGARITHMS (`formVal`, `formNear`), the
   boundaries of its plaquettes for one: THE MOVE OF THE LINKS BY ELEMENTS NEAR THE UNIT ON BOTH
   SIDES, a gauge change among them, is a `MoveFrame` (`moveBy`, `moveDir`, `moveCo`,
   `measurePreserving_moveBy`, `moveFrame_formNear`), THE INVERSION OF ALL LINKS an `EvenFrame`
   (`flipAll`, `flipAll_flipAll`, `measurePreserving_flipAll`, `flipAll_mem_formNear`,
   `evenFrame_formNear`), the constant rotations keep the near set (`turnAll`,
   `turnAll_mem_formNear`, `measurePreserving_turnAll`), and THE WEIGHT OF ITS BOUNDARY is
   exponentially small (`sum_legs_sq`, `sq_le_sum_sq_of_boundary`, `abs_selfPot_near_le`,
   `setsNear_subset_formNear`, `formNear_ne_zero`, `boundary_formNear`; `near_of_mem`,
   `formNear_mono`, `norm_formVal_sq`, `measurable_leg_of_chart`, `measurableSet_formNear`,
   `legs`, `abs_legs_le`).
3. THE MEAN OF A NEARLY QUADRATIC FUNCTION OF THE LINKS OF A CLUSTER under the law of all links in a
   coarse field (`goodLinks`, `measurableSet_goodLinks`, `joint_rough_le`, `clusterFrame_formNear`,
   `clusterLaw`, `abs_mean_nearQuadratic_of_links`):

       a number free of the coarse field + q (z, z) + the response of the rest,

   with `z` the coordinates of the lift of the coarse field at the links of the cluster after a
   gauge change that makes them small, and `q` the quadratic function; the linear response of a
   function that all constant rotations keep vanishes (`linPart_rest_eq_zero`).

## The names that this module holds

`norm_linkLog_sub_le`; `abs_co_sub_le`; `dirOf`; `frobInner_dirOf`; `dirOf_mem`; `norm_dirOf_sq`;
`abs_le_norm_dirOf`; `linkLog_eq_dirOf`; `norm_inv_sub_one`; `exp_neg_mul_exp`;
`rho_inv_eq_exp_neg`; `linkLog_inv`; `co_inv`; `exp_mul_exp_sub_le`; `norm_mul_rho`;
`norm_mul_sub_one_le`; `norm_linkLog_mul_mul_sub_le`; `moveBy`; `moveDir`; `moveCo`; `flipAll`;
`flipAll_flipAll`; `measurePreserving_moveBy`; `measurePreserving_flipAll`; `near_of_mem`;
`formVal`; `formNear`; `formNear_mono`; `norm_formVal_sq`; `measurable_leg_of_chart`;
`measurableSet_formNear`; `flipAll_mem_formNear`; `turnAll`; `turnAll_mem_formNear`;
`measurePreserving_turnAll`; `legs`; `evenFrame_formNear`; `abs_legs_le`; `moveFrame_formNear`;
`sum_legs_sq`; `sq_le_sum_sq_of_boundary`; `abs_selfPot_near_le`; `setsNear_subset_formNear`;
`formNear_ne_zero`; `boundary_formNear`; `goodLinks`; `measurableSet_goodLinks`; `joint_rough_le`;
`clusterFrame_formNear`; `clusterLaw`; `abs_mean_nearQuadratic_of_links`; `linPart_rest_eq_zero`.

## The domain of the statement

Every compact connected simple Lie group, every cluster of finitely many links, every continuous
potential of the coarse and the fine link fields that is read as two moves near the unit, every
coarse field.

## From which hypotheses, and what supplies each

The law is that of ALL links off the tree in the coarse field: no fine link is frozen, and the
outside of the cluster is the coarse field alone, with any values far from it. The theorem
`abs_mean_nearQuadratic_of_links` asks:

* `hL`, the chart: `exists_linkChart`, for every compact connected simple Lie group;
* `H`, `hsize`, `hN`, the lifts of the cluster and the two moves: `UnitForm.exists_setLifts` and
  `nearMoves_of_links`, from the second derivative at the unit field through a kernel with weighted
  rows and a floor (`UnitForm`), the third derivative near it, and the locality of the potential
  beyond a cut (`FarPart`);
* `hsym`: `UnitForm.symm`;
* `hτ`, the boundary of the near set: `boundary_formNear`, from the floor of the second derivative
  and a lower bound of the Haar measure of a small ball (`carrier_ball_mass_ge`, a power of the
  radius);
* `hcut`: the linear form that the coarse field puts on the cluster is the second derivative at the
  coordinates of the first move;
* `hσ`, THE SHARE OF THE FIELDS THAT ARE NOT NEAR ROUND THE CLUSTER: a healing of the step for a
  fine weight with the cleaning bound (root 2860);
* `hΨg`: the function is gauge invariant; `hΨq`: the same statement one level before.

## The constants at the values the hypotheses force

With `K` coordinates in the cluster, the second derivative of the order of the sharpness `κ` and
`ϑ₂ = Λ κ^(-1/2)`, `hd` holds from `κ ≥ (864 K Λ³)²` on. The second move is a gauge change of the
first that is constant on the trees held fixed at the finest level, since the function reads the
finest links alone. AGAINST THE QUANTITY THEY STAND BESIDE: the value of the quadratic function at a
near field is of the order of the bound `S₀` of the function, its mean of the order `S₀ / Λ²`, and
the errors are `S₀` times `κ^(-1/2)` up to a power of `log κ`, plus `3 S₀ σ`.

## The row

The module LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D has the mean of a function
of the links at the unit coarse field and its first order. Here the coarse field is not small at the
cluster, and the quadratic part of the function is carried exactly to the lift of the coarse field.

## The controls

With `g`, `h`, `g'`, `h'` the unit the statement is the mean of the function in the coarse field
with no move. With `q = 0` the response of the function is left. The forged claim reads the
quadratic function at the coordinates of the first move in the place of the second.

## The field it works towards

One step of the recursion of the module
ABlockThroughAChainOfMeansReadsARegionAtTheNearFieldsOfEveryDepth4D: the mean of a cell field given
the field of a level is a number plus a quadratic function of the field near the cell plus a small
rest, for the four-point member of the second premise of the end theorem of SU(2) (root 2769).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
  (frobNorm_exp_sub_one_sub_self_le)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D
open Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D
open Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D
open Aperanton.EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D
open Aperanton.TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D (unitOn)

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

/-! ## Section 1. The logarithm of an inverse and of a product near the unit -/

section Link

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

variable {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L} {ϑ₀ ϑ ζ : ℝ}

/-- **(1) `norm_linkLog_sub_le`.** The logarithm of a link near the unit against a small matrix, by
    the exponentials. -/
theorem norm_linkLog_sub_le
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) {g : carrierRange L} (hg : ‖matrixHom L g - 1‖ ≤ ϑ)
    {X : 𝓜} (hX : ‖X‖ ≤ 1 / 10) :
    ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co g - X‖ ≤
      2 * ‖matrixHom L g - NormedSpace.exp X‖ := by
  have hg0 := hg.trans hϑ
  have hA : frobNorm (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) ≤ 1 / 10 := by
    have k := H.log_le _ hg0
    rw [ringNorm_eq_frobNorm] at k
    linarith
  rw [ringNorm_eq_frobNorm] at hX
  have k : 1 / 2 * frobNorm (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g - X) ≤
      frobNorm (NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) -
        NormedSpace.exp X) := (exp_biLipschitz_tenth hA hX).1
  have l0 : NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) =
      matrixHom L g := H.log_eq _ hg0
  rw [l0] at k
  rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
  linarith

/-- **(1) `abs_co_sub_le`.** The coordinates against those of a matrix. -/
theorem abs_co_sub_le (β : Fin (Module.finrank ℝ 𝔤)) (g : carrierRange L) (X : 𝓜) :
    |co β g - frobInner (canonicalLieBasis L β).1 X| ≤
      ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co g - X‖ := by
  rw [co_eq_frobInner L (co := co) β g, ← frobInner_sub_right, ringNorm_eq_frobNorm]
  refine (abs_frobInner_le_frobNorm_mul _ _).trans (le_of_eq ?_)
  rw [(isFrobOrthonormal_canonicalLieBasis L).1 β, one_mul]

/-- **(1) `dirOf`.** The direction with given coordinates. -/
def dirOf (z : Fin (Module.finrank ℝ 𝔤) → ℝ) : 𝓜 := ∑ γ, z γ • (canonicalLieBasis L γ).1

theorem frobInner_dirOf (z : Fin (Module.finrank ℝ 𝔤) → ℝ) (β : Fin (Module.finrank ℝ 𝔤)) :
    frobInner (canonicalLieBasis L β).1 (dirOf L z) = z β :=
  frobInner_orthonormal_linComb (isFrobOrthonormal_canonicalLieBasis L) β z

theorem dirOf_mem (z : Fin (Module.finrank ℝ 𝔤) → ℝ) : dirOf L z ∈ 𝔤 :=
  Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ (canonicalLieBasis L γ).2

theorem norm_dirOf_sq (z : Fin (Module.finrank ℝ 𝔤) → ℝ) : ‖dirOf L z‖ ^ 2 = ∑ β, z β ^ 2 := by
  rw [ringNorm_eq_frobNorm]
  exact frobNorm_linComb_sq (isFrobOrthonormal_canonicalLieBasis L) z

theorem abs_le_norm_dirOf (z : Fin (Module.finrank ℝ 𝔤) → ℝ) (β : Fin (Module.finrank ℝ 𝔤)) :
    |z β| ≤ ‖dirOf L z‖ := by
  rw [ringNorm_eq_frobNorm]
  exact abs_le_frobNorm_linComb (isFrobOrthonormal_canonicalLieBasis L) z β

theorem linkLog_eq_dirOf (g : carrierRange L) :
    linkLog (fun β ↦ (canonicalLieBasis L β).1) co g = dirOf L fun β ↦ co β g := rfl

/-- **(1) `norm_inv_sub_one`.** A link and its inverse are at the same distance from the unit. -/
theorem norm_inv_sub_one (g : carrierRange L) :
    ‖matrixHom L g⁻¹ - 1‖ = ‖matrixHom L g - 1‖ := by
  have e : matrixHom L g⁻¹ - 1 = -(matrixHom L g⁻¹ * (matrixHom L g - 1)) := by
    rw [mul_sub, rho_inv_mul, mul_one, neg_sub]
  rw [e, norm_neg, ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
  exact frobNorm_unitary_mul_left g⁻¹.1 _

/-- The exponential of the negative is the inverse of the exponential. -/
theorem exp_neg_mul_exp {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M] (X : M) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem rho_inv_eq_exp_neg
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    {g : carrierRange L} (hg : ‖matrixHom L g - 1‖ ≤ ϑ₀) :
    matrixHom L g⁻¹ =
      NormedSpace.exp (-linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) := by
  obtain ⟨X, hX⟩ : ∃ X, X = linkLog (fun β ↦ (canonicalLieBasis L β).1) co g := ⟨_, rfl⟩
  have h1 : matrixHom L g = NormedSpace.exp X := by
    rw [hX]
    exact (H.log_eq g hg).symm
  have h2 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := exp_neg_mul_exp X
  rw [← hX]
  calc matrixHom L g⁻¹ = NormedSpace.exp (-X) * NormedSpace.exp X * matrixHom L g⁻¹ := by
        rw [h2, one_mul]
    _ = NormedSpace.exp (-X) * (matrixHom L g * matrixHom L g⁻¹) := by rw [← h1, mul_assoc]
    _ = NormedSpace.exp (-X) := by rw [rho_mul_inv, mul_one]

/-- **(1) `linkLog_inv`.** THE LOGARITHM OF THE INVERSE near the unit is minus the logarithm. -/
theorem linkLog_inv
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) {g : carrierRange L} (hg : ‖matrixHom L g - 1‖ ≤ ϑ) :
    linkLog (fun β ↦ (canonicalLieBasis L β).1) co g⁻¹ =
      -linkLog (fun β ↦ (canonicalLieBasis L β).1) co g := by
  have hXn : ‖-linkLog (fun β ↦ (canonicalLieBasis L β).1) co g‖ ≤ 1 / 10 := by
    rw [norm_neg]
    have k := H.log_le _ (hg.trans hϑ)
    linarith
  have k := norm_linkLog_sub_le L H hϑ hϑ' ((norm_inv_sub_one L g).le.trans hg) hXn
  rw [rho_inv_eq_exp_neg L H (hg.trans hϑ), sub_self, norm_zero, mul_zero] at k
  exact sub_eq_zero.mp (norm_le_zero_iff.mp k)

/-- **(1) `co_inv`.** The coordinates of the inverse near the unit are minus the coordinates. -/
theorem co_inv (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) {g : carrierRange L} (hg : ‖matrixHom L g - 1‖ ≤ ϑ)
    (β : Fin (Module.finrank ℝ 𝔤)) : co β g⁻¹ = -co β g := by
  rw [co_eq_frobInner L (co := co) β g⁻¹, linkLog_inv L H hϑ hϑ' hg,
    co_eq_frobInner L (co := co) β g, ← neg_one_smul ℝ, frobInner_smul_right, neg_one_mul]

/-- **(1) `exp_mul_exp_sub_le`.** The product of two small exponentials against the exponential of
    the sum. -/
theorem exp_mul_exp_sub_le {X Z : 𝓜} (hX : ‖X‖ ≤ 1 / 4) (hZ : ‖Z‖ ≤ 1 / 4) :
    ‖NormedSpace.exp Z * NormedSpace.exp X - NormedSpace.exp (Z + X)‖ ≤
      4 * (‖Z‖ + ‖X‖) ^ 2 := by
  have b : ∀ Y : 𝓜, ‖Y‖ ≤ 1 / 2 → ‖NormedSpace.exp Y - 1 - Y‖ ≤ 2 * ‖Y‖ ^ 2 := fun Y hY ↦ by
    rw [ringNorm_eq_frobNorm] at hY
    rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact frobNorm_exp_sub_one_sub_self_le hY
  have c : ∀ Y : 𝓜, ‖Y‖ ≤ 1 / 2 → ‖NormedSpace.exp Y - 1‖ ≤ 2 * ‖Y‖ := fun Y hY ↦ by
    have e : NormedSpace.exp Y - 1 = (NormedSpace.exp Y - 1 - Y) + Y := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have k := b Y hY
    nlinarith [norm_nonneg Y]
  have e : NormedSpace.exp Z * NormedSpace.exp X - NormedSpace.exp (Z + X) =
      (NormedSpace.exp Z - 1 - Z) + (NormedSpace.exp X - 1 - X) +
        (NormedSpace.exp Z - 1) * (NormedSpace.exp X - 1) -
          (NormedSpace.exp (Z + X) - 1 - (Z + X)) := by noncomm_ring
  have hs : ‖Z + X‖ ≤ ‖Z‖ + ‖X‖ := norm_add_le _ _
  have h1 := b Z (by linarith)
  have h2 := b X (by linarith)
  have h3 := b (Z + X) (by linarith)
  have h4 : ‖(NormedSpace.exp Z - 1) * (NormedSpace.exp X - 1)‖ ≤ 2 * ‖Z‖ * (2 * ‖X‖) :=
    (norm_mul_le _ _).trans (mul_le_mul (c Z (by linarith)) (c X (by linarith)) (norm_nonneg _)
      (mul_nonneg zero_le_two (norm_nonneg _)))
  have h5 : ‖Z + X‖ ^ 2 ≤ (‖Z‖ + ‖X‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  nlinarith

theorem norm_mul_rho (A : 𝓜) (g : carrierRange L) : ‖A * matrixHom L g‖ = ‖A‖ := by
  rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
  exact frobNorm_unitary_mul_right _ g.1

/-- **(1) `norm_mul_sub_one_le`.** The distances of two links from the unit add. -/
theorem norm_mul_sub_one_le (g h : carrierRange L) :
    ‖matrixHom L (g * h) - 1‖ ≤ ‖matrixHom L g - 1‖ + ‖matrixHom L h - 1‖ := by
  have e : matrixHom L (g * h) - 1 =
      (matrixHom L g - 1) * matrixHom L h + (matrixHom L h - 1) := by
    rw [map_mul, sub_mul, one_mul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul_rho]

/-- **(1) `norm_linkLog_mul_mul_sub_le`.** THE LOGARITHM OF A LINK MULTIPLIED ON BOTH SIDES WITH
    ELEMENTS NEAR THE UNIT is the sum of the three logarithms, within the square of their size. -/
theorem norm_linkLog_mul_mul_sub_le
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    {g x h : carrierRange L} (hg : ‖matrixHom L g - 1‖ ≤ ζ) (hh : ‖matrixHom L h - 1‖ ≤ ζ)
    (hx : ‖matrixHom L x - 1‖ ≤ ϑ) (h1 : 2 * ζ + ϑ ≤ ϑ₀) (h2 : 2 * ζ + ϑ ≤ 1 / 20) :
    ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co (g * x * h) -
        (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g +
          linkLog (fun β ↦ (canonicalLieBasis L β).1) co x +
            linkLog (fun β ↦ (canonicalLieBasis L β).1) co h)‖ ≤ 16 * (4 * ζ + 2 * ϑ) ^ 2 := by
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans hg
  have hϑ0 : 0 ≤ ϑ := (norm_nonneg _).trans hx
  have ng := hg.trans (by linarith : ζ ≤ ϑ₀)
  have nh := hh.trans (by linarith : ζ ≤ ϑ₀)
  have nx := hx.trans (by linarith : ϑ ≤ ϑ₀)
  have lg := H.log_le g ng
  have lh := H.log_le h nh
  have lx := H.log_le x nx
  have eg : NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co g) =
      matrixHom L g := H.log_eq g ng
  have eh : NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co h) =
      matrixHom L h := H.log_eq h nh
  have ex' : NormedSpace.exp (linkLog (fun β ↦ (canonicalLieBasis L β).1) co x) =
      matrixHom L x := H.log_eq x nx
  obtain ⟨U, hU⟩ : ∃ U, U = linkLog (fun β ↦ (canonicalLieBasis L β).1) co g := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = linkLog (fun β ↦ (canonicalLieBasis L β).1) co x := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = linkLog (fun β ↦ (canonicalLieBasis L β).1) co h := ⟨_, rfl⟩
  rw [← hU] at lg eg ⊢
  rw [← hW] at lh eh ⊢
  rw [← hX] at lx ex' ⊢
  have hn : ‖matrixHom L (g * x * h) - 1‖ ≤ 2 * ζ + ϑ := by
    have k1 := norm_mul_sub_one_le L (g * x) h
    have k2 := norm_mul_sub_one_le L g x
    linarith
  have hUX := norm_add_le U X
  have hUXW := norm_add_le (U + X) W
  have k1 := norm_linkLog_sub_le L H h1 h2 hn (X := U + X + W) (by linarith)
  have k2 := exp_mul_exp_sub_le L (X := X) (Z := U) (by linarith) (by linarith)
  have k3 := exp_mul_exp_sub_le L (X := W) (Z := U + X) (by linarith) (by linarith)
  have e : matrixHom L (g * x * h) - NormedSpace.exp (U + X + W) =
      (NormedSpace.exp U * NormedSpace.exp X - NormedSpace.exp (U + X)) * matrixHom L h +
        (NormedSpace.exp (U + X) * NormedSpace.exp W - NormedSpace.exp (U + X + W)) := by
    rw [map_mul, map_mul, ← eg, ← ex', eh, sub_mul]
    abel
  have k4 : ‖matrixHom L (g * x * h) - NormedSpace.exp (U + X + W)‖ ≤
      4 * (‖U‖ + ‖X‖) ^ 2 + 4 * (‖U + X‖ + ‖W‖) ^ 2 := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ k3)
    rw [norm_mul_rho]
    exact k2
  have k5 : (‖U‖ + ‖X‖) ^ 2 ≤ (4 * ζ + 2 * ϑ) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith) 2
  have k6 : (‖U + X‖ + ‖W‖) ^ 2 ≤ (4 * ζ + 2 * ϑ) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith) 2
  linarith

end Link

/-! ## Section 2. The links of a cluster moved, reflected and turned -/

section Cluster

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

variable {A₀ C Fo : Type*} [Fintype A₀] [Fintype C]
  {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L} {ϑ₀ ϑ ζ : ℝ}
  {g h : A₀ → C → carrierRange L} {c : Fo → A₀ × C → ℝ} {m s s₁ δ : ℝ}

/-- **(2) `moveBy`.** The links of a cluster multiplied from the left with the elements `g` and
    from the right with the elements `h`. -/
def moveBy (g h x : A₀ → C → carrierRange L) : A₀ → C → carrierRange L :=
  fun a k ↦ g a k * x a k * h a k

/-- **(2) `moveDir`.** The direction of such a move at one link: the sum of the two logarithms. -/
def moveDir (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ)
    (g h : A₀ → C → carrierRange L) (ℓ : A₀ × C) : 𝓜 :=
  linkLog (fun β ↦ (canonicalLieBasis L β).1) co (g ℓ.1 ℓ.2) +
    linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h ℓ.1 ℓ.2)

/-- **(2) `moveCo`.** Its coordinates. -/
def moveCo (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ)
    (g h : A₀ → C → carrierRange L) (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : ℝ :=
  co i.2.2 (g i.1 i.2.1) + co i.2.2 (h i.1 i.2.1)

/-- **(2) `flipAll`.** All links of a cluster inverted. -/
def flipAll (x : A₀ → C → carrierRange L) : A₀ → C → carrierRange L := fun a k ↦ (x a k)⁻¹

theorem flipAll_flipAll (x : A₀ → C → carrierRange L) : flipAll L (flipAll L x) = x :=
  funext fun a ↦ funext fun k ↦ inv_inv (x a k)

theorem measurePreserving_moveBy (g h : A₀ → C → carrierRange L) :
    MeasurePreserving (moveBy L g h)
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L)) :=
  measurePreserving_pi (f := fun (a : A₀) (u : C → carrierRange L) (k : C) ↦
      g a k * u k * h a k) _ _ fun a ↦
    measurePreserving_pi (f := fun (k : C) (y : carrierRange L) ↦ g a k * y * h a k) _ _
      fun k ↦ (measurePreserving_mul_right (probHaar (carrierRange L)) (h a k)).comp
        (measurePreserving_mul_left (probHaar (carrierRange L)) (g a k))

theorem measurePreserving_flipAll :
    MeasurePreserving (flipAll L : (A₀ → C → carrierRange L) → A₀ → C → carrierRange L)
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L)) :=
  measurePreserving_pi (f := fun (_ : A₀) (u : C → carrierRange L) (k : C) ↦ (u k)⁻¹) _ _
    fun _ ↦ measurePreserving_pi (f := fun (_ : C) (g : carrierRange L) ↦ g⁻¹) _ _
      fun _ ↦ Measure.measurePreserving_inv (probHaar (carrierRange L))

theorem near_of_mem {x : A₀ → C → carrierRange L} (hx : x ∈ setsNear L A₀ C ϑ) (a : A₀) (k : C) :
    ‖matrixHom L (x a k) - 1‖ ≤ ϑ := hx a (Set.mem_univ a) k (Set.mem_univ k)

/-- **(2) `formVal`.** A linear form of the logarithms of the links of a cluster; the boundary of a
    plaquette is one. -/
def formVal (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (c : Fo → A₀ × C → ℝ)
    (x : A₀ → C → carrierRange L) (p : Fo) : 𝓜 :=
  ∑ ℓ : A₀ × C, c p ℓ • linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x ℓ.1 ℓ.2)

/-- **(2) `formNear`.** The fields of a cluster whose links are within `ϑ` of the unit and at whose
    logarithms the linear forms `c p` have a size of at most `s`. -/
def formNear (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (c : Fo → A₀ × C → ℝ)
    (ϑ s : ℝ) : Set (A₀ → C → carrierRange L) :=
  {x | x ∈ setsNear L A₀ C ϑ ∧ ∀ p, ‖formVal L co c x p‖ ≤ s}

theorem formNear_mono {ϑ' s' : ℝ} (h1 : ϑ ≤ ϑ') (h2 : s ≤ s') :
    formNear L co c ϑ s ⊆ formNear L co c ϑ' s' := fun _ hx ↦
  ⟨fun a ha k hk ↦ (hx.1 a ha k hk).trans h1, fun p ↦ (hx.2 p).trans h2⟩

/-- The size of a form through the coordinates. -/
theorem norm_formVal_sq (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ)
    (c : Fo → A₀ × C → ℝ) (x : A₀ → C → carrierRange L) (p : Fo) :
    ‖formVal L co c x p‖ ^ 2 = ∑ β, (∑ ℓ : A₀ × C, c p ℓ * co β (x ℓ.1 ℓ.2)) ^ 2 := by
  have e : formVal L co c x p = dirOf L fun β ↦ ∑ ℓ : A₀ × C, c p ℓ * co β (x ℓ.1 ℓ.2) := by
    unfold formVal linkLog dirOf
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_smul.symm
  rw [e, norm_dirOf_sq]

theorem measurable_leg_of_chart
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) :
    Measurable fun x : A₀ → C → carrierRange L ↦ co i.2.2 (x i.1 i.2.1) :=
  (H.co_meas i.2.2).comp ((measurable_pi_apply i.2.1).comp (measurable_pi_apply i.1))

theorem measurableSet_formNear [Countable Fo]
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) (ϑ s : ℝ) :
    MeasurableSet (formNear L co c ϑ s) := by
  have hm : ∀ p, Measurable fun x : A₀ → C → carrierRange L ↦ ‖formVal L co c x p‖ := fun p ↦ by
    have e : (fun x : A₀ → C → carrierRange L ↦ ‖formVal L co c x p‖) = fun x ↦
        Real.sqrt (∑ β, (∑ ℓ : A₀ × C, c p ℓ * co β (x ℓ.1 ℓ.2)) ^ 2) := funext fun x ↦ by
      rw [← norm_formVal_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [e]
    exact (Finset.measurable_fun_sum _ fun β _ ↦ (Finset.measurable_fun_sum _ fun ℓ _ ↦
      (measurable_leg_of_chart L H (ℓ.1, (ℓ.2, β))).const_mul (c p ℓ)).pow_const 2).sqrt
  have e : formNear L co c ϑ s = setsNear L A₀ C ϑ ∩ ⋂ p, {x | ‖formVal L co c x p‖ ≤ s} := by
    ext x
    simp only [formNear, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  exact (measurableSet_setsNear L ϑ).inter (MeasurableSet.iInter fun p ↦
    measurableSet_le (hm p) measurable_const)

/-- **(2) `flipAll_mem_formNear`.** The reflection keeps these near sets. -/
theorem flipAll_mem_formNear
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) (x : A₀ → C → carrierRange L) :
    flipAll L x ∈ formNear L co c ϑ s ↔ x ∈ formNear L co c ϑ s := by
  have one : ∀ y : A₀ → C → carrierRange L, y ∈ formNear L co c ϑ s →
      flipAll L y ∈ formNear L co c ϑ s := fun y hy ↦ by
    refine ⟨fun a ha k hk ↦ (norm_inv_sub_one L (y a k)).le.trans (hy.1 a ha k hk), fun p ↦ ?_⟩
    have e : formVal L co c (flipAll L y) p = -formVal L co c y p := by
      unfold formVal
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      change c p ℓ • linkLog (fun β ↦ (canonicalLieBasis L β).1) co (y ℓ.1 ℓ.2)⁻¹ = _
      rw [linkLog_inv L H hϑ hϑ' (near_of_mem L hy.1 ℓ.1 ℓ.2), smul_neg]
    rw [e, norm_neg]
    exact hy.2 p
  refine ⟨fun h ↦ ?_, one x⟩
  have k := one _ h
  rwa [flipAll_flipAll] at k

/-- **(2) `turnAll`.** A constant rotation of all links of a cluster. -/
def turnAll (h : carrierRange L) (x : A₀ → C → carrierRange L) : A₀ → C → carrierRange L :=
  fun a ↦ rotField h (x a)

/-- **(2) `turnAll_mem_formNear`.** The constant rotations keep these near sets. -/
theorem turnAll_mem_formNear
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20) (h : carrierRange L) (x : A₀ → C → carrierRange L) :
    turnAll L h x ∈ formNear L co c ϑ s ↔ x ∈ formNear L co c ϑ s := by
  have e : ∀ p, x ∈ setsNear L A₀ C ϑ →
      ‖formVal L co c (turnAll L h x) p‖ = ‖formVal L co c x p‖ := fun p hx ↦ by
    have e1 : formVal L co c (turnAll L h x) p = h.1.1 * formVal L co c x p * h.1.1ᴴ := by
      unfold formVal
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      change c p ℓ • linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h * x ℓ.1 ℓ.2 * h⁻¹) = _
      rw [linkLog_conj L H hϑ hϑ' h (near_of_mem L hx ℓ.1 ℓ.2), Matrix.mul_smul,
        Matrix.smul_mul]
    rw [e1, ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact frobNorm_conj L h _
  have e0 : turnAll L h x ∈ setsNear L A₀ C ϑ ↔ x ∈ setsNear L A₀ C ϑ :=
    Set.ext_iff.mp (preimage_setsNear L h ϑ) x
  exact ⟨fun k ↦ ⟨e0.mp k.1, fun p ↦ (e p (e0.mp k.1)).symm.le.trans (k.2 p)⟩,
    fun k ↦ ⟨e0.mpr k.1, fun p ↦ (e p k.1).le.trans (k.2 p)⟩⟩

theorem measurePreserving_turnAll (h : carrierRange L) :
    MeasurePreserving (turnAll L h : (A₀ → C → carrierRange L) → A₀ → C → carrierRange L)
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L)) :=
  measurePreserving_pi (f := fun _ : A₀ ↦ (rotField h : (C → carrierRange L) → _)) _ _
    fun _ ↦ measurePreserving_rotField L h

/-- **(2) `legs`.** The coordinates of the links of a cluster. -/
abbrev legs (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) :
    A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → (A₀ → C → carrierRange L) → ℝ :=
  fun i x ↦ co i.2.2 (x i.1 i.2.1)

/-- **(2) `evenFrame_formNear`.** THE REFLECTION OF ALL LINKS changes the sign of all coordinates
    and keeps the law, the near set and every quadratic potential of the coordinates. -/
theorem evenFrame_formNear
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hϑ : ϑ ≤ ϑ₀) (hϑ' : ϑ ≤ 1 / 20)
    (q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ) :
    EvenFrame (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (formNear L co c ϑ s) (selfPot q (legs L co)) (legs L co) (flipAll L) where
  pres := measurePreserving_flipAll L
  near := flipAll_mem_formNear L H hϑ hϑ'
  odd i _ hx := co_inv L H hϑ hϑ' (near_of_mem L hx.1 i.1 i.2.1) i.2.2
  pot x hx := by
    have e : (fun i : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) ↦ legs L co i (flipAll L x)) =
        fun i ↦ -legs L co i x := funext fun i ↦
      co_inv L H hϑ hϑ' (near_of_mem L hx.1 i.1 i.2.1) i.2.2
    rw [selfPot_eq, selfPot_eq, e, quadOf_neg_neg]

/-- **(2) `abs_legs_le`.** The size of the coordinates of a near field. -/
theorem abs_legs_le
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) (hϑ : ϑ ≤ ϑ₀)
    {x : A₀ → C → carrierRange L} (hx : x ∈ setsNear L A₀ C ϑ)
    (i : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : |legs L co i x| ≤ 2 * ϑ := by
  have k := near_of_mem L hx i.1 i.2.1
  exact (H.co_le i.2.2 _ (k.trans hϑ)).trans (by linarith)

/-- **(2) `moveFrame_formNear`.** THE MOVE OF A CLUSTER BY ELEMENTS NEAR THE UNIT adds their
    coordinates to the coordinates of the links, within the square of the radius, and takes the near
    sets cut by linear forms into each other. -/
theorem moveFrame_formNear [Countable Fo]
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (hg : ∀ a k, ‖matrixHom L (g a k) - 1‖ ≤ ζ) (hh : ∀ a k, ‖matrixHom L (h a k) - 1‖ ≤ ζ)
    (hζ0 : 0 ≤ ζ) (hζ : 8 * ζ ≤ ϑ) (h1 : 2 * ϑ ≤ ϑ₀) (h2 : 2 * ϑ ≤ 1 / 20)
    (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m) (hs : ∀ p, ‖∑ ℓ, c p ℓ • moveDir L co g h ℓ‖ ≤ s₁)
    (hδ0 : 0 ≤ δ) (hδ : s₁ + m * (144 * ϑ ^ 2) ≤ δ) :
    MoveFrame (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (formNear L co c ϑ s) (formNear L co c (ϑ - 2 * ζ) (s - δ))
      (formNear L co c (ϑ + 2 * ζ) (s + δ)) (legs L co) (moveBy L g h) (moveCo L co g h) (3 * ϑ)
      (144 * ϑ ^ 2) := by
  have hϑ0 : 0 ≤ ϑ := by linarith
  have hsq : 16 * (4 * ζ + 2 * (ϑ + 2 * ζ)) ^ 2 ≤ 144 * ϑ ^ 2 := by nlinarith
  -- the logarithms of the moved links
  have hmove : ∀ x : A₀ → C → carrierRange L, x ∈ setsNear L A₀ C (ϑ + 2 * ζ) → ∀ ℓ : A₀ × C,
      ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co (moveBy L g h x ℓ.1 ℓ.2) -
        (moveDir L co g h ℓ + linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x ℓ.1 ℓ.2))‖ ≤
          144 * ϑ ^ 2 := fun x hx ℓ ↦ by
    have k := norm_linkLog_mul_mul_sub_le L H (hg ℓ.1 ℓ.2) (hh ℓ.1 ℓ.2)
      (near_of_mem L hx ℓ.1 ℓ.2) (by linarith) (by linarith)
    have e : moveDir L co g h ℓ + linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x ℓ.1 ℓ.2) =
        linkLog (fun β ↦ (canonicalLieBasis L β).1) co (g ℓ.1 ℓ.2) +
          linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x ℓ.1 ℓ.2) +
            linkLog (fun β ↦ (canonicalLieBasis L β).1) co (h ℓ.1 ℓ.2) := by
      unfold moveDir
      abel
    rw [e]
    exact k.trans hsq
  -- the linear forms at the moved links
  have hform : ∀ x : A₀ → C → carrierRange L, x ∈ setsNear L A₀ C (ϑ + 2 * ζ) → ∀ p,
      ‖formVal L co c (moveBy L g h x) p - formVal L co c x p‖ ≤ δ := fun x hx p ↦ by
    have e : formVal L co c (moveBy L g h x) p - formVal L co c x p =
        ∑ ℓ, c p ℓ • moveDir L co g h ℓ + ∑ ℓ : A₀ × C, c p ℓ •
          (linkLog (fun β ↦ (canonicalLieBasis L β).1) co (moveBy L g h x ℓ.1 ℓ.2) -
            (moveDir L co g h ℓ +
              linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x ℓ.1 ℓ.2))) := by
      unfold formVal
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← smul_sub, ← smul_add]
      exact congrArg _ (by abel)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (hs p) ?_).trans hδ)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦
      (?_ : _ ≤ |c p ℓ| * (144 * ϑ ^ 2))).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hmove x hx ℓ) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hm p) (by positivity)
  have hback : ∀ x : A₀ → C → carrierRange L, moveBy L g h x ∈ setsNear L A₀ C ϑ →
      x ∈ setsNear L A₀ C (ϑ + 2 * ζ) := fun x hx a _ k _ ↦ by
    have k1 : ‖matrixHom L (g a k * x a k * h a k) - 1‖ ≤ ϑ := near_of_mem L hx a k
    have k2 := norm_mul_sub_one_le L ((g a k)⁻¹ * (g a k * x a k * h a k)) (h a k)⁻¹
    have k3 := norm_mul_sub_one_le L (g a k)⁻¹ (g a k * x a k * h a k)
    have e : (g a k)⁻¹ * (g a k * x a k * h a k) * (h a k)⁻¹ = x a k := by group
    rw [e, norm_inv_sub_one] at k2
    rw [norm_inv_sub_one] at k3
    have k4 := hg a k
    have k5 := hh a k
    change ‖matrixHom L (x a k) - 1‖ ≤ ϑ + 2 * ζ
    linarith
  refine ⟨measurePreserving_moveBy L g h, measurableSet_formNear L H _ _,
    measurableSet_formNear L H _ _, measurableSet_formNear L H _ _,
    formNear_mono L (by linarith) (by linarith), formNear_mono L (by linarith) (by linarith),
    fun x hx ↦ ⟨fun a _ k _ ↦ ?_, fun p ↦ ?_⟩, fun x hx ↦ ⟨hback x hx.1, fun p ↦ ?_⟩,
    fun i x hx ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, by linarith, by positivity⟩
  · change ‖matrixHom L (g a k * x a k * h a k) - 1‖ ≤ ϑ
    have k1 := near_of_mem L hx.1 a k
    have k2 := norm_mul_sub_one_le L (g a k * x a k) (h a k)
    have k3 := norm_mul_sub_one_le L (g a k) (x a k)
    have k4 := hg a k
    have k5 := hh a k
    linarith
  · have k1 := hform x (fun a ha k hk ↦ (hx.1 a ha k hk).trans (by linarith)) p
    have k2 := hx.2 p
    have k3 := norm_add_le (formVal L co c (moveBy L g h x) p - formVal L co c x p)
      (formVal L co c x p)
    rw [sub_add_cancel] at k3
    linarith
  · have k1 := hform x (hback x hx.1) p
    have k2 := hx.2 p
    have k3 := norm_sub_le (formVal L co c (moveBy L g h x) p)
      (formVal L co c (moveBy L g h x) p - formVal L co c x p)
    rw [sub_sub_cancel] at k3
    linarith
  · exact (abs_legs_le L H (by linarith) hx.1 i).trans (by linarith)
  · have k1 := (H.co_le i.2.2 _ ((hg i.1 i.2.1).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (hg i.1 i.2.1) zero_le_two)
    have k2 := (H.co_le i.2.2 _ ((hh i.1 i.2.1).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (hh i.1 i.2.1) zero_le_two)
    exact (abs_add_le _ _).trans (by linarith)
  · have k1 := abs_co_sub_le L (co := co) i.2.2 (moveBy L g h x i.1 i.2.1)
      (moveDir L co g h (i.1, i.2.1) +
        linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x i.1 i.2.1))
    have k2 : frobInner (canonicalLieBasis L i.2.2).1 (moveDir L co g h (i.1, i.2.1) +
        linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x i.1 i.2.1)) =
          moveCo L co g h i + legs L co i x := by
      unfold moveDir moveCo
      rw [frobInner_add_right, frobInner_add_right, ← co_eq_frobInner, ← co_eq_frobInner,
        ← co_eq_frobInner]
    rw [k2] at k1
    exact k1.trans (hmove x hx.1 (i.1, i.2.1))

/-- **(2) `sum_legs_sq`.** The sum of the squares of all coordinates, link by link. -/
theorem sum_legs_sq (x : A₀ → C → carrierRange L) :
    ∑ i, legs L co i x ^ 2 = ∑ a : A₀, ∑ k : C,
      ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x a k)‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ (Fintype.sum_prod_type _).trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ (norm_dirOf_sq L fun β ↦ co β (x a k)).symm

/-- **(2) `sq_le_sum_sq_of_boundary`.** At the boundary of a near set the coordinates are not
    small. -/
theorem sq_le_sum_sq_of_boundary
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    {ϑ₂ s₂ : ℝ} (h1 : ϑ₂ ≤ ϑ₀) (h2 : ϑ₂ ≤ 1 / 20) (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ ϑ) (hr2 : m * r ≤ s) {x : A₀ → C → carrierRange L}
    (hx : x ∈ formNear L co c ϑ₂ s₂ \ formNear L co c ϑ s) :
    r ^ 2 ≤ ∑ i, legs L co i x ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hone : ∀ ℓ : A₀ × C,
      ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x ℓ.1 ℓ.2)‖ ≤ r := fun ℓ ↦ by
    rw [sum_legs_sq] at hcon
    have p1 := Finset.single_le_sum (f := fun k ↦
      ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x ℓ.1 k)‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ ℓ.2)
    have p2 := Finset.single_le_sum (f := fun a ↦ ∑ k,
      ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x a k)‖ ^ 2)
      (fun a _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Finset.mem_univ ℓ.1)
    exact le_of_sq_le_sq ((p1.trans p2).trans hcon.le) hr0
  refine hx.2 ⟨fun a _ k _ ↦ ?_, fun p ↦ ?_⟩
  · have hn := near_of_mem L hx.1.1 a k
    have e4 : ‖linkLog (fun β ↦ (canonicalLieBasis L β).1) co (x a k)‖ ≤ 1 / 10 :=
      (H.log_le _ (hn.trans h1)).trans (by linarith)
    have e5 := H.exp_near _ (H.log_mem (x a k)) e4
    rw [H.log_eq _ (hn.trans h1)] at e5
    exact e5.trans (by linarith [hone (a, k)])
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦
      (?_ : _ ≤ |c p ℓ| * r)).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hone ℓ) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hm p) hr0).trans hr2

theorem abs_selfPot_near_le
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) (hϑ : ϑ ≤ ϑ₀)
    (hϑ0 : 0 ≤ ϑ)
    (q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ)
    {x : A₀ → C → carrierRange L} (hx : x ∈ setsNear L A₀ C ϑ) :
    |selfPot q (legs L co) x| ≤ massOf q * (2 * ϑ * (2 * ϑ)) / 2 := by
  rw [selfPot_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have k := abs_quadOf_le q (abs_legs_le L H hϑ hx) (abs_legs_le L H hϑ hx) (by linarith)
  linarith

/-- **(2) `setsNear_subset_formNear`.** The fields within a small radius of the unit lie in the near
    set. -/
theorem setsNear_subset_formNear
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) (hϑ : ϑ ≤ ϑ₀)
    (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m) {r₃ : ℝ} (hr3 : r₃ ≤ ϑ) (hr30 : 0 ≤ r₃)
    (hr3' : m * (2 * r₃) ≤ s) : setsNear L A₀ C r₃ ⊆ formNear L co c ϑ s := fun x hx ↦
  ⟨fun a ha k hk ↦ (hx a ha k hk).trans hr3, fun p ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦
      (?_ : _ ≤ |c p ℓ| * (2 * r₃))).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      have k := near_of_mem L hx ℓ.1 ℓ.2
      exact mul_le_mul_of_nonneg_left ((H.log_le _ (k.trans (hr3.trans hϑ))).trans
        (by linarith)) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hm p) (by linarith)).trans hr3'⟩

/-- **(2) `formNear_ne_zero`.** The near set is not null. -/
theorem formNear_ne_zero
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) (hϑ0 : 0 < ϑ)
    (hϑ : ϑ ≤ ϑ₀) (hs0 : 0 < s) (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m) :
    (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (formNear L co c ϑ s) ≠ 0 := by
  have hd : 0 < 2 * (|m| + 1) := by positivity
  obtain ⟨r₃, hr⟩ : ∃ r₃, r₃ = min ϑ (s / (2 * (|m| + 1))) := ⟨_, rfl⟩
  have h0 : 0 < r₃ := by
    rw [hr]
    exact lt_min hϑ0 (div_pos hs0 hd)
  have h1 : r₃ ≤ ϑ := by
    rw [hr]
    exact min_le_left _ _
  have h2 : r₃ * (2 * (|m| + 1)) ≤ s := by
    rw [hr]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans
      (div_mul_cancel₀ s hd.ne').le
  have h3 : m * (2 * r₃) ≤ s := by nlinarith [le_abs_self m, abs_nonneg m]
  have h4 : (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (setsNear L A₀ C r₃) ≠ 0 := by
    unfold setsNear
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      nearOn_ne_zero (unitaryHom_matrixHom L).cont h0 _
  exact fun h ↦ h4 (measure_mono_null (setsNear_subset_formNear L H hϑ hm h1 h0.le h3) h)

/-- **(2) `boundary_formNear`.** THE WEIGHT OF THE BOUNDARY OF A NEAR SET against the whole: with
    the quadratic potential at least `c₀ / 2` times the square of the coordinates, exponentially
    small in `c₀` times the square of the radius `r`. The number `v` is a lower bound of the measure
    of the fields within `r₃` of the unit. -/
theorem boundary_formNear [Countable Fo]
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    {ϑ₁ ϑ₂ s₀ s₂ : ℝ} (h1 : ϑ₂ ≤ ϑ₀) (h2 : ϑ₂ ≤ 1 / 20) (h3 : ϑ ≤ ϑ₂)
    (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ ϑ₁) (hr2 : m * r ≤ s₀)
    {q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hq : ∀ y, c₀ * ∑ i, y i ^ 2 ≤ quadOf q y y) {r₃ v : ℝ} (hr3 : r₃ ≤ ϑ)
    (hr30 : 0 ≤ r₃) (hr3' : m * (2 * r₃) ≤ s) (hv : 0 < v)
    (hv' : v ≤ (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L)).real
      (setsNear L A₀ C r₃)) :
    ∫ x in formNear L co c ϑ₂ s₂ \ formNear L co c ϑ₁ s₀, Real.exp (-selfPot q (legs L co) x)
          ∂(Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L)) ≤
      Real.exp (massOf q * (2 * r₃ * (2 * r₃)) / 2 - c₀ * r ^ 2 / 2) / v *
        nearNum (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
          (formNear L co c ϑ s) (selfPot q (legs L co)) := by
  have hf : ∀ i, Measurable (legs L co i : (A₀ → C → carrierRange L) → ℝ) :=
    measurable_leg_of_chart L H
  refine boundary_le (measurableSet_setsNear L r₃)
    (setsNear_subset_formNear L H (h3.trans h1) hm hr3 hr30 hr3')
    (integrableOn_exp_neg (measurableSet_formNear L H _ _)
      (TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D.measurable_selfPot hf q)
      fun x hx ↦ abs_selfPot_near_le L H (h3.trans h1) (hr30.trans hr3) q hx.1)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hv hv'
  · have k1 := hq fun i ↦ legs L co i x
    have k2 := mul_le_mul_of_nonneg_left
      (sq_le_sum_sq_of_boundary L H h1 h2 hm hr0 hr1 hr2 hx) hc₀
    rw [selfPot_eq]
    linarith
  · exact (le_abs_self _).trans
      (abs_selfPot_near_le L H ((hr3.trans h3).trans h1) hr30 q hx)

end Cluster

/-! ## Section 3. The mean of a nearly quadratic function of a cluster of links -/

section Mean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

variable {A₀ C I J₀ Fo : Type*} [Fintype A₀] [Fintype C] [Fintype I] [Fintype J₀]
  [DecidableEq A₀] [DecidableEq C] [DecidableEq I] [Countable Fo]
  {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L}
  {S Λ Λ' : Finset I} {Λ₀ : Finset J₀}
  {P : (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {ι : A₀ × C → I}
  {E : A₀ × (C × Fin (Module.finrank ℝ (lieTangent (carrierRange L)
    (isClosed_carrierRange L)))) → (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
      (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
  {w : (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
  {g h g' h' : A₀ → C → carrierRange L} {c : Fo → A₀ × C → ℝ}
  {ϑ₀ ϑ₁ ϑ₂ r ζ m s s₁ δ η η₁ ε σ τ : ℝ}

/-- **(3) `goodLinks`.** The link fields within `ϑ` of the unit round a cluster whose links in the
    cluster are near. -/
def goodLinks (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (c : Fo → A₀ × C → ℝ)
    (ι : A₀ × C → I) (Λ : Set I) (ϑ s : ℝ) : Set (I → carrierRange L) :=
  {U | U ∈ nearOn (matrixHom L) ϑ Λ ∧ (fun a k ↦ U (ι (a, k))) ∈ formNear L co c ϑ s}

theorem measurableSet_goodLinks
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) (Λ : Set I)
    (ϑ s : ℝ) : MeasurableSet (goodLinks L co c ι Λ ϑ s) := by
  have hm : Measurable fun (U : I → carrierRange L) (a : A₀) (k : C) ↦ U (ι (a, k)) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
  exact (measurableSet_nearOn (unitaryHom_matrixHom L).cont ϑ Λ).inter
    (hm (measurableSet_formNear L H ϑ s))

/-- **(3) `joint_rough_le`.** The fields of the cluster and the integrated links are near but on an
    event whose probability is at most that of the fields that are not good, under the law of the
    links. -/
theorem joint_rough_le
    (hL : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (H : SetFrame 𝔤 (fun β ↦ (canonicalLieBasis L β).1) ι S Λ Λ' Λ₀ E w) (hP : Continuous P)
    (V : J₀ → 𝓜) (hr : r ≤ 1 / 10) (hϑ : 2 * ϑ₂ + 2 * r ≤ ϑ₁) (hϑ₂ : 0 < ϑ₂)
    (hsize : ∀ x : A₀ → C → carrierRange L, (∀ a k, ‖matrixHom L (x a k) - 1‖ ≤ ϑ₂) →
      ‖movedDir co E w x‖ ≤ r) :
    (jointLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
        (Measure.pi fun _ : I ↦ probHaar (carrierRange L)) fun p ↦ P (V, unitOn S (matrixHom L)
          (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p))).real
      (formNear L co c ϑ₂ s ×ˢ nearOn (matrixHom L) ϑ₁ (Λ : Set I))ᶜ ≤
      (linkLaw (probHaar (carrierRange L)) fun U ↦ P (V, unitOn S (matrixHom L) U)).real
        (goodLinks L co c ι (Λ : Set I) ϑ₂ s)ᶜ := by
  have hρ := (unitaryHom_matrixHom L).cont
  have ht := measurable_shiftOf hL H
  have hθ := measurePreserving_shifted (S := S) hρ hP H.inj ht V
  have F := (manyFrame_links (S := S) (s := fun (_ : A₀) (_ : C → carrierRange L) ↦ 0) (b := 0)
    hρ hP H.inj ht V (fun _ ↦ measurable_const) (fun _ _ _ ↦ by rw [abs_zero]) hϑ₂ ϑ₁
    (Λ : Set I)).frame
  have := isProbabilityMeasure_jointLaw F
  have e1 := hθ.measure_preimage
    (measurableSet_goodLinks L hL (c := c) (ι := ι) (Λ : Set I) ϑ₂ s).compl.nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← e1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p hp hp' ↦ hp ?_)
  have hown : (fun (a : A₀) (k : C) ↦ movedGlue ι
      (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p (ι (a, k))) = p.1 :=
    funext fun a ↦ funext fun k ↦ glue_own H.inj _ _ (a, k)
  have hx : p.1 ∈ formNear L co c ϑ₂ s := by
    have k := hp'.2
    rwa [hown] at k
  refine ⟨hx, fun e he ↦ ?_⟩
  have k := hp'.1 e he
  have h' : ∀ q, ι q ≠ e := fun q hq ↦ H.own_rest q (by
    rw [hq]
    exact he)
  obtain ⟨y, hy⟩ : ∃ y, y = shiftOf ex Λ' (movedDir co E w p.1).2 e := ⟨_, rfl⟩
  have e2 : movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p e = p.2 e * y := by
    rw [hy]
    exact glue_off _ _ h'
  rw [e2] at k
  have hn := hsize p.1 fun a k ↦ near_of_mem L hx.1 a k
  have hy1 : ‖matrixHom L y⁻¹ - 1‖ ≤ 2 * r := by
    rw [norm_inv_sub_one, hy]
    unfold shiftOf
    by_cases he' : e ∈ Λ'
    · rw [ite_eq_left he']
      exact hL.near_ex (movedDir_mem H p.1 e)
        (((norm_le_pi_norm _ e).trans (norm_snd_le _)).trans hn) hr
    · rw [ite_eq_right he', map_one, sub_self, norm_zero]
      linarith [(norm_nonneg _).trans hn]
  have e3 : matrixHom L (p.2 e) = matrixHom L (p.2 e * y) * matrixHom L y⁻¹ := by
    rw [← map_mul, mul_inv_cancel_right]
  change ‖matrixHom L (p.2 e) - 1‖ ≤ ϑ₁
  rw [e3]
  exact near_mul_le k hy1 hr hϑ

/-- **(3) `clusterFrame_formNear`.** A cluster of links with a near set cut by linear forms. -/
theorem clusterFrame_formNear
    (hL : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (H : SetFrame 𝔤 (fun β ↦ (canonicalLieBasis L β).1) ι S Λ Λ' Λ₀ E w) (hP : Continuous P)
    (V : J₀ → 𝓜) (hϑ₂ : 0 < ϑ₂) (hϑ₂0 : ϑ₂ ≤ ϑ₀) (hs0 : 0 < s) (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m)
    (q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ)
    (ϑ₁ : ℝ) :
    ClusterFrame (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
      (Measure.pi fun _ : I ↦ probHaar (carrierRange L))
      (fun p ↦ P (V, unitOn S (matrixHom L)
        (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p)))
      (formNear L co c ϑ₂ s) (nearOn (matrixHom L) ϑ₁ (Λ : Set I)) (selfPot q (legs L co)) := by
  have F := (manyFrame_links (S := S) (s := fun (_ : A₀) (_ : C → carrierRange L) ↦ 0) (b := 0)
    (unitaryHom_matrixHom L).cont hP H.inj (measurable_shiftOf hL H) V
    (fun _ ↦ measurable_const) (fun _ _ _ ↦ by rw [abs_zero]) hϑ₂ ϑ₁ (Λ : Set I)).frame
  have hs := TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D.measurable_selfPot
    (measurable_leg_of_chart (A₀ := A₀) (C := C) L hL) q
  exact ⟨F.pot_meas, F.int, measurableSet_formNear L hL ϑ₂ s,
    formNear_ne_zero L hL hϑ₂ hϑ₂0 hs0 hm, F.rest_meas, hs,
    integrableOn_exp_neg (measurableSet_formNear L hL ϑ₂ s) hs fun x hx ↦
      abs_selfPot_near_le L hL hϑ₂0 hϑ₂.le q hx.1⟩

/-- **(3) `clusterLaw`.** The law of a cluster alone: the Haar measures on its near set with a
    quadratic potential of the coordinates. -/
def clusterLaw (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (c : Fo → A₀ × C → ℝ)
    (ϑ s : ℝ)
    (q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ) :
    Measure (A₀ → C → carrierRange L) :=
  nearLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
    (formNear L co c ϑ s) (selfPot q (legs L co))

/-- **(3) `abs_mean_nearQuadratic_of_links`.** THE MEAN OF A NEARLY QUADRATIC FUNCTION OF THE LINKS
    OF A CLUSTER UNDER THE LAW OF ALL LINKS IN A COARSE FIELD. The coarse field moves the cluster by
    the elements `g`, `h`: the linear form that it puts on the cluster is the second derivative of
    the potential at their coordinates, within `η₁`. The function takes the same value at the move
    by `g'`, `h'`, a gauge change of the first, whose linear form is small. The mean is a number
    free of the coarse field, plus the VALUE OF THE QUADRATIC FUNCTION AT THE COORDINATES OF THE
    SECOND MOVE, plus the linear and the quadratic response of the rest. -/
theorem abs_mean_nearQuadratic_of_links
    (hL : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (H : SetFrame 𝔤 (fun β ↦ (canonicalLieBasis L β).1) ι S Λ Λ' Λ₀ E w) (hP : Continuous P)
    (V V₁ : J₀ → 𝓜) (hr : r ≤ 1 / 10) (hϑ : 2 * ϑ₂ + 2 * r ≤ ϑ₁) (hϑ₂ : 0 < ϑ₂)
    (hϑ₁ : ϑ₁ ≤ ϑ₀) (hϑ₂0 : 2 * ϑ₂ ≤ ϑ₀) (hϑ₂1 : 2 * ϑ₂ ≤ 1 / 20)
    (hsize : ∀ x : A₀ → C → carrierRange L, (∀ a k, ‖matrixHom L (x a k) - 1‖ ≤ ϑ₂) →
      ‖movedDir co E w x‖ ≤ r)
    (hN : NearMoves P 1 (moveOf (fun β ↦ (canonicalLieBasis L β).1) co Λ) E w
      (farPot P V V₁ S (matrixHom L) Λ ι) (legs L co)
      (fun p ↦ P (V, unitOn S (matrixHom L)
        (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p)))
      (setsNear L A₀ C ϑ₂) (nearOn (matrixHom L) ϑ₁ (Λ : Set I)) η)
    (hs0 : 0 < s) (hζ0 : 0 ≤ ζ) (hζ : 8 * ζ ≤ ϑ₂)
    (hg : ∀ a k, ‖matrixHom L (g a k) - 1‖ ≤ ζ) (hh : ∀ a k, ‖matrixHom L (h a k) - 1‖ ≤ ζ)
    (hg' : ∀ a k, ‖matrixHom L (g' a k) - 1‖ ≤ ζ) (hh' : ∀ a k, ‖matrixHom L (h' a k) - 1‖ ≤ ζ)
    (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m) (hs : ∀ p, ‖∑ ℓ, c p ℓ • moveDir L co g h ℓ‖ ≤ s₁)
    (hs' : ∀ p, ‖∑ ℓ, c p ℓ • moveDir L co g' h' ℓ‖ ≤ s₁) (hδ0 : 0 ≤ δ)
    (hδ : s₁ + m * (144 * ϑ₂ ^ 2) ≤ δ) (hsym : ∀ k l, hess P 1 E k l = hess P 1 E l k)
    (hcut : ∀ x ∈ formNear L co c ϑ₂ s, |∑ i, backNum P 1 E w i * legs L co i x -
      quadOf (hess P 1 E) (fun k ↦ legs L co k x) (moveCo L co g h)| ≤ η₁)
    (hd : massOf (hess P 1 E) * (2 * (3 * ϑ₂) * (144 * ϑ₂ ^ 2) + (144 * ϑ₂ ^ 2) ^ 2) ≤ 2)
    (hτ : ∫ x in formNear L co c (ϑ₂ + 2 * ζ) (s + δ) \ formNear L co c (ϑ₂ - 2 * ζ) (s - δ),
        Real.exp (-selfPot (hess P 1 E) (legs L co) x)
          ∂(Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L)) ≤
      τ * nearNum (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
        (formNear L co c ϑ₂ s) (selfPot (hess P 1 E) (legs L co)))
    (hδt : tiltErr (hess P 1 E) (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ ≤ 1 / 8) (hη0 : 0 ≤ η) (hη₁0 : 0 ≤ η₁)
    (hη : η + η₁ ≤ 1 / 8) (hε : ε ≤ 1 / 8)
    (hE : ∀ x ∈ formNear L co c ϑ₂ s,
      |quadOf (hess P 1 E) (fun k ↦ legs L co k x) (moveCo L co g' h')| ≤ ε)
    (hσ : (linkLaw (probHaar (carrierRange L)) fun U ↦ P (V, unitOn S (matrixHom L) U)).real
      (goodLinks L co c ι (Λ : Set I) ϑ₂ s)ᶜ ≤ σ)
    {q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ}
    {Ψ : (A₀ → C → carrierRange L) → ℝ} (hΨ : Measurable Ψ) {S₀ E₀ : ℝ} (hS₀ : 0 ≤ S₀)
    (hΨb : ∀ x, |Ψ x| ≤ S₀) (hΨg : ∀ x ∈ formNear L co c (ϑ₂ - 2 * ζ) (s - δ),
      Ψ (moveBy L g h x) = Ψ (moveBy L g' h' x))
    (hΨq : ∀ x ∈ formNear L co c ϑ₂ s,
      |Ψ x - quadOf q (fun k ↦ legs L co k x) fun k ↦ legs L co k x| ≤ E₀) :
    |∫ U, Ψ (fun a k ↦ U (ι (a, k))) ∂linkLaw (probHaar (carrierRange L))
          (fun U ↦ P (V, unitOn S (matrixHom L) U)) -
        ((∫ x, quadOf q (fun k ↦ legs L co k x) (fun k ↦ legs L co k x)
              ∂clusterLaw L co c ϑ₂ s (hess P 1 E) +
            ∫ x, restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ x
              ∂clusterLaw L co c ϑ₂ s (hess P 1 E)) +
            quadOf q (moveCo L co g' h') (moveCo L co g' h') +
          (∑ k, (∑ l, moveCo L co g' h' l * hess P 1 E k l) *
              linPart (clusterLaw L co c ϑ₂ s (hess P 1 E)) (legs L co)
                (restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ) k +
            quadOf (quadPart (clusterLaw L co c ϑ₂ s (hess P 1 E)) (legs L co)
                (restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ))
              (fun k ↦ ∑ l, moveCo L co g' h' l * hess P 1 E k l)
              fun k ↦ ∑ l, moveCo L co g' h' l * hess P 1 E k l))| ≤
      S₀ * (3 * σ + 5 * (η + η₁) +
          4 * tiltErr (hess P 1 E) (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ + 2 * (τ + τ) +
            tiltErr (hess P 1 E) (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ) +
        E₀ * (4 * ε ^ 3 + 2 * tiltErr (hess P 1 E) (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ) +
          quadErr (hess P 1 E) q (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ := by
  have hρ := (unitaryHom_matrixHom L).cont
  have hϑ₂' : ϑ₂ ≤ ϑ₀ := by linarith
  have CF := clusterFrame_formNear L hL H hP V hϑ₂ hϑ₂' hs0 hm (hess P 1 E) ϑ₁
  have h0 := integrableOn_restPot (S := S) (Λ := Λ) (w := w) hL hρ hP H.inj V V₁ hϑ₁
  have k := abs_mean_nearQuadratic_le CF h0
    (moveFrame_formNear L hL hg hh hζ0 hζ hϑ₂0 hϑ₂1 hm hs hδ0 hδ)
    (moveFrame_formNear L hL hg' hh' hζ0 hζ hϑ₂0 hϑ₂1 hm hs' hδ0 hδ)
    (evenFrame_formNear L hL hϑ₂' (by linarith) (hess P 1 E)) hsym
    (measurable_leg_of_chart L hL) hd hd hτ hτ (hδt.trans (by norm_num)) hδt (η := η + η₁)
    (by linarith) hη (fun x hx y hy ↦ ?_) hε hE
    ((joint_rough_le L hL H hP V hr hϑ hϑ₂ hsize).trans hσ) hΨ hS₀ hΨb (fun x hx _ ↦ hΨg x hx)
    hΨq
  · rw [← integral_linkLaw_own (S := S) hρ hP H.inj (measurable_shiftOf hL H) V hΨ] at k
    exact k
  · have k1 := hN.abs_sub_le hx.1 hy
    have k2 := hcut x hx
    have k3 : selfPot (hess P 1 E) (legs L co) x =
        (∑ i, ∑ j, legs L co i x * legs L co j x * hess P 1 E i j) / 2 := rfl
    rw [k3]
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- **(3) `linPart_rest_eq_zero`.** THE LINEAR RESPONSE OF WHAT ALL CONSTANT ROTATIONS KEEP
    VANISHES. -/
theorem linPart_rest_eq_zero
    (hL : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) (hϑ₂ : 0 < ϑ₂)
    (hϑ₂0 : ϑ₂ ≤ ϑ₀) (hϑ₂1 : ϑ₂ ≤ 1 / 20) (hs0 : 0 < s) (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m)
    {h₀ q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ}
    (hh : ∀ (h : carrierRange L), ∀ x ∈ formNear L co c ϑ₂ s,
      selfPot h₀ (legs L co) (turnAll L h x) = selfPot h₀ (legs L co) x)
    (hq : ∀ (h : carrierRange L), ∀ x ∈ formNear L co c ϑ₂ s,
      quadOf q (fun k ↦ legs L co k (turnAll L h x)) (fun k ↦ legs L co k (turnAll L h x)) =
        quadOf q (fun k ↦ legs L co k x) fun k ↦ legs L co k x)
    {Ψ : (A₀ → C → carrierRange L) → ℝ} (hΨ : Measurable Ψ)
    (hΨk : ∀ (h : carrierRange L), ∀ x ∈ formNear L co c ϑ₂ s, Ψ (turnAll L h x) = Ψ x) {E₀ : ℝ}
    (hΨq : ∀ x ∈ formNear L co c ϑ₂ s,
      |Ψ x - quadOf q (fun k ↦ legs L co k x) fun k ↦ legs L co k x| ≤ E₀)
    (k : A₀ × (C × Fin (Module.finrank ℝ 𝔤))) :
    linPart (clusterLaw L co c ϑ₂ s h₀) (legs L co)
      (restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ) k = 0 := by
  have hN := measurableSet_formNear L hL (A₀ := A₀) (C := C) (c := c) ϑ₂ s
  have hf := measurable_leg_of_chart (A₀ := A₀) (C := C) L hL
  have hsm := TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D.measurable_selfPot
    hf h₀
  have hp := isProbabilityMeasure_nearLaw (formNear_ne_zero L hL hϑ₂ hϑ₂0 hs0 hm)
    (integrableOn_exp_neg hN hsm fun x hx ↦
      abs_selfPot_near_le L hL hϑ₂0 hϑ₂.le h₀ hx.1)
  have hp' : IsProbabilityMeasure (clusterLaw L co c ϑ₂ s h₀) := hp
  have hE0 : 0 ≤ E₀ := by
    have hne : (formNear L co c ϑ₂ s).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
      formNear_ne_zero L hL hϑ₂ hϑ₂0 hs0 hm (by rw [h, measure_empty])
    obtain ⟨x, hx⟩ := hne
    exact (abs_nonneg _).trans (hΨq x hx)
  have hmem : ∀ h x, turnAll L h x ∈ formNear L co c ϑ₂ s ↔ x ∈ formNear L co c ϑ₂ s :=
    fun h x ↦ turnAll_mem_formNear L hL hϑ₂0 hϑ₂1 h x
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ := ⟨_, rfl⟩
  have hZm : Measurable Z := by
    rw [hZ]
    exact (hΨ.sub (measurable_quadOf_self hf q)).indicator hN
  have hZb : ∀ x, |Z x| ≤ E₀ := fun x ↦ by
    rw [hZ]
    unfold restOf
    by_cases hx : x ∈ formNear L co c ϑ₂ s
    · rw [Set.indicator_of_mem hx]
      exact hΨq x hx
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact hE0
  have hZs : ∀ x, Z x ≠ 0 → x ∈ formNear L co c ϑ₂ s := fun x hx ↦ by
    by_contra h
    refine hx ?_
    rw [hZ]
    exact Set.indicator_of_notMem h _
  have hZk : ∀ h x, Z (turnAll L h x) = Z x := fun h x ↦ by
    rw [hZ]
    unfold restOf
    by_cases hx : x ∈ formNear L co c ϑ₂ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem h x).mpr hx), hq h x hx,
        hΨk h x hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h' ↦ hx ((hmem h x).mp h')]
  rw [← hZ]
  exact integral_mul_co_eq_zero L hL hϑ₂0 hϑ₂1 (σ := turnAll L) (fun h ↦
    measurePreserving_nearLaw (measurePreserving_turnAll L h) hN hsm
      (Set.ext fun x ↦ hmem h x) (hh h)) (p := fun x ↦ x k.1 k.2.1)
    ((measurable_pi_apply k.2.1).comp (measurable_pi_apply k.1)) (fun _ _ ↦ rfl) hZm hZk
    (fun x hx ↦ near_of_mem L (hZs x hx).1 k.1 k.2.1) (fun β ↦ by
      refine Integrable.of_bound (C := E₀ * 1) (hZm.mul ((hL.co_meas β).comp
        ((measurable_pi_apply k.2.1).comp (measurable_pi_apply k.1)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : Z x = 0
      · rw [hx, abs_zero, zero_mul, mul_one]
        exact hE0
      · have a1 := near_of_mem L (hZs x hx).1 k.1 k.2.1
        refine mul_le_mul (hZb x) ((hL.co_le β _ (a1.trans hϑ₂0)).trans ?_) (abs_nonneg _) hE0
        linarith) k.2.2

end Mean

end

end Aperanton.TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D
