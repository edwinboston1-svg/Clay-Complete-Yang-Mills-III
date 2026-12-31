/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
import Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
import Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
/-!
# Chart modulus of a step from the second derivatives of its fine weight near the unit

Namespace
`Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`rightDer`, `rightDers` (root 2684): the derivatives of a function of matrix fields along right
moves; `stepChartPot` with `stepChartPot_eq` (root 2591): the chart potential of a step at ANY fine
weight on a region; `RegChartKernelDefect` with `su2_regChart_kernel_defect` (root 2402): the defect
of the kernel part, `kernelMassErr` its mass error; `fine_norm_le_curl_add_wire_add_coarse`
(root 2377): the square norm of a chart difference is at most 65900 times the curl form and 256
times the wire; `regChartField`, `regChartHalfDiff` (roots 2113, 2358); `MidConvexOn` (root 868).

## What it proves

1. `hasDerivAt_exp_add_smul`, `frobNorm_adIntegral_sub_adIntegral_le`: the derivative of
   `exp (X + s Y)` is `exp (X + s Y)` times the average of the conjugates of `Y`, and that average
   depends on the exponent with the constant `4 |Y|`.
2. `chartPath b M H s = b exp (M + s H)` and `pathDir M H s`, the direction of its right move.
   `exists_second_difference`: for a smooth function `F` of matrix fields there are times
   `0 < c < 1`, `-c < t < c` with

       F (1) + F (-1) - 2 F (0) = D²F (t) [Y_t, Y_c] + (2 c)⁻¹ DF (-c) [Y_c - Y_(-c)],

   an exact identity with the directions `Y_s` of the line.
3. `NearUnitBounds F S T D₁ D₂ D₃`: on a set `S` of fields and along the directions of a space `T`
   the first derivative is at most `D₁` at each link, the second one at the unit field at most `D₂`
   in the square norms, and its difference to the one at a field of `S` at most `D₃`.
   `second_difference_ge`: the second difference along a chart line of size `R ≤ 1/10` is at least
   the second derivative at the unit field less `(D₃ + 10 R D₂ + 4 D₁)` times the square norm.
4. `carrierMatField`, `regionDirs`, `chartMatFields`: the matrix field of a field of the group, the
   directions supported on the links of a region, the fields of the chart box of a region;
   `carrierMatField_segment`: a segment of the box is a chart line.
5. `StepModulusFromDerivatives L`, `stepModulusFromDerivatives_of_kernelDefect`,
   `su2_stepModulusFromDerivatives`: THE CHART MODULUS OF A STEP AT ANY FINE WEIGHT
   `W = exp (-F)` from the three bounds of its first two derivatives near the unit: with the second
   derivative at the unit field at least `c` times the curl form and

       (D₃ + 10 (2 √m r) D₂ + 4 D₁) / 2 + (mass error of the kernel) + κ / 2 ≤ e₁,
       65900 e₁ + 186640 a ≤ c / 2,     256 e₁ ≤ (a / 17) σ,

   the potential `stepChartPot` is midpoint convex on the box of the half side `r` with the modulus
   `κ`.

## The row

Root 2402 has the defect of the kernel part of the chart potential, root 2377 the bound of the
square norm by the curl form and the wire, root 2645 the modulus at Wilson's weight, where the
potential is a sum over plaquettes. Here the fine weight is ANY `exp (-F)` with `F` smooth on matrix
fields, and the statement reads three numbers of its first two derivatives.

## The constants at the values the hypotheses force

With `a = α κ_F` and `c = c₀ κ_F` for a weight of the sharpness `κ_F`: `746560 α ≤ c₀` and
`e₁ = (α / 8704) κ_F` meet the second and the third inequality, so the modulus is `(α / 8704) κ_F`
as soon as `(D₃ + 10 (2 √m r) D₂ + 4 D₁) / 2` and the mass error are below `(α / 17408) κ_F`.
AGAINST THE QUANTITY IT IS DIVIDED BY: `D₁` and `D₃` are the sizes `ε κ_F` of the derivatives at
fields within `ε` of the unit, `D₂` is a number times `κ_F` and stands with the half side `r`: the
three are met for `ε` and `r` small numbers free of `κ_F`.

## The controls

`F = 0`: the constant `c` is zero and the second inequality reads `65900 e₁ + 186640 a ≤ 0`, which
excludes every `a ≥ 4`: the fine weight has to pay the curl term of the kernel. `H = 0`: both sides
of the identity of the second difference are zero. A function that is quadratic along the line: the
identity is its second derivative.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts (d1),
(d2) of the rung theorem, the plan of the seven statements, section 3), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`hasDerivAt_exp_add_smul`; `frobNorm_adIntegral_sub_adIntegral_le`; `chartPath`; `pathDir`;
`hasDerivAt_chartPath`; `hasDerivAt_comp_chartPath`; `exists_second_difference`; `fieldRoot`;
`fieldRoot_nonneg`; `fieldRoot_mul_self`; `fieldRoot_le_mul`; `rightDers_two_sub`;
`NearUnitBounds`; `second_difference_ge`; `carrierMatField`; `regionDirs`; `chartMatFields`;
`blockFibreLieField_segment`; `frobNorm_blockFibreLieField_embed_le`; `blockFibreLieField_mem`;
`regChartHalfDiff_mem_regionDirs`; `carrierMatField_segment`; `linPlaqCurl_lieMat`;
`step_modulus_arith`; `StepModulusFromDerivatives`; `stepModulusFromDerivatives_of_kernelDefect`;
`su2_stepModulusFromDerivatives`.

## The domain of the statements

Sections 1 to 3: matrices of every size, fields on every finite set, all smooth functions.
Sections 4 and 5: every compact connected simple Lie group with its carrier, all pairs of lattices
`Nf = 2 Nc`, every region of coarse blocks; the modulus for every group with the kernel defect of
root 2402, in particular SU(2).
-/

set_option autoImplicit false

namespace Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D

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
  (rightDer rightDers rightField linDer rightDer_apply rightDers_cons rightDers_nil
    contDiff_rightDer rightDer_sub_dir rightDer_smul_dir linDer_sub_fun hasFDerivAt_of_smooth)
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (regChartHalfDiff AlignedOnActive)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (regChartHalfDiffEucl regChartHalfDiff_eq_lieMat lieMat frobNorm_lieMat lieMat_add lieMat_sub
    fine_norm_le_curl_add_wire_add_coarse regChart_three_fields_chart)
open Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
  (RegChartKernelDefect kernelMassErr su2_regChart_kernel_defect)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepChartPot stepChartPot_eq)
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
  (sum_norm_sq_regChartHalfDiffEucl_eq)
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)
open private blockFibreFields_basic_lbrc from
  Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-! ## Section 1. The exponential along a line of matrices -/

section Exponential

open Asymptotics

variable {d : ℕ}

/-- **The derivative of the exponential along a line** at a point of the ball of the radius
    `1/10`: the exponential times the average of the conjugates of the direction. -/
theorem hasDerivAt_exp_add_smul {X Y : Matrix (Fin d) (Fin d) ℂ} {s : ℝ}
    (hX : frobNorm (X + s • Y) ≤ 1 / 10) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (X + t • Y))
      (NormedSpace.exp (X + s • Y) * adIntegral (X + s • Y) Y) s := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X + s • Y := ⟨_, rfl⟩
  rw [← hZ] at hX ⊢
  have hline : ∀ t : ℝ, X + t • Y = Z + (t - s) • Y := fun t ↦ by
    rw [hZ, sub_smul]
    abel
  have hsmall : ∀ᶠ t : ℝ in 𝓝 s, |t - s| * frobNorm Y ≤ 1 / 10 := by
    have hc : Continuous fun t : ℝ ↦ |t - s| * frobNorm Y :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).mul continuous_const
    have h0 : Tendsto (fun t : ℝ ↦ |t - s| * frobNorm Y) (𝓝 s) (𝓝 (|s - s| * frobNorm Y)) :=
      hc.tendsto s
    rw [sub_self, abs_zero, zero_mul] at h0
    exact h0.eventually (eventually_le_nhds (by norm_num))
  have hbig : (fun t : ℝ ↦ NormedSpace.exp (X + t • Y) - NormedSpace.exp (X + s • Y) -
      (t - s) • (NormedSpace.exp Z * adIntegral Z Y)) =O[𝓝 s] fun t ↦ ‖t - s‖ ^ 2 := by
    refine IsBigO.of_bound (frobNorm (NormedSpace.exp Z) * (4 * frobNorm Y ^ 2)) ?_
    filter_upwards [hsmall] with t ht
    have hR := exp_add_sub_first_order_le (X := Z) (Y := (t - s) • Y) hX (by
      rw [frobNorm_smul]
      exact ht)
    rw [adIntegral_smul, frobNorm_smul, mul_pow, sq_abs] at hR
    have hid : NormedSpace.exp (X + t • Y) - NormedSpace.exp (X + s • Y) -
        (t - s) • (NormedSpace.exp Z * adIntegral Z Y) =
        NormedSpace.exp Z * (NormedSpace.exp (-Z) * NormedSpace.exp (Z + (t - s) • Y) - 1 -
          (t - s) • adIntegral Z Y) := by
      rw [hline t, ← hZ, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, exp_mul_exp_neg,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul]
    have hm := frobNorm_mul_le (NormedSpace.exp Z) (NormedSpace.exp (-Z) *
      NormedSpace.exp (Z + (t - s) • Y) - 1 - (t - s) • adIntegral Z Y)
    have h2 := mul_le_mul_of_nonneg_left hR (frobNorm_nonneg (NormedSpace.exp Z))
    have e : ‖‖t - s‖ ^ 2‖ = (t - s) ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hid, ← frobNorm_eq_frob, e]
    refine (hm.trans h2).trans (le_of_eq ?_)
    ring
  exact hasDerivAt_iff_isLittleO.mpr
    (hbig.trans_isLittleO (isLittleO_pow_sub_sub s one_lt_two))

/-- **The average of the conjugates of a direction depends on the exponent with the constant
    `4`**, for two skew matrices whose norms have the sum at most `1/2`. -/
theorem frobNorm_adIntegral_sub_adIntegral_le {X X' : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) (hX' : X'ᴴ = -X') (h : frobNorm X + frobNorm X' ≤ 1 / 2)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (adIntegral X Y - adIntegral X' Y) ≤ 4 * frobNorm (X - X') * frobNorm Y := by
  have hY0 := frobNorm_nonneg Y
  have hD0 := frobNorm_nonneg (X - X')
  have hS0 : 0 ≤ frobNorm X + frobNorm X' := add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg X')
  unfold adIntegral
  rw [← intervalIntegral.integral_sub ((continuous_adKer X Y).intervalIntegrable 0 1)
    ((continuous_adKer X' Y).intervalIntegrable 0 1), frobNorm_eq_frob]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - adKer X' Y s‖ ≤ 4 * frobNorm (X - X') * frobNorm Y := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs1 : |s| ≤ 1 := by
      rw [abs_of_pos hs.1]
      exact hs.2
    have hs0 : 0 ≤ |s| := abs_nonneg s
    rw [← frobNorm_eq_frob]
    have hnX' : (-X')ᴴ = -(-X') := by rw [Matrix.conjTranspose_neg, hX']
    have a1 : frobNorm (NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X'))) ≤
        2 * frobNorm (X - X') := by
      have h1 := frobNorm_exp_sub_exp_le (A := s • (-X)) (B := s • (-X')) (by
        rw [frobNorm_smul, frobNorm_smul, frobNorm_neg, frobNorm_neg, ← mul_add]
        exact (mul_le_of_le_one_left hS0 hs1).trans h)
      have e : s • (-X) - s • (-X') = (-s) • (X - X') := by
        rw [smul_neg, smul_neg, neg_smul, smul_sub]
        abel
      rw [e, frobNorm_smul, abs_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hD0 hs1) zero_le_two)
    have a2 : frobNorm (NormedSpace.exp (s • X) - NormedSpace.exp (s • X')) ≤
        2 * frobNorm (X - X') := by
      have h1 := frobNorm_exp_sub_exp_le (A := s • X) (B := s • X') (by
        rw [frobNorm_smul, frobNorm_smul, ← mul_add]
        exact (mul_le_of_le_one_left hS0 hs1).trans h)
      rw [← smul_sub, frobNorm_smul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hD0 hs1) zero_le_two)
    have e : adKer X Y s - adKer X' Y s =
        (NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X'))) * Y * NormedSpace.exp (s • X) +
          NormedSpace.exp (s • (-X')) *
            (Y * (NormedSpace.exp (s • X) - NormedSpace.exp (s • X'))) := by
      unfold adKer
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have b1 : frobNorm ((NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X'))) * Y *
        NormedSpace.exp (s • X)) ≤ 2 * frobNorm (X - X') * frobNorm Y := by
      have h1 := frobNorm_unitary_mul_right
        ((NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X'))) * Y)
        (expUnitary (s • X) (skew_real_smul s hX))
      rw [expUnitary_val] at h1
      rw [h1]
      exact (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right a1 hY0)
    have b2 : frobNorm (NormedSpace.exp (s • (-X')) *
        (Y * (NormedSpace.exp (s • X) - NormedSpace.exp (s • X')))) ≤
        2 * frobNorm (X - X') * frobNorm Y := by
      have h1 := frobNorm_unitary_mul_left (expUnitary (s • (-X')) (skew_real_smul s hnX'))
        (Y * (NormedSpace.exp (s • X) - NormedSpace.exp (s • X')))
      rw [expUnitary_val] at h1
      rw [h1]
      refine (frobNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left a2 hY0).trans
        (le_of_eq ?_))
      ring
    rw [e]
    refine (frobNorm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    ring
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rwa [sub_zero, abs_one, mul_one] at h1

end Exponential

/-! ## Section 2. The second difference of a function of fields along a chart line -/

section ChartLine

variable {J : Type*} [Fintype J] {d : ℕ}

/-- **The chart line through the field `b exp M`**: at the time `s` the field
    `b (e) exp (M (e) + s H (e))`. -/
def chartPath (b Mf H : J → Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : J → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ b e * NormedSpace.exp (Mf e + s • H e)

/-- The direction of the right move along the chart line at the time `s`: the average of the
    conjugates of `H (e)` by the exponentials of `r (M (e) + s H (e))`, `0 ≤ r ≤ 1`. -/
def pathDir (Mf H : J → Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : J → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ adIntegral (Mf e + s • H e) (H e)

omit [Fintype J] in
theorem hasDerivAt_chartPath [Finite J] (b Mf H : J → Matrix (Fin d) (Fin d) ℂ) {s : ℝ}
    (h : ∀ e, frobNorm (Mf e + s • H e) ≤ 1 / 10) :
    HasDerivAt (chartPath b Mf H) (chartPath b Mf H s * pathDir Mf H s) s := by
  have := Fintype.ofFinite J
  refine hasDerivAt_pi.mpr fun e ↦ ?_
  have h1 := (hasDerivAt_exp_add_smul (h e)).const_mul (b e)
  rw [← mul_assoc] at h1
  exact h1

/-- **The derivative of a smooth function along a chart line** is its derivative along the right
    move of the direction of the line. -/
theorem hasDerivAt_comp_chartPath {F : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (b Mf H : J → Matrix (Fin d) (Fin d) ℂ) {s : ℝ}
    (h : ∀ e, frobNorm (Mf e + s • H e) ≤ 1 / 10) :
    HasDerivAt (fun t : ℝ ↦ F (chartPath b Mf H t))
      (rightDer (pathDir Mf H s) F (chartPath b Mf H s)) s :=
  (hasFDerivAt_of_smooth hF (chartPath b Mf H s)).comp_hasDerivAt s
    (hasDerivAt_chartPath b Mf H h)

/-- **THE SECOND DIFFERENCE ALONG A CHART LINE BY THE DERIVATIVES ALONG RIGHT MOVES.** For a
    smooth function `F` there are times `0 < c < 1` and `-c < t < c` such that
    `F (1) + F (-1) - 2 F (0)` is the second derivative at the time `t` along the directions of
    the line at `t` and at `c`, plus the first derivative at the time `-c` along the difference
    quotient of the directions of the line between `-c` and `c`. -/
theorem exists_second_difference {F : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (b Mf H : J → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ e, frobNorm (Mf e + s • H e) ≤ 1 / 10) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (-c) c,
      F (chartPath b Mf H 1) + F (chartPath b Mf H (-1)) - 2 * F (chartPath b Mf H 0) =
        rightDers [pathDir Mf H t, pathDir Mf H c] F (chartPath b Mf H t) +
          rightDer ((2 * c)⁻¹ • (pathDir Mf H c - pathDir Mf H (-c))) F
            (chartPath b Mf H (-c)) := by
  have hd : ∀ {K : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ}, ContDiff ℝ ∞ K →
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ K (chartPath b Mf H t))
        (rightDer (pathDir Mf H s) K (chartPath b Mf H s)) s := fun hK s hs ↦
    hasDerivAt_comp_chartPath hK b Mf H (h s hs)
  have hg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ F (chartPath b Mf H t) + F (chartPath b Mf H (-t)))
      (rightDer (pathDir Mf H s) F (chartPath b Mf H s) -
        rightDer (pathDir Mf H (-s)) F (chartPath b Mf H (-s))) s := fun s hs ↦ by
    have hs' : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨neg_le_neg hs.2, by linarith [hs.1]⟩
    have h2 : HasDerivAt (fun t : ℝ ↦ F (chartPath b Mf H (-t)))
        (-rightDer (pathDir Mf H (-s)) F (chartPath b Mf H (-s))) s := by
      have h3 := (hd hF (-s) hs').comp s (hasDerivAt_neg s)
      exact h3.congr_deriv (mul_neg_one _)
    exact ((hd hF s hs).add h2).congr_deriv (sub_eq_add_neg _ _).symm
  have hsub : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Icc (-1 : ℝ) 1 := fun hx ↦
    ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨c, hc, hcc⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t : ℝ ↦ F (chartPath b Mf H t) + F (chartPath b Mf H (-t)))
    (fun s : ℝ ↦ rightDer (pathDir Mf H s) F (chartPath b Mf H s) -
      rightDer (pathDir Mf H (-s)) F (chartPath b Mf H (-s)))
    zero_lt_one (fun s hs ↦ (hg s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg s (hsub ⟨hs.1.le, hs.2.le⟩)) (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ 2 * t)
    (continuous_pow 2).continuousOn (fun s _ ↦ by
      have h1 := hasDerivAt_pow 2 s
      exact h1.congr_deriv (by norm_num))
  have hc2 : 0 < 2 * c := mul_pos two_pos hc.1
  have hin : ∀ {x : ℝ}, x ∈ Set.Icc (-c) c → x ∈ Set.Icc (-1 : ℝ) 1 := fun hx ↦
    ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.2]⟩
  obtain ⟨t, ht, htt⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ rightDer (pathDir Mf H c) F (chartPath b Mf H t))
    (fun s : ℝ ↦ rightDer (pathDir Mf H s) (rightDer (pathDir Mf H c) F) (chartPath b Mf H s))
    (neg_lt_self hc.1)
    (fun s hs ↦ (hd (contDiff_rightDer hF _) s (hin hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hd (contDiff_rightDer hF _) s (hin ⟨hs.1.le, hs.2.le⟩))
  refine ⟨c, hc, t, ht, ?_⟩
  have e1 : rightDers [pathDir Mf H t, pathDir Mf H c] F (chartPath b Mf H t) =
      (2 * c)⁻¹ * (rightDer (pathDir Mf H c) F (chartPath b Mf H c) -
        rightDer (pathDir Mf H c) F (chartPath b Mf H (-c))) := by
    have e2 : c - -c = 2 * c := by ring
    rw [e2] at htt
    rw [← div_eq_inv_mul]
    exact htt
  have e3 : (F (chartPath b Mf H 1) + F (chartPath b Mf H (-1)) - 2 * F (chartPath b Mf H 0)) *
      (2 * c) = rightDer (pathDir Mf H c) F (chartPath b Mf H c) -
        rightDer (pathDir Mf H (-c)) F (chartPath b Mf H (-c)) := by
    have h1 : (1 ^ 2 - 0 ^ 2 : ℝ) * (rightDer (pathDir Mf H c) F (chartPath b Mf H c) -
        rightDer (pathDir Mf H (-c)) F (chartPath b Mf H (-c))) =
        (F (chartPath b Mf H 1) + F (chartPath b Mf H (-1)) -
          (F (chartPath b Mf H 0) + F (chartPath b Mf H (-0)))) * (2 * c) := hcc
    rw [neg_zero] at h1
    linarith
  rw [rightDer_smul_dir, rightDer_sub_dir, e1, ← mul_add, eq_inv_mul_iff_mul_eq₀ hc2.ne']
  linarith

end ChartLine

/-! ## Section 3. The second difference from below by the second derivative at the unit -/

section LowerBound

variable {J : Type*} [Fintype J] {d : ℕ}

/-- The root of the sum over the links of the squared Frobenius norms of a field. -/
def fieldRoot (Y : J → Matrix (Fin d) (Fin d) ℂ) : ℝ := Real.sqrt (∑ e, frobNorm (Y e) ^ 2)

theorem fieldRoot_nonneg (Y : J → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ fieldRoot Y :=
  Real.sqrt_nonneg _

theorem fieldRoot_mul_self (Y : J → Matrix (Fin d) (Fin d) ℂ) :
    fieldRoot Y * fieldRoot Y = ∑ e, frobNorm (Y e) ^ 2 :=
  Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem fieldRoot_le_mul {Y Z : J → Matrix (Fin d) (Fin d) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ e, frobNorm (Y e) ≤ c * frobNorm (Z e)) : fieldRoot Y ≤ c * fieldRoot Z := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hc (fieldRoot_nonneg Z), ?_⟩
  rw [mul_pow, sq (fieldRoot Z), fieldRoot_mul_self, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (frobNorm_nonneg _) (h e) 2

/-- The difference of two second derivatives in their directions. -/
theorem rightDers_two_sub {F : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (H A B U : J → Matrix (Fin d) (Fin d) ℂ) :
    rightDers [H, H] F U - rightDers [A, B] F U =
      rightDers [H - A, H] F U + rightDers [A, H - B] F U := by
  have h1 : rightDers [H - A, H] F U = rightDers [H, H] F U - rightDers [A, H] F U :=
    rightDer_sub_dir H A (rightDer H F) U
  have h2 : rightDers [A, H - B] F U = rightDers [A, H] F U - rightDers [A, B] F U := by
    have e : rightDer (H - B) F = fun V ↦ rightDer H F V - rightDer B F V :=
      funext fun V ↦ rightDer_sub_dir H B F V
    change rightDer A (rightDer (H - B) F) U = _
    rw [e]
    exact linDer_sub_fun (contDiff_rightDer hF H) (contDiff_rightDer hF B) _ U
  rw [h1, h2]
  ring

/-- **BOUNDS OF THE FIRST TWO DERIVATIVES OF A FUNCTION OF MATRIX FIELDS NEAR THE UNIT FIELD**, on
    a set `S` of fields and along the directions of a subspace `T`: the first derivative at the
    fields of `S` is at most `D₁` times the sum of the norms of the direction; the second
    derivative at the unit field is at most `D₂` times the product of the roots of the two
    directions; the second derivative at a field of `S` differs from the one at the unit field by
    at most `D₃` times that product. -/
structure NearUnitBounds (F : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ)
    (S : Set (J → Matrix (Fin d) (Fin d) ℂ)) (T : Submodule ℝ (J → Matrix (Fin d) (Fin d) ℂ))
    (D₁ D₂ D₃ : ℝ) : Prop where
  one : ∀ U ∈ S, ∀ Z ∈ T, |rightDer Z F U| ≤ D₁ * ∑ e, frobNorm (Z e)
  two : ∀ Y ∈ T, ∀ Y' ∈ T, |rightDers [Y, Y'] F 1| ≤ D₂ * (fieldRoot Y * fieldRoot Y')
  near : ∀ U ∈ S, ∀ Y ∈ T, ∀ Y' ∈ T,
    |rightDers [Y, Y'] F U - rightDers [Y, Y'] F 1| ≤ D₃ * (fieldRoot Y * fieldRoot Y')

/-- **THE SECOND DIFFERENCE ALONG A CHART LINE FROM BELOW BY THE SECOND DERIVATIVE AT THE UNIT
    FIELD.** The line `b exp (M + s H)`, `-1 ≤ s ≤ 1`, lies in `S`, its matrices `M`, `H` are skew
    and `M + s H` has the norm at most `R ≤ 1/10` at every link. Then

        F (1) + F (-1) - 2 F (0) ≥ q - (D₃ + 10 R D₂ + 4 D₁) Σ |H (e)|²

    for every lower bound `q` of the second derivative at the unit field along `H`, `H`. -/
theorem second_difference_ge {F : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ} (hF : ContDiff ℝ ∞ F)
    {S : Set (J → Matrix (Fin d) (Fin d) ℂ)} {T : Submodule ℝ (J → Matrix (Fin d) (Fin d) ℂ)}
    {D₁ D₂ D₃ R q : ℝ} (hb : NearUnitBounds F S T D₁ D₂ D₃) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hD₃ : 0 ≤ D₃) (hR0 : 0 ≤ R) (hR : R ≤ 1 / 10) {b Mf H : J → Matrix (Fin d) (Fin d) ℂ}
    (hMH : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ e, frobNorm (Mf e + s • H e) ≤ R)
    (hM : ∀ e, (Mf e)ᴴ = -Mf e) (hH : ∀ e, (H e)ᴴ = -H e)
    (hS : ∀ s ∈ Set.Icc (-1 : ℝ) 1, chartPath b Mf H s ∈ S) (hHT : H ∈ T)
    (hT : ∀ s ∈ Set.Icc (-1 : ℝ) 1, pathDir Mf H s ∈ T) (hq : q ≤ rightDers [H, H] F 1) :
    q - (D₃ + 10 * R * D₂ + 4 * D₁) * ∑ e, frobNorm (H e) ^ 2 ≤
      F (chartPath b Mf H 1) + F (chartPath b Mf H (-1)) - 2 * F (chartPath b Mf H 0) := by
  obtain ⟨c, hc, t, ht, key⟩ := exists_second_difference hF b Mf H
    fun s hs e ↦ (hMH s hs e).trans hR
  have hcI : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc.1], hc.2.le⟩
  have hcI' : -c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have htI : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1, hc.2], by linarith [ht.2, hc.2]⟩
  have hc2 : 0 < 2 * c := mul_pos two_pos hc.1
  have skew : ∀ (s : ℝ) (e : J), (Mf e + s • H e)ᴴ = -(Mf e + s • H e) := fun s e ↦
    skew_add (hM e) (skew_real_smul s (hH e))
  have n1 : ∀ s : ℝ, fieldRoot (pathDir Mf H s) ≤ fieldRoot H := fun s ↦ by
    have h1 := fieldRoot_le_mul (Y := pathDir Mf H s) (Z := H) zero_le_one fun e ↦ by
      rw [one_mul]
      exact frobNorm_adIntegral_le_of_skew (skew s e) (H e)
    rwa [one_mul] at h1
  have n2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, fieldRoot (H - pathDir Mf H s) ≤
      5 * R * fieldRoot H := fun s hs ↦
    fieldRoot_le_mul (mul_nonneg (by norm_num) hR0) fun e ↦ by
      have h1 := frobNorm_adIntegral_sub_le ((hMH s hs e).trans hR) (H e)
      have h2 : frobNorm ((H - pathDir Mf H s) e) =
          frobNorm (adIntegral (Mf e + s • H e) (H e) - H e) := by
        rw [← frobNorm_neg]
        congr 1
        exact neg_sub _ _
      rw [h2]
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hMH s hs e) (by norm_num)) (frobNorm_nonneg _))
  have k1 := hb.near _ (hS t htI) _ (hT t htI) _ (hT c hcI)
  have k2 := hb.two _ (T.sub_mem hHT (hT t htI)) _ hHT
  have k3 := hb.two _ (hT t htI) _ (T.sub_mem hHT (hT c hcI))
  have k4 := rightDers_two_sub hF H (pathDir Mf H t) (pathDir Mf H c) 1
  have k5 := hb.one _ (hS (-c) hcI') _
    (T.smul_mem (2 * c)⁻¹ (T.sub_mem (hT c hcI) (hT (-c) hcI')))
  have k6 : (∑ e, frobNorm (((2 * c)⁻¹ • (pathDir Mf H c - pathDir Mf H (-c))) e)) ≤
      4 * ∑ e, frobNorm (H e) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    change frobNorm ((2 * c)⁻¹ • (adIntegral (Mf e + c • H e) (H e) -
      adIntegral (Mf e + (-c) • H e) (H e))) ≤ _
    have h1 := frobNorm_adIntegral_sub_adIntegral_le (skew c e) (skew (-c) e)
      (by linarith [hMH c hcI e, hMH (-c) hcI' e]) (H e)
    have h2 : Mf e + c • H e - (Mf e + (-c) • H e) = (2 * c) • H e := by
      rw [neg_smul, two_mul, add_smul]
      abel
    rw [h2, frobNorm_smul, abs_of_pos hc2] at h1
    rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hc2)]
    refine (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc2).le).trans (le_of_eq ?_)
    have h3 : (2 * c)⁻¹ * (2 * c) = 1 := inv_mul_cancel₀ hc2.ne'
    linear_combination (4 * frobNorm (H e) ^ 2) * h3
  have hN := fieldRoot_mul_self H
  have hN0 := fieldRoot_nonneg H
  have p1 : fieldRoot (pathDir Mf H t) * fieldRoot (pathDir Mf H c) ≤ fieldRoot H * fieldRoot H :=
    mul_le_mul (n1 t) (n1 c) (fieldRoot_nonneg _) hN0
  have p2 : fieldRoot (H - pathDir Mf H t) * fieldRoot H ≤ 5 * R * (fieldRoot H * fieldRoot H) :=
    (mul_le_mul_of_nonneg_right (n2 t htI) hN0).trans (le_of_eq (mul_assoc _ _ _))
  have p3 : fieldRoot (pathDir Mf H t) * fieldRoot (H - pathDir Mf H c) ≤
      5 * R * (fieldRoot H * fieldRoot H) :=
    (mul_le_mul (n1 t) (n2 c hcI) (fieldRoot_nonneg _) hN0).trans (le_of_eq (by ring))
  rw [hN] at p1 p2 p3
  have q1 := mul_le_mul_of_nonneg_left p1 hD₃
  have q2 := mul_le_mul_of_nonneg_left p2 hD₂
  have q3 := mul_le_mul_of_nonneg_left p3 hD₂
  have q4 := mul_le_mul_of_nonneg_left k6 hD₁
  rw [key]
  linarith [(abs_le.mp k1).1, (abs_le.mp k2).2, (abs_le.mp k3).2, (abs_le.mp k5).1]

end LowerBound

/-! ## Section 4. The chart line of a region -/

section Region

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The matrix field of a field with values in the carrier. -/
def carrierMatField (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (U : Link4D N → carrierRange L) : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
  fun e ↦ (U e).1.1

/-- **The directions of a region**: the fields with values in the Lie algebra of the carrier that
    are zero at the links of the blocks outside the region. -/
def regionDirs (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) :
    Submodule ℝ (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) where
  carrier := {Y | (∀ e, Y e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) ∧
    ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Y e = 0}
  add_mem' h h' := ⟨fun e ↦ Submodule.add_mem _ (h.1 e) (h'.1 e), fun e he ↦ by
    rw [Pi.add_apply, h.2 e he, h'.2 e he, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  smul_mem' c _ h := ⟨fun e ↦ Submodule.smul_mem _ c (h.1 e), fun e he ↦ by
    rw [Pi.smul_apply, h.2 e he, smul_zero]⟩

/-- The matrix fields of the chart of a region at the points of the box of the half side `r`. -/
def chartMatFields (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (r : ℝ) :
    Set (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
  {U | ∃ z : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, z i ∈ Set.Icc (-r) r) ∧
    U = carrierMatField L (regChartField L hNf Λ W_bg W_out z)}

variable (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
  [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
  (Λ : Finset (Site4D Nc))

/-- **The chart field is linear in its point**: along the segment of two points the matrix of the
    chart of the Lie algebra at a link is the one of the midpoint plus the time times the half
    difference. -/
theorem blockFibreLieField_segment (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ) (s : ℝ)
    (e : Link4D Nf) :
    blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ
        fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2)) e =
      blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ fun i ↦ (x i + y i) / 2) e +
        s • regChartHalfDiff L hNf Λ x y e := by
  obtain ⟨-, hemb_add, hemb_smul, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  obtain ⟨hf_add, hf_smul, -, -, -⟩ := blockFibreFields_basic_lbrc L Nc Nf
  have e1 : (fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2)) =
      (fun i ↦ (x i + y i) / 2) + (s / 2) • (x + (-1 : ℝ) • y) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : embedRegChartVec L hNf Λ x - embedRegChartVec L hNf Λ y =
      embedRegChartVec L hNf Λ (x + (-1 : ℝ) • y) := by
    rw [hemb_add, hemb_smul]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e3 : regChartHalfDiff L hNf Λ x y e = (1 / 2 : ℝ) • blockFibreLieField L Nc Nf
      (embedRegChartVec L hNf Λ (x + (-1 : ℝ) • y)) e := by
    rw [← e2]
    rfl
  rw [e1, hemb_add, hemb_smul, hf_add, hf_smul, e3, smul_smul]
  congr 2
  ring

/-- The matrix of the chart of the Lie algebra at a point of the box of the half side `r` has the
    norm at most `2 √m r` at every link. -/
theorem frobNorm_blockFibreLieField_embed_le {r : ℝ} (hr : 0 ≤ r)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r)
    (e : Link4D Nf) :
    frobNorm (blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ x) e) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  obtain ⟨-, -, hemb_smul, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  obtain ⟨-, hf_smul, -, -, -⟩ := blockFibreFields_basic_lbrc L Nc Nf
  have hx' : ∀ i, ((-1 : ℝ) • x) i ∈ Set.Icc (-r) r := fun i ↦ by
    have e1 : ((-1 : ℝ) • x) i = -x i := by
      rw [Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rw [e1]
    exact ⟨neg_le_neg (hx i).2, by linarith [(hx i).1]⟩
  obtain ⟨Mf, h1, -⟩ := regChart_three_fields_chart L hNf Λ hr (fun _ ↦ 1) (fun _ ↦ 1) x
    ((-1 : ℝ) • x) hx hx'
  have e2 : embedRegChartVec L hNf Λ x - embedRegChartVec L hNf Λ ((-1 : ℝ) • x) =
      (2 : ℝ) • embedRegChartVec L hNf Λ x := by
    rw [hemb_smul]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : regChartHalfDiff L hNf Λ x ((-1 : ℝ) • x) e =
      blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ x) e := by
    change (1 / 2 : ℝ) • blockFibreLieField L Nc Nf
      (embedRegChartVec L hNf Λ x - embedRegChartVec L hNf Λ ((-1 : ℝ) • x)) e = _
    rw [e2, hf_smul, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [← h2]
  linarith [h1 e, frobNorm_nonneg (Mf e)]

theorem blockFibreLieField_mem (v : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf) :
    blockFibreLieField L Nc Nf v e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) :=
  (chartToLie (carrierRange L) (isClosed_carrierRange L) (blockFibreEuclField L Nc Nf v e)).2

/-- The half difference of two points of a box is a direction of the region. -/
theorem regChartHalfDiff_mem_regionDirs {r : ℝ} (hr : 0 ≤ r)
    (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r)
    (hy : ∀ i, y i ∈ Set.Icc (-r) r) :
    regChartHalfDiff L hNf Λ x y ∈ regionDirs L hNf Λ := by
  obtain ⟨Mf, -, -, -, -, -, hout, -⟩ := regChart_three_fields_chart L hNf Λ hr (fun _ ↦ 1)
    (fun _ ↦ 1) x y hx hy
  exact ⟨fun e ↦ Submodule.smul_mem _ _ (blockFibreLieField_mem L _ e), hout⟩

/-- The matrix field of the chart along the segment of two points is a chart line. -/
theorem carrierMatField_segment (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ) (s : ℝ) :
    carrierMatField L (regChartField L hNf Λ W_bg W_out
        fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2)) =
      chartPath (carrierMatField L (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)))
        (blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ fun i ↦ (x i + y i) / 2))
        (regChartHalfDiff L hNf Λ x y) s := by
  funext e
  change (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 *
    NormedSpace.exp (blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ
      fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2)) e) = _
  rw [blockFibreLieField_segment]
  rfl

end Region

/-! ## Section 5. The chart modulus of a step from the derivatives of its fine weight -/

section Modulus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The plaquette curl of the field of the matrices of a field of vectors is the matrix of the
    plaquette curl. -/
theorem linPlaqCurl_lieMat (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (Y : Link4D N → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) (p : Plaquette4D N) :
    linPlaqCurl (fun e ↦ lieMat L (Y e)) p = lieMat L (linPlaqCurl Y p) := by
  unfold linPlaqCurl
  dsimp only
  rw [lieMat_sub, lieMat_sub, lieMat_add]

/-- The arithmetic of the modulus of a step: the second difference of the potential of the fine
    weight from below by the curl form, the defect of the kernel part, and the bound of the squared
    norm by the curl form and the wire. -/
theorem step_modulus_arith {c E K κ e1 R2 B q1 W2 S2 Sy F0 Fx Fy D0 Dx Dy : ℝ}
    (hq1 : 0 ≤ q1) (hW2 : 0 ≤ W2) (hS2 : 0 ≤ S2) (he1 : E / 2 + K + κ / 2 ≤ e1) (hc1 : 0 ≤ e1)
    (hq : 65900 * e1 + R2 ≤ c / 2) (hW : 256 * e1 ≤ B) (hco : S2 ≤ 65900 * q1 + 256 * W2)
    (hF : c * q1 - E * S2 ≤ Fx + Fy - 2 * F0)
    (hker : D0 + (B * W2 - R2 * q1 - K * S2) ≤ (Dx + Dy) / 2) (hy : S2 = 1 / 4 * Sy) :
    D0 + F0 ≤ (Dx + Fx + (Dy + Fy)) / 2 - κ / 8 * Sy := by
  have b1 := mul_le_mul_of_nonneg_left hco hc1
  have b2 := mul_le_mul_of_nonneg_right he1 hS2
  have b3 := mul_le_mul_of_nonneg_right hq hq1
  have b4 := mul_le_mul_of_nonneg_right hW hW2
  have e : κ / 8 * Sy = κ / 2 * S2 := by
    rw [hy]
    ring
  rw [e]
  linarith only [b1, b2, b3, b4, hF, hker]

/-- **THE STATEMENT: THE CHART MODULUS OF A STEP FROM THE FIRST TWO DERIVATIVES OF ITS FINE WEIGHT
    NEAR THE UNIT.** For two lattices `Nf = 2 Nc`, a region `Λ`, a sharpness `a ≥ 4`, a background
    within `ρ` of the unit at the links of the 2-collar of the region and small on the plaquettes of
    the collar, a coarse field aligned with it (the hypotheses of the kernel part), and a fine
    weight `W = exp (-F)` with `F` a smooth function of the matrix field: IF the second derivative
    of `F` at the unit field is from below `c` times the curl form on the directions of the region,
    at most `D₂` in the square norms there, differs from it by at most `D₃` at the fields of the
    chart box, and the first derivative there is at most `D₁` at each link, and

        (D₃ + 10 (2 √m r) D₂ + 4 D₁) / 2 + (the mass error of the kernel) + κ / 2 ≤ e1,
        65900 e1 + 186640 a ≤ c / 2,   256 e1 ≤ (a / 17) σ,

    THEN the chart potential of the step at the weight `W` is midpoint convex on the box of the half
    side `r` with the modulus `κ`. -/
def StepModulusFromDerivatives (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
      {a r r_plaq r_align ρ ρc ϑ σ τ κ c e1 D₁ D₂ D₃ : ℝ}
      (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (V : Link4D Nc → G) (W : (Link4D Nf → carrierRange L) → ℝ)
      (F : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ),
      4 ≤ a → 0 ≤ σ → σ < 1 → 0 ≤ τ → σ * (1 + τ) ≤ τ →
      0 ≤ r → 0 ≤ r_plaq → 0 ≤ r_align → 0 ≤ ϑ → ϑ ≤ 1 →
      Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ r_0 →
      120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) + 10 * r_plaq ≤ 1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ ϑ / 10 ^ 7 →
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) + 10 * r_plaq) ^ 2 ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r)) ^ 2 ≤ ϑ / 10 ^ 13 →
      (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤
          2 * r_plaq) →
      AlignedOnActive L hNf Λ W_bg W_out r_align V →
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ρ) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ρc) →
      ContDiff ℝ ∞ F → (∀ U, W U = Real.exp (-F (carrierMatField L U))) →
      0 ≤ D₁ → 0 ≤ D₂ → 0 ≤ D₃ →
      NearUnitBounds F (chartMatFields L hNf Λ W_bg W_out r) (regionDirs L hNf Λ) D₁ D₂ D₃ →
      (∀ Y ∈ regionDirs L hNf Λ, c * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Y p) ^ 2) ≤
        rightDers [Y, Y] F 1) →
      (D₃ + 10 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) * D₂ + 4 * D₁) / 2 +
          kernelMassErr a ρ
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r)) + 6 * ρ + 2 * ρc) ϑ τ +
          κ / 2 ≤ e1 →
      0 ≤ e1 → 65900 * e1 + 186640 * a ≤ c / 2 → 256 * e1 ≤ a / 17 * σ →
      MidConvexOn (regBlockFibreDim L hNf Λ) (-r) r (stepChartPot L hNf Λ a W W_bg W_out V) κ

/-- **THE CHART MODULUS OF A STEP FROM THE FIRST TWO DERIVATIVES OF ITS FINE WEIGHT NEAR THE
    UNIT**, for every group whose kernel part has the defect of root 2402. -/
theorem stepModulusFromDerivatives_of_kernelDefect (L : IsCompactConnectedSimpleLieGroup G)
    (hK : RegChartKernelDefect L) : StepModulusFromDerivatives L := by
  obtain ⟨r_0, h1, h2, h3, hmain⟩ := hK
  refine ⟨r_0, h1, h2, h3, ?_⟩
  intro Nc Nf _ _ hNf Λ a r r_plaq r_align ρ ρc ϑ σ τ κ c e1 D₁ D₂ D₃ W_bg W_out V W F
    ha hσ0 hσ1 hτ0 hστ hr hrp hra hϑ0 hϑ1 hrm k1 k2 k3 k4 k5 hplaq hal hbg hcbg hF hW
    hD₁ hD₂ hD₃ hnear hQ he1 hc1 hq hWi x y hx hy
  have hker := hmain hNf Λ W_bg W_out V ha hσ0 hσ1 hτ0 hστ hr hrp hra hϑ0 hϑ1 hrm k1 k2 k3 k4
    k5 hplaq hal hbg hcbg x y hx hy
  -- the radius of the chart at a link
  have hR0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hr
  have hR : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10 := by linarith
  -- the points of the segment lie in the box
  have hseg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      (x i + y i) / 2 + s * ((x i - y i) / 2) ∈ Set.Icc (-r) r := fun s hs i ↦ by
    have e1 : (x i + y i) / 2 + s * ((x i - y i) / 2) =
        (1 + s) / 2 * x i + (1 - s) / 2 * y i := by ring
    have p1 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
    have p2 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
    have a1 := mul_le_mul_of_nonneg_left (hx i).1 p1
    have a2 := mul_le_mul_of_nonneg_left (hx i).2 p1
    have a3 := mul_le_mul_of_nonneg_left (hy i).1 p2
    have a4 := mul_le_mul_of_nonneg_left (hy i).2 p2
    rw [e1]
    constructor <;> linarith
  -- the line, its middle field and its direction
  obtain ⟨M, hM⟩ : ∃ M, M = blockFibreLieField L Nc Nf
    (embedRegChartVec L hNf Λ fun i ↦ (x i + y i) / 2) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = regChartHalfDiff L hNf Λ x y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = carrierMatField L
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) := ⟨_, rfl⟩
  have hline : ∀ s : ℝ, carrierMatField L (regChartField L hNf Λ W_bg W_out
      fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2)) = chartPath b M H s := fun s ↦ by
    rw [hM, hH, hb]
    exact carrierMatField_segment L hNf Λ W_bg W_out x y s
  have hMmem : ∀ e, M e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := fun e ↦ by
    rw [hM]
    exact blockFibreLieField_mem L _ e
  have hHT : H ∈ regionDirs L hNf Λ := by
    rw [hH]
    exact regChartHalfDiff_mem_regionDirs L hNf Λ hr x y hx hy
  have hMH : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ e, frobNorm (M e + s • H e) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := fun s hs e ↦ by
    rw [hM, hH, ← blockFibreLieField_segment]
    exact frobNorm_blockFibreLieField_embed_le L hNf Λ hr _ (hseg s hs) e
  have hmem : ∀ (s : ℝ) (e : Link4D Nf), M e + s • H e ∈
      lieTangent (carrierRange L) (isClosed_carrierRange L) := fun s e ↦
    Submodule.add_mem _ (hMmem e) (Submodule.smul_mem _ s (hHT.1 e))
  have hdir : ∀ s ∈ Set.Icc (-1 : ℝ) 1, pathDir M H s ∈ regionDirs L hNf Λ := fun s _ ↦
    ⟨fun e ↦ adIntegral_mem (hmem s e) (hHT.1 e), fun e he ↦ by
      change adIntegral (M e + s • H e) (H e) = 0
      have h0 := adIntegral_smul (M e + s • H e) 0 (H e)
      rw [zero_smul, zero_smul] at h0
      rw [hHT.2 e he] at h0 ⊢
      exact h0⟩
  have hin : ∀ s ∈ Set.Icc (-1 : ℝ) 1, chartPath b M H s ∈
      chartMatFields L hNf Λ W_bg W_out r := fun s hs ↦
    ⟨fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2), hseg s hs, (hline s).symm⟩
  have hsd := second_difference_ge hF hnear hD₁ hD₂ hD₃ hR0 hR hMH
    (fun e ↦ lieTangent_skew (hMmem e)) (fun e ↦ lieTangent_skew (hHT.1 e)) hin hHT hdir
    (hQ H hHT)
  -- the three fields of the line
  have v1 : chartPath b M H 1 = carrierMatField L (regChartField L hNf Λ W_bg W_out x) := by
    rw [← hline 1]
    congr 2
    funext i
    ring
  have v2 : chartPath b M H (-1) = carrierMatField L (regChartField L hNf Λ W_bg W_out y) := by
    rw [← hline (-1)]
    congr 2
    funext i
    ring
  have v3 : chartPath b M H 0 = carrierMatField L (regChartField L hNf Λ W_bg W_out
      fun i ↦ (x i + y i) / 2) := by
    rw [← hline 0]
    congr 2
    funext i
    ring
  rw [v1, v2, v3] at hsd
  -- the sums of the half difference as a field of vectors
  obtain ⟨Yv, hYv⟩ : ∃ Yv, Yv = extendTreeZero (regChartHalfDiffEucl L hNf Λ x y) := ⟨_, rfl⟩
  have hHY : H = fun e ↦ lieMat L (Yv e) := funext fun e ↦ by
    rw [hH, hYv]
    exact regChartHalfDiff_eq_lieMat L hNf Λ x y e
  have eS : (∑ e, frobNorm (H e) ^ 2) =
      ∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x y w‖ ^ 2 := by
    rw [← sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hNf Λ x y), ← hYv, hHY]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [frobNorm_lieMat]
  have eq1 : (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl H p) ^ 2) =
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl Yv p‖ ^ 2 := by
    rw [hHY]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [linPlaqCurl_lieMat, frobNorm_lieMat]
  rw [eS, eq1] at hsd
  rw [← hYv] at hker
  have hco := fine_norm_le_curl_add_wire_add_coarse hNf (regChartHalfDiffEucl L hNf Λ x y)
    (fun _ : Link4D Nc ↦ (0 : EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))))
  rw [sum_norm_sq_extendTreeZero, ← hYv] at hco
  have hco' : (∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x y w‖ ^ 2) ≤
      65900 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl Yv p‖ ^ 2) +
        256 * (∑ ℓ : Link4D Nc,
          ‖linLongTwoStep Yv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) := by
    refine hco.trans (le_of_eq ?_)
    simp only [zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, add_zero]
  -- the three values of the potential of the weight
  have hpot : ∀ z : Fin (regBlockFibreDim L hNf Λ) → ℝ, stepChartPot L hNf Λ a W W_bg W_out V z =
      regStapledChartNegLogDensity L hNf Λ a 0 W_bg W_out V z +
        F (carrierMatField L (regChartField L hNf Λ W_bg W_out z)) := fun z ↦ by
    rw [stepChartPot_eq, hW, Real.log_exp, sub_neg_eq_add]
  rw [hpot, hpot, hpot]
  exact step_modulus_arith (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    he1 hc1 hq hWi hco' hsd hker
    (sum_norm_sq_regChartHalfDiffEucl_eq L hNf Λ hr W_bg W_out x y hx hy)

/-- **FOR SU(2).** -/
theorem su2_stepModulusFromDerivatives :
    StepModulusFromDerivatives su2IsCompactConnectedSimpleLieGroup :=
  stepModulusFromDerivatives_of_kernelDefect _ su2_regChart_kernel_defect

end Modulus

end

end Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
