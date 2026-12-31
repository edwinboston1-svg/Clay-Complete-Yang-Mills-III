/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
import Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D

/-!
# Two potentials joined by a bounded field have the same two marginal numbers up to a small part

Namespace
`Aperanton.MarginalNumbersOfTwoPotentialsJoinedByABoundedFieldAgreeUpToASmallPart4D`.

## What it binds

`SymNullKernel`, `margCurl`, `margAniso`, `kerForm_irrKer`, `irrKer_bounds` (root 2782): a
symmetric kernel on the links of a cubic box that is null on gradients and has the symmetries of
the axes is `margCurl` times the pairing of the curls less `margAniso` times the second invariant,
up to a part with one more difference; `anisoPair`, `abs_sum2_le` (root 2777);
`two_mul_linkNormSq_maxwellCur` (root 2600); `GaugeFun` (root 2688) and the derivatives of a
gauge invariant function along right moves (root 2684); `CarriesChange`, `fieldDiv` (root
2792): the change of a potential with a parameter as the divergence of a field.

## What it proves

1. THE CURRENT OF A KERNEL (`kerCur`, `sqrt_linkNormSq_kerCur_le`). For a kernel of the kind above
   with entries at most `η` times the power `-20` of one plus the distance, the root of the mean
   square of `q X` is at most `curConst η` times that of the Maxwell current of `X`, up to `X` over
   the fifth power of the side.
2. THE TRIANGULAR WAVES (`wave`, `triWave`, `triGauge`). The wave of the slope `f` and the period
   `4 P` along one coordinate, with a constant polarization across it: its squared rises and its
   squared bends summed over the sites are `V f ^ 2` and `(2 / P) V f ^ 2` exactly, and near every
   link it is a gradient up to `5 f` times the distance.
3. THE FORM AT TWO WAVES (`abs_kerForm_waves_sub_le`). With `P = p ^ 2`, on a cube whose side is a
   multiple of `4 p ^ 2`, the form of the kernel at the waves along the fourth coordinate with the
   polarizations `(1, 1, 0, 0)` and `(-1, 1, 0, 0)` is `V f ^ 2` times `2 margCurl - 6 margAniso`
   and `2 margCurl - 2 margAniso`, up to `7 irrConst (η / p) V f ^ 2`.
4. A POTENTIAL ON THE FIELDS OF ONE DIRECTION (`AxisClass`, `abs_triWave_sub_half_kerForm_le`,
   `abs_rightDer_triWave_le`). At the fields `exp (x e • T)`, `T` a fixed direction of the Lie
   algebra and `x` a wave, a gauge invariant potential less its value at the unit field is half the
   form of its second derivative there, up to its third derivatives read near each link at the wave
   less its gradient; and its first derivatives are small with the current of the wave.
5. THE CHANGE ALONG A JOINING FIELD (`JoinedPotentials`, `abs_change_triWave_le`,
   `abs_marginal_sub_le`, `abs_margAniso_le`, `joinError`). If the change of `F t` with `t` is the
   divergence of a field `Y t`, the two marginal numbers at `t` and at `0` differ by at most
   `joinError`; and if `F 0` has one value at the two waves, `margAniso` at `t` is at most that.
6. THE KERNEL OF A POTENTIAL WITH THE SYMMETRIES OF THE CUBE (`CubeInvariant`, `unitKer`,
   `symNullKernel_unitKer`, `rightDers_frame`, `axisClass_of_cube`). The second derivative at the
   unit field along one direction is a kernel of the kind above, and along any two directions it is
   the pairing of the directions times this kernel, from three directions with the brackets of a
   rotation algebra.
7. SU(2) (`su2Axis`, `su2_axisFrame`, `su2_groupAxis`, `su2_axisNumbers`, `JoinClass`). A joining
   field that is zero at the unit field, turns with the gauge changes that are the unit at the end
   of its link and has slopes at most `N₁` times the power `-20` of one plus the distance is at most
   `1280 N₁ f` at a wave of the slope `f`.
8. THE THEOREM (`LevelClass`, `su2_marginals_of_joined`). For all numbers `C₂`, `C₃`, `r₀`, `N₁` and
   every `ε > 0` there are a period and a sharpness `κ₀` such that, for `κ ≥ κ₀` and every cube
   whose side is a multiple of the period: if the potentials `F t`, `0 ≤ t ≤ 1`, are gauge
   invariant, have the symmetries of the cube, second derivatives at most `C₂ κ` at the unit field
   and third derivatives at most `C₃ κ` near it, both times the power `-20` of one plus the
   distances, and the change of `F t` is the divergence of a field of the class of item 7 with the
   number `N₁`, then `margCurl` and `margAniso` at `t` and at `0` agree up to `ε κ`. If `F 0` does
   not change under the reflection of one axis, then `margAniso` at every `t` is at most `ε κ`.

## The proof

At a wave of the slope `f` the form of the kernel is of the size `κ f ^ 2` for each site, and the
potential less its value at the unit field is half this form up to `κ p ^ 2 f ^ 3` for each site.
The change of the potential is the integral over `t` of the sum over the links of `∂Y - Y ∂F`. The
first part is at most a number times `N₁` for each link. In the second part `Y` is at most
`1280 N₁ f` and `∂F` is the current of the kernel at the wave, of the size `κ f / p` in the mean, up
to `κ f ^ 2`. So the two forms differ for each site by a number times
`N₁ + N₁ κ f ^ 2 / p + N₁ κ f ^ 3 + κ p ^ 2 f ^ 3`, and over `κ f ^ 2` this is small when first `p`
is large, then `f` is small and last `κ` is large. The two waves give two equations for the two
numbers. The reflection of the first axis carries the one wave to the other.

## The row

The step of the class of the levels (roots 2782 and 2793) contracts the part of the quadratic
form with one more difference; the two marginal numbers go from a level to the next. `margCurl` is
the stiffness. This module bounds `margAniso` at every level without following it through the
levels: from a ladder whose averages have the reflections of the lattice (root 2799) and a path of
ladders to it.

## The constants at the values the hypotheses force

`irrConst = 256000000 + 32256 * 3 ^ 20`, between `1.12 * 10 ^ 14` and `1.13 * 10 ^ 14`, and
`curConst = 12608 + 5 irrConst`. For SU(2) `joinError` over `κ` holds the summands
`14 irrConst C₂ / p` and `6 * 1280 * 2 * 16 * curConst N₁ C₂ / p`, so the period `4 p ^ 2` is
beyond `9 * 10 ^ 30 (C₂ / ε) ^ 2` in any case, free of `κ`, of the side and of the number of the
levels.

## The controls

`Y = 0`: the potentials are one potential, and both differences are zero. A potential whose second
derivative at the unit field has `margAniso ≠ 0`, constant in `t`, with `Y = 0`: the first two
bounds hold and the last one fails, so the reflection of `F 0` is needed for it. The change
`F t = (1 + t) κ S` with the action `S` moves `margCurl` by a number times `κ`: it is no divergence
of a field with a number `N₁` free of `κ`.

## The field it works towards

The second invariant of the quadratic form of a level (`margAniso`, root 2782), the marginal
number that a level hands to the next one, for the ladder with the stapled average; through
`su2_chartModulusOfLevelWeights` (root 2727) for the chart modulus of the weight of every level,
for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
complete statement for SU(2) (root 2769).

## The names it supplies

`kerCur`; `kerForm_eq_sum_kerCur`; `linkNormSq_eq_sum_sq`; `abs_sum_mul_le_norms`;
`abs_curlPair_le_current`; `rowCurl`; `step_apply`; `abs_sum_sdiff_mul_le`; `l2_sdiff_rowCurl_le`;
`abs_anisoPair_le_current`; `curConst`; `irrConst_nonneg`; `curConst_nonneg`;
`sqrt_linkNormSq_kerCur_le`; `sum_abs_le_sqrt_card_mul`; `wave`; `rise`; `bend`;
`add_unitSite_same`; `add_unitSite_ne`; `sub_unitSite_same`; `sub_unitSite_ne`;
`linOrientedCurl_wave`; `rowCurl_wave`; `anisoPair_wave`; `coarseCurlForm_wave`;
`maxwellCur_wave`; `linkNormSq_wave`; `linkNormSq_maxwellCur_wave`; `sum_site_step`;
`sum_site_bend`; `sum_site_mul_bend`; `tri`; `tri_nonneg`; `tri_le`; `val_add_natCast_mod`;
`rise_tri`; `rise_tri_sq`; `abs_rise_tri`; `bend_tri_sq`; `abs_tri_add_sub_le`; `abs_tri_sub_le`;
`abs_one_sub_rise_tri_mul_le`; `triWave`; `triGauge`; `triGauge_source`; `triGauge_grad`;
`abs_triWave_sub_grad_le`; `abs_triWave_le`; `sum_site_rise_triWave`; `sum_site_bend_triWave`;
`axisField`; `axisExp`; `axisSite`; `GroupAxis`; `tgt_sub_src_axisSite`; `axisField_add`;
`axisField_eq_sum`; `rightDer_axisField`; `brk_axisField`; `atLink_mul_eq`;
`one_mul_exp_axisField`; `axisExp_zero`; `axis_commute`; `src_mul_axisExp`;
`exp_smul_mul_exp_smul`; `axisExp_mul_exp`; `exp_neg_mul_exp`; `exp_mul_exp_neg`; `axisExp_mem`;
`brk_axisSite_atLink`; `rightDers_link_grad`; `rightDers_link_axis_grad`; `axisConj`;
`leftDer_axisExp`; `abs_leftDer_ray_sub_le`; `exists_rightDer_axisExp_sub_le`;
`abs_ray_sub_half_kerForm_le`; `AxisClass`; `AxisNumbers`; `third_triWave_le`;
`abs_rightDer_triWave_le`; `abs_triWave_sub_half_kerForm_le`; `card_link_eq`; `sum_sq_le_four`;
`sqrt_current_triWave_le`; `sqrt_curl_triWave_le`; `sqrt_norm_triWave_le`; `side_facts`;
`sum_abs_kerCur_triWave_le`; `abs_irrKer_triWave_le`; `polPlus`; `polMinus`; `polPlus_facts`;
`polMinus_facts`; `abs_kerForm_waves_sub_le`; `rightDer_dirAt`; `abs_fieldDiv_le`;
`JoinedPotentials`; `abs_change_le`; `abs_change_unit_le`; `abs_change_triWave_le`; `joinError`;
`abs_le_of_wave_pair`; `abs_pair_le`; `abs_marginal_sub_le`; `abs_margAniso_le`;
`exists_joinError_le`; `linkMove`; `linkMove_apply`; `linkMove_atLink`; `contDiff_linkMove`;
`hasFDerivAt_linkMove`; `rightDer_comp_linkMove`; `rightDers_comp_linkMove`;
`rightDers_link_axisField`; `unitKer`; `brk_atLink_self`; `unitKer_symm`; `rightDers_moved_links`;
`sum_unitKer_grad`; `rightDers_brk_add`; `AxisFrame`; `atLink_smul`; `atLink_add`;
`rest_of_frame`; `rightDers_frame`; `site_congr`; `permSite`; `permLink`; `shiftLink`;
`centredCoord_permSite`; `permLink_zero`; `permLink_apply`; `CubeInvariant`;
`symNullKernel_unitKer`; `sum_distPow_mul_dist_le`; `axisClass_of_cube`; `su2Tangent`;
`su2Carrier`; `su2Axis`; `su2Coord`; `smul_su2Dir_mem`; `su2Dir_mem_tangent`; `smul_su2Axis_mem`;
`su2Coord_eq`; `su2Coord_su2Axis`; `su2Tangent_skew`; `smul_mem_su2Tangent`; `su2Exp`;
`su2Hom_exp`; `su2Tangent_le_quat`; `su2_coords`; `su2_axisFrame`; `su2_exp_star`; `su2Turn`;
`su2Hom_turn`; `su2Hom_turn_inv`; `su2_exp_mul`; `su2_groupAxis`; `norm_entry_le`;
`abs_su2Coord_le`; `norm_su2Dir_le`; `norm_su2Axis_le`; `norm_exp_axis_sub_one_le`;
`su2_axisNumbers`; `axisExp_eq_su2Hom`; `rightDer_grad_eq_zero_of_turn`; `abs_le_of_turn`;
`JoinClass`; `su2Turn_zero`; `su2Hom_turn_mul_turn`; `su2_gauge_axisExp`; `JoinClass.turn_axis`;
`sum_link_distPow_le`; `triWave_near`; `JoinClass.abs_triWave_le`; `JoinClass.abs_div_triWave_le`;
`LevelClass`; `reflLinkPerm0_three`; `refl_axisExp`; `refl_wave`; `triWave_zero`;
`joinedPotentials_of_class`; `su2_marginals_of_joined`.

## The domain of the statements

Items 1 to 6: every box or cube of four dimensions, functions of matrix fields that are gauge
invariant on a group of matrices, one direction of its Lie algebra with two more that turn into one
another. Items 7 and 8: SU(2), cubes of every side that is a multiple of the period.
-/

set_option autoImplicit false

namespace Aperanton.MarginalNumbersOfTwoPotentialsJoinedByABoundedFieldAgreeUpToASmallPart4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators ContDiff
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite sum_link_eq_sum_dir_sum_site shiftSite4D_eq_add_unitSite crossKernel)
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D (stiffTensor)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
  (coarseCurlForm_le_linkNormSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair curlPair_self)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (curlPair_comm)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur linkPair_maxwellCur linOrientedCurl_eq_add curlDiff curlBack gradCurlForm
    two_mul_linkNormSq_maxwellCur)
open Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D
  (sdiff l2 l2_nonneg dirPart l2_dirPart_le linkNormSq_nonneg' linOrientedCurl_eq_sdiff
    anisoPair curlPair_eq_half_sum abs_sum2_le)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (distPow distPow_nonneg distPow_mul_pow sum_distPow_le)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
  (kerForm SymNullKernel margCurl margAniso irrKer kerForm_irrKer irrKer_bounds irrConst)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
  (dirAt fieldDiv CarriesChange contDiff_fieldDiv deriv_mem_of_closed Mat2 su2Dir su2Dir_mem
    su2Dir_skew su2Lie su2Hom su2Hom_eq su2Hom_quat su2Move quatSpace quat_form)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (siteInfDist_eq_zero_sub reTraceCLM reTraceCLM_apply)
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (carrierSet groupField_carrier frobNorm_exp_sub_one_le_of_mem ringNorm_eq_frobNorm)

noncomputable section

/-! ## Section 1. The current of a kernel on a link field -/

section Current

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **The current of a kernel on a link field**: its value at a link is the row of the link along
    the field. -/
def kerCur (q : Link4D N → Link4D N → ℝ) (X : Link4D N → ℝ) (e : Link4D N) : ℝ :=
  ∑ e', q e e' * X e'

theorem kerForm_eq_sum_kerCur (q : Link4D N → Link4D N → ℝ) (X Y : Link4D N → ℝ) :
    kerForm q X Y = ∑ e, X e * kerCur q Y e := by
  unfold kerForm kerCur
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e' _ ↦ by ring

theorem linkNormSq_eq_sum_sq (X : Link4D N → ℝ) : linkNormSq X = ∑ e, X e ^ 2 :=
  Finset.sum_congr rfl fun e _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- The pairing of two real link fields is at most the product of their norms. -/
theorem abs_sum_mul_le_norms (X Y : Link4D N → ℝ) :
    |∑ e, X e * Y e| ≤ √(linkNormSq X) * √(linkNormSq Y) := by
  rw [← Real.sqrt_mul (linkNormSq_nonneg' X), linkNormSq_eq_sum_sq, linkNormSq_eq_sum_sq]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- **The pairing of the curls** of two fields through the norm of the first and the Maxwell
    current of the second. -/
theorem abs_curlPair_le_current (X Y : Link4D N → ℝ) :
    |curlPair X Y| ≤ √(linkNormSq X) * √(linkNormSq (maxwellCur Y)) := by
  have h1 : curlPair X Y = ∑ e, X e * maxwellCur Y e := by
    rw [curlPair_comm, ← linkPair_maxwellCur]
    unfold linkPair
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [RCLike.inner_apply', conj_trivial, mul_comm]
  rw [h1]
  exact abs_sum_mul_le_norms X _

omit [∀ μ, NeZero (N μ)] in
/-- The sum of the curls of the planes that hold the direction `c`. -/
def rowCurl (Y : Link4D N → ℝ) (c : Fin 4) : Site4D N → ℝ := fun x ↦ ∑ b, linOrientedCurl Y x c b

omit [∀ μ, NeZero (N μ)] in
theorem step_apply (c : Fin 4) (f : Site4D N → ℝ) (x : Site4D N) :
    sdiff c f x = f (x + unitSite c) - f x := rfl

/-- A difference moved from one factor to the other. -/
theorem abs_sum_sdiff_mul_le (c : Fin 4) (f G : Site4D N → ℝ) :
    |∑ x, sdiff c f x * G x| ≤ l2 f * l2 (sdiff c G) := by
  have h1 : ∑ x, sdiff c f x * G x = -∑ x, f (x + unitSite c) * sdiff c G x := by
    have h2 : ∑ x, f (x + unitSite c) * G (x + unitSite c) = ∑ x, f x * G x :=
      Equiv.sum_comp (Equiv.addRight (unitSite c : Site4D N)) fun x ↦ f x * G x
    simp only [step_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [h2]
    ring
  have h3 : ∑ x, f (x + unitSite c) ^ 2 = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (unitSite c : Site4D N)) fun x ↦ f x ^ 2
  rw [h1, abs_neg]
  unfold l2
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← h3]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The differences of the sums of the curls through the Maxwell current. -/
theorem l2_sdiff_rowCurl_le (Y : Link4D N → ℝ) (k c : Fin 4) :
    l2 (sdiff k (rowCurl Y c)) ≤ 3 * √(linkNormSq (maxwellCur Y)) := by
  have h1 : ∀ x, sdiff k (rowCurl Y c) x = ∑ b, curlDiff Y k c b x := fun x ↦ by
    rw [step_apply]
    unfold rowCurl curlDiff
    rw [Finset.sum_sub_distrib]
  have h2 : ∀ x, sdiff k (rowCurl Y c) x ^ 2 ≤ 4 * ∑ b, curlDiff Y k c b x ^ 2 := fun x ↦ by
    rw [h1]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun b ↦ curlDiff Y k c b x)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have h3 : ∑ x, ∑ b, curlDiff Y k c b x ^ 2 ≤ gradCurlForm Y := by
    rw [Finset.sum_comm]
    unfold gradCurlForm
    have e : ∑ b, ∑ x, curlDiff Y k c b x ^ 2 = ∑ b, ∑ y, ‖curlDiff Y k c b y‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
    rw [e]
    refine (Finset.single_le_sum (f := fun c' : Fin 4 ↦ ∑ b, ∑ y, ‖curlDiff Y k c' b y‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ c)).trans ?_
    exact Finset.single_le_sum
      (f := fun k' : Fin 4 ↦ ∑ c', ∑ b, ∑ y, ‖curlDiff Y k' c' b y‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h4 : ∑ x, sdiff k (rowCurl Y c) x ^ 2 ≤ 3 ^ 2 * linkNormSq (maxwellCur Y) := by
    have h5 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ h2 x
    rw [← Finset.mul_sum] at h5
    have h6 := two_mul_linkNormSq_maxwellCur Y
    have h7 := linkNormSq_nonneg' (maxwellCur Y)
    linarith
  unfold l2
  refine (Real.sqrt_le_sqrt h4).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **The second curvature invariant of two fields** through the norm of the first and the Maxwell
    current of the second. -/
theorem abs_anisoPair_le_current (X Y : Link4D N → ℝ) :
    |anisoPair X Y| ≤ 96 * (√(linkNormSq X) * √(linkNormSq (maxwellCur Y))) := by
  have h0 : anisoPair X Y = ∑ c, ∑ a, ((∑ x, sdiff c (dirPart X a) x * rowCurl Y c x) -
      ∑ x, sdiff a (dirPart X c) x * rowCurl Y c x) := by
    unfold anisoPair
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [linOrientedCurl_eq_sdiff, sub_mul]
    rfl
  have hA0 : 0 ≤ √(linkNormSq X) := Real.sqrt_nonneg _
  have h1 : ∀ c k a : Fin 4, |∑ x, sdiff k (dirPart X a) x * rowCurl Y c x| ≤
      3 * (√(linkNormSq X) * √(linkNormSq (maxwellCur Y))) := by
    intro c k a
    refine (abs_sum_sdiff_mul_le k _ _).trans ?_
    have h := mul_le_mul (l2_dirPart_le X a) (l2_sdiff_rowCurl_le Y k c) (l2_nonneg _) hA0
    linarith
  rw [h0]
  refine (abs_sum2_le (E := 6 * (√(linkNormSq X) * √(linkNormSq (maxwellCur Y))))
    fun c a ↦ ?_).trans (by linarith)
  have b1 := h1 c c a
  have b2 := h1 c a c
  have b3 := abs_sub (∑ x, sdiff c (dirPart X a) x * rowCurl Y c x)
    (∑ x, sdiff a (dirPart X c) x * rowCurl Y c x)
  linarith

/-- The number of the bound of a current. -/
def curConst : ℝ := 12608 + 5 * irrConst

theorem irrConst_nonneg : 0 ≤ irrConst := by
  unfold irrConst
  positivity

theorem curConst_nonneg : 0 ≤ curConst := by
  have h := irrConst_nonneg
  unfold curConst
  linarith

/-- **THE CURRENT OF A GAUGE-NULL KERNEL WITH THE SYMMETRIES OF THE CUBE** in square norm: it reads
    the Maxwell current of the field, up to the field itself divided by the fifth power of the
    side. -/
theorem sqrt_linkNormSq_kerCur_le {m : ℕ} [NeZero m] (hN : N = cube4 m) (hm : 2 ≤ m)
    {q : Link4D N → Link4D N → ℝ} {η : ℝ} (hη : 0 ≤ η) (hs : SymNullKernel q)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) (X : Link4D N → ℝ) :
    √(linkNormSq (kerCur q X)) ≤ curConst * η *
      (√(linkNormSq (maxwellCur X)) + √(linkNormSq X) / (m : ℝ) ^ 5) := by
  obtain ⟨⟨m1, m2⟩, -, m3⟩ := irrKer_bounds hN hm hη hs hq
  have hI := irrConst_nonneg
  have hC := curConst_nonneg
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = kerCur q X := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = √(linkNormSq Z) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = √(linkNormSq (maxwellCur X)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(linkNormSq X) / (m : ℝ) ^ 5 := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := hz ▸ Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := hb ▸ div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have h1 : z ^ 2 = kerForm q Z X := by
    rw [hz, Real.sq_sqrt (linkNormSq_nonneg' Z), kerForm_eq_sum_kerCur, linkNormSq_eq_sum_sq,
      ← hZ]
    exact Finset.sum_congr rfl fun e _ ↦ sq _
  have h2 := kerForm_irrKer q Z X
  have h4 : √(coarseCurlForm Z) ≤ 5 * z := by
    have h := coarseCurlForm_le_linkNormSq Z
    have h' : coarseCurlForm Z ≤ 5 ^ 2 * linkNormSq Z := by
      have := linkNormSq_nonneg' Z
      linarith
    refine (Real.sqrt_le_sqrt h').trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), hz]
  have h5 := abs_curlPair_le_current Z X
  have h6 := abs_anisoPair_le_current Z X
  rw [← hz, ← ha] at h5 h6
  have h7 : |kerForm (irrKer q) Z X| ≤ irrConst * η * (5 * (z * a) + z * b) := by
    refine (m3 Z X).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq ?_))
      (mul_nonneg hI hη))
    · rw [← ha]
      have := mul_le_mul_of_nonneg_right h4 ha0
      linarith
    · rw [hb, ← hz]
      ring
  have h8 : |margCurl q * curlPair Z X| ≤ 320 * η * (z * a) := by
    rw [abs_mul]
    exact mul_le_mul m1 h5 (abs_nonneg _) (by positivity)
  have h9 : |margAniso q * anisoPair Z X| ≤ 128 * η * (96 * (z * a)) := by
    rw [abs_mul]
    exact mul_le_mul m2 h6 (abs_nonneg _) (by positivity)
  have h10 : z * z ≤ z * (curConst * η * (a + b)) := by
    have e : kerForm q Z X = kerForm (irrKer q) Z X +
        (margCurl q * curlPair Z X - margAniso q * anisoPair Z X) := by linarith
    have u1 := (abs_le.mp h7).2
    have u2 := (abs_le.mp h8).2
    have u3 := (abs_le.mp h9).1
    have u4 : 0 ≤ irrConst * η * (z * b) := by positivity
    have u5 : 0 ≤ η * (z * b) := by positivity
    have u6 : z * (curConst * η * (a + b)) = 12608 * η * (z * a) + 12608 * (η * (z * b)) +
        5 * (irrConst * η * (z * a)) + 5 * (irrConst * η * (z * b)) := by
      unfold curConst
      ring
    have u7 : irrConst * η * (5 * (z * a) + z * b) =
        5 * (irrConst * η * (z * a)) + irrConst * η * (z * b) := by ring
    rw [u7] at u1
    rw [u6]
    have u8 : z * z = kerForm q Z X := by rw [← h1, sq]
    linarith
  rw [← hZ, ← hz, ← ha, ← hb]
  rcases hz0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_left h10 h

/-- The sum of the sizes of a link field through its square norm. -/
theorem sum_abs_le_sqrt_card_mul (X : Link4D N → ℝ) :
    ∑ e, |X e| ≤ √(Fintype.card (Link4D N)) * √(linkNormSq X) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Link4D N ↦ (1 : ℝ)) fun e ↦ |X e|
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), linkNormSq_eq_sum_sq]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end Current

/-! ## Section 2. The transverse waves of one coordinate and their curvature invariants -/

section Waves

variable {N : Fin 4 → ℕ}

/-- **The transverse wave**: its value at the link `(x, a)` is `g (x ρ) * c a`. -/
def wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) (c : Fin 4 → ℝ) : Link4D N → ℝ :=
  fun e ↦ g (e.1 ρ) * c e.2

/-- The rise of a function on a cycle from a point to the next. -/
def rise {n : ℕ} (g : ZMod n → ℝ) (t : ZMod n) : ℝ := g (t + 1) - g t

/-- The change of the rise at a point. -/
def bend {n : ℕ} (g : ZMod n → ℝ) (t : ZMod n) : ℝ := rise g t - rise g (t - 1)

theorem add_unitSite_same (x : Site4D N) (ρ : Fin 4) :
    (x + unitSite ρ : Site4D N) ρ = x ρ + 1 := by
  change x ρ + (if ρ = ρ then 1 else 0) = _
  rw [ite_eq_left rfl]

theorem add_unitSite_ne (x : Site4D N) {a ρ : Fin 4} (h : a ≠ ρ) :
    (x + unitSite a : Site4D N) ρ = x ρ := by
  change x ρ + (if ρ = a then 1 else 0) = _
  rw [ite_eq_right h.symm, add_zero]

theorem sub_unitSite_same (x : Site4D N) (ρ : Fin 4) :
    (x - unitSite ρ : Site4D N) ρ = x ρ - 1 := by
  change x ρ - (if ρ = ρ then 1 else 0) = _
  rw [ite_eq_left rfl]

theorem sub_unitSite_ne (x : Site4D N) {a ρ : Fin 4} (h : a ≠ ρ) :
    (x - unitSite a : Site4D N) ρ = x ρ := by
  change x ρ - (if ρ = a then 1 else 0) = _
  rw [ite_eq_right h.symm, sub_zero]

/-- **The curls of a transverse wave.** -/
theorem linOrientedCurl_wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) (c : Fin 4 → ℝ) (x : Site4D N)
    (a b : Fin 4) : linOrientedCurl (wave ρ g c) x a b =
      rise g (x ρ) * ((if a = ρ then c b else 0) - if b = ρ then c a else 0) := by
  have h : ∀ k j : Fin 4, wave ρ g c (x + unitSite k, j) =
      g (x ρ) * c j + if k = ρ then rise g (x ρ) * c j else 0 := by
    intro k j
    change g ((x + unitSite k : Site4D N) ρ) * c j = _
    by_cases hk : k = ρ
    · rw [ite_eq_left hk, hk, add_unitSite_same]
      unfold rise
      ring
    · rw [ite_eq_right hk, add_zero, add_unitSite_ne x hk]
  have h0 : ∀ j, wave ρ g c (x, j) = g (x ρ) * c j := fun _ ↦ rfl
  rw [linOrientedCurl_eq_add, h, h, h0, h0]
  split_ifs <;> ring

theorem rowCurl_wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) (c : Fin 4 → ℝ) (x : Site4D N)
    (a : Fin 4) : ∑ b, linOrientedCurl (wave ρ g c) x a b =
      rise g (x ρ) * ((if a = ρ then ∑ b, c b else 0) - c a) := by
  simp only [linOrientedCurl_wave]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ ρ fun _ ↦ c a, ite_eq_left (Finset.mem_univ ρ)]
  by_cases h : a = ρ
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, Finset.sum_const_zero]

variable [∀ μ, NeZero (N μ)]

/-- **The second curvature invariant of a transverse wave.** -/
theorem anisoPair_wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) {c : Fin 4 → ℝ} (hc : c ρ = 0) :
    anisoPair (wave ρ g c) (wave ρ g c) =
      ((∑ a, c a) ^ 2 + ∑ a, c a ^ 2) * ∑ x : Site4D N, rise g (x ρ) ^ 2 := by
  have h1 : ∀ a, ((if a = ρ then ∑ b, c b else 0) - c a) ^ 2 =
      (if a = ρ then (∑ b, c b) ^ 2 else 0) + c a ^ 2 := by
    intro a
    by_cases ha : a = ρ
    · rw [ite_eq_left ha, ite_eq_left ha, ha, hc]
      ring
    · rw [ite_eq_right ha, ite_eq_right ha]
      ring
  have h2 : ∑ a, ((if a = ρ then ∑ b, c b else 0) - c a) ^ 2 = (∑ a, c a) ^ 2 + ∑ a, c a ^ 2 := by
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ρ fun _ ↦ (∑ b, c b) ^ 2,
      ite_eq_left (Finset.mem_univ ρ)]
  unfold anisoPair
  simp only [rowCurl_wave]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← h2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The curl form of a transverse wave.** -/
theorem coarseCurlForm_wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) {c : Fin 4 → ℝ} (hc : c ρ = 0) :
    coarseCurlForm (wave ρ g c) = (∑ a, c a ^ 2) * ∑ x : Site4D N, rise g (x ρ) ^ 2 := by
  have h1 : ∀ a b, ((if a = ρ then c b else 0) - if b = ρ then c a else 0) ^ 2 =
      (if a = ρ then c b ^ 2 else 0) + if b = ρ then c a ^ 2 else 0 := by
    intro a b
    by_cases ha : a = ρ
    · by_cases hb : b = ρ
      · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb, ha, hb, hc]
        ring
      · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb]
        ring
    · by_cases hb : b = ρ
      · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb]
        ring
      · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb]
        ring
  have h2 : ∑ a, ∑ b, ((if a = ρ then c b else 0) - if b = ρ then c a else 0) ^ 2 =
      2 * ∑ a, c a ^ 2 := by
    simp only [h1, Finset.sum_add_distrib]
    have e1 : ∑ a : Fin 4, ∑ b : Fin 4, (if a = ρ then c b ^ 2 else 0) = ∑ b, c b ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ ρ fun _ ↦ c b ^ 2, ite_eq_left (Finset.mem_univ ρ)]
    have e2 : ∑ a : Fin 4, ∑ b : Fin 4, (if b = ρ then c a ^ 2 else 0) = ∑ a, c a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ ρ fun _ ↦ c a ^ 2, ite_eq_left (Finset.mem_univ ρ)]
    rw [e1, e2]
    ring
  have h3 : ∑ a, ∑ b, ∑ x : Site4D N, linOrientedCurl (wave ρ g c) x a b *
      linOrientedCurl (wave ρ g c) x a b =
      (∑ a, ∑ b, ((if a = ρ then c b else 0) - if b = ρ then c a else 0) ^ 2) *
        ∑ x : Site4D N, rise g (x ρ) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [linOrientedCurl_wave]
    ring
  rw [← curlPair_self, curlPair_eq_half_sum, h3, h2]
  ring

omit [∀ μ, NeZero (N μ)] in
/-- **The Maxwell current of a transverse wave** is minus the wave of the bends. -/
theorem maxwellCur_wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) {c : Fin 4 → ℝ} (hc : c ρ = 0)
    (e : Link4D N) : maxwellCur (wave ρ g c) e = -wave ρ (bend g) c e := by
  obtain ⟨y, a⟩ := e
  have h1 : ∀ k, curlBack (wave ρ g c) a k y = if k = ρ then -(bend g (y ρ) * c a) else 0 := by
    intro k
    unfold curlBack
    rw [linOrientedCurl_wave, linOrientedCurl_wave]
    by_cases hk : k = ρ
    · rw [ite_eq_left hk, ite_eq_left hk, hk, hc, sub_unitSite_same, ite_self]
      unfold bend
      ring
    · rw [ite_eq_right hk, ite_eq_right hk, sub_unitSite_ne y hk, sub_self]
  change ∑ k, curlBack (wave ρ g c) a k y = -(bend g (y ρ) * c a)
  simp only [h1]
  rw [Finset.sum_ite_eq' Finset.univ ρ fun _ ↦ -(bend g (y ρ) * c a),
    ite_eq_left (Finset.mem_univ ρ)]

theorem linkNormSq_wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) (c : Fin 4 → ℝ) :
    linkNormSq (wave ρ g c) = (∑ a, c a ^ 2) * ∑ x : Site4D N, g (x ρ) ^ 2 := by
  rw [linkNormSq_eq_sum_sq, sum_link_eq_sum_dir_sum_site, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (g (x ρ) * c a) ^ 2 = _
  ring

theorem linkNormSq_maxwellCur_wave (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) {c : Fin 4 → ℝ}
    (hc : c ρ = 0) : linkNormSq (maxwellCur (wave ρ g c)) =
      (∑ a, c a ^ 2) * ∑ x : Site4D N, bend g (x ρ) ^ 2 := by
  rw [← linkNormSq_wave, linkNormSq_eq_sum_sq, linkNormSq_eq_sum_sq]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [maxwellCur_wave ρ g hc, neg_sq]

/-- A function of one coordinate, summed over the sites, is unchanged by a step. -/
theorem sum_site_step (ρ : Fin 4) (h : ZMod (N ρ) → ℝ) :
    ∑ x : Site4D N, h (x ρ + 1) = ∑ x : Site4D N, h (x ρ) := by
  rw [← Equiv.sum_comp (Equiv.addRight (unitSite ρ : Site4D N)) fun x : Site4D N ↦ h (x ρ)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change _ = h ((x + unitSite ρ : Site4D N) ρ)
  rw [add_unitSite_same]

theorem sum_site_bend (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) : ∑ x : Site4D N, bend g (x ρ) = 0 := by
  have h := sum_site_step (N := N) ρ fun t ↦ rise g (t - 1)
  simp only [add_sub_cancel_right] at h
  unfold bend
  rw [Finset.sum_sub_distrib, h, sub_self]

/-- The summation by parts of a function of one coordinate against its bends. -/
theorem sum_site_mul_bend (ρ : Fin 4) (g : ZMod (N ρ) → ℝ) :
    ∑ x : Site4D N, g (x ρ) * bend g (x ρ) = -∑ x : Site4D N, rise g (x ρ) ^ 2 := by
  have h := sum_site_step (N := N) ρ fun t ↦ g t * rise g (t - 1)
  simp only [add_sub_cancel_right] at h
  have e : ∀ x : Site4D N, g (x ρ) * bend g (x ρ) =
      g (x ρ) * rise g (x ρ) - g (x ρ) * rise g (x ρ - 1) := fun x ↦ by
    unfold bend
    ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← h, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have e2 : g (x ρ + 1) = rise g (x ρ) + g (x ρ) := by
    unfold rise
    ring
  rw [e2]
  ring

end Waves

/-! ## Section 3. The triangular wave and the gauge functions that bring it near a link -/

section Triangle

/-- **The triangular wave** of the period `4 P` and the slopes `-1` and `1` on a cycle. -/
def tri (P : ℕ) {n : ℕ} (t : ZMod n) : ℝ := |((t.val % (4 * P) : ℕ) : ℝ) - 2 * P|

variable {P n : ℕ} [NeZero n]

omit [NeZero n] in
theorem tri_nonneg (t : ZMod n) : 0 ≤ tri P t := abs_nonneg _

omit [NeZero n] in
theorem tri_le (hP : 0 < P) (t : ZMod n) : tri P t ≤ 2 * P := by
  have h : ((t.val % (4 * P) : ℕ) : ℝ) < 4 * P := by
    exact_mod_cast Nat.mod_lt t.val (by omega : 0 < 4 * P)
  have h0 : (0 : ℝ) ≤ ((t.val % (4 * P) : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold tri
  rw [abs_le]
  constructor <;> linarith

theorem val_add_natCast_mod (hn : 4 * P ∣ n) (t : ZMod n) (k : ℕ) :
    (t + (k : ZMod n)).val % (4 * P) = (t.val % (4 * P) + k) % (4 * P) := by
  rw [Nat.mod_add_mod, ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hn]
  exact Nat.ModEq.add_left _ ((Nat.mod_modEq k n).of_dvd hn)

/-- The slope of the triangular wave. -/
theorem rise_tri (hP : 0 < P) (hn : 4 * P ∣ n) (t : ZMod n) :
    rise (tri P) t = if t.val % (4 * P) < 2 * P then -1 else 1 := by
  have h := val_add_natCast_mod hn t 1
  rw [Nat.cast_one] at h
  have hlt : t.val % (4 * P) < 4 * P := Nat.mod_lt _ (by omega)
  unfold rise tri
  rw [h]
  generalize t.val % (4 * P) = r at hlt ⊢
  by_cases h1 : r < 2 * P
  · rw [ite_eq_left h1, Nat.mod_eq_of_lt (by omega : r + 1 < 4 * P)]
    have h2 : (r : ℝ) + 1 ≤ 2 * P := by exact_mod_cast h1
    push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [ite_eq_right h1]
    have h2 : (2 : ℝ) * P ≤ r := by exact_mod_cast not_lt.mp h1
    rcases Nat.lt_or_ge (r + 1) (4 * P) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
      push_cast
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · have h4 : r + 1 = 4 * P := by omega
      have h5 : (r : ℝ) + 1 = 4 * P := by exact_mod_cast h4
      have h6 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      rw [h4, Nat.mod_self, Nat.cast_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 2 * P),
        zero_sub, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * P)]
      linarith

theorem rise_tri_sq (hP : 0 < P) (hn : 4 * P ∣ n) (t : ZMod n) : rise (tri P) t ^ 2 = 1 := by
  rw [rise_tri hP hn]
  split_ifs <;> norm_num

theorem abs_rise_tri (hP : 0 < P) (hn : 4 * P ∣ n) (t : ZMod n) : |rise (tri P) t| = 1 := by
  rw [rise_tri hP hn]
  split_ifs <;> norm_num

/-- **The square of a bend of the triangular wave** through the bend and the wave: the wave is zero
    or at its height `2 P` where it turns. -/
theorem bend_tri_sq (hP : 0 < P) (hn : 4 * P ∣ n) (t : ZMod n) :
    bend (tri P) t ^ 2 = 2 * bend (tri P) t - 2 / P * (tri P t * bend (tri P) t) := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have h := val_add_natCast_mod hn (t - 1) 1
  rw [Nat.cast_one, sub_add_cancel] at h
  have hlt : (t - 1).val % (4 * P) < 4 * P := Nat.mod_lt _ (by omega)
  unfold bend
  rw [rise_tri hP hn, rise_tri hP hn]
  unfold tri
  rw [h]
  generalize (t - 1).val % (4 * P) = r at hlt ⊢
  by_cases h1 : r < 2 * P
  · rw [Nat.mod_eq_of_lt (by omega : r + 1 < 4 * P), ite_eq_left h1]
    by_cases h2 : r + 1 < 2 * P
    · rw [ite_eq_left h2]
      ring
    · have h4 : r + 1 = 2 * P := by omega
      have h5 : ((r + 1 : ℕ) : ℝ) = 2 * P := by exact_mod_cast h4
      rw [ite_eq_right h2, h5, sub_self, abs_zero]
      ring
  · rw [ite_eq_right h1]
    rcases Nat.lt_or_ge (r + 1) (4 * P) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3, ite_eq_right (by omega : ¬r + 1 < 2 * P)]
      ring
    · have h4 : r + 1 = 4 * P := by omega
      have h6 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      rw [h4, Nat.mod_self, ite_eq_left (by omega : 0 < 2 * P), Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * P)]
      field_simp
      ring

/-- The triangular wave changes by at most the number of the steps. -/
theorem abs_tri_add_sub_le (hP : 0 < P) (hn : 4 * P ∣ n) (t : ZMod n) (k : ℕ) :
    |tri P (t + (k : ZMod n)) - tri P t| ≤ k := by
  induction k with
  | zero => rw [Nat.cast_zero, add_zero, sub_self, abs_zero, Nat.cast_zero]
  | succ k ih =>
    have h1 := abs_rise_tri hP hn (t + (k : ZMod n))
    have e : tri P (t + ((k + 1 : ℕ) : ZMod n)) - tri P t =
        rise (tri P) (t + (k : ZMod n)) + (tri P (t + (k : ZMod n)) - tri P t) := by
      unfold rise
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [h1, Nat.cast_add, Nat.cast_one]
    linarith

/-- The triangular wave does not change by more than the distance on the cycle. -/
theorem abs_tri_sub_le (hP : 0 < P) (hn : 4 * P ∣ n) (s t : ZMod n) :
    |tri P s - tri P t| ≤ torusCoordDist n s t := by
  have h : ∀ a b : ZMod n, |tri P a - tri P b| ≤ ((a - b).val : ℝ) := fun a b ↦ by
    have h1 := abs_tri_add_sub_le hP hn b (a - b).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1
  have h2 := h t s
  rw [abs_sub_comm] at h2
  unfold torusCoordDist
  rw [Nat.cast_min]
  exact le_min (h s t) h2

/-- **The slope of the shifted wave is one near zero.** -/
theorem abs_one_sub_rise_tri_mul_le (hP : 0 < P) (hn : 4 * P ∣ n) (s : ZMod n) :
    |1 - rise (tri P) (s + ((3 * P : ℕ) : ZMod n))| * P ≤ 2 * torusCoordDist n s 0 := by
  by_cases hd : P ≤ torusCoordDist n s 0
  · have h1 : |1 - rise (tri P) (s + ((3 * P : ℕ) : ZMod n))| ≤ 2 := by
      have h2 := abs_rise_tri hP hn (s + ((3 * P : ℕ) : ZMod n))
      have h3 := abs_sub (1 : ℝ) (rise (tri P) (s + ((3 * P : ℕ) : ZMod n)))
      rw [h2, abs_one] at h3
      linarith
    have h4 : (P : ℝ) ≤ torusCoordDist n s 0 := by exact_mod_cast hd
    exact mul_le_mul h1 h4 (Nat.cast_nonneg _) (by norm_num)
  · have h1 : ¬(s + ((3 * P : ℕ) : ZMod n)).val % (4 * P) < 2 * P := by
      rw [not_le] at hd
      unfold torusCoordDist at hd
      rw [sub_zero, zero_sub] at hd
      rcases min_lt_iff.mp hd with h2 | h2
      · rw [val_add_natCast_mod hn, Nat.mod_eq_of_lt (by omega : s.val < 4 * P),
          Nat.mod_eq_of_lt (by omega : s.val + 3 * P < 4 * P)]
        omega
      · have h3 : s = -(((-s).val : ℕ) : ZMod n) := by rw [ZMod.natCast_zmod_val, neg_neg]
        have h4 : s + ((3 * P : ℕ) : ZMod n) = ((3 * P - (-s).val : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega : (-s).val ≤ 3 * P)]
          nth_rewrite 1 [h3]
          ring
        rw [h4, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hn,
          Nat.mod_eq_of_lt (by omega : 3 * P - (-s).val < 4 * P)]
        omega
    rw [rise_tri hP hn, ite_eq_right h1, sub_self, abs_zero, zero_mul]
    positivity

end Triangle

section Gauge

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {P : ℕ}

/-- The triangular wave of the slope `f` along the coordinate `ρ`. -/
def triWave (P : ℕ) (f : ℝ) (ρ : Fin 4) (c : Fin 4 → ℝ) : Link4D N → ℝ :=
  wave ρ (fun t ↦ f * tri P t) c

/-- **The gauge function of a link for the triangular wave**: linear near the link with the slopes
    of the value of the wave at the link, and zero at its source. -/
def triGauge (P : ℕ) (f : ℝ) (ρ : Fin 4) (c : Fin 4 → ℝ) (l : Link4D N) (z : Site4D N) : ℝ :=
  ∑ ν, f * tri P (l.1 ρ) * c ν *
    (tri P (z ν - l.1 ν + ((3 * P : ℕ) : ZMod (N ν))) - tri P ((3 * P : ℕ) : ZMod (N ν)))

omit [∀ μ, NeZero (N μ)] in
theorem triGauge_source (f : ℝ) (ρ : Fin 4) (c : Fin 4 → ℝ) (l : Link4D N) :
    triGauge P f ρ c l l.1 = 0 := by
  unfold triGauge
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [sub_self, zero_add, sub_self, mul_zero]

omit [∀ μ, NeZero (N μ)] in
theorem triGauge_grad (f : ℝ) (ρ : Fin 4) (c : Fin 4 → ℝ) (l e : Link4D N) :
    latticeGrad4D (triGauge P f ρ c l) e = f * tri P (l.1 ρ) * c e.2 *
      rise (tri P) (e.1 e.2 - l.1 e.2 + ((3 * P : ℕ) : ZMod (N e.2))) := by
  change triGauge P f ρ c l (shiftSite4D e.1 e.2) - triGauge P f ρ c l e.1 = _
  rw [shiftSite4D_eq_add_unitSite]
  unfold triGauge
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e.2]
  · rw [add_unitSite_same]
    unfold rise
    rw [show e.1 e.2 + 1 - l.1 e.2 + ((3 * P : ℕ) : ZMod (N e.2)) =
      e.1 e.2 - l.1 e.2 + ((3 * P : ℕ) : ZMod (N e.2)) + 1 by ring]
    ring
  · intro ν _ hν
    rw [add_unitSite_ne e.1 hν.symm, sub_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **THE TRIANGULAR WAVE LESS THE GRADIENT OF THE GAUGE FUNCTION OF A LINK** is at most five times
    its slope times the distance to the link. -/
theorem abs_triWave_sub_grad_le (hP : 0 < P) (hN : ∀ μ, 4 * P ∣ N μ) {f : ℝ} (hf : 0 ≤ f)
    (ρ : Fin 4) {c : Fin 4 → ℝ} (hc : ∀ a, |c a| ≤ 1) (l e : Link4D N) :
    |triWave P f ρ c e - latticeGrad4D (triGauge P f ρ c l) e| ≤
      5 * f * siteInfDist l.1 e.1 := by
  have hd : ∀ μ, ((torusCoordDist (N μ) (e.1 μ) (l.1 μ) : ℕ) : ℝ) ≤ siteInfDist l.1 e.1 := by
    intro μ
    rw [siteInfDist_symm]
    exact Nat.cast_le.mpr (Finset.le_sup
      (f := fun μ : Fin 4 ↦ torusCoordDist (N μ) (e.1 μ) (l.1 μ)) (Finset.mem_univ μ))
  have h1 := (abs_tri_sub_le hP (hN ρ) (e.1 ρ) (l.1 ρ)).trans (hd ρ)
  have h2 := abs_one_sub_rise_tri_mul_le hP (hN e.2) (e.1 e.2 - l.1 e.2)
  have h3 : torusCoordDist (N e.2) (e.1 e.2 - l.1 e.2) 0 =
      torusCoordDist (N e.2) (e.1 e.2) (l.1 e.2) := by
    unfold torusCoordDist
    rw [sub_zero, zero_sub, neg_sub]
  rw [h3] at h2
  have h4 := tri_le hP (l.1 ρ)
  have h5 := tri_nonneg (P := P) (l.1 ρ)
  have h6 := hd e.2
  rw [triGauge_grad]
  change |f * tri P (e.1 ρ) * c e.2 - f * tri P (l.1 ρ) * c e.2 *
    rise (tri P) (e.1 e.2 - l.1 e.2 + ((3 * P : ℕ) : ZMod (N e.2)))| ≤ _
  obtain ⟨u, hu⟩ : ∃ u, u = rise (tri P) (e.1 e.2 - l.1 e.2 + ((3 * P : ℕ) : ZMod (N e.2))) :=
    ⟨_, rfl⟩
  rw [← hu] at h2 ⊢
  have e1 : f * tri P (e.1 ρ) * c e.2 - f * tri P (l.1 ρ) * c e.2 * u =
      f * c e.2 * (tri P (e.1 ρ) - tri P (l.1 ρ) + tri P (l.1 ρ) * (1 - u)) := by ring
  have h7 : |tri P (l.1 ρ) * (1 - u)| ≤ 4 * siteInfDist l.1 e.1 := by
    rw [abs_mul, abs_of_nonneg h5]
    have h8 : tri P (l.1 ρ) * |1 - u| ≤ 2 * P * |1 - u| :=
      mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    linarith
  have h9 : |tri P (e.1 ρ) - tri P (l.1 ρ) + tri P (l.1 ρ) * (1 - u)| ≤
      5 * siteInfDist l.1 e.1 := by
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [e1, abs_mul, abs_mul, abs_of_nonneg hf]
  have h10 : f * |c e.2| ≤ f := mul_le_of_le_one_right hf (hc e.2)
  calc f * |c e.2| * |tri P (e.1 ρ) - tri P (l.1 ρ) + tri P (l.1 ρ) * (1 - u)|
      ≤ f * (5 * siteInfDist l.1 e.1) :=
        mul_le_mul h10 h9 (abs_nonneg _) hf
    _ = 5 * f * siteInfDist l.1 e.1 := by ring

omit [∀ μ, NeZero (N μ)] in
/-- The triangular wave is at most `2 P` times its slope. -/
theorem abs_triWave_le (hP : 0 < P) {f : ℝ} (hf : 0 ≤ f) (ρ : Fin 4) {c : Fin 4 → ℝ}
    (hc : ∀ a, |c a| ≤ 1) (e : Link4D N) : |triWave P f ρ c e| ≤ 2 * P * f := by
  have h4 := tri_le hP (e.1 ρ)
  have h5 := tri_nonneg (P := P) (e.1 ρ)
  change |f * tri P (e.1 ρ) * c e.2| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hf, abs_of_nonneg h5]
  calc f * tri P (e.1 ρ) * |c e.2| ≤ f * tri P (e.1 ρ) :=
        mul_le_of_le_one_right (mul_nonneg hf h5) (hc e.2)
    _ ≤ f * (2 * P) := mul_le_mul_of_nonneg_left h4 hf
    _ = 2 * P * f := by ring

/-- The rises of the triangular wave, summed over the sites. -/
theorem sum_site_rise_triWave (hP : 0 < P) (hN : ∀ μ, 4 * P ∣ N μ) (f : ℝ) (ρ : Fin 4) :
    ∑ x : Site4D N, rise (fun t : ZMod (N ρ) ↦ f * tri P t) (x ρ) ^ 2 =
      Fintype.card (Site4D N) * f ^ 2 := by
  have h : ∀ x : Site4D N, rise (fun t : ZMod (N ρ) ↦ f * tri P t) (x ρ) ^ 2 = f ^ 2 := fun x ↦ by
    have e : rise (fun t : ZMod (N ρ) ↦ f * tri P t) (x ρ) = f * rise (tri P) (x ρ) := by
      unfold rise
      ring
    rw [e, mul_pow, rise_tri_sq hP (hN ρ), mul_one]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The bends of the triangular wave, summed over the sites**: the share `1 / (2 P)` of the sites
    are turning points. -/
theorem sum_site_bend_triWave (hP : 0 < P) (hN : ∀ μ, 4 * P ∣ N μ) (f : ℝ) (ρ : Fin 4) :
    ∑ x : Site4D N, bend (fun t : ZMod (N ρ) ↦ f * tri P t) (x ρ) ^ 2 =
      2 / P * (Fintype.card (Site4D N) * f ^ 2) := by
  have h : ∀ x : Site4D N, bend (fun t : ZMod (N ρ) ↦ f * tri P t) (x ρ) ^ 2 =
      f ^ 2 * (2 * bend (tri P) (x ρ) - 2 / P * (tri P (x ρ) * bend (tri P) (x ρ))) := fun x ↦ by
    have e : bend (fun t : ZMod (N ρ) ↦ f * tri P t) (x ρ) = f * bend (tri P) (x ρ) := by
      unfold bend rise
      ring
    rw [e, mul_pow, bend_tri_sq hP (hN ρ)]
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_site_bend, sum_site_mul_bend]
  simp only [rise_tri_sq hP (hN ρ)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Gauge

/-! ## Section 4. The first derivative of a gauge-invariant function at an abelian field -/

section Ray

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- The link field with the values `x e • T`. -/
def axisField (T : M) (x : Link4D N → ℝ) : Link4D N → M := fun e ↦ x e • T

/-- The link field with the values `exp (x e • T)`. -/
def axisExp (T : M) (x : Link4D N → ℝ) : Link4D N → M := fun e ↦ NormedSpace.exp (x e • T)

/-- The site function with the values `φ x • T`. -/
def axisSite (T : M) (φ : Site4D N → ℝ) : Site4D N → M := fun x ↦ φ x • T

/-- **An axis of the group**: a direction `T` whose exponentials conjugate the directions into
    directions and do not raise their norms. -/
structure GroupAxis (S₀ : Set M) (T₀ : Submodule ℝ M) (T : M) : Prop where
  one_mem : (1 : M) ∈ S₀
  mem : T ∈ T₀
  conj_mem : ∀ s : ℝ, ∀ a ∈ T₀, NormedSpace.exp (-(s • T)) * a * NormedSpace.exp (s • T) ∈ T₀
  norm_conj : ∀ (s : ℝ) (a : M), ‖NormedSpace.exp (-(s • T)) * a * NormedSpace.exp (s • T)‖ ≤ ‖a‖

omit [∀ μ, NeZero (N μ)] in
theorem tgt_sub_src_axisSite (T : M) (φ : Site4D N → ℝ) :
    tgtField (axisSite T φ) - srcField (axisSite T φ) = axisField T (latticeGrad4D φ) := by
  funext e
  change φ (shiftSite4D e.1 e.2) • T - φ e.1 • T = (φ (shiftSite4D e.1 e.2) - φ e.1) • T
  rw [sub_smul]

omit [∀ μ, NeZero (N μ)] in
theorem axisField_add (T : M) (x y : Link4D N → ℝ) :
    axisField T (x + y) = axisField T x + axisField T y := by
  funext e
  exact add_smul (x e) (y e) T

theorem axisField_eq_sum (T : M) (x : Link4D N → ℝ) :
    axisField T x = ∑ l, x l • atLink l T := by
  rw [← sum_atLink (axisField T x)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  funext e
  change atLink l (x l • T) e = x l • atLink l T e
  by_cases he : e = l
  · rw [he, atLink_same, atLink_same]
  · rw [atLink_ne he, atLink_ne he, smul_zero]

/-- The derivative along a field of the axis is the sum of the derivatives at the links. -/
theorem rightDer_axisField (T : M) (x : Link4D N → ℝ) (H : (Link4D N → M) → ℝ)
    (U : Link4D N → M) :
    rightDer (axisField T x) H U = ∑ l, x l * rightDer (atLink l T) H U := by
  rw [axisField_eq_sum, rightDer_sum_dir]
  exact Finset.sum_congr rfl fun l _ ↦ rightDer_smul_dir _ _ H U

theorem brk_axisField (T : M) (x y : Link4D N → ℝ) :
    brk (axisField T x) (axisField T y) = 0 := by
  funext e
  change x e • T * y e • T - y e • T * x e • T = 0
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (y e) (x e), sub_self]

omit [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] in
theorem atLink_mul_eq {l₀ : Link4D N} {b c : M} {U : Link4D N → M} (h : b * U l₀ = U l₀ * c) :
    atLink l₀ b * U = U * atLink l₀ c := by
  funext e
  change atLink l₀ b e * U e = U e * atLink l₀ c e
  by_cases he : e = l₀
  · rw [he, atLink_same, atLink_same, h]
  · rw [atLink_ne he, atLink_ne he, zero_mul, mul_zero]

variable [CompleteSpace M]

theorem one_mul_exp_axisField (T : M) (x : Link4D N → ℝ) (t : ℝ) :
    (1 : Link4D N → M) * NormedSpace.exp (t • axisField T x) = axisExp T (t • x) := by
  funext e
  change 1 * NormedSpace.exp (t • axisField T x) e = _
  rw [one_mul, exp_link]
  change NormedSpace.exp (t • x e • T) = NormedSpace.exp ((t * x e) • T)
  rw [smul_smul]

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem axisExp_zero (T : M) : axisExp T (0 : Link4D N → ℝ) = 1 := by
  funext e
  change NormedSpace.exp ((0 : ℝ) • T) = 1
  rw [zero_smul, NormedSpace.exp_zero]

omit [CompleteSpace M] in
theorem axis_commute (T : M) (r s : ℝ) :
    r • T * NormedSpace.exp (s • T) = NormedSpace.exp (s • T) * r • T :=
  (((Commute.refl T).smul_left r).smul_right s).exp_right.eq

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem src_mul_axisExp (T : M) (φ : Site4D N → ℝ) (x : Link4D N → ℝ) :
    srcField (axisSite T φ) * axisExp T x = axisExp T x * srcField (axisSite T φ) :=
  funext fun e ↦ axis_commute T (φ e.1) (x e)

theorem exp_smul_mul_exp_smul (T : M) (r s : ℝ) :
    NormedSpace.exp (r • T) * NormedSpace.exp (s • T) = NormedSpace.exp ((r + s) • T) := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl T).smul_left r).smul_right s)]

theorem axisExp_mul_exp (T : M) (x y : Link4D N → ℝ) (t : ℝ) :
    axisExp T x * NormedSpace.exp (t • axisField T y) = axisExp T (x + t • y) := by
  funext e
  change NormedSpace.exp (x e • T) * NormedSpace.exp (t • axisField T y) e = _
  rw [exp_link]
  change NormedSpace.exp (x e • T) * NormedSpace.exp (t • y e • T) =
    NormedSpace.exp ((x e + t * y e) • T)
  rw [smul_smul, exp_smul_mul_exp_smul]

theorem exp_neg_mul_exp (T : M) (s : ℝ) :
    NormedSpace.exp (-(s • T)) * NormedSpace.exp (s • T) = 1 := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  rw [← NormedSpace.exp_add_of_commute (Commute.refl (s • T)).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

theorem exp_mul_exp_neg (T : M) (s : ℝ) :
    NormedSpace.exp (s • T) * NormedSpace.exp (-(s • T)) = 1 := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  rw [← NormedSpace.exp_add_of_commute (Commute.refl (s • T)).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

variable {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} {T : M}

omit [CompleteSpace M] in
theorem axisExp_mem (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T) (x : Link4D N → ℝ)
    (e : Link4D N) : axisExp T x e ∈ S₀ := by
  have h := hF.move 1 hA.one_mem T hA.mem (x e)
  rwa [one_mul] at h

omit [CompleteSpace M] in
/-- The source values of a site function that vanishes at the source of a link commute with the
    direction at the link. -/
theorem brk_axisSite_atLink {φ : Site4D N → ℝ} {l₀ : Link4D N} (h0 : φ l₀.1 = 0) (b : M) :
    brk (srcField (axisSite T φ)) (atLink l₀ b) = 0 := by
  funext e
  change φ e.1 • T * atLink l₀ b e - atLink l₀ b e * φ e.1 • T = 0
  by_cases he : e = l₀
  · rw [he, h0, zero_smul, zero_mul, mul_zero, sub_zero]
  · rw [atLink_ne he, mul_zero, zero_mul, sub_zero]

/-- **A gradient along the axis does not enter the derivative at a link** where the site function
    vanishes at the source, at every abelian field of the axis. -/
theorem rightDers_link_grad (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T)
    (x : Link4D N → ℝ) {φ : Site4D N → ℝ} {l₀ : Link4D N} (h0 : φ l₀.1 = 0) {b : M}
    (hb : b ∈ T₀) :
    rightDers [atLink l₀ b, axisField T (latticeGrad4D φ)] F (axisExp T x) = 0 := by
  have h := rightDers_append_tgt_sub_eq_brkDers hF.smooth hF.move hF.inv
    (φ := axisSite T φ) (fun z ↦ T₀.smul_mem _ hA.mem) (axisExp_mem hF hA x)
    (ψ := srcField (axisSite T φ)) (src_mul_axisExp T φ x) [atLink l₀ b]
    (fun X hX e ↦ by
      rw [List.mem_singleton.mp hX]
      exact atLink_mem l₀ hb e)
  rw [tgt_sub_src_axisSite, brkDers_singleton, brk_axisSite_atLink h0, rightDer_zero_dir] at h
  exact h

/-- The same with one more direction of the axis between. -/
theorem rightDers_link_axis_grad (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T)
    (x y : Link4D N → ℝ) {φ : Site4D N → ℝ} {l₀ : Link4D N} (h0 : φ l₀.1 = 0) {b : M}
    (hb : b ∈ T₀) :
    rightDers [atLink l₀ b, axisField T y, axisField T (latticeGrad4D φ)] F (axisExp T x) = 0 := by
  have h := rightDers_append_tgt_sub_eq_brkDers hF.smooth hF.move hF.inv
    (φ := axisSite T φ) (fun z ↦ T₀.smul_mem _ hA.mem) (axisExp_mem hF hA x)
    (ψ := srcField (axisSite T φ)) (src_mul_axisExp T φ x) [atLink l₀ b, axisField T y]
    (fun X hX e ↦ by
      rcases List.mem_cons.mp hX with h' | h'
      · rw [h']
        exact atLink_mem l₀ hb e
      · rw [List.mem_singleton.mp h']
        exact T₀.smul_mem _ hA.mem)
  have hz : brk (srcField (axisSite T φ)) (axisField T y) = 0 :=
    brk_axisField T (fun e ↦ φ e.1) y
  have hf : brkDers (srcField (axisSite T φ)) [axisField T y] F = fun _ ↦ (0 : ℝ) := by
    rw [brkDers_singleton, hz]
    exact funext fun U ↦ rightDer_zero_dir F U
  rw [tgt_sub_src_axisSite, brkDers_cons, hf] at h
  have h' : rightDers (atLink l₀ b :: ([axisField T y] ++ [axisField T (latticeGrad4D φ)])) F
      (axisExp T x) = rightDers (brk (srcField (axisSite T φ)) (atLink l₀ b) :: [axisField T y]) F
        (axisExp T x) + rightDer (atLink l₀ b) (fun _ ↦ (0 : ℝ)) (axisExp T x) := h
  rw [brk_axisSite_atLink h0, rightDers_cons (0 : Link4D N → M), rightDer_zero_dir] at h'
  have hl : rightDer (atLink l₀ b) (fun _ ↦ (0 : ℝ)) (axisExp T x) = 0 := linDer_zero_fun _ _
  rw [hl, add_zero] at h'
  exact h'

/-- The conjugated direction. -/
def axisConj (T : M) (s : ℝ) (b : M) : M :=
  NormedSpace.exp (-(s • T)) * b * NormedSpace.exp (s • T)

/-- A left move at a link of an abelian field is a right move along the conjugated direction. -/
theorem leftDer_axisExp (l₀ : Link4D N) (b : M) (x : Link4D N → ℝ) (H : (Link4D N → M) → ℝ) :
    leftDer (atLink l₀ b) H (axisExp T x) =
      rightDer (atLink l₀ (axisConj T (x l₀) b)) H (axisExp T x) := by
  refine leftDer_eq_rightDer_of_mul_eq (atLink_mul_eq ?_) H
  change b * NormedSpace.exp (x l₀ • T) = NormedSpace.exp (x l₀ • T) *
    (NormedSpace.exp (-(x l₀ • T)) * b * NormedSpace.exp (x l₀ • T))
  rw [← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]

/-- **THE FIRST DERIVATIVE AT A LINK ALONG THE RAY OF AN ABELIAN FIELD** against the second
    derivative at the unit field: the difference is at most the third derivative at the link along
    the field less any gradient that vanishes at the source of the link, taken twice. -/
theorem abs_leftDer_ray_sub_le (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T)
    (h1 : ∀ (l : Link4D N), ∀ a ∈ T₀, rightDer (atLink l a) F 1 = 0) {x y : Link4D N → ℝ}
    {φ : Site4D N → ℝ} (hxy : x = y + latticeGrad4D φ) {l₀ : Link4D N} (h0 : φ l₀.1 = 0) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ T₀,
      |rightDers [atLink l₀ a, axisField T y, axisField T y] F (axisExp T (t • x))| ≤ ‖a‖ * B)
    {b : M} (hb : b ∈ T₀) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |leftDer (atLink l₀ b) F (axisExp T (t • x)) -
      t * rightDers [atLink l₀ b, axisField T x] F 1| ≤ ‖b‖ * B := by
  have hs := hF.smooth
  have hX : axisField T x = axisField T y + axisField T (latticeGrad4D φ) := by
    rw [hxy, axisField_add]
  have hc : ∀ s : ℝ, axisConj T s b ∈ T₀ := fun s ↦ hA.conj_mem s b hb
  have hBn : 0 ≤ ‖b‖ * B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩ b hb)
  -- the second derivative along the field is the one along the field less the gradient
  have hY : ∀ (z : Link4D N → ℝ), ∀ c ∈ T₀,
      rightDers [atLink l₀ c, axisField T x] F (axisExp T z) =
        rightDers [atLink l₀ c, axisField T y] F (axisExp T z) := by
    intro z c hc
    have e1 : rightDer (axisField T x) F =
        fun U ↦ rightDer (axisField T y) F U + rightDer (axisField T (latticeGrad4D φ)) F U := by
      rw [hX]
      exact funext fun U ↦ rightDer_add_dir _ _ F U
    have e2 := rightDer_add_fun (contDiff_rightDer hs (axisField T y))
      (contDiff_rightDer hs (axisField T (latticeGrad4D φ))) (atLink l₀ c) (axisExp T z)
    have e3 := rightDers_link_grad hF hA z h0 hc
    change rightDer (atLink l₀ c) (rightDer (axisField T x) F) (axisExp T z) = _
    rw [e1, e2]
    change rightDers [atLink l₀ c, axisField T y] F (axisExp T z) +
      rightDers [atLink l₀ c, axisField T (latticeGrad4D φ)] F (axisExp T z) = _
    rw [e3, add_zero]
  have hYY : ∀ (z : Link4D N → ℝ), ∀ c ∈ T₀,
      rightDer (atLink l₀ c) (rightDer (axisField T x) (rightDer (axisField T y) F))
        (axisExp T z) =
        rightDers [atLink l₀ c, axisField T y, axisField T y] F (axisExp T z) := by
    intro z c hc
    have e0 : rightDer (axisField T x) (rightDer (axisField T y) F) =
        rightDer (axisField T y) (rightDer (axisField T x) F) := funext fun U ↦ by
      rw [rightDer_comm hs, brk_axisField, rightDer_zero_dir, add_zero]
    have e1 : rightDer (axisField T y) (rightDer (axisField T x) F) =
        fun U ↦ rightDer (axisField T y) (rightDer (axisField T y) F) U +
          rightDer (axisField T y) (rightDer (axisField T (latticeGrad4D φ)) F) U := by
      funext U
      have e2 : rightDer (axisField T x) F = fun U ↦ rightDer (axisField T y) F U +
          rightDer (axisField T (latticeGrad4D φ)) F U := by
        rw [hX]
        exact funext fun U ↦ rightDer_add_dir _ _ F U
      rw [e2]
      exact rightDer_add_fun (contDiff_rightDer hs _) (contDiff_rightDer hs _) _ U
    have e3 := rightDers_link_axis_grad hF hA z y h0 hc
    rw [e0, e1, rightDer_add_fun (contDiff_rightDer (contDiff_rightDer hs _) _)
      (contDiff_rightDer (contDiff_rightDer hs _) _)]
    change rightDers [atLink l₀ c, axisField T y, axisField T y] F (axisExp T z) +
      rightDers [atLink l₀ c, axisField T y, axisField T (latticeGrad4D φ)] F (axisExp T z) = _
    rw [e3, add_zero]
  -- the two derivatives along the ray
  have hk : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ leftDer (atLink l₀ b) F (axisExp T (r • x)))
      (leftDer (atLink l₀ b) (rightDer (axisField T y) F) (axisExp T (s • x))) s := by
    intro s
    have h := hasDerivAt_rightMove (contDiff_leftDer hs (atLink l₀ b)) 1 (axisField T x) s
    simp only [one_mul_exp_axisField] at h
    refine h.congr_deriv ?_
    rw [rightDer_leftDer hs, leftDer_axisExp, leftDer_axisExp]
    exact hY _ _ (hc _)
  have hg : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ leftDer (atLink l₀ b) (rightDer (axisField T y) F) (axisExp T (r • x)))
      (rightDers [atLink l₀ (axisConj T ((s • x) l₀) b), axisField T y, axisField T y] F
        (axisExp T (s • x))) s := by
    intro s
    have h := hasDerivAt_rightMove
      (contDiff_leftDer (contDiff_rightDer hs (axisField T y)) (atLink l₀ b)) 1 (axisField T x) s
    simp only [one_mul_exp_axisField] at h
    refine h.congr_deriv ?_
    rw [rightDer_leftDer (contDiff_rightDer hs _), leftDer_axisExp]
    exact hYY _ _ (hc _)
  have hg' : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |rightDers [atLink l₀ (axisConj T ((s • x) l₀) b), axisField T y, axisField T y] F
        (axisExp T (s • x))| ≤ ‖b‖ * B := by
    intro s hs'
    refine (hB s hs' _ (hc _)).trans ?_
    by_cases hB0 : 0 ≤ B
    · exact mul_le_mul_of_nonneg_right (hA.norm_conj _ b) hB0
    · have h3 := (abs_nonneg _).trans (hB s hs' _ (hc ((s • x) l₀)))
      have h4 : ‖axisConj T ((s • x) l₀) b‖ * B ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (not_le.mp hB0).le
      linarith
  -- the slope stays near its value at the unit
  have hsl : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |leftDer (atLink l₀ b) (rightDer (axisField T y) F) (axisExp T (s • x)) -
        leftDer (atLink l₀ b) (rightDer (axisField T y) F) (axisExp T ((0 : ℝ) • x))| ≤
        ‖b‖ * B := by
    intro s hs'
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r _ ↦ (hg r).hasDerivWithinAt) (fun r hr ↦ by
        rw [Real.norm_eq_abs]
        exact hg' r (Set.Ico_subset_Icc_self hr)) s hs'
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [sub_zero]
    exact mul_le_of_le_one_right hBn hs'.2
  have hslope : leftDer (atLink l₀ b) (rightDer (axisField T y) F) (axisExp T ((0 : ℝ) • x)) =
      rightDers [atLink l₀ b, axisField T x] F 1 := by
    have e1 := hY 0 b hb
    rw [axisExp_zero] at e1
    rw [zero_smul, axisExp_zero, e1]
    exact leftDer_eq_rightDer_of_mul_eq ((mul_one _).trans (one_mul _).symm) _
  have hzero : leftDer (atLink l₀ b) F (axisExp T ((0 : ℝ) • x)) = 0 := by
    rw [zero_smul, axisExp_zero,
      leftDer_eq_rightDer_of_mul_eq ((mul_one (atLink l₀ b)).trans (one_mul _).symm)]
    exact h1 l₀ b hb
  rw [hslope] at hsl
  have hf : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ leftDer (atLink l₀ b) F (axisExp T (r • x)) -
      r * rightDers [atLink l₀ b, axisField T x] F 1)
      (leftDer (atLink l₀ b) (rightDer (axisField T y) F) (axisExp T (s • x)) -
        rightDers [atLink l₀ b, axisField T x] F 1) s := fun s ↦ by
    have h := (hk s).sub ((hasDerivAt_id' s).mul_const (rightDers [atLink l₀ b, axisField T x] F 1))
    rwa [one_mul] at h
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r _ ↦ (hf r).hasDerivWithinAt) (fun r hr ↦ by
      rw [Real.norm_eq_abs]
      exact hsl r (Set.Ico_subset_Icc_self hr)) t ht
  simp only [hzero, zero_mul, sub_zero] at h
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right hBn ht.2)

/-- **THE FIRST DERIVATIVE AT A LINK OF AN ABELIAN FIELD**, along any direction: it is the second
    derivative at the unit field along the field and a direction of no larger norm, up to the bound
    of the third derivative. -/
theorem exists_rightDer_axisExp_sub_le (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T)
    (h1 : ∀ (l : Link4D N), ∀ a ∈ T₀, rightDer (atLink l a) F 1 = 0) {x y : Link4D N → ℝ}
    {φ : Site4D N → ℝ} (hxy : x = y + latticeGrad4D φ) {l₀ : Link4D N} (h0 : φ l₀.1 = 0) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ T₀,
      |rightDers [atLink l₀ a, axisField T y, axisField T y] F (axisExp T (t • x))| ≤ ‖a‖ * B)
    (hB0 : 0 ≤ B) {a : M} (ha : a ∈ T₀) :
    ∃ b ∈ T₀, ‖b‖ ≤ ‖a‖ ∧
      |rightDer (atLink l₀ a) F (axisExp T x) - rightDers [atLink l₀ b, axisField T x] F 1| ≤
        ‖a‖ * B := by
  have hb : axisConj T (-(x l₀)) a ∈ T₀ := hA.conj_mem _ a ha
  have hn : ‖axisConj T (-(x l₀)) a‖ ≤ ‖a‖ := hA.norm_conj _ a
  refine ⟨axisConj T (-(x l₀)) a, hb, hn, ?_⟩
  have h := abs_leftDer_ray_sub_le hF hA h1 hxy h0 hB hb (t := 1) ⟨zero_le_one, le_rfl⟩
  have e : axisConj T (x l₀) (axisConj T (-(x l₀)) a) = a := by
    unfold axisConj
    rw [neg_smul, neg_neg]
    calc NormedSpace.exp (-(x l₀ • T)) * (NormedSpace.exp (x l₀ • T) * a *
          NormedSpace.exp (-(x l₀ • T))) * NormedSpace.exp (x l₀ • T) =
        NormedSpace.exp (-(x l₀ • T)) * NormedSpace.exp (x l₀ • T) * a *
          (NormedSpace.exp (-(x l₀ • T)) * NormedSpace.exp (x l₀ • T)) := by noncomm_ring
      _ = a := by rw [exp_neg_mul_exp, one_mul, mul_one]
  rw [one_smul, one_mul, leftDer_axisExp, e] at h
  exact h.trans (mul_le_mul_of_nonneg_right hn hB0)

/-- **A GAUGE-INVARIANT FUNCTION ALONG THE RAY OF AN ABELIAN FIELD, AT THE SECOND ORDER**: its value
    at the field less its value at the unit is half the form of its kernel at the field, up to the
    sum of the sizes of the field times the bound of the third derivatives at the links. -/
theorem abs_ray_sub_half_kerForm_le (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T)
    (h1 : ∀ (l : Link4D N), ∀ a ∈ T₀, rightDer (atLink l a) F 1 = 0)
    {q : Link4D N → Link4D N → ℝ} {τ : ℝ}
    (hq : ∀ l e : Link4D N, rightDers [atLink l T, atLink e T] F 1 = τ * q l e)
    {x : Link4D N → ℝ} {φ : Link4D N → Site4D N → ℝ} {y : Link4D N → Link4D N → ℝ}
    (hxy : ∀ l, x = y l + latticeGrad4D (φ l)) (h0 : ∀ l, φ l l.1 = 0) {B : ℝ}
    (hB : ∀ (l : Link4D N), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ T₀,
      |rightDers [atLink l a, axisField T (y l), axisField T (y l)] F (axisExp T (t • x))| ≤
        ‖a‖ * B) :
    |F (axisExp T x) - F 1 - τ / 2 * kerForm q x x| ≤ (∑ l, |x l|) * (‖T‖ * B) := by
  have hs := hF.smooth
  have hcur : ∀ l, rightDers [atLink l T, axisField T x] F 1 = τ * kerCur q x l := by
    intro l
    have e1 : rightDer (axisField T x) F = fun U ↦ ∑ e, x e * rightDer (atLink e T) F U :=
      funext fun U ↦ rightDer_axisField T x F U
    have e2 : rightDer (atLink l T) (fun U ↦ ∑ e, x e * rightDer (atLink e T) F U) 1 =
        ∑ e, rightDer (atLink l T) (fun U ↦ x e * rightDer (atLink e T) F U) 1 :=
      rightDer_sum_fun Finset.univ (fun e ↦ contDiff_const.mul (contDiff_rightDer hs _)) _ 1
    change rightDer (atLink l T) (rightDer (axisField T x) F) 1 = _
    rw [e1, e2]
    unfold kerCur
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have e3 : rightDer (atLink l T) (fun U ↦ x e * rightDer (atLink e T) F U) 1 =
        x e * rightDer (atLink l T) (rightDer (atLink e T) F) 1 :=
      linDer_const_mul_fun (contDiff_rightDer hs _) (x e) _ 1
    have e4 : rightDer (atLink l T) (rightDer (atLink e T) F) 1 = τ * q l e := hq l e
    rw [e3, e4]
    ring
  have hleft : ∀ (l : Link4D N) (t : ℝ), rightDer (atLink l T) F (axisExp T (t • x)) =
      leftDer (atLink l T) F (axisExp T (t • x)) := fun l t ↦ by
    refine (leftDer_eq_rightDer_of_mul_eq (atLink_mul_eq ?_) F).symm
    have h := axis_commute T 1 ((t • x) l)
    rw [one_smul] at h
    exact h
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun r : ℝ ↦ F (axisExp T (r • x)) - r ^ 2 / 2 * (τ * kerForm q x x))
      (rightDer (axisField T x) F (axisExp T (t • x)) - t * (τ * kerForm q x x))
      (Set.Icc 0 1) t := fun t _ ↦ by
    have h := hasDerivAt_rightMove hs 1 (axisField T x) t
    simp only [one_mul_exp_axisField] at h
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 * (τ * kerForm q x x))
        (t * (τ * kerForm q x x)) t := by
      refine (((hasDerivAt_pow 2 t).div_const 2).mul_const (τ * kerForm q x x)).congr_deriv ?_
      norm_num
    exact (h.sub h2).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖rightDer (axisField T x) F (axisExp T (t • x)) - t * (τ * kerForm q x x)‖ ≤
        (∑ l, |x l|) * (‖T‖ * B) := by
    intro t ht
    have e1 : rightDer (axisField T x) F (axisExp T (t • x)) - t * (τ * kerForm q x x) =
        ∑ l, x l * (leftDer (atLink l T) F (axisExp T (t • x)) -
          t * rightDers [atLink l T, axisField T x] F 1) := by
      rw [rightDer_axisField, kerForm_eq_sum_kerCur, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hcur, hleft]
      ring
    rw [e1, Real.norm_eq_abs, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_leftDer_ray_sub_le hF hA h1 (hxy l) (h0 l) (hB l) hA.mem
      (Set.Ico_subset_Icc_self ht)) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hbd
  rw [Real.norm_eq_abs, one_smul, zero_smul, axisExp_zero] at h
  have e : F (axisExp T x) - 1 ^ 2 / 2 * (τ * kerForm q x x) -
      (F 1 - 0 ^ 2 / 2 * (τ * kerForm q x x)) = F (axisExp T x) - F 1 - τ / 2 * kerForm q x x := by
    ring
  rwa [e] at h

end Ray

/-! ## Section 5. A potential near the unit field along the triangular waves of an axis -/

section Class

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **A potential near the unit field, read along an axis `T` of the group**: gauge invariant, at
    rest at the unit field, with the local bound of the third order at the fields near the unit,
    and with a gauge-null kernel with the symmetries of the cube as its second order there. -/
structure AxisClass (F : (Link4D N → M) → ℝ) (S₀ : Set M) (T₀ : Submodule ℝ M) (T : M)
    (q w : Link4D N → Link4D N → ℝ) (τ : M → ℝ) (r₀ b₃ η : ℝ) : Prop where
  gauge : GaugeFun F S₀ T₀
  rest : ∀ l : Link4D N, ∀ a ∈ T₀, rightDer (atLink l a) F 1 = 0
  three : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → (∀ e, ‖U e - 1‖ ≤ r₀) → ∀ e,
    BoundThree F T₀ U e fun e' e'' ↦ b₃ * (w e e' * w e e'')
  ker : ∀ l e : Link4D N, ∀ a ∈ T₀, rightDers [atLink l a, atLink e T] F 1 = τ a * q l e
  sym : SymNullKernel q
  size : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)

/-- **The numbers of an axis**: its norm, the radius on which its exponentials are near the unit,
    the linear function `τ` that the second order reads, and the row sums of the weights. -/
structure AxisNumbers (S₀ : Set M) (T₀ : Submodule ℝ M) (T : M) (w : Link4D N → Link4D N → ℝ)
    (τ : M → ℝ) (r₀ r₁ τ₁ S : ℝ) : Prop where
  axis : GroupAxis S₀ T₀ T
  norm_le : ‖T‖ ≤ 1
  near : ∀ s : ℝ, |s| ≤ r₁ → ‖NormedSpace.exp (s • T) - 1‖ ≤ r₀
  pos : 0 < τ T
  bound : ∀ a ∈ T₀, |τ a| ≤ τ₁ * ‖a‖
  weight : ∀ e e', 0 ≤ w e e'
  row : ∀ l : Link4D N, ∑ e, w l e * siteInfDist l.1 e.1 ≤ S

variable [CompleteSpace M] {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} {T : M}
  {q w : Link4D N → Link4D N → ℝ} {τ : M → ℝ} {r₀ r₁ b₃ η τ₁ S f : ℝ} {P : ℕ} {c : Fin 4 → ℝ}

omit [CompleteSpace M] in
/-- The third derivative at a link of a triangular wave, along the wave less the gradient of the
    gauge function of the link. -/
theorem third_triWave_le (hF : AxisClass F S₀ T₀ T q w τ r₀ b₃ η)
    (hA : AxisNumbers S₀ T₀ T w τ r₀ r₁ τ₁ S) (hb : 0 ≤ b₃) (hP : 0 < P) (hN : ∀ μ, 4 * P ∣ N μ)
    (hf : 0 ≤ f) (hfP : 2 * P * f ≤ r₁) (ρ : Fin 4) (hc : ∀ a, |c a| ≤ 1) (l : Link4D N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {a : M} (ha : a ∈ T₀) :
    |rightDers [atLink l a, axisField T (triWave P f ρ c - latticeGrad4D (triGauge P f ρ c l)),
        axisField T (triWave P f ρ c - latticeGrad4D (triGauge P f ρ c l))] F
        (axisExp T (t • triWave P f ρ c))| ≤ ‖a‖ * (b₃ * (5 * f * S) ^ 2) := by
  have hmem := fun e : Link4D N ↦ axisExp_mem hF.gauge hA.axis (t • triWave P f ρ c) e
  have hnear : ∀ e : Link4D N, ‖axisExp T (t • triWave P f ρ c) e - 1‖ ≤ r₀ := by
    intro e
    refine hA.near _ ?_
    change |t * triWave P f ρ c e| ≤ r₁
    rw [abs_mul, abs_of_nonneg ht.1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
      (abs_triWave_le hP hf ρ hc e)).trans hfP
  obtain ⟨y, hy⟩ : ∃ y, y = triWave P f ρ c - latticeGrad4D (triGauge P f ρ c l) := ⟨_, rfl⟩
  have hyn : ∀ e, ‖axisField T y e‖ ≤ 5 * f * siteInfDist l.1 e.1 := by
    intro e
    have h1 : |y e| ≤ 5 * f * siteInfDist l.1 e.1 := by
      rw [hy]
      exact abs_triWave_sub_grad_le hP hN hf ρ hc l e
    change ‖y e • T‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hA.norm_le).trans h1
  have hym : ∀ e, axisField T y e ∈ T₀ := fun e ↦ T₀.smul_mem _ hA.axis.mem
  have h := hF.three _ hmem hnear l a ha (axisField T y) (axisField T y) hym hym
  rw [← hy]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a))
  have hsum0 : 0 ≤ ∑ e, w l e * ‖axisField T y e‖ :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (hA.weight l e) (norm_nonneg _)
  have hsum : ∑ e, w l e * ‖axisField T y e‖ ≤ 5 * f * S := by
    have h1 : ∑ e, w l e * ‖axisField T y e‖ ≤
        ∑ e, 5 * f * (w l e * siteInfDist l.1 e.1) :=
      Finset.sum_le_sum fun e _ ↦ by
        have h2 := mul_le_mul_of_nonneg_left (hyn e) (hA.weight l e)
        linarith
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hA.row l) (by linarith))
  have e1 : (sumThree (fun e' e'' ↦ b₃ * (w l e' * w l e'')) (fun e ↦ ‖axisField T y e‖)
      fun e ↦ ‖axisField T y e‖) = b₃ * (∑ e, w l e * ‖axisField T y e‖) ^ 2 := by
    unfold sumThree
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ ↦ by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum 2) hb

/-- **The first derivative at a link of a triangular wave**: the current of the kernel at the link,
    up to the bound of the third order. -/
theorem abs_rightDer_triWave_le (hF : AxisClass F S₀ T₀ T q w τ r₀ b₃ η)
    (hA : AxisNumbers S₀ T₀ T w τ r₀ r₁ τ₁ S) (hb : 0 ≤ b₃) (hτ : 0 ≤ τ₁) (hP : 0 < P)
    (hN : ∀ μ, 4 * P ∣ N μ) (hf : 0 ≤ f) (hfP : 2 * P * f ≤ r₁) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) (l : Link4D N) {a : M} (ha : a ∈ T₀) :
    |rightDer (atLink l a) F (axisExp T (triWave P f ρ c))| ≤
      ‖a‖ * (τ₁ * |kerCur q (triWave P f ρ c) l| + b₃ * (5 * f * S) ^ 2) := by
  have hB0 : 0 ≤ b₃ * (5 * f * S) ^ 2 := mul_nonneg hb (sq_nonneg _)
  obtain ⟨b, hb', hbn, h⟩ := exists_rightDer_axisExp_sub_le hF.gauge hA.axis hF.rest
    (sub_add_cancel (triWave P f ρ c) (latticeGrad4D (triGauge P f ρ c l))).symm
    (triGauge_source f ρ c l)
    (fun t ht a ha ↦ third_triWave_le hF hA hb hP hN hf hfP ρ hc l ht ha) hB0 ha
  have hs := hF.gauge.smooth
  have hcur : rightDers [atLink l b, axisField T (triWave P f ρ c)] F 1 =
      τ b * kerCur q (triWave P f ρ c) l := by
    have e1 : rightDer (axisField T (triWave P f ρ c)) F =
        fun U ↦ ∑ e, triWave P f ρ c e * rightDer (atLink e T) F U :=
      funext fun U ↦ rightDer_axisField T _ F U
    have e2 : rightDer (atLink l b)
        (fun U ↦ ∑ e, triWave P f ρ c e * rightDer (atLink e T) F U) 1 =
        ∑ e, rightDer (atLink l b) (fun U ↦ triWave P f ρ c e * rightDer (atLink e T) F U) 1 :=
      rightDer_sum_fun Finset.univ (fun e ↦ contDiff_const.mul (contDiff_rightDer hs _)) _ 1
    change rightDer (atLink l b) (rightDer (axisField T (triWave P f ρ c)) F) 1 = _
    rw [e1, e2]
    unfold kerCur
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have e3 : rightDer (atLink l b) (fun U ↦ triWave P f ρ c e * rightDer (atLink e T) F U) 1 =
        triWave P f ρ c e * rightDer (atLink l b) (rightDer (atLink e T) F) 1 :=
      linDer_const_mul_fun (contDiff_rightDer hs _) _ _ 1
    have e4 : rightDer (atLink l b) (rightDer (atLink e T) F) 1 = τ b * q l e := hF.ker l e b hb'
    rw [e3, e4]
    ring
  rw [hcur] at h
  have h2 : |τ b * kerCur q (triWave P f ρ c) l| ≤
      ‖a‖ * (τ₁ * |kerCur q (triWave P f ρ c) l|) := by
    rw [abs_mul]
    have h3 : |τ b| ≤ τ₁ * ‖a‖ :=
      (hA.bound b hb').trans (mul_le_mul_of_nonneg_left hbn hτ)
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (kerCur q (triWave P f ρ c) l))
    linarith
  have h5 := abs_add_le (rightDer (atLink l a) F (axisExp T (triWave P f ρ c)) -
    τ b * kerCur q (triWave P f ρ c) l) (τ b * kerCur q (triWave P f ρ c) l)
  rw [sub_add_cancel] at h5
  linarith

/-- **The potential at a triangular wave at the second order.** -/
theorem abs_triWave_sub_half_kerForm_le (hF : AxisClass F S₀ T₀ T q w τ r₀ b₃ η)
    (hA : AxisNumbers S₀ T₀ T w τ r₀ r₁ τ₁ S) (hb : 0 ≤ b₃) (hP : 0 < P)
    (hN : ∀ μ, 4 * P ∣ N μ) (hf : 0 ≤ f) (hfP : 2 * P * f ≤ r₁) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) :
    |F (axisExp T (triWave P f ρ c)) - F 1 -
      τ T / 2 * kerForm q (triWave P f ρ c) (triWave P f ρ c)| ≤
      200 * (Fintype.card (Site4D N) * f ^ 2) * (P * f * (b₃ * S ^ 2)) := by
  have h := abs_ray_sub_half_kerForm_le hF.gauge hA.axis hF.rest
    (fun l e ↦ hF.ker l e T hA.axis.mem)
    (fun l ↦ (sub_add_cancel (triWave P f ρ c) (latticeGrad4D (triGauge P f ρ c l))).symm)
    (fun l ↦ triGauge_source f ρ c l)
    (fun l t ht a ha ↦ third_triWave_le hF hA hb hP hN hf hfP ρ hc l ht ha)
  refine h.trans ?_
  have h1 : ∑ l, |triWave (N := N) P f ρ c l| ≤ Fintype.card (Site4D N) * 4 * (2 * P * f) := by
    refine (Finset.sum_le_sum fun l _ ↦ abs_triWave_le hP hf ρ hc l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e : Fintype.card (Link4D N) = Fintype.card (Site4D N) * 4 := by
      rw [show Fintype.card (Link4D N) = Fintype.card (Site4D N × Fin 4) from rfl,
        Fintype.card_prod, Fintype.card_fin]
    rw [e, Nat.cast_mul, Nat.cast_ofNat]
  have hB0 : 0 ≤ b₃ * (5 * f * S) ^ 2 := mul_nonneg hb (sq_nonneg _)
  have h2 : ‖T‖ * (b₃ * (5 * f * S) ^ 2) ≤ b₃ * (5 * f * S) ^ 2 :=
    mul_le_of_le_one_left hB0 hA.norm_le
  have h3 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) hB0) (by positivity)
  refine h3.trans (le_of_eq ?_)
  ring

end Class

/-! ## Section 6. The two marginal numbers from the values at two waves -/

section Cube

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m p : ℕ} [NeZero m] {f η : ℝ} {c : Fin 4 → ℝ}

theorem card_link_eq : (Fintype.card (Link4D N) : ℝ) = 4 * Fintype.card (Site4D N) := by
  have e : Fintype.card (Link4D N) = Fintype.card (Site4D N) * 4 := by
    rw [show Fintype.card (Link4D N) = Fintype.card (Site4D N × Fin 4) from rfl,
      Fintype.card_prod, Fintype.card_fin]
  rw [e, Nat.cast_mul, Nat.cast_ofNat, mul_comm]

theorem sum_sq_le_four (hc : ∀ a, |c a| ≤ 1) : ∑ a, c a ^ 2 ≤ 4 := by
  have h : ∀ a, c a ^ 2 ≤ 1 := fun a ↦ (sq_le_one_iff_abs_le_one _).mpr (hc a)
  refine (Finset.sum_le_sum fun a _ ↦ h a).trans (le_of_eq ?_)
  norm_num

/-- The Maxwell current of the triangular wave in square norm: small when the period is long. -/
theorem sqrt_current_triWave_le (hp : 0 < p) (hN : ∀ μ, 4 * p ^ 2 ∣ N μ) (hf : 0 ≤ f) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) (hcρ : c ρ = 0) :
    √(linkNormSq (maxwellCur (triWave (N := N) (p ^ 2) f ρ c))) ≤
      3 * (f / p) * √(Fintype.card (Site4D N)) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  unfold triWave
  rw [linkNormSq_maxwellCur_wave ρ _ hcρ, sum_site_bend_triWave (pow_pos hp 2) hN, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_pow, div_pow]
  have h1 := sum_sq_le_four hc
  have h2 : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 2 * (Fintype.card (Site4D N) * f ^ 2) := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have e : (3 : ℝ) ^ 2 * (f ^ 2 / (p : ℝ) ^ 2) * Fintype.card (Site4D N) =
      9 / 2 * (2 / (p : ℝ) ^ 2 * (Fintype.card (Site4D N) * f ^ 2)) := by ring
  rw [e]
  linarith

theorem sqrt_curl_triWave_le (hp : 0 < p) (hN : ∀ μ, 4 * p ^ 2 ∣ N μ) (hf : 0 ≤ f) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) (hcρ : c ρ = 0) :
    √(coarseCurlForm (triWave (N := N) (p ^ 2) f ρ c)) ≤ 2 * f * √(Fintype.card (Site4D N)) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  unfold triWave
  rw [coarseCurlForm_wave ρ _ hcρ, sum_site_rise_triWave (pow_pos hp 2) hN, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_right (sum_sq_le_four hc)
    (by positivity : (0 : ℝ) ≤ Fintype.card (Site4D N) * f ^ 2)
  linarith

theorem sqrt_norm_triWave_le (hp : 0 < p) (hm : 4 * p ^ 2 ∣ m) (hf : 0 ≤ f)
    (ρ : Fin 4) (hc : ∀ a, |c a| ≤ 1) :
    √(linkNormSq (triWave (N := N) (p ^ 2) f ρ c)) ≤ m * f * √(Fintype.card (Site4D N)) := by
  have hm1 : 4 * p ^ 2 ≤ m := Nat.le_of_dvd (NeZero.pos m) hm
  have hm2 : (4 : ℝ) * (p : ℝ) ^ 2 ≤ m := by exact_mod_cast hm1
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  unfold triWave
  rw [linkNormSq_wave, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h1 : ∑ x : Site4D N, (f * tri (p ^ 2) (x ρ)) ^ 2 ≤
      Fintype.card (Site4D N) * (f * (2 * (p : ℝ) ^ 2)) ^ 2 := by
    refine (Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (mul_nonneg hf (tri_nonneg _))
      (mul_le_mul_of_nonneg_left (tri_le (pow_pos hp 2) (x ρ)) hf) 2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow]
  have h2 : (0 : ℝ) ≤ ∑ x : Site4D N, (f * tri (p ^ 2) (x ρ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 := mul_le_mul (sum_sq_le_four hc) h1 h2 (by norm_num)
  have h4 : ((4 : ℝ) * (p : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm2 2
  have h5 := mul_le_mul_of_nonneg_right h4
    (by positivity : (0 : ℝ) ≤ f ^ 2 * Fintype.card (Site4D N))
  have e : (4 : ℝ) * (Fintype.card (Site4D N) * (f * (2 * (p : ℝ) ^ 2)) ^ 2) =
      (4 * (p : ℝ) ^ 2) ^ 2 * (f ^ 2 * Fintype.card (Site4D N)) := by ring
  rw [e] at h3
  linarith

omit [∀ μ, NeZero (N μ)] in
theorem side_facts (hp : 0 < p) (hm : 4 * p ^ 2 ∣ m) :
    (2 ≤ m) ∧ (1 : ℝ) ≤ m ∧ (p : ℝ) ≤ m := by
  have hm1 : 4 * p ^ 2 ≤ m := Nat.le_of_dvd (NeZero.pos m) hm
  have h1 : p ≤ p ^ 2 := by nlinarith
  have h2 : p ≤ m := by omega
  have h3 : 2 ≤ m := by omega
  refine ⟨h3, ?_, by exact_mod_cast h2⟩
  have : (2 : ℝ) ≤ m := by exact_mod_cast h3
  linarith

/-- **The current of the kernel along a triangular wave, summed over the links.** -/
theorem sum_abs_kerCur_triWave_le (hp : 0 < p) (hN : N = cube4 m) (hm : 4 * p ^ 2 ∣ m)
    {q : Link4D N → Link4D N → ℝ} (hη : 0 ≤ η) (hs : SymNullKernel q)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) (hf : 0 ≤ f) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) (hcρ : c ρ = 0) :
    ∑ l, |kerCur q (triWave (p ^ 2) f ρ c) l| ≤
      8 * curConst * (η / p) * (Fintype.card (Site4D N) * f) := by
  obtain ⟨hm2, hm1, hpm⟩ := side_facts hp hm
  have hNd : ∀ μ, 4 * p ^ 2 ∣ N μ := fun μ ↦ by
    rw [hN]
    exact hm
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨s, hs'⟩ : ∃ s, s = √((Fintype.card (Site4D N) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs' ▸ Real.sqrt_nonneg _
  have hs2 : s * s = Fintype.card (Site4D N) := by
    rw [hs']
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h1 := sqrt_linkNormSq_kerCur_le hN hm2 hη hs hq (triWave (p ^ 2) f ρ c)
  have h2 := sqrt_current_triWave_le hp hNd hf ρ hc hcρ
  have h3 := sqrt_norm_triWave_le (N := N) hp hm hf ρ hc
  rw [← hs'] at h2 h3
  have h4 : √(linkNormSq (triWave (N := N) (p ^ 2) f ρ c)) / (m : ℝ) ^ 5 ≤ f / p * s := by
    rw [div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    have h5 : (p : ℝ) ≤ (m : ℝ) ^ 4 := hpm.trans (le_self_pow₀ hm1 (by norm_num))
    have h6 : (m : ℝ) * f * s * p ≤ f * s * (m : ℝ) ^ 5 := by
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ m * f * s)
      calc (m : ℝ) * f * s * p ≤ m * f * s * (m : ℝ) ^ 4 := h7
        _ = f * s * (m : ℝ) ^ 5 := by ring
    calc (m : ℝ) * f * s = m * f * s * p / p := by field_simp
      _ ≤ f * s * (m : ℝ) ^ 5 / p := div_le_div_of_nonneg_right h6 hp'.le
      _ = f / p * s * (m : ℝ) ^ 5 := by ring
  have hC : 0 ≤ curConst * η := mul_nonneg curConst_nonneg hη
  have h8 : √(linkNormSq (kerCur q (triWave (p ^ 2) f ρ c))) ≤ curConst * η * (4 * (f / p) * s) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  refine (sum_abs_le_sqrt_card_mul _).trans ?_
  have h9 : √(Fintype.card (Link4D N) : ℝ) = 2 * s := by
    rw [card_link_eq, Real.sqrt_mul (by norm_num), hs',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]
  refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_)
  rw [← hs2]
  ring

/-- **The irrelevant part of the kernel along a triangular wave.** -/
theorem abs_irrKer_triWave_le (hp : 0 < p) (hN : N = cube4 m) (hm : 4 * p ^ 2 ∣ m)
    {q : Link4D N → Link4D N → ℝ} (hη : 0 ≤ η) (hs : SymNullKernel q)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) (hf : 0 ≤ f) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) (hcρ : c ρ = 0) :
    |kerForm (irrKer q) (triWave (p ^ 2) f ρ c) (triWave (p ^ 2) f ρ c)| ≤
      7 * irrConst * (η / p) * (Fintype.card (Site4D N) * f ^ 2) := by
  obtain ⟨hm2, hm1, hpm⟩ := side_facts hp hm
  have hNd : ∀ μ, 4 * p ^ 2 ∣ N μ := fun μ ↦ by
    rw [hN]
    exact hm
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨-, -, h1⟩ := irrKer_bounds hN hm2 hη hs hq
  obtain ⟨s, hs'⟩ : ∃ s, s = √((Fintype.card (Site4D N) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs' ▸ Real.sqrt_nonneg _
  have hs2 : s * s = Fintype.card (Site4D N) := by
    rw [hs']
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h2 := sqrt_current_triWave_le hp hNd hf ρ hc hcρ
  have h3 := sqrt_norm_triWave_le (N := N) hp hm hf ρ hc
  have h4 := sqrt_curl_triWave_le hp hNd hf ρ hc hcρ
  rw [← hs'] at h2 h3 h4
  refine (h1 _ _).trans ?_
  have h5 := mul_le_mul h4 h2 (Real.sqrt_nonneg _) (by positivity)
  have h6 : √(linkNormSq (triWave (N := N) (p ^ 2) f ρ c)) *
      √(linkNormSq (triWave (N := N) (p ^ 2) f ρ c)) / (m : ℝ) ^ 5 ≤ f ^ 2 / p * (s * s) := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul h3 h3 (Real.sqrt_nonneg _) (by positivity)).trans ?_
    have h7 : (p : ℝ) ≤ (m : ℝ) ^ 3 := hpm.trans (le_self_pow₀ hm1 (by norm_num))
    have h8 := mul_le_mul_of_nonneg_left h7
      (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * f ^ 2 * (s * s))
    calc (m : ℝ) * f * s * (m * f * s) = (m : ℝ) ^ 2 * f ^ 2 * (s * s) * p / p := by
          field_simp
      _ ≤ (m : ℝ) ^ 2 * f ^ 2 * (s * s) * (m : ℝ) ^ 3 / p := div_le_div_of_nonneg_right h8 hp'.le
      _ = f ^ 2 / p * (s * s) * (m : ℝ) ^ 5 := by ring
  have hC : 0 ≤ irrConst * η := mul_nonneg irrConst_nonneg hη
  refine (mul_le_mul_of_nonneg_left (add_le_add h5 h6) hC).trans (le_of_eq ?_)
  rw [← hs2]
  ring

/-- The two polarizations: along the sum and along the difference of the first two axes. -/
def polPlus : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- The polarization of the reflected wave. -/
def polMinus : Fin 4 → ℝ := ![-1, 1, 0, 0]

theorem polPlus_facts : (∀ a, |polPlus a| ≤ 1) ∧ polPlus 3 = 0 ∧ ∑ a, polPlus a = 2 ∧
    ∑ a, polPlus a ^ 2 = 2 := by
  refine ⟨fun a ↦ ?_, rfl, ?_, ?_⟩
  · fin_cases a <;> norm_num [polPlus]
  · rw [Fin.sum_univ_four]
    norm_num [polPlus]
  · rw [Fin.sum_univ_four]
    norm_num [polPlus]

theorem polMinus_facts : (∀ a, |polMinus a| ≤ 1) ∧ polMinus 3 = 0 ∧ ∑ a, polMinus a = 0 ∧
    ∑ a, polMinus a ^ 2 = 2 := by
  refine ⟨fun a ↦ ?_, rfl, ?_, ?_⟩
  · fin_cases a <;> norm_num [polMinus]
  · rw [Fin.sum_univ_four]
    norm_num [polMinus]
  · rw [Fin.sum_univ_four]
    norm_num [polMinus]

/-- **The form of a kernel at the two waves through its two marginal numbers.** -/
theorem abs_kerForm_waves_sub_le (hp : 0 < p) (hN : N = cube4 m) (hm : 4 * p ^ 2 ∣ m)
    {q : Link4D N → Link4D N → ℝ} (hη : 0 ≤ η) (hs : SymNullKernel q)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) (hf : 0 ≤ f) :
    |kerForm q (triWave (p ^ 2) f 3 polPlus) (triWave (p ^ 2) f 3 polPlus) -
        (Fintype.card (Site4D N) * f ^ 2) * (2 * margCurl q - 6 * margAniso q)| ≤
      7 * irrConst * (η / p) * (Fintype.card (Site4D N) * f ^ 2) ∧
    |kerForm q (triWave (p ^ 2) f 3 polMinus) (triWave (p ^ 2) f 3 polMinus) -
        (Fintype.card (Site4D N) * f ^ 2) * (2 * margCurl q - 2 * margAniso q)| ≤
      7 * irrConst * (η / p) * (Fintype.card (Site4D N) * f ^ 2) := by
  have hNd : ∀ μ, 4 * p ^ 2 ∣ N μ := fun μ ↦ by
    rw [hN]
    exact hm
  have key : ∀ c : Fin 4 → ℝ, (∀ a, |c a| ≤ 1) → c 3 = 0 → ∑ a, c a ^ 2 = 2 →
      |kerForm q (triWave (p ^ 2) f 3 c) (triWave (p ^ 2) f 3 c) -
        (Fintype.card (Site4D N) * f ^ 2) * (2 * margCurl q -
          ((∑ a, c a) ^ 2 + 2) * margAniso q)| ≤
        7 * irrConst * (η / p) * (Fintype.card (Site4D N) * f ^ 2) := by
    intro c hc hc3 hc2
    have h1 := abs_irrKer_triWave_le hp hN hm hη hs hq hf 3 hc hc3
    rw [kerForm_irrKer] at h1
    have h2 : curlPair (triWave (N := N) (p ^ 2) f 3 c) (triWave (p ^ 2) f 3 c) =
        2 * (Fintype.card (Site4D N) * f ^ 2) := by
      rw [curlPair_self]
      unfold triWave
      rw [coarseCurlForm_wave 3 _ hc3, sum_site_rise_triWave (pow_pos hp 2) hNd, hc2]
    have h3 : anisoPair (triWave (N := N) (p ^ 2) f 3 c) (triWave (p ^ 2) f 3 c) =
        ((∑ a, c a) ^ 2 + 2) * (Fintype.card (Site4D N) * f ^ 2) := by
      unfold triWave
      rw [anisoPair_wave 3 _ hc3, sum_site_rise_triWave (pow_pos hp 2) hNd, hc2]
    rw [h2, h3] at h1
    have e : margCurl q * (2 * (Fintype.card (Site4D N) * f ^ 2)) -
        margAniso q * (((∑ a, c a) ^ 2 + 2) * (Fintype.card (Site4D N) * f ^ 2)) =
        (Fintype.card (Site4D N) * f ^ 2) * (2 * margCurl q -
          ((∑ a, c a) ^ 2 + 2) * margAniso q) := by ring
    rwa [e] at h1
  obtain ⟨a1, a2, a3, a4⟩ := polPlus_facts
  obtain ⟨b1, b2, b3, b4⟩ := polMinus_facts
  have k1 := key polPlus a1 a2 a4
  have k2 := key polMinus b1 b2 b4
  rw [a3, show ((2 : ℝ) ^ 2 + 2) = 6 by norm_num] at k1
  rw [b3, show ((0 : ℝ) ^ 2 + 2) = 2 by norm_num] at k2
  exact ⟨k1, k2⟩

end Cube

/-! ## Section 7. The change of a potential along a field that joins it to another -/

section Joined

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type} [NormedRing M] [NormedAlgebra ℝ M]

/-- The derivative along a direction of the joint space that holds the parameter. -/
theorem rightDer_dirAt {F : ℝ × (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) (e : Fin 3 → M)
    (j : Link4D N) (i : Fin 3) (t : ℝ) (V : Link4D N → M) :
    rightDer (dirAt e j i) F (t, V) = rightDer (atLink j (e i)) (fun U ↦ F (t, U)) V := by
  have h1 : HasFDerivAt (fun U : Link4D N → M ↦ F (t, U))
      ((fderiv ℝ F (t, V)).comp (ContinuousLinearMap.inr ℝ ℝ (Link4D N → M))) V :=
    (hasFDerivAt_of_smooth hF (t, V)).comp V (hasFDerivAt_prodMk_right t V)
  rw [rightDer_apply, rightDer_apply, h1.fderiv]
  change fderiv ℝ F (t, V) (t * 0, V * Pi.single j (e i)) =
    fderiv ℝ F (t, V) (0, V * atLink j (e i))
  rw [mul_zero]
  rfl

/-- **The divergence of a field at one point**, from a bound `N₀` at each link for the divergence of
    the field itself, a bound `y` for its components and the derivatives of the potential. -/
theorem abs_fieldDiv_le {F : ℝ × (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) {e : Fin 3 → M}
    {Y : Link4D N → Fin 3 → ℝ × (Link4D N → M) → ℝ} {N₀ y : ℝ} (hy : 0 ≤ y) {D : Link4D N → ℝ}
    {t : ℝ} {V : Link4D N → M}
    (h0 : ∀ j, |∑ i, rightDer (dirAt e j i) (Y j i) (t, V)| ≤ N₀)
    (h1 : ∀ j i, |Y j i (t, V)| ≤ y)
    (hD : ∀ j i, |rightDer (atLink j (e i)) (fun U ↦ F (t, U)) V| ≤ D j) :
    |fieldDiv e F Y (t, V)| ≤ Fintype.card (Link4D N) * N₀ + 3 * y * ∑ j, D j := by
  have h : ∀ j, |∑ i, (rightDer (dirAt e j i) (Y j i) (t, V) -
      Y j i (t, V) * rightDer (dirAt e j i) F (t, V))| ≤ N₀ + 3 * y * D j := by
    intro j
    rw [Finset.sum_sub_distrib]
    refine (abs_sub _ _).trans (add_le_add (h0 j) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ i, |Y j i (t, V) * rightDer (dirAt e j i) F (t, V)| ≤ y * D j := fun i ↦ by
      rw [abs_mul, rightDer_dirAt hF]
      exact mul_le_mul (h1 j i) (hD j i) (abs_nonneg _) hy
    refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold fieldDiv
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ h j).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- **A family of potentials joined by a field.** The members at the parameters of `[0, 1]` are of
    one class near the unit field, and the change with the parameter is the divergence of the field
    `Y`; the field is bounded by `y₁` at the abelian fields of the axis, the divergence of the field
    itself by `N₀` at each link. `X` is the set of the abelian fields that are read. -/
structure JoinedPotentials (e : Fin 3 → M) (F : ℝ × (Link4D N → M) → ℝ)
    (Y : Link4D N → Fin 3 → ℝ × (Link4D N → M) → ℝ) (S₀ : Set M) (T₀ : Submodule ℝ M) (T : M)
    (q : ℝ → Link4D N → Link4D N → ℝ) (w : Link4D N → Link4D N → ℝ) (τ : M → ℝ)
    (r₀ b₃ η E N₀ y : ℝ) (X : Set (Link4D N → ℝ)) : Prop where
  smooth : ContDiff ℝ ∞ F
  cls : ∀ t ∈ Set.Icc (0 : ℝ) 1, AxisClass (fun U ↦ F (t, U)) S₀ T₀ T (q t) w τ r₀ b₃ η
  dir_mem : ∀ i, e i ∈ T₀
  dir_norm : ∀ i, ‖e i‖ ≤ E
  change : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X, F (t₁, axisExp T x) - F (0, axisExp T x) =
    ∫ t in (0 : ℝ)..t₁, fieldDiv e F Y (t, axisExp T x)
  div : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X, ∀ j,
    |∑ i, rightDer (dirAt e j i) (Y j i) (t, axisExp T x)| ≤ N₀
  size : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X, ∀ j i, |Y j i (t, axisExp T x)| ≤ y

variable {e : Fin 3 → M} {F : ℝ × (Link4D N → M) → ℝ}
  {Y : Link4D N → Fin 3 → ℝ × (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} {T : M}
  {q : ℝ → Link4D N → Link4D N → ℝ} {w : Link4D N → Link4D N → ℝ} {τ : M → ℝ}
  {r₀ r₁ b₃ η E N₀ N₁ y τ₁ S f t₁ : ℝ} {X : Set (Link4D N → ℝ)} {p m : ℕ} {c : Fin 4 → ℝ}

theorem abs_change_le {x : Link4D N → ℝ} {B : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (h : F (t₁, axisExp T x) - F (0, axisExp T x) =
      ∫ t in (0 : ℝ)..t₁, fieldDiv e F Y (t, axisExp T x))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |fieldDiv e F Y (t, axisExp T x)| ≤ B) :
    |F (t₁, axisExp T x) - F (0, axisExp T x)| ≤ B := by
  rw [h]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t₁) (C := B)
    (f := fun t ↦ fieldDiv e F Y (t, axisExp T x)) fun t ht ↦ by
      rw [Set.uIoc_of_le ht₁.1] at ht
      exact hB t ⟨ht.1.le, ht.2.trans ht₁.2⟩
  rw [sub_zero, abs_of_nonneg ht₁.1] at h1
  have h2 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  exact h1.trans (mul_le_of_le_one_right h2 ht₁.2)

variable [CompleteSpace M] [NeZero m]

omit [CompleteSpace M] in
/-- The change of the potential at the unit field along the joining field: the potential is at rest
    there, so the divergence of the field itself is all that is left. -/
theorem abs_change_unit_le (hF : JoinedPotentials e F Y S₀ T₀ T q w τ r₀ b₃ η E N₀ y X)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 ∈ X) (hy : 0 ≤ y) :
    |F (t₁, 1) - F (0, 1)| ≤ Fintype.card (Site4D N) * (4 * N₀) := by
  have h1 : axisExp T (0 : Link4D N → ℝ) = 1 := axisExp_zero T
  have h2 := abs_change_le ht₁ (hF.change t₁ ht₁ 0 h0) (B := Fintype.card (Site4D N) * (4 * N₀))
    fun t ht ↦ by
      have h3 := abs_fieldDiv_le hF.smooth hy (D := fun _ ↦ 0) (hF.div t ht 0 h0)
        (hF.size t ht 0 h0) fun j i ↦ by
          rw [h1]
          exact le_of_eq (abs_eq_zero.mpr ((hF.cls t ht).rest j (e i) (hF.dir_mem i)))
      rw [Finset.sum_const_zero, mul_zero, add_zero, card_link_eq] at h3
      exact h3.trans (le_of_eq (by ring))
  rwa [h1] at h2

/-- **The change of the potential at a triangular wave along the joining field.** -/
theorem abs_change_triWave_le (hF : JoinedPotentials e F Y S₀ T₀ T q w τ r₀ b₃ η E N₀ y X)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (hA : AxisNumbers S₀ T₀ T w τ r₀ r₁ τ₁ S) (hb : 0 ≤ b₃) (hη : 0 ≤ η) (hτ : 0 ≤ τ₁)
    (hE : 0 ≤ E) (hy : 0 ≤ y) (hp : 0 < p) (hN : N = cube4 m) (hm : 4 * p ^ 2 ∣ m) (hf : 0 ≤ f)
    (hfP : 2 * (p : ℝ) ^ 2 * f ≤ r₁) (ρ : Fin 4) (hc : ∀ a, |c a| ≤ 1) (hcρ : c ρ = 0)
    (hX : triWave (p ^ 2) f ρ c ∈ X) :
    |F (t₁, axisExp T (triWave (p ^ 2) f ρ c)) - F (0, axisExp T (triWave (p ^ 2) f ρ c))| ≤
      Fintype.card (Site4D N) * (4 * N₀ +
        3 * y * E * f * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2))) := by
  have hNd : ∀ μ, 4 * p ^ 2 ∣ N μ := fun μ ↦ by
    rw [hN]
    exact hm
  have hfP' : 2 * ((p ^ 2 : ℕ) : ℝ) * f ≤ r₁ := by
    rw [Nat.cast_pow]
    exact hfP
  refine abs_change_le ht₁ (hF.change t₁ ht₁ _ hX) fun t ht ↦ ?_
  have hcls := hF.cls t ht
  have h1 := abs_fieldDiv_le hF.smooth hy
    (D := fun j ↦ E * (τ₁ * |kerCur (q t) (triWave (p ^ 2) f ρ c) j| + b₃ * (5 * f * S) ^ 2))
    (hF.div t ht _ hX) (hF.size t ht _ hX) fun j i ↦ by
      refine (abs_rightDer_triWave_le hcls hA hb hτ (pow_pos hp 2) hNd hf hfP' ρ hc j
        (hF.dir_mem i)).trans (mul_le_mul_of_nonneg_right (hF.dir_norm i) ?_)
      have := abs_nonneg (kerCur (q t) (triWave (p ^ 2) f ρ c) j)
      positivity
  refine h1.trans ?_
  have h2 := sum_abs_kerCur_triWave_le hp hN hm hη hcls.sym hcls.size hf ρ hc hcρ
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_link_eq]
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hτ)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hy) hE)
  refine le_trans (le_of_eq ?_) (add_le_add_left h3
    (Fintype.card (Site4D N) * (4 * N₀) + 3 * y * E * (4 * Fintype.card (Site4D N) *
      (b₃ * (5 * f * S) ^ 2)))) |>.trans (le_of_eq ?_)
  · ring
  · ring

/-- **The error with which two joined potentials have the same marginal numbers**: `η / p` for the
    irrelevant part of the kernels along a wave of the half period `2 p²`, `p² f b₃` for the third
    order at a wave of the slope `f`, `N₀ / f²` for the divergence of the joining field itself, and
    the joining field against the first derivatives of the potential. -/
def joinError (τ₀ τ₁ b₃ η E N₀ N₁ S f : ℝ) (p : ℕ) : ℝ :=
  14 * irrConst * (η / p) + 2 / τ₀ * (400 * ((p : ℝ) ^ 2 * f * (b₃ * S ^ 2)) + 8 * (N₀ / f ^ 2) +
    3 * N₁ * E * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2)))

theorem abs_le_of_wave_pair {A a Z : ℝ} (hA : 0 < A) (h : |A * a| ≤ A * Z) : |a| ≤ Z := by
  rw [abs_mul, abs_of_pos hA] at h
  exact le_of_mul_le_mul_left h hA

/-- The two marginal numbers from the values of a pair of forms at the two waves. -/
theorem abs_pair_le {u v Z : ℝ} (h1 : |2 * u - 6 * v| ≤ Z) (h2 : |2 * u - 2 * v| ≤ Z) :
    |u| ≤ Z ∧ |v| ≤ Z := by
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **THE MARGINAL NUMBERS OF TWO JOINED POTENTIALS AGREE UP TO `joinError`**, those of the member
    at any parameter `t₁` of `[0, 1]` with those of the member at the parameter zero. The joining
    field is bounded by `N₁ f` at the abelian waves of the slope `f`. -/
theorem abs_marginal_sub_le (hF : JoinedPotentials e F Y S₀ T₀ T q w τ r₀ b₃ η E N₀ (N₁ * f) X)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (hA : AxisNumbers S₀ T₀ T w τ r₀ r₁ τ₁ S) (hb : 0 ≤ b₃) (hη : 0 ≤ η) (hτ : 0 ≤ τ₁)
    (hE : 0 ≤ E) (hN₁ : 0 ≤ N₁) (hp : 0 < p) (hN : N = cube4 m) (hm : 4 * p ^ 2 ∣ m) (hf : 0 < f)
    (hfP : 2 * (p : ℝ) ^ 2 * f ≤ r₁) (h0 : 0 ∈ X) (hX₁ : triWave (p ^ 2) f 3 polPlus ∈ X)
    (hX₂ : triWave (p ^ 2) f 3 polMinus ∈ X) :
    |margCurl (q t₁) - margCurl (q 0)| ≤ joinError (τ T) τ₁ b₃ η E N₀ N₁ S f p ∧
      |margAniso (q t₁) - margAniso (q 0)| ≤ joinError (τ T) τ₁ b₃ η E N₀ N₁ S f p := by
  have hNd : ∀ μ, 4 * p ^ 2 ∣ N μ := fun μ ↦ by
    rw [hN]
    exact hm
  have hfP' : 2 * ((p ^ 2 : ℕ) : ℝ) * f ≤ r₁ := by
    rw [Nat.cast_pow]
    exact hfP
  have hy : 0 ≤ N₁ * f := mul_nonneg hN₁ hf.le
  have hcard : (0 : ℝ) < Fintype.card (Site4D N) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Fintype.card (Site4D N) * f ^ 2 := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hAdef]
    positivity
  have hunit := abs_change_unit_le hF ht₁ h0 hy
  have hc0 := hF.cls 0 ⟨le_rfl, zero_le_one⟩
  have hc1 := hF.cls t₁ ht₁
  -- the forms of the two kernels at a wave
  have key : ∀ c : Fin 4 → ℝ, (∀ a, |c a| ≤ 1) → c 3 = 0 → triWave (p ^ 2) f 3 c ∈ X →
      |kerForm (q t₁) (triWave (p ^ 2) f 3 c) (triWave (p ^ 2) f 3 c) -
        kerForm (q 0) (triWave (p ^ 2) f 3 c) (triWave (p ^ 2) f 3 c)| ≤
      A * (2 / τ T * (400 * ((p : ℝ) ^ 2 * f * (b₃ * S ^ 2)) + 8 * (N₀ / f ^ 2) +
        3 * N₁ * E * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2)))) := by
    intro c hc hc3 hX
    have k1 := abs_triWave_sub_half_kerForm_le hc1 hA hb (pow_pos hp 2) hNd hf.le hfP' 3 hc
    have k0 := abs_triWave_sub_half_kerForm_le hc0 hA hb (pow_pos hp 2) hNd hf.le hfP' 3 hc
    have kc := abs_change_triWave_le hF ht₁ hA hb hη hτ hE hy hp hN hm hf.le hfP 3 hc hc3 hX
    rw [← hAdef, Nat.cast_pow] at k1 k0
    obtain ⟨Q₁, hQ₁⟩ : ∃ Q, Q = kerForm (q t₁) (triWave (p ^ 2) f 3 c)
        (triWave (p ^ 2) f 3 c) := ⟨_, rfl⟩
    obtain ⟨Q₀, hQ₀⟩ : ∃ Q, Q = kerForm (q 0) (triWave (p ^ 2) f 3 c) (triWave (p ^ 2) f 3 c) :=
      ⟨_, rfl⟩
    rw [← hQ₁] at k1
    rw [← hQ₀] at k0
    rw [← hQ₁, ← hQ₀]
    have hτT := hA.pos
    have e1 : Fintype.card (Site4D N) * (4 * N₀) = A * (4 * (N₀ / f ^ 2)) := by
      rw [hAdef]
      field_simp
    have e2 : Fintype.card (Site4D N) * (4 * N₀ + 3 * (N₁ * f) * E * f *
        (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2))) = A * (4 * (N₀ / f ^ 2) +
          3 * N₁ * E * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2))) := by
      rw [hAdef]
      field_simp
    rw [e1] at hunit
    rw [e2] at kc
    have h1 : |τ T / 2 * (Q₁ - Q₀)| ≤ A * (400 * ((p : ℝ) ^ 2 * f * (b₃ * S ^ 2)) +
        8 * (N₀ / f ^ 2) +
        3 * N₁ * E * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2))) := by
      obtain ⟨a1, a2⟩ := abs_le.mp k1
      obtain ⟨b1, b2⟩ := abs_le.mp k0
      obtain ⟨c1, c2⟩ := abs_le.mp kc
      obtain ⟨d1, d2⟩ := abs_le.mp hunit
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / τ T)
    have e3 : 2 / τ T * (τ T / 2 * |Q₁ - Q₀|) = |Q₁ - Q₀| := by
      field_simp
    rw [e3] at h2
    exact h2.trans (le_of_eq (by ring))
  obtain ⟨a1, a2, -, -⟩ := polPlus_facts
  obtain ⟨b1, b2, -, -⟩ := polMinus_facts
  have kp := key polPlus a1 a2 hX₁
  have km := key polMinus b1 b2 hX₂
  obtain ⟨p1, m1⟩ := abs_kerForm_waves_sub_le hp hN hm hη hc1.sym hc1.size hf.le
  obtain ⟨p0, m0⟩ := abs_kerForm_waves_sub_le hp hN hm hη hc0.sym hc0.size hf.le
  rw [← hAdef] at p1 m1 p0 m0
  refine abs_pair_le (abs_le_of_wave_pair hApos ?_) (abs_le_of_wave_pair hApos ?_)
  · unfold joinError
    obtain ⟨x1, x2⟩ := abs_le.mp kp
    obtain ⟨y1, y2⟩ := abs_le.mp p1
    obtain ⟨z1, z2⟩ := abs_le.mp p0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · unfold joinError
    obtain ⟨x1, x2⟩ := abs_le.mp km
    obtain ⟨y1, y2⟩ := abs_le.mp m1
    obtain ⟨z1, z2⟩ := abs_le.mp m0
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **THE SECOND MARGINAL NUMBER OF A POTENTIAL JOINED TO ONE THAT TAKES ONE VALUE AT THE TWO
    WAVES**, a wave and its image under the reflection of one axis: it is at most `joinError`. -/
theorem abs_margAniso_le (hF : JoinedPotentials e F Y S₀ T₀ T q w τ r₀ b₃ η E N₀ (N₁ * f) X)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (hA : AxisNumbers S₀ T₀ T w τ r₀ r₁ τ₁ S) (hb : 0 ≤ b₃) (hη : 0 ≤ η) (hτ : 0 ≤ τ₁)
    (hE : 0 ≤ E) (hN₁ : 0 ≤ N₁) (hN₀ : 0 ≤ N₀) (hp : 0 < p) (hN : N = cube4 m)
    (hm : 4 * p ^ 2 ∣ m) (hf : 0 < f) (hfP : 2 * (p : ℝ) ^ 2 * f ≤ r₁)
    (hX₁ : triWave (p ^ 2) f 3 polPlus ∈ X) (hX₂ : triWave (p ^ 2) f 3 polMinus ∈ X)
    (href : F (0, axisExp T (triWave (p ^ 2) f 3 polPlus)) =
      F (0, axisExp T (triWave (p ^ 2) f 3 polMinus))) :
    |margAniso (q t₁)| ≤ joinError (τ T) τ₁ b₃ η E N₀ N₁ S f p := by
  have hNd : ∀ μ, 4 * p ^ 2 ∣ N μ := fun μ ↦ by
    rw [hN]
    exact hm
  have hfP' : 2 * ((p ^ 2 : ℕ) : ℝ) * f ≤ r₁ := by
    rw [Nat.cast_pow]
    exact hfP
  have hy : 0 ≤ N₁ * f := mul_nonneg hN₁ hf.le
  have hcard : (0 : ℝ) < Fintype.card (Site4D N) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Fintype.card (Site4D N) * f ^ 2 := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hAdef]
    positivity
  have hc1 := hF.cls t₁ ht₁
  obtain ⟨a1, a2, -, -⟩ := polPlus_facts
  obtain ⟨b1, b2, -, -⟩ := polMinus_facts
  have k1 := abs_triWave_sub_half_kerForm_le hc1 hA hb (pow_pos hp 2) hNd hf.le hfP' 3 a1
  have k2 := abs_triWave_sub_half_kerForm_le hc1 hA hb (pow_pos hp 2) hNd hf.le hfP' 3 b1
  have c1 := abs_change_triWave_le hF ht₁ hA hb hη hτ hE hy hp hN hm hf.le hfP 3 a1 a2 hX₁
  have c2 := abs_change_triWave_le hF ht₁ hA hb hη hτ hE hy hp hN hm hf.le hfP 3 b1 b2 hX₂
  obtain ⟨p1, m1⟩ := abs_kerForm_waves_sub_le hp hN hm hη hc1.sym hc1.size hf.le
  rw [← hAdef, Nat.cast_pow] at k1 k2
  rw [← hAdef] at p1 m1
  rw [href] at c1
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q, Q = kerForm (q t₁) (triWave (p ^ 2) f 3 polPlus)
      (triWave (p ^ 2) f 3 polPlus) := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q, Q = kerForm (q t₁) (triWave (p ^ 2) f 3 polMinus)
      (triWave (p ^ 2) f 3 polMinus) := ⟨_, rfl⟩
  rw [← hQ₁] at k1 p1
  rw [← hQ₂] at k2 m1
  have hτT := hA.pos
  have e2 : Fintype.card (Site4D N) * (4 * N₀ + 3 * (N₁ * f) * E * f *
      (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2))) = A * (4 * (N₀ / f ^ 2) +
        3 * N₁ * E * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2))) := by
    rw [hAdef]
    field_simp
  rw [e2] at c1 c2
  have hG0 : 0 ≤ 3 * N₁ * E * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2)) := by
    have := curConst_nonneg
    positivity
  have hP0 : 0 ≤ (p : ℝ) ^ 2 * f * (b₃ * S ^ 2) := by positivity
  have hN0 : 0 ≤ N₀ / f ^ 2 := by positivity
  have h1 : |τ T / 2 * (Q₁ - Q₂)| ≤ A * (2 * (400 * ((p : ℝ) ^ 2 * f * (b₃ * S ^ 2)) +
      8 * (N₀ / f ^ 2) +
      3 * N₁ * E * (8 * τ₁ * curConst * (η / p) + 100 * f * (b₃ * S ^ 2)))) := by
    have g1 := mul_nonneg hApos.le hG0
    have g2 := mul_nonneg hApos.le hP0
    have g3 := mul_nonneg hApos.le hN0
    obtain ⟨x1, x2⟩ := abs_le.mp k1
    obtain ⟨y1, y2⟩ := abs_le.mp k2
    obtain ⟨z1, z2⟩ := abs_le.mp c1
    obtain ⟨w1, w2⟩ := abs_le.mp c2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / τ T)
  have e3 : 2 / τ T * (τ T / 2 * |Q₁ - Q₂|) = |Q₁ - Q₂| := by
    field_simp
  rw [e3] at h2
  have hI : 0 ≤ irrConst * (η / p) := mul_nonneg irrConst_nonneg (by positivity)
  refine abs_le_of_wave_pair hApos ?_
  unfold joinError
  have g4 := mul_nonneg hApos.le hI
  obtain ⟨x1, x2⟩ := abs_le.mp h2
  obtain ⟨y1, y2⟩ := abs_le.mp p1
  obtain ⟨z1, z2⟩ := abs_le.mp m1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **THE ERROR IS A SMALL PART OF THE SHARPNESS**: with the third order at most `c₃ κ` and the
    kernels at most `c₂ κ`, and the numbers of the joining field free of `κ`, for every `ε > 0`
    there are a period `p = 2^j` and a slope `f` such that the error is at most `ε κ` from a
    sharpness on. -/
theorem exists_joinError_le {τ₀ τ₁ c₂ c₃ E N₀ N₁ S r₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 ≤ τ₁)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hE : 0 ≤ E) (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁) (hr₁ : 0 < r₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∃ f : ℝ, 0 < f ∧ 2 * (((2 : ℕ) ^ j : ℕ) : ℝ) ^ 2 * f ≤ r₁ ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ κ : ℝ, κ₀ ≤ κ →
        joinError τ₀ τ₁ (c₃ * κ) (c₂ * κ) E N₀ N₁ S f (2 ^ j) ≤ ε * κ := by
  have hI := irrConst_nonneg
  have hC := curConst_nonneg
  -- the period
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = 14 * irrConst * c₂ +
      2 / τ₀ * (3 * N₁ * E * (8 * τ₁ * curConst * c₂)) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    positivity
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 4 * K₁ / ε < 2 ^ j := pow_unbounded_of_one_lt _ one_lt_two
  have hP : (0 : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ) := by positivity
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (((2 : ℕ) ^ j : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hPj : P = 2 ^ j := by
    rw [hPdef, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hPj] at hj
  have h1 : K₁ / P ≤ ε / 4 := by
    rw [div_lt_iff₀ hε] at hj
    rw [div_le_iff₀ hP]
    linarith
  -- the slope
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = 2 / τ₀ * (400 * (P ^ 2 * (c₃ * S ^ 2)) +
      3 * N₁ * E * (100 * (c₃ * S ^ 2))) := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    positivity
  obtain ⟨f, hf⟩ : ∃ f, f = min (r₁ / (2 * P ^ 2)) (ε / (4 * (K₂ + 1))) := ⟨_, rfl⟩
  have hf0 : 0 < f := by
    rw [hf]
    exact lt_min (by positivity) (by positivity)
  have hf1 : 2 * P ^ 2 * f ≤ r₁ := by
    have h2 : f ≤ r₁ / (2 * P ^ 2) := by
      rw [hf]
      exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hf2 : K₂ * f ≤ ε / 4 := by
    have h2 : f ≤ ε / (4 * (K₂ + 1)) := by
      rw [hf]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  -- the sharpness
  refine ⟨j, f, hf0, by rw [← hPdef]; exact hf1, 64 * N₀ / (τ₀ * f ^ 2 * ε) + 1, by positivity,
    fun κ hκ ↦ ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have h3 : 2 / τ₀ * (8 * (N₀ / f ^ 2)) ≤ ε / 4 * κ := by
    have h4 : 64 * N₀ / (τ₀ * f ^ 2 * ε) ≤ κ := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    have e : 2 / τ₀ * (8 * (N₀ / f ^ 2)) = 16 * N₀ / (τ₀ * f ^ 2) := by
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have h5 := mul_le_mul_of_nonneg_right h1 hκ0.le
  have h6 := mul_le_mul_of_nonneg_right hf2 hκ0.le
  have e : joinError τ₀ τ₁ (c₃ * κ) (c₂ * κ) E N₀ N₁ S f (2 ^ j) =
      K₁ / P * κ + K₂ * f * κ + 2 / τ₀ * (8 * (N₀ / f ^ 2)) := by
    unfold joinError
    rw [← hPdef, hK₁, hK₂]
    ring
  rw [e]
  have h7 : 0 ≤ ε * κ := by positivity
  linarith

end Joined

/-! ## Section 8. The second order of a potential at the unit field is a kernel of the cube -/

section Moves

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- A link field read at the links moved by a bijection. -/
def linkMove (σ : Link4D N ≃ Link4D N) : (Link4D N → M) →L[ℝ] Link4D N → M :=
  ContinuousLinearMap.pi fun e ↦ ContinuousLinearMap.proj (σ e)

omit [∀ μ, NeZero (N μ)] in
theorem linkMove_apply (σ : Link4D N ≃ Link4D N) (U : Link4D N → M) (e : Link4D N) :
    linkMove σ U e = U (σ e) := rfl

omit [∀ μ, NeZero (N μ)] in
theorem linkMove_atLink (σ : Link4D N ≃ Link4D N) (l : Link4D N) (a : M) :
    linkMove σ (atLink (σ l) a) = atLink l a := by
  funext e
  rw [linkMove_apply]
  by_cases he : e = l
  · rw [he, atLink_same, atLink_same]
  · rw [atLink_ne he, atLink_ne fun h ↦ he (σ.injective h)]

/-- Reading a link field at moved links is smooth. -/
theorem contDiff_linkMove (σ : Link4D N ≃ Link4D N) :
    ContDiff ℝ ∞ fun V : Link4D N → M ↦ linkMove σ V :=
  contDiff_pi.mpr fun e ↦ contDiff_apply ℝ (fun _ : Link4D N ↦ M) (σ e)

/-- Reading a link field at moved links is its own derivative. -/
theorem hasFDerivAt_linkMove (σ : Link4D N ≃ Link4D N) (U : Link4D N → M) :
    HasFDerivAt (fun V : Link4D N → M ↦ linkMove σ V) (linkMove (N := N) (M := M) σ) U := by
  change HasFDerivAt (fun (V : Link4D N → M) (e : Link4D N) ↦ V (σ e))
    (ContinuousLinearMap.pi fun e ↦ ContinuousLinearMap.proj (σ e)) U
  exact hasFDerivAt_pi.mpr fun e ↦ hasFDerivAt_apply (𝕜 := ℝ) (σ e) U

theorem rightDer_comp_linkMove {H : (Link4D N → M) → ℝ} (hH : ContDiff ℝ ∞ H)
    (σ : Link4D N ≃ Link4D N) (X U : Link4D N → M) :
    rightDer X (fun V ↦ H (linkMove σ V)) U = rightDer (linkMove σ X) H (linkMove σ U) := by
  have h1 : HasFDerivAt (fun V ↦ H (linkMove σ V))
      ((fderiv ℝ H (linkMove σ U)).comp (linkMove σ)) U :=
    (hasFDerivAt_of_smooth hH (linkMove σ U)).comp U (hasFDerivAt_linkMove σ U)
  rw [rightDer_apply, rightDer_apply, h1.fderiv]
  rfl

theorem rightDers_comp_linkMove {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : Link4D N ≃ Link4D N) (X Z U : Link4D N → M) :
    rightDers [X, Z] (fun V ↦ F (linkMove σ V)) U =
      rightDers [linkMove σ X, linkMove σ Z] F (linkMove σ U) := by
  have e1 : rightDer Z (fun V ↦ F (linkMove σ V)) =
      fun V ↦ rightDer (linkMove σ Z) F (linkMove σ V) :=
    funext fun V ↦ rightDer_comp_linkMove hF σ Z V
  change rightDer X (rightDer Z fun V ↦ F (linkMove σ V)) U = _
  rw [e1, rightDer_comp_linkMove (contDiff_rightDer hF _)]
  rfl

/-- The second derivative along a link and a field of the axis, expanded over the links. -/
theorem rightDers_link_axisField {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) (l : Link4D N)
    (b T : M) (x : Link4D N → ℝ) (U : Link4D N → M) :
    rightDers [atLink l b, axisField T x] F U =
      ∑ e, x e * rightDers [atLink l b, atLink e T] F U := by
  have hX : axisField T x = ∑ e, x e • atLink e T := by
    rw [← sum_atLink (axisField T x)]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    funext e
    change atLink l' (x l' • T) e = x l' • atLink l' T e
    by_cases he : e = l'
    · rw [he, atLink_same, atLink_same]
    · rw [atLink_ne he, atLink_ne he, smul_zero]
  have e1 : rightDer (axisField T x) F = fun V ↦ ∑ e, x e * rightDer (atLink e T) F V :=
    funext fun V ↦ by
      rw [hX, rightDer_sum_dir]
      exact Finset.sum_congr rfl fun l' _ ↦ rightDer_smul_dir _ _ F V
  change rightDer (atLink l b) (rightDer (axisField T x) F) U = _
  rw [e1, rightDer_sum_fun Finset.univ fun e ↦ contDiff_const.mul (contDiff_rightDer hF _)]
  exact Finset.sum_congr rfl fun e _ ↦ linDer_const_mul_fun (contDiff_rightDer hF _) _ _ U

/-- **The kernel of a potential at the unit field along an axis.** -/
def unitKer (F : (Link4D N → M) → ℝ) (T : M) (l e : Link4D N) : ℝ :=
  rightDers [atLink l T, atLink e T] F 1

omit [NormedAlgebra ℝ M] in
theorem brk_atLink_self (T : M) (l e : Link4D N) : brk (atLink l T) (atLink e T) = 0 := by
  funext e'
  change atLink l T e' * atLink e T e' - atLink e T e' * atLink l T e' = 0
  rcases eq_or_ne e' l with h1 | h1
  · rcases eq_or_ne e' e with h2 | h2
    · rw [← h1, ← h2, sub_self]
    · rw [atLink_ne h2, mul_zero, zero_mul, sub_zero]
  · rw [atLink_ne h1, mul_zero, zero_mul, sub_zero]

theorem unitKer_symm {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) (T : M) (l e : Link4D N) :
    unitKer F T l e = unitKer F T e l := by
  have h := rightDer_comm hF (atLink l T) (atLink e T) 1
  rw [brk_atLink_self, rightDer_zero_dir, add_zero] at h
  exact h

variable [CompleteSpace M] {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
  {T B C : M} {τ : M → ℝ} {r s : ℝ}

/-- **The second derivative at the unit field of a potential that a move of the links leaves
    unchanged on the fields of the group** does not change when both links are moved. -/
theorem rightDers_moved_links (hF : GaugeFun F S₀ T₀) (h1 : (1 : M) ∈ S₀) {σ : Link4D N ≃ Link4D N}
    (h : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → F (linkMove σ U) = F U) (l e : Link4D N) {a b : M}
    (ha : a ∈ T₀) (hb : b ∈ T₀) :
    rightDers [atLink (σ l) a, atLink (σ e) b] F 1 = rightDers [atLink l a, atLink e b] F 1 := by
  have hs : ContDiff ℝ ∞ fun V : Link4D N → M ↦ F (linkMove σ V) :=
    hF.smooth.comp (contDiff_linkMove σ)
  have hS := rightStable_links (N := N) hF.move
  have h2 : ∀ V : Link4D N → M, (∀ e', V e' ∈ S₀) →
      rightDer (atLink (σ e) b) (fun V ↦ F (linkMove σ V) - F V) V = 0 := fun V hV ↦
    rightDer_eq_zero_of_zero_on hS (hs.sub hF.smooth)
      (fun V' hV' ↦ sub_eq_zero.mpr (h V' hV')) (fun e' ↦ atLink_mem (σ e) hb e') hV
  have h3 : rightDer (atLink (σ l) a)
      (rightDer (atLink (σ e) b) fun V ↦ F (linkMove σ V) - F V) 1 = 0 :=
    rightDer_eq_zero_of_zero_on hS (contDiff_rightDer (hs.sub hF.smooth) _) h2
      (fun e' ↦ atLink_mem (σ l) ha e') (fun _ ↦ h1)
  have h4 := congrFun (rightDers_sub_fun hs hF.smooth [atLink (σ l) a, atLink (σ e) b]) 1
  have h5 := h4.symm.trans h3
  have h6 := rightDers_comp_linkMove hF.smooth σ (atLink (σ l) a) (atLink (σ e) b) 1
  rw [linkMove_atLink, linkMove_atLink] at h6
  exact (sub_eq_zero.mp h5).symm.trans h6

/-- The kernel of a gauge-invariant potential does not see the gradients. -/
theorem sum_unitKer_grad (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T) (φ : Site4D N → ℝ)
    (l : Link4D N) : ∑ e, unitKer F T l e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0 := by
  have h := rightDers_link_grad hF hA 0 (φ := fun x ↦ φ x - φ l.1) (l₀ := l) (sub_self _) hA.mem
  rw [axisExp_zero, rightDers_link_axisField hF.smooth] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_) h
  change _ = (φ (shiftSite4D e.1 e.2) - φ l.1 - (φ e.1 - φ l.1)) * unitKer F T l e
  ring

/-- **The second derivative at the unit field under the conjugations of the group**, at the first
    order: the brackets of the two directions with one direction of the group cancel. -/
theorem rightDers_brk_add (hF : GaugeFun F S₀ T₀) (h1 : (1 : M) ∈ S₀) (l e : Link4D N) {a b c : M}
    (ha : a ∈ T₀) (hb : b ∈ T₀) (hc : c ∈ T₀) :
    rightDers [atLink l (brk c a), atLink e b] F 1 +
      rightDers [atLink l a, atLink e (brk c b)] F 1 = 0 := by
  have h := rightDers_append_latticeGrad4D hF.smooth hF.move h1 hF.inv (φ := fun _ ↦ c)
    (fun _ ↦ hc) [atLink l a, atLink e b] (fun X hX e' ↦ by
      rcases List.mem_cons.mp hX with h' | h'
      · rw [h']
        exact atLink_mem l ha e'
      · rw [List.mem_singleton.mp h']
        exact atLink_mem e hb e')
  have e0 : latticeGrad4D (fun _ : Site4D N ↦ c) = 0 := funext fun _ ↦ sub_self c
  have e1 : rightDers ([atLink l a, atLink e b] ++ [0]) F 1 = 0 := by
    change rightDer (atLink l a) (rightDer (atLink e b) (rightDer 0 F)) 1 = 0
    rw [show rightDer (0 : Link4D N → M) F = fun _ ↦ (0 : ℝ) from
        funext fun U ↦ rightDer_zero_dir F U,
      show rightDer (atLink e b) (fun _ : Link4D N → M ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from
        funext fun U ↦ linDer_zero_fun _ U]
    exact linDer_zero_fun _ 1
  have e2 : ∀ (l' : Link4D N) (a' : M),
      brk (srcField fun _ : Site4D N ↦ c) (atLink l' a') = atLink l' (brk c a') := by
    intro l' a'
    funext e'
    change c * atLink l' a' e' - atLink l' a' e' * c = atLink l' (brk c a') e'
    by_cases he : e' = l'
    · rw [he, atLink_same, atLink_same]
      rfl
    · rw [atLink_ne he, atLink_ne he, mul_zero, zero_mul, sub_zero]
  rw [e0, e1, brkDers_cons, brkDers_singleton] at h
  change 0 = rightDers [brk _ (atLink l a), atLink e b] F 1 +
    rightDers [atLink l a, brk _ (atLink e b)] F 1 at h
  rw [e2, e2] at h
  exact h.symm

/-- **A frame of the directions with the brackets of SU(2)**: `T`, `B`, `C`, with the coordinate
    `τ` along `T`. -/
structure AxisFrame (T₀ : Submodule ℝ M) (T B C : M) (τ : M → ℝ) (r s : ℝ) : Prop where
  memT : T ∈ T₀
  memB : B ∈ T₀
  memC : C ∈ T₀
  span : ∀ a ∈ T₀, ∃ b c : ℝ, a = τ a • T + (b • B + c • C)
  ner : r ≠ 0
  nes : s ≠ 0
  brk_BC : brk B C = r • T
  brk_CT : brk C T = s • B
  brk_TB : brk T B = s • C

omit [∀ μ, NeZero (N μ)] [CompleteSpace M] in
theorem atLink_smul (l : Link4D N) (c : ℝ) (a : M) : atLink l (c • a) = c • atLink l a := by
  funext e
  change atLink l (c • a) e = c • atLink l a e
  by_cases he : e = l
  · rw [he, atLink_same, atLink_same]
  · rw [atLink_ne he, atLink_ne he, smul_zero]

omit [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] [CompleteSpace M] in
theorem atLink_add (l : Link4D N) (a b : M) : atLink l (a + b) = atLink l a + atLink l b := by
  funext e
  change atLink l (a + b) e = atLink l a e + atLink l b e
  by_cases he : e = l
  · rw [he, atLink_same, atLink_same, atLink_same]
  · rw [atLink_ne he, atLink_ne he, atLink_ne he, add_zero]

/-- A gauge-invariant potential is at rest at the unit field. -/
theorem rest_of_frame (hF : GaugeFun F S₀ T₀) (h1 : (1 : M) ∈ S₀) (hB : AxisFrame T₀ T B C τ r s)
    (l : Link4D N) {a : M} (ha : a ∈ T₀) : rightDer (atLink l a) F 1 = 0 := by
  refine rightDer_one_eq_zero hF.smooth hF.move h1 T₀.zero_mem hF.inv (fun x hx ↦ ?_)
    fun e ↦ atLink_mem l ha e
  obtain ⟨b, c, hbc⟩ := hB.span x hx
  have k : ∀ {u v w : M} {t : ℝ}, u ∈ T₀ → v ∈ T₀ → t ≠ 0 → brk u v = t • w →
      w ∈ Submodule.span ℝ {b : M | ∃ c ∈ T₀, ∃ x ∈ T₀, b = brk c x} := by
    intro u v w t hu hv ht h
    have h2 : w = t⁻¹ • brk u v := by rw [h, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)
  rw [hbc]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (k hB.memB hB.memC hB.ner hB.brk_BC))
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (k hB.memC hB.memT hB.nes hB.brk_CT))
      (Submodule.smul_mem _ _ (k hB.memT hB.memB hB.nes hB.brk_TB)))

/-- **THE SECOND DERIVATIVE AT THE UNIT FIELD IS ONE KERNEL**: along any direction at the first link
    and the axis at the second it is the coordinate of the direction along the axis times the kernel
    of the axis. -/
theorem rightDers_frame (hF : GaugeFun F S₀ T₀) (h1 : (1 : M) ∈ S₀)
    (hB : AxisFrame T₀ T B C τ r s) (l e : Link4D N) {a : M} (ha : a ∈ T₀) :
    rightDers [atLink l a, atLink e T] F 1 = τ a * unitKer F T l e := by
  have hself : ∀ c : M, brk c c = 0 := fun c ↦ sub_self (c * c)
  have hz : ∀ Z : Link4D N → M, rightDers [atLink l (0 : M), Z] F 1 = 0 := fun Z ↦ by
    change rightDer (atLink l 0) (rightDer Z F) 1 = 0
    rw [show atLink l (0 : M) = 0 from Pi.single_zero l, rightDer_zero_dir]
  have hs : ∀ (X : Link4D N → M) (t : ℝ),
      rightDers [X, atLink e (t • T)] F 1 = t * rightDers [X, atLink e T] F 1 := fun X t ↦ by
    change rightDer X (rightDer (atLink e (t • T)) F) 1 = _
    rw [show rightDer (atLink e (t • T)) F = fun U ↦ t * rightDer (atLink e T) F U from
      funext fun U ↦ by rw [atLink_smul, rightDer_smul_dir]]
    exact linDer_const_mul_fun (contDiff_rightDer hF.smooth _) t _ 1
  have kB : rightDers [atLink l B, atLink e T] F 1 = 0 := by
    have h := rightDers_brk_add hF h1 l e hB.memB hB.memC hB.memB
    rw [hself, hz, zero_add, hB.brk_BC, hs] at h
    exact (mul_eq_zero.mp h).resolve_left hB.ner
  have kC : rightDers [atLink l C, atLink e T] F 1 = 0 := by
    have h := rightDers_brk_add hF h1 l e hB.memC hB.memB hB.memC
    have e1 : brk C B = (-r) • T := by
      rw [neg_smul, ← hB.brk_BC]
      exact (neg_sub (B * C) (C * B)).symm
    rw [hself, hz, zero_add, e1, hs] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hB.ner)
  obtain ⟨b, c, hbc⟩ := hB.span a ha
  have e2 : atLink l a = τ a • atLink l T + (b • atLink l B + c • atLink l C) := by
    conv_lhs => rw [hbc]
    rw [atLink_add, atLink_add, atLink_smul, atLink_smul, atLink_smul]
  change rightDer (atLink l a) (rightDer (atLink e T) F) 1 = _
  rw [e2, rightDer_add_dir, rightDer_add_dir, rightDer_smul_dir, rightDer_smul_dir,
    rightDer_smul_dir]
  change rightDer (atLink l B) (rightDer (atLink e T) F) 1 = 0 at kB
  change rightDer (atLink l C) (rightDer (atLink e T) F) 1 = 0 at kC
  rw [kB, kC, mul_zero, mul_zero, add_zero, add_zero]
  rfl

end Moves

section Cubic

variable {m : ℕ}

theorem site_congr (y : Fin 4 → ZMod m) {α γ : Fin 4} (h : α = γ) : y α = y γ := by rw [h]

/-- The sites of a cubic torus with the axes permuted. -/
def permSite (π : Equiv.Perm (Fin 4)) : Site4D (cube4 m) ≃ Site4D (cube4 m) where
  toFun x := fun ν ↦ x (π.symm ν)
  invFun x := fun ν ↦ x (π ν)
  left_inv x := funext fun ν ↦ site_congr (m := m) x (π.symm_apply_apply ν)
  right_inv x := funext fun ν ↦ site_congr (m := m) x (π.apply_symm_apply ν)

/-- The links of a cubic torus with the axes permuted. -/
def permLink (π : Equiv.Perm (Fin 4)) : Link4D (cube4 m) ≃ Link4D (cube4 m) :=
  (permSite π).prodCongr π

/-- The links of a torus moved by a translation. -/
def shiftLink {N : Fin 4 → ℕ} (z : Site4D N) : Link4D N ≃ Link4D N :=
  (Equiv.addRight z).prodCongr (Equiv.refl _)

theorem centredCoord_permSite (π : Equiv.Perm (Fin 4)) (z : Site4D (cube4 m)) (α : Fin 4) :
    centredCoord (permSite π z (π α)) = centredCoord (z α) :=
  congrArg (centredCoord (n := m)) (site_congr (m := m) z (π.symm_apply_apply α))

/-- The links at the origin go to the links at the origin. -/
theorem permLink_zero (π : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    permLink π ((0 : Site4D (cube4 m)), μ) = ((0 : Site4D (cube4 m)), π μ) :=
  Prod.ext (funext fun _ ↦ rfl) rfl

theorem permLink_apply (π : Equiv.Perm (Fin 4)) (z : Site4D (cube4 m)) (ν : Fin 4) :
    permLink π (z, ν) = (permSite π z, π ν) := rfl

variable [NeZero m] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **A potential on a cubic torus that the translations and the permutations of the axes leave
    unchanged on the fields of the group.** -/
structure CubeInvariant (F : (Link4D (cube4 m) → M) → ℝ) (S₀ : Set M) : Prop where
  shift : ∀ (z : Site4D (cube4 m)) (U : Link4D (cube4 m) → M), (∀ e, U e ∈ S₀) →
    F (linkMove (shiftLink z) U) = F U
  perm : ∀ (π : Equiv.Perm (Fin 4)) (U : Link4D (cube4 m) → M), (∀ e, U e ∈ S₀) →
    F (linkMove (permLink π) U) = F U

variable [CompleteSpace M] {F : (Link4D (cube4 m) → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
  {T B C : M} {τ : M → ℝ} {r s : ℝ}

/-- **THE KERNEL OF A GAUGE-INVARIANT POTENTIAL OF THE CUBE AT THE UNIT FIELD** is gauge-null,
    symmetric, and has the symmetries of the cube. -/
theorem symNullKernel_unitKer (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T)
    (hc : CubeInvariant F S₀) : SymNullKernel (unitKer F T) := by
  have hp : ∀ (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (z : Site4D (cube4 m)),
      crossKernel (unitKer F T) (π μ) (π ν) (permSite π z) =
        crossKernel (unitKer F T) μ ν z := fun π μ ν z ↦ by
    have h := rightDers_moved_links hF hA.one_mem (hc.perm π) ((0 : Site4D (cube4 m)), μ)
      (z, ν) hA.mem hA.mem
    rw [permLink_zero, permLink_apply] at h
    exact h
  refine ⟨fun φ e' ↦ sum_unitKer_grad hF hA φ e', unitKer_symm hF.smooth T,
    fun z x y μ ν ↦ rightDers_moved_links hF hA.one_mem (hc.shift z) (x, μ) (y, ν) hA.mem hA.mem,
    fun π μ ν α γ ↦ ?_, fun π μ ν α ↦ ?_⟩
  · unfold stiffTensor
    rw [← Equiv.sum_comp (permSite π)]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hp, centredCoord_permSite, centredCoord_permSite]
  · rw [← Equiv.sum_comp (permSite π)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hp, centredCoord_permSite]

/-- The rows of the power weight times the distance. -/
theorem sum_distPow_mul_dist_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (l : Link4D N) :
    ∑ e : Link4D N, distPow 20 (e.1 - l.1) * siteInfDist l.1 e.1 ≤ 128 := by
  have h1 : ∀ z : Site4D N, distPow 20 z * (siteInfDist 0 z : ℝ) ≤ distPow 19 z := fun z ↦ by
    have h2 := distPow_mul_pow (N := N) (by norm_num : 1 ≤ 20) z
    have h3 := distPow_nonneg 20 z
    rw [pow_one, mul_add, mul_one] at h2
    change distPow 20 z * (siteInfDist 0 z : ℝ) ≤ distPow (20 - 1) z
    linarith
  rw [Fintype.sum_prod_type]
  have h4 : ∀ x : Site4D N, ∑ _μ : Fin 4, distPow 20 (x - l.1) * (siteInfDist l.1 x : ℝ) ≤
      4 * distPow 19 (x - l.1) := fun x ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      siteInfDist_eq_zero_sub l.1 x]
    have h5 := h1 (x - l.1)
    push_cast
    linarith
  refine (Finset.sum_le_sum fun x _ ↦ h4 x).trans ?_
  have h7 : ∑ x : Site4D N, distPow 19 (x - l.1) = ∑ x : Site4D N, distPow 19 x :=
    Equiv.sum_comp (Equiv.subRight l.1) (distPow 19)
  rw [← Finset.mul_sum, h7]
  have h6 := sum_distPow_le (N := N) (by norm_num : 6 ≤ 19)
  linarith

/-- **THE CLASS ALONG AN AXIS** of a gauge-invariant potential with the symmetries of the cube, from
    its local bounds of the second order at the unit field and of the third order near it. -/
theorem axisClass_of_cube (hF : GaugeFun F S₀ T₀) (hA : GroupAxis S₀ T₀ T) (hT : ‖T‖ ≤ 1)
    (hB : AxisFrame T₀ T B C τ r s) (hc : CubeInvariant F S₀) {b₂ b₃ r₀ : ℝ} (hb₂ : 0 ≤ b₂)
    (h2 : ∀ e, BoundTwo F T₀ 1 e fun e' ↦ b₂ * distPow 20 (e'.1 - e.1))
    (h3 : ∀ U : Link4D (cube4 m) → M, (∀ e, U e ∈ S₀) → (∀ e, ‖U e - 1‖ ≤ r₀) → ∀ e,
      BoundThree F T₀ U e fun e' e'' ↦
        b₃ * (distPow 20 (e'.1 - e.1) * distPow 20 (e''.1 - e.1))) :
    AxisClass F S₀ T₀ T (unitKer F T) (fun e e' ↦ distPow 20 (e'.1 - e.1)) τ r₀ b₃ b₂ where
  gauge := hF
  rest l a ha := rest_of_frame hF hA.one_mem hB l ha
  three := h3
  ker l e a ha := rightDers_frame hF hA.one_mem hB l e ha
  sym := symNullKernel_unitKer hF hA hc
  size l e := by
    have h := h2 l T hA.mem (atLink e T) fun e' ↦ atLink_mem e hA.mem e'
    have e1 : sumTwo (fun e' ↦ b₂ * distPow 20 (e'.1 - l.1)) (fun e' ↦ ‖atLink e T e'‖) =
        b₂ * distPow 20 (e.1 - l.1) * ‖T‖ := by
      unfold sumTwo
      refine (Finset.sum_eq_single e (fun e' _ he' ↦ ?_)
        fun h' ↦ absurd (Finset.mem_univ e) h').trans ?_
      · change b₂ * distPow 20 (e'.1 - l.1) * ‖atLink e T e'‖ = 0
        rw [atLink_ne he', norm_zero, mul_zero]
      · change b₂ * distPow 20 (e.1 - l.1) * ‖atLink e T e‖ = _
        rw [atLink_same]
    rw [e1] at h
    have h4 : 0 ≤ b₂ * distPow 20 (e.1 - l.1) := mul_nonneg hb₂ (distPow_nonneg _ _)
    refine h.trans ?_
    have h5 : ‖T‖ * (b₂ * distPow 20 (e.1 - l.1) * ‖T‖) =
        b₂ * distPow 20 (e.1 - l.1) * (‖T‖ * ‖T‖) := by ring
    rw [h5]
    refine mul_le_of_le_one_right h4 ?_
    calc ‖T‖ * ‖T‖ ≤ 1 * 1 := mul_le_mul hT hT (norm_nonneg T) zero_le_one
      _ = 1 := one_mul 1

end Cubic

/-! ## Section 9. The axis of SU(2) -/

section Axis

open scoped Matrix Matrix.Norms.Frobenius

/-- The directions of SU(2) among the two by two matrices. -/
def su2Tangent : Submodule ℝ Mat2 :=
  lieTangent (carrierRange su2Lie) (isClosed_carrierRange su2Lie)

/-- The matrices of SU(2). -/
def su2Carrier : Set Mat2 := carrierSet su2Lie

/-- **The axis of SU(2)** along which the abelian fields are taken: half of the diagonal
    direction. -/
def su2Axis : Mat2 := (1 / 2 : ℝ) • su2Dir 0

/-- The coordinate of a direction along the axis. -/
def su2Coord (a : Mat2) : ℝ := reTraceCLM 2 (star (su2Dir 0) * a)

theorem smul_su2Dir_mem (i : Fin 3) (t : ℝ) : t • su2Dir i ∈ su2Tangent := by
  refine ⟨su2Dir_skew i t, fun r ↦ ⟨su2Move i (r * t), Subtype.ext ?_⟩⟩
  change NormedSpace.exp ((r * t) • su2Dir i) = NormedSpace.exp (r • t • su2Dir i)
  rw [smul_smul]

theorem su2Dir_mem_tangent (i : Fin 3) : su2Dir i ∈ su2Tangent := by
  have h := smul_su2Dir_mem i 1
  rwa [one_smul] at h

theorem smul_su2Axis_mem (s : ℝ) : s • su2Axis ∈ su2Tangent :=
  su2Tangent.smul_mem s (smul_su2Dir_mem 0 (1 / 2))

theorem su2Coord_eq (a : Mat2) : su2Coord a = (a 0 0).im - (a 1 1).im := by
  unfold su2Coord
  rw [reTraceCLM_apply, Matrix.trace_fin_two, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [su2Dir, Matrix.conjTranspose_apply]
  ring

theorem su2Coord_su2Axis : su2Coord su2Axis = 1 := by
  rw [su2Coord_eq]
  simp [su2Axis, su2Dir]
  norm_num

/-- The directions of SU(2) are skew. -/
theorem su2Tangent_skew {a : Mat2} (ha : a ∈ su2Tangent) : aᴴ = -a := lieTangent_skew ha

theorem smul_mem_su2Tangent {a : Mat2} (ha : a ∈ su2Tangent) (r : ℝ) : r • a ∈ su2Tangent :=
  su2Tangent.smul_mem r ha

/-- The element of the group with the matrix `exp a` for a direction `a` of SU(2). -/
def su2Exp {a : Mat2} (ha : a ∈ su2Tangent) : carrierRange su2Lie :=
  ⟨expUnitary a (su2Tangent_skew ha), lieTangent_exp_one_mem ha⟩

theorem su2Hom_exp {a : Mat2} (ha : a ∈ su2Tangent) : su2Hom (su2Exp ha) = NormedSpace.exp a :=
  rfl

/-- A direction of SU(2) is a real multiple of a matrix of SU(2). -/
theorem su2Tangent_le_quat {a : Mat2} (ha : a ∈ su2Tangent) : a ∈ quatSpace := by
  have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • a)) a 0 := by
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a 0
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h2
  exact deriv_mem_of_closed (Submodule.closed_of_finiteDimensional quatSpace) h1 fun r ↦
    su2Hom_quat (su2Exp (smul_mem_su2Tangent ha r))

/-- **The coordinates of a direction of SU(2)** in the axis and the two other directions. -/
theorem su2_coords {a : Mat2} (ha : a ∈ su2Tangent) :
    ∃ b c : ℝ, a = su2Coord a • su2Axis + (b • su2Dir 1 + c • su2Dir 2) := by
  have hskew : aᴴ = -a := su2Tangent_skew ha
  obtain ⟨p, q, hpq⟩ := quat_form (su2Tangent_le_quat ha)
  have hp : p.re = 0 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hskew 0) 0)
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, hpq] at h1
    simp at h1
    linarith
  refine ⟨q.re, q.im, ?_⟩
  rw [su2Coord_eq, hpq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2Axis, su2Dir, hp] <;> ring

/-- **The three directions of SU(2) are a frame** with the brackets `4` and `1`. -/
theorem su2_axisFrame :
    AxisFrame su2Tangent su2Axis (su2Dir 1) (su2Dir 2) su2Coord 4 1 where
  memT := smul_su2Dir_mem 0 (1 / 2)
  memB := su2Dir_mem_tangent 1
  memC := su2Dir_mem_tangent 2
  span _ ha := su2_coords ha
  ner := by norm_num
  nes := one_ne_zero
  brk_BC := by
    unfold brk
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2Axis, su2Dir] <;> norm_num
  brk_CT := by
    unfold brk
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2Axis, su2Dir] <;> norm_num
  brk_TB := by
    unfold brk
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2Axis, su2Dir] <;> norm_num

theorem su2_exp_star (s : ℝ) :
    (NormedSpace.exp (s • su2Axis))ᴴ = NormedSpace.exp (-(s • su2Axis)) :=
  (Matrix.exp_conjTranspose (s • su2Axis)).symm.trans
    (congrArg NormedSpace.exp (su2Tangent_skew (smul_su2Axis_mem s)))

/-- The element of the group with the matrix `exp (s T)`. -/
def su2Turn (s : ℝ) : carrierRange su2Lie := su2Exp (smul_su2Axis_mem s)

theorem su2Hom_turn (s : ℝ) : su2Hom (su2Turn s) = NormedSpace.exp (s • su2Axis) := rfl

theorem su2Hom_turn_inv (s : ℝ) :
    su2Hom (su2Turn s)⁻¹ = NormedSpace.exp ((-s) • su2Axis) := by
  rw [neg_smul]
  exact su2_exp_star s

/-- The exponentials along the axis multiply as their parameters add. -/
theorem su2_exp_mul (r s : ℝ) : NormedSpace.exp (r • su2Axis) * NormedSpace.exp (s • su2Axis) =
    NormedSpace.exp ((r + s) • su2Axis) := exp_smul_mul_exp_smul su2Axis r s

/-- **The axis is an axis of the group SU(2)** in the sense of Section 4. -/
theorem su2_groupAxis : GroupAxis su2Carrier su2Tangent su2Axis := by
  have hg : ∀ s : ℝ, GroupField (N := fun _ ↦ 1) su2Carrier su2Tangent
      (fun _ ↦ NormedSpace.exp (s • su2Axis)) fun _ ↦ NormedSpace.exp (-(s • su2Axis)) := fun s ↦ by
    have h := groupField_carrier su2Lie (N := fun _ ↦ 1) fun _ ↦ su2Turn s
    have e : (fun _ : Link4D (fun _ : Fin 4 ↦ 1) ↦ NormedSpace.exp (-(s • su2Axis))) =
        fun _ ↦ (NormedSpace.exp (s • su2Axis))ᴴ := funext fun _ ↦ (su2_exp_star s).symm
    rw [e]
    exact h
  refine ⟨⟨1, rfl⟩, smul_su2Dir_mem 0 (1 / 2), fun s a ha ↦ (hg s).conj_mem (0, 0) a ha,
    fun s a ↦ ?_⟩
  exact ((hg s).norm_right (0, 0) _).trans ((hg s).norm_left (0, 0) a)

theorem norm_entry_le (a : Mat2) (i j : Fin 2) : ‖a i j‖ ≤ ‖a‖ := by
  rw [Matrix.frobenius_norm_def]
  have h1 : ‖a i j‖ = (‖a i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [h1]
  refine Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) ?_ (by norm_num)
  have h2 := Finset.single_le_sum (f := fun j' ↦ ‖a i j'‖ ^ (2 : ℝ))
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
  have h3 := Finset.single_le_sum (f := fun i' ↦ ∑ j', ‖a i' j'‖ ^ (2 : ℝ))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.mem_univ i)
  exact h2.trans h3

theorem abs_su2Coord_le (a : Mat2) : |su2Coord a| ≤ 2 * ‖a‖ := by
  rw [su2Coord_eq]
  have h1 := (Complex.abs_im_le_norm (a 0 0)).trans (norm_entry_le a 0 0)
  have h2 := (Complex.abs_im_le_norm (a 1 1)).trans (norm_entry_le a 1 1)
  have h3 := abs_sub (a 0 0).im (a 1 1).im
  linarith

theorem norm_su2Dir_le (i : Fin 3) : ‖su2Dir i‖ ≤ 2 := by
  rw [Matrix.frobenius_norm_def]
  have h1 : ∑ a, ∑ b, ‖su2Dir i a b‖ ^ (2 : ℝ) = 2 := by
    fin_cases i <;> simp [su2Dir, Fin.sum_univ_two] <;> norm_num
  rw [h1]
  calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

theorem norm_su2Axis_le : ‖su2Axis‖ ≤ 1 := by
  unfold su2Axis
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have := norm_su2Dir_le 0
  linarith

theorem norm_exp_axis_sub_one_le (s : ℝ) : ‖NormedSpace.exp (s • su2Axis) - 1‖ ≤ |s| := by
  have h1 : ‖NormedSpace.exp (s • su2Axis) - 1‖ ≤ ‖s • su2Axis‖ :=
    (ringNorm_eq_frobNorm (d := 2) _).le.trans
      ((frobNorm_exp_sub_one_le_of_mem su2Lie (smul_su2Axis_mem s)).trans
        (ringNorm_eq_frobNorm (d := 2) _).ge)
  refine h1.trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg s) norm_su2Axis_le

/-- **The numbers of the axis of SU(2)** with the power weight. -/
theorem su2_axisNumbers {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ : ℝ) :
    AxisNumbers su2Carrier su2Tangent su2Axis
      (fun e e' : Link4D N ↦ distPow 20 (e'.1 - e.1)) su2Coord r₀ r₀ 2 128 where
  axis := su2_groupAxis
  norm_le := norm_su2Axis_le
  near s hs := (norm_exp_axis_sub_one_le s).trans hs
  pos := by
    rw [su2Coord_su2Axis]
    exact one_pos
  bound a _ := abs_su2Coord_le a
  weight _ _ := distPow_nonneg _ _
  row l := sum_distPow_mul_dist_le l

/-- An abelian field of the axis is a field of the group. -/
theorem axisExp_eq_su2Hom {N : Fin 4 → ℕ} (x : Link4D N → ℝ) :
    axisExp su2Axis x = fun e ↦ su2Hom (su2Turn (x e)) := rfl

end Axis

/-! ## Section 10. Joining fields that turn with the gauge changes -/

section Turning

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [CompleteSpace M] {H : (Link4D N → M) → ℝ} {T : M} {y : Site4D N}

/-- A function of the link fields that the gauge changes along the axis with the value one at the
    site `y` leave alone has no derivative along the gradients that vanish at `y`. -/
theorem rightDer_grad_eq_zero_of_turn (hH : ContDiff ℝ ∞ H)
    (ht : ∀ (x : Link4D N → ℝ) (φ : Site4D N → ℝ), φ y = 0 →
      H (axisExp T (x + latticeGrad4D φ)) = H (axisExp T x))
    (x : Link4D N → ℝ) {φ : Site4D N → ℝ} (h0 : φ y = 0) :
    rightDer (axisField T (latticeGrad4D φ)) H (axisExp T x) = 0 := by
  have h := hasDerivAt_rightMove hH (axisExp T x) (axisField T (latticeGrad4D φ)) 0
  have e : (fun r : ℝ ↦ H (axisExp T x * NormedSpace.exp (r • axisField T (latticeGrad4D φ)))) =
      fun _ ↦ H (axisExp T x) := by
    funext r
    have h1 : r • latticeGrad4D φ = latticeGrad4D (r • φ) := by
      funext e
      change r * (φ (shiftSite4D e.1 e.2) - φ e.1) = r * φ (shiftSite4D e.1 e.2) - r * φ e.1
      ring
    rw [axisExp_mul_exp, h1]
    refine ht x (r • φ) ?_
    change r * φ y = 0
    rw [h0, mul_zero]
  rw [e, zero_smul, NormedSpace.exp_zero, mul_one] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (H (axisExp T x)))

/-- **A FUNCTION THAT IS ZERO AT THE UNIT FIELD AND THAT THE GAUGE CHANGES WITH THE VALUE ONE AT A
    SITE LEAVE ALONE READS THE INCREMENTS OF AN ABELIAN FIELD**: its value is at most the sum over
    the links of the field less any gradient that vanishes at the site, times the bounds of the
    first derivatives along the ray. -/
theorem abs_le_of_turn (hH : ContDiff ℝ ∞ H) (h1 : H 1 = 0)
    (ht : ∀ (x : Link4D N → ℝ) (φ : Site4D N → ℝ), φ y = 0 →
      H (axisExp T (x + latticeGrad4D φ)) = H (axisExp T x))
    {x x' : Link4D N → ℝ} {φ : Site4D N → ℝ} (hx : x = x' + latticeGrad4D φ) (h0 : φ y = 0)
    {B : Link4D N → ℝ}
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, |rightDer (atLink e T) H (axisExp T (s • x))| ≤ B e) :
    |H (axisExp T x)| ≤ ∑ e, |x' e| * B e := by
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ ↦ H (axisExp T (r • x)))
      (rightDer (axisField T x) H (axisExp T (s • x))) (Set.Icc 0 1) s := fun s _ ↦ by
    have h := hasDerivAt_rightMove hH 1 (axisField T x) s
    simp only [one_mul_exp_axisField] at h
    exact h.hasDerivWithinAt
  have hs : ∀ z : Link4D N → ℝ, rightDer (axisField T x) H (axisExp T z) =
      ∑ e, x' e * rightDer (atLink e T) H (axisExp T z) := fun z ↦ by
    have e1 : axisField T x = axisField T x' + axisField T (latticeGrad4D φ) := by
      rw [hx, axisField_add]
    rw [e1, rightDer_add_dir, rightDer_grad_eq_zero_of_turn hH ht z h0, add_zero,
      rightDer_axisField]
  have hb : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖rightDer (axisField T x) H (axisExp T (s • x))‖ ≤
      ∑ e, |x' e| * B e := by
    intro s hs'
    rw [hs, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB s (Set.Ico_subset_Icc_self hs') e) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  rwa [Real.norm_eq_abs, one_smul, zero_smul, axisExp_zero, h1, sub_zero] at h

end Turning

section JoinClass

/-- **The class of a joining field at one parameter**, for a homomorphism `ρ` of a group into the
    matrices: the components are smooth, they are zero at the unit field, those at a link do not
    change under a gauge change that is one at the target of the link, and their first derivatives
    at the fields of the group within `r₀` of the unit are at most `N₁` times the power weight of
    the exponent `20`. -/
structure JoinClass {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M]
    [NormedAlgebra ℝ M] {G : Type*} [Group G] (ρ : G →* M) (S₀ : Set M) (T₀ : Submodule ℝ M)
    (Y : Link4D N → Fin 3 → (Link4D N → M) → ℝ) (r₀ N₁ : ℝ) : Prop where
  smooth : ∀ j i, ContDiff ℝ ∞ (Y j i)
  rest : ∀ j i, Y j i 1 = 0
  turn : ∀ (γ : Site4D N → G) (U : Link4D N → G) (j : Link4D N) (i : Fin 3),
    γ (shiftSite4D j.1 j.2) = 1 →
      Y j i (fun e ↦ ρ (gaugeTransform4D γ U e)) = Y j i fun e ↦ ρ (U e)
  slope : ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) → (∀ e, ‖U e - 1‖ ≤ r₀) → ∀ (j : Link4D N)
    (i : Fin 3) (e : Link4D N), ∀ a ∈ T₀,
      |rightDer (atLink e a) (Y j i) U| ≤ ‖a‖ * (N₁ * distPow 20 (e.1 - j.1))

open scoped Matrix.Norms.Frobenius

theorem su2Turn_zero : su2Turn 0 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  change NormedSpace.exp ((0 : ℝ) • su2Axis) = 1
  rw [zero_smul, NormedSpace.exp_zero]

/-- A turn along the axis at the two ends of a link adds the increment of its angle. -/
theorem su2Hom_turn_mul_turn (a b c : ℝ) :
    su2Hom (su2Turn (-a) * su2Turn b * (su2Turn (-c))⁻¹) =
      NormedSpace.exp ((b + (c - a)) • su2Axis) := by
  have h1 : su2Hom (su2Turn (-a) * su2Turn b * (su2Turn (-c))⁻¹) =
      su2Hom (su2Turn (-a)) * su2Hom (su2Turn b) * su2Hom (su2Turn (-c))⁻¹ :=
    (map_mul su2Hom _ _).trans (congrArg (· * su2Hom (su2Turn (-c))⁻¹) (map_mul su2Hom _ _))
  have h2 : su2Hom (su2Turn (-c))⁻¹ = NormedSpace.exp (c • su2Axis) :=
    (su2Hom_turn_inv (-c)).trans
      (congrArg (fun r : ℝ ↦ NormedSpace.exp (r • su2Axis)) (neg_neg c))
  have h3 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (su2Hom_turn (-a)) (su2Hom_turn b)) h2
  have h4 : NormedSpace.exp ((-a) • su2Axis) * NormedSpace.exp (b • su2Axis) *
      NormedSpace.exp (c • su2Axis) = NormedSpace.exp ((b + (c - a)) • su2Axis) := by
    rw [su2_exp_mul, su2_exp_mul]
    exact congrArg (fun r : ℝ ↦ NormedSpace.exp (r • su2Axis)) (by ring)
  exact (h1.trans h3).trans h4

/-- A gauge change along the axis adds a gradient to an abelian field. -/
theorem su2_gauge_axisExp {N : Fin 4 → ℕ} (x : Link4D N → ℝ) (φ : Site4D N → ℝ) :
    (fun e ↦ su2Hom (gaugeTransform4D (fun z ↦ su2Turn (-φ z)) (fun e ↦ su2Turn (x e)) e)) =
      axisExp su2Axis (x + latticeGrad4D φ) :=
  funext fun e ↦ su2Hom_turn_mul_turn (φ e.1) (x e) (φ (shiftSite4D e.1 e.2))

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Y : Link4D N → Fin 3 → (Link4D N → Mat2) → ℝ}
  {r₀ N₁ f : ℝ} {P : ℕ} {c : Fin 4 → ℝ}

/-- **A joining field of the class does not change under a gradient** that is zero at the target of
    its link. -/
theorem JoinClass.turn_axis (hY : JoinClass su2Hom su2Carrier su2Tangent Y r₀ N₁)
    (x : Link4D N → ℝ) (φ : Site4D N → ℝ) (j : Link4D N) (i : Fin 3)
    (h0 : φ (shiftSite4D j.1 j.2) = 0) :
    Y j i (axisExp su2Axis (x + latticeGrad4D φ)) = Y j i (axisExp su2Axis x) := by
  have h1 : su2Turn (-φ (shiftSite4D j.1 j.2)) = 1 :=
    (congrArg su2Turn (by rw [h0, neg_zero])).trans su2Turn_zero
  have h2 := hY.turn (fun z ↦ su2Turn (-φ z)) (fun e ↦ su2Turn (x e)) j i h1
  exact ((congrArg (Y j i) (su2_gauge_axisExp x φ)).symm.trans h2).trans
    (congrArg (Y j i) (axisExp_eq_su2Hom x)).symm

theorem sum_link_distPow_le (l : Link4D N) : ∑ e : Link4D N, distPow 20 (e.1 - l.1) ≤ 128 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have h1 : ∑ x : Site4D N, distPow 20 (x - l.1) = ∑ z : Site4D N, distPow 20 z :=
    (Equiv.subRight l.1).sum_comp fun z ↦ distPow 20 z
  rw [h1]
  have h2 := sum_distPow_le (N := N) (by norm_num : 6 ≤ 20)
  push_cast
  linarith

omit [∀ μ, NeZero (N μ)] in
/-- A triangular wave of small values is a field of the group near the unit. -/
theorem triWave_near (hP : 0 < P) (hf : 0 ≤ f) (hfP : 2 * P * f ≤ r₀) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (e : Link4D N) :
    axisExp su2Axis (s • triWave P f ρ c) e ∈ su2Carrier ∧
      ‖axisExp su2Axis (s • triWave P f ρ c) e - 1‖ ≤ r₀ := by
  refine ⟨⟨su2Turn ((s • triWave P f ρ c) e), rfl⟩, ?_⟩
  refine (norm_exp_axis_sub_one_le _).trans ?_
  change |s * triWave P f ρ c e| ≤ r₀
  rw [abs_mul, abs_of_nonneg hs.1]
  exact ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_triWave_le hP hf ρ hc e)).trans hfP

/-- **A joining field of the class at a triangular wave** is at most `1280 N₁` times the slope of
    the wave: it reads the increments of the wave alone. -/
theorem JoinClass.abs_triWave_le (hY : JoinClass su2Hom su2Carrier su2Tangent Y r₀ N₁)
    (hN₁ : 0 ≤ N₁) (hP : 0 < P) (hN : ∀ μ, 4 * P ∣ N μ) (hf : 0 ≤ f) (hfP : 2 * P * f ≤ r₀)
    (ρ : Fin 4) (hc : ∀ a, |c a| ≤ 1) (j : Link4D N) (i : Fin 3) :
    |Y j i (axisExp su2Axis (triWave P f ρ c))| ≤ 1280 * N₁ * f := by
  obtain ⟨l, hl⟩ : ∃ l : Link4D N, l = (shiftSite4D j.1 j.2, j.2) := ⟨_, rfl⟩
  have hl1 : l.1 = shiftSite4D j.1 j.2 := by rw [hl]
  have ht : ∀ (x : Link4D N → ℝ) (φ : Site4D N → ℝ), φ l.1 = 0 →
      Y j i (axisExp su2Axis (x + latticeGrad4D φ)) = Y j i (axisExp su2Axis x) :=
    fun x φ h0 ↦ hY.turn_axis x φ j i (hl1 ▸ h0)
  have h := abs_le_of_turn (hY.smooth j i) (hY.rest j i) ht
    (sub_add_cancel (triWave P f ρ c) (latticeGrad4D (triGauge P f ρ c l))).symm
    (triGauge_source f ρ c l) (B := fun e ↦ N₁ * distPow 20 (e.1 - j.1)) fun s hs e ↦ by
      have h1 := hY.slope _ (fun e ↦ (triWave_near hP hf hfP ρ hc hs e).1)
        (fun e ↦ (triWave_near hP hf hfP ρ hc hs e).2) j i e su2Axis (smul_su2Dir_mem 0 (1 / 2))
      exact h1.trans (mul_le_of_le_one_left (mul_nonneg hN₁ (distPow_nonneg _ _)) norm_su2Axis_le)
  refine h.trans ?_
  have h2 : ∀ e : Link4D N,
      |triWave P f ρ c e - latticeGrad4D (triGauge P f ρ c l) e| *
          (N₁ * distPow 20 (e.1 - j.1)) ≤
        5 * f * N₁ * (distPow 20 (e.1 - j.1) * siteInfDist j.1 e.1 + distPow 20 (e.1 - j.1)) := by
    intro e
    have h3 : |triWave P f ρ c e - latticeGrad4D (triGauge P f ρ c l) e| ≤
        5 * f * (siteInfDist j.1 e.1 + 1) := by
      refine (abs_triWave_sub_grad_le hP hN hf ρ hc l e).trans
        (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have h4 : siteInfDist l.1 e.1 ≤ siteInfDist j.1 e.1 + 1 := by
        have h5 := siteInfDist_triangle l.1 j.1 e.1
        have h6 := siteInfDist_shiftSite4D_le_one j.1 j.2
        rw [siteInfDist_symm, ← hl1] at h6
        omega
      exact_mod_cast h4
    have h7 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg hN₁ (distPow_nonneg 20 (e.1 - j.1)))
    linarith
  refine (Finset.sum_le_sum fun e _ ↦ h2 e).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h8 := sum_distPow_mul_dist_le j
  have h9 := sum_link_distPow_le j
  have h10 : 0 ≤ 5 * f * N₁ := mul_nonneg (by linarith) hN₁
  have h11 := mul_le_mul_of_nonneg_left (add_le_add h8 h9) h10
  linarith

/-- **The divergence of a joining field of the class at a link**, at a triangular wave. -/
theorem JoinClass.abs_div_triWave_le (hY : JoinClass su2Hom su2Carrier su2Tangent Y r₀ N₁)
    (hN₁ : 0 ≤ N₁) (hP : 0 < P) (hf : 0 ≤ f) (hfP : 2 * P * f ≤ r₀) (ρ : Fin 4)
    (hc : ∀ a, |c a| ≤ 1) (j : Link4D N) :
    |∑ i, rightDer (atLink j (su2Dir i)) (Y j i) (axisExp su2Axis (triWave P f ρ c))| ≤
      6 * N₁ := by
  have h1 : ∀ i, |rightDer (atLink j (su2Dir i)) (Y j i) (axisExp su2Axis (triWave P f ρ c))| ≤
      2 * N₁ := by
    intro i
    have hn := fun e ↦ triWave_near (N := N) hP hf hfP ρ hc (s := 1) ⟨zero_le_one, le_rfl⟩ e
    simp only [one_smul] at hn
    have h2 := hY.slope _ (fun e ↦ (hn e).1) (fun e ↦ (hn e).2) j i j (su2Dir i)
      (su2Dir_mem_tangent i)
    have h3 : distPow 20 (j.1 - j.1) = 1 := by
      rw [sub_self]
      unfold distPow
      rw [siteInfDist_self, Nat.cast_zero, add_zero, one_pow, inv_one]
    rw [h3, mul_one] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (norm_su2Dir_le i) hN₁)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

end JoinClass

/-! ## Section 11. Two potentials of SU(2) joined by a field of the class -/

section Final

open scoped Matrix.Norms.Frobenius
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ContinuumRungBridge4D (reflLinkConfig0 reflLinkPerm0 reflLinkPerm0_apply
  reflLinkPerm0_snd)

/-- **The class of the potentials of the levels of a ladder of SU(2)** on a cubic torus: gauge
    invariant, unchanged by the translations and the permutations of the axes, with the local
    bounds of the second order at the unit field and of the third order within `r₀` of it, in the
    power weight of the exponent `20`. -/
structure LevelClass {m : ℕ} [NeZero m] (F : (Link4D (cube4 m) → Mat2) → ℝ) (r₀ b₂ b₃ : ℝ) :
    Prop where
  gauge : GaugeFun F su2Carrier su2Tangent
  cube : CubeInvariant F su2Carrier
  two : ∀ e, BoundTwo F su2Tangent 1 e fun e' ↦ b₂ * distPow 20 (e'.1 - e.1)
  three : ∀ U : Link4D (cube4 m) → Mat2, (∀ e, U e ∈ su2Carrier) → (∀ e, ‖U e - 1‖ ≤ r₀) →
    ∀ e, BoundThree F su2Tangent U e fun e' e'' ↦
      b₃ * (distPow 20 (e'.1 - e.1) * distPow 20 (e''.1 - e.1))

/-- The coordinate along the last axis is not moved by the reflection of the first axis. -/
theorem reflLinkPerm0_three {N : Fin 4 → ℕ} (e : Link4D N) :
    (reflLinkPerm0 e).1 3 = e.1 3 := by
  rw [reflLinkPerm0_apply]
  split_ifs
  · exact Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0) (-e.1 0 - 1) e.1
  · exact Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0) (-e.1 0) e.1

/-- The reflection of the first axis at an abelian field: the angles are read at the reflected
    links, with the opposite sign along the first axis. -/
theorem refl_axisExp {m : ℕ} {x y : Link4D (cube4 m) → ℝ}
    (h₀ : ∀ e : Link4D (cube4 m), e.2 = 0 → x (reflLinkPerm0 e) = -y e)
    (h₁ : ∀ e : Link4D (cube4 m), e.2 ≠ 0 → x (reflLinkPerm0 e) = y e) :
    (fun e : Link4D (cube4 m) ↦ su2Hom (actConfIso (carrierRange su2Lie) (reflAxis 0)
      (fun e ↦ su2Turn (x e)) e)) = axisExp su2Axis y := by
  have h : actConfIso (carrierRange su2Lie) (reflAxis 0) (fun e ↦ su2Turn (x e)) =
      reflLinkConfig0 (N := cube4 m) fun e ↦ su2Turn (x e) :=
    actConf_reflAxis0 (N := cube4 m) (isoCompat m (reflAxis 0)) fun e ↦ su2Turn (x e)
  funext e
  have h2 : actConfIso (carrierRange su2Lie) (reflAxis 0) (fun e ↦ su2Turn (x e)) e =
      if e.2 = 0 then (su2Turn (x (reflLinkPerm0 e)))⁻¹ else su2Turn (x (reflLinkPerm0 e)) :=
    congrFun h e
  refine (congrArg su2Hom h2).trans ?_
  by_cases he : e.2 = 0
  · simp only [he, ↓reduceIte]
    refine (su2Hom_turn_inv _).trans ?_
    exact congrArg (fun r : ℝ ↦ NormedSpace.exp (r • su2Axis)) (by rw [h₀ e he, neg_neg])
  · simp only [he, ↓reduceIte]
    refine (su2Hom_turn _).trans ?_
    exact congrArg (fun r : ℝ ↦ NormedSpace.exp (r • su2Axis)) (h₁ e he)

/-- **The reflection of the first axis takes one of the two waves to the other.** -/
theorem refl_wave {m P : ℕ} (f : ℝ) :
    (fun e : Link4D (cube4 m) ↦ su2Hom (actConfIso (carrierRange su2Lie) (reflAxis 0)
      (fun e ↦ su2Turn (triWave (N := cube4 m) P f 3 polPlus e)) e)) =
      axisExp su2Axis (triWave P f 3 polMinus) := by
  refine refl_axisExp (fun e he ↦ ?_) fun e he ↦ ?_
  · change f * tri P ((reflLinkPerm0 e).1 3) * polPlus (reflLinkPerm0 e).2 =
      -(f * tri P (e.1 3) * polMinus e.2)
    rw [reflLinkPerm0_three, reflLinkPerm0_snd, he]
    change f * tri P (e.1 3) * 1 = -(f * tri P (e.1 3) * -1)
    ring
  · change f * tri P ((reflLinkPerm0 e).1 3) * polPlus (reflLinkPerm0 e).2 =
      f * tri P (e.1 3) * polMinus e.2
    have h4 : ∀ a : Fin 4, a ≠ 0 → polPlus a = polMinus a := by
      intro a ha
      fin_cases a
      · exact absurd rfl ha
      · rfl
      · rfl
      · rfl
    rw [reflLinkPerm0_three, reflLinkPerm0_snd, h4 e.2 he]

/-- The triangular wave with the polarization zero is zero. -/
theorem triWave_zero {N : Fin 4 → ℕ} (P : ℕ) (f : ℝ) (ρ : Fin 4) :
    triWave (N := N) P f ρ 0 = 0 := funext fun _ ↦ mul_zero _

/-- **The potentials of the class with a joining field of the class are joined potentials** in the
    sense of Section 9, on the triangular waves of one period and one slope. -/
theorem joinedPotentials_of_class {m P : ℕ} [NeZero m]
    {F : ℝ × (Link4D (cube4 m) → Mat2) → ℝ}
    {Y : Link4D (cube4 m) → Fin 3 → ℝ × (Link4D (cube4 m) → Mat2) → ℝ} {r₀ b₂ b₃ N₁ f : ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hcls : ∀ t ∈ Set.Icc (0 : ℝ) 1, LevelClass (fun U ↦ F (t, U)) r₀ b₂ b₃)
    (hY : CarriesChange su2Dir su2Hom F Y fun _ ↦ 0)
    (hjoin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      JoinClass su2Hom su2Carrier su2Tangent (fun j i U ↦ Y j i (t, U)) r₀ N₁)
    (hN₁ : 0 ≤ N₁) (hb₂ : 0 ≤ b₂) (hP : 0 < P) (hN : ∀ μ, 4 * P ∣ cube4 m μ) (hf : 0 ≤ f)
    (hfr : 2 * P * f ≤ r₀) :
    JoinedPotentials su2Dir F Y su2Carrier su2Tangent su2Axis
      (fun t ↦ unitKer (fun U ↦ F (t, U)) su2Axis) (fun e e' ↦ distPow 20 (e'.1 - e.1)) su2Coord
      r₀ b₃ b₂ 2 (6 * N₁) (1280 * N₁ * f)
      {x | ∃ c : Fin 4 → ℝ, (∀ a, |c a| ≤ 1) ∧ x = triWave P f 3 c} where
  smooth := hF
  cls t ht := axisClass_of_cube (hcls t ht).gauge su2_groupAxis norm_su2Axis_le
    su2_axisFrame (hcls t ht).cube hb₂ (hcls t ht).two (hcls t ht).three
  dir_mem := su2Dir_mem_tangent
  dir_norm := norm_su2Dir_le
  change t₁ _ x _ := by
    have h := hY.sub_eq_integral hF (fun e ↦ su2Turn (x e)) 0 t₁
    simp only [add_zero] at h
    exact h
  div t ht x hx j' := by
    obtain ⟨c, hc, rfl⟩ := hx
    have h := (hjoin t ht).abs_div_triWave_le hN₁ hP hf hfr 3 hc j'
    simp only [rightDer_dirAt (hY.smooth _ _)]
    exact h
  size t ht x hx j' i := by
    obtain ⟨c, hc, rfl⟩ := hx
    exact (hjoin t ht).abs_triWave_le hN₁ hP hN hf hfr 3 hc j' i

set_option maxHeartbeats 1000000 in
-- the numbers of the two waves are read at the matrices of SU(2)
/-- **THE MARGINAL NUMBERS OF TWO POTENTIALS OF SU(2) JOINED BY A FIELD OF THE CLASS.** The
    potentials `F (t, ·)`, `0 ≤ t ≤ 1`, are of the class of the levels with the numbers `C₂ κ` and
    `C₃ κ`, and the change with `t` is the divergence of a field `Y` of the class of the joining
    fields with the number `N₁`. Then for every `ε > 0` there are a period and a sharpness `κ₀` that
    depend on the numbers alone such that, for `κ ≥ κ₀`, every cubic torus whose side is a
    multiple of the period and every parameter `t` of `[0, 1]`, the two marginal numbers of the
    kernels at the unit field of `F (t, ·)` and of `F (0, ·)` agree up to `ε κ`; and if `F (0, ·)`
    does not change under the reflection of the first axis, the second marginal number of
    `F (t, ·)` is at most `ε κ`. -/
theorem su2_marginals_of_joined {C₂ C₃ r₀ N₁ ε : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hr₀ : 0 < r₀)
    (hN₁ : 0 ≤ N₁) (hε : 0 < ε) :
    ∃ j : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ (m : ℕ) [NeZero m], 4 * (2 ^ j) ^ 2 ∣ m →
      ∀ (F : ℝ × (Link4D (cube4 m) → Mat2) → ℝ)
        (Y : Link4D (cube4 m) → Fin 3 → ℝ × (Link4D (cube4 m) → Mat2) → ℝ),
        ContDiff ℝ ∞ F →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, LevelClass (fun U ↦ F (t, U)) r₀ (C₂ * κ) (C₃ * κ)) →
        CarriesChange su2Dir su2Hom F Y (fun _ ↦ 0) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          JoinClass su2Hom su2Carrier su2Tangent (fun j i U ↦ Y j i (t, U)) r₀ N₁) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          |margCurl (unitKer (fun U ↦ F (t, U)) su2Axis) -
            margCurl (unitKer (fun U ↦ F (0, U)) su2Axis)| ≤ ε * κ ∧
          |margAniso (unitKer (fun U ↦ F (t, U)) su2Axis) -
            margAniso (unitKer (fun U ↦ F (0, U)) su2Axis)| ≤ ε * κ) ∧
        ((∀ U : Link4D (cube4 m) → carrierRange su2Lie,
            F (0, fun e ↦ su2Hom (actConfIso (carrierRange su2Lie) (reflAxis 0) U e)) =
              F (0, fun e ↦ su2Hom (U e))) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |margAniso (unitKer (fun U ↦ F (t, U)) su2Axis)| ≤ ε * κ) := by
  have hN6 : 0 ≤ 6 * N₁ := by linarith
  have hN7 : 0 ≤ 1280 * N₁ := by linarith
  obtain ⟨j, f, hf, hfr, κ₀, hκ₀, hbound⟩ := exists_joinError_le (τ₀ := 1) (τ₁ := 2) (S := 128)
    (E := 2) one_pos zero_le_two hC₂ hC₃ zero_le_two hN6 hN7 hr₀ hε
  refine ⟨j, κ₀, hκ₀, fun κ hκ m _ hm F Y hF hcls hY hjoin ↦ ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have hb₂ : 0 ≤ C₂ * κ := mul_nonneg hC₂ hκ0.le
  have hb₃ : 0 ≤ C₃ * κ := mul_nonneg hC₃ hκ0.le
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  have hNd : ∀ μ, 4 * (2 ^ j) ^ 2 ∣ cube4 m μ := fun _ ↦ hm
  have hfr' : 2 * (((2 ^ j) ^ 2 : ℕ) : ℝ) * f ≤ r₀ := by
    rw [Nat.cast_pow]
    exact hfr
  have hJ := joinedPotentials_of_class hF hcls hY hjoin hN₁ hb₂ (pow_pos hp 2) hNd hf.le hfr'
  have hA := su2_axisNumbers (N := cube4 m) r₀
  have hX₀ : (0 : Link4D (cube4 m) → ℝ) ∈
      {x | ∃ c : Fin 4 → ℝ, (∀ a, |c a| ≤ 1) ∧ x = triWave ((2 ^ j) ^ 2) f 3 c} :=
    ⟨0, fun _ ↦ by
      change |(0 : ℝ)| ≤ 1
      rw [abs_zero]
      exact zero_le_one, (triWave_zero _ f 3).symm⟩
  have hJE := hbound κ hκ
  refine ⟨fun t ht ↦ ?_, fun href t ht ↦ ?_⟩
  · have h1 := abs_marginal_sub_le hJ ht hA hb₃ hb₂ zero_le_two zero_le_two hN7 hp rfl hm hf hfr
      hX₀ ⟨polPlus, polPlus_facts.1, rfl⟩ ⟨polMinus, polMinus_facts.1, rfl⟩
    rw [su2Coord_su2Axis] at h1
    exact ⟨h1.1.trans hJE, h1.2.trans hJE⟩
  have h3 : F (0, axisExp su2Axis (triWave ((2 ^ j) ^ 2) f 3 polPlus)) =
      F (0, axisExp su2Axis (triWave ((2 ^ j) ^ 2) f 3 polMinus)) :=
    (href fun e ↦ su2Turn (triWave (N := cube4 m) ((2 ^ j) ^ 2) f 3 polPlus e)).symm.trans
      (congrArg (fun U ↦ F (0, U)) (refl_wave f))
  have h2 := abs_margAniso_le hJ ht hA hb₃ hb₂ zero_le_two zero_le_two hN7 hN6 hp rfl hm hf hfr
    ⟨polPlus, polPlus_facts.1, rfl⟩ ⟨polMinus, polMinus_facts.1, rfl⟩ h3
  rw [su2Coord_su2Axis] at h2
  exact h2.trans hJE

end Final

end

end Aperanton.MarginalNumbersOfTwoPotentialsJoinedByABoundedFieldAgreeUpToASmallPart4D
