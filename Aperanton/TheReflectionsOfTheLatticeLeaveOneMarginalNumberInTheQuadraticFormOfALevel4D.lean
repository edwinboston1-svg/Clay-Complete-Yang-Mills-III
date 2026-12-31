/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
import Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
import Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D
import Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D
import Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D

/-!
# The reflections of the lattice leave one marginal number in the quadratic form of a level

Namespace
`Aperanton.TheReflectionsOfTheLatticeLeaveOneMarginalNumberInTheQuadraticFormOfALevel4D`.

## What it binds

`SymNullKernel`, `margCurl`, `margAniso`, `kerForm`, `irrKer_bounds`, `TailedLift` and the bounds
along two lifts (root 2782): a kernel of two links that is null on gradients and has the symmetries
of the cube, and its two marginal numbers, the coefficient of the pairing of the curls and that of
the second curvature invariant; `anisoPair` (root 2777); `antiDef`: the defect of a centred
coordinate under its reflection; `flipSign`, `linFlip` (root 2827), `flipLink`, `flipMove`,
`MoveInvariant`, `mixPath`, `mixPot` (root 2799): the reflections of the links and of the fields,
and the potentials of the levels of the ladder between the stapled averages and their means over the
sixteen reflections; `rightDer`: the derivative along a right move.

## What it proves

1. A KERNEL THAT THE REFLECTIONS LEAVE UNCHANGED (`FlipKernel q`): at the reflected links it has the
   same value, with a sign minus for each of the two links whose direction is reflected. Sums,
   differences and multiples of such kernels are of the same kind, and so is the kernel of every
   bilinear form of real link fields that the reflections leave unchanged (`flipKernel_of_form`).
2. ITS SECOND MARGINAL NUMBER READS THE ANTIPODES ALONE (`two_mul_margAniso`), and with the power
   weight `η (1 + d) ^ (-20)` on a torus of the side `M` (`abs_margAniso_le_of_flip`)

       |margAniso q| ≤ 131072 η / M ^ 12.

3. A FORM WITH THE SYMMETRIES OF THE LATTICE HAS ONE MARGINAL NUMBER (`abs_kerForm_sub_curl_le`):
   for a gauge-null kernel with the symmetries of the cube and the reflections the form of two link
   fields is `margCurl q` times the pairing of their curls, up to `irrConst + 25165824` times `η`
   times `|curl X| |current Y| + |X| |Y| / M ^ 5`.
4. ALONG THE LIFTS OF TWO COARSE LINKS through `m` block steps (`abs_lifts_sub_curl_le`)

       |form (y₁, y₂) - margCurl q · (the pairing of the curls)| ≤ oneFactor · η · (1 + d) ^ (-20),

   `d` the distance of the two coarse links, `oneFactor` a number of the lifts times
   `(1 + m) ^ 20 / 2 ^ m`, which falls below every positive number (`exists_oneFactor_le`).
5. THE SECOND DERIVATIVE OF A FUNCTION AT THE UNIT FIELD (`flipKernel_of_move`): for every smooth
   function of matrix fields that the reflections leave alone on the fields of a group, the second
   derivative at the unit field along one matrix whose exponentials lie in the group, one derivative
   at each of two links, is a kernel that the reflections leave unchanged.
6. EVERY LEVEL OF THE LADDER OF SU(2) WHOSE AVERAGE IS THE MEAN OVER THE SIXTEEN REFLECTIONS
   (`levelKer`, `flipKernel_levelKer`): the kernel of the quadratic form of minus the logarithm of
   its weight at the unit field is unchanged by the reflections, at every depth, every coupling,
   every sequence of sharpnesses and over every box; so its second marginal number is that of the
   antipodes (`abs_margAniso_levelKer_le`).

## The proof

1 and 2. The second marginal number is a second moment of the kernel between two links of the
directions 0 and 1 in the coordinates 1 and 2. The reflection of the axis 2 keeps both directions
and the coordinate 1, and turns the coordinate 2 into its opposite: the moment is the opposite of
itself, up to the centred coordinate of the antipode, which is its own opposite point. There the
distance is at least half a side, and the twelfth power of it comes out of the weight.
3 and 4. The bounds of root 2782 with the second invariant moved into the rest.
5. The exponentials of the multiples of one matrix commute, so a function of the fields along them
is a function of a real link field, and the reflection acts on it by its linear map; the chain rule,
twice.
6. The invariance of the potentials under the reflections (`mixPot_flip`, root 2799).

## The row

Root 2782 has the two marginal numbers of a kernel with the symmetries of the cube, the shifts and
the permutations of the axes; here the sixteen reflections are added, and one of the two numbers is
gone.

## The constants at the values the hypotheses force

`131072 = 32 · 2 ^ 12`: 32 is the sum of the weight of the power six over a torus. On a level with
the side `m` of a chain of block steps `131072 η / m ^ 12` is below `10 ^ (-7) η` from the side 11
on. `25165824 = 131072 · 192`, against `irrConst`, about `1.1 · 10 ^ 14`.

## The controls

For the kernel of the second curvature invariant itself the two numbers are 0 and -1 and for the
kernel of the curl form 1 and 0 (computed on the cubes of the sides 4, 5, 6, 8): the first is
unchanged by the shifts and the permutations of the axes, and not by the reflections. The forged
claim is statement 2 without the reflections; that kernel refutes it on every large torus.

## The field it works towards

The member of the class of a level that holds its quadratic form at the unit field, `κ (Q + E)` with
`Q` the form of the exact chain of block steps and `E` small: with the levels of the symmetric
ladder the one marginal number of `E` is taken into `κ`, and the rest contracts, so the recursion
along the levels has one number, the sharpness; then `LevelBounds` (root 2727) at every level, the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), and the second premise of the end
theorem of SU(2) (root 2769), which names no rule of averaging.

## The names it supplies

`FlipKernel`; `FlipKernel.add`; `FlipKernel.sub`; `FlipKernel.const_mul`; `flipKernel_of_form`;
`crossKernel_flipSite`; `flipTwo`; `two_mul_margAniso`; `abs_antiDef_le_pow`;
`abs_margAniso_le_of_flip`; `abs_anisoPair_le`; `abs_kerForm_sub_curl_le`; `oneConst`;
`oneFactor`; `oneConst_nonneg`; `exists_oneFactor_le`; `abs_lifts_sub_curl_le`; `lineDir`;
`lineExp`; `lineExp_zero`; `lineDir_single`; `lineDir_linFlip_single`; `hasFDerivAt_lineExp`;
`hasFDerivAt_line`; `fderiv_line`; `rightDer_line_flip`; `flipKernel_of_line`;
`line_flip_of_move`; `flipKernel_of_move`; `levelKer`; `flipKernel_levelKer`;
`abs_margAniso_levelKer_le`.

## The domain of the statements

Sections 1 and 2: every torus with equal sides, real kernels. Section 3: every box, every complete
normed algebra; with the group, every group with a homomorphism into the algebra that turns inverses
into adjoints. Section 4: SU(2).
-/

set_option autoImplicit false

namespace Aperanton.TheReflectionsOfTheLatticeLeaveOneMarginalNumberInTheQuadraticFormOfALevel4D

open Filter Topology Finset
open scoped BigOperators Matrix.Norms.Frobenius ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D scaleBox4D_apply)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.LatticeGroup4D (backSite)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord)
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
  (antiDef abs_antiDef_le antiDef_eq_zero_of_not_far)
open Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D (centredCoord_neg_eq)
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
  (abs_centredCoord_le_siteInfDist)
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D (stiffTensor)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (crossKernel)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
  (coarseCurlForm_le_linkNormSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D (curlPair)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D (anisoPair)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (distPow distPow_nonneg distPow_mul_pow sum_distPow_le TailedLift)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDer_apply contDiff_rightDer hasFDerivAt_of_smooth rightDer_smul_dir
    linDer_const_mul_fun)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink atLink_same atLink_ne)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D (reTraceCLM)
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
open Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
open Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D
  (flipSign flipSite_zero flipLink_flipLink linFlip linFlip_apply linFlip_single)

noncomputable section

/-! ## Section 1. A kernel of two links that the reflections leave unchanged -/

section Kernel

variable {N : Fin 4 → ℕ}

/-- **A KERNEL OF TWO LINKS THAT THE REFLECTIONS OF THE LATTICE LEAVE UNCHANGED**: at the reflected
    links it has the same value, with a sign minus for each of the two links whose direction is
    reflected. -/
def FlipKernel (q : Link4D N → Link4D N → ℝ) : Prop :=
  ∀ (f : Fin 4 → Bool) (e e' : Link4D N),
    flipSign f e.2 * flipSign f e'.2 * q (flipLink f e) (flipLink f e') = q e e'

theorem FlipKernel.add {q q' : Link4D N → Link4D N → ℝ} (h : FlipKernel q) (h' : FlipKernel q') :
    FlipKernel fun e e' ↦ q e e' + q' e e' := fun f e e' ↦ by
  change flipSign f e.2 * flipSign f e'.2 *
    (q (flipLink f e) (flipLink f e') + q' (flipLink f e) (flipLink f e')) = q e e' + q' e e'
  rw [mul_add, h f e e', h' f e e']

theorem FlipKernel.sub {q q' : Link4D N → Link4D N → ℝ} (h : FlipKernel q) (h' : FlipKernel q') :
    FlipKernel fun e e' ↦ q e e' - q' e e' := fun f e e' ↦ by
  change flipSign f e.2 * flipSign f e'.2 *
    (q (flipLink f e) (flipLink f e') - q' (flipLink f e) (flipLink f e')) = q e e' - q' e e'
  rw [mul_sub, h f e e', h' f e e']

theorem FlipKernel.const_mul {q : Link4D N → Link4D N → ℝ} (h : FlipKernel q) (c : ℝ) :
    FlipKernel fun e e' ↦ c * q e e' := fun f e e' ↦ by
  change flipSign f e.2 * flipSign f e'.2 * (c * q (flipLink f e) (flipLink f e')) = c * q e e'
  rw [mul_left_comm, h f e e']

/-- **The kernel of a bilinear form of real link fields that the reflections leave unchanged.** -/
theorem flipKernel_of_form {B : (Link4D N → ℝ) →ₗ[ℝ] (Link4D N → ℝ) →ₗ[ℝ] ℝ}
    (h : ∀ (f : Fin 4 → Bool) (X Y : Link4D N → ℝ), B (linFlip f X) (linFlip f Y) = B X Y) :
    FlipKernel fun e e' ↦ B (Pi.single e 1) (Pi.single e' 1) := fun f e e' ↦ by
  have h1 := h f (Pi.single e 1) (Pi.single e' 1)
  rw [linFlip_single, linFlip_single, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul] at h1
  change flipSign f e.2 * flipSign f e'.2 *
    B (Pi.single (flipLink f e) 1) (Pi.single (flipLink f e') 1) =
      B (Pi.single e 1) (Pi.single e' 1)
  rw [← h1]
  ring

/-- Between two directions that a reflection keeps, the kernel is an even function of the
    coordinates that it reflects. -/
theorem crossKernel_flipSite {q : Link4D N → Link4D N → ℝ} (h : FlipKernel q)
    {f : Fin 4 → Bool} {μ ν : Fin 4} (hμ : f μ = false) (hν : f ν = false) (z : Site4D N) :
    crossKernel q μ ν (flipSite f z) = crossKernel q μ ν z := by
  have h1 := h f ((0 : Site4D N), μ) (z, ν)
  have e1 : flipLink f ((0 : Site4D N), μ) = (0, μ) := by
    refine Prod.ext ?_ rfl
    change (bif f μ then backSite (flipSite f 0) μ else flipSite f 0) = (0 : Site4D N)
    rw [hμ, flipSite_zero]
    rfl
  have e2 : flipLink f (z, ν) = (flipSite f z, ν) := by
    refine Prod.ext ?_ rfl
    change (bif f ν then backSite (flipSite f z) ν else flipSite f z) = flipSite f z
    rw [hν]
    rfl
  have e3 : ∀ {κ : Fin 4}, f κ = false → flipSign f κ = 1 := fun {κ} hκ ↦ by
    unfold flipSign
    rw [hκ]
    rfl
  rw [e1, e2] at h1
  change flipSign f μ * flipSign f ν * q ((0 : Site4D N), μ) (flipSite f z, ν) =
    q ((0 : Site4D N), μ) (z, ν) at h1
  rwa [e3 hμ, e3 hν, one_mul, one_mul] at h1

/-- The reflection of the third axis alone. -/
def flipTwo : Fin 4 → Bool := fun μ ↦ decide (μ = 2)

variable [∀ μ, NeZero (N μ)]

/-- **THE SECOND MARGINAL NUMBER OF SUCH A KERNEL READS THE ANTIPODES ALONE**: twice the number is
    minus the sum of the kernel against one coordinate and the defect of another coordinate under
    its reflection, which is zero away from the antipode of that axis. -/
theorem two_mul_margAniso {q : Link4D N → Link4D N → ℝ} (h : FlipKernel q) :
    2 * margAniso q =
      -∑ z : Site4D N, crossKernel q 0 1 z * centredCoord (z 1) * antiDef (z 2) := by
  have hs : ∑ z : Site4D N, crossKernel q 0 1 z * centredCoord (z 1) * centredCoord (z 2) =
      ∑ z : Site4D N, crossKernel q 0 1 z * centredCoord (z 1) * centredCoord (-(z 2)) := by
    refine (Equiv.sum_comp (Function.Involutive.toPerm (flipSite (N := N) flipTwo)
      (flipSite_flipSite flipTwo)) _).symm.trans (Finset.sum_congr rfl fun z _ ↦ ?_)
    change crossKernel q 0 1 (flipSite flipTwo z) * centredCoord (z 1) *
      centredCoord (-(z 2)) = _
    rw [crossKernel_flipSite h rfl rfl]
  have hb : ∑ z : Site4D N, crossKernel q 0 1 z * centredCoord (z 1) * centredCoord (-(z 2)) =
      ∑ z : Site4D N, crossKernel q 0 1 z * centredCoord (z 1) * antiDef (z 2) -
        ∑ z : Site4D N, crossKernel q 0 1 z * centredCoord (z 1) * centredCoord (z 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [centredCoord_neg_eq]
    ring
  have ha : margAniso q =
      -∑ z : Site4D N, crossKernel q 0 1 z * centredCoord (z 1) * centredCoord (z 2) := by
    unfold margAniso stiffTensor
    ring
  linarith

/-- The defect of a coordinate at its antipode, in powers of one plus the distance: on a torus of
    the side `M` it asks a distance of at least half a side. -/
theorem abs_antiDef_le_pow {M : ℕ} [NeZero M] (hN : N = cube4 M) (z : Site4D N) :
    |antiDef (z 2)| ≤
      2 * (2 / (M : ℝ)) ^ 12 * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ 13 := by
  subst hN
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h1 := abs_centredCoord_le_siteInfDist z 2
  have h0 : (0 : ℝ) ≤ (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) := Nat.cast_nonneg _
  generalize (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) = d at h1 h0 ⊢
  by_cases h : (M : ℝ) / 2 - 1 ≤ |centredCoord (n := M) (z 2)|
  · have h2 : (M : ℝ) ≤ 2 * (1 + d) := by
      have h3 : |centredCoord (n := M) (z 2)| ≤ d := h1
      linarith
    have h3 : 1 ≤ 2 / (M : ℝ) * (1 + d) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      linarith
    calc |antiDef (z 2)| ≤ (M : ℝ) := abs_antiDef_le (n := M) (z 2)
      _ ≤ 2 * (1 + d) := h2
      _ ≤ 2 * (1 + d) * (2 / (M : ℝ) * (1 + d)) ^ 12 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = 2 * (2 / (M : ℝ)) ^ 12 * (1 + d) ^ 13 := by ring
  · have h2 : antiDef (z 2) = 0 := antiDef_eq_zero_of_not_far (n := M) (z 2) h
    rw [h2, abs_zero]
    positivity

/-- **THE REFLECTIONS LEAVE NO SECOND MARGINAL NUMBER**: for a kernel with the power weight of the
    constant `η` on a torus of the side `M` that the reflections leave unchanged, it is at most
    `131072 η / M ^ 12`, the part of the antipodes. -/
theorem abs_margAniso_le_of_flip {M : ℕ} [NeZero M] (hN : N = cube4 M)
    {q : Link4D N → Link4D N → ℝ} {η : ℝ} (hη : 0 ≤ η) (h : FlipKernel q)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) :
    |margAniso q| ≤ 131072 * η / (M : ℝ) ^ 12 := by
  have h1 : ∀ z : Site4D N, |crossKernel q 0 1 z * centredCoord (z 1) * antiDef (z 2)| ≤
      2 * η * (2 / (M : ℝ)) ^ 12 * distPow 6 z := fun z ↦ by
    have a1 : |crossKernel q 0 1 z| ≤ η * distPow 20 (z - 0) := hq ((0 : Site4D N), 0) (z, 1)
    rw [sub_zero] at a1
    have a2 := abs_centredCoord_le_siteInfDist z 1
    have a3 := abs_antiDef_le_pow hN z
    have a5 := distPow_mul_pow (N := N) (by norm_num : 14 ≤ 20) z
    have a6 := mul_nonneg hη (distPow_nonneg 20 z)
    have h0 : (0 : ℝ) ≤ (siteInfDist (0 : Site4D N) z : ℝ) := Nat.cast_nonneg _
    have a7 : |centredCoord (z 1)| ≤ 1 + (siteInfDist (0 : Site4D N) z : ℝ) := by linarith
    rw [abs_mul, abs_mul]
    calc |crossKernel q 0 1 z| * |centredCoord (z 1)| * |antiDef (z 2)|
        ≤ η * distPow 20 z * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) *
            (2 * (2 / (M : ℝ)) ^ 12 * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ 13) :=
          mul_le_mul (mul_le_mul a1 a7 (abs_nonneg _) a6) a3 (abs_nonneg _)
            (mul_nonneg a6 (by linarith))
      _ = 2 * η * (2 / (M : ℝ)) ^ 12 *
            (distPow 20 z * (1 + (siteInfDist (0 : Site4D N) z : ℝ)) ^ 14) := by ring
      _ = 2 * η * (2 / (M : ℝ)) ^ 12 * distPow 6 z := by rw [a5]
  have h2 := sum_distPow_le (N := N) (le_refl 6)
  have h3 : |2 * margAniso q| ≤ 2 * η * (2 / (M : ℝ)) ^ 12 * 32 := by
    rw [two_mul_margAniso h, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ ↦ h1 z).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [abs_mul, abs_two] at h3
  have h4 : 2 * η * (2 / (M : ℝ)) ^ 12 * 32 = 2 * (131072 * η / (M : ℝ) ^ 12) := by
    rw [div_pow]
    ring
  linarith

end Kernel

/-! ## Section 2. A form with the symmetries of the lattice has one marginal number -/

section One

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The second invariant of two link fields by the square norms of their curls. -/
theorem abs_anisoPair_le (X Y : Link4D N → ℝ) :
    |anisoPair X Y| ≤ 8 * (√(coarseCurlForm X) * √(coarseCurlForm Y)) := by
  have hc : ∀ Z : Link4D N → ℝ, 0 ≤ coarseCurlForm Z := fun Z ↦
    Finset.sum_nonneg fun P _ ↦ sq_nonneg _
  have hs : ∀ Z : Link4D N → ℝ, ∑ i, anisoFun i Z ^ 2 = anisoPair Z Z := fun Z ↦ by
    rw [anisoPair_eq_sum_anisoFun]
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ anisoFun i X)
    fun i ↦ anisoFun i Y
  rw [hs, hs] at h1
  have h2 : (8 * (√(coarseCurlForm X) * √(coarseCurlForm Y))) ^ 2 =
      8 * coarseCurlForm X * (8 * coarseCurlForm Y) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (hc X), Real.sq_sqrt (hc Y)]
    ring
  rw [h2, anisoPair_eq_sum_anisoFun]
  refine h1.trans (mul_le_mul (anisoPair_self_le X) (anisoPair_self_le Y) ?_
    (mul_nonneg (by norm_num) (hc X)))
  rw [← hs]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- **THE QUADRATIC FORM OF A KERNEL WITH THE SYMMETRIES OF THE LATTICE HAS ONE MARGINAL NUMBER**:
    for a gauge-null kernel with the symmetries of the cube and the reflections, and the power
    weight of the constant `η`, on a torus of the side `M ≥ 2`, the form of two link fields is
    `margCurl q` times the pairing of their curls, up to the square norm of the curl of the one
    times that of the Maxwell current of the other and up to the square norms of the fields over
    `M ^ 5`. -/
theorem abs_kerForm_sub_curl_le {M : ℕ} [NeZero M] (hN : N = cube4 M) (hM : 2 ≤ M)
    {q : Link4D N → Link4D N → ℝ} {η : ℝ} (hη : 0 ≤ η) (hs : SymNullKernel q)
    (hf : FlipKernel q) (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1))
    (X Y : Link4D N → ℝ) :
    |kerForm q X Y - margCurl q * curlPair X Y| ≤ (irrConst + 25165824) * η *
      (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y)) +
        √(linkNormSq X) * √(linkNormSq Y) / (M : ℝ) ^ 5) := by
  obtain ⟨-, -, hform⟩ := irrKer_bounds hN hM hη hs hq
  have h1 := hform X Y
  rw [kerForm_irrKer] at h1
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  have hb0 : 0 ≤ √(linkNormSq X) * √(linkNormSq Y) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ha0 : 0 ≤ √(coarseCurlForm X) * √(linkNormSq (maxwellCur Y)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr : ∀ Z : Link4D N → ℝ, √(coarseCurlForm Z) ≤ √24 * √(linkNormSq Z) := fun Z ↦ by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
    exact Real.sqrt_le_sqrt (coarseCurlForm_le_linkNormSq Z)
  have h24 : √24 * √24 = (24 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2 : |anisoPair X Y| ≤ 192 * (√(linkNormSq X) * √(linkNormSq Y)) := by
    refine (abs_anisoPair_le X Y).trans ?_
    have h3 := mul_le_mul (hr X) (hr Y) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc 8 * (√(coarseCurlForm X) * √(coarseCurlForm Y))
        ≤ 8 * (√24 * √(linkNormSq X) * (√24 * √(linkNormSq Y))) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 8 * (√24 * √24) * (√(linkNormSq X) * √(linkNormSq Y)) := by ring
      _ = 192 * (√(linkNormSq X) * √(linkNormSq Y)) := by
          rw [h24]
          ring
  have h3 := abs_margAniso_le_of_flip hN hη hf hq
  have h4 : 131072 * η / (M : ℝ) ^ 12 ≤ 131072 * η / (M : ℝ) ^ 5 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hM1 (by norm_num))
  have h5 : |margAniso q * anisoPair X Y| ≤
      25165824 * η * (√(linkNormSq X) * √(linkNormSq Y) / (M : ℝ) ^ 5) := by
    rw [abs_mul]
    refine (mul_le_mul (h3.trans h4) h2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have h6 : kerForm q X Y - margCurl q * curlPair X Y =
      kerForm q X Y - (margCurl q * curlPair X Y - margAniso q * anisoPair X Y) -
        margAniso q * anisoPair X Y := by ring
  rw [h6]
  refine (abs_sub _ _).trans ((add_le_add h1 h5).trans ?_)
  have h7 : 0 ≤ η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) := mul_nonneg hη ha0
  linarith

/-- The number of the lifts in the factor of the contraction. -/
def oneConst (A S γ : ℝ) : ℝ :=
  (2 * A ^ 2 * (1 + 128 / γ) ^ 20 + farPairConst S γ) * irrConst +
    131072 * ((1 + 128 / γ) ^ 20 * (8 * A ^ 2) + farPairConst S γ * (192 * 3 ^ 20))

/-- **THE FACTOR OF THE REST OF A FORM AFTER `m` BLOCK STEPS**: a number of the lifts times
    `(1 + m) ^ 20 / 2 ^ m`. -/
def oneFactor (A S γ : ℝ) (m : ℕ) : ℝ := oneConst A S γ * ((1 + m) ^ 20 * (1 / 2) ^ m)

theorem oneConst_nonneg {γ : ℝ} (hγ : 0 < γ) (A S : ℝ) : 0 ≤ oneConst A S γ := by
  have h1 := farPairConst_nonneg hγ S
  unfold oneConst irrConst
  positivity

/-- **The factor falls below every positive number** as the number of the block steps grows. -/
theorem exists_oneFactor_le (A S γ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → oneFactor A S γ m ≤ θ := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 20 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 20 (by rw [abs_of_pos] <;> norm_num)
  have h2 := ((h1.comp (tendsto_add_atTop_nat 1)).const_mul (2 * oneConst A S γ))
  rw [mul_zero] at h2
  obtain ⟨m₀, hm₀⟩ := (h2.eventually (ge_mem_nhds hθ)).exists_forall_of_atTop
  refine ⟨m₀, fun m hm ↦ le_trans (le_of_eq ?_) (hm₀ m hm)⟩
  change oneConst A S γ * ((1 + (m : ℝ)) ^ 20 * (1 / 2) ^ m) =
    2 * oneConst A S γ * (((m + 1 : ℕ) : ℝ) ^ 20 * (1 / 2) ^ (m + 1))
  rw [pow_succ, Nat.cast_succ]
  ring

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A S γ : ℝ} {m : ℕ} {e₁ e₂ : Link4D Nc}
  {y₁ y₂ : Link4D (scaleBox4D m Nc) → ℝ}

/-- **ALONG THE LIFTS OF TWO COARSE LINKS THE FORM IS ONE NUMBER TIMES THE PAIRING OF THE CURLS, UP
    TO A CONTRACTION**: for a gauge-null kernel with the symmetries of the cube and the reflections,
    and the power weight of the constant `η` on the links of the fine torus, `m` block steps below a
    coarse torus with equal sides, the rest carries the power weight of the distance of the two
    coarse links with the constant `oneFactor · η`. -/
theorem abs_lifts_sub_curl_le {Mc : ℕ} (hNc : ∀ μ, Nc μ = Mc) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) (hm1 : 1 ≤ m) (hy₁ : TailedLift Nc m A S γ e₁ y₁)
    (hy₂ : TailedLift Nc m A S γ e₂ y₂)
    {q : Link4D (scaleBox4D m Nc) → Link4D (scaleBox4D m Nc) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hs : SymNullKernel q) (hf : FlipKernel q)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) :
    |kerForm q y₁ y₂ - margCurl q * curlPair y₁ y₂| ≤
      oneFactor A S γ m * η * distPow 20 (e₂.1 - e₁.1) := by
  have hMc : 0 < Mc := by
    rw [← hNc 0]
    exact NeZero.pos (Nc 0)
  have hM0 : 0 < 2 ^ m * Mc := by positivity
  let _ : NeZero (2 ^ m * Mc) := ⟨hM0.ne'⟩
  have hN : scaleBox4D m Nc = cube4 (2 ^ m * Mc) := by
    funext μ
    rw [scaleBox4D_apply, hNc μ]
    rfl
  have h1 := abs_gaugeNull_lifts_sub_marginal_le hNc hA hS hγ hγ1 hm1 hy₁ hy₂ hη hs hq
  have h2 := abs_anisoPair_lifts_le hS hγ hγ1 hm1 hy₁ hy₂
  have h3 := abs_margAniso_le_of_flip hN hη hf hq
  have hfar := farPairConst_nonneg hγ S
  have hd := distPow_nonneg 20 (e₂.1 - e₁.1)
  have hp0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl : (1 : ℝ) ≤ (1 + m) ^ 20 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  -- the second marginal number at the side of the fine torus
  have h4 : |margAniso q| ≤ 131072 * η * (1 / 2) ^ m := by
    refine h3.trans ?_
    have hside : (2 : ℝ) ^ m ≤ ((2 ^ m * Mc : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hMc)
    have h5 : (2 : ℝ) ^ m ≤ ((2 ^ m * Mc : ℕ) : ℝ) ^ 12 := by
      have h6 : (1 : ℝ) ≤ ((2 ^ m * Mc : ℕ) : ℝ) := (one_le_pow₀ one_le_two).trans hside
      exact hside.trans (le_self_pow₀ h6 (by norm_num))
    rw [div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h5) (by positivity)
  have h5 : |margAniso q * anisoPair y₁ y₂| ≤ 131072 * η * (1 / 2) ^ m *
      (((1 + 128 / γ) ^ 20 * (8 * A ^ 2) + farPairConst S γ * (192 * 3 ^ 20)) * (1 + m) ^ 20 *
        distPow 20 (e₂.1 - e₁.1)) := by
    rw [abs_mul]
    refine mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_right ?_ hd)) (abs_nonneg _)
      (by positivity)
    have h6 : farPairConst S γ * (1 / 2) ^ m * (192 * 3 ^ 20) ≤
        farPairConst S γ * (192 * 3 ^ 20) * (1 + m) ^ 20 := by
      calc farPairConst S γ * (1 / 2) ^ m * (192 * 3 ^ 20)
          = farPairConst S γ * (192 * 3 ^ 20) * (1 / 2) ^ m := by ring
        _ ≤ farPairConst S γ * (192 * 3 ^ 20) * (1 + m) ^ 20 :=
            mul_le_mul_of_nonneg_left (hp1.trans hl) (by positivity)
    unfold nearPairFactor
    linarith
  have h6 : kerForm q y₁ y₂ - margCurl q * curlPair y₁ y₂ =
      kerForm q y₁ y₂ - (margCurl q * curlPair y₁ y₂ - margAniso q * anisoPair y₁ y₂) -
        margAniso q * anisoPair y₁ y₂ := by ring
  rw [h6]
  refine (abs_sub _ _).trans ((add_le_add h1 h5).trans (le_of_eq ?_))
  unfold oneFactor oneConst irrFactor
  ring

end One

/-! ## Section 3. The second derivative at the unit field under the reflections -/

section Line

variable {N : Fin 4 → ℕ} {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- The directions `y e • T` at the links. -/
def lineDir (T : M) (y : Link4D N → ℝ) : Link4D N → M := fun e ↦ y e • T

/-- The link field with the values `exp (u e • T)`. -/
def lineExp (T : M) (u : Link4D N → ℝ) : Link4D N → M := fun e ↦ NormedSpace.exp (u e • T)

theorem lineExp_zero (T : M) : lineExp T (0 : Link4D N → ℝ) = 1 := by
  funext e
  change NormedSpace.exp ((0 : ℝ) • T) = 1
  rw [zero_smul, NormedSpace.exp_zero]

theorem lineDir_single (T : M) (e : Link4D N) :
    lineDir T (Pi.single e (1 : ℝ)) = atLink e T := by
  funext ℓ
  change (Pi.single e (1 : ℝ) : Link4D N → ℝ) ℓ • T = atLink e T ℓ
  by_cases h : ℓ = e
  · rw [h, Pi.single_eq_same, one_smul, atLink_same]
  · rw [Pi.single_eq_of_ne h, zero_smul, atLink_ne h]

/-- The reflection of the direction at one link is the direction at the reflected link, with its
    sign. -/
theorem lineDir_linFlip_single (f : Fin 4 → Bool) (T : M) (e : Link4D N) :
    lineDir T (linFlip f (Pi.single e (1 : ℝ))) = flipSign f e.2 • atLink (flipLink f e) T := by
  funext ℓ
  change (flipSign f ℓ.2 * (Pi.single e (1 : ℝ) : Link4D N → ℝ) (flipLink f ℓ)) • T =
    flipSign f e.2 • atLink (flipLink f e) T ℓ
  by_cases h : ℓ = flipLink f e
  · subst h
    rw [flipLink_flipLink, Pi.single_eq_same, mul_one, atLink_same]
    rfl
  · have h1 : flipLink f ℓ ≠ e := fun h2 ↦ h (by rw [← h2, flipLink_flipLink])
    rw [Pi.single_eq_of_ne h1, mul_zero, zero_smul, atLink_ne h, smul_zero]

variable [∀ μ, NeZero (N μ)] [CompleteSpace M]

/-- The derivative of the field of the exponentials. -/
theorem hasFDerivAt_lineExp (T : M) (u : Link4D N → ℝ) :
    HasFDerivAt (lineExp T) (ContinuousLinearMap.pi fun e : Link4D N ↦
      (ContinuousLinearMap.proj e : (Link4D N → ℝ) →L[ℝ] ℝ).smulRight
        (NormedSpace.exp (u e • T) * T)) u := by
  change HasFDerivAt (fun (v : Link4D N → ℝ) (e : Link4D N) ↦ NormedSpace.exp (v e • T)) _ u
  refine hasFDerivAt_pi.mpr fun e ↦ ?_
  exact ((hasDerivAt_exp_smul_const T (u e)).hasFDerivAt.comp u
    (hasFDerivAt_apply (𝕜 := ℝ) e u)).congr_fderiv (ContinuousLinearMap.ext fun y ↦ rfl)

/-- A smooth function along the exponentials of the multiples of one matrix. -/
theorem hasFDerivAt_line {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) (T : M)
    (u : Link4D N → ℝ) : HasFDerivAt (fun v ↦ F (lineExp T v))
      ((fderiv ℝ F (lineExp T u)).comp (ContinuousLinearMap.pi fun e : Link4D N ↦
        (ContinuousLinearMap.proj e : (Link4D N → ℝ) →L[ℝ] ℝ).smulRight
          (NormedSpace.exp (u e • T) * T))) u :=
  (hasFDerivAt_of_smooth hF (lineExp T u)).comp u (hasFDerivAt_lineExp T u)

/-- Its derivative is the derivative of the function along the right moves of the matrix. -/
theorem fderiv_line {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) (T : M)
    (u y : Link4D N → ℝ) :
    fderiv ℝ (fun v ↦ F (lineExp T v)) u y = rightDer (lineDir T y) F (lineExp T u) := by
  rw [(hasFDerivAt_line hF T u).fderiv, rightDer_apply]
  refine congrArg (fderiv ℝ F (lineExp T u)) (funext fun e ↦ ?_)
  change y e • (NormedSpace.exp (u e • T) * T) = NormedSpace.exp (u e • T) * y e • T
  exact (mul_smul_comm (y e) _ T).symm

/-- **If a reflection carries the values of one function to those of another along the exponentials
    of `T`, it carries their derivatives along `T`.** -/
theorem rightDer_line_flip {F₁ F₂ : (Link4D N → M) → ℝ} (h₁ : ContDiff ℝ ∞ F₁)
    (h₂ : ContDiff ℝ ∞ F₂) (T : M) (f : Fin 4 → Bool)
    (h : ∀ u : Link4D N → ℝ, F₁ (lineExp T (linFlip f u)) = F₂ (lineExp T u))
    (y u : Link4D N → ℝ) :
    rightDer (lineDir T (linFlip f y)) F₁ (lineExp T (linFlip f u)) =
      rightDer (lineDir T y) F₂ (lineExp T u) := by
  have e1 : (fun v ↦ F₂ (lineExp T v)) = fun v ↦ F₁ (lineExp T (linFlip f v)) :=
    funext fun v ↦ (h v).symm
  have e2 : HasFDerivAt (fun v ↦ F₁ (lineExp T (linFlip f v)))
      ((fderiv ℝ (fun v ↦ F₁ (lineExp T v)) (linFlip f u)).comp
        (LinearMap.toContinuousLinearMap (linFlip f))) u := by
    have a := hasFDerivAt_line h₁ T (linFlip f u)
    rw [a.fderiv]
    exact a.comp u (LinearMap.toContinuousLinearMap (linFlip f)).hasFDerivAt
  rw [← fderiv_line h₁, ← fderiv_line h₂, e1, e2.fderiv]
  rfl

/-- **THE SECOND DERIVATIVE AT THE UNIT FIELD ALONG ONE MATRIX AT TWO LINKS IS A KERNEL THAT THE
    REFLECTIONS LEAVE UNCHANGED**, for every smooth function that they leave alone along the
    exponentials of the matrix. -/
theorem flipKernel_of_line {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F) {T : M}
    (h : ∀ (f : Fin 4 → Bool) (u : Link4D N → ℝ),
      F (lineExp T (linFlip f u)) = F (lineExp T u)) :
    FlipKernel fun l e : Link4D N ↦ rightDers [atLink l T, atLink e T] F 1 := by
  intro f l e
  have h1 := rightDer_line_flip (contDiff_rightDer hF _) (contDiff_rightDer hF _) T f
    (fun u ↦ rightDer_line_flip hF hF T f (h f) (Pi.single e 1) u) (Pi.single l 1) 0
  rw [map_zero, lineExp_zero, lineDir_linFlip_single, lineDir_linFlip_single, lineDir_single,
    lineDir_single] at h1
  change flipSign f l.2 * flipSign f e.2 *
    rightDer (atLink (flipLink f l) T) (rightDer (atLink (flipLink f e) T) F) 1 =
      rightDer (atLink l T) (rightDer (atLink e T) F) 1
  have h2 : rightDer (flipSign f e.2 • atLink (flipLink f e) T) F =
      fun U ↦ flipSign f e.2 * rightDer (atLink (flipLink f e) T) F U :=
    funext fun U ↦ rightDer_smul_dir _ _ F U
  have h3 : rightDer (atLink (flipLink f l) T)
      (fun U ↦ flipSign f e.2 * rightDer (atLink (flipLink f e) T) F U) 1 =
        flipSign f e.2 *
          rightDer (atLink (flipLink f l) T) (rightDer (atLink (flipLink f e) T) F) 1 :=
    linDer_const_mul_fun (contDiff_rightDer hF _) _ _ 1
  rw [← h1, rightDer_smul_dir, h2, h3]
  ring

end Line

section Group

variable {N : Fin 4 → ℕ} {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  [CompleteSpace M] {G : Type*} [Group G] {ρ : G →* M}

/-- A function that a reflection leaves alone on the fields of the group is left alone along the
    exponentials of the multiples of a matrix that lie in the group. -/
theorem line_flip_of_move (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {F : (Link4D N → M) → ℝ}
    {f : Fin 4 → Bool} (h : MoveInvariant ρ F (flipMove f)) {T : M}
    (hT : ∃ gam : ℝ → G, ∀ t, ρ (gam t) = NormedSpace.exp (t • T)) (u : Link4D N → ℝ) :
    F (lineExp T (linFlip f u)) = F (lineExp T u) := by
  obtain ⟨gam, hg⟩ := hT
  -- the inverse of an exponential
  have hinv : ∀ s : ℝ, star (ρ (gam s)) = NormedSpace.exp (-(s • T)) := fun s ↦ by
    let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
    have k1 : ρ (gam s)⁻¹ * ρ (gam s) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have k2 : NormedSpace.exp (s • T) * NormedSpace.exp (-(s • T)) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl (s • T)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    rw [← hρ, ← mul_one (ρ (gam s)⁻¹), ← k2, ← mul_assoc, ← hg, k1, one_mul]
  have h1 := h fun e ↦ gam (u e)
  have e1 : (fun e ↦ ρ (gam (u e))) = lineExp T u := funext fun e ↦ hg (u e)
  have e2 : (fun ℓ ↦ ρ ((flipMove f).act (fun e ↦ gam (u e)) ℓ)) = lineExp T (linFlip f u) := by
    refine (LinkMove.turn_group hρ (flipMove f) fun e ↦ gam (u e)).symm.trans
      ((turn_flipMove ρ f _).trans (funext fun ℓ ↦ ?_))
    change (bif f ℓ.2 then star (ρ (gam (u (flipLink f ℓ)))) else ρ (gam (u (flipLink f ℓ)))) =
      NormedSpace.exp (((bif f ℓ.2 then (-1 : ℝ) else 1) * u (flipLink f ℓ)) • T)
    cases f ℓ.2
    · change ρ (gam (u (flipLink f ℓ))) = NormedSpace.exp ((1 * u (flipLink f ℓ)) • T)
      rw [one_mul, hg]
    · change star (ρ (gam (u (flipLink f ℓ)))) = NormedSpace.exp ((-1 * u (flipLink f ℓ)) • T)
      rw [hinv, neg_one_mul, neg_smul]
  rwa [e1, e2] at h1

/-- **THE KERNEL AT THE UNIT FIELD OF A FUNCTION THAT THE REFLECTIONS LEAVE ALONE** on the fields of
    a group, along a matrix whose exponentials lie in the group. -/
theorem flipKernel_of_move [∀ μ, NeZero (N μ)] (hρ : ∀ g, ρ g⁻¹ = star (ρ g))
    {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ f : Fin 4 → Bool, MoveInvariant ρ F (flipMove f)) {T : M}
    (hT : ∃ gam : ℝ → G, ∀ t, ρ (gam t) = NormedSpace.exp (t • T)) :
    FlipKernel fun l e : Link4D N ↦ rightDers [atLink l T, atLink e T] F 1 :=
  flipKernel_of_line hF fun f u ↦ line_flip_of_move hρ (h f) hT u

end Group

/-! ## Section 4. The levels of the symmetric ladder of SU(2) -/

section Levels

/-- **The kernel of the quadratic form of the level `k` at the unit field** of the ladder of SU(2)
    whose average is the mean of the stapled averages over the sixteen reflections, `n` block steps
    above its finest field, along the matrix `su2Dir i`: the second derivative of minus the
    logarithm of the weight of the level, one derivative at each of two links. -/
def levelKer (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) (i : Fin 3)
    (l e : Link4D (scaleBox4D k Nc)) : ℝ :=
  rightDers [atLink l (su2Dir i), atLink e (su2Dir i)]
    (fun U ↦ mixPath (reTraceCLM 2) su2Hom aSeq β Nc n k (0, U)) 1

/-- **AT EVERY LEVEL, EVERY DEPTH, EVERY COUPLING AND EVERY SEQUENCE OF SHARPNESSES THIS KERNEL IS
    UNCHANGED BY THE REFLECTIONS**, over every box. -/
theorem flipKernel_levelKer (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (n k : ℕ) (i : Fin 3) : FlipKernel (levelKer aSeq β Nc n k i) := by
  have hF : ContDiff ℝ ∞ fun U ↦ mixPath (reTraceCLM 2) su2Hom aSeq β Nc n k (0, U) :=
    (mixPath_spec quatFrame_su2 quatHom_su2 aSeq β Nc n k).1.comp
      (contDiff_const.prodMk contDiff_id)
  have e : (fun U ↦ mixPath (reTraceCLM 2) su2Hom aSeq β Nc n k (0, U)) =
      mixPot (reTraceCLM 2) su2Hom aSeq β Nc 0 n k :=
    funext fun U ↦ mixPath_eq (reTraceCLM 2) su2Hom aSeq β Nc n k 0 U
  refine flipKernel_of_move unitaryHom_su2.inv hF (fun f ↦ ?_) (quatHom_su2.move i)
  rw [e]
  exact mixPot_flip su2_trace_comm su2_trace_star unitaryHom_su2.inv aSeq β Nc n k f

/-- **THE SECOND MARGINAL NUMBER OF EVERY LEVEL OF THE SYMMETRIC LADDER OF SU(2) IS ZERO UP TO THE
    ANTIPODES OF ITS TORUS**: where the kernel has the power weight of the constant `η`, the number
    is at most `131072 η / m ^ 12`, `m` the side of the level. -/
theorem abs_margAniso_levelKer_le (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (n k : ℕ) (i : Fin 3)
    {m : ℕ} [NeZero m] (hm : scaleBox4D k (fun _ ↦ L) = cube4 m) {η : ℝ} (hη : 0 ≤ η)
    (hq : ∀ l e, |levelKer aSeq β (fun _ ↦ L) n k i l e| ≤ η * distPow 20 (e.1 - l.1)) :
    |margAniso (levelKer aSeq β (fun _ ↦ L) n k i)| ≤ 131072 * η / (m : ℝ) ^ 12 :=
  abs_margAniso_le_of_flip hm hη (flipKernel_levelKer aSeq β _ n k i) hq

end Levels

end

end Aperanton.TheReflectionsOfTheLatticeLeaveOneMarginalNumberInTheQuadraticFormOfALevel4D
