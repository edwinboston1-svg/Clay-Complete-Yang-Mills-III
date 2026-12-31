/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFramesOfOneCubeOverTheFourPointsOfAParallelogram4D
import Aperanton.TheNoiseOfACoarseLinkOverTheFourPointsOfAParallelogram4D
import Aperanton.TheTurnThatLeavesAFluctuationOrthogonalToAllTurnsAtAPairNearTheUnitPair4D
/-!
# The sizes of the cubes and of the lines of a block step are paid by its flat form

Namespace `Aperanton.TheSizesOfTheCubesAndOfTheLinesOfABlockStepArePaidByItsFlatForm4D`.

## What it binds

One framed block step of the side `L` in SU(2) on the four-dimensional torus, and a fluctuation of
it: an exponent `w e` in the quaternions for every fine link and an exponent `ζ (y, z)` for the
frame of every coarse site `y` at every fine site `z`. `vecSize` is the sum of the squares of the
links over `L ^ 2` and of the frames near their coarse sites over `L ^ 4`. `flatForm` is the flat
form of the step: the squares of the curls, of the means of the framed lines and the excesses of the
cubes over `L ^ 2`. `cubeSize` and `lineSize` are the sizes in which the energies of one cube and
the noise of one coarse link are known to second order.

## What it proves

1. `linkSq_box`, `linkSq_flat_box`: the cube of a coarse site as a box for the exponents.
2. `cubeSize_multiple_le`: THE SIZE OF A SLOWLY VARYING MULTIPLE of a fluctuation in one cube, with
   a further field on the links.
3. `exists_flat_least`: FRAMES THAT ARE ALMOST THE LEAST ONES in the flat form of a cube, as an
   imaginary function on the places of its box.
4. `half_excess_ge`: THE EXCESS OF TWICE A FLUCTUATION WITH A SMALL ONE is at least twice the excess
   of the fluctuation, up to half the squares of the differences of the small one.
5. `flatForm_eq`: the flat form with values in the quaternions as the squares of the curls, of the
   flat means and of the excesses of the cubes.
6. `sum_cubeSize_le`: THE SIZES OF ALL CUBES over `L ^ 2` are at most `23490` times the size and
   `145` times the flat form.
7. `coarse_line_end`: the last site of a line lies in the block of the second end of its coarse
   link.
8. `sum_lineSize_le`: THE SIZES OF ALL COARSE LINKS are at most `24` times the size.

## The proof

In one cube the fourth powers of the frames are bounded by their squares and the squares of their
increments along the links of the box (the inequality of Sobolev on a box, root 2960), and the
increments are the flat differences less the links. The squares of the flat differences are the
excess of the cube and at most the squares of the links, since the least energy is at most the one
of the unit frame. Every link lies in at most 81 cubes. The starts of the lines of one axis run over
all fine sites once, and the last sites of the lines too.

## The row

In the inequality between four values of the effective weight of a level the energies of the cubes
and the noises of the coarse links are known up to a small multiple of these sizes. With the bounds
of this module the errors are a small multiple of the size of the fluctuation and of its flat form,
and the coercivity of the flat form pays for them.

## The constants at the values the hypotheses force

The numbers `23490`, `145` and `24` are free of the side and of the torus. A closeness of
`10 ^ (-23)` of the reference pair makes the error of the cubes a small part of the flat form after
the size is bounded by `4 * 10 ^ 13` times the form (`stepSize_le_vecForm`, root 3186).

## The controls

For the zero fluctuation all sides are zero. For a constant field on the links of one axis the curls
are zero and the size is paid by the means of the lines. The forged claim leaves out that the
function on the links has no negative values: a link that joins two blocks lies in 54 cubes only.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`boxExp`; `boxFr`; `torusDiff`; `flatDiff_box`; `linkSq_box`; `linkSq_flat_box`; `sum_places_eq`;
`cubeSize`; `frameSq`; `cubeSize_nonneg`; `frameSq_nonneg`; `cubeSize_eq`; `cubeSize_multiple_le`;
`cubeSize_add_le`; `coords`; `norm_coords`; `coords_add`; `coords_sub`; `coords_smul`;
`coords_zero_apply`; `sum_sq_coords`; `coords_sum`; `framedReal_coords`; `sum_cubeReal`;
`cubeExcess`; `cubeExcess_nonneg`; `sum_torusDiff_le`; `exists_flat_least`; `half_excess_ge`;
`vecSize`; `flatForm`; `vecSize_eq`; `vecSize_parts`; `vecSize_nonneg`; `linPlaqCurl_coords`;
`meanReal_coords`; `flatForm_eq`; `flatForm_parts`; `cubeSize_le_parts`; `sum_cubes_links_le`;
`sum_cubeSize_le`; `coarse_start`; `coarse_line_end`; `sum_starts_le`; `sq_lineLen_le`;
`sum_lineSize_le`; `sum_lineSize_links_le`.

## The domain of the statements

Fine tori of `L` times the sides of a coarse torus with at least four sites a side; every
fluctuation with values in the quaternions.
-/

set_option autoImplicit false

namespace Aperanton.TheSizesOfTheCubesAndOfTheLinesOfABlockStepArePaidByItsFlatForm4D



noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_injective)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt along_pt
  shift_pt)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase
  coarseOf_pt)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
  (exists_place_of_block)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg card_cubeLinks_le)
open Aperanton.LinkFieldsOnABox4D
open Aperanton.LeastFramesOnABox4D (LinkField)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBox
  cubeBase sum_cubeLinks near_place exists_place place_inj shift_place)
open Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D (framedReal
  lineReal meanReal cubeReal leastReal leastReal_le stepForm nearSites)
open Aperanton.TheScaleInvariantNormOfAFramedBlockStepIsBelowItsLinearForm4D (mem_nearSites)
open Aperanton.TheTurnThatLeavesAFluctuationOrthogonalToAllTurnsAtAPairNearTheUnitPair4D (stepSize
  vecForm near_own)
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D (starts
  mem_starts)
open Aperanton.TheLeastFramesOfACubeAndTheirNormaliserChangeByAPowerOfTheSide4D
  (sum_links_up_le_sites)
open Aperanton.TheFramesOfOneCubeOverTheFourPointsOfAParallelogram4D
open Aperanton.TheNoiseOfACoarseLinkOverTheFourPointsOfAParallelogram4D (flatLine flatMean lineLen
  lineSize lineSize_nonneg lineLen_nonneg sq_mean_le)

/-! ## Section 1. The cube of a coarse site as a box for the exponents -/

section Box

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- The exponents of the links at the places of a cube. -/
def boxExp (L : ℕ) (y : Site4D Nc) (w : Link4D Nf → ℍ) : LinkField :=
  fun μ a ↦ w (pt (cubeBase L y) a, μ)

/-- The exponents of the frames of a coarse site at the places of its cube. -/
def boxFr (L : ℕ) (y : Site4D Nc) (ζ : Site4D Nc × Site4D Nf → ℍ) : Pt → ℍ :=
  fun a ↦ ζ (y, pt (cubeBase L y) a)

/-- **THE FLAT DIFFERENCE OF A FRAMED LINK** in the frames of one coarse site. -/
def torusDiff (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc)
    (e : Link4D Nf) : ℍ := w e + ζ (y, shiftSite4D e.1 e.2) - ζ (y, e.1)

/-- The flat difference on the box is that on the torus. -/
theorem flatDiff_box (y : Site4D Nc) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ)
    (μ : Fin 4) (a : Pt) : flatDiff (boxExp L y w) (boxFr L y ζ) μ a =
      torusDiff w ζ y (pt (cubeBase L y) a, μ) := by
  unfold flatDiff torusDiff boxExp boxFr
  rw [shift_place]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- The squares of the exponents of the links of a cube. -/
theorem linkSq_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (w : Link4D Nf → ℍ) :
    linkSq (cubeBox L) (boxExp L y w) = ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 :=
  (sum_cubeLinks hL hNf h4 y fun e ↦ ‖w e‖ ^ 2).symm

/-- The squares of the flat differences of a cube. -/
theorem linkSq_flat_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) :
    linkSq (cubeBox L) (flatDiff (boxExp L y w) (boxFr L y ζ)) =
      ∑ e ∈ cubeLinks L y, ‖torusDiff w ζ y e‖ ^ 2 := by
  rw [sum_cubeLinks hL hNf h4 y fun e ↦ ‖torusDiff w ζ y e‖ ^ 2]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun a _ ↦ ?_
  rw [flatDiff_box]

/-- A sum over the places of the box is a sum over the sites of the cube. -/
theorem sum_places_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (F : Site4D Nf → ℝ) :
    ∑ a ∈ sites (cubeBox L), F (pt (cubeBase L y) a) = ∑ z ∈ nearSites L y, F z := by
  refine sum_nbij (fun a ↦ pt (cubeBase L y) a) (fun a ha ↦ ?_) (fun a ha b hb h ↦ ?_)
    (fun z hz ↦ ?_) fun a _ ↦ rfl
  · exact mem_nearSites.mpr (near_place hL hNf y ha)
  · exact place_inj hL hNf h4 (mem_coe.mp ha) (mem_coe.mp hb) h
  · obtain ⟨a, ha, h⟩ := exists_place hL hNf y (mem_nearSites.mp (mem_coe.mp hz))
    exact ⟨a, mem_coe.mpr ha, h.symm⟩

end Box

/-! ## Section 2. The size of a fluctuation of one cube and of its slowly varying multiples -/

section Cube

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **THE SIZE OF A FLUCTUATION OF ONE CUBE** (`flatSize`): its links in the squares, its frames in
    the fourth powers, its flat differences in the squares. -/
def cubeSize (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) : ℝ :=
  flatSize (cubeBox L) (boxExp L y w) (boxFr L y ζ)

/-- The squares of the frames of one coarse site in its cube, over the square of the side. -/
def frameSq (L : ℕ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem cubeSize_nonneg (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ)
    (y : Site4D Nc) : 0 ≤ cubeSize L w ζ y := flatSize_nonneg _ _ _

omit [∀ μ, NeZero (Nc μ)] in
theorem frameSq_nonneg (L : ℕ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) :
    0 ≤ frameSq L ζ y :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The size of a cube by its sums on the torus. -/
theorem cubeSize_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) :
    cubeSize L w ζ y = ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 +
      √(∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 4) + ∑ e ∈ cubeLinks L y, ‖torusDiff w ζ y e‖ ^ 2 := by
  unfold cubeSize flatSize
  rw [linkSq_box hL hNf h4, linkSq_flat_box hL hNf h4]
  have h1 : siteFour (cubeBox L) (boxFr L y ζ) = √(∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 4) := by
    unfold siteFour
    rw [← sum_places_eq hL hNf h4 y fun z ↦ ‖ζ (y, z)‖ ^ 4]
    rfl
  rw [h1]

/-- **A SLOWLY VARYING SMALL MULTIPLE OF A FLUCTUATION**, with a further field `g` on the links, has
    a small size in one cube: the differences read the slope of the multiple alone. -/
theorem cubeSize_multiple_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {w w' g : Link4D Nf → ℍ} {ζ ζ' : Site4D Nc × Site4D Nf → ℍ} {y : Site4D Nc}
    {κ : Site4D Nf → ℝ} {θ : ℝ}
    (hw : ∀ e ∈ cubeLinks L y, w' e = κ e.1 • w e + g e)
    (hζ : ∀ z ∈ nearSites L y, ζ' (y, z) = κ z • ζ (y, z))
    (hκ : ∀ z ∈ nearSites L y, |κ z| ≤ θ)
    (hκ' : ∀ e ∈ cubeLinks L y, |κ (shiftSite4D e.1 e.2) - κ e.1| ≤ θ / L) :
    cubeSize L w' ζ' y ≤ 3 * θ ^ 2 * cubeSize L w ζ y + 12 * θ ^ 2 * frameSq L ζ y +
      5 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have ends : ∀ e ∈ (cubeLinks L y : Finset (Link4D Nf)),
      e.1 ∈ nearSites L y ∧ shiftSite4D e.1 e.2 ∈ nearSites L y := fun e he ↦ by
      classical
      have h1 := (mem_filter.mp he).2
      exact ⟨mem_nearSites.mpr h1.1, mem_nearSites.mpr h1.2⟩
  rw [cubeSize_eq hL hNf h4, cubeSize_eq hL hNf h4]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ e ∈ cubeLinks L y, ‖torusDiff w ζ y e‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = √(∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 4) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hA]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have D0 : 0 ≤ D := by
    rw [hD]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have G0 : 0 ≤ G := by
    rw [hG]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have Z0 : 0 ≤ Z := by
    rw [hZ]
    exact Real.sqrt_nonneg _
  rw [← hA, ← hD, ← hG, ← hZ]
  -- the links
  have h1 : ∑ e ∈ cubeLinks L y, ‖w' e‖ ^ 2 ≤ 2 * θ ^ 2 * A + 2 * G := by
    rw [hA, hG, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e he ↦ ?_
    have a1 : ‖w' e‖ ≤ θ * ‖w e‖ + ‖g e‖ := by
      rw [hw e he]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hκ _ (ends e he).1) (norm_nonneg _)
    have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    linarith only [a2, sq_nonneg (θ * ‖w e‖ - ‖g e‖)]
  -- the frames
  have h2 : √(∑ z ∈ nearSites L y, ‖ζ' (y, z)‖ ^ 4) ≤ θ ^ 2 * Z := by
    have a1 : ∑ z ∈ nearSites L y, ‖ζ' (y, z)‖ ^ 4 ≤
        (θ ^ 2) ^ 2 * ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 4 := by
      rw [mul_sum]
      refine sum_le_sum fun z hz ↦ ?_
      have b1 : ‖ζ' (y, z)‖ ≤ θ * ‖ζ (y, z)‖ := by
        rw [hζ z hz, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hκ z hz) (norm_nonneg _)
      have b2 := pow_le_pow_left₀ (norm_nonneg _) b1 4
      rw [mul_pow] at b2
      linarith only [b2]
    refine (Real.sqrt_le_sqrt a1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg θ), hZ]
  -- the differences
  have h3 : ∑ e ∈ cubeLinks L y, ‖torusDiff w' ζ' y e‖ ^ 2 ≤
      3 * θ ^ 2 * D + 12 * θ ^ 2 * frameSq L ζ y + 3 * G := by
    have a1 : ∀ e ∈ cubeLinks L y, ‖torusDiff w' ζ' y e‖ ^ 2 ≤
        3 * θ ^ 2 * ‖torusDiff w ζ y e‖ ^ 2 +
          3 * θ ^ 2 * (((L : ℝ) ^ 2)⁻¹ * ‖ζ (y, shiftSite4D e.1 e.2)‖ ^ 2) + 3 * ‖g e‖ ^ 2 := by
      intro e he
      have b1 : torusDiff w' ζ' y e = κ e.1 • torusDiff w ζ y e +
          (κ (shiftSite4D e.1 e.2) - κ e.1) • ζ (y, shiftSite4D e.1 e.2) + g e := by
        unfold torusDiff
        rw [hw e he, hζ _ (ends e he).1, hζ _ (ends e he).2]
        module
      have b2 : ‖torusDiff w' ζ' y e‖ ≤ θ * ‖torusDiff w ζ y e‖ +
          θ * ((L : ℝ)⁻¹ * ‖ζ (y, shiftSite4D e.1 e.2)‖) + ‖g e‖ := by
        rw [b1]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          le_rfl)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hκ _ (ends e he).1) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ((hκ' e he).trans (le_of_eq ?_)) (norm_nonneg _)
          rw [div_eq_mul_inv]
      have b3 := pow_le_pow_left₀ (norm_nonneg _) b2 2
      have b4 : ((L : ℝ) ^ 2)⁻¹ * ‖ζ (y, shiftSite4D e.1 e.2)‖ ^ 2 =
          ((L : ℝ)⁻¹ * ‖ζ (y, shiftSite4D e.1 e.2)‖) ^ 2 := by
        rw [mul_pow, inv_pow]
      rw [b4]
      generalize ‖torusDiff w ζ y e‖ = p at b3 ⊢
      generalize (L : ℝ)⁻¹ * ‖ζ (y, shiftSite4D e.1 e.2)‖ = q at b3 ⊢
      generalize ‖g e‖ = r at b3 ⊢
      linarith only [b3, sq_nonneg (θ * p - θ * q), sq_nonneg (θ * p - r),
        sq_nonneg (θ * q - r)]
    refine (sum_le_sum a1).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← hD, ← hG]
    have a2 : ∑ e ∈ cubeLinks L y, ‖ζ (y, shiftSite4D e.1 e.2)‖ ^ 2 ≤
        4 * ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 := by
      rw [sum_cubeLinks hL hNf h4 y fun e ↦ ‖ζ (y, shiftSite4D e.1 e.2)‖ ^ 2,
        ← sum_places_eq hL hNf h4 y fun z ↦ ‖ζ (y, z)‖ ^ 2]
      have c1 := sum_links_up_le_sites (k := cubeBox L)
        (f := fun a ↦ ‖ζ (y, pt (cubeBase L y) a)‖ ^ 2) fun _ ↦ sq_nonneg _
      refine le_trans (le_of_eq ?_) c1
      refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun a _ ↦ ?_
      change ‖ζ (y, shiftSite4D (pt (cubeBase L y) a : Site4D Nf) μ)‖ ^ 2 = _
      rw [shift_place]
    have a3 := mul_le_mul_of_nonneg_left a2
      (by positivity : 0 ≤ 3 * θ ^ 2 * ((L : ℝ) ^ 2)⁻¹)
    unfold frameSq
    linarith only [a3]
  have F0 := frameSq_nonneg L ζ y
  have t0 := sq_nonneg θ
  have m1 := mul_nonneg t0 A0
  have m2 := mul_nonneg t0 Z0
  linarith only [h1, h2, h3, m1, m2]

/-- The size of a sum of two fluctuations. -/
theorem cubeSize_add_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {w w₁ w₂ : Link4D Nf → ℍ} {ζ ζ₁ ζ₂ : Site4D Nc × Site4D Nf → ℍ} {y : Site4D Nc}
    (hw : ∀ e ∈ cubeLinks L y, w e = w₁ e + w₂ e)
    (hζ : ∀ z ∈ nearSites L y, ζ (y, z) = ζ₁ (y, z) + ζ₂ (y, z)) :
    cubeSize L w ζ y ≤ 3 * (cubeSize L w₁ ζ₁ y + cubeSize L w₂ ζ₂ y) := by
  have ends : ∀ e ∈ (cubeLinks L y : Finset (Link4D Nf)),
      e.1 ∈ nearSites L y ∧ shiftSite4D e.1 e.2 ∈ nearSites L y := fun e he ↦ by
      classical
      have h1 := (mem_filter.mp he).2
      exact ⟨mem_nearSites.mpr h1.1, mem_nearSites.mpr h1.2⟩
  have sq2 : ∀ a b : ℍ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    linarith only [h1, sq_nonneg (‖a‖ - ‖b‖)]
  have h1 : ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 ≤
      2 * ∑ e ∈ cubeLinks L y, ‖w₁ e‖ ^ 2 + 2 * ∑ e ∈ cubeLinks L y, ‖w₂ e‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e he ↦ ?_
    rw [hw e he]
    exact sq2 _ _
  have h2 : ∑ e ∈ cubeLinks L y, ‖torusDiff w ζ y e‖ ^ 2 ≤
      2 * ∑ e ∈ cubeLinks L y, ‖torusDiff w₁ ζ₁ y e‖ ^ 2 +
        2 * ∑ e ∈ cubeLinks L y, ‖torusDiff w₂ ζ₂ y e‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e he ↦ ?_
    have a1 : torusDiff w ζ y e = torusDiff w₁ ζ₁ y e + torusDiff w₂ ζ₂ y e := by
      unfold torusDiff
      rw [hw e he, hζ _ (ends e he).1, hζ _ (ends e he).2]
      abel
    rw [a1]
    exact sq2 _ _
  have h3 : siteFour (cubeBox L) (boxFr L y ζ) ≤
      3 * (siteFour (cubeBox L) (boxFr L y ζ₁) + siteFour (cubeBox L) (boxFr L y ζ₂)) := by
    refine siteFour_le_two fun a ha ↦ ?_
    change ‖ζ (y, pt (cubeBase L y) a)‖ ≤ ‖ζ₁ (y, pt (cubeBase L y) a)‖ +
      ‖ζ₂ (y, pt (cubeBase L y) a)‖
    rw [hζ _ (mem_nearSites.mpr (near_place hL hNf y ha))]
    exact norm_add_le _ _
  have p1 : ∀ (v : Link4D Nf → ℍ) (η : Site4D Nc × Site4D Nf → ℍ), cubeSize L v η y =
      ∑ e ∈ cubeLinks L y, ‖v e‖ ^ 2 + siteFour (cubeBox L) (boxFr L y η) +
        ∑ e ∈ cubeLinks L y, ‖torusDiff v η y e‖ ^ 2 := fun v η ↦ by
    unfold cubeSize flatSize
    rw [linkSq_box hL hNf h4, linkSq_flat_box hL hNf h4]
  rw [p1, p1, p1]
  have a1 : 0 ≤ ∑ e ∈ cubeLinks L y, ‖w₁ e‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have a2 : 0 ≤ ∑ e ∈ cubeLinks L y, ‖w₂ e‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have a3 : 0 ≤ ∑ e ∈ cubeLinks L y, ‖torusDiff w₁ ζ₁ y e‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have a4 : 0 ≤ ∑ e ∈ cubeLinks L y, ‖torusDiff w₂ ζ₂ y e‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [h1, h2, h3, a1, a2, a3, a4]

end Cube

/-! ## Section 3. The excess of the frames of a cube in the flat form -/

section Excess

/-- **THE COORDINATES OF A QUATERNION** as a vector of the Euclidean space. -/
def coords (q : ℍ) : EuclideanSpace ℝ (Fin 4) := Quaternion.linearIsometryEquivTuple q

theorem norm_coords (q : ℍ) : ‖coords q‖ = ‖q‖ :=
  Quaternion.linearIsometryEquivTuple.norm_map q

theorem coords_add (p q : ℍ) : coords (p + q) = coords p + coords q :=
  map_add Quaternion.linearIsometryEquivTuple p q

theorem coords_sub (p q : ℍ) : coords (p - q) = coords p - coords q :=
  map_sub Quaternion.linearIsometryEquivTuple p q

theorem coords_smul (t : ℝ) (q : ℍ) : coords (t • q) = t • coords q :=
  map_smul Quaternion.linearIsometryEquivTuple t q

theorem coords_zero_apply (q : ℍ) : coords q 0 = q.re := rfl

/-- The squares of the coordinates. -/
theorem sum_sq_coords (q : ℍ) : ∑ i, coords q i ^ 2 = ‖q‖ ^ 2 := by
  rw [← norm_coords, EuclideanSpace.real_norm_sq_eq]

theorem coords_sum {α : Type*} (s : Finset α) (f : α → ℍ) (i : Fin 4) :
    coords (∑ a ∈ s, f a) i = ∑ a ∈ s, coords (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    fin_cases i <;> rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, coords_add, PiLp.add_apply, ih]

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The flat difference in coordinates. -/
theorem framedReal_coords (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc)
    (e : Link4D Nf) (i : Fin 4) :
    framedReal (fun e ↦ coords (w e) i) (fun p ↦ coords (ζ p) i) y e =
      coords (torusDiff w ζ y e) i := by
  unfold torusDiff
  rw [coords_sub, coords_add, PiLp.sub_apply, PiLp.add_apply]
  change coords (w e) i + (coords (ζ (y, shiftSite4D e.1 e.2)) i - coords (ζ (y, e.1)) i) = _
  ring

omit [∀ μ, NeZero (Nc μ)] in
/-- The energies of the coordinates of a cube are the squares of its flat differences. -/
theorem sum_cubeReal (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) :
    ∑ i, cubeReal L (fun e ↦ coords (w e) i) (fun p ↦ coords (ζ p) i) y =
      ∑ e ∈ cubeLinks L y, ‖torusDiff w ζ y e‖ ^ 2 := by
  unfold cubeReal
  simp only [framedReal_coords]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ sum_sq_coords _

/-- **THE EXCESS OF THE FRAMES OF A CUBE IN THE FLAT FORM**: the squares of the flat differences
    less the least ones, summed over the coordinates. -/
def cubeExcess (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) : ℝ :=
  ∑ i, (cubeReal L (fun e ↦ coords (w e) i) (fun p ↦ coords (ζ p) i) y -
    leastReal L (fun e ↦ coords (w e) i) y)

omit [∀ μ, NeZero (Nc μ)] in
theorem cubeExcess_nonneg (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ)
    (y : Site4D Nc) : 0 ≤ cubeExcess L w ζ y :=
  sum_nonneg fun i _ ↦ sub_nonneg.mpr (leastReal_le L _ y fun z ↦ coords (ζ (y, z)) i)

omit [∀ μ, NeZero (Nc μ)] in
/-- The squares of the flat differences are the excess and at most the squares of the links. -/
theorem sum_torusDiff_le (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) :
    ∑ e ∈ cubeLinks L y, ‖torusDiff w ζ y e‖ ^ 2 ≤
      cubeExcess L w ζ y + ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 := by
  have h1 : ∑ i, leastReal L (fun e ↦ coords (w e) i) y ≤ ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 := by
    have a1 : ∀ i ∈ (univ : Finset (Fin 4)), leastReal L (fun e ↦ coords (w e) i) y ≤
        ∑ e ∈ cubeLinks L y, coords (w e) i ^ 2 := fun i _ ↦ by
      refine (leastReal_le L _ y fun _ ↦ 0).trans (le_of_eq (sum_congr rfl fun e _ ↦ ?_))
      change (coords (w e) i + (0 - 0)) ^ 2 = _
      rw [sub_zero, add_zero]
    refine (sum_le_sum a1).trans (le_of_eq ?_)
    rw [sum_comm]
    exact sum_congr rfl fun e _ ↦ sum_sq_coords _
  have h2 := sum_cubeReal (L := L) w ζ y
  unfold cubeExcess
  rw [sum_sub_distrib]
  linarith only [h1, h2]

/-- **FRAMES THAT ARE ALMOST THE LEAST ONES IN THE FLAT FORM**: for imaginary links of the cube
    there is an imaginary function whose flat differences have at most the least squares and
    `ε`. -/
theorem exists_flat_least (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {w : Link4D Nf → ℍ} {y : Site4D Nc} (hw : ∀ e ∈ cubeLinks L y, (w e).re = 0) {ε : ℝ}
    (ε0 : 0 < ε) : ∃ T : Pt → ℍ, (∀ a, (T a).re = 0) ∧
      linkSq (cubeBox L) (flatDiff (boxExp L y w) T) ≤
        ∑ i, leastReal L (fun e ↦ coords (w e) i) y + ε := by
  have h1 : ∀ i : Fin 4, ∃ χ : Site4D Nf → ℝ, (i = 0 → χ = fun _ ↦ 0) ∧
      ∑ e ∈ cubeLinks L y, (coords (w e) i + latticeGrad4D χ e) ^ 2 ≤
        leastReal L (fun e ↦ coords (w e) i) y + ε / 4 := by
    intro i
    by_cases hi : i = 0
    · refine ⟨fun _ ↦ 0, fun _ ↦ rfl, ?_⟩
      have a1 : ∑ e ∈ cubeLinks L y, (coords (w e) i +
          latticeGrad4D (fun _ : Site4D Nf ↦ (0 : ℝ)) e) ^ 2 = 0 := by
        refine sum_eq_zero fun e he ↦ ?_
        change (coords (w e) i + (0 - 0)) ^ 2 = 0
        rw [hi, coords_zero_apply, hw e he, sub_zero, add_zero, zero_pow two_ne_zero]
      rw [a1]
      have a2 : 0 ≤ leastReal L (fun e ↦ coords (w e) i) y :=
        Real.iInf_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith only [a2, ε0]
    · obtain ⟨χ, hχ⟩ := exists_lt_of_ciInf_lt (f := fun χ : Site4D Nf → ℝ ↦
        ∑ e ∈ cubeLinks L y, (coords (w e) i + latticeGrad4D χ e) ^ 2)
          (show leastReal L (fun e ↦ coords (w e) i) y <
            leastReal L (fun e ↦ coords (w e) i) y + ε / 4 by linarith only [ε0])
      exact ⟨χ, fun h ↦ absurd h hi, hχ.le⟩
  choose χ hχ0 hχ using h1
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Site4D Nf → ℍ, ∀ z, coords (Θ z) = WithLp.toLp 2 fun i ↦ χ i z :=
    ⟨fun z ↦ Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 fun i ↦ χ i z), fun z ↦
      Quaternion.linearIsometryEquivTuple.apply_symm_apply _⟩
  have hΘ' : ∀ z i, coords (Θ z) i = χ i z := fun z i ↦ by rw [hΘ]
  refine ⟨boxFr L y fun p ↦ Θ p.2, fun a ↦ ?_, ?_⟩
  · change (Θ (pt (cubeBase L y) a)).re = 0
    rw [← coords_zero_apply, hΘ', hχ0 0 rfl]
  · rw [linkSq_flat_box hL hNf h4]
    have a1 : ∑ e ∈ cubeLinks L y, ‖torusDiff w (fun p : Site4D Nc × Site4D Nf ↦ Θ p.2) y e‖ ^ 2 =
        ∑ i, ∑ e ∈ cubeLinks L y, (coords (w e) i + latticeGrad4D (χ i) e) ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← sum_sq_coords]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← framedReal_coords]
      change (coords (w e) i + (coords (Θ (shiftSite4D e.1 e.2)) i - coords (Θ e.1) i)) ^ 2 =
        (coords (w e) i + (χ i (shiftSite4D e.1 e.2) - χ i e.1)) ^ 2
      rw [hΘ', hΘ']
    rw [a1]
    refine (sum_le_sum fun i _ ↦ hχ i).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **THE EXCESS OF TWICE A FLUCTUATION WITH A SMALL ONE** is at least twice the excess of the
    fluctuation, up to half the squares of the differences of the small one. -/
theorem half_excess_ge (k : Pt) (ws uw : LinkField) (zs uz T : Pt → ℍ) :
    linkSq k (flatDiff uw uz) - linkSq k (flatDiff uw T) ≤
      1 / 2 * (linkSq k (flatDiff ws zs) - linkSq k (flatDiff ws fun a ↦ zs a - uz a + T a)) +
        1 / 2 * linkSq k (flatDiff (fun μ a ↦ ws μ a - (2 : ℝ) • uw μ a)
          fun a ↦ zs a - (2 : ℝ) • uz a) := by
  unfold linkSq
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  obtain ⟨D, hD⟩ : ∃ D, D = flatDiff uw uz μ a := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = flatDiff (fun μ a ↦ ws μ a - (2 : ℝ) • uw μ a)
    (fun a ↦ zs a - (2 : ℝ) • uz a) μ a := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (uz (up a μ) - T (up a μ)) - (uz a - T a) := ⟨_, rfl⟩
  have e1 : flatDiff uw T μ a = D - G := by
    rw [hD, hG]
    unfold flatDiff
    abel
  have e2 : flatDiff ws zs μ a = (2 : ℝ) • D + E := by
    rw [hD, hE]
    unfold flatDiff
    module
  have e3 : flatDiff ws (fun a ↦ zs a - uz a + T a) μ a = (2 : ℝ) • D + E - G := by
    rw [← e2, hG]
    change ws μ a + (zs (up a μ) - uz (up a μ) + T (up a μ)) - (zs a - uz a + T a) =
      ws μ a + zs (up a μ) - zs a - ((uz (up a μ) - T (up a μ)) - (uz a - T a))
    abel
  rw [← hD, ← hE, e1, e2, e3, norm_sub_sq_real D G, norm_sub_sq_real ((2 : ℝ) • D + E) G,
    inner_add_left, real_inner_smul_left]
  have h1 := norm_add_sq_real E G
  have h2 := sq_nonneg ‖E + G‖
  linarith only [h1, h2]

end Excess

/-! ## Section 4. The sums over all cubes -/

section Sums

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- The size of a fluctuation with values in the quaternions (`stepSize`). -/
def vecSize (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) : ℝ :=
  stepSize L (fun e ↦ coords (w e)) fun p ↦ coords (ζ p)

/-- The flat form of a fluctuation with values in the quaternions (`vecForm`). -/
def flatForm (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) : ℝ :=
  vecForm L (fun e ↦ coords (w e)) fun p ↦ coords (ζ p)

theorem vecSize_eq (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) :
    vecSize L w ζ = ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖w e‖ ^ 2 +
      ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 := by
  unfold vecSize stepSize
  simp only [norm_coords]

/-- The parts of the size. -/
theorem vecSize_parts (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) :
    0 ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖w e‖ ^ 2 ∧
      0 ≤ ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 :=
  ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)⟩

theorem vecSize_nonneg (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) :
    0 ≤ vecSize L w ζ := by
  rw [vecSize_eq]
  exact add_nonneg (vecSize_parts L w ζ).1 (vecSize_parts L w ζ).2

omit [∀ μ, NeZero (Nf μ)] in
/-- The curl in coordinates. -/
theorem linPlaqCurl_coords (w : Link4D Nf → ℍ) (p : Plaquette4D Nf) (i : Fin 4) :
    linPlaqCurl (fun e ↦ coords (w e) i) p = coords (linPlaqCurl w p) i := by
  change coords (w (p.1, p.2.1.1)) i + coords (w (shiftSite4D p.1 p.2.1.1, p.2.1.2)) i -
    coords (w (shiftSite4D p.1 p.2.1.2, p.2.1.1)) i - coords (w (p.1, p.2.1.2)) i =
      coords (w (p.1, p.2.1.1) + w (shiftSite4D p.1 p.2.1.1, p.2.1.2) -
        w (shiftSite4D p.1 p.2.1.2, p.2.1.1) - w (p.1, p.2.1.2)) i
  rw [coords_sub, coords_sub, coords_add, PiLp.sub_apply, PiLp.sub_apply, PiLp.add_apply]

omit [∀ μ, NeZero (Nc μ)] in
/-- The means of the framed lines in coordinates. -/
theorem meanReal_coords (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (ℓ : Link4D Nc)
    (i : Fin 4) : meanReal L (fun e ↦ coords (w e) i) (fun p ↦ coords (ζ p) i) ℓ =
      coords (flatMean L w ζ ℓ) i := by
  unfold meanReal flatMean
  rw [coords_sum]
  refine (sum_subset (subset_univ (starts (blockWeight L) ℓ)) fun z _ hz ↦ ?_).symm.trans
    (sum_congr rfl fun z _ ↦ ?_)
  · rw [mem_starts, not_not] at hz
    rw [hz, zero_mul]
  · rw [coords_smul, PiLp.smul_apply, smul_eq_mul]
    congr 1
    unfold flatLine
    rw [coords_add, coords_add, PiLp.add_apply, PiLp.add_apply, coords_sum]
    have h1 : coords (-ζ (ℓ.1, z)) i = -coords (ζ (ℓ.1, z)) i := by
      have h2 : -ζ (ℓ.1, z) = (-1 : ℝ) • ζ (ℓ.1, z) := by rw [neg_one_smul]
      rw [h2, coords_smul, PiLp.smul_apply, smul_eq_mul, neg_one_mul]
    rw [h1]
    unfold lineReal
    ring

/-- **THE FLAT FORM OF A FRAMED STEP** as the squares of the curls, of the flat means and of the
    excesses of the cubes. -/
theorem flatForm_eq (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) :
    flatForm L w ζ = ∑ p : Plaquette4D Nf, ‖linPlaqCurl w p‖ ^ 2 +
      ∑ ℓ : Link4D Nc, ‖flatMean L w ζ ℓ‖ ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ y : Site4D Nc, cubeExcess L w ζ y := by
  unfold flatForm vecForm stepForm
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  · congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [← sum_sq_coords]
      exact sum_congr rfl fun i _ ↦ by rw [linPlaqCurl_coords]
    · rw [sum_comm]
      refine sum_congr rfl fun ℓ _ ↦ ?_
      rw [← sum_sq_coords]
      exact sum_congr rfl fun i _ ↦ by rw [meanReal_coords]
  · rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    unfold cubeExcess
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul]

/-- The parts of the flat form are not negative. -/
theorem flatForm_parts (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) :
    0 ≤ ∑ p : Plaquette4D Nf, ‖linPlaqCurl w p‖ ^ 2 ∧
      0 ≤ ∑ ℓ : Link4D Nc, ‖flatMean L w ζ ℓ‖ ^ 2 ∧
        0 ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ y : Site4D Nc, cubeExcess L w ζ y :=
  ⟨sum_nonneg fun _ _ ↦ sq_nonneg _, sum_nonneg fun _ _ ↦ sq_nonneg _,
    mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ cubeExcess_nonneg L w ζ y)⟩

/-- The size of one cube by its links, its frames and its excess. -/
theorem cubeSize_le_parts (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (y : Site4D Nc) :
    cubeSize L w ζ y ≤ 290 * ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 + 2 * frameSq L ζ y +
      145 * cubeExcess L w ζ y := by
  have L0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 := sqrt_sum_sites_pow_four_le (k := cubeBox L) (n := (L : ℝ)) L0 (fun μ ↦ by
    change (L : ℝ) ≤ ((3 * L : ℕ) : ℝ)
    exact Nat.cast_le.mpr (by omega)) (boxFr L y ζ)
  have h2 : ∑ a ∈ sites (cubeBox L), ‖boxFr L y ζ a‖ ^ 2 = ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 :=
    sum_places_eq hL hNf h4 y fun z ↦ ‖ζ (y, z)‖ ^ 2
  have h3 : ∑ μ, ∑ a ∈ links (cubeBox L) μ, ‖boxFr L y ζ (up a μ) - boxFr L y ζ a‖ ^ 2 ≤
      2 * linkSq (cubeBox L) (flatDiff (boxExp L y w) (boxFr L y ζ)) +
        2 * linkSq (cubeBox L) (boxExp L y w) :=
    incSum_le_of_flat (k := cubeBox L) (boxExp L y w) (boxFr L y ζ)
  rw [linkSq_box hL hNf h4, linkSq_flat_box hL hNf h4] at h3
  have h5 := sum_torusDiff_le (L := L) w ζ y
  rw [h2] at h1
  have h6 : (∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2) / (L : ℝ) ^ 2 = frameSq L ζ y := by
    unfold frameSq
    rw [div_eq_inv_mul]
  rw [h6] at h1
  have h7 : cubeSize L w ζ y = ∑ e ∈ cubeLinks L y, ‖w e‖ ^ 2 +
      √(∑ a ∈ sites (cubeBox L), ‖boxFr L y ζ a‖ ^ 4) +
        ∑ e ∈ cubeLinks L y, ‖torusDiff w ζ y e‖ ^ 2 := by
    unfold cubeSize flatSize
    rw [linkSq_box hL hNf h4, linkSq_flat_box hL hNf h4]
    rfl
  rw [h7]
  linarith only [h1, h3, h5]

/-- The links in all cubes. -/
theorem sum_cubes_links_le (L : ℕ) {F : Link4D Nf → ℝ} (F0 : ∀ e, 0 ≤ F e) :
    ∑ y : Site4D Nc, ∑ e ∈ cubeLinks L y, F e ≤ 81 * ∑ e, F e := by
  classical
  have h1 : ∑ y : Site4D Nc, ∑ e ∈ cubeLinks L y, F e =
      ∑ e : Link4D Nf, ∑ _y ∈ univ.filter (fun y : Site4D Nc ↦ e ∈ cubeLinks L y), F e :=
    sum_comm' fun y e ↦ by simp only [mem_univ, mem_filter, true_and, and_true]
  rw [h1, mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (F0 e)
  exact_mod_cast card_cubeLinks_le (Nf := Nf) (Nc := Nc) L e

/-- **THE SIZES OF ALL CUBES** over the square of the side are paid by the size of the fluctuation
    and by its flat form. -/
theorem sum_cubeSize_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ y : Site4D Nc, cubeSize L w ζ y ≤
        23490 * vecSize L w ζ + 145 * flatForm L w ζ ∧
      ((L : ℝ) ^ 2)⁻¹ * ∑ y : Site4D Nc, frameSq L ζ y ≤ vecSize L w ζ := by
  have i0 : 0 ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
  have h1 := sum_le_sum fun y (_ : y ∈ (univ : Finset (Site4D Nc))) ↦
    cubeSize_le_parts hL hNf h4 w ζ y
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h1
  have h2 := sum_cubes_links_le (Nc := Nc) L (F := fun e ↦ ‖w e‖ ^ 2) fun _ ↦ sq_nonneg _
  have h3 : ((L : ℝ) ^ 2)⁻¹ * ∑ y : Site4D Nc, frameSq L ζ y =
      ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 := by
    unfold frameSq
    rw [← mul_sum, ← mul_assoc, ← mul_inv, ← pow_add]
  obtain ⟨p1, p2⟩ := vecSize_parts L w ζ
  obtain ⟨q1, q2, q3⟩ := flatForm_parts L w ζ
  have h5 := vecSize_eq L w ζ
  have h6 := flatForm_eq L w ζ
  have h7 := mul_le_mul_of_nonneg_left h1 i0
  have h8 := mul_le_mul_of_nonneg_left h2 i0
  constructor
  · linarith only [h7, h8, h3, h5, h6, p1, p2, q1, q2]
  · linarith only [h3, h5, p1]

end Sums

/-! ## Section 5. The sums over all coarse links -/

section Lines

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nc μ)] in
/-- The starts of a coarse link lie in the block of its first end. -/
theorem coarse_start {ℓ : Link4D Nc} {z : Site4D Nf} (hz : z ∈ starts (blockWeight L) ℓ) :
    (coarseOf L z : Site4D Nc) = ℓ.1 := by
  rw [mem_starts] at hz
  by_contra h
  refine hz ?_
  unfold blockWeight
  exact ite_eq_right h

omit [∀ μ, NeZero (Nf μ)] in
/-- The last site of a line lies in the block of the second end of the coarse link. -/
theorem coarse_line_end (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (z : Site4D Nf) (ν : Fin 4) :
    (coarseOf L (along z ν L) : Site4D Nc) = shiftSite4D (coarseOf L z) ν := by
  have : ∀ μ, NeZero (Nf μ) := fun μ ↦
    ⟨by rw [hNf μ]; exact (Nat.mul_pos hL (NeZero.pos (Nc μ))).ne'⟩
  obtain ⟨y, hy⟩ : ∃ y : Site4D Nc, y = coarseOf L z := ⟨_, rfl⟩
  rw [← hy]
  obtain ⟨a, ha, h2⟩ := exists_place_of_block hL hNf hy.symm
  have h6 : (coarseOf L (pt (blockBase L y : Site4D Nf) (Function.update a ν (a ν + L))) :
      Site4D Nc) = pt y fun μ ↦ Function.update a ν (a ν + L) μ / L :=
    funext fun μ ↦ coarseOf_pt hL hNf y _ μ
  have h7 : (fun μ ↦ Function.update a ν (a ν + L) μ / L) =
      Function.update (fun _ ↦ 0) ν (0 + 1) := funext fun μ ↦ by
    by_cases hμ : μ = ν
    · subst hμ
      rw [Function.update_self, Function.update_self, Nat.add_div_right _ hL,
        Nat.div_eq_of_lt (ha μ)]
    · rw [Function.update_of_ne hμ, Function.update_of_ne hμ, Nat.div_eq_of_lt (ha μ)]
  have h8 : pt y (fun _ ↦ 0) = y := funext fun μ ↦ by
    change y μ + ((0 : ℕ) : ZMod (Nc μ)) = y μ
    rw [Nat.cast_zero, add_zero]
  rw [h2, along_pt, h6, h7, ← shift_pt y (fun _ ↦ 0) ν, h8]

/-- A sum over the starts of the coarse links of one axis is a sum over all fine sites. -/
theorem sum_starts_le (ν : Fin 4) {F : Site4D Nc → Site4D Nf → ℝ} (F0 : ∀ y z, 0 ≤ F y z) :
    ∑ y : Site4D Nc, ∑ z ∈ starts (blockWeight L) (y, ν), F y z ≤
      ∑ z : Site4D Nf, F (coarseOf L z) z := by
  classical
  have h1 : ∑ y : Site4D Nc, ∑ z ∈ starts (blockWeight L) (y, ν), F y z ≤
      ∑ y : Site4D Nc, ∑ z : Site4D Nf, if (coarseOf L z : Site4D Nc) = y then F y z else 0 := by
    refine sum_le_sum fun y _ ↦ ?_
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun z _ _ ↦ F0 y z
    exact mem_filter.mpr ⟨mem_univ z, coarse_start hz⟩
  refine h1.trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_ite_eq]
  exact ite_eq_left (mem_univ _)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The square of the length of a framed line by its two frames and its links. -/
theorem sq_lineLen_le (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (ℓ : Link4D Nc)
    (z : Site4D Nf) : lineLen L w ζ ℓ z ^ 2 ≤ 3 * ‖ζ (ℓ.1, z)‖ ^ 2 +
      3 * (L * ∑ i ∈ range L, ‖w (along z ℓ.2 i, ℓ.2)‖ ^ 2) +
        3 * ‖ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖ ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun i ↦ ‖w (along z ℓ.2 i, ℓ.2)‖)
  rw [card_range] at h1
  unfold lineLen
  generalize ‖ζ (ℓ.1, z)‖ = a at h1 ⊢
  generalize ‖ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖ = c at h1 ⊢
  generalize ∑ i ∈ range L, ‖w (along z ℓ.2 i, ℓ.2)‖ = b at h1 ⊢
  linarith only [h1, sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- **THE SIZES OF ALL COARSE LINKS** are paid by the size of the fluctuation. -/
theorem sum_lineSize_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (w : Link4D Nf → ℍ)
    (ζ : Site4D Nc × Site4D Nf → ℍ) : ∑ ℓ : Link4D Nc, lineSize L w ζ ℓ ≤ 24 * vecSize L w ζ := by
  have L0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((L : ℝ) ^ 4)⁻¹ := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by
    rw [hq]
    positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 := ⟨_, rfl⟩
  have near : ∀ z : Site4D Nf, z ∈ nearSites L (coarseOf L z : Site4D Nc) := fun z ↦
    mem_nearSites.mpr (near_own z)
  have own : ∑ z : Site4D Nf, ‖ζ (coarseOf L z, z)‖ ^ 2 ≤ Z := by
    have a1 : ∑ z : Site4D Nf, ‖ζ (coarseOf L z, z)‖ ^ 2 =
        ∑ y : Site4D Nc, ∑ z ∈ univ.filter (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y),
          ‖ζ (y, z)‖ ^ 2 := by
      rw [← sum_fiberwise_of_maps_to (g := fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc))
        (t := univ) fun z _ ↦ mem_univ _]
      refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z hz ↦ ?_
      rw [(mem_filter.mp hz).2]
    rw [a1, hZ]
    refine sum_le_sum fun y _ ↦ sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
      sq_nonneg _
    have b1 := near z
    rwa [(mem_filter.mp hz).2] at b1
  -- one axis
  have axis : ∀ ν : Fin 4, ∑ y : Site4D Nc, lineSize L w ζ (y, ν) ≤
      6 * (q * Z) + 3 * (q * ((L : ℝ) * (L * ∑ z : Site4D Nf, ‖w (z, ν)‖ ^ 2))) := by
    intro ν
    have a1 : ∀ y : Site4D Nc, lineSize L w ζ (y, ν) ≤ ∑ z ∈ starts (blockWeight L) (y, ν),
        q * (3 * ‖ζ (y, z)‖ ^ 2 + 3 * (L * ∑ i ∈ range L, ‖w (along z ν i, ν)‖ ^ 2) +
          3 * ‖ζ (shiftSite4D y ν, along z ν L)‖ ^ 2) := by
      intro y
      refine sum_le_sum fun z hz ↦ ?_
      have b1 : blockWeight L ((y, ν) : Link4D Nc) z = q := by
        unfold blockWeight
        rw [hq]
        exact ite_eq_left (coarse_start hz)
      rw [b1]
      exact mul_le_mul_of_nonneg_left (sq_lineLen_le w ζ (y, ν) z) q0
    have a2 := sum_starts_le (L := L) (Nc := Nc) (Nf := Nf) ν (F := fun y z ↦
      q * (3 * ‖ζ (y, z)‖ ^ 2 + 3 * (L * ∑ i ∈ range L, ‖w (along z ν i, ν)‖ ^ 2) +
        3 * ‖ζ (shiftSite4D y ν, along z ν L)‖ ^ 2)) fun y z ↦ by positivity
    refine (sum_le_sum fun y _ ↦ a1 y).trans (a2.trans ?_)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    have a3 : ∑ z : Site4D Nf, ‖ζ (shiftSite4D (coarseOf L z) ν, along z ν L)‖ ^ 2 ≤ Z := by
      have b1 : ∑ z : Site4D Nf, ‖ζ (shiftSite4D (coarseOf L z) ν, along z ν L)‖ ^ 2 =
          ∑ z : Site4D Nf, ‖ζ (coarseOf L z, z)‖ ^ 2 := by
        have b2 : Function.Bijective fun z : Site4D Nf ↦ along z ν L :=
          Finite.injective_iff_bijective.mp (along_injective ν L)
        rw [← b2.sum_comp fun z ↦ ‖ζ (coarseOf L z, z)‖ ^ 2]
        exact sum_congr rfl fun z _ ↦ by rw [coarse_line_end hL hNf]
      rw [b1]
      exact own
    have a4 : ∑ z : Site4D Nf, ∑ i ∈ range L, ‖w (along z ν i, ν)‖ ^ 2 =
        L * ∑ z : Site4D Nf, ‖w (z, ν)‖ ^ 2 := by
      rw [sum_comm]
      have b1 : ∀ i ∈ range L, ∑ z : Site4D Nf, ‖w (along z ν i, ν)‖ ^ 2 =
          ∑ z : Site4D Nf, ‖w (z, ν)‖ ^ 2 := fun i _ ↦
        (Finite.injective_iff_bijective.mp (along_injective ν i)).sum_comp fun z ↦
          ‖w (z, ν)‖ ^ 2
      rw [sum_congr rfl b1, sum_const, card_range, nsmul_eq_mul]
    rw [a4]
    have a5 := mul_le_mul_of_nonneg_left own q0
    have a6 := mul_le_mul_of_nonneg_left a3 q0
    linarith only [a5, a6]
  have h1 : ∑ ℓ : Link4D Nc, lineSize L w ζ ℓ = ∑ ν, ∑ y : Site4D Nc, lineSize L w ζ (y, ν) :=
    Fintype.sum_prod_type_right _
  have h2 : ∑ e : Link4D Nf, ‖w e‖ ^ 2 = ∑ ν, ∑ z : Site4D Nf, ‖w (z, ν)‖ ^ 2 :=
    Fintype.sum_prod_type_right _
  rw [h1]
  refine (sum_le_sum fun ν _ ↦ axis ν).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum, ← h2, vecSize_eq, ← hZ, ← hq]
  have h3 : q * ((L : ℝ) * (L * ∑ e : Link4D Nf, ‖w e‖ ^ 2)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ e : Link4D Nf, ‖w e‖ ^ 2 := by
    have b1 : (L : ℝ) ^ 4 = L ^ 2 * L ^ 2 := by ring
    have b2 : ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_pos L0 2).ne'
    calc q * ((L : ℝ) * (L * ∑ e : Link4D Nf, ‖w e‖ ^ 2)) =
          ((L : ℝ) ^ 2)⁻¹ * (((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2) * ∑ e : Link4D Nf, ‖w e‖ ^ 2 := by
            rw [hq, b1, mul_inv]
            ring
      _ = ((L : ℝ) ^ 2)⁻¹ * ∑ e : Link4D Nf, ‖w e‖ ^ 2 := by rw [b2, mul_one]
  rw [h3]
  have p1 := (vecSize_parts L w ζ).1
  push_cast
  linarith only [p1]

/-- A field on the links alone in the size of the lines. -/
theorem sum_lineSize_links_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (g : Link4D Nf → ℍ) :
    ∑ ℓ : Link4D Nc, lineSize L g (fun _ ↦ 0) ℓ ≤ 24 * (((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖g e‖ ^ 2) := by
  have h1 := sum_lineSize_le hL hNf g fun _ : Site4D Nc × Site4D Nf ↦ (0 : ℍ)
  rw [vecSize_eq] at h1
  have h2 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y,
      ‖(fun _ : Site4D Nc × Site4D Nf ↦ (0 : ℍ)) (y, z)‖ ^ 2 = 0 := by
    refine sum_eq_zero fun y _ ↦ sum_eq_zero fun z _ ↦ ?_
    change ‖(0 : ℍ)‖ ^ 2 = 0
    rw [norm_zero, zero_pow two_ne_zero]
  rwa [h2, mul_zero, add_zero] at h1

end Lines

end

end Aperanton.TheSizesOfTheCubesAndOfTheLinesOfABlockStepArePaidByItsFlatForm4D
