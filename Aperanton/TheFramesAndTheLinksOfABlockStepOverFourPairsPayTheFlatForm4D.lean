/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSizesOfTheCubesAndOfTheLinesOfABlockStepArePaidByItsFlatForm4D
/-!
# The frames and the links of a block step over four pairs pay the flat form

Namespace `Aperanton.TheFramesAndTheLinksOfABlockStepOverFourPairsPayTheFlatForm4D`.

## What it binds

One framed block step of the side `L` in SU(2) on the four-dimensional torus. A reference pair `P`,
`ρ` of a field and frames is small in the cubes that are read, and four pairs `U k`, `r k` run round
it: their links and frames are letters `quat (U k e) * star (quat (P e))` whose exponents `w k e`,
`ζ k p` are the four points of parallelograms and at most `b` long (`FourPairs`). At every coarse
site there is a scale at which the two combinations of the exponents (`wide`, `thin`) are multiples
of one common fluctuation `u`, `η`: the wide one nearly twice the fluctuation, the thin one a small
and slowly varying multiple, up to further fields (`AtScale`, `SlowParts`).

## What it proves

1. `cubeSize_far_le`, `cubeSize_near_multiple_le`: the size of a slowly varying multiple with a
   further field in one cube.
2. `cube_cross_ge`: THE FRAMES OF ONE COARSE SITE. The alternating sum over the four pairs of the
   energy of the frames above the least one is at least the excess of the fluctuation in the flat
   form, up to a small multiple of its size in the cube.
3. `sq_flatMean_le`, `lineSize_multiple_le`, `link_cross_ge`: THE NOISE OF ONE COARSE LINK. The
   alternating sum is at least `3 / 16` times the square of the flat mean of the fluctuation, up to
   a small multiple of its size at the link.
4. `frames_cross_ge`, `noises_cross_ge`: THE SUMS OVER ALL COARSE SITES AND ALL COARSE LINKS, with
   the errors as a small multiple of the size of the fluctuation and of its flat form.

## The proof

The estimate of one cube (set 1222to) holds for every imaginary function that is compared with the
frames. It is used with the frames of the wide combination less those of the fluctuation and a
function that is almost the least one for the fluctuation, so the left side is the excess of twice
the fluctuation and a small field, which is at least twice the excess of the fluctuation (set
1222tz). The estimate of one coarse link (set 1222ts) gives the flat mean of the wide combination,
which is twice that of the fluctuation up to the small multiple. The sums of the sizes are those of
set 1222tz.

## The row

In the inequality between four values of the effective weight of a level the terms of the coarse
sites and of the coarse links are positive in the difference of the two given points times the
weight of the parts. With the curls of the action they make the flat form of a framed step, whose
coercivity pays for the errors.

## The constants at the values the hypotheses force

The errors carry `10 ^ 8 (S + θ ^ 2) (23491 size + 145 form)`, and the size is at most `4 * 10 ^ 13`
times the form: with `S` and `θ ^ 2` of the size `10 ^ (-27)` they are a small part of the form.
Both numbers are powers of the closeness of a clean pair and of the slope of the parts. The third
powers stand with a power of the side times `b ^ 3`, which for `b = κ ^ (-1/2) L ^ C` and a
sharpness of at most `κ` is `κ ^ (-1/2)` times a power of the side.

## The controls

For four equal pairs the fluctuation and both sides without the errors are zero. The forged claim
leaves out that the weights of the lines are not negative numbers with the sum one: without the
condition on the fine sides a coarse link has another number of starts.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`FourPairs`; `AtScale`; `SlowParts`; `cubeSize_far_le`; `cubeSize_near_multiple_le`; `cube_numbers`;
`cube_cross_ge`; `sq_flatMean_le`; `lineSize_multiple_le`; `link_cross_ge`; `cubeCells`;
`cubeFrames`; `lineCells`; `lineFrames`; `cubeThird`; `lineThird`; `frames_cross_ge`;
`noises_cross_ge`.

## The domain of the statements

SU(2); fine tori of `L` times the sides of a coarse torus with at least four sites a side; every set
of coarse sites and of coarse links; references with sizes of at most `S ^ 2` in the cubes that are
read, `S` at most `1 / 130000`; letters with a constant `c`.
-/

set_option autoImplicit false

namespace Aperanton.TheFramesAndTheLinksOfABlockStepOverFourPairsPayTheFlatForm4D



noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_zero)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (cubeLinks blockWeight blockWeight_nonneg)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (noise
  stepMean cornerEnergy)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (leastCorner)
open Aperanton.LinkFieldsOnABox4D
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame LeastFrame turn size energy
  star_mul_of_unit)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum
open Aperanton.ExistenceOfLeastFramesOnABox4D (exists_leastFrame leastFrame_spec)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBox
  cubeBase boxField boxFrame unitLinks_boxField unitFrame_boxFrame near_place mem_cubeLinks
  cornerEnergy_box shift_place)
open Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D (nearSites
  cubeReal leastReal)
open Aperanton.TheScaleInvariantNormOfAFramedBlockStepIsBelowItsLinearForm4D (mem_nearSites)
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D (starts)
open Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
  (sum_starts_weight)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D (cross)
open Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D (Letter wide
  thin)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (card_cubeLinks_le_side)
open Aperanton.TheLeastFramesOfACubeAndTheirNormaliserChangeByAPowerOfTheSide4D (leastCorner_eq
  card_sites_le)
open Aperanton.TheFramesOfOneCubeOverTheFourPointsOfAParallelogram4D
open Aperanton.TheNoiseOfACoarseLinkOverTheFourPointsOfAParallelogram4D (flatLine flatMean lineLen
  lineSize lineSize_nonneg lineLen_nonneg sq_mean_le lineDev link_noise_ge)
open Aperanton.TheSizesOfTheCubesAndOfTheLinesOfABlockStepArePaidByItsFlatForm4D

/-! ## Section 1. Four pairs round a reference pair and their combinations at a scale -/

section Pairs

variable {Nf Nc : Fin 4 → ℕ}

/-- **FOUR PAIRS OF A FIELD AND FRAMES ROUND A REFERENCE PAIR**, on a set `A` of links and a set `B`
    of frames: the exponents `w k` of the links and `ζ k` of the frames run over the four points of
    parallelograms, and they are at most `b` long. -/
structure FourPairs (c b : ℝ) (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (U : Fin 4 → Link4D Nf → SU2Group) (r : Fin 4 → Site4D Nc × Site4D Nf → SU2Group)
    (w : Fin 4 → Link4D Nf → ℍ) (ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ)
    (A : Set (Link4D Nf)) (B : Set (Site4D Nc × Site4D Nf)) : Prop where
  /-- The links are letters beside those of the reference. -/
  links : ∀ k, ∀ e ∈ A, Letter c (w k e) (quat (U k e) * star (quat (P e)))
  /-- The frames are letters beside those of the reference. -/
  frames : ∀ k, ∀ p ∈ B, Letter c (ζ k p) (quat (r k p) * star (quat (ρ p)))
  /-- The exponents of the links are the points of parallelograms. -/
  links_cross : ∀ e ∈ A, (cross fun k ↦ w k e) = 0
  /-- The exponents of the frames are the points of parallelograms. -/
  frames_cross : ∀ p ∈ B, (cross fun k ↦ ζ k p) = 0
  /-- The size of the exponents of the links. -/
  links_le : ∀ k, ∀ e ∈ A, ‖w k e‖ ≤ b
  /-- The size of the exponents of the frames. -/
  frames_le : ∀ k, ∀ p ∈ B, ‖ζ k p‖ ≤ b

/-- **THE TWO COMBINATIONS OF FOUR PAIRS AT ONE SCALE** are multiples of one fluctuation `u`, `η`
    up to further fields: the wide one nearly twice the fluctuation, the thin one a small and
    slowly varying multiple. The further fields are at most `g` long on the links and `h₀` on the
    frames. -/
structure AtScale (L : ℕ) (l θ h₀ : ℝ) (w : Fin 4 → Link4D Nf → ℍ)
    (ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ) (u : Link4D Nf → ℍ) (η : Site4D Nc × Site4D Nf → ℍ)
    (κ₁ κ₂ : Site4D Nf → ℝ) (g g₁ g₂ : Link4D Nf → ℍ) (h₁ h₂ : Site4D Nc × Site4D Nf → ℍ)
    (A : Set (Link4D Nf)) (B : Set (Site4D Nc × Site4D Nf)) : Prop where
  /-- The wide combination of the links. -/
  wide_links : ∀ e ∈ A, wide l (fun k ↦ w k e) = (2 + κ₁ e.1) • u e + g₁ e
  /-- The wide combination of the frames. -/
  wide_frames : ∀ p ∈ B, wide l (fun k ↦ ζ k p) = (2 + κ₁ p.2) • η p + h₁ p
  /-- The thin combination of the links. -/
  thin_links : ∀ e ∈ A, thin l (fun k ↦ w k e) = κ₂ e.1 • u e + g₂ e
  /-- The thin combination of the frames. -/
  thin_frames : ∀ p ∈ B, thin l (fun k ↦ ζ k p) = κ₂ p.2 • η p + h₂ p
  /-- The multiples are small at the sites of the frames. -/
  small : ∀ p ∈ B, |κ₁ p.2| ≤ θ ∧ |κ₂ p.2| ≤ θ
  /-- The multiples are small at the first sites of the links. -/
  small_links : ∀ e ∈ A, |κ₁ e.1| ≤ θ ∧ |κ₂ e.1| ≤ θ
  /-- The multiples vary slowly. -/
  slope : ∀ e ∈ A, |κ₁ (shiftSite4D e.1 e.2) - κ₁ e.1| ≤ θ / L ∧
    |κ₂ (shiftSite4D e.1 e.2) - κ₂ e.1| ≤ θ / L
  /-- The further fields on the links. -/
  links_far : ∀ e ∈ A, ‖g₁ e‖ ≤ ‖g e‖ ∧ ‖g₂ e‖ ≤ ‖g e‖
  /-- The further fields on the frames. -/
  frames_far : ∀ p ∈ B, ‖h₁ p‖ ≤ h₀ ∧ ‖h₂ p‖ ≤ h₀
  /-- The fluctuation is imaginary at the links. -/
  links_re : ∀ e ∈ A, (u e).re = 0
  /-- The fluctuation is imaginary at the frames. -/
  frames_re : ∀ p ∈ B, (η p).re = 0

/-- **FOUR PAIRS WHOSE PARTS ARE SLOW**: at some scale their two combinations are multiples of the
    fluctuation (`AtScale`). -/
def SlowParts (L : ℕ) (θ h₀ : ℝ) (w : Fin 4 → Link4D Nf → ℍ)
    (ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ) (u : Link4D Nf → ℍ) (η : Site4D Nc × Site4D Nf → ℍ)
    (g : Link4D Nf → ℍ) (A : Set (Link4D Nf)) (B : Set (Site4D Nc × Site4D Nf)) : Prop :=
  ∃ l κ₁ κ₂ g₁ g₂ h₁ h₂, 0 < l ∧ AtScale L l θ h₀ w ζ u η κ₁ κ₂ g g₁ g₂ h₁ h₂ A B

end Pairs

/-! ## Section 2. The excess of the frames of one coarse site over the four pairs -/

section Cube

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ} {c b l θ h₀ S : ℝ}
  {P : Link4D Nf → SU2Group} {ρ : Site4D Nc × Site4D Nf → SU2Group}
  {U : Fin 4 → Link4D Nf → SU2Group} {r : Fin 4 → Site4D Nc × Site4D Nf → SU2Group}
  {w : Fin 4 → Link4D Nf → ℍ} {ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ}
  {u g g₁ g₂ : Link4D Nf → ℍ} {η h₁ h₂ : Site4D Nc × Site4D Nf → ℍ} {κ₁ κ₂ : Site4D Nf → ℝ}
  {A : Set (Link4D Nf)} {B : Set (Site4D Nc × Site4D Nf)} {y : Site4D Nc}

/-- The size of a further field in one cube by its bounds. -/
theorem cubeSize_far_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hg : ∀ e ∈ cubeLinks L y, ‖g₁ e‖ ≤ ‖g e‖) (hh : ∀ z ∈ nearSites L y, ‖h₁ (y, z)‖ ≤ h₀) :
    cubeSize L g₁ h₁ y ≤ 4 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 2025 * ((L : ℝ) ^ 4 * h₀ ^ 2) := by
  have ends : ∀ e ∈ (cubeLinks L y : Finset (Link4D Nf)),
      e.1 ∈ nearSites L y ∧ shiftSite4D e.1 e.2 ∈ nearSites L y := fun e he ↦ by
    classical
    have h1 := (mem_filter.mp he).2
    exact ⟨mem_nearSites.mpr h1.1, mem_nearSites.mpr h1.2⟩
  have near : (#(nearSites L y : Finset (Site4D Nf)) : ℝ) ≤ ((3 * L : ℕ) : ℝ) ^ 4 := by
    have a1 := sum_places_eq hL hNf h4 y fun _ : Site4D Nf ↦ (1 : ℝ)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at a1
    rw [← a1]
    exact card_sites_le fun _ ↦ le_rfl
  have links : (#(cubeLinks L y : Finset (Link4D Nf)) : ℝ) ≤ 4 * ((3 * L : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast card_cubeLinks_le_side hL hNf h4 y
  have sq1 : ∀ e ∈ cubeLinks L y, ‖g₁ e‖ ^ 2 ≤ ‖g e‖ ^ 2 := fun e he ↦
    pow_le_pow_left₀ (norm_nonneg _) (hg e he) 2
  have sq2 : ∀ z ∈ nearSites L y, ‖h₁ (y, z)‖ ^ 2 ≤ h₀ ^ 2 := fun z hz ↦
    pow_le_pow_left₀ (norm_nonneg _) (hh z hz) 2
  have part1 := sum_le_sum sq1
  have part2 : √(∑ z ∈ nearSites L y, ‖h₁ (y, z)‖ ^ 4) ≤ 9 * ((L : ℝ) ^ 4 * h₀ ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have a1 : ∑ z ∈ nearSites L y, ‖h₁ (y, z)‖ ^ 4 ≤
        #(nearSites L y : Finset (Site4D Nf)) * h₀ ^ 4 := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun z hz ↦ ?_
      have b1 := pow_le_pow_left₀ (sq_nonneg _) (sq2 z hz) 2
      rwa [← pow_mul, ← pow_mul] at b1
    have a2 := mul_le_mul_of_nonneg_right near (by positivity : (0 : ℝ) ≤ h₀ ^ 4)
    have a3 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.mpr hL)
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 81 * L ^ 4 * h₀ ^ 4)
    push_cast at a2
    linarith only [a1, a2, a4]
  have part3 : ∑ e ∈ cubeLinks L y, ‖torusDiff g₁ h₁ y e‖ ^ 2 ≤
      3 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 1944 * ((L : ℝ) ^ 4 * h₀ ^ 2) := by
    have a1 : ∀ e ∈ cubeLinks L y, ‖torusDiff g₁ h₁ y e‖ ^ 2 ≤ 3 * ‖g e‖ ^ 2 + 6 * h₀ ^ 2 := by
      intro e he
      have b1 : ‖torusDiff g₁ h₁ y e‖ ≤ ‖g₁ e‖ + ‖h₁ (y, shiftSite4D e.1 e.2)‖ + ‖h₁ (y, e.1)‖ := by
        unfold torusDiff
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have b2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
      have b3 := sq1 e he
      have b4 := sq2 _ (ends e he).1
      have b5 := sq2 _ (ends e he).2
      generalize ‖g₁ e‖ = p at b2 b3
      generalize ‖h₁ (y, shiftSite4D e.1 e.2)‖ = q at b2 b5
      generalize ‖h₁ (y, e.1)‖ = s at b2 b4
      linarith only [b2, b3, b4, b5, sq_nonneg (p - q), sq_nonneg (p - s), sq_nonneg (q - s)]
    have a2 := sum_le_sum a1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at a2
    have a3 := mul_le_mul_of_nonneg_right links (by positivity : (0 : ℝ) ≤ 6 * h₀ ^ 2)
    push_cast at a3
    linarith only [a2, a3]
  rw [cubeSize_eq hL hNf h4]
  have h0 : 0 ≤ (L : ℝ) ^ 4 * h₀ ^ 2 := by positivity
  linarith only [part1, part2, part3, h0]

/-- The size of a slowly varying multiple of a fluctuation with a further field, in one cube. -/
theorem cubeSize_near_multiple_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {w' : Link4D Nf → ℍ} {ζ' : Site4D Nc × Site4D Nf → ℍ} {κ : Site4D Nf → ℝ} {t : ℝ}
    (hw : ∀ e ∈ cubeLinks L y, w' e = κ e.1 • u e + g₁ e)
    (hζ : ∀ z ∈ nearSites L y, ζ' (y, z) = κ z • η (y, z) + h₁ (y, z))
    (hκ : ∀ z ∈ nearSites L y, |κ z| ≤ t)
    (hκ' : ∀ e ∈ cubeLinks L y, |κ (shiftSite4D e.1 e.2) - κ e.1| ≤ t / L)
    (hg : ∀ e ∈ cubeLinks L y, ‖g₁ e‖ ≤ ‖g e‖) (hh : ∀ z ∈ nearSites L y, ‖h₁ (y, z)‖ ≤ h₀) :
    cubeSize L w' ζ' y ≤ 9 * t ^ 2 * cubeSize L u η y + 36 * t ^ 2 * frameSq L η y +
      (12 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 6075 * ((L : ℝ) ^ 4 * h₀ ^ 2)) := by
  have a1 := cubeSize_add_le hL hNf h4 (w := w') (w₁ := fun e ↦ κ e.1 • u e) (w₂ := g₁)
    (ζ := ζ') (ζ₁ := fun p ↦ κ p.2 • η p) (ζ₂ := h₁) hw hζ
  have a2 := cubeSize_multiple_le hL hNf h4 (w := u) (w' := fun e ↦ κ e.1 • u e) (g := fun _ ↦ 0)
    (ζ := η) (ζ' := fun p ↦ κ p.2 • η p) (κ := κ) (fun e _ ↦ (add_zero _).symm) (fun _ _ ↦ rfl)
    hκ hκ'
  have a3 : ∑ e ∈ cubeLinks L y, ‖(fun _ : Link4D Nf ↦ (0 : ℍ)) e‖ ^ 2 = 0 :=
    sum_eq_zero fun e _ ↦ by
      change ‖(0 : ℍ)‖ ^ 2 = 0
      rw [norm_zero, zero_pow two_ne_zero]
  rw [a3] at a2
  have a4 := cubeSize_far_le hL hNf h4 hg hh
  linarith only [a1, a2, a4]

/-- The numbers of the errors of one cube. -/
theorem cube_numbers {cs fs G X Y Z : ℝ} (S0 : 0 ≤ S) (S1 : S ≤ 1 / 130000)
    (c0 : 0 ≤ cs) (f0 : 0 ≤ fs) (G0 : 0 ≤ G) (hX : X ≤ 81 * cs + 324 * fs + G)
    (hY : Y ≤ 9 * θ ^ 2 * cs + 36 * θ ^ 2 * fs + G)
    (hZ : Z ≤ 9 * θ ^ 2 * cs + 36 * θ ^ 2 * fs + G) :
    260015 * S * X + 2 * Z + 1 / 2 * Y ≤
      100000000 * ((S + θ ^ 2) * (cs + fs)) + 23 / 5 * G := by
  have h1 := mul_le_mul_of_nonneg_left hX S0
  have h2 := mul_le_mul_of_nonneg_right S1 G0
  have h3 := mul_nonneg S0 c0
  have h4 := mul_nonneg S0 f0
  have h5 := mul_nonneg (sq_nonneg θ) c0
  have h6 := mul_nonneg (sq_nonneg θ) f0
  linarith only [h1, h2, h3, h4, h5, h6, hY, hZ, G0]

/-- **THE EXCESS OF THE FRAMES OF A COARSE SITE OVER FOUR PAIRS.** The four pairs run round a
    reference that is small in its cube, and at the scale `l` their wide combination is nearly
    twice the fluctuation `u`, `η`. Then the alternating sum of the energies of the frames above
    the least ones is at least the excess of `u`, `η` in the flat form, up to a small multiple of
    the size of `u`, `η` in the cube, the further fields and the third power of the exponents. -/
theorem cube_cross_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (hc : 1 ≤ c)
    (S0 : 0 ≤ S) (S1 : S ≤ 1 / 130000) (θ1 : θ ≤ 1) (b0 : 0 ≤ b)
    (small : trialSize (3 * L) c b ≤ 1) (F : FourPairs c b P ρ U r w ζ A B)
    (H : SlowParts L θ h₀ w ζ u η g A B) (hA : ∀ e ∈ cubeLinks L y, e ∈ A)
    (hB : ∀ z ∈ nearSites L y, (y, z) ∈ B) (hS : size (cubeBox L) (boxField L y P) ≤ S ^ 2)
    (hSφ : size (cubeBox L) (turn (boxFrame L y ρ y) (boxField L y P)) ≤ S ^ 2)
    (hEP : 120 * energy (cubeBox L) (boxField L y P) ≤ S ^ 2)
    (hE : ∀ k, energy (cubeBox L) (boxField L y (U k)) ≤ 1 / 100000000) :
    cubeExcess L u η y - (100000000 * ((S + θ ^ 2) * (cubeSize L u η y + frameSq L η y)) +
        (56 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 28000 * ((L : ℝ) ^ 4 * h₀ ^ 2)) +
          64 * ((3 * L : ℕ) : ℝ) ^ 4 * ((c + 2) * (3 * trialSize (3 * L) c b) ^ 3)) ≤
      cross fun k ↦ cornerEnergy (cubeLinks L) (U k) (r k) y - leastCorner L (U k) y := by
  obtain ⟨l, κ₁, κ₂, g₁, g₂, h₁, h₂, hl, H⟩ := H
  have L0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have n0 : (0 : ℝ) < ((3 * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) hL)
  have kpos : ∀ i, 0 < cubeBox L i := fun _ ↦ Nat.mul_pos (by norm_num) hL
  have ends : ∀ e ∈ (cubeLinks L y : Finset (Link4D Nf)),
      e.1 ∈ nearSites L y ∧ shiftSite4D e.1 e.2 ∈ nearSites L y := fun e he ↦ by
      classical
      have h1 := (mem_filter.mp he).2
      exact ⟨mem_nearSites.mpr h1.1, mem_nearSites.mpr h1.2⟩
  -- the places of the cube
  have pA : ∀ μ, ∀ a ∈ links (cubeBox L) μ, ((pt (cubeBase L y) a, μ) : Link4D Nf) ∈ A :=
    fun μ a ha ↦ hA _ ((mem_cubeLinks hL hNf h4 y (mem_links.mp ha).1).mpr ha)
  have pB : ∀ a ∈ sites (cubeBox L), ((y, pt (cubeBase L y) a) : Site4D Nc × Site4D Nf) ∈ B :=
    fun a ha ↦ hB _ (mem_nearSites.mpr (near_place hL hNf y ha))
  -- the letters
  obtain ⟨W, hW⟩ : ∃ W : Fin 4 → LinkField, ∀ k μ a, W k μ a =
      quat (U k (pt (cubeBase L y) a, μ)) * star (quat (P (pt (cubeBase L y) a, μ))) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 4 → Pt → ℍ, ∀ k a, Z k a =
      quat (r k (y, pt (cubeBase L y) a)) * star (quat (ρ (y, pt (cubeBase L y) a))) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have eU : ∀ k, (fun ν x ↦ W k ν x * boxField L y P ν x) = boxField L y (U k) := fun k ↦ by
    funext μ a
    rw [hW]
    change quat _ * star (quat _) * quat _ = quat _
    rw [mul_assoc, star_mul_of_unit (norm_quat _), mul_one]
  have er : ∀ k, (fun x ↦ Z k x * boxFrame L y ρ y x) = boxFrame L y (r k) y := fun k ↦ by
    funext a
    rw [hZ]
    change quat _ * star (quat _) * quat _ = quat _
    rw [mul_assoc, star_mul_of_unit (norm_quat _), mul_one]
  -- the least frames
  obtain ⟨h, hh, hlh⟩ := exists_leastFrame (cubeBox L) (boxField L y P)
  have EP : energy (cubeBox L) (boxField L y P) ≤ 1 / 100000000 := by
    have a1 := pow_le_pow_left₀ S0 S1 2
    have a2 : ((1 : ℝ) / 130000) ^ 2 ≤ 1 / 10 ^ 10 := by norm_num
    have a3 : 120 * energy (cubeBox L) (boxField L y P) ≤ 1 / 10 ^ 10 :=
      hEP.trans (a1.trans a2)
    linarith only [a3]
  have sh := (leastFrame_spec (unitLinks_boxField L y P) kpos (fun _ _ ↦ Nat.le_succ _) EP hh
    hlh).1.trans hEP
  have hχ : ∀ k, ∃ χ, UnitFrame χ ∧ LeastFrame (cubeBox L) (turn χ (boxField L y (U k))) :=
    fun k ↦ exists_leastFrame (cubeBox L) (boxField L y (U k))
  choose χ hχ1 hχ2 using hχ
  have sχ : ∀ k, size (cubeBox L) (turn (χ k) (boxField L y (U k))) ≤ 1 / 6656 := fun k ↦ by
    have a1 := (leastFrame_spec (unitLinks_boxField L y (U k)) kpos (fun _ _ ↦ Nat.le_succ _)
      (hE k) (hχ1 k) (hχ2 k)).1
    linarith only [a1, hE k]
  -- the sizes at the scale
  have x1 : cubeSize L (wide l w) (wide l ζ) y ≤ 81 * cubeSize L u η y + 324 * frameSq L η y +
      (12 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 6075 * ((L : ℝ) ^ 4 * h₀ ^ 2)) := by
    have a1 := cubeSize_near_multiple_le hL hNf h4 (w' := wide l w) (ζ' := wide l ζ) (y := y)
      (κ := fun z ↦ 2 + κ₁ z) (t := 3) (fun e he ↦ H.wide_links e (hA e he))
      (fun z hz ↦ H.wide_frames _ (hB z hz))
      (fun z hz ↦ by
        have b1 := abs_le.mp ((H.small _ (hB z hz)).1.trans θ1)
        change |2 + κ₁ z| ≤ 3
        rw [abs_le]
        constructor
        · linarith only [b1.1]
        · linarith only [b1.2])
      (fun e he ↦ by
        rw [add_sub_add_left_eq_sub]
        refine (H.slope e (hA e he)).1.trans (div_le_div_of_nonneg_right ?_ L0.le)
        linarith only [θ1])
      (fun e he ↦ (H.links_far e (hA e he)).1) fun z hz ↦ (H.frames_far _ (hB z hz)).1
    linarith only [a1]
  have x2 : cubeSize L (thin l w) (thin l ζ) y ≤ 9 * θ ^ 2 * cubeSize L u η y +
      36 * θ ^ 2 * frameSq L η y +
        (12 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 6075 * ((L : ℝ) ^ 4 * h₀ ^ 2)) :=
    cubeSize_near_multiple_le hL hNf h4 (fun e he ↦ H.thin_links e (hA e he))
      (fun z hz ↦ H.thin_frames _ (hB z hz)) (fun z hz ↦ (H.small _ (hB z hz)).2)
      (fun e he ↦ (H.slope e (hA e he)).2) (fun e he ↦ (H.links_far e (hA e he)).2)
      fun z hz ↦ (H.frames_far _ (hB z hz)).2
  have x3 : cubeSize L (fun e ↦ wide l w e - (2 : ℝ) • u e) (fun p ↦ wide l ζ p - (2 : ℝ) • η p) y ≤
      9 * θ ^ 2 * cubeSize L u η y + 36 * θ ^ 2 * frameSq L η y +
        (12 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 6075 * ((L : ℝ) ^ 4 * h₀ ^ 2)) := by
    refine cubeSize_near_multiple_le hL hNf h4 (κ := κ₁) (g₁ := g₁) (h₁ := h₁) (fun e he ↦ ?_)
      (fun z hz ↦ ?_) (fun z hz ↦ (H.small _ (hB z hz)).1) (fun e he ↦ (H.slope e (hA e he)).1)
      (fun e he ↦ (H.links_far e (hA e he)).1) fun z hz ↦ (H.frames_far _ (hB z hz)).1
    · have a1 : wide l w e = (2 + κ₁ e.1) • u e + g₁ e := H.wide_links e (hA e he)
      change wide l w e - (2 : ℝ) • u e = κ₁ e.1 • u e + g₁ e
      rw [a1]
      module
    · have a1 : wide l ζ (y, z) = (2 + κ₁ z) • η (y, z) + h₁ (y, z) := H.wide_frames _ (hB z hz)
      change wide l ζ (y, z) - (2 : ℝ) • η (y, z) = κ₁ z • η (y, z) + h₁ (y, z)
      rw [a1]
      module
  -- the bound for every function of the comparison
  refine le_of_forall_pos_le_add fun ε ε0 ↦ ?_
  obtain ⟨T', hT', hT⟩ := exists_flat_least hL hNf h4 (w := u) (y := y)
    (fun e he ↦ H.links_re e (hA e he)) ε0
  have w0 : ∀ p : Fin 4 → ℍ, (∀ k, (p k).re = 0) → (wide l p).re = 0 := fun p hp ↦ by
    unfold wide
    rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, Quaternion.re_sub,
      Quaternion.re_sub, hp, hp, hp, sub_zero, smul_zero, smul_zero, add_zero]
  have main := one_cube (k := cubeBox L) (K := 3 * L) (n := ((3 * L : ℕ) : ℝ)) (c := c) (l := l)
    (S := S) (b := b) (p := boxField L y P) (φ := boxFrame L y ρ y) (h := h)
    (w := fun k ↦ boxExp L y (w k)) (W := W) (ζ := fun k ↦ boxFr L y (ζ k)) (Z := Z) (χ := χ)
    (T := fun a ↦ boxFr L y (wide l ζ) a - boxFr L y η a + T' a)
    hc hl S0 S1 n0 (fun _ ↦ le_rfl) (fun _ ↦ by
      change ((3 * L : ℕ) : ℝ) ≤ 2 * ((3 * L : ℕ) : ℝ)
      linarith only [n0]) (fun _ ↦ le_rfl) b0 small (unitLinks_boxField L y P)
    (unitFrame_boxFrame L y ρ y) hh hS hSφ sh hlh
    (fun k μ a ↦ by rw [hW, norm_mul, Quaternion.norm_star, norm_quat, norm_quat, one_mul])
    (fun k μ a ha ↦ by
      rw [hW]
      exact F.links k _ (pA μ a ha))
    (fun k a ha ↦ by
      rw [hZ]
      exact F.frames k _ (pB a ha))
    (fun μ a ha ↦ F.links_cross _ (pA μ a ha)) (fun a ha ↦ F.frames_cross _ (pB a ha))
    (fun k μ a ha ↦ F.links_le k _ (pA μ a ha)) (fun k a ha ↦ F.frames_le k _ (pB a ha)) hχ1
    (fun k ↦ by
      rw [eU]
      exact hχ2 k)
    (fun k ↦ by
      rw [eU]
      exact sχ k)
    (fun a ha ↦ by
      have a1 : (wide l ζ (y, pt (cubeBase L y) a)).re = 0 :=
        w0 (fun k ↦ ζ k (y, pt (cubeBase L y) a)) fun k ↦ (F.frames k _ (pB a ha)).re
      change (wide l ζ (y, pt (cubeBase L y) a) - η (y, pt (cubeBase L y) a) + T' a).re = 0
      rw [Quaternion.re_add, Quaternion.re_sub, a1, H.frames_re _ (pB a ha), hT' a, sub_zero,
        add_zero])
  simp only [eU, er] at main
  have energies : (cross fun k ↦ cornerEnergy (cubeLinks L) (U k) (r k) y - leastCorner L (U k) y) =
      cross fun k ↦ boxSum (cubeBox L) (turn (boxFrame L y (r k) y) (boxField L y (U k))) -
        boxSum (cubeBox L) (turn (χ k) (boxField L y (U k))) := by
    refine congrArg cross (funext fun k ↦ ?_)
    rw [cornerEnergy_box hL hNf h4, leastCorner_eq hL hNf h4 y (U k) (hχ1 k) (hχ2 k)]
  rw [energies]
  have half := half_excess_ge (cubeBox L) (boxExp L y (wide l w)) (boxExp L y u)
    (boxFr L y (wide l ζ)) (boxFr L y η) T'
  have e1 : linkSq (cubeBox L) (flatDiff (boxExp L y u) (boxFr L y η)) =
      ∑ i, cubeReal L (fun e ↦ coords (u e) i) (fun p ↦ coords (η p) i) y := by
    rw [linkSq_flat_box hL hNf h4, sum_cubeReal]
  have e2 : linkSq (cubeBox L) (flatDiff
      (fun μ a ↦ boxExp L y (wide l w) μ a - (2 : ℝ) • boxExp L y u μ a)
        fun a ↦ boxFr L y (wide l ζ) a - (2 : ℝ) • boxFr L y η a) ≤
      cubeSize L (fun e ↦ wide l w e - (2 : ℝ) • u e) (fun p ↦ wide l ζ p - (2 : ℝ) • η p) y := by
    have a1 := linkSq_nonneg (cubeBox L) (boxExp L y fun e ↦ wide l w e - (2 : ℝ) • u e)
    have a2 := siteFour_nonneg (cubeBox L) (boxFr L y fun p ↦ wide l ζ p - (2 : ℝ) • η p)
    unfold cubeSize flatSize
    exact le_add_of_nonneg_left (add_nonneg a1 a2)
  have e3 : cubeExcess L u η y = ∑ i, cubeReal L (fun e ↦ coords (u e) i)
      (fun p ↦ coords (η p) i) y - ∑ i, leastReal L (fun e ↦ coords (u e) i) y := by
    unfold cubeExcess
    rw [sum_sub_distrib]
  have G0 : 0 ≤ ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have H0 : 0 ≤ (L : ℝ) ^ 4 * h₀ ^ 2 := by positivity
  have nums := cube_numbers (θ := θ) S0 S1 (cubeSize_nonneg L u η y) (frameSq_nonneg L η y)
    (by linarith only [G0, H0]) x1 x3 x2
  have m1 : 1 / 2 * (linkSq (cubeBox L) (flatDiff (boxExp L y (wide l w)) (boxFr L y (wide l ζ))) -
      linkSq (cubeBox L) (flatDiff (boxExp L y (wide l w))
        fun a ↦ boxFr L y (wide l ζ) a - boxFr L y η a + T' a)) -
      (260015 * S * cubeSize L (wide l w) (wide l ζ) y + 2 * cubeSize L (thin l w) (thin l ζ) y +
        64 * ((3 * L : ℕ) : ℝ) ^ 4 * ((c + 2) * (3 * trialSize (3 * L) c b) ^ 3)) ≤
      cross fun k ↦ boxSum (cubeBox L) (turn (boxFrame L y (r k) y) (boxField L y (U k))) -
        boxSum (cubeBox L) (turn (χ k) (boxField L y (U k))) := main
  rw [e1] at half
  rw [e3]
  linarith only [m1, half, hT, e2, nums, G0, H0]

end Cube

/-! ## Section 3. The noise of one coarse link over the four pairs -/

section Link

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ} {c b θ h₀ σ : ℝ}
  {P : Link4D Nf → SU2Group} {ρ : Site4D Nc × Site4D Nf → SU2Group}
  {U : Fin 4 → Link4D Nf → SU2Group} {r : Fin 4 → Site4D Nc × Site4D Nf → SU2Group}
  {w : Fin 4 → Link4D Nf → ℍ} {ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ} {u g : Link4D Nf → ℍ}
  {η : Site4D Nc × Site4D Nf → ℍ} {A : Set (Link4D Nf)} {B : Set (Site4D Nc × Site4D Nf)}
  {ℓ : Link4D Nc}

/-- The flat mean of a fluctuation is at most its size. -/
theorem sq_flatMean_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (v : Link4D Nf → ℍ)
    (ξ : Site4D Nc × Site4D Nf → ℍ) (ℓ : Link4D Nc) :
    ‖flatMean L v ξ ℓ‖ ^ 2 ≤ lineSize L v ξ ℓ := by
  have a0 : ∀ z ∈ starts (blockWeight L) ℓ, 0 ≤ blockWeight L ℓ (z : Site4D Nf) :=
    fun z _ ↦ blockWeight_nonneg L ℓ z
  have h1 : ‖flatMean L v ξ ℓ‖ ≤ ∑ z ∈ starts (blockWeight L) ℓ,
      blockWeight L ℓ z * lineLen L v ξ ℓ z := by
    refine norm_sum_le_of_le _ fun z hz ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (a0 z hz)]
    refine mul_le_mul_of_nonneg_left ?_ (a0 z hz)
    unfold flatLine lineLen
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
    · rw [norm_neg]
    · exact norm_sum_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (sq_mean_le a0 (sum_starts_weight hL hNf ℓ) _)

/-- The size of a slowly varying multiple of a fluctuation at a coarse link, with further fields. -/
theorem lineSize_multiple_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {v v' g₁ : Link4D Nf → ℍ}
    {ξ ξ' h₁ : Site4D Nc × Site4D Nf → ℍ} {κ : Site4D Nf → ℝ} {t : ℝ}
    (hv : ∀ z ∈ starts (blockWeight L) ℓ, ∀ i < L, v' (along z ℓ.2 i, ℓ.2) =
      κ (along z ℓ.2 i) • v (along z ℓ.2 i, ℓ.2) + g₁ (along z ℓ.2 i, ℓ.2))
    (hξ : ∀ z ∈ starts (blockWeight L) ℓ, ξ' (ℓ.1, z) = κ z • ξ (ℓ.1, z) + h₁ (ℓ.1, z))
    (hξ' : ∀ z ∈ starts (blockWeight L) ℓ, ξ' (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) =
      κ (along z ℓ.2 L) • ξ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) +
        h₁ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L))
    (hκ : ∀ z ∈ starts (blockWeight L) ℓ, ∀ i ≤ L, |κ (along z ℓ.2 i)| ≤ t)
    (hg : ∀ z ∈ starts (blockWeight L) ℓ, ∀ i < L,
      ‖g₁ (along z ℓ.2 i, ℓ.2)‖ ≤ ‖g (along z ℓ.2 i, ℓ.2)‖)
    (hh : ∀ z ∈ starts (blockWeight L) ℓ, ‖h₁ (ℓ.1, z)‖ ≤ h₀)
    (hh' : ∀ z ∈ starts (blockWeight L) ℓ, ‖h₁ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖ ≤ h₀) :
    lineSize L v' ξ' ℓ ≤ 2 * t ^ 2 * lineSize L v ξ ℓ +
      (4 * lineSize L g (fun _ ↦ 0) ℓ + 16 * h₀ ^ 2) := by
  have one := sum_starts_weight hL hNf ℓ
  have h0 : ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ (z : Site4D Nf) * (16 * h₀ ^ 2) =
      16 * h₀ ^ 2 := by rw [← sum_mul, one, one_mul]
  unfold lineSize
  rw [← h0, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  have a0 : 0 ≤ blockWeight L ℓ (z : Site4D Nf) := blockWeight_nonneg L ℓ z
  have h1 : lineLen L v' ξ' ℓ z ≤
      t * lineLen L v ξ ℓ z + (lineLen L g (fun _ ↦ 0) ℓ z + 2 * h₀) := by
    unfold lineLen
    have b0 : κ z = κ (along z ℓ.2 0) := by rw [along_zero]
    have b1 : ‖ξ' (ℓ.1, z)‖ ≤ t * ‖ξ (ℓ.1, z)‖ + h₀ := by
      rw [hξ z hz]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hh z hz))
      rw [norm_smul, Real.norm_eq_abs, b0]
      exact mul_le_mul_of_nonneg_right (hκ z hz 0 (Nat.zero_le L)) (norm_nonneg _)
    have b2 : ‖ξ' (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖ ≤
        t * ‖ξ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖ + h₀ := by
      rw [hξ' z hz]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hh' z hz))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hκ z hz L le_rfl) (norm_nonneg _)
    have b3 : ∑ i ∈ range L, ‖v' (along z ℓ.2 i, ℓ.2)‖ ≤
        t * ∑ i ∈ range L, ‖v (along z ℓ.2 i, ℓ.2)‖ +
          ∑ i ∈ range L, ‖g (along z ℓ.2 i, ℓ.2)‖ := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      rw [hv z hz i (mem_range.mp hi)]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hg z hz i (mem_range.mp hi)))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hκ z hz i (mem_range.mp hi).le) (norm_nonneg _)
    have b4 : ‖(fun _ : Site4D Nc × Site4D Nf ↦ (0 : ℍ)) (ℓ.1, z)‖ = 0 := norm_zero
    rw [b4]
    linarith only [b1, b2, b3]
  have h2 := pow_le_pow_left₀ (lineLen_nonneg L v' ξ' ℓ z) h1 2
  have h3 : lineLen L v' ξ' ℓ z ^ 2 ≤ 2 * t ^ 2 * lineLen L v ξ ℓ z ^ 2 +
      (4 * lineLen L g (fun _ ↦ 0) ℓ z ^ 2 + 16 * h₀ ^ 2) := by
    linarith only [h2, sq_nonneg (lineLen L g (fun _ ↦ 0) ℓ z - 2 * h₀),
      sq_nonneg (t * lineLen L v ξ ℓ z - (lineLen L g (fun _ ↦ 0) ℓ z + 2 * h₀))]
  have h4 := mul_le_mul_of_nonneg_left h3 a0
  linarith only [h4]

/-- **THE NOISE OF A COARSE LINK OVER FOUR PAIRS.** At the scale `l` the alternating sum of the
    noises of the value of the link is at least `3 / 16` times the square of the flat mean of the
    fluctuation `u`, `η`, up to a small multiple of its size at the link, the further fields and the
    third power of the exponents. -/
theorem link_cross_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hc : 0 ≤ c)
    (θ1 : θ ≤ 1) (b0 : 0 ≤ b) (small : (c + 2) * (((L : ℝ) + 2) * b) ≤ 1 / 4)
    (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1 / 8) (F : FourPairs c b P ρ U r w ζ A B)
    (H : SlowParts L θ h₀ w ζ u η g A B)
    (hA : ∀ z ∈ starts (blockWeight L) ℓ, ∀ i < L, (along z ℓ.2 i, ℓ.2) ∈ A)
    (hB : ∀ z ∈ starts (blockWeight L) ℓ, (ℓ.1, z) ∈ B)
    (hB' : ∀ z ∈ starts (blockWeight L) ℓ, (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) ∈ B)
    (hdev : ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ z * lineDev L P ρ ℓ z ^ 2 ≤ σ ^ 2)
    {v : ℍ} (hv : ‖v‖ = 1) (hv1 : ‖v - 1‖ ≤ σ) :
    3 / 16 * ‖flatMean L u η ℓ‖ ^ 2 - (60 * ((σ + θ ^ 2) * lineSize L u η ℓ) +
        (6 * lineSize L g (fun _ ↦ 0) ℓ + 24 * h₀ ^ 2) +
          56 * ((c + 2) ^ 3 * (((L : ℝ) + 2) * b) ^ 3)) ≤
      cross fun k ↦ noise (stepMean L (blockWeight L) (U k) (r k) ℓ) v := by
  obtain ⟨l, κ₁, κ₂, g₁, g₂, h₁, h₂, hl, H⟩ := H
  have main := link_noise_ge (W := fun k e ↦ quat (U k e) * star (quat (P e)))
    (Z := fun k p ↦ quat (r k p) * star (quat (ρ p))) (U := U) (r := r) (w := w) (ζ := ζ) hL hNf hc
    hl.ne' b0 small σ0 σ1
    (fun k e ↦ by rw [mul_assoc, star_mul_of_unit (norm_quat _), mul_one])
    (fun k p ↦ by rw [mul_assoc, star_mul_of_unit (norm_quat _), mul_one])
    (fun k z hz i hi ↦ F.links k _ (hA z hz i hi)) (fun k z hz ↦ F.frames k _ (hB z hz))
    (fun k z hz ↦ F.frames k _ (hB' z hz)) (fun z hz i hi ↦ F.links_cross _ (hA z hz i hi))
    (fun z hz ↦ F.frames_cross _ (hB z hz)) (fun z hz ↦ F.frames_cross _ (hB' z hz))
    (fun k z hz i hi ↦ F.links_le k _ (hA z hz i hi)) (fun k z hz ↦ F.frames_le k _ (hB z hz))
    (fun k z hz ↦ F.frames_le k _ (hB' z hz)) hdev hv hv1
  -- the multiples at the sites of the lines
  have at0 : ∀ z ∈ starts (blockWeight L) ℓ, ∀ i ≤ L,
      |κ₁ (along z ℓ.2 i)| ≤ θ ∧ |κ₂ (along z ℓ.2 i)| ≤ θ := fun z hz i hi ↦ by
    rcases Nat.lt_or_ge i L with h1 | h1
    · exact H.small_links _ (hA z hz i h1)
    · rw [Nat.le_antisymm hi h1]
      exact H.small _ (hB' z hz)
  have x1 : lineSize L (wide l w) (wide l ζ) ℓ ≤ 18 * lineSize L u η ℓ +
      (4 * lineSize L g (fun _ ↦ 0) ℓ + 16 * h₀ ^ 2) := by
    have a1 := lineSize_multiple_le hL hNf (ℓ := ℓ) (v := u) (v' := wide l w) (g₁ := g₁) (ξ := η)
      (ξ' := wide l ζ) (h₁ := h₁) (κ := fun z ↦ 2 + κ₁ z) (t := 3)
      (fun z hz i hi ↦ H.wide_links _ (hA z hz i hi)) (fun z hz ↦ H.wide_frames _ (hB z hz))
      (fun z hz ↦ H.wide_frames _ (hB' z hz)) (fun z hz i hi ↦ by
        have b1 := abs_le.mp ((at0 z hz i hi).1.trans θ1)
        change |2 + κ₁ (along z ℓ.2 i)| ≤ 3
        rw [abs_le]
        constructor
        · linarith only [b1.1]
        · linarith only [b1.2])
      (fun z hz i hi ↦ (H.links_far _ (hA z hz i hi)).1)
      (fun z hz ↦ (H.frames_far _ (hB z hz)).1) fun z hz ↦ (H.frames_far _ (hB' z hz)).1
    linarith only [a1]
  have x2 : lineSize L (thin l w) (thin l ζ) ℓ ≤ 2 * θ ^ 2 * lineSize L u η ℓ +
      (4 * lineSize L g (fun _ ↦ 0) ℓ + 16 * h₀ ^ 2) :=
    lineSize_multiple_le hL hNf (fun z hz i hi ↦ H.thin_links _ (hA z hz i hi))
      (fun z hz ↦ H.thin_frames _ (hB z hz)) (fun z hz ↦ H.thin_frames _ (hB' z hz))
      (fun z hz i hi ↦ (at0 z hz i hi).2) (fun z hz i hi ↦ (H.links_far _ (hA z hz i hi)).2)
      (fun z hz ↦ (H.frames_far _ (hB z hz)).2) fun z hz ↦ (H.frames_far _ (hB' z hz)).2
  have x3 : lineSize L (fun e ↦ wide l w e - (2 : ℝ) • u e) (fun p ↦ wide l ζ p - (2 : ℝ) • η p) ℓ ≤
      2 * θ ^ 2 * lineSize L u η ℓ + (4 * lineSize L g (fun _ ↦ 0) ℓ + 16 * h₀ ^ 2) := by
    have b1 : ∀ p ∈ B, wide l ζ p - (2 : ℝ) • η p = κ₁ p.2 • η p + h₁ p := fun p hp ↦ by
      have a1 : wide l ζ p = (2 + κ₁ p.2) • η p + h₁ p := H.wide_frames p hp
      rw [a1]
      module
    refine lineSize_multiple_le hL hNf (κ := κ₁) (g₁ := g₁) (h₁ := h₁) (fun z hz i hi ↦ ?_)
      (fun z hz ↦ b1 _ (hB z hz)) (fun z hz ↦ b1 _ (hB' z hz)) (fun z hz i hi ↦ (at0 z hz i hi).1)
      (fun z hz i hi ↦ (H.links_far _ (hA z hz i hi)).1)
      (fun z hz ↦ (H.frames_far _ (hB z hz)).1) fun z hz ↦ (H.frames_far _ (hB' z hz)).1
    have a1 : wide l w (along z ℓ.2 i, ℓ.2) = (2 + κ₁ (along z ℓ.2 i)) • u (along z ℓ.2 i, ℓ.2) +
        g₁ (along z ℓ.2 i, ℓ.2) := H.wide_links _ (hA z hz i hi)
    change wide l w (along z ℓ.2 i, ℓ.2) - (2 : ℝ) • u (along z ℓ.2 i, ℓ.2) = _
    rw [a1]
    module
  -- the flat mean of the wide combination
  have x4 : 2 * ‖flatMean L u η ℓ‖ ^ 2 - lineSize L (fun e ↦ wide l w e - (2 : ℝ) • u e)
      (fun p ↦ wide l ζ p - (2 : ℝ) • η p) ℓ ≤ ‖flatMean L (wide l w) (wide l ζ) ℓ‖ ^ 2 := by
    have a1 := sq_flatMean_le hL hNf (fun e ↦ wide l w e - (2 : ℝ) • u e)
      (fun p ↦ wide l ζ p - (2 : ℝ) • η p) ℓ
    have a2 : (2 : ℝ) • flatMean L u η ℓ = flatMean L (wide l w) (wide l ζ) ℓ -
        flatMean L (fun e ↦ wide l w e - (2 : ℝ) • u e) (fun p ↦ wide l ζ p - (2 : ℝ) • η p) ℓ := by
      unfold flatMean
      rw [smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [← smul_sub, smul_comm]
      congr 1
      unfold flatLine
      rw [sum_sub_distrib, ← smul_sum]
      module
    have a3 : ‖(2 : ℝ) • flatMean L u η ℓ‖ ^ 2 = 4 * ‖flatMean L u η ℓ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      norm_num
    have a4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (flatMean L (wide l w) (wide l ζ) ℓ)
      (flatMean L (fun e ↦ wide l w e - (2 : ℝ) • u e) (fun p ↦ wide l ζ p - (2 : ℝ) • η p) ℓ)) 2
    rw [← a2, a3] at a4
    generalize ‖flatMean L (wide l w) (wide l ζ) ℓ‖ = X at a4 ⊢
    generalize ‖flatMean L (fun e ↦ wide l w e - (2 : ℝ) • u e)
      (fun p ↦ wide l ζ p - (2 : ℝ) • η p) ℓ‖ = Y at a1 a4
    linarith only [a1, a4, sq_nonneg (X - Y)]
  have Q0 := lineSize_nonneg L u η ℓ
  have G0 := lineSize_nonneg L g (fun _ : Site4D Nc × Site4D Nf ↦ (0 : ℍ)) ℓ
  have H0 := sq_nonneg h₀
  have m1 := mul_le_mul_of_nonneg_left x1 σ0
  have m2 := mul_le_mul_of_nonneg_right σ1 G0
  have m5 := mul_le_mul_of_nonneg_right σ1 H0
  have m3 := mul_nonneg σ0 Q0
  have m4 := mul_nonneg (sq_nonneg θ) Q0
  linarith only [main, x2, x3, x4, m1, m2, m3, m4, m5, G0, H0]

end Link

/-! ## Section 4. The sums over the coarse sites and the coarse links -/

section Sums

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}
  {c b θ h₀ S σ : ℝ} {P : Link4D Nf → SU2Group} {ρ : Site4D Nc × Site4D Nf → SU2Group}
  {U : Fin 4 → Link4D Nf → SU2Group} {r : Fin 4 → Site4D Nc × Site4D Nf → SU2Group}
  {w : Fin 4 → Link4D Nf → ℍ} {ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ} {u g : Link4D Nf → ℍ}
  {η : Site4D Nc × Site4D Nf → ℍ} {A : Set (Link4D Nf)} {B : Set (Site4D Nc × Site4D Nf)}

/-- The links of the cube of a coarse site. -/
def cubeCells (L : ℕ) (y : Site4D Nc) : Set (Link4D Nf) := {e | e ∈ cubeLinks L y}

/-- The frames of a coarse site at the places of its cube. -/
def cubeFrames (L : ℕ) (y : Site4D Nc) : Set (Site4D Nc × Site4D Nf) :=
  {p | p.1 = y ∧ p.2 ∈ nearSites L y}

/-- The links of the lines of a coarse link. -/
def lineCells (L : ℕ) (ℓ : Link4D Nc) : Set (Link4D Nf) :=
  {e | ∃ z ∈ starts (blockWeight L) ℓ, ∃ i < L, e = (along z ℓ.2 i, ℓ.2)}

/-- The frames at the two ends of the lines of a coarse link. -/
def lineFrames (L : ℕ) (ℓ : Link4D Nc) : Set (Site4D Nc × Site4D Nf) :=
  {p | ∃ z ∈ starts (blockWeight L) ℓ, p = (ℓ.1, z) ∨ p = (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)}

/-- The error of one cube that comes from the third power of the exponents. -/
def cubeThird (L : ℕ) (c b : ℝ) : ℝ :=
  64 * ((3 * L : ℕ) : ℝ) ^ 4 * ((c + 2) * (3 * trialSize (3 * L) c b) ^ 3)

/-- The error of one coarse link that comes from the third power of the exponents. -/
def lineThird (L : ℕ) (c b : ℝ) : ℝ := 56 * ((c + 2) ^ 3 * (((L : ℝ) + 2) * b) ^ 3)

/-- **THE FRAMES OF ALL COARSE SITES OVER FOUR PAIRS**: the alternating sum of their energies above
    the least ones is at least the excess of the fluctuation in the flat form, up to a small
    multiple of its size and of its flat form, the further fields and the third power of the
    exponents. At the coarse sites off `Y` the excess of the fluctuation is at most `a`. -/
theorem frames_cross_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (hc : 1 ≤ c)
    (S0 : 0 ≤ S) (S1 : S ≤ 1 / 130000) (θ1 : θ ≤ 1) (b0 : 0 ≤ b)
    (small : trialSize (3 * L) c b ≤ 1) (F : FourPairs c b P ρ U r w ζ A B) (Y : Finset (Site4D Nc))
    {a : ℝ} (hY : ∑ y ∈ univ \ Y, cubeExcess L u η y ≤ a)
    (H : ∀ y ∈ Y, SlowParts L θ h₀ w ζ u η g (cubeCells L y) (cubeFrames L y))
    (hA : ∀ y ∈ Y, cubeCells L y ⊆ A) (hB : ∀ y ∈ Y, cubeFrames L y ⊆ B)
    (hS : ∀ y ∈ Y, size (cubeBox L) (boxField L y P) ≤ S ^ 2)
    (hSφ : ∀ y ∈ Y, size (cubeBox L) (turn (boxFrame L y ρ y) (boxField L y P)) ≤ S ^ 2)
    (hEP : ∀ y ∈ Y, 120 * energy (cubeBox L) (boxField L y P) ≤ S ^ 2)
    (hE : ∀ y ∈ Y, ∀ k, energy (cubeBox L) (boxField L y (U k)) ≤ 1 / 100000000) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ y : Site4D Nc, cubeExcess L u η y -
        (100000000 * (S + θ ^ 2) * (23491 * vecSize L u η + 145 * flatForm L u η) +
          4536 * (((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖g e‖ ^ 2) +
            ((L : ℝ) ^ 2)⁻¹ * (a + #Y * (28000 * ((L : ℝ) ^ 4 * h₀ ^ 2) + cubeThird L c b))) ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ y ∈ Y,
        cross fun k ↦ cornerEnergy (cubeLinks L) (U k) (r k) y - leastCorner L (U k) y := by
  have i0 : 0 ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
  have t0 : 0 ≤ S + θ ^ 2 := add_nonneg S0 (sq_nonneg θ)
  have h1 : ∑ y : Site4D Nc, cubeExcess L u η y ≤ ∑ y ∈ Y, cubeExcess L u η y + a := by
    rw [← sum_sdiff (subset_univ Y)]
    linarith only [hY]
  have cube : ∀ y ∈ Y, cubeExcess L u η y -
      (100000000 * ((S + θ ^ 2) * (cubeSize L u η y + frameSq L η y)) +
        (56 * ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 + 28000 * ((L : ℝ) ^ 4 * h₀ ^ 2)) +
          cubeThird L c b) ≤
      cross fun k ↦ cornerEnergy (cubeLinks L) (U k) (r k) y - leastCorner L (U k) y := by
    intro y hy
    have F' : FourPairs c b P ρ U r w ζ (cubeCells L y) (cubeFrames L y) :=
      ⟨fun k e he ↦ F.links k e (hA y hy he), fun k p hp ↦ F.frames k p (hB y hy hp),
        fun e he ↦ F.links_cross e (hA y hy he), fun p hp ↦ F.frames_cross p (hB y hy hp),
        fun k e he ↦ F.links_le k e (hA y hy he), fun k p hp ↦ F.frames_le k p (hB y hy hp)⟩
    exact cube_cross_ge hL hNf h4 hc S0 S1 θ1 b0 small F' (H y hy) (fun e he ↦ he)
      (fun z hz ↦ ⟨rfl, hz⟩) (hS y hy) (hSφ y hy) (hEP y hy) (hE y hy)
  have h2 := sum_le_sum cube
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
  have part : ∀ f : Site4D Nc → ℝ, (∀ y, 0 ≤ f y) → ∑ y ∈ Y, f y ≤ ∑ y, f y := fun f hf ↦
    sum_le_sum_of_subset_of_nonneg (subset_univ Y) fun y _ _ ↦ hf y
  obtain ⟨c1, c2⟩ := sum_cubeSize_le hL hNf h4 u η
  have c3 := mul_le_mul_of_nonneg_left (part _ (cubeSize_nonneg L u η)) i0
  have c4 := mul_le_mul_of_nonneg_left (part _ (frameSq_nonneg L η)) i0
  have g1 : ∑ y ∈ Y, ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2 ≤ 81 * ∑ e, ‖g e‖ ^ 2 :=
    (part (fun y ↦ ∑ e ∈ cubeLinks L y, ‖g e‖ ^ 2) fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).trans
      (sum_cubes_links_le (Nc := Nc) L fun _ ↦ sq_nonneg _)
  have g2 := mul_le_mul_of_nonneg_left g1 i0
  have h3 := mul_le_mul_of_nonneg_left h2 i0
  have h5 := mul_le_mul_of_nonneg_left h1 i0
  have h6 : (S + θ ^ 2) * (((L : ℝ) ^ 2)⁻¹ * ∑ y ∈ Y, cubeSize L u η y +
      ((L : ℝ) ^ 2)⁻¹ * ∑ y ∈ Y, frameSq L η y) ≤
        (S + θ ^ 2) * (23491 * vecSize L u η + 145 * flatForm L u η) :=
    mul_le_mul_of_nonneg_left (by linarith only [c1, c2, c3, c4]) t0
  linarith only [h3, h5, h6, g2]

/-- **THE NOISES OF ALL COARSE LINKS OVER FOUR PAIRS**: their alternating sum is at least `3 / 16`
    times the squares of the flat means of the fluctuation, up to a small multiple of its size, the
    further fields and the third power of the exponents. At the coarse links off `Λ` the squares of
    the flat means are at most `a`. -/
theorem noises_cross_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hc : 0 ≤ c) (θ1 : θ ≤ 1)
    (b0 : 0 ≤ b) (small : (c + 2) * (((L : ℝ) + 2) * b) ≤ 1 / 4) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1 / 8)
    (F : FourPairs c b P ρ U r w ζ A B) (Λ : Finset (Link4D Nc)) {a : ℝ}
    (hΛ : ∑ ℓ ∈ univ \ Λ, ‖flatMean L u η ℓ‖ ^ 2 ≤ a)
    (H : ∀ ℓ ∈ Λ, SlowParts L θ h₀ w ζ u η g (lineCells L ℓ) (lineFrames L ℓ))
    (hA : ∀ ℓ ∈ Λ, lineCells L ℓ ⊆ A) (hB : ∀ ℓ ∈ Λ, lineFrames L ℓ ⊆ B)
    (hdev : ∀ ℓ ∈ Λ, ∑ z ∈ starts (blockWeight L) ℓ,
      blockWeight L ℓ z * lineDev L P ρ ℓ z ^ 2 ≤ σ ^ 2) {V : Link4D Nc → ℍ}
    (hV : ∀ ℓ ∈ Λ, ‖V ℓ‖ = 1) (hV1 : ∀ ℓ ∈ Λ, ‖V ℓ - 1‖ ≤ σ) :
    3 / 16 * ∑ ℓ : Link4D Nc, ‖flatMean L u η ℓ‖ ^ 2 - (1440 * (σ + θ ^ 2) * vecSize L u η +
        144 * (((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖g e‖ ^ 2) + (a + #Λ * (24 * h₀ ^ 2 + lineThird L c b))) ≤
      ∑ ℓ ∈ Λ, cross fun k ↦ noise (stepMean L (blockWeight L) (U k) (r k) ℓ) (V ℓ) := by
  have t0 : 0 ≤ σ + θ ^ 2 := add_nonneg σ0 (sq_nonneg θ)
  have h1 : ∑ ℓ : Link4D Nc, ‖flatMean L u η ℓ‖ ^ 2 ≤ ∑ ℓ ∈ Λ, ‖flatMean L u η ℓ‖ ^ 2 + a := by
    rw [← sum_sdiff (subset_univ Λ)]
    linarith only [hΛ]
  have a0 : 0 ≤ a := (sum_nonneg fun ℓ _ ↦ sq_nonneg ‖flatMean L u η ℓ‖).trans hΛ
  have link : ∀ ℓ ∈ Λ, 3 / 16 * ‖flatMean L u η ℓ‖ ^ 2 -
      (60 * ((σ + θ ^ 2) * lineSize L u η ℓ) +
        (6 * lineSize L g (fun _ ↦ 0) ℓ + 24 * h₀ ^ 2) + lineThird L c b) ≤
      cross fun k ↦ noise (stepMean L (blockWeight L) (U k) (r k) ℓ) (V ℓ) := by
    intro ℓ hℓ
    have F' : FourPairs c b P ρ U r w ζ (lineCells L ℓ) (lineFrames L ℓ) :=
      ⟨fun k e he ↦ F.links k e (hA ℓ hℓ he), fun k p hp ↦ F.frames k p (hB ℓ hℓ hp),
        fun e he ↦ F.links_cross e (hA ℓ hℓ he), fun p hp ↦ F.frames_cross p (hB ℓ hℓ hp),
        fun k e he ↦ F.links_le k e (hA ℓ hℓ he), fun k p hp ↦ F.frames_le k p (hB ℓ hℓ hp)⟩
    exact link_cross_ge hL hNf hc θ1 b0 small σ0 σ1 F' (H ℓ hℓ)
      (fun z hz i hi ↦ ⟨z, hz, i, hi, rfl⟩) (fun z hz ↦ ⟨z, hz, Or.inl rfl⟩)
      (fun z hz ↦ ⟨z, hz, Or.inr rfl⟩) (hdev ℓ hℓ) (hV ℓ hℓ) (hV1 ℓ hℓ)
  have h2 := sum_le_sum link
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
  have part : ∀ f : Link4D Nc → ℝ, (∀ ℓ, 0 ≤ f ℓ) → ∑ ℓ ∈ Λ, f ℓ ≤ ∑ ℓ, f ℓ := fun f hf ↦
    sum_le_sum_of_subset_of_nonneg (subset_univ Λ) fun ℓ _ _ ↦ hf ℓ
  have s1 := (part _ (lineSize_nonneg L u η)).trans (sum_lineSize_le hL hNf u η)
  have s2 := (part _ (lineSize_nonneg L g fun _ ↦ 0)).trans (sum_lineSize_links_le hL hNf g)
  have s4 := mul_le_mul_of_nonneg_left s1 t0
  linarith only [h1, h2, s2, s4, a0]

end Sums

end

end Aperanton.TheFramesAndTheLinksOfABlockStepOverFourPairsPayTheFlatForm4D
