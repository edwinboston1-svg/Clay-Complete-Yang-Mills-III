/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D
import Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
import Aperanton.TheSecondDerivativesOfAPotentialFromItsSecondDifferences4D
/-!
# Every term of the block potential has second derivatives bounded from both sides

Namespace `Aperanton.EveryTermOfTheBlockPotentialHasSecondDerivativesBoundedFromBothSides4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a held coarse field. Its potential is a
sum of terms: one for each plaquette with the sharpness `κ`, one for the frames of each coarse site
with the sharpness `m` and the logarithm of their normaliser, minus the logarithm of the law of each
coarse link with the sharpness `a`, and one for the held frame of each fine site with the sharpness
`b`. `BoundedSecond Φ x₁ H` says that for three configurations with `x₁` in the middle, of which
every cell is a triple with a small number `n i`, the second difference of `Φ` is at most `H` times
the sum of the squares of the numbers, with both signs.

## What it proves

1. `boundedSecond_plaq`: a plaquette, with `448 κ`; `boundedSecond_own`: a held frame, with `7 b`.
2. `boundedSecond_site`: THE FRAMES OF A COARSE SITE WITH THEIR NORMALISER, with `m` times the
   number of the links of the cube times `64 + 17 B`, if the mean of their energy under its own
   weight is at most `B`.
3. `boundedSecond_link`: THE LAW OF A COARSE LINK WITH ITS NORMALISER, with
   `9 L ^ 2 a (16 + 16 B)`, `B` a bound of the mean energy of the value of the link.
4. `meanSite_le`, `meanValue_le`: at EVERY configuration these means are at most four times the
   sharpness, times the number of the links for the frames.
5. `abs_second_derivative_le`, `abs_second_derivative_density_le`: in the exponential charts the
   second derivative of a term along a direction is at most `9 / 4` of its number times the square
   of the direction, with both signs.

## The proof

The lower bound of the second difference of the logarithm of an integral is the inequality of Gibbs
at the middle weight, and the upper one bounds the exponentials at the two ends by a quadratic form
of the exponent; both read the mean energy under the middle weight alone. For small steps the
remainders go into the constants.

## The row

The gap of the potential is a lower bound at regular configurations. The fall of its Hessian asks an
upper bound of every entry, also where the outside is rough, and for this the trivial means of 4
are enough, at the price of one more power of the sharpness.

## The constants at the values the hypotheses force

With `B` of the order of the logarithm of the sharpness, as at configurations with small defects,
the numbers are of the order `κ L ^ 4 log κ`; with the means of 4 they are of the order
`κ ^ 2 L ^ 8`. AGAINST THE QUANTITY THEY STAND BESIDE: the logarithm of the fall of the exchange is
of the order of the side times a constant, above every power of the logarithm.

## The controls

Equal configurations: all second differences are zero. The forged claim bounds the held frame with
`b` in the place of `7 b`: round the unit its second difference is twice `b` times the square of the
distance.

## The field it works towards

The fall of the Hessian of the potential of a ball of cells, which the exchange of outsides at every
level asks (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`BoundedSecond`; `sum_sq_nonneg`; `cell_le_root`; `abs_second_dev_le`; `boundedSecond_plaq`;
`boundedSecond_own`; `cost_le`; `small_step`; `boundedSecond_site`; `lineNumber_le`;
`valueEnergy_nonneg`; `boundedSecond_link`; `meanSite_le`; `meanValue_le`;
`eventually_abs_second_le`; `abs_second_derivative_le`; `abs_second_derivative_density_le`.

## The domain of the statements

Every torus; for the coarse links `Nf = L Nc`, `L > 0` and at least four coarse sites along every
axis; sharpnesses at least zero, that of the frames at least one; coordinates in the ball of the
radius `1 / 20`; every configuration.
-/

set_option autoImplicit false

namespace Aperanton.EveryTermOfTheBlockPotentialHasSecondDerivativesBoundedFromBothSides4D



noncomputable section

open MeasureTheory Filter Topology
open scoped Quaternion ContDiff
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  linkLaw coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  midBlock)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf)
open Aperanton.TheSecondDerivativesOfAPotentialFromItsSecondDifferences4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
  (negLogJac jacFormConst abs_negLogJac_second_difference_le)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
open Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D
open Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. A second difference bounded from both sides -/

section TwoSides

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **A FUNCTION OF ALL CELLS WITH SECOND DIFFERENCES AT MOST `H`** at the configuration `x₁`: for
any three configurations with `x₁` in the middle, of which every cell is a triple with a small
number `n i`, the second difference is at most `H` times the sum of the squares of the numbers, with
both signs. -/
def BoundedSecond (Φ : (StepCell Nf Nc → SU2Group) → ℝ) (x₁ : StepCell Nf Nc → SU2Group)
    (H : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : Fin 3 → StepCell Nf Nc → SU2Group) (n : StepCell Nf Nc → ℝ),
    x 1 = x₁ → (∀ i, 0 ≤ n i) → (∀ i, Mid (fun s ↦ x s i) (n i)) → √(∑ i, n i ^ 2) ≤ ρ →
      |second fun s ↦ Φ (x s)| ≤ H * ∑ i, n i ^ 2

theorem sum_sq_nonneg (n : StepCell Nf Nc → ℝ) : 0 ≤ ∑ i, n i ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem cell_le_root (n : StepCell Nf Nc → ℝ) (i : StepCell Nf Nc) : n i ≤ √(∑ i, n i ^ 2) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i ↦ n i ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i))

/-- One square of a distance from the unit, with the number `e ≤ 1`. -/
theorem abs_second_dev_le {g : Fin 3 → SU2Group} {e : ℝ} (hg : Mid g e) (he : e ≤ 1) :
    |second fun i ↦ ‖quat (g i) - 1‖ ^ 2| ≤ 7 * e ^ 2 := by
  have e0 := mid_nonneg hg
  have h1 := second_dev_ge hg
  have h2 := second_dev_le hg
  have h3 : ends g ^ 2 ≤ 4 * e ^ 2 := by
    have h4 := pow_le_pow_left₀ (ends_nonneg g) (ends_le_of_mid hg) 2
    linarith only [h4]
  have h4 := mul_le_mul_of_nonneg_right (dev_le_two (g 1)) (sq_nonneg e)
  have h5 : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one e0 he (by norm_num)
  have h6 := sq_nonneg (ends g)
  have h7 := sq_nonneg e
  exact abs_le.mpr ⟨by linarith only [h1, h4, h6, h7], by linarith only [h2, h3, h4, h5, h7]⟩

end TwoSides

/-! ## 2. The plaquettes and the held frames -/

section Simple

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **THE TERM OF ONE PLAQUETTE.** -/
theorem boundedSecond_plaq {κ : ℝ} (hκ : 0 ≤ κ) (p : Plaquette4D Nf)
    (x₁ : StepCell Nf Nc → SU2Group) :
    BoundedSecond (fun x : StepCell Nf Nc → SU2Group ↦
      κ * ‖quat (plaquetteHolonomy4D (fieldOf x) p) - 1‖ ^ 2) x₁ (448 * κ) := by
  refine ⟨1 / 8, by norm_num, fun x n _ hn hx hρ ↦ ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, n i ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact sum_sq_nonneg n
  have h1 : plaqSum n p ≤ 4 * S := by
    have h2 : ∀ e : Link4D Nf, n (Sum.inl e) ^ 2 ≤ S := fun e ↦ by
      rw [hS]
      exact Finset.single_le_sum (f := fun i ↦ n i ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (Sum.inl e))
    unfold plaqSum
    linarith only [h2 (p.1, p.2.1.1), h2 (shiftSite4D p.1 p.2.1.1, p.2.1.2),
      h2 (shiftSite4D p.1 p.2.1.2, p.2.1.1), h2 (p.1, p.2.1.2)]
  have h2 : Mid (fun s ↦ plaquetteHolonomy4D (fieldOf (x s)) p) (4 * √(plaqSum n p)) := by
    obtain ⟨p1, p2, p3, p4⟩ := link_le_plaq (n := n) p
    exact mid_plaquette (mid_mono (hx (Sum.inl (p.1, p.2.1.1))) p1)
      (mid_mono (hx (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2))) p2)
      (mid_mono (hx (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1))) p3)
      (mid_mono (hx (Sum.inl (p.1, p.2.1.2))) p4)
  have h3 : 4 * √(plaqSum n p) ≤ 1 := by
    have h4 := Real.sqrt_le_sqrt h1
    have h5 : √(4 * S) = 2 * √S := by
      have e : (4 : ℝ) * S = 2 ^ 2 * S := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [h5, hS] at h4
    linarith only [h4, hρ]
  have h4 := abs_second_dev_le h2 h3
  rw [mul_pow, Real.sq_sqrt (plaqSum_nonneg p)] at h4
  rw [second_const_mul κ fun s ↦ ‖quat (plaquetteHolonomy4D (fieldOf (x s)) p) - 1‖ ^ 2, abs_mul,
    abs_of_nonneg hκ, ← hS]
  have h5 := mul_le_mul_of_nonneg_left (h4.trans (by linarith only [h1] :
    7 * (4 ^ 2 * plaqSum n p) ≤ 448 * S)) hκ
  linarith only [h5]

/-- **THE TERM OF ONE FRAME THAT IS HELD.** -/
theorem boundedSecond_own {b : ℝ} (hb : 0 ≤ b) (L : ℕ) (w : Site4D Nf)
    (x₁ : StepCell Nf Nc → SU2Group) :
    BoundedSecond (fun x : StepCell Nf Nc → SU2Group ↦
      b * ‖quat (framesOf x (coarseOf L w, w)) - 1‖ ^ 2) x₁ (7 * b) := by
  refine ⟨1, one_pos, fun x n _ hn hx hρ ↦ ?_⟩
  have h1 := cell_le_root n (Sum.inr (coarseOf L w, w))
  have h2 := abs_second_dev_le (hx (Sum.inr (coarseOf L w, w))) (h1.trans hρ)
  have h3 : n (Sum.inr (coarseOf L w, w)) ^ 2 ≤ ∑ i, n i ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ n i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  rw [second_const_mul b fun s ↦ ‖quat (framesOf (x s) (coarseOf L w, w)) - 1‖ ^ 2, abs_mul,
    abs_of_nonneg hb]
  have h4 : b * |second fun s ↦ ‖quat (framesOf (x s) (coarseOf L w, w)) - 1‖ ^ 2| ≤
      b * (7 * ∑ i, n i ^ 2) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
    (by norm_num : (0 : ℝ) ≤ 7))) hb
  linarith only [h4]

end Simple

/-! ## 3. The frames of a coarse site and the law of a coarse link, with their normalisers -/

section Normalised

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

theorem cost_le {K F G c S : ℝ} (hK : 0 ≤ K) (h : F ≤ G) (hG : 0 ≤ G) (hc : c ^ 2 ≤ S) :
    K * (F * c ^ 2) ≤ K * G * S := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h hc (sq_nonneg c) hG) hK

/-- A step that is small against the sharpness. -/
theorem small_step {K c : ℝ} (hK : 0 ≤ K) (c0 : 0 ≤ c) (h : c ≤ 1 / (41 + 5 * K)) :
    c * (4 + c) * K ≤ 1 ∧ (41 + 4 * K) * c ^ 2 ≤ 1 := by
  have k1 : c * (41 + 5 * K) ≤ 1 := (le_div_iff₀ (by positivity)).mp h
  have j1 : 0 ≤ c * K := mul_nonneg c0 hK
  have k2 : c ≤ 1 := by linarith only [k1, j1, c0]
  have j2 : c * (c * K) ≤ 1 * (c * K) := mul_le_mul_of_nonneg_right k2 j1
  have j3 : c * (c * (41 + 5 * K)) ≤ c * 1 := mul_le_mul_of_nonneg_left k1 c0
  have j4 : 0 ≤ c * (c * K) := mul_nonneg c0 j1
  exact ⟨by linarith only [k1, j1, j2, c0], by linarith only [j3, j4, k2]⟩

/-- **THE TERM OF ONE COARSE SITE.** If the mean of the energy of the frames of the site under its
own weight, the sharpness counted, is at most `B`, then the second differences are at most the
sharpness times the number of the links of the cube times `64 + 17 B`. -/
theorem boundedSecond_site (L : ℕ) {m B : ℝ} (hm : 1 ≤ m) (y : Site4D Nc)
    {x₁ : StepCell Nf Nc → SU2Group}
    (hB : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ (cubeLinks L y) (fieldOf x₁) q)
      (fun q ↦ m * siteEnergy χ (cubeLinks L y) (fieldOf x₁) q) ≤ B) :
    BoundedSecond (fun x : StepCell Nf Nc → SU2Group ↦ m * siteEnergy χ (cubeLinks L y)
      (fieldOf x) (framesAt (framesOf x) y) +
        Real.log (siteNorm χ m (cubeLinks L y) (fieldOf x))) x₁
        ((cubeLinks L y : Finset (Link4D Nf)).card * m * (64 + 17 * B)) := by
  classical
  have m0 : 0 ≤ m := zero_le_one.trans hm
  obtain ⟨E, hE⟩ : ∃ E, E = gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ (cubeLinks L y)
      (fieldOf x₁) q) (siteEnergy χ (cubeLinks L y) (fieldOf x₁)) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by
    rw [hE]
    exact meanEnergy_nonneg m _ _
  have E1 : m * E ≤ B := by
    rw [hE, ← gibbsMean_const_mul]
    exact hB
  have E2 : E ≤ m * E := by
    have h := mul_le_mul_of_nonneg_right hm E0
    linarith only [h]
  have E3 : 2 * √E ≤ 1 + E := by
    have h := sq_nonneg (√E - 1)
    have h' := Real.sq_sqrt E0
    linarith only [h, h']
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (cubeLinks L y : Finset (Link4D Nf)).card * m := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (Nat.cast_nonneg _) m0
  refine ⟨1 / (41 + 5 * K), by positivity, fun x n hx1 _ hx hρ ↦ ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = siteNumber L n y := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by
    rw [hc]
    exact siteNumber_nonneg y
  have c1 : c ≤ 1 / (41 + 5 * K) := by
    rw [hc]
    exact (Real.sqrt_le_sqrt (cellSum_le_all y)).trans hρ
  have c2 : c ^ 2 ≤ ∑ i, n i ^ 2 := by
    rw [hc, sq_siteNumber]
    exact cellSum_le_all y
  obtain ⟨k1, k2⟩ := small_step K0 c0 c1
  have hU : ∀ e ∈ cubeLinks L y, Mid (fun i ↦ fieldOf (x i) e) c := fun e he ↦ by
    rw [hc]
    exact mid_mono (hx (Sum.inl e)) (link_le_siteNumber he)
  have hq : ∀ e ∈ cubeLinks L y,
      Mid (fun i ↦ framedLink (fieldOf (x i)) (framesAt (framesOf (x i)) y) e) (3 * c) :=
    fun e he ↦ by
      obtain ⟨h1, h2⟩ : NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) :=
        (Finset.mem_filter.mp he).2
      rw [hc]
      exact mid_framedLink (mid_mono (hx (Sum.inl e)) (link_le_siteNumber he))
        (mid_mono (hx (Sum.inr (y, e.1))) (frame_le_siteNumber h1))
        (mid_mono (hx (Sum.inr (y, shiftSite4D e.1 e.2))) (frame_le_siteNumber h2))
  have hmean : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ (cubeLinks L y)
      (fieldOf (x 1)) q) (siteEnergy χ (cubeLinks L y) (fieldOf (x 1))) ≤ √E ^ 2 := by
    rw [hx1, Real.sq_sqrt E0, hE]
  have h_up := second_frames_le m0 (U := fun i ↦ fieldOf (x i))
    (q := fun i ↦ framesAt (framesOf (x i)) y) c0 hU hq (η := 2) (fun e _ ↦ dev_le_two _)
    (Real.sqrt_nonneg E) hmean (by
      rw [← hK]
      exact k1)
  have h_lo := second_frames_ge m0 (U := fun i ↦ fieldOf (x i))
    (q := fun i ↦ framesAt (framesOf (x i)) y) (fun i ↦ framesAt (framesOf (x i)) y)
    (C := fun _ ↦ 3 * c) (η := 2) (θ := 0) le_rfl zero_le_one hq hq (fun e _ ↦ dev_le_two _)
    (Real.sqrt_nonneg E) hmean
  simp only [zero_mul, zero_sub, Finset.sum_const, nsmul_eq_mul] at h_lo
  rw [← hK, Real.sq_sqrt E0] at h_up
  rw [← hK]
  have B0 : 0 ≤ 64 + 17 * B := by linarith only [E0, E1, E2]
  have k3 : (41 + 4 * K) * c ^ 2 = 41 * c ^ 2 + 4 * (K * c ^ 2) := by ring
  have k4 : 0 ≤ K * c ^ 2 := mul_nonneg K0 (sq_nonneg c)
  have u1 := cost_le K0 (F := 18 + 18 * 2 + 2 * √E + 16 * (m * E) + (41 + 4 * K) * c ^ 2)
    (G := 64 + 17 * B) (by linarith only [E1, E2, E3, k2]) B0 c2
  have u2 := cost_le K0 (F := 9 * (2 * (2 + √E) + (3 * c) ^ 2 / 2)) (G := 64 + 17 * B)
    (by linarith only [E1, E2, E3, k2, k3, k4, E0]) B0 c2
  refine abs_le.mpr ⟨le_trans ?_ h_lo, h_up.trans u1⟩
  have e1 : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) *
      (m * ((2 * (2 + √E) + (3 * c) ^ 2 / 2) * (3 * c) ^ 2)) =
        K * (9 * (2 * (2 + √E) + (3 * c) ^ 2 / 2) * c ^ 2) := by
    rw [hK]
    ring
  rw [e1]
  exact neg_le_neg u2

theorem lineNumber_le {L : ℕ} (hL : 0 < L) (n : StepCell Nf Nc → ℝ) (ℓ : Link4D Nc) :
    lineNumber L n ℓ ≤ 3 * L * √(∑ i, n i ^ 2) := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ∀ y : Site4D Nc, siteNumber L n y ≤ √(∑ i, n i ^ 2) := fun y ↦
    Real.sqrt_le_sqrt (cellSum_le_all y)
  have h2 := h1 ℓ.1
  have h3 := h1 (shiftSite4D ℓ.1 ℓ.2)
  obtain ⟨s, hs⟩ : ∃ s, s = √(∑ i, n i ^ 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  rw [← hs] at h2 h3 ⊢
  have h4 : ((L : ℝ) + 1) * siteNumber L n ℓ.1 ≤ (L + 1) * s :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : 0 ≤ ((L : ℝ) - 1) * s := mul_nonneg (by linarith only [L1]) s0
  unfold lineNumber
  linarith only [h3, h4, h5]

omit [∀ μ, NeZero (Nc μ)] in
theorem valueEnergy_nonneg {a : ℝ} (ha : 0 ≤ a) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :
    0 ≤ valueEnergy a L (blockWeight L) U r ℓ v := by
  change 0 ≤ ∑ z ∈ starts (blockWeight L) ℓ,
    a * blockWeight L ℓ z * ‖quat (v⁻¹ * framedLine L U r ℓ z) - 1‖ ^ 2
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg (mul_nonneg ha (blockWeight_nonneg L _ z)) (sq_nonneg _)

/-- **THE TERM OF ONE COARSE LINK.** If the mean of the energy of the value under its own weight is
at most `B`, then the second differences are at most the sharpness times `16 + 16 B`, times nine
squares of the side of the block. -/
theorem boundedSecond_link {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) {a B : ℝ} (ha : 0 ≤ a) (V : Link4D Nc → SU2Group) (y : Site4D Nc)
    (ν : Fin 4) {x₁ : StepCell Nf Nc → SU2Group}
    (hB : gibbsMean (probHaar SU2Group)
      (valueEnergy a L (blockWeight L) (fieldOf x₁) (framesOf x₁) (y, ν))
        (valueEnergy a L (blockWeight L) (fieldOf x₁) (framesOf x₁) (y, ν)) ≤ B) :
    BoundedSecond (fun x : StepCell Nf Nc → SU2Group ↦ -Real.log (linkLaw χ a L (blockWeight L)
      (fieldOf x) (framesOf x) (y, ν) (V (y, ν)))) x₁ (a * (16 + 16 * B) * (9 * L ^ 2)) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : ∀ (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group),
      Continuous (valueEnergy a L (blockWeight L) U r ((y, ν) : Link4D Nc)) := fun U r ↦
    continuous_valueEnergy _ _ _ _ _ _
  have B0 : 0 ≤ B := by
    have h := gibbsMean_mono (ν := probHaar SU2Group) (hc (fieldOf x₁) (framesOf x₁))
      (continuous_const (y := (0 : ℝ))) (hc (fieldOf x₁) (framesOf x₁))
      fun v ↦ valueEnergy_nonneg ha L _ _ _ v
    rw [gibbsMean_const (hc _ _)] at h
    exact h.trans hB
  refine ⟨1 / (41 + 5 * a) / (3 * L), by positivity, fun x n hx1 _ hx hρ ↦ ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = lineNumber L n ((y, ν) : Link4D Nc) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by
    rw [hC]
    exact lineNumber_nonneg _
  have c1 := lineNumber_le hL n ((y, ν) : Link4D Nc)
  rw [← hC] at c1
  have c2 : 3 * L * √(∑ i, n i ^ 2) ≤ 1 / (41 + 5 * a) := by
    have h := (le_div_iff₀ (by positivity)).mp hρ
    linarith only [h]
  obtain ⟨k1, k2⟩ := small_step ha C0 (c1.trans c2)
  have c3 : C ^ 2 ≤ 9 * L ^ 2 * ∑ i, n i ^ 2 := by
    have h := pow_le_pow_left₀ C0 c1 2
    rw [mul_pow, Real.sq_sqrt (sum_sq_nonneg n)] at h
    linarith only [h]
  have hW : ∀ z ∈ starts (blockWeight L) ((y, ν) : Link4D Nc),
      Mid (fun s ↦ framedLine L (fieldOf (x s)) (framesOf (x s)) (y, ν) z) C := fun z hz ↦ by
    obtain ⟨b, hb, rfl⟩ := exists_start hL hNf hz
    rw [hC]
    exact mid_line hL hNf h4 hx y ν hb
  have hmean : ∀ z ∈ starts (blockWeight L) ((y, ν) : Link4D Nc), gibbsMean (probHaar SU2Group)
      (valueEnergy a L (blockWeight L) (fieldOf (x 1)) (framesOf (x 1)) (y, ν))
        (fun u ↦ ‖quat (framedLine L (fieldOf (x 1)) (framesOf (x 1)) (y, ν) z) - quat u‖) ≤ 2 :=
    fun z _ ↦ by
      have h2 := gibbsMean_mono (ν := probHaar SU2Group) (hc (fieldOf (x 1)) (framesOf (x 1)))
        (f := fun u ↦ ‖quat (framedLine L (fieldOf (x 1)) (framesOf (x 1)) (y, ν) z) - quat u‖)
        (f' := fun _ ↦ 2) (continuous_const.sub continuous_quat).norm continuous_const
        fun u ↦ dist_quat_le_two _ u
      rwa [gibbsMean_const (hc _ _)] at h2
  have w1 : ∑ z ∈ starts (blockWeight L) (y, ν),
      blockWeight L ((y, ν) : Link4D Nc) (z : Site4D Nf) = 1 := sum_starts_weight hL hNf _
  have w0 : ∀ z : Site4D Nf, 0 ≤ blockWeight L ((y, ν) : Link4D Nc) z := fun z ↦
    blockWeight_nonneg L _ z
  have h_up := second_linkLaw_le ha (V := V (y, ν)) (η := 2) (b := 2) (B := B) w0 w1
    (U := fun s ↦ fieldOf (x s)) (r := fun s ↦ framesOf (x s)) C0 hW
    (fun z _ ↦ dist_quat_le_two _ _) hmean (by
      rw [hx1]
      exact hB) k1
  have h_lo := second_linkLaw_ge ha (V := V (y, ν)) (η := 2) (b := 2) (θ := 0) w0
    (U := fun s ↦ fieldOf (x s)) (r := fun s ↦ framesOf (x s)) (fun _ ↦ 1) (C := C) le_rfl
    zero_le_one hW (fun z hz ↦ by
      simp only [inv_one, one_mul]
      exact hW z hz) (fun z _ ↦ dist_quat_le_two _ _) hmean
  have herr : ∑ z ∈ (starts (blockWeight L) (y, ν) : Finset (Site4D Nf)),
      a * blockWeight L ((y, ν) : Link4D Nc) z * ((2 * (2 + 2) + C ^ 2 / 2) * C ^ 2) =
        a * ((8 + C ^ 2 / 2) * C ^ 2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, w1]
    ring
  rw [zero_mul, zero_sub, herr] at h_lo
  have k3 : 0 ≤ a * C ^ 2 := mul_nonneg ha (sq_nonneg C)
  have k4 := sq_nonneg C
  have u1 := cost_le ha (F := 2 + 2 * 2 + 2 * 2 + 16 * B + (1 + 4 * a) * C ^ 2)
    (G := 16 + 16 * B) (by linarith only [k2, k4]) (by linarith only [B0]) c3
  have u2 := cost_le ha (F := 8 + C ^ 2 / 2) (G := 16 + 16 * B)
    (by linarith only [k2, k3, k4, B0]) (by linarith only [B0]) c3
  have e1 : a * (16 + 16 * B) * (9 * L ^ 2 * ∑ i, n i ^ 2) =
      a * (16 + 16 * B) * (9 * L ^ 2) * ∑ i, n i ^ 2 := by ring
  rw [e1] at u1 u2
  exact abs_le.mpr ⟨(neg_le_neg u2).trans h_lo, h_up.trans u1⟩

/-- The mean energy of the frames of any field is at most four times the sharpness times the number
of the links. -/
theorem meanSite_le {m : ℝ} (hm : 0 ≤ m) (D : Finset (Link4D Nf)) (U : Link4D Nf → SU2Group) :
    gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D U q) (fun q ↦ m * siteEnergy χ D U q) ≤
      4 * (D.card * m) := by
  have h1 : Continuous fun q : Site4D Nf → SU2Group ↦ m * siteEnergy χ D U q :=
    continuous_const.mul (continuous_siteEnergy D U)
  have h2 := gibbsMean_mono (ν := siteHaar Nf) h1 h1
    (continuous_const (y := 4 * ((D.card : ℝ) * m))) fun q ↦ by
      rw [siteEnergy_eq_sum]
      have h3 : ∑ e ∈ D, ‖quat (framedLink U q e) - 1‖ ^ 2 ≤ ∑ _e ∈ D, (4 : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ by
          have h4 := pow_le_pow_left₀ (norm_nonneg _) (dev_le_two (framedLink U q e)) 2
          linarith only [h4]
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hm
      linarith only [h5]
  rwa [gibbsMean_const h1] at h2

/-- The mean energy of the value of a coarse link is at most four times the sharpness. -/
theorem meanValue_le {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) :
    gibbsMean (probHaar SU2Group) (valueEnergy a L (blockWeight L) U r ℓ)
      (valueEnergy a L (blockWeight L) U r ℓ) ≤ 4 * a := by
  have h1 : Continuous (valueEnergy a L (blockWeight L) U r ℓ) :=
    continuous_valueEnergy _ _ _ _ _ _
  have w1 : ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ (z : Site4D Nf) = 1 :=
    sum_starts_weight hL hNf _
  have h2 := gibbsMean_mono (ν := probHaar SU2Group) h1 h1 (continuous_const (y := 4 * a))
    fun v ↦ by
      have h3 : ∑ z ∈ starts (blockWeight L) ℓ,
          a * blockWeight L ℓ z * ‖quat (v⁻¹ * framedLine L U r ℓ z) - 1‖ ^ 2 ≤
          ∑ z ∈ (starts (blockWeight L) ℓ : Finset (Site4D Nf)), a * blockWeight L ℓ z * 4 :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (by
          have h4 := pow_le_pow_left₀ (norm_nonneg _)
            (dev_le_two (v⁻¹ * framedLine L U r ℓ z)) 2
          linarith only [h4]) (mul_nonneg ha (blockWeight_nonneg L _ z))
      rw [← Finset.sum_mul, ← Finset.mul_sum, w1] at h3
      have h5 : valueEnergy a L (blockWeight L) U r ℓ v ≤ a * 1 * 4 := h3
      linarith only [h5]
  rwa [gibbsMean_const h1] at h2

end Normalised

/-! ## 4. From the cells to the charts -/

section Charts

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
  {P : StepCell Nf Nc → SU2Group} {z : StepCell Nf Nc → Tangent2}

/-- The second differences of a function of the cells along a line in the charts, for small
steps. -/
theorem eventually_abs_second_le {Φ : (StepCell Nf Nc → SU2Group) → ℝ} {H : ℝ}
    (h : BoundedSecond Φ (chartPoint P z) H) (hz : ∀ i, ‖z i‖ ≤ 1 / 20)
    (v : StepCell Nf Nc → Tangent2) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |Φ (chartPoint P (z + t • v)) + Φ (chartPoint P (z - t • v)) - 2 * Φ (chartPoint P z)| ≤
        9 / 4 * H * (∑ i, ‖v i‖ ^ 2) * t ^ 2 := by
  obtain ⟨ρ, ρ0, h1⟩ := h
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ‖v i‖ ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have R0 : 0 ≤ √S := Real.sqrt_nonneg S
  have hv : ∀ i, ‖v i‖ ≤ √S := fun i ↦ Real.le_sqrt_of_sq_le (by
    rw [hS]
    exact Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))
  obtain ⟨u, hu⟩ : ∃ u, u = min (1 / 20) (2 / 3 * ρ) := ⟨_, rfl⟩
  have u0 : 0 < u := by
    rw [hu]
    exact lt_min (by norm_num) (by positivity)
  have t0 : 0 < u / (√S + 1) := by positivity
  rw [← hS]
  filter_upwards [Ioc_mem_nhdsGT t0] with t ht
  have t1 : 0 < t := ht.1
  have t2 : t * (√S + 1) ≤ u := (le_div_iff₀ (by positivity)).mp ht.2
  have t3 : t * √S ≤ 1 / 20 := by
    have h2 : u ≤ 1 / 20 := by
      rw [hu]
      exact min_le_left _ _
    linarith only [t2, h2, t1]
  have t4 : t * √S ≤ 2 / 3 * ρ := by
    have h2 : u ≤ 2 / 3 * ρ := by
      rw [hu]
      exact min_le_right _ _
    linarith only [t2, h2, t1]
  have h2 : ∀ i, ‖t • v i‖ ≤ 1 / 20 := fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg t1.le]
    exact (mul_le_mul_of_nonneg_left (hv i) t1.le).trans t3
  have e3 : ∑ i, (3 / 2 * ‖t • v i‖) ^ 2 = 9 / 4 * t ^ 2 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg t1.le]
    ring
  have h3 := h1 (fun s ↦ chartPoint P (z + dir3 s • t • v)) (fun i ↦ 3 / 2 * ‖t • v i‖)
    (by
      change chartPoint P (z + dir3 1 • t • v) = chartPoint P z
      rw [add_dir3_one]) (fun i ↦ by positivity)
    (fun i ↦ mid_mul_const (mid_chartE (x := z i) (v := t • v i)
      ((hz i).trans (by norm_num))
      ((norm_add_le _ _).trans (by linarith only [hz i, h2 i]))
      ((norm_sub_le _ _).trans (by linarith only [hz i, h2 i]))) (P i))
    (by
      rw [e3]
      refine Real.sqrt_le_iff.mpr ⟨ρ0.le, ?_⟩
      have h4 := pow_le_pow_left₀ (mul_nonneg t1.le R0) t4 2
      rw [mul_pow, Real.sq_sqrt S0] at h4
      linarith only [h4])
  have e2 : (second fun s ↦ Φ (chartPoint P (z + dir3 s • t • v))) =
      Φ (chartPoint P (z + t • v)) + Φ (chartPoint P (z - t • v)) - 2 * Φ (chartPoint P z) := by
    simp only [second]
    rw [add_dir3_zero, add_dir3_one, add_dir3_two]
    ring
  rw [e2, e3] at h3
  exact h3.trans (le_of_eq (by ring))

/-- **THE SECOND DERIVATIVES IN THE CHARTS OF A FUNCTION OF THE CELLS** whose second differences are
at most `H`: the form is at most `9 / 4` of `H` times the square of the direction, with both
signs. -/
theorem abs_second_derivative_le {Φ : (StepCell Nf Nc → SU2Group) → ℝ} {H : ℝ}
    (h : BoundedSecond Φ (chartPoint P z) H) (hz : ∀ i, ‖z i‖ ≤ 1 / 20)
    (hΦ : ContDiffAt ℝ 2 (fun z ↦ Φ (chartPoint P z)) z) (v : StepCell Nf Nc → Tangent2) :
    |fderiv ℝ (fderiv ℝ fun z ↦ Φ (chartPoint P z)) z v v| ≤ 9 / 4 * H * ∑ i, ‖v i‖ ^ 2 := by
  have h1 := eventually_abs_second_le h hz v
  refine abs_le.mpr ⟨le_second_derivative hΦ ?_, second_derivative_le hΦ ?_⟩
  · filter_upwards [h1] with t ht
    have h2 := (abs_le.mp ht).1
    linarith only [h2]
  · filter_upwards [h1] with t ht
    exact (abs_le.mp ht).2

/-- The same for the density of Haar measure of one cell. -/
theorem abs_second_derivative_density_le {i : StepCell Nf Nc} (hz : ‖z i‖ ≤ 1 / 20)
    (v : StepCell Nf Nc → Tangent2) :
    |fderiv ℝ (fderiv ℝ fun z : StepCell Nf Nc → Tangent2 ↦
      negLogJac su2Subgroup isClosed_su2Subgroup (z i)) z v v| ≤
        jacFormConst su2Subgroup isClosed_su2Subgroup * ‖v i‖ ^ 2 := by
  have hc : ContDiffAt ℝ 2 (fun z : StepCell Nf Nc → Tangent2 ↦
      negLogJac su2Subgroup isClosed_su2Subgroup (z i)) z :=
    ((contDiffAt_negLogJac (hz.trans (by norm_num))).comp z
      (contDiff_apply ℝ (fun _ : StepCell Nf Nc ↦ Tangent2) i).contDiffAt).of_le (by simp)
  have t0 : 0 < 1 / 20 / (‖v i‖ + 1) := by positivity
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, |negLogJac su2Subgroup isClosed_su2Subgroup ((z + t • v) i) +
      negLogJac su2Subgroup isClosed_su2Subgroup ((z - t • v) i) -
        2 * negLogJac su2Subgroup isClosed_su2Subgroup (z i)| ≤
          jacFormConst su2Subgroup isClosed_su2Subgroup * ‖v i‖ ^ 2 * t ^ 2 := by
    filter_upwards [Ioc_mem_nhdsGT t0] with t ht
    have t1 : 0 < t := ht.1
    have t2 : t * (‖v i‖ + 1) ≤ 1 / 20 := (le_div_iff₀ (by positivity)).mp ht.2
    have h2 : ‖t • v i‖ ≤ 1 / 20 := by
      rw [norm_smul, Real.norm_of_nonneg t1.le]
      linarith only [t2, t1]
    have h3 := abs_negLogJac_second_difference_le su2Subgroup isClosed_su2Subgroup
      (u := z i) (v := t • v i) ((norm_add_le _ _).trans (by linarith only [hz, h2]))
      ((norm_sub_le _ _).trans (by linarith only [hz, h2]))
    rw [norm_smul, Real.norm_of_nonneg t1.le] at h3
    exact h3.trans (le_of_eq (by ring))
  refine abs_le.mpr ⟨le_second_derivative hc ?_, second_derivative_le hc ?_⟩
  · filter_upwards [h1] with t ht
    have h2 := (abs_le.mp ht).1
    linarith only [h2]
  · filter_upwards [h1] with t ht
    exact (abs_le.mp ht).2

end Charts

end

end Aperanton.EveryTermOfTheBlockPotentialHasSecondDerivativesBoundedFromBothSides4D
