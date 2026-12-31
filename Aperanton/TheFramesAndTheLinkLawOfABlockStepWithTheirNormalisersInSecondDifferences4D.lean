/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
import Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStepOverWilsonsWeight4D
import Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
/-!
# The frames and the link law of a block step with their normalisers in second differences

Namespace `Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D`.

## What it binds

One block step in SU(2) with frames over a coarse field. `siteEnergy χ D U q` is the energy of the
frames `q` of one coarse site on the links `D` of its cube, `siteNorm χ m D U` the integral of
`exp (-m siteEnergy)` over the frames (root 3002). `linkLaw χ a L w U r ℓ v` is the law of the value
`v` of the coarse link `ℓ`: the weight of the framed lines with the sharpness `a`, divided by its
integral over `v` (root 2964). `valueEnergy` is the sum of the squares of the distances of the
value from the lines, `defects` the sum of the squares of the distances of a family from the unit.
Three fields and frames, the places `0`, `1`, `2`, are read, with `second`, `Mid` and `ends` of
`SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D`.

## What it proves

1. `second_log_defects_ge`: the logarithm of the integral of the weight of such a sum of squares has
   a second difference of at least minus half the squares of the changes, read at shifted places.
2. `siteNorm_eq`, `neg_log_linkLaw`: the two normalisers of a block step are such integrals.
3. `second_log_siteNorm_ge`: the normaliser of the frames against ANY three families of frames.
4. `second_frames_ge`: THE FRAMES OF ONE COARSE SITE WITH THEIR NORMALISER. Their energy and the
   logarithm of the normaliser have a second difference of at least any part `θ` of half the
   sharpness times the sum of `|δ G^q| ^ 2 - |δ G^f| ^ 2`, the changes of the links in the frames
   `q` and in any other frames `f`, up to terms with the defects.
5. `second_linkLaw_ge`: THE LAW OF ONE COARSE LINK WITH ITS NORMALISER, the same with the lines and
   any three values `k i`.

## The proof

The shift of the frames by `f i (f 1)⁻¹` keeps Haar measure, and in the shifted frames a link is the
link in the frames `f i` between two elements that are the same for all three places. So the
inequality of Gibbs gives the changes in the frames `f`. With `f = q` the lower bound is zero up to
the defects; a part `θ` of the first inequality and `1 - θ` of the second one give the statement.

## The row

For a held normaliser the frames alone are convex; the normaliser takes away exactly what a change
of the frames can undo. What stays is the change of the links in the best frames, which the
plaquettes pay.

## The constants at the values the hypotheses force

The error of a link is `m (2 (η + b) + C ^ 2 / 2) C ^ 2`. AGAINST THE QUANTITY IT STANDS BESIDE:
`m |δ G^q| ^ 2 / 2` is of the order `m C ^ 2`, so `η` and `b` have to be small: `η` is the distance
of the framed links from the unit, `b` the root of the mean energy of the frames, of the order
`m^(-1/2)` with a power of the side of the cube.

## The controls

Three equal fields and frames: all sides are zero. The forged claim leaves the other family out: two
halves of the lines that move against each other keep the integral over the value equal to the
weight at the held one to the first order, and the second difference is of a smaller order than the
squares of the changes.

## The field it works towards

The convexity of the potential of one block step over the weight of Wilson in all links and frames,
which the exchange of outsides at every level asks (roots 2982, 3002) in the second hypothesis of
the end theorem of SU(2) (root 2935).

## The names it supplies

`second_dev_ge`; `second_dev_le`; `defects`; `continuous_defects`; `second_log_defects_ge`;
`second_place_add_ge`; `siteEnergy_eq_sum`; `siteEnergy_eq_defects`; `framedLink_shift`;
`continuous_framedLink_right`; `siteHaar`; `siteNorm_eq`; `gibbsMean_framedLink_le`;
`second_log_siteNorm_ge`; `second_frames_ge`; `norm_quat_inv_mul_sub_one`; `starts`; `mem_starts`;
`valueEnergy`; `linePull_eq_sub`; `continuous_valueEnergy`; `neg_log_linkLaw`; `second_linkLaw_ge`.

## The domain of the statements

Every torus; every finite set of links; every sharpness that is at least zero; every three fields
and families of frames whose links and lines are triples.
-/

set_option autoImplicit false

namespace Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D



noncomputable section

open MeasureTheory
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  linePull linkLaw)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink
  charPlaq_one_eq)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D (continuous_quat
  norm_quat_sub_sq)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. Energies that are sums of squares of distances from the unit -/

section Defects

theorem second_dev_ge {g : Fin 3 → SU2Group} {e : ℝ} (hg : Mid g e) :
    ends g ^ 2 / 2 - 2 * ‖quat (g 1) - 1‖ * e ^ 2 ≤ second fun i ↦ ‖quat (g i) - 1‖ ^ 2 := by
  have h := second_sq_dist_ge hg 1
  simpa only [quat_one, norm_sub_rev (1 : ℍ)] using h

theorem second_dev_le {g : Fin 3 → SU2Group} {e : ℝ} (hg : Mid g e) :
    second (fun i ↦ ‖quat (g i) - 1‖ ^ 2) ≤
      ends g ^ 2 / 2 + e ^ 4 / 2 + 2 * ‖quat (g 1) - 1‖ * e ^ 2 := by
  have h := second_sq_dist_le hg 1
  simpa only [quat_one, norm_sub_rev (1 : ℍ)] using h

variable {ι S : Type*}

/-- THE ENERGY of a family of elements of SU(2) that depend on `y`: the sum of the squares of their
distances from the unit, with the weights `w`. -/
def defects (A : Finset ι) (w : ι → ℝ) (g : ι → S → SU2Group) (y : S) : ℝ :=
  ∑ a ∈ A, w a * ‖quat (g a y) - 1‖ ^ 2

variable [TopologicalSpace S] {A : Finset ι} {w : ι → ℝ}

theorem continuous_defects {g : ι → S → SU2Group} (hg : ∀ a, Continuous (g a)) :
    Continuous (defects A w g) := by
  have h : defects A w g = fun y ↦ ∑ a ∈ A, w a * ‖quat (g a y) - 1‖ ^ 2 := rfl
  rw [h]
  exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul
    (((continuous_quat.comp (hg a)).sub continuous_const).norm.pow 2)

variable [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] {ν : Measure S}
  [IsProbabilityMeasure ν]

/-- **THE LOGARITHM OF THE INTEGRAL OF THE WEIGHT OF SUCH AN ENERGY, FROM BELOW.** Three families
`g i` are read at three shifted places `σ i y`. If there every member is a triple with the number
`c a` whose two ends have the distance `d a` for all `y`, and the mean distance from the unit of
the middle members is at most `b`, then the second difference of the logarithm is at least minus
the sum of `d a ^ 2 / 2`, up to terms with `c a ^ 2`. -/
theorem second_log_defects_ge (hw : ∀ a ∈ A, 0 ≤ w a) {g : Fin 3 → ι → S → SU2Group}
    (hg : ∀ i a, Continuous (g i a)) {σ : Fin 3 → S → S} (hσ : ∀ i, Continuous (σ i))
    (hm : ∀ i, MeasurePreserving (σ i) ν ν) (h1 : ∀ y, σ 1 y = y) {c d : ι → ℝ} {b : ℝ}
    (hc : ∀ a ∈ A, ∀ y, Mid (fun i ↦ g i a (σ i y)) (c a))
    (hd : ∀ a ∈ A, ∀ y, ends (fun i ↦ g i a (σ i y)) = d a)
    (hb : ∀ a ∈ A, gibbsMean ν (defects A w (g 1)) (fun y ↦ ‖quat (g 1 a y) - 1‖) ≤ b) :
    -∑ a ∈ A, w a * (d a ^ 2 / 2 + c a ^ 4 / 2 + 2 * b * c a ^ 2) ≤
      second fun i ↦ Real.log (∫ y, Real.exp (-defects A w (g i) y) ∂ν) := by
  have hE : ∀ i, Continuous (defects A w (g i)) := fun i ↦ continuous_defects (hg i)
  refine le_trans (neg_le_neg ?_) (second_log_weight_ge hE hσ hm h1)
  have hn : ∀ a, Continuous fun y ↦ ‖quat (g 1 a y) - 1‖ := fun a ↦
    ((continuous_quat.comp (hg 1 a)).sub continuous_const).norm
  have h2 : ∀ y, (second fun i ↦ defects A w (g i) (σ i y)) ≤
      ∑ a ∈ A, (w a * (d a ^ 2 / 2 + c a ^ 4 / 2) +
        w a * (2 * c a ^ 2) * ‖quat (g 1 a y) - 1‖) := fun y ↦ by
    have h3 : (second fun i ↦ defects A w (g i) (σ i y)) =
        ∑ a ∈ A, w a * second fun i ↦ ‖quat (g i a (σ i y)) - 1‖ ^ 2 := by
      have h4 : (fun i ↦ defects A w (g i) (σ i y)) =
          fun i ↦ ∑ a ∈ A, w a * ‖quat (g i a (σ i y)) - 1‖ ^ 2 := rfl
      rw [h4, second_sum A fun i a ↦ w a * ‖quat (g i a (σ i y)) - 1‖ ^ 2]
      exact Finset.sum_congr rfl fun a _ ↦ second_const_mul (w a) _
    rw [h3]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have h4 : (second fun i ↦ ‖quat (g i a (σ i y)) - 1‖ ^ 2) ≤
        d a ^ 2 / 2 + c a ^ 4 / 2 + 2 * ‖quat (g 1 a y) - 1‖ * c a ^ 2 := by
      have h5 := second_dev_le (hc a ha y)
      rw [hd a ha y] at h5
      simpa only [h1] using h5
    refine (mul_le_mul_of_nonneg_left h4 (hw a ha)).trans (le_of_eq ?_)
    ring
  have h3 : Continuous fun y ↦ second fun i ↦ defects A w (g i) (σ i y) := by
    have h4 : ∀ i, Continuous fun y ↦ defects A w (g i) (σ i y) := fun i ↦ (hE i).comp (hσ i)
    exact ((h4 0).add (h4 2)).sub ((h4 1).add (h4 1))
  have h4 : ∀ a, Continuous fun y ↦ w a * (d a ^ 2 / 2 + c a ^ 4 / 2) +
      w a * (2 * c a ^ 2) * ‖quat (g 1 a y) - 1‖ := fun a ↦
    continuous_const.add (continuous_const.mul (hn a))
  refine (gibbsMean_mono (ν := ν) (hE 1) h3 (continuous_finsetSum _ fun a _ ↦ h4 a) h2).trans ?_
  rw [gibbsMean_sum (ν := ν) (hE 1) A h4]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have h5 : gibbsMean ν (defects A w (g 1)) (fun y ↦ w a * (d a ^ 2 / 2 + c a ^ 4 / 2) +
      w a * (2 * c a ^ 2) * ‖quat (g 1 a y) - 1‖) =
      w a * (d a ^ 2 / 2 + c a ^ 4 / 2) + w a * (2 * c a ^ 2) *
        gibbsMean ν (defects A w (g 1)) fun y ↦ ‖quat (g 1 a y) - 1‖ := by
    have k1 : Continuous fun _ : S ↦ w a * (d a ^ 2 / 2 + c a ^ 4 / 2) := continuous_const
    have k2 : Continuous fun y ↦ w a * (2 * c a ^ 2) * ‖quat (g 1 a y) - 1‖ :=
      continuous_const.mul (hn a)
    rw [gibbsMean_add (ν := ν) (hE 1) k1 k2, gibbsMean_const (hE 1), gibbsMean_const_mul]
  rw [h5]
  have h6 : 0 ≤ w a * (2 * c a ^ 2) := mul_nonneg (hw a ha) (by positivity)
  have h7 := mul_le_mul_of_nonneg_left (hb a ha) h6
  linarith

/-- **AN ENERGY AT ONE PLACE WITH A NUMBER THAT IS BOUNDED FROM BELOW IN TWO WAYS.** The place is
read by triples `p i a` near the unit. If the number `x` is at least minus half the sum of the
squares `d a ^ 2`, and also at least minus half the sum of the squares of the distances of the ends
of the triples, both up to the same terms, then the energy and `x` have together a second difference
of at least any part `θ` of the difference of the two sums. -/
theorem second_place_add_ge (hw : ∀ a ∈ A, 0 ≤ w a) {p : Fin 3 → ι → SU2Group} {c d : ι → ℝ}
    {η b θ x : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp : ∀ a ∈ A, Mid (fun i ↦ p i a) (c a))
    (hη : ∀ a ∈ A, ‖quat (p 1 a) - 1‖ ≤ η)
    (h1 : -∑ a ∈ A, w a * (d a ^ 2 / 2 + c a ^ 4 / 2 + 2 * b * c a ^ 2) ≤ x)
    (h2 : -∑ a ∈ A, w a * (ends (fun i ↦ p i a) ^ 2 / 2 + c a ^ 4 / 2 + 2 * b * c a ^ 2) ≤ x) :
    θ * ∑ a ∈ A, w a / 2 * (ends (fun i ↦ p i a) ^ 2 - d a ^ 2) -
        ∑ a ∈ A, w a * ((2 * (η + b) + c a ^ 2 / 2) * c a ^ 2) ≤
      second (fun i ↦ ∑ a ∈ A, w a * ‖quat (p i a) - 1‖ ^ 2) + x := by
  have h3 : ∑ a ∈ A, w a * (ends (fun i ↦ p i a) ^ 2 / 2 - 2 * η * c a ^ 2) ≤
      second fun i ↦ ∑ a ∈ A, w a * ‖quat (p i a) - 1‖ ^ 2 := by
    rw [second_sum A fun i a ↦ w a * ‖quat (p i a) - 1‖ ^ 2]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [second_const_mul (w a) fun i ↦ ‖quat (p i a) - 1‖ ^ 2]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (second_dev_ge (hp a ha))) (hw a ha)
    have h4 := mul_le_mul_of_nonneg_right (hη a ha) (sq_nonneg (c a))
    linarith
  have h4 : ∀ d' : ι → ℝ, -∑ a ∈ A, w a * (d' a ^ 2 / 2 + c a ^ 4 / 2 + 2 * b * c a ^ 2) ≤ x →
      ∑ a ∈ A, w a / 2 * (ends (fun i ↦ p i a) ^ 2 - d' a ^ 2) -
        ∑ a ∈ A, w a * ((2 * (η + b) + c a ^ 2 / 2) * c a ^ 2) ≤
          second (fun i ↦ ∑ a ∈ A, w a * ‖quat (p i a) - 1‖ ^ 2) + x := fun d' h5 ↦ by
    refine le_trans (le_of_eq ?_) (add_le_add h3 h5)
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have h5 := h4 (fun a ↦ ends fun i ↦ p i a) h2
  simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_sub] at h5
  exact part_le_of_le (h4 d h1) h5 hθ hθ1

end Defects

/-! ## 2. The frames of one coarse site with their normaliser -/

section Frames

variable {Nf : Fin 4 → ℕ}

/-- The energy of the frames of a coarse site is a sum of squares. -/
theorem siteEnergy_eq_sum (D : Finset (Link4D Nf)) (U : Link4D Nf → SU2Group)
    (q : Site4D Nf → SU2Group) :
    siteEnergy χ D U q = ∑ e ∈ D, ‖quat (framedLink U q e) - 1‖ ^ 2 := by
  unfold siteEnergy
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [charPlaq_one_eq, charPlaq_eq_two_sub]
  unfold framedLink
  ring

theorem siteEnergy_eq_defects (m : ℝ) (D : Finset (Link4D Nf)) (U : Link4D Nf → SU2Group)
    (q : Site4D Nf → SU2Group) : m * siteEnergy χ D U q =
      defects D (fun _ ↦ m) (fun e (q : Site4D Nf → SU2Group) ↦ framedLink U q e) q := by
  rw [siteEnergy_eq_sum, Finset.mul_sum]
  rfl

/-- A link read in shifted frames: the shift takes the frames `f` of the middle to the frames `f` of
the place `i`. -/
theorem framedLink_shift (U : Link4D Nf → SU2Group) (f f' q : Site4D Nf → SU2Group)
    (e : Link4D Nf) : framedLink U (fun x ↦ f x * (f' x)⁻¹ * q x) e =
      (q e.1)⁻¹ * f' e.1 * framedLink U f e *
        ((f' (shiftSite4D e.1 e.2))⁻¹ * q (shiftSite4D e.1 e.2)) := by
  unfold framedLink
  group

theorem continuous_framedLink_right (U : Link4D Nf → SU2Group) (e : Link4D Nf) :
    Continuous fun q : Site4D Nf → SU2Group ↦ framedLink U q e :=
  ((continuous_apply e.1).inv.mul continuous_const).mul (continuous_apply _)

variable [∀ μ, NeZero (Nf μ)]

/-- The Haar probability on the frames of one coarse site. -/
abbrev siteHaar (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] : Measure (Site4D Nf → SU2Group) :=
  Measure.pi fun _ ↦ probHaar SU2Group

theorem siteNorm_eq (m : ℝ) (D : Finset (Link4D Nf)) (U : Link4D Nf → SU2Group) :
    siteNorm χ m D U = ∫ q, Real.exp (-defects D (fun _ ↦ m)
      (fun e (q : Site4D Nf → SU2Group) ↦ framedLink U q e) q) ∂siteHaar Nf := by
  unfold siteNorm
  simp only [siteEnergy_eq_defects]

/-- The mean distance from the unit of one framed link is at most the root of the mean energy. -/
theorem gibbsMean_framedLink_le {m : ℝ} {D : Finset (Link4D Nf)} {U : Link4D Nf → SU2Group}
    {b : ℝ} (hb : 0 ≤ b) (hmean : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D U q)
      (siteEnergy χ D U) ≤ b ^ 2) {e : Link4D Nf} (he : e ∈ D) :
    gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D U q)
      (fun q ↦ ‖quat (framedLink U q e) - 1‖) ≤ b := by
  have hn : Continuous fun q : Site4D Nf → SU2Group ↦ ‖quat (framedLink U q e) - 1‖ :=
    ((continuous_quat.comp (continuous_framedLink_right U e)).sub continuous_const).norm
  have hE : Continuous fun q : Site4D Nf → SU2Group ↦ siteEnergy χ D U q := by
    simp only [siteEnergy_eq_sum]
    exact continuous_finsetSum _ fun e _ ↦
      ((continuous_quat.comp (continuous_framedLink_right U e)).sub continuous_const).norm.pow 2
  have hmE : Continuous fun q : Site4D Nf → SU2Group ↦ m * siteEnergy χ D U q :=
    continuous_const.mul hE
  have h1 := sq_gibbsMean_le (ν := siteHaar Nf) hmE hn
  have h2 : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D U q)
      (fun q ↦ ‖quat (framedLink U q e) - 1‖ ^ 2) ≤
      gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D U q) (siteEnergy χ D U) :=
    gibbsMean_mono hmE (hn.pow 2) hE fun q ↦ by
      rw [siteEnergy_eq_sum]
      exact Finset.single_le_sum (f := fun e ↦ ‖quat (framedLink U q e) - 1‖ ^ 2)
        (fun e _ ↦ sq_nonneg _) he
  exact le_of_sq_le_sq ((h1.trans h2).trans hmean) hb

/-- **THE NORMALISER OF THE FRAMES OF ONE COARSE SITE.** Along three fields `U i` the logarithm of
the integral of the weight of the frames has a second difference of at least minus half the
sharpness times the squares of the changes of the links, read in ANY three families of frames
`f i`. -/
theorem second_log_siteNorm_ge {m : ℝ} (hm : 0 ≤ m) {D : Finset (Link4D Nf)}
    {U : Fin 3 → Link4D Nf → SU2Group} (f : Fin 3 → Site4D Nf → SU2Group) {C : Link4D Nf → ℝ}
    {b : ℝ} (hf : ∀ e ∈ D, Mid (fun i ↦ framedLink (U i) (f i) e) (C e)) (hb : 0 ≤ b)
    (hmean : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D (U 1) q)
      (siteEnergy χ D (U 1)) ≤ b ^ 2) :
    -∑ e ∈ D, m * (ends (fun i ↦ framedLink (U i) (f i) e) ^ 2 / 2 + C e ^ 4 / 2 +
      2 * b * C e ^ 2) ≤ second fun i ↦ Real.log (siteNorm χ m D (U i)) := by
  have h1 : (fun q ↦ m * siteEnergy χ D (U 1) q) = defects D (fun _ ↦ m)
      (fun e (q : Site4D Nf → SU2Group) ↦ framedLink (U 1) q e) :=
    funext fun q ↦ siteEnergy_eq_defects m D (U 1) q
  have h2 : ∀ i (q : Site4D Nf → SU2Group) e,
      framedLink (U i) (fun x ↦ f i x * (f 1 x)⁻¹ * q x) e =
        (q e.1)⁻¹ * f 1 e.1 * framedLink (U i) (f i) e *
          ((f 1 (shiftSite4D e.1 e.2))⁻¹ * q (shiftSite4D e.1 e.2)) := fun i q e ↦
    framedLink_shift (U i) (f i) (f 1) q e
  have h3 := second_log_defects_ge (ν := siteHaar Nf) (A := D) (w := fun _ ↦ m)
    (g := fun i e q ↦ framedLink (U i) q e)
    (σ := fun i q x ↦ f i x * (f 1 x)⁻¹ * q x) (c := C)
    (d := fun e ↦ ends fun i ↦ framedLink (U i) (f i) e) (b := b) (fun _ _ ↦ hm)
    (fun i e ↦ continuous_framedLink_right (U i) e)
    (fun i ↦ continuous_pi fun x ↦ continuous_const.mul (continuous_apply x))
    (fun i ↦ measurePreserving_pi (fun _ ↦ probHaar SU2Group) (fun _ ↦ probHaar SU2Group)
      (f := fun (x : Site4D Nf) (u : SU2Group) ↦ f i x * (f 1 x)⁻¹ * u) fun x ↦
        measurePreserving_mul_left (probHaar SU2Group) (f i x * (f 1 x)⁻¹))
    (fun q ↦ funext fun x ↦ by simp only [mul_inv_cancel, one_mul])
    (fun e he q ↦ by
      simp only [h2]
      exact mid_mul_const (mid_const_mul _ (hf e he)) _)
    (fun e _ q ↦ by
      simp only [h2]
      rw [ends_mul_const, ends_const_mul])
    (fun e he ↦ by
      rw [← h1]
      exact gibbsMean_framedLink_le hb hmean he)
  simp only [siteNorm_eq]
  exact h3

/-- **THE FRAMES OF ONE COARSE SITE WITH THEIR NORMALISER.** Let `q i` be frames over three fields
`U i` and let `f i` be any other frames over them. The energy of the frames `q i` and the logarithm
of its normaliser have together a second difference of at least any part `θ` of half the sharpness
times the sum over the links of `|δ G^q| ^ 2 - |δ G^f| ^ 2`, the changes of the links read in the
two families; up to terms that hold the distance of the links from the unit times the square of the
numbers of the triples. -/
theorem second_frames_ge {m : ℝ} (hm : 0 ≤ m) {D : Finset (Link4D Nf)}
    {U : Fin 3 → Link4D Nf → SU2Group} {q : Fin 3 → Site4D Nf → SU2Group}
    (f : Fin 3 → Site4D Nf → SU2Group) {C : Link4D Nf → ℝ} {η b θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hq : ∀ e ∈ D, Mid (fun i ↦ framedLink (U i) (q i) e) (C e))
    (hf : ∀ e ∈ D, Mid (fun i ↦ framedLink (U i) (f i) e) (C e))
    (hη : ∀ e ∈ D, ‖quat (framedLink (U 1) (q 1) e) - 1‖ ≤ η) (hb : 0 ≤ b)
    (hmean : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D (U 1) q)
      (siteEnergy χ D (U 1)) ≤ b ^ 2) :
    θ * ∑ e ∈ D, m / 2 * (ends (fun i ↦ framedLink (U i) (q i) e) ^ 2 -
      ends (fun i ↦ framedLink (U i) (f i) e) ^ 2) -
        ∑ e ∈ D, m * ((2 * (η + b) + C e ^ 2 / 2) * C e ^ 2) ≤
      second fun i ↦ m * siteEnergy χ D (U i) (q i) + Real.log (siteNorm χ m D (U i)) := by
  have h1 : (fun i ↦ m * siteEnergy χ D (U i) (q i)) =
      fun i ↦ ∑ e ∈ D, m * ‖quat (framedLink (U i) (q i) e) - 1‖ ^ 2 := funext fun i ↦ by
    rw [siteEnergy_eq_sum, Finset.mul_sum]
  rw [second_add (fun i ↦ m * siteEnergy χ D (U i) (q i))
    fun i ↦ Real.log (siteNorm χ m D (U i)), h1]
  exact second_place_add_ge (p := fun i e ↦ framedLink (U i) (q i) e)
    (d := fun e ↦ ends fun i ↦ framedLink (U i) (f i) e) (fun _ _ ↦ hm) hθ hθ1 hq hη
    (second_log_siteNorm_ge hm f hf hb hmean) (second_log_siteNorm_ge hm q hq hb hmean)

end Frames

/-! ## 3. The law of one coarse link with its normaliser -/

section LinkLaw

theorem norm_quat_inv_mul_sub_one (v W : SU2Group) :
    ‖quat (v⁻¹ * W) - 1‖ = ‖quat W - quat v‖ := by
  have h : quat (v⁻¹ * W) - 1 = quat v⁻¹ * (quat W - quat v) := by
    rw [mul_sub, ← quat_mul, ← quat_mul, inv_mul_cancel, quat_one]
  rw [h, norm_mul, norm_quat, one_mul]

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

open Classical in
/-- The starts of the lines of a coarse link that have a weight. -/
def starts (w : Link4D Nc → Site4D Nf → ℝ) (ℓ : Link4D Nc) : Finset (Site4D Nf) :=
  Finset.univ.filter fun z ↦ w ℓ z ≠ 0

theorem mem_starts {w : Link4D Nc → Site4D Nf → ℝ} {ℓ : Link4D Nc} {z : Site4D Nf} :
    z ∈ starts w ℓ ↔ w ℓ z ≠ 0 := by
  simp [starts]

/-- THE ENERGY OF THE VALUE `v` OF A COARSE LINK: the sum of the squares of its distances from the
framed lines, with the weights of the lines times the sharpness `a`. -/
def valueEnergy (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) : SU2Group → ℝ :=
  defects (starts w ℓ) (fun z ↦ a * w ℓ z) fun z u ↦ u⁻¹ * framedLine L U r ℓ z

theorem linePull_eq_sub (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc)
    (v : SU2Group) : a * linePull χ L w U r ℓ v =
      2 * a * ∑ z, w ℓ z - valueEnergy a L w U r ℓ v := by
  have h0 : ∀ z, z ∉ starts w ℓ →
      a * w ℓ z * ‖quat (v⁻¹ * framedLine L U r ℓ z) - 1‖ ^ 2 = 0 := fun z hz ↦ by
    rw [mem_starts, not_not] at hz
    rw [hz, mul_zero, zero_mul]
  have h1 : valueEnergy a L w U r ℓ v =
      ∑ z, a * w ℓ z * ‖quat (v⁻¹ * framedLine L U r ℓ z) - 1‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ h0 z hz
  rw [h1]
  unfold linePull
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [norm_quat_inv_mul_sub_one, norm_quat_sub_sq]
  ring

theorem continuous_valueEnergy (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) :
    Continuous (valueEnergy a L w U r ℓ) :=
  continuous_defects fun _ ↦ continuous_id.inv.mul continuous_const

/-- The logarithm of the law of a coarse link, with the sign of a potential, is the energy of its
value and the logarithm of the integral of the weight of this energy. -/
theorem neg_log_linkLaw (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc)
    (v : SU2Group) : -Real.log (linkLaw χ a L w U r ℓ v) = valueEnergy a L w U r ℓ v +
      Real.log (∫ u, Real.exp (-valueEnergy a L w U r ℓ u) ∂probHaar SU2Group) := by
  have h0 := weight_pos (ν := probHaar SU2Group) (continuous_valueEnergy a L w U r ℓ)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * a * ∑ z, w ℓ z := ⟨_, rfl⟩
  have h1 : ∀ u, Real.exp (a * linePull χ L w U r ℓ u) =
      Real.exp K * Real.exp (-valueEnergy a L w U r ℓ u) := fun u ↦ by
    rw [linePull_eq_sub, ← hK, ← Real.exp_add, sub_eq_add_neg]
  unfold linkLaw
  simp only [h1]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos K).ne',
    Real.log_div (Real.exp_pos _).ne' h0.ne', Real.log_exp]
  ring

/-- **THE LAW OF ONE COARSE LINK WITH ITS NORMALISER.** Let the value `V` be held, and let the fine
links and the frames run through three places. For any three elements `k i` the logarithm of the
law, with the sign of a potential, has a second difference of at least any part `θ` of half the
sharpness times the weighted sum over the lines of `|δ W| ^ 2 - |δ (k⁻¹ W)| ^ 2`; up to terms that
hold the distance of the lines from `V` times the square of the number of the triples. -/
theorem second_linkLaw_ge {a : ℝ} (ha : 0 ≤ a) {L : ℕ} {w : Link4D Nc → Site4D Nf → ℝ}
    {ℓ : Link4D Nc} (hw : ∀ z, 0 ≤ w ℓ z) {U : Fin 3 → Link4D Nf → SU2Group}
    {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group} {V : SU2Group} (k : Fin 3 → SU2Group)
    {C η b θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hW : ∀ z ∈ starts w ℓ, Mid (fun i ↦ framedLine L (U i) (r i) ℓ z) C)
    (hk : ∀ z ∈ starts w ℓ, Mid (fun i ↦ (k i)⁻¹ * framedLine L (U i) (r i) ℓ z) C)
    (hη : ∀ z ∈ starts w ℓ, ‖quat (framedLine L (U 1) (r 1) ℓ z) - quat V‖ ≤ η)
    (hb : ∀ z ∈ starts w ℓ, gibbsMean (probHaar SU2Group) (valueEnergy a L w (U 1) (r 1) ℓ)
      (fun u ↦ ‖quat (framedLine L (U 1) (r 1) ℓ z) - quat u‖) ≤ b) :
    θ * ∑ z ∈ starts w ℓ, a * w ℓ z / 2 * (ends (fun i ↦ framedLine L (U i) (r i) ℓ z) ^ 2 -
      ends (fun i ↦ (k i)⁻¹ * framedLine L (U i) (r i) ℓ z) ^ 2) -
        ∑ z ∈ starts w ℓ, a * w ℓ z * ((2 * (η + b) + C ^ 2 / 2) * C ^ 2) ≤
      second fun i ↦ -Real.log (linkLaw χ a L w (U i) (r i) ℓ V) := by
  have hw' : ∀ z ∈ starts w ℓ, 0 ≤ a * w ℓ z := fun z _ ↦ mul_nonneg ha (hw z)
  -- the integral over the value, with any shift
  have h1 : ∀ k' : Fin 3 → SU2Group,
      (∀ z ∈ starts w ℓ, Mid (fun i ↦ (k' i)⁻¹ * framedLine L (U i) (r i) ℓ z) C) →
      -∑ z ∈ starts w ℓ, a * w ℓ z *
        (ends (fun i ↦ (k' i)⁻¹ * framedLine L (U i) (r i) ℓ z) ^ 2 / 2 + C ^ 4 / 2 +
          2 * b * C ^ 2) ≤
        second fun i ↦ Real.log (∫ u, Real.exp (-valueEnergy a L w (U i) (r i) ℓ u)
          ∂probHaar SU2Group) := fun k' hk' ↦ by
    have h2 : ∀ (i : Fin 3) (u W : SU2Group),
        (k' i * (k' 1)⁻¹ * u)⁻¹ * W = u⁻¹ * k' 1 * ((k' i)⁻¹ * W) := fun i u W ↦ by group
    exact second_log_defects_ge (ν := probHaar SU2Group) (A := starts w ℓ)
      (w := fun z ↦ a * w ℓ z) (g := fun i z u ↦ u⁻¹ * framedLine L (U i) (r i) ℓ z)
      (σ := fun i u ↦ k' i * (k' 1)⁻¹ * u) (c := fun _ ↦ C)
      (d := fun z ↦ ends fun i ↦ (k' i)⁻¹ * framedLine L (U i) (r i) ℓ z) (b := b) hw'
      (fun _ _ ↦ continuous_id.inv.mul continuous_const)
      (fun _ ↦ continuous_const.mul continuous_id)
      (fun i ↦ measurePreserving_mul_left (probHaar SU2Group) (k' i * (k' 1)⁻¹))
      (fun u ↦ by simp only [mul_inv_cancel, one_mul])
      (fun z hz u ↦ by
        simp only [h2]
        exact mid_const_mul _ (hk' z hz))
      (fun z _ u ↦ by
        simp only [h2]
        rw [ends_const_mul])
      (fun z hz ↦ by
        simp only [norm_quat_inv_mul_sub_one]
        exact hb z hz)
  have h3 := h1 (fun _ ↦ 1) fun z hz ↦ by
    simp only [inv_one, one_mul]
    exact hW z hz
  simp only [inv_one, one_mul] at h3
  -- the energy at the held value
  have h4 : ∀ z, ends (fun i ↦ V⁻¹ * framedLine L (U i) (r i) ℓ z) =
      ends fun i ↦ framedLine L (U i) (r i) ℓ z := fun z ↦ ends_const_mul V⁻¹ _
  have h5 := second_place_add_ge (A := starts w ℓ) (w := fun z ↦ a * w ℓ z)
    (p := fun i z ↦ V⁻¹ * framedLine L (U i) (r i) ℓ z) (c := fun _ ↦ C)
    (d := fun z ↦ ends fun i ↦ (k i)⁻¹ * framedLine L (U i) (r i) ℓ z) (η := η) (b := b) hw' hθ
    hθ1 (fun z hz ↦ mid_const_mul _ (hW z hz))
    (fun z hz ↦ by
      simp only [norm_quat_inv_mul_sub_one]
      exact hη z hz) (h1 k hk) (by
        simp only [h4]
        exact h3)
  simp only [h4] at h5
  simp only [neg_log_linkLaw]
  rw [second_add (fun i ↦ valueEnergy a L w (U i) (r i) ℓ V) fun i ↦
    Real.log (∫ u, Real.exp (-valueEnergy a L w (U i) (r i) ℓ u) ∂probHaar SU2Group)]
  exact h5

end LinkLaw

end

end Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
