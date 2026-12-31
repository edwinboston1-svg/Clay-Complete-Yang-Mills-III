/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
/-!
# Swapping a part of one pair into the other lowers the energy of a coarse site of a block step

Namespace `Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a coarse field `V`, on a torus of four
dimensions. A pair is a fine field `U` and frames `r`; `siteEnergy α₁ α₂ L U r V y` is the energy of
the coarse site `y` (root 2997): the plaquettes of its block, `α₁` times the noises of its four
coarse links, and `α₂ / L ^ 2` times the excess of its frames above the least ones. For two pairs
`swapField e U₁ U₂` is the first field with the part `e z` of the second one swapped in at the links
from `z`, and `swapFrames f r₁ r₂` the first frames with the part `f y` of the second ones at the
coarse site `y`. `Slow` says that the parts near a coarse site differ from `f y` by at most the part
`κ` of the weight `f (1 - f)`, and by `κ / L` of it from one place to the next. `pairGain` is the
sum of the squared differences of the plaquettes of the block and `α₁` times the angles between the
means of the framed lines, `‖M₁‖ ‖M₂‖ - ⟪M₁, M₂⟫`.

## What it proves

1. `plaq_swap_le`, `noise_swap_le`, `frames_swap_le`: the plaquettes of the block, the noise of one
   coarse link and the excess of the frames of the two new pairs against those of the two old ones.
2. `swap_energy_le`: TWO PAIRS WITH PARTS SWAPPED. If the frames of the two pairs near `y` differ by
   at most `t`, their links and their framed links by at most `t` in the fourth powers over the
   cube, and each pair has an energy of the size `q ^ 2` near `y`, the energies of the two new pairs
   at `y` add up to at most those of the old ones, less half of the weight times `pairGain`, plus
   the weight times `t ^ 2 (q + κ + t)` times a number free of `L`.

## The proof

The algebra of `TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D` at every
plaquette, every line and every framed link. Its errors are products of a small number and two
differences, and they are summed over the block by the inequality of Cauchy and Schwarz, so that a
difference in the fourth powers is enough. The excess of the frames enters through the certificate
of the least frames of the two new fields (root 2961), whose terms of the first order cancel.

## The row

Root 2999 compares one pair with a competitor that is built from the coarse field. Here the
competitors of two pairs are the two pairs with parts of one another, and the comparison has their
difference as its gain. No frame needs to be a least one, and no derivative is taken.

## The constants at the values the hypotheses force

`t ≤ 1/2`, `q ≤ 1`, `κ ≤ 1/2`, and the energy of the new fields in the cube at most `10 ^ (-8)`.
AGAINST THE QUANTITY IT STANDS BESIDE: the gain is of the order of the weight times the squared
differences of plaquettes and means; the error is `10368 + 24000 α₁ + 600000 α₂` times the weight
times `t ^ 2`, times the small number `q + κ + t`.

## The controls

Equal pairs: `t = 0`, the new pairs are the old ones and the gain is zero. The forged claim leaves
the errors out: the field one and its turn by a slow function of the fine sites have no energy, and
the points between them do.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`allLinks`; `mem_allLinks`; `sum_allLinks`; `card_allLinks_le`; `sum_mul_le_of_sq`;
`sum_sq_le_of_four`; `ahead_zero`; `up_ahead`; `ahead_injective`; `ahead_mem_links`;
`mid_mem_sites`; `sum_ahead_le`; `midFaces`; `sum_midFaces`; `sum_faces_le`; `Slow`;
`abs_weight_sub_le`; `weight_between`; `slow_weight`; `mixField`; `midPlaq`; `midDiff`; `four`;
`four_nonneg`; `face_numbers`; `gap_swap_le`; `sum_four_le`; `face_sum_numbers`;
`sum_faces_numbers`; `four_le_one`; `plaq_swap_le`; `mixFrame`; `letters`; `lineParts`;
`letters_link`; `letters_last`; `lineParts_link`; `lineParts_last`; `lineParts_end`; `word_congr`;
`word_letters`; `star_part`; `word_mix`; `moveSum_lineParts_le`; `lineGap`; `gapSum_letters_le`;
`sum_sq_lineGap_le`; `norm_mean_le`; `noise_numbers`; `link_sub_le`; `line_mix_le`; `noise_swap_le`;
`boxSum_turn_eq`; `boxSum_eq`; `boxSum_eq_one`; `certificate_pair`; `excess_swap_le`;
`frame_numbers`; `sq_three_le`; `sq_four_le`; `frames_swap_le`; `part_zero`; `swapped`;
`quat_swapped`; `swapped_zero`; `swapField`; `swapFrames`; `swapField_of_zero`;
`swapFrames_of_zero`; `boxField_swap`; `boxFrame_swap`; `boxMean_congr`; `pairGain`;
`blockPlaq_mid`; `swap_plaq_le`; `swap_energy_le`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L ≥ 2` and at least four coarse sites along every axis; every coarse
field; two fields and two families of frames with the bounds of 2 near one coarse site.
-/

set_option autoImplicit false

namespace Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (exists_quat_eq)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (cubeLinks
  blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (noise
  stepMean cornerEnergy)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (quat_injective
  blockPlaq siteNoise leastCorner frameExcess siteEnergy)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up mem_sites mem_links up_mem_sites up_self
  up_of_ne)
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn gap energy size LeastFrame
  turn_turn unitLinks_turn unitFrame_mul energy_turn mul_star_of_unit star_mul_of_unit certificate
  div_eq_zero_of_leastFrame re_ge_of_size sum_sqrt_imPart_le)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum
open Aperanton.ExistenceOfLeastFramesOnABox4D (exists_leastFrame exists_side leastFrame_spec)
open Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D

/-! ## Section 1. Sums over the links of a cube and over the plaquettes of its middle block -/

section Sums

variable {L : ℕ}

/-- The links of a box as one set. -/
def allLinks (k : Pt) : Finset ((_ : Fin 4) × Pt) := univ.sigma fun μ ↦ links k μ

theorem mem_allLinks {k : Pt} {i : (_ : Fin 4) × Pt} : i ∈ allLinks k ↔ i.2 ∈ links k i.1 := by
  unfold allLinks
  rw [mem_sigma]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

theorem sum_allLinks (k : Pt) (F : (_ : Fin 4) × Pt → ℝ) :
    ∑ i ∈ allLinks k, F i = ∑ μ, ∑ a ∈ links k μ, F ⟨μ, a⟩ := sum_sigma _ _ _

theorem card_allLinks_le (L : ℕ) : ((allLinks (cubeBox L)).card : ℝ) ≤ 324 * (L : ℝ) ^ 4 := by
  have h0 : (sites (cubeBox L)).card = (3 * L) ^ 4 := by
    unfold sites cubeBox
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
  have h1 : ∀ μ, (links (cubeBox L) μ).card ≤ (3 * L) ^ 4 := fun μ ↦
    (card_le_card fun a ha ↦ (mem_links.mp ha).1).trans (le_of_eq h0)
  have h2 : (allLinks (cubeBox L)).card ≤ 4 * (3 * L) ^ 4 := by
    unfold allLinks
    rw [card_sigma]
    refine (sum_le_sum fun μ _ ↦ h1 μ).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h3 : ((allLinks (cubeBox L)).card : ℝ) ≤ 4 * (3 * (L : ℝ)) ^ 4 := by exact_mod_cast h2
  exact h3.trans (le_of_eq (by ring))

/-- The inequality of Cauchy and Schwarz with the two bounds put in. -/
theorem sum_mul_le_of_sq {ι : Type*} {s : Finset ι} {F G : ι → ℝ} {a b : ℝ} (a0 : 0 ≤ a)
    (b0 : 0 ≤ b) (hF : ∑ i ∈ s, F i ^ 2 ≤ a ^ 2) (hG : ∑ i ∈ s, G i ^ 2 ≤ b ^ 2) :
    ∑ i ∈ s, F i * G i ≤ a * b := by
  refine le_of_sq_le_sq ?_ (mul_nonneg a0 b0)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq s F G).trans
    (mul_le_mul hF hG (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))

/-- **(1) `sum_sq_le_of_four`.** Over the links of a cube the squares are paid by the root of the
    fourth powers and the square of the side. -/
theorem sum_sq_le_of_four {F : (_ : Fin 4) × Pt → ℝ} {t : ℝ}
    (h : ∑ i ∈ allLinks (cubeBox L), F i ^ 4 ≤ t ^ 4) :
    ∑ i ∈ allLinks (cubeBox L), F i ^ 2 ≤ 18 * (L : ℝ) ^ 2 * t ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := allLinks (cubeBox L)) (f := fun i ↦ F i ^ 2)
  have h2 : ∑ i ∈ allLinks (cubeBox L), (F i ^ 2) ^ 2 = ∑ i ∈ allLinks (cubeBox L), F i ^ 4 :=
    sum_congr rfl fun i _ ↦ by ring
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  rw [h2]
  refine (mul_le_mul (card_allLinks_le L) h (sum_nonneg fun i _ ↦ ?_) (by positivity)).trans
    (le_of_eq (by ring))
  exact (even_two_mul 2).pow_nonneg (F i)

theorem ahead_zero (a : Pt) (ν : Fin 4) : ahead a ν 0 = a := Function.update_eq_self ν a

theorem up_ahead (a : Pt) (ν : Fin 4) (j : ℕ) : up (ahead a ν j) ν = ahead a ν (j + 1) := by
  unfold up ahead
  rw [Function.update_self, Function.update_idem, add_assoc]

theorem ahead_injective (ν : Fin 4) (j : ℕ) : Function.Injective fun a ↦ ahead a ν j := by
  intro a b h
  have h' : ahead a ν j = ahead b ν j := h
  funext i
  have h1 := congrFun h' i
  unfold ahead at h1
  by_cases hi : i = ν
  · subst hi
    rw [Function.update_self, Function.update_self] at h1
    omega
  · rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h1

/-- Every link that a line of the block runs through is a link of the box. -/
theorem ahead_mem_links {a : Pt} (ha : a ∈ midBlock L) {ν μ : Fin 4} {j : ℕ} (hj : j + 1 ≤ L) :
    ahead a ν j ∈ links (cubeBox L) μ := by
  have h := mem_midBlock.mp ha
  have h1 : ∀ i, ahead a ν j i + 1 < 3 * L := fun i ↦ by
    have h2 := (h i).2
    unfold ahead
    by_cases hi : i = ν
    · subst hi
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hi]
      omega
  exact mem_links.mpr ⟨mem_sites.mpr fun i ↦ (Nat.lt_succ_self _).trans (h1 i), h1 μ⟩

theorem mid_mem_sites {a : Pt} (ha : a ∈ midBlock L) : a ∈ sites (cubeBox L) :=
  mem_sites.mpr fun i ↦ by
    have h := (mem_midBlock.mp ha i).2
    change a i < 3 * L
    omega

/-- **(1) `sum_ahead_le`.** The places of the block, moved along an axis by less than a side. -/
theorem sum_ahead_le {ν : Fin 4} {j : ℕ} (hj : j + 1 ≤ L) (μ : Fin 4) {F : Pt → ℝ}
    (hF : ∀ a, 0 ≤ F a) :
    ∑ a ∈ midBlock L, F (ahead a ν j) ≤ ∑ a ∈ links (cubeBox L) μ, F a := by
  classical
  have h1 := sum_image (s := midBlock L) (g := fun a ↦ ahead a ν j) (f := F)
    fun a _ b _ h ↦ ahead_injective ν j h
  refine (le_of_eq h1.symm).trans (sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_)
    fun b _ _ ↦ hF b)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact ahead_mem_links ha hj

/-- **(1) `midFaces`.** The plaquettes that start in the block, with their two axes in both
    orders. -/
def midFaces (L : ℕ) : Finset (Pt × Fin 4 × Fin 4) := midBlock L ×ˢ univ

theorem sum_midFaces (F : Pt × Fin 4 × Fin 4 → ℝ) :
    ∑ p ∈ midFaces L, F p = ∑ a ∈ midBlock L, ∑ α, ∑ i, F (a, α, i) := by
  unfold midFaces
  rw [sum_product]
  exact sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _

/-- **(1) `sum_faces_le`.** A sum over the four links of the plaquettes of the block. -/
theorem sum_faces_le (hL : 2 ≤ L) {G : Fin 4 → Pt → ℝ} (hG : ∀ μ a, 0 ≤ G μ a) :
    ∑ p ∈ midFaces L, (G p.2.1 p.1 + G p.2.2 (up p.1 p.2.1) + G p.2.2 p.1 +
      G p.2.1 (up p.1 p.2.2)) ≤ 16 * ∑ μ, ∑ a ∈ links (cubeBox L) μ, G μ a := by
  obtain ⟨B, hB⟩ : ∃ B : Fin 4 → ℝ, ∀ μ, B μ = ∑ a ∈ links (cubeBox L) μ, G μ a :=
    ⟨_, fun _ ↦ rfl⟩
  have h0 : ∀ μ, ∑ a ∈ midBlock L, G μ a ≤ B μ := fun μ ↦ by
    have h := sum_ahead_le (L := L) (ν := μ) (j := 0) (by omega) μ (hG μ)
    simp only [ahead_zero] at h
    rwa [hB]
  have h1 : ∀ μ α, ∑ a ∈ midBlock L, G μ (up a α) ≤ B μ := fun μ α ↦ by
    have h := sum_ahead_le (L := L) (ν := α) (j := 1) hL μ (hG μ)
    rw [hB]
    exact h
  have h2 : ∀ α i, ∑ a ∈ midBlock L, (G α a + G i (up a α) + G i a + G α (up a i)) ≤
      2 * B α + 2 * B i := fun α i ↦ by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    linarith [h0 α, h1 i α, h0 i, h1 α i]
  have h3 : ∑ a ∈ midBlock L, ∑ α, ∑ i, (G α a + G i (up a α) + G i a + G α (up a i)) =
      ∑ α, ∑ i, ∑ a ∈ midBlock L, (G α a + G i (up a α) + G i a + G α (up a i)) := by
    rw [sum_comm]
    exact sum_congr rfl fun α _ ↦ sum_comm
  have h5 : ∑ μ, ∑ a ∈ links (cubeBox L) μ, G μ a = ∑ μ, B μ := sum_congr rfl fun μ _ ↦ (hB μ).symm
  rw [sum_midFaces, h5]
  refine (le_of_eq h3).trans ((sum_le_sum fun α _ ↦ sum_le_sum fun i _ ↦ h2 α i).trans
    (le_of_eq ?_))
  simp only [Fin.sum_univ_four]
  ring

end Sums

/-! ## Section 2. Parts that change slowly -/

section Parts

variable {L : ℕ} {κ f : ℝ} {f' : Fin 4 → ℝ} {e : Pt → ℝ}

/-- **(2) `Slow`.** The parts that are swapped near a coarse site: `f` for its frames, `f'` for the
    frames of the four next sites, `e` for the links, by their first places. They differ by the
    small part `κ` of the weight `f (1 - f)`, and from one place to the next by `κ / L` of it. -/
structure Slow (L : ℕ) (κ f : ℝ) (f' : Fin 4 → ℝ) (e : Pt → ℝ) : Prop where
  k0 : 0 ≤ κ
  k1 : κ ≤ 1 / 2
  f0 : 0 ≤ f
  f1 : f ≤ 1
  g0 : ∀ ν, 0 ≤ f' ν
  g1 : ∀ ν, f' ν ≤ 1
  e0 : ∀ a, 0 ≤ e a
  e1 : ∀ a, e a ≤ 1
  next : ∀ ν, |f' ν - f| ≤ κ * (f * (1 - f))
  near : ∀ a ∈ sites (cubeBox L), |e a - f| ≤ κ * (f * (1 - f))
  step : ∀ μ, ∀ a ∈ links (cubeBox L) μ, |e (up a μ) - e a| ≤ κ / L * (f * (1 - f))

theorem abs_weight_sub_le {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    |x * (1 - x) - y * (1 - y)| ≤ |x - y| := by
  have h : x * (1 - x) - y * (1 - y) = (x - y) * (1 - x - y) := by ring
  rw [h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem weight_between {x κ f : ℝ} (k1 : κ ≤ 1 / 2) (f0 : 0 ≤ f) (f1 : f ≤ 1) (x0 : 0 ≤ x)
    (x1 : x ≤ 1) (h : |x - f| ≤ κ * (f * (1 - f))) :
    1 / 2 * (f * (1 - f)) ≤ x * (1 - x) ∧ x * (1 - x) ≤ 3 / 2 * (f * (1 - f)) := by
  have w0 : 0 ≤ f * (1 - f) := weight_nonneg f0 f1
  have h1 := (abs_weight_sub_le x0 x1 f0 f1).trans h
  have h2 := mul_le_mul_of_nonneg_right k1 w0
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  constructor <;> linarith

theorem slow_weight (h : Slow L κ f f' e) {a : Pt} (ha : a ∈ sites (cubeBox L)) :
    1 / 2 * (f * (1 - f)) ≤ e a * (1 - e a) ∧ e a * (1 - e a) ≤ 3 / 2 * (f * (1 - f)) :=
  weight_between h.k1 h.f0 h.f1 (h.e0 a) (h.e1 a) (h.near a ha)

/-- **(2) `mixField`.** The first field with the parts `e` of the second one swapped in. -/
def mixField (e : Pt → ℝ) (u₁ u₂ : LinkField) : LinkField :=
  fun μ a ↦ part (e a) (u₁ μ a) (u₂ μ a)

end Parts

/-! ## Section 3. The plaquettes of the block -/

section Faces

variable {L : ℕ} {κ f : ℝ} {f' : Fin 4 → ℝ} {e : Pt → ℝ} {u₁ u₂ : LinkField}

/-- The squared plaquettes of the block. -/
def midPlaq (L : ℕ) (u : LinkField) : ℝ := ∑ p ∈ midFaces L, ‖gap u p.2.1 p.2.2 p.1‖ ^ 2

/-- The squared differences of the plaquettes of two fields in the block. -/
def midDiff (L : ℕ) (u₁ u₂ : LinkField) : ℝ :=
  ∑ p ∈ midFaces L, ‖gap u₁ p.2.1 p.2.2 p.1 - gap u₂ p.2.1 p.2.2 p.1‖ ^ 2

/-- The squared differences of two fields at the four links of a plaquette. -/
def four (u₁ u₂ : LinkField) (p : Pt × Fin 4 × Fin 4) : ℝ :=
  ‖u₁ p.2.1 p.1 - u₂ p.2.1 p.1‖ ^ 2 + ‖u₁ p.2.2 (up p.1 p.2.1) - u₂ p.2.2 (up p.1 p.2.1)‖ ^ 2 +
    ‖u₁ p.2.2 p.1 - u₂ p.2.2 p.1‖ ^ 2 + ‖u₁ p.2.1 (up p.1 p.2.2) - u₂ p.2.1 (up p.1 p.2.2)‖ ^ 2

theorem four_nonneg (u₁ u₂ : LinkField) (p : Pt × Fin 4 × Fin 4) : 0 ≤ four u₁ u₂ p := by
  unfold four
  positivity

/-- How the numbers of one plaquette go together. -/
theorem face_numbers {W w κ₁ K X G S : ℝ} (w1 : 1 / 2 * w ≤ W) (w2 : W ≤ 3 / 2 * w)
    (hK : κ₁ ^ 2 = 4 * K) (K0 : 0 ≤ K) (X0 : 0 ≤ X) (G0 : 0 ≤ G) (S0 : 0 ≤ S) :
    -(W * X) + 16 * (W * S) * G + 12 * κ₁ ^ 2 * (W * S) + 6 * (W * S) * S ≤
      -(1 / 2 * w * X) + 24 * w * (S * G) + 72 * K * w * S + 9 * w * S ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right w1 X0
  have h2 := mul_le_mul_of_nonneg_right w2 (mul_nonneg S0 G0)
  have h3 := mul_le_mul_of_nonneg_right w2 (mul_nonneg K0 S0)
  have h4 := mul_le_mul_of_nonneg_right w2 (mul_nonneg S0 S0)
  rw [hK]
  linarith only [h1, h2, h3, h4]

/-- **(3) `gap_swap_le`.** One plaquette of the block for the two new fields. -/
theorem gap_swap_le (hL : 2 ≤ L) (h : Slow L κ f f' e) (hu₁ : UnitLinks u₁) (hu₂ : UnitLinks u₂)
    {p : Pt × Fin 4 × Fin 4} (hp : p.1 ∈ midBlock L) (hS : four u₁ u₂ p ≤ 1) :
    ‖gap (mixField e u₁ u₂) p.2.1 p.2.2 p.1‖ ^ 2 + ‖gap (mixField e u₂ u₁) p.2.1 p.2.2 p.1‖ ^ 2 ≤
      ‖gap u₁ p.2.1 p.2.2 p.1‖ ^ 2 + ‖gap u₂ p.2.1 p.2.2 p.1‖ ^ 2 -
        1 / 2 * (f * (1 - f)) * ‖gap u₁ p.2.1 p.2.2 p.1 - gap u₂ p.2.1 p.2.2 p.1‖ ^ 2 +
          24 * (f * (1 - f)) * (four u₁ u₂ p * (‖gap u₁ p.2.1 p.2.2 p.1‖ +
            ‖gap u₂ p.2.1 p.2.2 p.1‖)) +
            72 * (κ / L) ^ 2 * (f * (1 - f)) * four u₁ u₂ p +
              9 * (f * (1 - f)) * four u₁ u₂ p ^ 2 := by
  obtain ⟨a, α, i⟩ := p
  have ha : a ∈ midBlock L := hp
  have hL0 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L := by linarith
  obtain ⟨w1, w2⟩ := slow_weight h (mid_mem_sites ha)
  have k0 : 0 ≤ κ / L := div_nonneg h.k0 hL1.le
  have k1 : 2 * (κ / L) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hL1]
    linarith [h.k1]
  have hs : ∀ μ, |e (up a μ) - e a| ≤ 2 * (κ / L) * (e a * (1 - e a)) := fun μ ↦ by
    have h1 := h.step μ a (by
      have h2 := ahead_mem_links ha (ν := μ) (μ := μ) (j := 0) (by omega)
      rwa [ahead_zero] at h2)
    have h3 := mul_le_mul_of_nonneg_left w1 k0
    linarith
  have h1 := gap_pair_le (hu₁ α a) (hu₂ α a) (hu₁ i (up a α)) (hu₂ i (up a α)) (hu₁ i a)
    (hu₂ i a) (hu₁ α (up a i)) (hu₂ α (up a i)) (h.e0 a) (h.e1 a) (h.e0 (up a α)) (h.e1 (up a α))
    (h.e0 (up a i)) (h.e1 (up a i)) k1 (hs α) (hs i) (S := four u₁ u₂ (a, α, i)) le_rfl hS
  have h2 := face_numbers w1 w2 (κ₁ := 2 * (κ / L)) (K := (κ / L) ^ 2) (by ring) (sq_nonneg _)
    (sq_nonneg ‖gap u₁ α i a - gap u₂ α i a‖)
    (add_nonneg (norm_nonneg (gap u₁ α i a)) (norm_nonneg (gap u₂ α i a)))
    (four_nonneg u₁ u₂ (a, α, i))
  change ‖gap (mixField e u₁ u₂) α i a‖ ^ 2 + ‖gap (mixField e u₂ u₁) α i a‖ ^ 2 ≤
    ‖gap u₁ α i a‖ ^ 2 + ‖gap u₂ α i a‖ ^ 2 -
      e a * (1 - e a) * ‖gap u₁ α i a - gap u₂ α i a‖ ^ 2 +
        16 * (e a * (1 - e a) * four u₁ u₂ (a, α, i)) * (‖gap u₁ α i a‖ + ‖gap u₂ α i a‖) +
          12 * (2 * (κ / L)) ^ 2 * (e a * (1 - e a) * four u₁ u₂ (a, α, i)) +
            6 * (e a * (1 - e a) * four u₁ u₂ (a, α, i)) * four u₁ u₂ (a, α, i) at h1
  change ‖gap (mixField e u₁ u₂) α i a‖ ^ 2 + ‖gap (mixField e u₂ u₁) α i a‖ ^ 2 ≤
    ‖gap u₁ α i a‖ ^ 2 + ‖gap u₂ α i a‖ ^ 2 -
      1 / 2 * (f * (1 - f)) * ‖gap u₁ α i a - gap u₂ α i a‖ ^ 2 +
        24 * (f * (1 - f)) * (four u₁ u₂ (a, α, i) * (‖gap u₁ α i a‖ + ‖gap u₂ α i a‖)) +
          72 * (κ / L) ^ 2 * (f * (1 - f)) * four u₁ u₂ (a, α, i) +
            9 * (f * (1 - f)) * four u₁ u₂ (a, α, i) ^ 2
  linarith only [h1, h2]

/-- The four links of the plaquettes of the block, in the squares and in the fourth powers. -/
theorem sum_four_le (hL : 2 ≤ L) {t : ℝ}
    (h : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4) :
    ∑ p ∈ midFaces L, four u₁ u₂ p ≤ 288 * (L : ℝ) ^ 2 * t ^ 2 ∧
      ∑ p ∈ midFaces L, four u₁ u₂ p ^ 2 ≤ (8 * t ^ 2) ^ 2 := by
  constructor
  · have h1 := sum_faces_le hL (G := fun μ a ↦ ‖u₁ μ a - u₂ μ a‖ ^ 2) fun _ _ ↦ sq_nonneg _
    have h2 := sum_sq_le_of_four h
    rw [sum_allLinks] at h2
    refine le_trans h1 ?_
    linarith
  · have h1 := sum_faces_le hL (G := fun μ a ↦ ‖u₁ μ a - u₂ μ a‖ ^ 4)
      fun μ a ↦ pow_nonneg (norm_nonneg _) 4
    rw [sum_allLinks] at h
    have h2 : ∀ x y z s : ℝ, (x ^ 2 + y ^ 2 + z ^ 2 + s ^ 2) ^ 2 ≤
        4 * (x ^ 4 + y ^ 4 + z ^ 4 + s ^ 4) := fun x y z s ↦ by
      linarith only [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x ^ 2 - z ^ 2),
        sq_nonneg (x ^ 2 - s ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (y ^ 2 - s ^ 2),
        sq_nonneg (z ^ 2 - s ^ 2)]
    refine (sum_le_sum fun p _ ↦ h2 _ _ _ _).trans ?_
    rw [← mul_sum]
    linarith

/-- How the sums over the plaquettes go together. -/
theorem face_sum_numbers {w κ t q K T₁ T₂ T₃ T₄ : ℝ} (w0 : 0 ≤ w) (k0 : 0 ≤ κ) (k1 : κ ≤ 1 / 2)
    (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q) (h₁ : T₁ ≤ 8 * t ^ 2 * q) (h₂ : T₂ ≤ 8 * t ^ 2 * q)
    (h₃ : K * T₃ ≤ κ ^ 2 * (288 * t ^ 2)) (h₄ : T₄ ≤ (8 * t ^ 2) ^ 2) :
    24 * w * (T₁ + T₂) + 72 * w * (K * T₃) + 9 * w * T₄ ≤
      10368 * (w * t ^ 2 * (q + κ + t)) := by
  have a0 : 0 ≤ w * t ^ 2 := mul_nonneg w0 (sq_nonneg t)
  have b1 := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) w0
  have b2 := mul_le_mul_of_nonneg_left h₃ w0
  have b3 := mul_le_mul_of_nonneg_left h₄ w0
  have b4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 k0) a0
  have b5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 t0) a0
  have b6 := mul_nonneg a0 q0
  have b7 := mul_nonneg a0 k0
  have b8 := mul_nonneg a0 t0
  nlinarith only [b1, b2, b3, b4, b5, b6, b7, b8]

/-- The sums over the plaquettes, for any numbers at them. -/
theorem sum_faces_numbers {ι : Type*} {s : Finset ι} {G₁ G₂ D F N : ι → ℝ} {w κ t q K : ℝ}
    (w0 : 0 ≤ w) (k0 : 0 ≤ κ) (k1 : κ ≤ 1 / 2) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q)
    (h : ∀ p ∈ s, N p ≤ G₁ p ^ 2 + G₂ p ^ 2 - 1 / 2 * w * D p ^ 2 +
      24 * w * (F p * (G₁ p + G₂ p)) + 72 * K * w * F p + 9 * w * F p ^ 2)
    (h₁ : ∑ p ∈ s, G₁ p ^ 2 ≤ q ^ 2) (h₂ : ∑ p ∈ s, G₂ p ^ 2 ≤ q ^ 2)
    (h₃ : K * ∑ p ∈ s, F p ≤ κ ^ 2 * (288 * t ^ 2)) (h₄ : ∑ p ∈ s, F p ^ 2 ≤ (8 * t ^ 2) ^ 2) :
    ∑ p ∈ s, N p + 1 / 2 * w * ∑ p ∈ s, D p ^ 2 ≤
      ∑ p ∈ s, G₁ p ^ 2 + ∑ p ∈ s, G₂ p ^ 2 + 10368 * (w * t ^ 2 * (q + κ + t)) := by
  have t2 : 0 ≤ 8 * t ^ 2 := by positivity
  have c1 := sum_mul_le_of_sq t2 q0 h₄ h₁
  have c2 := sum_mul_le_of_sq t2 q0 h₄ h₂
  have h5 := face_sum_numbers w0 k0 k1 t0 t1 q0 c1 c2 h₃ h₄
  have h6 := sum_le_sum h
  have e1 : ∑ p ∈ s, (G₁ p ^ 2 + G₂ p ^ 2 - 1 / 2 * w * D p ^ 2 +
      24 * w * (F p * (G₁ p + G₂ p)) + 72 * K * w * F p + 9 * w * F p ^ 2) =
      ∑ p ∈ s, G₁ p ^ 2 + ∑ p ∈ s, G₂ p ^ 2 - 1 / 2 * w * ∑ p ∈ s, D p ^ 2 +
        24 * w * (∑ p ∈ s, F p * G₁ p + ∑ p ∈ s, F p * G₂ p) + 72 * w * (K * ∑ p ∈ s, F p) +
          9 * w * ∑ p ∈ s, F p ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [e1] at h6
  linarith only [h5, h6]

/-- The four links of one plaquette of the block differ by little. -/
theorem four_le_one (hL : 2 ≤ L) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2)
    (hδ : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4)
    {p : Pt × Fin 4 × Fin 4} (hp1 : p.1 ∈ midBlock L) : four u₁ u₂ p ≤ 1 := by
  have h1 : ∀ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 2 ≤ 1 / 4 := fun i hi ↦ by
    have h2 := (single_le_sum (f := fun i : (_ : Fin 4) × Pt ↦ ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4)
      (fun i _ ↦ pow_nonneg (norm_nonneg _) 4) hi).trans hδ
    have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _) t0 four_ne_zero).mp h2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans t1) 2
    exact h5.trans (by norm_num)
  have m0 : ∀ μ, (⟨μ, p.1⟩ : (_ : Fin 4) × Pt) ∈ allLinks (cubeBox L) := fun μ ↦ by
    have h2 := ahead_mem_links hp1 (ν := μ) (μ := μ) (j := 0) (by omega)
    rw [ahead_zero] at h2
    exact mem_allLinks.mpr h2
  have m1 : ∀ μ α, (⟨μ, up p.1 α⟩ : (_ : Fin 4) × Pt) ∈ allLinks (cubeBox L) := fun μ α ↦
    mem_allLinks.mpr (ahead_mem_links hp1 (ν := α) (μ := μ) (j := 1) hL)
  have n1 := h1 _ (m0 p.2.1)
  have n2 := h1 _ (m1 p.2.2 p.2.1)
  have n3 := h1 _ (m0 p.2.2)
  have n4 := h1 _ (m1 p.2.1 p.2.2)
  unfold four
  linarith only [n1, n2, n3, n4]

/-- **(3) `plaq_swap_le`.** THE PLAQUETTES OF THE BLOCK for the two new fields: the sum of their
    squares is at most that of the old ones, less a part of the squared differences of the
    plaquettes, up to an error with the weight `f (1 - f)`, the squared size `t` of the differences
    of the links in the fourth powers, and a small number. -/
theorem plaq_swap_le (hL : 2 ≤ L) (h : Slow L κ f f' e) (hu₁ : UnitLinks u₁) (hu₂ : UnitLinks u₂)
    {t q : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q)
    (hδ : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4)
    (hq₁ : midPlaq L u₁ ≤ q ^ 2) (hq₂ : midPlaq L u₂ ≤ q ^ 2) :
    midPlaq L (mixField e u₁ u₂) + midPlaq L (mixField e u₂ u₁) +
        1 / 2 * (f * (1 - f)) * midDiff L u₁ u₂ ≤
      midPlaq L u₁ + midPlaq L u₂ + 10368 * (f * (1 - f) * t ^ 2 * (q + κ + t)) := by
  have hL0 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L := by linarith only [hL0]
  have w0 : 0 ≤ f * (1 - f) := weight_nonneg h.f0 h.f1
  obtain ⟨s1, s2⟩ := sum_four_le hL hδ
  have c3 : (κ / L) ^ 2 * ∑ p ∈ midFaces L, four u₁ u₂ p ≤ κ ^ 2 * (288 * t ^ 2) := by
    refine (mul_le_mul_of_nonneg_left s1 (sq_nonneg _)).trans (le_of_eq ?_)
    rw [div_pow]
    field_simp
  have key := sum_faces_numbers (s := midFaces L) (F := four u₁ u₂)
    (G₁ := fun p ↦ ‖gap u₁ p.2.1 p.2.2 p.1‖) (G₂ := fun p ↦ ‖gap u₂ p.2.1 p.2.2 p.1‖)
    (D := fun p ↦ ‖gap u₁ p.2.1 p.2.2 p.1 - gap u₂ p.2.1 p.2.2 p.1‖)
    (N := fun p ↦ ‖gap (mixField e u₁ u₂) p.2.1 p.2.2 p.1‖ ^ 2 +
      ‖gap (mixField e u₂ u₁) p.2.1 p.2.2 p.1‖ ^ 2) w0 h.k0 h.k1 t0 t1 q0
    (fun p hp ↦ gap_swap_le hL h hu₁ hu₂ (mem_product.mp hp).1
      (four_le_one hL t0 t1 hδ (mem_product.mp hp).1)) hq₁ hq₂ c3 s2
  have e2 : ∑ p ∈ midFaces L, (‖gap (mixField e u₁ u₂) p.2.1 p.2.2 p.1‖ ^ 2 +
      ‖gap (mixField e u₂ u₁) p.2.1 p.2.2 p.1‖ ^ 2) =
      midPlaq L (mixField e u₁ u₂) + midPlaq L (mixField e u₂ u₁) := sum_add_distrib
  rw [e2] at key
  exact key

end Faces

/-! ## Section 4. The noise of the coarse links -/

section Lines

variable {L : ℕ} {κ f : ℝ} {f' : Fin 4 → ℝ} {e : Pt → ℝ} {u u₁ u₂ : LinkField}
  {χ σ χ₁ χ₂ σ₁ σ₂ : Pt → ℍ} {ν : Fin 4} {a : Pt}

/-- **(4) `mixFrame`.** The first frames with the part `η` of the second ones swapped in. -/
def mixFrame (η : ℝ) (χ₁ χ₂ : Pt → ℍ) : Pt → ℍ := fun a ↦ part η (χ₁ a) (χ₂ a)

/-- The letters of a framed line. -/
def letters (L : ℕ) (u : LinkField) (χ σ : Pt → ℍ) (ν : Fin 4) (a : Pt) : ℕ → ℍ
  | 0 => star (χ a)
  | j + 1 => if j < L then u ν (ahead a ν j) else σ (ahead a ν L)

/-- The parts that belong to the letters. The last number is again that of the first letter. -/
def lineParts (L : ℕ) (f g : ℝ) (e : Pt → ℝ) (ν : Fin 4) (a : Pt) : ℕ → ℝ
  | 0 => f
  | j + 1 => if j < L then e (ahead a ν j) else if j = L then g else f

theorem letters_link {j : ℕ} (hj : j < L) :
    letters L u χ σ ν a (j + 1) = u ν (ahead a ν j) := ite_eq_left hj

theorem letters_last : letters L u χ σ ν a (L + 1) = σ (ahead a ν L) := ite_eq_right (lt_irrefl L)

theorem lineParts_link {g : ℝ} {j : ℕ} (hj : j < L) :
    lineParts L f g e ν a (j + 1) = e (ahead a ν j) := ite_eq_left hj

theorem lineParts_last {g : ℝ} : lineParts L f g e ν a (L + 1) = g :=
  (ite_eq_right (lt_irrefl L)).trans (ite_eq_left rfl)

theorem lineParts_end {g : ℝ} : lineParts L f g e ν a (L + 2) = f :=
  (ite_eq_right (by omega : ¬ L + 1 < L)).trans (ite_eq_right (by omega : ¬ L + 1 = L))

theorem word_congr {x y : ℕ → ℍ} (n : ℕ) (h : ∀ j < n, x j = y j) : word x n = word y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word_succ, word_succ, ih fun j hj ↦ h j (by omega), h n (by omega)]

/-- **(4) `word_letters`.** The word of the letters is the framed line. -/
theorem word_letters (L : ℕ) (u : LinkField) (χ σ : Pt → ℍ) (ν : Fin 4) (a : Pt) :
    word (letters L u χ σ ν a) (L + 2) = boxWord L u χ σ ν a := by
  have h1 : ∀ n ≤ L, word (letters L u χ σ ν a) (n + 1) = star (χ a) * boxLine u ν a n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [word_succ, word_zero, one_mul]
      exact (mul_one _).symm
    | succ n ih =>
      intro hn
      rw [word_succ, ih (by omega), letters_link (by omega), mul_assoc]
      rfl
  rw [word_succ, h1 L le_rfl, letters_last]
  rfl

theorem star_part (x y : ℍ) (η : ℝ) : star (part η x y) = part η (star x) (star y) := by
  unfold part
  rw [Quaternion.star_smul, ← star_chord, norm_star]

/-- The letters of the new pair are the new points of the old letters. -/
theorem word_mix (L : ℕ) (f g : ℝ) (e : Pt → ℝ) (u₁ u₂ : LinkField) (χ₁ χ₂ σ₁ σ₂ : Pt → ℍ)
    (ν : Fin 4) (a : Pt) :
    boxWord L (mixField e u₁ u₂) (mixFrame f χ₁ χ₂) (mixFrame g σ₁ σ₂) ν a =
      word (fun j ↦ part (lineParts L f g e ν a j) (letters L u₁ χ₁ σ₁ ν a j)
        (letters L u₂ χ₂ σ₂ ν a j)) (L + 2) := by
  rw [← word_letters]
  refine word_congr _ fun j hj ↦ ?_
  rcases j with _ | j
  · exact star_part _ _ _
  · by_cases h : j < L
    · rw [letters_link h, letters_link h, letters_link h, lineParts_link h]
      rfl
    · have h1 : j = L := by omega
      subst h1
      rw [letters_last, letters_last, letters_last, lineParts_last]
      rfl

/-- **(4) `moveSum_lineParts_le`.** The parts change little along a line. -/
theorem moveSum_lineParts_le (hL : 0 < L) (h : Slow L κ f f' e) (ha : a ∈ midBlock L) :
    moveSum (lineParts L f (f' ν) e ν a) (L + 2) ≤ 5 * κ * (f * (1 - f)) := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = f * (1 - f) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by
    rw [hw]
    exact weight_nonneg h.f0 h.f1
  have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have site : ∀ j ≤ M, |e (ahead a ν j) - f| ≤ κ * w := fun j hj ↦ by
    rw [hw]
    exact h.near _ (mem_links.mp (ahead_mem_links ha (ν := ν) (μ := ν) (by omega))).1
  have h1 : |lineParts (M + 1) f (f' ν) e ν a (M + 1 + 1 + 1) -
      lineParts (M + 1) f (f' ν) e ν a (M + 1 + 1)| ≤ κ * w := by
    rw [lineParts_end, lineParts_last, abs_sub_comm, hw]
    exact h.next ν
  have h2 : |lineParts (M + 1) f (f' ν) e ν a (M + 1 + 1) -
      lineParts (M + 1) f (f' ν) e ν a (M + 1)| ≤ κ * w + κ * w := by
    rw [lineParts_last, lineParts_link (Nat.lt_succ_self M)]
    have h3 := h.next ν
    rw [← hw] at h3
    refine (abs_sub_le _ f _).trans (add_le_add h3 ?_)
    rw [abs_sub_comm]
    exact site M le_rfl
  have h3 : ∀ j ∈ range M, |lineParts (M + 1) f (f' ν) e ν a (j + 1 + 1) -
      lineParts (M + 1) f (f' ν) e ν a (j + 1)| ≤ κ / ((M + 1 : ℕ) : ℝ) * w := fun j hj ↦ by
    have hj' := mem_range.mp hj
    rw [lineParts_link (by omega), lineParts_link (by omega), ← up_ahead, hw]
    exact h.step ν _ (ahead_mem_links ha (by omega))
  have h5 : |lineParts (M + 1) f (f' ν) e ν a (0 + 1) - lineParts (M + 1) f (f' ν) e ν a 0| ≤
      κ * w := by
    rw [lineParts_link (Nat.succ_pos M)]
    exact site 0 (Nat.zero_le M)
  have h6 : (M : ℝ) * (κ / ((M + 1 : ℕ) : ℝ) * w) ≤ κ * w := by
    have h7 : (M : ℝ) * (κ / ((M + 1 : ℕ) : ℝ) * w) =
        (M : ℝ) / ((M + 1 : ℕ) : ℝ) * (κ * w) := by ring
    rw [h7]
    refine mul_le_of_le_one_left (mul_nonneg h.k0 w0) ((div_le_one hM).mpr ?_)
    exact_mod_cast Nat.le_succ M
  have h8 := sum_le_sum h3
  rw [sum_const, card_range, nsmul_eq_mul] at h8
  unfold moveSum
  rw [sum_range_succ, sum_range_succ, sum_range_succ', ← hw]
  linarith only [h1, h2, h5, h6, h8]

/-- The differences of two fields along a line. -/
def lineGap (L : ℕ) (u₁ u₂ : LinkField) (ν : Fin 4) (a : Pt) : ℝ :=
  ∑ j ∈ range L, ‖u₁ ν (ahead a ν j) - u₂ ν (ahead a ν j)‖

theorem gapSum_letters_le {t : ℝ} (hχ : ‖χ₁ a - χ₂ a‖ ≤ t)
    (hσ : ‖σ₁ (ahead a ν L) - σ₂ (ahead a ν L)‖ ≤ t) :
    gapSum (letters L u₁ χ₁ σ₁ ν a) (letters L u₂ χ₂ σ₂ ν a) (L + 2) ≤
      2 * t + lineGap L u₁ u₂ ν a := by
  have h1 : ‖letters L u₁ χ₁ σ₁ ν a 0 - letters L u₂ χ₂ σ₂ ν a 0‖ ≤ t := by
    change ‖star (χ₁ a) - star (χ₂ a)‖ ≤ t
    rw [← star_sub, norm_star]
    exact hχ
  have h2 : ‖letters L u₁ χ₁ σ₁ ν a (L + 1) - letters L u₂ χ₂ σ₂ ν a (L + 1)‖ ≤ t := by
    rw [letters_last, letters_last]
    exact hσ
  have h3 : ∑ j ∈ range L, ‖letters L u₁ χ₁ σ₁ ν a (j + 1) - letters L u₂ χ₂ σ₂ ν a (j + 1)‖ =
      lineGap L u₁ u₂ ν a := sum_congr rfl fun j hj ↦ by
    rw [letters_link (mem_range.mp hj), letters_link (mem_range.mp hj)]
  unfold gapSum
  rw [sum_range_succ, sum_range_succ', h3]
  linarith only [h1, h2]

/-- **(4) `sum_sq_lineGap_le`.** The lines of a block, in the mean square. -/
theorem sum_sq_lineGap_le (ν : Fin 4) {t : ℝ}
    (hδ : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4) :
    ∑ a ∈ midBlock L, lineGap L u₁ u₂ ν a ^ 2 ≤ (L : ℝ) ^ 4 * (18 * t ^ 2) := by
  have h1 : ∀ a, lineGap L u₁ u₂ ν a ^ 2 ≤
      L * ∑ j ∈ range L, ‖u₁ ν (ahead a ν j) - u₂ ν (ahead a ν j)‖ ^ 2 := fun a ↦ by
    have h2 := sq_sum_le_card_mul_sum_sq (s := range L)
      (f := fun j ↦ ‖u₁ ν (ahead a ν j) - u₂ ν (ahead a ν j)‖)
    rwa [card_range] at h2
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ b ∈ links (cubeBox L) ν, ‖u₁ ν b - u₂ ν b‖ ^ 2 := ⟨_, rfl⟩
  have h2 : ∀ j ∈ range L, ∑ a ∈ midBlock L, ‖u₁ ν (ahead a ν j) - u₂ ν (ahead a ν j)‖ ^ 2 ≤ B :=
    fun j hj ↦ by
      rw [hB]
      exact sum_ahead_le (Nat.succ_le_of_lt (mem_range.mp hj)) ν
        (F := fun b ↦ ‖u₁ ν b - u₂ ν b‖ ^ 2) fun _ ↦ sq_nonneg _
  have h3 : B ≤ 18 * (L : ℝ) ^ 2 * t ^ 2 := by
    refine le_trans ?_ (sum_sq_le_of_four hδ)
    rw [hB, sum_allLinks]
    exact single_le_sum (f := fun μ ↦ ∑ b ∈ links (cubeBox L) μ, ‖u₁ μ b - u₂ μ b‖ ^ 2)
      (fun μ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ν)
  have h5 := sum_le_sum h2
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at h5
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc ∑ a ∈ midBlock L, lineGap L u₁ u₂ ν a ^ 2 ≤
        ∑ a ∈ midBlock L, L * ∑ j ∈ range L, ‖u₁ ν (ahead a ν j) - u₂ ν (ahead a ν j)‖ ^ 2 :=
        sum_le_sum fun a _ ↦ h1 a
    _ = L * ∑ a ∈ midBlock L, ∑ j ∈ range L, ‖u₁ ν (ahead a ν j) - u₂ ν (ahead a ν j)‖ ^ 2 :=
        (mul_sum _ _ _).symm
    _ ≤ L * (L * (18 * (L : ℝ) ^ 2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h3 hL0)) hL0
    _ = (L : ℝ) ^ 4 * (18 * t ^ 2) := by ring

/-- A mean over the block is bounded by the mean of the bounds. -/
theorem norm_mean_le (hL : 0 < L) {F : Pt → ℍ} {G : Pt → ℝ} {b : ℝ}
    (h : ∀ a ∈ midBlock L, ‖F a‖ ≤ G a) (hG : ∑ a ∈ midBlock L, G a ≤ (L : ℝ) ^ 4 * b) :
    ‖((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L, F a‖ ≤ b := by
  have hN : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, inv_mul_le_iff₀ hN]
  exact (norm_sum_le_of_le _ h).trans hG

end Lines

section Noise

variable {L : ℕ} {κ f : ℝ} {f' : Fin 4 → ℝ} {e : Pt → ℝ} {u₁ u₂ : LinkField}
  {χ₁ χ₂ σ₁ σ₂ : Pt → ℍ} {ν : Fin 4}

/-- How the numbers of one coarse link go together. -/
theorem noise_numbers {w κ t q r : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1 / 4) (k0 : 0 ≤ κ)
    (k1 : κ ≤ 1 / 2) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q) (hr : r ≤ 2 * q) :
    2 * r * (356 * (w * t ^ 2)) + 2 * (7 * t) * (w * t * (111 * t + 35 * κ)) +
      2 * (w * t * (111 * t + 35 * κ)) ^ 2 ≤ 6000 * (w * t ^ 2 * (q + κ + t)) := by
  have a0 : 0 ≤ w * t ^ 2 := mul_nonneg w0 (sq_nonneg t)
  obtain ⟨s, hs⟩ : ∃ s, s = 111 * t + 35 * κ := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by
    rw [hs]
    positivity
  have s1 : s ≤ 73 := by
    rw [hs]
    linarith
  have b1 := mul_le_mul_of_nonneg_left hr a0
  have b2 : w * s ≤ 73 / 4 := by
    have h := mul_le_mul w1 s1 s0 (by norm_num)
    linarith
  have b3 := mul_le_mul_of_nonneg_left b2 (mul_nonneg a0 s0)
  have b4 := mul_nonneg a0 q0
  have b5 := mul_nonneg a0 k0
  have b6 := mul_nonneg a0 t0
  have e1 : (w * t * s) ^ 2 = w * t ^ 2 * s * (w * s) := by ring
  have e2 : w * t ^ 2 * s = 111 * (w * t ^ 2 * t) + 35 * (w * t ^ 2 * κ) := by
    rw [hs]
    ring
  have e3 : 2 * (7 * t) * (w * t * s) = 14 * (w * t ^ 2 * s) := by ring
  rw [← hs, e1, e3]
  rw [e2] at b3 ⊢
  linarith only [b1, b3, b4, b5, b6]

/-- One link of the box differs by at most the root of the fourth powers. -/
theorem link_sub_le {t : ℝ} (t0 : 0 ≤ t)
    (hδ : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4) {μ : Fin 4} {b : Pt}
    (hb : b ∈ links (cubeBox L) μ) : ‖u₁ μ b - u₂ μ b‖ ≤ t := by
  have h1 := (single_le_sum (f := fun i : (_ : Fin 4) × Pt ↦ ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4)
    (fun i _ ↦ pow_nonneg (norm_nonneg _) 4)
    (mem_allLinks.mpr hb : (⟨μ, b⟩ : (_ : Fin 4) × Pt) ∈ allLinks (cubeBox L))).trans hδ
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) t0 four_ne_zero).mp h1

/-- **(4) `line_mix_le`.** ONE FRAMED LINE of the two new pairs against the mixtures of the old
    ones, with the sum `s` of the differences along it. -/
theorem line_mix_le (hL : 0 < L) (h : Slow L κ f f' e) (hu₁ : UnitLinks u₁) (hu₂ : UnitLinks u₂)
    (hχ₁ : UnitFrame χ₁) (hχ₂ : UnitFrame χ₂) (hσ₁ : UnitFrame σ₁) (hσ₂ : UnitFrame σ₂) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2)
    (hδ : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4) {a : Pt}
    (ha : a ∈ midBlock L) (hχ : ‖χ₁ a - χ₂ a‖ ≤ t)
    (hσ : ‖σ₁ (ahead a ν L) - σ₂ (ahead a ν L)‖ ≤ t) {s : ℝ}
    (hs : gapSum (letters L u₁ χ₁ σ₁ ν a) (letters L u₂ χ₂ σ₂ ν a) (L + 2) = s) :
    ‖boxWord L u₁ χ₁ σ₁ ν a - boxWord L u₂ χ₂ σ₂ ν a‖ ≤ s ∧
      ‖boxWord L (mixField e u₁ u₂) (mixFrame f χ₁ χ₂) (mixFrame (f' ν) σ₁ σ₂) ν a -
        ((1 - f) • boxWord L u₁ χ₁ σ₁ ν a + f • boxWord L u₂ χ₂ σ₂ ν a)‖ ≤
          9 / 4 * (f * (1 - f)) * s ^ 2 + 5 * κ * (f * (1 - f)) * s ∧
      ‖boxWord L (mixField e u₂ u₁) (mixFrame f χ₂ χ₁) (mixFrame (f' ν) σ₂ σ₁) ν a -
        ((1 - f) • boxWord L u₂ χ₂ σ₂ ν a + f • boxWord L u₁ χ₁ σ₁ ν a)‖ ≤
          9 / 4 * (f * (1 - f)) * s ^ 2 + 5 * κ * (f * (1 - f)) * s ∧
      ‖boxWord L (mixField e u₁ u₂) (mixFrame f χ₁ χ₂) (mixFrame (f' ν) σ₁ σ₂) ν a +
        boxWord L (mixField e u₂ u₁) (mixFrame f χ₂ χ₁) (mixFrame (f' ν) σ₂ σ₁) ν a -
          boxWord L u₁ χ₁ σ₁ ν a - boxWord L u₂ χ₂ σ₂ ν a‖ ≤
            29 / 4 * (f * (1 - f)) * s ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = f * (1 - f) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by
    rw [hw]
    exact weight_nonneg h.f0 h.f1
  -- the letters
  have hx : ∀ {u : LinkField} {χ σ : Pt → ℍ}, UnitLinks u → UnitFrame χ → UnitFrame σ →
      ∀ j < L + 2, ‖letters L u χ σ ν a j‖ = 1 := by
    intro u χ σ hu hχ hσ j hj
    rcases j with _ | j
    · exact (norm_star _).trans (hχ a)
    · by_cases hj' : j < L
      · rw [letters_link hj']
        exact hu _ _
      · have h1 : j = L := by omega
        rw [h1, letters_last]
        exact hσ _
  have hd : ∀ j < L + 2, ‖letters L u₁ χ₁ σ₁ ν a j - letters L u₂ χ₂ σ₂ ν a j‖ ≤ 1 := by
    intro j hj
    have t2 : t ≤ 1 := by linarith
    rcases j with _ | j
    · change ‖star (χ₁ a) - star (χ₂ a)‖ ≤ 1
      rw [← star_sub, norm_star]
      exact hχ.trans t2
    · by_cases hj' : j < L
      · rw [letters_link hj', letters_link hj']
        exact (link_sub_le t0 hδ (ahead_mem_links ha (Nat.succ_le_of_lt hj'))).trans t2
      · have h1 : j = L := by omega
        subst h1
        rw [letters_last, letters_last]
        exact hσ.trans t2
  have hd' : ∀ j < L + 2, ‖letters L u₂ χ₂ σ₂ ν a j - letters L u₁ χ₁ σ₁ ν a j‖ ≤ 1 :=
    fun j hj ↦ by
      rw [norm_sub_rev]
      exact hd j hj
  -- the parts
  have hp : ∀ j ≤ L + 2, 0 ≤ lineParts L f (f' ν) e ν a j ∧ lineParts L f (f' ν) e ν a j ≤ 1 ∧
      lineParts L f (f' ν) e ν a j * (1 - lineParts L f (f' ν) e ν a j) ≤ 3 / 2 * w := by
    have hf : f * (1 - f) ≤ 3 / 2 * w := by
      rw [← hw]
      linarith
    intro j hj
    rcases j with _ | j
    · exact ⟨h.f0, h.f1, hf⟩
    · by_cases hj' : j < L
      · rw [lineParts_link hj', hw]
        have m := (mem_links.mp (ahead_mem_links ha (ν := ν) (μ := ν)
          (Nat.succ_le_of_lt hj'))).1
        exact ⟨h.e0 _, h.e1 _, (slow_weight h m).2⟩
      · by_cases h1 : j = L
        · subst h1
          rw [lineParts_last, hw]
          exact ⟨h.g0 ν, h.g1 ν,
            (weight_between h.k1 h.f0 h.f1 (h.g0 ν) (h.g1 ν) (h.next ν)).2⟩
        · have h2 : j = L + 1 := by omega
          subst h2
          rw [lineParts_end]
          exact ⟨h.f0, h.f1, hf⟩
  have w2 : 0 ≤ 3 / 2 * w := by linarith
  have hv := moveSum_lineParts_le (ν := ν) hL h ha
  rw [← hw] at hv
  have v0 := moveSum_nonneg (lineParts L f (f' ν) e ν a) (L + 2)
  have s0 : 0 ≤ s := by
    rw [← hs]
    exact gapSum_nonneg _ _ _
  have k0 := h.k0
  have k1 := h.k1
  have x₁ := hx hu₁ hχ₁ hσ₁
  have x₂ := hx hu₂ hχ₂ hσ₂
  have c0 := norm_word_sub_le (L + 2) x₁ x₂
  have c1 := norm_word_part_le w2 (L + 2) x₁ x₂ (fun j hj ↦ (hp j hj).1)
    (fun j hj ↦ (hp j hj).2.1) (fun j hj ↦ (hp j hj).2.2) hd
  have c2 := norm_word_part_le w2 (L + 2) x₂ x₁ (fun j hj ↦ (hp j hj).1)
    (fun j hj ↦ (hp j hj).2.1) (fun j hj ↦ (hp j hj).2.2) hd'
  have c3 := norm_word_part_add_le w2 (L + 2) x₁ x₂ (fun j hj ↦ (hp j hj).1)
    (fun j hj ↦ (hp j hj).2.1) (fun j hj ↦ (hp j hj).2.2) hd
  rw [← word_mix, word_letters, word_letters, lineParts_end, sub_sub, hs] at c1
  rw [← word_mix, word_letters, word_letters, lineParts_end, sub_sub, gapSum_swap, hs] at c2
  rw [← word_mix, ← word_mix, word_letters, word_letters, hs] at c3
  rw [word_letters, word_letters, hs] at c0
  have b1 := mul_le_mul_of_nonneg_right hv s0
  have b2 := mul_le_mul_of_nonneg_right hv (sq_nonneg s)
  have b3 := mul_le_mul_of_nonneg_right k1 (mul_nonneg w0 (sq_nonneg s))
  have b4 := mul_nonneg w0 (sq_nonneg s)
  rw [← hw]
  refine ⟨c0, c1.trans ?_, c2.trans ?_, c3.trans ?_⟩
  · linarith only [b1]
  · linarith only [b1]
  · linarith only [b2, b3, b4]

/-- **(4) `noise_swap_le`.** THE NOISE OF A COARSE LINK for the two new pairs: at most that of the
    old ones, less twice the weight times the angle between the two means, up to a small error. -/
theorem noise_swap_le (hL : 0 < L) (h : Slow L κ f f' e) (hu₁ : UnitLinks u₁)
    (hu₂ : UnitLinks u₂) (hχ₁ : UnitFrame χ₁) (hχ₂ : UnitFrame χ₂) (hσ₁ : UnitFrame σ₁)
    (hσ₂ : UnitFrame σ₂) {t q : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q)
    (hδ : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4)
    (hχ : ∀ a ∈ midBlock L, ‖χ₁ a - χ₂ a‖ ≤ t)
    (hσ : ∀ a ∈ midBlock L, ‖σ₁ (ahead a ν L) - σ₂ (ahead a ν L)‖ ≤ t) {V : ℍ} (hV : ‖V‖ = 1)
    (g₁ : 1 / 2 ≤ inner ℝ (boxMean L u₁ χ₁ σ₁ ν) V)
    (g₂ : 1 / 2 ≤ inner ℝ (boxMean L u₂ χ₂ σ₂ ν) V)
    (n₁ : noise (boxMean L u₁ χ₁ σ₁ ν) V ≤ q ^ 2)
    (n₂ : noise (boxMean L u₂ χ₂ σ₂ ν) V ≤ q ^ 2) :
    noise (boxMean L (mixField e u₁ u₂) (mixFrame f χ₁ χ₂) (mixFrame (f' ν) σ₁ σ₂) ν) V +
        noise (boxMean L (mixField e u₂ u₁) (mixFrame f χ₂ χ₁) (mixFrame (f' ν) σ₂ σ₁) ν) V +
          2 * (f * (1 - f)) * (‖boxMean L u₁ χ₁ σ₁ ν‖ * ‖boxMean L u₂ χ₂ σ₂ ν‖ -
            inner ℝ (boxMean L u₁ χ₁ σ₁ ν) (boxMean L u₂ χ₂ σ₂ ν)) ≤
      noise (boxMean L u₁ χ₁ σ₁ ν) V + noise (boxMean L u₂ χ₂ σ₂ ν) V +
        6000 * (f * (1 - f) * t ^ 2 * (q + κ + t)) := by
  have w0 : 0 ≤ f * (1 - f) := weight_nonneg h.f0 h.f1
  have w1 := weight_le f
  obtain ⟨s, hs⟩ : ∃ s : Pt → ℝ, ∀ a, gapSum (letters L u₁ χ₁ σ₁ ν a) (letters L u₂ χ₂ σ₂ ν a)
    (L + 2) = s a := ⟨_, fun _ ↦ rfl⟩
  have line := fun a (ha : a ∈ midBlock L) ↦
    line_mix_le hL h hu₁ hu₂ hχ₁ hχ₂ hσ₁ hσ₂ t0 t1 hδ ha (hχ a ha) (hσ a ha) (hs a)
  -- the sums of the lines in the mean and in the mean square
  have m2 : ∑ a ∈ midBlock L, s a ^ 2 ≤ (L : ℝ) ^ 4 * (7 * t) ^ 2 := by
    have h1 : ∀ a ∈ midBlock L, s a ^ 2 ≤ 8 * t ^ 2 + 2 * lineGap L u₁ u₂ ν a ^ 2 :=
      fun a ha ↦ by
        have h2 := gapSum_letters_le (L := L) (u₁ := u₁) (u₂ := u₂) (hχ a ha) (hσ a ha)
        rw [hs] at h2
        have h3 : 0 ≤ s a := by
          rw [← hs]
          exact gapSum_nonneg _ _ _
        have h5 := pow_le_pow_left₀ h3 h2 2
        nlinarith only [h5, sq_nonneg (2 * t - lineGap L u₁ u₂ ν a)]
    have h2 := sum_le_sum h1
    have h3 := sum_sq_lineGap_le (L := L) ν hδ
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_midBlock, ← mul_sum] at h2
    have h5 : 0 ≤ (L : ℝ) ^ 4 * t ^ 2 := by positivity
    nlinarith only [h2, h3, h5]
  have m1 : ∑ a ∈ midBlock L, s a ≤ (L : ℝ) ^ 4 * (7 * t) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := midBlock L) (f := s)
    rw [card_midBlock] at h1
    refine le_of_sq_le_sq (h1.trans ((mul_le_mul_of_nonneg_left m2 (by positivity)).trans
      (le_of_eq ?_))) (by positivity)
    ring
  -- the errors of the two new means
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, F₁ = f * (1 - f) * t * (111 * t + 35 * κ) := ⟨_, rfl⟩
  have small : ∑ a ∈ midBlock L, (9 / 4 * (f * (1 - f)) * s a ^ 2 +
      5 * κ * (f * (1 - f)) * s a) ≤ (L : ℝ) ^ 4 * F₁ := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h1 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) w0)
    have h2 := mul_le_mul_of_nonneg_left m1
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) h.k0) w0)
    have h3 : 0 ≤ (L : ℝ) ^ 4 * (f * (1 - f) * t ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg w0 (sq_nonneg t))
    rw [hF₁]
    linarith only [h1, h2, h3]
  have mean_sub : ∀ {P A B : Pt → ℍ} (x y : ℝ), ((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L, P a -
      (x • (((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L, A a) +
        y • (((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L, B a)) =
      ((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L, (P a - (x • A a + y • B a)) := by
    intro P A B x y
    rw [sum_sub_distrib P fun a ↦ x • A a + y • B a, sum_add_distrib, ← smul_sum, ← smul_sum,
      smul_sub, smul_add, smul_comm x, smul_comm y]
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = boxMean L u₁ χ₁ σ₁ ν := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = boxMean L u₂ χ₂ σ₂ ν := ⟨_, rfl⟩
  obtain ⟨M₁', hM₁'⟩ : ∃ M₁', M₁' = boxMean L (mixField e u₁ u₂) (mixFrame f χ₁ χ₂)
    (mixFrame (f' ν) σ₁ σ₂) ν := ⟨_, rfl⟩
  obtain ⟨M₂', hM₂'⟩ : ∃ M₂', M₂' = boxMean L (mixField e u₂ u₁) (mixFrame f χ₂ χ₁)
    (mixFrame (f' ν) σ₂ σ₁) ν := ⟨_, rfl⟩
  have d1 : ‖M₁' - ((1 - f) • M₁ + f • M₂)‖ ≤ F₁ := by
    rw [hM₁', hM₁, hM₂]
    unfold boxMean
    rw [mean_sub]
    exact norm_mean_le hL (fun a ha ↦ (line a ha).2.1) small
  have d2 : ‖M₂' - ((1 - f) • M₂ + f • M₁)‖ ≤ F₁ := by
    rw [hM₂', hM₁, hM₂]
    unfold boxMean
    rw [mean_sub]
    exact norm_mean_le hL (fun a ha ↦ (line a ha).2.2.1) small
  have d3 : ‖(M₁' - ((1 - f) • M₁ + f • M₂)) + (M₂' - ((1 - f) • M₂ + f • M₁))‖ ≤
      356 * (f * (1 - f) * t ^ 2) := by
    have h1 : (M₁' - ((1 - f) • M₁ + f • M₂)) + (M₂' - ((1 - f) • M₂ + f • M₁)) =
        ((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L,
          (boxWord L (mixField e u₁ u₂) (mixFrame f χ₁ χ₂) (mixFrame (f' ν) σ₁ σ₂) ν a +
            boxWord L (mixField e u₂ u₁) (mixFrame f χ₂ χ₁) (mixFrame (f' ν) σ₂ σ₁) ν a -
              boxWord L u₁ χ₁ σ₁ ν a - boxWord L u₂ χ₂ σ₂ ν a) := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, smul_sub, smul_sub, smul_add]
      change _ = boxMean L (mixField e u₁ u₂) (mixFrame f χ₁ χ₂) (mixFrame (f' ν) σ₁ σ₂) ν +
        boxMean L (mixField e u₂ u₁) (mixFrame f χ₂ χ₁) (mixFrame (f' ν) σ₂ σ₁) ν -
          boxMean L u₁ χ₁ σ₁ ν - boxMean L u₂ χ₂ σ₂ ν
      rw [← hM₁, ← hM₂, ← hM₁', ← hM₂']
      module
    rw [h1]
    refine norm_mean_le hL (fun a ha ↦ (line a ha).2.2.2) ?_
    rw [← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 4) w0)
    have h3 : 0 ≤ (L : ℝ) ^ 4 * (f * (1 - f) * t ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg w0 (sq_nonneg t))
    linarith only [h2, h3]
  have d4 : ‖M₁ - M₂‖ ≤ 7 * t := by
    have h1 : M₁ - M₂ = ((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L,
        (boxWord L u₁ χ₁ σ₁ ν a - boxWord L u₂ χ₂ σ₂ ν a) := by
      rw [sum_sub_distrib, smul_sub, hM₁, hM₂]
      rfl
    rw [h1]
    exact norm_mean_le hL (fun a ha ↦ (line a ha).1) m1
  have unit : ∀ {u : LinkField} {χ σ : Pt → ℍ}, UnitLinks u → UnitFrame χ → UnitFrame σ →
      ‖boxMean L u χ σ ν‖ ≤ 1 := by
    intro u χ σ hu hχ hσ
    refine norm_mean_le hL (G := fun _ ↦ 1) (fun a _ ↦ le_of_eq ?_) (le_of_eq ?_)
    · rw [← word_letters]
      refine norm_word_of_unit _ fun j hj ↦ ?_
      rcases j with _ | j
      · exact (norm_star _).trans (hχ a)
      · by_cases hj' : j < L
        · rw [letters_link hj']
          exact hu _ _
        · have h1 : j = L := by omega
          rw [h1, letters_last]
          exact hσ _
    · rw [sum_const, nsmul_eq_mul, card_midBlock]
  have l1 := unit hu₁ hχ₁ hσ₁
  have l2 := unit hu₂ hχ₂ hσ₂
  rw [← hM₁] at l1 g₁ n₁
  rw [← hM₂] at l2 g₂ n₂
  rw [← hM₁, ← hM₂, ← hM₁', ← hM₂']
  have key := noise_pair_le hV l1 l2 g₁ g₂ h.f0 h.f1 d1
    (e₂ := M₂' - ((1 - f) • M₂ + f • M₁)) d2 d3 d4
  have r1 : (1 - f) • M₁ + f • M₂ + (M₁' - ((1 - f) • M₁ + f • M₂)) = M₁' := by abel
  have r2 : f • M₁ + (1 - f) • M₂ + (M₂' - ((1 - f) • M₂ + f • M₁)) = M₂' := by abel
  rw [r1, r2, hF₁] at key
  have r3 : √(noise M₁ V + noise M₂ V) ≤ 2 * q := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith only [n₁, n₂, sq_nonneg q]
  have r4 := noise_numbers w0 w1 h.k0 h.k1 t0 t1 q0 r3
  linarith only [key, r4]

end Noise

/-! ## Section 5. The frames of a cube -/

section Excess

variable {k : Pt} {u u₁ u₂ : LinkField} {h₁ h₂ : Pt → ℍ}

/-- The sum over the links in the letters of the abstract statements. -/
theorem boxSum_turn_eq (k : Pt) (u : LinkField) (h : Pt → ℍ) : boxSum k (turn h u) =
    frameSum (allLinks k) (fun i ↦ i.2) (fun i ↦ up i.2 i.1) (fun i ↦ u i.1 i.2) h :=
  (sum_allLinks k fun i ↦ ‖star (h i.2) * u i.1 i.2 * h (up i.2 i.1) - 1‖ ^ 2).symm

theorem boxSum_eq (k : Pt) (u : LinkField) :
    boxSum k u = ∑ i ∈ allLinks k, ‖u i.1 i.2 - 1‖ ^ 2 :=
  (sum_allLinks k fun i ↦ ‖u i.1 i.2 - 1‖ ^ 2).symm

theorem boxSum_eq_one (k : Pt) (u : LinkField) : boxSum k u =
    frameSum (allLinks k) (fun i ↦ i.2) (fun i ↦ up i.2 i.1) (fun i ↦ u i.1 i.2) 1 := by
  rw [boxSum_eq]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.one_apply, Pi.one_apply, star_one, one_mul, mul_one]

/-- **(5) `certificate_pair`.** The certificate of a least frame of a field of small energy, against
    any other frame. -/
theorem certificate_pair (h0 : ∀ i, 0 < k i) (hd : ∀ i j, k i ≤ k j + 1) (hu : UnitLinks u)
    (hE : energy k u ≤ 1 / 100000000) (a₁ : UnitFrame h₁) (l₁ : LeastFrame k (turn h₁ u))
    (a₂ : UnitFrame h₂) :
    boxSum k (turn h₁ u) + 1 / 2 * ∑ i ∈ allLinks k,
      ‖lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₂ i -
        lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i‖ ^ 2 ≤ boxSum k (turn h₂ u) := by
  obtain ⟨n, hn, hk, hk'⟩ := exists_side h0 hd
  have s1 := (leastFrame_spec hu h0 hd hE a₁ l₁).1
  have s2 : size k (turn h₁ u) ≤ 1 / 6656 := by linarith
  have hχ : UnitFrame fun y ↦ star (h₁ y) * h₂ y :=
    unitFrame_mul (χ := fun y ↦ star (h₁ y)) (fun y ↦ (norm_star _).trans (a₁ y)) a₂
  have c := certificate hn hk hk' (fun z hz ↦ div_eq_zero_of_leastFrame l₁ hz)
    (fun μ y hy ↦ re_ge_of_size (unitLinks_turn hu a₁) (by linarith) hy)
    ((sum_sqrt_imPart_le k _).trans s2) hχ
  have e1 : (fun y ↦ h₁ y * (star (h₁ y) * h₂ y)) = h₂ := funext fun y ↦ by
    rw [← mul_assoc, mul_star_of_unit (a₁ y), one_mul]
  rw [turn_turn, e1] at c
  have e2 : ∑ i ∈ allLinks k, ‖lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₂ i -
      lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i‖ ^ 2 = ∑ μ, ∑ y ∈ links k μ,
        ‖star (h₁ (up y μ)) * h₂ (up y μ) - star (h₁ y) * h₂ y‖ ^ 2 := by
    rw [sum_allLinks]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [norm_lift_sub_lift a₁ a₂, norm_sub_rev]
  rw [e2]
  exact c

/-- **(5) `excess_swap_le`.** THE EXCESS OF THE FRAMES of two new pairs in a cube. The numbers `m`
    are below the sums over the links in every frame of the old fields, the numbers `m'` are taken
    by a frame of the new ones. The new framed links are the mixtures of the old ones up to the
    errors `e₁`, `e₂`. -/
theorem excess_swap_le (h0 : ∀ i, 0 < k i) (hd : ∀ i j, k i ≤ k j + 1)
    {v₁ v₂ v₁' v₂' e₁ e₂ : LinkField} (hv₁ : UnitLinks v₁') (hv₂ : UnitLinks v₂') {η : ℝ}
    (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (he₁ : ∀ i ∈ allLinks k, v₁' i.1 i.2 = (1 - η) • v₁ i.1 i.2 + η • v₂ i.1 i.2 + e₁ i.1 i.2)
    (he₂ : ∀ i ∈ allLinks k, v₂' i.1 i.2 = (1 - η) • v₂ i.1 i.2 + η • v₁ i.1 i.2 + e₂ i.1 i.2)
    (hE₁ : energy k v₁' ≤ 1 / 100000000) (hE₂ : energy k v₂' ≤ 1 / 100000000)
    {m₁ m₂ m₁' m₂' : ℝ} (hm₁ : ∀ h, UnitFrame h → m₁ ≤ boxSum k (turn h v₁))
    (hm₂ : ∀ h, UnitFrame h → m₂ ≤ boxSum k (turn h v₂))
    (hm₁' : ∃ h, UnitFrame h ∧ boxSum k (turn h v₁') ≤ m₁')
    (hm₂' : ∃ h, UnitFrame h ∧ boxSum k (turn h v₂') ≤ m₂') {A B P Q : ℝ} (A0 : 0 ≤ A)
    (B0 : 0 ≤ B) (P0 : 0 ≤ P) (Q0 : 0 ≤ Q)
    (hA : ∑ i ∈ allLinks k, ‖e₁ i.1 i.2 + e₂ i.1 i.2‖ ^ 2 ≤ A ^ 2)
    (hB : ∑ i ∈ allLinks k, ‖e₂ i.1 i.2‖ ^ 2 ≤ B ^ 2) (hP : boxSum k v₁' ≤ P ^ 2)
    (hQ : ∑ i ∈ allLinks k, ‖v₁' i.1 i.2 - v₂' i.1 i.2‖ ^ 2 ≤ Q ^ 2) :
    (boxSum k v₁' - m₁') + (boxSum k v₂' - m₂') ≤
      (boxSum k v₁ - m₁) + (boxSum k v₂ - m₂) + 4 * (A * P) + 4 * (B * Q) := by
  obtain ⟨h₁, a₁, l₁⟩ := exists_leastFrame k v₁'
  obtain ⟨h₂, a₂, l₂⟩ := exists_leastFrame k v₂'
  -- a least frame is not above the frame that is given
  have low : ∀ {v : LinkField} {h : Pt → ℍ} {m : ℝ}, UnitFrame h → LeastFrame k (turn h v) →
      (∃ h, UnitFrame h ∧ boxSum k (turn h v) ≤ m) → boxSum k (turn h v) ≤ m := by
    rintro v h m ha hl ⟨g, hg, hm⟩
    refine le_trans ?_ hm
    have h1 := hl _ (unitFrame_mul (χ := fun y ↦ star (h y))
      (fun y ↦ (norm_star _).trans (ha y)) hg)
    have e1 : (fun y ↦ h y * (star (h y) * g y)) = g := funext fun y ↦ by
      rw [← mul_assoc, mul_star_of_unit (ha y), one_mul]
    rwa [turn_turn, e1] at h1
  have b1 := low a₁ l₁ hm₁'
  have b2 := low a₂ l₂ hm₂'
  have key := excess_pair_le (s := allLinks k) (p := fun i ↦ i.2) (q := fun i ↦ up i.2 i.1)
    (v₁ := fun i ↦ v₁ i.1 i.2) (v₂ := fun i ↦ v₂ i.1 i.2) (v₁' := fun i ↦ v₁' i.1 i.2)
    (v₂' := fun i ↦ v₂' i.1 i.2) (e₁ := fun i ↦ e₁ i.1 i.2) (e₂ := fun i ↦ e₂ i.1 i.2) η0 η1 he₁
    he₂ a₁ a₂ (fun h hh ↦ (hm₁ h hh).trans (le_of_eq (boxSum_turn_eq k v₁ h)))
    fun h hh ↦ (hm₂ h hh).trans (le_of_eq (boxSum_turn_eq k v₂ h))
  -- what the first least frame adds to the unit
  have c1 : ∑ i ∈ allLinks k, ‖lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i‖ ^ 2 ≤
      (2 * P) ^ 2 := by
    have h1 := l₁ _ (fun y ↦ (norm_star _).trans (a₁ y) : UnitFrame fun y ↦ star (h₁ y))
    have e1 : (fun y ↦ h₁ y * star (h₁ y)) = 1 := funext fun y ↦ mul_star_of_unit (a₁ y)
    rw [turn_turn, e1, boxSum_turn_eq, boxSum_turn_eq] at h1
    have h2 := sum_sq_lift_le a₁ h1
    rw [← boxSum_eq_one] at h2
    refine h2.trans ?_
    rw [mul_pow]
    linarith
  -- the two least frames are near
  have c2 : ∑ i ∈ allLinks k, ‖lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₂ i -
      lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i‖ ^ 2 ≤ (2 * Q) ^ 2 := by
    have h1 := certificate_pair h0 hd hv₁ hE₁ a₁ l₁ a₂
    have h2 := certificate_pair h0 hd hv₂ hE₂ a₂ l₂ a₁
    have e1 : ∑ i ∈ allLinks k, ‖lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i -
        lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₂ i‖ ^ 2 =
        ∑ i ∈ allLinks k, ‖lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₂ i -
          lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i‖ ^ 2 :=
      sum_congr rfl fun i _ ↦ congrArg (fun x : ℝ ↦ x ^ 2) (norm_sub_rev _ _)
    rw [e1] at h2
    rw [boxSum_turn_eq, boxSum_turn_eq] at h1 h2
    refine (sum_sq_lift_sub_le a₁ a₂ h1 h2).trans ?_
    rw [mul_pow]
    linarith
  have d1 : ∑ i ∈ allLinks k, inner ℝ (e₁ i.1 i.2 + e₂ i.1 i.2)
      (lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i) ≤ A * (2 * P) :=
    (sum_le_sum fun i _ ↦ real_inner_le_norm _ _).trans
      (sum_mul_le_of_sq A0 (by positivity) hA c1)
  have d2 : ∑ i ∈ allLinks k, inner ℝ (e₂ i.1 i.2)
      (lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₂ i -
        lift (fun i ↦ i.2) (fun i ↦ up i.2 i.1) h₁ i) ≤ B * (2 * Q) :=
    (sum_le_sum fun i _ ↦ real_inner_le_norm _ _).trans
      (sum_mul_le_of_sq B0 (by positivity) hB c2)
  rw [← boxSum_eq_one, ← boxSum_eq_one, ← boxSum_eq_one, ← boxSum_eq_one, ← boxSum_turn_eq,
    ← boxSum_turn_eq] at key
  linarith only [key, b1, b2, d1, d2]

end Excess

section Frames

variable {L : ℕ} {κ f : ℝ} {f' : Fin 4 → ℝ} {e : Pt → ℝ} {u₁ u₂ : LinkField} {χ₁ χ₂ : Pt → ℍ}

/-- How the sums over the links of a cube go together. -/
theorem frame_numbers {w κ t q l b : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1 / 4) (k0 : 0 ≤ κ)
    (k1 : κ ≤ 1 / 2) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q)
    (hb : b = w * l * t * (406 * t + 23 * κ)) :
    4 * (733 * w * l * t ^ 2 * (3 * q * l + 2 * b)) + 4 * (b * (8 * l * t + 3 * b)) ≤
      600000 * (w * l ^ 2 * t ^ 2 * (q + κ + t)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 406 * t + 23 * κ := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by
    rw [hs]
    positivity
  have s1 : s ≤ 429 / 2 := by
    rw [hs]
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = w * l ^ 2 * t ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg w0 (sq_nonneg l)) (sq_nonneg t)
  have b1 : w * s ≤ 429 / 8 := by
    have h := mul_le_mul w1 s1 s0 (by norm_num)
    linarith
  have b2 := mul_le_mul_of_nonneg_left b1 (mul_nonneg X0 t0)
  have b3 := mul_le_mul_of_nonneg_left b1 (mul_nonneg X0 s0)
  have b4 := mul_nonneg X0 q0
  have b5 := mul_nonneg X0 k0
  have b6 := mul_nonneg X0 t0
  have e1 : 4 * (733 * w * l * t ^ 2 * (3 * q * l + 2 * b)) + 4 * (b * (8 * l * t + 3 * b)) =
      8796 * (X * q) + 5864 * (X * t * (w * s)) + 32 * (X * s) + 12 * (X * s * (w * s)) := by
    rw [hb, ← hs, hX]
    ring
  have e2 : X * s = 406 * (X * t) + 23 * (X * κ) := by
    rw [hs]
    ring
  rw [e1, ← hX]
  rw [e2] at b3 ⊢
  linarith only [b2, b3, b4, b5, b6]

/-- The squares of sums of three and four numbers. -/
theorem sq_three_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

theorem sq_four_le (x y z s : ℝ) :
    (x + y + z + s) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + s ^ 2) := by
  nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - s), sq_nonneg (y - z),
    sq_nonneg (y - s), sq_nonneg (z - s)]

/-- **(5) `frames_swap_le`.** THE FRAMES OF A COARSE SITE for the two new pairs: their excess is at
    most that of the old ones, up to `L ^ 2` times a small error with the weight. The new frames
    `χ₁'`, `χ₂'` are the new points at the sites of the cube. -/
theorem frames_swap_le (hL : 0 < L) (h : Slow L κ f f' e) (hu₁ : UnitLinks u₁)
    (hu₂ : UnitLinks u₂) (hχ₁ : UnitFrame χ₁) (hχ₂ : UnitFrame χ₂) {t q : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hδ : ∑ i ∈ allLinks (cubeBox L), ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4)
    (hβ : ∑ i ∈ allLinks (cubeBox L), ‖turn χ₁ u₁ i.1 i.2 - turn χ₂ u₂ i.1 i.2‖ ^ 4 ≤ t ^ 4)
    (hχ : ∀ a ∈ sites (cubeBox L), ‖χ₁ a - χ₂ a‖ ≤ t)
    (hq₁ : boxSum (cubeBox L) (turn χ₁ u₁) ≤ q ^ 2 * (L : ℝ) ^ 2)
    (hq₂ : boxSum (cubeBox L) (turn χ₂ u₂) ≤ q ^ 2 * (L : ℝ) ^ 2)
    {χ₁' χ₂' : Pt → ℍ} (hχ₁' : UnitFrame χ₁') (hχ₂' : UnitFrame χ₂')
    (new₁ : ∀ a ∈ sites (cubeBox L), χ₁' a = part f (χ₁ a) (χ₂ a))
    (new₂ : ∀ a ∈ sites (cubeBox L), χ₂' a = part f (χ₂ a) (χ₁ a))
    (hw₁ : UnitLinks (mixField e u₁ u₂)) (hw₂ : UnitLinks (mixField e u₂ u₁))
    (hE₁ : energy (cubeBox L) (mixField e u₁ u₂) ≤ 1 / 100000000)
    (hE₂ : energy (cubeBox L) (mixField e u₂ u₁) ≤ 1 / 100000000) {m₁ m₂ m₁' m₂' : ℝ}
    (hm₁ : ∀ h, UnitFrame h → m₁ ≤ boxSum (cubeBox L) (turn h u₁))
    (hm₂ : ∀ h, UnitFrame h → m₂ ≤ boxSum (cubeBox L) (turn h u₂))
    (hm₁' : ∃ h, UnitFrame h ∧ boxSum (cubeBox L) (turn h (mixField e u₁ u₂)) ≤ m₁')
    (hm₂' : ∃ h, UnitFrame h ∧ boxSum (cubeBox L) (turn h (mixField e u₂ u₁)) ≤ m₂') :
    (boxSum (cubeBox L) (turn χ₁' (mixField e u₁ u₂)) - m₁') +
        (boxSum (cubeBox L) (turn χ₂' (mixField e u₂ u₁)) - m₂') ≤
      (boxSum (cubeBox L) (turn χ₁ u₁) - m₁) + (boxSum (cubeBox L) (turn χ₂ u₂) - m₂) +
        600000 * (f * (1 - f) * (L : ℝ) ^ 2 * t ^ 2 * (q + κ + t)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = f * (1 - f) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by
    rw [hw]
    exact weight_nonneg h.f0 h.f1
  have w1 : w ≤ 1 / 4 := by
    rw [hw]
    exact weight_le f
  have k0 := h.k0
  have k1 := h.k1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  -- the new points are unit quaternions where the old ones are near
  have near_link : ∀ {μ b}, b ∈ links (cubeBox L) μ → ‖u₁ μ b - u₂ μ b‖ ≤ 1 := fun hb ↦
    (link_sub_le t0 hδ hb).trans (by linarith)
  -- the framed links, old and new
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = turn χ₁ u₁ := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v₂, v₂ = turn χ₂ u₂ := ⟨_, rfl⟩
  obtain ⟨v₁', hv₁'⟩ : ∃ v₁', v₁' = turn χ₁' (mixField e u₁ u₂) := ⟨_, rfl⟩
  obtain ⟨v₂', hv₂'⟩ : ∃ v₂', v₂' = turn χ₂' (mixField e u₂ u₁) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : LinkField, ∀ μ a, e₁ μ a =
    v₁' μ a - ((1 - f) • v₁ μ a + f • v₂ μ a) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : LinkField, ∀ μ a, e₂ μ a =
    v₂' μ a - ((1 - f) • v₂ μ a + f • v₁ μ a) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (_ : Fin 4) × Pt → ℝ, ∀ i, g i = ‖v₁ i.1 i.2 - v₂ i.1 i.2‖ +
    ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ + t * ‖v₁ i.1 i.2 - 1‖ + t * ‖v₂ i.1 i.2 - 1‖ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : (_ : Fin 4) × Pt → ℝ, ∀ i, d i = ‖u₁ i.1 i.2 - u₂ i.1 i.2‖ :=
    ⟨_, fun _ ↦ rfl⟩
  -- one framed link
  have one : ∀ i ∈ allLinks (cubeBox L),
      ‖e₁ i.1 i.2‖ ≤ w * (19 * t * g i + 3 * κ * d i + 5 * d i ^ 2) ∧
      ‖e₂ i.1 i.2‖ ≤ w * (19 * t * g i + 3 * κ * d i + 5 * d i ^ 2) ∧
      ‖e₁ i.1 i.2 + e₂ i.1 i.2‖ ≤ w * (42 * t * g i + 10 * d i ^ 2) := by
    intro i hi
    have hb := mem_allLinks.mp hi
    have hs := (mem_links.mp hb).1
    have key := framed_pair_le (hχ₁ i.2) (hχ₂ i.2) (hχ₁ (up i.2 i.1)) (hχ₂ (up i.2 i.1))
      (hu₁ i.1 i.2) (hu₂ i.1 i.2) (v₁ := v₁ i.1 i.2) (v₂ := v₂ i.1 i.2) (by rw [hv₁]; rfl)
      (by rw [hv₂]; rfl) h.f0 h.f1 (h.e0 i.2) (h.e1 i.2) (by linarith : κ ≤ 1) (h.near i.2 hs)
      (by linarith : t ≤ 1) (hχ i.2 hs) (hχ _ (up_mem_sites hb)) (near_link hb) (γ := g i)
      (le_of_eq (by rw [hg]; ring))
    rw [← hw, ← hd] at key
    have r1 : star (part f (χ₁ i.2) (χ₂ i.2)) * part (e i.2) (u₁ i.1 i.2) (u₂ i.1 i.2) *
        part f (χ₁ (up i.2 i.1)) (χ₂ (up i.2 i.1)) = v₁' i.1 i.2 := by
      rw [hv₁', ← new₁ _ hs, ← new₁ _ (up_mem_sites hb)]
      rfl
    have r2 : star (part f (χ₂ i.2) (χ₁ i.2)) * part (e i.2) (u₂ i.1 i.2) (u₁ i.1 i.2) *
        part f (χ₂ (up i.2 i.1)) (χ₁ (up i.2 i.1)) = v₂' i.1 i.2 := by
      rw [hv₂', ← new₂ _ hs, ← new₂ _ (up_mem_sites hb)]
      rfl
    rw [r1, r2, ← he₁, ← he₂] at key
    refine ⟨key.1.trans (le_of_eq (by ring)), key.2.1.trans (le_of_eq (by ring)),
      key.2.2.trans (le_of_eq (by ring))⟩
  -- the sums of the squares
  have q2 : q ^ 2 ≤ 1 := pow_le_one₀ q0 q1
  rw [← hv₁, boxSum_eq] at hq₁
  rw [← hv₂, boxSum_eq] at hq₂
  rw [← hv₁, ← hv₂] at hβ
  have D2 : ∑ i ∈ allLinks (cubeBox L), d i ^ 2 ≤ 18 * (L : ℝ) ^ 2 * t ^ 2 := by
    simp only [hd]
    exact sum_sq_le_of_four hδ
  have D4 : ∑ i ∈ allLinks (cubeBox L), (d i ^ 2) ^ 2 ≤ t ^ 4 := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hδ
    rw [hd]
    ring
  have B2 := sum_sq_le_of_four (L := L) hβ
  have t2 : t ^ 2 ≤ 1 / 4 := by nlinarith only [t0, t1]
  have L2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have a0 : 0 ≤ (L : ℝ) ^ 2 * t ^ 2 := by positivity
  have t4 : t ^ 4 ≤ (L : ℝ) ^ 2 * t ^ 2 * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right L2 (by positivity : 0 ≤ t ^ 2 * t ^ 2)
    linarith only [h1]
  have G2 : ∑ i ∈ allLinks (cubeBox L), g i ^ 2 ≤ 152 * ((L : ℝ) ^ 2 * t ^ 2) := by
    have h1 : ∀ i ∈ allLinks (cubeBox L), g i ^ 2 ≤ 4 * (‖v₁ i.1 i.2 - v₂ i.1 i.2‖ ^ 2 +
        d i ^ 2 + t ^ 2 * ‖v₁ i.1 i.2 - 1‖ ^ 2 + t ^ 2 * ‖v₂ i.1 i.2 - 1‖ ^ 2) := fun i _ ↦ by
      rw [hg, ← hd]
      refine (sq_four_le _ _ _ _).trans (le_of_eq ?_)
      ring
    have h2 := sum_le_sum h1
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left hq₁ (sq_nonneg t)
    have h5 := mul_le_mul_of_nonneg_left hq₂ (sq_nonneg t)
    have h6 := mul_le_mul_of_nonneg_right q2 a0
    linarith only [h2, h3, h5, h6, B2, D2]
  obtain ⟨b, hb⟩ : ∃ b, b = w * L * t * (406 * t + 23 * κ) := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by
    rw [hb]
    positivity
  have errs : ∀ {x : LinkField}, (∀ i ∈ allLinks (cubeBox L),
      ‖x i.1 i.2‖ ≤ w * (19 * t * g i + 3 * κ * d i + 5 * d i ^ 2)) →
        ∑ i ∈ allLinks (cubeBox L), ‖x i.1 i.2‖ ^ 2 ≤ b ^ 2 := by
    intro x hx
    have h1 : ∀ i ∈ allLinks (cubeBox L), ‖x i.1 i.2‖ ^ 2 ≤
        w ^ 2 * (3 * (361 * t ^ 2 * g i ^ 2 + 9 * κ ^ 2 * d i ^ 2 + 25 * (d i ^ 2) ^ 2)) :=
      fun i hi ↦ by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hx i hi) 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ((sq_three_le _ _ _).trans (le_of_eq ?_)) (sq_nonneg w)
        ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left G2 (sq_nonneg t)
    have h3 := mul_le_mul_of_nonneg_left D2 (sq_nonneg κ)
    have h5 : 3 * (361 * t ^ 2 * ∑ i ∈ allLinks (cubeBox L), g i ^ 2 +
        9 * κ ^ 2 * ∑ i ∈ allLinks (cubeBox L), d i ^ 2 +
          25 * ∑ i ∈ allLinks (cubeBox L), (d i ^ 2) ^ 2) ≤
        (L * t * (406 * t + 23 * κ)) ^ 2 := by
      have h6 : 0 ≤ (L : ℝ) ^ 2 * t ^ 2 * (t * κ) := mul_nonneg a0 (mul_nonneg t0 k0)
      have h7 : 0 ≤ (L : ℝ) ^ 2 * t ^ 2 * t ^ 2 := mul_nonneg a0 (sq_nonneg t)
      have h8 : 0 ≤ (L : ℝ) ^ 2 * t ^ 2 * κ ^ 2 := mul_nonneg a0 (sq_nonneg κ)
      nlinarith only [h2, h3, h6, h7, h8, D4, t4]
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg w)).trans (le_of_eq ?_)
    rw [hb]
    ring
  have E1 := errs fun i hi ↦ (one i hi).1
  have E2 := errs fun i hi ↦ (one i hi).2.1
  have hA : ∑ i ∈ allLinks (cubeBox L), ‖e₁ i.1 i.2 + e₂ i.1 i.2‖ ^ 2 ≤
      (733 * w * L * t ^ 2) ^ 2 := by
    have h1 : ∀ i ∈ allLinks (cubeBox L), ‖e₁ i.1 i.2 + e₂ i.1 i.2‖ ^ 2 ≤
        w ^ 2 * (3528 * t ^ 2 * g i ^ 2 + 200 * (d i ^ 2) ^ 2) := fun i hi ↦ by
      refine (pow_le_pow_left₀ (norm_nonneg _) (one i hi).2.2 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
      nlinarith only [sq_nonneg (42 * t * g i - 10 * d i ^ 2)]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left G2 (sq_nonneg t)
    have h5 : 3528 * t ^ 2 * ∑ i ∈ allLinks (cubeBox L), g i ^ 2 +
        200 * ∑ i ∈ allLinks (cubeBox L), (d i ^ 2) ^ 2 ≤ (733 * L * t ^ 2) ^ 2 := by
      have h7 : 0 ≤ (L : ℝ) ^ 2 * t ^ 2 * t ^ 2 := mul_nonneg a0 (sq_nonneg t)
      nlinarith only [h2, h7, D4, t4]
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg w)).trans (le_of_eq ?_)
    ring
  have split₁ : ∀ i ∈ allLinks (cubeBox L), v₁' i.1 i.2 =
      (1 - f) • v₁ i.1 i.2 + f • v₂ i.1 i.2 + e₁ i.1 i.2 := fun i _ ↦ by
    rw [he₁]
    abel
  have split₂ : ∀ i ∈ allLinks (cubeBox L), v₂' i.1 i.2 =
      (1 - f) • v₂ i.1 i.2 + f • v₁ i.1 i.2 + e₂ i.1 i.2 := fun i _ ↦ by
    rw [he₂]
    abel
  have f2 : 0 ≤ 1 - f := sub_nonneg.mpr h.f1
  have hP : boxSum (cubeBox L) v₁' ≤ (3 * q * L + 2 * b) ^ 2 := by
    rw [boxSum_eq]
    have h1 : ∀ i ∈ allLinks (cubeBox L), ‖v₁' i.1 i.2 - 1‖ ^ 2 ≤
        3 * (‖v₁ i.1 i.2 - 1‖ ^ 2 + ‖v₂ i.1 i.2 - 1‖ ^ 2 + ‖e₁ i.1 i.2‖ ^ 2) := fun i hi ↦ by
      have h2 : v₁' i.1 i.2 - 1 = (1 - f) • (v₁ i.1 i.2 - 1) + f • (v₂ i.1 i.2 - 1) +
          e₁ i.1 i.2 := by
        rw [split₁ i hi]
        module
      have h3 : ‖v₁' i.1 i.2 - 1‖ ≤ ‖v₁ i.1 i.2 - 1‖ + ‖v₂ i.1 i.2 - 1‖ + ‖e₁ i.1 i.2‖ := by
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ ?_)) le_rfl)
        · rw [norm_smul, Real.norm_of_nonneg f2]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.f0])
        · rw [norm_smul, Real.norm_of_nonneg h.f0]
          exact mul_le_of_le_one_left (norm_nonneg _) h.f1
      exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (sq_three_le _ _ _)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    have h2 : 0 ≤ q * L * b := mul_nonneg (mul_nonneg q0 hL0) b0
    nlinarith only [hq₁, hq₂, E1, h2, sq_nonneg (q * L), sq_nonneg b]
  have hQ : ∑ i ∈ allLinks (cubeBox L), ‖v₁' i.1 i.2 - v₂' i.1 i.2‖ ^ 2 ≤
      (8 * L * t + 3 * b) ^ 2 := by
    have h1 : ∀ i ∈ allLinks (cubeBox L), ‖v₁' i.1 i.2 - v₂' i.1 i.2‖ ^ 2 ≤
        3 * (‖v₁ i.1 i.2 - v₂ i.1 i.2‖ ^ 2 + ‖e₁ i.1 i.2‖ ^ 2 + ‖e₂ i.1 i.2‖ ^ 2) :=
      fun i hi ↦ by
        have h2 : v₁' i.1 i.2 - v₂' i.1 i.2 = (1 - 2 * f) • (v₁ i.1 i.2 - v₂ i.1 i.2) +
            e₁ i.1 i.2 - e₂ i.1 i.2 := by
          rw [split₁ i hi, split₂ i hi]
          module
        have h3 : ‖v₁' i.1 i.2 - v₂' i.1 i.2‖ ≤
            ‖v₁ i.1 i.2 - v₂ i.1 i.2‖ + ‖e₁ i.1 i.2‖ + ‖e₂ i.1 i.2‖ := by
          rw [h2]
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ le_rfl)) le_rfl)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (abs_le.mpr ⟨by linarith [h.f1], by linarith [h.f0]⟩)
        exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (sq_three_le _ _ _)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    have h2 : 0 ≤ L * t * b := mul_nonneg (mul_nonneg hL0 t0) b0
    nlinarith only [B2, E1, E2, h2, a0, sq_nonneg b]
  -- a frame of the new field, read from the new framed links
  have back : ∀ {χ : Pt → ℍ} {u : LinkField} {m : ℝ}, UnitFrame χ →
      (∃ h, UnitFrame h ∧ boxSum (cubeBox L) (turn h u) ≤ m) →
        ∃ h, UnitFrame h ∧ boxSum (cubeBox L) (turn h (turn χ u)) ≤ m := by
    rintro χ u m hχ ⟨h, hh, hm⟩
    refine ⟨_, unitFrame_mul (χ := fun y ↦ star (χ y)) (fun y ↦ (norm_star _).trans (hχ y)) hh, ?_⟩
    have r1 : (fun y ↦ χ y * (star (χ y) * h y)) = h := funext fun y ↦ by
      rw [← mul_assoc, mul_star_of_unit (hχ y), one_mul]
    rwa [turn_turn, r1]
  have key := excess_swap_le (k := cubeBox L) (fun _ ↦ Nat.mul_pos (by norm_num) hL)
    (fun _ _ ↦ Nat.le_succ _) (v₁ := v₁) (v₂ := v₂) (v₁' := v₁') (v₂' := v₂') (e₁ := e₁)
    (e₂ := e₂) (by rw [hv₁']; exact unitLinks_turn hw₁ hχ₁')
    (by rw [hv₂']; exact unitLinks_turn hw₂ hχ₂') h.f0 h.f1 split₁ split₂
    (by rw [hv₁', energy_turn hχ₁']; exact hE₁) (by rw [hv₂', energy_turn hχ₂']; exact hE₂)
    (m₁ := m₁) (m₂ := m₂) (m₁' := m₁') (m₂' := m₂')
    (fun h hh ↦ by
      rw [hv₁, turn_turn]
      exact hm₁ _ (unitFrame_mul hχ₁ hh))
    (fun h hh ↦ by
      rw [hv₂, turn_turn]
      exact hm₂ _ (unitFrame_mul hχ₂ hh))
    (by rw [hv₁']; exact back hχ₁' hm₁') (by rw [hv₂']; exact back hχ₂' hm₂')
    (by positivity : 0 ≤ 733 * w * L * t ^ 2) b0 (by positivity : 0 ≤ 3 * q * L + 2 * b)
    (by positivity : 0 ≤ 8 * L * t + 3 * b) hA E2 hP hQ
  have last := frame_numbers w0 w1 k0 k1 t0 t1 q0 hb
  rw [← hw, ← hv₁, ← hv₂, ← hv₁', ← hv₂']
  linarith only [key, last]

end Frames

/-! ## Section 6. The two new pairs of a block step -/

section Swapped

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

theorem part_zero {x : ℍ} (hx : ‖x‖ = 1) (y : ℍ) : part 0 x y = x := by
  unfold part chord
  rw [zero_smul, sub_zero, hx, inv_one, one_smul]

open Classical in
/-- **(6) `swapped`.** The group element of the new point. -/
def swapped (η : ℝ) (g₁ g₂ : SU2Group) : SU2Group :=
  if h : ∃ g : SU2Group, quat g = part η (quat g₁) (quat g₂) then h.choose else g₁

theorem quat_swapped {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {g₁ g₂ : SU2Group}
    (h : η = 0 ∨ ‖quat g₁ - quat g₂‖ ≤ 1) :
    quat (swapped η g₁ g₂) = part η (quat g₁) (quat g₂) := by
  have h2 : ‖part η (quat g₁) (quat g₂)‖ = 1 := by
    rcases h with h | h
    · rw [h, part_zero (norm_quat g₁), norm_quat]
    · exact norm_part (norm_quat _) (norm_quat _) h0 h1 h
  have h3 : ∃ g : SU2Group, quat g = part η (quat g₁) (quat g₂) := exists_quat_eq h2
  unfold swapped
  simp only [h3, ↓reduceDIte]
  exact h3.choose_spec

theorem swapped_zero (g₁ g₂ : SU2Group) : swapped 0 g₁ g₂ = g₁ := quat_injective (by
  rw [quat_swapped le_rfl zero_le_one (Or.inl rfl), part_zero (norm_quat _)])

/-- **(6) `swapField`.** The first fine field with the parts `e` of the second one, one part for all
    links from a site. -/
def swapField (e : Site4D Nf → ℝ) (U₁ U₂ : Link4D Nf → SU2Group) : Link4D Nf → SU2Group :=
  fun l ↦ swapped (e l.1) (U₁ l) (U₂ l)

/-- **(6) `swapFrames`.** The first frames with the parts `f` of the second ones, one part for all
    frames of a coarse site. -/
def swapFrames (f : Site4D Nc → ℝ) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) :
    Site4D Nc × Site4D Nf → SU2Group := fun p ↦ swapped (f p.1) (r₁ p) (r₂ p)

/-- Where nothing of the second field is swapped in, the first one stays. -/
theorem swapField_of_zero {e : Site4D Nf → ℝ} {U₁ U₂ : Link4D Nf → SU2Group} {l : Link4D Nf}
    (h : e l.1 = 0) : swapField e U₁ U₂ l = U₁ l := by
  unfold swapField
  rw [h, swapped_zero]

theorem swapFrames_of_zero {f : Site4D Nc → ℝ} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
    {p : Site4D Nc × Site4D Nf} (h : f p.1 = 0) : swapFrames f r₁ r₂ p = r₁ p := by
  unfold swapFrames
  rw [h, swapped_zero]

/-- **(6) `boxField_swap`.** The new field in the letters of the box. -/
theorem boxField_swap (y : Site4D Nc) {e : Site4D Nf → ℝ} (e0 : ∀ z, 0 ≤ e z)
    (e1 : ∀ z, e z ≤ 1) {U₁ U₂ : Link4D Nf → SU2Group}
    (h : ∀ l, e l.1 = 0 ∨ ‖quat (U₁ l) - quat (U₂ l)‖ ≤ 1) :
    boxField L y (swapField e U₁ U₂) =
      mixField (fun a ↦ e (pt (cubeBase L y) a)) (boxField L y U₁) (boxField L y U₂) :=
  funext fun μ ↦ funext fun a ↦ quat_swapped (e0 _) (e1 _) (h (pt (cubeBase L y) a, μ))

theorem boxFrame_swap (y y' : Site4D Nc) {f : Site4D Nc → ℝ} (f0 : 0 ≤ f y') (f1 : f y' ≤ 1)
    {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {a : Pt}
    (h : ‖boxFrame L y r₁ y' a - boxFrame L y r₂ y' a‖ ≤ 1) :
    boxFrame L y (swapFrames f r₁ r₂) y' a =
      part (f y') (boxFrame L y r₁ y' a) (boxFrame L y r₂ y' a) :=
  quat_swapped f0 f1 (Or.inr h)

theorem boxMean_congr {u : LinkField} {χ χ' σ σ' : Pt → ℍ} {ν : Fin 4}
    (h : ∀ a ∈ midBlock L, χ a = χ' a)
    (h' : ∀ a ∈ midBlock L, σ (ahead a ν L) = σ' (ahead a ν L)) :
    boxMean L u χ σ ν = boxMean L u χ' σ' ν := by
  unfold boxMean boxWord
  exact congrArg _ (sum_congr rfl fun a ha ↦ by rw [h a ha, h' a ha])

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(6) `pairGain`.** What a pair of pairs pays at a coarse site: the squared differences of the
    plaquettes of its block, and `α₁` times the angles between the means of its coarse links. -/
def pairGain (α₁ : ℝ) (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  midDiff L (boxField L y U₁) (boxField L y U₂) +
    α₁ * ∑ ν, (‖stepMean L (blockWeight L) U₁ r₁ (y, ν)‖ *
      ‖stepMean L (blockWeight L) U₂ r₂ (y, ν)‖ -
        inner ℝ (stepMean L (blockWeight L) U₁ r₁ (y, ν))
          (stepMean L (blockWeight L) U₂ r₂ (y, ν)))

theorem blockPlaq_mid (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) : blockPlaq L U y = midPlaq L (boxField L y U) :=
  (blockPlaq_box hL hNf h4 y U).trans
    (sum_midFaces fun p ↦ ‖gap (boxField L y U) p.2.1 p.2.2 p.1‖ ^ 2).symm

/-- **(6) `swap_plaq_le`.** The plaquettes of a block of the two new fields. -/
theorem swap_plaq_le (hL : 2 ≤ L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) {U₁ U₂ : Link4D Nf → SU2Group} {e : Site4D Nf → ℝ} {κ t q f : ℝ}
    {f' : Fin 4 → ℝ} (e0 : ∀ z, 0 ≤ e z) (e1 : ∀ z, e z ≤ 1)
    (hs : Slow L κ f f' fun a ↦ e (pt (cubeBase L y) a)) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2)
    (q0 : 0 ≤ q) (hl : ∀ l, e l.1 = 0 ∨ ‖quat (U₁ l) - quat (U₂ l)‖ ≤ 1)
    (hδ : ∑ i ∈ allLinks (cubeBox L),
      ‖boxField L y U₁ i.1 i.2 - boxField L y U₂ i.1 i.2‖ ^ 4 ≤ t ^ 4)
    (hp₁ : blockPlaq L U₁ y ≤ q ^ 2) (hp₂ : blockPlaq L U₂ y ≤ q ^ 2) :
    blockPlaq L (swapField e U₁ U₂) y + blockPlaq L (swapField e U₂ U₁) y +
        1 / 2 * (f * (1 - f)) * midDiff L (boxField L y U₁) (boxField L y U₂) ≤
      blockPlaq L U₁ y + blockPlaq L U₂ y + 10368 * (f * (1 - f) * t ^ 2 * (q + κ + t)) := by
  have hL0 : 0 < L := by omega
  have hl' : ∀ l, e l.1 = 0 ∨ ‖quat (U₂ l) - quat (U₁ l)‖ ≤ 1 := fun l ↦ by
    rw [norm_sub_rev]
    exact hl l
  rw [blockPlaq_mid hL0 hNf h4] at hp₁ hp₂
  rw [blockPlaq_mid hL0 hNf h4, blockPlaq_mid hL0 hNf h4, blockPlaq_mid hL0 hNf h4,
    blockPlaq_mid hL0 hNf h4, boxField_swap y e0 e1 hl, boxField_swap y e0 e1 hl']
  exact plaq_swap_le hL hs (unitLinks_boxField L y U₁) (unitLinks_boxField L y U₂) t0 t1 q0 hδ hp₁
    hp₂

/-- **(6) `swap_energy_le`.** SWAPPING A PART OF ONE PAIR INTO THE OTHER, AT ONE COARSE SITE. Two
    pairs of a fine field and frames over one coarse field are near, in the size `t`, and of small
    energy at the coarse site `y`. The sum of the energies of the two new pairs there is at most the
    sum of the old ones, less half of the weight `f (1 - f)` times what the differences pay, up to
    an error with the same weight, `t ^ 2`, and the small number `q + κ + t`. No term of the first
    order in the differences is left. -/
theorem swap_energy_le {α₁ α₂ : ℝ} (ha₁ : 0 ≤ α₁) (ha₂ : 0 ≤ α₂) (hL : 2 ≤ L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc)
    {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
    (V : Link4D Nc → SU2Group) {e : Site4D Nf → ℝ} {f : Site4D Nc → ℝ} {κ t q : ℝ}
    (e0 : ∀ z, 0 ≤ e z) (e1 : ∀ z, e z ≤ 1)
    (hs : Slow L κ (f y) (fun ν ↦ f (shiftSite4D y ν)) fun a ↦ e (pt (cubeBase L y) a))
    (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hl : ∀ l, e l.1 = 0 ∨ ‖quat (U₁ l) - quat (U₂ l)‖ ≤ 1)
    (hr : ∀ a ∈ sites (cubeBox L), ‖boxFrame L y r₁ y a - boxFrame L y r₂ y a‖ ≤ t)
    (hr' : ∀ ν, ∀ a ∈ midBlock L, ‖boxFrame L y r₁ (shiftSite4D y ν) (ahead a ν L) -
      boxFrame L y r₂ (shiftSite4D y ν) (ahead a ν L)‖ ≤ t)
    (hδ : ∑ i ∈ allLinks (cubeBox L),
      ‖boxField L y U₁ i.1 i.2 - boxField L y U₂ i.1 i.2‖ ^ 4 ≤ t ^ 4)
    (hβ : ∑ i ∈ allLinks (cubeBox L), ‖turn (boxFrame L y r₁ y) (boxField L y U₁) i.1 i.2 -
      turn (boxFrame L y r₂ y) (boxField L y U₂) i.1 i.2‖ ^ 4 ≤ t ^ 4)
    (hp₁ : blockPlaq L U₁ y ≤ q ^ 2) (hp₂ : blockPlaq L U₂ y ≤ q ^ 2)
    (hn₁ : ∀ ν, noise (stepMean L (blockWeight L) U₁ r₁ (y, ν)) (quat (V (y, ν))) ≤ q ^ 2)
    (hn₂ : ∀ ν, noise (stepMean L (blockWeight L) U₂ r₂ (y, ν)) (quat (V (y, ν))) ≤ q ^ 2)
    (hg₁ : ∀ ν, 1 / 2 ≤ inner ℝ (stepMean L (blockWeight L) U₁ r₁ (y, ν)) (quat (V (y, ν))))
    (hg₂ : ∀ ν, 1 / 2 ≤ inner ℝ (stepMean L (blockWeight L) U₂ r₂ (y, ν)) (quat (V (y, ν))))
    (hc₁ : cornerEnergy (cubeLinks L) U₁ r₁ y ≤ q ^ 2 * (L : ℝ) ^ 2)
    (hc₂ : cornerEnergy (cubeLinks L) U₂ r₂ y ≤ q ^ 2 * (L : ℝ) ^ 2)
    (hE₁ : energy (cubeBox L) (boxField L y (swapField e U₁ U₂)) ≤ 1 / 100000000)
    (hE₂ : energy (cubeBox L) (boxField L y (swapField e U₂ U₁)) ≤ 1 / 100000000) :
    siteEnergy α₁ α₂ L (swapField e U₁ U₂) (swapFrames f r₁ r₂) V y +
        siteEnergy α₁ α₂ L (swapField e U₂ U₁) (swapFrames f r₂ r₁) V y +
          1 / 2 * (f y * (1 - f y)) * pairGain α₁ L U₁ U₂ r₁ r₂ y ≤
      siteEnergy α₁ α₂ L U₁ r₁ V y + siteEnergy α₁ α₂ L U₂ r₂ V y +
        (10368 + 24000 * α₁ + 600000 * α₂) * (f y * (1 - f y) * t ^ 2 * (q + κ + t)) := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
  have t2 : t ≤ 1 := by linarith
  have w0 : 0 ≤ f y * (1 - f y) := weight_nonneg hs.f0 hs.f1
  have hl' : ∀ l, e l.1 = 0 ∨ ‖quat (U₂ l) - quat (U₁ l)‖ ≤ 1 := fun l ↦ by
    rw [norm_sub_rev]
    exact hl l
  have hr₂ : ∀ a ∈ sites (cubeBox L), ‖boxFrame L y r₂ y a - boxFrame L y r₁ y a‖ ≤ t :=
    fun a ha ↦ by
      rw [norm_sub_rev]
      exact hr a ha
  have hr₂' : ∀ ν, ∀ a ∈ midBlock L, ‖boxFrame L y r₂ (shiftSite4D y ν) (ahead a ν L) -
      boxFrame L y r₁ (shiftSite4D y ν) (ahead a ν L)‖ ≤ t := fun ν a ha ↦ by
    rw [norm_sub_rev]
    exact hr' ν a ha
  have m₁ := boxField_swap (L := L) y e0 e1 hl
  have m₂ := boxField_swap (L := L) y e0 e1 hl'
  have u₁ := unitLinks_boxField L y U₁
  have u₂ := unitLinks_boxField L y U₂
  -- the plaquettes
  have A := swap_plaq_le hL hNf h4 y e0 e1 hs t0 t1 q0 hl hδ hp₁ hp₂
  -- the noise of the four coarse links
  have B : ∀ ν, noise (stepMean L (blockWeight L) (swapField e U₁ U₂) (swapFrames f r₁ r₂) (y, ν))
        (quat (V (y, ν))) +
      noise (stepMean L (blockWeight L) (swapField e U₂ U₁) (swapFrames f r₂ r₁) (y, ν))
        (quat (V (y, ν))) +
        2 * (f y * (1 - f y)) * (‖stepMean L (blockWeight L) U₁ r₁ (y, ν)‖ *
          ‖stepMean L (blockWeight L) U₂ r₂ (y, ν)‖ -
            inner ℝ (stepMean L (blockWeight L) U₁ r₁ (y, ν))
              (stepMean L (blockWeight L) U₂ r₂ (y, ν))) ≤
      noise (stepMean L (blockWeight L) U₁ r₁ (y, ν)) (quat (V (y, ν))) +
        noise (stepMean L (blockWeight L) U₂ r₂ (y, ν)) (quat (V (y, ν))) +
          6000 * (f y * (1 - f y) * t ^ 2 * (q + κ + t)) := fun ν ↦ by
    have b1 := hn₁ ν
    have b2 := hn₂ ν
    have b3 := hg₁ ν
    have b4 := hg₂ ν
    rw [stepMean_box hL0 hNf h4 y] at b1 b2 b3 b4
    rw [stepMean_box hL0 hNf h4 y, stepMean_box hL0 hNf h4 y, stepMean_box hL0 hNf h4 y,
      stepMean_box hL0 hNf h4 y, m₁, m₂,
      boxMean_congr (χ := boxFrame L y (swapFrames f r₁ r₂) y)
        (χ' := mixFrame (f y) (boxFrame L y r₁ y) (boxFrame L y r₂ y))
        (σ := boxFrame L y (swapFrames f r₁ r₂) (shiftSite4D y ν))
        (σ' := mixFrame (f (shiftSite4D y ν)) (boxFrame L y r₁ (shiftSite4D y ν))
          (boxFrame L y r₂ (shiftSite4D y ν)))
        (fun a ha ↦ boxFrame_swap y y hs.f0 hs.f1 ((hr a (mid_mem_sites ha)).trans t2))
        (fun a ha ↦ boxFrame_swap y _ (hs.g0 ν) (hs.g1 ν) ((hr' ν a ha).trans t2)),
      boxMean_congr (χ := boxFrame L y (swapFrames f r₂ r₁) y)
        (χ' := mixFrame (f y) (boxFrame L y r₂ y) (boxFrame L y r₁ y))
        (σ := boxFrame L y (swapFrames f r₂ r₁) (shiftSite4D y ν))
        (σ' := mixFrame (f (shiftSite4D y ν)) (boxFrame L y r₂ (shiftSite4D y ν))
          (boxFrame L y r₁ (shiftSite4D y ν)))
        (fun a ha ↦ boxFrame_swap y y hs.f0 hs.f1 ((hr₂ a (mid_mem_sites ha)).trans t2))
        (fun a ha ↦ boxFrame_swap y _ (hs.g0 ν) (hs.g1 ν) ((hr₂' ν a ha).trans t2))]
    exact noise_swap_le (f' := fun ν ↦ f (shiftSite4D y ν)) hL0 hs u₁ u₂
      (unitFrame_boxFrame L y r₁ y) (unitFrame_boxFrame L y r₂ y)
      (unitFrame_boxFrame L y r₁ (shiftSite4D y ν)) (unitFrame_boxFrame L y r₂ (shiftSite4D y ν))
      t0 t1 q0 hδ (fun a ha ↦ hr a (mid_mem_sites ha)) (hr' ν) (norm_quat _) b3 b4 b1 b2
  -- the frames
  have C : frameExcess L (swapField e U₁ U₂) (swapFrames f r₁ r₂) y +
      frameExcess L (swapField e U₂ U₁) (swapFrames f r₂ r₁) y ≤
        frameExcess L U₁ r₁ y + frameExcess L U₂ r₂ y +
          600000 * (f y * (1 - f y) * (L : ℝ) ^ 2 * t ^ 2 * (q + κ + t)) := by
    obtain ⟨g₁, a1, -, a2⟩ := exists_least_box hL0 hNf h4 y (swapField e U₁ U₂)
    obtain ⟨g₂, b1, -, b2⟩ := exists_least_box hL0 hNf h4 y (swapField e U₂ U₁)
    unfold frameExcess
    rw [cornerEnergy_box hL0 hNf h4] at hc₁ hc₂
    rw [cornerEnergy_box hL0 hNf h4, cornerEnergy_box hL0 hNf h4, cornerEnergy_box hL0 hNf h4,
      cornerEnergy_box hL0 hNf h4]
    have x₁ := unitLinks_boxField L y (swapField e U₁ U₂)
    have x₂ := unitLinks_boxField L y (swapField e U₂ U₁)
    rw [m₁] at x₁ hE₁ a2 ⊢
    rw [m₂] at x₂ hE₂ b2 ⊢
    exact frames_swap_le hL0 hs u₁ u₂ (unitFrame_boxFrame L y r₁ y) (unitFrame_boxFrame L y r₂ y)
      t0 t1 q0 q1 hδ hβ hr hc₁ hc₂ (unitFrame_boxFrame L y (swapFrames f r₁ r₂) y)
      (unitFrame_boxFrame L y (swapFrames f r₂ r₁) y)
      (fun a ha ↦ boxFrame_swap y y hs.f0 hs.f1 ((hr a ha).trans t2))
      (fun a ha ↦ boxFrame_swap y y hs.f0 hs.f1 ((hr₂ a ha).trans t2)) x₁ x₂ hE₁ hE₂
      (fun h hh ↦ leastCorner_le_box hL0 hNf h4 y U₁ hh)
      (fun h hh ↦ leastCorner_le_box hL0 hNf h4 y U₂ hh) ⟨g₁, a1, le_of_eq a2⟩ ⟨g₂, b1, le_of_eq b2⟩
  -- the three parts together
  obtain ⟨X, hX⟩ : ∃ X, X = f y * (1 - f y) * t ^ 2 * (q + κ + t) := ⟨_, rfl⟩
  have S := sum_le_sum fun ν (_ : ν ∈ (univ : Finset (Fin 4))) ↦ B ν
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at S
  have G0 : 0 ≤ ∑ ν, (‖stepMean L (blockWeight L) U₁ r₁ (y, ν)‖ *
      ‖stepMean L (blockWeight L) U₂ r₂ (y, ν)‖ -
        inner ℝ (stepMean L (blockWeight L) U₁ r₁ (y, ν))
          (stepMean L (blockWeight L) U₂ r₂ (y, ν))) :=
    sum_nonneg fun ν _ ↦ sub_nonneg.mpr (real_inner_le_norm _ _)
  have C' : frameExcess L (swapField e U₁ U₂) (swapFrames f r₁ r₂) y / (L : ℝ) ^ 2 +
      frameExcess L (swapField e U₂ U₁) (swapFrames f r₂ r₁) y / (L : ℝ) ^ 2 ≤
        frameExcess L U₁ r₁ y / (L : ℝ) ^ 2 + frameExcess L U₂ r₂ y / (L : ℝ) ^ 2 +
          600000 * X := by
    have c1 := div_le_div_of_nonneg_right C (by positivity : 0 ≤ (L : ℝ) ^ 2)
    rw [add_div, add_div, add_div] at c1
    refine c1.trans (le_of_eq ?_)
    rw [hX]
    field_simp
  have S' := mul_le_mul_of_nonneg_left S ha₁
  have C'' := mul_le_mul_of_nonneg_left C' ha₂
  have G1 := mul_nonneg ha₁ (mul_nonneg w0 G0)
  rw [← hX] at A S' ⊢
  unfold siteEnergy siteNoise pairGain
  push_cast at S'
  linarith only [A, S', C'', G1]

end Swapped

end

end Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
