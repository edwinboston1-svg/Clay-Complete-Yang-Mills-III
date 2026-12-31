/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RealLinkFieldsOnACubeHaveAPotentialAtTheCostOfTheirCurls4D
import Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
/-!
# The linear form of a framed block step is coercive with a number free of the side

Namespace `Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D`.

## What it binds

A block step of the side `L` with frames, read to the second order at the unit field, for one
component of the Lie algebra: `w` is a real link field of the fine torus, `η (y, z)` the frame of
the coarse site `y` at the fine site `z`. `framedReal w η y` is `w` plus the gradient of the frame
of `y`; `cubeReal L w η y` the sum of its squares over the links of the cube of side `3 L` about
the block of `y` and `leastReal L w y` the least such sum over all frames; `meanReal L w η ℓ` the
mean over the block of the coarse link `ℓ` of the sums of `w` along the lines of `L` links, read in
the frames of the two ends of `ℓ`. The form is

    stepForm L w η  =  ∑ curl(w)² + ∑ (meanReal)² + ∑ (cubeReal - leastReal) / L² .

## What it proves

`exists_gauge_le_stepForm`: for every side `L`, every torus with at least four coarse sites a side
and all `w`, `η` there is a function `ρ` of the fine sites with

    ∑ (w + grad ρ)²  ≤  10^12 L² stepForm        over all links, and
    ∑ (η (y, z) - ρ z)²  ≤  10^13 L⁴ stepForm    over all coarse `y` and the fine `z` near `y` .

THE NUMBERS READ NEITHER THE SIDE NOR THE TORUS. `ρ` is the mean of the frames over the coarse sites
of the `L ^ 4` moves of `z` by a place of a block (`realHat`).

## The proof

The least frames of a cube cost `27 L²` times the squares of the curls, by the potential on a cube.
The frames of two neighbouring coarse sites differ by a function whose gradient is the difference of
the two framed fields, and whose mean over the block of the second site is the mean of the framed
lines less a sum of framed links; so by the inequality for the pairs of places of a cube it is small
in the square sum on every box of side `2 L` that holds this block, and eight such boxes cover the
common part of the two cubes. All frames near one fine site are then near one another and near
their mean, and at the two ends of a link the means differ by the framed links and `1 / L` of the
spread.

## The row

The convexity of one step in charts (root 3069) has a number that is a power of the side. A tower of
steps whose clean threshold is above every power of `1 / L` asks a number free of the side for the
field in the norm of the curls and the square sums; this is that number at the unit field.

## The constants at the values the hypotheses force

By conjugate gradients, for fields that are periodic under the coarse translations, the least
quotient of the form by `∑ (w + grad ρ)² / L² + ∑ (η - ρ)² / L⁴` is `1 / 57` at `L = 2`, `1 / 58` at
`L = 4` and `1 / 59` at `L = 8`; for fields that change the sign along one axis it is larger. The
proof gives `10^12` and `10^13`, numbers beside which a power of the side does not stand.

## The controls

`w = - grad ρ` and all frames equal to `ρ` give the form zero and both sums zero. Without the means
of the lines the form is zero on frames that are different constants, and no `ρ` serves them. The
forged claim puts `L²` in the place of `L⁴` for the frames: one frame that varies over its whole
cube refutes it at large sides.

## The field it works towards

The second derivative of the potential of a framed step over the weight of a finer level, and the
lifts through the step, with numbers that are powers of the logarithm of the side, for the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`framedReal`; `frameJump`; `lineReal`; `lineReal_eq`; `grad_frameJump`; `meanReal`; `cubeReal`;
`cubeReal_nonneg`; `leastReal`; `leastReal_le`; `stepForm`; `sum_cover_le`; `sum_sum_le_of_count`;
`sum_sq_le_of_mean`; `mem_cubeLinks_of_box`; `sum_box_le_cube`; `meanReal_eq`; `cubeCorner_one`;
`cubeCorner_next`; `next_site`; `one_le_next`; `inv_four_mul`; `sq_mean_jump_le`;
`sum_sq_jump_box_le`; `bothSites`; `mem_bothSites`; `exists_base`; `exists_box_of_bothSites`;
`ite_le_side`; `sum_sq_jump_le`; `cubePlaqs`; `base_eq`; `cubeLinks_subset`; `exists_cube_frame`;
`sum_cubePlaqs_le`; `card_near_le`; `realHat`; `hatMean_real`; `norm_algebraMap_sub`;
`abs_sub_realHat_le`; `shift_ne_self`; `abs_link_realHat_le`; `jumpSum`; `jumpSum_nonneg`;
`sum_jumpSum`; `abs_frames_sub_le`; `sum_sq_links_realHat_le`; `nearSites`;
`sum_sq_frames_realHat_le`; `stepForm_parts`; `stepForm_nonneg`; `sum_cubeReal_le`; `sum_shift`;
`sum_jumpSum_le`; `exists_gauge_le_stepForm`.

## The domain of the statements

Every torus with four sides `Nf = L Nc`, `Nc` at least four, every side `L > 0`; all real link
fields and all real frames.
-/

set_option autoImplicit false

namespace Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_zero along_one along_succ
  along_injective)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
  (pt along_pt shift_pt num num_lt innerLinks innerPlaqs)
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN mem_boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
  (boxLinks mem_boxLinks card_boxN blockCorner cubeCorner pt_inj block_places nearBlock_of_mem
    exists_place_of_nearBlock)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (coarseOf NearBlock cubeLinks blockWeight card_cubeLinks_le)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
  (blockBase mem_innerLinks)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
  (hatMean norm_sub_hatMean_le norm_hatMean_link_le spread_of_steps)
open Aperanton.RealLinkFieldsOnACubeHaveAPotentialAtTheCostOfTheirCurls4D
  (exists_potential sum_sq_pairs_le sum_sq_lines_le)

open scoped BigOperators

/-! ## Section 1. The terms of the quadratic form of a framed step -/

section Form

variable {Nf Nc : Fin 4 → ℕ}

/-- The real link field `w` read in the real frames `η (y, ·)` of the coarse site `y`. -/
def framedReal (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (y : Site4D Nc)
    (e : Link4D Nf) : ℝ := w e + latticeGrad4D (fun z ↦ η (y, z)) e

/-- The difference of the frames of the two ends of a coarse link at one fine site. -/
def frameJump (η : Site4D Nc × Site4D Nf → ℝ) (ℓ : Link4D Nc) (z : Site4D Nf) : ℝ :=
  η (shiftSite4D ℓ.1 ℓ.2, z) - η (ℓ.1, z)

/-- The sum of `w` along the line of `L` links from the fine site `z`, read in the frames of the two
    ends of the coarse link `ℓ`. -/
def lineReal (L : ℕ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (ℓ : Link4D Nc)
    (z : Site4D Nf) : ℝ :=
  (∑ i ∈ range L, w (along z ℓ.2 i, ℓ.2)) + η (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) - η (ℓ.1, z)

/-- A framed line is the sum of its framed links, all read at the first end, and the difference of
    the frames at its last site. -/
theorem lineReal_eq (L : ℕ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (ℓ : Link4D Nc)
    (z : Site4D Nf) : lineReal L w η ℓ z =
      (∑ i ∈ range L, framedReal w η ℓ.1 (along z ℓ.2 i, ℓ.2)) +
        frameJump η ℓ (along z ℓ.2 L) := by
  have h1 : ∑ i ∈ range L, latticeGrad4D (fun x ↦ η (ℓ.1, x)) (along z ℓ.2 i, ℓ.2) =
      η (ℓ.1, along z ℓ.2 L) - η (ℓ.1, z) := by
    have h2 := Finset.sum_range_sub (fun i ↦ η (ℓ.1, along z ℓ.2 i)) L
    simp only [along_zero] at h2
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) h2
    exact (congrArg (fun x ↦ η (ℓ.1, x) - η (ℓ.1, along z ℓ.2 i)) (along_succ z ℓ.2 i)).symm
  have h3 : ∑ i ∈ range L, framedReal w η ℓ.1 (along z ℓ.2 i, ℓ.2) =
      (∑ i ∈ range L, w (along z ℓ.2 i, ℓ.2)) + (η (ℓ.1, along z ℓ.2 L) - η (ℓ.1, z)) := by
    rw [← h1, ← sum_add_distrib]
    rfl
  rw [h3]
  unfold lineReal frameJump
  ring

/-- The gradient of the difference of the frames is the difference of the framed fields. -/
theorem grad_frameJump (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (ℓ : Link4D Nc)
    (e : Link4D Nf) : latticeGrad4D (frameJump η ℓ) e =
      framedReal w η (shiftSite4D ℓ.1 ℓ.2) e + -framedReal w η ℓ.1 e := by
  change (η (shiftSite4D ℓ.1 ℓ.2, shiftSite4D e.1 e.2) - η (ℓ.1, shiftSite4D e.1 e.2)) -
      (η (shiftSite4D ℓ.1 ℓ.2, e.1) - η (ℓ.1, e.1)) =
    (w e + (η (shiftSite4D ℓ.1 ℓ.2, shiftSite4D e.1 e.2) - η (shiftSite4D ℓ.1 ℓ.2, e.1))) +
      -(w e + (η (ℓ.1, shiftSite4D e.1 e.2) - η (ℓ.1, e.1)))
  ring

variable [∀ μ, NeZero (Nf μ)]

/-- The mean of the framed lines of a coarse link over its block. -/
def meanReal (L : ℕ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (ℓ : Link4D Nc) : ℝ :=
  ∑ z, blockWeight L ℓ z * lineReal L w η ℓ z

/-- The energy of the frames of a coarse site: the squares of the framed links of its cube. -/
def cubeReal (L : ℕ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (y : Site4D Nc) : ℝ :=
  ∑ e ∈ cubeLinks L y, framedReal w η y e ^ 2

theorem cubeReal_nonneg (L : ℕ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ)
    (y : Site4D Nc) : 0 ≤ cubeReal L w η y := sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The least energy of real frames in the cube of a coarse site. -/
def leastReal (L : ℕ) (w : Link4D Nf → ℝ) (y : Site4D Nc) : ℝ :=
  ⨅ χ : Site4D Nf → ℝ, ∑ e ∈ cubeLinks L y, (w e + latticeGrad4D χ e) ^ 2

theorem leastReal_le (L : ℕ) (w : Link4D Nf → ℝ) (y : Site4D Nc) (χ : Site4D Nf → ℝ) :
    leastReal L w y ≤ ∑ e ∈ cubeLinks L y, (w e + latticeGrad4D χ e) ^ 2 :=
  ciInf_le ⟨0, by
    rintro x ⟨χ', rfl⟩
    exact sum_nonneg fun _ _ ↦ sq_nonneg _⟩ χ

variable [∀ μ, NeZero (Nc μ)]

/-- **THE QUADRATIC FORM OF A FRAMED STEP AT THE UNIT FIELD**, with the coarse field held: the
    squares of the curls, the squares of the means of the framed lines, and the energies of the
    frames above their least values, over the square of the side. -/
def stepForm (L : ℕ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) : ℝ :=
  ∑ p : Plaquette4D Nf, linPlaqCurl w p ^ 2 + ∑ ℓ : Link4D Nc, meanReal L w η ℓ ^ 2 +
    ∑ y : Site4D Nc, (cubeReal L w η y - leastReal L w y) / (L : ℝ) ^ 2

end Form

/-! ## Section 2. Sums over covers and a function by its mean -/

section Sums

/-- A sum over a set that is covered by the images of finitely many sets. -/
theorem sum_cover_le {ι α β : Type*} {I : Finset ι} {S : Finset β} {T : ι → Finset α}
    {φ : α → β} (h : ∀ b ∈ S, ∃ i ∈ I, ∃ a ∈ T i, φ a = b) {G : β → ℝ} (hG : ∀ b, 0 ≤ G b) :
    ∑ b ∈ S, G b ≤ ∑ i ∈ I, ∑ a ∈ T i, G (φ a) := by
  classical
  have h1 : S ⊆ (I.sigma T).image fun p : (_ : ι) × α ↦ φ p.2 := fun b hb ↦ by
    obtain ⟨i, hi, a, ha, e⟩ := h b hb
    exact mem_image.mpr ⟨⟨i, a⟩, mem_sigma.mpr ⟨hi, ha⟩, e⟩
  refine (sum_le_sum_of_subset_of_nonneg h1 fun b _ _ ↦ hG b).trans ?_
  refine (sum_image_le_of_nonneg fun b _ ↦ hG b).trans (le_of_eq ?_)
  exact sum_sigma I T fun p ↦ G (φ p.2)

/-- A sum over sets that hold every point at most `K` times. -/
theorem sum_sum_le_of_count {α β : Type*} [Fintype α] [Fintype β] {S : α → Finset β} {K : ℕ}
    (h : ∀ (b : β) (T : Finset α), (∀ a ∈ T, b ∈ S a) → T.card ≤ K) {F : β → ℝ}
    (hF : ∀ b, 0 ≤ F b) : ∑ a, ∑ b ∈ S a, F b ≤ K * ∑ b, F b := by
  classical
  have h1 : ∑ a, ∑ b ∈ S a, F b = ∑ b, ∑ a ∈ univ.filter (fun a ↦ b ∈ S a), F b :=
    sum_comm' fun a b ↦ by simp only [mem_univ, mem_filter, true_and, and_true]
  rw [h1, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h b _ fun a ha ↦ (mem_filter.mp ha).2)) (hF b)

/-- **A FUNCTION BY ITS MEAN OVER A PART** of a finite set and its differences over the pairs of the
    set. -/
theorem sum_sq_le_of_mean {α β : Type*} {B : Finset α} {A : Finset β} {s : β → α}
    (hs : Set.InjOn s A) (hA : ∀ a ∈ A, s a ∈ B) {M : ℝ} (hM : 0 < M) (hc : (A.card : ℝ) = M)
    (f : α → ℝ) : ∑ z ∈ B, f z ^ 2 ≤ 2 * B.card * (M⁻¹ * ∑ a ∈ A, f (s a)) ^ 2 +
      2 * M⁻¹ * ∑ q ∈ B, ∑ z ∈ B, (f z - f q) ^ 2 := by
  classical
  have hM' : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
  have h0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
  have h1 : ∀ z, f z ^ 2 ≤ 2 * (M⁻¹ * ∑ a ∈ A, f (s a)) ^ 2 +
      2 * M⁻¹ * ∑ a ∈ A, (f z - f (s a)) ^ 2 := fun z ↦ by
    have h2 : M⁻¹ * ∑ a ∈ A, f (s a) + M⁻¹ * ∑ a ∈ A, (f z - f (s a)) = f z := by
      have h3 : ∑ a ∈ A, f (s a) + ∑ a ∈ A, (f z - f (s a)) = M * f z := by
        rw [← sum_add_distrib, ← hc, ← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun a _ ↦ by ring
      rw [← mul_add, h3, ← mul_assoc, hM', one_mul]
    have h4 : (M⁻¹ * ∑ a ∈ A, (f z - f (s a))) ^ 2 ≤ M⁻¹ * ∑ a ∈ A, (f z - f (s a)) ^ 2 := by
      have h5 := sq_sum_le_card_mul_sum_sq (s := A) (f := fun a ↦ f z - f (s a))
      rw [hc] at h5
      have h6 : M⁻¹ ^ 2 * M = M⁻¹ := by rw [pow_two, mul_assoc, hM', mul_one]
      calc (M⁻¹ * ∑ a ∈ A, (f z - f (s a))) ^ 2
          = M⁻¹ ^ 2 * (∑ a ∈ A, (f z - f (s a))) ^ 2 := mul_pow _ _ 2
        _ ≤ M⁻¹ ^ 2 * (M * ∑ a ∈ A, (f z - f (s a)) ^ 2) :=
            mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
        _ = M⁻¹ * ∑ a ∈ A, (f z - f (s a)) ^ 2 := by rw [← mul_assoc, h6]
    calc f z ^ 2 = (M⁻¹ * ∑ a ∈ A, f (s a) + M⁻¹ * ∑ a ∈ A, (f z - f (s a))) ^ 2 := by rw [h2]
      _ ≤ 2 * ((M⁻¹ * ∑ a ∈ A, f (s a)) ^ 2 + (M⁻¹ * ∑ a ∈ A, (f z - f (s a))) ^ 2) :=
          add_sq_le
      _ ≤ 2 * ((M⁻¹ * ∑ a ∈ A, f (s a)) ^ 2 + M⁻¹ * ∑ a ∈ A, (f z - f (s a)) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h4) zero_le_two
      _ = _ := by rw [mul_add, mul_assoc 2 M⁻¹]
  have h6 : ∑ a ∈ A, ∑ z ∈ B, (f z - f (s a)) ^ 2 ≤ ∑ q ∈ B, ∑ z ∈ B, (f z - f q) ^ 2 := by
    refine le_trans (le_of_eq (sum_image (f := fun q ↦ ∑ z ∈ B, (f z - f q) ^ 2) hs).symm)
      (sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun _ _ _ ↦
        sum_nonneg fun _ _ ↦ sq_nonneg _)
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
    exact hA a ha
  have h7 : ∑ z ∈ B, ∑ a ∈ A, (f z - f (s a)) ^ 2 = ∑ a ∈ A, ∑ z ∈ B, (f z - f (s a)) ^ 2 :=
    sum_comm
  calc ∑ z ∈ B, f z ^ 2 ≤ ∑ z ∈ B, (2 * (M⁻¹ * ∑ a ∈ A, f (s a)) ^ 2 +
        2 * M⁻¹ * ∑ a ∈ A, (f z - f (s a)) ^ 2) := sum_le_sum fun z _ ↦ h1 z
    _ = 2 * B.card * (M⁻¹ * ∑ a ∈ A, f (s a)) ^ 2 +
        2 * M⁻¹ * ∑ a ∈ A, ∑ z ∈ B, (f z - f (s a)) ^ 2 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, h7]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two h0))

end Sums

/-! ## Section 3. The frames of two neighbouring coarse sites on a box of twice the side -/

section Box

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- The links of a box inside the cube of a coarse site are links of the cube. -/
theorem mem_cubeLinks_of_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c l : Fin 4 → ℕ} {n : ℕ} (hc : ∀ μ, 1 ≤ c μ) (h1 : ∀ μ, cubeCorner L c μ ≤ l μ)
    (h2 : ∀ μ, l μ + n ≤ cubeCorner L c μ + 3 * L) {a : Fin 4 → ℕ} {κ : Fin 4}
    (h5 : a ∈ boxN l n) (h6 : a κ + 1 < l κ + n) :
    ((pt (blockBase L y₀) a, κ) : Link4D Nf) ∈ cubeLinks L (pt y₀ c) := by
  classical
  have hin : ∀ b ∈ boxN l n, b ∈ boxN (cubeCorner L c) (3 * L) := fun b hb ↦
    mem_boxN.mpr fun μ ↦ by
      have h7 := mem_boxN.mp hb μ
      have h8 := h1 μ
      have h9 := h2 μ
      omega
  unfold cubeLinks
  refine mem_filter.mpr ⟨mem_univ _, nearBlock_of_mem hL hNf y₀ hc (hin a h5), ?_⟩
  change NearBlock L (pt y₀ c) (shiftSite4D (pt (blockBase L y₀ : Site4D Nf) a) κ)
  rw [shift_pt]
  refine nearBlock_of_mem hL hNf y₀ hc (hin _ (mem_boxN.mpr fun m ↦ ?_))
  have h7 := mem_boxN.mp h5 m
  by_cases hm : m = κ
  · subst hm
    rw [Function.update_self]
    omega
  · rw [Function.update_of_ne hm]
    exact h7

/-- The sum over the links of a box is at most the sum over the links of a cube round it. -/
theorem sum_box_le_cube (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c l : Fin 4 → ℕ} {n : ℕ} (hc : ∀ μ, 1 ≤ c μ) (h1 : ∀ μ, cubeCorner L c μ ≤ l μ)
    (h2 : ∀ μ, l μ + n ≤ cubeCorner L c μ + 3 * L) (h3 : ∀ μ, l μ + n ≤ Nf μ)
    {F : Link4D Nf → ℝ} (hF : ∀ e, 0 ≤ F e) :
    ∑ p ∈ boxLinks l n, F (pt (blockBase L y₀) p.1, p.2) ≤ ∑ e ∈ cubeLinks L (pt y₀ c), F e := by
  classical
  have hlt : ∀ a ∈ boxN l n, ∀ μ, a μ < Nf μ :=
    fun a ha μ ↦ (mem_boxN.mp ha μ).2.trans_le (h3 μ)
  have h4 : Set.InjOn (fun p : (Fin 4 → ℕ) × Fin 4 ↦
      ((pt (blockBase L y₀) p.1, p.2) : Link4D Nf)) (boxLinks l n) := by
    rintro ⟨a, κ⟩ ha ⟨b, κ'⟩ hb h
    have h5 : pt (blockBase L y₀ : Site4D Nf) a = pt (blockBase L y₀) b := congrArg Prod.fst h
    have h6 : κ = κ' := congrArg Prod.snd h
    exact Prod.ext (pt_inj (hlt a (mem_boxLinks.mp (mem_coe.mp ha)).1)
      (hlt b (mem_boxLinks.mp (mem_coe.mp hb)).1) h5) h6
  refine le_trans (le_of_eq (sum_image (f := F) h4).symm)
    (sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun _ _ _ ↦ hF _)
  obtain ⟨⟨a, κ⟩, hp, rfl⟩ := mem_image.mp he
  obtain ⟨h5, h6⟩ := mem_boxLinks.mp hp
  exact mem_cubeLinks_of_box hL hNf y₀ hc h1 h2 h5 h6

/-- The mean of the framed lines as a mean over the places of a block. -/
theorem meanReal_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, c μ < Nc μ) (ν : Fin 4) (w : Link4D Nf → ℝ)
    (η : Site4D Nc × Site4D Nf → ℝ) : meanReal L w η (pt y₀ c, ν) =
      ((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (blockCorner L c) L,
        lineReal L w η (pt y₀ c, ν) (pt (blockBase L y₀) a) := by
  classical
  have h1 : ∀ z : Site4D Nf, blockWeight L ((pt y₀ c, ν) : Link4D Nc) z *
      lineReal L w η (pt y₀ c, ν) z = if (coarseOf L z : Site4D Nc) = pt y₀ c then
        ((L : ℝ) ^ 4)⁻¹ * lineReal L w η (pt y₀ c, ν) z else 0 := fun z ↦ by
    unfold blockWeight
    split_ifs
    · rfl
    · exact zero_mul _
  have h2 : Set.InjOn (pt (blockBase L y₀ : Site4D Nf))
      (boxN (blockCorner L c) L : Set (Fin 4 → ℕ)) := fun a ha b hb h ↦ by
    have h3 : ∀ a ∈ boxN (blockCorner L c) L, ∀ μ, a μ < Nf μ := fun a ha μ ↦ by
      have h4 : L * c μ ≤ a μ ∧ a μ < L * c μ + L := mem_boxN.mp ha μ
      have h5 := Nat.mul_le_mul_left L (Nat.succ_le_of_lt (hc μ))
      rw [Nat.mul_succ] at h5
      rw [hNf μ]
      omega
    exact pt_inj (h3 a (mem_coe.mp ha)) (h3 b (mem_coe.mp hb)) h
  unfold meanReal
  rw [sum_congr rfl fun z _ ↦ h1 z, ← sum_filter, block_places hL hNf y₀ c, sum_image h2,
    ← mul_sum]

theorem cubeCorner_one (L : ℕ) (μ : Fin 4) : cubeCorner L (fun _ ↦ 1) μ = 0 := rfl

theorem cubeCorner_next (L : ℕ) (ν μ : Fin 4) :
    cubeCorner L (Function.update (fun _ ↦ 1) ν 2) μ = if μ = ν then L else 0 := by
  by_cases h : μ = ν
  · have e : Function.update (fun _ : Fin 4 ↦ 1) ν 2 μ = 2 := by rw [h, Function.update_self]
    exact (congrArg (fun k ↦ L * (k - 1)) e).trans ((Nat.mul_one L).trans (ite_eq_left h).symm)
  · have e : Function.update (fun _ : Fin 4 ↦ 1) ν 2 μ = 1 := Function.update_of_ne h _ _
    exact (congrArg (fun k ↦ L * (k - 1)) e).trans
      ((Nat.mul_zero L).trans (ite_eq_right h).symm)

omit [∀ μ, NeZero (Nc μ)] in
theorem next_site (y₀ : Site4D Nc) (ν : Fin 4) : shiftSite4D (pt y₀ fun _ ↦ 1) ν =
    pt y₀ (Function.update (fun _ ↦ 1) ν 2) := shift_pt y₀ (fun _ ↦ 1) ν

theorem one_le_next (ν μ : Fin 4) : 1 ≤ Function.update (fun _ : Fin 4 ↦ 1) ν 2 μ := by
  by_cases h : μ = ν
  · have e : Function.update (fun _ : Fin 4 ↦ 1) ν 2 μ = 2 := by rw [h, Function.update_self]
    exact (one_le_two : (1 : ℕ) ≤ 2).trans_eq e.symm
  · have e : Function.update (fun _ : Fin 4 ↦ (1 : ℕ)) ν 2 μ = 1 := Function.update_of_ne h _ _
    exact e.ge

/-- The powers of the side in the mean over a block. -/
theorem inv_four_mul {x : ℝ} (hx : x ≠ 0) (E : ℝ) :
    ((x ^ 4)⁻¹) ^ 2 * (x ^ 4 * (x ^ 2 * E)) = (x ^ 2)⁻¹ * E := by
  have hi : (x ^ 2)⁻¹ * x ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hx)
  have h4 : (x ^ 4)⁻¹ = (x ^ 2)⁻¹ * (x ^ 2)⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  rw [h4]
  obtain ⟨i, hx2⟩ : ∃ i, i = (x ^ 2)⁻¹ := ⟨_, rfl⟩
  rw [← hx2] at hi ⊢
  linear_combination (i * E * ((i * x ^ 2) ^ 2 + i * x ^ 2 + 1)) * hi

/-- **THE MEAN OF THE DIFFERENCE OF TWO NEIGHBOURING FRAMES** over the block of the second site is
    the mean of the framed lines up to the framed links of the first site. -/
theorem sq_mean_jump_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h3 : ∀ μ, 3 ≤ Nc μ)
    (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (y₀ : Site4D Nc) (ν : Fin 4) :
    (((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (blockCorner L fun _ ↦ 1) L,
        frameJump η (pt y₀ (fun _ ↦ 1), ν) (along (pt (blockBase L y₀) a) ν L)) ^ 2 ≤
      2 * meanReal L w η (pt y₀ (fun _ ↦ 1), ν) ^ 2 +
        2 * (((L : ℝ) ^ 2)⁻¹ * cubeReal L w η (pt y₀ fun _ ↦ 1)) := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨A, hA⟩ : ∃ A, A = boxN (blockCorner L fun _ ↦ 1) L := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Link4D Nf → ℝ, ∀ e, k e = framedReal w η (pt y₀ fun _ ↦ 1) e :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S =
      ∑ a ∈ A, ∑ i ∈ range L, k (along (pt (blockBase L y₀) a) ν i, ν) := ⟨_, rfl⟩
  have h7 : ∀ a ∈ A, lineReal L w η (pt y₀ (fun _ ↦ 1), ν) (pt (blockBase L y₀) a) =
      (∑ i ∈ range L, k (along (pt (blockBase L y₀) a) ν i, ν)) +
        frameJump η (pt y₀ (fun _ ↦ 1), ν) (along (pt (blockBase L y₀) a) ν L) := fun a _ ↦ by
    simp only [hk]
    exact lineReal_eq L w η (pt y₀ (fun _ ↦ 1), ν) _
  have h1 : ((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ A,
      frameJump η (pt y₀ (fun _ ↦ 1), ν) (along (pt (blockBase L y₀) a) ν L) =
      meanReal L w η (pt y₀ (fun _ ↦ 1), ν) + -(((L : ℝ) ^ 4)⁻¹ * S) := by
    have h8 := meanReal_eq hL hNf y₀ (c := fun _ ↦ 1)
      (fun μ ↦ lt_of_lt_of_le (by norm_num) (h3 μ)) ν w η
    rw [h8, ← hA, sum_congr rfl h7, sum_add_distrib, ← hS]
    ring
  have h2 : S ^ 2 ≤ (L : ℝ) ^ 4 * ((L : ℝ) ^ 2 * cubeReal L w η (pt y₀ fun _ ↦ 1)) := by
    have h8 := sq_sum_le_card_mul_sum_sq (s := A)
      (f := fun a ↦ ∑ i ∈ range L, k (along (pt (blockBase L y₀) a) ν i, ν))
    have h9 : (A.card : ℝ) = (L : ℝ) ^ 4 := by rw [hA, card_boxN, Nat.cast_pow]
    rw [h9] at h8
    have h5 := sum_sq_lines_le k (blockBase L y₀) ν (blockCorner L fun _ ↦ 1) L
    have hcorner : ∀ μ, blockCorner L (fun _ ↦ 1) μ = L := fun _ ↦ Nat.mul_one L
    have hside : ∀ μ, L * 3 ≤ Nf μ := fun μ ↦ by
      rw [hNf μ]
      exact Nat.mul_le_mul_left L (h3 μ)
    have h6 : ∑ p ∈ boxLinks (blockCorner L fun _ ↦ 1) (2 * L),
        k (pt (blockBase L y₀) p.1, p.2) ^ 2 ≤ ∑ e ∈ cubeLinks L (pt y₀ fun _ ↦ 1), k e ^ 2 :=
      sum_box_le_cube hL hNf y₀ (c := fun _ ↦ 1) (l := blockCorner L fun _ ↦ 1)
        (n := 2 * L) (fun _ ↦ le_rfl) (fun μ ↦ by rw [cubeCorner_one]; exact Nat.zero_le _)
        (fun μ ↦ by rw [cubeCorner_one, hcorner]; omega)
        (fun μ ↦ by
          have h11 := hside μ
          rw [hcorner]
          omega) (F := fun e ↦ k e ^ 2) fun _ ↦ sq_nonneg _
    have h10 : ∑ e ∈ cubeLinks L (pt y₀ fun _ ↦ 1), k e ^ 2 =
        cubeReal L w η (pt y₀ fun _ ↦ 1) := by
      simp only [hk]
      rfl
    rw [h10] at h6
    rw [hS]
    refine h8.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hA]
    exact h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  rw [← hA, h1]
  refine add_sq_le.trans ?_
  rw [neg_sq, mul_pow, mul_add]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
    (le_of_eq (inv_four_mul hL1.ne' _))

/-- **TWO NEIGHBOURING FRAMES ON ONE BOX** with twice the side, that holds the block of the second
    site and lies in both cubes: the squares of their difference are at most the square of the mean
    of the framed lines and the energies of the two frames. -/
theorem sum_sq_jump_box_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h3 : ∀ μ, 3 ≤ Nc μ)
    (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (y₀ : Site4D Nc) (ν : Fin 4)
    {l : Fin 4 → ℕ} (hl : ∀ μ, l μ ≤ L) (hν : l ν = L) :
    ∑ a ∈ boxN l (2 * L), frameJump η (pt y₀ (fun _ ↦ 1), ν) (pt (blockBase L y₀) a) ^ 2 ≤
      64 * (L : ℝ) ^ 4 * meanReal L w η (pt y₀ (fun _ ↦ 1), ν) ^ 2 +
        1088 * (L : ℝ) ^ 2 * (cubeReal L w η (pt y₀ fun _ ↦ 1) +
          cubeReal L w η (shiftSite4D (pt y₀ fun _ ↦ 1) ν)) := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hside : ∀ μ, L * 3 ≤ Nf μ := fun μ ↦ by
    rw [hNf μ]
    exact Nat.mul_le_mul_left L (h3 μ)
  have hbox : ∀ μ, l μ + 2 * L ≤ Nf μ := fun μ ↦ by
    have h1 := hside μ
    have h2 := hl μ
    omega
  obtain ⟨f, hf⟩ : ∃ f : Site4D Nf → ℝ, f = frameJump η (pt y₀ (fun _ ↦ 1), ν) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Link4D Nf → ℝ, k = framedReal w η (pt y₀ fun _ ↦ 1) := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k' : Link4D Nf → ℝ,
    k' = framedReal w η (shiftSite4D (pt y₀ fun _ ↦ 1) ν) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = cubeReal L w η (pt y₀ fun _ ↦ 1) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = cubeReal L w η (shiftSite4D (pt y₀ fun _ ↦ 1) ν) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = meanReal L w η (pt y₀ (fun _ ↦ 1), ν) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E' := by
    rw [hE']
    exact cubeReal_nonneg L w η _
  -- the framed links of the box are links of both cubes
  have h6 : ∑ p ∈ boxLinks l (2 * L), k (pt (blockBase L y₀) p.1, p.2) ^ 2 ≤ E := by
    refine (sum_box_le_cube hL hNf y₀ (c := fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun μ ↦ by rw [cubeCorner_one]; exact Nat.zero_le _)
      (fun μ ↦ by
        have h2 := hl μ
        rw [cubeCorner_one]
        omega) hbox (F := fun e ↦ k e ^ 2) fun _ ↦ sq_nonneg _).trans (le_of_eq ?_)
    rw [hE, hk]
    rfl
  have h7 : ∑ p ∈ boxLinks l (2 * L), k' (pt (blockBase L y₀) p.1, p.2) ^ 2 ≤ E' := by
    refine (sum_box_le_cube hL hNf y₀ (c := Function.update (fun _ ↦ 1) ν 2) (one_le_next ν)
      (fun μ ↦ by
        rw [cubeCorner_next]
        split_ifs with h
        · exact le_of_eq (by rw [h, hν])
        · exact Nat.zero_le _)
      (fun μ ↦ by
        have h2 := hl μ
        rw [cubeCorner_next]
        split_ifs with h <;> omega) hbox (F := fun e ↦ k' e ^ 2) fun _ ↦ sq_nonneg _).trans
      (le_of_eq ?_)
    rw [hE', hk', next_site y₀ ν]
    rfl
  have h1 : ∑ p ∈ boxLinks l (2 * L), latticeGrad4D f (pt (blockBase L y₀) p.1, p.2) ^ 2 ≤
      2 * (E + E') := by
    have h2 : ∀ e : Link4D Nf, latticeGrad4D f e ^ 2 ≤ 2 * (k e ^ 2 + k' e ^ 2) := fun e ↦ by
      have h5 : latticeGrad4D f e = k' e + -k e := by
        rw [hf, hk, hk']
        exact grad_frameJump w η (pt y₀ (fun _ ↦ 1), ν) e
      rw [h5, add_comm (k e ^ 2)]
      refine add_sq_le.trans (le_of_eq ?_)
      rw [neg_sq]
    refine (sum_le_sum fun p _ ↦ h2 _).trans ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add h6 h7) zero_le_two
  -- the pairs of places of the box
  have e1 : ((2 * L : ℕ) : ℝ) = 2 * L := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have h9 : ∑ q ∈ boxN l (2 * L), ∑ z ∈ boxN l (2 * L),
      (f (pt (blockBase L y₀) z) - f (pt (blockBase L y₀) q)) ^ 2 ≤
      4 * (2 * (L : ℝ)) ^ 6 * (2 * (E + E')) := by
    have h2 := sum_sq_pairs_le f (blockBase L y₀) l (2 * L)
    rw [e1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  -- the block of the second site
  have hmem : ∀ a ∈ boxN (blockCorner L fun _ ↦ 1) L,
      Function.update a ν (a ν + L) ∈ boxN l (2 * L) := fun a ha ↦ mem_boxN.mpr fun μ ↦ by
    have h2 : L * 1 ≤ a μ ∧ a μ < L * 1 + L := mem_boxN.mp ha μ
    have h5 := hl μ
    by_cases h : μ = ν
    · rw [h] at h2 ⊢
      rw [Function.update_self, hν]
      omega
    · rw [Function.update_of_ne h]
      omega
  have hinj : Set.InjOn (fun a : Fin 4 → ℕ ↦ Function.update a ν (a ν + L))
      (boxN (blockCorner L fun _ ↦ 1) L) := fun a _ b _ h ↦ funext fun μ ↦ by
    have h2 : Function.update a ν (a ν + L) μ = Function.update b ν (b ν + L) μ :=
      congrFun h μ
    by_cases h5 : μ = ν
    · rw [h5] at h2 ⊢
      rw [Function.update_self, Function.update_self] at h2
      omega
    · rwa [Function.update_of_ne h5, Function.update_of_ne h5] at h2
  have hcard : ((boxN (blockCorner L fun _ ↦ 1) L).card : ℝ) = (L : ℝ) ^ 4 := by
    rw [card_boxN, Nat.cast_pow]
  have hb : ((boxN l (2 * L)).card : ℝ) = 16 * (L : ℝ) ^ 4 := by
    rw [card_boxN, Nat.cast_pow, e1]
    ring
  have h8 : ∑ a ∈ boxN l (2 * L), f (pt (blockBase L y₀) a) ^ 2 ≤
      2 * (boxN l (2 * L)).card * (((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (blockCorner L fun _ ↦ 1) L,
        f (pt (blockBase L y₀) (Function.update a ν (a ν + L)))) ^ 2 +
      2 * ((L : ℝ) ^ 4)⁻¹ * ∑ q ∈ boxN l (2 * L), ∑ z ∈ boxN l (2 * L),
        (f (pt (blockBase L y₀) z) - f (pt (blockBase L y₀) q)) ^ 2 :=
    sum_sq_le_of_mean hinj hmem (by positivity) hcard fun a ↦ f (pt (blockBase L y₀) a)
  have hsum : ∑ a ∈ boxN (blockCorner L fun _ ↦ 1) L,
      f (pt (blockBase L y₀) (Function.update a ν (a ν + L))) =
      ∑ a ∈ boxN (blockCorner L fun _ ↦ 1) L,
        frameJump η (pt y₀ (fun _ ↦ 1), ν) (along (pt (blockBase L y₀) a) ν L) :=
    sum_congr rfl fun a _ ↦ by rw [hf, along_pt]
  have h10 := sq_mean_jump_le hL hNf h3 w η y₀ ν
  rw [← hsum, ← hm, ← hE] at h10
  rw [← hf, ← hm, ← hE, ← hE']
  -- the powers of the side
  have hi : ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hL1.ne')
  have hi4 : ((L : ℝ) ^ 4)⁻¹ = ((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2)⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  have h11 : (0 : ℝ) ≤ 2 * ((L : ℝ) ^ 4)⁻¹ := by positivity
  refine h8.trans ((add_le_add (mul_le_mul_of_nonneg_left h10 (by positivity))
    (mul_le_mul_of_nonneg_left h9 h11)).trans ?_)
  rw [hb, hi4]
  obtain ⟨i, hx⟩ : ∃ i, i = ((L : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  rw [← hx] at hi ⊢
  have h12 : 2 * (16 * (L : ℝ) ^ 4) * (2 * m ^ 2 + 2 * (i * E)) +
      2 * (i * i) * (4 * (2 * (L : ℝ)) ^ 6 * (2 * (E + E'))) =
      64 * (L : ℝ) ^ 4 * m ^ 2 + 1088 * (L : ℝ) ^ 2 * (E + E') - 64 * (L : ℝ) ^ 2 * E' := by
    linear_combination (64 * (L : ℝ) ^ 2 * E +
      1024 * (L : ℝ) ^ 2 * (E + E') * (i * (L : ℝ) ^ 2 + 1)) * hi
  rw [h12]
  exact sub_le_self _ (mul_nonneg (by positivity) hE0)

open Classical in
/-- The fine sites in the cubes of both ends of a coarse link. -/
def bothSites (L : ℕ) (ℓ : Link4D Nc) : Finset (Site4D Nf) :=
  univ.filter fun z ↦ NearBlock L ℓ.1 z ∧ NearBlock L (shiftSite4D ℓ.1 ℓ.2) z

omit [∀ μ, NeZero (Nc μ)] in
theorem mem_bothSites {ℓ : Link4D Nc} {z : Site4D Nf} :
    z ∈ bothSites L ℓ ↔ NearBlock L ℓ.1 z ∧ NearBlock L (shiftSite4D ℓ.1 ℓ.2) z := by
  classical
  unfold bothSites
  rw [mem_filter]
  exact and_iff_right (mem_univ z)

omit [∀ μ, NeZero (Nc μ)] in
theorem exists_base (y : Site4D Nc) : ∃ y₀ : Site4D Nc, y = pt y₀ fun _ ↦ 1 :=
  ⟨fun μ ↦ y μ - 1, funext fun μ ↦ by
    change y μ = y μ - 1 + ((1 : ℕ) : ZMod (Nc μ))
    rw [Nat.cast_one, sub_add_cancel]⟩

/-- The sites near both ends of a coarse link lie in boxes of twice the side that hold the block of
    its second end. -/
theorem exists_box_of_bothSites (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y₀ : Site4D Nc) (ν : Fin 4) {z : Site4D Nf}
    (hz : z ∈ bothSites L ((pt y₀ fun _ ↦ 1, ν) : Link4D Nc)) :
    ∃ t ∈ (univ : Finset (Fin 4 → Bool)),
      ∃ a ∈ boxN (fun μ ↦ if μ = ν ∨ t μ = true then L else 0) (2 * L),
        pt (blockBase L y₀) a = z := by
  have hside : ∀ μ, L * 4 ≤ Nf μ := fun μ ↦ by
    rw [hNf μ]
    exact Nat.mul_le_mul_left L (h4 μ)
  obtain ⟨h5, h6⟩ := mem_bothSites.mp hz
  obtain ⟨a, ha, e⟩ :=
    exists_place_of_nearBlock hL hNf y₀ (c := fun _ ↦ 1) (fun _ ↦ le_rfl) h5
  have h7 : NearBlock L (pt y₀ (Function.update (fun _ ↦ 1) ν 2)) z := by
    rw [← next_site y₀ ν]
    exact h6
  obtain ⟨b, hb, e'⟩ := exists_place_of_nearBlock hL hNf y₀ (one_le_next ν) h7
  have ha' : ∀ μ, a μ < 3 * L := fun μ ↦ by
    have h8 := (mem_boxN.mp ha μ).2
    rw [cubeCorner_one] at h8
    omega
  have hab : a = b := by
    refine pt_inj (fun μ ↦ ?_) (fun μ ↦ ?_) (e.symm.trans e')
    · have h8 := ha' μ
      have h9 := hside μ
      omega
    · have h8 := (mem_boxN.mp hb μ).2
      have h9 := hside μ
      rw [cubeCorner_next] at h8
      split_ifs at h8 <;> omega
  have hν : L ≤ a ν := by
    have h8 := (mem_boxN.mp hb ν).1
    have h9 : (if ν = ν then L else 0) = L := ite_eq_left rfl
    rw [cubeCorner_next, h9, ← hab] at h8
    exact h8
  refine ⟨fun μ ↦ decide (2 * L ≤ a μ), mem_univ _, a, mem_boxN.mpr fun μ ↦ ?_, e.symm⟩
  change (if μ = ν ∨ decide (2 * L ≤ a μ) = true then L else 0) ≤ a μ ∧
    a μ < (if μ = ν ∨ decide (2 * L ≤ a μ) = true then L else 0) + 2 * L
  have h8 := ha' μ
  by_cases h : μ = ν ∨ decide (2 * L ≤ a μ) = true
  · rw [ite_eq_left h]
    have h9 : L ≤ a μ := by
      rcases h with h | h
      · rw [h]
        exact hν
      · have h10 := of_decide_eq_true h
        omega
    omega
  · rw [ite_eq_right h]
    have h9 : ¬ 2 * L ≤ a μ := fun h10 ↦ h (Or.inr (decide_eq_true h10))
    omega

theorem ite_le_side (p : Prop) [Decidable p] (L : ℕ) : (if p then L else 0) ≤ L := by
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- **TWO NEIGHBOURING FRAMES** on all sites near both coarse sites. -/
theorem sum_sq_jump_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) (ℓ : Link4D Nc) :
    ∑ z ∈ bothSites L ℓ, frameJump η ℓ z ^ 2 ≤
      1024 * (L : ℝ) ^ 4 * meanReal L w η ℓ ^ 2 + 17408 * (L : ℝ) ^ 2 *
        (cubeReal L w η ℓ.1 + cubeReal L w η (shiftSite4D ℓ.1 ℓ.2)) := by
  obtain ⟨y, ν⟩ := ℓ
  obtain ⟨y₀, rfl⟩ := exists_base y
  have h3 : ∀ μ, 3 ≤ Nc μ := fun μ ↦ le_trans (by norm_num) (h4 μ)
  have h7 : ∑ z ∈ bothSites L ((pt y₀ fun _ ↦ 1, ν) : Link4D Nc),
      frameJump η (pt y₀ (fun _ ↦ 1), ν) z ^ 2 ≤ ∑ t ∈ (univ : Finset (Fin 4 → Bool)),
        ∑ a ∈ boxN (fun μ ↦ if μ = ν ∨ t μ = true then L else 0) (2 * L),
          frameJump η (pt y₀ (fun _ ↦ 1), ν) (pt (blockBase L y₀) a) ^ 2 :=
    sum_cover_le (G := fun z ↦ frameJump η (pt y₀ (fun _ ↦ 1), ν) z ^ 2)
      (fun z hz ↦ exists_box_of_bothSites hL hNf h4 y₀ ν hz) fun z ↦ sq_nonneg _
  refine h7.trans ?_
  have h5 : ∀ t ∈ (univ : Finset (Fin 4 → Bool)),
      ∑ a ∈ boxN (fun μ ↦ if μ = ν ∨ t μ = true then L else 0) (2 * L),
        frameJump η (pt y₀ (fun _ ↦ 1), ν) (pt (blockBase L y₀) a) ^ 2 ≤
      64 * (L : ℝ) ^ 4 * meanReal L w η (pt y₀ (fun _ ↦ 1), ν) ^ 2 +
        1088 * (L : ℝ) ^ 2 * (cubeReal L w η (pt y₀ fun _ ↦ 1) +
          cubeReal L w η (shiftSite4D (pt y₀ fun _ ↦ 1) ν)) := fun t _ ↦
    sum_sq_jump_box_le hL hNf h3 w η y₀ ν (fun μ ↦ ite_le_side _ L) (ite_eq_left (Or.inl rfl))
  refine (sum_le_sum h5).trans (le_of_eq ?_)
  have h6 : ((univ : Finset (Fin 4 → Bool)).card : ℝ) = 16 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [sum_const, nsmul_eq_mul, h6]
  ring

/-! ## Section 4. The least energy of the frames of a cube and the counts -/

/-- The plaquettes in the cube of a coarse site. -/
def cubePlaqs (L : ℕ) (y : Site4D Nc) : Finset (Plaquette4D Nf) :=
  innerPlaqs (blockBase L fun μ ↦ y μ - 1) (3 * L)

omit [∀ μ, NeZero (Nc μ)] in
theorem base_eq (y : Site4D Nc) : pt (fun μ ↦ y μ - 1) (fun _ ↦ 1) = y := funext fun μ ↦ by
  change y μ - 1 + ((1 : ℕ) : ZMod (Nc μ)) = y μ
  rw [Nat.cast_one, sub_add_cancel]

/-- The links of the cube of a coarse site as the links of a cube at one site. -/
theorem cubeLinks_subset (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) : (cubeLinks L y : Finset (Link4D Nf)) ⊆
      innerLinks (blockBase L fun μ ↦ y μ - 1) (3 * L) := by
  classical
  rintro ⟨x, κ⟩ he
  have hside : ∀ μ, L * 4 ≤ Nf μ := fun μ ↦ by
    rw [hNf μ]
    exact Nat.mul_le_mul_left L (h4 μ)
  unfold cubeLinks at he
  obtain ⟨-, h5, h6⟩ := mem_filter.mp he
  rw [← base_eq y] at h5 h6
  obtain ⟨a, ha, e⟩ := exists_place_of_nearBlock hL hNf _ (c := fun _ ↦ 1) (fun _ ↦ le_rfl) h5
  obtain ⟨b, hb, e'⟩ := exists_place_of_nearBlock hL hNf _ (c := fun _ ↦ 1) (fun _ ↦ le_rfl) h6
  have ha' : ∀ μ, a μ < 3 * L := fun μ ↦ by
    have h8 := (mem_boxN.mp ha μ).2
    rw [cubeCorner_one] at h8
    omega
  have hb' : ∀ μ, b μ < 3 * L := fun μ ↦ by
    have h8 := (mem_boxN.mp hb μ).2
    rw [cubeCorner_one] at h8
    omega
  have e1 : x = pt (blockBase L fun μ ↦ y μ - 1) a := e
  have e2 : shiftSite4D x κ = pt (blockBase L fun μ ↦ y μ - 1) b := e'
  rw [e1, shift_pt] at e2
  have h7 : Function.update a κ (a κ + 1) = b := by
    refine pt_inj (fun μ ↦ ?_) (fun μ ↦ ?_) e2
    · have h9 := hside μ
      by_cases h : μ = κ
      · rw [h, Function.update_self]
        have h8 := ha' κ
        rw [h] at h9
        omega
      · rw [Function.update_of_ne h]
        have h8 := ha' μ
        omega
    · have h8 := hb' μ
      have h9 := hside μ
      omega
  have h8 : a κ + 1 < 3 * L := by
    have h9 := congrFun h7 κ
    rw [Function.update_self] at h9
    rw [h9]
    exact hb' κ
  rw [e1]
  exact mem_innerLinks _ ha' h8

/-- **THE LEAST FRAMES OF A CUBE** cost at most `27 L ^ 2` times the squares of the curls. -/
theorem exists_cube_frame (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → ℝ) (y : Site4D Nc) :
    ∃ χ : Site4D Nf → ℝ, ∑ e ∈ cubeLinks L y, (w e + latticeGrad4D χ e) ^ 2 ≤
      27 * (L : ℝ) ^ 2 * ∑ p ∈ cubePlaqs L y, linPlaqCurl w p ^ 2 := by
  have hside : ∀ μ, 3 * L ≤ Nf μ := fun μ ↦ by
    have h5 := Nat.mul_le_mul_left L (h4 μ)
    rw [hNf μ]
    omega
  obtain ⟨χ, hχ⟩ := exists_potential (Nat.mul_pos three_pos hL) hside w
    (blockBase L fun μ ↦ y μ - 1)
  refine ⟨χ, (sum_le_sum_of_subset_of_nonneg (cubeLinks_subset hL hNf h4 y)
    fun _ _ _ ↦ sq_nonneg _).trans (hχ.trans (le_of_eq ?_))⟩
  unfold cubePlaqs
  rw [Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Every plaquette lies in at most `81` cubes. -/
theorem sum_cubePlaqs_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {F : Plaquette4D Nf → ℝ}
    (hF : ∀ p, 0 ≤ F p) :
    ∑ y : Site4D Nc, ∑ p ∈ cubePlaqs L y, F p ≤ 81 * ∑ p, F p := by
  classical
  have h1 : ∀ (y : Site4D Nc) (p : Plaquette4D Nf), p ∈ cubePlaqs L y →
      ((p.1, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y := by
    intro y p hp
    unfold cubePlaqs innerPlaqs at hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨-, h2, -⟩ := mem_filter.mp hq
    have h5 := mem_cubeLinks_of_box hL hNf (fun μ ↦ y μ - 1) (c := fun _ ↦ 1) (l := fun _ ↦ 0)
      (n := 3 * L) (a := num q.1) (κ := q.2.1.1) (fun _ ↦ le_rfl)
      (fun μ ↦ le_of_eq (cubeCorner_one L μ)) (fun _ ↦ le_rfl)
      (mem_boxN.mpr fun μ ↦ ⟨Nat.zero_le _, (num_lt q.1 μ).trans_eq (Nat.zero_add _).symm⟩)
      (h2.trans_eq (Nat.zero_add _).symm)
    rw [base_eq y] at h5
    exact h5
  have h3 : ∀ (p : Plaquette4D Nf) (T : Finset (Site4D Nc)), (∀ y ∈ T, p ∈ cubePlaqs L y) →
      T.card ≤ 81 := by
    intro p T hT
    refine le_trans (card_le_card fun y hy ↦ ?_)
      (card_cubeLinks_le (Nc := Nc) L ((p.1, p.2.1.1) : Link4D Nf))
    exact mem_filter.mpr ⟨mem_univ y, h1 y p (hT y hy)⟩
  have h2 := sum_sum_le_of_count h3 hF
  rwa [Nat.cast_ofNat] at h2

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- At most `81` coarse sites are near one fine site. -/
theorem card_near_le (z : Site4D Nf) (T : Finset (Site4D Nc)) (hT : ∀ y ∈ T, NearBlock L y z) :
    T.card ≤ 81 := by
  classical
  have h : T ⊆ univ.image fun (t : Fin 4 → Fin 3) (μ : Fin 4) ↦
      (coarseOf L z : Site4D Nc) μ + 1 - ((t μ : ℕ) : ZMod (Nc μ)) := by
    intro y hy
    obtain ⟨t, ht⟩ := hT y hy
    refine mem_image.mpr ⟨t, mem_univ t, funext fun μ ↦ ?_⟩
    rw [ht μ, add_sub_cancel_right]
  refine (card_le_card h).trans (card_image_le.trans ?_)
  simp

end Box

/-! ## Section 5. One function of the sites for all frames -/

section Glue

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- The mean of the frames at a fine site over the coarse sites of its `L ^ 4` moves by a place of a
    block. -/
def realHat (L : ℕ) (x : Site4D Nc × Site4D Nf → ℝ) (z : Site4D Nf) : ℝ :=
  ((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (fun _ ↦ 0) L, x (coarseOf L (pt z a), z)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem hatMean_real (x : Site4D Nc × Site4D Nf → ℝ) (z : Site4D Nf) :
    hatMean L (fun p ↦ algebraMap ℝ ℍ (x p)) z = algebraMap ℝ ℍ (realHat L x z) := by
  unfold hatMean realHat
  rw [map_mul, map_sum, Algebra.smul_def]

theorem norm_algebraMap_sub (r s : ℝ) : ‖algebraMap ℝ ℍ r - algebraMap ℝ ℍ s‖ = |r - s| := by
  rw [← map_sub, norm_algebraMap', Real.norm_eq_abs]

theorem abs_sub_realHat_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    {x : Site4D Nc × Site4D Nf → ℝ} {z : Site4D Nf} {T : ℝ}
    (hT : ∀ y y', NearBlock L y z → NearBlock L y' z → |x (y, z) - x (y', z)| ≤ T)
    {y : Site4D Nc} (hy : NearBlock L y z) : |x (y, z) - realHat L x z| ≤ T := by
  have h : ‖algebraMap ℝ ℍ (x (y, z)) - hatMean L (fun p ↦ algebraMap ℝ ℍ (x p)) z‖ ≤ T :=
    norm_sub_hatMean_le hL hNf (h := fun p ↦ algebraMap ℝ ℍ (x p))
      (fun y y' h1 h2 ↦ (norm_algebraMap_sub _ _).trans_le (hT y y' h1 h2)) hy
  rwa [hatMean_real, norm_algebraMap_sub] at h

theorem shift_ne_self {N : Fin 4 → ℕ} (h : ∀ μ, 2 ≤ N μ) (z : Site4D N) (μ : Fin 4) :
    shiftSite4D z μ ≠ z := fun e ↦ by
  have k := congrFun e μ
  unfold shiftSite4D at k
  rw [Function.update_self] at k
  have h1 : Fact (1 < N μ) := ⟨h μ⟩
  exact one_ne_zero (add_eq_left.mp k)

/-- **THE LINK AFTER THE GAUGE** by the mean of the frames: at most the largest framed link over the
    cubes that hold it, and the part `1 / L` of the spread of the frames at its first site. -/
theorem abs_link_realHat_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h2 : ∀ μ, 2 ≤ Nf μ)
    {η : Site4D Nc × Site4D Nf → ℝ} {w : Link4D Nf → ℝ} {z : Site4D Nf} {μ : Fin 4} {B T : ℝ}
    (T0 : 0 ≤ T) (hT : ∀ y y', NearBlock L y z → NearBlock L y' z → |η (y, z) - η (y', z)| ≤ T)
    (hB : ∀ y, NearBlock L y z → NearBlock L y (shiftSite4D z μ) →
      |framedReal w η y (z, μ)| ≤ B) :
    |w (z, μ) + latticeGrad4D (realHat L η) (z, μ)| ≤ B + T / L := by
  classical
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hL) 4
  have hne : z ≠ shiftSite4D z μ := (shift_ne_self h2 z μ).symm
  obtain ⟨x, hx⟩ : ∃ x : Site4D Nc × Site4D Nf → ℝ, ∀ y z', x (y, z') =
      η (y, z') + if z' = shiftSite4D z μ then w (z, μ) else 0 :=
    ⟨fun p ↦ η p + if p.2 = shiftSite4D z μ then w (z, μ) else 0, fun _ _ ↦ rfl⟩
  have hx1 : ∀ y, x (y, shiftSite4D z μ) = η (y, shiftSite4D z μ) + w (z, μ) := fun y ↦
    (hx y _).trans (congrArg (fun t : ℝ ↦ η (y, shiftSite4D z μ) + t) (ite_eq_left rfl))
  have hx0 : ∀ y, x (y, z) = η (y, z) := fun y ↦
    (hx y z).trans ((congrArg (fun t : ℝ ↦ η (y, z) + t) (ite_eq_right hne)).trans (add_zero _))
  have hT' : ∀ y y', NearBlock L y z → NearBlock L y' z →
      ‖algebraMap ℝ ℍ (x (y, z)) - algebraMap ℝ ℍ (x (y', z))‖ ≤ T := fun y y' h3 h4 ↦ by
    rw [norm_algebraMap_sub, hx0, hx0]
    exact hT y y' h3 h4
  have hB' : ∀ y, NearBlock L y z → NearBlock L y (shiftSite4D z μ) →
      ‖1 * algebraMap ℝ ℍ (x (y, shiftSite4D z μ)) - algebraMap ℝ ℍ (x (y, z)) * 1‖ ≤ B :=
    fun y h3 h4 ↦ by
      have h5 : η (y, shiftSite4D z μ) + w (z, μ) - η (y, z) = framedReal w η y (z, μ) := by
        change _ = w (z, μ) + (η (y, shiftSite4D z μ) - η (y, z))
        ring
      rw [one_mul, mul_one, norm_algebraMap_sub, hx0, hx1, h5]
      exact hB y h3 h4
  have h : ‖1 * hatMean L (fun p ↦ algebraMap ℝ ℍ (x p)) (shiftSite4D z μ) -
      hatMean L (fun p ↦ algebraMap ℝ ℍ (x p)) z * 1‖ ≤ B + T / L :=
    norm_hatMean_link_le hL hNf (h := fun p ↦ algebraMap ℝ ℍ (x p)) norm_one T0 hT' hB'
  rw [one_mul, mul_one, hatMean_real, hatMean_real, norm_algebraMap_sub] at h
  have h4 : realHat L x (shiftSite4D z μ) = realHat L η (shiftSite4D z μ) + w (z, μ) := by
    unfold realHat
    rw [sum_congr rfl fun a _ ↦ hx1 (coarseOf L (pt (shiftSite4D z μ) a)), sum_add_distrib,
      sum_const, card_boxN, nsmul_eq_mul, Nat.cast_pow, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hL4.ne', one_mul]
  have h5 : realHat L x z = realHat L η z := by
    unfold realHat
    rw [sum_congr rfl fun a _ ↦ hx0 (coarseOf L (pt z a))]
  have h6 : w (z, μ) + latticeGrad4D (realHat L η) (z, μ) =
      realHat L η (shiftSite4D z μ) + w (z, μ) - realHat L η z := by
    change w (z, μ) + (realHat L η (shiftSite4D z μ) - realHat L η z) = _
    ring
  rw [h6, ← h4, ← h5]
  exact h

open Classical in
/-- The squares of the differences of neighbouring frames at a fine site, over the coarse links with
    both ends near it. -/
def jumpSum (L : ℕ) (η : Site4D Nc × Site4D Nf → ℝ) (z : Site4D Nf) : ℝ :=
  ∑ ℓ ∈ univ.filter (fun ℓ : Link4D Nc ↦ z ∈ bothSites L ℓ), frameJump η ℓ z ^ 2

theorem jumpSum_nonneg (L : ℕ) (η : Site4D Nc × Site4D Nf → ℝ) (z : Site4D Nf) :
    0 ≤ jumpSum L η z := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sum_jumpSum (L : ℕ) (η : Site4D Nc × Site4D Nf → ℝ) :
    ∑ z, jumpSum L η z = ∑ ℓ : Link4D Nc, ∑ z ∈ bothSites L ℓ, frameJump η ℓ z ^ 2 := by
  classical
  unfold jumpSum
  exact sum_comm' fun z ℓ ↦ by simp only [mem_univ, mem_filter, true_and, and_true]

/-- All frames at one site are within sixteen times the root of the squares of the differences of
    neighbours. -/
theorem abs_frames_sub_le (η : Site4D Nc × Site4D Nf → ℝ) (z : Site4D Nf) (y y' : Site4D Nc)
    (hy : NearBlock L y z) (hy' : NearBlock L y' z) :
    |η (y, z) - η (y', z)| ≤ 16 * √(jumpSum L η z) := by
  classical
  have h : ∀ (y : Site4D Nc) (ν : Fin 4), NearBlock L y z → NearBlock L (shiftSite4D y ν) z →
      ‖η (shiftSite4D y ν, z) - η (y, z)‖ ≤ √(jumpSum L η z) := fun y ν h1 h2 ↦ by
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    unfold jumpSum
    exact single_le_sum (f := fun ℓ : Link4D Nc ↦ frameJump η ℓ z ^ 2)
      (fun ℓ _ ↦ sq_nonneg _) (mem_filter.mpr ⟨mem_univ ((y, ν) : Link4D Nc),
        mem_bothSites.mpr ⟨h1, h2⟩⟩)
  have h3 := spread_of_steps (f := fun y ↦ η (y, z)) h (Real.sqrt_nonneg _) y y' hy hy'
  rwa [Real.norm_eq_abs] at h3

/-- The squares of all links after the gauge by the mean of the frames. -/
theorem sum_sq_links_realHat_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h2 : ∀ μ, 2 ≤ Nf μ)
    (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) :
    ∑ e, (w e + latticeGrad4D (realHat L η) e) ^ 2 ≤
      2 * ∑ y, cubeReal L w η y + 2048 * ((L : ℝ) ^ 2)⁻¹ * ∑ z, jumpSum L η z := by
  classical
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨R, hR⟩ : ∃ R : Link4D Nf → ℝ, ∀ e, R e =
      ∑ y ∈ univ.filter (fun y : Site4D Nc ↦ e ∈ cubeLinks L y), framedReal w η y e ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hR0 : ∀ e, 0 ≤ R e := fun e ↦ by
    rw [hR]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : ∀ (z : Site4D Nf) (μ : Fin 4), (w (z, μ) + latticeGrad4D (realHat L η) (z, μ)) ^ 2 ≤
      2 * R (z, μ) + 512 * ((L : ℝ) ^ 2)⁻¹ * jumpSum L η z := by
    intro z μ
    have h4 : |w (z, μ) + latticeGrad4D (realHat L η) (z, μ)| ≤
        √(R (z, μ)) + 16 * √(jumpSum L η z) / L := by
      refine abs_link_realHat_le hL hNf h2 (by positivity)
        (fun y y' h5 h6 ↦ abs_frames_sub_le η z y y' h5 h6) fun y h5 h6 ↦ ?_
      refine Real.abs_le_sqrt ?_
      rw [hR]
      refine single_le_sum (f := fun y : Site4D Nc ↦ framedReal w η y (z, μ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_filter.mpr ⟨mem_univ y, ?_⟩)
      unfold cubeLinks
      exact mem_filter.mpr ⟨mem_univ _, h5, h6⟩
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs] at h7
    refine h7.trans (add_sq_le.trans (le_of_eq ?_))
    rw [Real.sq_sqrt (hR0 _), div_pow, mul_pow, Real.sq_sqrt (jumpSum_nonneg L η z),
      div_eq_mul_inv]
    ring
  have h4 : ∑ e, R e = ∑ y, cubeReal L w η y := by
    simp only [hR]
    unfold cubeReal
    exact sum_comm' fun e y ↦ by simp only [mem_univ, mem_filter, true_and, and_true]
  have h5 : ∑ e : Link4D Nf, jumpSum L η e.1 = 4 * ∑ z, jumpSum L η z := by
    have h6 : ∀ z, ∑ μ : Fin 4, jumpSum L η ((z, μ) : Link4D Nf).1 = 4 * jumpSum L η z := by
      intro z
      change ∑ _μ : Fin 4, jumpSum L η z = _
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun z _ ↦ h6 z
  have h8 : ∑ e, (w e + latticeGrad4D (realHat L η) e) ^ 2 ≤
      ∑ e : Link4D Nf, (2 * R e + 512 * ((L : ℝ) ^ 2)⁻¹ * jumpSum L η e.1) :=
    sum_le_sum fun e _ ↦ h3 e.1 e.2
  refine h8.trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h4, h5]
  ring

open Classical in
/-- The fine sites in the cube of a coarse site. -/
def nearSites (L : ℕ) (y : Site4D Nc) : Finset (Site4D Nf) := univ.filter fun z ↦ NearBlock L y z

/-- The squares of all frames less their mean. -/
theorem sum_sq_frames_realHat_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (η : Site4D Nc × Site4D Nf → ℝ) :
    ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (η (y, z) - realHat L η z) ^ 2 ≤
      20736 * ∑ z, jumpSum L η z := by
  classical
  have h1 : ∀ (y : Site4D Nc), ∀ z ∈ (nearSites L y : Finset (Site4D Nf)),
      (η (y, z) - realHat L η z) ^ 2 ≤ 256 * jumpSum L η z := fun y z hz ↦ by
    unfold nearSites at hz
    have h2 := abs_sub_realHat_le hL hNf (fun y y' h5 h6 ↦ abs_frames_sub_le η z y y' h5 h6)
      (mem_filter.mp hz).2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (jumpSum_nonneg L η z)] at h3
    refine h3.trans (le_of_eq ?_)
    norm_num
  have h4 : ∀ (z : Site4D Nf) (T : Finset (Site4D Nc)), (∀ y ∈ T, z ∈ nearSites L y) →
      T.card ≤ 81 := fun z T hT ↦ card_near_le z T fun y hy ↦ by
    have h5 := hT y hy
    unfold nearSites at h5
    exact (mem_filter.mp h5).2
  have h5 := sum_sum_le_of_count h4 (F := fun z ↦ 256 * jumpSum L η z)
    fun z ↦ mul_nonneg (by norm_num) (jumpSum_nonneg L η z)
  refine (sum_le_sum fun y _ ↦ sum_le_sum (h1 y)).trans (h5.trans (le_of_eq ?_))
  rw [← mul_sum, Nat.cast_ofNat]
  ring

end Glue

/-! ## Section 6. The coercivity -/

section Coercive

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- The parts of the form are not negative. -/
theorem stepForm_parts (hL : 0 < L) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) :
    0 ≤ ∑ p : Plaquette4D Nf, linPlaqCurl w p ^ 2 ∧
      0 ≤ ∑ ℓ : Link4D Nc, meanReal L w η ℓ ^ 2 ∧
        0 ≤ ∑ y : Site4D Nc, (cubeReal L w η y - leastReal L w y) / (L : ℝ) ^ 2 := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  exact ⟨sum_nonneg fun _ _ ↦ sq_nonneg _, sum_nonneg fun _ _ ↦ sq_nonneg _,
    sum_nonneg fun y _ ↦ div_nonneg
      (sub_nonneg.mpr (leastReal_le L w y fun z ↦ η (y, z))) (pow_pos hL1 2).le⟩

theorem stepForm_nonneg (hL : 0 < L) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) :
    0 ≤ stepForm L w η := by
  obtain ⟨h1, h2, h3⟩ := stepForm_parts hL w η
  exact add_nonneg (add_nonneg h1 h2) h3

/-- The energies of all frames are at most `2187 L ^ 2` times the form. -/
theorem sum_cubeReal_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) :
    ∑ y, cubeReal L w η y ≤ 2187 * (L : ℝ) ^ 2 * stepForm L w η := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos hL1 2
  obtain ⟨hP, hM, hG⟩ := stepForm_parts hL w η
  have h1 : ∀ y, cubeReal L w η y ≤
      (L : ℝ) ^ 2 * ((cubeReal L w η y - leastReal L w y) / (L : ℝ) ^ 2) +
        27 * (L : ℝ) ^ 2 * ∑ p ∈ cubePlaqs L y, linPlaqCurl w p ^ 2 := fun y ↦ by
    obtain ⟨χ, hχ⟩ := exists_cube_frame hL hNf h4 w y
    have h2 := (leastReal_le L w y χ).trans hχ
    rw [mul_div_cancel₀ _ hL2.ne']
    linarith only [h2]
  have h3 : ∑ y : Site4D Nc, ∑ p ∈ cubePlaqs L y, linPlaqCurl w p ^ 2 ≤
      81 * ∑ p : Plaquette4D Nf, linPlaqCurl w p ^ 2 :=
    sum_cubePlaqs_le hL hNf (F := fun p ↦ linPlaqCurl w p ^ 2) fun _ ↦ sq_nonneg _
  refine (sum_le_sum fun y _ ↦ h1 y).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))).trans ?_
  unfold stepForm
  obtain ⟨P, hP'⟩ : ∃ P, P = ∑ p : Plaquette4D Nf, linPlaqCurl w p ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM'⟩ : ∃ M, M = ∑ ℓ : Link4D Nc, meanReal L w η ℓ ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G, G = ∑ y : Site4D Nc,
    (cubeReal L w η y - leastReal L w y) / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hP', ← hM', ← hG']
  rw [← hM'] at hM
  rw [← hG'] at hG
  have h5 : 0 ≤ (L : ℝ) ^ 2 * (2187 * M + 2186 * G) :=
    mul_nonneg hL2.le (add_nonneg (mul_nonneg (by norm_num) hM) (mul_nonneg (by norm_num) hG))
  linarith only [h5]

theorem sum_shift (μ : Fin 4) (F : Site4D Nc → ℝ) : ∑ y, F (shiftSite4D y μ) = ∑ y, F y := by
  have h : Function.Injective fun y : Site4D Nc ↦ shiftSite4D y μ := fun y y' e ↦ by
    have h1 : along y μ 1 = along y' μ 1 := by
      rw [along_one, along_one]
      exact e
    exact along_injective μ 1 h1
  exact (Finite.injective_iff_bijective.mp h).sum_comp F

/-- The squares of the differences of neighbouring frames are at most `304571392 L ^ 4` times the
    form. -/
theorem sum_jumpSum_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) :
    ∑ z, jumpSum L η z ≤ 304571392 * (L : ℝ) ^ 4 * stepForm L w η := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨hP, hM, hG⟩ := stepForm_parts hL w η
  have h1 := sum_cubeReal_le hL hNf h4 w η
  have h2 : ∑ ℓ : Link4D Nc, (cubeReal L w η ℓ.1 + cubeReal L w η (shiftSite4D ℓ.1 ℓ.2)) =
      8 * ∑ y, cubeReal L w η y := by
    have h5 : ∑ ℓ : Link4D Nc, (cubeReal L w η ℓ.1 + cubeReal L w η (shiftSite4D ℓ.1 ℓ.2)) =
        ∑ μ : Fin 4, ∑ y : Site4D Nc,
          (cubeReal L w η y + cubeReal L w η (shiftSite4D y μ)) :=
      Fintype.sum_prod_type_right _
    have h6 : ∀ μ : Fin 4, ∑ y : Site4D Nc,
        (cubeReal L w η y + cubeReal L w η (shiftSite4D y μ)) =
          2 * ∑ y, cubeReal L w η y := fun μ ↦ by
      rw [sum_add_distrib, sum_shift μ (cubeReal L w η)]
      ring
    rw [h5, sum_congr rfl fun μ _ ↦ h6 μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  have h3 : ∑ ℓ : Link4D Nc, meanReal L w η ℓ ^ 2 ≤ stepForm L w η := by
    unfold stepForm
    linarith only [hP, hG]
  rw [sum_jumpSum]
  refine (sum_le_sum fun ℓ _ ↦ sum_sq_jump_le hL hNf h4 w η ℓ).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2]
  have h7 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1024 * (L : ℝ) ^ 4 by positivity)
  have h8 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 139264 * (L : ℝ) ^ 2 by positivity)
  have h9 : 139264 * (L : ℝ) ^ 2 * (2187 * (L : ℝ) ^ 2 * stepForm L w η) =
      304570368 * (L : ℝ) ^ 4 * stepForm L w η := by ring
  rw [h9] at h8
  linarith only [h7, h8]

/-- **THE QUADRATIC FORM OF A FRAMED STEP IS COERCIVE UP TO GAUGES, WITH NUMBERS FREE OF THE SIDE.**
    For every real link field `w` and all real frames `η` there is a function `ρ` of the fine sites
    such that the squares of `w + grad ρ` over all links are at most `10 ^ 12 L ^ 2` times the form,
    and the squares of all frames less `ρ` at most `10 ^ 13 L ^ 4` times the form. -/
theorem exists_gauge_le_stepForm (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) :
    ∃ ρ : Site4D Nf → ℝ,
      ∑ e, (w e + latticeGrad4D ρ e) ^ 2 ≤ 10 ^ 12 * (L : ℝ) ^ 2 * stepForm L w η ∧
      ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (η (y, z) - ρ z) ^ 2 ≤
        10 ^ 13 * (L : ℝ) ^ 4 * stepForm L w η := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h2 : ∀ μ, 2 ≤ Nf μ := fun μ ↦ by
    have h5 : 1 * 4 ≤ L * Nc μ := Nat.mul_le_mul hL (h4 μ)
    rw [hNf μ]
    omega
  have hQ := stepForm_nonneg hL w η
  have h1 := sum_cubeReal_le hL hNf h4 w η
  have h3 := sum_jumpSum_le hL hNf h4 w η
  have hi : ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hL1.ne')
  refine ⟨realHat L η, ?_, ?_⟩
  · refine (sum_sq_links_realHat_le hL hNf h2 w η).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ 2048 * ((L : ℝ) ^ 2)⁻¹ by positivity)
    have h6 : 2048 * ((L : ℝ) ^ 2)⁻¹ * (304571392 * (L : ℝ) ^ 4 * stepForm L w η) =
        623762210816 * (L : ℝ) ^ 2 * stepForm L w η := by
      linear_combination (623762210816 * (L : ℝ) ^ 2 * stepForm L w η) * hi
    rw [h6] at h5
    have h7 : 0 ≤ (L : ℝ) ^ 2 * stepForm L w η := mul_nonneg (by positivity) hQ
    linarith only [h1, h5, h7]
  · refine (sum_sq_frames_realHat_le hL hNf η).trans ?_
    have h7 : 0 ≤ (L : ℝ) ^ 4 * stepForm L w η := mul_nonneg (by positivity) hQ
    linarith only [h3, h7]

end Coercive

end

end Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D
