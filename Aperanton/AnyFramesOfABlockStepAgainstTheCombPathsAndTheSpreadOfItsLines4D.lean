/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
import Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D
/-!
# Any frames of a block step against the comb paths, and the spread of its lines

Namespace
`Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D`.

## What it binds

`cornerEnergy`, `stepMean`, `noise`, `framedLine` and `cubeLinks` of a block step of SU(2) with
frames and a mean over all lines of a block (roots 2964 and 2966): `cornerEnergy` is the sum over
the links of the cube of side `3 L` about a coarse site of the squares of their distances from the
unit in the frames of the site, `noise m q = ‖m‖ - Re (m q⁻¹)` for the mean `m` of the framed lines
and the value `q` of a coarse link. The comb paths `comb`, `seg` of root 2965 and the sums
`starSum` over the planes through one place of root 2980. The fine field is any field of `SU2Group`
on the links of a torus with the sides `L * Nc μ`, and the frames are any.

## What it proves

1. `sum_sq_walks_le`: THE WALKS BETWEEN ALL PAIRS OF PLACES OF A CUBE with `n` sites a side: the
   squares of the sums of a function along them add up to at most `4 n ^ 6` times the sum of its
   squares over the links of the cube.
2. `sum_sq_framed_combs_le`: ANY FRAMES AGAINST THE COMB PATHS. Over all pairs of places of a cube
   the squares of the distances from the unit of the comb paths, read in the frames at their ends,
   add up to at most `4 n ^ 6` times the sum over the links of the cube read in the frames.
3. `exists_value_near_lines`: THE LINES OF A COARSE LINK ARE NEAR ONE ELEMENT, for any two families
   of frames at its two ends.
4. `two_noise_le_mean_sq`, `mean_sq_le_noise`: the noise of a unit quaternion against the mean of
   the squares of the distances of unit quaternions from it, in both directions.
5. `block_places`, `stepMean_eq`, `linkSum_le_cornerEnergy`, `cornerEnergy_le_box`: the blocks and
   the cubes of the coarse places of a window, read by integer places.
6. `su2_line_spread_le`: THE LINES OF A COARSE LINK AGAINST ITS VALUE. For every field, all frames
   and every value `q` the mean over the block of the squares of the distances of the framed lines
   from `q` is at most twice the noise of `q` and `132 / L ^ 2` times the energies of the frames of
   the two ends.
7. `su2_comb_frames_le`: any frames of a coarse site against the comb paths of its block, in the
   mean over the start of the paths. `su2_comb_corner_le`: frames that come from the comb paths from
   one place have at most `27 L ^ 2` times the squares of the plaquettes of the cube on the planes
   through the place, each with a factor `3 L` for every axis that the plane does not span.
   `su2_exists_corner_le`: every field has frames with an energy of at most `108 L ^ 2` times the
   sum of the squares of the plaquettes of the cube.

## The proof

A comb path is a product of four straight pieces; in the frames at its ends it is the product of
its links in the frames, so its distance from the unit is at most the sum of theirs. Over all pairs
of places a link along the axis `κ` is met by at most `n ^ 5` walks, and a walk has at most `n`
links along each of the four axes. For the lines of a coarse link the two families of frames are
compared at one place, and the straight lines read in one family are products of `L` links. For
unit quaternions `m i` with the mean `m`, the mean of `‖m i - q‖ ^ 2` is `2 - 2 Re (m q⁻¹)`, and
for any `b` the mean of `‖m i - b‖ ^ 2` is at least `1 - ‖m‖ ^ 2`.

## The row

Root 2966 has the noise of a link and the energy of the frames as the price of a coarse plaquette.
Here the same two numbers pay for the single lines of the block: near a wall the frames of a field
are not those of the comb paths, and what a new field with other frames costs there is read from
them. Root 2980 has the comb paths from one place against the plaquettes; `su2_comb_corner_le` is
that sum for the frames of a coarse site.

## The constants at the values the hypotheses force

`4 n ^ 6` with `n ^ 8` pairs of places: in the mean over the pairs `4 / n ^ 2` times the energy,
which for a field with links of the size `e` in the frames is `16 n ^ 2 e ^ 2`, the square of the
length of a path times the size of its links. `132 / L ^ 2` for the lines of a coarse link: AGAINST
THE QUANTITY IT STANDS BESIDE, the frame term of a block step in root 2966 is the energy of the
frames over `L ^ 2` with a number, so the two pay each other with a constant free of `L`.

## The controls

The field one with the frames one: every term is zero. Frames that are comb paths over a field
equal to one: the lines are one, and so is the value they are near. The forged claim leaves the
second term of `mean_sq_le_noise` out: for two opposite quaternions the mean is zero, the noise is
zero, and the mean of the squares of the distances from a unit quaternion is two.

## The field it works towards

The energy of a new pair of field and frames in a window of a block step, paid at the wall of the
window by the old one; with it the statement that a pair which no change in a window can improve
has the energy of its coarse field, for the chance of a rough place at every outside and the orders
of the annulus means (root 2371) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`boxLinks`; `mem_boxLinks`; `sum_boxLinks`; `card_boxN`; `walk_above`; `walk_below`; `mix_mem`;
`sum_walk_places_le`; `sum_sq_walks_le`; `linkSum`; `linkSum_nonneg`; `linkSum_mono`;
`offOne_framed_seg_le`; `offOne_framed_comb_le`; `sum_sq_framed_combs_le`; `sum_sq_between_le`;
`sum_sq_framed_lines_le`; `exists_value_near_lines`; `mean_sq_sub_eq`; `norm_mean_le_one`;
`two_noise_le_mean_sq`; `mean_sq_le_noise`; `blockCorner`; `cubeCorner`; `pt_inj`; `block_places`;
`sum_blockWeight_smul`; `stepMean_eq`; `cornerEnergy_eq_sum_sq`; `nearBlock_of_mem`;
`exists_place_of_nearBlock`; `cube_place_lt`; `linkSum_le_cornerEnergy`; `cornerEnergy_le_box`;
`offOne_conj_le`; `combFrame`; `combFrame_pt`; `update_succ_lt`; `offOne_framedLink_combFrame_le`;
`sum_starSum_le`; `mul_eq_pred_add`; `linkSum_part_le`; `su2_line_spread_le`; `su2_comb_frames_le`;
`su2_comb_corner_le`; `su2_exists_corner_le`.

## The domain of the statements

SU(2) in four dimensions for the block step; every `L ≥ 1`, every torus with the sides `L * Nc μ`,
every coarse place with room for its cube and one more block, every field and all frames. The
statements on walks and comb paths hold for a homomorphism to a normed ring whose values multiply
norms from both sides.
-/

set_option autoImplicit false

namespace Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  offOne offOne_nonneg cell cell_nonneg)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D

/-! ## Section 1. The links of a box and the walks between its places -/

section Walks

/-- **(1) `boxLinks`.** The links of the cube with `n` sites a side and the first corner `l`, by the
    place of the first end and the axis. -/
def boxLinks (l : Fin 4 → ℕ) (n : ℕ) : Finset ((Fin 4 → ℕ) × Fin 4) :=
  (boxN l n ×ˢ Finset.univ).filter fun p ↦ p.1 p.2 + 1 < l p.2 + n

theorem mem_boxLinks {l : Fin 4 → ℕ} {n : ℕ} {p : (Fin 4 → ℕ) × Fin 4} :
    p ∈ boxLinks l n ↔ p.1 ∈ boxN l n ∧ p.1 p.2 + 1 < l p.2 + n := by
  rw [boxLinks, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩

theorem sum_boxLinks (l : Fin 4 → ℕ) (n : ℕ) (h : (Fin 4 → ℕ) → Fin 4 → ℝ) :
    ∑ p ∈ boxLinks l n, h p.1 p.2 =
      ∑ κ, ∑ a ∈ (boxN l n).filter (fun a ↦ a κ + 1 < l κ + n), h a κ := by
  rw [boxLinks, Finset.sum_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun κ _ ↦ (Finset.sum_filter _ _).symm

theorem card_boxN (l : Fin 4 → ℕ) (n : ℕ) : (boxN l n).card = n ^ 4 := by
  rw [boxN, Fintype.card_piFinset, Finset.prod_congr rfl fun m _ ↦
    (Nat.card_Ico (l m) (l m + n)).trans (Nat.add_sub_cancel_left (l m) n), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem walk_above {κ m : Fin 4} (hm : κ < m) (z q : Fin 4 → ℕ) (j : ℕ) :
    Function.update (mix (κ : ℕ) z q) κ j m = q m := by
  rw [Function.update_of_ne hm.ne']
  unfold mix
  exact ite_eq_right (not_lt.mpr (le_of_lt hm))

theorem walk_below {κ m : Fin 4} (hm : m < κ) (z q : Fin 4 → ℕ) (j : ℕ) :
    Function.update (mix (κ : ℕ) z q) κ j m = z m := by
  rw [Function.update_of_ne hm.ne]
  unfold mix
  exact ite_eq_left hm

theorem mix_mem {l : Fin 4 → ℕ} {n : ℕ} {q z : Fin 4 → ℕ} (hq : q ∈ boxN l n) (hz : z ∈ boxN l n)
    (k : ℕ) : mix k z q ∈ boxN l n := by
  refine mem_boxN.mpr fun m ↦ ?_
  unfold mix
  split_ifs
  · exact mem_boxN.mp hz m
  · exact mem_boxN.mp hq m

/-- Over all pairs of places of a cube the walks along one axis use every link at most `n ^ 5`
    times. -/
theorem sum_walk_places_le {l : Fin 4 → ℕ} {n : ℕ} (κ : Fin 4) {h : (Fin 4 → ℕ) → ℝ}
    (hh : ∀ a, 0 ≤ h a) :
    ∑ q ∈ boxN l n, ∑ z ∈ boxN l n, ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
        h (Function.update (mix (κ : ℕ) z q) κ j) ≤
      (n : ℝ) ^ 5 * ∑ a ∈ (boxN l n).filter (fun a ↦ a κ + 1 < l κ + n), h a := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = (boxN l n).filter fun a ↦ a κ + 1 < l κ + n := ⟨_, rfl⟩
  rw [← hT]
  have hκ : κ ∉ above κ := fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2
  have h1 : ∀ q ∈ boxN l n, ∑ z ∈ boxN l n, ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
      h (Function.update (mix (κ : ℕ) z q) κ j) ≤ (n : ℝ) ^ ((above κ).card + 1) *
        ∑ a ∈ T.filter (fun a ↦ ∀ m ∈ above κ, a m = q m), h a := by
    intro q hq
    have h2 := sum_fibres_le (S := boxN l n ×ˢ Finset.Ico (l κ) (l κ + n - 1))
      (t := T.filter fun a ↦ ∀ m ∈ above κ, a m = q m)
      (φ := fun a ↦ Function.update (mix (κ : ℕ) a.1 q) κ a.2) (π := fun a ↦ a.1) (l := l) (n := n)
      (insert κ (above κ)) (fun a ha ↦ ?_) (fun a ha ↦ (Finset.mem_product.mp ha).1)
      (fun a ha m hm ↦ ?_) (fun a ha a' ha' h h' ↦ ?_) (g := h) fun p _ ↦ hh p
    · rw [Finset.sum_product, Finset.card_insert_of_notMem hκ] at h2
      refine le_trans (Finset.sum_le_sum fun z hz ↦ ?_) h2
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ hh _
      have h3 := Finset.mem_Ico.mp hj
      have h4 := mem_boxN.mp hq κ
      have h5 := mem_boxN.mp hz κ
      exact Finset.mem_Ico.mpr (by omega)
    · obtain ⟨h3, h4⟩ := Finset.mem_product.mp ha
      have h5 := Finset.mem_Ico.mp h4
      have h6 := mem_boxN.mp (mix_mem hq h3 (κ : ℕ))
      rw [hT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_boxN.mpr fun m ↦ ?_, ?_⟩,
        fun m hm ↦ walk_above (Finset.mem_filter.mp hm).2 _ _ _⟩
      · by_cases hm : m = κ
        · rw [hm, Function.update_self]
          omega
        · rw [Function.update_of_ne hm]
          exact h6 m
      · rw [Function.update_self]
        omega
    · have h3 : m ≠ κ := fun h ↦ hm (Finset.mem_insert.mpr (Or.inl h))
      have h4 : ¬κ < m := fun h ↦ hm (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)))
      exact (walk_below (lt_of_le_of_ne (not_lt.mp h4) h3) _ _ _).symm
    · have h3 := congrFun h κ
      change Function.update (mix (κ : ℕ) a.1 q) κ a.2 κ =
        Function.update (mix (κ : ℕ) a'.1 q) κ a'.2 κ at h3
      rw [Function.update_self, Function.update_self] at h3
      exact Prod.ext h' h3
  have h2 : ∑ q ∈ boxN l n, ∑ a ∈ T.filter (fun a ↦ ∀ m ∈ above κ, a m = q m), h a ≤
      (n : ℝ) ^ ((above κ)ᶜ).card * ∑ a ∈ T, h a := by
    have h3 := sum_fibres_le (S := (boxN l n ×ˢ T).filter fun a ↦ ∀ m ∈ above κ, a.2 m = a.1 m)
      (t := T) (φ := fun a ↦ a.2) (π := fun a ↦ a.1) (l := l) (n := n) ((above κ)ᶜ)
      (fun a ha ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2)
      (fun a ha ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1)
      (fun a ha m hm ↦ ((Finset.mem_filter.mp ha).2 m (by
        by_contra hc
        exact hm (Finset.mem_compl.mpr hc))).symm)
      (fun a _ a' _ h h' ↦ Prod.ext h' h) (g := h) fun p _ ↦ hh p
    rw [Finset.sum_filter, Finset.sum_product] at h3
    simp only [Finset.sum_filter]
    exact h3
  have h3 : (above κ).card + 1 + ((above κ)ᶜ).card = 5 := by
    have h4 := Finset.card_add_card_compl (above κ)
    rw [Fintype.card_fin] at h4
    omega
  calc _ ≤ ∑ q ∈ boxN l n, (n : ℝ) ^ ((above κ).card + 1) *
        ∑ a ∈ T.filter (fun a ↦ ∀ m ∈ above κ, a m = q m), h a := Finset.sum_le_sum h1
    _ = (n : ℝ) ^ ((above κ).card + 1) *
        ∑ q ∈ boxN l n, ∑ a ∈ T.filter (fun a ↦ ∀ m ∈ above κ, a m = q m), h a :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ) ^ ((above κ).card + 1) * ((n : ℝ) ^ ((above κ)ᶜ).card * ∑ a ∈ T, h a) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add, h3]

/-- **(1) `sum_sq_walks_le`.** Over all pairs of places of a cube with `n` sites a side the squares
    of the sums along the walks between them add up to at most `4 n ^ 6` times the sum of the
    squares over the links of the cube. -/
theorem sum_sq_walks_le (l : Fin 4 → ℕ) (n : ℕ) (h : (Fin 4 → ℕ) → Fin 4 → ℝ) :
    ∑ q ∈ boxN l n, ∑ z ∈ boxN l n, (∑ κ : Fin 4, ∑ j ∈ Finset.Ico (min (q κ) (z κ))
        (max (q κ) (z κ)), h (Function.update (mix (κ : ℕ) z q) κ j) κ) ^ 2 ≤
      4 * (n : ℝ) ^ 6 * ∑ p ∈ boxLinks l n, h p.1 p.2 ^ 2 := by
  have h1 : ∀ q ∈ boxN l n, ∀ z ∈ boxN l n, (∑ κ : Fin 4, ∑ j ∈ Finset.Ico (min (q κ) (z κ))
      (max (q κ) (z κ)), h (Function.update (mix (κ : ℕ) z q) κ j) κ) ^ 2 ≤
      4 * n * ∑ κ : Fin 4, ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
        h (Function.update (mix (κ : ℕ) z q) κ j) κ ^ 2 := by
    intro q hq z hz
    have h2 : ∀ κ : Fin 4, (∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
        h (Function.update (mix (κ : ℕ) z q) κ j) κ) ^ 2 ≤
        n * ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
          h (Function.update (mix (κ : ℕ) z q) κ j) κ ^ 2 := fun κ ↦ by
      have h3 := mem_boxN.mp hq κ
      have h4 := mem_boxN.mp hz κ
      have h5 : ((Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ))).card : ℝ) ≤ n := by
        have h6 : (Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ))).card ≤ n := by
          rw [Nat.card_Ico]
          omega
        exact_mod_cast h6
      exact sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul_of_nonneg_right h5 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_assoc, Finset.mul_sum (a := (n : ℝ))]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ h2 κ) (by norm_num)
  calc _ ≤ ∑ q ∈ boxN l n, ∑ z ∈ boxN l n, 4 * (n : ℝ) * ∑ κ : Fin 4,
        ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
          h (Function.update (mix (κ : ℕ) z q) κ j) κ ^ 2 :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun z hz ↦ h1 q hq z hz
    _ = 4 * (n : ℝ) * ∑ κ : Fin 4, ∑ q ∈ boxN l n, ∑ z ∈ boxN l n,
        ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
          h (Function.update (mix (κ : ℕ) z q) κ j) κ ^ 2 := by
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ ≤ 4 * (n : ℝ) * ∑ κ : Fin 4, (n : ℝ) ^ 5 *
        ∑ a ∈ (boxN l n).filter (fun a ↦ a κ + 1 < l κ + n), h a κ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦
          sum_walk_places_le κ (h := fun a ↦ h a κ ^ 2) fun _ ↦ sq_nonneg _) (by positivity)
    _ = _ := by
        rw [sum_boxLinks l n fun a κ ↦ h a κ ^ 2, ← Finset.mul_sum]
        ring

end Walks

/-! ## Section 2. The frames of a field against the comb paths from one place -/

section Combs

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

/-- **(2) `linkSum`.** The sum of the squares of the distances from the unit of the links of a cube
    read in the frames `r`. -/
def linkSum (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ)
    (r : Site4D N → G) : ℝ :=
  ∑ p ∈ boxLinks l n, offOne ρ (framedLink U r (pt x₀ p.1, p.2)) ^ 2

theorem linkSum_nonneg (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ)
    (r : Site4D N → G) : 0 ≤ linkSum ρ U x₀ l n r :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A smaller cube has a smaller sum. -/
theorem linkSum_mono (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) {l l' : Fin 4 → ℕ} {n n' : ℕ}
    (r : Site4D N → G) (h : ∀ m, l' m ≤ l m) (h' : ∀ m, l m + n ≤ l' m + n') :
    linkSum ρ U x₀ l n r ≤ linkSum ρ U x₀ l' n' r := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ sq_nonneg _
  obtain ⟨h1, h2⟩ := mem_boxLinks.mp hp
  refine mem_boxLinks.mpr ⟨mem_boxN.mpr fun m ↦ ?_, h2.trans_le (h' p.2)⟩
  have h3 := mem_boxN.mp h1 m
  exact ⟨(h m).trans h3.1, h3.2.trans_le (h' m)⟩

/-- A straight piece of a path read in the frames at its two ends. -/
theorem offOne_framed_seg_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r : Site4D N → G)
    (x₀ : Site4D N) (a : Fin 4 → ℕ) (κ : Fin 4) (p q : ℕ) :
    offOne ρ ((r (pt x₀ (Function.update a κ p)))⁻¹ * seg U x₀ a κ p q *
        r (pt x₀ (Function.update a κ q))) ≤
      ∑ j ∈ Finset.Ico (min p q) (max p q),
        offOne ρ (framedLink U r (pt x₀ (Function.update a κ j), κ)) := by
  have key : ∀ p q : ℕ, p ≤ q → offOne ρ ((r (pt x₀ (Function.update a κ p)))⁻¹ *
      seg U x₀ a κ p q * r (pt x₀ (Function.update a κ q))) ≤ ∑ j ∈ Finset.Ico p q,
        offOne ρ (framedLink U r (pt x₀ (Function.update a κ j), κ)) := by
    intro p q hpq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have h := offOne_line_le hρ U r (pt x₀ (Function.update a κ p)) κ m
    have e : ∀ j, along (pt x₀ (Function.update a κ p)) κ j =
        pt x₀ (Function.update a κ (p + j)) := fun j ↦ by
      rw [along_pt, Function.update_self, Function.update_idem]
    rw [axisHol_eq_seg] at h
    simp only [e] at h
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact h
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact key p q h
  · rw [min_eq_right h, max_eq_left h]
    have e : (r (pt x₀ (Function.update a κ p)))⁻¹ * seg U x₀ a κ p q *
        r (pt x₀ (Function.update a κ q)) = ((r (pt x₀ (Function.update a κ q)))⁻¹ *
          seg U x₀ a κ q p * r (pt x₀ (Function.update a κ p)))⁻¹ := by
      unfold seg
      group
    rw [e, offOne_inv_eq hρ]
    exact key q p h

/-- **(2) `offOne_framed_comb_le`.** THE COMB PATH READ IN THE FRAMES AT ITS TWO ENDS is within the
    sum of its links, read in the frames, of the unit. -/
theorem offOne_framed_comb_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r : Site4D N → G)
    (x₀ : Site4D N) (q z : Fin 4 → ℕ) :
    offOne ρ ((r (pt x₀ q))⁻¹ * comb U x₀ q z 4 * r (pt x₀ z)) ≤
      ∑ κ : Fin 4, ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
        offOne ρ (framedLink U r (pt x₀ (Function.update (mix (κ : ℕ) z q) κ j), κ)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ → G, ∀ k, R k = r (pt x₀ (mix k z q)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → G, ∀ κ : Fin 4, S κ =
      seg U x₀ (mix (κ : ℕ) z q) κ (q κ) (z κ) := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ κ : Fin 4, offOne ρ ((R κ)⁻¹ * S κ * R ((κ : ℕ) + 1)) ≤
      ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
        offOne ρ (framedLink U r (pt x₀ (Function.update (mix (κ : ℕ) z q) κ j), κ)) := fun κ ↦ by
    have h := offOne_framed_seg_le hρ U r x₀ (mix (κ : ℕ) z q) κ (q κ) (z κ)
    rw [update_mix_self κ z q, ← mix_succ κ z q, ← hR, ← hR, ← hS] at h
    exact h
  have h0 : mix 0 z q = q := funext fun μ ↦ by
    simp only [mix, Nat.not_lt_zero, ↓reduceIte]
  have c1 : comb U x₀ q z 1 = S 0 := by
    have h := comb_succ U x₀ q z 0
    rw [← hS] at h
    exact h.trans (one_mul _)
  have c2 : comb U x₀ q z 2 = comb U x₀ q z 1 * S 1 := by
    have h := comb_succ U x₀ q z 1
    rw [← hS] at h
    exact h
  have c3 : comb U x₀ q z 3 = comb U x₀ q z 2 * S 2 := by
    have h := comb_succ U x₀ q z 2
    rw [← hS] at h
    exact h
  have c4 : comb U x₀ q z 4 = comb U x₀ q z 3 * S 3 := by
    have h := comb_succ U x₀ q z 3
    rw [← hS] at h
    exact h
  have e : (r (pt x₀ q))⁻¹ * comb U x₀ q z 4 * r (pt x₀ z) = (R 0)⁻¹ * S 0 * R 1 *
      ((R 1)⁻¹ * S 1 * R 2) * ((R 2)⁻¹ * S 2 * R 3) * ((R 3)⁻¹ * S 3 * R 4) := by
    rw [c4, c3, c2, c1, hR 0, hR 4, h0, mix_four]
    group
  have k0 := h1 0
  have k1 := h1 1
  have k2 := h1 2
  have k3 := h1 3
  rw [e, Fin.sum_univ_four]
  refine (offOne_mul_le_add hρ _ _).trans (add_le_add ?_ k3)
  refine (offOne_mul_le_add hρ _ _).trans (add_le_add ?_ k2)
  exact (offOne_mul_le_add hρ _ _).trans (add_le_add k0 k1)

/-- **(2) `sum_sq_framed_combs_le`.** ANY FRAMES AGAINST THE COMB PATHS, in the mean over the start
    of the paths: over all pairs of places of a cube with `n` sites a side the squares of the
    distances from the unit of the comb paths, read in the frames at their ends, add up to at most
    `4 n ^ 6` times the sum of the squares of the links of the cube read in the frames. -/
theorem sum_sq_framed_combs_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r : Site4D N → G)
    (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ) :
    ∑ q ∈ boxN l n, ∑ z ∈ boxN l n,
        offOne ρ ((r (pt x₀ q))⁻¹ * comb U x₀ q z 4 * r (pt x₀ z)) ^ 2 ≤
      4 * (n : ℝ) ^ 6 * linkSum ρ U x₀ l n r :=
  (Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun z _ ↦
    pow_le_pow_left₀ (offOne_nonneg ρ _) (offOne_framed_comb_le hρ U r x₀ q z) 2).trans
    (sum_sq_walks_le l n fun a κ ↦ offOne ρ (framedLink U r (pt x₀ a, κ)))

end Combs

/-! ## Section 3. The spread of the lines of a coarse link -/

section Spread

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

/-- The change between two families of frames, over all pairs of places of a cube. -/
theorem sum_sq_between_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r r' : Site4D N → G)
    (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ) :
    ∑ y ∈ boxN l n, ∑ z ∈ boxN l n,
        ‖ρ (between r r' (pt x₀ z)) - ρ (between r r' (pt x₀ y))‖ ^ 2 ≤
      8 * (n : ℝ) ^ 6 * (linkSum ρ U x₀ l n r + linkSum ρ U x₀ l n r') := by
  have h1 := norm_walk_sub_le (F := fun x ↦ ρ (between r r' x))
    (h := fun e ↦ offOne ρ (framedLink U r e) + offOne ρ (framedLink U r' e))
    (norm_between_sub_le hρ U r r') x₀
  have h2 := sum_sq_walks_le l n fun a κ ↦
    offOne ρ (framedLink U r (pt x₀ a, κ)) + offOne ρ (framedLink U r' (pt x₀ a, κ))
  calc _ ≤ ∑ y ∈ boxN l n, ∑ z ∈ boxN l n, (∑ κ : Fin 4, ∑ j ∈ Finset.Ico (min (y κ) (z κ))
        (max (y κ) (z κ)),
          (offOne ρ (framedLink U r (pt x₀ (Function.update (mix (κ : ℕ) z y) κ j), κ)) +
            offOne ρ (framedLink U r' (pt x₀ (Function.update (mix (κ : ℕ) z y) κ j), κ)))) ^ 2 :=
        Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (h1 y z) 2
    _ ≤ 4 * (n : ℝ) ^ 6 * ∑ p ∈ boxLinks l n, (offOne ρ (framedLink U r (pt x₀ p.1, p.2)) +
          offOne ρ (framedLink U r' (pt x₀ p.1, p.2))) ^ 2 := h2
    _ ≤ 4 * (n : ℝ) ^ 6 * ∑ p ∈ boxLinks l n,
          (2 * offOne ρ (framedLink U r (pt x₀ p.1, p.2)) ^ 2 +
            2 * offOne ρ (framedLink U r' (pt x₀ p.1, p.2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ by
          have h3 := sq_nonneg (offOne ρ (framedLink U r (pt x₀ p.1, p.2)) -
            offOne ρ (framedLink U r' (pt x₀ p.1, p.2)))
          nlinarith) (by positivity)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        unfold linkSum
        ring

/-- The straight lines of `L` links from the places of a block, read in one family of frames. -/
theorem sum_sq_framed_lines_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (r : Site4D N → G)
    (x₀ : Site4D N) (ν : Fin 4) (l : Fin 4 → ℕ) (L : ℕ) :
    ∑ z ∈ boxN l L, offOne ρ ((r (pt x₀ z))⁻¹ * axisHol U (pt x₀ z) ν L *
        r (along (pt x₀ z) ν L)) ^ 2 ≤ (L : ℝ) ^ 2 * linkSum ρ U x₀ l (2 * L) r := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ℕ) → Fin 4 → ℝ, ∀ a κ, g a κ =
      offOne ρ (framedLink U r (pt x₀ a, κ)) ^ 2 := ⟨_, fun _ _ ↦ rfl⟩
  have hg0 : ∀ a κ, 0 ≤ g a κ := fun a κ ↦ by
    rw [hg]
    exact sq_nonneg _
  have h1 : ∀ z, offOne ρ ((r (pt x₀ z))⁻¹ * axisHol U (pt x₀ z) ν L *
      r (along (pt x₀ z) ν L)) ^ 2 ≤
      L * ∑ j ∈ Finset.range L, g (Function.update z ν (z ν + j)) ν := fun z ↦ by
    refine (pow_le_pow_left₀ (offOne_nonneg ρ _) (offOne_line_le hρ U r (pt x₀ z) ν L) 2).trans
      (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_))
    rw [Finset.card_range]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hg, along_pt]
  have h2 := sum_fibres_le (S := boxN l L ×ˢ Finset.range L)
    (t := (boxN l (2 * L)).filter fun a ↦ a ν + 1 < l ν + 2 * L)
    (φ := fun a ↦ Function.update a.1 ν (a.1 ν + a.2)) (π := fun a ↦ a.1) (l := l) (n := L)
    {ν} (fun a ha ↦ ?_) (fun a ha ↦ (Finset.mem_product.mp ha).1) (fun a ha m hm ↦ ?_)
    (fun a ha a' ha' h h' ↦ ?_) (g := fun a ↦ g a ν) fun p _ ↦ hg0 p ν
  · rw [Finset.sum_product, Finset.card_singleton, pow_one] at h2
    have h3 : ∑ a ∈ (boxN l (2 * L)).filter (fun a ↦ a ν + 1 < l ν + 2 * L), g a ν ≤
        linkSum ρ U x₀ l (2 * L) r := by
      have h4 : linkSum ρ U x₀ l (2 * L) r = ∑ p ∈ boxLinks l (2 * L), g p.1 p.2 :=
        Finset.sum_congr rfl fun p _ ↦ (hg p.1 p.2).symm
      rw [h4, sum_boxLinks l (2 * L) g]
      exact Finset.single_le_sum
        (f := fun κ ↦ ∑ a ∈ (boxN l (2 * L)).filter (fun a ↦ a κ + 1 < l κ + 2 * L), g a κ)
        (fun κ _ ↦ Finset.sum_nonneg fun a _ ↦ hg0 a κ) (Finset.mem_univ ν)
    calc _ ≤ ∑ z ∈ boxN l L, (L : ℝ) *
          ∑ j ∈ Finset.range L, g (Function.update z ν (z ν + j)) ν :=
          Finset.sum_le_sum fun z _ ↦ h1 z
      _ = L * ∑ z ∈ boxN l L, ∑ j ∈ Finset.range L, g (Function.update z ν (z ν + j)) ν :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ L * (L * linkSum ρ U x₀ l (2 * L) r) :=
          mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg L))) (Nat.cast_nonneg L)
      _ = _ := by ring
  · obtain ⟨h3, h4⟩ := Finset.mem_product.mp ha
    have h5 := mem_boxN.mp h3
    have h6 := Finset.mem_range.mp h4
    refine Finset.mem_filter.mpr ⟨mem_boxN.mpr fun m ↦ ?_, ?_⟩
    · have h7 := h5 m
      by_cases hm : m = ν
      · subst hm
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hm]
        omega
    · have h7 := h5 ν
      rw [Function.update_self]
      omega
  · exact (Function.update_of_ne (fun h ↦ hm (Finset.mem_singleton.mpr h)) _ _).symm
  · have h3 := congrFun h ν
    change a.1 = a'.1 at h'
    change Function.update a.1 ν (a.1 ν + a.2) ν =
      Function.update a'.1 ν (a'.1 ν + a'.2) ν at h3
    rw [Function.update_self, Function.update_self, h'] at h3
    exact Prod.ext h' (Nat.add_left_cancel h3)

/-- **(3) `exists_value_near_lines`.** THE LINES OF A COARSE LINK ARE NEAR ONE ELEMENT. For two
    families of frames there is an element `g` such that the lines of `L` links along `ν` from the
    places of a block, read in the first frames at their starts and in the second at their ends,
    have squares of distances from `g` with a sum of at most `66 L ^ 2` times the sums of the
    squares of the links of the double block in the two readings. -/
theorem exists_value_near_lines (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G)
    (r r' : Site4D N → G) (x₀ : Site4D N) (ν : Fin 4) (l : Fin 4 → ℕ) {L : ℕ} (hL : 0 < L) :
    ∃ g : G, ∑ z ∈ boxN l L, ‖ρ ((r (pt x₀ z))⁻¹ * axisHol U (pt x₀ z) ν L *
        r' (along (pt x₀ z) ν L)) - ρ g‖ ^ 2 ≤
      66 * (L : ℝ) ^ 2 * (linkSum ρ U x₀ l (2 * L) r + linkSum ρ U x₀ l (2 * L) r') := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = linkSum ρ U x₀ l (2 * L) r := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = linkSum ρ U x₀ l (2 * L) r' := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ linkSum_nonneg _ _ _ _ _ _
  have hA0' : 0 ≤ A' := hA' ▸ linkSum_nonneg _ _ _ _ _ _
  rw [← hA, ← hA']
  have h1 := sum_sq_between_le hρ U r r' x₀ l (2 * L)
  have h2 := sum_sq_framed_lines_le hρ U r x₀ ν l L
  rw [← hA, ← hA'] at h1
  rw [← hA] at h2
  obtain ⟨m, hm⟩ : ∃ m : (Fin 4 → ℕ) → G, ∀ z, m z = (r (pt x₀ z))⁻¹ * axisHol U (pt x₀ z) ν L *
      r' (along (pt x₀ z) ν L) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Fin 4 → ℕ) → G, ∀ z, b z = between r r' (pt x₀ z) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 4 → ℕ) → ℝ, ∀ z, d z = offOne ρ ((r (pt x₀ z))⁻¹ *
      axisHol U (pt x₀ z) ν L * r (along (pt x₀ z) ν L)) := ⟨_, fun _ ↦ rfl⟩
  simp only [← hm]
  simp only [← hb] at h1
  simp only [← hd] at h2
  have h3 : ∀ y z, ‖ρ (m z) - ρ (b y)‖ ^ 2 ≤
      2 * d z ^ 2 + 2 * ‖ρ (b (Function.update z ν (z ν + L))) - ρ (b y)‖ ^ 2 := by
    intro y z
    have h4 := norm_line_sub_le hρ U r r' (pt x₀ z) ν L (pt x₀ y)
    rw [← hm, ← hd, along_pt, ← hb, ← hb] at h4
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h6 := sq_nonneg (d z - ‖ρ (b (Function.update z ν (z ν + L))) - ρ (b y)‖)
    nlinarith
  have h4 : ∀ y, ∑ z ∈ boxN l L, ‖ρ (b (Function.update z ν (z ν + L))) - ρ (b y)‖ ^ 2 ≤
      ∑ z ∈ boxN l (2 * L), ‖ρ (b z) - ρ (b y)‖ ^ 2 := by
    intro y
    refine sum_inj_le (f := fun z : Fin 4 → ℕ ↦ Function.update z ν (z ν + L)) (fun z z' h ↦ ?_)
      (fun z hz ↦ ?_) (φ := fun z ↦ ‖ρ (b z) - ρ (b y)‖ ^ 2) fun _ ↦ sq_nonneg _
    · funext m
      have h5 := congrFun h m
      change Function.update z ν (z ν + L) m = Function.update z' ν (z' ν + L) m at h5
      by_cases hm : m = ν
      · subst hm
        rw [Function.update_self, Function.update_self] at h5
        exact Nat.add_right_cancel h5
      · rw [Function.update_of_ne hm, Function.update_of_ne hm] at h5
        exact h5
    · have h5 := mem_boxN.mp hz
      refine mem_boxN.mpr fun m ↦ ?_
      have h6 := h5 m
      change l m ≤ Function.update z ν (z ν + L) m ∧
        Function.update z ν (z ν + L) m < l m + 2 * L
      by_cases hm : m = ν
      · subst hm
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hm]
        omega
  have hcard : ((boxN l (2 * L)).card : ℝ) = 16 * (L : ℝ) ^ 4 := by
    rw [card_boxN]
    push_cast
    ring
  have h5 : ∑ y ∈ boxN l (2 * L), ∑ z ∈ boxN l L, ‖ρ (m z) - ρ (b y)‖ ^ 2 ≤
      ∑ _y ∈ boxN l (2 * L), 66 * (L : ℝ) ^ 2 * (A + A') := by
    calc _ ≤ ∑ y ∈ boxN l (2 * L), (2 * ∑ z ∈ boxN l L, d z ^ 2 +
          2 * ∑ z ∈ boxN l (2 * L), ‖ρ (b z) - ρ (b y)‖ ^ 2) := by
          refine Finset.sum_le_sum fun y _ ↦ (Finset.sum_le_sum fun z _ ↦ h3 y z).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h4 y) zero_le_two)
      _ = 16 * (L : ℝ) ^ 4 * (2 * ∑ z ∈ boxN l L, d z ^ 2) +
          2 * ∑ y ∈ boxN l (2 * L), ∑ z ∈ boxN l (2 * L), ‖ρ (b z) - ρ (b y)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      _ ≤ 16 * (L : ℝ) ^ 4 * (2 * ((L : ℝ) ^ 2 * A)) +
          2 * (8 * ((2 * L : ℕ) : ℝ) ^ 6 * (A + A')) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 zero_le_two)
            (by positivity)) (mul_le_mul_of_nonneg_left h1 zero_le_two)
      _ ≤ 16 * (L : ℝ) ^ 4 * (66 * (L : ℝ) ^ 2 * (A + A')) := by
          rw [← sub_nonneg]
          have e : 16 * (L : ℝ) ^ 4 * (66 * (L : ℝ) ^ 2 * (A + A')) -
              (16 * (L : ℝ) ^ 4 * (2 * ((L : ℝ) ^ 2 * A)) +
                2 * (8 * ((2 * L : ℕ) : ℝ) ^ 6 * (A + A'))) = 32 * ((L : ℝ) ^ 6 * A') := by
            push_cast
            ring
          rw [e]
          positivity
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have h6 : (boxN l (2 * L)).Nonempty := Finset.card_pos.mp (by
    rw [card_boxN]
    positivity)
  obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le h6 h5
  exact ⟨b y, hy⟩

end Spread

/-! ## Section 4. The noise of a unit quaternion against a mean -/

section Noise

variable {ι : Type*} {S : Finset ι} {m : ι → ℍ}

/-- The mean of the squares of the distances of unit quaternions from any quaternion. -/
theorem mean_sq_sub_eq (hS : S.Nonempty) (hm : ∀ i ∈ S, ‖m i‖ = 1) (b : ℍ) :
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖m i - b‖ ^ 2 =
      1 - 2 * inner ℝ ((S.card : ℝ)⁻¹ • ∑ i ∈ S, m i) b + ‖b‖ ^ 2 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have h1 : ∑ i ∈ S, ‖m i - b‖ ^ 2 = ∑ i ∈ S, (1 - 2 * inner ℝ (m i) b + ‖b‖ ^ 2) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [norm_sub_sq_real, hm i hi, one_pow]
  rw [h1, real_inner_smul_left, sum_inner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  field_simp

theorem norm_mean_le_one (hS : S.Nonempty) (hm : ∀ i ∈ S, ‖m i‖ = 1) :
    ‖(S.card : ℝ)⁻¹ • ∑ i ∈ S, m i‖ ≤ 1 := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **(4) `two_noise_le_mean_sq`.** Twice the noise is at most the mean of the squares of the
    distances. -/
theorem two_noise_le_mean_sq (hS : S.Nonempty) (hm : ∀ i ∈ S, ‖m i‖ = 1) {q : ℍ} (hq : ‖q‖ = 1) :
    2 * noise ((S.card : ℝ)⁻¹ • ∑ i ∈ S, m i) q ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖m i - q‖ ^ 2 := by
  have h1 := norm_mean_le_one hS hm
  rw [mean_sq_sub_eq hS hm q, hq]
  unfold noise
  linarith

/-- **(4) `mean_sq_le_noise`.** The mean of the squares of the distances from a unit quaternion is
    at most twice its noise and twice the mean of the squares of the distances from ANY
    quaternion. -/
theorem mean_sq_le_noise (hS : S.Nonempty) (hm : ∀ i ∈ S, ‖m i‖ = 1) {q : ℍ} (hq : ‖q‖ = 1)
    (b : ℍ) :
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖m i - q‖ ^ 2 ≤
      2 * noise ((S.card : ℝ)⁻¹ • ∑ i ∈ S, m i) q +
        2 * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖m i - b‖ ^ 2) := by
  have h1 := norm_mean_le_one hS hm
  rw [mean_sq_sub_eq hS hm q, mean_sq_sub_eq hS hm b, hq]
  obtain ⟨A, hA⟩ : ∃ A, A = (S.card : ℝ)⁻¹ • ∑ i ∈ S, m i := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  have h2 : 0 ≤ ‖A‖ ^ 2 - 2 * inner ℝ A b + ‖b‖ ^ 2 := by
    rw [← norm_sub_sq_real]
    exact sq_nonneg _
  have h3 : ‖A‖ ^ 2 ≤ ‖A‖ := by nlinarith [norm_nonneg A]
  unfold noise
  linarith

end Noise

/-! ## Section 5. The blocks and the cubes of a window of coarse sites -/

section Window

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- The first corner of the block of the coarse place `c`. -/
def blockCorner (L : ℕ) (c : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ ↦ L * c μ

/-- The first corner of the cube of side `3 L` about the coarse place `c`. -/
def cubeCorner (L : ℕ) (c : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ ↦ L * (c μ - 1)

omit [∀ μ, NeZero (Nf μ)] in
/-- Two places inside the torus with one site are one place. -/
theorem pt_inj {x₀ : Site4D Nf} {a b : Fin 4 → ℕ} (ha : ∀ μ, a μ < Nf μ) (hb : ∀ μ, b μ < Nf μ)
    (h : pt x₀ a = pt x₀ b) : a = b := by
  have h1 := congrArg (rel x₀) h
  rwa [rel_pt x₀ ha, rel_pt x₀ hb] at h1

/-- The sites of the block of a coarse place of the window. -/
theorem block_places (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    (c : Fin 4 → ℕ) :
    (Finset.univ.filter fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = pt y₀ c) =
      (boxN (blockCorner L c) L).image (pt (blockBase L y₀)) := by
  classical
  ext z
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, hz⟩
    refine ⟨fun μ ↦ L * c μ + (z μ).val % L, mem_boxN.mpr fun μ ↦ ?_,
      (eq_pt_of_coarseOf hNf y₀ c fun μ ↦ congrFun hz μ).symm⟩
    have h1 := Nat.mod_lt (z μ).val hL
    change L * c μ ≤ L * c μ + (z μ).val % L ∧ L * c μ + (z μ).val % L < L * c μ + L
    omega
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Finset.mem_univ _, funext fun μ ↦ ?_⟩
    have h1 : L * c μ ≤ a μ ∧ a μ < L * c μ + L := mem_boxN.mp ha μ
    have h2 : a μ / L = c μ := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [Nat.mul_comm]
        exact h1.1
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c μ)]
        exact h1.2
    rw [coarseOf_pt hL hNf, h2]
    rfl

/-- **(5) `sum_blockWeight_smul`.** The mean with the weights of a block is the mean over its
    places. -/
theorem sum_blockWeight_smul (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, c μ < Nc μ) (ν : Fin 4) (F : Site4D Nf → ℍ) :
    ∑ z, blockWeight L (pt y₀ c, ν) z • F z = ((boxN (blockCorner L c) L).card : ℝ)⁻¹ •
      ∑ a ∈ boxN (blockCorner L c) L, F (pt (blockBase L y₀) a) := by
  classical
  have h1 : ∀ z : Site4D Nf, blockWeight L ((pt y₀ c, ν) : Link4D Nc) z • F z =
      if (coarseOf L z : Site4D Nc) = pt y₀ c then ((L : ℝ) ^ 4)⁻¹ • F z else 0 := fun z ↦ by
    unfold blockWeight
    split_ifs
    · rfl
    · exact zero_smul ℝ _
  have h2 : Set.InjOn (pt (blockBase L y₀ : Site4D Nf))
      (boxN (blockCorner L c) L : Set (Fin 4 → ℕ)) := fun a ha b hb h ↦ by
    have h3 : ∀ a ∈ boxN (blockCorner L c) L, ∀ μ, a μ < Nf μ := fun a ha μ ↦ by
      have h4 : L * c μ ≤ a μ ∧ a μ < L * c μ + L := mem_boxN.mp ha μ
      have h5 := Nat.mul_le_mul_left L (Nat.succ_le_of_lt (hc μ))
      rw [Nat.mul_succ] at h5
      rw [hNf μ]
      omega
    exact pt_inj (h3 a (Finset.mem_coe.mp ha)) (h3 b (Finset.mem_coe.mp hb)) h
  rw [Finset.sum_congr rfl fun z _ ↦ h1 z, ← Finset.sum_filter, block_places hL hNf y₀ c,
    Finset.sum_image h2, ← Finset.smul_sum, card_boxN, Nat.cast_pow]

/-- **(5) `stepMean_eq`.** The mean of the framed lines of a coarse link of the window. -/
theorem stepMean_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, c μ < Nc μ) (ν : Fin 4) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    stepMean L (blockWeight L) U r (pt y₀ c, ν) = ((boxN (blockCorner L c) L).card : ℝ)⁻¹ •
      ∑ a ∈ boxN (blockCorner L c) L,
        quat (framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) a)) :=
  sum_blockWeight_smul hL hNf y₀ hc ν _

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The energy of the frames of a coarse site as a sum of squares. -/
theorem cornerEnergy_eq_sum_sq (B : Site4D Nc → Finset (Link4D Nf)) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    cornerEnergy B U r y =
      ∑ e ∈ B y, offOne quatHom (framedLink U (fun z ↦ r (y, z)) e) ^ 2 := by
  unfold cornerEnergy
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [charPlaq_one_eq, sq_offOne_quatHom]
  rfl

omit [∀ μ, NeZero (Nf μ)] in
/-- The places of the cube of a coarse place lie near it. -/
theorem nearBlock_of_mem (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c a : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (ha : a ∈ boxN (cubeCorner L c) (3 * L)) :
    NearBlock L (pt y₀ c) (pt (blockBase L y₀) a : Site4D Nf) := by
  have h1 : ∀ μ, c μ ≤ a μ / L + 1 ∧ a μ / L + 1 < c μ + 3 := fun μ ↦ by
    have h2 : L * (c μ - 1) ≤ a μ ∧ a μ < L * (c μ - 1) + 3 * L := mem_boxN.mp ha μ
    have h3 : c μ - 1 ≤ a μ / L := (Nat.le_div_iff_mul_le hL).mpr (by
      rw [Nat.mul_comm]
      exact h2.1)
    have h4 : a μ / L < c μ - 1 + 3 := (Nat.div_lt_iff_lt_mul hL).mpr (by
      rw [Nat.add_mul, Nat.mul_comm (c μ - 1)]
      exact h2.2)
    have h5 := hc μ
    omega
  refine ⟨fun μ ↦ ⟨a μ / L + 1 - c μ, by have h2 := h1 μ; omega⟩, fun μ ↦ ?_⟩
  change (coarseOf L (pt (blockBase L y₀ : Site4D Nf) a) : Site4D Nc) μ + 1 =
    (y₀ μ + ((c μ : ℕ) : ZMod (Nc μ))) + ((a μ / L + 1 - c μ : ℕ) : ZMod (Nc μ))
  rw [coarseOf_pt hL hNf, add_assoc, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (h1 μ).1,
    Nat.cast_add, Nat.cast_one]

/-- A site near a coarse place of the window is a place of its cube. -/
theorem exists_place_of_nearBlock (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) {z : Site4D Nf} (h : NearBlock L (pt y₀ c) z) :
    ∃ a ∈ boxN (cubeCorner L c) (3 * L), z = pt (blockBase L y₀) a := by
  obtain ⟨t, ht⟩ := h
  have h1 : ∀ μ, (coarseOf L z : Site4D Nc) μ =
      y₀ μ + ((c μ - 1 + (t μ : ℕ) : ℕ) : ZMod (Nc μ)) := fun μ ↦ by
    have h2 : (coarseOf L z : Site4D Nc) μ + 1 =
        (y₀ μ + ((c μ : ℕ) : ZMod (Nc μ))) + ((t μ : ℕ) : ZMod (Nc μ)) := ht μ
    have h3 : c μ + (t μ : ℕ) = c μ - 1 + (t μ : ℕ) + 1 := by
      have h4 := hc μ
      omega
    rw [add_assoc, ← Nat.cast_add, h3, Nat.cast_add _ 1, Nat.cast_one, ← add_assoc] at h2
    exact add_right_cancel h2
  refine ⟨fun μ ↦ L * (c μ - 1 + (t μ : ℕ)) + (z μ).val % L, mem_boxN.mpr fun μ ↦ ?_,
    eq_pt_of_coarseOf hNf y₀ (fun μ ↦ c μ - 1 + (t μ : ℕ)) h1⟩
  have h2 := Nat.mod_lt (z μ).val hL
  have h3 : (t μ : ℕ) ≤ 2 := Nat.le_of_lt_succ (t μ).2
  have h4 := Nat.mul_le_mul_left L h3
  change L * (c μ - 1) ≤ L * (c μ - 1 + (t μ : ℕ)) + (z μ).val % L ∧
    L * (c μ - 1 + (t μ : ℕ)) + (z μ).val % L < L * (c μ - 1) + 3 * L
  rw [Nat.mul_add]
  omega

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The places of the cube of a coarse place of the window lie inside the torus. -/
theorem cube_place_lt (hNf : ∀ μ, Nf μ = L * Nc μ) {c a : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ)
    (hc' : ∀ μ, c μ + 2 ≤ Nc μ) (ha : a ∈ boxN (cubeCorner L c) (3 * L)) (μ : Fin 4) :
    a μ < Nf μ := by
  have h1 : L * (c μ - 1) ≤ a μ ∧ a μ < L * (c μ - 1) + 3 * L := mem_boxN.mp ha μ
  have h2 := hc μ
  have h3 := Nat.mul_le_mul_left L (hc' μ)
  have h4 : L * (c μ + 2) = L * (c μ - 1) + 3 * L := by
    obtain ⟨k, hk⟩ : ∃ k, c μ = k + 1 := ⟨c μ - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  rw [hNf μ]
  omega

/-- **(5) `linkSum_le_cornerEnergy`.** The links of the cube of a coarse place of the window are
    links of the frames of its site. -/
theorem linkSum_le_cornerEnergy (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    linkSum quatHom U (blockBase L y₀) (cubeCorner L c) (3 * L) (fun z ↦ r (pt y₀ c, z)) ≤
      cornerEnergy (cubeLinks L) U r (pt y₀ c) := by
  classical
  rw [cornerEnergy_eq_sum_sq]
  unfold linkSum
  have h1 : Set.InjOn (fun p : (Fin 4 → ℕ) × Fin 4 ↦
      ((pt (blockBase L y₀) p.1, p.2) : Link4D Nf)) (boxLinks (cubeCorner L c) (3 * L)) := by
    rintro ⟨a, κ⟩ ha ⟨b, κ'⟩ hb h
    have h2 : pt (blockBase L y₀ : Site4D Nf) a = pt (blockBase L y₀) b := congrArg Prod.fst h
    have h3 : κ = κ' := congrArg Prod.snd h
    have h4 := pt_inj (cube_place_lt hNf hc hc' (mem_boxLinks.mp (Finset.mem_coe.mp ha)).1)
      (cube_place_lt hNf hc hc' (mem_boxLinks.mp (Finset.mem_coe.mp hb)).1) h2
    exact Prod.ext h4 h3
  refine le_trans (le_of_eq (Finset.sum_image (f := fun e : Link4D Nf ↦
    offOne quatHom (framedLink U (fun z ↦ r (pt y₀ c, z)) e) ^ 2) h1).symm)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun _ _ _ ↦ sq_nonneg _)
  obtain ⟨⟨a, κ⟩, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h2, h3⟩ := mem_boxLinks.mp hp
  unfold cubeLinks
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, nearBlock_of_mem hL hNf y₀ hc h2, ?_⟩
  change NearBlock L (pt y₀ c) (shiftSite4D (pt (blockBase L y₀ : Site4D Nf) a) κ)
  rw [shift_pt]
  refine nearBlock_of_mem hL hNf y₀ hc (mem_boxN.mpr fun m ↦ ?_)
  have h4 : cubeCorner L c m ≤ a m ∧ a m < cubeCorner L c m + 3 * L := mem_boxN.mp h2 m
  by_cases hm : m = κ
  · subst hm
    rw [Function.update_self]
    change a m + 1 < cubeCorner L c m + 3 * L at h3
    omega
  · rw [Function.update_of_ne hm]
    exact h4

/-- **(5) `cornerEnergy_le_box`.** The energy of the frames of a coarse site of the window by the
    links that start in its cube. -/
theorem cornerEnergy_le_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    cornerEnergy (cubeLinks L) U r (pt y₀ c) ≤ ∑ a ∈ boxN (cubeCorner L c) (3 * L), ∑ i,
      offOne quatHom (framedLink U (fun z ↦ r (pt y₀ c, z)) (pt (blockBase L y₀) a, i)) ^ 2 := by
  classical
  rw [cornerEnergy_eq_sum_sq, ← Finset.sum_product']
  obtain ⟨F, hF⟩ : ∃ F : Link4D Nf → ℝ, ∀ e, F e =
      offOne quatHom (framedLink U (fun z ↦ r (pt y₀ c, z)) e) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hF0 : ∀ e, 0 ≤ F e := fun e ↦ by
    rw [hF]
    exact sq_nonneg _
  simp only [← hF]
  have h1 : cubeLinks L (pt y₀ c) ⊆ (boxN (cubeCorner L c) (3 * L) ×ˢ Finset.univ).image
      fun p : (Fin 4 → ℕ) × Fin 4 ↦ ((pt (blockBase L y₀) p.1, p.2) : Link4D Nf) := by
    intro e he
    unfold cubeLinks at he
    obtain ⟨a, ha, h2⟩ := exists_place_of_nearBlock hL hNf y₀ hc (Finset.mem_filter.mp he).2.1
    exact Finset.mem_image.mpr ⟨(a, e.2), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩,
      Prod.ext h2.symm rfl⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg h1 fun e _ _ ↦ hF0 e).trans
    (Finset.sum_image_le_of_nonneg fun e _ ↦ hF0 e)

end Window

/-! ## Section 6. Frames from one place of the cube -/

section CombFrames

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

theorem offOne_conj_le (hρ : ∀ g, TwoSided (ρ g)) (g x : G) :
    offOne ρ (g⁻¹ * x * g) ≤ offOne ρ x := by
  have h := norm_sub_mul_mul_le hρ g⁻¹ g x 1
  rw [mul_one, inv_mul_cancel, map_one] at h
  exact h

/-- **(6) `combFrame`.** The frames that the comb paths from the place `q` give, with the element
    `g` at `q`. -/
def combFrame (U : Link4D N → G) (x₀ : Site4D N) (q : Fin 4 → ℕ) (g : G) (z : Site4D N) : G :=
  (comb U x₀ q (rel x₀ z) 4)⁻¹ * g

theorem combFrame_pt (U : Link4D N → G) (x₀ : Site4D N) (q : Fin 4 → ℕ) (g : G) {a : Fin 4 → ℕ}
    (ha : ∀ μ, a μ < N μ) : combFrame U x₀ q g (pt x₀ a) = (comb U x₀ q a 4)⁻¹ * g := by
  unfold combFrame
  rw [rel_pt x₀ ha]

theorem update_succ_lt {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < N μ) {i : Fin 4} (hi : a i + 1 < N i)
    (μ : Fin 4) : Function.update a i (a i + 1) μ < N μ := by
  by_cases h : μ = i
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact ha μ

theorem offOne_framedLink_combFrame_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G)
    (x₀ : Site4D N) (q : Fin 4 → ℕ) (g : G) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < N μ) {i : Fin 4}
    (hi : a i + 1 < N i) :
    offOne ρ (framedLink U (combFrame U x₀ q g) (pt x₀ a, i)) ≤
      offOne ρ (comb U x₀ q a 4 * U (pt x₀ a, i) *
        (comb U x₀ q (Function.update a i (a i + 1)) 4)⁻¹) := by
  have e : framedLink U (combFrame U x₀ q g) (pt x₀ a, i) =
      g⁻¹ * (comb U x₀ q a 4 * U (pt x₀ a, i) *
        (comb U x₀ q (Function.update a i (a i + 1)) 4)⁻¹) * g := by
    change (combFrame U x₀ q g (pt x₀ a))⁻¹ * U (pt x₀ a, i) *
      combFrame U x₀ q g (shiftSite4D (pt x₀ a) i) = _
    rw [shift_pt, combFrame_pt U x₀ q g ha, combFrame_pt U x₀ q g (update_succ_lt ha hi)]
    group
  rw [e]
  exact offOne_conj_le hρ g _

/-- Over all starts of a cube the planes with their factors use every plaquette `n ^ 4` times. -/
theorem sum_starSum_le (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ)
    (K : Finset (Fin 4)) :
    ∑ q ∈ boxN l n, (n : ℝ) ^ K.card * starSum ρ U x₀ l n q K ≤
      (n : ℝ) ^ 4 * ∑ p ∈ boxN l n, ∑ κ, ∑ i, cell ρ U (pt x₀ p) κ i ^ 2 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ℕ) → ℝ, ∀ p, g p = ∑ κ, ∑ i, cell ρ U (pt x₀ p) κ i ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∀ p, 0 ≤ g p := fun p ↦ by
    rw [hg]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := sum_fibres_le (S := (boxN l n ×ˢ boxN l n).filter fun a ↦ ∀ m ∈ K, a.2 m = a.1 m)
    (t := boxN l n) (φ := fun a ↦ a.2) (π := fun a ↦ a.1) (l := l) (n := n) (Kᶜ)
    (fun a ha ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2)
    (fun a ha ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1)
    (fun a ha m hm ↦ ((Finset.mem_filter.mp ha).2 m (by
      by_contra hc
      exact hm (Finset.mem_compl.mpr hc))).symm)
    (fun a _ a' _ h h' ↦ Prod.ext h' h) (g := g) fun p _ ↦ hg0 p
  rw [Finset.sum_filter, Finset.sum_product] at h1
  have h2 : ∀ q, starSum ρ U x₀ l n q K =
      ∑ p ∈ boxN l n, if ∀ m ∈ K, p m = q m then g p else 0 := fun q ↦ by
    unfold starSum
    simp only [← hg]
    exact Finset.sum_filter _ _
  have h3 := Finset.card_add_card_compl K
  rw [Fintype.card_fin] at h3
  simp only [h2, ← hg]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← pow_add, h3]

end CombFrames

/-! ## Section 7. The old pair of a field and its frames -/

section Step

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

theorem mul_eq_pred_add (L : ℕ) {k : ℕ} (hk : 1 ≤ k) : L * k = L * (k - 1) + L := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ]

/-- The links of a part of the cube of a coarse place of the window. -/
theorem linkSum_part_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) {l : Fin 4 → ℕ} {n : ℕ}
    (h : ∀ m, L * (c m - 1) ≤ l m) (h' : ∀ m, l m + n ≤ L * (c m - 1) + 3 * L) :
    linkSum quatHom U (blockBase L y₀) l n (fun z ↦ r (pt y₀ c, z)) ≤
      cornerEnergy (cubeLinks L) U r (pt y₀ c) :=
  (linkSum_mono quatHom U _ (l' := cubeCorner L c) (n' := 3 * L) _ h h').trans
    (linkSum_le_cornerEnergy hL hNf y₀ hc hc' U r)

/-- **(7) `su2_line_spread_le`.** THE LINES OF A COARSE LINK AGAINST ITS VALUE. For every fine
    field, all frames and every unit quaternion `q` the mean over the block of the squares of the
    distances of the framed lines from `q` is at most twice the noise of `q` and `132 / L ^ 2` times
    the energies of the frames of the two ends. -/
theorem su2_line_spread_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 3 ≤ Nc μ) (ν : Fin 4)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) {q : ℍ} (hq : ‖q‖ = 1) :
    ((boxN (blockCorner L c) L).card : ℝ)⁻¹ * ∑ a ∈ boxN (blockCorner L c) L,
        ‖quat (framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) a)) - q‖ ^ 2 ≤
      2 * noise (stepMean L (blockWeight L) U r (pt y₀ c, ν)) q +
        132 / (L : ℝ) ^ 2 * (cornerEnergy (cubeLinks L) U r (pt y₀ c) +
          cornerEnergy (cubeLinks L) U r (shiftSite4D (pt y₀ c) ν)) := by
  obtain ⟨g, hg⟩ := exists_value_near_lines twoSided_quatHom U (fun z ↦ r (pt y₀ c, z))
    (fun z ↦ r (shiftSite4D (pt y₀ c) ν, z)) (blockBase L y₀) ν (blockCorner L c) hL
  have h1 : (boxN (blockCorner L c) L).Nonempty := Finset.card_pos.mp (by
    rw [card_boxN]
    positivity)
  have h2 := mean_sq_le_noise h1
    (m := fun a ↦ quat (framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) a)))
    (fun a _ ↦ norm_quat _) hq (quat g)
  rw [← stepMean_eq hL hNf y₀ (fun μ ↦ by have h := hc' μ; omega) ν U r] at h2
  refine h2.trans (add_le_add le_rfl ?_)
  have h3 : linkSum quatHom U (blockBase L y₀) (blockCorner L c) (2 * L)
      (fun z ↦ r (pt y₀ c, z)) ≤ cornerEnergy (cubeLinks L) U r (pt y₀ c) := by
    refine linkSum_part_le hL hNf y₀ hc (fun μ ↦ by have h := hc' μ; omega) U r (fun m ↦ ?_)
      fun m ↦ ?_
    · exact Nat.mul_le_mul_left L (Nat.sub_le (c m) 1)
    · change L * c m + 2 * L ≤ L * (c m - 1) + 3 * L
      rw [mul_eq_pred_add L (hc m)]
      omega
  have h4 : linkSum quatHom U (blockBase L y₀) (blockCorner L c) (2 * L)
      (fun z ↦ r (shiftSite4D (pt y₀ c) ν, z)) ≤
      cornerEnergy (cubeLinks L) U r (shiftSite4D (pt y₀ c) ν) := by
    rw [shift_pt]
    refine linkSum_part_le hL hNf y₀ (c := Function.update c ν (c ν + 1)) (fun μ ↦ ?_)
      (fun μ ↦ ?_) U r (fun m ↦ ?_) fun m ↦ ?_
    · by_cases hm : μ = ν
      · subst hm
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hm]
        exact hc μ
    · have h := hc' μ
      by_cases hm : μ = ν
      · subst hm
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hm]
        omega
    · change L * (Function.update c ν (c ν + 1) m - 1) ≤ L * c m
      refine Nat.mul_le_mul_left L ?_
      by_cases hm : m = ν
      · subst hm
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hm]
        omega
    · change L * c m + 2 * L ≤ L * (Function.update c ν (c ν + 1) m - 1) + 3 * L
      by_cases hm : m = ν
      · subst hm
        rw [Function.update_self, Nat.add_sub_cancel]
        omega
      · rw [Function.update_of_ne hm, mul_eq_pred_add L (hc m)]
        omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h5 : ∑ a ∈ boxN (blockCorner L c) L,
      ‖quat (framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) a)) - quat g‖ ^ 2 ≤
      66 * (L : ℝ) ^ 2 * (cornerEnergy (cubeLinks L) U r (pt y₀ c) +
        cornerEnergy (cubeLinks L) U r (shiftSite4D (pt y₀ c) ν)) :=
    hg.trans (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity))
  rw [card_boxN, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
    (inv_nonneg.mpr (by positivity))) zero_le_two).trans (le_of_eq ?_)
  field_simp
  ring

/-- **(7) `su2_comb_frames_le`.** ANY FRAMES OF A COARSE SITE AGAINST THE COMB PATHS OF ITS BLOCK,
    in the mean over the start of the paths. -/
theorem su2_comb_frames_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    ∑ q ∈ boxN (blockCorner L c) L, ∑ a ∈ boxN (blockCorner L c) L,
        offOne quatHom ((r (pt y₀ c, pt (blockBase L y₀) q))⁻¹ *
          comb U (blockBase L y₀) q a 4 * r (pt y₀ c, pt (blockBase L y₀) a)) ^ 2 ≤
      4 * (L : ℝ) ^ 6 * cornerEnergy (cubeLinks L) U r (pt y₀ c) := by
  refine (sum_sq_framed_combs_le twoSided_quatHom U (fun z ↦ r (pt y₀ c, z)) (blockBase L y₀)
    (blockCorner L c) L).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine linkSum_part_le hL hNf y₀ hc hc' U r (fun m ↦ ?_) fun m ↦ ?_
  · exact Nat.mul_le_mul_left L (Nat.sub_le (c m) 1)
  · change L * c m + L ≤ L * (c m - 1) + 3 * L
    rw [mul_eq_pred_add L (hc m)]
    omega

/-- **(7) `su2_comb_corner_le`.** THE ENERGY OF THE FRAMES FROM ONE PLACE. Frames of a coarse site
    of the window that come from the comb paths from a place `q` of its cube have at most `27 L ^ 2`
    times the sum over the axes `κ` of the squares of the plaquettes of the cube on the planes
    through `q` along the axes after `κ`, times `3 L` for each of these axes. -/
theorem su2_comb_corner_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 3 ≤ Nc μ) (U : Link4D Nf → SU2Group)
    {q : Fin 4 → ℕ} (hq : q ∈ boxN (cubeCorner L c) (3 * L)) (g : SU2Group)
    {r : Site4D Nc × Site4D Nf → SU2Group}
    (hr : ∀ z, r (pt y₀ c, z) = combFrame U (blockBase L y₀) q g z) :
    cornerEnergy (cubeLinks L) U r (pt y₀ c) ≤
      27 * (L : ℝ) ^ 2 * ∑ κ, ((3 * L : ℕ) : ℝ) ^ (above κ).card *
        starSum quatHom U (blockBase L y₀) (cubeCorner L c) (3 * L) q (above κ) := by
  have h1 : (fun z ↦ r (pt y₀ c, z)) = combFrame U (blockBase L y₀) q g := funext hr
  have h2 := cornerEnergy_le_box hL hNf y₀ hc U r
  rw [h1] at h2
  refine h2.trans ?_
  have h3 : ∀ a ∈ boxN (cubeCorner L c) (3 * L), ∀ μ, a μ + 1 < Nf μ := fun a ha μ ↦ by
    have h4 : L * (c μ - 1) ≤ a μ ∧ a μ < L * (c μ - 1) + 3 * L := mem_boxN.mp ha μ
    have h5 := Nat.mul_le_mul_left L (hc' μ)
    have h6 : L * (c μ + 3) = L * (c μ - 1) + 4 * L := by
      rw [Nat.mul_add, mul_eq_pred_add L (hc μ)]
      ring
    rw [hNf μ]
    omega
  refine (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
    (offOne_nonneg quatHom _) (offOne_framedLink_combFrame_le twoSided_quatHom U
      (blockBase L y₀) q g (fun μ ↦ (Nat.lt_succ_self _).trans (h3 a ha μ)) (h3 a ha i)) 2).trans ?_
  refine (sum_sq_loops_from_le twoSided_quatHom U (blockBase L y₀) hq).trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

/-- **(7) `su2_exists_corner_le`.** Every field has frames of a coarse site of the window with an
    energy of at most `108 L ^ 2` times the sum of the squares of the plaquettes of its cube, each
    plane counted in both orders. -/
theorem su2_exists_corner_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 3 ≤ Nc μ) (U : Link4D Nf → SU2Group) :
    ∃ r : Site4D Nc × Site4D Nf → SU2Group, cornerEnergy (cubeLinks L) U r (pt y₀ c) ≤
      108 * (L : ℝ) ^ 2 * ∑ a ∈ boxN (cubeCorner L c) (3 * L), ∑ κ, ∑ i,
        cell quatHom U (pt (blockBase L y₀) a) κ i ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ a ∈ boxN (cubeCorner L c) (3 * L), ∑ κ, ∑ i,
      cell quatHom U (pt (blockBase L y₀) a) κ i ^ 2 := ⟨_, rfl⟩
  have h1 : ∑ q ∈ boxN (cubeCorner L c) (3 * L), ∑ κ, ((3 * L : ℕ) : ℝ) ^ (above κ).card *
      starSum quatHom U (blockBase L y₀) (cubeCorner L c) (3 * L) q (above κ) ≤
      ∑ _q ∈ boxN (cubeCorner L c) (3 * L), 4 * E := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun κ _ ↦
      sum_starSum_le quatHom U (blockBase L y₀) (cubeCorner L c) (3 * L) (above κ)).trans ?_
    rw [← hE, Finset.sum_const, Finset.sum_const, card_boxN, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    refine le_of_eq ?_
    push_cast
    ring
  have h2 : (boxN (cubeCorner L c) (3 * L)).Nonempty := Finset.card_pos.mp (by
    rw [card_boxN]
    positivity)
  obtain ⟨q, hq, h3⟩ := Finset.exists_le_of_sum_le h2 h1
  refine ⟨fun x ↦ combFrame U (blockBase L y₀) q 1 x.2, ?_⟩
  refine (su2_comb_corner_le hL hNf y₀ hc hc' U hq 1 fun _ ↦ rfl).trans ?_
  rw [← hE]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  ring

end Step

end

end Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
