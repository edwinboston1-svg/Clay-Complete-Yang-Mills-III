/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DoublingLawWithTheBarOneTenthForEveryWeightWithAFeatureKernel4D

/-!
# Where a box is cold the crossing number goes to one
(`Aperanton.CrossingNumberOfABoxGoesToOneWhereABoxIsCold4D`)

Namespace `Aperanton.CrossingNumberOfAColdBox4D`.

The crossing number of a box (`crossingNumber`, root 2459) is the product of the totals of the
fifteen crossings of two copies of the box, measured against the fourteenth power of the total of
the box times the total of the box doubled in every direction. For whatever meets nothing it is
`1` (`law_of_the_fifteen`), and for a total that carries the power `1/2` of the size of the box, as
light's does, it is `2 ^ (11/2)` (`light_among_the_fifteen`). Here it is bounded by the comparison
of a box.

## What it proves

1. THE SAME WAYS HOME (`wcr_congr`, `wbox_congr`, `wcr_one_wall`). For every weight with a feature
   kernel the total of two crossed copies of a box, and the total of a box, do not know the order
   of the axes; two copies that are crossed through one wall alone are the box with that side
   doubled.
2. WHAT ONE MORE CROSSED WALL COSTS (`turn_axis`). Two copies of a box that are crossed along `f`,
   with `f` not empty and with the wall `i` not crossed: read with the axis `i` as time they are
   the box over the crossed slice, closed straight; crossed through the wall `i` too they are the
   same box closed with the change of the copy. So one more crossed wall does not raise the
   total, and twice the total of the copies with the side `i` doubled is at most the square of the
   total before plus the square of the total after.
3. THREE LENGTHS OF ONE BOX (`wbox_double_le`, `wbox_three_lengths`). Along every axis the total at
   twice the length is at most the square of the total, and its cube is at most the square of the
   total times the total at four times the length.
4. THE CROSSING NUMBER OF ANY BOX, FROM ONE NUMBER (`crossing_number_bounds`). With
   `r = Z(2Λ) / Z(Λ) ^ 16`, which lies in `(0, 1]`: `1 - 40 (1 - r) ≤ III(Λ) ≤ 1 / r`, for every
   box, of whatever sides, and every weight with a feature kernel. The forty is the sum over the
   fifteen crossings of `2 ^ (a - 1)`, `a` the number of the crossed walls.
5. THAT NUMBER FROM THE COMPARISON OF HALF THE BOX (`log_dbl_ge`, `ratio_ge_of_halves`). If for each
   of the four axes twice the logarithm of the total of the box `Λ` with that side halved is at
   most `A` more than the logarithm of the total of `Λ`, then `r ≥ exp (-65 A)`.
6. THE CUBE (`crossing_number_of_cube`): `|III - 1| ≤ 2600 A` for the cube of the side `2 n`, with
   `A` the comparison of the box of the side `n`, as soon as `A ≤ 1 / 130`.
7. WHERE A BOX IS COLD (`crossing_number_goes_to_one`). For every compact Hausdorff group with a
   countable base, every continuous unitary representation, every setting `β ≥ 0` and every side
   `N`: if the comparison of the box of the side `N` is at most `1/10`, the crossing number of the
   cube of the side `2 ^ k N` goes to `1` as `k` grows, uniformly in the degree of the cut-off from
   one degree on. With `k` doublings the distance to `1` is at most `274 (247/250) ^ (2 ^ k)` for
   the cube of the side `2 ^ (k+1) N` (`crossing_number_after_doublings`).
8. THE SIGN OF A WORLD WITH NO COLD BOX (`no_cold_box_of_crossing_number`). If the crossing numbers
   of the cubes `2 ^ k N` stay away from `1` along the doublings, at arbitrarily high degrees of the
   cut-off, the comparison of the box of the side `N` is above `1/10`.

## The constants at the values their hypotheses force

`40 = (3 ^ 4 - 1) / 2` and `65 = 3 ^ 4 - 2 ^ 4`; `40 · 65 = 2600`. At the comparison `1/130` the
bound of 6 reads `20`, at `10⁻⁵` it reads `0.026`: the comparison squares at every doubling, so the
bound falls under every power of the side within a few doublings below the bar. The upper bound of 4
is `1 / r`, of the order of `65 A`; the lower one carries the factor `40`.

## The controls

For the constant weight `1` every total is `1`, so `r = 1` and 4 gives `III = 1`. The sum of the
losses over the fifteen crossings, `4 + 12 + 16 + 8 = 40` for one, two, three and four crossed
walls, is counted by the kernel (`sum_walls`). The number `2 ^ (11/2)` of light asks `1 / r` to be
above `45` by 4: a box with that number has `r` below `1/45` and, by 5, a half with a comparison
above `(log 45) / 65`, which is `0.058`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.CrossingNumberOfAColdBox4D

open Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D Aperanton.SliceTransfer4D
  Aperanton.FeatDoubling4D

noncomputable section

/-! ## Boxes, crossed copies, and their ways home -/

section Ways

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the total of a straight box, for a weight with a feature kernel -/
def wbox (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  wtotal w (fun μ (x : Site4D N) => shiftSite4D x μ)

/-- the total of two copies of a box, crossed along `f`, for a weight with a feature kernel -/
def wcr (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (f : Fin 4 → ZMod 2) : ℝ :=
  wtotal w (crossed N f)

lemma wbox_pos (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : 0 < wbox w N :=
  lt_of_lt_of_le zero_lt_one (one_le_wtotal w _)

lemma wcr_pos (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (f : Fin 4 → ZMod 2) :
    0 < wcr w N f :=
  lt_of_lt_of_le zero_lt_one (one_le_wtotal w _)

/-- the place of a box that is reached by the walk `d` -/
def reachBox (N : Fin 4 → ℕ) (d : Fin 4 → ℤ) : Site4D N := fun μ => ((d μ : ℤ) : ZMod (N μ))

lemma reachBox_surjective (N : Fin 4 → ℕ) : Function.Surjective (reachBox N) := by
  intro x
  have hx : ∀ μ, ∃ c : ℤ, ((c : ℤ) : ZMod (N μ)) = x μ := fun μ => ZMod.intCast_surjective (x μ)
  choose c hc using hx
  exact ⟨c, funext hc⟩

lemma reachBox_step (N : Fin 4 → ℕ) (μ : Fin 4) (d : Fin 4 → ℤ) :
    reachBox N (d + Pi.single μ 1) = shiftSite4D (reachBox N d) μ := by
  funext κ
  simp only [reachBox, shiftSite4D]
  by_cases hκ : κ = μ
  · subst hκ; rw [Function.update_self]; simp
  · rw [Function.update_of_ne hκ]
    change ((d κ + (Pi.single μ 1 : Fin 4 → ℤ) κ : ℤ) : ZMod (N κ)) = ((d κ : ℤ) : ZMod (N κ))
    rw [Pi.single_eq_of_ne hκ, add_zero]

lemma reachBox_eq_iff (N : Fin 4 → ℕ) (d d' : Fin 4 → ℤ) :
    reachBox N d = reachBox N d' ↔ ∀ μ, (N μ : ℤ) ∣ d μ - d' μ := by
  constructor
  · intro h μ
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h μ)
    rw [← neg_sub]; exact (dvd_neg).mpr h2
  · intro h
    funext μ
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_
    rw [← neg_sub]; exact (dvd_neg).mpr (h μ)

omit [SecondCountableTopology G] in
/-- The total of a box does not know the order of its axes. -/
theorem wbox_congr (w : FeatWeight G) {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (N' μ)] (σ : Equiv.Perm (Fin 4)) (hN : ∀ μ, N' (σ μ) = N μ) :
    wbox w N = wbox w N' := by
  refine wtotal_eq_of_reach w _ _ (reachBox N) (reachBox N') (reachBox_surjective N)
    (reachBox_surjective N') (reachBox_step N) (reachBox_step N') σ fun d d' => ?_
  rw [reachBox_eq_iff, reachBox_eq_iff]
  constructor
  · intro h μ
    have h1 := h (σ.symm μ)
    rw [← hN, Equiv.apply_symm_apply] at h1
    exact h1
  · intro h μ
    have h1 := h (σ μ)
    rw [hN] at h1
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h1

omit [SecondCountableTopology G] in
/-- The total of two crossed copies of a box does not know the order of the axes. -/
theorem wcr_congr (w : FeatWeight G) {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (N' μ)] {f f' : Fin 4 → ZMod 2} (σ : Equiv.Perm (Fin 4))
    (hN : ∀ μ, N' (σ μ) = N μ) (hf : ∀ μ, f' (σ μ) = f μ) (h0 : f ≠ 0) :
    wcr w N f = wcr w N' f' := by
  have h0' : f' ≠ 0 := by
    rintro rfl
    exact h0 (funext fun μ => (hf μ).symm)
  refine wtotal_eq_of_reach w _ _ (reachCrossed N f) (reachCrossed N' f')
    (reachCrossed_surjective N f h0) (reachCrossed_surjective N' f' h0')
    (fun μ d => reachCrossed_step N f μ d) (fun μ d => reachCrossed_step N' f' μ d) σ
    fun d d' => ?_
  rw [reachCrossed_eq_iff, reachCrossed_eq_iff]
  constructor
  · rintro ⟨q, hq, hs⟩
    refine ⟨q ∘ σ.symm, fun μ => ?_, ?_⟩
    · have h1 := hq (σ.symm μ)
      rw [← hN, Equiv.apply_symm_apply] at h1
      exact h1
    · rw [← hs, ← Equiv.sum_comp σ (fun μ => f' μ * (((q ∘ σ.symm) μ : ℤ) : ZMod 2))]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply, hf]
  · rintro ⟨q, hq, hs⟩
    refine ⟨q ∘ σ, fun μ => ?_, ?_⟩
    · have h1 := hq (σ μ)
      rw [hN] at h1
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h1
    · rw [← hs, ← Equiv.sum_comp σ (fun μ => f' μ * ((q μ : ℤ) : ZMod 2))]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [Function.comp_apply, hf]

omit [SecondCountableTopology G] in
/-- Two copies that are crossed through one wall alone are the box with that side doubled. -/
theorem wcr_one_wall (w : FeatWeight G) {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (N' μ)] (ν : Fin 4) (h1 : N' ν = 2 * N ν) (h2 : ∀ μ, μ ≠ ν → N' μ = N μ) :
    wcr w N (Pi.single ν 1) = wbox w N' := by
  have hf : (Pi.single ν 1 : Fin 4 → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h ν
    simp at this
  have hs : ∀ q : Fin 4 → ℤ, ∑ μ, (Pi.single ν 1 : Fin 4 → ZMod 2) μ * ((q μ : ℤ) : ZMod 2)
      = ((q ν : ℤ) : ZMod 2) := by
    intro q
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ; simp [hμ]
    · intro h; exact absurd (Finset.mem_univ ν) h
  refine wtotal_eq_of_reach w _ _ (reachCrossed N _) (reachBox N')
    (reachCrossed_surjective N _ hf) (reachBox_surjective N')
    (fun μ d => reachCrossed_step N _ μ d) (reachBox_step N') (Equiv.refl _) fun d d' => ?_
  rw [reachCrossed_eq_iff, reachBox_eq_iff]
  simp_rw [hs]
  constructor
  · rintro ⟨q, hq, h0⟩ μ
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q ν) 2).mp h0
    simp only [Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply]
    by_cases hμ : μ = ν
    · subst hμ
      rw [hq μ, h1]
      push_cast at hc ⊢
      exact ⟨c, by rw [hc]; ring⟩
    · rw [hq μ, h2 μ hμ]
      exact ⟨q μ, rfl⟩
  · intro h
    have h3 : ∀ μ, ∃ c : ℤ, d μ - d' μ = N' μ * c := fun μ => h μ
    choose c hc using h3
    refine ⟨fun μ => if μ = ν then 2 * c μ else c μ, fun μ => ?_, ?_⟩
    · by_cases hμ : μ = ν
      · subst hμ
        have h5 := hc μ
        rw [h1] at h5
        push_cast at h5
        simp only [ite_true]
        linear_combination h5
      · have h5 := hc μ
        rw [h2 μ hμ] at h5
        simp only [hμ, ite_false]
        exact h5
    · simp only [ite_true]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨c ν, by norm_num⟩

end Ways

/-! ## Two crossed copies of a box as a box over two crossed copies of its slice -/

section Slice

/-- two copies of a slice, crossed along `g` -/
def crossed3 (M : Fin 3 → ℕ) (g : Fin 3 → ZMod 2) (a : Fin 3) (z : Site3D M × ZMod 2) :
    Site3D M × ZMod 2 :=
  (shiftSite3D z.1 a, if z.1 a + 1 = 0 then z.2 + g a else z.2)

lemma crossed3_comm (M : Fin 3 → ℕ) (g : Fin 3 → ZMod 2) (a b : Fin 3)
    (z : Site3D M × ZMod 2) :
    crossed3 M g a (crossed3 M g b z) = crossed3 M g b (crossed3 M g a z) := by
  by_cases h : a = b
  · subst h; rfl
  have h1 : shiftSite3D z.1 b a = z.1 a := Function.update_of_ne h _ _
  have h2 : shiftSite3D z.1 a b = z.1 b := Function.update_of_ne (Ne.symm h) _ _
  refine Prod.ext (shiftSite3D_comm z.1 (Ne.symm h)) ?_
  simp only [crossed3, h1, h2]
  split_ifs <;> ring

/-- the change of the copy -/
def otherCopy (M : Fin 3 → ℕ) : Site3D M × ZMod 2 ≃ Site3D M × ZMod 2 :=
  (Equiv.refl _).prodCongr (Equiv.addRight 1)

lemma otherCopy_apply (M : Fin 3 → ℕ) (z : Site3D M × ZMod 2) :
    otherCopy M z = (z.1, z.2 + 1) := rfl

lemma otherCopy_crossed3 (M : Fin 3 → ℕ) (g : Fin 3 → ZMod 2) (a : Fin 3)
    (z : Site3D M × ZMod 2) :
    otherCopy M (crossed3 M g a z) = crossed3 M g a (otherCopy M z) := by
  refine Prod.ext rfl ?_
  change (if z.1 a + 1 = 0 then z.2 + g a else z.2) + 1 =
    if z.1 a + 1 = 0 then z.2 + 1 + g a else z.2 + 1
  by_cases h : z.1 a + 1 = 0
  · rw [ite_eq_left h, ite_eq_left h, add_right_comm]
  · rw [ite_eq_right h, ite_eq_right h]

lemma otherCopy_twice (M : Fin 3 → ℕ) :
    (otherCopy M).trans (otherCopy M) = Equiv.refl (Site3D M × ZMod 2) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  refine Equiv.ext fun z => Prod.ext rfl ?_
  change z.2 + 1 + 1 = z.2
  rw [add_assoc, h11, add_zero]

/-- the places of two copies of a box, as times and places of two copies of its slice -/
def crossSplit (L : ℕ) (M : Fin 3 → ℕ) :
    Site4D (cons4 L M) × ZMod 2 ≃ ZMod L × (Site3D M × ZMod 2) where
  toFun z := (z.1 0, (fun a => z.1 a.succ, z.2))
  invFun p := (consSite4D p.1 p.2.1, p.2.2)
  left_inv z := Prod.ext (consSite4D_self_tail z.1) rfl
  right_inv _ := rfl

lemma crossed_time (L : ℕ) (M : Fin 3 → ℕ) (f : Fin 4 → ZMod 2) (t : ZMod L) (y : Site3D M)
    (c : ZMod 2) :
    crossed (cons4 L M) f 0 (consSite4D t y, c)
      = (consSite4D (t + 1) y, if t + 1 = 0 then c + f 0 else c) :=
  Prod.ext (shiftSite4D_cons_zero t y) rfl

lemma crossed_space (L : ℕ) (M : Fin 3 → ℕ) (f : Fin 4 → ZMod 2) (a : Fin 3) (t : ZMod L)
    (y : Site3D M) (c : ZMod 2) :
    crossed (cons4 L M) f a.succ (consSite4D t y, c)
      = (consSite4D t (shiftSite3D y a), if y a + 1 = 0 then c + f a.succ else c) :=
  Prod.ext (shiftSite4D_cons_succ t y a) rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
/-- Two copies that are not crossed in time are the box over the crossed slice. -/
lemma wcr_straight (w : FeatWeight G) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    {f : Fin 4 → ZMod 2} {g : Fin 3 → ZMod 2} (h0 : f 0 = 0) (hg : ∀ a : Fin 3, f a.succ = g a) :
    wcr w (cons4 L M) f
      = wtotal w (boxMv L (crossed3 M g) (Equiv.refl (Site3D M × ZMod 2))) := by
  refine wtotal_relabel w _ _ (crossSplit L M) (Equiv.refl _) fun μ z => ?_
  obtain ⟨x, c⟩ := z
  obtain ⟨t, y, rfl⟩ : ∃ t y, x = consSite4D t y :=
    ⟨x 0, Fin.tail x, (consSite4D_self_tail x).symm⟩
  refine Fin.cases ?_ (fun a => ?_) μ
  · rw [crossed_time, h0]
    change (t + 1, (y, if t + 1 = 0 then c + 0 else c))
      = (t + 1, if t + 1 = 0 then (y, c) else (y, c))
    by_cases h : t + 1 = 0 <;> simp [h]
  · rw [crossed_space, hg]
    exact (boxMv_succ L (crossed3 M g) (Equiv.refl (Site3D M × ZMod 2)) a t (y, c)).symm

omit [SecondCountableTopology G] in
/-- Two copies that are crossed in time are the box over the crossed slice, closed with the change
of the copy. -/
lemma wcr_turned (w : FeatWeight G) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    {f : Fin 4 → ZMod 2} {g : Fin 3 → ZMod 2} (h0 : f 0 = 1) (hg : ∀ a : Fin 3, f a.succ = g a) :
    wcr w (cons4 L M) f = wtotal w (boxMv L (crossed3 M g) (otherCopy M)) := by
  refine wtotal_relabel w _ _ (crossSplit L M) (Equiv.refl _) fun μ z => ?_
  obtain ⟨x, c⟩ := z
  obtain ⟨t, y, rfl⟩ : ∃ t y, x = consSite4D t y :=
    ⟨x 0, Fin.tail x, (consSite4D_self_tail x).symm⟩
  refine Fin.cases ?_ (fun a => ?_) μ
  · rw [crossed_time, h0]
    change (t + 1, (y, if t + 1 = 0 then c + 1 else c))
      = (t + 1, if t + 1 = 0 then (y, c + 1) else (y, c))
    by_cases h : t + 1 = 0 <;> simp [h]
  · rw [crossed_space, hg]
    exact (boxMv_succ L (crossed3 M g) (otherCopy M) a t (y, c)).symm

/-- **WHAT ONE MORE CROSSED WALL COSTS, READ IN TIME.** -/
theorem turn_time (w : FeatWeight G) (L : ℕ) [NeZero L] [NeZero (2 * L)] (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] {f0 f1 : Fin 4 → ZMod 2} (h0 : f0 0 = 0) (h1 : f1 0 = 1)
    (hs : ∀ a : Fin 3, f1 a.succ = f0 a.succ) :
    wcr w (cons4 L M) f1 ≤ wcr w (cons4 L M) f0 ∧
      2 * wcr w (cons4 (2 * L) M) f0
        ≤ wcr w (cons4 L M) f0 ^ 2 + wcr w (cons4 L M) f1 ^ 2 := by
  rw [wcr_straight w L M (g := fun a => f0 a.succ) h0 fun _ => rfl,
    wcr_straight w (2 * L) M (g := fun a => f0 a.succ) h0 fun _ => rfl,
    wcr_turned w L M (g := fun a => f0 a.succ) h1 hs]
  exact turn_costs w (crossed3 M fun a => f0 a.succ) (crossed3_comm M _) (otherCopy M)
    (otherCopy_crossed3 M _) (otherCopy_twice M) L

/-- **WHAT ONE MORE CROSSED WALL COSTS.** Two copies of the box `N` crossed along `f0`, which is not
empty and does not cross the wall `i`; `f1` crosses the wall `i` too, and `N2` is the box with the
side `i` doubled. One more crossed wall does not raise the total, and twice the total over `N2` is
at most the sum of the squares of the two totals over `N`. -/
theorem turn_axis (w : FeatWeight G) {N N2 : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (N2 μ)] {f0 f1 : Fin 4 → ZMod 2} (i : Fin 4) (hN : N2 i = 2 * N i)
    (hN' : ∀ μ, μ ≠ i → N2 μ = N μ) (h0 : f0 i = 0) (hne : f0 ≠ 0) (h1 : f1 i = 1)
    (h1' : ∀ μ, μ ≠ i → f1 μ = f0 μ) :
    wcr w N f1 ≤ wcr w N f0 ∧ 2 * wcr w N2 f0 ≤ wcr w N f0 ^ 2 + wcr w N f1 ^ 2 := by
  have hne1 : f1 ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : ZMod 2) ≠ 1) h1
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hσσ : ∀ μ, σ (σ μ) = μ := fun μ => Equiv.swap_apply_self 0 i μ
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hσi : σ i = 0 := Equiv.swap_apply_right 0 i
  have hσs : ∀ a : Fin 3, σ a.succ ≠ i := fun a h => by
    have h2 := congrArg σ h
    rw [hσσ, hσi] at h2
    exact Fin.succ_ne_zero a h2
  have hL2 : NeZero (2 * N i) := ⟨mul_ne_zero two_ne_zero (NeZero.ne (N i))⟩
  let M : Fin 3 → ℕ := fun a => N (σ a.succ)
  have hM : ∀ a, NeZero (M a) := fun a => inferInstanceAs (NeZero (N (σ a.succ)))
  let g0 : Fin 4 → ZMod 2 := fun ν => f0 (σ ν)
  let g1 : Fin 4 → ZMod 2 := fun ν => f1 (σ ν)
  have c1 : ∀ ν, cons4 (N i) M ν = N (σ ν) := fun ν => by
    refine Fin.cases ?_ (fun a => ?_) ν
    · exact (congrArg N hσ0).symm
    · rfl
  have c2 : ∀ ν, cons4 (2 * N i) M ν = N2 (σ ν) := fun ν => by
    refine Fin.cases ?_ (fun a => ?_) ν
    · exact hN.symm.trans (congrArg N2 hσ0).symm
    · exact (hN' _ (hσs a)).symm
  have e0 : wcr w N f0 = wcr w (cons4 (N i) M) g0 :=
    wcr_congr w σ (fun μ => by rw [c1, hσσ]) (fun μ => congrArg f0 (hσσ μ)) hne
  have e1 : wcr w N f1 = wcr w (cons4 (N i) M) g1 :=
    wcr_congr w σ (fun μ => by rw [c1, hσσ]) (fun μ => congrArg f1 (hσσ μ)) hne1
  have e2 : wcr w N2 f0 = wcr w (cons4 (2 * N i) M) g0 :=
    wcr_congr w σ (fun μ => by rw [c2, hσσ]) (fun μ => congrArg f0 (hσσ μ)) hne
  rw [e0, e1, e2]
  refine turn_time w (N i) M (f0 := g0) (f1 := g1) ?_ ?_ fun a => ?_
  · change f0 (σ 0) = 0
    rw [hσ0, h0]
  · change f1 (σ 0) = 1
    rw [hσ0, h1]
  · exact h1' _ (hσs a)

end Slice

/-! ## Three lengths of one box -/

section Lengths

/-- For numbers that are not negative: the cube of the sum of the squares is at most the square of
the sum times the sum of the fourth powers. -/
lemma sum_sq_cube_le {J : Type*} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∑ j, a j ^ 2) ^ 3 ≤ (∑ j, a j) ^ 2 * ∑ j, a j ^ 4 := by
  have hS0 : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hT0 : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hF0 : 0 ≤ ∑ j, a j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  have hTS : ∑ j, a j ^ 2 ≤ (∑ j, a j) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => ha j
  have key : ∀ S T : ℝ, 0 ≤ S → 0 ≤ T →
      3 * T ^ 2 * S * ∑ j, a j ^ 2 - 2 * T ^ 3 * ∑ j, a j ≤ S ^ 3 * ∑ j, a j ^ 4 := by
    intro S T hS hT
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := ha j
    have h2 : 0 ≤ a j * (S * a j - T) ^ 2 * (S * a j + 2 * T) := by positivity
    have h3 : a j * (S * a j - T) ^ 2 * (S * a j + 2 * T)
        = S ^ 3 * a j ^ 4 - (3 * T ^ 2 * S * a j ^ 2 - 2 * T ^ 3 * a j) := by ring
    linarith
  have h1 := key _ _ hS0 hT0
  generalize ∑ j, a j = S at *
  generalize ∑ j, a j ^ 2 = T at *
  generalize ∑ j, a j ^ 4 = F at *
  rcases hS0.eq_or_lt with h0 | hpos
  · have h4 : T = 0 := le_antisymm (by rw [← h0] at hTS; simpa using hTS) hT0
    rw [h4, ← h0]
    simp
  · have h5 : S * T ^ 3 ≤ S * (S ^ 2 * F) := by linarith
    exact le_of_mul_le_mul_left h5 hpos

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
/-- A straight box is the box over its slice, closed straight. -/
lemma wbox_eq_boxMv (w : FeatWeight G) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    wbox w (cons4 L M) = wtotal w
      (boxMv L (fun a (x : Site3D M) => shiftSite3D x a) (Equiv.refl (Site3D M))) := by
  refine wtotal_relabel w _ _ (siteSplit L M) (Equiv.refl _) fun μ z => ?_
  obtain ⟨t, x, rfl⟩ : ∃ t x, z = consSite4D t x :=
    ⟨z 0, Fin.tail z, (consSite4D_self_tail z).symm⟩
  refine Fin.cases ?_ (fun a => ?_) μ
  · change siteSplit L M (shiftSite4D (consSite4D t x) 0) = _
    rw [shiftSite4D_cons_zero]
    change (t + 1, x) = (t + 1, if t + 1 = 0 then x else x)
    rw [ite_self]
  · rw [shiftSite4D_cons_succ]
    exact (boxMv_succ L (fun a (x : Site3D M) => shiftSite3D x a) (Equiv.refl (Site3D M))
      a t x).symm

/-- One list of numbers, none negative, gives the totals of a box at every multiple of its length
along the axis `i`, as the sums of their powers. -/
theorem box_levels_axis (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (i : Fin 4) :
    ∃ (J : Type) (_ : Fintype J) (a : J → ℝ), (∀ j, 0 ≤ a j) ∧
      ∀ (t : ℕ) (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], N' i = t * N i →
        (∀ μ, μ ≠ i → N' μ = N μ) → wbox w N' = ∑ j, a j ^ t := by
  classical
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hσσ : ∀ μ, σ (σ μ) = μ := fun μ => Equiv.swap_apply_self 0 i μ
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hσi : σ i = 0 := Equiv.swap_apply_right 0 i
  have hσs : ∀ a : Fin 3, σ a.succ ≠ i := fun a h => by
    have h2 := congrArg σ h
    rw [hσσ, hσi] at h2
    exact Fin.succ_ne_zero a h2
  let M : Fin 3 → ℕ := fun a => N (σ a.succ)
  have hM : ∀ a, NeZero (M a) := fun a => inferInstanceAs (NeZero (N (σ a.succ)))
  obtain ⟨lam, h1, h2⟩ := slice_levels w (fun a (x : Site3D M) => shiftSite3D x a) shifts_comm
    (fun _ : Fin 0 → ZMod 2 => Equiv.refl (Site3D M)) rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨(Fin 0 → ZMod 2) × (Site3D M × Fin 3 → w.ι), inferInstance, fun j => lam j ^ N i,
    fun j => pow_nonneg (h1 j) _, ?_⟩
  intro t N' hN0 hi hN
  have hL : NeZero (t * N i) := ⟨by rw [← hi]; exact NeZero.ne (N' i)⟩
  have c1 : ∀ ν, cons4 (t * N i) M ν = N' (σ ν) := fun ν => by
    refine Fin.cases ?_ (fun a => ?_) ν
    · exact hi.symm.trans (congrArg N' hσ0).symm
    · exact (hN _ (hσs a)).symm
  have e1 : wbox w N' = wbox w (cons4 (t * N i) M) :=
    wbox_congr w σ fun μ => by rw [c1, hσσ]
  rw [e1, wbox_eq_boxMv, h2 (t * N i) 0]
  exact Finset.sum_congr rfl fun j _ => by
    change _ = (lam j ^ N i) ^ t
    rw [ch_zero_right, one_mul, ← pow_mul, mul_comm (N i) t]

/-- At twice the length the total is at most the square. -/
theorem wbox_double_le (w : FeatWeight G) {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (N' μ)] (i : Fin 4) (hi : N' i = 2 * N i) (h : ∀ μ, μ ≠ i → N' μ = N μ) :
    wbox w N' ≤ wbox w N ^ 2 := by
  obtain ⟨J, _, a, ha, hs⟩ := box_levels_axis w N i
  have e1 := hs 1 N (by rw [one_mul]) (fun _ _ => rfl)
  rw [hs 2 N' hi h, e1]
  simp only [pow_one]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => ha j

/-- **THREE LENGTHS OF ONE BOX.** The cube of the total at twice the length is at most the square of
the total times the total at four times the length. -/
theorem wbox_three_lengths (w : FeatWeight G) {N N2 N4 : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N4 μ)] (i : Fin 4) (h2 : N2 i = 2 * N i)
    (h4 : N4 i = 4 * N i) (h2' : ∀ μ, μ ≠ i → N2 μ = N μ) (h4' : ∀ μ, μ ≠ i → N4 μ = N μ) :
    wbox w N2 ^ 3 ≤ wbox w N ^ 2 * wbox w N4 := by
  obtain ⟨J, _, a, ha, hs⟩ := box_levels_axis w N i
  have e1 := hs 1 N (by rw [one_mul]) (fun _ _ => rfl)
  simp only [pow_one] at e1
  rw [hs 2 N2 h2 h2', hs 4 N4 h4 h4', e1]
  exact sum_sq_cube_le a ha

end Lengths

/-! ## Boxes with some sides doubled, crossed through some walls -/

section Units

/-- the sides of a box with the sides in `J` doubled -/
def dbl (J : Finset (Fin 4)) (N : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ =>
  if μ ∈ J then 2 * N μ else N μ

instance instNeZeroDbl (J : Finset (Fin 4)) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (μ : Fin 4) :
    NeZero (dbl J N μ) := ⟨by
  have := NeZero.ne (N μ)
  unfold dbl
  split_ifs <;> omega⟩

/-- the crossing through the walls in `A` -/
def pat (A : Finset (Fin 4)) : Fin 4 → ZMod 2 := fun μ => if μ ∈ A then 1 else 0

lemma pat_ne_zero {A : Finset (Fin 4)} (hA : A.Nonempty) : pat A ≠ 0 := by
  obtain ⟨a, ha⟩ := hA
  intro h
  have h1 := congrFun h a
  simp [pat, ha] at h1

lemma pat_singleton (i : Fin 4) : pat {i} = Pi.single i 1 := by
  funext μ
  simp [pat, Pi.single_apply]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the total of the box with the sides in `J` doubled, in the unit that it has when nothing meets
anything -/
def xr (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J : Finset (Fin 4)) : ℝ :=
  wbox w (dbl J N) / wbox w N ^ 2 ^ J.card

/-- the total of two copies of that box, crossed through the walls in `A`, in the same unit -/
def yr (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J A : Finset (Fin 4)) : ℝ :=
  wcr w (dbl J N) (pat A) / wbox w N ^ 2 ^ (J.card + 1)

lemma xr_pos (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J : Finset (Fin 4)) :
    0 < xr w N J :=
  div_pos (wbox_pos w _) (pow_pos (wbox_pos w N) _)

lemma yr_pos (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J A : Finset (Fin 4)) :
    0 < yr w N J A :=
  div_pos (wcr_pos w _ _) (pow_pos (wbox_pos w N) _)

omit [SecondCountableTopology G] in
lemma wbox_dbl_empty (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wbox w (dbl ∅ N) = wbox w N :=
  wbox_congr w (Equiv.refl _) fun μ => by simp [dbl]

lemma xr_empty (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : xr w N ∅ = 1 := by
  unfold xr
  rw [wbox_dbl_empty, Finset.card_empty, pow_zero, pow_one, div_self (wbox_pos w N).ne']

lemma xr_insert_le (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {i : Fin 4}
    {J : Finset (Fin 4)} (hi : i ∉ J) : xr w N (insert i J) ≤ xr w N J ^ 2 := by
  have h1 : wbox w (dbl (insert i J) N) ≤ wbox w (dbl J N) ^ 2 :=
    wbox_double_le w i (by simp [dbl, hi]) fun μ hμ => by simp [dbl, hμ]
  have h2 : 0 < wbox w N ^ 2 ^ (J.card + 1) := pow_pos (wbox_pos w N) _
  unfold xr
  rw [Finset.card_insert_of_notMem hi, div_pow, ← pow_mul, ← pow_succ]
  exact (div_le_div_iff_of_pos_right h2).mpr h1

lemma xr_le_one (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J : Finset (Fin 4)) :
    xr w N J ≤ 1 := by
  induction J using Finset.induction_on with
  | empty => exact (xr_empty w N).le
  | insert i J hi ih =>
    have h1 := xr_insert_le w N hi
    have h2 := xr_pos w N J
    nlinarith

lemma xr_union_le (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J T : Finset (Fin 4)) :
    xr w N (J ∪ T) ≤ xr w N J := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.union_insert]
    by_cases h : i ∈ J ∪ T
    · rw [Finset.insert_eq_of_mem h]; exact ih
    · have h1 := xr_insert_le w N h
      have h2 := xr_le_one w N (J ∪ T)
      have h3 := xr_pos w N (J ∪ T)
      nlinarith

lemma xr_univ_le (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J : Finset (Fin 4)) :
    xr w N univ ≤ xr w N J := by
  have h := xr_union_le w N J univ
  have e : J ∪ univ = univ := by ext x; simp
  rwa [e] at h

omit [SecondCountableTopology G] in
lemma yr_singleton (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {i : Fin 4}
    {J : Finset (Fin 4)} (hi : i ∉ J) : yr w N J {i} = xr w N (insert i J) := by
  have h1 : wcr w (dbl J N) (Pi.single i 1) = wbox w (dbl (insert i J) N) :=
    wcr_one_wall w i (by simp [dbl, hi]) fun μ hμ => by simp [dbl, hμ]
  unfold yr xr
  rw [pat_singleton, h1, Finset.card_insert_of_notMem hi]

lemma yr_insert (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {i : Fin 4}
    {J A : Finset (Fin 4)} (hiJ : i ∉ J) (hiA : i ∉ A) (hA : A.Nonempty) :
    yr w N J (insert i A) ≤ yr w N J A ∧
      2 * yr w N (insert i J) A ≤ yr w N J A ^ 2 + yr w N J (insert i A) ^ 2 := by
  obtain ⟨h1, h2⟩ := turn_axis w (N := dbl J N) (N2 := dbl (insert i J) N) (f0 := pat A)
    (f1 := pat (insert i A)) i (by simp [dbl, hiJ]) (fun μ hμ => by simp [dbl, hμ])
    (by simp [pat, hiA]) (pat_ne_zero hA) (by simp [pat]) (fun μ hμ => by simp [pat, hμ])
  have h3 : 0 < wbox w N ^ 2 ^ (J.card + 1) := pow_pos (wbox_pos w N) _
  have h4 : wbox w N ^ 2 ^ (J.card + 1 + 1) = (wbox w N ^ 2 ^ (J.card + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_succ]
  unfold yr
  rw [Finset.card_insert_of_notMem hiJ, h4]
  generalize wbox w N ^ 2 ^ (J.card + 1) = D at *
  refine ⟨(div_le_div_iff_of_pos_right h3).mpr h1, ?_⟩
  rw [div_pow, div_pow, ← add_div, ← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (pow_pos h3 2)).mpr h2

/-- **THE CROSSED COPIES IN THEIR UNIT.** With `ε = 1 - r`, `r` the total of the box doubled in
every direction in its unit: two copies that are crossed through the `a ≥ 1` walls in `A` have a
total between `1 - 2 ^ (a - 1) ε` and `1` in their unit, with the sides in `J` doubled, `J` any
set of axes apart from `A`. -/
theorem yr_bounds (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A : Finset (Fin 4)) :
    A.Nonempty → ∀ J : Finset (Fin 4), Disjoint J A →
      yr w N J A ≤ 1 ∧ 1 - 2 ^ A.card / 2 * (1 - xr w N univ) ≤ yr w N J A := by
  induction A using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert i A hi ih =>
    intro _ J hJ
    have hiJ : i ∉ J := Finset.disjoint_right.mp hJ (Finset.mem_insert_self i A)
    have hJA : Disjoint J A := Disjoint.mono_right (Finset.subset_insert i A) hJ
    have hpos : 0 < yr w N J (insert i A) := yr_pos w N J _
    rcases A.eq_empty_or_nonempty with hA | hA
    · have e0 : insert i A = {i} := by simp [hA]
      have h1 := xr_le_one w N (insert i J)
      have h2 := xr_univ_le w N (insert i J)
      have h3 : (2 : ℝ) ^ 1 / 2 = 1 := by norm_num
      rw [e0, yr_singleton w N hiJ, Finset.card_singleton, h3, one_mul]
      exact ⟨h1, by linarith⟩
    · obtain ⟨h1, -⟩ := ih hA J hJA
      obtain ⟨-, h3⟩ := ih hA (insert i J) (Finset.disjoint_insert_left.mpr ⟨hi, hJA⟩)
      obtain ⟨h4, h5⟩ := yr_insert w N hiJ hi hA
      have h6 : 0 < yr w N J A := yr_pos w N J A
      have h7 : yr w N J A ^ 2 ≤ 1 := by nlinarith
      have h10 : yr w N J (insert i A) ≤ 1 := h4.trans h1
      have h8 : yr w N J (insert i A) ^ 2 ≤ yr w N J (insert i A) := by nlinarith
      refine ⟨h4.trans h1, ?_⟩
      have h9 : (2 : ℝ) ^ (insert i A).card / 2 * (1 - xr w N univ)
          = 2 * (2 ^ A.card / 2 * (1 - xr w N univ)) := by
        rw [Finset.card_insert_of_notMem hi, pow_succ]; ring
      rw [h9]
      linarith

/-! ## The crossing number of any box -/

/-- the crossing number of a box, for a weight with a feature kernel -/
def wcrossing (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] : ℝ :=
  (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), wcr w N f) /
    (wbox w N ^ 14 * wbox w (fun μ => 2 * N μ))

omit [SecondCountableTopology G] in
lemma wcrossing_congr (w : FeatWeight G) {N N' : Fin 4 → ℕ} [i1 : ∀ μ, NeZero (N μ)]
    [i2 : ∀ μ, NeZero (2 * N μ)] [i3 : ∀ μ, NeZero (N' μ)] [i4 : ∀ μ, NeZero (2 * N' μ)]
    (h : N = N') : wcrossing w N = wcrossing w N' := by
  subst h
  rfl

/-- A product of numbers between `0` and `1` lacks at most the sum of what they lack. -/
lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (v : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ v i)
    (h1 : ∀ i ∈ s, v i ≤ 1) :
    1 - ∑ i ∈ s, (1 - v i) ≤ ∏ i ∈ s, v i ∧ ∏ i ∈ s, v i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h2, h3⟩ := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h4 := h0 i (Finset.mem_insert_self i s)
    have h5 := h1 i (Finset.mem_insert_self i s)
    have h6 : 0 ≤ ∏ j ∈ s, v j :=
      Finset.prod_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have h7 : 0 ≤ (1 - v i) * (1 - ∏ j ∈ s, v j) :=
      mul_nonneg (by linarith) (by linarith)
    constructor <;> nlinarith

/-- the unit of the fifteen against the unit of their measure -/
lemma unit_ratio {P Z r : ℝ} (hZ : 0 < Z) :
    P * Z ^ 30 / (Z ^ 14 * (r * Z ^ 16)) = P / r := by
  have h1 : Z ^ 14 * (r * Z ^ 16) = r * Z ^ 30 := by ring
  rw [h1, mul_div_mul_right _ _ (pow_pos hZ 30).ne']

/-- the walls that a crossing goes through -/
def walls (f : Fin 4 → ZMod 2) : Finset (Fin 4) := univ.filter fun μ => f μ ≠ 0

lemma pat_walls (f : Fin 4 → ZMod 2) : pat (walls f) = f := by
  funext μ
  rcases zmod2_cases (f μ) with h | h <;> simp [pat, walls, h]

lemma walls_nonempty {f : Fin 4 → ZMod 2} (hf : f ≠ 0) : (walls f).Nonempty := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hf
  exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩⟩

/-- Over the fifteen crossings the powers of two of the numbers of the crossed walls add up to
`80 = 3 ^ 4 - 1`. -/
lemma sum_walls :
    ∑ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), 2 ^ (walls f).card = 80 := by
  decide +kernel

/-- **THE CROSSING NUMBER OF ANY BOX, FROM ONE NUMBER.** With `r` the total of the box doubled in
every direction, over the sixteenth power of the total of the box: `0 < r ≤ 1`, and the crossing
number is between `1 - 40 (1 - r)` and `1 / r`. -/
theorem crossing_number_bounds (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (2 * N μ)] :
    0 < xr w N univ ∧ xr w N univ ≤ 1 ∧ 1 - 40 * (1 - xr w N univ) ≤ wcrossing w N ∧
      wcrossing w N ≤ 1 / xr w N univ := by
  have hr0 := xr_pos w N univ
  have hr1 := xr_le_one w N univ
  refine ⟨hr0, hr1, ?_⟩
  have hZ := wbox_pos w N
  set r := xr w N univ with hr
  -- the box doubled in every direction
  have e2 : wbox w (fun μ => 2 * N μ) = r * wbox w N ^ 16 := by
    have h1 : wbox w (fun μ => 2 * N μ) = wbox w (dbl univ N) :=
      wbox_congr w (Equiv.refl _) fun μ => by simp [dbl]
    have h2 : (2 : ℕ) ^ (univ : Finset (Fin 4)).card = 16 := by decide
    rw [h1, hr]
    unfold xr
    rw [h2, div_mul_cancel₀ _ (pow_pos hZ 16).ne']
  -- the fifteen, each in its unit
  let v : (Fin 4 → ZMod 2) → ℝ := fun f => wcr w N f / wbox w N ^ 2
  have hv : ∀ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
      0 ≤ v f ∧ v f ≤ 1 ∧ 1 - v f ≤ 2 ^ (walls f).card / 2 * (1 - r) := by
    intro f hf
    have hf0 : f ≠ 0 := Finset.ne_of_mem_erase hf
    have h1 : v f = yr w N ∅ (walls f) := by
      have h2 : wcr w (dbl ∅ N) (pat (walls f)) = wcr w N f :=
        (wcr_congr w (Equiv.refl _) (fun μ => by simp [dbl])
          (fun μ => congrFun (pat_walls f) μ) hf0).symm
      change wcr w N f / wbox w N ^ 2 = _
      unfold yr
      rw [h2, Finset.card_empty, zero_add, pow_one]
    obtain ⟨h3, h4⟩ := yr_bounds w N (walls f) (walls_nonempty hf0) ∅
      (Finset.disjoint_empty_left _)
    rw [← hr] at h4
    rw [h1]
    exact ⟨(yr_pos w N ∅ _).le, h3, by linarith⟩
  obtain ⟨p1, p2⟩ := one_sub_sum_le_prod _ v (fun f hf => (hv f hf).1) (fun f hf => (hv f hf).2.1)
  have p3 : ∑ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), (1 - v f) ≤ 40 * (1 - r) := by
    refine (Finset.sum_le_sum fun f hf => (hv f hf).2.2).trans (le_of_eq ?_)
    have h1 : ∑ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), (2 : ℝ) ^ (walls f).card = 80 := by
      exact_mod_cast sum_walls
    rw [← Finset.sum_mul, ← Finset.sum_div, h1]
    norm_num
  -- the product of the fifteen
  have p4 : ∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), wcr w N f
      = (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), v f) * wbox w N ^ 30 := by
    have h1 : ∀ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), wcr w N f = v f * wbox w N ^ 2 :=
      fun f _ => (div_mul_cancel₀ _ (pow_pos hZ 2).ne').symm
    have h2 : (wbox w N ^ 2) ^ 15 = wbox w N ^ 30 := by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, fifteen, h2]
  have p5 : wcrossing w N = (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), v f) / r := by
    unfold wcrossing
    rw [p4, e2]
    exact unit_ratio hZ
  have p0 : 0 ≤ ∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), v f :=
    Finset.prod_nonneg fun f hf => (hv f hf).1
  rw [p5]
  generalize ∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), v f = P at *
  constructor
  · rw [le_div_iff₀ hr0]
    have h1 : 1 - 40 * (1 - r) ≤ P := by linarith
    rcases le_total 0 (1 - 40 * (1 - r)) with h2 | h2
    · have h3 := mul_le_of_le_one_right h2 hr1
      linarith
    · have h3 : (1 - 40 * (1 - r)) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 hr0.le
      linarith
  · exact (div_le_div_iff_of_pos_right hr0).mpr p2

end Units

/-! ## The number `r` of a box from the comparisons of its halves -/

section Halves

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma log_dbl_le (w : FeatWeight G) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (J : Finset (Fin 4)) :
    Real.log (wbox w (dbl J N)) ≤ 2 ^ J.card * Real.log (wbox w N) := by
  have h1 := xr_le_one w N J
  unfold xr at h1
  rw [div_le_one (pow_pos (wbox_pos w N) _)] at h1
  have h2 := Real.log_le_log (wbox_pos w _) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  exact h2

/-- **THE BOX WITH SOME SIDES DOUBLED, FROM THE COMPARISONS OF THE HALVES.** `m` are the half sides
of the box. If for every axis twice the logarithm of the total of the box with that side halved is
at most `A` more than the logarithm of the total of the box, then the logarithm of the total of the
box with `a` sides doubled lacks at most `(3 ^ a - 2 ^ a) A` from `2 ^ a` times that of the box. -/
theorem log_dbl_ge (w : FeatWeight G) (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] {A : ℝ}
    (hA : ∀ i : Fin 4,
      2 * Real.log (wbox w (dbl {i}ᶜ m)) - Real.log (wbox w (dbl univ m)) ≤ A)
    (J : Finset (Fin 4)) :
    2 ^ J.card * Real.log (wbox w (dbl univ m)) - (3 ^ J.card - 2 ^ J.card) * A
      ≤ Real.log (wbox w (dbl J (dbl univ m))) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [wbox_dbl_empty, Finset.card_empty]
    simp
  | insert i J hi ih =>
    have c1 : dbl J (dbl {i}ᶜ m) i = m i := by simp [dbl, hi]
    have c2 : dbl J (dbl univ m) i = 2 * m i := by simp [dbl, hi]
    have c4 : dbl (insert i J) (dbl univ m) i = 2 * (2 * m i) := by simp [dbl]
    have h1 := wbox_three_lengths w (N := dbl J (dbl {i}ᶜ m)) (N2 := dbl J (dbl univ m))
      (N4 := dbl (insert i J) (dbl univ m)) i (by rw [c1, c2]) (by rw [c1, c4]; ring)
      (fun μ hμ => by simp [dbl, hμ]) (fun μ hμ => by simp [dbl, hμ])
    have p1 := wbox_pos w (dbl J (dbl {i}ᶜ m))
    have p2 := wbox_pos w (dbl J (dbl univ m))
    have p4 := wbox_pos w (dbl (insert i J) (dbl univ m))
    have h2 := Real.log_le_log (pow_pos p2 3) h1
    rw [Real.log_pow, Real.log_mul (pow_pos p1 2).ne' p4.ne', Real.log_pow] at h2
    push_cast at h2
    have h3 := log_dbl_le w (dbl {i}ᶜ m) J
    have h4 := hA i
    have h5 : 2 ^ J.card * (2 * Real.log (wbox w (dbl {i}ᶜ m)))
        ≤ 2 ^ J.card * (A + Real.log (wbox w (dbl univ m))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [Finset.card_insert_of_notMem hi, pow_succ, pow_succ]
    linarith

/-- **THE NUMBER `r` FROM THE COMPARISONS OF THE HALVES**: `r ≥ exp (-65 A)`. -/
theorem ratio_ge_of_halves (w : FeatWeight G) (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] {A : ℝ}
    (hA : ∀ i : Fin 4,
      2 * Real.log (wbox w (dbl {i}ᶜ m)) - Real.log (wbox w (dbl univ m)) ≤ A) :
    Real.exp (-(65 * A)) ≤ xr w (dbl univ m) univ := by
  have h1 := log_dbl_ge w m hA univ
  have h2 : (univ : Finset (Fin 4)).card = 4 := by rw [Finset.card_univ, Fintype.card_fin]
  rw [h2] at h1
  have p1 := wbox_pos w (dbl univ (dbl univ m))
  have p2 := wbox_pos w (dbl univ m)
  have h3 : Real.log (xr w (dbl univ m) univ)
      = Real.log (wbox w (dbl univ (dbl univ m))) - 16 * Real.log (wbox w (dbl univ m)) := by
    unfold xr
    rw [h2, Real.log_div p1.ne' (pow_pos p2 _).ne', Real.log_pow]
    norm_num
  norm_num at h1
  rw [← Real.le_log_iff_exp_le (xr_pos w (dbl univ m) univ), h3]
  linarith

/-- The crossing number of a box, from the comparisons of its halves. -/
theorem crossing_number_of_halves (w : FeatWeight G) (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] {A : ℝ}
    (hA : ∀ i : Fin 4,
      2 * Real.log (wbox w (dbl {i}ᶜ m)) - Real.log (wbox w (dbl univ m)) ≤ A)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1 / 130) : |wcrossing w (dbl univ m) - 1| ≤ 2600 * A := by
  obtain ⟨h1, -, h3, h4⟩ := crossing_number_bounds w (dbl univ m)
  have h5 := ratio_ge_of_halves w m hA
  have h6 : 1 - 65 * A ≤ xr w (dbl univ m) univ := by
    have h7 := Real.add_one_le_exp (-(65 * A))
    linarith
  generalize xr w (dbl univ m) univ = r at *
  rw [abs_le]
  constructor
  · linarith
  · have h7 : 1 / r ≤ 1 + 130 * A := by
      rw [div_le_iff₀ h1]
      have h8 : (1 + 130 * A) * (1 - 65 * A) ≤ (1 + 130 * A) * r :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
      have h9 : 0 ≤ 65 * A * (1 - 130 * A) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith

end Halves

/-! ## The cube -/

section Cube

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
lemma wtot_zero_eq_wbox (w : FeatWeight G) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] : wtot w L M 0 = wbox w (cons4 L M) := by
  have h : turned L M (turn M 0) = fun μ (x : Site4D (cons4 L M)) => shiftSite4D x μ := by
    funext μ z
    obtain ⟨t, x, rfl⟩ : ∃ t x, z = consSite4D t x :=
      ⟨z 0, Fin.tail z, (consSite4D_self_tail z).symm⟩
    refine Fin.cases ?_ (fun a => ?_) μ
    · have h1 : turn M 0 = 0 := by funext a; simp [turn]
      change turned L M (turn M 0) 0 (consSite4D t x) = shiftSite4D (consSite4D t x) 0
      rw [turned_zero_cons, shiftSite4D_cons_zero, h1, add_zero, ite_self]
    · rw [turned_succ_cons, shiftSite4D_cons_succ]
  unfold wtot wbox
  rw [h]

omit [SecondCountableTopology G] in
/-- The comparison of a box of the side `n`, read along any axis. -/
lemma halves_eq_wdefect (w : FeatWeight G) (n : ℕ) [NeZero n] [NeZero (2 * n)] (i : Fin 4) :
    2 * Real.log (wbox w (dbl {i}ᶜ fun _ => n)) - Real.log (wbox w (dbl univ fun _ => n))
      = wdefect w n := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hσσ : ∀ μ, σ (σ μ) = μ := fun μ => Equiv.swap_apply_self 0 i μ
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hσi : σ i = 0 := Equiv.swap_apply_right 0 i
  have c : ∀ ν : Fin 4, cons4 n (fun _ => 2 * n) ν = if ν = 0 then n else 2 * n := fun ν => by
    refine Fin.cases ?_ (fun a => ?_) ν
    · exact (ite_eq_left (rfl : (0 : Fin 4) = 0)).symm
    · exact (ite_eq_right (Fin.succ_ne_zero a)).symm
  have h1 : wbox w (dbl {i}ᶜ fun _ => n) = wbox w (cons4 n fun _ => 2 * n) := by
    refine wbox_congr w σ fun μ => ?_
    rw [c]
    by_cases hμ : μ = i
    · rw [hμ, hσi]
      simp [dbl]
    · have h2 : σ μ ≠ 0 := fun h => hμ (by
        have h3 := congrArg σ h
        rwa [hσσ, hσ0] at h3)
      simp [dbl, hμ, h2]
  have h2 : wbox w (dbl univ fun _ => n) = wbox w (cons4 (2 * n) fun _ => 2 * n) := by
    have hd : ∀ μ, dbl univ (fun _ : Fin 4 => n) μ = 2 * n := fun μ => by simp [dbl]
    refine wbox_congr w (Equiv.refl _) fun μ => ?_
    refine Fin.cases ?_ (fun a => ?_) μ
    · exact (hd 0).symm
    · exact (hd a.succ).symm
  unfold wdefect
  rw [h1, h2, wtot_zero_eq_wbox, wtot_zero_eq_wbox]

/-- **THE CROSSING NUMBER OF A CUBE.** For the cube of the side `2 n` the crossing number is within
`2600` times the comparison of the box of the side `n` of `1`, as soon as that comparison is at
most `1 / 130`. -/
theorem crossing_number_of_cube (w : FeatWeight G) (n : ℕ) [NeZero n] [NeZero (2 * n)]
    (hA : wdefect w n ≤ 1 / 130) :
    |wcrossing w (fun _ => 2 * n) - 1| ≤ 2600 * wdefect w n := by
  have e : (dbl univ fun _ : Fin 4 => n) = fun _ => 2 * n := by funext μ; simp [dbl]
  rw [← wcrossing_congr w e]
  exact crossing_number_of_halves w (fun _ => n) (fun i => (halves_eq_wdefect w n i).le)
    (wdefect_nonneg w n) hA

end Cube

/-! ## Where a box is cold -/

section Cold

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma wdefect0_nonneg (w : FeatWeight G) (N : ℕ) : 0 ≤ wdefect0 w N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [wdefect0]
  · have i1 : NeZero N := ⟨hN.ne'⟩
    have i2 : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero hN.ne'⟩
    rw [wdefect0_eq w N]
    exact wdefect_nonneg w N

lemma wdefect0_double_le (w : FeatWeight G) (N : ℕ) (hN : 0 < N) (hA : wdefect0 w N ≤ 21 / 200) :
    wdefect0 w (2 * N) ≤ 19 / 2 * wdefect0 w N ^ 2 := by
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨Nat.mul_ne_zero two_ne_zero hN.ne'⟩
  have i3 : NeZero (2 * (2 * N)) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (2 * N))⟩
  rw [wdefect0_eq w N] at hA ⊢
  rw [wdefect0_eq w (2 * N)]
  exact wdefect_double_le w N hA

/-- What `k` doublings in every direction make of a comparison that is at most `21/200`. -/
theorem wdefect0_doublings (w : FeatWeight G) (N : ℕ) (hN : 0 < N)
    (hA : wdefect0 w N ≤ 21 / 200) (k : ℕ) :
    wdefect0 w (2 ^ k * N) ≤ 21 / 200 ∧
      19 / 2 * wdefect0 w (2 ^ k * N) ≤ (19 / 2 * wdefect0 w N) ^ 2 ^ k := by
  have h0 := wdefect0_nonneg w N
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := wdefect0_nonneg w (2 ^ k * N)
    have h4 : wdefect0 w (2 ^ (k + 1) * N) ≤ 19 / 2 * wdefect0 w (2 ^ k * N) ^ 2 := by
      have h5 := wdefect0_double_le w (2 ^ k * N) (by positivity) h1
      rwa [← mul_assoc, ← pow_succ'] at h5
    refine ⟨h4.trans (by nlinarith [mul_nonneg h3 (sub_nonneg.mpr h1)]), ?_⟩
    calc 19 / 2 * wdefect0 w (2 ^ (k + 1) * N)
        ≤ 19 / 2 * (19 / 2 * wdefect0 w (2 ^ k * N) ^ 2) := by gcongr
      _ = (19 / 2 * wdefect0 w (2 ^ k * N)) ^ 2 := by ring
      _ ≤ ((19 / 2 * wdefect0 w N) ^ 2 ^ k) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_succ]

/-- **THE CROSSING NUMBER AFTER `k` DOUBLINGS.** If the comparison of the box of the side `N` is at
most `13/125 = 0.104`, then the crossing number of the cube of the side `2 ^ (k + 1) N` is within
`274 (247/250) ^ (2 ^ k)` of `1`, from the `k` on at which `2/19 (247/250) ^ (2 ^ k)` is at most
`1/130`. -/
theorem crossing_number_after_doublings (w : FeatWeight G) (N : ℕ) [NeZero N]
    (hA : wdefect0 w N ≤ 13 / 125) (k : ℕ) (hk : 2 / 19 * (247 / 250 : ℝ) ^ 2 ^ k ≤ 1 / 130) :
    |wcrossing w (fun _ => 2 ^ (k + 1) * N) - 1| ≤ 274 * (247 / 250 : ℝ) ^ 2 ^ k := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 := wdefect0_nonneg w N
  obtain ⟨-, h1⟩ := wdefect0_doublings w N hN (hA.trans (by norm_num)) k
  have h2 : (19 / 2 * wdefect0 w N) ^ 2 ^ k ≤ (247 / 250 : ℝ) ^ 2 ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : wdefect w (2 ^ k * N) ≤ 2 / 19 * (247 / 250 : ℝ) ^ 2 ^ k := by
    rw [← wdefect0_eq w (2 ^ k * N)]
    linarith
  have h4 := crossing_number_of_cube w (2 ^ k * N) (h3.trans hk)
  have e : (fun _ : Fin 4 => 2 ^ (k + 1) * N) = fun _ => 2 * (2 ^ k * N) := by
    funext _; ring
  rw [wcrossing_congr w e]
  have h5 : (0 : ℝ) ≤ (247 / 250 : ℝ) ^ 2 ^ k := by positivity
  linarith

omit [SecondCountableTopology G] in
/-- The crossing number of the library is the one of Wilson's weight, cut off at the degree. -/
lemma crossingNumber_eq_wcrossing {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] :
    crossingNumber G R β K N = wcrossing (wilsonFeat G R hβ K) N := by
  have e1 : ∀ f, crossedTotal G R β K N f = wcr (wilsonFeat G R hβ K) N f := fun _ => rfl
  have e2 : polyPartition4D G R β K N = wbox (wilsonFeat G R hβ K) N := rfl
  have e3 : polyPartition4D G R β K (fun μ => 2 * N μ)
      = wbox (wilsonFeat G R hβ K) (fun μ => 2 * N μ) := rfl
  unfold crossingNumber wcrossing
  rw [e2, e3, Finset.prod_congr rfl fun f _ => e1 f]

/-- **WHERE A BOX IS COLD THE CROSSING NUMBER GOES TO ONE.** For every compact Hausdorff group with
a countable base, every continuous unitary representation, every setting `β ≥ 0` and every side `N`:
if the comparison of the box of the side `N` is at most `1/10`, the crossing number of the cube of
the side `2 ^ k N` goes to `1` as `k` grows, uniformly in the degree of the cut-off from one degree
on. -/
theorem crossing_number_goes_to_one [T2Space G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] (hcold : swapDefect4D G (charPlaq G R) β N ≤ 1 / 10) :
    ∃ K₀ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ K : ℕ, K₀ ≤ K →
      |crossingNumber G R β K (fun _ => 2 ^ k * N) - 1| ≤ δ := by
  have e1 := swapDefect4D_eq_exact G R β N
  rw [max_eq_left hβ] at e1
  have t1 := tendsto_polyAxis0Defect G R hβ N (fun _ => 2 * N)
  rw [← e1] at t1
  have h1 := t1.eventually_lt_const (lt_of_le_of_lt hcold (by norm_num : (1 : ℝ) / 10 < 13 / 125))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp h1
  refine ⟨K₀, fun δ hδ => ?_⟩
  have t2 : Tendsto (fun k : ℕ => (247 / 250 : ℝ) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hpos : (0 : ℝ) < min (δ / 274) (19 / 260) := lt_min (by positivity) (by norm_num)
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp (t2.eventually_lt_const hpos)
  refine ⟨k₁ + 1, fun k hk K hK => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h3 := hk₁ j (by omega)
  have h4 : (247 / 250 : ℝ) ^ 2 ^ j < δ / 274 := h3.trans_le (min_le_left _ _)
  have h5 : (247 / 250 : ℝ) ^ 2 ^ j < 19 / 260 := h3.trans_le (min_le_right _ _)
  have h6 : wdefect0 (wilsonFeat G R hβ K) N ≤ 13 / 125 := by
    rw [wdefect0_eq, wdefect_wilsonFeat]
    exact (hK₀ K hK).le
  have h7 := crossing_number_after_doublings (wilsonFeat G R hβ K) N h6 j (by linarith)
  rw [crossingNumber_eq_wcrossing R hβ K]
  linarith

/-- **THE SIGN OF A WORLD WITH NO COLD BOX.** If at every degree of the cut-off and after every
number of doublings there is a later one at which the crossing number of the cube of the side
`2 ^ k N` is farther than `δ` from `1`, the comparison of the box of the side `N` is above
`1/10`. -/
theorem no_cold_box_of_crossing_number [T2Space G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ K₀ k₀ : ℕ, ∃ K k : ℕ, K₀ ≤ K ∧ k₀ ≤ k ∧
      δ < |crossingNumber G R β K (fun _ => 2 ^ k * N) - 1|) :
    1 / 10 < swapDefect4D G (charPlaq G R) β N := by
  by_contra hc
  push Not at hc
  obtain ⟨K₀, h1⟩ := crossing_number_goes_to_one R hβ N hc
  obtain ⟨k₀, h2⟩ := h1 δ hδ
  obtain ⟨K, k, hK, hk, h3⟩ := h K₀ k₀
  exact absurd (h2 k hk K hK) (not_le.mpr h3)

end Cold

end

end Aperanton.CrossingNumberOfAColdBox4D
