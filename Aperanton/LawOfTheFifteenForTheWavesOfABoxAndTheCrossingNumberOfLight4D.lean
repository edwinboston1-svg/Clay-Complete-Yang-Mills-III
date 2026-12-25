/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D

/-!
# The law of the fifteen for the waves of a box, and the crossing number of light
(`Aperanton.LawOfTheFifteenForTheWavesOfABoxAndTheCrossingNumberOfLight4D`)

Namespace `Aperanton.WavesOfTheFifteen4D`.

The module `FifteenDoublesOfABoxAndTheBarOneTenth4D` reads the fifteen doubles of a box by the
walks that come home in them. Here they are read by the waves that fit into them.

A wave of the box doubled in every direction has a number `q i` modulo `2 N i` on each side `i`.
Along a walk that goes `m i` times round the side `i` of the box it is multiplied by
`ch (sign N q) (par m)`: by `-1` for every side that the walk goes round an odd number of times
and on which `q i` is odd (`wave_round`). The walk comes home in the crossed box of the pattern
`f` exactly if `ch f (par m) = 1` (`comes_home_iff`). So the wave has one value at every place of
the double `f` exactly if its pattern of signs gives `1` on every walk on which `f` does
(`fits`).

## What it proves

1. `ch_eq_one_iff`, `comes_home_iff`: the sign `ch f h` is `1` exactly if `∑ i, f i * h i = 0`; a
   walk round the sides of the box comes home in the crossed box of `f` exactly if `ch f` of its
   parities is `1`.
2. `wave`, `sign`, `wave_round`: the factor of a wave along a walk round the sides of the box;
   `sign_eq_zero_iff`: the waves of the box itself are those with an even number on every side.
3. `fits_iff`, `fits_zero_iff`, `fits_exactly_one`: for `f ≠ 0` the patterns that fit into the
   double `f` are `0` and `f` and no other; into the box itself only `0` fits; a pattern other
   than `0` fits into exactly one of the doubles.
4. `law_of_the_fifteen_for_waves`: for every real function `g` of the waves, in `n ≥ 1`
   dimensions: the product over all the doubles of the product of `g` over the waves of the
   double, the constant wave left out, is the `(2 ^ n - 2)`-th power of the product over the waves
   of the box times the product over the waves of the box doubled in every direction. It is a
   finite identity: no sum has to converge, and the waves may be as long as the box.
5. `crossing_number_of_waves`, `crossing_number_with_a_power`: let the total of a box be a power
   `κ` of its size, times a constant, times such a product over its waves. In four dimensions the
   product of the totals of the fifteen doubles, over the fourteenth power of the total of the box
   times the total of the box doubled in every direction, is `2 ^ (11 κ)`, whatever the size and
   the shape of the box and whatever `g`.
6. `level`, `level_pos`, `crossing_number_of_light`: with `g` one over the level of the wave under
   the lattice Laplacian and `κ = 1/2`, the number is `2 ^ (11/2)`.

## The form of the total

`crossing_number_of_light` is a statement on the totals `V ^ (1/2) · c / ∏ level`, the product
over the waves of the box other than the constant one. This is the form of the total of the free
electromagnetic field on a flat torus of `V` places at a weak charge, up to a constant for each
place and a constant for the box. The statement holds for every total of that form.
-/

set_option autoImplicit false

open Finset

namespace Aperanton.WavesOfTheFifteen4D

open Aperanton.FifteenDoubles4D

noncomputable section

/-! ## The sign of a pattern on a walk -/

section Signs

variable {n : ℕ}

lemma sg_eq_one_iff (a : ZMod 2) : sg a = 1 ↔ a = 0 := by
  unfold sg
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => by norm_num at h1, fun h1 => absurd h1 h⟩

lemma sg_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    sg (∑ i ∈ s, a i) = ∏ i ∈ s, sg (a i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [sg_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, sg_add, ih]

/-- The sign of the pattern `e` on the half turn `h` is `1` exactly if they meet on an even number
of sides. -/
lemma ch_eq_one_iff (e h : Fin n → ZMod 2) : ch e h = 1 ↔ ∑ i, e i * h i = 0 := by
  unfold ch
  rw [← sg_sum, sg_eq_one_iff]

/-- **A WALK ROUND THE SIDES COMES HOME IN THE DOUBLE `f` EXACTLY IF `f` IS EVEN ON IT.** The walk
goes `m μ` times round the side `μ` of the box; it ends in the copy in which it began exactly if
the sign of `f` on the parities of the `m μ` is `1`. -/
theorem comes_home_iff (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (f : Fin 4 → ZMod 2)
    (m : Fin 4 → ℤ) :
    reachCrossed N f (fun μ => N μ * m μ) = reachCrossed N f 0 ↔ ch f (par m) = 1 := by
  rw [reachCrossed_eq_iff, ch_eq_one_iff]
  constructor
  · rintro ⟨q, hq, h0⟩
    have hqm : q = m := by
      funext μ
      have h1 := hq μ
      have hne : (N μ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne (N μ)
      simp only [Pi.zero_apply, sub_zero] at h1
      exact (mul_left_cancel₀ hne h1).symm
    rw [hqm] at h0
    exact h0
  · intro h0
    exact ⟨m, fun μ => by simp, h0⟩

lemma neg_one_zpow_eq_sg (k : ℤ) : (-1 : ℂ) ^ k = ((sg (k : ZMod 2) : ℝ) : ℂ) := by
  rcases Int.even_or_odd k with hk | hk
  · have h0 : ((k : ℤ) : ZMod 2) = 0 := by
      obtain ⟨j, hj⟩ := hk
      rw [hj, ← two_mul]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    rw [hk.neg_one_zpow, h0, sg_zero, Complex.ofReal_one]
  · have h1 : ((k : ℤ) : ZMod 2) = 1 := by
      obtain ⟨j, hj⟩ := hk
      rw [hj]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hk.neg_one_zpow, h1, sg_one, Complex.ofReal_neg, Complex.ofReal_one]

/-- One side: going `m` times round a side of `k` steps multiplies the wave of the number `v`
modulo `2 k` by `-1` if `v` and `m` are both odd, and by `1` if not. -/
lemma exp_round (v k : ℕ) (hk : k ≠ 0) (w m : ℤ) :
    Complex.exp (Real.pi * Complex.I * ((v : ℂ) * ((w + k * m : ℤ) : ℂ) / (k : ℂ)))
      = ((sg ((v : ZMod 2) * (m : ZMod 2)) : ℝ) : ℂ)
        * Complex.exp (Real.pi * Complex.I * ((v : ℂ) * (w : ℂ) / (k : ℂ))) := by
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h1 : (v : ℂ) * ((w : ℂ) + (k : ℂ) * (m : ℂ)) / (k : ℂ)
      = (v : ℂ) * (w : ℂ) / (k : ℂ) + (v : ℂ) * (m : ℂ) := by
    rw [mul_add, add_div, mul_left_comm (v : ℂ) (k : ℂ) (m : ℂ), mul_div_cancel_left₀ _ hkc]
  have he : Real.pi * Complex.I * ((v : ℂ) * ((w + k * m : ℤ) : ℂ) / (k : ℂ))
      = (((v : ℤ) * m : ℤ) : ℂ) * (Real.pi * Complex.I)
        + Real.pi * Complex.I * ((v : ℂ) * (w : ℂ) / (k : ℂ)) := by
    push_cast
    rw [h1]
    ring
  have hc : (((v : ℤ) * m : ℤ) : ZMod 2) = (v : ZMod 2) * (m : ZMod 2) := by
    rw [Int.cast_mul, Int.cast_natCast]
  rw [he, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_sg, hc]

end Signs

/-! ## The waves of the box doubled in every direction -/

section Waves

variable {n : ℕ} (N : Fin n → ℕ)

/-- A wave of the box doubled in every direction: on the side `i` it has a number modulo
`2 N i`, and the wave number `2π · q i / (2 N i)`. -/
abbrev Wave : Type := (i : Fin n) → ZMod (2 * N i)

/-- How the wave comes back along each side of the box: with its own sign where this is `0`, with
the other sign where it is `1`. -/
def sign (q : Wave N) : Fin n → ZMod 2 := fun i => ((q i).val : ZMod 2)

lemma sign_zero : sign N (0 : Wave N) = 0 := by
  funext i
  simp [sign]

/-- The waves of the box itself: the number of the wave is even on every side. -/
lemma sign_eq_zero_iff (q : Wave N) : sign N q = 0 ↔ ∀ i, Even (q i).val := by
  constructor
  · intro h i
    have h1 := congrFun h i
    exact ZMod.natCast_eq_zero_iff_even.mp h1
  · intro h
    funext i
    exact ZMod.natCast_eq_zero_iff_even.mpr (h i)

/-- The wave with the numbers `q`, at the place that the walk `w` reaches. -/
def wave (q : Wave N) (w : Fin n → ℤ) : ℂ :=
  ∏ i, Complex.exp (Real.pi * Complex.I * (((q i).val : ℂ) * (w i : ℂ) / (N i : ℂ)))

variable [∀ i, NeZero (2 * N i)]

/-- **A WAVE ALONG A WALK ROUND THE SIDES.** Along the walk that goes `m i` times round the side
`i` of the box, the wave is multiplied by the sign of its pattern on the parities of the `m i`. -/
theorem wave_round (q : Wave N) (w m : Fin n → ℤ) :
    wave N q (fun i => w i + N i * m i) = ((ch (sign N q) (par m) : ℝ) : ℂ) * wave N q w := by
  unfold wave ch
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hN : N i ≠ 0 := fun h => NeZero.ne (2 * N i) (by simp [h])
  exact exp_round (q i).val (N i) hN (w i) (m i)

end Waves

/-! ## Which waves fit into which double -/

section Fits

variable {n : ℕ}

/-- The pattern `e` fits into the double `f`: a wave with the signs `e` comes back to itself along
every walk that comes home in the double `f`. -/
def fits (f e : Fin n → ZMod 2) : Prop := ∀ m : Fin n → ZMod 2, ch f m = 1 → ch e m = 1

/-- **INTO THE DOUBLE `f` THERE FIT THE WAVES OF THE BOX AND THE WAVES OF THE PATTERN `f`, AND NO
OTHER.** -/
theorem fits_iff {f : Fin n → ZMod 2} (hf : f ≠ 0) (e : Fin n → ZMod 2) :
    fits f e ↔ e = 0 ∨ e = f := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨he0, hef⟩ := hcon
    have hfe : f + e ≠ 0 := by
      intro h0
      apply hef
      funext i
      have h1 : f i + e i = 0 := congrFun h0 i
      have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact key _ _ h1
    have hz : ∀ m : Fin n → ZMod 2, (1 + ch f m) * (1 - ch e m) = 0 := by
      intro m
      rcases ch_eq f m with h1 | h1
      · rw [h m h1]; ring
      · rw [h1]; ring
    have hexp : ∀ m : Fin n → ZMod 2, (1 + ch f m) * (1 - ch e m)
        = ch 0 m + ch f m - ch e m - ch (f + e) m := by
      intro m
      rw [ch_add_left, ch_symm 0 m, ch_zero_right]; ring
    have hsum : ∑ m : Fin n → ZMod 2, (1 + ch f m) * (1 - ch e m) = (2 : ℝ) ^ n := by
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ch 0,
        sum_ch f, sum_ch e, sum_ch (f + e), ite_eq_left rfl, ite_eq_right hf, ite_eq_right he0,
        ite_eq_right hfe]
      ring
    have h2 : (2 : ℝ) ^ n = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero fun m _ => hz m
    exact (pow_ne_zero n two_ne_zero) h2
  · rintro (rfl | rfl)
    · intro m _
      rw [ch_symm, ch_zero_right]
    · exact fun m h => h

/-- Into the box itself only the waves fit that come back with their own sign along every
side. -/
theorem fits_zero_iff (e : Fin n → ZMod 2) : fits 0 e ↔ e = 0 := by
  constructor
  · intro h
    by_contra he
    have h1 : ∀ m : Fin n → ZMod 2, ch e m = ch 0 m := fun m => by
      rw [h m (by rw [ch_symm, ch_zero_right]), ch_symm 0 m, ch_zero_right]
    have h2 : ∑ m : Fin n → ZMod 2, ch e m = ∑ m : Fin n → ZMod 2, ch 0 m :=
      Finset.sum_congr rfl fun m _ => h1 m
    rw [sum_ch e, sum_ch 0, ite_eq_right he, ite_eq_left rfl] at h2
    exact (pow_ne_zero n two_ne_zero) h2.symm
  · rintro rfl m _
    rw [ch_symm, ch_zero_right]

/-- **A WAVE THAT DOES NOT FIT INTO THE BOX FITS INTO EXACTLY ONE OF ITS DOUBLES.** -/
theorem fits_exactly_one {e : Fin n → ZMod 2} (he : e ≠ 0) :
    ∃! f : Fin n → ZMod 2, f ≠ 0 ∧ fits f e := by
  refine ⟨e, ⟨he, fun m h => h⟩, ?_⟩
  rintro f ⟨hf, h⟩
  rcases (fits_iff hf e).mp h with h0 | h0
  · exact absurd h0 he
  · exact h0.symm

end Fits

/-! ## The law of the fifteen for the waves -/

section Law

variable {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (2 * N i)]

/-- the waves of the box itself, the constant wave left out: they come back with their own sign
along every side -/
def boxWaves : Finset (Wave N) := (Finset.univ.erase 0).filter fun q => sign N q = 0

/-- the waves that come back with the other sign along the sides of the pattern `f`, and with
their own sign along the other sides -/
def signWaves (f : Fin n → ZMod 2) : Finset (Wave N) := Finset.univ.filter fun q => sign N q = f

open Classical in
/-- the waves that fit into the double `f` of the box, the constant wave left out; for `f = 0`
the waves of the box itself -/
def wavesOf (f : Fin n → ZMod 2) : Finset (Wave N) :=
  (Finset.univ.erase 0).filter fun q => fits f (sign N q)

lemma ne_zero_of_mem_wavesOf {f : Fin n → ZMod 2} {q : Wave N} (hq : q ∈ wavesOf N f) :
    q ≠ 0 := by
  classical
  unfold wavesOf at hq
  exact (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1

lemma wavesOf_zero : wavesOf N 0 = boxWaves N := by
  classical
  unfold wavesOf boxWaves
  exact Finset.filter_congr fun q _ => fits_zero_iff _

lemma signWaves_eq {f : Fin n → ZMod 2} (hf : f ≠ 0) :
    signWaves N f = (Finset.univ.erase 0).filter fun q => sign N q = f := by
  ext q
  simp only [signWaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
    and_true]
  constructor
  · intro h
    refine ⟨fun h0 => hf ?_, h⟩
    rw [← h, h0, sign_zero]
  · exact fun h => h.2

/-- **THE WAVES OF A DOUBLE.** They are the waves of the box and the waves of its pattern. -/
lemma wavesOf_of_ne {f : Fin n → ZMod 2} (hf : f ≠ 0) :
    wavesOf N f = boxWaves N ∪ signWaves N f := by
  classical
  rw [signWaves_eq N hf]
  unfold wavesOf boxWaves
  rw [← Finset.filter_or]
  exact Finset.filter_congr fun q _ => fits_iff hf _

lemma disjoint_boxWaves_signWaves {f : Fin n → ZMod 2} (hf : f ≠ 0) :
    Disjoint (boxWaves N) (signWaves N f) := by
  rw [Finset.disjoint_left]
  intro q h0 h1
  simp only [boxWaves, Finset.mem_filter] at h0
  simp only [signWaves, Finset.mem_filter] at h1
  exact hf (h1.2.symm.trans h0.2)

/-- Every wave that does not fit into the box is counted once among the patterns. -/
lemma prod_signWaves (g : Wave N → ℝ) :
    ∏ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∏ q ∈ signWaves N f, g q
      = ∏ q ∈ Finset.univ.filter (fun q : Wave N => sign N q ≠ 0), g q := by
  have h := Finset.prod_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun q : Wave N => sign N q ≠ 0))
    (t := Finset.univ.erase (0 : Fin n → ZMod 2)) (g := fun q : Wave N => sign N q)
    (fun q hq => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩) g
  rw [← h]
  refine Finset.prod_congr rfl fun f hf => ?_
  refine Finset.prod_congr ?_ fun q _ => rfl
  ext q
  simp only [signWaves, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h1
    exact ⟨fun h0 => (Finset.mem_erase.mp hf).1 (h1.symm.trans h0), h1⟩
  · exact fun h1 => h1.2

/-- The waves of the box doubled in every direction are the waves of the box and the waves that
do not fit into it. -/
lemma prod_all_waves (g : Wave N → ℝ) :
    ∏ q ∈ Finset.univ.erase (0 : Wave N), g q
      = (∏ q ∈ boxWaves N, g q)
        * ∏ q ∈ Finset.univ.filter (fun q : Wave N => sign N q ≠ 0), g q := by
  have hU : Finset.univ.erase (0 : Wave N)
      = boxWaves N ∪ Finset.univ.filter (fun q : Wave N => sign N q ≠ 0) := by
    ext q
    simp only [boxWaves, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and, ne_eq]
    constructor
    · intro h
      by_cases h0 : sign N q = 0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr h0
    · rintro (h | h)
      · exact h.1
      · intro h0
        apply h
        rw [h0, sign_zero]
  have hD : Disjoint (boxWaves N) (Finset.univ.filter (fun q : Wave N => sign N q ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro q h0 h1
    simp only [boxWaves, Finset.mem_filter] at h0
    simp only [Finset.mem_filter] at h1
    exact h1.2 h0.2
  rw [hU, Finset.prod_union hD]

/-- **THE LAW OF THE FIFTEEN FOR THE WAVES.** For every function `g` of the waves: the product,
over all the doubles of a box of `n ≥ 1` dimensions, of the product of `g` over the waves of the
double is the `(2 ^ n - 2)`-th power of the product over the waves of the box, times the product
over the waves of the box doubled in every direction; the constant wave is left out everywhere.
A wave of the box is left out or kept `2 ^ n - 1` times on the one side, and `2 ^ n - 2` and one
time on the other; a wave that does not fit into the box is kept once on each side. -/
theorem law_of_the_fifteen_for_waves (hn : 1 ≤ n) (g : Wave N → ℝ) :
    ∏ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ∏ q ∈ wavesOf N f, g q
      = (∏ q ∈ wavesOf N 0, g q) ^ (2 ^ n - 2) * ∏ q ∈ Finset.univ.erase (0 : Wave N), g q := by
  have hcard : (Finset.univ.erase (0 : Fin n → ZMod 2)).card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have h2 : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn)
  have hstep : ∀ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      ∏ q ∈ wavesOf N f, g q = (∏ q ∈ boxWaves N, g q) * ∏ q ∈ signWaves N f, g q := by
    intro f hf
    have hf0 : f ≠ 0 := (Finset.mem_erase.mp hf).1
    rw [wavesOf_of_ne N hf0, Finset.prod_union (disjoint_boxWaves_signWaves N hf0)]
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, hcard,
    prod_signWaves N g, wavesOf_zero N, prod_all_waves N g]
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = k + 2 := ⟨2 ^ n - 2, by omega⟩
  rw [show 2 ^ n - 1 = k + 1 by omega, show 2 ^ n - 2 = k by omega]
  ring

/-- **WHAT A POWER OF THE SIZE LEAVES OVER, FOR THE WAVES.** Let the total of a box be the power
`κ` of its size, times a constant, times the product of `g` over its waves. The product of the
totals of all the doubles is too big by `2 ^ ((2 ^ n - 1 - n) κ)`. -/
theorem crossing_number_of_waves (hn : 1 ≤ n) (κ : ℝ) {V c : ℝ} (hV : 0 < V)
    (g : Wave N → ℝ) :
    ∏ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ((2 * V) ^ κ * c * ∏ q ∈ wavesOf N f, g q)
      = 2 ^ ((2 ^ n - 1 - n : ℝ) * κ) *
        ((V ^ κ * c * ∏ q ∈ wavesOf N 0, g q) ^ (2 ^ n - 2) *
          ((2 ^ n * V) ^ κ * c * ∏ q ∈ Finset.univ.erase (0 : Wave N), g q)) :=
  power_among_the_doubles hn κ hV (fun f => ∏ q ∈ wavesOf N f, g q)
    (law_of_the_fifteen_for_waves N hn g)

/-- the level of the wave `q` under the lattice Laplacian: four times the squared sine of half its
wave number, summed over the sides -/
def level (q : Wave N) : ℝ :=
  ∑ i, 4 * Real.sin (Real.pi * ((q i).val : ℝ) / (2 * (N i : ℝ))) ^ 2

/-- Every wave but the constant one has a positive level. -/
lemma level_pos {q : Wave N} (hq : q ≠ 0) : 0 < level N q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  have hv : 0 < (q i).val :=
    Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero (q i)).mp h)
  have hlt : (q i).val < 2 * N i := ZMod.val_lt (q i)
  have hN0 : N i ≠ 0 := fun h => NeZero.ne (2 * N i) (by simp [h])
  have hN : (0 : ℝ) < 2 * (N i : ℝ) := by
    have h1 : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    linarith
  have hvr : (0 : ℝ) < ((q i).val : ℝ) := by exact_mod_cast hv
  have hx0 : 0 < Real.pi * ((q i).val : ℝ) / (2 * (N i : ℝ)) :=
    div_pos (mul_pos Real.pi_pos hvr) hN
  have hx1 : Real.pi * ((q i).val : ℝ) / (2 * (N i : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ hN]
    have h1 : ((q i).val : ℝ) < 2 * (N i : ℝ) := by exact_mod_cast hlt
    exact mul_lt_mul_of_pos_left h1 Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi hx0 hx1
  unfold level
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ i, mul_pos (by norm_num) (pow_pos hs 2)⟩

end Law

/-! ## The crossing number in four dimensions -/

section Four

variable {N : Fin 4 → ℕ} [∀ i, NeZero (2 * N i)]

/-- **THE CROSSING NUMBER OF A TOTAL WITH A POWER OF THE SIZE.** In four dimensions, let the total
of a box of the size `V` be `V ^ κ · c` times the product of `g` over its waves, the constant wave
left out. The product of the totals of the fifteen doubles, over the fourteenth power of the total
of the box times the total of the box doubled in every direction, is `2 ^ (11 κ)`: there is no
size, no shape and no `g` in it. -/
theorem crossing_number_with_a_power (κ : ℝ) {V c : ℝ} (hV : 0 < V) (hc : c ≠ 0)
    (g : Wave N → ℝ) (hg : ∀ q : Wave N, q ≠ 0 → g q ≠ 0) :
    (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
        ((2 * V) ^ κ * c * ∏ q ∈ wavesOf N f, g q)) /
      ((V ^ κ * c * ∏ q ∈ wavesOf N 0, g q) ^ 14 *
        ((16 * V) ^ κ * c * ∏ q ∈ Finset.univ.erase (0 : Wave N), g q))
      = 2 ^ (11 * κ) := by
  have h := light_among_the_fifteen κ (c := c) hV (fun f => ∏ q ∈ wavesOf N f, g q)
    (law_of_the_fifteen_for_waves N (by norm_num) g)
  have hbox : (∏ q ∈ wavesOf N 0, g q) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun q hq => hg q (ne_zero_of_mem_wavesOf N hq)
  have hall : (∏ q ∈ Finset.univ.erase (0 : Wave N), g q) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun q hq => hg q (Finset.mem_erase.mp hq).1
  have hD : (V ^ κ * c * ∏ q ∈ wavesOf N 0, g q) ^ 14 *
      ((16 * V) ^ κ * c * ∏ q ∈ Finset.univ.erase (0 : Wave N), g q) ≠ 0 := by
    have h1 : V ^ κ ≠ 0 := (Real.rpow_pos_of_pos hV κ).ne'
    have h2 : (16 * V) ^ κ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) κ).ne'
    exact mul_ne_zero (pow_ne_zero 14 (mul_ne_zero (mul_ne_zero h1 hc) hbox))
      (mul_ne_zero (mul_ne_zero h2 hc) hall)
  rw [div_eq_iff hD]
  exact h

/-- **THE CROSSING NUMBER OF LIGHT.** Let the total of a box of `V` places be `V ^ (1/2) · c` over
the product of the levels of its waves under the lattice Laplacian, the constant wave left out.
Then the product of the totals of the fifteen doubles, over the fourteenth power of the total of
the box times the total of the box doubled in every direction, is `2 ^ (11/2)`: the square root of
two for each of the eleven doubles that cross more than one wall. -/
theorem crossing_number_of_light {V c : ℝ} (hV : 0 < V) (hc : c ≠ 0) :
    (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
        ((2 * V) ^ (1 / 2 : ℝ) * c * ∏ q ∈ wavesOf N f, (level N q)⁻¹)) /
      ((V ^ (1 / 2 : ℝ) * c * ∏ q ∈ wavesOf N 0, (level N q)⁻¹) ^ 14 *
        ((16 * V) ^ (1 / 2 : ℝ) * c * ∏ q ∈ Finset.univ.erase (0 : Wave N), (level N q)⁻¹))
      = 2 ^ ((11 : ℝ) / 2) := by
  refine (crossing_number_with_a_power (1 / 2 : ℝ) hV hc (fun q => (level N q)⁻¹)
    (fun q hq => inv_ne_zero (level_pos N hq).ne')).trans ?_
  norm_num

end Four

end

end Aperanton.WavesOfTheFifteen4D
