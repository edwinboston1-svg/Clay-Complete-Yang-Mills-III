/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LatticeGaugeModel4D

/-!
# The fifteen doubles of a box, and the doubling law with the bar one tenth
(`Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D`)

A box of four dimensions is doubled by crossing two copies of it: whoever leaves one copy through a
wall comes back into the other (`crossed`). There are sixteen ways to cross. One leaves the copies
apart; the other fifteen make one box of twice the size (`fifteen`). The doubling law of the library
(`interfaceICrit_swapDefect4D_char`, and with the bar `1/45` in
`OptimalFourDimSymBoxContraction4D`) uses four of the fifteen, those through one wall alone
(`crossed_one_wall`). This module uses the skewed ones too.

## What it proves

1. **The halves** (`halves`, `one_step`, `law_of_levels`). A box doubled in time and in `n` sides of
   its slice has `2 ^ n` halves: the box of half the length, turned as it closes by half of any of
   these sides. The sum of the squares of the levels is at most the mean of the squares of the
   totals of these halves.
2. **The turned box** (`total`, `total_relabel`, `total_eq_of_reach`, `turned`, `tot_eq_trace_pow`,
   `box_levels`). For every compact group, every continuous unitary representation, every `β ≥ 0`
   and every cut-off degree, the total of a box that is turned as it closes is the trace of a power
   of the library's transfer matrix `gramSlice` times the turn, and it is the total of another
   turned box when it is read along another axis (`turned_swap`, `turned_down`).
3. **The law** (`swapDefect4D_double_le`, `swapDefect4D_double_le_ten_sq`). For every compact group,
   every representation, every `β` and every side `N`: a comparison under `21/200` is at most `19/2`
   times its square after one doubling in every direction; at the bar `1/10`, ten times its square.
   The bar of the library was `1/80`, with the factor `68`, and `1/45`, with the factor `171/4`.
4. **Nothing, or more than a tenth** (`nothing_or_a_tenth`, `least_kept`). At every setting and
   every side, the comparison goes to nothing along the doublings, or it is above `1/10` in every
   one of the boxes.
5. **The mass from one box** (`mass_from_one_box`): `log (1 / (10 A)) / N` for each step.
6. **The open step at the new bar** (`cold_of_tenth`, `unboundedCold_iff_tenth`). Boxes at the bar
   `1/80` at settings beyond every bound exist exactly if boxes at the bar `1/10` do.
   `chain_may_lose`: a chain of doubled boxes at rising settings stays under `1/19` when no step
   adds more than `1/38`. With the bar `1/80` and the factor `68` a step could add `3/1600`.
7. **The law of the fifteen** (`sum_over_doubles`, `law_of_the_fifteen`). For whatever runs round a
   box and meets nothing, of whatever mass: the product of the totals of the fifteen doubles is the
   fourteenth power of the total of the box times the total of the box doubled in every direction.
   `power_among_the_doubles`, `light_among_the_fifteen`: a power `κ` of the size of the box makes
   the product too big by `2 ^ κ` for every double that crosses more than one wall, in four
   dimensions by `2 ^ (11 κ)`, whatever the size and the shape. With one direction alone nothing is
   left over (`one_direction_leaves_nothing`). `what_winds`: the sum over the fifteen counts what
   does not wind `30` times, what winds one way `14` times, two ways `6` times, three ways `2`
   times, all four ways not at all. `crossingNumber` is the product measured in that way, for the
   wave on a box.

## What it does not prove

* `UnboundedCold`. No box is shown to be cold here at any setting: every statement on a box takes
  the bound of one comparison, and none compares two settings.
* That light carries the power `κ = 1/2`. `light_among_the_fifteen` takes the power as given; that
  it is `1/2` for the free electromagnetic field on a flat four-torus at a weak charge is the known
  form of its partition function, and is not derived here.
* That `1/10` is the best bar. The estimates used here close near `1 / 9.3`.
* The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.FifteenDoubles4D

open Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Signs, and the inequality of the halves -/

section Halves

/-- `+1` or `-1`: what a state does under a half turn that is its own inverse. -/
def sg (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma sg_zero : sg 0 = 1 := by simp [sg]
lemma sg_one : sg 1 = -1 := by simp [sg]
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sg_zero, sg_one, h11]
lemma sg_eq (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by unfold sg; split_ifs <;> simp

variable {n : ℕ}
/-- the sign that the pattern `e` gives to the half turn `h` -/
def ch (e h : Fin n → ZMod 2) : ℝ := ∏ i, sg (e i * h i)

lemma ch_zero_right (e : Fin n → ZMod 2) : ch e 0 = 1 := by simp [ch, sg_zero]
lemma ch_add_right (e h k : Fin n → ZMod 2) : ch e (h + k) = ch e h * ch e k := by
  simp only [ch, Pi.add_apply, mul_add, sg_add, Finset.prod_mul_distrib]
lemma ch_add_left (e f h : Fin n → ZMod 2) : ch (e + f) h = ch e h * ch f h := by
  simp only [ch, Pi.add_apply, add_mul, sg_add, Finset.prod_mul_distrib]
lemma ch_eq (e h : Fin n → ZMod 2) : ch e h = 1 ∨ ch e h = -1 := by
  classical
  unfold ch
  refine Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1) ?_ (Or.inl rfl) (fun i _ => sg_eq _)
  rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
lemma ch_symm (e h : Fin n → ZMod 2) : ch e h = ch h e := by
  unfold ch; exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
lemma abs_ch (e h : Fin n → ZMod 2) : |ch e h| = 1 := by
  rcases ch_eq e h with h1 | h1 <;> rw [h1] <;> simp

/-- Over all half turns the signs of a pattern cancel, unless the pattern is empty. -/
lemma sum_ch (e : Fin n → ZMod 2) :
    ∑ h : Fin n → ZMod 2, ch e h = if e = 0 then 2 ^ n else 0 := by
  classical
  unfold ch
  rw [← Fintype.prod_sum (f := fun i (a : ZMod 2) => sg (e i * a))]
  have hs : ∀ b : ZMod 2, ∑ a : ZMod 2, sg (b * a) = if b = 0 then 2 else 0 := by
    intro b
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hu, Finset.sum_pair (by decide)]
    rcases zmod2_cases b with rfl | rfl
    · simp [sg_zero]; norm_num
    · simp [sg_zero, sg_one]
  simp_rw [hs]
  by_cases he : e = 0
  · simp [he]
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- **THE EIGHT HALVES.** Things that are not negative, each with its pattern of signs: the sum of
their squares is at most the mean, over all half turns, of the squares of their signed sums. -/
theorem halves {J : Type*} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (e : J → Fin n → ZMod 2) :
    (2 : ℝ) ^ n * ∑ j, x j ^ 2 ≤ ∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j) ^ 2 := by
  classical
  have key : ∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j) ^ 2
      = ∑ i, ∑ j, x i * x j * (if e i + e j = 0 then (2 : ℝ) ^ n else 0) := by
    calc ∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j) ^ 2
        = ∑ h : Fin n → ZMod 2, ∑ i, ∑ j, x i * x j * ch (e i + e j) h := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [ch_add_left]; ring
      _ = ∑ i, ∑ j, x i * x j * ∑ h : Fin n → ZMod 2, ch (e i + e j) h := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ = _ := by simp_rw [sum_ch]
  rw [key, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hii : e i + e i = 0 := by funext a; exact CharTwo.add_self_eq_zero _
  calc (2 : ℝ) ^ n * x i ^ 2 = x i * x i * (if e i + e i = 0 then (2 : ℝ) ^ n else 0) := by
        rw [ite_eq_left hii]; ring
    _ ≤ _ := Finset.single_le_sum
        (f := fun j => x i * x j * (if e i + e j = 0 then (2 : ℝ) ^ n else 0))
        (fun j _ => mul_nonneg (mul_nonneg (hx i) (hx j)) (by split_ifs <;> positivity))
        (Finset.mem_univ i)

/-- Of the two ranges that a rising parabola leaves open, the small one. -/
lemma small_branch {α β γ q Q c : ℝ} (hα : 0 ≤ α) (hqQ : q ≤ Q) (h : q ≤ α * q ^ 2 + β * q + γ)
    (hQ : α * Q ^ 2 + β * Q + γ < Q) (hc : α * c ^ 2 + β * c + γ ≤ c) : q ≤ c := by
  by_contra hcon
  push Not at hcon
  have h1 : 0 ≤ (q - c) * (Q - q) := mul_nonneg (by linarith) (by linarith)
  have h2 : q ^ 2 ≤ (c + Q) * q - c * Q := by nlinarith
  have h3 : q ≤ α * ((c + Q) * q - c * Q) + β * q + γ := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hα]
  have hcQ : 0 < Q - c := by linarith
  have h4 : (Q - c) * (α * ((c + Q) * q - c * Q) + β * q + γ - q)
      = (Q - q) * (α * c ^ 2 + β * c + γ - c) + (q - c) * (α * Q ^ 2 + β * Q + γ - Q) := by ring
  have h5 : (Q - q) * (α * c ^ 2 + β * c + γ - c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h6 : (q - c) * (α * Q ^ 2 + β * Q + γ - Q) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h7 : 0 ≤ (Q - c) * (α * ((c + Q) * q - c * Q) + β * q + γ - q) :=
    mul_nonneg hcQ.le (by linarith)
  linarith

/-- How far the sum of the levels reaches, when the sum of their squares is known. -/
lemma reach {R q t : ℝ} (hq0 : 0 ≤ q) (h1 : (1 + R) ^ 2 ≤ (1 + q) * t ^ 4) :
    1 + R ≤ (1 + q / 2) * t ^ 2 := by
  have h2 : (1 + q) * t ^ 4 ≤ ((1 + q / 2) * t ^ 2) ^ 2 := by
    have h3 : (1 + q) * t ^ 4 ≤ (1 + q / 2) ^ 2 * t ^ 4 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg q]) (by positivity)
    calc (1 + q) * t ^ 4 ≤ (1 + q / 2) ^ 2 * t ^ 4 := h3
      _ = _ := by ring
  exact le_of_sq_le_sq (h1.trans h2) (by positivity)

lemma reach' {R q t : ℝ} (hR0 : 0 ≤ R) (hqR : q ≤ R) (h1 : (1 + R) ^ 2 ≤ (1 + q) * t ^ 4) :
    1 + R ≤ t ^ 4 := by
  have h3 : (1 + R) * (1 + R) ≤ (1 + R) * t ^ 4 := by
    calc (1 + R) * (1 + R) = (1 + R) ^ 2 := by ring
      _ ≤ (1 + q) * t ^ 4 := h1
      _ ≤ (1 + R) * t ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- The two inequalities of one doubling, made linear in the unknown sum of squares. -/
lemma linear_form {N a r c R q M : ℝ} (hN : 1 ≤ N) (hr : 0 ≤ r) (hc : 0 ≤ c) (ha0 : 0 ≤ a)
    (haM : a ≤ M) (hR0 : 0 ≤ R) (hq0 : 0 ≤ q)
    (h1 : 1 + R ≤ (1 + q / 2) * (1 + r * a) ^ 2)
    (h2 : N * q ≤ R ^ 2 + (N - 1) *
      (c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2)) ^ 2) :
    R ≤ (2 * r + r ^ 2 * M) * a + (1 + r * M) ^ 2 / 2 * q ∧
    N * q ≤ ((2 * r + r ^ 2 * M) * a + (1 + r * M) ^ 2 / 2 * q) ^ 2
      + (N - 1) * ((c + c ^ 2 * M ^ 2 / 2) * M * a + (1 + c * M ^ 2) / 2 * q) ^ 2 := by
  have hM : 0 ≤ M := ha0.trans haM
  have ha2 : a ^ 2 ≤ M * a := by rw [sq]; exact mul_le_mul_of_nonneg_right haM ha0
  have b1 : (1 + r * a) ^ 2 - 1 ≤ (2 * r + r ^ 2 * M) * a := by
    have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg r)
    linarith [this, (by ring : (1 + r * a) ^ 2 - 1 = 2 * r * a + r ^ 2 * a ^ 2),
      (by ring : (2 * r + r ^ 2 * M) * a = 2 * r * a + r ^ 2 * (M * a))]
  have b2 : (1 + r * a) ^ 2 / 2 ≤ (1 + r * M) ^ 2 / 2 := by gcongr
  have e4 : R ≤ (2 * r + r ^ 2 * M) * a + (1 + r * M) ^ 2 / 2 * q := by
    have := mul_le_mul_of_nonneg_right b2 hq0
    linarith [this, (by ring : (1 + q / 2) * (1 + r * a) ^ 2
      = (1 + r * a) ^ 2 + (1 + r * a) ^ 2 / 2 * q)]
  have b3 : c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 ≤ (c + c ^ 2 * M ^ 2 / 2) * M * a := by
    have h5 : a ^ 4 ≤ M ^ 3 * a := by
      calc a ^ 4 = a ^ 3 * a := by ring
        _ ≤ M ^ 3 * a := by gcongr
    have h6 := mul_le_mul_of_nonneg_left ha2 hc
    have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg c)
    linarith [h6, h7, (by ring : (c * a ^ 2) ^ 2 / 2 = c ^ 2 * a ^ 4 / 2),
      (by ring : (c + c ^ 2 * M ^ 2 / 2) * M * a = c * (M * a) + c ^ 2 * (M ^ 3 * a) / 2)]
  have b4 : (1 + c * a ^ 2) / 2 ≤ (1 + c * M ^ 2) / 2 := by gcongr
  have e5 : c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2)
      ≤ (c + c ^ 2 * M ^ 2 / 2) * M * a + (1 + c * M ^ 2) / 2 * q := by
    have := mul_le_mul_of_nonneg_right b4 hq0
    linarith [this, (by ring : q / 2 * (1 + c * a ^ 2) = (1 + c * a ^ 2) / 2 * q)]
  refine ⟨e4, h2.trans (add_le_add (by gcongr) (mul_le_mul_of_nonneg_left ?_ (by linarith)))⟩
  gcongr

/-- One doubling of a side of the slice, in numbers. -/
lemma num_step {N a r c rr cc Q R q M A0 B0 A1 B1 : ℝ} (hN : 1 ≤ N) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hR0 : 0 ≤ R) (hq0 : 0 ≤ q) (hqR : q ≤ R)
    (h1 : (1 + R) ^ 2 ≤ (1 + q) * (1 + r * a) ^ 4)
    (h2 : N * q ≤ R ^ 2 + (N - 1) *
      (c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2)) ^ 2)
    (dA0 : A0 = 2 * r + r ^ 2 * M) (dB0 : B0 = (1 + r * M) ^ 2 / 2)
    (dA1 : A1 = (c + c ^ 2 * M ^ 2 / 2) * M) (dB1 : B1 = (1 + c * M ^ 2) / 2)
    (g1 : (B0 ^ 2 + (N - 1) * B1 ^ 2) / N * cc ^ 2 * M ^ 2
      + 2 * (A0 * B0 + (N - 1) * A1 * B1) / N * cc * M + (A0 ^ 2 + (N - 1) * A1 ^ 2) / N ≤ cc)
    (g2 : (1 + r * M) ^ 4 - 1 ≤ Q)
    (g3 : (B0 ^ 2 + (N - 1) * B1 ^ 2) / N * Q ^ 2 + 2 * (A0 * B0 + (N - 1) * A1 * B1) / N * M * Q
      + (A0 ^ 2 + (N - 1) * A1 ^ 2) / N * M ^ 2 < Q)
    (g4 : A0 + B0 * cc * M ≤ rr) (hcc : 0 ≤ cc) :
    q ≤ cc * a ^ 2 ∧ R ≤ rr * a := by
  have hM : 0 ≤ M := ha0.trans haM
  have hN0 : 0 < N := by linarith
  have hN1 : 0 ≤ N - 1 := by linarith
  have hra : 0 ≤ r * a := mul_nonneg hr ha0
  have hrM : 0 ≤ r * M := mul_nonneg hr hM
  have e3 : q ≤ Q := by
    have e2 := reach' hR0 hqR h1
    have h4 : (1 + r * a) ^ 4 ≤ (1 + r * M) ^ 4 := by gcongr
    linarith
  obtain ⟨e4, e6⟩ := linear_form hN hr hc ha0 haM hR0 hq0 (reach hq0 h1) h2
  rw [← dA0, ← dB0] at e4 e6
  rw [← dA1, ← dB1] at e6
  have hA0 : 0 ≤ A0 := by rw [dA0]; positivity
  have hB0 : 0 ≤ B0 := by rw [dB0]; positivity
  have hA1 : 0 ≤ A1 := by rw [dA1]; positivity
  have hB1 : 0 ≤ B1 := by rw [dB1]; positivity
  clear dA0 dB0 dA1 dB1 h1 h2 g2
  have e7 : q ≤ (B0 ^ 2 + (N - 1) * B1 ^ 2) / N * q ^ 2
      + (2 * (A0 * B0 + (N - 1) * A1 * B1) / N * a) * q
      + (A0 ^ 2 + (N - 1) * A1 ^ 2) / N * a ^ 2 := by
    have h8 : (B0 ^ 2 + (N - 1) * B1 ^ 2) / N * q ^ 2
      + (2 * (A0 * B0 + (N - 1) * A1 * B1) / N * a) * q
      + (A0 ^ 2 + (N - 1) * A1 ^ 2) / N * a ^ 2
      = ((A0 * a + B0 * q) ^ 2 + (N - 1) * (A1 * a + B1 * q) ^ 2) / N := by
      field_simp; ring
    rw [h8, le_div_iff₀ hN0]; linarith
  have pα : 0 ≤ (B0 ^ 2 + (N - 1) * B1 ^ 2) / N := by positivity
  have pβ : 0 ≤ 2 * (A0 * B0 + (N - 1) * A1 * B1) / N := by positivity
  have pγ : 0 ≤ (A0 ^ 2 + (N - 1) * A1 ^ 2) / N := by positivity
  generalize (B0 ^ 2 + (N - 1) * B1 ^ 2) / N = α at *
  generalize 2 * (A0 * B0 + (N - 1) * A1 * B1) / N = β at *
  generalize (A0 ^ 2 + (N - 1) * A1 ^ 2) / N = γ at *
  have hQ0 : 0 ≤ Q := hq0.trans e3
  have r1 : q ≤ cc * a ^ 2 := by
    refine small_branch pα e3 e7 ?_ ?_
    · have t1 : β * a * Q ≤ β * M * Q := by gcongr
      have t2 : γ * a ^ 2 ≤ γ * M ^ 2 := by gcongr
      linarith
    · have t3 : α * (cc * a ^ 2) ^ 2 + β * a * (cc * a ^ 2) + γ * a ^ 2
          = (α * cc ^ 2 * a ^ 2 + β * cc * a + γ) * a ^ 2 := by ring
      rw [t3]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ g1) (sq_nonneg a)
      have t4 : α * cc ^ 2 * a ^ 2 ≤ α * cc ^ 2 * M ^ 2 := by gcongr
      have t5 : β * cc * a ≤ β * cc * M := by gcongr
      linarith
  refine ⟨r1, e4.trans ?_⟩
  have t6 : B0 * q ≤ B0 * cc * M * a := by
    calc B0 * q ≤ B0 * (cc * a ^ 2) := mul_le_mul_of_nonneg_left r1 hB0
      _ = B0 * cc * a * a := by ring
      _ ≤ B0 * cc * M * a := by gcongr
  have t7 : (A0 + B0 * cc * M) * a ≤ rr * a := mul_le_mul_of_nonneg_right g4 ha0
  linarith [t6, t7, (by ring : (A0 + B0 * cc * M) * a = A0 * a + B0 * cc * M * a)]

/-- the part of a sum of squares, or of fourth powers, that lies under the top -/
lemma under_top {J : Type*} [Fintype J] [DecidableEq J] (f : J → ℝ) (j0 : J) :
    ∑ j, f j = f j0 + ∑ j ∈ univ.erase j0, f j := (Finset.add_sum_erase _ _ (mem_univ j0)).symm

set_option maxHeartbeats 1000000 in
-- one long estimate, kept in one piece: more steps than the default allows
/-- **ONE DOUBLING OF ONE SIDE.** `y`: the levels of the smaller slice, `x`: those of the slice with
one side doubled, each with its pattern of signs under the half turns. -/
theorem one_step {J J' : Type*} [Fintype J] [Fintype J'] {n : ℕ} (x : J → ℝ) (y : J' → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i) (e : J → Fin n → ZMod 2)
    (hsq : ∑ j, x j ^ 2 = ∑ i, y i ^ 4) (hlin : ∑ j, x j ≤ (∑ i, y i) ^ 2)
    (hskew : ∀ h : Fin n → ZMod 2, h ≠ 0 → ∃ s : J' → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * y i ^ 2 ∧ ∑ j, ch (e j) h * x j = ∑ i, s i * y i ^ 2)
    (i0 : J') (hpos : 0 < y i0) {ρ κ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∑ i, y i ≤ y i0 * (1 + ρ)) (hκ : ∑ i, y i ^ 2 ≤ y i0 ^ 2 * (1 + κ))
    (hκ1 : κ ≤ 1 / 20) (hρ4 : (1 + ρ) ^ 4 ≤ 13 / 5) :
    ∃ j0, 0 < x j0 ∧ ∃ R q : ℝ, ∑ j, x j = x j0 * (1 + R) ∧
      ∑ j, x j ^ 2 = x j0 ^ 2 * (1 + q) ∧ 0 ≤ R ∧ 0 ≤ q ∧ q ≤ R ∧
      (1 + R) ^ 2 ≤ (1 + q) * (1 + ρ) ^ 4 ∧
      2 ^ n * q ≤ R ^ 2 + (2 ^ n - 1) * (κ + κ ^ 2 / 2 + q / 2 * (1 + κ)) ^ 2 := by
  classical
  -- what lies under the top of the smaller slice
  set L := y i0 ^ 2 with hL
  have hL0 : 0 < L := by positivity
  have uy : ∑ i ∈ univ.erase i0, y i ^ 2 ≤ L * κ := by
    have := under_top (fun i => y i ^ 2) i0
    nlinarith
  have uy0 : 0 ≤ ∑ i ∈ univ.erase i0, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hκ0 : 0 ≤ κ := by
    by_contra hneg; push Not at hneg
    have : L * κ < 0 := mul_neg_of_pos_of_neg hL0 hneg
    linarith
  have uy4 : ∑ i, y i ^ 4 ≤ L ^ 2 * (1 + κ ^ 2) := by
    have h1 := under_top (fun i => y i ^ 4) i0
    have h2 : ∑ i ∈ univ.erase i0, y i ^ 4 ≤ (∑ i ∈ univ.erase i0, y i ^ 2) ^ 2 := by
      have h3 := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ.erase i0) (f := fun i => y i ^ 2)
        (fun i _ => sq_nonneg _)
      refine le_trans (le_of_eq ?_) h3
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (∑ i ∈ univ.erase i0, y i ^ 2) ^ 2 ≤ (L * κ) ^ 2 := by gcongr
    have h5 : y i0 ^ 4 = L ^ 2 := by rw [hL]; ring
    rw [h1, h5]; nlinarith
  have uy4' : L ^ 2 ≤ ∑ i, y i ^ 4 := by
    have h5 : y i0 ^ 4 = L ^ 2 := by rw [hL]; ring
    rw [← h5]
    exact Finset.single_le_sum (f := fun i => y i ^ 4) (fun i _ => by positivity) (mem_univ i0)
  -- the top of the larger slice
  have hsum2 : 0 < ∑ j, x j ^ 2 := by rw [hsq]; exact lt_of_lt_of_le (by positivity) uy4'
  have hne : (univ : Finset J).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hsum2; simp at hsum2
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image univ x hne
  have hl0 : 0 < x j0 := by
    rcases (hx j0).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ∑ j, x j ^ 2 = 0 := Finset.sum_eq_zero fun j hj => by
        have h1 : x j = 0 := le_antisymm (by rw [h]; exact hj0 j hj) (hx j)
        rw [h1]; ring
      linarith
  set l := x j0 with hl
  refine ⟨j0, hl0, (∑ j, x j) / l - 1, (∑ j, x j ^ 2) / l ^ 2 - 1, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  set R := (∑ j, x j) / l - 1 with hR
  set q := (∑ j, x j ^ 2) / l ^ 2 - 1 with hq
  have sR : ∑ j, x j = l * (1 + R) := by rw [hR]; field_simp; ring
  have sq2 : ∑ j, x j ^ 2 = l ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have tR : ∑ j ∈ univ.erase j0, x j = l * R := by
    have := under_top x j0; rw [sR] at this; linarith
  have tq : ∑ j ∈ univ.erase j0, x j ^ 2 = l ^ 2 * q := by
    have := under_top (fun j => x j ^ 2) j0; rw [sq2] at this; linarith
  have hR0 : 0 ≤ R := by
    have h1 : 0 ≤ l * R := by rw [← tR]; exact Finset.sum_nonneg fun j _ => hx j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ l ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hqR : q ≤ R := by
    have h1 : l ^ 2 * q ≤ l * (l * R) := by
      rw [← tq, ← tR, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hj0 j (mem_univ j)) (hx j)
    have h2 : l ^ 2 * q ≤ l ^ 2 * R := by linarith [(by ring : l * (l * R) = l ^ 2 * R)]
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- the two tops against each other
  have k1 : L ^ 2 ≤ l ^ 2 * (1 + q) := by rw [← sq2, hsq]; exact uy4'
  have k2 : l ^ 2 ≤ L ^ 2 * (1 + κ ^ 2) := by
    have h1 : l ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j0)
    rw [hsq] at h1; exact h1.trans uy4
  have k3 : l * (1 + R) ≤ L * (1 + ρ) ^ 2 := by
    rw [← sR]
    refine hlin.trans ?_
    calc (∑ i, y i) ^ 2 ≤ (y i0 * (1 + ρ)) ^ 2 := by
          have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
          gcongr
      _ = L * (1 + ρ) ^ 2 := by rw [hL]; ring
  have k4 : (1 + R) ^ 2 ≤ (1 + q) * (1 + ρ) ^ 4 := by
    have h1 : l ^ 2 * (1 + R) ^ 2 ≤ l ^ 2 * ((1 + q) * (1 + ρ) ^ 4) := by
      calc l ^ 2 * (1 + R) ^ 2 = (l * (1 + R)) ^ 2 := by ring
        _ ≤ (L * (1 + ρ) ^ 2) ^ 2 := by gcongr
        _ = L ^ 2 * (1 + ρ) ^ 4 := by ring
        _ ≤ l ^ 2 * (1 + q) * (1 + ρ) ^ 4 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have k5 : 1 + R ≤ 13 / 5 := (reach' hR0 hqR k4).trans hρ4
  have k6 : L ≤ l * (1 + q / 2) := by
    have h1 : L ^ 2 ≤ (l * (1 + q / 2)) ^ 2 := by
      calc L ^ 2 ≤ l ^ 2 * (1 + q) := k1
        _ ≤ l ^ 2 * (1 + q / 2) ^ 2 := by gcongr; nlinarith [sq_nonneg q]
        _ = _ := by ring
    exact le_of_sq_le_sq h1 (by positivity)
  have k7 : l * (1 - κ ^ 2 / 2) ≤ L := by
    have h0 : (1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2) ≤ 1 := by
      have : (1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2) = 1 - κ ^ 4 * (3 / 4 - κ ^ 2 / 4) := by ring
      rw [this]
      have h3 : κ ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ κ ^ 4 * (3 / 4 - κ ^ 2 / 4) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h1 : (l * (1 - κ ^ 2 / 2)) ^ 2 ≤ L ^ 2 := by
      calc (l * (1 - κ ^ 2 / 2)) ^ 2 = l ^ 2 * (1 - κ ^ 2 / 2) ^ 2 := by ring
        _ ≤ L ^ 2 * (1 + κ ^ 2) * (1 - κ ^ 2 / 2) ^ 2 := by gcongr
        _ = L ^ 2 * ((1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2)) := by ring
        _ ≤ L ^ 2 * 1 := by gcongr
        _ = L ^ 2 := by ring
    exact le_of_sq_le_sq h1 hL0.le
  -- a box with a half turn weighs almost what the vacuum weighs
  have sk : ∀ h : Fin n → ZMod 2, h ≠ 0 →
      L * (1 - κ) ≤ ∑ j, ch (e j) h * x j ∧ ∑ j, ch (e j) h * x j ≤ L * (1 + κ) := by
    intro h hh
    obtain ⟨s, hs, hs0, hsE⟩ := hskew h hh
    have h1 := under_top (fun i => s i * y i ^ 2) i0
    have h2 : |∑ i ∈ univ.erase i0, s i * y i ^ 2| ≤ L * κ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) uy)
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hs i with h3 | h3 <;> rw [h3] <;> simp
    obtain ⟨h4, h5⟩ := abs_le.mp h2
    rw [hsE]
    rcases hs i0 with h3 | h3
    · rw [h3, one_mul, ← hL] at h1
      constructor <;> nlinarith
    · exfalso
      rw [h3, ← hL] at h1
      nlinarith
  -- the top is the same everywhere: no half turn changes its sign
  have hvac : ∀ h : Fin n → ZMod 2, ch (e j0) h = 1 := by
    intro h
    by_cases hh : h = 0
    · rw [hh, ch_zero_right]
    rcases ch_eq (e j0) h with h1 | h1
    · exact h1
    · exfalso
      have h2 := under_top (fun j => ch (e j) h * x j) j0
      rw [h1] at h2
      have h3 : ∑ j ∈ univ.erase j0, ch (e j) h * x j ≤ l * R := by
        rw [← tR]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases ch_eq (e j) h with h4 | h4 <;> rw [h4] <;> linarith [hx j]
      have h5 := (sk h hh).1
      have h6 : l * (1 - κ ^ 2 / 2) * (1 - κ) ≤ L * (1 - κ) :=
        mul_le_mul_of_nonneg_right k7 (by linarith)
      have h7 : l * ((1 - κ ^ 2 / 2) * (1 - κ)) ≤ l * (R - 1) := by
        have : l * (1 - κ ^ 2 / 2) * (1 - κ) = l * ((1 - κ ^ 2 / 2) * (1 - κ)) := by ring
        rw [← hl] at h2
        linarith
      have h8 := le_of_mul_le_mul_left h7 hl0
      nlinarith
  refine ⟨hR0, hq0, hqR, k4, ?_⟩
  -- the eight halves, for what lies under the top
  set m := κ + κ ^ 2 / 2 + q / 2 * (1 + κ) with hm
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hh := halves (fun j => if j = j0 then 0 else x j)
    (fun j => by split_ifs; exacts [le_rfl, hx j]) e
  have a1 : ∑ j, (if j = j0 then 0 else x j) ^ 2 = l ^ 2 * q := by
    rw [← tq, under_top _ j0]
    simp only [ite_true]
    rw [zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have a2 : ∀ h : Fin n → ZMod 2, ∑ j, ch (e j) h * (if j = j0 then 0 else x j)
      = ∑ j, ch (e j) h * x j - l := by
    intro h
    rw [under_top (fun j => ch (e j) h * x j) j0, under_top _ j0]
    simp only [ite_true, mul_zero, zero_add]
    rw [hvac h, one_mul, ← hl]
    have : ∑ j ∈ univ.erase j0, ch (e j) h * (if j = j0 then 0 else x j)
        = ∑ j ∈ univ.erase j0, ch (e j) h * x j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [this]; ring
  rw [a1] at hh
  simp_rw [a2] at hh
  have a3 : ∀ h : Fin n → ZMod 2, h ≠ 0 → (∑ j, ch (e j) h * x j - l) ^ 2 ≤ (l * m) ^ 2 := by
    intro h hne0
    obtain ⟨h1, h2⟩ := sk h hne0
    refine sq_le_sq' ?_ ?_
    · have h6 : l * (1 - κ ^ 2 / 2) * (1 - κ) ≤ L * (1 - κ) :=
        mul_le_mul_of_nonneg_right k7 (by linarith)
      have h7 : l * (1 - κ ^ 2 / 2) * (1 - κ) - l = -(l * (κ + κ ^ 2 / 2 - κ ^ 3 / 2)) := by ring
      have h8 : l * (κ + κ ^ 2 / 2 - κ ^ 3 / 2) ≤ l * m := by
        refine mul_le_mul_of_nonneg_left ?_ hl0.le
        have : 0 ≤ q / 2 * (1 + κ) := by positivity
        have : 0 ≤ κ ^ 3 := by positivity
        rw [hm]; linarith
      linarith
    · have h6 : L * (1 + κ) ≤ l * (1 + q / 2) * (1 + κ) := by gcongr
      have h7 : l * (1 + q / 2) * (1 + κ) - l = l * (κ + q / 2 * (1 + κ)) := by ring
      have h8 : l * (κ + q / 2 * (1 + κ)) ≤ l * m := by
        refine mul_le_mul_of_nonneg_left ?_ hl0.le
        rw [hm]; linarith [sq_nonneg κ]
      linarith
  have a4 : ∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j - l) ^ 2
      ≤ l ^ 2 * (R ^ 2 + (2 ^ n - 1) * m ^ 2) := by
    rw [under_top _ (0 : Fin n → ZMod 2)]
    have h1 : (∑ j, ch (e j) (0 : Fin n → ZMod 2) * x j - l) ^ 2 = l ^ 2 * R ^ 2 := by
      simp_rw [ch_zero_right, one_mul]; rw [sR]; ring
    have h2 : ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), (∑ j, ch (e j) h * x j - l) ^ 2
        ≤ ∑ _h ∈ univ.erase (0 : Fin n → ZMod 2), (l * m) ^ 2 :=
      Finset.sum_le_sum fun h hh0 => a3 h (Finset.ne_of_mem_erase hh0)
    have h3 : ((univ.erase (0 : Fin n → ZMod 2)).card : ℝ) = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_two_pow)]
      push_cast; ring
    rw [Finset.sum_const, nsmul_eq_mul, h3] at h2
    rw [h1]
    calc l ^ 2 * R ^ 2 + _ ≤ l ^ 2 * R ^ 2 + (2 ^ n - 1) * (l * m) ^ 2 := by gcongr
      _ = _ := by ring
  have a5 : l ^ 2 * (2 ^ n * q) ≤ l ^ 2 * (R ^ 2 + (2 ^ n - 1) * m ^ 2) := by
    calc l ^ 2 * (2 ^ n * q) = 2 ^ n * (l ^ 2 * q) := by ring
      _ ≤ _ := hh.trans a4
  exact le_of_mul_le_mul_left a5 (by positivity)

/-- What the memory of the first box says about its levels. -/
lemma start {a q A : ℝ} (ha0 : 0 ≤ a) (hq0 : 0 ≤ q) (hqa : q ≤ a) (hqa2 : q ≤ a ^ 2)
    (hA : A = 2 * Real.log (1 + a) - Real.log (1 + q)) (hA1 : A ≤ 21 / 200) :
    a ≤ 557 / 10000 ∧ 189 / 100 * a ≤ A := by
  have h1 : 2 * a / (a + 2) ≤ Real.log (1 + a) := Real.le_log_one_add_of_nonneg ha0
  have h2 : Real.log (1 + q) ≤ Real.log (1 + a) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith); linarith
  have h4 : a ≤ 111 / 1000 := by
    have h5 : 2 * a / (a + 2) ≤ 21 / 200 := by linarith
    rw [div_le_iff₀ (by linarith)] at h5; linarith
  have h6 : 4 * a / (a + 2) - a ^ 2 ≤ A := by
    have : 4 * a / (a + 2) = 2 * (2 * a / (a + 2)) := by ring
    rw [this, hA]; linarith
  have h7 : a ≤ 557 / 10000 := by
    have h8 : 4 * a / (a + 2) ≤ 21 / 200 + a ^ 2 := by linarith
    rw [div_le_iff₀ (by linarith)] at h8
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.mpr hcon.le) (sub_nonneg.mpr h4),
      mul_nonneg ha0 (sub_nonneg.mpr h4),
      mul_nonneg (mul_nonneg ha0 ha0) (sub_nonneg.mpr h4)]
  refine ⟨h7, le_trans ?_ h6⟩
  have h9 : 19458 / 10000 * a ≤ 4 * a / (a + 2) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
-- three doublings with their numbers in one piece: more steps than the default allows
/-- **THE DOUBLING LAW WITH ALL ITS HALF TURNS, FOR LEVELS.** `x0`: the levels of the slice whose
sides are all short, `x1`, `x2`, `x3`: those of the slices with one, two and three sides doubled. -/
theorem law_of_levels {J0 J1 J2 J3 : Type*} [Fintype J0] [Fintype J1] [Fintype J2] [Fintype J3]
    (x0 : J0 → ℝ) (x1 : J1 → ℝ) (x2 : J2 → ℝ) (x3 : J3 → ℝ)
    (p0 : ∀ j, 0 ≤ x0 j) (p1 : ∀ j, 0 ≤ x1 j) (p2 : ∀ j, 0 ≤ x2 j) (p3 : ∀ j, 0 ≤ x3 j)
    (e1 : J1 → Fin 1 → ZMod 2) (e2 : J2 → Fin 2 → ZMod 2) (e3 : J3 → Fin 3 → ZMod 2)
    (hpos : 0 < ∑ j, x0 j)
    (sq1 : ∑ j, x1 j ^ 2 = ∑ i, x0 i ^ 4) (sq2 : ∑ j, x2 j ^ 2 = ∑ i, x1 i ^ 4)
    (sq3 : ∑ j, x3 j ^ 2 = ∑ i, x2 i ^ 4)
    (l1 : ∑ j, x1 j ≤ (∑ i, x0 i) ^ 2) (l2 : ∑ j, x2 j ≤ (∑ i, x1 i) ^ 2)
    (l3 : ∑ j, x3 j ≤ (∑ i, x2 i) ^ 2)
    (s1 : ∀ h : Fin 1 → ZMod 2, h ≠ 0 → ∃ s : J0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x0 i ^ 2 ∧ ∑ j, ch (e1 j) h * x1 j = ∑ i, s i * x0 i ^ 2)
    (s2 : ∀ h : Fin 2 → ZMod 2, h ≠ 0 → ∃ s : J1 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x1 i ^ 2 ∧ ∑ j, ch (e2 j) h * x2 j = ∑ i, s i * x1 i ^ 2)
    (s3 : ∀ h : Fin 3 → ZMod 2, h ≠ 0 → ∃ s : J2 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x2 i ^ 2 ∧ ∑ j, ch (e3 j) h * x3 j = ∑ i, s i * x2 i ^ 2)
    (hA : 2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) ≤ 21 / 200) :
    2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4)
      ≤ 19 / 2 * (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2)) ^ 2 := by
  classical
  set A := 2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) with hAdef
  -- the first slice
  have hne : (univ : Finset J0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hpos; simp at hpos
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ x0 hne
  have hl0 : 0 < x0 i0 := by
    by_contra hneg; push Not at hneg
    have : ∑ j, x0 j ≤ 0 := Finset.sum_nonpos fun j hj => (hi0 j hj).trans hneg
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (∑ j, x0 j) / x0 i0 - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ j, x0 j ^ 2) / x0 i0 ^ 2 - 1 := ⟨_, rfl⟩
  have sa : ∑ j, x0 j = x0 i0 * (1 + a) := by rw [ha]; field_simp; ring
  have sq : ∑ j, x0 j ^ 2 = x0 i0 ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have ta : ∑ j ∈ univ.erase i0, x0 j = x0 i0 * a := by
    have := under_top x0 i0; rw [sa] at this; linarith
  have tq : ∑ j ∈ univ.erase i0, x0 j ^ 2 = x0 i0 ^ 2 * q := by
    have := under_top (fun j => x0 j ^ 2) i0; rw [sq] at this; linarith
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ x0 i0 * a := by rw [← ta]; exact Finset.sum_nonneg fun j _ => p0 j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ x0 i0 ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hqa : q ≤ a := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 * (x0 i0 * a) := by
      rw [← tq, ← ta, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [_root_.sq]; exact mul_le_mul_of_nonneg_right (hi0 j (mem_univ j)) (p0 j)
    have h2 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a := by
      linarith [(by ring : x0 i0 * (x0 i0 * a) = x0 i0 ^ 2 * a)]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hqa2 : q ≤ a ^ 2 := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a ^ 2 := by
      rw [← tq]
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => p0 j).trans (le_of_eq ?_)
      rw [ta]; ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hAe : A = 2 * Real.log (1 + a) - Real.log (1 + q) := by
    rw [hAdef, sa, sq, Real.log_mul hl0.ne' (by linarith),
      Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast; ring
  obtain ⟨haM, hAa⟩ := start ha0 hq0 hqa hqa2 hAe hA
  have haM2 : a ^ 2 ≤ (557 / 10000) ^ 2 := by gcongr
  -- one side
  obtain ⟨j1, hj1, R1, q1, sR1, sq1', hR1, hq1, hqR1, h11, h12⟩ :=
    one_step x1 x0 p1 p0 e1 sq1 l1 s1 i0 hl0 (ρ := 1 * a) (κ := 1 * a ^ 2) (by linarith)
      (by rw [sa]; linarith) (by rw [sq]; gcongr; linarith) (by nlinarith)
      (by
        have : (1 + 1 * a) ^ 4 ≤ (1 + 1 * (557 / 10000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  obtain ⟨w1, v1⟩ := num_step (N := 2 ^ 1) (r := 1) (c := 1) (rr := 213 / 100) (cc := 228 / 100)
    (Q := 1 / 4) (M := 557 / 10000) (by norm_num) (by norm_num) (by norm_num) ha0 haM hR1 hq1 hqR1
    h11 h12 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- two sides
  obtain ⟨j2, hj2, R2, q2, sR2, sq2', hR2, hq2, hqR2, h21, h22⟩ :=
    one_step x2 x1 p2 p1 e2 sq2 l2 s2 j1 hj1 (ρ := 213 / 100 * a) (κ := 228 / 100 * a ^ 2)
      (by positivity) (by rw [sR1]; gcongr) (by rw [sq1']; gcongr) (by nlinarith)
      (by
        have : (1 + 213 / 100 * a) ^ 4 ≤ (1 + 213 / 100 * (557 / 10000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  obtain ⟨w2, v2⟩ := num_step (N := 2 ^ 2) (r := 213 / 100) (c := 228 / 100) (rr := 472 / 100)
    (cc := 562 / 100) (Q := 3 / 5) (M := 557 / 10000) (by norm_num) (by norm_num) (by norm_num)
    ha0 haM hR2 hq2 hqR2 h21 h22 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  -- three sides
  obtain ⟨j3, hj3, R3, q3, sR3, sq3', hR3, hq3, hqR3, h31, h32⟩ :=
    one_step x3 x2 p3 p2 e3 sq3 l3 s3 j2 hj2 (ρ := 472 / 100 * a) (κ := 562 / 100 * a ^ 2)
      (by positivity) (by rw [sR2]; gcongr) (by rw [sq2']; gcongr) (by nlinarith)
      (by
        have : (1 + 472 / 100 * a) ^ 4 ≤ (1 + 472 / 100 * (557 / 10000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  obtain ⟨w3, v3⟩ := num_step (N := 2 ^ 3) (r := 472 / 100) (c := 562 / 100) (rr := 12)
    (cc := 169 / 10) (Q := 8 / 5) (M := 557 / 10000) (by norm_num) (by norm_num) (by norm_num)
    ha0 haM hR3 hq3 hqR3 h31 h32 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  -- the doubling of the time
  have t1 : (x3 j3 ^ 2) ^ 2 ≤ ∑ j, x3 j ^ 4 := by
    have := Finset.single_le_sum (f := fun j => x3 j ^ 4) (fun j _ => by positivity) (mem_univ j3)
    refine le_trans (le_of_eq ?_) this; ring
  have t2 : 2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4) ≤ 2 * Real.log (1 + q3) := by
    have h1 := Real.log_le_log (by positivity) t1
    rw [Real.log_pow] at h1
    rw [sq3', Real.log_mul (by positivity) (by linarith)]
    push_cast at h1; linarith
  have t3 : Real.log (1 + q3) ≤ q3 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q3 by linarith); linarith
  have t4 : (189 / 100 * a) ^ 2 ≤ A ^ 2 := by gcongr
  nlinarith

end Halves

/-! ## Levels, each with its signs -/

section Signs

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- the part of the slice's states that carries the pattern `e` -/
def part (P : (Fin n → ZMod 2) → Matrix ι ι ℝ) (e : Fin n → ZMod 2) : Matrix ι ι ℝ :=
  (2 ^ n : ℝ)⁻¹ • ∑ h : Fin n → ZMod 2, ch e h • P h

/-- **LEVELS WITH THEIR SIGNS.** A transfer matrix that is not negative, and half turns that are
their own inverses and commute with it: there is one list of levels, each with a pattern of signs,
that gives the trace of every power with every half turn put in. -/
theorem levels_with_signs (T : Matrix ι ι ℝ) (hT : T.PosSemidef)
    (P : (Fin n → ZMod 2) → Matrix ι ι ℝ)
    (hPadd : ∀ h k, P (h + k) = P h * P k) (hPT : ∀ h, (P h)ᵀ = P h)
    (hcomm : ∀ h, P h * T = T * P h) :
    ∃ lam : (Fin n → ZMod 2) × ι → ℝ, (∀ j, 0 ≤ lam j) ∧
      ∀ m : ℕ, 0 < m → ∀ h, (T ^ m * P h).trace = ∑ j, ch j.1 h * lam j ^ m := by
  classical
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  have h2' : ∀ k : Fin n → ZMod 2, k + k = 0 := fun k => by
    funext a; exact CharTwo.add_self_eq_zero _
  have cc : ∀ e k : Fin n → ZMod 2, ch e k * ch e k = 1 := fun e k => by
    rw [← ch_add_right, h2' k, ch_zero_right]
  -- the parts
  have pT : ∀ e, (part P e)ᴴ = part P e := by
    intro e
    rw [conjTranspose_eq_transpose_of_trivial, part, transpose_smul, transpose_sum]
    simp_rw [transpose_smul, hPT]
  have pc : ∀ e, part P e * T = T * part P e := by
    intro e
    rw [part, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, hcomm]
  have ph : ∀ e k, P k * part P e = ch e k • part P e := by
    intro e k
    have h1 : P k * ∑ h : Fin n → ZMod 2, ch e h • P h
        = ch e k • ∑ h : Fin n → ZMod 2, ch e h • P h := by
      rw [Finset.mul_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft k)]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h4 : P k * P (k + h) = P h := by rw [← hPadd, ← add_assoc, h2' k, zero_add]
      simp only [Equiv.coe_addLeft]
      rw [Matrix.mul_smul, h4, ch_add_right, smul_smul]
    rw [part, Matrix.mul_smul, h1, smul_comm]
  have pp : ∀ e, part P e * part P e = part P e := by
    intro e
    have h1 : part P e * part P e
        = (2 ^ n : ℝ)⁻¹ • ∑ h : Fin n → ZMod 2, ch e h • (P h * part P e) := by
      conv_lhs => rw [part]
      rw [Matrix.smul_mul, Finset.sum_mul]
      simp_rw [Matrix.smul_mul]
      rfl
    rw [h1]
    simp_rw [ph, smul_smul, cc, one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ h2, one_smul]
  have pinv : ∀ h, ∑ e : Fin n → ZMod 2, ch e h • part P e = P h := by
    intro h
    simp_rw [part, smul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h3 : ∀ k, ∑ e : Fin n → ZMod 2, (ch e h * (2 ^ n : ℝ)⁻¹ * ch e k) • P k
        = if k = h then P k else 0 := by
      intro k
      rw [← Finset.sum_smul]
      have h4 : ∑ e : Fin n → ZMod 2, ch e h * (2 ^ n : ℝ)⁻¹ * ch e k
          = (2 ^ n : ℝ)⁻¹ * ∑ e : Fin n → ZMod 2, ch (h + k) e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [ch_symm (h + k) e, ch_add_right]; ring
      rw [h4, sum_ch]
      by_cases hk : k = h
      · rw [ite_eq_left hk, hk, h2' h, ite_eq_left rfl, inv_mul_cancel₀ h2, one_smul]
      · have h5 : h + k ≠ 0 := by
          intro h6
          apply hk
          have := congrArg (h + ·) h6
          simp only [← add_assoc, h2' h, zero_add, add_zero] at this
          exact this
        rw [ite_eq_right hk, ite_eq_right h5, mul_zero, zero_smul]
    simp_rw [h3]
    rw [Finset.sum_ite_eq' univ h]
    simp
  -- each part of the transfer matrix
  have hB : ∀ e, (part P e * T * (part P e)ᴴ).PosSemidef := fun e =>
    hT.mul_mul_conjTranspose_same (part P e)
  have hBe : ∀ e, part P e * T * (part P e)ᴴ = T * part P e := by
    intro e; rw [pT, pc, Matrix.mul_assoc, pp]
  have hBp : ∀ e m, 0 < m → (part P e * T * (part P e)ᴴ) ^ m = T ^ m * part P e := by
    intro e m hm
    rw [hBe]
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih (by omega), pow_succ (n := m + 1)]
      calc T ^ (m + 1) * part P e * (T * part P e)
          = T ^ (m + 1) * (part P e * T) * part P e := by simp only [Matrix.mul_assoc]
        _ = T ^ (m + 1) * T * (part P e * part P e) := by rw [pc]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [pp]
  refine ⟨fun j => (hB j.1).isHermitian.eigenvalues j.2,
    fun j => (hB j.1).eigenvalues_nonneg j.2, fun m hm h => ?_⟩
  rw [Fintype.sum_prod_type]
  calc (T ^ m * P h).trace = (T ^ m * ∑ e : Fin n → ZMod 2, ch e h • part P e).trace := by
        rw [pinv]
    _ = ∑ e : Fin n → ZMod 2, ch e h * (T ^ m * part P e).trace := by
        rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← hBp e m hm, Aperanton.trace_pow_eq_sum_eigenvalues_pow _ (hB e).isHermitian m,
          Finset.mul_sum]

end Signs

/-! ## Boxes as sets of places with four moves -/

section Boxes

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The product round one square, for places with four moves. -/
def hol {G : Type*} [Group G] {V : Type*} (mv : Fin 4 → V → V) (U : V × Fin 4 → G) (x : V)
    (μ ν : Fin 4) : G :=
  U (x, μ) * U (mv μ x, ν) * (U (mv ν x, μ))⁻¹ * (U (x, ν))⁻¹

lemma hol_inv {G : Type*} [Group G] {V : Type*} (mv : Fin 4 → V → V) (U : V × Fin 4 → G) (x : V)
    (μ ν : Fin 4) : hol mv U x ν μ = (hol mv U x μ ν)⁻¹ := by
  unfold hol; group

/-- The weight of a field on places with four moves: the wave on every square, cut off at the
degree `K` as in `polyBoltzmann4D`. -/
def boxWeight {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (mv : Fin 4 → V → V) (U : V × Fin 4 → G) : ℝ :=
  ∏ p : V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, wPoly G R β K (hol mv U p.1 p.2.1.1 p.2.1.2)

/-- The total of a box, given as places with four moves. A box that is turned as it closes is one
of these, and so is every double of a box. -/
def total {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (mv : Fin 4 → V → V) : ℝ :=
  ∫ U : V × Fin 4 → G, boxWeight G R β K mv U ∂(Measure.pi fun _ ↦ probHaar G)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_boxWeight {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (K : ℕ) (mv : Fin 4 → V → V) : Continuous (boxWeight G R β K mv) := by
  unfold boxWeight
  refine continuous_finsetProd Finset.univ fun p _ ↦ (continuous_wPoly G R β K).comp ?_
  exact (((continuous_apply (p.1, p.2.1.1)).mul (continuous_apply (mv p.2.1.1 p.1, p.2.1.2))).mul
    (continuous_apply (mv p.2.1.2 p.1, p.2.1.1)).inv).mul (continuous_apply (p.1, p.2.1.2)).inv

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE TOTAL DOES NOT KNOW THE NAMES OF THE PLACES, NOR WHICH MOVE IS CALLED TIME.** -/
theorem total_relabel {V V' : Type*} [Fintype V] [Fintype V'] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (f : V ≃ V')
    (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, f (mv μ x) = mv' (σ μ) (f x)) :
    total G R β K mv = total G R β K mv' := by
  let e : V × Fin 4 ≃ V' × Fin 4 := f.prodCongr σ
  let me : (V × Fin 4 → G) ≃ᵐ (V' × Fin 4 → G) := MeasurableEquiv.piCongrLeft (fun _ ↦ G) e
  have hmp : MeasurePreserving me (Measure.pi fun _ : V × Fin 4 ↦ probHaar G)
      (Measure.pi fun _ : V' × Fin 4 ↦ probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) e
  have hev : ∀ (U : V × Fin 4 → G) x μ, me U (f x, σ μ) = U (x, μ) := fun U x μ ↦
    Equiv.piCongrLeft_apply_apply (fun _ ↦ G) e U (x, μ)
  have hh : ∀ (U : V × Fin 4 → G) x μ ν, hol mv' (me U) (f x) (σ μ) (σ ν) = hol mv U x μ ν := by
    intro U x μ ν
    simp only [hol, ← h, hev]
  have hw : ∀ U : V × Fin 4 → G, boxWeight G R β K mv' (me U) = boxWeight G R β K mv U := by
    intro U
    unfold boxWeight
    rw [← Equiv.prod_comp (f.prodCongr (permPlane4D σ))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    by_cases hlt : σ a < σ b
    · have he : (f.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (f x, ⟨(σ a, σ b), hlt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh]
    · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
      have he : (f.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (f x, ⟨(σ b, σ a), hgt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh, hol_inv mv U x a b]
      unfold wPoly shiftedChar
      rw [charPlaq_inv]
  unfold total
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hw U).symm)

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE SAME WAYS HOME, THE SAME BOX.** `c d` is the place that is reached by the walk `d`. Two
boxes have the same total when the walks that end at one place in the first are, with the axes
renamed by `σ`, the walks that end at one place in the second. -/
theorem total_eq_of_reach {V V' : Type*} [Fintype V] [Fintype V'] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (c : (Fin 4 → ℤ) → V)
    (c' : (Fin 4 → ℤ) → V') (hc : Function.Surjective c) (hc' : Function.Surjective c')
    (hs : ∀ μ w, c (w + Pi.single μ 1) = mv μ (c w))
    (hs' : ∀ μ w, c' (w + Pi.single μ 1) = mv' μ (c' w)) (σ : Equiv.Perm (Fin 4))
    (hker : ∀ w w', c w = c w' ↔ c' (w ∘ σ.symm) = c' (w' ∘ σ.symm)) :
    total G R β K mv = total G R β K mv' := by
  let f0 : V → V' := fun x ↦ c' ((Function.surjInv hc x) ∘ σ.symm)
  have hf0 : ∀ w, f0 (c w) = c' (w ∘ σ.symm) := fun w ↦
    (hker _ _).mp (Function.surjInv_eq hc _)
  have hinj : Function.Injective f0 := by
    intro x y hxy
    obtain ⟨w, rfl⟩ := hc x
    obtain ⟨w', rfl⟩ := hc y
    rw [hf0, hf0] at hxy
    exact (hker _ _).mpr hxy
  have hsur : Function.Surjective f0 := by
    intro y
    obtain ⟨w, rfl⟩ := hc' y
    refine ⟨c (w ∘ σ), ?_⟩
    rw [hf0]
    congr 1
    funext a; simp
  refine total_relabel G R β K _ _ (Equiv.ofBijective f0 ⟨hinj, hsur⟩) σ fun μ x ↦ ?_
  obtain ⟨w, rfl⟩ := hc x
  change f0 (mv μ (c w)) = mv' (σ μ) (f0 (c w))
  rw [← hs, hf0, hf0, ← hs']
  congr 1
  funext a
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  congr 2
  rw [Equiv.symm_apply_eq]

end Boxes

/-! ## Boxes that are turned as they close -/

section Turned

/-- The moves of the box of the length `L` over the slice `M`, when the slice is moved by `s` as the
time closes. For `s = 0` it is the box of the library. -/
def turned (L : ℕ) (M : Fin 3 → ℕ) (s : Site3D M) (μ : Fin 4) (z : Site4D (cons4 L M)) :
    Site4D (cons4 L M) :=
  let t : ZMod L := z 0
  let x : Site3D M := fun a ↦ z a.succ
  Fin.cases (motive := fun _ ↦ Site4D (cons4 L M))
    (consSite4D (t + 1) (if t + 1 = 0 then x + s else x)) (fun a ↦ shiftSite4D z a.succ) μ

lemma turned_zero_cons {L : ℕ} {M : Fin 3 → ℕ} (s : Site3D M) (t : ZMod L) (x : Site3D M) :
    turned L M s 0 (consSite4D t x) = consSite4D (t + 1) (if t + 1 = 0 then x + s else x) := rfl

lemma turned_succ_cons {L : ℕ} {M : Fin 3 → ℕ} (s : Site3D M) (t : ZMod L) (x : Site3D M)
    (a : Fin 3) : turned L M s a.succ (consSite4D t x) = consSite4D t (shiftSite3D x a) :=
  shiftSite4D_cons_succ t x a

/-- The place that is reached from the corner by `d 0`, …, `d 3` steps. -/
def reachSite (L : ℕ) (M : Fin 3 → ℕ) (s : Fin 3 → ℤ) (d : Fin 4 → ℤ) : Site4D (cons4 L M) :=
  consSite4D ((d 0 : ℤ) : ZMod L) (fun a ↦ ((d a.succ + s a * (d 0 / L) : ℤ) : ZMod (M a)))

/-- the turn, given by whole numbers -/
def turn (M : Fin 3 → ℕ) (s : Fin 3 → ℤ) : Site3D M := fun a ↦ ((s a : ℤ) : ZMod (M a))

lemma succ_ediv {L : ℕ} (hL : 0 < L) (n : ℤ) :
    (n + 1) / (L : ℤ) = n / L + if (L : ℤ) ∣ n + 1 then 1 else 0 := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_add_mul_ediv n L
  have h2 := Int.emod_nonneg n hL'.ne'
  have h3 := Int.emod_lt_of_pos n hL'
  by_cases hd : (L : ℤ) ∣ n + 1
  · rw [ite_eq_left hd]
    obtain ⟨c, hc⟩ := hd
    rw [hc, Int.mul_ediv_cancel_left _ hL'.ne']
    have h4 : (L : ℤ) * (c - n / L) = n % L + 1 := by rw [mul_sub]; linarith
    have h5 : 0 < c - n / L := by
      by_contra hneg; push Not at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hL'.le hneg
      omega
    have h6 : c - n / L < 2 := by
      by_contra hneg; push Not at hneg
      have : (L : ℤ) * 2 ≤ L * (c - n / L) := mul_le_mul_of_nonneg_left hneg hL'.le
      omega
    omega
  · rw [ite_eq_right hd, add_zero]
    have h7 : n % L + 1 < L := by
      rcases lt_or_eq_of_le (show n % L + 1 ≤ L by omega) with h | h
      · exact h
      · exact absurd ⟨n / L + 1, by rw [mul_add, mul_one]; linarith⟩ hd
    exact ((Int.ediv_emod_unique hL').mpr ⟨by linarith, by omega, h7⟩).1

lemma reachSite_step {L : ℕ} (hL : 0 < L) (M : Fin 3 → ℕ) (s : Fin 3 → ℤ) (μ : Fin 4)
    (d : Fin 4 → ℤ) :
    reachSite L M s (d + Pi.single μ 1) = turned L M (turn M s) μ (reachSite L M s d) := by
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · unfold reachSite
    rw [turned_zero_cons]
    have h0 : (d + Pi.single (0 : Fin 4) 1 : Fin 4 → ℤ) 0 = d 0 + 1 := by simp
    have hs : ∀ a : Fin 3, (d + Pi.single (0 : Fin 4) 1 : Fin 4 → ℤ) a.succ = d a.succ := by
      intro a; simp
    rw [h0]
    have h1 : ((d 0 + 1 : ℤ) : ZMod L) = ((d 0 : ℤ) : ZMod L) + 1 := by push_cast; rfl
    have h2 : (((d 0 : ℤ) : ZMod L) + 1 = 0) ↔ (L : ℤ) ∣ d 0 + 1 := by
      rw [← h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [h1]
    congr 1
    funext a
    rw [hs, succ_ediv hL]
    by_cases hd : (L : ℤ) ∣ d 0 + 1
    · rw [ite_eq_left hd, ite_eq_left (h2.mpr hd)]
      simp only [Pi.add_apply, turn]
      push_cast; ring
    · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd (h2.mp h)), add_zero]
  · unfold reachSite
    rw [turned_succ_cons]
    have h0 : (d + Pi.single a.succ 1 : Fin 4 → ℤ) 0 = d 0 := by
      simp [(Fin.succ_ne_zero a).symm]
    rw [h0]
    congr 1
    funext b
    by_cases hba : b = a
    · subst hba
      simp only [shiftSite3D, Function.update_self, Pi.add_apply, Pi.single_eq_same]
      push_cast; ring
    · have hne : b.succ ≠ a.succ := fun h ↦ hba (Fin.succ_inj.mp h)
      simp only [shiftSite3D, Function.update_of_ne hba, Pi.add_apply, Pi.single_eq_of_ne hne,
        add_zero]

lemma reachSite_eq_iff {L : ℕ} (hL : 0 < L) (M : Fin 3 → ℕ) (s : Fin 3 → ℤ) (d d' : Fin 4 → ℤ) :
    reachSite L M s d = reachSite L M s d' ↔
      ∃ q : ℤ, d 0 - d' 0 = L * q ∧ ∀ a : Fin 3, (M a : ℤ) ∣ (d a.succ - d' a.succ) + s a * q := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have key : reachSite L M s d = reachSite L M s d' ↔
      (((d 0 : ℤ) : ZMod L) = ((d' 0 : ℤ) : ZMod L)) ∧ ∀ a : Fin 3,
        (((d a.succ + s a * (d 0 / L) : ℤ) : ZMod (M a))
          = ((d' a.succ + s a * (d' 0 / L) : ℤ) : ZMod (M a))) := by
    constructor
    · intro h
      exact ⟨congrFun h 0, fun a ↦ congrFun h a.succ⟩
    · rintro ⟨h0, h1⟩
      unfold reachSite
      rw [h0]
      congr 1
      funext a; exact h1 a
  rw [key, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨⟨c, hc⟩, h1⟩
    refine ⟨-c, by linarith, fun a ↦ ?_⟩
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h1 a)
    have h3 : d' 0 / L = d 0 / L + c := by
      have : d' 0 = d 0 + L * c := by linarith
      rw [this, Int.add_mul_ediv_left _ _ hL']
    rw [h3] at h2
    have h4 : d a.succ - d' a.succ + s a * -c
        = -(d' a.succ + s a * (d 0 / L + c) - (d a.succ + s a * (d 0 / L))) := by ring
    rw [h4]; exact (dvd_neg).mpr h2
  · rintro ⟨q, hq, h1⟩
    refine ⟨⟨-q, by linarith⟩, fun a ↦ ?_⟩
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h3 : d 0 / L = d' 0 / L + q := by
      have : d 0 = d' 0 + L * q := by linarith
      rw [this, Int.add_mul_ediv_left _ _ hL']
    rw [h3]
    have h4 : d' a.succ + s a * (d' 0 / L) - (d a.succ + s a * (d' 0 / L + q))
        = -(d a.succ - d' a.succ + s a * q) := by ring
    rw [h4]; exact (dvd_neg).mpr (h1 a)

lemma reachSite_surjective (L : ℕ) (M : Fin 3 → ℕ) (s : Fin 3 → ℤ) :
    Function.Surjective (reachSite L M s) := by
  intro z
  have hz0 : ∃ k : ℤ, ((k : ℤ) : ZMod L) = z 0 := ZMod.intCast_surjective (z 0)
  obtain ⟨k, hk⟩ := hz0
  have hz : ∀ a : Fin 3, ∃ c : ℤ, ((c : ℤ) : ZMod (M a)) = z a.succ := fun a ↦
    ZMod.intCast_surjective (z a.succ)
  choose c hc using hz
  refine ⟨@Fin.cons 3 (fun _ ↦ ℤ) k (fun a ↦ c a - s a * (k / L)), ?_⟩
  rw [← consSite4D_self_tail z]
  unfold reachSite
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hk]
  congr 1
  funext a
  rw [sub_add_cancel, hc]; rfl

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the total of a turned box -/
def tot {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] (s : Fin 3 → ℤ) : ℝ :=
  total G R β K (turned L M (turn M s))

omit [T2Space G] [SecondCountableTopology G] in
/-- Two turned boxes have the same total when the walks that come home in the one are, with the axes
renamed by `σ`, the walks that come home in the other. -/
theorem tot_eq_of_ways {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) {L L' : ℕ} [NeZero L]
    [NeZero L'] {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (s s' : Fin 3 → ℤ)
    (σ : Equiv.Perm (Fin 4))
    (h : ∀ w : Fin 4 → ℤ, (∃ q : ℤ, w 0 = L * q ∧ ∀ a : Fin 3, (M a : ℤ) ∣ w a.succ + s a * q) ↔
      ∃ q : ℤ, w (σ.symm 0) = L' * q ∧ ∀ a : Fin 3, (M' a : ℤ) ∣ w (σ.symm a.succ) + s' a * q) :
    tot G R β K L M s = tot G R β K L' M' s' := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
  refine total_eq_of_reach G R β K _ _ (reachSite L M s) (reachSite L' M' s')
    (reachSite_surjective L M s) (reachSite_surjective L' M' s') (reachSite_step hL M s)
    (reachSite_step hL' M' s') σ fun w w' ↦ ?_
  rw [reachSite_eq_iff hL, reachSite_eq_iff hL']
  exact h (w - w')

end Turned

/-! ## Closed walks whose last step is another one -/

section Cycles

/-- An entry of `T ^ m * B`, written over the chains of states. -/
lemma chains_last {I : Type*} [Fintype I] [DecidableEq I] (T B : Matrix I I ℝ) :
    ∀ (m : ℕ) (i₀ j : I),
      (T ^ m * B) i₀ j =
        ∑ g : Fin m → I,
          (∏ k : Fin m, T (consFin i₀ g k.castSucc) (consFin i₀ g k.succ)) *
            B (consFin i₀ g (Fin.last m)) j
  | 0, i₀, j => by
    simp
  | m + 1, i₀, j => by
    rw [Matrix.mul_apply]
    have ih := fun x : I ↦ matrix_pow_apply_eq_sum_chains T m i₀ x
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    let eqv : (Fin m → I) × I ≃ (Fin (m + 1) → I) :=
      { toFun := fun gx ↦ snocFin gx.1 gx.2
        invFun := fun h ↦ (Fin.init h, h (Fin.last m))
        left_inv := fun ⟨g, x⟩ ↦
          Prod.ext (by ext k; simp [snocFin, Fin.init]) (snocFin_last g x)
        right_inv := fun h ↦ Fin.snoc_init_self h }
    rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun ⟨g, x⟩ _ ↦ ?_
    have heqv_app : eqv (g, x) = snocFin g x := rfl
    simp only [heqv_app]
    have hcons : consFin i₀ (snocFin g x) = snocFin (consFin i₀ g) x := by
      ext r
      refine Fin.cases ?_ (fun s ↦ ?_) r
      · simp [consFin, snocFin]
      · refine Fin.lastCases ?_ (fun t ↦ ?_) s
        · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [consFin_succ, snocFin_last, hl, snocFin_last]
        · have hts : t.castSucc.succ = t.succ.castSucc := by ext; simp
          rw [consFin_succ, snocFin_castSucc, hts, snocFin_castSucc, consFin_succ]
    rw [hcons, Fin.prod_univ_castSucc]
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hsucc_last, snocFin_last, snocFin_castSucc]
    have hprod_eq :
        (∏ i : Fin m, T (snocFin (consFin i₀ g) x i.castSucc.castSucc)
          (snocFin (consFin i₀ g) x i.castSucc.succ)) =
        ∏ k : Fin m, T (consFin i₀ g k.castSucc) (consFin i₀ g k.succ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hc1 : snocFin (consFin i₀ g) x k.castSucc.castSucc =
          consFin i₀ g k.castSucc := snocFin_castSucc _ _ _
      have heq_succ : k.castSucc.succ = k.succ.castSucc := by
        ext; simp
      have hc2 : snocFin (consFin i₀ g) x k.castSucc.succ =
          consFin i₀ g k.succ := by
        rw [heq_succ, snocFin_castSucc]
      rw [hc1, hc2]
    rw [hprod_eq]

/-- The trace of `T ^ m * B`, written over the closed walks: the last step is `B`. -/
lemma cycles_last {I : Type*} [Fintype I] [DecidableEq I] (T B : Matrix I I ℝ) (m : ℕ) :
    (T ^ m * B).trace =
      ∑ f : ZMod (m + 1) → I, ∏ t : ZMod (m + 1),
        (if t + 1 = 0 then B else T) (f t) (f (t + 1)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [chains_last T B m]
  rw [← Fintype.sum_prod_type']
  let zeqv : Fin (m + 1) ≃ ZMod (m + 1) :=
    { toFun := fun r ↦ (r.1 : ZMod (m + 1))
      invFun := fun t ↦ ⟨ZMod.val t, ZMod.val_lt t⟩
      left_inv := fun r ↦ by
        ext
        dsimp only
        rw [ZMod.val_natCast]
        exact Nat.mod_eq_of_lt r.2
      right_inv := fun t ↦ ZMod.natCast_zmod_val t }
  let eqv : I × (Fin m → I) ≃ (ZMod (m + 1) → I) :=
    { toFun := fun ig t ↦ consFin ig.1 ig.2 (zeqv.symm t)
      invFun := fun f ↦ (f (zeqv 0), fun k ↦ f (zeqv k.succ))
      left_inv := fun ⟨i₀, g⟩ ↦
        Prod.ext (by simp) (by ext k; simp)
      right_inv := fun f ↦ by
        ext t
        obtain ⟨r, rfl⟩ := zeqv.surjective t
        simp only [Equiv.symm_apply_apply]
        exact Fin.cases (by simp) (fun k ↦ by simp) r }
  rw [← eqv.sum_comp]
  refine Finset.sum_congr rfl fun ⟨i₀, g⟩ _ ↦ ?_
  have heqv_app : ∀ t : ZMod (m + 1), eqv (i₀, g) t = consFin i₀ g (zeqv.symm t) := fun _ ↦ rfl
  have hprod_eqv : (∏ t : ZMod (m + 1), (if t + 1 = 0 then B else T) (eqv (i₀, g) t)
        (eqv (i₀, g) (t + 1))) =
      ∏ t : ZMod (m + 1), (if t + 1 = 0 then B else T) (consFin i₀ g (zeqv.symm t))
        (consFin i₀ g (zeqv.symm (t + 1))) :=
    Finset.prod_congr rfl fun t _ ↦ by rw [heqv_app, heqv_app]
  dsimp only [Function.comp_apply]
  rw [hprod_eqv, ← Equiv.prod_comp zeqv, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Equiv.symm_apply_apply]
    have hk1 : zeqv.symm (zeqv k.castSucc + 1) = k.succ := by
      apply zeqv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [zeqv]
      change ((k.1 : ZMod (m + 1)) + 1) = ((k.1 + 1 : ℕ) : ZMod (m + 1))
      push_cast
      rfl
    have hk2 : zeqv k.castSucc + 1 ≠ 0 := by
      intro h0
      have h1 : zeqv.symm (zeqv k.castSucc + 1) = zeqv.symm 0 := by rw [h0]
      rw [hk1] at h1
      have h2 : zeqv.symm 0 = 0 := by
        apply zeqv.injective
        rw [Equiv.apply_symm_apply]
        dsimp only [zeqv]
        change (0 : ZMod (m + 1)) = ((0 : ℕ) : ZMod (m + 1))
        rw [Nat.cast_zero]
      rw [h2] at h1
      exact Fin.succ_ne_zero k h1
    rw [hk1, ite_eq_right hk2]
  · rw [Equiv.symm_apply_apply]
    have hlast : zeqv.symm (zeqv (Fin.last m) + 1) = 0 := by
      apply zeqv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [zeqv]
      change ((m : ZMod (m + 1)) + 1) = ((0 : ℕ) : ZMod (m + 1))
      have hm1 : ((m : ZMod (m + 1)) + 1) = ((m + 1 : ℕ) : ZMod (m + 1)) := by
        push_cast; rfl
      rw [hm1, ZMod.natCast_self, Nat.cast_zero]
    have hlast0 : zeqv (Fin.last m) + 1 = 0 := by
      dsimp only [zeqv]
      change ((m : ZMod (m + 1)) + 1) = 0
      have hm1 : ((m : ZMod (m + 1)) + 1) = ((m + 1 : ℕ) : ZMod (m + 1)) := by
        push_cast; rfl
      rw [hm1, ZMod.natCast_self]
    rw [hlast, consFin_zero, ite_eq_left hlast0]

end Cycles

/-! ## The turned box is the trace of a power with the turn put in -/

section TraceTurned

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the slice moved by `s`, on its links -/
def moveLink {M : Fin 3 → ℕ} (s : Site3D M) : Link3D M ≃ Link3D M :=
  (Equiv.addRight s).prodCongr (Equiv.refl _)

lemma moveLink_apply {M : Fin 3 → ℕ} (s : Site3D M) (e : Link3D M) :
    moveLink s e = (e.1 + s, e.2) := rfl

lemma shiftSite3D_add {M : Fin 3 → ℕ} (s x : Site3D M) (a : Fin 3) :
    shiftSite3D (x + s) a = shiftSite3D x a + s := by
  funext b
  by_cases hba : b = a
  · subst hba
    simp only [shiftSite3D, Function.update_self, Pi.add_apply]; ring
  · simp only [shiftSite3D, Function.update_of_ne hba, Pi.add_apply]

omit [T2Space G] [SecondCountableTopology G] in
lemma integral_move {α : Type*} [Fintype α] (e : α ≃ α) (F : (α → G) → ℝ) :
    ∫ f, F (f ∘ e) ∂(Measure.pi fun _ : α ↦ probHaar G)
      = ∫ f, F f ∂(Measure.pi fun _ : α ↦ probHaar G) := by
  let me : (α → G) ≃ᵐ (α → G) := MeasurableEquiv.piCongrLeft (fun _ ↦ G) e.symm
  have hmp : MeasurePreserving me (Measure.pi fun _ : α ↦ probHaar G)
      (Measure.pi fun _ : α ↦ probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) e.symm
  have hme : ∀ f, me f = f ∘ e := by
    intro f; funext x
    have := Equiv.piCongrLeft_apply_apply (fun _ : α ↦ G) e.symm f (e x)
    rw [Equiv.symm_apply_apply] at this
    exact this
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  simp_rw [hme]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat3D_move {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (s : Site3D M) (V : Link3D M → G) :
    halfSpat3D G R β K (V ∘ moveLink s) = halfSpat3D G R β K V := by
  unfold halfSpat3D spatWeight3D
  congr 1
  rw [← Equiv.prod_comp ((Equiv.addRight s).prodCongr (Equiv.refl _))
    (fun p : Plaquette3D M ↦ wPoly G R β K (plaquetteHolonomy3D V p))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  simp only [plaquetteHolonomy3D, Function.comp_apply, moveLink_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.coe_addRight, Equiv.refl_apply, shiftSite3D_add]

/-- the state of the slice, moved -/
def moveMode {M : Fin 3 → ℕ} {d K : ℕ} (s : Site3D M) (Γ : SliceMode M d K) : SliceMode M d K :=
  Γ ∘ (moveLink s).symm

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma rawSliceFeat_move {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (s : Site3D M) (Γ : SliceMode M d K) (V : Link3D M → G) :
    rawSliceFeat G R β Γ (V ∘ moveLink s) = rawSliceFeat G R β (moveMode s Γ) V := by
  unfold rawSliceFeat
  rw [halfSpat3D_move, ← Equiv.prod_comp (moveLink s)
    (fun e ↦ polyModeFn G R β (moveMode s Γ e) (V e))]
  simp only [moveMode, Function.comp_apply, Equiv.symm_apply_apply]

omit [T2Space G] [SecondCountableTopology G] in
lemma avgSliceFeat_move {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (s : Site3D M) (Γ : SliceMode M d K) (V : Link3D M → G) :
    avgSliceFeat G R β Γ (V ∘ moveLink s) = avgSliceFeat G R β (moveMode s Γ) V := by
  unfold avgSliceFeat siteHaar3D
  rw [← integral_move G (Equiv.addRight s)
    (fun g ↦ rawSliceFeat G R β Γ (gauge3D g (V ∘ moveLink s)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [← rawSliceFeat_move]
  congr 1
  funext e
  simp only [gauge3D, Function.comp_apply, moveLink_apply, Equiv.coe_addRight, shiftSite3D_add]

omit [T2Space G] [SecondCountableTopology G] in
/-- The slice looks the same from every place: moving both states changes no entry. -/
lemma gramSlice_move (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (s : Site3D M) (Γ Δ : SliceMode M d K) :
    gramSlice G M R β (moveMode s Γ) (moveMode s Δ) = gramSlice G M R β Γ Δ := by
  unfold gramSlice sliceHaar3D
  rw [← integral_move G (moveLink s)
    (fun V ↦ avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [avgSliceFeat_move, avgSliceFeat_move]

/-- the transfer matrix of the slice, with the turn put in at its end -/
def gramTurned (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (s : Site3D M) : Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  fun Γ Δ ↦ gramSlice G M R β (moveMode s Γ) Δ

/-- **THE TURNED BOX IS A TRACE.** The states go round and meet themselves moved by `s`. -/
theorem tot_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] [DecidableEq (SliceMode M d K)] (s : Site3D M) :
    total G R β K (turned (m + 1) M s) =
      ((gramSlice G M R β (K := K)) ^ m * gramTurned G M R β (K := K) s).trace := by
  classical
  set L := m + 1
  have : NeZero L := ⟨Nat.succ_ne_zero m⟩
  let eT : (ZMod L → Site3D M → G) ≃ᵐ (ZMod L × Site3D M → G) :=
    prodCurryEquiv (ZMod L) (Site3D M) G
  let eS : (ZMod L → Link3D M → G) ≃ᵐ (ZMod L × Link3D M → G) :=
    prodCurryEquiv (ZMod L) (Link3D M) G
  let eSum : (ZMod L × Site3D M → G) × (ZMod L × Link3D M → G) ≃ᵐ
      ((ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ G)).symm
  let eLink : ((ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G) ≃ᵐ
      (Link4D (cons4 L M) → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
  let eAll : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ≃ᵐ
      (Link4D (cons4 L M) → G) :=
    (eT.prodCongr eS).trans (eSum.trans eLink)
  have hmp_T : MeasurePreserving eT
      (Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)
      (Measure.pi fun _ : ZMod L × Site3D M ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_S : MeasurePreserving eS
      (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)
      (Measure.pi fun _ : ZMod L × Link3D M ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_Sum : MeasurePreserving eSum
      ((Measure.pi fun _ : ZMod L × Site3D M ↦ probHaar G).prod
        (Measure.pi fun _ : ZMod L × Link3D M ↦ probHaar G))
      (Measure.pi fun _ : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) ↦ probHaar G) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ probHaar G)
  have hmp_Link : MeasurePreserving eLink
      (Measure.pi fun _ : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) ↦ probHaar G)
      (linkHaar4D G (cons4 L M)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) (linkSplitEquiv L M)
  have hmp_All : MeasurePreserving eAll
      ((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M))
      (linkHaar4D G (cons4 L M)) :=
    (hmp_Link.comp hmp_Sum).comp (hmp_T.prod hmp_S)
  have eval_zero : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G)
      (t : ZMod L) (x : Site3D M),
      eAll (T, S) (consSite4D t x, 0) = T t x := by
    intro T S t x
    have hl : (consSite4D t x, (0 : Fin 4)) = linkSplitEquiv L M (Sum.inl (t, x)) := rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
      (eSum (eT T, eS S)) (linkSplitEquiv L M (Sum.inl (t, x))) = T t x
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eT, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  have eval_succ : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G)
      (t : ZMod L) (x : Site3D M) (a : Fin 3),
      eAll (T, S) (consSite4D t x, Fin.succ a) = S t (x, a) := by
    intro T S t x a
    have hl : (consSite4D t x, Fin.succ a) = linkSplitEquiv L M (Sum.inr (t, (x, a))) := rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
      (eSum (eT T, eS S)) (linkSplitEquiv L M (Sum.inr (t, (x, a)))) = S t (x, a)
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eS, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  -- what a slice meets after one step
  let Sp : (ZMod L → Link3D M → G) → ZMod L → Link3D M → G := fun S t ↦
    if t + 1 = 0 then S (t + 1) ∘ moveLink s else S (t + 1)
  have hSp : ∀ S t x a, S (t + 1) (if t + 1 = 0 then x + s else x, a) = Sp S t (x, a) := by
    intro S t x a
    by_cases h0 : t + 1 = 0
    · simp only [Sp, h0, ite_true, Function.comp_apply, moveLink_apply]
    · simp only [Sp, h0, ite_false]
  have hSph : ∀ S t, halfSpat3D G R β K (Sp S t) = halfSpat3D G R β K (S (t + 1)) := by
    intro S t
    by_cases h0 : t + 1 = 0
    · simp only [Sp, h0, ite_true, halfSpat3D_move]
    · simp only [Sp, h0, ite_false]
  have hboltz : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G),
      boxWeight G R β K (turned L M s) (eAll (T, S)) =
        ∏ t : ZMod L,
          (∑ Γ : SliceMode M d K,
            rawSliceFeat G R β Γ (Sp S t) *
              rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t))) := by
    intro T S
    unfold boxWeight
    rw [← (plaqSplitEquiv L M).prod_comp]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    have htemp : ∀ t : ZMod L,
        (∏ e : Link3D M,
          wPoly G R β K (hol (turned L M s) (eAll (T, S)) (plaqSplitEquiv L M (Sum.inl (t, e))).1
            (plaqSplitEquiv L M (Sum.inl (t, e))).2.1.1
            (plaqSplitEquiv L M (Sum.inl (t, e))).2.1.2)) =
        ∏ e : Link3D M, wPoly G R β K (Sp S t e * (gauge3D (T t)⁻¹ (S t) e)⁻¹) := by
      intro t
      refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
      rw [plaqSplitEquiv_inl]
      dsimp only [hol]
      rw [turned_zero_cons, turned_succ_cons, eval_zero, eval_succ, eval_zero, eval_succ,
        hSp S t x a]
      have hgrp : T t x * Sp S t (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ =
          (T t x) * (Sp S t (x, a) * (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
        dsimp [gauge3D]
        group
      rw [hgrp, wPoly_conj]
    have hspat : ∀ t : ZMod L,
        (∏ p3 : Plaquette3D M,
          wPoly G R β K (hol (turned L M s) (eAll (T, S)) (plaqSplitEquiv L M (Sum.inr (t, p3))).1
            (plaqSplitEquiv L M (Sum.inr (t, p3))).2.1.1
            (plaqSplitEquiv L M (Sum.inr (t, p3))).2.1.2)) =
        halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t) := by
      intro t
      rw [halfSpat3D_sq G R hβ K (S t)]
      unfold spatWeight3D
      refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
      rw [plaqSplitEquiv_inr]
      dsimp only [hol, plaquetteHolonomy3D]
      rw [turned_succ_cons, turned_succ_cons, eval_succ, eval_succ, eval_succ, eval_succ]
    simp_rw [htemp, hspat, Finset.prod_mul_distrib]
    have hshift_half : (∏ t : ZMod L, halfSpat3D G R β K (S t)) =
        ∏ t : ZMod L, halfSpat3D G R β K (Sp S t) := by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
      exact Finset.prod_congr rfl fun t _ ↦ (hSph S t).symm
    conv_lhs =>
      arg 2
      arg 1
      rw [hshift_half]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp_rw [wPoly_mul_inv_eq_sum G R hβ]
    have hinv_half : halfSpat3D G R β K (S t) =
        halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)) :=
      (halfSpat3D_gauge3D G R β K (T t)⁻¹ (S t)).symm
    conv_lhs =>
      arg 2
      arg 2
      rw [hinv_half]
    calc (∏ e : Link3D M, ∑ γ : PolyMode d K,
            polyModeFn G R β γ (Sp S t e) * polyModeFn G R β γ (gauge3D (T t)⁻¹ (S t) e)) *
          (halfSpat3D G R β K (Sp S t) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)))
        = (∑ Γ : SliceMode M d K, ∏ e : Link3D M,
            (polyModeFn G R β (Γ e) (Sp S t e) *
              polyModeFn G R β (Γ e) (gauge3D (T t)⁻¹ (S t) e))) *
          (halfSpat3D G R β K (Sp S t) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t))) := by
            rw [Fintype.prod_sum]
      _ = ∑ Γ : SliceMode M d K,
            rawSliceFeat G R β Γ (Sp S t) *
              rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Γ _ ↦ ?_
            unfold rawSliceFeat
            rw [Finset.prod_mul_distrib]
            ring
  unfold total
  rw [show (Measure.pi fun _ : Site4D (cons4 L M) × Fin 4 ↦ probHaar G)
    = linkHaar4D G (cons4 L M) from rfl, ← hmp_All.map_eq, eAll.measurableEmbedding.integral_map]
  have hcont_ts : Continuous (fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      boxWeight G R β K (turned L M s) (eAll p)) := by
    have heAll_cont : Continuous eAll := by
      have hcT : Continuous eT := by
        change Continuous (fun (T : ZMod L → Site3D M → G) (tx : ZMod L × Site3D M) ↦ T tx.1 tx.2)
        exact continuous_pi fun tx ↦ (continuous_apply tx.2).comp (continuous_apply tx.1)
      have hcS : Continuous eS := by
        change Continuous (fun (S : ZMod L → Link3D M → G) (txa : ZMod L × Link3D M) ↦
          S txa.1 txa.2)
        exact continuous_pi fun txa ↦ (continuous_apply txa.2).comp (continuous_apply txa.1)
      have hcSum : Continuous eSum := continuous_pi fun s ↦ by
        rcases s with a | b
        · exact (continuous_apply a).comp continuous_fst
        · exact (continuous_apply b).comp continuous_snd
      have hcLink : Continuous eLink := by
        refine continuous_pi fun e ↦ ?_
        obtain ⟨s, rfl⟩ := (linkSplitEquiv L M).surjective e
        have hev : (fun f : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G ↦
            eLink f (linkSplitEquiv L M s)) = fun f ↦ f s := by
          ext f
          exact Equiv.piCongrLeft_apply_apply (fun _ ↦ G) (linkSplitEquiv L M) f s
        rw [hev]
        exact continuous_apply s
      exact hcLink.comp (hcSum.comp (hcT.prodMap hcS))
    exact (continuous_boxWeight G R β K (turned L M s)).comp heAll_cont
  have hint_ts : Integrable (fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      boxWeight G R β K (turned L M s) (eAll p))
      ((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) :=
    hcont_ts.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_ts]
  -- the state that a slice hands on
  let up : ZMod L → SliceMode M d K → SliceMode M d K := fun t Γ ↦
    if t + 1 = 0 then moveMode s Γ else Γ
  have hup : ∀ S t Γ, rawSliceFeat G R β Γ (Sp S t) = rawSliceFeat G R β (up t Γ) (S (t + 1)) := by
    intro S t Γ
    by_cases h0 : t + 1 = 0
    · simp only [Sp, up, h0, ite_true, rawSliceFeat_move]
    · simp only [Sp, up, h0, ite_false]
  have hinterior : ∀ S : ZMod L → Link3D M → G,
      (∫ T : ZMod L → Site3D M → G, boxWeight G R β K (turned L M s) (eAll (T, S))
        ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)) =
      ∑ Γ : ZMod L → SliceMode M d K,
        ∏ t : ZMod L, (rawSliceFeat G R β (up (t - 1) (Γ (t - 1))) (S t) *
          avgSliceFeat G R β (Γ t) (S t)) := by
    intro S
    simp_rw [hboltz _ S]
    have hcont_fac : ∀ t : ZMod L, Continuous (fun g : Site3D M → G ↦
        ∑ Γ : SliceMode M d K,
          rawSliceFeat G R β Γ (Sp S t) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))) :=
      fun t ↦ continuous_finsetSum _ fun Γ _ ↦
        continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
          ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const)))
    rw [integral_fintype_pi_prod (siteHaar3D G M) _ hcont_fac]
    have hslice_int : ∀ t : ZMod L,
        (∫ g : Site3D M → G,
          (∑ Γ : SliceMode M d K,
            rawSliceFeat G R β Γ (Sp S t) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
          ∂(siteHaar3D G M)) =
        ∑ Γ : SliceMode M d K,
          rawSliceFeat G R β Γ (Sp S t) * avgSliceFeat G R β Γ (S t) := by
      intro t
      have hint_g : ∀ Γ : SliceMode M d K,
          Integrable (fun g : Site3D M → G ↦
            rawSliceFeat G R β Γ (Sp S t) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
            (siteHaar3D G M) := fun Γ ↦
        (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
          ((continuous_gauge3D_pair G).comp
            (continuous_inv.prodMk continuous_const)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_g Γ)]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      let meInv : (Site3D M → G) ≃ᵐ (Site3D M → G) :=
        (Homeomorph.inv (Site3D M → G)).toMeasurableEquiv
      have hmpInv := measurePreserving_siteHaar3D_inv G (M := M)
      have hmap_eq : Measure.map meInv (siteHaar3D G M) = siteHaar3D G M := hmpInv.map_eq
      unfold avgSliceFeat
      conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
      rfl
    simp_rw [hslice_int, hup]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    have hreidx : (∏ t : ZMod L, rawSliceFeat G R β (up t (Γ t)) (S (t + 1))) =
        ∏ t : ZMod L, rawSliceFeat G R β (up (t - 1) (Γ (t - 1))) (S t) := by
      rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [hreidx, ← Finset.prod_mul_distrib]
  simp_rw [hinterior]
  have hint_S_term : ∀ Γ : ZMod L → SliceMode M d K,
      Integrable (fun S : ZMod L → Link3D M → G ↦
        ∏ t : ZMod L, (rawSliceFeat G R β (up (t - 1) (Γ (t - 1))) (S t) *
          avgSliceFeat G R β (Γ t) (S t)))
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) := fun Γ ↦
    (continuous_finsetProd _ fun t _ ↦
      (((continuous_rawSliceFeat G R β (up (t - 1) (Γ (t - 1)))).comp (continuous_apply t)).mul
        ((continuous_avgSliceFeat G R β (Γ t)).comp
          (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S_term Γ)]
  have hS_eval : ∀ Γ : ZMod L → SliceMode M d K,
      (∫ S : ZMod L → Link3D M → G,
        (∏ t : ZMod L, (rawSliceFeat G R β (up (t - 1) (Γ (t - 1))) (S t) *
          avgSliceFeat G R β (Γ t) (S t)))
        ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) =
      ∏ t : ZMod L, gramSlice G M R β (up t (Γ t)) (Γ (t + 1)) := by
    intro Γ
    rw [integral_fintype_pi_prod (sliceHaar3D G M)
      (fun t V ↦ rawSliceFeat G R β (up (t - 1) (Γ (t - 1))) V * avgSliceFeat G R β (Γ t) V)
      (fun t ↦ (continuous_rawSliceFeat G R β (up (t - 1) (Γ (t - 1)))).mul
        (continuous_avgSliceFeat G R β (Γ t)))]
    simp_rw [integral_raw_mul_avg_eq_gramSlice G M R β]
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp
    rw [add_sub_cancel_right]
  simp_rw [hS_eval]
  rw [cycles_last]
  refine Finset.sum_congr rfl fun Γ _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases h0 : t + 1 = 0
  · simp only [up, h0, ite_true, gramTurned]
  · simp only [up, h0, ite_false]

end TraceTurned

/-! ## The levels of a slice, each with its signs under the half turns -/

section BoxLevels

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma moveMode_zero {M : Fin 3 → ℕ} {d K : ℕ} (Γ : SliceMode M d K) :
    moveMode (0 : Site3D M) Γ = Γ := by
  funext e
  simp only [moveMode, Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, moveLink_apply, add_zero]

lemma moveMode_add {M : Fin 3 → ℕ} {d K : ℕ} (s s' : Site3D M) (Γ : SliceMode M d K) :
    moveMode (s + s') Γ = moveMode s' (moveMode s Γ) := by
  funext e
  simp only [moveMode, Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, moveLink_apply]
  have h1 : moveLink s ((moveLink s).symm ((moveLink s').symm e)) = (moveLink s').symm e :=
    Equiv.apply_symm_apply _ _
  have h2 : moveLink s' ((moveLink s').symm e) = e := Equiv.apply_symm_apply _ _
  rw [moveLink_apply] at h1 h2
  rw [← h1] at h2
  rw [← add_assoc]
  exact h2.symm

/-- The turn of the slice as a matrix on its states. -/
def turnMat {M : Fin 3 → ℕ} (d K : ℕ) [DecidableEq (SliceMode M d K)] (s : Site3D M) :
    Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  fun Γ Δ ↦ if Δ = moveMode s Γ then 1 else 0

lemma turnMat_mul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} [DecidableEq (SliceMode M d K)]
    (s : Site3D M) (A : Matrix (SliceMode M d K) (SliceMode M d K) ℝ) (Γ Δ : SliceMode M d K) :
    (turnMat d K s * A) Γ Δ = A (moveMode s Γ) Δ := by
  rw [Matrix.mul_apply]
  simp only [turnMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (moveMode s Γ)]
  simp

lemma turnMat_zero {M : Fin 3 → ℕ} {d K : ℕ} [DecidableEq (SliceMode M d K)] :
    turnMat (M := M) d K 0 = 1 := by
  ext Γ Δ
  rw [Matrix.one_apply, turnMat, moveMode_zero]
  simp only [eq_comm]

lemma turnMat_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} [DecidableEq (SliceMode M d K)]
    (s s' : Site3D M) : turnMat d K (s + s') = turnMat d K s * turnMat d K s' := by
  ext Γ Δ
  rw [turnMat_mul]
  simp only [turnMat, moveMode_add]

lemma turnMat_transpose {M : Fin 3 → ℕ} {d K : ℕ} [DecidableEq (SliceMode M d K)] (s : Site3D M)
    (hs : s + s = 0) : (turnMat d K s).transpose = turnMat d K s := by
  ext Γ Δ
  simp only [Matrix.transpose_apply, turnMat]
  have h : ∀ A B : SliceMode M d K, A = moveMode s B → B = moveMode s A := by
    rintro A B rfl
    rw [← moveMode_add, hs, moveMode_zero]
  by_cases h1 : Γ = moveMode s Δ
  · rw [ite_eq_left h1, ite_eq_left (h _ _ h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (h _ _ h2))]

omit [T2Space G] [SecondCountableTopology G] in
lemma turnMat_comm (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} [DecidableEq (SliceMode M d K)]
    (R : ContUnitaryRep G d) (β : ℝ) (s : Site3D M) :
    turnMat d K s * gramSlice G M R β (K := K) = gramSlice G M R β (K := K) * turnMat d K s := by
  ext Γ Δ
  rw [turnMat_mul, Matrix.mul_apply]
  have h : ∀ Ξ : SliceMode M d K, gramSlice G M R β Γ Ξ * turnMat d K s Ξ Δ
      = if Ξ = moveMode (-s) Δ then gramSlice G M R β Γ Ξ else 0 := by
    intro Ξ
    have hiff : Δ = moveMode s Ξ ↔ Ξ = moveMode (-s) Δ := by
      constructor
      · rintro rfl; rw [← moveMode_add, add_neg_cancel, moveMode_zero]
      · rintro rfl; rw [← moveMode_add, neg_add_cancel, moveMode_zero]
    simp only [turnMat, hiff, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ (moveMode (-s) Δ)]
  simp only [Finset.mem_univ, ite_true]
  rw [← gramSlice_move G M R β s Γ, ← moveMode_add, neg_add_cancel, moveMode_zero]

/-- **THE TURNED BOX IS THE TRACE OF A POWER TIMES THE TURN.** -/
theorem tot_eq_trace_pow {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] [DecidableEq (SliceMode M d K)] (s : Fin 3 → ℤ) :
    tot G R β K L M s = ((gramSlice G M R β (K := K)) ^ L * turnMat d K (turn M s)).trace := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  have h1 : gramTurned G M R β (K := K) (turn M s)
      = gramSlice G M R β (K := K) * turnMat d K (turn M s) := by
    rw [← turnMat_comm]
    ext Γ Δ
    rw [turnMat_mul]; rfl
  unfold tot
  rw [tot_eq_trace G R hβ m M (turn M s), h1, pow_succ, Matrix.mul_assoc]

lemma gramSlice_posSemidef (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) : (gramSlice G M R β (K := K)).PosSemidef := by
  classical
  exact (gramSlice_isHermitian G M R β (K := K)).posSemidef_iff_eigenvalues_nonneg.mpr
    (fun i ↦ gramSlice_eigenvalues_nonneg G M R β i)

/-- the half turn along the axes that `h` names, for a slice with the half sides `m` -/
def half (m : Fin 3 → ℕ) (h : Fin 3 → ZMod 2) : Fin 3 → ℤ := fun a ↦
  if h a = 0 then 0 else (m a : ℤ)

lemma turn_half_add (m : Fin 3 → ℕ) (h k : Fin 3 → ZMod 2) :
    turn (fun a ↦ 2 * m a) (half m (h + k))
      = turn (fun a ↦ 2 * m a) (half m h) + turn (fun a ↦ 2 * m a) (half m k) := by
  funext a
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h2 : ((m a : ℤ) : ZMod (2 * m a)) + ((m a : ℤ) : ZMod (2 * m a)) = 0 := by
    have : ((2 * m a : ℕ) : ZMod (2 * m a)) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination this
  simp only [turn, half, Pi.add_apply]
  rcases zmod2_cases (h a) with h1 | h1 <;> rcases zmod2_cases (k a) with h3 | h3
  · simp [h1, h3]
  · simp [h1, h3]
  · simp [h1, h3]
  · have h4 : h a + k a = 0 := by rw [h1, h3, h11]
    rw [ite_eq_left h4, ite_eq_right (by rw [h1]; decide), ite_eq_right (by rw [h3]; decide), h2,
      Int.cast_zero]

lemma turn_half_zero (m : Fin 3 → ℕ) : turn (fun a ↦ 2 * m a) (half m 0) = 0 := by
  funext a; simp [turn, half]

/-- **THE LEVELS OF A SLICE WITH EVEN SIDES.** One list of levels, none negative, each with its
pattern of signs, gives the total of every box over the slice with every half turn. -/
theorem box_levels {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (m : Fin 3 → ℕ)
    [∀ a, NeZero (2 * m a)] :
    ∃ lam : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * m a) d K → ℝ, (∀ j, 0 ≤ lam j) ∧
      ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        tot G R β K L (fun a ↦ 2 * m a) (half m h) = ∑ j, ch j.1 h * lam j ^ L := by
  classical
  obtain ⟨lam, h1, h2⟩ := levels_with_signs (gramSlice G (fun a ↦ 2 * m a) R β (K := K))
    (gramSlice_posSemidef G _ R β)
    (fun h : Fin 3 → ZMod 2 ↦ turnMat d K (turn (fun a ↦ 2 * m a) (half m h)))
    (fun h k ↦ by rw [turn_half_add, turnMat_add])
    (fun h ↦ turnMat_transpose _ (by
      rw [← turn_half_add]
      have : h + h = 0 := by funext a; exact CharTwo.add_self_eq_zero _
      rw [this, turn_half_zero]))
    (fun h ↦ turnMat_comm G _ R β _)
  exact ⟨lam, h1, fun L _ h ↦ by
    rw [tot_eq_trace_pow G R hβ L]; exact h2 L (Nat.pos_of_ne_zero (NeZero.ne L)) h⟩

lemma tot_double_le_sq {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L L2 : ℕ)
    [NeZero L] [NeZero L2] (h2 : L2 = 2 * L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    tot G R β K L2 M 0 ≤ tot G R β K L M 0 ^ 2 := by
  classical
  have ht : turn M 0 = 0 := by funext a; simp [turn]
  have h1 := fun i ↦ gramSlice_eigenvalues_nonneg G M R β (K := K) i
  rw [tot_eq_trace_pow G R hβ, tot_eq_trace_pow G R hβ, ht, turnMat_zero, Matrix.mul_one,
    Matrix.mul_one, Aperanton.trace_pow_eq_sum_eigenvalues_pow _ (gramSlice_isHermitian G M R β),
    Aperanton.trace_pow_eq_sum_eigenvalues_pow _ (gramSlice_isHermitian G M R β), h2]
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ pow_nonneg (h1 i) L)
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]

omit [T2Space G] in
lemma tot_pos {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (s : Fin 3 → ℤ) : 0 < tot G R β K L M s := by
  unfold tot total
  have hpt : ∀ U : Site4D (cons4 L M) × Fin 4 → G,
      1 ≤ boxWeight G R β K (turned L M (turn M s)) U := fun U ↦ by
    unfold boxWeight
    exact Finset.one_le_prod₀ fun p _ ↦ (wPoly_bounds G R hβ K _).1
  have hint : Integrable (boxWeight G R β K (turned L M (turn M s)))
      (Measure.pi fun _ : Site4D (cons4 L M) × Fin 4 ↦ probHaar G) :=
    (continuous_boxWeight G R β K _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (integrable_const (1 : ℝ)) hint hpt
  have h1 : (1 : ℝ) ≤ ∫ U, boxWeight G R β K (turned L M (turn M s)) U
      ∂(Measure.pi fun _ : Site4D (cons4 L M) × Fin 4 ↦ probHaar G) := by
    simpa [integral_const] using hmono
  linarith

end BoxLevels

/-! ## The slices with none, one, two and three sides doubled -/

section Slices

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- half of the sides of the slice whose first `k` sides are doubled -/
def hs (k N : ℕ) : Fin 3 → ℕ := fun a ↦ if a.val < k then 2 * N else N

instance instNeZeroHs (k N : ℕ) [NeZero N] (a : Fin 3) : NeZero (2 * hs k N a) := ⟨by
  have := NeZero.ne N
  unfold hs; split_ifs <;> omega⟩

lemma hs_self (k N : ℕ) (hk : k < 3) : hs k N ⟨k, hk⟩ = N := by simp [hs]
lemma hs_succ_self (k N : ℕ) (hk : k < 3) : hs (k + 1) N ⟨k, hk⟩ = 2 * N := by simp [hs]
lemma hs_succ_ne (k N : ℕ) (hk : k < 3) (a : Fin 3) (ha : a ≠ ⟨k, hk⟩) :
    hs (k + 1) N a = hs k N a := by
  have h : a.val ≠ k := fun h ↦ ha (Fin.ext h)
  unfold hs
  by_cases h1 : a.val < k
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

lemma swap_symm_zero (k : Fin 3) : (Equiv.swap (0 : Fin 4) k.succ).symm 0 = k.succ := by simp
lemma swap_symm_self (k : Fin 3) : (Equiv.swap (0 : Fin 4) k.succ).symm k.succ = 0 := by simp
lemma swap_symm_ne (k a : Fin 3) (h : a ≠ k) :
    (Equiv.swap (0 : Fin 4) k.succ).symm a.succ = a.succ := by
  rw [Equiv.symm_swap]
  exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a) (fun h1 ↦ h (Fin.succ_inj.mp h1))

omit [T2Space G] [SecondCountableTopology G] in
/-- A straight box, with the time and one side of the slice exchanged. -/
lemma straight_swap {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) {L L' : ℕ} [NeZero L]
    [NeZero L'] {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (k : Fin 3)
    (h1 : M' k = L) (h2 : L' = M k) (h3 : ∀ a, a ≠ k → M' a = M a) :
    tot G R β K L M 0 = tot G R β K L' M' 0 := by
  refine tot_eq_of_ways G R β K 0 0 (Equiv.swap 0 k.succ) fun w ↦ ?_
  rw [swap_symm_zero]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨c, hc⟩ := ha k
    refine ⟨c, by rw [h2]; exact hc, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [swap_symm_self, h1]; exact ⟨q, hq⟩
    · rw [swap_symm_ne k a hak, h3 a hak]; exact ha a
  · rintro ⟨q, hq, ha⟩
    have hk := ha k
    rw [swap_symm_self, h1] at hk
    obtain ⟨c, hc⟩ := hk
    refine ⟨c, hc, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      exact ⟨q, by rw [← h2]; exact hq⟩
    · have := ha a
      rw [swap_symm_ne k a hak, h3 a hak] at this; exact this

omit [T2Space G] [SecondCountableTopology G] in
/-- **A TURNED BOX, READ ALONG ANOTHER AXIS.** The box of the length `N`, turned by half a side `4N`
as it closes, is the box of the length `2N` along that side, turned by `N` along the old time. -/
lemma turned_swap {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K N : ℕ) [NeZero N] [NeZero (2 * N)]
    {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)] [∀ a, NeZero (M' a)] (s s' : Fin 3 → ℤ) (k : Fin 3)
    (h1 : M k = 4 * N) (h2 : M' k = 2 * N) (h3 : ∀ a, a ≠ k → M' a = M a)
    (h4 : s k = 2 * N) (h5 : s' k = N) (h6 : ∀ a, a ≠ k → s' a = s a)
    (h7 : ∀ a, (M a : ℤ) ∣ 2 * s a) :
    tot G R β K N M s = tot G R β K (2 * N) M' s' := by
  refine tot_eq_of_ways G R β K s s' (Equiv.swap 0 k.succ) fun w ↦ ?_
  rw [swap_symm_zero]
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨r, hr⟩ := ha k
    rw [h1, h4] at hr
    push_cast at hr
    refine ⟨2 * r - q, by push_cast; linear_combination hr, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [swap_symm_self, h2, h5, hq]
      exact ⟨r, by push_cast; ring⟩
    · rw [swap_symm_ne k a hak, h3 a hak, h6 a hak]
      obtain ⟨c, hc⟩ := ha a
      obtain ⟨c', hc'⟩ := h7 a
      exact ⟨c + c' * (r - q), by linear_combination hc + (r - q) * hc'⟩
  · rintro ⟨q, hq, ha⟩
    have hk := ha k
    rw [swap_symm_self, h2, h5] at hk
    obtain ⟨r, hr⟩ := hk
    push_cast at hr hq
    refine ⟨2 * r - q, by linear_combination hr, fun a ↦ ?_⟩
    by_cases hak : a = k
    · subst hak
      rw [h1, h4, hq]
      exact ⟨r, by push_cast; ring⟩
    · have hb := ha a
      rw [swap_symm_ne k a hak, h3 a hak, h6 a hak] at hb
      obtain ⟨c, hc⟩ := hb
      obtain ⟨c', hc'⟩ := h7 a
      exact ⟨c + c' * (r - q), by linear_combination hc + (r - q) * hc'⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- Two equal sides of the slice may be exchanged. -/
lemma slice_swap {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K L : ℕ) [NeZero L]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (s : Fin 3 → ℤ) (i k : Fin 3)
    (h : ∀ a, M (Equiv.swap i k a) = M a) :
    tot G R β K L M s = tot G R β K L M (s ∘ Equiv.swap i k) := by
  have hz : (Equiv.swap i.succ k.succ).symm (0 : Fin 4) = 0 := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero k).symm
  have hs : ∀ a : Fin 3, (Equiv.swap i.succ k.succ).symm a.succ = (Equiv.swap i k a).succ := by
    intro a
    rw [Equiv.symm_swap]
    by_cases h1 : a = i
    · subst h1; simp
    by_cases h2 : a = k
    · subst h2; simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
      (fun h3 ↦ h1 (Fin.succ_inj.mp h3)) (fun h3 ↦ h2 (Fin.succ_inj.mp h3))]
  refine tot_eq_of_ways G R β K s _ (Equiv.swap i.succ k.succ) fun w ↦ ?_
  rw [hz]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro ha a
    rw [hs, ← h a]; exact ha _
  · intro ha a
    have := ha (Equiv.swap i k a)
    rw [hs, Function.comp_apply, Equiv.swap_apply_self, h] at this
    exact this

/-- a pattern of half turns along the first `n` axes, as one along all three -/
def ext {n : ℕ} (h : Fin n → ZMod 2) : Fin 3 → ZMod 2 := fun a ↦
  if ha : a.val < n then h ⟨a.val, ha⟩ else 0

/-- the first `n` signs of a pattern -/
def first {n : ℕ} (hn : n ≤ 3) (e : Fin 3 → ZMod 2) : Fin n → ZMod 2 := fun i ↦ e (Fin.castLE hn i)

lemma ch_ext {n : ℕ} (hn : n ≤ 3) (e : Fin 3 → ZMod 2) (h : Fin n → ZMod 2) :
    ch (first hn e) h = ch e (ext h) := by
  unfold ch
  rw [← Finset.prod_subset (s₁ := Finset.univ.map (Fin.castLEEmb hn)) (Finset.subset_univ _),
    Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [first, ext, Fin.castLEEmb]
  · intro a _ ha
    have : ¬ a.val < n := by
      intro h1
      exact ha (Finset.mem_map.mpr ⟨⟨a.val, h1⟩, Finset.mem_univ _, by ext; simp [Fin.castLEEmb]⟩)
    simp [ext, this, sg_zero]

lemma half_zero (m : Fin 3 → ℕ) : half m 0 = 0 := by funext a; simp [half]

omit [T2Space G] [SecondCountableTopology G] in
/-- **EVERY HALF TURN LEADS BACK TO THE SMALLER SLICE.** -/
lemma turned_down {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K N : ℕ) [NeZero N] [NeZero (2 * N)]
    (k : ℕ) (hk : k < 3) (h : Fin (k + 1) → ZMod 2) (hh : h ≠ 0) :
    ∃ g : Fin 3 → ZMod 2, tot G R β K N (fun a ↦ 2 * hs (k + 1) N a) (half (hs (k + 1) N) (ext h))
      = tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  have hi3 : i.val < 3 := lt_of_lt_of_le i.isLt hk
  set i' : Fin 3 := ⟨i.val, hi3⟩ with hi'
  set k' : Fin 3 := ⟨k, hk⟩ with hk'
  have e1 : ext h i' = 1 := by
    have h1 : ext h i' = h i := by simp [ext, hi', i.isLt]
    rw [h1]
    rcases zmod2_cases (h i) with h2 | h2
    · exact absurd h2 hi
    · exact h2
  have hsw : ∀ a, hs (k + 1) N (Equiv.swap i' k' a) = hs (k + 1) N a := by
    intro a
    have hi1 : hs (k + 1) N i' = 2 * N := by simp [hs, hi', i.isLt]
    have hk1 : hs (k + 1) N k' = 2 * N := hs_succ_self k N hk
    by_cases h1 : a = i'
    · rw [h1, Equiv.swap_apply_left, hi1, hk1]
    by_cases h2 : a = k'
    · rw [h2, Equiv.swap_apply_right, hi1, hk1]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨ext h ∘ Equiv.swap i' k', ?_⟩
  rw [slice_swap G R β K N (M := fun a ↦ 2 * hs (k + 1) N a) _ i' k' (fun a ↦ by rw [hsw])]
  have gk : (ext h ∘ Equiv.swap i' k') k' = 1 := by
    rw [Function.comp_apply, Equiv.swap_apply_right, e1]
  have hhalf : half (hs (k + 1) N) (ext h) ∘ Equiv.swap i' k'
      = half (hs (k + 1) N) (ext h ∘ Equiv.swap i' k') := by
    funext a
    simp only [half, Function.comp_apply, hsw]
  rw [hhalf]
  set g := ext h ∘ Equiv.swap i' k' with hg
  refine turned_swap G R β K N _ _ k' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs_succ_self k N hk]; ring
  · rw [hs_self k N hk]
  · intro a ha; rw [hs_succ_ne k N hk a ha]
  · simp only [half, gk, one_ne_zero, ite_false]
    rw [hs_succ_self k N hk]; push_cast; ring
  · simp only [half, gk, one_ne_zero, ite_false]
    rw [hs_self k N hk]
  · intro a ha
    simp only [half]
    rw [hs_succ_ne k N hk a ha]
  · intro a
    simp only [half]
    split_ifs
    · simp
    · push_cast; exact dvd_refl _

end Slices

/-! ## The doubling law with the bar one tenth -/

section Law

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

instance instNeZeroMid (k N : ℕ) [NeZero N] (k' a : Fin 3) :
    NeZero (if a = k' then N else 2 * hs k N a) := ⟨by
  split_ifs
  · exact NeZero.ne N
  · exact NeZero.ne (2 * hs k N a)⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- A side of the slice and the time, exchanged: the box with one more long side. -/
lemma tot_slice_sq {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] (k : ℕ) (hk : k < 3) :
    tot G R β K (2 * N) (fun a ↦ 2 * hs (k + 1) N a) 0
      = tot G R β K (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 :=
  straight_swap G R β K ⟨k, hk⟩ (by rw [hs_self k N hk]) (by rw [hs_succ_self k N hk])
    (fun a ha ↦ by rw [hs_succ_ne k N hk a ha])

/-- Doubling a side of the slice at most squares the total. -/
lemma tot_slice_lin {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K N : ℕ) [NeZero N]
    [NeZero (2 * N)] [NeZero (2 * (2 * N))] (k : ℕ) (hk : k < 3) :
    tot G R β K N (fun a ↦ 2 * hs (k + 1) N a) 0 ≤ tot G R β K N (fun a ↦ 2 * hs k N a) 0 ^ 2 := by
  have h1 : tot G R β K N (fun a ↦ 2 * hs (k + 1) N a) 0 = tot G R β K (2 * (2 * N))
      (fun a ↦ if a = ⟨k, hk⟩ then N else 2 * hs k N a) 0 :=
    straight_swap G R β K ⟨k, hk⟩ (by simp) (by rw [hs_succ_self k N hk])
      (fun a ha ↦ by rw [ite_eq_right ha, hs_succ_ne k N hk a ha])
  have h2 : tot G R β K N (fun a ↦ 2 * hs k N a) 0 = tot G R β K (2 * N)
      (fun a ↦ if a = ⟨k, hk⟩ then N else 2 * hs k N a) 0 :=
    straight_swap G R β K ⟨k, hk⟩ (by simp) (by rw [hs_self k N hk])
      (fun a ha ↦ by rw [ite_eq_right ha])
  rw [h1, h2]
  exact tot_double_le_sq G K R hβ (2 * N) (2 * (2 * N)) rfl _

/-- The law for the waves that are cut off at a degree. -/
theorem tot_law {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hA : 2 * Real.log (tot G R β K N (fun a ↦ 2 * hs 0 N a) 0)
      - Real.log (tot G R β K (2 * N) (fun a ↦ 2 * hs 0 N a) 0) ≤ 21 / 200) :
    2 * Real.log (tot G R β K (2 * N) (fun a ↦ 2 * hs 3 N a) 0)
      - Real.log (tot G R β K (2 * (2 * N)) (fun a ↦ 2 * hs 3 N a) 0)
      ≤ 19 / 2 * (2 * Real.log (tot G R β K N (fun a ↦ 2 * hs 0 N a) 0)
        - Real.log (tot G R β K (2 * N) (fun a ↦ 2 * hs 0 N a) 0)) ^ 2 := by
  classical
  have key : ∀ k : ℕ, ∃ lam : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * hs k N a) d K → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        tot G R β K L (fun a ↦ 2 * hs k N a) (half (hs k N) h) = ∑ j, ch j.1 h * lam j ^ L :=
    fun k ↦ box_levels G K R hβ (hs k N)
  choose lam h0 hlam using key
  have s1 : ∀ k, ∑ j, lam k j ^ N = tot G R β K N (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k N 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul]
  have s2 : ∀ k, ∑ j, (lam k j ^ N) ^ 2 = tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  have s4 : ∀ k, ∑ j, (lam k j ^ N) ^ 4 = tot G R β K (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * (2 * N)) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ch_zero_right, one_mul, ← pow_mul]; congr 1; ring
  have sk : ∀ (k : ℕ) (hk : k < 3) (hk1 : k + 1 ≤ 3) (h : Fin (k + 1) → ZMod 2), h ≠ 0 →
      ∃ s : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * hs k N a) d K → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ 0 < ∑ i, s i * (lam k i ^ N) ^ 2 ∧
        ∑ j, ch (first hk1 j.1) h * lam (k + 1) j ^ N = ∑ i, s i * (lam k i ^ N) ^ 2 := by
    intro k hk hk1 h hh
    obtain ⟨g, hg⟩ := turned_down G R β K N k hk h hh
    have e1 : ∑ i, ch i.1 g * (lam k i ^ N) ^ 2
        = tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
      rw [hlam k (2 * N) g]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm N 2]
    refine ⟨fun i ↦ ch i.1 g, fun i ↦ ch_eq _ _, ?_, ?_⟩
    · rw [e1]; exact tot_pos G K R hβ _ _ _
    · rw [e1, ← hg, hlam (k + 1) N (ext h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_ext]
  have p : ∀ k j, 0 ≤ lam k j ^ N := fun k j ↦ pow_nonneg (h0 k j) N
  have main := law_of_levels (fun j ↦ lam 0 j ^ N) (fun j ↦ lam 1 j ^ N) (fun j ↦ lam 2 j ^ N)
    (fun j ↦ lam 3 j ^ N) (p 0) (p 1) (p 2) (p 3)
    (fun j ↦ first (by norm_num : 0 + 1 ≤ 3) j.1) (fun j ↦ first (by norm_num : 1 + 1 ≤ 3) j.1)
    (fun j ↦ first (by norm_num : 2 + 1 ≤ 3) j.1)
    (by rw [s1]; exact tot_pos G K R hβ _ _ _)
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 0 (by norm_num))
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 1 (by norm_num))
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 2 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 0 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 1 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 2 (by norm_num))
    (sk 0 (by norm_num) (by norm_num)) (sk 1 (by norm_num) (by norm_num))
    (sk 2 (by norm_num) (by norm_num))
    (by rw [s1, s2]; exact hA)
  rw [s1, s2, s2, s4] at main
  exact main

omit [T2Space G] [SecondCountableTopology G] in
lemma tot_congr {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K L : ℕ) [NeZero L] {M₁ M₂ : Fin 3 → ℕ}
    [h1 : ∀ a, NeZero (M₁ a)] [h2 : ∀ a, NeZero (M₂ a)] (h : M₁ = M₂) :
    tot G R β K L M₁ 0 = tot G R β K L M₂ 0 := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- The straight box is the box of the library. -/
lemma tot_zero_eq_poly {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ)
    [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    tot G R β K L M 0 = polyPartition4D G R β K (cons4 L M) := by
  classical
  have ht : turn M 0 = 0 := by funext a; simp [turn]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  rw [tot_eq_trace_pow G R hβ, ht, turnMat_zero, Matrix.mul_one,
    polyPartition4D_eq_trace_pow G R hβ m M]

/-- The law for the comparisons that are cut off at a degree. -/
theorem polyAxis0Defect_law {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hA : polyAxis0Defect G R β K N (fun _ ↦ 2 * N) ≤ 21 / 200) :
    polyAxis0Defect G R β K (2 * N) (fun _ ↦ 2 * (2 * N))
      ≤ 19 / 2 * polyAxis0Defect G R β K N (fun _ ↦ 2 * N) ^ 2 := by
  have e0 : (fun a ↦ 2 * hs 0 N a) = fun _ : Fin 3 ↦ 2 * N := by funext a; simp [hs]
  have e3 : (fun a ↦ 2 * hs 3 N a) = fun _ : Fin 3 ↦ 2 * (2 * N) := by funext a; simp [hs]
  have h := tot_law G K R hβ N
  rw [tot_congr G R β K N e0, tot_congr G R β K (2 * N) e0, tot_congr G R β K (2 * N) e3,
    tot_congr G R β K (2 * (2 * N)) e3] at h
  simp only [tot_zero_eq_poly G K R hβ] at h
  exact h hA

omit [T2Space G] [SecondCountableTopology G] in
lemma swapDefect4D_eq_exact {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) [NeZero N] :
    swapDefect4D G (charPlaq G R) β N = exactAxis0Defect G R (max β 0) N (fun _ ↦ 2 * N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : boxHalf4D N = cons4 N (fun _ ↦ 2 * N) := by
    funext μ; fin_cases μ <;> rfl
  have h2 : boxFull4D N = cons4 (2 * N) (fun _ ↦ 2 * N) := by
    funext μ; fin_cases μ <;> rfl
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  unfold swapDefect4D exactAxis0Defect
  simp only [hN, ↓reduceDIte]
  rw [wilsonPartition4D_congr_sides G h1, wilsonPartition4D_congr_sides G h2]

/-- **THE DOUBLING LAW, WITH ALL THE HALF TURNS OF THE BOX.** For every compact group, every
continuous unitary representation, every setting `β` and every side `N`: if the comparison of the
box is under `21/200`, the comparison of the box doubled in every direction is at most `19/2` times
its square. -/
theorem swapDefect4D_double_le {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : swapDefect4D G (charPlaq G R) β N < 21 / 200) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 19 / 2 * swapDefect4D G (charPlaq G R) β N ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [swapDefect4D]
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
  have i3 : NeZero (2 * (2 * N)) := ⟨mul_ne_zero two_ne_zero i2.ne⟩
  have hβ : 0 ≤ max β 0 := le_max_right β 0
  rw [swapDefect4D_eq_exact G R β N] at hA ⊢
  rw [swapDefect4D_eq_exact G R β (2 * N)]
  have t1 := tendsto_polyAxis0Defect G R hβ N (fun _ ↦ 2 * N)
  have t2 := tendsto_polyAxis0Defect G R hβ (2 * N) (fun _ ↦ 2 * (2 * N))
  refine le_of_tendsto_of_tendsto t2 ((t1.pow 2).const_mul (19 / 2)) ?_
  filter_upwards [t1.eventually_lt_const hA] with K hK
  exact polyAxis0Defect_law G K R hβ N hK.le

/-- **THE BAR ONE TENTH.** In the unit `1/10` a doubling squares: if the comparison of the box is at
most `1/10`, that of the box doubled in every direction is at most ten times its square. -/
theorem swapDefect4D_double_le_ten_sq {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 10) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 10 * swapDefect4D G (charPlaq G R) β N ^ 2 :=
  (swapDefect4D_double_le G R β N (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end Law

/-! ## Nothing, or at least a tenth -/

section Least

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the comparison, written short: what the box of the side `N` keeps at the setting `β` -/
def kept {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) : ℝ := swapDefect4D G (charPlaq G R) β N

lemma kept_nonneg {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) : 0 ≤ kept G R β N :=
  (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N

/-- **EVERY DOUBLING SQUARES WHAT IS KEPT.** -/
theorem kept_squares {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : kept G R β N ≤ 1 / 10) (k : ℕ) :
    kept G R β (2 ^ k * N) ≤ 1 / 10 ∧
      19 / 2 * kept G R β (2 ^ k * N) ≤ (19 / 2 * kept G R β N) ^ 2 ^ k := by
  have h0 := kept_nonneg G R β N
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := kept_nonneg G R β (2 ^ k * N)
    have h4 : kept G R β (2 ^ (k + 1) * N) ≤ 19 / 2 * kept G R β (2 ^ k * N) ^ 2 := by
      have := swapDefect4D_double_le G R β (2 ^ k * N) (lt_of_le_of_lt h1 (by norm_num))
      rw [← mul_assoc, ← pow_succ'] at this
      exact this
    refine ⟨h4.trans (by nlinarith), ?_⟩
    calc 19 / 2 * kept G R β (2 ^ (k + 1) * N)
        ≤ 19 / 2 * (19 / 2 * kept G R β (2 ^ k * N) ^ 2) := by gcongr
      _ = (19 / 2 * kept G R β (2 ^ k * N)) ^ 2 := by ring
      _ ≤ ((19 / 2 * kept G R β N) ^ 2 ^ k) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_succ]

/-- **A BOX UNDER THE BAR FORGETS.** -/
theorem forgets_of_le_tenth {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : kept G R β N ≤ 1 / 10) :
    Tendsto (fun k : ℕ ↦ kept G R β (2 ^ k * N)) atTop (𝓝 0) := by
  have h0 := kept_nonneg G R β N
  have h1 : Tendsto (fun k : ℕ ↦ (19 / 2 * kept G R β N) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine squeeze_zero (fun k ↦ kept_nonneg G R β _) (fun k ↦ ?_) h1
  have h2 := (kept_squares G R β N hA k).2
  have h3 := kept_nonneg G R β (2 ^ k * N)
  linarith

/-- **NOTHING, OR MORE THAN A TENTH.** For every compact group, every setting and every side: either
what the box keeps goes to nothing as it is doubled again and again, or every one of these boxes, of
whatever size, keeps more than a tenth. -/
theorem nothing_or_a_tenth {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) :
    Tendsto (fun k : ℕ ↦ kept G R β (2 ^ k * N)) atTop (𝓝 0) ∨
      ∀ k : ℕ, 1 / 10 < kept G R β (2 ^ k * N) := by
  by_cases h : ∃ k : ℕ, kept G R β (2 ^ k * N) ≤ 1 / 10
  · left
    obtain ⟨k, hk⟩ := h
    have h1 := forgets_of_le_tenth G R β (2 ^ k * N) hk
    rw [← tendsto_add_atTop_iff_nat k]
    refine h1.congr fun j ↦ ?_
    rw [← mul_assoc, ← pow_add]
  · right
    push Not at h
    exact h

/-- **WHAT AN ENDLESS WORLD KEEPS.** If what the boxes keep settles down as they grow, it settles
down at nothing or at no less than a tenth. -/
theorem least_kept {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) {m : ℝ}
    (h : Tendsto (fun k : ℕ ↦ kept G R β (2 ^ k * N)) atTop (𝓝 m)) : m = 0 ∨ 1 / 10 ≤ m := by
  rcases nothing_or_a_tenth G R β N with h1 | h1
  · exact Or.inl (tendsto_nhds_unique h h1)
  · exact Or.inr (ge_of_tendsto' h fun k ↦ (h1 k).le)

/-- **THE MASS FROM ONE BOX.** Let the box of the side `N` keep at most a tenth, and something. Then
every level `q` of the `k`-th doubled box, read against its lowest state, lies at least
`log (1 / (10 A)) / N` above it for each step, however large the box has grown. -/
theorem mass_from_one_box {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N : ℕ} (hN : 0 < N)
    (hA0 : 0 < kept G R β N) (hA : kept G R β N ≤ 1 / 10) (k : ℕ) {q : ℝ} (hq : 0 < q)
    (hlev : q ^ (2 ^ k * N) ≤ Real.exp (kept G R β (2 ^ k * N)) - 1) :
    Real.log (1 / (10 * kept G R β N)) / N ≤ -Real.log q := by
  obtain ⟨h1, h2⟩ := kept_squares G R β N hA k
  set A := kept G R β N with hAdef
  set D := kept G R β (2 ^ k * N) with hD
  have hD0 : 0 ≤ D := kept_nonneg G R β _
  have h3 : Real.exp D - 1 ≤ 2 * D := by
    have := Real.abs_exp_sub_one_le (x := D) (by rw [abs_of_nonneg hD0]; linarith)
    rw [abs_of_nonneg hD0] at this
    exact (le_abs_self _).trans this
  have h4 : (19 / 2 * A) ^ 2 ^ k ≤ (10 * A) ^ 2 ^ k := by gcongr; norm_num
  have h5 : q ^ (2 ^ k * N) ≤ (10 * A) ^ 2 ^ k := by
    refine hlev.trans (h3.trans ?_); linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h6 : (2 ^ k * N : ℕ) * Real.log q ≤ (2 ^ k : ℕ) * Real.log (10 * A) := by
    have := Real.log_le_log (by positivity) h5
    rwa [Real.log_pow, Real.log_pow] at this
  have h7 : (N : ℝ) * Real.log q ≤ Real.log (10 * A) := by
    have h8 : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
    have h9 : ((2 ^ k : ℕ) : ℝ) * (N * Real.log q) ≤ (2 ^ k : ℕ) * Real.log (10 * A) := by
      calc ((2 ^ k : ℕ) : ℝ) * (N * Real.log q) = (2 ^ k * N : ℕ) * Real.log q := by push_cast; ring
        _ ≤ _ := h6
    exact le_of_mul_le_mul_left h9 h8
  rw [one_div, Real.log_inv, div_le_iff₀ hN']
  linarith

/-- Six doublings after a tenth, the box is under the old bar. -/
theorem cold_of_tenth {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : kept G R β N ≤ 1 / 10) : kept G R β (64 * N) ≤ 1 / 80 := by
  have h := (kept_squares G R β N hA 6).2
  have h0 := kept_nonneg G R β N
  have h1 : (19 / 2 * kept G R β N) ^ 2 ^ 6 ≤ (19 / 2 * (1 / 10)) ^ 2 ^ 6 := by gcongr
  have h2 : ((19 : ℝ) / 2 * (1 / 10)) ^ 2 ^ 6 ≤ 1 / 20 := by norm_num
  norm_num at h h1 h2 ⊢
  linarith

/-- **THE OPEN STEP ASKS EIGHT TIMES LESS.** Boxes at the bar `1/80` at settings beyond every bound
exist exactly if boxes at the bar `1/10` do. -/
theorem unboundedCold_iff_tenth {d : ℕ} (R : ContUnitaryRep G d) :
    (∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) ↔
      (∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) β N ≤ 1 / 10) := by
  constructor
  · intro h B
    obtain ⟨β, hβ, N, hN, hA⟩ := h B
    exact ⟨β, hβ, N, hN, hA.trans (by norm_num)⟩
  · intro h B
    obtain ⟨β, hβ, N, hN, hA⟩ := h B
    exact ⟨β, hβ, 64 * N, by omega, cold_of_tenth G R β N hA⟩

/-- **WHAT A CHAIN MAY LOSE.** Read the boxes of the sides `2 ^ j * N` at the settings `β j`. If the
first keeps at most `1/19`, and no change of the setting adds more than `1/38` to what the doubled
box keeps, every one of them keeps at most `1/19`. The losses need not have a finite sum. -/
theorem chain_may_lose {d : ℕ} (R : ContUnitaryRep G d) (β : ℕ → ℝ) (N : ℕ)
    (h0 : kept G R (β 0) N ≤ 1 / 19)
    (hs : ∀ j, kept G R (β (j + 1)) (2 ^ (j + 1) * N) ≤ kept G R (β j) (2 ^ (j + 1) * N) + 1 / 38)
    (j : ℕ) : kept G R (β j) (2 ^ j * N) ≤ 1 / 19 := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have h1 := kept_nonneg G R (β j) (2 ^ j * N)
    have h2 : kept G R (β j) (2 ^ (j + 1) * N) ≤ 19 / 2 * kept G R (β j) (2 ^ j * N) ^ 2 := by
      have := swapDefect4D_double_le G R (β j) (2 ^ j * N) (lt_of_le_of_lt ih (by norm_num))
      rw [← mul_assoc, ← pow_succ'] at this
      exact this
    have h3 := hs j
    nlinarith

/-- A chain whose settings pass every bound has cold boxes beyond every bound. -/
theorem cold_beyond_every_bound_of_chain {d : ℕ} (R : ContUnitaryRep G d) (β : ℕ → ℝ) {N : ℕ}
    (hN : 0 < N) (hβ : Tendsto β atTop atTop) (h0 : kept G R (β 0) N ≤ 1 / 19)
    (hs : ∀ j, kept G R (β (j + 1)) (2 ^ (j + 1) * N) ≤ kept G R (β j) (2 ^ (j + 1) * N) + 1 / 38)
    (B : ℝ) : ∃ b, B ≤ b ∧ ∃ n : ℕ, 0 < n ∧ swapDefect4D G (charPlaq G R) b n ≤ 1 / 80 := by
  obtain ⟨j, hj⟩ := (hβ.eventually_ge_atTop B).exists
  exact ⟨β j, hj, 64 * (2 ^ j * N), by positivity,
    cold_of_tenth G R (β j) _ ((chain_may_lose G R β N h0 hs j).trans (by norm_num))⟩

end Least

/-! ## The fifteen doubles of a box

A box is a lattice `Λ` of the walks that come home. Its doubles are the sublattices of index two. In
the basis of `Λ` each of them is named by one pattern `f ≠ 0` of zeros and ones, and keeps the walks
`v` with `f · v` even: a box of `n` dimensions has `2 ^ n - 1` of them, a box of four dimensions
fifteen. Doubling one side is only four of the fifteen. -/

section Fifteen

variable {n : ℕ}

/-- the remainders of a walk modulo two -/
def par (v : Fin n → ℤ) : Fin n → ZMod 2 := fun i ↦ (v i : ZMod 2)

/-- a four-dimensional box has fifteen doubles -/
theorem fifteen : ((Finset.univ.erase (0 : Fin 4 → ZMod 2)).card) = 15 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  rfl

/-- In how many doubles a walk still comes home, counted twice: in all of them if every step count
is even, and in one less than half of them if not. -/
lemma count_doubles (e : Fin n → ZMod 2) :
    ∑ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (if ch f e = 1 then (2 : ℝ) else 0)
      = (2 ^ n - 2) + if e = 0 then 2 ^ n else 0 := by
  classical
  have h1 : ∀ f : Fin n → ZMod 2, (if ch f e = 1 then (2 : ℝ) else 0) = 1 + ch f e := by
    intro f
    rcases ch_eq f e with h | h <;> rw [h] <;> norm_num
  have h2 : ∑ f : Fin n → ZMod 2, ch f e = if e = 0 then 2 ^ n else 0 := by
    rw [← sum_ch e]
    exact Finset.sum_congr rfl fun f _ ↦ ch_symm f e
  have h3 := (Finset.add_sum_erase Finset.univ (fun f : Fin n → ZMod 2 ↦ 1 + ch f e)
    (Finset.mem_univ 0)).symm
  have h4 : ch (0 : Fin n → ZMod 2) e = 1 := by rw [ch_symm, ch_zero_right]
  rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
  push_cast at h3
  rw [h4] at h3
  simp_rw [h1]
  linarith

lemma par_eq_zero_iff (v : Fin n → ℤ) : par v = 0 ↔ ∃ u : Fin n → ℤ, (fun i ↦ 2 * u i) = v := by
  constructor
  · intro h
    have h1 : ∀ i, ∃ c : ℤ, v i = 2 * c := fun i ↦ by
      have h2 := congrFun h i
      simp only [par, Pi.zero_apply] at h2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp h2
    choose u hu using h1
    exact ⟨u, funext fun i ↦ (hu i).symm⟩
  · rintro ⟨u, rfl⟩
    funext i
    simp only [par, Pi.zero_apply]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨u i, by push_cast; ring⟩

/-- **THE SUM OVER ALL THE DOUBLES.** Let `φ v` be the weight, for each place, of what runs round
the box by the walk `v` and meets nothing. Then the sum over all the doubles of the box, each of
them of twice its size, is `2 ^ n - 2` times the box itself and the box doubled in every
direction. -/
theorem sum_over_doubles {φ : (Fin n → ℤ) → ℝ} (hφ : Summable φ) :
    ∑ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), 2 * ∑' v, (if ch f (par v) = 1 then φ v else 0)
      = (2 ^ n - 2) * ∑' v, φ v + 2 ^ n * ∑' u : Fin n → ℤ, φ (fun i ↦ 2 * u i) := by
  classical
  have hs : ∀ f : Fin n → ZMod 2,
      Summable fun v ↦ (if ch f (par v) = 1 then (2 : ℝ) else 0) * φ v := by
    intro f
    refine Summable.of_norm_bounded (g := fun v ↦ 2 * ‖φ v‖) (hφ.norm.mul_left 2) fun v ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    split_ifs <;> norm_num
  have h1 : ∀ f : Fin n → ZMod 2, 2 * ∑' v, (if ch f (par v) = 1 then φ v else 0)
      = ∑' v, (if ch f (par v) = 1 then (2 : ℝ) else 0) * φ v := by
    intro f
    rw [← tsum_mul_left]
    exact tsum_congr fun v ↦ by split_ifs <;> ring
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum (fun f _ ↦ hs f)]
  have h2 : ∀ v, ∑ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      (if ch f (par v) = 1 then (2 : ℝ) else 0) * φ v
      = (2 ^ n - 2) * φ v + 2 ^ n * (if par v = 0 then φ v else 0) := by
    intro v
    rw [← Finset.sum_mul, count_doubles]
    split_ifs <;> ring
  simp_rw [h2]
  have hz : Summable fun v ↦ (if par v = 0 then φ v else 0) := by
    refine Summable.of_norm_bounded (g := fun v ↦ ‖φ v‖) hφ.norm fun v ↦ ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  rw [Summable.tsum_add (hφ.mul_left _) (hz.mul_left _), tsum_mul_left, tsum_mul_left]
  congr 2
  have hinj : Function.Injective (fun (u : Fin n → ℤ) (i : Fin n) ↦ 2 * u i) := by
    intro u u' h
    funext i
    have := congrFun h i
    simp only at this; omega
  rw [← hinj.tsum_eq (f := fun v ↦ if par v = 0 then φ v else 0)]
  · refine tsum_congr fun u ↦ ?_
    rw [ite_eq_left ((par_eq_zero_iff _).mpr ⟨u, rfl⟩)]
  · intro v hv
    have h3 : par v = 0 := by
      by_contra h4
      exact hv (by simp only [h4, ite_false])
    exact (par_eq_zero_iff v).mp h3

/-- **THE LAW OF THE FIFTEEN.** For whatever runs round a four-dimensional box and meets nothing,
heavy or light: the product of the totals of the fifteen doubles is the fourteenth power of the
total of the box, times the total of the box doubled in every direction. No mass is left in it. -/
theorem law_of_the_fifteen {φ : (Fin 4 → ℤ) → ℝ} (hφ : Summable φ) (V : ℝ) :
    ∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
        Real.exp (2 * V * ∑' v, (if ch f (par v) = 1 then φ v else 0))
      = Real.exp (V * ∑' v, φ v) ^ 14 *
        Real.exp (16 * V * ∑' u : Fin 4 → ℤ, φ (fun i ↦ 2 * u i)) := by
  have h := sum_over_doubles hφ
  rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have h1 : ∑ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
      2 * V * ∑' v, (if ch f (par v) = 1 then φ v else 0)
      = V * ∑ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
        2 * ∑' v, (if ch f (par v) = 1 then φ v else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [h1, h]
  push_cast
  ring

/-- **WHAT A POWER OF THE SIZE LEAVES OVER.** Let the total carry the power `κ` of the size of the
box besides. In `n` dimensions the product of all the doubles comes out too big by
`2 ^ ((2 ^ n - 1 - n) κ)`: a factor `2 ^ κ` for every double that crosses more than one wall. With
one direction alone there is no such double, and nothing is left over. -/
theorem power_among_the_doubles {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) {V c X Y : ℝ} (hV : 0 < V)
    (Z : (Fin n → ZMod 2) → ℝ)
    (h : ∏ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), Z f = X ^ (2 ^ n - 2) * Y) :
    ∏ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), ((2 * V) ^ κ * c * Z f)
      = 2 ^ ((2 ^ n - 1 - n : ℝ) * κ) *
        ((V ^ κ * c * X) ^ (2 ^ n - 2) * ((2 ^ n * V) ^ κ * c * Y)) := by
  have hcard : (Finset.univ.erase (0 : Fin n → ZMod 2)).card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have h2 : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 2 := ⟨2 ^ n - 2, by omega⟩
  have hm' : (2 : ℝ) ^ n = m + 2 := by exact_mod_cast hm
  have e1 : ((2 : ℝ) ^ n) ^ κ = (2 ^ κ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast _ n,
      ← Real.rpow_mul two_pos.le, mul_comm]
  have e2 : (2 : ℝ) ^ ((2 ^ n - 1 - n : ℝ) * κ) * (2 ^ κ) ^ n = (2 ^ κ) ^ (m + 1) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ κ) n, ← Real.rpow_natCast ((2 : ℝ) ^ κ) (m + 1),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, hm']
    congr 1; push_cast; ring
  rw [Finset.prod_mul_distrib, h, Finset.prod_const, hcard, Real.mul_rpow two_pos.le hV.le,
    Real.mul_rpow (by positivity) hV.le, e1, show 2 ^ n - 1 = m + 1 by omega,
    show 2 ^ n - 2 = m by omega]
  calc (2 ^ κ * V ^ κ * c) ^ (m + 1) * (X ^ m * Y)
      = (2 ^ κ) ^ (m + 1) * ((V ^ κ * c * X) ^ m * (V ^ κ * c * Y)) := by ring
    _ = _ := by rw [← e2]; ring

/-- eleven of the fifteen doubles of a four-dimensional box cross more than one wall -/
theorem eleven : ((Finset.univ : Finset (Fin 4 → ZMod 2)).filter
    fun f ↦ 2 ≤ ((Finset.univ : Finset (Fin 4)).filter fun i ↦ f i = 1).card).card = 11 := by
  decide

/-- **WHAT LIGHT ADDS.** Let the total carry the power `κ` of the size of the box besides, as
light's does with `κ = 1/2`. Then the product of the fifteen comes out too big, by `2 ^ (11 κ)`,
whatever the size and the shape of the box: by `2 ^ κ` for each of the eleven doubles that cross
more than one wall. -/
theorem light_among_the_fifteen (κ : ℝ) {V c X Y : ℝ} (hV : 0 < V) (Z : (Fin 4 → ZMod 2) → ℝ)
    (h : ∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), Z f = X ^ 14 * Y) :
    ∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), ((2 * V) ^ κ * c * Z f)
      = 2 ^ (11 * κ) * ((V ^ κ * c * X) ^ 14 * ((16 * V) ^ κ * c * Y)) := by
  have h1 := power_among_the_doubles (n := 4) (by norm_num) κ (c := c) hV Z h
  rw [h1]
  norm_num

/-- **TIME ALONE LEAVES NOTHING OVER.** With one direction there is one crossing, and it is the box
doubled all round: whatever the totals are, the product over all the doubles is the total of that
one. -/
theorem one_direction_leaves_nothing (Z : (Fin 1 → ZMod 2) → ℝ) :
    ∏ f ∈ Finset.univ.erase (0 : Fin 1 → ZMod 2), Z f = Z 1 := by
  rw [show Finset.univ.erase (0 : Fin 1 → ZMod 2) = {1} by decide, Finset.prod_singleton]

/-- the doubles in which everything that winds round the ways of `U` still comes home -/
def stays (f : Fin n → ZMod 2) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ u ∈ U, ch f u = 1

open Classical in
/-- What winds round the ways of `U` stays whole in `2 ^ n / |U| - 1` of the doubles. -/
theorem count_stays (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ((∑ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), if stays f U then (1 : ℝ) else 0) + 1)
      * Fintype.card U = 2 ^ n := by
  have h0 : stays (0 : Fin n → ZMod 2) U := fun u _ ↦ by rw [ch_symm, ch_zero_right]
  have h1 : (∑ f ∈ Finset.univ.erase (0 : Fin n → ZMod 2), if stays f U then (1 : ℝ) else 0) + 1
      = ∑ f : Fin n → ZMod 2, if stays f U then (1 : ℝ) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → ZMod 2)),
      ite_eq_left h0]; ring
  have h2 : ∀ f : Fin n → ZMod 2, ∑ u : U, ch f (u : Fin n → ZMod 2)
      = (if stays f U then (1 : ℝ) else 0) * Fintype.card U := by
    intro f
    by_cases hf : stays f U
    · rw [ite_eq_left hf, one_mul, Finset.sum_congr rfl (fun u _ ↦ hf u.1 u.2)]
      simp
    · rw [ite_eq_right hf, zero_mul]
      unfold stays at hf
      push Not at hf
      obtain ⟨w, hw, hw1⟩ := hf
      have hw2 : ch f w = -1 := (ch_eq f w).resolve_left hw1
      have h3 : ∑ u : U, ch f (u : Fin n → ZMod 2) = -∑ u : U, ch f (u : Fin n → ZMod 2) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (⟨w, hw⟩ : U))]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Equiv.coe_addRight, Submodule.coe_add, ch_add_right, hw2]; ring
      linarith
  rw [h1, Finset.sum_mul]
  simp_rw [← h2]
  rw [Finset.sum_comm]
  have h4 : ∀ u : U, ∑ f : Fin n → ZMod 2, ch f (u : Fin n → ZMod 2)
      = if u = 0 then (2 : ℝ) ^ n else 0 := by
    intro u
    have : ∑ f : Fin n → ZMod 2, ch f (u : Fin n → ZMod 2)
        = ∑ f : Fin n → ZMod 2, ch (u : Fin n → ZMod 2) f :=
      Finset.sum_congr rfl fun f _ ↦ ch_symm _ _
    rw [this, sum_ch]
    simp only [Submodule.coe_eq_zero]
  simp_rw [h4]
  rw [Finset.sum_ite_eq' Finset.univ (0 : U)]
  simp

open Classical in
/-- **WHAT A WORLD IS MADE OF.** Let `m U` be what winds round exactly the ways of `U`, each counted
for each place. The sum over the fifteen doubles, each of twice the size, counts it
`2 · (16 / |U| - 1)` times: what does not wind `30` times, what winds one way, as a particle does,
`14` times, two ways, as a string does, `6` times, three ways `2` times, and what fills all four
ways not at all. -/
theorem what_winds (m : Submodule (ZMod 2) (Fin 4 → ZMod 2) → ℝ) :
    ∑ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), 2 * ∑ U, (if stays f U then m U else 0)
      = ∑ U : Submodule (ZMod 2) (Fin 4 → ZMod 2), 2 * (16 / (Fintype.card U : ℝ) - 1) * m U := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have h := count_stays U
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), (if stays f U then (1 : ℝ) else 0)
      = 16 / (Fintype.card U : ℝ) - 1 := by
    rw [eq_sub_iff_add_eq, eq_div_iff hU.ne', h]; norm_num
  rw [← h1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs <;> ring

end Fifteen

/-! ## Two copies of the world, crossed -/

section Crossed

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE CROSSING.** Two copies of the box, `0` and `1`. Whoever leaves the box through its wall in
the direction `μ` comes back into the same copy if `f μ = 0`, and into the other copy if `f μ = 1`.
There are sixteen ways to do this. One of them leaves the two copies apart; the other fifteen make
one box out of them, of twice the size. -/
def crossed (N : Fin 4 → ℕ) (f : Fin 4 → ZMod 2) (μ : Fin 4) (z : Site4D N × ZMod 2) :
    Site4D N × ZMod 2 :=
  (shiftSite4D z.1 μ, if z.1 μ + 1 = 0 then z.2 + f μ else z.2)

/-- the place in the crossed box that is reached by the walk `w` -/
def reachCrossed (N : Fin 4 → ℕ) (f : Fin 4 → ZMod 2) (w : Fin 4 → ℤ) : Site4D N × ZMod 2 :=
  (fun μ ↦ ((w μ : ℤ) : ZMod (N μ)), ∑ μ, f μ * ((w μ / N μ : ℤ) : ZMod 2))

lemma crossed_snd (N : Fin 4 → ℕ) (f : Fin 4 → ZMod 2) (μ : Fin 4) (z : Site4D N × ZMod 2) :
    (crossed N f μ z).2 = if z.1 μ + 1 = 0 then z.2 + f μ else z.2 := rfl

lemma reachCrossed_step (N : Fin 4 → ℕ) [hN : ∀ μ, NeZero (N μ)] (f : Fin 4 → ZMod 2) (μ : Fin 4)
    (w : Fin 4 → ℤ) :
    reachCrossed N f (w + Pi.single μ 1) = crossed N f μ (reachCrossed N f w) := by
  have hpos : ∀ ν, 0 < N ν := fun ν ↦ Nat.pos_of_ne_zero (NeZero.ne (N ν))
  have hsame : ∀ ν, ν ≠ μ → (w + Pi.single μ 1 : Fin 4 → ℤ) ν = w ν := fun ν hν ↦ by simp [hν]
  have hself : (w + Pi.single μ 1 : Fin 4 → ℤ) μ = w μ + 1 := by simp
  refine Prod.ext ?_ ?_
  · funext ν
    simp only [reachCrossed, crossed, shiftSite4D]
    by_cases hν : ν = μ
    · subst hν; rw [hself, Function.update_self]; push_cast; rfl
    · rw [hsame ν hν, Function.update_of_ne hν]
  · have h2 : ((reachCrossed N f w).1 μ + 1 = 0) ↔ (N μ : ℤ) ∣ w μ + 1 := by
      have h0 : (reachCrossed N f w).1 μ = ((w μ : ℤ) : ZMod (N μ)) := rfl
      rw [h0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
    have h3 : ∑ ν ∈ Finset.univ.erase μ,
          f ν * (((w + Pi.single μ 1 : Fin 4 → ℤ) ν / N ν : ℤ) : ZMod 2)
        = ∑ ν ∈ Finset.univ.erase μ, f ν * ((w ν / N ν : ℤ) : ZMod 2) :=
      Finset.sum_congr rfl fun ν hν ↦ by rw [hsame ν (Finset.ne_of_mem_erase hν)]
    have h4 : (reachCrossed N f (w + Pi.single μ 1)).2
        = (reachCrossed N f w).2 + if (N μ : ℤ) ∣ w μ + 1 then f μ else 0 := by
      have e1 : (reachCrossed N f (w + Pi.single μ 1)).2
          = ∑ ν, f ν * (((w + Pi.single μ 1 : Fin 4 → ℤ) ν / N ν : ℤ) : ZMod 2) := rfl
      have e2 : (reachCrossed N f w).2 = ∑ ν, f ν * ((w ν / N ν : ℤ) : ZMod 2) := rfl
      rw [e1, e2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ), h3,
        ← Finset.add_sum_erase Finset.univ (fun ν ↦ f ν * ((w ν / N ν : ℤ) : ZMod 2))
          (Finset.mem_univ μ), hself, succ_ediv (hpos μ)]
      split_ifs <;> push_cast <;> ring
    rw [h4, crossed_snd]
    by_cases hd : (N μ : ℤ) ∣ w μ + 1
    · rw [ite_eq_left hd, ite_eq_left (h2.mpr hd)]
    · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd (h2.mp h)), add_zero]

lemma reachCrossed_eq_iff (N : Fin 4 → ℕ) [hN : ∀ μ, NeZero (N μ)] (f : Fin 4 → ZMod 2)
    (w w' : Fin 4 → ℤ) :
    reachCrossed N f w = reachCrossed N f w' ↔
      ∃ q : Fin 4 → ℤ, (∀ μ, w μ - w' μ = N μ * q μ) ∧ ∑ μ, f μ * ((q μ : ℤ) : ZMod 2) = 0 := by
  have hne : ∀ ν, (N ν : ℤ) ≠ 0 := fun ν ↦ by exact_mod_cast NeZero.ne (N ν)
  have hdiv : ∀ q : Fin 4 → ℤ, (∀ μ, w μ - w' μ = N μ * q μ) →
      ∀ μ, w μ / N μ = w' μ / N μ + q μ := by
    intro q hq μ
    have : w μ = w' μ + N μ * q μ := by linarith [hq μ]
    rw [this, Int.add_mul_ediv_left _ _ (hne μ)]
  have hsum : ∀ q : Fin 4 → ℤ, (∀ μ, w μ - w' μ = N μ * q μ) →
      ∑ μ, f μ * ((w μ / N μ : ℤ) : ZMod 2)
        = ∑ μ, f μ * ((w' μ / N μ : ℤ) : ZMod 2) + ∑ μ, f μ * ((q μ : ℤ) : ZMod 2) := by
    intro q hq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hdiv q hq μ]; push_cast; ring
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have h3 : ∀ μ, ∃ c : ℤ, w μ - w' μ = N μ * c := by
      intro μ
      have h4 := congrFun h1 μ
      simp only [reachCrossed] at h4
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h4
      exact ⟨-c, by linarith⟩
    choose q hq using h3
    refine ⟨q, hq, ?_⟩
    simp only [reachCrossed] at h2
    rw [hsum q hq] at h2
    exact left_eq_add.mp h2.symm
  · rintro ⟨q, hq, h0⟩
    refine Prod.ext ?_ ?_
    · funext μ
      simp only [reachCrossed]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-q μ, by linarith [hq μ]⟩
    · simp only [reachCrossed]
      rw [hsum q hq, h0, add_zero]

/-- A crossing that is not the empty one makes one box: every place of both copies can be
reached. -/
lemma reachCrossed_surjective (N : Fin 4 → ℕ) [hN : ∀ μ, NeZero (N μ)] (f : Fin 4 → ZMod 2)
    (hf : f ≠ 0) : Function.Surjective (reachCrossed N f) := by
  rintro ⟨x, a⟩
  have hx : ∀ μ, ∃ c : ℤ, ((c : ℤ) : ZMod (N μ)) = x μ := fun μ ↦ ZMod.intCast_surjective (x μ)
  choose c hc using hx
  obtain ⟨ν, hν⟩ := Function.ne_iff.mp hf
  have hν1 : f ν = 1 := (zmod2_cases (f ν)).resolve_left hν
  have hne : (N ν : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne (N ν)
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (a - ∑ μ, f μ * ((c μ / N μ : ℤ) : ZMod 2))
  refine ⟨c + Pi.single ν (N ν * r), Prod.ext ?_ ?_⟩
  · funext μ
    simp only [reachCrossed]
    by_cases hμ : μ = ν
    · subst hμ
      rw [Pi.add_apply, Pi.single_eq_same]
      push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, hc]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero, hc]
  · simp only [reachCrossed]
    have h1 : ∑ μ, f μ * (((c + Pi.single ν (N ν * r) : Fin 4 → ℤ) μ / N μ : ℤ) : ZMod 2)
        = ∑ μ, f μ * ((c μ / N μ : ℤ) : ZMod 2) + (r : ZMod 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ν),
        ← Finset.add_sum_erase Finset.univ (fun μ ↦ f μ * ((c μ / N μ : ℤ) : ZMod 2))
          (Finset.mem_univ ν), Pi.add_apply, Pi.single_eq_same, Int.add_mul_ediv_left _ _ hne, hν1]
      have h2 : ∑ μ ∈ Finset.univ.erase ν,
          f μ * (((c + Pi.single ν (N ν * r) : Fin 4 → ℤ) μ / N μ : ℤ) : ZMod 2)
          = ∑ μ ∈ Finset.univ.erase ν, f μ * ((c μ / N μ : ℤ) : ZMod 2) :=
        Finset.sum_congr rfl fun μ hμ ↦ by
          rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hμ), add_zero]
      rw [h2]; push_cast; ring
    rw [h1, hr]; ring

/-- the total of the two copies, crossed along `f` -/
def crossedTotal {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (f : Fin 4 → ZMod 2) : ℝ := total G R β K (crossed N f)

omit [T2Space G] [SecondCountableTopology G] in
/-- **FOUR OF THE FIFTEEN.** Two copies that are crossed through one wall alone are the box with
that one side doubled. These four crossings are the doublings that the comparison is made of. -/
theorem crossed_one_wall {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (N N' : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (ν : Fin 4) (h1 : N' ν = 2 * N ν)
    (h2 : ∀ μ, μ ≠ ν → N' μ = N μ) :
    crossedTotal G R β K N (Pi.single ν 1) = polyPartition4D G R β K N' := by
  have h0 : polyPartition4D G R β K N' = total G R β K (fun μ x ↦ shiftSite4D x μ) := rfl
  rw [h0]
  have hf : (Pi.single ν 1 : Fin 4 → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h ν
    simp at this
  refine total_eq_of_reach G R β K _ _ (reachCrossed N _)
    (fun w μ ↦ ((w μ : ℤ) : ZMod (N' μ))) (reachCrossed_surjective N _ hf) ?_
    (reachCrossed_step N _) ?_ (Equiv.refl _) fun w w' ↦ ?_
  · intro x
    have hx : ∀ μ, ∃ c : ℤ, ((c : ℤ) : ZMod (N' μ)) = x μ := fun μ ↦ ZMod.intCast_surjective (x μ)
    choose c hc using hx
    exact ⟨c, funext hc⟩
  · intro μ w
    funext κ
    simp only [shiftSite4D]
    by_cases hκ : κ = μ
    · subst hκ; rw [Function.update_self]; simp
    · rw [Function.update_of_ne hκ]; simp [hκ]
  · rw [reachCrossed_eq_iff]
    have hs : ∀ q : Fin 4 → ℤ, ∑ μ, (Pi.single ν 1 : Fin 4 → ZMod 2) μ * ((q μ : ℤ) : ZMod 2)
        = ((q ν : ℤ) : ZMod 2) := by
      intro q
      rw [Finset.sum_eq_single ν]
      · simp
      · intro μ _ hμ; simp [hμ]
      · intro h; exact absurd (Finset.mem_univ ν) h
    simp_rw [hs]
    constructor
    · rintro ⟨q, hq, h0⟩
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q ν) 2).mp h0
      funext μ
      simp only [Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      by_cases hμ : μ = ν
      · subst hμ
        rw [h1]; push_cast at hc ⊢
        exact ⟨-c, by linear_combination -(hq μ) - (N μ : ℤ) * hc⟩
      · rw [h2 μ hμ]; exact ⟨-q μ, by linear_combination -(hq μ)⟩
    · intro h
      have h3 : ∀ μ, ∃ c : ℤ, w μ - w' μ = N' μ * c := by
        intro μ
        have h4 := congrFun h μ
        simp only [Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply] at h4
        obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h4
        exact ⟨-c, by linarith⟩
      choose c hc using h3
      refine ⟨fun μ ↦ if μ = ν then 2 * c μ else c μ, fun μ ↦ ?_, ?_⟩
      · by_cases hμ : μ = ν
        · subst hμ
          have := hc μ
          rw [h1] at this; push_cast at this
          simp only [ite_true]; linear_combination this
        · have := hc μ
          rw [h2 μ hμ] at this
          simp only [hμ, ite_false]; exact this
      · simp only [ite_true]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨c ν, by push_cast; ring⟩

/-- **III'S NUMBER.** The totals of the fifteen crossings of two copies of a box, multiplied, and
measured against what they would come to if nothing in the box met anything: the fourteenth power of
the total of the box, times the total of the box doubled in every direction
(`law_of_the_fifteen`). -/
def crossingNumber {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] : ℝ :=
  (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), crossedTotal G R β K N f) /
    (polyPartition4D G R β K N ^ 14 * polyPartition4D G R β K (fun μ ↦ 2 * N μ))

end Crossed

end

end Aperanton.FifteenDoubles4D
