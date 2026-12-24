/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LatticeGaugeModel4D

/-!
# A checkerboard curvature of zero dyadic means against the curl form of a two-mode field

Namespace
`Aperanton.CheckerboardCurvatureOfZeroDyadicMeansAgainstTheCurlFormOfATwoModeField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The second difference of Wilson's weight at a background of curvature `F` along a field `X` of
the Lie algebra holds the curl form `|curl X|²` and the bracket term `⟨F, [X, X]⟩`. On the
field of two modes `X₁ = u T₁`, `X₂ = v T₂` of two directions, with `u`, `v` functions of the
coordinate `x₀` alone and the curvature `F₁₂ = f T₃`, `[T₁, T₂] = T₃`, the curl form is the sum
of the squares of the differences of `u` and of `v` along `x₀`, and the bracket term is the sum
of `f u v`. This module holds the two forms on a box `1, …, L` of the coordinate with the
value zero outside it: `dirForm` and `bracketForm`.

## What it holds

1. THE CHECKERBOARD HAS NO MEAN (`neg_one_pow_add_succ`, `sum_Ico_checkerboard`). The sum of
   `(-1)^k` over two neighbours is zero, and over every interval of even length it is zero: a
   curvature `r (-1)^{x₀}` has the mean zero over every cube of even side, and the size `r`.
2. THE TWO FORMS ON THE PLATEAU (`dirForm_one`, `dirForm_stag`, `bracketForm_one_stag`). For
   `L ≥ 1`: the plateau `u = 1` on the box has `dirForm = 2`; the staggered field
   `v = ε (-1)^k` has `dirForm = 2 ε² + 4 ε² (L - 1)`; and the bracket term of the two against
   the checkerboard of the size `r` is `2 r ε L`.
3. THE ENERGY OF THE TWO MODES (`twoMode_energy`, `twoMode_energy_quarter`,
   `twoMode_energy_neg`). The curl form less the bracket term is
   `2 + 2 ε² + 4 ε² (L - 1) - 2 r ε L`; at `ε = r / 4` it is `2 - r² / 8 - (r² / 4) L`, which is
   negative when `8 ≤ r² L`.
4. NO BOUND OF THE BRACKET TERM BY THE CURL FORM (`no_bound_of_bracket_by_curl`). For every
   `κ ≥ 0` and every `r > 0` there are `L ≥ 1` and `ε > 0` with the bracket term above `κ`
   times the curl form of the two modes.

## The domain of the theorems

Real sequences on the box `1, …, L`; no group and no measure. The statements are identities
and inequalities of finite sums.

## The control

The curvature of 1 lies in the set where the means of the curvature over the cubes of every
even side vanish and its size is `r`. So a bound of the bracket term by a constant times `r`
times the curl form, asked for every curvature of that set and every field, is false, and the
second difference of the weight has a direction of the value `-(r² / 4) L` up to a constant,
at every length `L` of the plateau: its size per unit of the squared length of the field does
not fall with the wavelength. A proof of a midpoint inequality on that set has to use more of
the curvature than its means over cubes. The checkerboard `F₁₂` alone is not the curvature of
a field of small curvature: its Bianchi identity asks the two other components to grow.
-/

set_option autoImplicit false

namespace Aperanton.CheckerboardCurvatureOfZeroDyadicMeansAgainstTheCurlFormOfATwoModeField4D

noncomputable section

/-! ## Section 1. The checkerboard -/

/-- The square of a sign. -/
theorem sq_neg_one_pow (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- The sign of the next site. -/
theorem neg_one_pow_succ' (k : ℕ) : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by
  rw [pow_succ]
  ring

/-- The checkerboard has the sum zero over two neighbours. -/
theorem neg_one_pow_add_succ (k : ℕ) : (-1 : ℝ) ^ k + (-1 : ℝ) ^ (k + 1) = 0 := by
  rw [neg_one_pow_succ']
  ring

/-- The checkerboard has the sum zero over every interval of even length. -/
theorem sum_Ico_checkerboard (a m : ℕ) :
    ∑ k ∈ Finset.Ico a (a + 2 * m), (-1 : ℝ) ^ k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : a + 2 * (m + 1) = a + 2 * m + 1 + 1 := by ring
      rw [h1, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih,
        zero_add]
      exact neg_one_pow_add_succ (a + 2 * m)

/-! ## Section 2. The two forms on a box -/

/-- The sum of the squares of the differences of a sequence on the box `1, …, L` with the value
zero at `0` and at `L + 1`. -/
def dirForm (L : ℕ) (u : ℕ → ℝ) : ℝ :=
  u 1 ^ 2 + u L ^ 2 + ∑ k ∈ Finset.Ico 1 L, (u (k + 1) - u k) ^ 2

/-- The bracket term of two sequences on the box against the checkerboard of the size `r`. -/
def bracketForm (L : ℕ) (r : ℝ) (u v : ℕ → ℝ) : ℝ :=
  2 * r * ∑ k ∈ Finset.Icc 1 L, (-1 : ℝ) ^ k * u k * v k

/-- The staggered field of the size `ε`. -/
def stag (ε : ℝ) (k : ℕ) : ℝ := ε * (-1 : ℝ) ^ k

/-- The plateau has the curl form two. -/
theorem dirForm_one (L : ℕ) : dirForm L (fun _ ↦ 1) = 2 := by
  simp only [dirForm, sub_self]
  norm_num

/-- The staggered field has the curl form `2 ε² + 4 ε² (L - 1)`. -/
theorem dirForm_stag {L : ℕ} (hL : 1 ≤ L) (ε : ℝ) :
    dirForm L (stag ε) = 2 * ε ^ 2 + 4 * ε ^ 2 * ((L : ℝ) - 1) := by
  simp only [dirForm, stag]
  have hterm : ∀ k : ℕ, (ε * (-1 : ℝ) ^ (k + 1) - ε * (-1 : ℝ) ^ k) ^ 2 = 4 * ε ^ 2 := by
    intro k
    have h1 := sq_neg_one_pow k
    rw [neg_one_pow_succ']
    have h2 : (ε * -(-1 : ℝ) ^ k - ε * (-1 : ℝ) ^ k) ^ 2 = 4 * ε ^ 2 * ((-1 : ℝ) ^ k) ^ 2 := by
      ring
    rw [h2, h1, mul_one]
  have hsum : ∑ k ∈ Finset.Ico 1 L, (ε * (-1 : ℝ) ^ (k + 1) - ε * (-1 : ℝ) ^ k) ^ 2 =
      4 * ε ^ 2 * ((L : ℝ) - 1) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hL, Nat.cast_one]
    ring
  have ha : (ε * (-1 : ℝ) ^ 1) ^ 2 = ε ^ 2 := by ring
  have hb : (ε * (-1 : ℝ) ^ L) ^ 2 = ε ^ 2 := by
    have h1 := sq_neg_one_pow L
    have h2 : (ε * (-1 : ℝ) ^ L) ^ 2 = ε ^ 2 * ((-1 : ℝ) ^ L) ^ 2 := by ring
    rw [h2, h1, mul_one]
  rw [hsum, ha, hb]
  ring

/-- The bracket term of the plateau and the staggered field is `2 r ε L`. -/
theorem bracketForm_one_stag (L : ℕ) (r ε : ℝ) :
    bracketForm L r (fun _ ↦ 1) (stag ε) = 2 * r * ε * L := by
  simp only [bracketForm, stag]
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * 1 * (ε * (-1 : ℝ) ^ k) = ε := by
    intro k
    have h1 := sq_neg_one_pow k
    have h2 : (-1 : ℝ) ^ k * 1 * (ε * (-1 : ℝ) ^ k) = ε * ((-1 : ℝ) ^ k) ^ 2 := by ring
    rw [h2, h1, mul_one]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel]
  ring

/-! ## Section 3. The energy of the two modes -/

/-- **The energy of the two modes.** The curl form of the plateau and of the staggered field
less their bracket term against the checkerboard of the size `r`. -/
theorem twoMode_energy {L : ℕ} (hL : 1 ≤ L) (r ε : ℝ) :
    dirForm L (fun _ ↦ 1) + dirForm L (stag ε) - bracketForm L r (fun _ ↦ 1) (stag ε) =
      2 + 2 * ε ^ 2 + 4 * ε ^ 2 * ((L : ℝ) - 1) - 2 * r * ε * L := by
  rw [dirForm_one, dirForm_stag hL, bracketForm_one_stag]
  ring

/-- At `ε = r / 4` the energy of the two modes is `2 - r² / 8 - (r² / 4) L`. -/
theorem twoMode_energy_quarter {L : ℕ} (hL : 1 ≤ L) (r : ℝ) :
    dirForm L (fun _ ↦ 1) + dirForm L (stag (r / 4)) -
        bracketForm L r (fun _ ↦ 1) (stag (r / 4)) =
      2 - r ^ 2 / 8 - r ^ 2 / 4 * L := by
  rw [twoMode_energy hL]
  ring

/-- **The energy of the two modes is negative on a long plateau.** For `8 ≤ r² L` the curl
form of the plateau and of the staggered field of the size `r / 4` is below their bracket term
against the checkerboard of the size `r`, by at least `r² / 8`. -/
theorem twoMode_energy_neg {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 8 ≤ r ^ 2 * L) :
    dirForm L (fun _ ↦ 1) + dirForm L (stag (r / 4)) -
        bracketForm L r (fun _ ↦ 1) (stag (r / 4)) ≤ -(r ^ 2 / 8) := by
  rw [twoMode_energy_quarter hL]
  linarith

/-! ## Section 4. No bound of the bracket term by the curl form -/

/-- **No bound of the bracket term by the curl form.** For every `κ ≥ 0` and every `r > 0`
there are a length `L ≥ 1` and a size `ε > 0` such that the bracket term of the plateau and the
staggered field against the checkerboard of the size `r` is above `κ` times their curl form. -/
theorem no_bound_of_bracket_by_curl {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) :
    ∃ (L : ℕ) (ε : ℝ), 1 ≤ L ∧ 0 < ε ∧
      κ * (dirForm L (fun _ ↦ 1) + dirForm L (stag ε)) <
        bracketForm L r (fun _ ↦ 1) (stag ε) := by
  have hk1 : 0 < κ + 1 := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = r / (4 * (κ + 1)) := ⟨_, rfl⟩
  have h4pos : 0 < 4 * (κ + 1) := mul_pos (by norm_num) hk1
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos hr h4pos
  have hεr : 4 * (κ + 1) * ε = r := by
    rw [hε, mul_comm]
    exact div_mul_cancel₀ r h4pos.ne'
  obtain ⟨L, hLgt⟩ := exists_nat_gt (max 1 (2 * κ / (r * ε / 2)))
  have hL1 : (1 : ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hLgt
  have hL1' : 1 ≤ L := by exact_mod_cast hL1.le
  have hL2 : 2 * κ / (r * ε / 2) < L := lt_of_le_of_lt (le_max_right _ _) hLgt
  have hpos : 0 < r * ε / 2 := div_pos (mul_pos hr hε0) two_pos
  have hL3 : 2 * κ < r * ε / 2 * L := by
    rw [div_lt_iff₀ hpos] at hL2
    linarith
  refine ⟨L, ε, hL1', hε0, ?_⟩
  rw [dirForm_one, dirForm_stag hL1', bracketForm_one_stag]
  -- the curl form is at most `2 + 4 ε² L`, and `4 κ ε² = (r - 4 ε) ε`
  have h4 : 4 * κ * ε = r - 4 * ε := by linarith
  have h5 : κ * (4 * ε ^ 2 * L) = (r - 4 * ε) * ε * L := by
    have h6 : κ * (4 * ε ^ 2 * L) = 4 * κ * ε * (ε * L) := by ring
    rw [h6, h4]
    ring
  have h7 : 0 ≤ κ * (2 * ε ^ 2) := mul_nonneg hκ (by positivity)
  have hLpos : (0 : ℝ) < L := by linarith
  have h8 : 0 < ε ^ 2 * (L : ℝ) := mul_pos (pow_pos hε0 2) hLpos
  nlinarith [h5, hL3, h7, h8]

end
end Aperanton.CheckerboardCurvatureOfZeroDyadicMeansAgainstTheCurlFormOfATwoModeField4D
