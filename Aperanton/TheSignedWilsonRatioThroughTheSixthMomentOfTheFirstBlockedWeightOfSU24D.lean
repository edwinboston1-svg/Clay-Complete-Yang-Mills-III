/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFourConvolvedSpinsAndTheSignedWilsonRatioThroughAllLevelsOfSU24D

/-!
# The signed Wilson ratio from the sixth Haar moment

Through coupling 19/100, the normalized first convolution is the sum
of one, a multiple of the defining character and a remainder bounded
by 1/1000. Retain the character in the quadratic term when integrating
the sixth power. Its squared Haar norm is one. The linear term vanishes
because the convolution has mass one.

The signed unit defect at level one is at most 67/500. Six doublings
put it under 1/80 at side 64. At subsequent levels the oscillation
estimate applies directly. This supplies one common side for the
signed ratios at all positive levels through 19/100. Including level
zero gives the full original Wilson interval through 1870267/10000000.
-/

set_option autoImplicit false

open MeasureTheory Real Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.EachZoom4D
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D (spinChar_tilted_inv)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D
  (integral_hconv_eq_mul)
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (conv4 convLog)
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (conv4_const_mul)
open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D (su2_window_1870267)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelDefect levelDefect_zero)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)
open private actual common_side to_all_sides itg from
  Aperanton.SignedWilsonComparisonBelowAnInverseBlockingThresholdOfSU24D

open private law_cont law_pos from
  Aperanton.TheFourConvolvedSpinsAndTheSignedWilsonRatioThroughAllLevelsOfSU24D

namespace Aperanton.WilsonInverseStep
noncomputable section
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

set_option maxHeartbeats 1800000 in
-- Exact rational evaluation of the two ballot columns and the tail.
private lemma moment_rows {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 19 / 25) :
    |spinLevel 1 t| ≤ 348 / 1000 ∧ |spinLevel 2 t| ≤ 85 / 1000 ∧
      ∀ m : ℕ, 3 ≤ m → |spinLevel m t| ≤ 11 / 500 := by
  refine ⟨?_, ?_, fun m hm ↦ ?_⟩
  · rw [abs_of_nonneg (spinLevel_one_nonneg ht)]
    exact spinLevel_one_le (K := 12) ht hu (by norm_num)
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · exact spinLevel_two_le (K := 12) ht hu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · by_cases h : 6 ≤ m
    · have he : tiltPoly 6 m (19 / 25) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [ballot_eq_zero ((Finset.mem_range.mp hn).trans_le h), Nat.cast_zero, mul_zero]
      refine (abs_spinLevel_le m (K := 6) ht hu (by norm_num)).trans ?_
      rw [he, div_le_iff₀ (by positivity)]
      have he' : (6 : ℝ) ≤ m := by exact_mod_cast h
      norm_num [Nat.factorial]
      linarith
    · interval_cases m <;>
        refine (abs_spinLevel_le _ (K := 10) ht hu (by norm_num)).trans ?_ <;>
        norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]

private def tailRow (m : ℕ) : ℝ :=
  if m = 2 then 85 / 1000 else 11 / 500

set_option maxHeartbeats 700000 in
-- Sum the eleven rational bounds including the uniform truncation error.
/-- Uniform distance of the normalized convolution from its first two characters. -/
theorem spin_remainder {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 19 / 25) (p : G) :
    |conv4 (spinDensity t) p - 1 - 2 * spinLevel 1 t ^ 4 * spinChar 1 p| ≤ 1 / 1000 := by
  obtain ⟨-, h2, hm⟩ := moment_rows ht hu
  have hrow (n : ℕ) : |spinLevel (n + 2) t| ≤ tailRow (n + 2) := by
    unfold tailRow
    split_ifs with he
    · rwa [he]
    · exact hm _ (by omega)
  have h := spin_cut_four (N := 12) (t := t)
    (by rw [abs_of_nonneg ht]; norm_num; linarith) p
  let F (m : ℕ) := ((m : ℝ) + 1) * spinLevel m t ^ 4 * spinChar m p
  let B (n : ℕ) := ((↑(n + 2) : ℝ) + 1) ^ 2 * tailRow (n + 2) ^ 4
  have he (n : ℕ) : |F (n + 2)| ≤ B n := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hrow n) 4
    have hq := abs_spinChar_le (n + 2) p
    unfold F B
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(n + 2) + 1)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hs : |∑ n ∈ Finset.range 11, F (n + 2)| ≤ ∑ n ∈ Finset.range 11, B n :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ he n)
  have hc : cutErr (12 + 1) t ≤ cutErr (12 + 1) (19 / 25) := by
    unfold cutErr
    rw [abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 25)]
    gcongr
  have hn : cutErr (12 + 1) (19 / 25) + ∑ n ∈ Finset.range 11, B n ≤ 1 / 1000 := by
    norm_num [cutErr, B, tailRow, Finset.sum_range_succ, Nat.factorial]
  change |conv4 (spinDensity t) p - ∑ m : Fin (12 + 1), F m| ≤ _ at h
  rw [Fin.sum_univ_eq_sum_range F, Finset.sum_range_succ',
    Finset.sum_range_succ' (fun n ↦ F (n + 1)) 11,
    show F 0 = 1 by simp [F, spinLevel_zero, spinChar_zero],
    show F (0 + 1) = 2 * spinLevel 1 t ^ 4 * spinChar 1 p by norm_num [F]] at h
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1, (abs_le.mp hs).1, hn, hc],
    by linarith only [(abs_le.mp h).2, (abs_le.mp hs).2, hn, hc]⟩

private lemma sixth_poly {x z : ℝ} (hz : |z| ≤ 59 / 1000)
    (hr : |x - z| ≤ 1 / 1000) :
    (1 + x) ^ 6 ≤ 1 + 6 * x + 17 * (z ^ 2 + 12 / 100000) := by
  have hx : |x| ≤ 6 / 100 := by
    rw [abs_le] at hz hr ⊢
    constructor <;> linarith
  have hs : x ^ 2 ≤ z ^ 2 + 12 / 100000 := by
    have h := mul_le_mul hr ((abs_add_le x z).trans (add_le_add hx hz))
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    linarith only [(abs_le.mp h).2]
  have hp (n : ℕ) : x ^ n ≤ (6 / 100 : ℝ) ^ n :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _)
  have hh : 15 + 20 * x + 15 * x ^ 2 + 6 * x ^ 3 + x ^ 4 ≤ 17 := by
    linarith only [(abs_le.mp hx).2, hp 2, hp 3, hp 4]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x), hs]

private lemma spin_main {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 19 / 25) :
    0 ≤ 2 * spinLevel 1 t ^ 4 ∧ 2 * spinLevel 1 t ^ 4 ≤ 294 / 10000 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (moment_rows ht hu).1 4
  rw [← abs_pow] at h
  exact ⟨by positivity, by linarith only [(abs_le.mp h).2]⟩

private lemma spin_small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 19 / 25) (x : G) :
    |2 * spinLevel 1 t ^ 4 * spinChar 1 x| ≤ 59 / 1000 := by
  have h := spin_main ht hu
  rw [abs_mul, abs_of_nonneg h.1]
  exact (mul_le_mul h.2 (abs_spinChar_le 1 x) (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma spin_mean (t : ℝ) :
    ∫ x, conv4 (spinDensity t) x ∂μ₀ = 1 := by
  have hi : (∫ x, spinDensity t x ∂μ₀) = 1 := by
    unfold spinDensity
    rw [integral_div]
    exact div_self (law_pos t).ne'
  have h := law_cont t
  have hc := continuous_hconv G h h
  rw [conv4, integral_hconv_eq_mul hc hc, integral_hconv_eq_mul h h, hi]
  norm_num

/-- Haar averaging keeps the exact second moment 1 of the fundamental character. -/
theorem spin_sixth {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 19 / 25) :
    ∫ x, conv4 (spinDensity t) x ^ 6 ∂μ₀ ≤ 1 + 67 / 4000 := by
  let f := conv4 (spinDensity t)
  let a := 2 * spinLevel 1 t ^ 4
  let z (x : G) := a * spinChar 1 x
  have hc := continuous_hconv G (law_cont t) (law_cont t)
  have hf : Continuous f := continuous_hconv G hc hc
  have hz : Continuous z := continuous_const.mul (continuous_spinChar _)
  have hz2 : (∫ x, z x ^ 2 ∂μ₀) = a ^ 2 := by
    simp_rw [z, mul_pow, sq (spinChar _ _), integral_const_mul,
      integral_spinChar_mul_self, mul_one]
  have hm : (∫ x, f x ∂μ₀) = 1 := spin_mean t
  have ha (x : G) : f x ^ 6 ≤ 6 * f x + 17 * z x ^ 2 - (5 - 17 * (12 / 100000)) := by
    have he := sixth_poly (x := f x - 1) (z := z x) (spin_small ht hu x)
      (spin_remainder ht hu x)
    rw [show 1 + (f x - 1) = f x by ring] at he
    linarith only [he]
  have h6 : Integrable (fun x ↦ 6 * f x) μ₀ := itg (continuous_const.mul hf)
  have h17 : Integrable (fun x ↦ 17 * z x ^ 2) μ₀ := itg (continuous_const.mul (hz.pow 2))
  have h := integral_mono (itg (show Continuous fun x ↦ f x ^ 6 from hf.pow 6))
    ((h6.add h17).sub (integrable_const _)) ha
  change (∫ x, f x ^ 6 ∂μ₀) ≤
    ∫ x, 6 * f x + 17 * z x ^ 2 - (5 - 17 * (12 / 100000)) ∂μ₀ at h
  rw [integral_sub (f := fun x ↦ 6 * f x + 17 * z x ^ 2) (h6.add h17)
    (integrable_const _), integral_add h6 h17, integral_const_mul, integral_const_mul,
    hm, hz2, integral_const, probReal_univ, one_smul] at h
  have h0 : a ^ 2 ≤ (294 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (spin_main ht hu).1 (spin_main ht hu).2 _
  exact h.trans (by linarith only [h0])

variable {β : ℝ}

private lemma four_pos_scale (hb : 0 ≤ β) (p : G) :
    exp (energy β 1 p) = tiltZ χ (4 * β) ^ 4 * conv4 (spinDensity (4 * β)) p := by
  have hf : (fun z : G ↦ exp (4 * (β * χ z))) =
      fun z ↦ tiltZ χ (4 * β) * spinDensity (4 * β) z := by
    funext z
    unfold spinDensity
    rw [mul_assoc 4 β]
    have hn := law_pos (4 * β)
    field_simp
  have hh : 0 < conv4 (fun z : G ↦ exp (4 * (β * χ z))) p :=
    (actual hb 0).four.conv.conv.pos p
  change exp (convLog (fun z ↦ β * χ z) 4 0 p) = _
  rw [convLog, zero_mul, add_zero, exp_log hh, hf, conv4_const_mul]

/-- The spatial integral cancels on the unit box before the spin bound is applied. -/
theorem first_unit (hb : 0 ≤ β) (hu : β ≤ 19 / 100) :
    levelDefect χ β 1 1 ≤ 67 / 500 := by
  let t := 4 * β
  let c := tiltZ χ t ^ 4
  have hp : 0 < c := pow_pos (law_pos t) _
  have hm : (∫ p, exp (energy β 1 p) ∂μ₀) = c := by
    simp_rw [four_pos_scale hb, integral_const_mul, spin_mean, mul_one]
    rfl
  have h6 : (∫ p, exp (energy β 1 p) ^ 6 ∂μ₀) ≤ c ^ 6 * (1 + 67 / 4000) := by
    simp_rw [four_pos_scale hb, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (spin_sixth (by positivity) (by linarith)) (by positivity)
  have ht : 0 < ∫ p, exp (energy β 1 p) ^ 6 ∂μ₀ := by
    simp_rw [← exp_nat_mul]
    exact integral_exp_pos (itg (Real.continuous_exp.comp
      (continuous_const.mul (actual hb 1).cont_energy)))
  have h := log_le_log ht h6
  rw [log_mul (by positivity) (by norm_num), log_pow] at h
  have hh := defect_le_slice_cost (actual hb 1) 1
  rw [seamCost, hm] at hh
  rw [levelDefect_eq χ hb]
  change swapDefect4D G (energy β 1) 1 1 ≤ _
  push_cast at h hh
  linarith only [h, hh, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 67 / 4000)]

theorem first_side_64 (hb : 0 ≤ β) (hu : β ≤ 19 / 100) :
    levelDefect χ β 1 64 ≤ 1 / 80 := by
  have h (j : ℕ) : 71 / 10 * levelDefect χ β 1 (2 ^ j) ≤ (119 / 125 : ℝ) ^ (2 ^ j : ℕ) := by
    induction j with
    | zero => norm_num; linarith only [first_unit hb hu]
    | succ j ih =>
      have h0 : 0 ≤ levelDefect χ β 1 (2 ^ j) := by
        rw [levelDefect_eq χ hb]; exact defect_nonneg (actual hb _) _
      have hsmall : levelDefect χ β 1 (2 ^ j) < 7 / 50 := by
        have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 119 / 125)
          (by norm_num) (show 1 ≤ 2 ^ j from Nat.succ_le_of_lt (by positivity : 0 < 2 ^ j))
        rw [pow_one] at hh
        linarith only [ih, hh]
      have hd := (ZoomSevenFiftieths4D.levelDefect_double_pairs su2FundRep hb 1 _).1 hsmall
      rw [pow_succ' 2 j, pow_mul']
      linarith only [hd, pow_le_pow_left₀ (by positivity) ih 2]
  have h6 := h 6
  norm_num at h6
  linarith only [h6]

private lemma second_range (hb : 0 ≤ β) (hu : β ≤ 19 / 100) (x y : G) :
    energy β 2 x - energy β 2 y ≤ 11 / 100 := by
  have hd (p : G) : |conv4 (spinDensity (4 * β)) p - 1| ≤ 6 / 100 := by
    have ht : 0 ≤ 4 * β := by positivity
    have ht' : 4 * β ≤ 19 / 25 := by linarith
    have h1 := abs_le.mp (spin_remainder ht ht' p)
    have h2 := abs_le.mp (spin_small ht ht' p)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 (p q : G) : energy β 1 p - energy β 1 q ≤ 14 / 100 := by
    rw [sub_le_iff_le_add, ← exp_le_exp, exp_add, four_pos_scale hb, four_pos_scale hb,
      mul_left_comm (exp (14 / 100))]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (law_pos _).le 4)
    refine le_trans (b := 106 / 100) (by linarith only [(abs_le.mp (hd p)).2]) ?_
    exact le_trans (by norm_num : (106 : ℝ) / 100 ≤ (14 / 100 + 1) * (94 / 100))
      (mul_le_mul (add_one_le_exp _) (by linarith only [(abs_le.mp (hd q)).1])
        (by norm_num) (exp_pos _).le)
  exact (blocking_range (actual hb 1) h1 x y).trans (by norm_num)

/-- One starting side for all positive levels through 19/100. At level zero
the strict Wilson row gives the same result through 1870267/10000000. -/
theorem signed_window_moment :
    ∃ M : ℕ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 19 / 100 →
      ∀ k : ℕ, (k ≠ 0 ∨ β ≤ 1870267 / 10000000) →
      ∀ i N : ℕ, ∀ [NeZero N], 2 ^ i * M ≤ N →
        levelDefect χ β k N ≤ 25 * (1 / 11) ^ (2 ^ i : ℕ) ∧
        exp (-(25 * (1 / 11) ^ (2 ^ i : ℕ))) ≤
          boxRatio β k (2 * N) / boxRatio β (k + 1) N ∧
        boxRatio β k (2 * N) / boxRatio β (k + 1) N ≤
          exp (25 * (1 / 11) ^ (2 ^ i : ℕ)) := by
  obtain ⟨M, hm, hs⟩ := common_side
  obtain ⟨T, ht⟩ := su2_window_1870267
  refine ⟨M + T + 64, by omega, fun β hb hu k hk i N _ hn ↦ ?_⟩
  have hd (j : ℕ) : ∀ x y, energy β (j + 2) x - energy β (j + 2) y ≤ 11 / 100 := by
    induction j with
    | zero => exact second_range hb hu
    | succ j ih =>
      exact fun x y ↦ (blocking_range (actual hb (j + 2)) ih x y).trans (by norm_num)
  have hbox (l n : ℕ) (hl : l ≠ 0 ∨ β ≤ 1870267 / 10000000)
      (h : 2 ^ i * (M + T + 64) ≤ n) :
      0 ≤ levelDefect χ β l n ∧ levelDefect χ β l n ≤ 25 * (1 / 11) ^ (2 ^ i : ℕ) := by
    cases l with
    | zero =>
      apply to_all_sides hb 0 (M := M + T + 64) (by omega) _ i n h
      rw [levelDefect_zero]
      exact ht _ (by omega) _ hb (hl.resolve_left (by simp))
    | succ j =>
      cases j with
      | zero =>
        exact to_all_sides hb 1 (M := 64) (by decide) (first_side_64 hb hu) i n
          ((Nat.mul_le_mul_left _ (show 64 ≤ M + T + 64 by omega)).trans h)
      | succ j =>
        apply to_all_sides hb (j + 2) hm _ i n
          ((Nat.mul_le_mul_left _ (show M ≤ M + T + 64 by omega)).trans h)
        rw [levelDefect_eq χ hb]
        exact hs _ (actual hb _).cont_energy (hd j)
  have ha := hbox k (2 * N) hk (by omega)
  have hc := hbox (k + 1) N (.inl (by omega)) hn
  rw [(signed_ratio hb k N).1, weightedMove_eq (continuous_charPlaq G su2FundRep)
    (charPlaq_conj G su2FundRep) hb, exp_le_exp, exp_le_exp]
  exact ⟨(hbox k N hk hn).2, by linarith only [ha.2, hc.1], by linarith only [ha.1, hc.2]⟩

/-- A fine level hot on every side is excluded throughout the whole
initial Wilson interval. Above that interval through 19/100 only level
zero can be hot. This conclusion does not need coldness at the next level. -/
theorem no_hot_level_moment (hb : 0 ≤ β) (hu : β ≤ 19 / 100) (k : ℕ)
    (hk : k ≠ 0 ∨ β ≤ 1870267 / 10000000) :
    ¬ ∀ N : ℕ, 0 < N → 21 / 200 ≤ levelDefect χ β k N := by
  intro h
  obtain ⟨M, hm, ha⟩ := signed_window_moment
  have hn : 0 < 2 ^ 2 * M := by positivity
  let _ : NeZero (2 ^ 2 * M) := ⟨hn.ne'⟩
  exact (h _ hn).not_gt ((ha β hb hu k hk 2 _ le_rfl).1.trans_lt (by norm_num))

end
end Aperanton.WilsonInverseStep
