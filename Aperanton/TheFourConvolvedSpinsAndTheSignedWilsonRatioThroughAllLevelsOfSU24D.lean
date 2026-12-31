/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedPartitionRatiosOnOneSliceOfTheSU2WilsonHierarchy4D
import Aperanton.ChainRuleForTheSpinCharactersOfASquareOfSU2OnTheSlice4D
import Aperanton.LayerOfSU2WithItsWeightCutAtASpinAndItsDistanceFromTheLayer4D
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceGivenTheLinksOffIt4D
import Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D

/-!
# Fourfold convolution on SU(2) and the signed ratio at every level

Expand one Wilson density to a finite sum of characters. Each of the three
remaining Haar convolutions contracts the uniform error and contributes
one exact spin eigenvalue. At tilt at most 371/500 the terms through index
12 and the rigorous tail give distance at most 547/10000 from one.

At coupling at most 371/2000 the first blocked log weight therefore has
oscillation at most 11/100. The original level uses the strict one-link
row at 1870267/10000000. The first and subsequent levels use the proved
range bounds. The resulting signed partition ratio holds on one common
range of sides independent of the level and the coupling in this interval.
-/

set_option autoImplicit false

open MeasureTheory Real Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.EachZoom4D
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D (spinChar_tilted_inv)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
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

namespace Aperanton.WilsonInverseStep
noncomputable section
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

private lemma regroup {f g h : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (p : G) :
    hconv G (hconv G f g) h p = hconv G f (hconv G g h) p := by
  let H (y u : G) := f (p * u⁻¹) * (g (u * y⁻¹) * h y)
  have hc : Continuous (Function.uncurry H) :=
    (hf.comp (continuous_const.mul continuous_snd.inv)).mul
      ((hg.comp (continuous_snd.mul continuous_fst.inv)).mul (hh.comp continuous_fst))
  have he (y : G) : hconv G f g (p * y⁻¹) * h y = ∫ u, H y u ∂μ₀ := by
    rw [hconv, ← integral_mul_const, ← integral_mul_right_eq_self (μ := μ₀) (H y) y]
    simp only [H, mul_inv_rev, mul_inv_cancel, mul_one, mul_assoc]
  unfold hconv
  simp_rw [show ∀ y, (∫ x, f (p * y⁻¹ * x⁻¹) * g x ∂μ₀) * h y =
    ∫ u, H y u ∂μ₀ from he]
  rw [integral_integral_swap
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [H, integral_const_mul]

/-- Density of the Wilson tilt with respect to probability Haar measure. -/
def spinDensity (t : ℝ) (x : G) := exp (t * χ x) / tiltZ χ t

private lemma law_cont (t : ℝ) : Continuous (spinDensity t) :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_charPlaq G su2FundRep))).div_const _

private lemma law_pos (t : ℝ) : 0 < tiltZ χ t :=
  tiltZ_pos (continuous_charPlaq G su2FundRep) t

private lemma avg_step {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (he : ∀ x, |f x - g x| ≤ ε) (t : ℝ) (p : G) :
    |hconv G f (spinDensity t) p - hconv G g (spinDensity t) p| ≤ ε := by
  have hmass : (∫ y, spinDensity t y ∂μ₀) = 1 := by
    unfold spinDensity
    rw [integral_div]
    exact div_self (law_pos t).ne'
  have hi {a : G → ℝ} (ha : Continuous a) :
      Integrable (fun y ↦ a (p * y⁻¹) * spinDensity t y) μ₀ :=
    itg ((ha.comp (continuous_const.mul continuous_inv)).mul (law_cont t))
  rw [hconv, hconv, ← integral_sub (hi hf) (hi hg)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hu := integral_mono ((hi hf).sub (hi hg)).abs ((itg (ν := μ₀) (law_cont t)).const_mul ε)
    (fun y ↦ by
      change |f (p * y⁻¹) * spinDensity t y - g (p * y⁻¹) * spinDensity t y| ≤ ε * spinDensity t y
      have h0 : 0 < spinDensity t y := div_pos (exp_pos _) (law_pos _)
      rw [← sub_mul, abs_mul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_right (he _) h0.le)
  exact hu.trans_eq ((integral_const_mul ε (spinDensity t)).trans (by rw [hmass, mul_one]))

private def band (t : ℝ) (N j : ℕ) (p : G) :=
  ∑ m : Fin (N + 1), (cutCoef m t * spinLevel m t ^ j) * spinChar m p

private lemma band_cont (t : ℝ) (N j : ℕ) : Continuous (band t N j) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_spinChar _)

private lemma band_step (t : ℝ) (N j : ℕ) (p : G) :
    hconv G (band t N j) (spinDensity t) p = band t N (j + 1) p := by
  have he (m : ℕ) : (∫ y, spinChar m (p * y⁻¹) * spinDensity t y ∂μ₀) =
      spinLevel m t * spinChar m p := by
    have h := spinChar_tilted_inv m t 1 p 1
    simp only [mul_one] at h
    simp_rw [spinDensity, ← mul_div_assoc, mul_comm (spinChar m _)]
    rw [integral_div, h]
    have hz := (law_pos t).ne'
    field_simp
  unfold band hconv
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun (m : Fin (N + 1)) _ ↦ itg (show Continuous (fun y ↦
    cutCoef m t * spinLevel m t ^ j * spinChar m (p * y⁻¹) * spinDensity t y) from
    (continuous_const.mul ((continuous_spinChar _).comp
      (continuous_const.mul continuous_inv))).mul (law_cont t))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_assoc (cutCoef m t * spinLevel m t ^ j), integral_const_mul, he, pow_succ]
  ring

/-- The error from cutting just one density survives three more convolutions
with no growth. The other three factors give exact spin eigenvalues. -/
theorem spin_cut_four {t : ℝ} {N : ℕ} (ht : 2 * |t| ≤ ((N : ℝ) + 2) / 2) (p : G) :
    |conv4 (spinDensity t) p -
      ∑ m : Fin (N + 1), ((m.val : ℝ) + 1) * spinLevel m t ^ 4 * spinChar m p| ≤
      cutErr (N + 1) t := by
  have h0 (x : G) : |spinDensity t x - band t N 0 x| ≤ cutErr (N + 1) t := by
    rw [abs_sub_comm]
    simpa only [band, pow_zero, mul_one, cutW, spinDensity] using abs_cutW_sub_le ht x
  have h := law_cont t
  have h1 := avg_step h (band_cont t N 0) h0 t
  simp_rw [band_step] at h1
  have h2 := avg_step (continuous_hconv G h h) (band_cont t N 1) h1 t
  simp_rw [band_step] at h2
  have h3 := avg_step (continuous_hconv G (continuous_hconv G h h) h)
    (band_cont t N 2) h2 t p
  rw [regroup (continuous_hconv G h h) h h, band_step] at h3
  have he : band t N 3 p =
      ∑ m : Fin (N + 1), ((m.val : ℝ) + 1) * spinLevel m t ^ 4 * spinChar m p := by
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [cutCoef]; ring
  rw [← he]
  exact h3

set_option maxHeartbeats 1800000 in
-- Exact rational evaluation of the two ballot columns and the tail.
private lemma spin_rows {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 371 / 500) :
    |spinLevel 1 t| ≤ 3411 / 10000 ∧ |spinLevel 2 t| ≤ 81 / 1000 ∧
      ∀ m : ℕ, 3 ≤ m → |spinLevel m t| ≤ 1 / 50 := by
  refine ⟨?_, ?_, fun m hm ↦ ?_⟩
  · rw [abs_of_nonneg (spinLevel_one_nonneg ht)]
    exact spinLevel_one_le (K := 12) ht hu (by norm_num)
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · exact spinLevel_two_le (K := 12) ht hu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · by_cases h : 6 ≤ m
    · have he : tiltPoly 6 m (371 / 500) = 0 := by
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

private def upperRow (m : ℕ) : ℝ :=
  if m = 1 then 3411 / 10000 else if m = 2 then 81 / 1000 else 1 / 50

set_option maxHeartbeats 700000 in
-- Sum the twelve rational bounds including the uniform truncation error.
/-- Uniform distance of the normalized convolution from the Haar density. -/
theorem first_box_sum {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 371 / 500) (p : G) :
    |conv4 (spinDensity t) p - 1| ≤ 547 / 10000 := by
  obtain ⟨h1, h2, hm⟩ := spin_rows ht hu
  have hrow (n : ℕ) : |spinLevel (n + 1) t| ≤ upperRow (n + 1) := by
    unfold upperRow
    split_ifs with he he
    · rwa [he]
    · rwa [he]
    · exact hm _ (by omega)
  have h := spin_cut_four (N := 12) (t := t)
    (by rw [abs_of_nonneg ht]; norm_num; linarith) p
  let F (m : ℕ) := ((m : ℝ) + 1) * spinLevel m t ^ 4 * spinChar m p
  let B (n : ℕ) := ((↑(n + 1) : ℝ) + 1) ^ 2 * upperRow (n + 1) ^ 4
  have he (n : ℕ) : |F (n + 1)| ≤ B n := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hrow n) 4
    have hq := abs_spinChar_le (n + 1) p
    unfold F B
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(n + 1) + 1)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hs : |∑ n ∈ Finset.range 12, F (n + 1)| ≤ ∑ n ∈ Finset.range 12, B n :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ he n)
  have hc : cutErr (12 + 1) t ≤ cutErr (12 + 1) (371 / 500) := by
    unfold cutErr
    rw [abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 371 / 500)]
    gcongr
  have hn : cutErr (12 + 1) (371 / 500) + ∑ n ∈ Finset.range 12, B n ≤ 547 / 10000 := by
    norm_num [cutErr, B, upperRow, Finset.sum_range_succ, Nat.factorial]
  change |conv4 (spinDensity t) p - ∑ m : Fin (12 + 1), F m| ≤ _ at h
  rw [Fin.sum_univ_eq_sum_range F, Finset.sum_range_succ',
    show F 0 = 1 by simp [F, spinLevel_zero, spinChar_zero]] at h
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1, (abs_le.mp hs).1, hn, hc],
    by linarith only [(abs_le.mp h).2, (abs_le.mp hs).2, hn, hc]⟩

/-- The oscillation of the first blocked energy, through coupling 371/2000. -/
theorem first_spin_range {β : ℝ} (hb : 0 ≤ β) (hu : β ≤ 371 / 2000) (x y : G) :
    energy β 1 x - energy β 1 y ≤ 11 / 100 := by
  let t := 4 * β
  have ht : 0 ≤ t := by unfold t; positivity
  have hu' : t ≤ 371 / 500 := by unfold t; linarith
  have h := first_box_sum ht hu'
  have hp (p : G) : 0 < conv4 (spinDensity t) p := by linarith only [(abs_le.mp (h p)).1]
  have he (p : G) : energy β 1 p =
      log (tiltZ χ t ^ 4) + log (conv4 (spinDensity t) p) := by
    have hz := law_pos t
    have hf : (fun z : G ↦ exp (4 * (β * χ z))) = fun z ↦ tiltZ χ t * spinDensity t z := by
      funext z
      unfold spinDensity t
      rw [mul_assoc 4 β]
      have hn := law_pos (4 * β)
      field_simp
    change convLog (fun z ↦ β * χ z) 4 0 p = _
    rw [convLog, hf, conv4_const_mul, zero_mul, add_zero,
      log_mul (pow_pos hz _).ne' (hp _).ne']
  have hl : 10547 / 10000 ≤ exp (11 / 100) * (9453 / 10000) := by
    have h₁ := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 100) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h₁
    linarith
  rw [he, he, add_sub_add_left_eq_sub, ← log_div (hp _).ne' (hp _).ne']
  apply exp_le_exp.mp
  rw [exp_log (div_pos (hp _) (hp _)), div_le_iff₀ (hp _)]
  exact le_trans (by linarith only [(abs_le.mp (h x)).2] : conv4 (spinDensity t) x ≤ 10547 / 10000)
    (hl.trans (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (h y)).1])
      (exp_pos _).le))

/-- One lower side for the original Wilson weight and every blocked weight,
with the signed ratio of the fine and coarse partition quotients. -/
theorem all_levels_spin_window :
    ∃ M : ℕ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 371 / 2000 → ∀ k i N : ℕ, ∀ [NeZero N],
      2 ^ i * M ≤ N →
        levelDefect χ β k N ≤ 25 * (1 / 11) ^ (2 ^ i : ℕ) ∧
        exp (-(25 * (1 / 11) ^ (2 ^ i : ℕ))) ≤
          boxRatio β k (2 * N) / boxRatio β (k + 1) N ∧
        boxRatio β k (2 * N) / boxRatio β (k + 1) N ≤
          exp (25 * (1 / 11) ^ (2 ^ i : ℕ)) := by
  obtain ⟨M, hm, hs⟩ := common_side
  obtain ⟨T, ht⟩ := su2_window_1870267
  refine ⟨M + T, by omega, fun β hb hu k i N _ hn ↦ ?_⟩
  have hd (j : ℕ) : ∀ x y, energy β (j + 1) x - energy β (j + 1) y ≤ 11 / 100 := by
    induction j with
    | zero => exact first_spin_range hb hu
    | succ j ih =>
      exact fun x y ↦ (blocking_range (actual hb (j + 1)) ih x y).trans (by norm_num)
  have hbox (l n : ℕ) (h : 2 ^ i * (M + T) ≤ n) :
      0 ≤ levelDefect χ β l n ∧ levelDefect χ β l n ≤ 25 * (1 / 11) ^ (2 ^ i : ℕ) := by
    cases l with
    | zero =>
      apply to_all_sides hb 0 (M := M + T) (by omega) _ i n h
      rw [levelDefect_zero]
      exact ht _ (by omega) _ hb (by linarith)
    | succ j =>
      apply to_all_sides hb (j + 1) hm _ i n
        ((Nat.mul_le_mul_left _ (Nat.le_add_right M T)).trans h)
      rw [levelDefect_eq χ hb]
      exact hs _ (actual hb _).cont_energy (hd j)
  have ha := hbox k (2 * N) (by omega)
  have hc := hbox (k + 1) N hn
  rw [(signed_ratio hb k N).1, weightedMove_eq (continuous_charPlaq G su2FundRep)
    (charPlaq_conj G su2FundRep) hb, exp_le_exp, exp_le_exp]
  exact ⟨(hbox k N hn).2, by linarith only [ha.2, hc.1], by linarith only [ha.1, hc.2]⟩

/-- No level can be hot on every side, even at the stricter 21/200 test. -/
theorem no_hot_to_cold_spin_window {β : ℝ} (hb : 0 ≤ β) (hu : β ≤ 371 / 2000) (k : ℕ) :
    ¬ ((∀ N : ℕ, 0 < N → 21 / 200 ≤ levelDefect χ β k N) ∧
      Tendsto (fun N : ℕ ↦ levelDefect χ β (k + 1) N) atTop (𝓝 0)) := by
  rintro ⟨h, -⟩
  obtain ⟨M, hm, ha⟩ := all_levels_spin_window
  have hn : 0 < 2 ^ 2 * M := by positivity
  let _ : NeZero (2 ^ 2 * M) := ⟨hn.ne'⟩
  exact (h _ hn).not_gt ((ha β hb hu k 2 _ le_rfl).1.trans_lt (by norm_num))

/-- Beyond the first blocking the side can be as small as one. -/
theorem spin_window_all_sides {β : ℝ} (hb : 0 ≤ β) (hu : β ≤ 371 / 2000)
    (j i N : ℕ) [NeZero N] (hi : 2 ^ i ≤ N) :
    1250 * |weightedMove χ β (2 + j) N| ≤ (5 / 6 : ℝ) ^ (4 ^ j * 2 ^ i : ℕ) ∧
    exp (-((5 / 6 : ℝ) ^ (4 ^ j * 2 ^ i : ℕ) / 1250)) ≤ boxRatio β (2 + j) N :=
  ratio_after hb 1 (first_spin_range hb hu) j i N hi

end
end Aperanton.WilsonInverseStep
