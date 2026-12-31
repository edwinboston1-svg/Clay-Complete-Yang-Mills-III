/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WilsonEdgeOnTwoConditionedCuts4D
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Signed Wilson reading with the wire mean removed

Use the pairing on the common field to compare a cut surrogate with the
exact folded response. Removing its own wire mean is an orthogonal operation.
The last estimates price a transfer remainder. The retained signed response
is still needed at the displayed allowance.
-/

namespace Aperanton.WilsonSignedWireBudget4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonRectanglePairedCollarIncrements4D
open Aperanton.WilsonEdgeOnTwoConditionedCuts4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (cont)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
  (abs_wilsonPlaq_le_and_one_pos)
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D (fundamental)

set_option autoImplicit false
noncomputable section

section Pair

variable {S : Fin 4 → ℕ} [∀ μ, NeZero (S μ)]

theorem square_test (t : ℝ) (X Y : Obs S) (c : ℝ) :
    0 ≤ bracket t X X * (c * c) + 2 * bracket t X Y * c + bracket t Y Y := by
  have h := positive t (Y + c • X)
  rw [add_right, symmetry t _ Y, add_right, scale_right t Y X, symmetry t Y X,
    scale_right, symmetry t _ X, add_right, scale_right] at h
  linarith

theorem paired_test (t : ℝ) (w : ℕ → ℝ) (h : ∀ v, |w v| ≤ 1)
    (k i : ℕ) (a : Bool) (v : ℕ) (X Y : Obs S) (c : ℝ) :
    0 ≤ bracket t X X * (c * c) + 2 * branches t w k i a v X Y * c + bracket t Y Y := by
  induction k generalizing i a v X Y with
  | zero =>
    rw [branches]
    have hw : 0 ≤ 1 - w v ^ 2 := by
      have hv := abs_le.mp (h v)
      nlinarith [hv.1, hv.2]
    have h1 := mul_nonneg (mul_nonneg (positive t X) hw) (sq_nonneg c)
    linarith [square_test t X Y (w v * c)]
  | succ k ih =>
    let R := redraw (N := S) t (free i)
    have hp := ih (i+1) true (if a then v else v+1) (R X) (R Y)
    have hm := ih (i+1) false (if a then v+1 else v) (X - R X) (Y - R Y)
    dsimp only [R] at hp hm
    rw [contact, contact] at hm
    simp only [branches]
    linarith

theorem paired_sq (t : ℝ) (w : ℕ → ℝ) (h : ∀ v, |w v| ≤ 1)
    (n : ℕ) (X Y : Obs S) :
    bracket t X (folded t w n Y) ^ 2 ≤ bracket t X X * bracket t Y Y := by
  rw [paired]
  have hd := discrim_le_zero (paired_test t w h n 1 true 0
    (redraw t (free 0) X) (redraw t (free 0) Y))
  unfold discrim at hd
  have hp (Z : Obs S) : bracket t (redraw t (free 0) Z) (redraw t (free 0) Z) ≤
      bracket t Z Z := by
    have h0 := positive t (Z - redraw t (free 0) Z)
    rw [contact] at h0
    exact sub_nonneg.mp h0
  linarith [mul_le_mul (hp X) (hp Y) (positive t _) (positive t _)]

theorem cell_bound (t : ℝ) (S : Fin 4 → ℕ) [∀ μ, NeZero (S μ)] :
    bracket t (cell t S) (cell t S) ≤ 1 := by
  let X : Obs S := ⟨plaqCubeCellField chi 0, continuous_plaqCubeCellField cont _⟩
  let c := ymExpect4D SU2Group chi t S X
  have hu : bracket t (1 : Obs S) 1 = 1 := by
    simpa only [bracket, ContinuousMap.one_apply, mul_one] using
      ymExpect4D_one SU2Group cont t S
  have hx : bracket t X 1 = c := by simp only [bracket, ContinuousMap.one_apply, mul_one, c]
  have hb : bracket t X X ≤ 1 := by
    rw [← ymExpect4D_one SU2Group cont t S]
    refine ymExpect4D_mono SU2Group cont t S (X.continuous.mul X.continuous)
      continuous_const (fun U ↦ ?_)
    have h := abs_wilsonPlaq_le_and_one_pos fundamental
    have h1 : |X U| ≤ 1 := abs_plaqCubeCellField_le _ h.1 h.2 0 U
    have h2 := abs_le.mp h1
    nlinarith [h2.1, h2.2]
  have he : cell t S = X - c • (1 : Obs S) := by
    ext U
    change X U - c = X U - c * 1
    rw [mul_one]
  rw [he, sub_left, sub_right, scale_right, symmetry t (c • (1 : Obs S)),
    scale_right, sub_left, symmetry t (c • (1 : Obs S)), scale_right, hx, hu]
  nlinarith [sq_nonneg c]

end Pair

section Wire

variable {N : ℕ} [NeZero N] {W : Type*} [MeasurableSpace W]
  {t : ℝ} {wire : Slice N × Slice N → W} (L : WireLaw N t wire)

/-- Squared loss when subtracting the wire mean of an arbitrary cut error. -/
theorem remove_wire (R A : Obs (box N)) (hr : exterior away R)
    (g : W → ℝ) (hg : ∀ U, A U = g (wire (cuts U)))
    (hm : ∀ z, ∫ U, R U ∂L.K z = g z) :
    bracket t (R - A) (R - A) = bracket t R R - bracket t A A := by
  have ha : exterior away A := by
    intro U V h
    rw [hg, hg V, same_cuts U V h]
  have hx : exterior away (R * A) := by
    intro U V h
    exact congrArg₂ (· * ·) (hr U V h) (ha U V h)
  have hy : exterior away (A * A) := by
    intro U V h
    exact congrArg₂ (· * ·) (ha U V h) (ha U V h)
  have ho : bracket t R A = bracket t A A := by
    change ymExpect4D SU2Group chi t (box N) (⇑(R * A : Obs (box N))) =
      ymExpect4D SU2Group chi t (box N) (⇑(A * A : Obs (box N)))
    rw [L.disintegrate _ hx, L.disintegrate _ hy]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have := L.probability z
    have h1 : (∫ U, (R * A) U ∂L.K z) = ∫ U, R U * g z ∂L.K z := by
      apply integral_congr_ae
      filter_upwards [L.onWire z] with U hu
      simp only [ContinuousMap.mul_apply, hg U, hu]
    have h2 : (∫ U, (A * A) U ∂L.K z) = ∫ _U, g z * g z ∂L.K z := by
      apply integral_congr_ae
      filter_upwards [L.onWire z] with U hu
      simp only [ContinuousMap.mul_apply, hg U, hu]
    change (∫ U, (R * A) U ∂L.K z) = ∫ U, (A * A) U ∂L.K z
    rw [h1, h2, integral_mul_const, hm, integral_const, probReal_univ, one_smul]
  rw [sub_left, sub_right, sub_right, symmetry t A R, ho]
  ring

/-- T approximates D before wire conditioning. Its wire term is subtracted
using exactly the same K. No absolute value on individual branches. -/
theorem signed_remainder (T A : Obs (box N)) (ht : exterior away T)
    (g : W → ℝ) (hg : ∀ U, A U = g (wire (cuts U)))
    (hm : ∀ z, ∫ U, T U ∂L.K z = g z)
    (w : ℕ → ℝ) (hw : ∀ v, |w v| ≤ 1) (n : ℕ) :
    (covariance L w n - bracket t (T - A) (folded t w n (cell t (box N)))) ^ 2 ≤
      bracket t (likelihood N t - T) (likelihood N t - T) := by
  let R := likelihood N t - T
  have hr : exterior away R := by
    intro U V h
    simp only [R, ContinuousMap.sub_apply, likelihood_exterior t U V h, ht U V h]
  have hm' (z : W) : ∫ U, R U ∂L.K z = L.ell z - g z := by
    have := L.probability z
    have hi (X : Obs (box N)) : Integrable X (L.K z) :=
      X.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [R, ContinuousMap.sub_apply]
    rw [integral_sub (hi _) (hi _), L.mean, hm]
  have h0 := remove_wire L R (wireMean L - A) hr (fun z ↦ L.ell z - g z)
    (fun U ↦ congrArg (L.ell (wire (cuts U)) - ·) (hg U)) hm'
  rw [← after_folding, ← paired, ← sub_left]
  have he : forgotten L - (T - A) = R - (wireMean L - A) := by
    unfold forgotten R
    abel
  rw [he]
  apply le_trans (paired_sq t w hw n _ _)
  apply le_trans (mul_le_of_le_one_right (positive t _) (cell_bound t _))
  rw [h0]
  exact sub_le_self _ (positive t _)

end Wire

section Counts

/-- The row in an n-step reading. A reference is a probability over j. -/
def row (e v : ℕ) : ℝ := if v ≤ 2 * e then 1 else 0

def average (s : Finset ℕ) (a : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ j ∈ s, a j * row j v

theorem row_le {i j : ℕ} (h : i ≤ j) (v : ℕ) : row i v ≤ row j v := by
  unfold row
  split_ifs <;> norm_num
  omega

theorem reference_range (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hs : ∑ j ∈ s, a j = 1) (v : ℕ) :
    0 ≤ average s a v ∧ average s a v ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun j hj ↦
      mul_nonneg (ha j hj) (by unfold row; split <;> norm_num)
  · unfold average
    refine le_trans (Finset.sum_le_sum (g := a) fun j hj ↦ ?_) hs.le
    exact mul_le_of_le_one_right (ha j hj) (by unfold row; split <;> norm_num)

theorem row_cap (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hs : ∑ j ∈ s, a j = 1) (e v : ℕ) :
    |row e v - average s a v| ≤ 1 := by
  obtain ⟨hn, hu⟩ := reference_range s a ha hs v
  unfold row
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem lower_row (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hs : ∑ j ∈ s, a j = 1)
    (e v : ℕ) (h : ∀ j ∈ s, j ≤ e) :
    |row e v - average s a v| = row e v - average s a v := by
  apply abs_of_nonneg
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ j ∈ s, a j * row e v :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (row_le (h j hj) v) (ha j hj)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem upper_row (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hs : ∑ j ∈ s, a j = 1)
    (e v : ℕ) (h : ∀ j ∈ s, e ≤ j) :
    |row e v - average s a v| = average s a v - row e v := by
  rw [abs_sub_comm]
  apply abs_of_nonneg
  apply sub_nonneg.mpr
  calc
    _ = ∑ j ∈ s, a j * row e v := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (row_le (h j hj) v) (ha j hj)

theorem integrated_pair {N : ℕ} [NeZero N] {W : Type*} [MeasurableSpace W]
    {wire : Slice N × Slice N → W} (L : ∀ t : ℝ, WireLaw N t wire)
    (w : ℕ → ℝ) (n : ℕ) (l u : ℝ) :
    (∫ t in l..u, branches t w n 1 true 0 (redraw t (free 0) (forgotten (L t)))
      (redraw t (free 0) (cell t (box N)))) =
      ∫ t in l..u, covariance (L t) w n := by
  simp_rw [after_folding]

end Counts

section Rank

/-- Each omitted weight is shifted by half the largest omitted weight. -/
theorem shifted_sum {ι : Type*} (s : Finset ι) (q : ι → ℝ) {b : ℝ}
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ b) :
    (∑ i ∈ s, q i * (q i - b/2) ^ 2) ≤ b ^ 2 / 4 * ∑ i ∈ s, q i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hl, hu⟩ := h i hi
  rw [mul_comm (b ^ 2 / 4)]
  apply mul_le_mul_of_nonneg_left _ hl
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]

theorem rank_cost {r b x s : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (h : r * b + s ≤ x) :
    27 * r ^ 2 * (b ^ 2 / 4 * s) ≤ x ^ 3 := by
  have hy := mul_nonneg hr hb
  have hx := le_trans (add_nonneg hy hs) h
  have hp := mul_nonneg (sq_nonneg (2 * x - 3*(r * b))) (add_nonneg hx (mul_nonneg
    (show (0 : ℝ) ≤ 3 by norm_num) hy))
  have hq := mul_nonneg (sq_nonneg (r * b)) (sub_nonneg.mpr h)
  linarith

/-- The rank is counted in addition to the vacuum. -/
theorem price {r d err : ℝ} (hr : 0 < r) (h : 15000000000 ≤ r * d)
    (he : 27 * r ^ 2 * err ^ 2 ≤ (1.004 : ℝ) ^ 2 * 0.00629 ^ 3) :
    |err| ≤ (6.43 / 10 ^ 15) * d := by
  have hu : r * |err| ≤ (6.43 / 10 ^ 15) * 15000000000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_abs]
    linarith
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 6.43 / 10 ^ 15)]

/-- Coupling integration is performed before testing the signed answer. -/
theorem price_interval {l u d : ℝ} {f g : ℝ → ℝ} (hl : l ≤ u) (hw : u - l ≤ 0.153)
    (hd : 0 ≤ d) (hf : IntervalIntegrable f volume l u) (hg : IntervalIntegrable g volume l u)
    (h : ∀ t ∈ Set.Ioc l u, |f t - g t| ≤ (6.43 / 10 ^ 15) * d) :
    |(∫ t in l..u, f t) - (∫ t in l..u, g t)| ≤ (0.984 / 10 ^ 15) * d := by
  rw [← intervalIntegral.integral_sub hf hg]
  have ha : ∀ t ∈ Set.uIoc l u, ‖f t - g t‖ ≤ (6.43 / 10 ^ 15) * d := by
    rw [Set.uIoc_of_le hl]
    simpa only [Real.norm_eq_abs] using h
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const ha
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)] at hb
  linarith [mul_le_mul_of_nonneg_right hw hd]

/-- The same reference charge and penalty occur for both orientations. -/
theorem pay {d p eps sigma exactC approxC ref : ℝ}
    (he : |eps| = 1) (hs : |sigma| = 1)
    (hr : |exactC - approxC| ≤ (0.984 / 10 ^ 15) * d)
    (hp : -eps * sigma * approxC ≤ (7.398016 / 10 ^ 12) * d + 0.013 * p - eps * ref) :
    eps * (ref - sigma * exactC) ≤ (7.399 / 10 ^ 12) * d + 0.013 * p := by
  have h : |eps * sigma * (exactC - approxC)| ≤ (0.984 / 10 ^ 15) * d := by
    rw [abs_mul, abs_mul, he, hs, one_mul, one_mul]
    exact hr
  linarith [(abs_le.mp h).1]

end Rank
end
end Aperanton.WilsonSignedWireBudget4D
