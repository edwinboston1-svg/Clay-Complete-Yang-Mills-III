/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ComparingEvaluationOfHarmonicTwoFormsAtDoubledRadii4D

/-!
# Scaling the comparison of central harmonic evaluations

On a dyadic shell group every thirty-two consecutive radii. For
32 n^32 ≤ t ≤ 2^37 n^32, leave 7 n^24 layers at the boundary and
test on a harmonic stencil at radius n^31. The evaluation error is
bounded by a fixed constant times n^(-65), one power of n smaller
than the evaluation norm. All constants are independent of the group.
-/

namespace Aperanton.SummableDyadicErrorForCentralHarmonicEvaluations4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D (diagonal_upper)
open Aperanton.MovingTheBoundaryOfTheLatticeHarmonicProjection4D (penalty)
open Aperanton.DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D (restrict)
open Aperanton.ComparingEvaluationOfHarmonicTwoFormsAtDoubledRadii4D
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s t n : ℕ} {F : Forms}

def cap : ℝ := 2 ^ 37
def shells (n t : ℕ) := 1 ≤ n ∧ 32 * n ^ 32 ≤ t ∧ (t : ℝ) ≤ cap * (n : ℝ) ^ 32

theorem cap_pos : 0 < cap := by unfold cap; positivity

def innerSide (n t : ℕ) := t - 7 * n ^ 24

theorem inner_geometry (h : shells n t) :
    let s := innerSide n t
    n ^ 32 ≤ s ∧ 8 ≤ s ∧ s + 7 * n ^ 24 = t ∧ 2 * (2 * n ^ 31 + 1) + 2 ≤ s ∧
    s + 4 * n ^ 24 + 3 ≤ t ∧ 4 * n ^ 31 + 8 * n ^ 32 + 6 ≤ 2 * t := by
  intro s
  obtain ⟨hn,ht,_⟩ := h
  have h₁ : 1 ≤ n ^ 24 := Nat.one_le_pow _ _ hn
  have h₂ := Nat.pow_le_pow_right hn (by decide : 24 ≤ 32)
  have h₃ := Nat.pow_le_pow_right hn (by decide : 31 ≤ 32)
  unfold s innerSide
  omega

theorem penalty_bound (h : shells n t) :
    penalty (innerSide n t) t ≤ 30 / (n : ℝ) ^ 4 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := inner_geometry h
  have hn := h.1
  let s := innerSide n t
  have hs : (n : ℝ) ^ 32 ≤ (s : ℝ) := by exact_mod_cast h₁
  have hp : 0 < (s : ℝ) := lt_of_lt_of_le (by positivity) hs
  have he : (s : ℝ) + 7 * (n : ℝ) ^ 24 = t := by exact_mod_cast h₃
  have he' : (t : ℝ) - s = 7 * (n : ℝ) ^ 24 := by linarith only [he]
  change Real.sqrt (((t : ℝ) - s) * (120 / (s : ℝ))) ≤ _
  rw [he']
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_pow,div_le_div_iff₀ hp (by positivity)]
  linarith only [hs,pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ _) 32]

theorem size_bound (h : shells n t) :
    Real.sqrt ((faces (innerSide n t + 1)).card : ℝ) ≤ 75 * cap ^ 2 * (n : ℝ) ^ 64 := by
  obtain ⟨_,hs,he,_⟩ := inner_geometry h
  have hh : 2 * (innerSide n t + 1) + 1 ≤ 5 * t := by omega
  have hu : ((2 * (innerSide n t + 1) + 1 : ℕ) : ℝ) ≤ 5 * (cap * (n : ℝ) ^ 32) :=
    (show ((2 * (innerSide n t + 1) + 1 : ℕ) : ℝ) ≤ 5 * (t : ℝ) by exact_mod_cast hh).trans
      (mul_le_mul_of_nonneg_left h.2.2 (by norm_num))
  rw [faces_count,Nat.cast_mul,Nat.cast_pow]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hv := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 4
  push_cast at hv ⊢
  linarith only [hv,mul_nonneg (pow_nonneg (le_of_lt cap_pos) 4)
    (pow_nonneg (Nat.cast_nonneg n) 128)]

def boundaryConstant := 8 * (30 + 75 * cap ^ 2 * 26112)
def evaluationConstant := 4 * (1632 * 10) + boundaryConstant

theorem boundaryConstant_pos : 0 < boundaryConstant := by unfold boundaryConstant; positivity
theorem evaluationConstant_pos : 0 < evaluationConstant := by
  unfold evaluationConstant
  have h := boundaryConstant_pos
  positivity

theorem boundary_bound (h : shells n t) :
    boundaryError (innerSide n t) t (n ^ 31) (n ^ 24) ≤ boundaryConstant / (n : ℝ) ^ 65 := by
  have hn := h.1
  have hv : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold boundaryError
  rw [Nat.cast_pow,Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (penalty_bound h) (mul_le_mul_of_nonneg_right (size_bound h) (by positivity)))
      (by positivity : (0 : ℝ) ≤ 8 / ((n : ℝ) ^ 31) ^ 2)) ?_
  have h₁ := pow_le_pow_right₀ hv (by decide : 65 ≤ 66)
  have h₂ := pow_le_pow_right₀ hv (by decide : 65 ≤ 70)
  rw [mul_add]
  unfold boundaryConstant
  rw [mul_add,add_div]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by norm_num :
      (0 : ℝ) ≤ 8 * 30) (by positivity) h₁)
    field_simp
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity :
      (0 : ℝ) ≤ 8 * (75 * cap ^ 2 * 26112)) (by positivity) h₂)
    field_simp

theorem sampling_bound (hn : 1 ≤ n) :
    sampling (n ^ 31) (n ^ 32) ≤ 4 * (1632 * 10) / (n : ℝ) ^ 65 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold sampling
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_right₀ h (by decide : 65 ≤ 96)]

theorem normalized (h : shells n t) {p : Face} (hp : infNormZ4 p.1 ≤ 1)
    (hf : IsHarmonic (2 * t) F) :
    |4 * F p - ⟪harmonic t (basis p),restrict F⟫| ≤
      evaluationConstant / (n : ℝ) ^ 65 * ‖F‖ := by
  obtain ⟨_,hs,_,hm,ht,hw⟩ := inner_geometry h
  have he := compare_evaluation (Nat.one_le_pow 31 n h.1) (Nat.one_le_pow 24 n h.1)
    (Nat.one_le_pow 32 n h.1) hs hm ht hw p hp hf
  exact he.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (sampling_bound h.1) (boundary_bound h)).trans_eq (add_div _ _ _).symm)
    (norm_nonneg _))

theorem central_norm (h : shells n t) {p : Face} (hp : infNormZ4 p.1 ≤ 1) :
    ‖harmonic t (basis p)‖ ≤ 8 / (n : ℝ) ^ 64 := by
  rcases p with ⟨x,l⟩
  change infNormZ4 x ≤ 1 at hp
  have hn := Nat.one_le_pow 32 n h.1
  have ht := h.2.1
  have hh := diagonal_upper hn (x := x) (t := t) (by omega) l
  rw [Nat.cast_pow,← pow_mul,mul_comm] at hh
  have hv := h.1
  exact (le_div_iff₀ (by positivity)).mpr hh

def base (k : ℕ) := 2 ^ ((k - 5) / 32)

theorem dyadic (k : ℕ) (hk : 5 ≤ k) : shells (base k) (2 ^ k) := by
  have h₁ : 5 + (k - 5) / 32 * 32 ≤ k := by omega
  have h₂ : k ≤ 37 + (k - 5) / 32 * 32 := by omega
  refine ⟨Nat.one_le_pow _ _ (by decide),?_,?_⟩
  · unfold base
    rw [← pow_mul,show (32 : ℕ) * 2 ^ ((k - 5) / 32 * 32) =
      2 ^ (5 + (k - 5) / 32 * 32) by rw [pow_add]; rfl]
    exact Nat.pow_le_pow_right (by decide) h₁
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
    rw [pow_add,pow_mul] at h
    unfold cap base
    exact_mod_cast h

theorem doubled (h : shells n t) {p : Face} (hp : infNormZ4 p.1 ≤ 1) :
    ‖harmonic (2 * t) (basis p)‖ ≤ 8 / (n : ℝ) ^ 64 := by
  rcases p with ⟨x,l⟩
  change infNormZ4 x ≤ 1 at hp
  have hn := Nat.one_le_pow 32 n h.1
  have ht := h.2.1
  have hh := diagonal_upper hn (x := x) (t := 2 * t) (by omega) l
  rw [Nat.cast_pow,← pow_mul,mul_comm] at hh
  have hv := h.1
  exact (le_div_iff₀ (by positivity)).mpr hh

end
end Aperanton.SummableDyadicErrorForCentralHarmonicEvaluations4D
