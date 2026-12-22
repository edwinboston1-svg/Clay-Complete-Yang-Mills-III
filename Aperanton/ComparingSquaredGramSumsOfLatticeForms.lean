/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls

/-!
# Comparing squared Gram sums by one approximate contraction

Given a finite list of lattice forms, compare all its evaluations
against those of a second list. Every linear combination can use its
own contracting image, but the same image must work for every entry.
Pass the resulting quadratic inequality through the coordinates of
each list. The two mixed Gram terms cancel and leave a bound on the
difference of the squared Gram sums, linear in the evaluation error.
-/

namespace Aperanton.ComparingSquaredGramSumsOfLatticeForms

open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {U V : ι → Forms} {a b : ℝ}

def linear (U : ι → Forms) (c : ι → ℝ) := ∑ i, c i • U i

def mixed (U V : ι → Forms) := ∑ i, ∑ j, ⟪U i,U j⟫ * ⟪V i,V j⟫

def total (U : ι → Forms) := ∑ i, ‖U i‖ ^ 2

theorem mixed_comm (U V : ι → Forms) : mixed U V = mixed V U := by
  unfold mixed
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem coordinates (X Y : Forms) : HasSum (fun p : Face ↦ X p * Y p) ⟪X,Y⟫ := by
  simpa only [Real.inner_apply,mul_comm] using lp.hasSum_inner (𝕜 := ℝ) X Y

theorem total_sum (V : ι → Forms) :
    HasSum (fun p : Face ↦ ∑ i, V i p ^ 2) (total V) := by
  unfold total
  refine hasSum_sum fun i _ ↦ ?_
  simpa only [real_inner_self_eq_norm_sq,← sq] using coordinates (V i) (V i)

theorem mixed_sum (U V : ι → Forms) :
    HasSum (fun p : Face ↦ ‖linear U (fun i ↦ V i p)‖ ^ 2) (mixed U V) := by
  have h (i j : ι) : HasSum (fun p ↦ V i p * (V j p * ⟪U i,U j⟫))
      (⟪U i,U j⟫ * ⟪V i,V j⟫) := by
    rw [mul_comm]
    simp only [← mul_assoc]
    exact (coordinates (V i) (V j)).mul_right _
  simp only [linear,← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,mixed]
  refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
  rw [real_inner_comm (U i) (U j)]
  exact h i j

theorem trace_order (h : ∀ c : ι → ℝ, ‖linear U c‖ ^ 2 ≤ ‖linear V c‖ ^ 2 +
    a * ∑ i, c i ^ 2) : mixed U U - mixed V V ≤ a * (total U + total V) := by
  have aux (W : ι → Forms) : mixed U W ≤ mixed V W + a * total W :=
    hasSum_le (fun p ↦ h (fun i ↦ W i p)) (mixed_sum U W)
      ((mixed_sum V W).add ((total_sum W).mul_left _))
  linarith only [aux U,aux V,mixed_comm U V]

theorem linear_norm (hu : ∀ i, ‖U i‖ ≤ b) (c : ι → ℝ) :
    ‖linear U c‖ ≤ (∑ i, |c i|) * b := by
  unfold linear
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)

theorem total_bound (hu : ∀ i, ‖U i‖ ≤ b) : total U ≤ Fintype.card ι * b ^ 2 := by
  unfold total
  refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu i) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def Approx (U V : ι → Forms) (a : ℝ) := ∀ c : ι → ℝ, ∃ Y : Forms, ‖Y‖ ≤ ‖linear U c‖ ∧
    ∀ i, |⟪U i,linear U c⟫ - ⟪V i,Y⟫| ≤ a * ‖linear U c‖

theorem quadratic (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∀ i, ‖U i‖ ≤ b) (h : Approx U V a)
    (c : ι → ℝ) : ‖linear U c‖ ^ 2 ≤ ‖linear V c‖ ^ 2 +
      2 * a * b * Fintype.card ι * ∑ i, c i ^ 2 := by
  obtain ⟨Y,hy,he⟩ := h c
  let X := linear U c
  let R := ∑ i, |c i|
  have he' : ⟪X,X⟫ - ⟪linear V c,Y⟫ ≤ R * (a * ‖X‖) := by
    change ⟪∑ i, c i • U i,X⟫ - ⟪∑ i, c i • V i,Y⟫ ≤ _
    unfold R
    rw [sum_inner,sum_inner,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_smul_left,real_inner_smul_left,← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _))
  have hs : R ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, c i ^ 2 := by
    simpa only [R,one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
        (fun i ↦ |c i|)
  have hn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : R * (a * ‖X‖) ≤ a * b * ((Fintype.card ι : ℝ) * ∑ i, c i ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (linear_norm hu c) ha) hn).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (mul_nonneg ha hb)))
    change R * (a * (R * b)) = _
    ring
  have hi := (real_inner_le_norm (linear V c) Y).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq] at he'
  unfold X at he' hk
  linarith only [he',hk,hi,sq_nonneg (‖linear V c‖ - ‖linear U c‖)]

theorem square_bound (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ i, ‖U i‖ ≤ b) (hv : ∀ i, ‖V i‖ ≤ b) (h : Approx U V a) :
    mixed U U - mixed V V ≤ 4 * (Fintype.card ι : ℝ) ^ 2 * a * b ^ 3 := by
  have ht := trace_order (quadratic ha hb hu h)
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (total_bound hu) (total_bound hv)) (by positivity)).trans_eq ?_)
  ring

end
end Aperanton.ComparingSquaredGramSumsOfLatticeForms
