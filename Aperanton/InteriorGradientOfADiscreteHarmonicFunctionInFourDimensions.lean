/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells

/-!
# Interior value and gradient of a discrete harmonic function in four dimensions

Apply the Laplacian to the square of the function, and transfer it to
a compact squared cutoff. The second difference of that cutoff is
bounded even across its boundary. This gives a local energy estimate
for each forward derivative. The derivative itself is harmonic, so
harmonic averaging gives a pointwise bound with one additional power
of the radius in the denominator.
-/

namespace Aperanton.InteriorGradientOfADiscreteHarmonicFunctionInFourDimensions

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {d t : ℕ} {x : Z} {f : Z → ℝ}

def cutoff (d : ℕ) (x : Z) := max 0 (64 * (d : ℝ) ^ 2 - rho x) ^ 2

theorem cutoff_support (d : ℕ) (x : Z) (hx : x ∉ boxZ4 (8 * d)) : cutoff d x = 0 := by
  have h : 64 * (d : ℝ) ^ 2 ≤ rho x := by
    by_contra! he
    refine hx ((mem_boxZ4_iff _ _).mpr (rho_sup_le x ?_))
    push_cast
    linarith only [he]
  simp [cutoff,max_eq_left (sub_nonpos.mpr h)]

theorem coord_sq (hx : x ∈ boxZ4 t) (i : I) : (x i : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by
  have h := (mem_boxZ4_iff _ _).mp hx
  have hi : (x i).natAbs ≤ t := (Finset.le_sup (f := fun j : I ↦ (x j).natAbs)
    (Finset.mem_univ i)).trans h
  have hp : (x i : ℝ) ≤ t := by exact_mod_cast (show x i ≤ (t : ℤ) by omega)
  have hn : -(t : ℝ) ≤ x i := by exact_mod_cast (show -(t : ℤ) ≤ x i by omega)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hn)]

theorem cutoff_inner (hx : x ∈ boxZ4 (2 * d)) : (d : ℝ) ^ 4 ≤ cutoff d x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ coord_sq hx i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  change rho x ≤ _ at h
  unfold cutoff
  rw [show (d : ℝ) ^ 4 = ((d : ℝ) ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) (le_max_of_le_right
    (by linarith only [h,sq_nonneg (d : ℝ)])) _

theorem positive_sq (u v : ℝ) :
    max 0 (u + v) ^ 2 ≤ max 0 u ^ 2 + 2 * max 0 u * v + v ^ 2 := by
  rw [show max 0 u ^ 2 + 2 * max 0 u * v + v ^ 2 = (max 0 u + v) ^ 2 by ring]
  rcases le_total (u + v) 0 with h|h
  · rw [max_eq_left h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_right h]
    exact pow_le_pow_left₀ h (add_le_add_left (le_max_right _ _) _) _

theorem cutoff_lap (hd : 1 ≤ d) (hx : x ∈ boxZ4 (8 * d + 1)) :
    lapZ4 (cutoff d) x ≤ 2600 * (d : ℝ) ^ 2 := by
  have ht : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h (i : I) : cutoff d (shiftZ4 x i) + cutoff d (unshiftZ4 x i) -
      2 * cutoff d x ≤ 650 * (d : ℝ) ^ 2 := by
    let u := 64 * (d : ℝ) ^ 2 - rho x
    have hi := coord_sq (boxZ4_mono (by omega : 8 * d + 1 ≤ 9 * d) hx) i
    push_cast at hi
    unfold cutoff
    rw [(rho_step x i).1,(rho_step x i).2,
      show 64 * (d : ℝ) ^ 2 - (rho x + 1 + 2 * x i) = u + (-1 - 2 * x i) by unfold u; ring,
      show 64 * (d : ℝ) ^ 2 - (rho x + 1 - 2 * x i) = u + (-1 + 2 * x i) by unfold u; ring]
    change _ + _ - 2 * max 0 u ^ 2 ≤ _
    linarith only [hi,one_le_pow₀ ht (n := 2),le_max_left (0 : ℝ) u,
      positive_sq u (-1 - 2 * x i),positive_sq u (-1 + 2 * x i)]
  rw [lapZ4_eq_sum_secondDiff]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem lap_square (h : lapZ4 f x = 0) (i : I) :
    fwdDiffZ4 i f x ^ 2 ≤ lapZ4 (fun y ↦ f y ^ 2) x := by
  have e : lapZ4 (fun y ↦ f y ^ 2) x - 2 * f x * lapZ4 f x =
      ∑ j : I, (fwdDiffZ4 j f x ^ 2 + bwdDiffZ4 j f x ^ 2) := by
    rw [lapZ4_eq_sum_secondDiff,lapZ4_eq_sum_secondDiff,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    dsimp only [fwdDiffZ4,bwdDiffZ4]
    ring
  rw [h,mul_zero,sub_zero] at e
  rw [e]
  exact (le_add_of_nonneg_right (sq_nonneg (bwdDiffZ4 i f x))).trans
    (Finset.single_le_sum (f := fun j ↦ fwdDiffZ4 j f x ^ 2 + bwdDiffZ4 j f x ^ 2)
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))

theorem lap_diff (f : Z → ℝ) (i : I) (x : Z) :
    lapZ4 (fwdDiffZ4 i f) x = fwdDiffZ4 i (lapZ4 f) x := by
  rw [show fwdDiffZ4 i (lapZ4 f) x = lapZ4 f (shiftZ4 x i) - lapZ4 f x from rfl]
  simp only [lapZ4_eq_sum_secondDiff,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold fwdDiffZ4
  rw [shiftZ4_comm x j i,shiftZ4_unshiftZ4_comm]
  ring

theorem local_energy (hd : 1 ≤ d) (hf : ∀ x ∈ boxZ4 (8 * d + 1), lapZ4 f x = 0) (i : I) :
    (d : ℝ) ^ 2 * ∑ x ∈ boxZ4 (2 * d), fwdDiffZ4 i f x ^ 2 ≤
      2600 * ∑ x ∈ boxZ4 (8 * d + 1), f x ^ 2 := by
  have h (x) (hx : x ∈ boxZ4 (8 * d + 1)) :
      0 ≤ lapZ4 (fun y ↦ f y ^ 2) x := (sq_nonneg _).trans (lap_square (hf x hx) i)
  have hl (x) (hx : x ∈ boxZ4 (2 * d)) :
      (d : ℝ) ^ 4 * fwdDiffZ4 i f x ^ 2 ≤ lapZ4 (fun y ↦ f y ^ 2) x * cutoff d x := by
    rw [mul_comm (lapZ4 _ _)]
    exact mul_le_mul (cutoff_inner hx) (lap_square
      (hf x (boxZ4_mono (by omega : 2 * d ≤ 8 * d + 1) hx)) i) (sq_nonneg _) (sq_nonneg _)
  have hl' := Finset.sum_le_sum hl
  rw [← Finset.mul_sum] at hl'
  have he := hl'.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (boxZ4_mono (by omega : 2 * d ≤ 8 * d + 1)) fun x hx _ ↦
      mul_nonneg (h x hx) (sq_nonneg _))
  rw [← sum_mul_lapZ4_eq_sum_lapZ4_mul _ _ (cutoff_support d)] at he
  have hu := he.trans (Finset.sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_left (cutoff_lap hd hx) (sq_nonneg _))
  rw [← Finset.sum_mul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)
  linarith only [hu]

theorem value (hd : 1 ≤ d) (hf : ∀ x ∈ boxZ4 (2 * d), lapZ4 f x = 0) :
    (d : ℝ) ^ 4 * f 0 ^ 2 ≤ 64 * ∑ x ∈ boxZ4 (2 * d), f x ^ 2 := by
  have he := representation hd f
  rw [Finset.sum_eq_zero (fun x hx ↦ mul_eq_zero_of_right _ (hf x hx)),sub_zero] at he
  have h := Finset.sum_mul_sq_le_sq_mul_sq (boxZ4 (2 * d)) (weights d) f
  rw [← he] at h
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right (weights_square hd) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (pow_nonneg (Nat.cast_nonneg _) 4)) ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem gradient (hd : 1 ≤ d) (hf : ∀ x ∈ boxZ4 (8 * d + 1), lapZ4 f x = 0) (i : I) :
    (d : ℝ) ^ 6 * fwdDiffZ4 i f 0 ^ 2 ≤
      166400 * ∑ x ∈ boxZ4 (8 * d + 1), f x ^ 2 := by
  have h (x) (hx : x ∈ boxZ4 (2 * d)) : lapZ4 (fwdDiffZ4 i f) x = 0 := by
    have h₀ := (mem_boxZ4_iff _ _).mp hx
    have h₁ := (infNormZ4_shift_le x i).1
    rw [lap_diff,fwdDiffZ4,hf _ ((mem_boxZ4_iff _ _).mpr (by omega)),
      hf _ ((mem_boxZ4_iff _ _).mpr (by omega)),sub_zero]
  linarith only [mul_le_mul_of_nonneg_left (value hd h) (sq_nonneg (d : ℝ)),local_energy hd hf i]

theorem pointwise (hd : 1 ≤ d) (hf : ∀ x ∈ boxZ4 (8 * d + 1), lapZ4 f x = 0)
    {B : ℝ} (hB : 0 ≤ B) (hs : ∑ x ∈ boxZ4 (8 * d + 1), f x ^ 2 ≤ B ^ 2) :
    (d : ℝ) ^ 2 * |f 0| ≤ 8 * B ∧ ∀ i : I, (d : ℝ) ^ 3 * |fwdDiffZ4 i f 0| ≤ 408 * B := by
  have hh := boxZ4_mono (by omega : 2 * d ≤ 8 * d + 1)
  constructor
  · have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ f x ^ 2) hh
      (fun _ _ _ ↦ sq_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs]
    linarith only [value hd (fun x hx ↦ hf x (hh hx)), hb, hs]
  · intro i
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs]
    linarith only [gradient hd hf i,hs,sq_nonneg B]

end
end Aperanton.InteriorGradientOfADiscreteHarmonicFunctionInFourDimensions
