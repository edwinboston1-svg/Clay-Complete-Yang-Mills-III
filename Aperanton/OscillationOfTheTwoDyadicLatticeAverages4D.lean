/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D

/-!
# A local comparison of the two dyadic averages

Use the interior first difference estimate along shortest coordinate
paths. Both dyadic averages differ from four times the value at the
doubled base by an explicit amount on each inner face. The estimate
uses the norm of the fine form on the whole lattice.
-/

namespace Aperanton.OscillationOfTheTwoDyadicLatticeAverages4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheExteriorOfAFourDimensionalLinkBox (coord by_coord)
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D (local_bounds)
open Aperanton.DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (norm_add)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {s t d r : ℕ} {x y : Z} {F : Forms}

def steps (x y : Z) := ∑ i, (x i - y i).natAbs

theorem steps_le {a : ℕ} (h : ∀ i, (x i - y i).natAbs ≤ a) : steps x y ≤ 4 * a := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem one_step (hx : infNormZ4 x ≤ s) (hy : infNormZ4 y ≤ s) (hn : x ≠ y) :
    ∃ z : Z, infNormZ4 z ≤ s ∧ steps z y + 1 = steps x y ∧
      ∃ i : I, shiftZ4 x i = z ∨ shiftZ4 z i = x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hn (funext h)
  let z := if x i < y i then shiftZ4 x i else unshiftZ4 x i
  have he (j : I) (hj : j ≠ i) : z j = x j := by
    unfold z
    split <;> simp [shiftZ4,unshiftZ4,hj]
  have h₀ : z i = if x i < y i then x i + 1 else x i - 1 := by
    unfold z
    split <;> simp [shiftZ4,unshiftZ4]
  refine ⟨z,by_coord ?_,?_,i,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      have ha := coord hx i
      have hb := coord hy i
      rw [h₀]
      split <;> omega
    rw [he _ hj]
    exact coord hx j
  · have h (j : I) (hj : j ∈ Finset.univ.erase i) :
        (z j - y j).natAbs = (x j - y j).natAbs := by rw [he _ (Finset.mem_erase.mp hj).1]
    unfold steps
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (x j - y j).natAbs) (Finset.mem_univ i),
      Finset.sum_congr rfl h,h₀]
    split <;> omega
  unfold z
  split <;> simp

theorem variation (hd : 1 ≤ d) (hF : IsHarmonic t F) (hs : s + 8 * d + 1 < t)
    (hx : infNormZ4 x ≤ s) (hy : infNormZ4 y ≤ s) (l : Plane) :
    (d : ℝ) ^ 3 * |F (x,l) - F (y,l)| ≤ steps x y * (408 * ‖F‖) := by
  generalize he : steps x y = n
  induction n generalizing x with
  | zero =>
    have hh : x = y := by
      funext i
      have h : (x i - y i).natAbs ≤ steps x y := Finset.single_le_sum
        (f := fun j ↦ (x j - y j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [hh]
  | succ n ih =>
    have h : x ≠ y := by rintro rfl; simp [steps] at he
    obtain ⟨z,hz,hstep,i,hh⟩ := one_step hx hy h
    have hn := ih hz (by omega)
    have he' : (d : ℝ) ^ 3 * |F (x,l) - F (z,l)| ≤ 408 * ‖F‖ := by
      rcases hh with h|h
      · rw [abs_sub_comm,← h]
        exact (local_bounds hd hF (x := x) (by omega) l).2 i
      rw [← h]
      exact (local_bounds hd hF (x := z) (by omega) l).2 i
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (F (z,l)) _) (by positivity :
      0 ≤ (d : ℝ) ^ 3)).trans ?_
    push_cast
    linarith only [he',hn]

theorem displaced (hd : 1 ≤ d) (hF : IsHarmonic t F) (hs : s + 8 * d + 1 < t)
    (hx : infNormZ4 x ≤ s) (hy : infNormZ4 y ≤ s)
    {r : ℕ} (hr : ∀ i, (x i - y i).natAbs ≤ r) (l : Plane) :
    |F (x,l) - F (y,l)| ≤ (1632 * (r : ℝ) / (d : ℝ) ^ 3) * ‖F‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (d : ℝ) ^ 3),mul_comm]
  have hh : (steps x y : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast steps_le hr
  linarith only [variation hd hF hs hx hy l,mul_le_mul_of_nonneg_right hh (norm_nonneg F)]

theorem primal_error (F : Forms) (l : Plane) (x : Z) {c a : ℝ}
    (h : ∀ u v, |F (subface x u v l.1.1 l.1.2, l) - c| ≤ a) :
    |restrict F (x,l) - 4 * c| ≤ 4 * a := by
  let X (b : Bits × Bits) := F (subface x b.1 b.2 l.1.1 l.1.2,l)
  have he : restrict F (x,l) - 4 * c = (∑ b, (X b - c)) / 64 := by
    change primal F l.1.1 l.1.2 x - _ = _
    rw [primal,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,bits_card,nsmul_eq_mul,Fintype.sum_prod_type]
    simp only [plus,val_plane,X,subface]
    push_cast
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 64)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ h b.1 b.2))) (by norm_num :
      (0 : ℝ) ≤ 64)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,bits_card,nsmul_eq_mul]
  push_cast
  ring

theorem dual_error (s : ℕ) (F : Forms) (l : Plane) (hx : infNormZ4 x ≤ s + 1) {c a : ℝ}
    (h : ∀ b, |F (twice x - pick (other l.1.1 l.1.2) b, l) - c| ≤ a) :
    |cropped s F (x,l) - 4 * c| ≤ 4 * a := by
  let X (b) := F (twice x - pick (other l.1.1 l.1.2) b,l)
  have he : cropped s F (x,l) - 4 * c = (∑ b, (X b - c)) / 4 := by
    rw [← val_plane,cropped_val _ _ _ _ hx,dual,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,bits_card,nsmul_eq_mul]
    simp only [minus,val_plane,X]
    push_cast
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ h b))) (by norm_num :
      (0 : ℝ) ≤ 4)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,bits_card,nsmul_eq_mul]
  push_cast
  ring

theorem subface_distance (x : Z) (u v : Bits) (i j k : I) :
    (subface x u v i j k - twice x k).natAbs ≤ 2 := by
  have h₁ := coord (pick_size Finset.univ u) k
  have h₂ := coord (pick_size {i,j} v) k
  simp only [subface,base,Pi.add_apply]
  omega

theorem subface_size (hx : infNormZ4 x ≤ s) (u v : Bits) (i j : I) :
    infNormZ4 (subface x u v i j) ≤ 2 * s + 2 := by
  apply by_coord
  intro k
  have h := subface_distance x u v i j k
  have h' := coord (twice_size hx) k
  omega

theorem local_comparison (hd : 1 ≤ d) (hF : IsHarmonic (2 * t) F)
    (hs : s + 4 * d + 3 ≤ t) (p : Face) (hp : p ∈ faces (s + 1)) :
    |restrict F p - cropped s F p| ≤ 26112 / (d : ℝ) ^ 3 * ‖F‖ := by
  rcases p with ⟨x,l⟩
  have hx : infNormZ4 x ≤ s + 1 := face_mem.mp hp
  have h₀ : 2 * (s + 1) + 2 + 8 * d + 1 < 2 * t := by omega
  have h₁ : infNormZ4 (twice x) ≤ 2 * (s + 1) + 2 := (twice_size hx).trans (by omega)
  have h₂ := primal_error F l x (c := F (twice x,l)) (fun u v ↦
    displaced hd hF h₀ (subface_size hx u v l.1.1 l.1.2) h₁
      (subface_distance x u v l.1.1 l.1.2) l)
  have h₃ (b : Bits) : ∀ k, ((twice x - pick (other l.1.1 l.1.2) b) k - twice x k).natAbs ≤ 2 := by
    intro k
    have h := coord (pick_size (other l.1.1 l.1.2) b) k
    rw [Pi.sub_apply]
    omega
  have h₄ (b : Bits) : infNormZ4 (twice x - pick (other l.1.1 l.1.2) b) ≤ 2 * (s + 1) + 2 := by
    apply by_coord
    intro k
    have hh := h₃ b k
    have hu := coord (twice_size hx) k
    omega
  have h₅ := dual_error s F l hx (c := F (twice x,l)) fun b ↦
    displaced hd hF h₀ (h₄ b) h₁ (h₃ b) l
  refine (abs_sub_le _ (4 * F (twice x,l)) _).trans ?_
  rw [abs_sub_comm _ (cropped s F _)]
  refine (add_le_add h₂ h₅).trans_eq ?_
  push_cast
  ring

end
end Aperanton.OscillationOfTheTwoDyadicLatticeAverages4D
