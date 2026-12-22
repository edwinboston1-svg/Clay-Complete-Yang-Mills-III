/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D

/-!
# A lower estimate for the lattice projection on every outer annulus

Extend the unit two-form in plane 01 in two ways. The curl of the
compact potential in direction 1 is closed. A sum of oriented cube
boundaries with weights in direction 2 is orthogonal to every closed
form. They agree at every face through distance t and both vanish
beyond distance 2t + 5. Their difference pairs to one with the
projection of the central face onto closed forms.

Counting the faces on the annulus gives a coefficient of size at
least a constant times t^(-4), with no Fourier representation.
-/

namespace Aperanton.AnOuterCoefficientOfTheLatticeProjection4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section
local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {s t : ℕ} {x : Z} {F : Forms}

abbrev plane01 : Plane := ⟨(0,1),by decide⟩
abbrev centre : Face := (0,plane01)
def wt (s : ℕ) (x : Z) : ℝ := ramp s 2 x
def panel (s : ℕ) (i a b : I) : Forms :=
  ∑ x ∈ boxZ4 (2 * s), wt s x • (blade x a b - blade (shiftZ4 x i) a b)

theorem zero_norm : infNormZ4 0 = 0 := by simp [infNormZ4]

theorem wt_eq_zero (hx : 2 * s < infNormZ4 x) : wt s x = 0 := by
  have h : reach s x = 0 := by unfold reach; omega
  simp [wt,ramp,h]

theorem wt_sum (s : ℕ) (y : Z) (c : ℝ) :
    ∑ x ∈ boxZ4 (2 * s), wt s x * (if y = x then c else 0) = wt s y * c := by
  simp_rw [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hy : y ∈ boxZ4 (2 * s)
  · rw [ite_eq_left hy]
  rw [ite_eq_right hy,wt_eq_zero (lt_of_not_ge (fun h ↦ hy ((mem_boxZ4_iff _ _).mpr h))),
    zero_mul]

theorem blade_at (a b : I) (x y : Z) (l : Plane) :
    blade x a b (y,l) = if y = x then blade y a b (y,l) else 0 := by
  by_cases h : y = x
  · subst x
    simp
  unfold blade
  split_ifs <;> simp_all [basis_apply]

theorem shifted_blade (i a b : I) (x y : Z) (l : Plane) :
    blade (shiftZ4 x i) a b (y,l) =
      if unshiftZ4 y i = x then blade y a b (y,l) else 0 := by
  have e : y = shiftZ4 x i ↔ unshiftZ4 y i = x := by
    constructor
    · rintro rfl
      exact unshiftZ4_shiftZ4 _ _
    · intro h
      rw [← h,shiftZ4_unshiftZ4]
  rw [blade_at]
  simp only [e]

theorem panel_at (s : ℕ) (i a b : I) (y : Z) (l : Plane) :
    panel s i a b (y,l) =
      (wt s y - wt s (unshiftZ4 y i)) * blade y a b (y,l) := by
  rw [← dot_basis,panel,sum_inner]
  simp only [real_inner_smul_left,inner_sub_left,dot_basis,mul_sub,Finset.sum_sub_distrib]
  rw [sub_mul,← wt_sum s y,← wt_sum s (unshiftZ4 y i)]
  congr 1
  · exact Finset.sum_congr rfl fun x _ ↦ congrArg (wt s x * ·) (blade_at a b x y l)
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (wt s x * ·) (shifted_blade i a b x y l)

theorem panel_bound (s : ℕ) (i a b : I) (y : Z) (l : Plane) :
    |panel s i a b (y,l)| ≤ 1 := by
  have h := ramp_step s (unshiftZ4 y i) 2 i
  rw [shiftZ4_unshiftZ4] at h
  have h₁ : |wt s y - wt s (unshiftZ4 y i)| ≤ 1 := by
    unfold wt
    exact_mod_cast h
  have h₂ := (basis_bound (y,l) (blade y a b)).trans (blade_norm _ _ _)
  rw [panel_at,abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem panel_in (s : ℕ) (i a b : I) : InBox (2 * s + 1) (panel s i a b) := by
  rintro ⟨x,l⟩ hx
  change 2 * s + 1 < infNormZ4 x at hx
  have h := (infNormZ4_shift_le (unshiftZ4 x i) i).1
  rw [shiftZ4_unshiftZ4] at h
  rw [panel_at,wt_eq_zero (by omega : 2 * s < infNormZ4 x),
    wt_eq_zero (by omega : 2 * s < infNormZ4 (unshiftZ4 x i)),sub_self,zero_mul]

theorem panel_inner (hx : infNormZ4 x < s) (i a b : I) (l : Plane) :
    panel s i a b (x,l) = if (2 : I) = i then blade x a b (x,l) else 0 := by
  rw [panel_at,wt,wt,ramp_inner hx.le,ramp_inner ((infNormZ4_shift_le x i).2.trans hx)]
  by_cases h : (2 : I) = i <;> simp [h,unshiftZ4]

/-! ## Two compact continuations of the same constant form -/

def boundary (t : ℕ) : Forms :=
  panel (t + 2) 2 0 1 + panel (t + 2) 0 1 2 + panel (t + 2) 1 2 0

theorem boundary_closed_pair (t : ℕ) (h : F ∈ closedForms) :
    ⟪boundary t,F⟫ = 0 := by
  have hh (x : Z) : ⟪cell x 2 0 1,F⟫ = 0 := (cell_dot x 2 0 1 F).trans
    (closed_iff.mp h 2 0 1 x)
  simp only [boundary,panel,inner_add_left,sum_inner,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x _
  rw [← inner_add_left,← inner_add_left,← smul_add,← smul_add,real_inner_smul_left]
  have e := hh x
  simp only [cell,inner_add_left,inner_sub_left] at e
  simp only [inner_add_left,inner_sub_left]
  linear_combination -wt (t + 2) x * e

theorem boundary_agrees (hx : infNormZ4 x ≤ t + 1) (l : Plane) :
    boundary t (x,l) = trial t plane01 (x,l) := by
  have hh : infNormZ4 x < t + 2 := by omega
  simp only [boundary,lp.coeFn_add,Pi.add_apply,panel_inner hh,↓reduceIte,
    show (2 : I) ≠ 0 by decide,show (2 : I) ≠ 1 by decide,add_zero]
  rw [← val_plane (trial _ _) l,trial_inner hx]
  rcases l with ⟨⟨i,j⟩,h⟩
  change i < j at h
  rw [blade_apply _ _ _ _ h]
  simp only [impulse,true_and]
  split_ifs <;> first | norm_num1; done | exfalso; omega

def outside (t : ℕ) : Forms := trial t plane01 - boundary t

theorem outside_bounds (t : ℕ) (p : Face) : |outside t p| ≤ 5 := by
  rcases p with ⟨y,l⟩
  have hu : |trial t plane01 (y,l)| ≤ 2 := by
    rw [← val_plane,trial,val_curl (test_support _ _),fieldStrengthZ4]
    exact ((abs_sub _ _).trans (add_le_add (test_step _ _ _ _ _) (test_step _ _ _ _ _))).trans
      (by norm_num)
  simp only [outside,boundary,lp.coeFn_sub,lp.coeFn_add,Pi.sub_apply,Pi.add_apply]
  exact ((abs_sub _ _).trans (add_le_add hu
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (panel_bound _ _ _ _ _ _) (panel_bound _ _ _ _ _ _)))
      (panel_bound _ _ _ _ _ _))))).trans (by norm_num)

theorem outside_support (t : ℕ) : InBox (2 * (t + 2) + 1) (outside t) := by
  refine InBox.sub (inside_in (curl_mem _ _)) ?_
  intro p hp
  simp only [boundary,lp.coeFn_add,Pi.add_apply,panel_in _ _ _ _ p hp,add_zero]

theorem paired (t : ℕ) : ⟪outside t,globalProj (basis centre)⟫ = 1 := by
  have hc : trial t plane01 ∈ closedForms := inside_closed _ (curl_mem _ _)
  rw [outside,inner_sub_left,boundary_closed_pair _ (global_mem _),sub_zero,
    real_inner_comm,global_eq hc,basis_dot]
  exact trial_one (by rw [zero_norm]; omega) plane01

/-! ## A coefficient on a prescribed shell -/

def shellPrice : ℝ := 5 * 6 * 15 ^ 4

theorem shellPrice_pos : 0 < shellPrice := by unfold shellPrice; positivity

theorem outer_face (ht : 1 ≤ t) :
    ∃ p : Face, t + 1 < infNormZ4 p.1 ∧ infNormZ4 p.1 ≤ 2 * t + 5 ∧
      1 ≤ shellPrice * (t : ℝ) ^ 4 * |globalProj (basis centre) p| := by
  let C := faces (2 * (t + 2) + 1)
  let f := fun p : Face ↦ |outside t p * globalProj (basis centre) p|
  have h : 1 ≤ ∑ p ∈ C, f p := by
    have h₁ := paired t
    rw [dot_sum (outside_support t)] at h₁
    exact (show 1 ≤ |∑ p ∈ C, outside t p * globalProj (basis centre) p| by
      rw [show _ = (1 : ℝ) from h₁,abs_one]).trans (Finset.abs_sum_le_sum_abs _ _)
  have hc : C.Nonempty :=
    ⟨centre,face_mem.mpr (by change infNormZ4 0 ≤ _; rw [zero_norm]; omega)⟩
  obtain ⟨p,hp,hp'⟩ := Finset.exists_max_image C f hc
  have hs := h.trans (Finset.sum_le_sum (s := C) (f := f) (g := fun _ ↦ f p)
    (fun q hq ↦ hp' q hq))
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hi : t + 1 < infNormZ4 p.1 := by
    by_contra! hx
    have hh : outside t p = 0 := by
      rw [outside,lp.coeFn_sub,Pi.sub_apply,boundary_agrees hx p.2,sub_self]
    unfold f at hs
    rw [hh,zero_mul,abs_zero,mul_zero] at hs
    norm_num at hs
  refine ⟨p,hi,(face_mem.mp hp).trans (by omega),hs.trans ?_⟩
  rw [show f p = _ from abs_mul (outside t p) (globalProj (basis centre) p),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (outside_bounds _ _) (Nat.cast_nonneg C.card)).trans ?_
  have hh : ↑(2 * (2 * (t + 2) + 1) + 1 : ℕ) ≤ 15 * (t : ℝ) := by
    exact_mod_cast (show 2 * (2 * (t + 2) + 1) + 1 ≤ 15 * t by omega)
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 4
  unfold C shellPrice
  rw [faces_count]
  push_cast at he ⊢
  linarith only [he]

end
end Aperanton.AnOuterCoefficientOfTheLatticeProjection4D
