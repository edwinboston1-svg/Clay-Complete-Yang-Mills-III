/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The harmonic projection of four-dimensional lattice curls

Use one real coordinate per positively oriented plaquette of the integer
lattice. The adjoint of evaluation on a link divergence is the curl of
the unit link. In the square-summable closed two-forms remove all such
columns with base in a given box. The remaining projection is exactly
harmonic in its interior. This realizes the two projections in the same
space at every radius and fixes the orientation of their kernels.
-/

namespace Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls

open Aperanton.WeitzenbockLatticeGreenTent4D
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

/-! ## Oriented coordinates and link columns -/

abbrev Plane := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev Face := SiteZ4 × Plane
abbrev Forms := lp (fun _ : Face ↦ ℝ) 2

def basis (p : Face) : Forms := lp.single 2 p 1

theorem basis_dot (p : Face) (F : Forms) : ⟪basis p, F⟫ = F p := by
  rw [basis,lp.inner_single_left]
  simp

theorem dot_basis (p : Face) (F : Forms) : ⟪F, basis p⟫ = F p := by
  rw [real_inner_comm,basis_dot]

theorem basis_apply (p q : Face) : basis p q = if q = p then 1 else 0 := by
  simp [basis,lp.single_apply,Pi.single_apply]

theorem basis_norm (p : Face) : ‖basis p‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (basis p)
  rw [basis_dot,basis_apply,ite_eq_left rfl] at h
  nlinarith only [h,norm_nonneg (basis p)]

theorem basis_bound (p : Face) (F : Forms) : |F p| ≤ ‖F‖ := by
  rw [← basis_dot]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [basis_norm,one_mul])

def blade (x : Z) (i j : I) : Forms :=
  if h : i < j then basis (x,⟨(i,j),h⟩)
  else if h : j < i then -basis (x,⟨(j,i),h⟩) else 0

def val (F : Forms) (i j : I) (x : Z) := ⟪blade x i j, F⟫

theorem val_forward (F : Forms) {i j : I} (h : i < j) (x : Z) :
    val F i j x = F (x,⟨(i,j),h⟩) := by
  rw [val,blade,dite_eq_left h,basis_dot]

theorem val_plane (F : Forms) (p : Plane) (x : Z) :
    val F p.1.1 p.1.2 x = F (x,p) := val_forward F p.2 x

theorem blade_skew (x : Z) (i j : I) : blade x i j = -blade x j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [blade,h,h.not_gt]
  · subst j
    simp [blade]
  · simp [blade,h,h.not_gt]

theorem val_skew (F : Forms) (i j : I) (x : Z) : val F i j x = -val F j i x := by
  rw [val,blade_skew,inner_neg_left,val]

theorem blade_norm (x : Z) (i j : I) : ‖blade x i j‖ ≤ 1 := by
  unfold blade
  split_ifs <;> simp [basis_norm]

theorem val_bound (F : Forms) (i j : I) (x : Z) : |val F i j x| ≤ ‖F‖ :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (blade_norm x i j) (norm_nonneg _)).trans_eq (one_mul _))

def column (x : Z) (j : I) : Forms :=
  ∑ i, (blade (unshiftZ4 x i) i j - blade x i j)

theorem column_dot (x : Z) (j : I) (F : Forms) :
    ⟪column x j, F⟫ = coDerivZ4 (val F) j x := by
  simp only [column,coDerivZ4,bwdDiffZ4,sum_inner,inner_sub_left,← Finset.sum_neg_distrib,
    neg_sub,val]

def impulse (y : Z) (b : I) (x : Z) (j : I) : ℝ := if x = y ∧ j = b then 1 else 0

theorem blade_apply (y : Z) (a b : I) (x : Z) {i j : I} (h : i < j) :
    blade y a b (x,⟨(i,j),h⟩) =
      (if a = i then impulse y b x j else 0) - (if a = j then impulse y b x i else 0) := by
  by_cases hx : x = y
  · subst y
    unfold blade
    split_ifs <;> simp only [basis_apply,Prod.mk.injEq,Subtype.mk.injEq,
      lp.coeFn_neg,Pi.neg_apply,impulse,lp.coeFn_zero,Pi.zero_apply,true_and] <;>
      (try split_ifs) <;> first | norm_num1; done | exfalso; omega
  · unfold blade
    split_ifs <;> simp [basis_apply,hx,impulse]

theorem impulse_back (y : Z) (a b : I) (x : Z) (j : I) :
    impulse (unshiftZ4 y a) b x j = impulse y b (shiftZ4 x a) j := by
  have h : x = unshiftZ4 y a ↔ shiftZ4 x a = y :=
    ⟨fun e ↦ by rw [e,shiftZ4_unshiftZ4],fun e ↦ by rw [← e,unshiftZ4_shiftZ4]⟩
  simp only [impulse,h]

theorem column_apply (y : Z) (b : I) (x : Z) {i j : I} (h : i < j) :
    column y b (x,⟨(i,j),h⟩) = fieldStrengthZ4 (impulse y b) i j x := by
  rw [← basis_dot,column,inner_sum]
  simp only [inner_sub_right,basis_dot,blade_apply _ _ _ _ h,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,impulse_back,fieldStrengthZ4,fwdDiffZ4]
  ring

theorem val_column (y : Z) (b : I) : val (column y b) = fieldStrengthZ4 (impulse y b) := by
  funext i j x
  rcases lt_trichotomy i j with h|h|h
  · rw [val_forward _ h,column_apply]
  · subst j
    have h := val_skew (column y b) i i x
    rw [fieldStrengthZ4,sub_self]
    linarith
  · rw [val_skew,val_forward _ h,column_apply,(bianchi_fieldStrengthZ4 _ b j i x).1]

/-! ## The closed subspace and the projections for a box of links -/

theorem orthogonal_span {S : Set Forms} {F : Forms} :
    F ∈ (Submodule.span ℝ S)ᗮ ↔ ∀ G ∈ S, ⟪G,F⟫ = 0 := by
  constructor
  · exact fun h G hG ↦ h G (Submodule.subset_span hG)
  intro h G hG
  induction hG using Submodule.span_induction with
  | mem G hG => exact h G hG
  | zero => exact inner_zero_left _
  | add A B _ _ hA hB => rw [inner_add_left,hA,hB,zero_add]
  | smul r A _ hA => rw [real_inner_smul_left,hA,mul_zero]

def cell (x : Z) (k i j : I) : Forms :=
  (blade (shiftZ4 x k) i j - blade x i j) +
  (blade (shiftZ4 x i) j k - blade x j k) +
  (blade (shiftZ4 x j) k i - blade x k i)

theorem cell_dot (x : Z) (k i j : I) (F : Forms) :
    ⟪cell x k i j,F⟫ = bianchiDefectZ4 (val F) k i j x := by
  simp only [cell,inner_add_left,inner_sub_left,bianchiDefectZ4,fwdDiffZ4,val]

abbrev closedForms : Submodule ℝ Forms :=
  (Submodule.span ℝ {F | ∃ x k i j, F = cell x k i j})ᗮ

theorem closed_iff {F : Forms} : F ∈ closedForms ↔
    ∀ k i j x, bianchiDefectZ4 (val F) k i j x = 0 := by
  rw [closedForms,orthogonal_span]
  constructor
  · intro h k i j x
    exact (cell_dot x k i j F).symm.trans (h _ ⟨x,k,i,j,rfl⟩)
  · rintro h _ ⟨x,k,i,j,rfl⟩
    exact (cell_dot x k i j F).trans (h k i j x)

theorem column_closed (x : Z) (j : I) : column x j ∈ closedForms := by
  rw [closed_iff,val_column]
  exact fun k a b y ↦ (bianchi_fieldStrengthZ4 _ k a b y).2

def edges (t : ℕ) : Finset (Z × I) := boxZ4 t ×ˢ Finset.univ

open Classical in
def columns (t : ℕ) := (edges t).image (fun e ↦ column e.1 e.2)

abbrev insideSpace (t : ℕ) : Submodule ℝ Forms := Submodule.span ℝ (columns t : Set Forms)

theorem column_mem {t : ℕ} {x : Z} (hx : x ∈ boxZ4 t) (j : I) :
    column x j ∈ insideSpace t := by
  classical
  apply Submodule.subset_span
  exact Finset.mem_image.mpr ⟨(x,j),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,rfl⟩

theorem inside_le {t : ℕ} {U : Submodule ℝ Forms}
    (h : ∀ x ∈ boxZ4 t, ∀ j, column x j ∈ U) : insideSpace t ≤ U := by
  classical
  apply Submodule.span_le.mpr
  intro F hF
  obtain ⟨⟨x,j⟩,hx,rfl⟩ := Finset.mem_image.mp hF
  exact h x (Finset.mem_product.mp hx).1 j

theorem inside_closed (t : ℕ) : insideSpace t ≤ closedForms :=
  inside_le fun x _ j ↦ column_closed x j

theorem inside_mono {t s : ℕ} (h : t ≤ s) : insideSpace t ≤ insideSpace s :=
  inside_le fun _ hx j ↦ column_mem (boxZ4_mono h hx) j

theorem interior_iff {t : ℕ} {F : Forms} : F ∈ (insideSpace t)ᗮ ↔
    ∀ x ∈ boxZ4 t, ∀ j, coDerivZ4 (val F) j x = 0 := by
  constructor
  · intro h x hx j
    rw [← column_dot]
    exact h _ (column_mem hx j)
  intro h
  classical
  apply orthogonal_span.mpr
  intro G hG
  obtain ⟨⟨x,j⟩,hx,rfl⟩ := Finset.mem_image.mp hG
  exact (column_dot x j F).trans (h x (Finset.mem_product.mp hx).1 j)

def globalProj := closedForms.starProjection

def boxProj (t : ℕ) := (insideSpace t).starProjection

def harmonic (t : ℕ) := globalProj - boxProj t

theorem global_mem (F : Forms) : globalProj F ∈ closedForms :=
  closedForms.starProjection_apply_mem F

theorem global_norm (F : Forms) : ‖globalProj F‖ ≤ ‖F‖ :=
  closedForms.norm_starProjection_apply_le F

theorem global_eq {G : Forms} (hG : G ∈ closedForms) (F : Forms) :
    ⟪globalProj F,G⟫ = ⟪F,G⟫ := by
  exact (sub_eq_zero.mp (by rw [← inner_sub_left]
                            exact Submodule.starProjection_inner_eq_zero _ _ hG)).symm

theorem global_div (F : Forms) (j : I) (x : Z) :
    coDerivZ4 (val (globalProj F)) j x = coDerivZ4 (val F) j x := by
  rw [← column_dot,← column_dot,real_inner_comm,global_eq (column_closed x j),real_inner_comm]

theorem box_mem (t : ℕ) (F : Forms) : boxProj t F ∈ insideSpace t :=
  (insideSpace t).starProjection_apply_mem F

theorem box_norm (t : ℕ) (F : Forms) : ‖boxProj t F‖ ≤ ‖F‖ :=
  (insideSpace t).norm_starProjection_apply_le F

theorem box_eq {t : ℕ} {G : Forms} (hG : G ∈ insideSpace t) (F : Forms) :
    ⟪boxProj t F,G⟫ = ⟪F,G⟫ := by
  exact (sub_eq_zero.mp (by rw [← inner_sub_left]
                            exact Submodule.starProjection_inner_eq_zero _ _ hG)).symm

theorem residual (t : ℕ) (F : Forms) : F - boxProj t F ∈ (insideSpace t)ᗮ :=
  (insideSpace t).sub_starProjection_mem_orthogonal F

def IsHarmonic (t : ℕ) (F : Forms) := F ∈ closedForms ∧ F ∈ (insideSpace t)ᗮ

theorem harmonic_mem (t : ℕ) (F : Forms) : IsHarmonic t (harmonic t F) := by
  refine ⟨closedForms.sub_mem (global_mem F) (inside_closed t (box_mem t F)),?_⟩
  rw [Submodule.mem_orthogonal']
  intro G hG
  change ⟪globalProj F - boxProj t F,G⟫ = 0
  rw [inner_sub_left,global_eq (inside_closed t hG),box_eq hG,sub_self]

theorem harmonic_eq {t : ℕ} {G : Forms} (hG : IsHarmonic t G) (F : Forms) :
    ⟪harmonic t F,G⟫ = ⟪F,G⟫ := by
  change ⟪globalProj F - boxProj t F,G⟫ = _
  rw [inner_sub_left,global_eq hG.1,hG.2 _ (box_mem t F),sub_zero]

theorem harmonic_norm_eq (t : ℕ) (F : Forms) : ‖harmonic t F‖ ^ 2 = ⟪F,harmonic t F⟫ := by
  rw [← real_inner_self_eq_norm_sq,harmonic_eq (harmonic_mem t F)]

theorem harmonic_bound {t : ℕ} {G : Forms} (hG : IsHarmonic t G) (F : Forms) :
    |⟪F,G⟫| ≤ ‖harmonic t F‖ * ‖G‖ := by
  rw [← harmonic_eq hG]
  exact abs_real_inner_le_norm _ _

theorem harmonic_symm (t : ℕ) (F G : Forms) : ⟪harmonic t F,G⟫ = ⟪F,harmonic t G⟫ := by
  change ⟪globalProj F - boxProj t F,G⟫ = ⟪F,globalProj G - boxProj t G⟫
  simp only [globalProj,boxProj,inner_sub_left,
    inner_sub_right,Submodule.inner_starProjection_left_eq_right]

theorem harmonic_lap {t : ℕ} {F : Forms} (hF : IsHarmonic t F)
    (i j : I) {x : Z} (hx : infNormZ4 x < t) :
    lapZ4 (val F i j) x = 0 := by
  have hd := interior_iff.mp hF.2
  have hc := closed_iff.mp hF.1
  have hs (k : I) : shiftZ4 x k ∈ boxZ4 t :=
    (mem_boxZ4_iff _ _).mpr ((infNormZ4_shift_le x k).1.trans hx)
  have hx' := (mem_boxZ4_iff t x).mpr hx.le
  have h := weitzenbock_skewTwoFormZ4 (val F) (fun a b ↦ val_skew F b a) i j x
  simpa only [fwdDiffZ4,bwdDiffZ4,hd x hx',hd _ (hs i),hd _ (hs j),hc,sub_self,
    Finset.sum_const_zero,neg_eq_zero] using h

end
end Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
