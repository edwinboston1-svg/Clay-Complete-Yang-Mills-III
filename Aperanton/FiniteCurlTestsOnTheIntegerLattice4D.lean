/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
import Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D

/-!
# Finite tests of lattice curls

Identify the support of the projection onto the interior link columns.
The residual of a plaquette is supported in the one-step enlargement,
has norm at most one, and pairs with a curl using only exterior links.
These assertions use the base of a link to decide membership in the box.
-/

namespace Aperanton.FiniteCurlTestsOnTheIntegerLattice4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TheExteriorOfAFourDimensionalLinkBox
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
open Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D (box_count)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {s t : ℕ} {x : Z} {A : Pot} {F G : Forms} {p q : Face}

def faces (s : ℕ) : Finset Face := boxZ4 s ×ˢ Finset.univ

theorem faces_count (s : ℕ) : (faces s).card = (2 * s + 1) ^ 4 * 6 := by
  rw [faces,Finset.card_product,box_count,Finset.card_univ]
  exact congrArg ((2 * s + 1) ^ 4 * ·) (show Fintype.card Plane = 6 by decide)

theorem edges_count (s : ℕ) : (edges s).card = (2 * s + 1) ^ 4 * 4 := by
  rw [edges,Finset.card_product,box_count,Finset.card_univ,Fintype.card_fin]

theorem face_mem : p ∈ faces s ↔ infNormZ4 p.1 ≤ s := by
  simp [faces,mem_boxZ4_iff]

theorem edge_mem {e : SiteZ4 × Fin 4} : e ∈ edges s ↔ infNormZ4 e.1 ≤ s := by
  simp [edges,mem_boxZ4_iff]

def InBox (s : ℕ) (F : Forms) := ∀ p : Face, s < infNormZ4 p.1 → F p = 0

theorem InBox.mono (h : InBox s F) (hs : s ≤ t) : InBox t F :=
  fun p hp ↦ h p (hs.trans_lt hp)

theorem InBox.sub (h : InBox s F) (g : InBox s G) : InBox s (F - G) := by
  intro p hp
  change F p - G p = 0
  rw [h _ hp,g _ hp,sub_zero]

theorem basis_in (hp : p ∈ faces s) : InBox s (basis p) := by
  intro q hq
  have h : q ≠ p := fun e ↦ hq.not_ge (face_mem.mp (e.symm ▸ hp))
  rw [basis_apply,ite_eq_right h]

theorem inside_in (h : F ∈ insideSpace t) : InBox (t + 1) F := by
  obtain ⟨A,hA,hF⟩ := from_span h
  intro p hp
  have hz (i : I) : t < infNormZ4 (shiftZ4 p.1 i) := by
    have hu := (infNormZ4_shift_le (shiftZ4 p.1 i) i).2
    rw [unshiftZ4_shiftZ4] at hu
    omega
  obtain ⟨y,l⟩ := p
  rw [← val_plane,show val F = _ from hF]
  simp only [fieldStrengthZ4,fwdDiffZ4,hA _ (show t < infNormZ4 y from
    Nat.lt_trans (Nat.lt_succ_self _) hp),hA _ (hz _),sub_zero]

def remnant (t : ℕ) (p : Face) := basis p - boxProj t (basis p)

theorem remnant_in (t : ℕ) (hp : p ∈ faces (t + 1)) : InBox (t + 1) (remnant t p) :=
  (basis_in hp).sub (inside_in (box_mem t _))

theorem remnant_orthogonal (t : ℕ) (p : Face) : remnant t p ∈ (insideSpace t)ᗮ :=
  residual t _

theorem remnant_norm (t : ℕ) (p : Face) : ‖remnant t p‖ ≤ 1 := by
  have h : ⟪boxProj t (basis p),remnant t p⟫ = 0 :=
    remnant_orthogonal t p _ (box_mem t _)
  have he : ‖remnant t p‖ ^ 2 = ⟪basis p,remnant t p⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪basis p - boxProj t (basis p),remnant t p⟫ = _
    rw [inner_sub_left,h,sub_zero]
  have hu := (real_inner_le_norm (basis p) (remnant t p))
  rw [basis_norm,one_mul,← he] at hu
  nlinarith only [hu]

theorem remnant_global (t : ℕ) (p : Face) :
    globalProj (remnant t p) = harmonic t (basis p) := by
  rw [remnant,map_sub]
  have he : globalProj (boxProj t (basis p)) = boxProj t (basis p) :=
    Submodule.starProjection_eq_self_iff.mpr (inside_closed t (box_mem t _))
  rw [he]
  rfl

def sample (s : ℕ) (g : Face → ℝ) : Forms := ∑ p ∈ faces s, g p • basis p

theorem sample_at (s : ℕ) (g : Face → ℝ) (p : Face) :
    sample s g p = if p ∈ faces s then g p else 0 := by
  rw [← basis_dot,sample,inner_sum]
  simp only [real_inner_smul_right,basis_dot,basis_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq]

theorem sample_in (s : ℕ) (g : Face → ℝ) : InBox s (sample s g) := by
  intro p hp
  rw [sample_at,ite_eq_right (fun h ↦ hp.not_ge (face_mem.mp h))]

theorem sample_eq (h : InBox s F) : sample s F = F := by
  apply lp.ext
  funext p
  rw [sample_at]
  split
  · rfl
  next hp => exact (h p (lt_of_not_ge (mt face_mem.mpr hp))).symm

theorem sample_dot (s : ℕ) (g : Face → ℝ) (F : Forms) :
    ⟪sample s g,F⟫ = ∑ p ∈ faces s, g p * F p := by
  simp only [sample,sum_inner,real_inner_smul_left,basis_dot]

theorem dot_sum (h : InBox s F) (G : Forms) :
    ⟪F,G⟫ = ∑ p ∈ faces s, F p * G p := by
  have e := sample_dot s F G
  rwa [sample_eq h] at e

theorem sample_val (s : ℕ) {v : Fin 4 → Fin 4 → SiteZ4 → ℝ}
    (hv : ∀ i j y, v j i y = -v i j y) (i j : Fin 4) (hx : infNormZ4 x ≤ s) :
    val (sample s (fun p ↦ v p.2.1.1 p.2.1.2 p.1)) i j x = v i j x := by
  rcases lt_trichotomy i j with h|h|h
  · rw [val_forward _ h,sample_at,ite_eq_left (face_mem.mpr hx)]
  · subst j
    have ht := val_skew (sample s (fun p ↦ v p.2.1.1 p.2.1.2 p.1)) i i x
    linarith only [ht,hv i i x]
  rw [val_skew,val_forward _ h,sample_at,ite_eq_left (face_mem.mpr hx)]
  exact (hv j i x).symm

theorem sq_sum_le (s : ℕ) (F : Forms) :
    ∑ p ∈ faces s, F p ^ 2 ≤ ‖F‖ ^ 2 := by
  let G := sample s F
  have h : ⟪G,F⟫ = ∑ p ∈ faces s, F p ^ 2 := by
    simp only [G,sample_dot,sq]
  have he : ⟪G,G⟫ = ⟪G,F⟫ := by
    rw [dot_sum (sample_in s F),dot_sum (sample_in s F)]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [show G p = F p by
      rw [show G = sample s F from rfl,sample_at,ite_eq_left hp]]
  have hu := real_inner_self_nonneg (x := F - G)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm G F,he,h,
    real_inner_self_eq_norm_sq] at hu
  linarith

theorem sample_sq (s : ℕ) (g : Face → ℝ) :
    ‖sample s g‖ ^ 2 = ∑ p ∈ faces s, g p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,sample_dot]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [sample_at,ite_eq_left hp,sq]

/-! ## The exact finite summation by parts formula -/

def clip (s : ℕ) (A : Pot) (x : Z) (i : I) :=
  if infNormZ4 x ≤ s then A x i else 0

theorem clip_support (s : ℕ) (A : Pot) : Supported s (clip s A) :=
  fun _ hx _ ↦ ite_eq_right hx.not_ge

theorem curl_clip (s : ℕ) (A : Pot) (p : Face) (hp : p ∈ faces s) :
    curl (s + 1) (clip (s + 1) A) p = fieldStrengthZ4 A p.2.1.1 p.2.1.2 p.1 := by
  obtain ⟨x,l⟩ := p
  have hx : infNormZ4 x ≤ s := face_mem.mp hp
  have hs (i : I) : infNormZ4 (shiftZ4 x i) ≤ s + 1 :=
    (infNormZ4_shift_le x i).1.trans (Nat.succ_le_succ hx)
  rw [← val_plane,val_curl (clip_support _ _)]
  simp only [fieldStrengthZ4,fwdDiffZ4,clip,ite_eq_left (hs _),ite_eq_left (Nat.le_succ_of_le hx)]

theorem test_curl (h : InBox s F) (A : Pot) :
    (∑ p ∈ faces s, F p * fieldStrengthZ4 A p.2.1.1 p.2.1.2 p.1) =
      ∑ e ∈ edges (s + 1), A e.1 e.2 * ⟪column e.1 e.2,F⟫ := by
  let C := curl (s + 1) (clip (s + 1) A)
  calc
    _ = ⟪F,C⟫ := by
      rw [dot_sum h]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [show C p = _ from curl_clip s A p hp]
    _ = _ := by
      rw [real_inner_comm]
      unfold C curl
      rw [sum_inner]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [real_inner_smul_left,clip,ite_eq_left (edge_mem.mp he)]

theorem column_bound (F : Forms) (x : Z) (j : I) :
    |⟪column x j,F⟫| ≤ 8 * ‖F‖ := by
  rw [column_dot,coDerivZ4,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : I) : |bwdDiffZ4 i (val F i j) x| ≤ ‖F‖ + ‖F‖ :=
    (abs_sub _ _).trans (add_le_add (val_bound _ _ _ _) (val_bound _ _ _ _))
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def price (s : ℕ) (D E : ℝ) :=
  ((faces s).card : ℝ) * D + ((edges (s + 1)).card : ℝ) * (8 * E)

theorem exterior_test (h : InBox s F) (hf : ‖F‖ ≤ 1) (hi : F ∈ (insideSpace t)ᗮ)
    (g : Face → ℝ) (A : Pot) (u : Z → ℝ) {D E : ℝ} (he : 0 ≤ E)
    (hg : ∀ p ∈ faces s, |g p - fieldStrengthZ4 A p.2.1.1 p.2.1.2 p.1| ≤ D)
    (ha : ∀ e ∈ edges (s + 1), t < infNormZ4 e.1 → |A e.1 e.2 - fwdDiffZ4 e.2 u e.1| ≤ E) :
    |∑ p ∈ faces s, F p * g p| ≤ price s D E := by
  let B := replace A u
  let f (p : Face) := fieldStrengthZ4 B p.2.1.1 p.2.1.2 p.1
  have h₁ (p) (hp : p ∈ faces s) : |F p * (g p - f p)| ≤ D := by
    rw [abs_mul]
    have hp' : |F p| ≤ 1 := (basis_bound _ _).trans hf
    have h' : |g p - f p| ≤ D := by
      unfold f B
      rw [replace_curl]
      exact hg p hp
    exact (mul_le_mul_of_nonneg_right hp' (abs_nonneg _)).trans (by rwa [one_mul])
  have h₂ (e) (hE : e ∈ edges (s + 1)) : |B e.1 e.2 * ⟪column e.1 e.2,F⟫| ≤ 8 * E := by
    by_cases h' : t < infNormZ4 e.1
    · rw [abs_mul,mul_comm]
      exact mul_le_mul ((column_bound _ _ _).trans (by linarith only [hf]))
        (ha e hE h') (abs_nonneg _) (by norm_num)
    have hx := (mem_boxZ4_iff t e.1).mpr (le_of_not_gt h')
    rw [hi _ (column_mem hx e.2),mul_zero,abs_zero]
    positivity
  have hx : ∑ p ∈ faces s, F p * g p =
      (∑ p ∈ faces s, F p * (g p - f p)) +
      ∑ e ∈ edges (s + 1), B e.1 e.2 * ⟪column e.1 e.2,F⟫ := by
    rw [← test_curl h B]
    simp only [mul_sub,Finset.sum_sub_distrib,f,sub_add_cancel]
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h₁).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h₂).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul]

end
end Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
