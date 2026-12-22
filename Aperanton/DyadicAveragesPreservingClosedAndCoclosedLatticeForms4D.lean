/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D

/-!
# Dyadic averages preserving closedness and vanishing divergence

The first average sums the four subfaces of a plaquette at twice
the scale, then averages all sixteen origins. It takes closed
forms to closed forms and has norm at most one on square-summable
two-forms. A second average sums over the four dual subfaces.
It takes zero divergence on a fine box to zero divergence on the
corresponding interior box. The constructions use forward differences
on plaquettes and backward differences on dual plaquettes.
-/

namespace Aperanton.DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheExteriorOfAFourDimensionalLinkBox (coord by_coord)
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D (finite_values)
open scoped ENNReal

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {s t : ℕ} {x : Z} {F : Forms}

abbrev Bits := Fin 4 → Bool

theorem bits_card : Fintype.card Bits = 16 := by decide

def flip (i : I) : Equiv.Perm Bits where
  toFun b k := if k = i then !(b k) else b k
  invFun b k := if k = i then !(b k) else b k
  left_inv b := by funext k; by_cases hk : k = i <;> simp [hk]
  right_inv b := by funext k; by_cases hk : k = i <;> simp [hk]

def pick (D : Finset I) (b : Bits) : Z := fun i ↦ if i ∈ D ∧ b i then 1 else 0

def twice (x : Z) : Z := fun i ↦ 2 * x i

theorem pick_size (D : Finset I) (b : Bits) : infNormZ4 (pick D b) ≤ 1 := by
  apply by_coord
  intro i
  unfold pick
  split <;> decide

theorem pick_absent {i : I} {D : Finset I} (hi : i ∉ D) (b : Bits) :
    pick D (flip i b) = pick D b := by
  funext k
  by_cases h : k = i
  · subst k
    simp [pick,hi]
  simp [pick,flip,h]

theorem pick_insert {i : I} {D : Finset I} (hi : i ∉ D) (b : Bits) :
    pick (insert i D) b = if b i then shiftZ4 (pick D b) i else pick D b := by
  funext k
  by_cases hk : k = i
  · subst k
    cases hb : b i <;> simp [pick,hb,shiftZ4,hi]
  cases b i <;> simp [pick,hk,shiftZ4]

def plus (D : Finset I) (f : Z → ℝ) (z : Z) := ∑ b : Bits, f (z + pick D b)
def minus (D : Finset I) (f : Z → ℝ) (z : Z) := ∑ b : Bits, f (z - pick D b)

theorem flip_sum (i : I) (g : Bits → ℝ) :
    ∑ b, (g b + g (flip i b)) = 2 * ∑ b, g b := by
  rw [Finset.sum_add_distrib,Equiv.sum_comp (flip i) g,two_mul]

theorem plus_step {i : I} {D : Finset I} (hi : i ∉ D) (f : Z → ℝ) (z : Z) :
    plus D f (shiftZ4 (shiftZ4 z i) i) - plus D f z =
      2 * plus (insert i D) (fwdDiffZ4 i f) z := by
  unfold plus
  rw [← flip_sum i,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  have h (y : Z) : z + shiftZ4 y i = shiftZ4 (z + y) i := by
    ext
    simp [shiftZ4,add_assoc]
  have k (y : Z) : shiftZ4 (shiftZ4 z i) i + y = shiftZ4 (shiftZ4 (z + y) i) i := by
    ext
    simp only [Pi.add_apply,shiftZ4]
    ring
  rw [pick_insert hi,pick_insert hi,pick_absent hi,k]
  have he : flip i b i = !(b i) := by simp [flip]
  rw [he]
  cases hb : b i <;> simp [fwdDiffZ4,h]

theorem minus_step {i : I} {D : Finset I} (hi : i ∉ D) (f : Z → ℝ) (z : Z) :
    minus D f z - minus D f (unshiftZ4 (unshiftZ4 z i) i) =
      2 * minus (insert i D) (bwdDiffZ4 i f) z := by
  unfold minus
  rw [← flip_sum i,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  have h (y : Z) : z - shiftZ4 y i = unshiftZ4 (z - y) i := by
    ext
    simp only [Pi.sub_apply,shiftZ4,unshiftZ4]
    ring
  have k (y : Z) : unshiftZ4 (unshiftZ4 z i) i - y = unshiftZ4 (unshiftZ4 (z - y) i) i := by
    ext
    simp only [Pi.sub_apply,unshiftZ4]
    ring
  rw [pick_insert hi,pick_insert hi,pick_absent hi,k]
  have he : flip i b i = !(b i) := by simp [flip]
  rw [he]
  cases hb : b i <;> simp [bwdDiffZ4,h]

/-! ## The closed average -/

def base (x : Z) (a : Bits) := twice x + pick Finset.univ a

def subface (x : Z) (a b : Bits) (i j : I) := base x a + pick {i,j} b

def primal (F : Forms) (i j : I) (x : Z) :=
  (∑ a : Bits, plus {i,j} (val F i j) (base x a)) / 64

theorem val_diagonal (F : Forms) (i : I) (x : Z) : val F i i x = 0 := by
  linarith only [val_skew F i i x]

theorem primal_skew (F : Forms) (i j : I) (x : Z) : primal F j i x = -primal F i j x := by
  have h : ({j,i} : Finset I) = {i,j} := by ext; simp [or_comm]
  simp only [primal,h,plus,val_skew F j i,Finset.sum_neg_distrib,neg_div]

theorem primal_difference (F : Forms) {i j k : I} (hi : k ≠ i) (hj : k ≠ j) (x : Z) :
    fwdDiffZ4 k (primal F i j) x =
      (∑ a : Bits, 2 * plus {k,i,j} (fwdDiffZ4 k (val F i j)) (base x a)) / 64 := by
  have he (a) : base (shiftZ4 x k) a = shiftZ4 (shiftZ4 (base x a) k) k := by
    funext l
    simp only [base,twice,Pi.add_apply,shiftZ4]
    split_ifs <;> ring
  rw [fwdDiffZ4,primal,primal,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [he]
    exact plus_step (by simp [hi,hj]) _ _

theorem primal_closed (hF : F ∈ closedForms) (k i j : I) (x : Z) :
    bianchiDefectZ4 (primal F) k i j x = 0 := by
  have hd (a : I) (y : Z) : primal F a a y = 0 := by
    simp [primal,plus,val_diagonal]
  by_cases hki : k = i
  · subst k
    simp only [bianchiDefectZ4,fwdDiffZ4,hd,primal_skew F j i]
    ring
  by_cases hkj : k = j
  · subst k
    simp only [bianchiDefectZ4,fwdDiffZ4,hd,primal_skew F j i]
    ring
  by_cases hij : i = j
  · subst i
    simp only [bianchiDefectZ4,fwdDiffZ4,hd,primal_skew F j k]
    ring
  have h₁ : ({i,j,k} : Finset I) = {k,i,j} := by ext; simp; tauto
  have h₂ : ({j,k,i} : Finset I) = {k,i,j} := by ext; simp; tauto
  rw [bianchiDefectZ4,primal_difference _ hki hkj,primal_difference _ hij (Ne.symm hki),
    primal_difference _ (Ne.symm hkj) (Ne.symm hij),h₁,h₂,← add_div,← add_div,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  rw [div_eq_zero_iff]
  left
  refine Finset.sum_eq_zero (fun a _ ↦ ?_)
  rw [← mul_add,← mul_add,plus,plus,plus,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ closed_iff.mp hF k i j _)

theorem base_inj {x y : Z} {a c : Bits} (h : base x a = base y c) : x = y ∧ a = c := by
  have he (i : I) : x i = y i ∧ a i = c i := by
    have g := congrFun h i
    simp only [base,twice,Pi.add_apply,pick,Finset.mem_univ,true_and] at g
    cases ha : a i <;> cases hc : c i <;> simp [ha,hc] at g ⊢ <;> omega
  exact ⟨funext fun i ↦ (he i).1,funext fun i ↦ (he i).2⟩

def fine (b : Bits) (p : Face × Bits) : Face :=
  (subface p.1.1 p.2 b p.1.2.1.1 p.1.2.1.2,p.1.2)

theorem fine_inj (b : Bits) : Function.Injective (fine b) := by
  rintro ⟨⟨x,l⟩,a⟩ ⟨⟨y,m⟩,c⟩ h
  simp only [fine,Prod.mk.injEq] at h
  obtain ⟨h,rfl⟩ := h
  unfold subface at h
  obtain ⟨rfl,rfl⟩ := base_inj (add_right_cancel h)
  rfl

def faceValue (v : I → I → Z → ℝ) (p : Face) := v p.2.1.1 p.2.1.2 p.1

theorem primal_formula (F : Forms) (p : Face) :
    faceValue (primal F) p = (∑ b : Bits, ∑ a : Bits, F (fine b (p,a))) / 64 := by
  unfold faceValue primal plus
  rw [Finset.sum_comm]
  simp only [val_plane,fine,subface]

theorem primal_square (F : Forms) (p : Face) :
    16 * faceValue (primal F) p ^ 2 ≤ ∑ b : Bits, ∑ a : Bits, F (fine b (p,a)) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bits × Bits))
    (fun _ ↦ (1 : ℝ)) (fun z ↦ F (fine z.1 (p,z.2)))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    bits_card,nsmul_eq_mul,Fintype.sum_prod_type] at h
  rw [primal_formula]
  push_cast at h
  linarith only [h]

theorem primal_sum (F : Forms) (D : Finset Face) :
    ∑ p ∈ D, faceValue (primal F) p ^ 2 ≤ ‖F‖ ^ 2 := by
  have h := Finset.sum_le_sum (s := D) fun p _ ↦ primal_square F p
  rw [← Finset.mul_sum,Finset.sum_comm] at h
  have hb (b : Bits) : ∑ p ∈ D, ∑ a : Bits, F (fine b (p,a)) ^ 2 ≤ ‖F‖ ^ 2 := by
    simpa only [Finset.sum_product] using finite_values (D ×ˢ Finset.univ) (fine_inj b) F
  have hh := h.trans (Finset.sum_le_sum fun b _ ↦ hb b)
  rw [Finset.sum_const,Finset.card_univ,bits_card,nsmul_eq_mul] at hh
  push_cast at hh
  linarith only [hh]

theorem primal_mem (F : Forms) :
    Memℓp (E := fun _ : Face ↦ ℝ) (faceValue (primal F)) 2 := by
  apply memℓp_gen' (C := ‖F‖ ^ 2)
  intro D
  simpa using primal_sum F D

def restrict (F : Forms) : Forms := ⟨faceValue (primal F),primal_mem F⟩

theorem restrict_norm (F : Forms) : ‖restrict F‖ ≤ ‖F‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
  intro D
  have h : ∑ p ∈ D, restrict F p ^ 2 ≤ ‖F‖ ^ 2 := primal_sum F D
  simpa using h

theorem restrict_val (F : Forms) : val (restrict F) = primal F := by
  funext i j x
  rcases lt_trichotomy i j with h|h|h
  · rw [val_forward _ h]; rfl
  · subst i
    simp [val_diagonal,primal,plus]
  rw [val_skew _ i j,primal_skew F j i,val_forward _ h]
  rfl

theorem restrict_closed (hF : F ∈ closedForms) : restrict F ∈ closedForms := by
  rw [closed_iff,restrict_val]
  exact primal_closed hF

/-! ## The average on dual faces -/

def other (i j : I) : Finset I := (Finset.univ.erase j).erase i

def dual (F : Forms) (i j : I) (x : Z) :=
  minus (other i j) (val F i j) (twice x) / 4

theorem dual_skew (F : Forms) (i j : I) (x : Z) : dual F j i x = -dual F i j x := by
  have h : other j i = other i j := by ext; simp [other]; tauto
  simp only [dual,h,minus,val_skew F j i,Finset.sum_neg_distrib,neg_div]

theorem dual_difference (F : Forms) (i j : I) (x : Z) :
    bwdDiffZ4 i (dual F i j) x =
      (2 * minus (Finset.univ.erase j) (bwdDiffZ4 i (val F i j)) (twice x)) / 4 := by
  by_cases h : i = j
  · subst i
    simp [bwdDiffZ4,dual,minus,val_diagonal]
  have he : twice (unshiftZ4 x i) = unshiftZ4 (unshiftZ4 (twice x) i) i := by
    funext l
    simp only [twice,unshiftZ4]
    split_ifs <;> ring
  have hi : i ∉ other i j := Finset.notMem_erase _ _
  have hi' : insert i (other i j) = Finset.univ.erase j :=
    Finset.insert_erase (by simp [h])
  rw [bwdDiffZ4,dual,dual,he,← sub_div,minus_step hi,hi']

theorem dual_div (F : Forms) (j : I) (x : Z) :
    coDerivZ4 (dual F) j x =
      (2 * minus (Finset.univ.erase j) (coDerivZ4 (val F) j) (twice x)) / 4 := by
  unfold coDerivZ4
  simp only [dual_difference,minus,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_neg_distrib,mul_neg,neg_div]
  rw [Finset.sum_comm]

def cropped (s : ℕ) (F : Forms) := sample (s + 1) (faceValue (dual F))

theorem cropped_val (s : ℕ) (F : Forms) (i j : I) (hx : infNormZ4 x ≤ s + 1) :
    val (cropped s F) i j x = dual F i j x :=
  sample_val _ (dual_skew F) _ _ hx

theorem twice_size (hx : infNormZ4 x ≤ s) : infNormZ4 (twice x) ≤ 2 * s := by
  refine by_coord fun i ↦ ?_
  have h := coord hx i
  unfold twice
  omega

theorem cropped_orthogonal (hF : F ∈ (insideSpace (2 * t))ᗮ) (hst : s < t) :
    cropped s F ∈ (insideSpace s)ᗮ := by
  apply interior_iff.mpr
  intro x hx j
  have h₀ := (mem_boxZ4_iff _ _).mp hx
  have h : coDerivZ4 (val (cropped s F)) j x = coDerivZ4 (dual F) j x := by
    unfold coDerivZ4
    congr 1
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hu := (infNormZ4_shift_le x i).2.trans (Nat.succ_le_succ h₀)
    rw [bwdDiffZ4,cropped_val _ _ _ _ hu,cropped_val _ _ _ _ (h₀.trans (Nat.le_succ _))]
    rfl
  have hz (b : Bits) :
      coDerivZ4 (val F) j (twice x - pick (Finset.univ.erase j) b) = 0 := by
    apply interior_iff.mp hF
    rw [mem_boxZ4_iff]
    apply by_coord
    intro i
    have hi := coord (twice_size h₀) i
    have hb := coord (pick_size (Finset.univ.erase j) b) i
    rw [Pi.sub_apply]
    omega
  rw [h,dual_div]
  simp [minus,hz]

end
end Aperanton.DyadicAveragesPreservingClosedAndCoclosedLatticeForms4D
