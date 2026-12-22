/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# The connected exterior of a four-dimensional box of links

Links are inside when their initial vertex belongs to the closed box.
Consequently the exterior links reach precisely the boundary vertices
with at least one coordinate on the lower face, as well as all vertices
outside the box. Control a real function there by a single reference
value and directional differences on exterior links. All intermediate
vertices stay in the prescribed larger box.
-/

namespace Aperanton.TheExteriorOfAFourDimensionalLinkBox

open Aperanton.WeitzenbockLatticeGreenTent4D

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {s t : ℕ} {x : Z} {B : ℝ} {f : Z → ℝ}

def corner (s : ℕ) : Z := fun _ ↦ -(s : ℤ)

def exposed (t : ℕ) (x : Z) := ∃ i, x i ≤ -(t : ℤ) ∨ (t : ℤ) < x i

def increments (t s : ℕ) (B : ℝ) (f : Z → ℝ) :=
  ∀ x, infNormZ4 x ≤ s → t < infNormZ4 x → ∀ i,
    infNormZ4 (shiftZ4 x i) ≤ s → |f (shiftZ4 x i) - f x| ≤ B

theorem coord (hx : infNormZ4 x ≤ s) (i : I) : (x i).natAbs ≤ s :=
  (Finset.le_sup (f := fun j ↦ (x j).natAbs) (Finset.mem_univ i)).trans hx

theorem by_coord (h : ∀ i, (x i).natAbs ≤ s) : infNormZ4 x ≤ s :=
  Finset.sup_le fun i _ ↦ h i

theorem outside (hx : t < infNormZ4 x) : ∃ i, t < (x i).natAbs := by
  by_contra! hn
  exact hx.not_ge (by_coord hn)

theorem outside_of {i : I} (hi : t < (x i).natAbs) : t < infNormZ4 x :=
  lt_of_not_ge fun h ↦ hi.not_ge (coord h i)

theorem exposed_left (hx : t < infNormZ4 x) : exposed t x := by
  obtain ⟨i,hi⟩ := outside hx
  exact ⟨i,by omega⟩

theorem exposed_right (hx : t < infNormZ4 x) (j : I) : exposed t (shiftZ4 x j) := by
  obtain ⟨i,hi⟩ := outside hx
  refine ⟨i,?_⟩
  simp only [shiftZ4]
  split <;> omega

theorem exposed_iff : exposed t x ↔
    t < infNormZ4 x ∨ ∃ i, t < infNormZ4 (unshiftZ4 x i) := by
  constructor
  · rintro ⟨i,h|h⟩
    · right
      refine ⟨i,outside_of (i := i) ?_⟩
      simp only [unshiftZ4,↓reduceIte]
      omega
    · exact Or.inl (outside_of (i := i) (by omega))
  rintro (h|⟨i,h⟩)
  · exact exposed_left h
  simpa only [shiftZ4_unshiftZ4] using exposed_right h i

def lower (s : ℕ) (x : Z) (i : I) := Function.update x i (-(s : ℤ))

theorem lower_le (hx : infNormZ4 x ≤ s) (i : I) : infNormZ4 (lower s x i) ≤ s := by
  apply by_coord
  intro j
  by_cases e : j = i
  · subst j
    simp [lower]
  simpa only [lower,Function.update_of_ne e] using coord hx j

theorem back_le (hx : infNormZ4 x ≤ s) {i : I} (hi : -(s : ℤ) < x i) :
    infNormZ4 (unshiftZ4 x i) ≤ s := by
  apply by_coord
  intro j
  have h := coord hx j
  by_cases e : j = i
  · subst j
    simp only [unshiftZ4,↓reduceIte]
    omega
  simpa [unshiftZ4,e,Ne.symm e] using h

theorem lower_back (s : ℕ) (x : Z) (i : I) :
    lower s (unshiftZ4 x i) i = lower s x i := by
  funext j
  by_cases e : j = i
  · subst j
    simp [lower]
  simp [lower,e,unshiftZ4]

/-! ## Move all coordinates except one fixed outside the box -/

theorem down_aux (hf : increments t s B f) {a i : I} (hi : i ≠ a)
    (n : ℕ) (hx : infNormZ4 x ≤ s) (ha : t < (x a).natAbs)
    (hn : x i + s = (n : ℤ)) :
    |f x - f (lower s x i)| ≤ (n : ℝ) * B := by
  induction n generalizing x with
  | zero =>
    have h : x i = -(s : ℤ) := by omega
    simp [lower,← h]
  | succ n ih =>
    have hu := back_le hx (i := i) (by omega)
    have ha' : t < ((unshiftZ4 x i) a).natAbs := by
      simpa [unshiftZ4,hi,hi.symm] using ha
    have hn' : (unshiftZ4 x i) i + s = (n : ℤ) := by
      simp only [unshiftZ4,↓reduceIte]
      omega
    have h₁ := ih hu ha' hn'
    rw [lower_back] at h₁
    have h₂ := hf _ hu (outside_of ha') i (by simpa using hx)
    rw [shiftZ4_unshiftZ4] at h₂
    refine (abs_sub_le _ (f (unshiftZ4 x i)) _).trans ((add_le_add h₂ h₁).trans_eq ?_)
    push_cast
    ring

theorem down (hf : increments t s B f) (hb : 0 ≤ B) {a i : I} (hi : i ≠ a)
    (hx : infNormZ4 x ≤ s) (ha : t < (x a).natAbs) :
    |f x - f (lower s x i)| ≤ 2 * (s : ℝ) * B := by
  have h := coord hx i
  let n := (x i + s).toNat
  have hn : x i + s = (n : ℤ) := by unfold n; omega
  have hn' : n ≤ 2 * s := by omega
  exact (down_aux hf hi n hx ha hn).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hb)

theorem down_set (hf : increments t s B f) (hb : 0 ≤ B) {a : I}
    (A : Finset I) (hA : a ∉ A) (hx : infNormZ4 x ≤ s) (ha : t < (x a).natAbs) :
    ∃ y : Z, infNormZ4 y ≤ s ∧ y a = x a ∧ (∀ i ∈ A, y i = -(s : ℤ)) ∧
      |f x - f y| ≤ (A.card : ℝ) * (2 * s * B) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨x,hx,rfl,by simp,by simp⟩
  | @insert i A hi ih =>
    have h : i ≠ a := fun e ↦ hA (Finset.mem_insert.mpr (Or.inl e.symm))
    obtain ⟨y,hy,he,hl,hu⟩ := ih fun h' ↦ hA (Finset.mem_insert_of_mem h')
    refine ⟨lower s y i,lower_le hy i,?_,?_,?_⟩
    · simpa only [lower,Function.update_of_ne h.symm] using he
    · intro j hj
      rcases Finset.mem_insert.mp hj with e|hj'
      · subst j
        simp [lower]
      have hj : j ≠ i := by rintro rfl; exact hi hj'
      simpa only [lower,Function.update_of_ne hj] using hl j hj'
    · have hh := down hf hb h hy (by rwa [he])
      refine (abs_sub_le _ (f y) _).trans ((add_le_add hu hh).trans_eq ?_)
      rw [Finset.card_insert_of_notMem hi]
      push_cast
      ring

theorem exterior (hf : increments t s B f) (hb : 0 ≤ B) (hs : t < s)
    (hx : infNormZ4 x ≤ s) (ho : t < infNormZ4 x) :
    |f x - f (corner s)| ≤ 8 * (s : ℝ) * B := by
  obtain ⟨a,ha⟩ := outside ho
  obtain ⟨y,hy,he,hl,hu⟩ := down_set hf hb (Finset.univ.erase a) (by simp) hx ha
  have hc : lower s y a = corner s := by
    funext i
    by_cases e : i = a
    · subst i
      simp [lower,corner]
    simp [lower,e,corner,hl i (by simp [e])]
  have hb' : ∃ b : I, a ≠ b := by
    by_cases h : a = 0
    · exact ⟨1,by omega⟩
    exact ⟨0,h⟩
  obtain ⟨b,hab⟩ := hb'
  have hby : t < (y b).natAbs := by
    rw [hl b (by simp [hab.symm])]
    simpa using hs
  have hp := down hf hb hab hy hby
  rw [hc] at hp
  refine (abs_sub_le _ (f y) _).trans ((add_le_add hu hp).trans_eq ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin]
  norm_num
  ring

theorem boundary (hf : increments t s B f) (hb : 0 ≤ B) (hs : t < s)
    (hx : infNormZ4 x ≤ s) (ho : exposed t x) :
    |f x - f (corner s)| ≤ (8 * (s : ℝ) + 1) * B := by
  by_cases hh : t < infNormZ4 x
  · exact (exterior hf hb hs hx hh).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb)
  obtain ⟨i,hi⟩ := (exposed_iff.mp ho).resolve_left hh
  have hu := (infNormZ4_shift_le x i).2.trans (show infNormZ4 x + 1 ≤ s by omega)
  have h₁ := hf _ hu hi i (by simpa using hx)
  rw [shiftZ4_unshiftZ4] at h₁
  have h₂ := exterior hf hb hs hu hi
  refine (abs_sub_le _ (f (unshiftZ4 x i)) _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end
end Aperanton.TheExteriorOfAFourDimensionalLinkBox
