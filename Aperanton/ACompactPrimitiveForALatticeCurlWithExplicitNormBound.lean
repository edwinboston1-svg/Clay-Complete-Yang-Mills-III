/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
import Aperanton.TheExteriorOfAFourDimensionalLinkBox

/-!
# A compact primitive of a lattice curl with an explicit norm bound

Start from any potential on the finite set of inside links. Set its
first component to zero by summing along coordinate zero. All other
components are then bounded by the number of slices times the largest
curl. On the exterior the resulting gauge function has small increments.
Removing its exterior values keeps the transformed potential supported
on the original links and costs at most twice the boundary oscillation.
-/

namespace Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TheExteriorOfAFourDimensionalLinkBox
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

abbrev Pot := SiteZ4 → Fin 4 → ℝ

variable {s t : ℕ} {x : Z} {A : Pot} {F : Forms}

def Supported (t : ℕ) (A : Pot) := ∀ y, t < infNormZ4 y → ∀ j, A y j = 0

def Represents (A : Pot) (F : Forms) := val F = fieldStrengthZ4 A

theorem from_span (hF : F ∈ insideSpace t) : ∃ A, Supported t A ∧ Represents A F := by
  classical
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨⟨y,j⟩,hy,rfl⟩ := Finset.mem_image.mp hG
    have hs : infNormZ4 y ≤ t := (mem_boxZ4_iff _ _).mp (Finset.mem_product.mp hy).1
    refine ⟨impulse y j,?_,val_column y j⟩
    intro x hx i
    have h : x ≠ y := fun e ↦ hx.not_ge (e.symm ▸ hs)
    simp [impulse,h]
  | zero =>
    refine ⟨0,fun _ _ _ ↦ rfl,?_⟩
    unfold Represents
    funext i j y
    simp [val,fieldStrengthZ4,fwdDiffZ4]
  | add G H _ _ hg hh =>
    obtain ⟨A,hA,rflA⟩ := hg
    obtain ⟨B,hB,rflB⟩ := hh
    refine ⟨A + B,fun x hx j ↦ by simp [hA x hx,hB x hx],?_⟩
    unfold Represents at *
    funext i j y
    change ⟪blade y i j,G + H⟫ = _
    rw [inner_add_right]
    change val G i j y + val H i j y = _
    rw [rflA,rflB]
    simp only [fieldStrengthZ4,fwdDiffZ4,Pi.add_apply]
    ring
  | smul c G _ hg =>
    obtain ⟨A,hA,rflA⟩ := hg
    refine ⟨c • A,fun x hx j ↦ by simp [hA x hx],?_⟩
    unfold Represents at *
    funext i j y
    change ⟪blade y i j,c • G⟫ = _
    rw [real_inner_smul_right]
    change c * val G i j y = _
    rw [rflA]
    simp only [fieldStrengthZ4,fwdDiffZ4,Pi.smul_apply,smul_eq_mul]
    ring

def replace (A : Pot) (f : Z → ℝ) (x : Z) (i : I) := A x i - fwdDiffZ4 i f x

theorem replace_curl (A : Pot) (f : Z → ℝ) :
    fieldStrengthZ4 (replace A f) = fieldStrengthZ4 A := by
  funext i j y
  simp only [fieldStrengthZ4,replace,fwdDiffZ4,shiftZ4_comm y j i]
  ring

def along (s : ℕ) (A : Pot) (x : Z) :=
  ∑ a ∈ Finset.Ico (-(s : ℤ)) (x 0), A (Function.update x 0 a) 0

theorem along_low (h : x 0 = -(s : ℤ)) (A : Pot) : along s A x = 0 := by
  simp [along,h]

theorem along_diff (h : -(s : ℤ) ≤ x 0) (A : Pot) :
    fwdDiffZ4 0 (along s A) x = A x 0 := by
  have e : Finset.Ico (-(s : ℤ)) (x 0 + 1) =
      insert (x 0) (Finset.Ico (-(s : ℤ)) (x 0)) := by
    ext a
    simp only [Finset.mem_insert,Finset.mem_Ico]
    omega
  have he (a : ℤ) : Function.update (shiftZ4 x 0) 0 a = Function.update x 0 a := by
    funext i
    by_cases h : i = 0
    · subst i
      simp
    rw [Function.update_of_ne h,Function.update_of_ne h]
    simp [shiftZ4,h]
  have hh : shiftZ4 x 0 0 = x 0 + 1 := by simp [shiftZ4]
  simp only [fwdDiffZ4,along,he,hh,e,Finset.sum_insert Finset.right_notMem_Ico,
    Function.update_eq_self,add_sub_cancel_right]

def fixed (s : ℕ) (A : Pot) := replace A (along s A)

theorem fixed_zero (h : -(s : ℤ) ≤ x 0) (A : Pot) : fixed s A x 0 = 0 := by
  rw [fixed,replace,along_diff h,sub_self]

theorem fixed_low (hs : t < s) (ha : Supported t A) (h : x 0 = -(s : ℤ)) (i : I) :
    fixed s A x i = 0 := by
  by_cases e : i = 0
  · subst i
    exact fixed_zero h.ge A
  have h' : shiftZ4 x i 0 = -(s : ℤ) := by simp [shiftZ4,Ne.symm e,h]
  have hx : t < infNormZ4 x := outside_of (i := 0) (by rw [h]; simpa using hs)
  rw [fixed,replace,ha x hx i,fwdDiffZ4,along_low h A,along_low h' A,sub_zero,sub_zero]

theorem fixed_step (hF : Represents A F) (h : -(s : ℤ) ≤ x 0) (i : I) :
    fixed s A (shiftZ4 x 0) i - fixed s A x i = val F 0 i x := by
  have h' : -(s : ℤ) ≤ shiftZ4 x i 0 := by
    simp only [shiftZ4]
    split <;> omega
  have he : val F = fieldStrengthZ4 (fixed s A) := by
    rw [fixed,replace_curl]
    exact hF
  rw [he,fieldStrengthZ4,fwdDiffZ4,fwdDiffZ4,fixed_zero h A,fixed_zero h' A,sub_zero,sub_zero]

theorem fixed_aux (hs : t < s) (ha : Supported t A) (hF : Represents A F) (n : ℕ)
    (hn : x 0 + s = (n : ℤ)) (i : I) : |fixed s A x i| ≤ (n : ℝ) * ‖F‖ := by
  induction n generalizing x with
  | zero =>
    rw [fixed_low hs ha (by omega)]
    simp
  | succ n ih =>
    have hn' : unshiftZ4 x 0 0 + s = (n : ℤ) := by simp [unshiftZ4]; omega
    have hu := ih hn'
    have e := fixed_step hF (s := s) (x := unshiftZ4 x 0) (by omega) i
    rw [shiftZ4_unshiftZ4] at e
    rw [← sub_add_cancel (fixed s A x i) (fixed s A (unshiftZ4 x 0) i),e]
    refine (abs_add_le _ _).trans ((add_le_add (val_bound _ _ _ _) hu).trans_eq ?_)
    push_cast
    ring

theorem fixed_bound (hs : t < s) (ha : Supported t A) (hF : Represents A F)
    (hx : infNormZ4 x ≤ s) (i : I) :
    |fixed s A x i| ≤ 2 * (s : ℝ) * ‖F‖ := by
  let n := (x 0 + s).toNat
  have h := coord hx 0
  have e : x 0 + s = (n : ℤ) := by unfold n; omega
  have hn : n ≤ 2 * s := by omega
  exact (fixed_aux hs ha hF n e i).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hn) (norm_nonneg F))

theorem along_bound (hs : t < s) (ha : Supported t A) (hF : Represents A F)
    (hx : infNormZ4 x ≤ s) (he : exposed t x) :
    |along s A x| ≤ (8 * (s : ℝ) + 1) * (2 * s * ‖F‖) := by
  have hi : increments t s (2 * (s : ℝ) * ‖F‖) (along s A) := by
    intro y hy ho i _
    have hh := fixed_bound hs ha hF hy i
    rwa [fixed,replace,ha y ho i,zero_sub,abs_neg] at hh
  have h := boundary hi (by positivity) hs hx he
  rwa [along_low (x := corner s) (s := s) rfl A,sub_zero] at h

/-! ## Put the potential back on the original links -/

open Classical in
def trimmed (t s : ℕ) (A : Pot) (x : Z) := if exposed t x then 0 else along s A x

def localPotential (t s : ℕ) (A : Pot) := replace A (trimmed t s A)

theorem local_support (t s : ℕ) (ha : Supported t A) : Supported t (localPotential t s A) := by
  intro y hy i
  classical
  simp only [localPotential,replace,ha _ hy,fwdDiffZ4,trimmed,ite_eq_left (exposed_left hy),
    ite_eq_left (exposed_right hy i),sub_zero]

theorem trim_cost (hs : t < s) (ha : Supported t A) (hF : Represents A F)
    (hx : infNormZ4 x ≤ s) :
    |along s A x - trimmed t s A x| ≤ (8 * (s : ℝ) + 1) * (2 * s * ‖F‖) := by
  classical
  unfold trimmed
  split
  next h => rw [sub_zero]; exact along_bound hs ha hF hx h
  rw [sub_self,abs_zero]
  positivity

def amplitude (s : ℕ) := (16 * (s : ℝ) + 3) * (2 * s)

theorem local_bound (hs : t < s) (ha : Supported t A) (hF : Represents A F)
    (y : Z) (i : I) : |localPotential t s A y i| ≤ amplitude s * ‖F‖ := by
  by_cases hy : t < infNormZ4 y
  · rw [local_support t s ha _ hy i,abs_zero,amplitude]
    positivity
  have h : infNormZ4 y ≤ s := by omega
  have h' := (infNormZ4_shift_le y i).1.trans (show infNormZ4 y + 1 ≤ s by omega)
  let g := fun z ↦ along s A z - trimmed t s A z
  have e : localPotential t s A y i = fixed s A y i + (g (shiftZ4 y i) - g y) := by
    unfold localPotential fixed replace fwdDiffZ4 g
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (fixed_bound hs ha hF h i)
    ((abs_sub _ _).trans (add_le_add (trim_cost hs ha hF h') (trim_cost hs ha hF h)))).trans_eq ?_)
  unfold amplitude
  ring

theorem compact_primitive (hF : F ∈ insideSpace t) :
    ∃ A : Pot, Supported t A ∧ Represents A F ∧
      ∀ y i, |A y i| ≤ amplitude (t + 1) * ‖F‖ := by
  obtain ⟨A,ha,h⟩ := from_span hF
  refine ⟨localPotential t (t + 1) A,local_support _ _ ha,?_,
    local_bound (Nat.lt_succ_self _) ha h⟩
  unfold Represents localPotential
  rw [replace_curl]
  exact h

/-! ## From a potential to a finite linear combination of columns -/

def curl (t : ℕ) (A : Pot) : Forms := ∑ e ∈ edges t, A e.1 e.2 • column e.1 e.2

theorem curl_mem (t : ℕ) (A : Pot) : curl t A ∈ insideSpace t := by
  refine Submodule.sum_mem _ fun e he ↦ ?_
  exact Submodule.smul_mem _ _ (column_mem (Finset.mem_product.mp he).1 e.2)

theorem impulse_sum (ha : Supported t A) (y : Z) (i : I) :
    ∑ e ∈ edges t, A e.1 e.2 * impulse e.1 e.2 y i = A y i := by
  have h (e : Z × I) : A e.1 e.2 * impulse e.1 e.2 y i =
      if (y,i) = e then A e.1 e.2 else 0 := by
    rcases e with ⟨x,j⟩
    simp [impulse,Prod.mk.injEq]
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  by_cases hy : t < infNormZ4 y
  · simp [ha y hy i]
  have hm : (y,i) ∈ edges t :=
    Finset.mem_product.mpr ⟨(mem_boxZ4_iff _ _).mpr (le_of_not_gt hy),Finset.mem_univ _⟩
  rw [ite_eq_left hm]

theorem val_curl (ha : Supported t A) : val (curl t A) = fieldStrengthZ4 A := by
  funext i j x
  have h (e : Z × I) : ⟪blade x i j,column e.1 e.2⟫ =
      fieldStrengthZ4 (impulse e.1 e.2) i j x := by
    change val _ _ _ _ = _
    rw [val_column]
  simp only [val,curl,inner_sum,real_inner_smul_right,h,fieldStrengthZ4,fwdDiffZ4,mul_sub,
    Finset.sum_sub_distrib,impulse_sum ha]

theorem curl_eq (ha : Supported t A) (hf : Represents A F) : curl t A = F := by
  apply lp.ext
  funext y
  rcases y with ⟨x,p⟩
  rw [← val_plane,← val_plane,val_curl ha]
  exact congrFun (congrFun (congrFun hf.symm p.1.1) p.1.2) x

theorem bounded_combination (hF : F ∈ insideSpace t) :
    ∃ A : Pot, (∀ y i, |A y i| ≤ amplitude (t + 1) * ‖F‖) ∧
      F = ∑ e ∈ edges t, A e.1 e.2 • column e.1 e.2 := by
  obtain ⟨A,ha,h,hb⟩ := compact_primitive hF
  exact ⟨A,hb,(curl_eq ha h).symm⟩

end
end Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
