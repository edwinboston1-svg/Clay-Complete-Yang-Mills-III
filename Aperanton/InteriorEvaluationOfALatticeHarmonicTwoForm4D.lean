/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
import Aperanton.InteriorGradientOfADiscreteHarmonicFunctionInFourDimensions
import Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D

/-!
# Interior evaluation of a harmonic two-form on the integer lattice

On closed two-forms with zero divergence at the links of a box, the
norm of evaluation on a central face has order t^(-2). The lower
estimate uses a compact potential with unit curl in the plane of the
test. The upper estimate and a first difference estimate follow from
discrete harmonicity. Both estimates refer to the same projection.
-/

namespace Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.InteriorGradientOfADiscreteHarmonicFunctionInFourDimensions (pointwise)
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (lap_translate)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (norm_add)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4

variable {s t d : ℕ} {x : Z} {F : Forms}

def reach (s : ℕ) (x : Z) : ℤ := max 0 (2 * (s : ℤ) - (infNormZ4 x : ℤ))

def ramp (s : ℕ) (a : I) (x : Z) : ℤ := max (-(reach s x)) (min (reach s x) (x a))

def test (s : ℕ) (l : Plane) (x : Z) (i : I) : ℝ :=
  if i = l.1.2 then (ramp s l.1.1 x : ℝ) else 0

theorem ramp_inner (hx : infNormZ4 x ≤ s) (a : I) : ramp s a x = x a := by
  have hi : (x a).natAbs ≤ infNormZ4 x :=
    Finset.le_sup (f := fun j : I ↦ (x j).natAbs) (Finset.mem_univ a)
  unfold ramp reach
  omega

theorem test_support (s : ℕ) (l : Plane) : Supported (2 * s) (test s l) := by
  intro y hy i
  have h : reach s y = 0 := by unfold reach; omega
  simp [test,ramp,h]

theorem ramp_step (s : ℕ) (x : Z) (a i : I) :
    |ramp s a (shiftZ4 x i) - ramp s a x| ≤ 1 := by
  have h := (infNormZ4_shift_le x i).1
  have k := (infNormZ4_shift_le (shiftZ4 x i) i).2
  rw [unshiftZ4_shiftZ4] at k
  have hi : shiftZ4 x i a = x a + if a = i then 1 else 0 := rfl
  unfold ramp reach
  rw [hi,abs_le]
  split_ifs <;> omega

theorem test_step (s : ℕ) (l : Plane) (x : Z) (i j : I) :
    |fwdDiffZ4 i (fun y ↦ test s l y j) x| ≤ 1 := by
  by_cases hj : j = l.1.2
  · simp only [fwdDiffZ4,test,hj,↓reduceIte]
    exact_mod_cast ramp_step s x l.1.1 i
  simp [fwdDiffZ4,test,hj]

theorem test_inner (hx : infNormZ4 x < s) (l : Plane) (i j : I) :
    fwdDiffZ4 i (fun y ↦ test s l y j) x =
      if j = l.1.2 ∧ l.1.1 = i then 1 else 0 := by
  have hy := (infNormZ4_shift_le x i).1.trans hx
  simp only [fwdDiffZ4,test,ramp_inner hy,ramp_inner hx.le]
  by_cases hj : j = l.1.2
  · by_cases hi : l.1.1 = i <;> simp [hj,hi,shiftZ4]
  simp [hj]

def trial (t : ℕ) (l : Plane) := curl (2 * (t + 2)) (test (t + 2) l)

theorem trial_inner (hx : infNormZ4 x ≤ t + 1) (l : Plane) (i j : I) :
    val (trial t l) i j x =
      (if j = l.1.2 ∧ l.1.1 = i then 1 else 0) -
      (if i = l.1.2 ∧ l.1.1 = j then 1 else 0) := by
  have h : infNormZ4 x < t + 2 := by omega
  rw [trial,val_curl (test_support _ _),fieldStrengthZ4,test_inner h,test_inner h]

theorem trial_harmonic (t : ℕ) (l : Plane) : IsHarmonic t (trial t l) := by
  refine ⟨inside_closed _ (curl_mem _ _), interior_iff.mpr ?_⟩
  intro x hx i
  have h := (mem_boxZ4_iff _ _).mp hx
  rw [coDerivZ4,neg_eq_zero]
  refine Finset.sum_eq_zero (fun j _ ↦ ?_)
  have hu := (infNormZ4_shift_le x j).2.trans (Nat.succ_le_succ h)
  rw [bwdDiffZ4,trial_inner (h.trans (Nat.le_succ _)),trial_inner hu,sub_self]

theorem trial_one (hx : infNormZ4 x ≤ t + 1) (l : Plane) : trial t l (x,l) = 1 := by
  rw [← val_plane,trial_inner hx]
  simp [ne_of_lt l.property]

theorem trial_norm (ht : 1 ≤ t) (l : Plane) :
    ‖trial t l‖ ≤ 1125 * (t : ℝ) ^ 2 := by
  have h : InBox (2 * (t + 2) + 1) (trial t l) := inside_in (curl_mem _ _)
  have hs (p : Face) : trial t l p ^ 2 ≤ 4 := by
    rcases p with ⟨x,q⟩
    rw [← val_plane,trial,val_curl (test_support _ _),fieldStrengthZ4,← sq_abs]
    have hp := (abs_sub _ _).trans (add_le_add
      (test_step (t + 2) l x q.1.1 q.1.2) (test_step (t + 2) l x q.1.2 q.1.1))
    exact (pow_le_pow_left₀ (abs_nonneg _) hp 2).trans_eq (by norm_num)
  have he : ‖trial t l‖ ^ 2 = ∑ p ∈ faces (2 * (t + 2) + 1), trial t l p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,dot_sum h]
    simp only [sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  refine (Finset.sum_le_sum fun p _ ↦ hs p).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,faces_count]
  have hv : 2 * (2 * (t + 2) + 1) + 1 ≤ 15 * t := by omega
  have hu : ((2 * (2 * (t + 2) + 1) + 1 : ℕ) : ℝ) ≤ 15 * (t : ℝ) := by exact_mod_cast hv
  have h₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 4
  push_cast at h₀ ⊢
  linarith only [h₀,pow_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ _) 4]

theorem diagonal_floor (ht : 1 ≤ t) (hx : infNormZ4 x ≤ t + 1) (l : Plane) :
    1 ≤ (1125 * (t : ℝ) ^ 2) ^ 2 * harmonic t (basis (x,l)) (x,l) := by
  have h := (harmonic_bound (trial_harmonic t l) (basis (x,l))).trans
    (mul_le_mul_of_nonneg_left (trial_norm ht l) (norm_nonneg _))
  rw [basis_dot,trial_one hx,abs_one,mul_comm] at h
  have he := pow_le_pow_left₀ zero_le_one h 2
  rwa [one_pow,mul_pow,harmonic_norm_eq,basis_dot] at he

theorem finite_values {α : Type*} (D : Finset α) {g : α → Face}
    (hg : Function.Injective g) (F : Forms) : ∑ a ∈ D, F (g a) ^ 2 ≤ ‖F‖ ^ 2 := by
  let s := D.sup fun a ↦ infNormZ4 (g a).1
  have h : D.image g ⊆ faces s := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact face_mem.mpr (Finset.le_sup (f := fun a ↦ infNormZ4 (g a).1) ha)
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p ↦ F p ^ 2)
    h (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image hg.injOn] at hu
  exact hu.trans (sq_sum_le s F)

theorem local_bounds (hd : 1 ≤ d) (hF : IsHarmonic t F)
    (hx : infNormZ4 x + 8 * d + 1 < t) (l : Plane) :
    (d : ℝ) ^ 2 * |F (x,l)| ≤ 8 * ‖F‖ ∧
      ∀ i, (d : ℝ) ^ 3 * |F (shiftZ4 x i,l) - F (x,l)| ≤ 408 * ‖F‖ := by
  let f (y : Z) := val F l.1.1 l.1.2 (x + y)
  have hl (y) (hy : y ∈ boxZ4 (8 * d + 1)) : lapZ4 f y = 0 := by
    have h := norm_add x y
    have hn := (mem_boxZ4_iff _ _).mp hy
    rw [show f = (fun z ↦ val F l.1.1 l.1.2 (x + z)) from rfl,lap_translate]
    exact harmonic_lap hF _ _ (by omega)
  have hq : ∑ y ∈ boxZ4 (8 * d + 1), f y ^ 2 ≤ ‖F‖ ^ 2 := by
    simp only [f,val_plane]
    exact finite_values _ (g := fun y : Z ↦ (x + y,l)) (fun _ _ h ↦
      add_left_cancel (congrArg Prod.fst h)) F
  have h := pointwise hd hl (norm_nonneg F) hq
  have he (i : I) : x + shiftZ4 0 i = shiftZ4 x i := by
    ext k
    simp [shiftZ4]
  simpa only [f,fwdDiffZ4,he,add_zero,val_plane] using h

theorem diagonal_upper (hd : 1 ≤ d) (hx : infNormZ4 x + 8 * d + 1 < t) (l : Plane) :
    (d : ℝ) ^ 2 * ‖harmonic t (basis (x,l))‖ ≤ 8 := by
  let F := harmonic t (basis (x,l))
  have h := (local_bounds hd (harmonic_mem t (basis (x,l))) hx l).1
  rw [← basis_dot,← harmonic_norm_eq,abs_of_nonneg (sq_nonneg _)] at h
  by_cases he : ‖F‖ = 0
  · change _ * ‖F‖ ≤ _
    rw [he,mul_zero]
    norm_num
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))
  rw [mul_assoc,← sq]
  exact h

theorem kernel_upper (hd : 1 ≤ d) (hx : infNormZ4 x + 8 * d + 1 < t)
    {y : Z} (hy : infNormZ4 y + 8 * d + 1 < t) (l q : Plane) :
    (d : ℝ) ^ 4 * |harmonic t (basis (x,l)) (y,q)| ≤ 64 := by
  have h := (local_bounds hd (harmonic_mem t (basis (x,l))) hy q).1
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (d : ℝ)),diagonal_upper hd hx l]

end
end Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D
