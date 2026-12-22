/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D

/-!
# Exact contact of two discrete harmonic averages

Uniqueness of the finite Dirichlet solution makes every coordinate carry
one quarter of the integrated Laplacian of the inner shell. When the
outer radius is at least four times the inner one the two supports do
not overlap, even after the inner translation. The two directions of a
plaquette therefore contribute exactly half the squared norm of the inner
weight. Retain a quantitative remainder for a local Poisson equation.
-/

namespace Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D

open Aperanton.WeitzenbockLatticeGreenTent4D

open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells

open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (lap_translate weighted_square)

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4

/-! ## Symmetries of the finite Dirichlet kernel -/

def perm (σ : Equiv.Perm (Fin 4)) (x : Z) : Z := fun i ↦ x (σ.symm i)

theorem perm_symm (σ : Equiv.Perm (Fin 4)) (x : Z) : perm σ.symm (perm σ x) = x := by
  funext i
  simp [perm]

theorem perm_zero (σ : Equiv.Perm (Fin 4)) : perm σ 0 = 0 := rfl

theorem perm_eq_zero (σ : Equiv.Perm (Fin 4)) (x : Z) : perm σ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ h ▸ perm_zero σ⟩
  rw [← perm_symm σ x,h,perm_zero]

theorem perm_add (σ : Equiv.Perm (Fin 4)) (x y : Z) :
    perm σ (x + y) = perm σ x + perm σ y := rfl

theorem perm_shift (σ : Equiv.Perm (Fin 4)) (x : Z) (i : Fin 4) :
    perm σ (shiftZ4 x i) = shiftZ4 (perm σ x) (σ i) := by
  funext k
  simp only [shiftZ4,perm,Equiv.symm_apply_eq]

theorem perm_unshift (σ : Equiv.Perm (Fin 4)) (x : Z) (i : Fin 4) :
    perm σ (unshiftZ4 x i) = unshiftZ4 (perm σ x) (σ i) := by
  funext k
  simp only [unshiftZ4,perm,Equiv.symm_apply_eq]

theorem rho_perm (σ : Equiv.Perm (Fin 4)) (x : Z) : rho (perm σ x) = rho x :=
  Equiv.sum_comp σ.symm (fun i ↦ (x i : ℝ) ^ 2)

theorem box_perm (σ : Equiv.Perm (Fin 4)) (x : Z) (r : ℕ) :
    perm σ x ∈ boxZ4 r ↔ x ∈ boxZ4 r := by
  simp only [mem_boxZ4_iff,infNormZ4,Finset.sup_le_iff,Finset.mem_univ,forall_const,perm]
  exact (σ.symm.surjective.forall (p := fun i ↦ (x i).natAbs ≤ r)).symm

theorem sum_perm (σ : Equiv.Perm (Fin 4)) (r : ℕ) (f : Z → ℝ) :
    (∑ x ∈ boxZ4 r, f (perm σ x)) = ∑ x ∈ boxZ4 r, f x := by
  refine Finset.sum_bij (fun x _ ↦ perm σ x) (fun x h ↦ (box_perm σ x r).mpr h)
    (fun x _ y _ h ↦ ?_) (fun y h ↦ ?_) (fun _ _ ↦ rfl)
  · simpa only [perm_symm] using congrArg (perm σ.symm) h
  exact ⟨perm σ.symm y,(box_perm σ.symm y r).mpr h,by simpa using perm_symm σ.symm y⟩

theorem lap_perm (σ : Equiv.Perm (Fin 4)) (f : Z → ℝ) (x : Z) :
    lapZ4 (fun y ↦ f (perm σ y)) x = lapZ4 f (perm σ x) := by
  simp only [lapZ4_eq_sum_secondDiff,perm_shift,perm_unshift]
  exact Equiv.sum_comp σ (fun i ↦ f (shiftZ4 (perm σ x) i) +
    f (unshiftZ4 (perm σ x) i) - 2 * f (perm σ x))

theorem green_unique {D : Finset Z} {f g : Z → ℝ} (hf : IsGreen D f) (hg : IsGreen D g) :
    f = g := by
  have hle {u v : Z → ℝ} (hu : IsGreen D u) (hv : IsGreen D v) (x : Z) : u x ≤ v x := by
    by_cases hx : x ∈ D
    · have hb : boundary D (fun y ↦ u y - v y) := by
        intro y _ i
        constructor <;> intro h <;> simp [hu.1 _ h,hv.1 _ h]
      have hl (y) (hy : y ∈ D) : 0 ≤ lapZ4 (fun w ↦ u w - v w) y := by
        rw [lap_sub]
        linarith only [hu.2 y hy,hv.2 y hy]
      exact sub_nonpos.mp (maximum_principle _ _ hb hl x hx)
    rw [hu.1 _ hx,hv.1 _ hx]
  exact funext fun x ↦ le_antisymm (hle hf hg x) (hle hg hf x)

theorem green_perm (σ : Equiv.Perm (Fin 4)) (r : ℕ) (x : Z) :
    green r (perm σ x) = green r x := by
  have hm (y : Z) : perm σ y ∈ disc r ↔ y ∈ disc r := by
    rw [mem_disc,rho_perm,mem_disc]
  have h : IsGreen (disc r) (fun y ↦ green r (perm σ y)) := by
    refine ⟨fun y hy ↦ (green_spec r).1 _ (mt (hm y).mp hy),fun y hy ↦ ?_⟩
    rw [lap_perm,(green_spec r).2 _ ((hm y).mpr hy)]
    simp only [perm_eq_zero]
  exact congrFun (green_unique h (green_spec r)) x

theorem weights_perm (σ : Equiv.Perm (Fin 4)) (r : ℕ) (x : Z) :
    weights r (perm σ x) = weights r x := by
  have he (i : ℕ) : lapZ4 (green i) (perm σ x) = lapZ4 (green i) x := by
    rw [← lap_perm]
    simp_rw [green_perm]
  simp only [weights,blend,exitMass,he,perm_eq_zero]

theorem kernel_perm (σ : Equiv.Perm (Fin 4)) (r : ℕ) (x : Z) :
    kernel r (perm σ x) = kernel r x := by
  simp only [kernel,blend,green_perm]

/-! ## The directional contribution is exactly one fourth of the trace -/

def axisLap (i : Fin 4) (f : Z → ℝ) (x : Z) :=
  f (shiftZ4 x i) + f (unshiftZ4 x i) - 2 * f x

def axisCharge (d R : ℕ) (i : Fin 4) :=
  ∑ x ∈ boxZ4 (2 * d), weights d x *
    ∑ y ∈ boxZ4 (2 * R), kernel R y * (-axisLap i (weights d) (x+y))

def overlap (d R : ℕ) :=
  ∑ x ∈ boxZ4 (2 * d), weights d x *
    ∑ y ∈ boxZ4 (2 * R), weights R y * weights d (x+y)

def normSq (d : ℕ) := ∑ x ∈ boxZ4 (2 * d), weights d x ^ 2

theorem axis_covariant (σ : Equiv.Perm (Fin 4)) (x : Z) (i : Fin 4) (d : ℕ) :
    axisLap (σ i) (weights d) (perm σ x) = axisLap i (weights d) x := by
  simp only [axisLap,← perm_shift,← perm_unshift,weights_perm]

theorem axis_equal (d R : ℕ) (i k : Fin 4) : axisCharge d R i = axisCharge d R k := by
  let σ := Equiv.swap i k
  have hk : k = σ i := (Equiv.swap_apply_left i k).symm
  unfold axisCharge
  conv_rhs => rw [hk,← sum_perm σ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  conv_rhs => rw [weights_perm,← sum_perm σ]
  simp only [kernel_perm,← perm_add,axis_covariant]

theorem charge_sum {R : ℕ} (hR : 1 ≤ R) (d : ℕ) :
    ∑ i : Fin 4, axisCharge d R i = normSq d - overlap d R := by
  unfold axisCharge normSq overlap
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have ht (y : Z) : (∑ i, kernel R y * (-axisLap i (weights d) (x+y))) =
      -(kernel R y * lapZ4 (fun t ↦ weights d (x+t)) y) := by
    rw [← Finset.mul_sum,Finset.sum_neg_distrib,mul_neg,lap_translate,lapZ4_eq_sum_secondDiff]
    rfl
  rw [Finset.sum_congr rfl (fun y _ ↦ ht y),Finset.sum_neg_distrib]
  have h := representation hR (fun t ↦ weights d (x+t))
  rw [add_zero] at h
  linear_combination -(weights d x) * h

theorem charge_formula {R : ℕ} (hR : 1 ≤ R) (d : ℕ) (i : Fin 4) :
    axisCharge d R i = (normSq d - overlap d R) / 4 := by
  have h := charge_sum hR d
  rw [Finset.sum_congr rfl (fun k _ ↦ axis_equal d R k i),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  linarith only [h]

def planeSource (l k : Fin 4) (f : Z → ℝ) (x : Z) :=
  -(axisLap l f x + axisLap k f x)

theorem plane_formula {R : ℕ} (hR : 1 ≤ R) (d : ℕ) (l k : Fin 4) :
    (∑ x ∈ boxZ4 (2 * d), weights d x *
      ∑ y ∈ boxZ4 (2 * R), kernel R y * planeSource l k (weights d) (x+y)) =
      (normSq d - overlap d R) / 2 := by
  have he (x : Z) : planeSource l k (weights d) x =
      -axisLap l (weights d) x + -axisLap k (weights d) x := by
    unfold planeSource
    ring
  simp only [he,mul_add,Finset.sum_add_distrib]
  change axisCharge d R l + axisCharge d R k = _
  rw [charge_formula hR,charge_formula hR]
  ring

/-! ## Separation and size of the exact contact -/

theorem overlap_nonneg {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) : 0 ≤ overlap d R :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (weights_nonneg hd x)
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (weights_nonneg hR y) (weights_nonneg hd _))

theorem rho_sub (x y : Z) : rho y ≤ 2 * (rho x + rho (x+y)) := by
  unfold rho
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.add_apply,Int.cast_add]
  linarith only [sq_nonneg (2 * (x i : ℝ) + y i)]

theorem separated {d R : ℕ} (hd : 1 ≤ d) (h : 4 * d ≤ R) : overlap d R = 0 := by
  have hR : 1 ≤ R := by omega
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : weights d x = 0
  · rw [hx,zero_mul]
  refine mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : weights R y = 0
  · rw [hy,zero_mul]
  refine mul_eq_zero_of_right _ ?_
  by_contra ht
  have hh : (4 * (d : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2
  linarith only [hh,(weights_layer hd hx).2,(weights_layer hd ht).2,
    (weights_layer hR hy).1,rho_sub x y]

theorem plane_separated {d R : ℕ} (hd : 1 ≤ d) (h : 4 * d ≤ R) (l k : Fin 4) :
    (∑ x ∈ boxZ4 (2 * d), weights d x *
      ∑ y ∈ boxZ4 (2 * R), kernel R y * planeSource l k (weights d) (x+y)) =
      normSq d / 2 := by
  rw [plane_formula (by omega : 1 ≤ R),separated hd h,sub_zero]

theorem box_count (d : ℕ) : (boxZ4 d).card = (2 * d + 1) ^ 4 := by
  rw [boxZ4,Fintype.card_piFinset]
  have ht : (Finset.Icc (-(d : ℤ)) (d : ℤ)).card = 2 * d + 1 := by
    rw [Int.card_Icc]
    omega
  simp [ht]

theorem normSq_bounds {d : ℕ} (hd : 1 ≤ d) :
    1 / (4 * (d : ℝ) + 1) ^ 4 ≤ normSq d ∧ normSq d ≤ 64 / (d : ℝ) ^ 4 := by
  refine ⟨?_,weights_square hd⟩
  have h := Finset.sum_mul_sq_le_sq_mul_sq (boxZ4 (2*d)) (fun _ ↦ (1:ℝ)) (weights d)
  simp only [one_mul,one_pow,weights_sum hd,Finset.sum_const,nsmul_eq_mul,mul_one,box_count] at h
  push_cast at h
  rw [div_le_iff₀ (by positivity : 0 < (4 * (d : ℝ) + 1) ^ 4),mul_comm]
  unfold normSq
  convert h using 1
  ring

/-! ## Quantitative identity for a local Poisson equation -/

def inner (d : ℕ) (f : Z → ℝ) := ∑ x ∈ boxZ4 (2 * d), weights d x * f x

def distant (d R : ℕ) (f : Z → ℝ) :=
  ∑ x ∈ boxZ4 (2 * d), weights d x * ∑ y ∈ boxZ4 (2 * R), weights R y * f (x + y)

def integrateKernel (d R : ℕ) (f : Z → ℝ) :=
  ∑ x ∈ boxZ4 (2 * d), weights d x * ∑ y ∈ boxZ4 (2 * R), kernel R y * f (x + y)

theorem source_formula {R : ℕ} (hR : 1 ≤ R) (d : ℕ) (f : Z → ℝ) :
    inner d f - distant d R f = integrateKernel d R (fun t ↦ -lapZ4 f t) := by
  rw [inner,distant,integrateKernel,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hh := representation hR (fun t ↦ f (x + t))
  simp only [add_zero,lap_translate] at hh
  rw [← mul_sub,hh,sub_right_comm,sub_self,zero_sub]
  simp only [mul_neg,Finset.sum_neg_distrib]

theorem kernel_sub (d R : ℕ) (f h : Z → ℝ) (c : ℝ) :
    integrateKernel d R (fun x ↦ f x - c * h x) =
      integrateKernel d R f - c * integrateKernel d R h := by
  rw [integrateKernel,integrateKernel,integrateKernel,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_left_comm c,← mul_sub]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem inner_bound {d : ℕ} (hd : 1 ≤ d) {f : Z → ℝ} {a : ℝ}
    (hf : ∀ x ∈ boxZ4 (2 * d), f x ^ 2 ≤ a) : inner d f ^ 2 ≤ a := by
  have h := weighted_square (boxZ4 (2 * d)) (weights d) f (fun x _ ↦ weights_nonneg hd x)
  rw [weights_sum hd,one_mul] at h
  refine h.trans ((Finset.sum_le_sum (fun x hx ↦
    mul_le_mul_of_nonneg_left (hf x hx) (weights_nonneg hd x))).trans_eq ?_)
  rw [← Finset.sum_mul,weights_sum hd,one_mul]

theorem kernel_bound {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) {f : Z → ℝ} {a : ℝ}
    (hf : ∀ x ∈ boxZ4 (2 * d), ∀ y ∈ boxZ4 (2 * R), f (x + y) ^ 2 ≤ a) :
    integrateKernel d R f ^ 2 ≤ ((R : ℝ) ^ 2 / 2) ^ 2 * a := by
  apply inner_bound hd (f := fun x ↦ ∑ y ∈ boxZ4 (2 * R), kernel R y * f (x + y))
  intro x hx
  have hz : (0 : Z) ∈ boxZ4 (2 * R) := by rw [mem_boxZ4_iff]; simp [infNormZ4]
  have ha : 0 ≤ a := (sq_nonneg _).trans (hf x hx _ hz)
  have hu := weighted_square (boxZ4 (2 * R)) (kernel R) (fun y ↦ f (x + y))
    (fun y _ ↦ kernel_nonneg R y)
  let s := ∑ y ∈ boxZ4 (2 * R), kernel R y
  have hs : 0 ≤ s := Finset.sum_nonneg fun y _ ↦ kernel_nonneg R y
  have hv := Finset.sum_le_sum (s := boxZ4 (2 * R)) (fun y hy ↦
    mul_le_mul_of_nonneg_left (hf x hx y hy) (kernel_nonneg R y))
  rw [← Finset.sum_mul] at hv
  refine (hu.trans (mul_le_mul_of_nonneg_left hv hs)).trans ?_
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs (kernel_sum hR) _) ha

theorem mean_value {d R : ℕ} (hd : 1 ≤ d) (h : 4 * d ≤ R)
    {f : Z → ℝ} {c a : ℝ} {l k : Fin 4}
    (hf : ∀ x ∈ boxZ4 (2 * d), ∀ y ∈ boxZ4 (2 * R),
      (-lapZ4 f (x + y) - c * planeSource l k (weights d) (x + y)) ^ 2 ≤ a) :
    (inner d f - distant d R f - c * (normSq d / 2)) ^ 2 ≤
      ((R : ℝ) ^ 2 / 2) ^ 2 * a := by
  have hR : 1 ≤ R := by omega
  have ht := kernel_bound hd hR
    (f := fun t ↦ -lapZ4 f t - c * planeSource l k (weights d) t) hf
  have hu : integrateKernel d R (planeSource l k (weights d)) = normSq d / 2 :=
    plane_separated hd h l k
  rw [kernel_sub d R (fun t ↦ -lapZ4 f t) (planeSource l k (weights d)),hu,
    ← source_formula hR] at ht
  exact ht

end
end Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D
