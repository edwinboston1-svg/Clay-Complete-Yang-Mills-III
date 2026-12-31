/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D

/-!
# Temporal degree moments of the Wilson transfer trace

A diagonal insertion reads the sum of the degrees of the time-like plaquettes of one layer.
At any cutoff, the joint descending factorials are bounded by the corresponding powers of
the one-plaquette bound. The spatial weights remain in the integral. Multiplication by the
total degree raises one of the factorial indices or leaves it unchanged, which yields bounds
for ordinary moments and the upper tail without an independence assumption on the modes.
-/

namespace Aperanton.WilsonEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WilsonSlabCluster4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
open Aperanton.CentreFluxSectorTrace4D (gramSlice_posSemidef)

/-- Total degree of the time-like plaquettes on one layer. -/
def totalDegree {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    (Γ : SliceMode Ms d K) : ℝ :=
  ∑ e : Link3D Ms, ((Γ e).deg.val : ℝ)

/-- Sum of all the one-link number operators on the slice. -/
def temporalEnergy (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (d K : ℕ)
    [DecidableEq (SliceMode Ms d K)] : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  diagonal totalDegree

theorem totalDegree_nonneg {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    (Γ : SliceMode Ms d K) : 0 ≤ totalDegree Γ :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

section Factorials

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]

private def factorialWeight (x k : E → ℕ) : ℝ :=
  ∏ e, ((x e).descFactorial (k e) : ℝ)

private theorem weight_raise (x k : E → ℕ) (e : E) :
    factorialWeight x k * x e =
      factorialWeight x (k + Pi.single e 1) + (k e : ℝ) * factorialWeight x k := by
  have he : e ∈ (Finset.univ : Finset E) := Finset.mem_univ _
  have hh : (∏ i ∈ Finset.univ.erase e,
      ((x i).descFactorial ((k + Pi.single e 1 : E → ℕ) i) : ℝ)) =
      ∏ i ∈ Finset.univ.erase e, ((x i).descFactorial (k i) : ℝ) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  have hx : ((x e).descFactorial (k e) : ℝ) * x e =
      ((x e).descFactorial (k e + 1) : ℝ) +
        (k e : ℝ) * ((x e).descFactorial (k e) : ℝ) := by
    exact_mod_cast Nat.descFactorial_mul_self (x e) (k e)
  have heq (j : E → ℕ) : factorialWeight x j =
      ((x e).descFactorial (j e) : ℝ) *
        ∏ i ∈ Finset.univ.erase e, ((x i).descFactorial (j i) : ℝ) :=
    (Finset.mul_prod_erase _ _ he).symm
  rw [heq k, heq _, hh, Pi.add_apply, Pi.single_eq_same, mul_right_comm, hx]
  ring

private theorem weight_step (x k : E → ℕ) :
    (∑ e, (x e : ℝ)) * factorialWeight x k =
      (∑ e, factorialWeight x (k + Pi.single e 1)) +
        ((∑ e, k e : ℕ) : ℝ) * factorialWeight x k := by
  rw [mul_comm, Finset.mul_sum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ weight_raise x k e

omit [DecidableEq E] in
private theorem moments (x : I → E → ℕ) (w : I → ℝ) {c Z B : ℝ} (hc : 0 ≤ c)
    (hZ : 0 ≤ Z) (hB : 0 ≤ B)
    (h : ∀ k : E → ℕ, (∑ i, w i * factorialWeight (x i) k) ≤ c ^ (∑ e, k e) * Z)
    (p : ℕ) (k : E → ℕ) (hsize : c * Fintype.card E + (∑ e, k e : ℕ) + p ≤ B) :
    (∑ i, w i * (∑ e, (x i e : ℝ)) ^ p * factorialWeight (x i) k) ≤
      B ^ p * c ^ (∑ e, k e) * Z := by
  classical
  induction p generalizing k with
  | zero => simpa only [pow_zero, mul_one, one_mul] using h k
  | succ p ih =>
    let v : I → ℝ := fun i ↦ w i * (∑ e, (x i e : ℝ)) ^ p
    let r : ℕ := ∑ e, k e
    have hr (e : E) : (∑ i, (k + Pi.single e 1 : E → ℕ) i) = r + 1 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (f := Pi.single e (1 : ℕ))]
      · rw [Pi.single_eq_same]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi]
    rw [Nat.cast_succ] at hsize
    have hstep (i : I) :
        w i * (∑ e, (x i e : ℝ)) ^ (p + 1) * factorialWeight (x i) k =
          (∑ e, v i * factorialWeight (x i) (k + Pi.single e 1)) +
            (r : ℝ) * (v i * factorialWeight (x i) k) := by
      rw [pow_succ, ← mul_assoc, mul_assoc, weight_step, mul_add, Finset.mul_sum]
      change _ + v i * ((r : ℝ) * _) = _
      rw [mul_left_comm (v i) (r : ℝ)]
    have hm (e : E) : (∑ i, v i * factorialWeight (x i) (k + Pi.single e 1)) ≤
        B ^ p * c ^ (r + 1) * Z := by
      have hh := ih (k + Pi.single e 1) (by rw [hr, Nat.cast_add, Nat.cast_one]; unfold r; linarith)
      rw [hr] at hh
      exact hh
    have hle : c * Fintype.card E + (r : ℝ) ≤ B := by unfold r; linarith
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
    refine (add_le_add (Finset.sum_le_sum (fun e _ ↦ hm e))
      (mul_le_mul_of_nonneg_left (ih k (by linarith)) (Nat.cast_nonneg r))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ, pow_succ]
    change _ + _ * (B ^ p * c ^ r * Z) ≤ _ * c ^ r * Z
    convert mul_le_mul_of_nonneg_right hle
      (show 0 ≤ B ^ p * c ^ r * Z by positivity) using 1 <;> ring

end Factorials

section Wilson

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- Summing the actual time-like one-step insertions gives the transfer matrix times the
degree operator, in this order. -/
theorem sum_stepMat_inl_eq {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)] :
    (∑ e : Link3D Ms, stepMat G Ms R β K (oneStep (Sum.inl e))) =
      gramSlice G Ms R β * temporalEnergy Ms d K := by
  ext Γ Λ
  rw [Matrix.sum_apply, temporalEnergy, Matrix.mul_diagonal, totalDegree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [stepMat_oneStep_inl, Matrix.mul_diagonal, layerW,
    Finset.prod_eq_single_of_mem e (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Nat.descFactorial_one]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, Nat.descFactorial_zero, Nat.cast_one]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
private theorem joint_bound {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (K : ℕ) {n : ℕ} [NeZero n]
    (m : ZMod n → Link3D Ms → ℕ) (U : Link4D (cons4 n Ms) → G) :
    polyBoltzmannW G R β K (fun t e j ↦ (j.descFactorial (m t e) : ℝ)) U ≤
      (β * (2 * (d : ℝ) + 1)) ^ (∑ te : ZMod n × Link3D Ms, m te.1 te.2) *
        polyBoltzmann4D G R β K U := by
  rw [← polyBoltzmannW_one]
  unfold polyBoltzmannW
  simp only [wPolyW_one_apply]
  rw [← mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (wPoly_bounds G R hβ K _).1)
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  exact prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ abs_nonneg _)
    (fun _ _ ↦ abs_wPolyW_descFactorial_le G R hβ K _ _)

/-- All joint factorial moments at one time are bounded uniformly in the truncation. -/
theorem trace_joint_factorial_le {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (n : ℕ) [NeZero n] (k : Link3D Ms → ℕ) :
    ((gramSlice G Ms R β (K := K)) ^ n *
      diagonal (layerW (fun e j ↦ (j.descFactorial (k e) : ℝ)))).trace ≤
      (β * (2 * (d : ℝ) + 1)) ^ (∑ e, k e) *
        ((gramSlice G Ms R β (K := K)) ^ n).trace := by
  let st : Step Ms := (0, k)
  let m : ZMod n → Link3D Ms → ℕ := fun t ↦ if t = 0 then k else 0
  have hk : ∑ te : ZMod n × Link3D Ms, m te.1 te.2 = ∑ e, k e := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [m]
    · intro t _ ht
      simp [m, ht]
  have hget (t : ZMod n) : (stepAt n 0 st).getD t.val 0 = (0, m t) := by
    by_cases ht : t = 0
    · subst t
      rw [ZMod.val_zero, getD_stepAt_self]
      simp [m, st]
    · rw [getD_stepAt_of_ne n 0 st (show t.val ≠ 0 by simpa using ht)]
      simp only [m, ite_eq_right ht]
      rfl
  have he := integral_word_trace G R hβ n Ms (K := K)
    (stepAt_length n 0 (NeZero.pos n) st)
  rw [stepAt_prod, pow_zero, Matrix.one_mul, Nat.sub_zero, stepMat] at he
  simp only [hget, stepSlice_zero, Finset.prod_const_one, mul_one, st, insGram_one] at he
  rw [trace_mul_mul_pow_pred _ _ (NeZero.pos n), Matrix.trace_mul_comm] at he
  rw [← he, ← polyPartition4D_eq_trace_pow' G R hβ n Ms, polyPartition4D, ← integral_const_mul]
  refine integral_mono
    ((continuous_polyBoltzmannW G R β K _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((continuous_polyBoltzmann4D G R β K).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun U ↦ ?_
  exact (joint_bound G R hβ K m U).trans_eq (by rw [hk])

/-- Every order, every time length and every truncation. The coefficient depends on the
number of spatial links, with no factor for the length of the time circle. -/
theorem trace_temporalEnergy_pow_le {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (n : ℕ) [NeZero n] (p : ℕ) :
    ((gramSlice G Ms R β (K := K)) ^ n * temporalEnergy Ms d K ^ p).trace ≤
      (β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D Ms) : ℝ) + (p : ℝ)) ^ p *
        ((gramSlice G Ms R β (K := K)) ^ n).trace := by
  let x : SliceMode Ms d K → Link3D Ms → ℕ := fun Γ e ↦ (Γ e).deg.val
  let T := gramSlice G Ms R β (K := K)
  let w : SliceMode Ms d K → ℝ := fun Γ ↦ (T ^ n) Γ Γ
  let c := β * (2 * (d : ℝ) + 1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hz : 0 ≤ (T ^ n).trace := (trace_gramSlice_pow_pos G R hβ Ms (NeZero.pos n)).le
  have hf (k : Link3D Ms → ℕ) :
      (∑ Γ, w Γ * factorialWeight (x Γ) k) ≤ c ^ (∑ e, k e) * (T ^ n).trace := by
    have h := trace_joint_factorial_le G R hβ Ms (K := K) n k
    rw [trace_one_diag] at h
    exact h
  have hm := moments x w hc hz
    (show 0 ≤ c * Fintype.card (Link3D Ms) + (p : ℝ) by positivity) hf p 0 (by simp)
  have he (Γ : SliceMode Ms d K) : factorialWeight (x Γ) 0 = 1 := by
    simp [factorialWeight]
  simp only [he, mul_one, Pi.zero_apply, Finset.sum_const_zero, pow_zero] at hm
  rw [temporalEnergy, Matrix.diagonal_pow, trace_one_diag]
  exact hm

end Wilson

end

end Aperanton.WilsonEnergy
