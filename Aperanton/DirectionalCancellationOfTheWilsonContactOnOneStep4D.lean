/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WardExchangeWithTheStarCouplingVaried4D

/-!
# Directional cancellation at a common modified star coupling

Keep both normalizers. Sum the four signed determinants *before* comparing with
the positive kernels. Transfer to the action derivative with the signed cutoff
error, then use the actual step width. Charging the angle pointwise at the
lowest sigma would lose part of the available budget.

The determinant inequality is a sufficient physical input, left open here.
-/

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OccupiedWilsonStar4D Aperanton.OccupiedStrip4D Aperanton.WardExchange4D
open MeasureTheory Finset Set

namespace Aperanton.DirectionalWilsonContact4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "hχ" => continuous_charPlaq SU2Group su2FundRep

variable {n : ℕ} [NeZero n] {t l u : ℝ}

def shortLaw (n : ℕ) [NeZero n] (t : ℝ) (μ : Fin 4) : ℕ → ℝ :=
  occupied t ((0 : Site4D (boxHalf4D n)), μ)

def longLaw (n : ℕ) [NeZero n] (t : ℝ) (μ : Fin 4) : ℕ → ℝ :=
  occupied t ((0 : Site4D (boxFull4D n)), μ)

def det (k : ℕ) (p q : ℕ → ℝ) (z : ℝ) : ℝ :=
  poly k (contact p) z * poly k q z - poly k p z * poly k (contact q) z

def weight (k : ℕ) (p q : ℕ → ℝ) (z : ℝ) : ℝ :=
  z ^ 1 * poly k p z * poly k q z

/-- Signed allowance across directions at the same z. No assumption on any
individual determinant, no conditioning on independently chosen cuts. -/
def Joint (n : ℕ) [NeZero n] (t δ : ℝ) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1,
    (∑ μ : Fin 4, det (cutoff n) (shortLaw n t μ) (longLaw n t μ) z) ≤
      (t ^ 2 * (δ / (n : ℝ) ^ 4)) *
        ∑ μ : Fin 4, weight (cutoff n) (shortLaw n t μ) (longLaw n t μ) z

private theorem pos_weight {k : ℕ} {p q : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    {z : ℝ} (hz : 0 ≤ z) : 0 ≤ weight k p q z := by
  have hn (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) : 0 ≤ poly k r z :=
    sum_nonneg fun i _ ↦ mul_nonneg (hr i) (pow_nonneg hz i)
  exact mul_nonneg (mul_nonneg (pow_nonneg hz _) (hn p hp)) (hn q hq)

/-- The earlier per-link criterion implies the larger collective one. -/
theorem joint_of_local (hc : ∀ μ, LocalTest n t μ) : Joint n t 0.01875 := by
  intro z hz
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ (hc μ z hz).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      (sq_nonneg t)) (pos_weight (occupied_nn _ _) (occupied_nn _ _) hz.1)

private theorem bounded_mass {k : ℕ} {p q : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hmp : mass k p ≤ 1) (hmq : mass k q ≤ 1) : kernel k p q ≤ 1 / 2 := by
  have hi (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) : invMass k r ≤ mass k r := by
    refine sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hr j) ?_
    rw [div_le_iff₀ (by positivity)]
    simp
  linarith only [kernel_bound hp hq hmp hmq, hi p hp, hi q hq, hmp, hmq]

/-- In the early steps we can charge t/2 in place of 7/12. -/
theorem joint_rows {δ : ℝ} (hn : 4 ≤ n) (he : Even n) (ht : 0 < t) (hδ : 0 ≤ δ)
    (hc : Joint n t δ) :
    (∑ μ : Fin 4, row n t μ) ≤ 4 * (t * (δ / (n : ℝ) ^ 4) * min (t / 2) (7 / 12)) := by
  obtain ⟨hH, hF⟩ := both_sides hn he
  let D (μ : Fin 4) := det (cutoff n) (shortLaw n t μ) (longLaw n t μ)
  let W (μ : Fin 4) := weight (cutoff n) (shortLaw n t μ) (longLaw n t μ)
  have hd (μ : Fin 4) : Continuous (D μ) :=
    ((cont_poly _ _).mul (cont_poly _ _)).sub ((cont_poly _ _).mul (cont_poly _ _))
  have hw (μ : Fin 4) : Continuous (W μ) :=
    ((continuous_id'.pow 1).mul (cont_poly _ _)).mul (cont_poly _ _)
  let c := t ^ 2 * (δ / (n : ℝ) ^ 4)
  have hi : (∫ z in (0 : ℝ)..1, ∑ μ, D μ z) ≤ ∫ z in (0 : ℝ)..1, c * ∑ μ, W μ z :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_finsetSum _ (fun μ _ ↦ hd μ)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_finsetSum _ (fun μ _ ↦ hw μ))).intervalIntegrable _ _) hc
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := D) (fun μ _ ↦ (hd μ).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := W) (fun μ _ ↦ (hw μ).intervalIntegrable _ _),
    mul_sum] at hi
  have hr (μ : Fin 4) : row n t μ = ∫ z in (0 : ℝ)..1, D μ z :=
    contact_identity _ _ _
  simp_rw [hr]
  refine hi.trans ?_
  calc
    _ ≤ ∑ _μ : Fin 4, t * (δ / (n : ℝ) ^ 4) * min (t / 2) (7 / 12) := by
      refine sum_le_sum fun μ _ ↦ ?_
      have ha : kernel (cutoff n) (shortLaw n t μ) (longLaw n t μ) ≤ 1 / 2 :=
        bounded_mass (occupied_nn _ _) (occupied_nn _ _)
          (sub_nonneg.mp (mass_tail hH.large ht.le _ _).1)
          (sub_nonneg.mp (mass_tail hF.large ht.le _ _).1)
      have hb : t * kernel (cutoff n) (shortLaw n t μ) (longLaw n t μ) ≤ 7 / 12 :=
        wilson_kernel hH hF ht _ _ _
      have hm := le_min (show t * kernel (cutoff n) (shortLaw n t μ) (longLaw n t μ) ≤ t / 2 by
        linarith only [mul_le_mul_of_nonneg_left ha ht.le]) hb
      change t ^ 2 * (δ / (n : ℝ) ^ 4) * kernel (cutoff n) (shortLaw n t μ) (longLaw n t μ) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hm
        (by positivity : 0 ≤ t * (δ / (n : ℝ) ^ 4))]
    _ = _ := by simp

/-- The true action derivative costs 32 times the signed budget and an additive
60/n³. The latter is the simultaneous finite occupation cutoff. -/
theorem joint_slope {δ : ℝ} (hn : 4 ≤ n) (he : Even n) (ht : 0 < t)
    (hu : t ≤ 0.19 * Real.log n) (hδ : 0 ≤ δ) (hc : Joint n t δ) :
    defectSlope χ t n ≤ 32 * δ * min (t / 2) (7 / 12) + 60 / (n : ℝ) ^ 3 := by
  have hn2 : 2 ≤ n := by omega
  have hsum : (∑ μ : Fin 4, (row n t μ - whole n t μ)) ≥
      -(4 * (30 * t * (1 / (16 * (n : ℝ) ^ 7)))) := by
    refine (abs_le.mp ?_).1
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _μ : Fin 4, 30 * t * (1 / (16 * (n : ℝ) ^ 7)) := by
        refine sum_le_sum fun μ _ ↦ ?_
        have h := signed_loss (half_sides hn2) (full_sides hn2) ht.le
          ((0 : Site4D (boxHalf4D n)), μ) ((0 : Site4D (boxFull4D n)), μ) (cutoff n)
        rw [mul_div_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_left (cutoff_cost hn2 hu) (by positivity))
      _ = _ := by simp
  rw [sum_sub_distrib] at hsum
  have hr := joint_rows hn he ht hδ hc
  have hp : 0 < (n : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ ht
  rw [← whole_count hn2 t]
  refine (mul_le_mul_of_nonneg_left (show (∑ μ : Fin 4, whole n t μ) ≤
      4 * (t * (δ / (n : ℝ) ^ 4) * min (t / 2) (7 / 12)) +
      4 * (30 * t * (1 / (16 * (n : ℝ) ^ 7))) by linarith only [hr, hsum])
        (by positivity : 0 ≤ 8 * (n : ℝ) ^ 4)).trans ?_
  apply le_of_eq
  field_simp
  ring

/-- A variable contact budget, allowing substantially more at the early rungs.
The numerical reserve includes every finite-cutoff error. -/
theorem step_exchange (h : Strip n l u) (he : Even n) (hw : u - l ≤ 0.157)
    (hl : A n l = 0.035)
    (hc : ∀ t ∈ Icc l u, ∃ δ : ℝ, 0 ≤ δ ∧ δ * min (t / 2) (7 / 12) ≤ 7 / 640 ∧
      Joint n t δ) :
    balance n l u ≤ 0.0099975 := by
  apply below_nine_percent_passes h
  rcases h.order.eq_or_lt with e | hlt
  · rw [← e, hl]
    norm_num
  have hd (x : ℝ) (hx : x ∈ Icc l u) : HasDerivAt (A n) (defectSlope χ x n) x :=
    hasDerivAt_swapDefect4D hχ (by linarith only [h.left, hx.1]) (NeZero.pos n)
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope (A n) (fun v ↦ defectSlope χ v n) hlt
    (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ hd v (Ioo_subset_Icc_self hv))
  obtain ⟨δ, hδ, hb, hj⟩ := hc x (Ioo_subset_Icc_self hx)
  have hn : 4 ≤ n := by have := h.size; omega
  have hp : 0 < x := by linarith only [h.left, hx.1]
  have hs := joint_slope hn he hp (hx.2.le.trans h.right) hδ hj
  have hsize : (1000 : ℝ) ≤ n := by exact_mod_cast (show 1000 ≤ n by have := h.size; omega)
  have herr : 60 / (n : ℝ) ^ 3 ≤ 0.000001 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hsize 3]
  have hv : defectSlope χ x n ≤ 0.350001 := by linarith only [hs, hb, herr]
  rw [heq, div_le_iff₀ (sub_pos.mpr hlt)] at hv
  linarith only [hv, hw, hl]

theorem constant_exchange (h : Strip n l u) (he : Even n) (hw : u - l ≤ 0.157)
    (hl : A n l = 0.035) (hc : ∀ t ∈ Icc l u, Joint n t 0.01875) :
    balance n l u ≤ 0.0099975 :=
  step_exchange h he hw hl fun t ht ↦ ⟨0.01875, by norm_num, by
    linarith only [min_le_right (t / 2) (7 / 12)], hc t ht⟩

end

end Aperanton.DirectionalWilsonContact4D
