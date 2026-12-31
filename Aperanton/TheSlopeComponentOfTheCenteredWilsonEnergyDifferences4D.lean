/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConnectedSignedPairEstimateInTheWilsonHessian4D

/-!
# The slope component of the two centered energy variances

Write p for the short-circle probabilities, r for their purity and
q = p²/r for the long-circle probabilities. The difference of the two
energy means determines the coefficient of a correction proportional
to p. The variance after this correction measures the residual spread.
The estimates use the third moment of p and cancellation between both
variances. No bound on the energies or the number of levels enters.
-/

namespace Aperanton.WilsonSlopeProjection

set_option autoImplicit false
noncomputable section
open Finset

variable {I : Type*} [Fintype I]

/-- Variance of a list of energies under a probability vector. -/
def energyVar (p e : I → ℝ) : ℝ :=
  ∑ i, p i * e i ^ 2 - (∑ i, p i * e i) ^ 2

private theorem two_entries {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) {i j : I} (h : i ≠ j) :
    p i + p j ≤ ∑ k, p k := by
  classical
  exact (show p i + p j = ∑ k ∈ ({i, j} : Finset I), p k by simp [h]).le.trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ hp k)

private theorem joint_off {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {r : ℝ} (hr : ∑ i, p i ^ 2 = r) {i j : I} (hne : i ≠ j) :
    2 * p i * p j ≤ 1 - r := by
  have hu (k : I) : p k ≤ 1 := (single_le_sum (fun i _ ↦ hp i) (mem_univ k)).trans_eq h1
  have hv := two_entries (p := fun k ↦ p k - p k ^ 2)
    (fun k ↦ by nlinarith [hp k, hu k]) hne
  rw [sum_sub_distrib, h1, hr] at hv
  have h := (two_entries hp hne).trans_eq h1
  nlinarith only [hv, mul_nonneg (add_nonneg (hp i) (hp j)) (sub_nonneg.mpr h)]

/-- Bounds on the third moment from a diagonal square and the probability
of three distinct independent draws. -/
theorem third {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {r : ℝ} (hr : ∑ i, p i ^ 2 = r) :
    (1 - r) * (2 * r - 1) ≤ 2 * ((∑ i, p i ^ 3) - r ^ 2) ∧
    2 * ((∑ i, p i ^ 3) - r ^ 2) ≤ (1 - r) * r := by
  classical
  have l (i : I) : 0 ≤ p i * (1 - r) - 2 * p i ^ 2 + 2 * p i ^ 3 := by
    have u := sum_nonneg (s := univ) (f := fun j ↦
      p i * (1 - p i) * p j - p i * p j ^ 2 -
        (if j = i then p i ^ 2 - 2 * p i ^ 3 else 0)) (by
          intro j _
          by_cases h : j = i
          · subst j
            rw [ite_eq_left rfl]
            exact le_of_eq (by ring)
          rw [ite_eq_right h]
          have hle := (two_entries hp (Ne.symm h)).trans_eq h1
          linarith only [mul_nonneg (mul_nonneg (hp i) (hp j)) (sub_nonneg.mpr hle)])
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, hr,
      sum_ite_eq' _ _ _, ite_eq_left (mem_univ _)] at u
    linarith only [u]
  have u (i : I) : 0 ≤ (1 + r) * p i ^ 2 - 2 * p i ^ 3 := by
    have he := (single_le_sum (fun k _ ↦ sq_nonneg (p k)) (mem_univ i)).trans_eq hr
    have h : 0 ≤ 1 + r - 2 * p i := by nlinarith [sq_nonneg (1 - p i)]
    linarith only [mul_nonneg h (sq_nonneg (p i))]
  have hlo := sum_nonneg (s := univ) fun i _ ↦ l i
  have hup := sum_nonneg (s := univ) fun i _ ↦ u i
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum, h1, hr] at hlo
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hr] at hup
  constructor <;> linarith

theorem differences {p : I → ℝ} (h1 : ∑ i, p i = 1) (e : I → ℝ) :
    (∑ i, ∑ j, p i * p j * (e i - e j) ^ 2) = 2 * energyVar p e := by
  have hh (i j : I) : p i * p j * (e i - e j) ^ 2 =
      p i * e i ^ 2 * p j + p i * (p j * e j ^ 2) - 2 * (p i * e i) * (p j * e j) := by
    ring
  simp_rw [hh, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, h1]
  unfold energyVar
  rw [← mul_sum]
  ring

theorem variance_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (e : I → ℝ) :
    0 ≤ energyVar p e := by
  have h := sum_nonneg (s := univ) fun i _ ↦ sum_nonneg (s := univ) fun j _ ↦
    mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg (e i - e j))
  rw [differences h1] at h
  linarith

/-- Doubling the circle suppresses every off-diagonal pair of probabilities. -/
theorem contraction {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {r : ℝ} (hr : ∑ i, p i ^ 2 = r) (hq : ∀ i, q i * r = p i ^ 2)
    (h2 : ∑ i, q i = 1) (e : I → ℝ) :
    2 * r ^ 2 * energyVar q e ≤ (1 - r) * energyVar p e := by
  have h : 2 * r ^ 2 * (∑ i, ∑ j, q i * q j * (e i - e j) ^ 2) ≤
      (1 - r) * (∑ i, ∑ j, p i * p j * (e i - e j) ^ 2) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    by_cases he : i = j
    · simp [he]
    have h := mul_le_mul_of_nonneg_right (joint_off hp h1 hr he)
      (mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg (e i - e j)))
    convert h using 1
    calc
      _ = 2 * (q i * r) * (q j * r) * (e i - e j) ^ 2 := by ring
      _ = _ := by rw [hq,hq]; ring
  rw [differences h1, differences h2] at h
  linarith only [h]

private theorem change {p q : I → ℝ} {r : ℝ} (hr : ∑ i, p i ^ 2 = r)
    (hq : ∀ i, q i * r = p i ^ 2) (e : I → ℝ) (c : ℝ) :
    energyVar p (fun i ↦ e i + c * p i) =
      energyVar p e - 2 * c * r * ((∑ i, p i * e i) - ∑ i, q i * e i) +
        c ^ 2 * ((∑ i, p i ^ 3) - r ^ 2) := by
  have h (i : I) : p i * (e i + c * p i) ^ 2 =
      p i * e i ^ 2 + 2 * c * r * (q i * e i) + c ^ 2 * p i ^ 3 := by
    rw [show 2 * c * r * (q i * e i) = 2 * c * (q i * r) * e i by ring,hq]
    ring
  have g (i : I) : p i * (e i + c * p i) = p i * e i + c * p i ^ 2 := by ring
  unfold energyVar
  simp_rw [h, g, sum_add_distrib, ← mul_sum, hr]
  ring

/-- Subtraction of the part determined by the slope. The residual is a
variance under the short-circle probabilities. -/
def residual (p e : I → ℝ) (r v : ℝ) : ℝ :=
  energyVar p (fun i ↦ e i + 2 * v / (1 - r) * p i)

theorem corrected {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {r : ℝ} (hr : ∑ i, p i ^ 2 = r) (hlt : r < 1) (hq : ∀ i, q i * r = p i ^ 2)
    (e : I → ℝ) {v : ℝ} (hv : v = (∑ i, p i * e i) - ∑ i, q i * e i) :
    (1 - r) * residual p e r v + 2 * r * v ^ 2 ≤ (1 - r) * energyVar p e ∧
    (1 - r) * energyVar p e ≤ (1 - r) * residual p e r v + 2 * v ^ 2 := by
  let c := 2 * v / (1 - r)
  have h₁ : c * (1 - r) = 2 * v := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
  have h₂ : c ^ 2 * (1 - r) ^ 2 = 4 * v ^ 2 := by rw [← mul_pow,h₁]; ring
  obtain ⟨hl,hu⟩ := third hp h1 hr
  unfold residual
  rw [change hr hq, ← hv]
  change (1-r) * (energyVar p e - 2*c*r*v + c^2*((∑ i, p i^3)-r^2)) + 2*r*v^2 ≤ _ ∧
    _ ≤ (1-r) * (energyVar p e - 2*c*r*v + c^2*((∑ i, p i^3)-r^2)) + 2*v^2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg c)),
      congrArg (fun y : ℝ ↦ y * r) h₂, congrArg (fun y : ℝ ↦ y * r * v) h₁]
  · linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg c)),
      h₂, congrArg (fun y : ℝ ↦ y * r) h₂, congrArg (fun y : ℝ ↦ y * r * v) h₁]

/-- Signed contribution of the two diagonal variances. -/
def signedVar (p q e : I → ℝ) : ℝ := energyVar p e / 2 - energyVar q e

/-- Both sides, with no oscillation bound on any eigenstate. -/
theorem signed_bounds {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {r : ℝ} (hr : ∑ i, p i ^ 2 = r) (hu : r < 1) (hl : 39 / 40 ≤ r)
    (hq : ∀ i, q i * r = p i ^ 2) (h2 : ∑ i, q i = 1)
    (e : I → ℝ) {v : ℝ} (hv : v = (∑ i, p i * e i) - ∑ i, q i * e i) :
    9 / 10 * ((1 - r) * residual p e r v / 2 + v ^ 2) ≤ (1 - r) * signedVar p q e ∧
    (1 - r) * signedVar p q e ≤ (1 - r) * residual p e r v / 2 + v ^ 2 := by
  have hpos : 0 < r := by linarith
  have hq0 (i : I) : 0 ≤ q i :=
    nonneg_of_mul_nonneg_left ((hq i).symm ▸ sq_nonneg (p i) : 0 ≤ q i * r) hpos
  have ha := variance_nonneg hp h1 e
  have hb := variance_nonneg hq0 h2 e
  have hc := variance_nonneg hp h1 (fun i ↦ e i + 2 * v / (1 - r) * p i)
  change 0 ≤ residual p e r v at hc
  have h := contraction hp h1 hr hq h2 e
  have h₀ : 40 * energyVar q e ≤ energyVar p e := by
    have hg : 1 ≤ 2 * r ^ 2 := by nlinarith only [hl]
    linarith only [h, mul_le_mul_of_nonneg_right hg hb,
      mul_le_mul_of_nonneg_right hl ha]
  have hδ := sub_nonneg.mpr hu.le
  obtain ⟨hlo,hup⟩ := corrected hp h1 hr hu hq e hv
  unfold signedVar
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_left h₀ hδ,
      mul_le_mul_of_nonneg_right hl (sq_nonneg v), mul_nonneg hδ hc, sq_nonneg v]
  · linarith only [hup, mul_nonneg hδ hb]

/-- With the full-circle subtraction retained, the slope component
is bracketed to relative precision 1-r. -/
theorem slope_component {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {r : ℝ} (hr : ∑ i, p i ^ 2 = r) (hlt : r < 1) (hq : ∀ i, q i * r = p i ^ 2)
    (e : I → ℝ) {v : ℝ} (hv : v = (∑ i, p i * e i) - ∑ i, q i * e i) :
    (1 - r) * (signedVar p q e - (residual p e r v / 2 - energyVar q e)) ∈
      Set.Icc (r * v ^ 2) (v ^ 2) := by
  obtain ⟨hlo,hup⟩ := corrected hp h1 hr hlt hq e hv
  unfold signedVar
  constructor <;> linarith only [hlo,hup]

/-- The coefficient read at three times the short length. -/
def coefficient (r u : ℝ) : ℝ := 2 * (r - u) / (1 - r) ^ 2

theorem coefficient_bounds {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {r : ℝ} (hr : ∑ i, p i ^ 2 = r) (hu : r < 1) :
    (1 - r) * coefficient r (∑ i, p i ^ 3) ∈ Set.Icc r 1 := by
  have he : (1 - r) * coefficient r (∑ i, p i ^ 3) =
      2 * (r - ∑ i, p i ^ 3) / (1 - r) := by
    have h := sub_pos.mpr hu
    unfold coefficient
    field_simp
  obtain ⟨hlo,hup⟩ := third hp h1 hr
  rw [he]
  exact ⟨(le_div_iff₀ (sub_pos.mpr hu)).mpr (by linarith only [hup]),
    (div_le_iff₀ (sub_pos.mpr hu)).mpr (by linarith only [hlo])⟩

theorem exact_correction {p q : I → ℝ} {r : ℝ} (hr : ∑ i, p i ^ 2 = r)
    (hu : r < 1) (hq : ∀ i, q i * r = p i ^ 2) (e : I → ℝ)
    {v : ℝ} (hv : v = (∑ i, p i * e i) - ∑ i, q i * e i) :
    signedVar p q e = coefficient r (∑ i, p i ^ 3) * v ^ 2 +
      (residual p e r v / 2 - energyVar q e) := by
  have h := sub_pos.mpr hu
  unfold coefficient signedVar residual
  rw [change hr hq, ← hv]
  field_simp
  ring

end
end Aperanton.WilsonSlopeProjection
