/-
  Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D
  A sharper lower Turán bound of the one-link integrals of SU(2). With
  `J_n(κ) = ∫₀^π sin^n θ · exp (κ cos θ) dθ`: `3 J₂ ≤ (3/2 + √(25/4 + κ²)) J₄` for `κ ≥ 0`. For
  the transverse variance `v = J₄ / (3 J₂)` of the one-link law it reads
  `(κ² + 4) v² + 3 v ≥ 1`.
-/
import Aperanton.Su2OneLinkSharpRow4D

set_option linter.style.header false

/-!
# A sharper lower Turán bound of the one-link integrals of SU(2)

## What it binds
Root 482's `hbJ`, `hbK`, `hasDerivAt_J`, `hbK2_eq`, `hbK4_eq`, `four_J4_eq_at_zero`, `J_pos`,
`vq`, `vq_le`, `hbJ4_eq_vq`, and the proof of its `turan_lower`.

## The statement it supplies
Root 482 holds `turan_lower`, `3 J₂ ≤ (2 + √(4 + κ²)) J₄`, and `turan_upper`,
`(2 + √(4 + (2/3) κ²)) J₄ ≤ 3 J₂`; for `v = vq κ` they read `κ² v² + 4 v ≥ 1` (root 482's
`aniso_nonpos`) and `(2/3) κ² v² + 4 v ≤ 1` (`aniso_ge`). The upper one is close to `v`; the lower
one is not: at `κ = 1.704`, in double arithmetic, they read `0.2161 ≤ v ≤ 0.2254` where
`v = 0.2244`. The bound of this module reads `v ≥ 0.2210` there. It is the lower bound of `v` in
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D`, where the bound in the
frame decreases in `v`.

## What it proves
* `sA`, `wA`, `sA_sq`, `five_halves_le_sA`, `sA_pos`, `wA_sq`, `wA_pos`, `hasDerivAt_sA`,
  `hasDerivAt_wA`: `sA κ = √(25/4 + κ²) ≥ 5/2` and `wA κ = √(3/2 + sA κ)`, with their squares
  and derivatives.
* `psiA`, `hasDerivAt_psiA_aux`, `deriv_psiA_nonneg`: the function
  `κ⁴ e^s (J₄ / 3 · w⁻³ - J₂ · w⁻⁵)`, `s = sA κ`, `w = wA κ`, is differentiable, and for `κ > 0`
  its derivative is `κ³ e^s J₂ (5 s - 25/2) / (2 s w⁷) ≥ 0`.
* `turan_lower_sharp`: for `κ ≥ 0`, `3 J₂ ≤ (3/2 + √(25/4 + κ²)) J₄`.
* `vq_lower_sharp`: for `κ ≥ 0`, `1 ≤ (κ² + 4) (vq κ)² + 3 vq κ`.

## How it is proved
As root 482 proves `turan_lower`: the ratio `r = κ J₄ / (3 J₂)` satisfies
`r' = 1 - (3/κ) r - r²`, and `g = κ / (3/2 + s)` satisfies
`1 - (3/κ) g - g² - g' = (5/2) (s - 5/2) / (s (3/2 + s)²) ≥ 0`. The integrating factor of the
difference is `κ³ J₂ e^s (3/2 + s)^(-3/2)`, written with `w = √(3/2 + s)`; `psiA` is the
difference times that factor, it vanishes at `κ = 0` and its derivative is nonnegative.

## The domain of the theorems
Real `κ ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D

/-- `s = √(25/4 + κ²)`. -/
noncomputable def sA (κ : ℝ) : ℝ := sqrt (25 / 4 + κ ^ 2)

/-- `w = √(3/2 + s)`. -/
noncomputable def wA (κ : ℝ) : ℝ := sqrt (3 / 2 + sA κ)

lemma sA_sq (κ : ℝ) : sA κ ^ 2 = 25 / 4 + κ ^ 2 := sq_sqrt (by positivity)

lemma five_halves_le_sA (κ : ℝ) : 5 / 2 ≤ sA κ := by
  unfold sA
  rw [show (5 / 2 : ℝ) = sqrt ((5 / 2) ^ 2) from (sqrt_sq (by norm_num)).symm]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg κ])

lemma sA_pos (κ : ℝ) : 0 < sA κ := lt_of_lt_of_le (by norm_num) (five_halves_le_sA κ)

lemma wA_sq (κ : ℝ) : wA κ ^ 2 = 3 / 2 + sA κ :=
  sq_sqrt (by linarith [sA_pos κ])

lemma wA_pos (κ : ℝ) : 0 < wA κ := sqrt_pos.mpr (by linarith [sA_pos κ])

lemma hasDerivAt_sA (κ : ℝ) : HasDerivAt sA (κ / sA κ) κ := by
  have hpos : (0 : ℝ) < 25 / 4 + κ ^ 2 := by positivity
  have h0 : HasDerivAt (fun x : ℝ ↦ 25 / 4 + x ^ 2) (2 * κ) κ := by
    have h := (hasDerivAt_pow 2 κ).const_add (25 / 4)
    simpa using h
  have hs : HasDerivAt (fun x : ℝ ↦ sqrt (25 / 4 + x ^ 2))
      (2 * κ / (2 * sqrt (25 / 4 + κ ^ 2))) κ := h0.sqrt hpos.ne'
  have e : 2 * κ / (2 * sqrt (25 / 4 + κ ^ 2)) = κ / sA κ := by
    unfold sA
    rw [mul_div_mul_left _ _ (two_ne_zero)]
  rw [e] at hs
  exact hs

lemma hasDerivAt_wA (κ : ℝ) : HasDerivAt wA (κ / sA κ / (2 * wA κ)) κ := by
  have hpos : (0 : ℝ) < 3 / 2 + sA κ := by linarith [sA_pos κ]
  have h0 : HasDerivAt (fun x : ℝ ↦ 3 / 2 + sA x) (κ / sA κ) κ := (hasDerivAt_sA κ).const_add _
  exact h0.sqrt hpos.ne'

/-- The function whose monotonicity gives the bound: with `w = √(3/2 + √(25/4 + κ²))`,
`κ⁴ e^s (J₄ / 3 · w⁻³ − J₂ · w⁻⁵)`. -/
noncomputable def psiA (κ : ℝ) : ℝ :=
  κ ^ 4 * exp (sA κ) *
    (hbJ 4 κ / 3 * ((wA κ)⁻¹ * (wA κ)⁻¹ * (wA κ)⁻¹) -
      hbJ 2 κ * ((wA κ)⁻¹ * (wA κ)⁻¹ * (wA κ)⁻¹ * (wA κ)⁻¹ * (wA κ)⁻¹))

/-- `psiA` is differentiable; at `κ ≠ 0` its derivative has a closed form in which `sA κ` and
`wA κ` enter as free variables. -/
lemma hasDerivAt_psiA_aux (κ : ℝ) : ∃ D : ℝ, HasDerivAt psiA D κ ∧
    (κ ≠ 0 → D = κ ^ 3 * exp (sA κ) *
      (hbJ 4 κ * κ ^ 2 * (2 * wA κ ^ 2 - 3 - 2 * sA κ) / (6 * sA κ * wA κ ^ 5) +
        hbJ 2 κ * (2 * sA κ * wA κ ^ 4 - 8 * sA κ * wA κ ^ 2 - 2 * κ ^ 2 * wA κ ^ 2 + 5 * κ ^ 2) /
          (2 * sA κ * wA κ ^ 7))) := by
  have hs0 : sA κ ≠ 0 := (sA_pos κ).ne'
  have hw0 : wA κ ≠ 0 := (wA_pos κ).ne'
  have hi : HasDerivAt (fun x : ℝ ↦ (wA x)⁻¹) (-(κ / sA κ / (2 * wA κ)) / wA κ ^ 2) κ :=
    (hasDerivAt_wA κ).inv hw0
  have ha : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * κ ^ 3) κ := by
    have h := hasDerivAt_pow 4 κ
    simpa using h
  have hb : HasDerivAt (fun x : ℝ ↦ exp (sA x)) (exp (sA κ) * (κ / sA κ)) κ :=
    (hasDerivAt_sA κ).exp
  have hc := (((hasDerivAt_J 4 κ).div_const 3).mul ((hi.mul hi).mul hi)).sub
    ((hasDerivAt_J 2 κ).mul ((((hi.mul hi).mul hi).mul hi).mul hi))
  have h := (ha.mul hb).mul hc
  refine ⟨_, h, fun hκ ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [hbK2_eq κ, hbK4_eq hκ]
  field_simp
  ring

theorem deriv_psiA_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv psiA κ := by
  obtain ⟨D, hD, hform⟩ := hasDerivAt_psiA_aux κ
  rw [hD.deriv, hform hκ.ne']
  have hs := sA_pos κ
  have hs5 := five_halves_le_sA κ
  have hw := wA_pos κ
  have hs2 := sA_sq κ
  have hw2 := wA_sq κ
  have hw4 : wA κ ^ 4 = (3 / 2 + sA κ) ^ 2 := by
    rw [← hw2]
    ring
  have e1 : 2 * wA κ ^ 2 - 3 - 2 * sA κ = 0 := by
    rw [hw2]
    ring
  have e2 : 2 * sA κ * wA κ ^ 4 - 8 * sA κ * wA κ ^ 2 - 2 * κ ^ 2 * wA κ ^ 2 + 5 * κ ^ 2 =
      5 * sA κ - 25 / 2 := by
    rw [hw4, hw2]
    linear_combination (2 * sA κ - 2) * hs2
  rw [e1, e2, mul_zero, zero_div, zero_add]
  have hJ2 := J_pos 2 κ
  exact mul_nonneg (mul_nonneg (pow_pos hκ 3).le (exp_pos _).le)
    (div_nonneg (mul_nonneg hJ2.le (by linarith)) (by positivity))

/-- **THE SHARPER LOWER TURÁN BOUND.** For `κ ≥ 0`: `3 J₂ ≤ (3/2 + √(25/4 + κ²)) J₄`. -/
theorem turan_lower_sharp {κ : ℝ} (hκ : 0 ≤ κ) :
    3 * hbJ 2 κ ≤ (3 / 2 + sqrt (25 / 4 + κ ^ 2)) * hbJ 4 κ := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := four_J4_eq_at_zero
    have h4 : sqrt (25 / 4 + (0 : ℝ) ^ 2) = 5 / 2 := by
      rw [show (25 / 4 + (0 : ℝ) ^ 2) = (5 / 2) ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [h4]
    linarith
  · have hmono : MonotoneOn psiA (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ ↦ ?_) (fun x _ ↦ ?_) ?_
      · obtain ⟨D, hD, -⟩ := hasDerivAt_psiA_aux x
        exact hD.continuousAt.continuousWithinAt
      · obtain ⟨D, hD, -⟩ := hasDerivAt_psiA_aux x
        exact hD.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact deriv_psiA_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have hP0 : psiA 0 = 0 := by simp [psiA]
    rw [hP0] at hle
    obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = wA κ := ⟨_, rfl⟩
    have hw : 0 < w := by
      rw [hwdef]
      exact wA_pos κ
    have hfac : 0 < κ ^ 4 * exp (sA κ) := mul_pos (pow_pos hpos 4) (exp_pos _)
    have hinner : 0 ≤ hbJ 4 κ / 3 * (w⁻¹ * w⁻¹ * w⁻¹) -
        hbJ 2 κ * (w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹) := by
      unfold psiA at hle
      rw [← hwdef] at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    have hinv : w⁻¹ * w = 1 := inv_mul_cancel₀ hw.ne'
    have h3 : hbJ 2 κ * (w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹) ≤ hbJ 4 κ / 3 * (w⁻¹ * w⁻¹ * w⁻¹) := by
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3
      (by positivity : (0 : ℝ) ≤ 3 * (w * w * w * w * w))
    have e1 : hbJ 2 κ * (w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹) * (3 * (w * w * w * w * w)) =
        3 * hbJ 2 κ := by
      calc hbJ 2 κ * (w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹ * w⁻¹) * (3 * (w * w * w * w * w))
          = 3 * hbJ 2 κ * ((w⁻¹ * w) * (w⁻¹ * w) * (w⁻¹ * w) * (w⁻¹ * w) * (w⁻¹ * w)) := by ring
        _ = 3 * hbJ 2 κ := by rw [hinv]; ring
    have e2 : hbJ 4 κ / 3 * (w⁻¹ * w⁻¹ * w⁻¹) * (3 * (w * w * w * w * w)) =
        w ^ 2 * hbJ 4 κ := by
      calc hbJ 4 κ / 3 * (w⁻¹ * w⁻¹ * w⁻¹) * (3 * (w * w * w * w * w))
          = w ^ 2 * hbJ 4 κ * ((w⁻¹ * w) * (w⁻¹ * w) * (w⁻¹ * w)) := by ring
        _ = w ^ 2 * hbJ 4 κ := by rw [hinv]; ring
    rw [e1, e2, hwdef, wA_sq] at h4
    exact h4

/-- **The lower bound of the transverse variance** that the sharper Turán bound gives:
`(κ² + 4) v² + 3 v ≥ 1` for `v = vq κ`, that is `v ≥ 1 / (3/2 + √(25/4 + κ²))`. -/
theorem vq_lower_sharp {κ : ℝ} (hκ : 0 ≤ κ) : 1 ≤ (κ ^ 2 + 4) * vq κ ^ 2 + 3 * vq κ := by
  have h := turan_lower_sharp hκ
  have hJ := J_pos 2 κ
  have hv4 := vq_le κ
  have hs2 : sqrt (25 / 4 + κ ^ 2) ^ 2 = 25 / 4 + κ ^ 2 := sq_sqrt (by positivity)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = sqrt (25 / 4 + κ ^ 2) := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = vq κ := ⟨_, rfl⟩
  rw [hbJ4_eq_vq, ← hsdef, ← hvdef] at h
  rw [← hsdef] at hs2
  rw [← hvdef] at hv4 ⊢
  have h1 : 1 ≤ (3 / 2 + s) * v := by
    have e : (3 / 2 + s) * (3 * v * hbJ 2 κ) = (3 / 2 + s) * v * (3 * hbJ 2 κ) := by ring
    rw [e] at h
    have h3 : (0 : ℝ) < 3 * hbJ 2 κ := by linarith
    have h' : 1 * (3 * hbJ 2 κ) ≤ (3 / 2 + s) * v * (3 * hbJ 2 κ) := by linarith
    exact le_of_mul_le_mul_right h' h3
  have hsv : 1 - 3 / 2 * v ≤ s * v := by linarith
  have h0 : 0 ≤ 1 - 3 / 2 * v := by linarith
  have hsq : (1 - 3 / 2 * v) ^ 2 ≤ (s * v) ^ 2 := pow_le_pow_left₀ h0 hsv 2
  have e : (s * v) ^ 2 = (25 / 4 + κ ^ 2) * v ^ 2 := by rw [mul_pow, hs2]
  have e2 : (1 - 3 / 2 * v) ^ 2 = 1 - 3 * v + 9 / 4 * v ^ 2 := by ring
  rw [e, e2] at hsq
  linarith

end Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D
