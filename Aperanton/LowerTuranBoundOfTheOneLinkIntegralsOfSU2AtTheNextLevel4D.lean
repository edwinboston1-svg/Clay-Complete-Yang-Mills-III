/-
  Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D
  A lower Turán bound of the one-link integrals of SU(2) at the next level. With
  `J_n(κ) = ∫₀^π sin^n θ · exp (κ cos θ) dθ`: `√(36 + κ²) J₆ ≤ 5 J₄` for `κ ≥ 0`. For the
  transverse variance `v = J₄ / (3 J₂)` of the one-link law it reads
  `(4 + κ² / √(36 + κ²)) v ≥ 1`.
-/
import Aperanton.Su2OneLinkSharpRow4D

set_option linter.style.header false

/-!
# A lower Turán bound of the one-link integrals of SU(2) at the next level

## What it binds
Root 482's `hbJ`, `hbK`, `hasDerivAt_J`, `ibp_a`, `ibp_b`, `J_pos`, `vq`, `hbJ4_eq_vq`.

## The statement it supplies
Root 1537 holds `3 J₂ ≤ (3/2 + √(25/4 + κ²)) J₄`, that is `(κ² + 4) v² + 3 v ≥ 1` for
`v = vq κ`: the lower bound of `v` in root 1538's `frame_bound_kept`. By root 482's relations
`15 J₂ = 20 J₄ + κ² J₆`, so `v = 1 / (4 + κ² J₆ / (5 J₄))`, and the bound of this module gives
`v ≥ 1 / (4 + κ² / √(36 + κ²))`. At `κ = 9/5`, in double arithmetic, the lower bound of root 1537
reads `0.2183`, this one `0.2214`, and `v = 0.2219` (root 482's upper bound: `0.2231`). It is the
    lower
bound of `v` in
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D`.

## What it proves
* `sB`, `sB_sq`, `six_le_sB`, `sB_pos`, `hasDerivAt_sB`: `sB κ = √(36 + κ²) ≥ 6`, its square
  and its derivative.
* `five_hbK4_eq`, `kappa_hbK6_eq`, `six_J6_eq_at_zero`: `5 K₄ = κ J₆` and
  `κ K₆ = 5 J₄ - 6 J₆` (root 482's `ibp_a`, `ibp_b` at `n = 4`), and `6 J₆(0) = 5 J₄(0)`.
* `psiB`, `hasDerivAt_psiB_aux`, `deriv_psiB_nonneg`: the function
  `κ⁶ e^s (J₄ / (3 s) - J₆ / 15)`, `s = sB κ`, is differentiable, and for `κ > 0` its
  derivative is `κ⁵ e^s J₄ (5 s - 6)(s - 6) / (3 s³) ≥ 0`.
* `turan_lower_next`: for `κ ≥ 0`, `√(36 + κ²) J₆ ≤ 5 J₄`.
* `vq_lower_next`: for `κ ≥ 0`, `1 ≤ (4 + κ² / √(36 + κ²)) vq κ`.

## How it is proved
As root 1537 proves its bound: the ratio `r = κ J₆ / (5 J₄)` satisfies
`r' = 1 - (5/κ) r - r²`, and `g = κ / s` satisfies
`g' - (1 - (5/κ) g - g²) = (5 s - 6)(s - 6) / s³ ≥ 0`. The integrating factor of the difference
is `κ⁵ J₄ e^s`; `psiB` is the difference times that factor up to a constant, it vanishes at
`κ = 0` and its derivative is nonnegative.

## The domain of the theorems
Real `κ ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D

/-- `s = √(36 + κ²)`. -/
noncomputable def sB (κ : ℝ) : ℝ := sqrt (36 + κ ^ 2)

lemma sB_sq (κ : ℝ) : sB κ ^ 2 = 36 + κ ^ 2 := sq_sqrt (by positivity)

lemma six_le_sB (κ : ℝ) : 6 ≤ sB κ := by
  unfold sB
  rw [show (6 : ℝ) = sqrt (6 ^ 2) from (sqrt_sq (by norm_num)).symm]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg κ])

lemma sB_pos (κ : ℝ) : 0 < sB κ := lt_of_lt_of_le (by norm_num) (six_le_sB κ)

lemma hasDerivAt_sB (κ : ℝ) : HasDerivAt sB (κ / sB κ) κ := by
  have hpos : (0 : ℝ) < 36 + κ ^ 2 := by positivity
  have h0 : HasDerivAt (fun x : ℝ ↦ 36 + x ^ 2) (2 * κ) κ := by
    have h := (hasDerivAt_pow 2 κ).const_add 36
    simpa using h
  have hs : HasDerivAt (fun x : ℝ ↦ sqrt (36 + x ^ 2))
      (2 * κ / (2 * sqrt (36 + κ ^ 2))) κ := h0.sqrt hpos.ne'
  have e : 2 * κ / (2 * sqrt (36 + κ ^ 2)) = κ / sB κ := by
    unfold sB
    rw [mul_div_mul_left _ _ (two_ne_zero)]
  rw [e] at hs
  exact hs

/-- The relations of root 482 between the integrals at the levels four and six. -/
lemma five_hbK4_eq (κ : ℝ) : 5 * hbK 4 κ = κ * hbJ 6 κ := by
  have h := ibp_a 4 κ
  norm_num at h
  linarith

lemma kappa_hbK6_eq (κ : ℝ) : κ * hbK 6 κ = 5 * hbJ 4 κ - 6 * hbJ 6 κ := by
  have h := ibp_b 4 κ
  norm_num at h
  linarith

lemma six_J6_eq_at_zero : 6 * hbJ 6 0 = 5 * hbJ 4 0 := by
  have h := kappa_hbK6_eq 0
  linarith

/-- The function whose monotonicity gives the bound: with `s = √(36 + κ²)`,
`κ⁶ e^s (J₄ / (3 s) - J₆ / 15)`. -/
noncomputable def psiB (κ : ℝ) : ℝ :=
  κ ^ 6 * exp (sB κ) * (hbJ 4 κ / 3 * (sB κ)⁻¹ - hbJ 6 κ / 15)

/-- `psiB` is differentiable; at `κ ≠ 0` its derivative has a closed form in which `sB κ`
enters as a free variable. -/
lemma hasDerivAt_psiB_aux (κ : ℝ) : ∃ D : ℝ, HasDerivAt psiB D κ ∧
    (κ ≠ 0 → D = κ ^ 5 * exp (sB κ) *
      (hbJ 4 κ * (6 * sB κ ^ 2 + κ ^ 2 * sB κ - κ ^ 2 - sB κ ^ 3) / (3 * sB κ ^ 3))) := by
  have hs0 : sB κ ≠ 0 := (sB_pos κ).ne'
  have hi : HasDerivAt (fun x : ℝ ↦ (sB x)⁻¹) (-(κ / sB κ) / sB κ ^ 2) κ :=
    (hasDerivAt_sB κ).inv hs0
  have ha : HasDerivAt (fun x : ℝ ↦ x ^ 6) (6 * κ ^ 5) κ := by
    have h := hasDerivAt_pow 6 κ
    simpa using h
  have hb : HasDerivAt (fun x : ℝ ↦ exp (sB x)) (exp (sB κ) * (κ / sB κ)) κ :=
    (hasDerivAt_sB κ).exp
  have hc := (((hasDerivAt_J 4 κ).div_const 3).mul hi).sub ((hasDerivAt_J 6 κ).div_const 15)
  have h := (ha.mul hb).mul hc
  refine ⟨_, h, fun hκ ↦ ?_⟩
  have h4 : hbK 4 κ = κ * hbJ 6 κ / 5 := by
    have h5 := five_hbK4_eq κ
    linarith
  have h6 : hbK 6 κ = (5 * hbJ 4 κ - 6 * hbJ 6 κ) / κ := by
    rw [eq_div_iff hκ]
    have h5 := kappa_hbK6_eq κ
    linarith
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [h4, h6]
  field_simp
  ring

theorem deriv_psiB_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv psiB κ := by
  obtain ⟨D, hD, hform⟩ := hasDerivAt_psiB_aux κ
  rw [hD.deriv, hform hκ.ne']
  have hs := sB_pos κ
  have hs6 := six_le_sB κ
  have hs2 := sB_sq κ
  have e : 6 * sB κ ^ 2 + κ ^ 2 * sB κ - κ ^ 2 - sB κ ^ 3 = (5 * sB κ - 6) * (sB κ - 6) := by
    linear_combination (1 - sB κ) * hs2
  rw [e]
  have hJ4 := J_pos 4 κ
  exact mul_nonneg (mul_nonneg (pow_pos hκ 5).le (exp_pos _).le)
    (div_nonneg (mul_nonneg hJ4.le (mul_nonneg (by linarith) (by linarith))) (by positivity))

/-- **THE LOWER TURÁN BOUND AT THE NEXT LEVEL.** For `κ ≥ 0`: `√(36 + κ²) J₆ ≤ 5 J₄`. -/
theorem turan_lower_next {κ : ℝ} (hκ : 0 ≤ κ) :
    sqrt (36 + κ ^ 2) * hbJ 6 κ ≤ 5 * hbJ 4 κ := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := six_J6_eq_at_zero
    have h4 : sqrt (36 + (0 : ℝ) ^ 2) = 6 := by
      rw [show (36 + (0 : ℝ) ^ 2) = 6 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [h4]
    linarith
  · have hmono : MonotoneOn psiB (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ ↦ ?_) (fun x _ ↦ ?_) ?_
      · obtain ⟨D, hD, -⟩ := hasDerivAt_psiB_aux x
        exact hD.continuousAt.continuousWithinAt
      · obtain ⟨D, hD, -⟩ := hasDerivAt_psiB_aux x
        exact hD.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact deriv_psiB_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have hP0 : psiB 0 = 0 := by simp [psiB]
    rw [hP0] at hle
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = sB κ := ⟨_, rfl⟩
    have hs : 0 < s := by
      rw [hsdef]
      exact sB_pos κ
    have hfac : 0 < κ ^ 6 * exp s := mul_pos (pow_pos hpos 6) (exp_pos _)
    have hinner : 0 ≤ hbJ 4 κ / 3 * s⁻¹ - hbJ 6 κ / 15 := by
      unfold psiB at hle
      rw [← hsdef] at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
    have h4 := mul_nonneg hinner (by positivity : (0 : ℝ) ≤ 15 * s)
    have e1 : (hbJ 4 κ / 3 * s⁻¹ - hbJ 6 κ / 15) * (15 * s) =
        5 * hbJ 4 κ * (s⁻¹ * s) - s * hbJ 6 κ := by ring
    rw [e1, hinv, mul_one] at h4
    change sB κ * hbJ 6 κ ≤ 5 * hbJ 4 κ
    rw [← hsdef]
    linarith

/-- **The lower bound of the transverse variance** that the bound at the next level gives:
`(4 + κ² / √(36 + κ²)) v ≥ 1` for `v = vq κ`. -/
theorem vq_lower_next {κ : ℝ} (hκ : 0 ≤ κ) :
    1 ≤ (4 + κ ^ 2 / sqrt (36 + κ ^ 2)) * vq κ := by
  have hT := turan_lower_next hκ
  have hJ := J_pos 2 κ
  have h32 : 3 * hbJ 2 κ - 4 * hbJ 4 κ = κ * hbK 4 κ := by
    have h := ibp_b 2 κ
    norm_num at h
    linarith
  have h54 := five_hbK4_eq κ
  have hL := hbJ4_eq_vq κ
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = sqrt (36 + κ ^ 2) := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact sqrt_pos.mpr (by positivity)
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = vq κ := ⟨_, rfl⟩
  rw [← hsdef] at hT ⊢
  rw [← hvdef] at hL ⊢
  have h15 : 15 * hbJ 2 κ = 20 * hbJ 4 κ + κ ^ 2 * hbJ 6 κ := by
    linear_combination 5 * h32 + κ * h54
  have hk2 : κ ^ 2 * (s * hbJ 6 κ) ≤ κ ^ 2 * (5 * hbJ 4 κ) :=
    mul_le_mul_of_nonneg_left hT (sq_nonneg κ)
  have h1 : s * (3 * hbJ 2 κ) ≤ (4 * s + κ ^ 2) * v * (3 * hbJ 2 κ) := by
    have e : (4 * s + κ ^ 2) * v * (3 * hbJ 2 κ) = (4 * s + κ ^ 2) * hbJ 4 κ := by
      rw [hL]
      ring
    rw [e]
    have e2 : s * (3 * hbJ 2 κ) = 4 * s * hbJ 4 κ + κ ^ 2 * (s * hbJ 6 κ) / 5 := by
      linear_combination (s / 5) * h15
    rw [e2]
    linarith only [hk2]
  have key : s ≤ (4 * s + κ ^ 2) * v :=
    le_of_mul_le_mul_right h1 (by linarith : (0 : ℝ) < 3 * hbJ 2 κ)
  have e : (4 + κ ^ 2 / s) * v = (4 * s + κ ^ 2) * v / s := by
    field_simp
  rw [e, le_div_iff₀ hs]
  linarith only [key]

end Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D
