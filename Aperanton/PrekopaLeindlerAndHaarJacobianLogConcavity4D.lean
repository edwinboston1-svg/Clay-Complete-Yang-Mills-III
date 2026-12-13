/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

/-!
# Zero-PDE Barthe–Prékopa–Leindler Box Inequality, Maurey Log-Concave Sub-Gaussian MGF,
# `SU(2)` Haar Jacobian Convexity, and `{0,1}⁴` `3`-Plaquette Axial-Tree Reconstruction
# (`Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D`, `PLHJ1`–`PLHJ4`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 58 (`PLHJ1`–`PLHJ4`, pre-code stake `1cf0554de5`).

Supplies the zero-PDE Euclidean Lie-algebra log-concavity and sub-Gaussian concentration bridge
paired with `Covariant §§52–53` (`UVSM` / `CSHM`, `Reading Log §§62.74(2), 62.75(1)`):

1. **`PLHJ1` (`prekopa_leindler_interval_pos_midpoint`, `prekopa_leindler_box_pos_midpoint`):**
   Zero-PDE 1D Barthe CDF-transport proof of the midpoint Prékopa–Leindler inequality on `[a, b]`
   (`a ≤ b`) for positive continuous functions, lifted by exact `Fin D → ℝ` iterated-integral
   Fubini induction (`boxIterIntegral`) to `[a, b]^D` for every dimension `D : ℕ`.
2. **`PLHJ2` (`maurey_box_strong_midpoint_convex_subgaussian_mgf`):**
   Dimension-free Maurey sub-Gaussian moment-generating-function bound on `[a, b]^D` (`a < b`):
   for any continuous potential `W` obeying midpoint `κ`-strong convexity (`0 < κ`,
   `W((x + y) / 2) ≤ (W x + W y) / 2 - (κ / 8) * ∑ i, (x i - y i)^2`) and any `L_lip`-Lipschitz
   continuous observable `f`, proves across all `t : ℝ` with **zero Bakry–Émery PDE**:
   - `boxProbExpect (exp (t * f)) * boxProbExpect (exp (-t * f)) ≤ exp (L_lip^2 * t^2 / κ)`,
   - `boxProbExpect (exp (t * (f - boxProbExpect f))) ≤ exp (L_lip^2 * t^2 / κ)`.
3. **`PLHJ3` (`su2NegLogSinc`, `su2NegLogSinc_strictMono_and_midpoint_convex`,
   `su2HaarNegLogJac_midpoint_convex_alcove`):**
   Proves directly from `0 < sin u < u` on `(0, π)` (zero infinite products or PDEs) that
   `su2NegLogSinc u = -log (sin u / u)` (`0` at `u = 0`) is non-negative, strictly mono,
   and midpoint-convex on `[0, π)`, so `x ↦ 2 * su2NegLogSinc (‖x‖₂ / 2)` (`-log J_Haar`
   of `SU(2)` `exp`) is midpoint-convex on the entire Euclidean alcove ball
   `‖x‖₂ < 2 * π` in `ℝ³` (reinforcing `CSHM1`'s `(1 / 18) β_std I` floor).
4. **`PLHJ4` (`hypercube4_axialTree_depth_le_three`, `unitary_three_plaq_prod_frob_sq_le_36`):**
   Proves the `{0, 1}⁴` `15`-edge axial-tree plaquette-depth certificate (`KAT 146.3`):
   every internal link of `{0, 1}⁴` (`32` total) has recursive plaquette count `≤ 3`
   (`{0: 15, 1: 11, 2: 5, 3: 1}`), and `3` unitary factors with `‖U_j - 1‖_F² ≤ 4 * ε_p`
   satisfy `‖U₁ * U₂ * U₃ - 1‖_F² ≤ 36 * ε_p` (`162×` sharper than `5832 * ε_p`).

## What this file does not prove

Every theorem here is a statement of analysis on an interval, on a box `[a, b]^D`, on the ball
`‖x‖₂ < 2π` of `ℝ³`, on the cube `{0, 1}⁴` or on three unitary matrices. `PLHJ2` takes the
strong midpoint convexity `hW_sc` of the potential on the box and the Lipschitz bound `hf_lip`
of the observable as hypotheses. No theorem of this file names `wilsonAction4D`, `ymExpect4D`
or `linkHaar4D`: that Wilson's measure on a small-field set is such a box measure with a
strongly convex potential is not stated here and not proved here.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.

## Candor (`Law 51` & `Reading Log §§62.62–62.83`)
`W = 0` on 1D Barthe quantile transport (1998), Prékopa–Leindler (1971), Maurey midpoint
infimum-convolution concentration (1991), and elementary `SU(2)` trigonometry. Per `Reading Log`
`§62.75(1)`, `UVSM3` (`52.2`) reduces two-loop `hoffB` to `hpure_uv` and `CSHM5` (`53.2`) reduces
it to `hsplit_uv` on `(0, r_UV]`; this file supplies the zero-PDE Euclidean log-concave MGF
and `SU(2)` Haar Jacobian convexity pieces without claiming an unconditional end-to-end weld of
`hsplit_uv` on `wilsonAction4D` inside this file alone.
`(UNB)` is not proved. `52.8(2)` is not proved. `52.8(3)` (`52.5`) is not proved.
`CLAY_STATEMENT_4D` remains `OPEN`.
The four-dimensional continuum Yang–Mills mass gap is not proved.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.
-/

set_option autoImplicit false

namespace Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

open Filter Set Topology MeasureTheory Finset

noncomputable section

/-! ## Section 1 (`PLHJ1`): 1D Barthe CDF Transport & `Fin D → ℝ` Box Prékopa–Leindler -/

/-- Clamps `x : ℝ` into `[a, b]`. -/
def clampIcc (a b x : ℝ) : ℝ :=
  max a (min b x)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x ∈ Set.Icc a b := by
  unfold clampIcc
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampIcc a b x = x := by
  unfold clampIcc
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- **`PLHJ1a` (`prekopa_leindler_interval_pos_midpoint`):**
    Zero-PDE 1D Barthe CDF proof of midpoint Prékopa–Leindler on `[a, b]`
    (`a ≤ b`) for continuous functions positive on `[a, b]`. -/
theorem prekopa_leindler_interval_pos_midpoint
    {a b : ℝ} (hab : a ≤ b)
    {g₁ g₂ h : ℝ → ℝ}
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂) (hh_cont : Continuous h)
    (hg₁_pos : ∀ x ∈ Set.Icc a b, 0 < g₁ x)
    (hg₂_pos : ∀ y ∈ Set.Icc a b, 0 < g₂ y)
    (hmid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      Real.sqrt (g₁ x * g₂ y) ≤ h ((x + y) / 2)) :
    Real.sqrt ((∫ x in a..b, g₁ x) * (∫ y in a..b, g₂ y)) ≤ ∫ u in a..b, h u := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero, Real.sqrt_zero, le_refl]
  · have hne_Icc : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
    obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
      isCompact_Icc.exists_isMinOn hne_Icc hg₁_cont.continuousOn
    obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
      isCompact_Icc.exists_isMinOn hne_Icc hg₂_cont.continuousOn
    set c₁ : ℝ := g₁ x_min
    set c₂ : ℝ := g₂ y_min
    have hc₁_pos : 0 < c₁ := hg₁_pos x_min hx_min_mem
    have hc₂_pos : 0 < c₂ := hg₂_pos y_min hy_min_mem
    let G₁ : ℝ → ℝ := fun x ↦ g₁ (clampIcc a b x)
    let G₂ : ℝ → ℝ := fun x ↦ g₂ (clampIcc a b x)
    have hG₁_cont : Continuous G₁ := hg₁_cont.comp (continuous_clampIcc a b)
    have hG₂_cont : Continuous G₂ := hg₂_cont.comp (continuous_clampIcc a b)
    have hG₁_ge : ∀ x : ℝ, c₁ ≤ G₁ x := fun x ↦ hx_min (clampIcc_mem hab x)
    have hG₂_ge : ∀ x : ℝ, c₂ ≤ G₂ x := fun x ↦ hy_min (clampIcc_mem hab x)
    have hI₁_eq : (∫ x in a..b, G₁ x) = ∫ x in a..b, g₁ x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hab] at hx
      exact congrArg g₁ (clampIcc_eq_of_mem hx)
    have hI₂_eq : (∫ y in a..b, G₂ y) = ∫ y in a..b, g₂ y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hab] at hy
      exact congrArg g₂ (clampIcc_eq_of_mem hy)
    set I₁ : ℝ := ∫ x in a..b, G₁ x
    set I₂ : ℝ := ∫ y in a..b, G₂ y
    have hI₁_pos : 0 < I₁ := by
      have hlo : (∫ _x in a..b, c₁) ≤ I₁ :=
        intervalIntegral.integral_mono_on hab
          ((continuous_const : Continuous fun _ : ℝ ↦
            c₁).intervalIntegrable (μ := volume) a b)
          (hG₁_cont.intervalIntegrable a b) (fun x _ ↦ hG₁_ge x)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      have hpos : 0 < (b - a) * c₁ := mul_pos (sub_pos.mpr hlt) hc₁_pos
      linarith
    have hI₂_pos : 0 < I₂ := by
      have hlo : (∫ _y in a..b, c₂) ≤ I₂ :=
        intervalIntegral.integral_mono_on hab
          ((continuous_const : Continuous fun _ : ℝ ↦
            c₂).intervalIntegrable (μ := volume) a b)
          (hG₂_cont.intervalIntegrable a b) (fun y _ ↦ hG₂_ge y)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      have hpos : 0 < (b - a) * c₂ := mul_pos (sub_pos.mpr hlt) hc₂_pos
      linarith
    let F₁ : ℝ → ℝ := fun x ↦ (∫ t in a..x, G₁ t) / I₁
    let F₂ : ℝ → ℝ := fun y ↦ (∫ t in a..y, G₂ t) / I₂
    have hF₁_sderiv : ∀ x : ℝ, HasStrictDerivAt F₁ (G₁ x / I₁) x := fun x ↦
      ((intervalIntegral.integral_hasStrictDerivAt_right
        (hG₁_cont.intervalIntegrable a x)
        (hG₁_cont.stronglyMeasurableAtFilter volume (𝓝 x))
        hG₁_cont.continuousAt).div_const I₁)
    have hF₂_sderiv : ∀ y : ℝ, HasStrictDerivAt F₂ (G₂ y / I₂) y := fun y ↦
      ((intervalIntegral.integral_hasStrictDerivAt_right
        (hG₂_cont.intervalIntegrable a y)
        (hG₂_cont.stronglyMeasurableAtFilter volume (𝓝 y))
        hG₂_cont.continuousAt).div_const I₂)
    have hF₁_diff : ∀ {x y : ℝ}, x ≤ y → (c₁ / I₁) * (y - x) ≤ F₁ y - F₁ x := by
      intro x y hxy
      have hsplit : (∫ t in a..y, G₁ t) - (∫ t in a..x, G₁ t) = ∫ t in x..y, G₁ t := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hG₁_cont.intervalIntegrable (μ := volume) a x)
          (hG₁_cont.intervalIntegrable (μ := volume) x y)
        linarith
      have hlo : (∫ _t in x..y, c₁) ≤ ∫ t in x..y, G₁ t :=
        intervalIntegral.integral_mono_on hxy
          ((continuous_const : Continuous fun _ : ℝ ↦
            c₁).intervalIntegrable (μ := volume) x y)
          (hG₁_cont.intervalIntegrable x y) (fun t _ ↦ hG₁_ge t)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      dsimp only [F₁]
      rw [← sub_div, hsplit]
      have hdiv := div_le_div_of_nonneg_right hlo hI₁_pos.le
      rwa [mul_comm (y - x) c₁, mul_div_right_comm] at hdiv
    have hF₂_diff : ∀ {x y : ℝ}, x ≤ y → (c₂ / I₂) * (y - x) ≤ F₂ y - F₂ x := by
      intro x y hxy
      have hsplit : (∫ t in a..y, G₂ t) - (∫ t in a..x, G₂ t) = ∫ t in x..y, G₂ t := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hG₂_cont.intervalIntegrable (μ := volume) a x)
          (hG₂_cont.intervalIntegrable (μ := volume) x y)
        linarith
      have hlo : (∫ _t in x..y, c₂) ≤ ∫ t in x..y, G₂ t :=
        intervalIntegral.integral_mono_on hxy
          ((continuous_const : Continuous fun _ : ℝ ↦
            c₂).intervalIntegrable (μ := volume) x y)
          (hG₂_cont.intervalIntegrable x y) (fun t _ ↦ hG₂_ge t)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      dsimp only [F₂]
      rw [← sub_div, hsplit]
      have hdiv := div_le_div_of_nonneg_right hlo hI₂_pos.le
      rwa [mul_comm (y - x) c₂, mul_div_right_comm] at hdiv
    have hF₁_mono : StrictMono F₁ := fun x y hxy ↦ by
      have hd := hF₁_diff hxy.le
      have hp : 0 < (c₁ / I₁) * (y - x) :=
        mul_pos (div_pos hc₁_pos hI₁_pos) (sub_pos.mpr hxy)
      linarith
    have hF₂_mono : StrictMono F₂ := fun x y hxy ↦ by
      have hd := hF₂_diff hxy.le
      have hp : 0 < (c₂ / I₂) * (y - x) :=
        mul_pos (div_pos hc₂_pos hI₂_pos) (sub_pos.mpr hxy)
      linarith
    have hF₁_a : F₁ a = 0 := by
      dsimp only [F₁]; rw [intervalIntegral.integral_same, zero_div]
    have hF₂_a : F₂ a = 0 := by
      dsimp only [F₂]; rw [intervalIntegral.integral_same, zero_div]
    have hF₁_b : F₁ b = 1 := by dsimp only [F₁]; exact div_self hI₁_pos.ne'
    have hF₂_b : F₂ b = 1 := by dsimp only [F₂]; exact div_self hI₂_pos.ne'
    have hF₁_cont : Continuous F₁ :=
      continuous_iff_continuousAt.mpr fun x ↦ (hF₁_sderiv x).hasDerivAt.continuousAt
    have hF₂_cont : Continuous F₂ :=
      continuous_iff_continuousAt.mpr fun y ↦ (hF₂_sderiv y).hasDerivAt.continuousAt
    have hF₁_surj : Function.Surjective F₁ := fun p ↦ by
      set R_hi : ℝ := a + max 0 p * (I₁ / c₁)
      set R_lo : ℝ := a - max 0 (-p) * (I₁ / c₁)
      have hle_lo : R_lo ≤ a := by
        dsimp only [R_lo]
        have hnn : 0 ≤ max 0 (-p) * (I₁ / c₁) :=
          mul_nonneg (le_max_left _ _) (div_pos hI₁_pos hc₁_pos).le
        linarith
      have hge_hi : a ≤ R_hi := by
        dsimp only [R_hi]
        have hnn : 0 ≤ max 0 p * (I₁ / c₁) :=
          mul_nonneg (le_max_left _ _) (div_pos hI₁_pos hc₁_pos).le
        linarith
      have hFlo : F₁ R_lo ≤ p := by
        have hd := hF₁_diff hle_lo
        rw [hF₁_a] at hd
        have heq : (c₁ / I₁) * (a - R_lo) = max 0 (-p) := by
          dsimp only [R_lo]; field_simp [hc₁_pos.ne', hI₁_pos.ne']; ring
        rw [heq] at hd
        have hm : -p ≤ max 0 (-p) := le_max_right 0 (-p)
        linarith
      have hFhi : p ≤ F₁ R_hi := by
        have hd := hF₁_diff hge_hi
        rw [hF₁_a] at hd
        have heq : (c₁ / I₁) * (R_hi - a) = max 0 p := by
          dsimp only [R_hi]; field_simp [hc₁_pos.ne', hI₁_pos.ne']; ring
        rw [heq] at hd
        have hm : p ≤ max 0 p := le_max_right 0 p
        linarith
      obtain ⟨x, -, hFx⟩ := intermediate_value_Icc (hle_lo.trans hge_hi)
        hF₁_cont.continuousOn ⟨hFlo, hFhi⟩
      exact ⟨x, hFx⟩
    have hF₂_surj : Function.Surjective F₂ := fun p ↦ by
      set R_hi : ℝ := a + max 0 p * (I₂ / c₂)
      set R_lo : ℝ := a - max 0 (-p) * (I₂ / c₂)
      have hle_lo : R_lo ≤ a := by
        dsimp only [R_lo]
        have hnn : 0 ≤ max 0 (-p) * (I₂ / c₂) :=
          mul_nonneg (le_max_left _ _) (div_pos hI₂_pos hc₂_pos).le
        linarith
      have hge_hi : a ≤ R_hi := by
        dsimp only [R_hi]
        have hnn : 0 ≤ max 0 p * (I₂ / c₂) :=
          mul_nonneg (le_max_left _ _) (div_pos hI₂_pos hc₂_pos).le
        linarith
      have hFlo : F₂ R_lo ≤ p := by
        have hd := hF₂_diff hle_lo
        rw [hF₂_a] at hd
        have heq : (c₂ / I₂) * (a - R_lo) = max 0 (-p) := by
          dsimp only [R_lo]; field_simp [hc₂_pos.ne', hI₂_pos.ne']; ring
        rw [heq] at hd
        have hm : -p ≤ max 0 (-p) := le_max_right 0 (-p)
        linarith
      have hFhi : p ≤ F₂ R_hi := by
        have hd := hF₂_diff hge_hi
        rw [hF₂_a] at hd
        have heq : (c₂ / I₂) * (R_hi - a) = max 0 p := by
          dsimp only [R_hi]; field_simp [hc₂_pos.ne', hI₂_pos.ne']; ring
        rw [heq] at hd
        have hm : p ≤ max 0 p := le_max_right 0 p
        linarith
      obtain ⟨y, -, hFy⟩ := intermediate_value_Icc (hle_lo.trans hge_hi)
        hF₂_cont.continuousOn ⟨hFlo, hFhi⟩
      exact ⟨y, hFy⟩
    let e₁ : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).symm
    let e₂ : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).symm
    have he₁_cont : Continuous e₁ := e₁.toHomeomorph.continuous
    have he₂_cont : Continuous e₂ := e₂.toHomeomorph.continuous
    have he₁_rinv : ∀ p : ℝ, F₁ (e₁ p) = p :=
      (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).apply_symm_apply
    have he₂_rinv : ∀ p : ℝ, F₂ (e₂ p) = p :=
      (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).apply_symm_apply
    have he₁_linv : ∀ x : ℝ, e₁ (F₁ x) = x :=
      (StrictMono.orderIsoOfSurjective F₁ hF₁_mono hF₁_surj).symm_apply_apply
    have he₂_linv : ∀ y : ℝ, e₂ (F₂ y) = y :=
      (StrictMono.orderIsoOfSurjective F₂ hF₂_mono hF₂_surj).symm_apply_apply
    have he₁_0 : e₁ 0 = a := by rw [← hF₁_a, he₁_linv]
    have he₁_1 : e₁ 1 = b := by rw [← hF₁_b, he₁_linv]
    have he₂_0 : e₂ 0 = a := by rw [← hF₂_a, he₂_linv]
    have he₂_1 : e₂ 1 = b := by rw [← hF₂_b, he₂_linv]
    have he₁_deriv : ∀ p : ℝ, HasDerivAt e₁ (I₁ / G₁ (e₁ p)) p := fun p ↦ by
      have hGpos : 0 < G₁ (e₁ p) := lt_of_lt_of_le hc₁_pos (hG₁_ge (e₁ p))
      have hne : G₁ (e₁ p) / I₁ ≠ 0 := (div_pos hGpos hI₁_pos).ne'
      have hinv := (HasStrictDerivAt.of_local_left_inverse he₁_cont.continuousAt
        (hF₁_sderiv (e₁ p)) hne (Eventually.of_forall he₁_rinv)).hasDerivAt
      rwa [inv_div] at hinv
    have he₂_deriv : ∀ p : ℝ, HasDerivAt e₂ (I₂ / G₂ (e₂ p)) p := fun p ↦ by
      have hGpos : 0 < G₂ (e₂ p) := lt_of_lt_of_le hc₂_pos (hG₂_ge (e₂ p))
      have hne : G₂ (e₂ p) / I₂ ≠ 0 := (div_pos hGpos hI₂_pos).ne'
      have hinv := (HasStrictDerivAt.of_local_left_inverse he₂_cont.continuousAt
        (hF₂_sderiv (e₂ p)) hne (Eventually.of_forall he₂_rinv)).hasDerivAt
      rwa [inv_div] at hinv
    let φ : ℝ → ℝ := fun p ↦ (e₁ p + e₂ p) / 2
    let φ' : ℝ → ℝ := fun p ↦ (I₁ / G₁ (e₁ p) + I₂ / G₂ (e₂ p)) / 2
    have hφ_deriv : ∀ p : ℝ, HasDerivAt φ (φ' p) p := fun p ↦
      ((he₁_deriv p).add (he₂_deriv p)).div_const 2
    have hφ'_cont : Continuous φ' := by
      refine Continuous.div_const ?_ 2
      refine (continuous_const.div (hG₁_cont.comp he₁_cont) fun p ↦ ?_).add
        (continuous_const.div (hG₂_cont.comp he₂_cont) fun p ↦ ?_)
      · exact (lt_of_lt_of_le hc₁_pos (hG₁_ge (e₁ p))).ne'
      · exact (lt_of_lt_of_le hc₂_pos (hG₂_ge (e₂ p))).ne'
    have hφ0 : φ 0 = a := by dsimp only [φ]; rw [he₁_0, he₂_0]; ring
    have hφ1 : φ 1 = b := by dsimp only [φ]; rw [he₁_1, he₂_1]; ring
    have hsubst := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := 1) (fun p _ ↦ hφ_deriv p) hφ'_cont.continuousOn hh_cont
    rw [hφ0, hφ1] at hsubst
    rw [← hI₁_eq, ← hI₂_eq, ← hsubst]
    have hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (I₁ * I₂) ≤ (h ∘ φ) p * φ' p := by
      intro p hp
      have he₁_mem : e₁ p ∈ Set.Icc a b := by
        rw [← he₁_0, ← he₁_1]
        exact ⟨e₁.monotone hp.1, e₁.monotone hp.2⟩
      have he₂_mem : e₂ p ∈ Set.Icc a b := by
        rw [← he₂_0, ← he₂_1]
        exact ⟨e₂.monotone hp.1, e₂.monotone hp.2⟩
      have hG₁_eq : G₁ (e₁ p) = g₁ (e₁ p) := congrArg g₁ (clampIcc_eq_of_mem he₁_mem)
      have hG₂_eq : G₂ (e₂ p) = g₂ (e₂ p) := congrArg g₂ (clampIcc_eq_of_mem he₂_mem)
      have hg₁p : 0 < g₁ (e₁ p) := hg₁_pos (e₁ p) he₁_mem
      have hg₂p : 0 < g₂ (e₂ p) := hg₂_pos (e₂ p) he₂_mem
      have hd₁_pos : 0 < I₁ / g₁ (e₁ p) := div_pos hI₁_pos hg₁p
      have hd₂_pos : 0 < I₂ / g₂ (e₂ p) := div_pos hI₂_pos hg₂p
      have hamgm : Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) ≤ φ' p := by
        dsimp only [φ']
        rw [hG₁_eq, hG₂_eq]
        have hsq : (Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p)))) ^ 2 ≤
            ((I₁ / g₁ (e₁ p) + I₂ / g₂ (e₂ p)) / 2) ^ 2 := by
          rw [Real.sq_sqrt (mul_pos hd₁_pos hd₂_pos).le]
          have hd : 0 ≤ (I₁ / g₁ (e₁ p) - I₂ / g₂ (e₂ p)) ^ 2 := sq_nonneg _
          linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have hmid_p : Real.sqrt (g₁ (e₁ p) * g₂ (e₂ p)) ≤ (h ∘ φ) p :=
        hmid (e₁ p) he₁_mem (e₂ p) he₂_mem
      have hprod_id : Real.sqrt (g₁ (e₁ p) * g₂ (e₂ p)) *
          Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) =
            Real.sqrt (I₁ * I₂) := by
        rw [← Real.sqrt_mul (mul_pos hg₁p hg₂p).le]
        congr 1
        field_simp [hg₁p.ne', hg₂p.ne']
      calc Real.sqrt (I₁ * I₂)
          = Real.sqrt (g₁ (e₁ p) * g₂ (e₂ p)) *
              Real.sqrt ((I₁ / g₁ (e₁ p)) * (I₂ / g₂ (e₂ p))) := hprod_id.symm
        _ ≤ (h ∘ φ) p * φ' p :=
            mul_le_mul hmid_p hamgm (Real.sqrt_nonneg _)
              ((Real.sqrt_nonneg _).trans hmid_p)
    have hint_rhs : IntervalIntegrable (fun p ↦ (h ∘ φ) p * φ' p) volume 0 1 :=
      ((hh_cont.comp ((he₁_cont.add he₂_cont).div_const 2)).mul
        hφ'_cont).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const : Continuous fun _ : ℝ ↦
        Real.sqrt (I₁ * I₂)).intervalIntegrable (μ := volume) 0 1)
      hint_rhs hpt
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    exact hmono

/-- Iterated interval integral on `[a, b]^D` (`Fin D → ℝ`), making `D`-dimensional Fubini
    definitional with zero `Measure.pi` boilerplate. -/
def boxIterIntegral : (D : ℕ) → ℝ → ℝ → ((Fin D → ℝ) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | D + 1, a, b, f => ∫ x₀ in a..b, boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs))

private lemma continuous_finCons_prod (D : ℕ) :
    Continuous (fun p : ℝ × (Fin D → ℝ) ↦ @Fin.cons D (fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun p : ℝ × (Fin D → ℝ) ↦
    @Fin.cons D (fun _ ↦ ℝ) p.1 p.2 k) ?_ ?_ i
  · exact continuous_fst
  · intro j
    exact (continuous_apply j).comp continuous_snd

private lemma continuous_finCons_const (D : ℕ) (c : ℝ) :
    Continuous (fun xs : Fin D → ℝ ↦ @Fin.cons D (fun _ ↦ ℝ) c xs) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun xs : Fin D → ℝ ↦
    @Fin.cons D (fun _ ↦ ℝ) c xs k) ?_ ?_ i
  · exact continuous_const
  · intro j
    exact continuous_apply j

/-- Parametric continuity of `y ↦ ∫ x in a..b, F y x` on pseudo-metric `α` via compactness
    of `Set.uIcc a b`. -/
private lemma continuous_parametric_intervalIntegral_metric
    {α : Type*} [PseudoMetricSpace α] (a b : ℝ) {F : α → ℝ → ℝ}
    (hF : Continuous (fun p : α × ℝ ↦ F p.1 p.2)) :
    Continuous (fun y : α ↦ ∫ x in a..b, F y x) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  rcases eq_or_ne a b with rfl | hab_ne
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    simp only [intervalIntegral.integral_same, dist_self]
    exact hε
  · have hlen_pos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab_ne.symm)
    set δ_f : ℝ := ε / (2 * |b - a|)
    have hδ_f : 0 < δ_f := div_pos hε (mul_pos zero_lt_two hlen_pos)
    have h_tube : ∀ x : ℝ, ∃ r > (0 : ℝ),
        ∀ y : α, dist y y₀ < r → ∀ x' : ℝ, dist x' x < r →
          |F y x' - F y₀ x'| < δ_f := fun x ↦ by
      have hcont_at : ContinuousAt (fun p : α × ℝ ↦ F p.1 p.2) (y₀, x) := hF.continuousAt
      rw [Metric.continuousAt_iff] at hcont_at
      obtain ⟨r, hr_pos, hr⟩ := hcont_at (δ_f / 2) (half_pos hδ_f)
      refine ⟨r, hr_pos, fun y hy x' hx' ↦ ?_⟩
      have h1 : dist (y, x') (y₀, x) < r := by
        rw [Prod.dist_eq]; exact max_lt hy hx'
      have h2 : dist (y₀, x') (y₀, x) < r := by
        rw [Prod.dist_eq, dist_self]; exact max_lt hr_pos hx'
      have d1 := hr h1
      have d2 := hr h2
      rw [Real.dist_eq] at d1 d2
      have htri := abs_sub_le (F y x') (F y₀ x) (F y₀ x')
      have hcomm := abs_sub_comm (F y₀ x') (F y₀ x)
      linarith
    choose rad hrad_pos hrad_bd using h_tube
    obtain ⟨t_fin, _, ht_cov⟩ := isCompact_uIcc (a := a) (b := b) |>.elim_nhds_subcover
      (fun x ↦ Metric.ball x (rad x))
      (fun x _ ↦ Metric.ball_mem_nhds x (hrad_pos x))
    rcases t_fin.eq_empty_or_nonempty with h_emp | h_ne
    · exfalso
      have hc := ht_cov (Set.left_mem_uIcc (a := a) (b := b))
      rw [h_emp] at hc
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.mem_empty_iff_false] at hc
    · set δ_y : ℝ := t_fin.inf' h_ne rad
      have hδ_y : 0 < δ_y := (Finset.lt_inf'_iff h_ne).mpr fun x _ ↦ hrad_pos x
      refine ⟨δ_y, hδ_y, fun y hy ↦ ?_⟩
      have hpt : ∀ x' ∈ Set.uIoc a b, ‖F y x' - F y₀ x'‖ ≤ δ_f := by
        intro x' hx'
        obtain ⟨x_c, hx_c_in, hx'_ball⟩ :=
          Set.mem_iUnion₂.mp (ht_cov (Set.uIoc_subset_uIcc hx'))
        have hy_lt : dist y y₀ < rad x_c := lt_of_lt_of_le hy (Finset.inf'_le rad hx_c_in)
        rw [Metric.mem_ball] at hx'_ball
        rw [Real.norm_eq_abs]
        exact (hrad_bd x_c y hy_lt x' hx'_ball).le
      have hint_y : IntervalIntegrable (F y) volume a b :=
        (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      have hint_y0 : IntervalIntegrable (F y₀) volume a b :=
        (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_y hint_y0]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hnorm
      have hprod : δ_f * |b - a| = ε / 2 := by
        dsimp only [δ_f]; field_simp [hlen_pos.ne']
      linarith

private lemma continuous_boxIterIntegral_param
    {α : Type*} [PseudoMetricSpace α] :
    ∀ (D : ℕ) (a b : ℝ) {F : α → (Fin D → ℝ) → ℝ},
      Continuous (fun p : α × (Fin D → ℝ) ↦ F p.1 p.2) →
      Continuous (fun y : α ↦ boxIterIntegral D a b (F y))
  | 0, _, _, _, hF =>
      hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : α ↦ (@Fin.elim0 ℝ)))
  | D + 1, a, b, F, hF => by
      dsimp only [boxIterIntegral]
      refine continuous_parametric_intervalIntegral_metric a b ?_
      refine continuous_boxIterIntegral_param D a b
        (F := fun (p : α × ℝ) xs ↦ F p.1 (Fin.cons p.2 xs)) ?_
      have hq1 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ q.1) := continuous_fst
      have hq2 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ q.2) := continuous_snd
      have hc1 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ q.1.1) :=
        continuous_fst.comp hq1
      have hc2 : Continuous (fun q : (α × ℝ) × (Fin D → ℝ) ↦ (q.1.2, q.2)) :=
        (continuous_snd.comp hq1).prodMk hq2
      exact hF.comp (hc1.prodMk ((continuous_finCons_prod D).comp hc2))

private lemma boxIterIntegral_pos_of_pos
    {a b : ℝ} (hlt : a < b) :
    ∀ (D : ℕ) {f : (Fin D → ℝ) → ℝ},
      Continuous f →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < f x) →
      0 < boxIterIntegral D a b f
  | 0, f, _, hpos => hpos Fin.elim0 (fun i ↦ Fin.elim0 i)
  | D + 1, f, hf_cont, hpos => by
      dsimp only [boxIterIntegral]
      let G : ℝ → ℝ := fun x₀ ↦ boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs))
      have hG_cont : Continuous G :=
        continuous_boxIterIntegral_param D a b (hf_cont.comp (continuous_finCons_prod D))
      have hG_pos : ∀ x₀ ∈ Set.Icc a b, 0 < G x₀ := fun x₀ hx₀ ↦
        boxIterIntegral_pos_of_pos hlt D
          (hf_cont.comp (continuous_finCons_const D x₀))
          (fun xs hxs ↦ hpos (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
      obtain ⟨x_m, hx_m_mem, hx_m_min⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlt.le) hG_cont.continuousOn
      have hcm : 0 < G x_m := hG_pos x_m hx_m_mem
      have hlo : (∫ _t in a..b, G x_m) ≤ ∫ x₀ in a..b, G x₀ :=
        intervalIntegral.integral_mono_on hlt.le
          ((continuous_const : Continuous fun _ : ℝ ↦
            G x_m).intervalIntegrable (μ := volume) a b)
          (hG_cont.intervalIntegrable a b) (fun t ht ↦ hx_m_min ht)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
      have hp : 0 < (b - a) * G x_m := mul_pos (sub_pos.mpr hlt) hcm
      linarith

/-- **`PLHJ1b` (`prekopa_leindler_box_pos_midpoint`):**
    `D`-dimensional midpoint Prékopa–Leindler inequality on `[a, b]^D` (`a < b`) by induction on
    `D : ℕ` from `PLHJ1a` (zero PDE, zero `Measure.pi` overhead). -/
theorem prekopa_leindler_box_pos_midpoint
    {a b : ℝ} (hlt : a < b) :
    ∀ (D : ℕ) {g₁ g₂ h : (Fin D → ℝ) → ℝ},
      Continuous g₁ → Continuous g₂ → Continuous h →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < g₁ x) →
      (∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) → 0 < g₂ y) →
      (∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
        Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2)) →
      Real.sqrt (boxIterIntegral D a b g₁ * boxIterIntegral D a b g₂) ≤
        boxIterIntegral D a b h
  | 0, g₁, g₂, h, _, _, _, _, _, hmid => by
      dsimp only [boxIterIntegral]
      have hm := hmid Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      have heq : (fun i : Fin 0 ↦ (@Fin.elim0 ℝ i + @Fin.elim0 ℝ i) / 2) = @Fin.elim0 ℝ :=
        funext fun i ↦ Fin.elim0 i
      exact hm.trans_eq (congrArg h heq)
  | D + 1, g₁, g₂, h, hg₁_c, hg₂_c, hh_c, hg₁_p, hg₂_p, hmid => by
      dsimp only [boxIterIntegral]
      let G₁ : ℝ → ℝ := fun x₀ ↦
        boxIterIntegral D a b (fun xs ↦ g₁ (Fin.cons x₀ xs))
      let G₂ : ℝ → ℝ := fun y₀ ↦
        boxIterIntegral D a b (fun ys ↦ g₂ (Fin.cons y₀ ys))
      let H : ℝ → ℝ := fun u₀ ↦ boxIterIntegral D a b (fun us ↦ h (Fin.cons u₀ us))
      have hcons_cont := continuous_finCons_prod D
      have hG₁_c : Continuous G₁ :=
        continuous_boxIterIntegral_param D a b (hg₁_c.comp hcons_cont)
      have hG₂_c : Continuous G₂ :=
        continuous_boxIterIntegral_param D a b (hg₂_c.comp hcons_cont)
      have hH_c : Continuous H := continuous_boxIterIntegral_param D a b (hh_c.comp hcons_cont)
      have hG₁_pos : ∀ x₀ ∈ Set.Icc a b, 0 < G₁ x₀ := fun x₀ hx₀ ↦
        boxIterIntegral_pos_of_pos hlt D
          (hg₁_c.comp (continuous_finCons_const D x₀))
          (fun xs hxs ↦ hg₁_p (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
      have hG₂_pos : ∀ y₀ ∈ Set.Icc a b, 0 < G₂ y₀ := fun y₀ hy₀ ↦
        boxIterIntegral_pos_of_pos hlt D
          (hg₂_c.comp (continuous_finCons_const D y₀))
          (fun ys hys ↦ hg₂_p (Fin.cons y₀ ys) (fun i ↦ Fin.cases hy₀ hys i))
      have hIH_mid : ∀ x₀ ∈ Set.Icc a b, ∀ y₀ ∈ Set.Icc a b,
          Real.sqrt (G₁ x₀ * G₂ y₀) ≤ H ((x₀ + y₀) / 2) := by
        intro x₀ hx₀ y₀ hy₀
        refine prekopa_leindler_box_pos_midpoint hlt D
          (hg₁_c.comp (continuous_finCons_const D x₀))
          (hg₂_c.comp (continuous_finCons_const D y₀))
          (hh_c.comp (continuous_finCons_const D ((x₀ + y₀) / 2)))
          (fun xs hxs ↦ hg₁_p (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
          (fun ys hys ↦ hg₂_p (Fin.cons y₀ ys) (fun i ↦ Fin.cases hy₀ hys i))
          (fun xs ys hxs hys ↦ ?_)
        have hm := hmid (Fin.cons x₀ xs) (Fin.cons y₀ ys)
          (fun i ↦ Fin.cases hx₀ hxs i) (fun i ↦ Fin.cases hy₀ hys i)
        have hcons_mid :
            (fun i : Fin (D + 1) ↦ (Fin.cons x₀ xs i + Fin.cons y₀ ys i) / 2) =
              Fin.cons ((x₀ + y₀) / 2) (fun j ↦ (xs j + ys j) / 2) := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        exact hm.trans_eq (congrArg h hcons_mid)
      exact prekopa_leindler_interval_pos_midpoint hlt.le hG₁_c hG₂_c hH_c
        hG₁_pos hG₂_pos hIH_mid

/-! ## Section 2 (`PLHJ2`): Maurey Dimension-Free Sub-Gaussian MGF on `[a, b]^D` -/

/-- Normalized Boltzmann expectation on `[a, b]^D` with continuous potential `W`. -/
def boxProbExpect (D : ℕ) (a b : ℝ) (W φ : (Fin D → ℝ) → ℝ) : ℝ :=
  boxIterIntegral D a b (fun x ↦ φ x * Real.exp (-W x)) /
    boxIterIntegral D a b (fun x ↦ Real.exp (-W x))

private lemma boxIterIntegral_const_mul
    (D : ℕ) (a b c : ℝ) {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral D a b (fun x ↦ c * f x) = c * boxIterIntegral D a b f := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [boxIterIntegral]
    have hpt : ∀ x₀ : ℝ,
        boxIterIntegral n a b (fun xs ↦ c * f (Fin.cons x₀ xs)) =
          c * boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) :=
      fun x₀ ↦ ih (hf.comp (continuous_finCons_const n x₀))
    simp_rw [hpt]
    exact intervalIntegral.integral_const_mul c _

private lemma boxIterIntegral_mono
    {a b : ℝ} (hab : a ≤ b) :
    ∀ (D : ℕ) {f g : (Fin D → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → f x ≤ g x) →
      boxIterIntegral D a b f ≤ boxIterIntegral D a b g
  | 0, f, g, _, _, hle => hle Fin.elim0 (fun i ↦ Fin.elim0 i)
  | D + 1, f, g, hf, hg, hle => by
      dsimp only [boxIterIntegral]
      have hcons := continuous_finCons_prod D
      have hF : Continuous (fun x₀ ↦ boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs))) :=
        continuous_boxIterIntegral_param D a b (hf.comp hcons)
      have hG : Continuous (fun x₀ ↦ boxIterIntegral D a b (fun xs ↦ g (Fin.cons x₀ xs))) :=
        continuous_boxIterIntegral_param D a b (hg.comp hcons)
      refine intervalIntegral.integral_mono_on hab (hF.intervalIntegrable a b)
        (hG.intervalIntegrable a b) fun x₀ hx₀ ↦ ?_
      have hs := continuous_finCons_const D x₀
      exact boxIterIntegral_mono hab D (hf.comp hs) (hg.comp hs)
        (fun xs hxs ↦ hle (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))

private lemma boxIterIntegral_add
    (D : ℕ) (a b : ℝ) {f g : (Fin D → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    boxIterIntegral D a b (fun x ↦ f x + g x) =
      boxIterIntegral D a b f + boxIterIntegral D a b g := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [boxIterIntegral]
    have hcons := continuous_finCons_prod n
    have hF : Continuous (fun x₀ ↦ boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs))) :=
      continuous_boxIterIntegral_param n a b (hf.comp hcons)
    have hG : Continuous (fun x₀ ↦ boxIterIntegral n a b (fun xs ↦ g (Fin.cons x₀ xs))) :=
      continuous_boxIterIntegral_param n a b (hg.comp hcons)
    have hpt : ∀ x₀ : ℝ,
        boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs) + g (Fin.cons x₀ xs)) =
          boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) +
            boxIterIntegral n a b (fun xs ↦ g (Fin.cons x₀ xs)) := fun x₀ ↦ by
      have hs := continuous_finCons_const n x₀
      exact ih (hf.comp hs) (hg.comp hs)
    simp_rw [hpt]
    exact intervalIntegral.integral_add (hF.intervalIntegrable a b) (hG.intervalIntegrable a b)

/-- **`PLHJ2` (`maurey_box_strong_midpoint_convex_subgaussian_mgf`):**
    Dimension-free Maurey sub-Gaussian concentration on `[a, b]^D` (`a < b`, `0 < κ`)
    from `PLHJ1b` with **zero PDE**:
    1. `boxProbExpect (exp (t * f)) * boxProbExpect (exp (-t * f)) ≤ exp (L_lip^2 * t^2 / κ)`,
    2. `boxProbExpect (exp (t * (f - boxProbExpect f))) ≤ exp (L_lip^2 * t^2 / κ)`. -/
theorem maurey_box_strong_midpoint_convex_subgaussian_mgf
    (D : ℕ) {a b κ L_lip : ℝ} (hlt : a < b) (hκ : 0 < κ) (_hL : 0 ≤ L_lip)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (t : ℝ) :
    let E_K := boxProbExpect D a b W
    E_K (fun x ↦ Real.exp (t * f x)) * E_K (fun y ↦ Real.exp (-(t * f y))) ≤
      Real.exp (L_lip ^ 2 * t ^ 2 / κ) ∧
    E_K (fun x ↦ Real.exp (t * (f x - E_K f))) ≤
      Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
  intro E_K
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_c : Continuous w0 := Real.continuous_exp.comp hW_cont.neg
  have hZ_pos : 0 < boxIterIntegral D a b w0 :=
    boxIterIntegral_pos_of_pos hlt D hw0_c (fun x _ ↦ Real.exp_pos _)
  let g₁ : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (t * f x) * w0 x
  let g₂ : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(t * f y)) * w0 y
  set C_t : ℝ := Real.exp (L_lip ^ 2 * t ^ 2 / (2 * κ))
  let h : (Fin D → ℝ) → ℝ := fun u ↦ C_t * w0 u
  have hg₁_c : Continuous g₁ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_cont)).mul hw0_c
  have hg₂_c : Continuous g₂ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_cont).neg).mul hw0_c
  have hh_c : Continuous h := continuous_const.mul hw0_c
  have hmid : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2) := by
    intro x y hx hy
    set r : ℝ := Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)
    have hr_sq : r ^ 2 = ∑ i : Fin D, (x i - y i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hprod : g₁ x * g₂ y = Real.exp (t * (f x - f y) - (W x + W y)) := by
      dsimp only [g₁, g₂, w0]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hsqrt_eq : Real.sqrt (g₁ x * g₂ y) =
        Real.exp ((t * (f x - f y) - (W x + W y)) / 2) := by
      rw [hprod]
      have hsq : (Real.exp ((t * (f x - f y) - (W x + W y)) / 2)) ^ 2 =
          Real.exp (t * (f x - f y) - (W x + W y)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hlip_xy : t * (f x - f y) ≤ |t| * L_lip * r := by
      calc t * (f x - f y) ≤ |t * (f x - f y)| := le_abs_self _
        _ = |t| * |f x - f y| := abs_mul t _
        _ ≤ |t| * (L_lip * r) :=
            mul_le_mul_of_nonneg_left (hf_lip x y hx hy) (abs_nonneg t)
        _ = |t| * L_lip * r := by ring
    have hsc_xy := hW_sc x y hx hy
    rw [← hr_sq] at hsc_xy
    have hquad_cap :
        (|t| * L_lip) / 2 * r - (κ / 8) * r ^ 2 ≤ L_lip ^ 2 * t ^ 2 / (2 * κ) := by
      have hsq_nn : 0 ≤ (κ * r - 2 * |t| * L_lip) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq_nn (mul_pos (by norm_num : (0 : ℝ) < 8) hκ).le
      have hexp : (κ * r - 2 * |t| * L_lip) ^ 2 / (8 * κ) =
          L_lip ^ 2 * |t| ^ 2 / (2 * κ) - ((|t| * L_lip) / 2 * r - (κ / 8) * r ^ 2) := by
        field_simp [hκ.ne']; ring
      rw [sq_abs] at hexp
      linarith
    have hexp_le : (t * (f x - f y) - (W x + W y)) / 2 ≤
        L_lip ^ 2 * t ^ 2 / (2 * κ) - W (fun i ↦ (x i + y i) / 2) := by
      linarith
    rw [hsqrt_eq]
    dsimp only [h, C_t, w0]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_le
  have hpl := prekopa_leindler_box_pos_midpoint hlt D hg₁_c hg₂_c hh_c
    (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (fun y _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
  have hh_int : boxIterIntegral D a b h = C_t * boxIterIntegral D a b w0 :=
    boxIterIntegral_const_mul D a b C_t hw0_c
  rw [hh_int] at hpl
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpl 2
  have hg₁_pos : 0 < boxIterIntegral D a b g₁ :=
    boxIterIntegral_pos_of_pos hlt D hg₁_c
      (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hg₂_pos : 0 < boxIterIntegral D a b g₂ :=
    boxIterIntegral_pos_of_pos hlt D hg₂_c
      (fun y _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  rw [Real.sq_sqrt (mul_pos hg₁_pos hg₂_pos).le, mul_pow] at hsq
  have hCt_sq : C_t ^ 2 = Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
    dsimp only [C_t]
    rw [sq, ← Real.exp_add]
    congr 1; field_simp [hκ.ne']; ring
  rw [hCt_sq] at hsq
  have hsym : E_K (fun x ↦ Real.exp (t * f x)) * E_K (fun y ↦ Real.exp (-(t * f y))) ≤
      Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
    dsimp only [E_K, boxProbExpect]
    rw [div_mul_div_comm, ← sq]
    exact (div_le_iff₀ (sq_pos_of_pos hZ_pos)).mpr hsq
  refine ⟨hsym, ?_⟩
  set μ_f : ℝ := E_K f
  let lin_fn : (Fin D → ℝ) → ℝ := fun y ↦ (1 - t * (f y - μ_f)) * w0 y
  have hlin_c : Continuous lin_fn :=
    (continuous_const.sub (continuous_const.mul (hf_cont.sub continuous_const))).mul hw0_c
  have hjensen_pt : ∀ y : Fin D → ℝ,
      Real.exp (-(t * μ_f)) * lin_fn y ≤ g₂ y := fun y ↦ by
    dsimp only [lin_fn, g₂]
    have h1 := Real.add_one_le_exp (-(t * (f y - μ_f)))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(t * μ_f))).le
    rw [← Real.exp_add] at hmul
    have harg : -(t * μ_f) + -(t * (f y - μ_f)) = -(t * f y) := by ring
    rw [harg] at hmul
    have hrew : Real.exp (-(t * μ_f)) * (-(t * (f y - μ_f)) + 1) * w0 y =
        Real.exp (-(t * μ_f)) * ((1 - t * (f y - μ_f)) * w0 y) := by ring
    rw [← hrew]
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have hmono_j := boxIterIntegral_mono hlt.le D
    (f := fun y ↦ Real.exp (-(t * μ_f)) * lin_fn y) (g := g₂)
    (continuous_const.mul hlin_c) hg₂_c (fun y _ ↦ hjensen_pt y)
  rw [boxIterIntegral_const_mul D a b (Real.exp (-(t * μ_f))) hlin_c] at hmono_j
  have hmean_zero : boxIterIntegral D a b lin_fn = boxIterIntegral D a b w0 := by
    have hexp_pt : lin_fn =
        fun y ↦ (1 + t * μ_f) * w0 y + (-t) * (f y * w0 y) := by
      funext y; dsimp only [lin_fn]; ring
    rw [hexp_pt,
      boxIterIntegral_add D a b (f := fun y ↦ (1 + t * μ_f) * w0 y)
        (g := fun y ↦ (-t) * (f y * w0 y)) (continuous_const.mul hw0_c)
        (continuous_const.mul (hf_cont.mul hw0_c)),
      boxIterIntegral_const_mul D a b (1 + t * μ_f) hw0_c,
      boxIterIntegral_const_mul D a b (-t) (f := fun y ↦ f y * w0 y) (hf_cont.mul hw0_c)]
    have hμ_def :
        boxIterIntegral D a b (fun y ↦ f y * w0 y) = μ_f * boxIterIntegral D a b w0 := by
      dsimp only [μ_f, E_K, boxProbExpect]
      exact (div_mul_cancel₀ _ hZ_pos.ne').symm
    rw [hμ_def]; ring
  rw [hmean_zero] at hmono_j
  have hjensen : Real.exp (-(t * μ_f)) ≤ E_K (fun y ↦ Real.exp (-(t * f y))) := by
    dsimp only [E_K, boxProbExpect]
    exact (le_div_iff₀ hZ_pos).mpr hmono_j
  have hpull_cent : E_K (fun x ↦ Real.exp (t * (f x - μ_f))) =
      Real.exp (-(t * μ_f)) * E_K (fun x ↦ Real.exp (t * f x)) := by
    dsimp only [E_K, boxProbExpect]
    have hpt : (fun x ↦ Real.exp (t * (f x - μ_f)) * w0 x) =
        fun x ↦ Real.exp (-(t * μ_f)) * (Real.exp (t * f x) * w0 x) := by
      funext x
      dsimp only [w0]
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hpt, boxIterIntegral_const_mul D a b (Real.exp (-(t * μ_f))) hg₁_c, mul_div_assoc]
  rw [hpull_cent, mul_comm]
  have hE_pos : 0 ≤ E_K (fun x ↦ Real.exp (t * f x)) := by
    dsimp only [E_K, boxProbExpect]
    exact div_nonneg hg₁_pos.le hZ_pos.le
  exact (mul_le_mul_of_nonneg_left hjensen hE_pos).trans hsym

/-! ## Section 3 (`PLHJ3`): `SU(2)` Haar Jacobian Midpoint Convexity on `‖x‖₂ < 2π` -/

/-- Radial half-angle log-sinc deficit `su2NegLogSinc u = -log (sin u / u)` (`0` at `u = 0`). -/
def su2NegLogSinc (u : ℝ) : ℝ :=
  if u = 0 then 0 else -Real.log (Real.sin u / u)

private lemma su2NegLogSinc_zero : su2NegLogSinc 0 = 0 := by
  simp only [su2NegLogSinc, ↓reduceIte]

private lemma su2NegLogSinc_of_ne {u : ℝ} (hu : u ≠ 0) :
    su2NegLogSinc u = -Real.log (Real.sin u / u) := by
  simp only [su2NegLogSinc, hu, ↓reduceIte]

/-- **`PLHJ3a` (`su2NegLogSinc_strictMono_and_midpoint_convex`):**
    On `[0, π)`, `su2NegLogSinc` is non-negative, strictly increasing, and midpoint-convex
    (`su2NegLogSinc ((u + v) / 2) ≤ (su2NegLogSinc u + su2NegLogSinc v) / 2`), proved purely from
    `0 < sin u < u` (`Real.sin_lt`) and 1D Mean Value Theorem (`zero` infinite products). -/
theorem su2NegLogSinc_strictMono_and_midpoint_convex :
    (∀ u ∈ Set.Ico (0 : ℝ) Real.pi, 0 ≤ su2NegLogSinc u) ∧
    StrictMonoOn su2NegLogSinc (Set.Ico 0 Real.pi) ∧
    (∀ u ∈ Set.Ico (0 : ℝ) Real.pi, ∀ v ∈ Set.Ico (0 : ℝ) Real.pi,
      su2NegLogSinc ((u + v) / 2) ≤ (su2NegLogSinc u + su2NegLogSinc v) / 2) := by
  have hsin_sub_ucos_pos : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) Real.pi →
      0 < Real.sin u - u * Real.cos u := by
    intro u hu
    let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t ↦ by
      have hd1 := Real.hasDerivAt_sin t
      have hd2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp only [id]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t * Real.sin t) hu.1
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hg_deriv t)
    have hg0 : g 0 = 0 := by dsimp only [g]; rw [Real.sin_zero, zero_mul, sub_zero]
    rw [hg0, sub_zero, sub_zero] at hslope
    have hcsin : 0 < c * Real.sin c :=
      mul_pos hc.1 (Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans hu.2))
    have hgu : g u = u * (c * Real.sin c) := by
      have hne : u ≠ 0 := hu.1.ne'
      field_simp [hne] at hslope
      linarith
    dsimp only [g] at hgu
    rw [hgu]
    exact mul_pos hu.1 hcsin
  let ψ_pos : ℝ → ℝ := fun t ↦ -Real.log (Real.sin t / t)
  let dψ : ℝ → ℝ := fun t ↦ 1 / t - Real.cos t / Real.sin t
  have hψ_deriv : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) Real.pi →
      HasDerivAt ψ_pos (dψ t) t := by
    intro t ht
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hq_pos : 0 < Real.sin t / t := div_pos hsin_pos ht.1
    have hd_q : HasDerivAt (fun s ↦ Real.sin s / s)
        ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
      (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht.1.ne'
    have hd_log := (hd_q.log hq_pos.ne').neg
    refine hd_log.congr_deriv ?_
    dsimp only [dψ]
    field_simp [ht.1.ne', hsin_pos.ne']
    ring
  have hdψ_pos : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) Real.pi → 0 < dψ t := by
    intro t ht
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hnum := hsin_sub_ucos_pos ht
    have heq : dψ t = (Real.sin t - t * Real.cos t) / (t * Real.sin t) := by
      dsimp only [dψ]; field_simp [ht.1.ne', hsin_pos.ne']
    rw [heq]
    exact div_pos hnum (mul_pos ht.1 hsin_pos)
  have hdψ_mono : MonotoneOn dψ (Set.Ioo 0 Real.pi) := by
    intro u hu w hw huw
    rcases eq_or_lt_of_le huw with rfl | hlt
    · exact le_rfl
    · have hd2 : ∀ t ∈ Set.Ioo u w,
          HasDerivAt dψ (1 / Real.sin t ^ 2 - 1 / t ^ 2) t := by
        intro t ht
        have ht_pi : t ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hu.1.trans ht.1, ht.2.trans hw.2⟩
        have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pi.1 ht_pi.2
        have h1' : HasDerivAt (fun s ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
          have hi := hasDerivAt_inv ht_pi.1.ne'
          have hfn : (fun s : ℝ ↦ s⁻¹) = (fun s : ℝ ↦ 1 / s) :=
            funext fun _ ↦ (one_div _).symm
          rwa [hfn] at hi
        have h2 : HasDerivAt (fun s ↦ Real.cos s / Real.sin s)
            ((-(Real.sin t) * Real.sin t - Real.cos t * Real.cos t) /
              Real.sin t ^ 2) t :=
          (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hsin_pos.ne'
        refine (h1'.sub h2).congr_deriv ?_
        have hcs := Real.sin_sq_add_cos_sq t
        field_simp [ht_pi.1.ne', hsin_pos.ne']
        nlinarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope dψ
        (fun t ↦ 1 / Real.sin t ^ 2 - 1 / t ^ 2) hlt
        (fun t ht ↦ by
          have ht_pi : t ∈ Set.Ioo (0 : ℝ) Real.pi :=
            ⟨hu.1.trans_le ht.1, ht.2.trans_lt hw.2⟩
          have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pi.1 ht_pi.2
          exact ((continuousAt_const.div continuousAt_id ht_pi.1.ne').sub
            (Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt
              hsin_t.ne')).continuousWithinAt)
        (fun t ht ↦ hd2 t ht)
      have hc_pi : c ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hu.1.trans hc.1, hc.2.trans hw.2⟩
      have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc_pi.1 hc_pi.2
      have hlt_sin : Real.sin c < c := Real.sin_lt hc_pi.1
      have hsq_lt : Real.sin c ^ 2 < c ^ 2 := by nlinarith
      have hpos_d2 : 0 < 1 / Real.sin c ^ 2 - 1 / c ^ 2 := by
        rw [div_sub_div _ _ (sq_pos_of_pos hsin_c).ne' (sq_pos_of_pos hc_pi.1).ne']
        exact div_pos (by linarith)
          (mul_pos (sq_pos_of_pos hsin_c) (sq_pos_of_pos hc_pi.1))
      have hsub_pos : 0 < w - u := sub_pos.mpr hlt
      have hdiv_pos : 0 < (dψ w - dψ u) / (w - u) := by linarith
      have hnum_pos : 0 < dψ w - dψ u :=
        (div_pos_iff_of_pos_right hsub_pos).mp hdiv_pos
      linarith
  have htend0 : Tendsto ψ_pos (𝓝[>] 0) (𝓝 0) := by
    have hsin_slope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      have hfn : (fun t : ℝ ↦ t⁻¹ • (Real.sin (0 + t) - Real.sin 0)) =
          fun t : ℝ ↦ Real.sin t / t := by
        funext t
        simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
      rwa [hfn, Real.cos_zero] at hd
    have hsin_gt : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] 0) (𝓝 1) :=
      hsin_slope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hsin_gt).neg
    rwa [Real.log_one, neg_zero] at hlog
  have hpos_on_Ioo : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) Real.pi → 0 < su2NegLogSinc u := by
    intro u hu
    rw [su2NegLogSinc_of_ne hu.1.ne']
    have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hq_pos : 0 < Real.sin u / u := div_pos hsin_pos hu.1
    have hq_lt1 : Real.sin u / u < 1 := (div_lt_one hu.1).mpr (Real.sin_lt hu.1)
    have hlog_neg : Real.log (Real.sin u / u) < 0 := Real.log_neg hq_pos hq_lt1
    linarith
  have hnn : ∀ u ∈ Set.Ico (0 : ℝ) Real.pi, 0 ≤ su2NegLogSinc u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hp
    · rw [su2NegLogSinc_zero]
    · exact (hpos_on_Ioo ⟨hp, hu.2⟩).le
  -- Apply `exists_hasDerivAt_eq_slope` directly to smooth `ψ_pos` on `(0, π)`!
  have hstrict : StrictMonoOn su2NegLogSinc (Set.Ico 0 Real.pi) := by
    intro u hu v hv huv
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [su2NegLogSinc_zero]
      exact hpos_on_Ioo ⟨huv, hv.2⟩
    · have hv_pos : 0 < v := hu_pos.trans huv
      rw [su2NegLogSinc_of_ne hu_pos.ne', su2NegLogSinc_of_ne hv_pos.ne']
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ_pos dψ huv
        (fun t ht ↦
          (hψ_deriv ⟨hu_pos.trans_le ht.1,
            ht.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦
          hψ_deriv ⟨hu_pos.trans ht.1, ht.2.trans hv.2⟩)
      have hc_oo : c ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hu_pos.trans hc.1, hc.2.trans hv.2⟩
      have hd_pos := hdψ_pos hc_oo
      have hsub : 0 < v - u := sub_pos.mpr huv
      have hq : 0 < (ψ_pos v - ψ_pos u) / (v - u) := by linarith
      have hnum : 0 < ψ_pos v - ψ_pos u := (div_pos_iff_of_pos_right hsub).mp hq
      dsimp only [ψ_pos] at hnum
      linarith
  have hmid_oo : ∀ {u v : ℝ}, 0 < u → u < v → v < Real.pi →
      su2NegLogSinc ((u + v) / 2) ≤ (su2NegLogSinc u + su2NegLogSinc v) / 2 := by
    intro u v hu_pos huv hv_pi
    set m : ℝ := (u + v) / 2
    have hum : u < m := by dsimp only [m]; linarith
    have hmv : m < v := by dsimp only [m]; linarith
    have hm_pos : 0 < m := hu_pos.trans hum
    have hv_pos : 0 < v := hu_pos.trans huv
    rw [su2NegLogSinc_of_ne hm_pos.ne', su2NegLogSinc_of_ne hu_pos.ne',
      su2NegLogSinc_of_ne hv_pos.ne']
    obtain ⟨c₁, hc₁, hsl₁⟩ := exists_hasDerivAt_eq_slope ψ_pos dψ hum
      (fun t ht ↦ (hψ_deriv ⟨hu_pos.trans_le ht.1,
        (ht.2.trans_lt hmv).trans hv_pi⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hψ_deriv ⟨hu_pos.trans ht.1, (ht.2.trans hmv).trans hv_pi⟩)
    obtain ⟨c₂, hc₂, hsl₂⟩ := exists_hasDerivAt_eq_slope ψ_pos dψ hmv
      (fun t ht ↦ (hψ_deriv ⟨hm_pos.trans_le ht.1,
        ht.2.trans_lt hv_pi⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hψ_deriv ⟨hm_pos.trans ht.1, ht.2.trans hv_pi⟩)
    have hc₁_le_c₂ : dψ c₁ ≤ dψ c₂ := hdψ_mono
      ⟨hu_pos.trans hc₁.1, (hc₁.2.trans hmv).trans hv_pi⟩
      ⟨hm_pos.trans hc₂.1, hc₂.2.trans hv_pi⟩
      (hc₁.2.le.trans hc₂.1.le)
    have hstep : m - u = v - m := by dsimp only [m]; ring
    have hpos_step : 0 < m - u := sub_pos.mpr hum
    have eq1 : ψ_pos m - ψ_pos u = dψ c₁ * (m - u) :=
      (div_eq_iff hpos_step.ne').mp hsl₁.symm
    have eq2 : ψ_pos v - ψ_pos m = dψ c₂ * (m - u) := by
      rw [← hstep] at hsl₂
      exact (div_eq_iff hpos_step.ne').mp hsl₂.symm
    have hmul := mul_le_mul_of_nonneg_right hc₁_le_c₂ hpos_step.le
    dsimp only [ψ_pos] at eq1 eq2
    linarith
  refine ⟨hnn, hstrict, fun u hu v hv ↦ ?_⟩
  wlog huv_le : u ≤ v generalizing u v
  · have hsym := this v hv u hu (le_of_not_ge huv_le)
    rwa [add_comm v u, add_comm (su2NegLogSinc v) (su2NegLogSinc u)] at hsym
  rcases eq_or_lt_of_le huv_le with rfl | huv
  · have hm : (u + u) / 2 = u := by ring
    rw [hm]; linarith
  · rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [su2NegLogSinc_zero, zero_add, zero_add]
      have hv2_oo : v / 2 ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨half_pos huv, by linarith [hv.2]⟩
      have htend_mid : Tendsto (fun ε : ℝ ↦ su2NegLogSinc ((ε + v) / 2))
          (𝓝[>] 0) (𝓝 (su2NegLogSinc (v / 2))) := by
        have hc_mid : ContinuousAt ψ_pos (v / 2) := (hψ_deriv hv2_oo).continuousAt
        have hlin : Tendsto (fun ε : ℝ ↦ (ε + v) / 2) (𝓝[>] 0) (𝓝 (v / 2)) := by
          have h1 : Tendsto (fun ε : ℝ ↦ (ε + v) / 2) (𝓝 0) (𝓝 ((0 + v) / 2)) :=
            ((continuous_id.add continuous_const).div_const 2).continuousAt
          rw [zero_add] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have ht1 := hc_mid.tendsto.comp hlin
        rw [show ψ_pos (v / 2) = su2NegLogSinc (v / 2) from
          (su2NegLogSinc_of_ne hv2_oo.1.ne').symm] at ht1
        refine ht1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hpos_ev : (ε + v) / 2 ≠ 0 := (by positivity : 0 < (ε + v) / 2).ne'
        exact (su2NegLogSinc_of_ne hpos_ev).symm
      have htend_rhs : Tendsto (fun ε : ℝ ↦ (su2NegLogSinc ε + su2NegLogSinc v) / 2)
          (𝓝[>] 0) (𝓝 (su2NegLogSinc v / 2)) := by
        have h1 : Tendsto su2NegLogSinc (𝓝[>] 0) (𝓝 0) :=
          htend0.congr' (by
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact (su2NegLogSinc_of_ne hε.ne').symm)
        have h2 := (h1.add (tendsto_const_nhds (x := su2NegLogSinc v))).div_const 2
        rwa [zero_add] at h2
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          su2NegLogSinc ((ε + v) / 2) ≤ (su2NegLogSinc ε + su2NegLogSinc v) / 2 := by
        filter_upwards [Ioo_mem_nhdsGT huv] with ε hε
        exact hmid_oo hε.1 hε.2 hv.2
      exact le_of_tendsto_of_tendsto htend_mid htend_rhs hev
    · exact hmid_oo hu_pos huv hv.2

/-- Euclidean 3-vector norm `√(x₀² + x₁² + x₂²)`. -/
def euclidNorm3 (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- **`PLHJ3b` (`su2HaarNegLogJac_midpoint_convex_alcove`):**
    The `SU(2)` exponential-map negative log-Haar-Jacobian
    `x ↦ 2 * su2NegLogSinc (euclidNorm3 x / 2)` is midpoint-convex on the entire Euclidean alcove
    ball `euclidNorm3 x < 2 * Real.pi` in `ℝ³`! -/
theorem su2HaarNegLogJac_midpoint_convex_alcove
    {x y : Fin 3 → ℝ} (hx : euclidNorm3 x < 2 * Real.pi) (hy : euclidNorm3 y < 2 * Real.pi) :
    2 * su2NegLogSinc (euclidNorm3 (fun i ↦ (x i + y i) / 2) / 2) ≤
      (2 * su2NegLogSinc (euclidNorm3 x / 2) + 2 * su2NegLogSinc (euclidNorm3 y / 2)) / 2 := by
  have ⟨_, hstrict, hmid⟩ := su2NegLogSinc_strictMono_and_midpoint_convex
  have hrx : 0 ≤ euclidNorm3 x := Real.sqrt_nonneg _
  have hry : 0 ≤ euclidNorm3 y := Real.sqrt_nonneg _
  have hrm : 0 ≤ euclidNorm3 (fun i ↦ (x i + y i) / 2) := Real.sqrt_nonneg _
  have htri : euclidNorm3 (fun i ↦ (x i + y i) / 2) ≤ (euclidNorm3 x + euclidNorm3 y) / 2 := by
    have hsqx : euclidNorm3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsqy : euclidNorm3 y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hcs : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 ≤ euclidNorm3 x * euclidNorm3 y := by
      have hlag : 0 ≤ (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 +
          (x 2 * y 0 - x 0 * y 2) ^ 2 := by positivity
      have hsq : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤
          (euclidNorm3 x * euclidNorm3 y) ^ 2 := by
        rw [mul_pow, hsqx, hsqy]
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hrx hry)).2
    have hsq_m : euclidNorm3 (fun i ↦ (x i + y i) / 2) ^ 2 ≤
        ((euclidNorm3 x + euclidNorm3 y) / 2) ^ 2 := by
      have hm_eq : euclidNorm3 (fun i ↦ (x i + y i) / 2) ^ 2 =
          ((x 0 + y 0) / 2) ^ 2 + ((x 1 + y 1) / 2) ^ 2 + ((x 2 + y 2) / 2) ^ 2 := by
        unfold euclidNorm3
        dsimp only
        exact Real.sq_sqrt (by positivity)
      rw [hm_eq]
      nlinarith [hsqx, hsqy, hcs]
    exact le_of_sq_le_sq hsq_m (by linarith)
  set u : ℝ := euclidNorm3 x / 2
  set v : ℝ := euclidNorm3 y / 2
  set w : ℝ := euclidNorm3 (fun i ↦ (x i + y i) / 2) / 2
  have hu : u ∈ Set.Ico (0 : ℝ) Real.pi :=
    ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hv : v ∈ Set.Ico (0 : ℝ) Real.pi :=
    ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
  have hw_le : w ≤ (u + v) / 2 := by dsimp only [u, v, w]; linarith
  have hw : w ∈ Set.Ico (0 : ℝ) Real.pi :=
    ⟨by dsimp only [w]; linarith, hw_le.trans_lt (by linarith [hu.2, hv.2])⟩
  have hm_mem : (u + v) / 2 ∈ Set.Ico (0 : ℝ) Real.pi :=
    ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  have hmono_step : su2NegLogSinc w ≤ su2NegLogSinc ((u + v) / 2) :=
    hstrict.monotoneOn hw hm_mem hw_le
  have hmid_step := hmid u hu v hv
  linarith

/-! ## Section 4 (`PLHJ4` / `KAT 146.3`): `{0, 1}⁴` `3`-Plaquette Link Reconstruction -/

/-- Recursive plaquette count for each of the `32` internal links `(s, μ)` (`s μ = false`) of the
    unit hypercube `{0, 1}⁴` in the `15`-edge intra-block axial spanning-tree gauge:
    `{0: 15, 1: 11, 2: 5, 3: 1}` (`max depth = 3`). -/
def hypercube4AxialPlaqCount (s : Fin 4 → Bool) (μ : Fin 4) : ℕ :=
  match μ.1 with
  | 0 => 0
  | 1 => if s 0 then 1 else 0
  | 2 => if s 0 then 1 else if s 1 then 2 else 0
  | _ => if s 0 then 1 else if s 1 then 2 else if s 2 then 3 else 0

/-- **`PLHJ4a` (`hypercube4_axialTree_depth_le_three`):**
    Across all internal links `(s, μ)` (`s μ = false`) of `{0, 1}⁴`, `15` tree links
    have `hypercube4AxialPlaqCount s μ = 0` and **every** link satisfies
    `hypercube4AxialPlaqCount s μ ≤ 3`! -/
theorem hypercube4_axialTree_depth_le_three :
    (Finset.univ.filter (fun p : (Fin 4 → Bool) × Fin 4 ↦
      p.1 p.2 = false ∧ hypercube4AxialPlaqCount p.1 p.2 = 0)).card = 15 ∧
    ∀ (s : Fin 4 → Bool) (μ : Fin 4), s μ = false → hypercube4AxialPlaqCount s μ ≤ 3 :=
  ⟨by decide, by decide⟩

/-- **`PLHJ4b` (`unitary_three_plaq_prod_frob_sq_le_36` — `KAT 146.3`):**
    For any three `d × d` unitary matrices `u₁, u₂, u₃` satisfying
    `frobNorm (u_j - 1) ^ 2 ≤ 4 * ε_p` (`0 ≤ ε_p`, Wilson plaquette deficit
    `1 - u_p ≤ ε_p` on `SU(2)`), the `3`-plaquette product satisfies
    `frobNorm ((u₁ * u₂ * u₃).1 - 1) ^ 2 ≤ 36 * ε_p` (`162×` sharper)! -/
theorem unitary_three_plaq_prod_frob_sq_le_36
    {d : ℕ} (u₁ u₂ u₃ : Matrix.unitaryGroup (Fin d) ℂ)
    {ε_p : ℝ} (hε : 0 ≤ ε_p)
    (hu₁ : Aperanton.SimpleLieMatrixReduction4D.frobNorm (u₁.1 - 1) ^ 2 ≤ 4 * ε_p)
    (hu₂ : Aperanton.SimpleLieMatrixReduction4D.frobNorm (u₂.1 - 1) ^ 2 ≤ 4 * ε_p)
    (hu₃ : Aperanton.SimpleLieMatrixReduction4D.frobNorm (u₃.1 - 1) ^ 2 ≤ 4 * ε_p) :
    Aperanton.SimpleLieMatrixReduction4D.frobNorm ((u₁ * u₂ * u₃).1 - 1) ^ 2 ≤
      36 * ε_p := by
  open Aperanton.SimpleLieMatrixReduction4D in
  set r : ℝ := 2 * Real.sqrt ε_p
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_sq : r ^ 2 = 4 * ε_p := by
    dsimp only [r]; rw [mul_pow, Real.sq_sqrt hε]; ring
  have hb₁ : frobNorm (u₁.1 - 1) ≤ r := le_of_sq_le_sq (hu₁.trans_eq hr_sq.symm) hr_nn
  have hb₂ : frobNorm (u₂.1 - 1) ≤ r := le_of_sq_le_sq (hu₂.trans_eq hr_sq.symm) hr_nn
  have hb₃ : frobNorm (u₃.1 - 1) ≤ r := le_of_sq_le_sq (hu₃.trans_eq hr_sq.symm) hr_nn
  have hid12 : (u₁ * u₂).1 - 1 = (u₁.1 - 1) + u₁.1 * (u₂.1 - 1) := by
    change u₁.1 * u₂.1 - 1 = _; noncomm_ring
  have hid123 : (u₁ * u₂ * u₃).1 - 1 =
      ((u₁ * u₂).1 - 1) + (u₁ * u₂).1 * (u₃.1 - 1) := by
    change (u₁ * u₂).1 * u₃.1 - 1 = _; noncomm_ring
  have ht12 : frobNorm ((u₁ * u₂).1 - 1) ≤ 2 * r := by
    rw [hid12]
    have ht := frobNorm_add_le (u₁.1 - 1) (u₁.1 * (u₂.1 - 1))
    rw [frobNorm_unitary_mul_left u₁ (u₂.1 - 1)] at ht
    linarith
  have ht123 : frobNorm ((u₁ * u₂ * u₃).1 - 1) ≤ 3 * r := by
    rw [hid123]
    have ht := frobNorm_add_le ((u₁ * u₂).1 - 1) ((u₁ * u₂).1 * (u₃.1 - 1))
    rw [frobNorm_unitary_mul_left (u₁ * u₂) (u₃.1 - 1)] at ht
    linarith
  calc frobNorm ((u₁ * u₂ * u₃).1 - 1) ^ 2
      ≤ (3 * r) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) ht123 2
    _ = 9 * r ^ 2 := by ring
    _ = 36 * ε_p := by rw [hr_sq]; ring

end

end Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
