/-
  Aperanton.MidpointBrascampLiebMarginalDefect4D
  The midpoint defect of an effective potential from three separate facts: the fibre at the
  midpoint is strongly convex, the density has a defect in the coarse variable at every fixed
  fine point, and the odd difference of the density is Lipschitz in the fine variable. No joint
  convexity is asked. (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

/-!
# A midpoint form of the Brascamp–Lieb bound for a marginal

WHY. Row `SMSC3` (root 848) carries convexity through the integral over a fibre when the
two-level density is JOINTLY midpoint convex at every pair of points. That asks the cross
coupling of the fine and the coarse variable pointwise, and along a ladder of levels the
pointwise bound loses an amount of the order `β r` per level (the desk note
`unify/schur/HOFFB_LADDER_PROOF_LINE_2026-12-07.md`, sections 6 and 8). The statement that loses
less is the second-order one: the Hessian of `-log ∫ exp (-Φ)` is `E[∂²Φ] - Var(∂Φ)`. This module
proves it in a form with no derivative.

THE IDENTITY BEHIND IT. With `Z y = ∫ exp (-Φ x y) dx` and `E` the fibre's law at the midpoint
`ym`: `Z y / Z ym = E[exp (-(D + s))]` and `Z y' / Z ym = E[exp (-(D - s))]`, where
`D x = (Φ x y + Φ x y') / 2 - Φ x ym` is the defect of the density at the fixed fine point `x` and
`s x = (Φ x y - Φ x y') / 2` is its odd difference.

WHAT THE MODULE HOLDS, WITH NO ANALYTIC PREMISE, ON BOXES.

* `MBLD1` (`boxMarginalNegLog_midpoint_defect_ge`). If the fibre at `ym` is midpoint strongly
  convex with the modulus `κ`, `d₀ ≤ D x` on the box, and `s` has the Lipschitz constant `L` on
  the box, then the effective potential `G = -log Z` satisfies
  `G ym + (d₀ - L ^ 2 / (2 κ)) ≤ (G y + G y') / 2`
  (the product form of the library's Maurey bound, row `PLHJ2`, at `t = 1`).
* `MBLD2` (`boxMarginalNegLog_strong_midpoint_convex_of_fibre_and_cross`). In the language of
  moduli: a fibre modulus `κ`, a defect `(m / 8) |y - y'|²` at every fixed fine point, and a
  cross Lipschitz constant `ℓ` (the odd difference moves by at most
  `(ℓ / 2) |y - y'| |x - x'|`) give the modulus `m - ℓ² / κ` of the effective potential: the
  Schur complement, with no joint convexity.
* `MBLD3` (`gaussianTwoBlock_one_marginal_parallelSum_of_fibre_and_cross`). THE KNOWN ANSWER, at
  one coordinate: for `(κ₀ / 2) x² + (α / 2) (y - x)²` the three inputs are `κ = κ₀ + α`,
  `m = α`, `ℓ = α`, and `m - ℓ² / κ` is the parallel sum `κ₀ α / (κ₀ + α)`, the exact modulus of
  that marginal: the bound is attained.

WHAT IT IS NOT. It binds neither `ymExpect4D` nor `swapDefect4D`. The three inputs are not proved
for the tower of the library. The averaged form (the mean of `D` in the place of its infimum) is
not in this module.
-/

namespace Aperanton.MidpointBrascampLiebMarginalDefect4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

noncomputable section

/-! ## Section 1 (`MBLD1`). The defect of the effective potential at three points -/

private lemma log_arith {Zy Zy' Zm Em Ep d₀ c : ℝ} (hZy : 0 < Zy) (hZy' : 0 < Zy')
    (hZm : 0 < Zm) (hEm : 0 ≤ Em)
    (h1 : Zy ≤ Real.exp (-d₀) * (Em * Zm)) (h2 : Zy' ≤ Real.exp (-d₀) * (Ep * Zm))
    (hE : Ep * Em ≤ Real.exp c) :
    -Real.log Zm + (d₀ - c / 2) ≤ (-Real.log Zy + -Real.log Zy') / 2 := by
  have hpos1 : 0 ≤ Real.exp (-d₀) * (Em * Zm) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg hEm hZm.le)
  have hprod : Zy * Zy' ≤ Real.exp (-d₀) * (Em * Zm) * (Real.exp (-d₀) * (Ep * Zm)) :=
    mul_le_mul h1 h2 hZy'.le hpos1
  have hrw : Real.exp (-d₀) * (Em * Zm) * (Real.exp (-d₀) * (Ep * Zm)) =
      Real.exp (-d₀) * Real.exp (-d₀) * (Zm * Zm) * (Ep * Em) := by ring
  have hA : Real.exp (-d₀) * Real.exp (-d₀) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  have hB : Zm * Zm ≠ 0 := (mul_pos hZm hZm).ne'
  have hC : Real.exp (-d₀) * Real.exp (-d₀) * (Zm * Zm) ≠ 0 := mul_ne_zero hA hB
  have hCpos : 0 ≤ Real.exp (-d₀) * Real.exp (-d₀) * (Zm * Zm) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mul_pos hZm hZm).le
  have hle : Real.exp (-d₀) * Real.exp (-d₀) * (Zm * Zm) * (Ep * Em) ≤
      Real.exp (-d₀) * Real.exp (-d₀) * (Zm * Zm) * Real.exp c :=
    mul_le_mul_of_nonneg_left hE hCpos
  have hfin : Zy * Zy' ≤ Real.exp (-d₀) * Real.exp (-d₀) * (Zm * Zm) * Real.exp c := by
    rw [hrw] at hprod
    exact hprod.trans hle
  have hlog := Real.log_le_log (mul_pos hZy hZy') hfin
  rw [Real.log_mul hZy.ne' hZy'.ne', Real.log_mul hC (Real.exp_pos c).ne',
    Real.log_mul hA hB, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_mul hZm.ne' hZm.ne', Real.log_exp, Real.log_exp] at hlog
  linarith

/-- **`MBLD1` (`boxMarginalNegLog_midpoint_defect_ge`).** Three values `y`, `y'`, `ym` of the
    coarse variable. If the fibre density at `ym` is midpoint strongly convex with the modulus
    `κ` on the fine box, the density has the defect `d₀ ≤ (Φ x y + Φ x y') / 2 - Φ x ym` at every
    fine point of the box, and the odd difference `(Φ x y - Φ x y') / 2` has the Lipschitz
    constant `L` on the box, then
    `G ym + (d₀ - L ^ 2 / (2 κ)) ≤ (G y + G y') / 2` for the effective potential `G`. -/
theorem boxMarginalNegLog_midpoint_defect_ge
    {a b : ℝ} (hlt : a < b) (D : ℕ) {Y : Type*} {Φ : (Fin D → ℝ) → Y → ℝ} {y y' ym : Y}
    (hy : Continuous fun x ↦ Φ x y) (hy' : Continuous fun x ↦ Φ x y')
    (hym : Continuous fun x ↦ Φ x ym) {κ L d₀ : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hfib : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ (fun i ↦ (x i + x' i) / 2) ym ≤
        (Φ x ym + Φ x' ym) / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hs_lip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2| ≤
        L * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hdef : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      d₀ ≤ (Φ x y + Φ x y') / 2 - Φ x ym) :
    boxMarginalNegLog D a b Φ ym + (d₀ - L ^ 2 / (2 * κ)) ≤
      (boxMarginalNegLog D a b Φ y + boxMarginalNegLog D a b Φ y') / 2 := by
  have hs_c : Continuous fun x : Fin D → ℝ ↦ (Φ x y - Φ x y') / 2 :=
    (hy.sub hy').div_const 2
  have hgm : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x ym) :=
    Real.continuous_exp.comp hym.neg
  have hgy : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x y) :=
    Real.continuous_exp.comp hy.neg
  have hgy' : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x y') :=
    Real.continuous_exp.comp hy'.neg
  have hZm := boxIterIntegral_pos_of_continuous_pos hlt D hgm (fun x _ ↦ Real.exp_pos _)
  have hZy := boxIterIntegral_pos_of_continuous_pos hlt D hgy (fun x _ ↦ Real.exp_pos _)
  have hZy' := boxIterIntegral_pos_of_continuous_pos hlt D hgy' (fun x _ ↦ Real.exp_pos _)
  have hφm : Continuous fun x : Fin D → ℝ ↦
      Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym) :=
    (Real.continuous_exp.comp (continuous_const.mul hs_c).neg).mul hgm
  have hφp : Continuous fun x : Fin D → ℝ ↦
      Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym) :=
    (Real.continuous_exp.comp (continuous_const.mul hs_c)).mul hgm
  have hIm := boxIterIntegral_pos_of_continuous_pos hlt D hφm
    (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hpt1 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      Real.exp (-Φ x y) ≤ Real.exp (-d₀) *
        (Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym)) := fun x hx ↦ by
    have hd := hdef x hx
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpt2 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      Real.exp (-Φ x y') ≤ Real.exp (-d₀) *
        (Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)) := fun x hx ↦ by
    have hd := hdef x hx
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm1 : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y)) ≤
      boxIterIntegral D a b (fun x ↦ Real.exp (-d₀) *
        (Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym))) :=
    boxIterIntegral_mono_on_box hlt.le D hgy (continuous_const.mul hφm) hpt1
  have hm2 : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y')) ≤
      boxIterIntegral D a b (fun x ↦ Real.exp (-d₀) *
        (Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym))) :=
    boxIterIntegral_mono_on_box hlt.le D hgy' (continuous_const.mul hφp) hpt2
  have hc1 : boxIterIntegral D a b (fun x ↦ Real.exp (-d₀) *
        (Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym))) =
      Real.exp (-d₀) * boxIterIntegral D a b
        (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym)) :=
    boxIterIntegral_const_mul_left D a b (Real.exp (-d₀)) hφm
  have hc2 : boxIterIntegral D a b (fun x ↦ Real.exp (-d₀) *
        (Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym))) =
      Real.exp (-d₀) * boxIterIntegral D a b
        (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)) :=
    boxIterIntegral_const_mul_left D a b (Real.exp (-d₀)) hφp
  have hEm_def : boxProbExpect D a b (fun x ↦ Φ x ym)
        (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2)))) *
      boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) =
      boxIterIntegral D a b
        (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym)) := by
    change boxIterIntegral D a b
          (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) = _
    rw [div_mul_cancel₀ _ hZm.ne']
  have hEp_def : boxProbExpect D a b (fun x ↦ Φ x ym)
        (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2))) *
      boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) =
      boxIterIntegral D a b
        (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)) := by
    change boxIterIntegral D a b
          (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) = _
    rw [div_mul_cancel₀ _ hZm.ne']
  have hEm_nn : 0 ≤ boxProbExpect D a b (fun x ↦ Φ x ym)
      (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2)))) := by
    change 0 ≤ boxIterIntegral D a b
          (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym))
    exact (div_pos hIm hZm).le
  have h1 : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y)) ≤
      Real.exp (-d₀) * (boxProbExpect D a b (fun x ↦ Φ x ym)
          (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2)))) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym))) := by
    rw [hEm_def]
    exact hm1.trans_eq hc1
  have h2 : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y')) ≤
      Real.exp (-d₀) * (boxProbExpect D a b (fun x ↦ Φ x ym)
          (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2))) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym))) := by
    rw [hEp_def]
    exact hm2.trans_eq hc2
  have hM := maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hL
    (W := fun x ↦ Φ x ym) (f := fun x ↦ (Φ x y - Φ x y') / 2) hym hs_c hfib hs_lip 1
  have hM1 : boxProbExpect D a b (fun x ↦ Φ x ym)
        (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2))) *
      boxProbExpect D a b (fun x ↦ Φ x ym)
        (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2)))) ≤
      Real.exp (L ^ 2 * 1 ^ 2 / κ) := hM.1
  have haux := log_arith hZy hZy' hZm hEm_nn h1 h2 hM1
  have hc : L ^ 2 * 1 ^ 2 / κ / 2 = L ^ 2 / (2 * κ) := by
    rw [one_pow, mul_one, div_div, mul_comm κ 2]
  rw [hc] at haux
  unfold boxMarginalNegLog
  exact haux

/-! ## Section 2 (`MBLD2`). The modulus of the effective potential: the Schur complement -/

/-- **`MBLD2` (`boxMarginalNegLog_strong_midpoint_convex_of_fibre_and_cross`).** On a set `S` of
    coarse variables: a fibre modulus `κ` at every midpoint, the defect `(m / 8) |y - y'|²` of
    the density at every fixed fine point, and the cross Lipschitz constant `ℓ`. The effective
    potential is midpoint convex with the modulus `m - ℓ ^ 2 / κ`. -/
theorem boxMarginalNegLog_strong_midpoint_convex_of_fibre_and_cross
    {a b : ℝ} (hlt : a < b) (D₁ D₂ : ℕ) {Φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ}
    (hΦ : ∀ y, Continuous fun x ↦ Φ x y) {κ m ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    {S : Set (Fin D₂ → ℝ)}
    (hfib : ∀ y ∈ S, ∀ y' ∈ S, ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
        (Φ x (fun j ↦ (y j + y' j) / 2) + Φ x' (fun j ↦ (y j + y' j) / 2)) / 2 -
          (κ / 8) * ∑ i : Fin D₁, (x i - x' i) ^ 2)
    (hdef : ∀ y ∈ S, ∀ y' ∈ S, ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      (m / 8) * ∑ j : Fin D₂, (y j - y' j) ^ 2 ≤
        (Φ x y + Φ x y') / 2 - Φ x (fun j ↦ (y j + y' j) / 2))
    (hcross : ∀ y ∈ S, ∀ y' ∈ S, ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2| ≤
        ℓ / 2 * Real.sqrt (∑ j : Fin D₂, (y j - y' j) ^ 2) *
          Real.sqrt (∑ i : Fin D₁, (x i - x' i) ^ 2))
    {y y' : Fin D₂ → ℝ} (hy : y ∈ S) (hy' : y' ∈ S) :
    boxMarginalNegLog D₁ a b Φ (fun j ↦ (y j + y' j) / 2) ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2 -
        ((m - ℓ ^ 2 / κ) / 8) * ∑ j : Fin D₂, (y j - y' j) ^ 2 := by
  have hq : 0 ≤ ∑ j : Fin D₂, (y j - y' j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hLnn : 0 ≤ ℓ / 2 * Real.sqrt (∑ j : Fin D₂, (y j - y' j) ^ 2) :=
    mul_nonneg (div_nonneg hℓ (by norm_num)) (Real.sqrt_nonneg _)
  have h := boxMarginalNegLog_midpoint_defect_ge hlt D₁ (hΦ y) (hΦ y')
    (hΦ fun j ↦ (y j + y' j) / 2) hκ hLnn (hfib y hy y' hy')
    (hcross y hy y' hy') (hdef y hy y' hy')
  have hsq : (ℓ / 2 * Real.sqrt (∑ j : Fin D₂, (y j - y' j) ^ 2)) ^ 2 =
      ℓ ^ 2 / 4 * ∑ j : Fin D₂, (y j - y' j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq]
    ring
  have hk := hκ.ne'
  have hval : m / 8 * ∑ j : Fin D₂, (y j - y' j) ^ 2 -
      (ℓ / 2 * Real.sqrt (∑ j : Fin D₂, (y j - y' j) ^ 2)) ^ 2 / (2 * κ) =
      (m - ℓ ^ 2 / κ) / 8 * ∑ j : Fin D₂, (y j - y' j) ^ 2 := by
    rw [hsq]
    field_simp
    ring
  rw [hval] at h
  linarith

/-! ## Section 3 (`MBLD3`). The known answer at one coordinate -/

/-- **`MBLD3` (`gaussianTwoBlock_one_marginal_parallelSum_of_fibre_and_cross`).** THE KNOWN
    ANSWER. For the quadratic two-block density at one coordinate the three inputs of `MBLD2` are
    `κ = κ₀ + α`, `m = α`, `ℓ = α`, and the modulus `α - α ^ 2 / (κ₀ + α)` of the effective
    potential is the parallel sum `κ₀ α / (κ₀ + α)`: the exact modulus of that marginal. -/
theorem gaussianTwoBlock_one_marginal_parallelSum_of_fibre_and_cross
    {a b κ₀ α : ℝ} (hlt : a < b) (hκ₀ : 0 < κ₀) (hα : 0 < α) (y y' : Fin 1 → ℝ) :
    boxMarginalNegLog 1 a b (gaussianTwoBlock 1 κ₀ α) (fun j ↦ (y j + y' j) / 2) ≤
      (boxMarginalNegLog 1 a b (gaussianTwoBlock 1 κ₀ α) y +
        boxMarginalNegLog 1 a b (gaussianTwoBlock 1 κ₀ α) y') / 2 -
        (κ₀ * α / (κ₀ + α) / 8) * ∑ j : Fin 1, (y j - y' j) ^ 2 := by
  have hc : ∀ c : Fin 1 → ℝ, Continuous fun x : Fin 1 → ℝ ↦ gaussianTwoBlock 1 κ₀ α x c := by
    intro c
    unfold gaussianTwoBlock
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact (continuous_const.mul ((continuous_apply i).pow 2)).add
      (continuous_const.mul ((continuous_const.sub (continuous_apply i)).pow 2))
  have hpos : 0 < κ₀ + α := add_pos hκ₀ hα
  have h := boxMarginalNegLog_strong_midpoint_convex_of_fibre_and_cross hlt 1 1
    (Φ := gaussianTwoBlock 1 κ₀ α) hc (κ := κ₀ + α) (m := α) (ℓ := α) hpos hα.le
    (S := Set.univ)
    (fun y _ y' _ x x' _ _ ↦ by
      simp only [gaussianTwoBlock, Fin.sum_univ_one]
      exact le_of_eq (by ring))
    (fun y _ y' _ x _ ↦ by
      simp only [gaussianTwoBlock, Fin.sum_univ_one]
      exact le_of_eq (by ring))
    (fun y _ y' _ x x' _ _ ↦ by
      simp only [gaussianTwoBlock, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      have hid : (κ₀ / 2 * x 0 ^ 2 + α / 2 * (y 0 - x 0) ^ 2 -
            (κ₀ / 2 * x 0 ^ 2 + α / 2 * (y' 0 - x 0) ^ 2)) / 2 -
          (κ₀ / 2 * x' 0 ^ 2 + α / 2 * (y 0 - x' 0) ^ 2 -
            (κ₀ / 2 * x' 0 ^ 2 + α / 2 * (y' 0 - x' 0) ^ 2)) / 2 =
          -(α / 2 * ((y 0 - y' 0) * (x 0 - x' 0))) := by ring
      rw [hid, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α / 2)]
      exact le_of_eq (by ring))
    (Set.mem_univ y) (Set.mem_univ y')
  have hpar : (α - α ^ 2 / (κ₀ + α)) / 8 = κ₀ * α / (κ₀ + α) / 8 := by
    have hne := hpos.ne'
    field_simp
    ring
  rw [hpar] at h
  exact h

end

end Aperanton.MidpointBrascampLiebMarginalDefect4D
