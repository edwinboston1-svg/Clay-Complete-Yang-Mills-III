import Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D

/- PROBE 1 (the known answer of the quadratic inequality, and it is sharp). At `κ = 4`,
   `L = 1`, `t = 1 / 2`, `s = 1` the two conditions hold with equality in the second
   (`t κ = 2 = s (κ - 4 L^2 t)`), and at `p = 2`, `q = 1`, `r = 1` the conclusion
   `t p^2 - s q^2 ≤ (κ / 4) r^2` reads `1 ≤ 1`. -/
example : (1 / 2 : ℝ) * 2 ^ 2 - 1 * 1 ^ 2 ≤ 4 / 4 * 1 ^ 2 :=
  sq_tilt_le_of_lipschitz (κ := 4) (L := 1) (s := 1) (t := 1 / 2) (p := 2) (q := 1) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (1 / 2 : ℝ) * 2 ^ 2 - 1 * 1 ^ 2 = 4 / 4 * 1 ^ 2 := by norm_num

/- PROBE 2 (a constant function). For `g = c` the Lipschitz constant `0` is admitted, every
   `t ≥ 0` is admitted (`8 * 0^2 * t = 0 ≤ κ`), and the bound of `LSQ4` is `exp 0`: the centred
   square of a constant is zero. -/
example {D : ℕ} {a b κ t : ℝ} (hlt : a < b) (hκ : 0 < κ) {W : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hW_sc : MidConvexOn D a b W κ) (c : ℝ) (ht : 0 ≤ t) :
    boxProbExpect D a b W
        (fun _ ↦ Real.exp (t * (c - boxProbExpect D a b W (fun _ ↦ c)) ^ 2)) ≤
      Real.exp (2 * t * ((0 : ℝ) ^ 2 / κ)) :=
  boxProbExpect_exp_centered_sq_le (g := fun _ ↦ c) hlt hκ le_rfl hW continuous_const hW_sc
    (fun x y _ _ ↦ by simp) ht (by
      have h : (8 : ℝ) * 0 ^ 2 * t = 0 := by ring
      rw [h]
      exact hκ.le)

/- PROBE 3 (the statement at `t = s = 0`). The product of the two exponential moments is the
   product of two means of the constant one. -/
example {D : ℕ} {a b κ L : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn D a b W κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    boxProbExpect D a b W (fun x ↦ Real.exp ((0 : ℝ) * g x ^ 2)) *
      boxProbExpect D a b W (fun y ↦ Real.exp (-((0 : ℝ) * g y ^ 2))) ≤ 1 :=
  boxProbExpect_exp_sq_mul_exp_neg_sq_le_one hlt hκ hL hW hg hW_sc hg_lip
    (by rw [mul_zero]; exact hκ) (by rw [zero_mul, zero_mul])

#print axioms boxProbExpect_exp_abs_sq_sub_secondMoment_le
#print axioms condMeanV_succ_exp_abs_sq_sub_secondMoment_le
