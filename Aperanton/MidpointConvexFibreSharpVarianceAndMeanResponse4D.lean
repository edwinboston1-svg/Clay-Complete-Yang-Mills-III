/-
  Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
  The sharp variance bound of a Lipschitz function under a midpoint strongly convex density on a
  box, and the bound of the change of its mean when the density is changed: `L_g * ℓ / κ` along
  a family of densities.
-/
import Aperanton.MidpointConvexityOnAverageMarginalDefect4D

/-!
# The sharp variance and the response of a mean under midpoint strongly convex densities

WHY. On the ladder the effective weight of a level is `G(y) = -log ∫ exp(-Φ(x, y)) dx`, and the
first differences of `G` are means of first differences of `Φ` under the fibre
`exp(-Φ(·, y))`. The library holds the moment bound of a Lipschitz function under ONE fibre
(row `PLHJ2`, Maurey). The transfer of a force bound from one level to the next, the dependence
of a conditional mean on the coarse field, and the fading of a fibre's inside from its far
outside all ask how much the MEAN of a function moves when the fibre is changed. This module
proves that bound with no derivative, from the two data root 853 already takes: a modulus `κ`
of the fibres and a Lipschitz constant of the difference of two fibre densities.

WHAT THE MODULE PROVES, on a box `[a, b]^D`, with `E_W = boxProbExpect D a b W`.

* `SVR0`. The box expectation is linear, monotone and positive on continuous functions; the
  expectation of a constant is the constant; the second moment about the mean; the
  Cauchy-Schwarz inequality `(E_W (u v))^2 ≤ E_W (u^2) * E_W (v^2)`; and the expectation under
  `W'` as a ratio of two expectations under `W` (`boxProbExpect_tilt`).
* `SVR1` (`boxProbExpect_variance_le_of_midpoint_convex`). THE SHARP VARIANCE BOUND. If `W` is
  midpoint strongly convex with the modulus `κ` (defect `(κ / 8) |x - y|^2`) and `f` is
  `L`-Lipschitz on the box, then `E_W (f^2) - (E_W f)^2 ≤ L^2 / κ`. It is read from the PRODUCT
  form of the library's Maurey bound, `E (exp (t f)) * E (exp (-t f)) ≤ exp (L^2 t^2 / κ)`, with
  `(A - 1) (B - 1) ≥ 0` and `exp u + exp (-u) ≥ 2 + u^2`.
* `SVR2` (`boxProbExpect_mean_response_sq_le`). THE RESPONSE OF A MEAN. If `W` and `W'` are
  midpoint strongly convex with the moduli `κ` and `κ'`, `g` is `L_g`-Lipschitz and `W' - W` is
  `L_b`-Lipschitz on the box, then
  `(E_W' g - E_W g)^2 ≤ (L_g^2 / κ) * (exp (L_b^2 / κ') - 1)`.
  The difference of the two means is the covariance of `g` and `exp (-(W' - W))` under `W`
  divided by the mean of `exp (-(W' - W))`; the second factor of the Cauchy-Schwarz bound is the
  Maurey product of `W' - W` under `W'`.
* `SVR3` (`boxProbExpect_mean_response_le_of_family`). THE RESPONSE ALONG A FAMILY. For a
  family `W s`, `s ∈ [0, 1]`, of densities that are midpoint strongly convex with one modulus
  `κ`, with `|(W s' x - W s x) - (W s' y - W s y)| ≤ ℓ |s' - s| |x - y|`, and an `L_g`-Lipschitz
  `g`:  `|E_(W 1) g - E_(W 0) g| ≤ L_g * ℓ / κ`.
  The proof cuts `[0, 1]` into `N` steps, applies `SVR2` on each, and lets `N` grow.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes of `ℝ^D`; the norm is the Euclidean
one. The bound of `SVR2` and `SVR3` is the product of a constant of `g` and a constant of the
change of the density: it is the same whatever the distance between the coordinates `g` reads
and the coordinates the change of the density reads.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D

namespace Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

noncomputable section

/-! ## Section 0 (`SVR0`). Real numbers, and the box expectation on continuous functions -/

/-- `exp u + exp (-u) ≥ 2 + u^2`. -/
theorem two_add_sq_le_exp_add_exp_neg (u : ℝ) : 2 + u ^ 2 ≤ Real.exp u + Real.exp (-u) := by
  have key : ∀ v : ℝ, 0 ≤ v → 2 + (2 * v) ^ 2 ≤ Real.exp (2 * v) + Real.exp (-(2 * v)) := by
    intro v hv
    have h1 : v ≤ Real.sinh v := Real.self_le_sinh_iff.mpr hv
    rw [Real.sinh_eq] at h1
    have h3 : (2 * v) ^ 2 ≤ (Real.exp v - Real.exp (-v)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : Real.exp v * Real.exp v = Real.exp (2 * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-v) * Real.exp (-v) = Real.exp (-(2 * v)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e3 : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : (Real.exp v - Real.exp (-v)) ^ 2 =
        Real.exp (2 * v) + Real.exp (-(2 * v)) - 2 := by
      rw [← e1, ← e2]
      have e4 : (Real.exp v - Real.exp (-v)) ^ 2 =
          Real.exp v * Real.exp v + Real.exp (-v) * Real.exp (-v) -
            2 * (Real.exp v * Real.exp (-v)) := by ring
      rw [e4, e3]
      ring
    linarith
  rcases le_total 0 u with hu | hu
  · have h := key (u / 2) (by linarith)
    have e : 2 * (u / 2) = u := by ring
    rwa [e] at h
  · have h := key (-u / 2) (by linarith)
    have e : 2 * (-u / 2) = -u := by ring
    rw [e, neg_neg] at h
    have e' : (-u) ^ 2 = u ^ 2 := by ring
    rw [e'] at h
    linarith

/-- `exp u - 1 ≤ u / (1 - u)` for `u < 1`. -/
theorem exp_sub_one_le_div {u : ℝ} (hu1 : u < 1) : Real.exp u - 1 ≤ u / (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have h3 : 1 - u ≤ Real.exp (-u) := by
    have h := Real.add_one_le_exp (-u)
    linarith
  have h4 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ h1u]
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos u).le
    rw [h4] at h5
    exact h5
  have e : 1 / (1 - u) - 1 = u / (1 - u) := by
    rw [div_sub_one h1u.ne']
    congr 1
    ring
  linarith

/-- If `1 + t^2 V ≤ exp (c t^2)` for every `t`, then `V ≤ c`. -/
theorem le_of_one_add_sq_mul_le_exp {V c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 1 + t ^ 2 * V ≤ Real.exp (c * t ^ 2)) : V ≤ c := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · have h1 := h 1
    rw [← hc0, zero_mul, Real.exp_zero] at h1
    have h2 : (1 : ℝ) ^ 2 * V = V := by ring
    rw [h2] at h1
    linarith
  · refine le_of_not_gt fun hgt ↦ ?_
    have hgap : 0 < V - c := by linarith
    have h4c : (0 : ℝ) < 4 * c := by linarith
    obtain ⟨u, hu0, hu1, hugap⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 2 ∧ c * (2 * u) < V - c := by
      refine ⟨min (1 / 2) ((V - c) / (4 * c)), lt_min (by norm_num) (div_pos hgap h4c),
        min_le_left _ _, ?_⟩
      have h2 : min (1 / 2) ((V - c) / (4 * c)) ≤ (V - c) / (4 * c) := min_le_right _ _
      have h3 := (le_div_iff₀ h4c).mp h2
      have e : c * (2 * min (1 / 2) ((V - c) / (4 * c))) =
          min (1 / 2) ((V - c) / (4 * c)) * (4 * c) / 2 := by ring
      rw [e]
      linarith
    have ht := h (Real.sqrt (u / c))
    rw [Real.sq_sqrt (div_nonneg hu0.le hcpos.le)] at ht
    have hcu : c * (u / c) = u := by
      rw [mul_div_assoc', mul_div_cancel_left₀ u hcpos.ne']
    rw [hcu] at ht
    have h1u : 0 < 1 - u := by linarith
    have hexp := exp_sub_one_le_div (by linarith : u < 1)
    have h12 : u / (1 - u) ≤ u + 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u]
      nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]
    have h11 : u / c * V ≤ u + 2 * u ^ 2 := by linarith
    have h9 : u / c * V = u * (V / c) := by ring
    rw [h9] at h11
    have h10 : u * (V / c) ≤ u * (1 + 2 * u) := by
      have e : u * (1 + 2 * u) = u + 2 * u ^ 2 := by ring
      rw [e]
      exact h11
    have h13 : V / c ≤ 1 + 2 * u := le_of_mul_le_mul_left h10 hu0
    rw [div_le_iff₀ hcpos] at h13
    have h14 : (1 + 2 * u) * c = c + c * (2 * u) := by ring
    rw [h14] at h13
    linarith

/-- The algebra of the response bound. -/
theorem response_algebra {X N V T S q e c : ℝ} (hq : 0 < q) (hX : X = N / q)
    (hCS : N ^ 2 ≤ V * T) (hV0 : 0 ≤ V) (hVc : V ≤ c) (hT : T = S - q ^ 2)
    (hM : 1 / q * (S / q) ≤ e) (he1 : 1 ≤ e) : X ^ 2 ≤ c * (e - 1) := by
  have hq2 : 0 < q ^ 2 := pow_pos hq 2
  have hS : S ≤ e * q ^ 2 := by
    have h1 : 1 / q * (S / q) = S / q ^ 2 := by
      rw [div_mul_div_comm, one_mul, sq]
    rw [h1, div_le_iff₀ hq2] at hM
    exact hM
  have hT' : T ≤ q ^ 2 * (e - 1) := by
    rw [hT]
    have e2 : q ^ 2 * (e - 1) = e * q ^ 2 - q ^ 2 := by ring
    rw [e2]
    linarith
  have h0 : 0 ≤ q ^ 2 * (e - 1) := mul_nonneg hq2.le (by linarith)
  have hN2 : N ^ 2 ≤ c * (q ^ 2 * (e - 1)) :=
    (hCS.trans (mul_le_mul_of_nonneg_left hT' hV0)).trans (mul_le_mul_of_nonneg_right hVc h0)
  rw [hX, div_pow, div_le_iff₀ hq2]
  have e3 : c * (e - 1) * q ^ 2 = c * (q ^ 2 * (e - 1)) := by ring
  rw [e3]
  exact hN2

/-- If `X ≤ n2 * (A * (exp (c / n2) - 1))` with `c < n2`, then `X * (1 - c / n2) ≤ A * c`. -/
theorem mul_one_sub_le_of_steps {X A c n2 : ℝ} (hA : 0 ≤ A) (hn2 : 0 < n2) (hlarge : c < n2)
    (h : X ≤ n2 * (A * (Real.exp (c / n2) - 1))) : X * (1 - c / n2) ≤ A * c := by
  have hu1 : c / n2 < 1 := (div_lt_one hn2).mpr hlarge
  have h1u : 0 < 1 - c / n2 := by linarith
  have hexp := exp_sub_one_le_div hu1
  have hnu : n2 * (c / n2) = c := by
    rw [mul_div_assoc', mul_div_cancel_left₀ c hn2.ne']
  have h2 : n2 * (A * (Real.exp (c / n2) - 1)) ≤ n2 * (A * (c / n2 / (1 - c / n2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hA) hn2.le
  have h3 : n2 * (A * (c / n2 / (1 - c / n2))) = A * (n2 * (c / n2)) / (1 - c / n2) := by ring
  rw [h3, hnu] at h2
  have h4 := h.trans h2
  rwa [le_div_iff₀ h1u] at h4

section Linear

variable {D : ℕ} {a b : ℝ}

/-- The normaliser of a continuous density on a box is positive. -/
theorem boxPartition_pos (hlt : a < b) {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) :
    0 < boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) :=
  boxIterIntegral_pos_of_continuous_pos hlt D (Real.continuous_exp.comp hW.neg)
    (fun _ _ ↦ Real.exp_pos _)

/-- The box expectation of a sum. -/
theorem boxProbExpect_add {W φ ψ : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    boxProbExpect D a b W (fun x ↦ φ x + ψ x) =
      boxProbExpect D a b W φ + boxProbExpect D a b W ψ := by
  unfold boxProbExpect
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) := Real.continuous_exp.comp hW.neg
  have h : (fun x : Fin D → ℝ ↦ (φ x + ψ x) * Real.exp (-W x)) =
      fun x ↦ φ x * Real.exp (-W x) + ψ x * Real.exp (-W x) := by
    funext x
    ring
  rw [h, boxIterIntegral_add_cont D (f := fun x ↦ φ x * Real.exp (-W x))
    (g := fun x ↦ ψ x * Real.exp (-W x)) (hφ.mul hw) (hψ.mul hw), add_div]

/-- The box expectation of a constant multiple. -/
theorem boxProbExpect_const_mul {W φ : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hφ : Continuous φ) (c : ℝ) :
    boxProbExpect D a b W (fun x ↦ c * φ x) = c * boxProbExpect D a b W φ := by
  unfold boxProbExpect
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) := Real.continuous_exp.comp hW.neg
  have h : (fun x : Fin D → ℝ ↦ c * φ x * Real.exp (-W x)) =
      fun x ↦ c * (φ x * Real.exp (-W x)) := by
    funext x
    ring
  rw [h, boxIterIntegral_const_mul_left D a b c (f := fun x ↦ φ x * Real.exp (-W x))
    (hφ.mul hw), mul_div_assoc]

/-- The box expectation of a constant is the constant. -/
theorem boxProbExpect_const (hlt : a < b) {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) (c : ℝ) :
    boxProbExpect D a b W (fun _ ↦ c) = c := by
  unfold boxProbExpect
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) := Real.continuous_exp.comp hW.neg
  rw [boxIterIntegral_const_mul_left D a b c hw, mul_div_assoc,
    div_self (boxPartition_pos hlt hW).ne', mul_one]

/-- The box expectation is monotone on continuous functions ordered on the box. -/
theorem boxProbExpect_mono (hlt : a < b) {W φ ψ : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → φ x ≤ ψ x) :
    boxProbExpect D a b W φ ≤ boxProbExpect D a b W ψ := by
  unfold boxProbExpect
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) := Real.continuous_exp.comp hW.neg
  refine div_le_div_of_nonneg_right ?_ (boxPartition_pos hlt hW).le
  exact boxIterIntegral_mono_on_box hlt.le D (hφ.mul hw) (hψ.mul hw)
    (fun x hx ↦ mul_le_mul_of_nonneg_right (h x hx) (Real.exp_pos _).le)

/-- The box expectation of a function that is nonnegative on the box is nonnegative. -/
theorem boxProbExpect_nonneg (hlt : a < b) {W φ : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hφ : Continuous φ) (h : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 ≤ φ x) :
    0 ≤ boxProbExpect D a b W φ := by
  have h0 := boxProbExpect_mono hlt hW continuous_const hφ h
  rwa [boxProbExpect_const hlt hW] at h0

/-- The box expectation of a function that is positive on the box is positive. -/
theorem boxProbExpect_pos (hlt : a < b) {W φ : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hφ : Continuous φ) (h : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < φ x) :
    0 < boxProbExpect D a b W φ := by
  unfold boxProbExpect
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) := Real.continuous_exp.comp hW.neg
  exact div_pos (boxIterIntegral_pos_of_continuous_pos hlt D (hφ.mul hw)
    (fun x hx ↦ mul_pos (h x hx) (Real.exp_pos _))) (boxPartition_pos hlt hW)

/-- The box expectation of a difference. -/
theorem boxProbExpect_sub {W φ ψ : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    boxProbExpect D a b W (fun x ↦ φ x - ψ x) =
      boxProbExpect D a b W φ - boxProbExpect D a b W ψ := by
  have h : (fun x : Fin D → ℝ ↦ φ x - ψ x) = fun x ↦ φ x + (-1) * ψ x := by
    funext x
    ring
  rw [h, boxProbExpect_add (φ := φ) (ψ := fun x ↦ (-1) * ψ x) hW hφ
      (continuous_const.mul hψ),
    boxProbExpect_const_mul (φ := ψ) hW hψ (-1)]
  ring

/-- The second moment about a number `m` that is the mean. -/
theorem boxProbExpect_centered_sq (hlt : a < b) {W f : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hf : Continuous f) (m : ℝ) (hm : m = boxProbExpect D a b W f) :
    boxProbExpect D a b W (fun x ↦ (f x - m) ^ 2) =
      boxProbExpect D a b W (fun x ↦ f x ^ 2) - m ^ 2 := by
  have hexp : (fun x : Fin D → ℝ ↦ (f x - m) ^ 2) =
      fun x ↦ (f x ^ 2 + (-2 * m) * f x) + m ^ 2 := by
    funext x
    ring
  rw [hexp,
    boxProbExpect_add (φ := fun x ↦ f x ^ 2 + (-2 * m) * f x) (ψ := fun _ ↦ m ^ 2) hW
      ((hf.pow 2).add (continuous_const.mul hf)) continuous_const,
    boxProbExpect_add (φ := fun x ↦ f x ^ 2) (ψ := fun x ↦ (-2 * m) * f x) hW (hf.pow 2)
      (continuous_const.mul hf),
    boxProbExpect_const_mul (φ := f) hW hf (-2 * m), boxProbExpect_const hlt hW, ← hm]
  ring

/-- **The Cauchy-Schwarz inequality of the box expectation.** -/
theorem boxProbExpect_mul_sq_le (hlt : a < b) {W u v : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hu : Continuous u) (hv : Continuous v) :
    (boxProbExpect D a b W (fun x ↦ u x * v x)) ^ 2 ≤
      boxProbExpect D a b W (fun x ↦ u x ^ 2) * boxProbExpect D a b W (fun x ↦ v x ^ 2) := by
  have hquad : ∀ lam : ℝ,
      0 ≤ boxProbExpect D a b W (fun x ↦ u x ^ 2) * (lam * lam) +
        (-2 * boxProbExpect D a b W (fun x ↦ u x * v x)) * lam +
        boxProbExpect D a b W (fun x ↦ v x ^ 2) := by
    intro lam
    have h0 : 0 ≤ boxProbExpect D a b W (fun x ↦ (lam * u x - v x) ^ 2) :=
      boxProbExpect_nonneg hlt hW (((continuous_const.mul hu).sub hv).pow 2)
        (fun x _ ↦ sq_nonneg _)
    have hexp : (fun x : Fin D → ℝ ↦ (lam * u x - v x) ^ 2) =
        fun x ↦ (lam ^ 2 * u x ^ 2 + (-2 * lam) * (u x * v x)) + v x ^ 2 := by
      funext x
      ring
    rw [hexp,
      boxProbExpect_add (φ := fun x ↦ lam ^ 2 * u x ^ 2 + (-2 * lam) * (u x * v x))
        (ψ := fun x ↦ v x ^ 2) hW
        ((continuous_const.mul (hu.pow 2)).add (continuous_const.mul (hu.mul hv))) (hv.pow 2),
      boxProbExpect_add (φ := fun x ↦ lam ^ 2 * u x ^ 2)
        (ψ := fun x ↦ (-2 * lam) * (u x * v x)) hW (continuous_const.mul (hu.pow 2))
        (continuous_const.mul (hu.mul hv)),
      boxProbExpect_const_mul (φ := fun x ↦ u x ^ 2) hW (hu.pow 2) (lam ^ 2),
      boxProbExpect_const_mul (φ := fun x ↦ u x * v x) hW (hu.mul hv) (-2 * lam)] at h0
    have e : boxProbExpect D a b W (fun x ↦ u x ^ 2) * (lam * lam) +
        (-2 * boxProbExpect D a b W (fun x ↦ u x * v x)) * lam +
        boxProbExpect D a b W (fun x ↦ v x ^ 2) =
        lam ^ 2 * boxProbExpect D a b W (fun x ↦ u x ^ 2) +
          (-2 * lam) * boxProbExpect D a b W (fun x ↦ u x * v x) +
          boxProbExpect D a b W (fun x ↦ v x ^ 2) := by ring
    rw [e]
    exact h0
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have e2 : (-2 * boxProbExpect D a b W (fun x ↦ u x * v x)) ^ 2 =
      4 * (boxProbExpect D a b W (fun x ↦ u x * v x)) ^ 2 := by ring
  rw [e2] at hd
  linarith

/-- The expectation under `W'` read under `W`: a ratio of two expectations under `W`. -/
theorem boxProbExpect_tilt (hlt : a < b) {W W' φ : (Fin D → ℝ) → ℝ} (hW : Continuous W) :
    boxProbExpect D a b W' φ =
      boxProbExpect D a b W (fun x ↦ φ x * Real.exp (-(W' x - W x))) /
        boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x))) := by
  unfold boxProbExpect
  have h1 : (fun x : Fin D → ℝ ↦ φ x * Real.exp (-(W' x - W x)) * Real.exp (-W x)) =
      fun x ↦ φ x * Real.exp (-W' x) := by
    funext x
    have e : -(W' x - W x) + -W x = -W' x := by ring
    rw [mul_assoc, ← Real.exp_add, e]
  have h2 : (fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) * Real.exp (-W x)) =
      fun x ↦ Real.exp (-W' x) := by
    funext x
    have e : -(W' x - W x) + -W x = -W' x := by ring
    rw [← Real.exp_add, e]
  rw [h1, h2, div_div_div_cancel_right₀ (boxPartition_pos hlt hW).ne']

end Linear

/-! ## Section 1 (`SVR1`). The sharp variance bound -/

section Variance

variable {D : ℕ} {a b : ℝ}

/-- **`SVR1` (`boxProbExpect_variance_le_of_midpoint_convex`).** THE SHARP VARIANCE BOUND. Under
    a midpoint strongly convex density with the modulus `κ`, an `L`-Lipschitz function has the
    variance at most `L^2 / κ`. -/
theorem boxProbExpect_variance_le_of_midpoint_convex {κ L : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hL : 0 ≤ L) {W f : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    boxProbExpect D a b W (fun x ↦ f x ^ 2) - (boxProbExpect D a b W f) ^ 2 ≤ L ^ 2 / κ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W f := ⟨_, rfl⟩
  rw [← hm, ← boxProbExpect_centered_sq hlt hW hf m hm]
  have hh : Continuous fun x : Fin D → ℝ ↦ f x - m := hf.sub continuous_const
  have hmean : boxProbExpect D a b W (fun x ↦ f x - m) = 0 := by
    rw [boxProbExpect_sub hW hf continuous_const, boxProbExpect_const hlt hW, ← hm, sub_self]
  refine le_of_one_add_sq_mul_le_exp (div_nonneg (sq_nonneg L) hκ.le) fun t ↦ ?_
  -- the Maurey product for `h = f - m`
  have hh_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(f x - m) - (f y - m)| ≤ L * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have e : (f x - m) - (f y - m) = f x - f y := by ring
    rw [e]
    exact hf_lip x y hx hy
  have hprod := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hL hW hh hW_sc
    hh_lip t).1
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = boxProbExpect D a b W (fun x ↦ Real.exp (t * (f x - m))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = boxProbExpect D a b W (fun y ↦ Real.exp (-(t * (f y - m)))) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hprod
  have hcA : Continuous fun x : Fin D → ℝ ↦ Real.exp (t * (f x - m)) :=
    Real.continuous_exp.comp (continuous_const.mul hh)
  have hcB : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(t * (f x - m))) :=
    Real.continuous_exp.comp (continuous_const.mul hh).neg
  -- `A ≥ 1`
  have hA1 : 1 ≤ A := by
    have h1 : boxProbExpect D a b W (fun x ↦ t * (f x - m) + 1) ≤
        boxProbExpect D a b W (fun x ↦ Real.exp (t * (f x - m))) :=
      boxProbExpect_mono hlt hW ((continuous_const.mul hh).add continuous_const) hcA
        (fun x _ ↦ Real.add_one_le_exp _)
    rw [boxProbExpect_add (φ := fun x ↦ t * (f x - m)) (ψ := fun _ ↦ (1 : ℝ)) hW
        (continuous_const.mul hh) continuous_const,
      boxProbExpect_const_mul (φ := fun x ↦ f x - m) hW hh t, hmean, mul_zero, zero_add,
      boxProbExpect_const hlt hW, ← hA] at h1
    exact h1
  -- `B ≥ 1`
  have hB1 : 1 ≤ B := by
    have h1 : boxProbExpect D a b W (fun x ↦ (-t) * (f x - m) + 1) ≤
        boxProbExpect D a b W (fun x ↦ Real.exp (-(t * (f x - m)))) :=
      boxProbExpect_mono hlt hW ((continuous_const.mul hh).add continuous_const) hcB
        (fun x _ ↦ by
          have h2 := Real.add_one_le_exp (-(t * (f x - m)))
          have e : (-t) * (f x - m) + 1 = -(t * (f x - m)) + 1 := by ring
          rw [e]
          exact h2)
    rw [boxProbExpect_add (φ := fun x ↦ (-t) * (f x - m)) (ψ := fun _ ↦ (1 : ℝ)) hW
        (continuous_const.mul hh) continuous_const,
      boxProbExpect_const_mul (φ := fun x ↦ f x - m) hW hh (-t), hmean, mul_zero, zero_add,
      boxProbExpect_const hlt hW, ← hB] at h1
    exact h1
  -- `A + B ≥ 2 + t^2 Var`
  have hAB : 2 + t ^ 2 * boxProbExpect D a b W (fun x ↦ (f x - m) ^ 2) ≤ A + B := by
    have h1 : boxProbExpect D a b W (fun x ↦ 2 + t ^ 2 * (f x - m) ^ 2) ≤
        boxProbExpect D a b W
          (fun x ↦ Real.exp (t * (f x - m)) + Real.exp (-(t * (f x - m)))) :=
      boxProbExpect_mono hlt hW (continuous_const.add (continuous_const.mul (hh.pow 2)))
        (hcA.add hcB) (fun x _ ↦ by
          have h2 := two_add_sq_le_exp_add_exp_neg (t * (f x - m))
          have e : (t * (f x - m)) ^ 2 = t ^ 2 * (f x - m) ^ 2 := by ring
          rw [e] at h2
          exact h2)
    rw [boxProbExpect_add (φ := fun _ ↦ (2 : ℝ)) (ψ := fun x ↦ t ^ 2 * (f x - m) ^ 2) hW
        continuous_const (continuous_const.mul (hh.pow 2)),
      boxProbExpect_const hlt hW,
      boxProbExpect_const_mul (φ := fun x ↦ (f x - m) ^ 2) hW (hh.pow 2) (t ^ 2),
      boxProbExpect_add (φ := fun x ↦ Real.exp (t * (f x - m)))
        (ψ := fun x ↦ Real.exp (-(t * (f x - m)))) hW hcA hcB, ← hA, ← hB] at h1
    exact h1
  -- `A B ≥ A + B - 1`
  have hmul : A + B - 1 ≤ A * B := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1)]
  have hexp_eq : L ^ 2 / κ * t ^ 2 = L ^ 2 * t ^ 2 / κ := by ring
  rw [hexp_eq]
  linarith

end Variance

/-! ## Section 2 (`SVR2`). The response of a mean -/

section Response

variable {D : ℕ} {a b : ℝ}

/-- **`SVR2` (`boxProbExpect_mean_response_sq_le`).** THE RESPONSE OF A MEAN. For two midpoint
    strongly convex densities `W` (modulus `κ`) and `W'` (modulus `κ'`) on a box, an
    `L_g`-Lipschitz `g` and an `L_b`-Lipschitz difference `W' - W`:
    `(E_W' g - E_W g)^2 ≤ (L_g^2 / κ) * (exp (L_b^2 / κ') - 1)`. -/
theorem boxProbExpect_mean_response_sq_le {κ κ' L_g L_b : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hκ' : 0 < κ') (hLg : 0 ≤ L_g) (hLb : 0 ≤ L_b) {W W' g : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hW' : Continuous W') (hg : Continuous g)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hW'_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W' (fun i ↦ (x i + y i) / 2) ≤
        (W' x + W' y) / 2 - (κ' / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hb_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(W' x - W x) - (W' y - W y)| ≤ L_b * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    (boxProbExpect D a b W' g - boxProbExpect D a b W g) ^ 2 ≤
      L_g ^ 2 / κ * (Real.exp (L_b ^ 2 / κ') - 1) := by
  have hbf : Continuous fun x : Fin D → ℝ ↦ W' x - W x := hW'.sub hW
  have he : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) :=
    Real.continuous_exp.comp hbf.neg
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W g := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ,
      q = boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x))) := ⟨_, rfl⟩
  have hq_pos : 0 < q := by
    rw [hq]
    exact boxProbExpect_pos hlt hW he (fun x _ ↦ Real.exp_pos _)
  have hgm : Continuous fun x : Fin D → ℝ ↦ g x - m := hg.sub continuous_const
  have heq : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) - q :=
    he.sub continuous_const
  have hmean : boxProbExpect D a b W (fun x ↦ g x - m) = 0 := by
    rw [boxProbExpect_sub hW hg continuous_const, boxProbExpect_const hlt hW, ← hm, sub_self]
  -- the difference of the means, read under `W`
  have hdiff : boxProbExpect D a b W' g - m =
      boxProbExpect D a b W (fun x ↦ (g x - m) * Real.exp (-(W' x - W x))) / q := by
    have h1 : boxProbExpect D a b W' (fun x ↦ g x - m) = boxProbExpect D a b W' g - m := by
      rw [boxProbExpect_sub hW' hg continuous_const, boxProbExpect_const hlt hW']
    rw [← h1, boxProbExpect_tilt hlt hW (W' := W') (φ := fun x ↦ g x - m), ← hq]
  have hN : boxProbExpect D a b W (fun x ↦ (g x - m) * Real.exp (-(W' x - W x))) =
      boxProbExpect D a b W (fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - q)) := by
    have hsplit : (fun x : Fin D → ℝ ↦ (g x - m) * Real.exp (-(W' x - W x))) =
        fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - q) + q * (g x - m) := by
      funext x
      ring
    rw [hsplit,
      boxProbExpect_add (φ := fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - q))
        (ψ := fun x ↦ q * (g x - m)) hW (hgm.mul heq) (continuous_const.mul hgm),
      boxProbExpect_const_mul (φ := fun x ↦ g x - m) hW hgm q, hmean, mul_zero, add_zero]
  have hX : boxProbExpect D a b W' g - boxProbExpect D a b W g =
      boxProbExpect D a b W (fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - q)) / q := by
    rw [← hm, hdiff, hN]
  -- Cauchy-Schwarz, the variance of `g`, the second moment of `exp (-(W' - W)) - q`
  have hCS := boxProbExpect_mul_sq_le hlt hW hgm heq
  have hVar : boxProbExpect D a b W (fun x ↦ (g x - m) ^ 2) ≤ L_g ^ 2 / κ := by
    rw [boxProbExpect_centered_sq hlt hW hg m hm, hm]
    exact boxProbExpect_variance_le_of_midpoint_convex hlt hκ hLg hW hg hW_sc hg_lip
  have hVar0 : 0 ≤ boxProbExpect D a b W (fun x ↦ (g x - m) ^ 2) :=
    boxProbExpect_nonneg hlt hW (hgm.pow 2) (fun x _ ↦ sq_nonneg _)
  have hE2 := boxProbExpect_centered_sq hlt hW he q hq
  -- the two expectations under `W'`, read under `W`
  have hT1 : boxProbExpect D a b W' (fun x ↦ Real.exp (-(W' x - W x))) =
      boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x)) ^ 2) / q := by
    rw [boxProbExpect_tilt hlt hW (W' := W') (φ := fun x ↦ Real.exp (-(W' x - W x))), ← hq]
    have hsq : (fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) * Real.exp (-(W' x - W x))) =
        fun x ↦ Real.exp (-(W' x - W x)) ^ 2 := by
      funext x
      rw [sq]
    rw [hsq]
  have hT2 : boxProbExpect D a b W' (fun x ↦ Real.exp (W' x - W x)) = 1 / q := by
    rw [boxProbExpect_tilt hlt hW (W' := W') (φ := fun x ↦ Real.exp (W' x - W x)), ← hq]
    have hone : (fun x : Fin D → ℝ ↦ Real.exp (W' x - W x) * Real.exp (-(W' x - W x))) =
        fun _ ↦ (1 : ℝ) := by
      funext x
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hone, boxProbExpect_const hlt hW]
  -- the Maurey product of `W' - W` under `W'`
  have hM := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ' hLb hW' hbf hW'_sc
    hb_lip 1).1
  simp only [one_mul, one_pow, mul_one] at hM
  rw [hT2, hT1] at hM
  have he1 : 1 ≤ Real.exp (L_b ^ 2 / κ') :=
    Real.one_le_exp (div_nonneg (sq_nonneg L_b) hκ'.le)
  exact response_algebra hq_pos hX hCS hVar0 hVar hE2 hM he1

end Response

/-! ## Section 3 (`SVR3`). The response along a family -/

section Family

variable {D : ℕ} {a b : ℝ}

/-- **`SVR3` (`boxProbExpect_mean_response_le_of_family`).** THE RESPONSE ALONG A FAMILY. For a
    family `W s`, `s ∈ [0, 1]`, of continuous densities on a box that are midpoint strongly
    convex with one modulus `κ`, whose differences are `ℓ |s' - s|`-Lipschitz, and an
    `L_g`-Lipschitz `g`:  `|E_(W 1) g - E_(W 0) g| ≤ L_g * ℓ / κ`. -/
theorem boxProbExpect_mean_response_le_of_family {κ L_g ℓ : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hLg : 0 ≤ L_g) (hℓ : 0 ≤ ℓ) {W : ℝ → (Fin D → ℝ) → ℝ} {g : (Fin D → ℝ) → ℝ}
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (W s)) (hg : Continuous g)
    (hW_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W s (fun i ↦ (x i + y i) / 2) ≤
        (W s x + W s y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hcross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(W s' x - W s x) - (W s' y - W s y)| ≤
        ℓ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g| ≤ L_g * ℓ / κ := by
  -- the bound with `N` steps
  have hN : ∀ N : ℕ, 0 < N →
      (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 ≤
        (N : ℝ) ^ 2 * (L_g ^ 2 / κ * (Real.exp ((ℓ * (1 / (N : ℝ))) ^ 2 / κ) - 1)) := by
    intro N hNpos
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    obtain ⟨σ2, hσ2⟩ : ∃ σ2 : ℝ,
        σ2 = L_g ^ 2 / κ * (Real.exp ((ℓ * (1 / (N : ℝ))) ^ 2 / κ) - 1) := ⟨_, rfl⟩
    have hσ0 : 0 ≤ σ2 := by
      rw [hσ2]
      refine mul_nonneg (div_nonneg (sq_nonneg _) hκ.le) ?_
      have h := Real.one_le_exp (div_nonneg (sq_nonneg (ℓ * (1 / (N : ℝ)))) hκ.le)
      linarith
    have hs_mem : ∀ i : ℕ, i ≤ N → ((i : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      ⟨div_nonneg (Nat.cast_nonneg i) hNr.le, (div_le_one hNr).mpr (by exact_mod_cast hi)⟩
    have hstep : ∀ i ∈ Finset.range N,
        |boxProbExpect D a b (W (((i + 1 : ℕ) : ℝ) / N)) g -
          boxProbExpect D a b (W ((i : ℝ) / N)) g| ≤ Real.sqrt σ2 := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have h0 := hs_mem i hiN.le
      have h1 := hs_mem (i + 1) hiN
      have hgap : |((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N| = 1 / (N : ℝ) := by
        have e : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / (N : ℝ) := by
          push_cast
          ring
        rw [e, abs_of_pos (one_div_pos.mpr hNr)]
      refine Real.abs_le_sqrt ?_
      rw [hσ2]
      refine boxProbExpect_mean_response_sq_le hlt hκ hκ hLg
        (mul_nonneg hℓ (one_div_pos.mpr hNr).le)
        (hW _ h0) (hW _ h1) hg (hW_sc _ h0) (hW_sc _ h1) hg_lip (fun x y hx hy ↦ ?_)
      have hc := hcross _ h0 _ h1 x y hx hy
      rwa [hgap] at hc
    have htel := Finset.sum_range_sub
      (fun i : ℕ ↦ boxProbExpect D a b (W ((i : ℝ) / N)) g) N
    simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at htel
    have habs : |boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g| ≤
        N * Real.sqrt σ2 := by
      rw [← htel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq : (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 ≤
        (N * Real.sqrt σ2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_pow, Real.sq_sqrt hσ0, hσ2] at hsq
    exact hsq
  -- the limit `N → ∞`
  have hc0 : 0 ≤ ℓ ^ 2 / κ := div_nonneg (sq_nonneg ℓ) hκ.le
  have hfinal : (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 ≤
      L_g ^ 2 / κ * (ℓ ^ 2 / κ) := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ,
        X = (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 := ⟨_, rfl⟩
    rw [← hX]
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact sq_nonneg _
    refine le_of_not_gt fun hgt ↦ ?_
    have hgap : 0 < X - L_g ^ 2 / κ * (ℓ ^ 2 / κ) := by linarith
    have hterm0 : 0 ≤ X * (ℓ ^ 2 / κ) / (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) :=
      div_nonneg (mul_nonneg hX0 hc0) hgap.le
    obtain ⟨N, hNbig⟩ := exists_nat_gt
      (ℓ ^ 2 / κ + X * (ℓ ^ 2 / κ) / (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) + 1)
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have hNr : (0 : ℝ) < N := by linarith
    have hNpos : 0 < N := by exact_mod_cast hNr
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hNr 2
    have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hlarge : ℓ ^ 2 / κ < (N : ℝ) ^ 2 := by linarith
    have hstepN : X ≤ (N : ℝ) ^ 2 *
        (L_g ^ 2 / κ * (Real.exp (ℓ ^ 2 / κ / (N : ℝ) ^ 2) - 1)) := by
      rw [hX]
      have hN' := hN N hNpos
      have hu_eq : (ℓ * (1 / (N : ℝ))) ^ 2 / κ = ℓ ^ 2 / κ / (N : ℝ) ^ 2 := by ring
      rwa [hu_eq] at hN'
    have h := mul_one_sub_le_of_steps (div_nonneg (sq_nonneg L_g) hκ.le) hN2 hlarge hstepN
    have h6 : X * (ℓ ^ 2 / κ) / (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) < (N : ℝ) := by linarith
    have h6a := (div_lt_iff₀ hgap).mp h6
    have h6b : (N : ℝ) * (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) ≤
        (N : ℝ) ^ 2 * (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) :=
      mul_le_mul_of_nonneg_right hNsq hgap.le
    have h6c := lt_of_lt_of_le h6a h6b
    have h5 : X * (ℓ ^ 2 / κ) / (N : ℝ) ^ 2 < X - L_g ^ 2 / κ * (ℓ ^ 2 / κ) := by
      rw [div_lt_iff₀ hN2, mul_comm (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) ((N : ℝ) ^ 2)]
      exact h6c
    have h7 : X * (1 - ℓ ^ 2 / κ / (N : ℝ) ^ 2) = X - X * (ℓ ^ 2 / κ) / (N : ℝ) ^ 2 := by ring
    rw [h7] at h
    linarith
  have hA2 : L_g ^ 2 / κ * (ℓ ^ 2 / κ) = (L_g * ℓ / κ) ^ 2 := by ring
  rw [hA2] at hfinal
  exact abs_le_of_sq_le_sq hfinal (div_nonneg (mul_nonneg hLg hℓ) hκ.le)

end Family

end

end Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
