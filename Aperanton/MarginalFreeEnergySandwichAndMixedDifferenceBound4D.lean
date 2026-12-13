/-
  Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
  The free energy `-log ∫ exp (-W)` of a density on a box: its first differences lie between two
  fibre means, and its mixed second differences along a two-parameter family of midpoint
  strongly convex densities are at most `m + ℓ₁ * ℓ₂ / κ` in absolute value.
-/
import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

/-!
# The free energy of a box density: the sandwich of first differences, and the mixed difference

WHY. The effective weight of a level of the ladder is the free energy of a fibre,
`G(y) = -log ∫ exp (-Φ(x, y)) dx`. One rung has to carry three constants from the density `Φ`
to `G`: the modulus of convexity (root 853 and its form with a gauge functional, from below),
the size of the first differences (the force), and the size of the mixed second differences
(the coupling between two coarse directions). This module proves the last two, with the
constants of a Schur complement: for a quadratic `Φ` the cross term of the marginal is
`C - B₁ A⁻¹ B₂`, and the bound below is `m + ℓ₁ ℓ₂ / κ`.

WHAT THE MODULE PROVES, on a box `[a, b]^D`, with `F W = boxFreeEnergy D a b W` and
`E_W = boxProbExpect D a b W`.

* `MFS0` (`boxProbExpect_exp_neg_ge`). Jensen's inequality of the box expectation for the
  exponential: `exp (-(E_W c)) ≤ E_W (exp (-c))`.
* `MFS1` (`boxFreeEnergy_sub_le`, `le_boxFreeEnergy_sub`). THE SANDWICH. For two continuous
  densities, `E_W' (W' - W) ≤ F W' - F W ≤ E_W (W' - W)`: the first difference of the free
  energy lies between the means of the first difference of the density under the two fibres.
* `MFS2` (`boxFreeEnergy_mixed_step_le`). One step: along a two-parameter family `Φ s t` of
  midpoint strongly convex densities with the modulus `κ`, for `s, s' ∈ [0, 1]`,
  `(F (Φ s' 1) - F (Φ s 1)) - (F (Φ s' 0) - F (Φ s 0)) ≤
    m |s' - s| + ℓ₁ |s' - s| ℓ₂ / κ + (ℓ₁ |s' - s|)^2 / κ`.
  The sandwich at the two values of `t`, and root 865 for the two changes of fibre.
* `MFS3` (`boxFreeEnergy_mixed_difference_le`, `boxFreeEnergy_abs_mixed_difference_le`). THE
  MIXED DIFFERENCE. If the differences of the family in `s` are `ℓ₁ |s' - s|`-Lipschitz, its
  differences in `t` are `ℓ₂ |t' - t|`-Lipschitz, and its own mixed difference between `t = 0`
  and `t = 1` is at most `m |s' - s|` in absolute value at every point of the box, then
  `|(F (Φ 1 1) - F (Φ 0 1)) - (F (Φ 1 0) - F (Φ 0 0))| ≤ m + ℓ₁ * ℓ₂ / κ`.
  The segment `[0, 1]` of `s` is cut into `N` steps; the square term of `MFS2` sums to
  `ℓ₁^2 / (κ N)` and `N` grows.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes of `ℝ^D`, the Euclidean norm, a
two-parameter family on the square `[0, 1]^2`. With `m = 0` (two groups of coordinates of the
exterior that the density does not couple directly) the bound is the product `ℓ₁ ℓ₂ / κ`.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

namespace Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

noncomputable section

/-- The free energy of a continuous density on a box: `-log ∫ exp (-W)`. -/
def boxFreeEnergy (D : ℕ) (a b : ℝ) (W : (Fin D → ℝ) → ℝ) : ℝ :=
  -Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-W x)))

variable {D : ℕ} {a b : ℝ}

/-! ## Section 0 (`MFS0`, `MFS1`). Jensen's inequality and the sandwich -/

/-- **`MFS0` (`boxProbExpect_exp_neg_ge`).** Jensen's inequality for the exponential. -/
theorem boxProbExpect_exp_neg_ge (hlt : a < b) {W c : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hc : Continuous c) :
    Real.exp (-(boxProbExpect D a b W c)) ≤ boxProbExpect D a b W (fun x ↦ Real.exp (-c x)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W c := ⟨_, rfl⟩
  rw [← hm]
  have hcm : Continuous fun x : Fin D → ℝ ↦ c x - m := hc.sub continuous_const
  have hmean : boxProbExpect D a b W (fun x ↦ c x - m) = 0 := by
    rw [boxProbExpect_sub (φ := c) (ψ := fun _ ↦ m) hW hc continuous_const,
      boxProbExpect_const hlt hW, ← hm, sub_self]
  have h1 : boxProbExpect D a b W (fun x ↦ Real.exp (-m) * ((-1) * (c x - m) + 1)) ≤
      boxProbExpect D a b W (fun x ↦ Real.exp (-c x)) :=
    boxProbExpect_mono hlt hW
      (continuous_const.mul ((continuous_const.mul hcm).add continuous_const))
      (Real.continuous_exp.comp hc.neg) (fun x _ ↦ by
        have h2 := Real.add_one_le_exp (-(c x - m))
        have e : Real.exp (-c x) = Real.exp (-m) * Real.exp (-(c x - m)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have e2 : (-1) * (c x - m) + 1 = -(c x - m) + 1 := by ring
        rw [e, e2]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  rw [boxProbExpect_const_mul (φ := fun x ↦ (-1) * (c x - m) + 1) hW
      ((continuous_const.mul hcm).add continuous_const) (Real.exp (-m)),
    boxProbExpect_add (φ := fun x ↦ (-1) * (c x - m)) (ψ := fun _ ↦ (1 : ℝ)) hW
      (continuous_const.mul hcm) continuous_const,
    boxProbExpect_const_mul (φ := fun x ↦ c x - m) hW hcm (-1), hmean, mul_zero, zero_add,
    boxProbExpect_const hlt hW, mul_one] at h1
  exact h1

/-- **`MFS1`, the upper half (`boxFreeEnergy_sub_le`).** `F W' - F W ≤ E_W (W' - W)`. -/
theorem boxFreeEnergy_sub_le (hlt : a < b) {W W' : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hW' : Continuous W') :
    boxFreeEnergy D a b W' - boxFreeEnergy D a b W ≤
      boxProbExpect D a b W (fun x ↦ W' x - W x) := by
  have hZ := boxPartition_pos hlt hW
  have hZ' := boxPartition_pos hlt hW'
  have hbf : Continuous fun x : Fin D → ℝ ↦ W' x - W x := hW'.sub hW
  have hq : boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x))) =
      boxIterIntegral D a b (fun x ↦ Real.exp (-W' x)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) := by
    unfold boxProbExpect
    have h2 : (fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) * Real.exp (-W x)) =
        fun x ↦ Real.exp (-W' x) := by
      funext x
      have e : -(W' x - W x) + -W x = -W' x := by ring
      rw [← Real.exp_add, e]
    rw [h2]
  have hjen := boxProbExpect_exp_neg_ge hlt hW hbf
  rw [hq] at hjen
  have hpos : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-W' x)) /
      boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) := div_pos hZ' hZ
  have h3 := (Real.le_log_iff_exp_le hpos).mpr hjen
  rw [Real.log_div hZ'.ne' hZ.ne'] at h3
  unfold boxFreeEnergy
  linarith

/-- **`MFS1`, the lower half (`le_boxFreeEnergy_sub`).** `E_W' (W' - W) ≤ F W' - F W`. -/
theorem le_boxFreeEnergy_sub (hlt : a < b) {W W' : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hW' : Continuous W') :
    boxProbExpect D a b W' (fun x ↦ W' x - W x) ≤
      boxFreeEnergy D a b W' - boxFreeEnergy D a b W := by
  have h := boxFreeEnergy_sub_le hlt hW' hW
  have hneg : boxProbExpect D a b W' (fun x ↦ W x - W' x) =
      -boxProbExpect D a b W' (fun x ↦ W' x - W x) := by
    have e : (fun x : Fin D → ℝ ↦ W x - W' x) = fun x ↦ (-1) * (W' x - W x) := by
      funext x
      ring
    rw [e, boxProbExpect_const_mul (φ := fun x ↦ W' x - W x) hW' (hW'.sub hW) (-1)]
    ring
  rw [hneg] at h
  linarith

/-! ## Section 1 (`MFS2`). One step of the mixed difference -/

/-- **`MFS2` (`boxFreeEnergy_mixed_step_le`).** One step in `s` of the mixed difference of the
    free energy between `t = 0` and `t = 1`. -/
theorem boxFreeEnergy_mixed_step_le {κ ℓ₁ ℓ₂ m : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂) {Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Φ s t (fun i ↦ (x i + y i) / 2) ≤
        (Φ s t x + Φ s t y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s' 0 x - Φ s 0 x) - (Φ s' 0 y - Φ s 0 y)| ≤
        ℓ₁ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s t' x - Φ s t x) - (Φ s t' y - Φ s t y)| ≤
        ℓ₂ * |t' - t| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) →
      (Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x) ≤ m * |s' - s|)
    {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    (boxFreeEnergy D a b (Φ s' 1) - boxFreeEnergy D a b (Φ s 1)) -
        (boxFreeEnergy D a b (Φ s' 0) - boxFreeEnergy D a b (Φ s 0)) ≤
      m * |s' - s| + ℓ₁ * |s' - s| * ℓ₂ / κ + ℓ₁ * |s' - s| * (ℓ₁ * |s' - s|) / κ := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd1 : Continuous fun x : Fin D → ℝ ↦ Φ s' 1 x - Φ s 1 x :=
    (hc s' hs' 1 h11).sub (hc s hs 1 h11)
  have hd0 : Continuous fun x : Fin D → ℝ ↦ Φ s' 0 x - Φ s 0 x :=
    (hc s' hs' 0 h01).sub (hc s hs 0 h01)
  have hL : 0 ≤ ℓ₁ * |s' - s| := mul_nonneg hℓ₁ (abs_nonneg _)
  -- the sandwich at `t = 1` (from above) and at `t = 0` (from below)
  have hup := boxFreeEnergy_sub_le hlt (hc s hs 1 h11) (hc s' hs' 1 h11)
  have hlow := le_boxFreeEnergy_sub hlt (hc s hs 0 h01) (hc s' hs' 0 h01)
  -- the mixed difference of the density
  have ht1 : boxProbExpect D a b (Φ s 1) (fun x ↦ Φ s' 1 x - Φ s 1 x) ≤
      boxProbExpect D a b (Φ s 1) (fun x ↦ Φ s' 0 x - Φ s 0 x) + m * |s' - s| := by
    have h := boxProbExpect_mono (φ := fun x ↦ Φ s' 1 x - Φ s 1 x)
      (ψ := fun x ↦ (Φ s' 0 x - Φ s 0 x) + m * |s' - s|) hlt (hc s hs 1 h11) hd1
      (hd0.add continuous_const) (fun x hx ↦ by
        have h4 := h3 s hs s' hs' x hx
        linarith)
    rw [boxProbExpect_add (φ := fun x ↦ Φ s' 0 x - Φ s 0 x) (ψ := fun _ ↦ m * |s' - s|)
        (hc s hs 1 h11) hd0 continuous_const,
      boxProbExpect_const hlt (hc s hs 1 h11)] at h
    exact h
  -- the change of the fibre in `t`, at `s`
  have ht2 : |boxProbExpect D a b (Φ s 1) (fun x ↦ Φ s' 0 x - Φ s 0 x) -
      boxProbExpect D a b (Φ s 0) (fun x ↦ Φ s' 0 x - Φ s 0 x)| ≤
      ℓ₁ * |s' - s| * ℓ₂ / κ :=
    boxProbExpect_mean_response_le_of_family hlt hκ hL hℓ₂ (W := Φ s)
      (g := fun x ↦ Φ s' 0 x - Φ s 0 x) (fun u hu ↦ hc s hs u hu) hd0
      (fun u hu ↦ hsc s hs u hu) (h1 s hs s' hs') (fun u hu u' hu' ↦ h2 s hs u hu u' hu')
  -- the change of the fibre in `s`, at `t = 0`
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, s + u * (s' - s) ∈ Set.Icc (0 : ℝ) 1 := fun u hu ↦ by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hs.1, mul_nonneg hu.1 hs'.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.2),
        mul_nonneg hu.1 (sub_nonneg.mpr hs'.2)]
  have ht3 : |boxProbExpect D a b (Φ (s + 1 * (s' - s)) 0) (fun x ↦ Φ s' 0 x - Φ s 0 x) -
      boxProbExpect D a b (Φ (s + 0 * (s' - s)) 0) (fun x ↦ Φ s' 0 x - Φ s 0 x)| ≤
      ℓ₁ * |s' - s| * (ℓ₁ * |s' - s|) / κ :=
    boxProbExpect_mean_response_le_of_family hlt hκ hL hL
      (W := fun u ↦ Φ (s + u * (s' - s)) 0) (g := fun x ↦ Φ s' 0 x - Φ s 0 x)
      (fun u hu ↦ hc _ (hmem u hu) 0 h01) hd0 (fun u hu ↦ hsc _ (hmem u hu) 0 h01)
      (h1 s hs s' hs') (fun u hu u' hu' x y hx hy ↦ by
        have h := h1 _ (hmem u hu) _ (hmem u' hu') x y hx hy
        have e : s + u' * (s' - s) - (s + u * (s' - s)) = (u' - u) * (s' - s) := by ring
        rw [e, abs_mul] at h
        have e2 : ℓ₁ * (|u' - u| * |s' - s|) = ℓ₁ * |s' - s| * |u' - u| := by ring
        rw [e2] at h
        exact h)
  have e1 : s + 1 * (s' - s) = s' := by ring
  have e0 : s + 0 * (s' - s) = s := by ring
  rw [e1, e0] at ht3
  have h2' := (abs_le.mp ht2).2
  have h3' := (abs_le.mp ht3).1
  linarith

/-! ## Section 2 (`MFS3`). The mixed difference -/

/-- **`MFS3`, one side (`boxFreeEnergy_mixed_difference_le`).** The mixed difference of the
    free energy over the square `[0, 1]^2` is at most `m + ℓ₁ * ℓ₂ / κ`. -/
theorem boxFreeEnergy_mixed_difference_le {κ ℓ₁ ℓ₂ m : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂) {Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Φ s t (fun i ↦ (x i + y i) / 2) ≤
        (Φ s t x + Φ s t y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s' 0 x - Φ s 0 x) - (Φ s' 0 y - Φ s 0 y)| ≤
        ℓ₁ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s t' x - Φ s t x) - (Φ s t' y - Φ s t y)| ≤
        ℓ₂ * |t' - t| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) →
      (Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x) ≤ m * |s' - s|) :
    (boxFreeEnergy D a b (Φ 1 1) - boxFreeEnergy D a b (Φ 0 1)) -
        (boxFreeEnergy D a b (Φ 1 0) - boxFreeEnergy D a b (Φ 0 0)) ≤ m + ℓ₁ * ℓ₂ / κ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (boxFreeEnergy D a b (Φ 1 1) - boxFreeEnergy D a b (Φ 0 1)) -
      (boxFreeEnergy D a b (Φ 1 0) - boxFreeEnergy D a b (Φ 0 0)) := ⟨_, rfl⟩
  rw [← hM]
  -- the bound with `N` steps
  have hNb : ∀ N : ℕ, 0 < N → M ≤ m + ℓ₁ * ℓ₂ / κ + ℓ₁ ^ 2 / κ * (1 / (N : ℝ)) := by
    intro N hNpos
    rw [hM]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / (N : ℝ) := ⟨_, rfl⟩
    have hNh : (N : ℝ) * h = 1 := by
      rw [hh]
      exact mul_one_div_cancel hNr.ne'
    have hs_mem : ∀ i : ℕ, i ≤ N → ((i : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      ⟨div_nonneg (Nat.cast_nonneg i) hNr.le, (div_le_one hNr).mpr (by exact_mod_cast hi)⟩
    have hstep : ∀ i ∈ Finset.range N,
        (boxFreeEnergy D a b (Φ (((i + 1 : ℕ) : ℝ) / N) 1) -
            boxFreeEnergy D a b (Φ ((i : ℝ) / N) 1)) -
          (boxFreeEnergy D a b (Φ (((i + 1 : ℕ) : ℝ) / N) 0) -
            boxFreeEnergy D a b (Φ ((i : ℝ) / N) 0)) ≤
        m * h + ℓ₁ * h * ℓ₂ / κ + ℓ₁ * h * (ℓ₁ * h) / κ := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hst := boxFreeEnergy_mixed_step_le hlt hκ hℓ₁ hℓ₂ hc hsc h1 h2 h3
        (hs_mem i hiN.le) (hs_mem (i + 1) hiN)
      have hgap : |((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N| = h := by
        have e : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / (N : ℝ) := by
          push_cast
          ring
        rw [e, abs_of_pos (one_div_pos.mpr hNr), hh]
      rwa [hgap] at hst
    have htel1 := Finset.sum_range_sub
      (fun i : ℕ ↦ boxFreeEnergy D a b (Φ ((i : ℝ) / N) 1)) N
    have htel0 := Finset.sum_range_sub
      (fun i : ℕ ↦ boxFreeEnergy D a b (Φ ((i : ℝ) / N) 0)) N
    simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at htel1 htel0
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, htel1, htel0, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have e : (N : ℝ) * (m * h + ℓ₁ * h * ℓ₂ / κ + ℓ₁ * h * (ℓ₁ * h) / κ) =
        m * ((N : ℝ) * h) + ℓ₁ * ℓ₂ / κ * ((N : ℝ) * h) + ℓ₁ ^ 2 / κ * h * ((N : ℝ) * h) := by
      ring
    rw [e, hNh, mul_one, mul_one, mul_one, hh] at hsum
    exact hsum
  -- the limit `N → ∞`
  refine le_of_not_gt fun hgt ↦ ?_
  have hgap : 0 < M - (m + ℓ₁ * ℓ₂ / κ) := by linarith
  have he0 : 0 ≤ ℓ₁ ^ 2 / κ := div_nonneg (sq_nonneg _) hκ.le
  obtain ⟨N, hNbig⟩ := exists_nat_gt (ℓ₁ ^ 2 / κ / (M - (m + ℓ₁ * ℓ₂ / κ)) + 1)
  have hq0 : 0 ≤ ℓ₁ ^ 2 / κ / (M - (m + ℓ₁ * ℓ₂ / κ)) := div_nonneg he0 hgap.le
  have hNr : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hNr
  have hb := hNb N hNpos
  have h2 : ℓ₁ ^ 2 / κ / (M - (m + ℓ₁ * ℓ₂ / κ)) < N := by linarith
  have h3 := (div_lt_iff₀ hgap).mp h2
  have h4 : ℓ₁ ^ 2 / κ * (1 / (N : ℝ)) < M - (m + ℓ₁ * ℓ₂ / κ) := by
    rw [mul_one_div, div_lt_iff₀ hNr, mul_comm (M - (m + ℓ₁ * ℓ₂ / κ)) (N : ℝ)]
    exact h3
  linarith

/-- **`MFS3` (`boxFreeEnergy_abs_mixed_difference_le`).** THE MIXED DIFFERENCE OF THE FREE
    ENERGY. Along a two-parameter family of continuous densities on a box that are midpoint
    strongly convex with the modulus `κ`, whose differences in `s` are `ℓ₁ |s' - s|`-Lipschitz,
    whose differences in `t` are `ℓ₂ |t' - t|`-Lipschitz and whose mixed difference between
    `t = 0` and `t = 1` is at most `m |s' - s|` in absolute value:
    `|(F (Φ 1 1) - F (Φ 0 1)) - (F (Φ 1 0) - F (Φ 0 0))| ≤ m + ℓ₁ * ℓ₂ / κ`. -/
theorem boxFreeEnergy_abs_mixed_difference_le {κ ℓ₁ ℓ₂ m : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂) {Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Φ s t (fun i ↦ (x i + y i) / 2) ≤
        (Φ s t x + Φ s t y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s' t x - Φ s t x) - (Φ s' t y - Φ s t y)| ≤
        ℓ₁ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s t' x - Φ s t x) - (Φ s t' y - Φ s t y)| ≤
        ℓ₂ * |t' - t| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) →
      |(Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x)| ≤ m * |s' - s|) :
    |(boxFreeEnergy D a b (Φ 1 1) - boxFreeEnergy D a b (Φ 0 1)) -
        (boxFreeEnergy D a b (Φ 1 0) - boxFreeEnergy D a b (Φ 0 0))| ≤ m + ℓ₁ * ℓ₂ / κ := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hup := boxFreeEnergy_mixed_difference_le (m := m) hlt hκ hℓ₁ hℓ₂ hc hsc
    (fun s hs s' hs' ↦ h1 s hs s' hs' 0 h01) h2
    (fun s hs s' hs' x hx ↦ (abs_le.mp (h3 s hs s' hs' x hx)).2)
  have hrev : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e1 : (1 : ℝ) - 1 = 0 := sub_self 1
  have e0 : (1 : ℝ) - 0 = 1 := sub_zero 1
  have hdown := boxFreeEnergy_mixed_difference_le (m := m) hlt hκ hℓ₁ hℓ₂
    (Φ := fun s t ↦ Φ s (1 - t))
    (fun s hs t ht ↦ hc s hs _ (hrev t ht)) (fun s hs t ht ↦ hsc s hs _ (hrev t ht))
    (fun s hs s' hs' ↦ h1 s hs s' hs' _ (hrev 0 h01))
    (fun s hs t ht t' ht' x y hx hy ↦ by
      have h := h2 s hs _ (hrev t ht) _ (hrev t' ht') x y hx hy
      have e : 1 - t' - (1 - t) = -(t' - t) := by ring
      rw [e, abs_neg] at h
      exact h)
    (fun s hs s' hs' x hx ↦ by
      have h := (abs_le.mp (h3 s hs s' hs' x hx)).1
      rw [e1, e0]
      linarith)
  rw [e1, e0] at hdown
  rw [abs_le]
  constructor <;> linarith

end

end Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
