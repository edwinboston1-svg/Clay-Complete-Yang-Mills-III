/-
  Aperanton.LocalLipschitzL2PoincareOnBox4D
  The variance of a function under a midpoint strongly convex density on a box is at most the
  mean of its squared local slope over the modulus.
-/
import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

/-!
# The variance bound with the mean of the squared local slope

WHY. Under a density of modulus `κ` on a box, the variance of an `L`-Lipschitz function is at
most `L^2 / κ` (the sharp variance bound of the library). The decay of the influence of an
exterior through a chain of shells that are stiff only jointly needs the same bound with the
MEAN of the squared local slope in the place of its largest value: the slope of a conditional
mean is controlled by a conditional variance, and conditional variances add up on average.

WHAT THE MODULE PROVES.

* `LLP0` (`sqrt_exp_mul_exp`, `one_le_boxProbExpect_exp_of_mean_zero`,
  `two_add_sq_le_boxProbExpect_exp_add`, `boxProbExpect_exp_sub_ge`). The square root of a
  product of exponentials; under a density, a function of mean zero has `E exp (t H) ≥ 1`;
  `E exp (t H) + E exp (-(t H)) ≥ 2 + t^2 E H^2`; and
  `E exp (ε H - ε^2 Γ / κ') ≥ E exp (ε H) - exp C * (ε^2 E Γ / κ')` when `ε H ≤ C` on the box.
* `LLP1` (`boxProbExpect_local_maurey_product`). THE PRODUCT INEQUALITY WITH A LOCAL SLOPE. If
  `V` is midpoint convex with the modulus `κ` on the box and
  `F x - F y ≤ sqrt (Γ x) |x - y| + M |x - y|^2` there, then for `ε ≥ 0` with
  `4 ε M < κ`: `E exp (ε F - ε^2 Γ / (κ - 4 ε M)) * E exp (-(ε F)) ≤ 1` (Prékopa–Leindler at
  the midpoint, with the weight of the local slope).
* `LLP2` (`boxProbExpect_variance_le_of_local_lipschitz`). THE VARIANCE BOUND. If moreover
  `|F x - F y| ≤ sqrt (Γ x) |x - y| + M |x - y|^2` and `|F| ≤ B_F` on the box, then
  `E F^2 - (E F)^2 ≤ E Γ / κ`. The term `M |x - y|^2` leaves no trace in the bound.

THE DOMAIN OF THE THEOREMS. Continuous `V`, `F`, `Γ ≥ 0` on a box `[a, b]^D` with `a < b`;
`V` midpoint convex with a modulus `κ > 0` on the box; `F` bounded on the box. No derivative of
`F` is taken: the local slope is a hypothesis on differences.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

namespace Aperanton.LocalLipschitzL2PoincareOnBox4D

noncomputable section

variable {D : ℕ} {a b : ℝ}

/-! ## Section 0 (`LLP0`). Exponentials under a box density -/

/-- The square root of a product of two exponentials. -/
theorem sqrt_exp_mul_exp (P Q : ℝ) :
    Real.sqrt (Real.exp P * Real.exp Q) = Real.exp ((P + Q) / 2) := by
  have h : Real.exp P * Real.exp Q = (Real.exp ((P + Q) / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h, Real.sqrt_sq (Real.exp_pos _).le]

/-- A function of mean zero has `E exp (t H) ≥ 1`. -/
theorem one_le_boxProbExpect_exp_of_mean_zero (hlt : a < b) {V H : (Fin D → ℝ) → ℝ}
    (hV : Continuous V) (hH : Continuous H) (hmean : boxProbExpect D a b V H = 0) (t : ℝ) :
    1 ≤ boxProbExpect D a b V (fun x ↦ Real.exp (t * H x)) := by
  have hcA : Continuous fun x : Fin D → ℝ ↦ Real.exp (t * H x) :=
    Real.continuous_exp.comp (continuous_const.mul hH)
  have h1 : boxProbExpect D a b V (fun x ↦ t * H x + 1) ≤
      boxProbExpect D a b V (fun x ↦ Real.exp (t * H x)) :=
    boxProbExpect_mono hlt hV ((continuous_const.mul hH).add continuous_const) hcA
      (fun x _ ↦ Real.add_one_le_exp _)
  rw [boxProbExpect_add (φ := fun x ↦ t * H x) (ψ := fun _ ↦ (1 : ℝ)) hV
      (continuous_const.mul hH) continuous_const,
    boxProbExpect_const_mul (φ := H) hV hH t, hmean, mul_zero, zero_add,
    boxProbExpect_const hlt hV] at h1
  exact h1

/-- `E exp (t H) + E exp (-(t H)) ≥ 2 + t^2 E H^2`. -/
theorem two_add_sq_le_boxProbExpect_exp_add (hlt : a < b) {V H : (Fin D → ℝ) → ℝ}
    (hV : Continuous V) (hH : Continuous H) (t : ℝ) :
    2 + t ^ 2 * boxProbExpect D a b V (fun x ↦ H x ^ 2) ≤
      boxProbExpect D a b V (fun x ↦ Real.exp (t * H x)) +
        boxProbExpect D a b V (fun x ↦ Real.exp (-(t * H x))) := by
  have hcA : Continuous fun x : Fin D → ℝ ↦ Real.exp (t * H x) :=
    Real.continuous_exp.comp (continuous_const.mul hH)
  have hcB : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(t * H x)) :=
    Real.continuous_exp.comp (continuous_const.mul hH).neg
  have h1 : boxProbExpect D a b V (fun x ↦ 2 + t ^ 2 * H x ^ 2) ≤
      boxProbExpect D a b V (fun x ↦ Real.exp (t * H x) + Real.exp (-(t * H x))) :=
    boxProbExpect_mono hlt hV (continuous_const.add (continuous_const.mul (hH.pow 2)))
      (hcA.add hcB) (fun x _ ↦ by
        have h2 := two_add_sq_le_exp_add_exp_neg (t * H x)
        have e : (t * H x) ^ 2 = t ^ 2 * H x ^ 2 := by ring
        rw [e] at h2
        exact h2)
  rw [boxProbExpect_add (φ := fun _ ↦ (2 : ℝ)) (ψ := fun x ↦ t ^ 2 * H x ^ 2) hV
      continuous_const (continuous_const.mul (hH.pow 2)),
    boxProbExpect_const hlt hV,
    boxProbExpect_const_mul (φ := fun x ↦ H x ^ 2) hV (hH.pow 2) (t ^ 2),
    boxProbExpect_add (φ := fun x ↦ Real.exp (t * H x))
      (ψ := fun x ↦ Real.exp (-(t * H x))) hV hcA hcB] at h1
  exact h1

/-- `E exp (ε H - ε^2 Γ / κ') ≥ E exp (ε H) - exp C * (ε^2 E Γ / κ')` when `ε H ≤ C` on the
    box. -/
theorem boxProbExpect_exp_sub_ge {κ' ε C : ℝ} (hlt : a < b) (hκ' : 0 < κ')
    {V H Γ : (Fin D → ℝ) → ℝ} (hV : Continuous V) (hH : Continuous H) (hΓ : Continuous Γ)
    (hΓ0 : ∀ x, 0 ≤ Γ x)
    (hHb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → ε * H x ≤ C) :
    boxProbExpect D a b V (fun x ↦ Real.exp (ε * H x)) -
        Real.exp C * (ε ^ 2 * boxProbExpect D a b V Γ / κ') ≤
      boxProbExpect D a b V (fun x ↦ Real.exp (ε * H x - ε ^ 2 * Γ x / κ')) := by
  have hcA : Continuous fun x : Fin D → ℝ ↦ Real.exp (ε * H x) :=
    Real.continuous_exp.comp (continuous_const.mul hH)
  have hcG : Continuous fun x : Fin D → ℝ ↦ Real.exp C * (ε ^ 2 / κ') * Γ x :=
    continuous_const.mul hΓ
  have hcL : Continuous fun x : Fin D → ℝ ↦ Real.exp (ε * H x - ε ^ 2 * Γ x / κ') :=
    Real.continuous_exp.comp
      ((continuous_const.mul hH).sub ((continuous_const.mul hΓ).div_const κ'))
  have h1 : boxProbExpect D a b V
        (fun x ↦ Real.exp (ε * H x) - Real.exp C * (ε ^ 2 / κ') * Γ x) ≤
      boxProbExpect D a b V (fun x ↦ Real.exp (ε * H x - ε ^ 2 * Γ x / κ')) :=
    boxProbExpect_mono hlt hV (hcA.sub hcG) hcL (fun x hx ↦ by
      have ha0 : 0 ≤ ε ^ 2 * Γ x / κ' :=
        div_nonneg (mul_nonneg (sq_nonneg ε) (hΓ0 x)) hκ'.le
      have h2 : Real.exp (ε * H x) ≤ Real.exp C := Real.exp_le_exp.mpr (hHb x hx)
      have h3 := Real.add_one_le_exp (-(ε ^ 2 * Γ x / κ'))
      have e : Real.exp (ε * H x - ε ^ 2 * Γ x / κ') =
          Real.exp (ε * H x) * Real.exp (-(ε ^ 2 * Γ x / κ')) := by
        rw [sub_eq_add_neg, Real.exp_add]
      have p1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (ε * H x)).le
      have p2 := mul_le_mul_of_nonneg_right h2 ha0
      have e2 : Real.exp C * (ε ^ 2 / κ') * Γ x = Real.exp C * (ε ^ 2 * Γ x / κ') := by ring
      rw [e, e2]
      nlinarith [p1, p2])
  rw [boxProbExpect_sub (φ := fun x ↦ Real.exp (ε * H x))
      (ψ := fun x ↦ Real.exp C * (ε ^ 2 / κ') * Γ x) hV hcA hcG,
    boxProbExpect_const_mul (φ := Γ) hV hΓ (Real.exp C * (ε ^ 2 / κ'))] at h1
  have e3 : Real.exp C * (ε ^ 2 / κ') * boxProbExpect D a b V Γ =
      Real.exp C * (ε ^ 2 * boxProbExpect D a b V Γ / κ') := by ring
  rw [e3] at h1
  exact h1

/-! ## Section 1 (`LLP1`). The product inequality with a local slope -/

/-- **`LLP1` (`boxProbExpect_local_maurey_product`).** THE PRODUCT INEQUALITY WITH A LOCAL
    SLOPE. -/
theorem boxProbExpect_local_maurey_product {κ M ε : ℝ} (hlt : a < b) (hε : 0 ≤ ε)
    (hκM : 0 < κ - 4 * ε * M) {V F Γ : (Fin D → ℝ) → ℝ} (hV : Continuous V)
    (hF : Continuous F) (hΓ : Continuous Γ) (hΓ0 : ∀ x, 0 ≤ Γ x)
    (hV_sc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      V (fun i ↦ (x i + y i) / 2) ≤
        (V x + V y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hloc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      F x - F y ≤ Real.sqrt (Γ x) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) +
        M * ∑ i : Fin D, (x i - y i) ^ 2) :
    boxProbExpect D a b V (fun x ↦ Real.exp (ε * F x - ε ^ 2 * Γ x / (κ - 4 * ε * M))) *
      boxProbExpect D a b V (fun y ↦ Real.exp (-(ε * F y))) ≤ 1 := by
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℝ, κ' = κ - 4 * ε * M := ⟨_, rfl⟩
  rw [← hκ'] at hκM ⊢
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-V x) := Real.continuous_exp.comp hV.neg
  have hc1 : Continuous fun x : Fin D → ℝ ↦ Real.exp (ε * F x - ε ^ 2 * Γ x / κ') :=
    Real.continuous_exp.comp
      ((continuous_const.mul hF).sub ((continuous_const.mul hΓ).div_const κ'))
  have hc2 : Continuous fun y : Fin D → ℝ ↦ Real.exp (-(ε * F y)) :=
    Real.continuous_exp.comp (continuous_const.mul hF).neg
  have hmid : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Real.sqrt ((Real.exp (ε * F x - ε ^ 2 * Γ x / κ') * Real.exp (-V x)) *
          (Real.exp (-(ε * F y)) * Real.exp (-V y))) ≤
        Real.exp (-V (fun i ↦ (x i + y i) / 2)) := by
    intro x y hx hy
    have e1 : Real.exp (ε * F x - ε ^ 2 * Γ x / κ') * Real.exp (-V x) *
        (Real.exp (-(ε * F y)) * Real.exp (-V y)) =
        Real.exp (ε * F x - ε ^ 2 * Γ x / κ' + -V x) * Real.exp (-(ε * F y) + -V y) := by
      rw [Real.exp_add, Real.exp_add]
    rw [e1, sqrt_exp_mul_exp]
    refine Real.exp_le_exp.mpr ?_
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.sqrt (Γ x) := ⟨_, rfl⟩
    have hr2 : r ^ 2 = ∑ i : Fin D, (x i - y i) ^ 2 := by
      rw [hr]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hg2 : g ^ 2 = Γ x := by
      rw [hg]
      exact Real.sq_sqrt (hΓ0 x)
    have h1 := hV_sc x y hx hy
    have h2 := hloc x y hx hy
    rw [← hr, ← hg, ← hr2] at h2
    rw [← hr2] at h1
    have h3 : ε * (F x - F y) ≤ ε * (g * r + M * r ^ 2) := mul_le_mul_of_nonneg_left h2 hε
    have hq : 0 ≤ (κ' * r - 2 * ε * g) ^ 2 / (8 * κ') :=
      div_nonneg (sq_nonneg _) (by linarith)
    have hqe : (κ' * r - 2 * ε * g) ^ 2 / (8 * κ') =
        κ' * r ^ 2 / 8 - ε * g * r / 2 + ε ^ 2 * g ^ 2 / (2 * κ') := by
      field_simp
      ring
    have hk : κ' * r ^ 2 / 8 = κ / 8 * r ^ 2 - ε * M * r ^ 2 / 2 := by
      rw [hκ']
      ring
    have hΓe : ε ^ 2 * Γ x / κ' / 2 = ε ^ 2 * g ^ 2 / (2 * κ') := by
      rw [hg2]
      field_simp
    have e3 : (ε * F x - ε ^ 2 * Γ x / κ' + -V x + (-(ε * F y) + -V y)) / 2 =
        ε * (F x - F y) / 2 - ε ^ 2 * Γ x / κ' / 2 - (V x + V y) / 2 := by ring
    rw [e3, hΓe]
    rw [hqe, hk] at hq
    linarith
  have hpl := prekopa_leindler_box_pos_midpoint hlt D
    (g₁ := fun x ↦ Real.exp (ε * F x - ε ^ 2 * Γ x / κ') * Real.exp (-V x))
    (g₂ := fun y ↦ Real.exp (-(ε * F y)) * Real.exp (-V y))
    (h := fun z ↦ Real.exp (-V z)) (hc1.mul hw) (hc2.mul hw) hw
    (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (fun y _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
  have hZ := boxPartition_pos (D := D) hlt hV
  have hsq := (Real.sqrt_le_iff.mp hpl).2
  have key : boxIterIntegral D a b
        (fun x ↦ Real.exp (ε * F x - ε ^ 2 * Γ x / κ') * Real.exp (-V x)) /
          boxIterIntegral D a b (fun z ↦ Real.exp (-V z)) *
      (boxIterIntegral D a b (fun y ↦ Real.exp (-(ε * F y)) * Real.exp (-V y)) /
          boxIterIntegral D a b (fun z ↦ Real.exp (-V z))) ≤ 1 := by
    rw [div_mul_div_comm, div_le_one (mul_pos hZ hZ)]
    exact hsq.trans (le_of_eq (sq _))
  exact key

/-! ## Section 2 (`LLP2`). The variance bound -/

/-- **`LLP2` (`boxProbExpect_variance_le_of_local_lipschitz`).** THE VARIANCE IS AT MOST THE
    MEAN OF THE SQUARED LOCAL SLOPE OVER THE MODULUS. -/
theorem boxProbExpect_variance_le_of_local_lipschitz {κ M BF : ℝ} (hlt : a < b)
    (hκ : 0 < κ) {V F Γ : (Fin D → ℝ) → ℝ} (hV : Continuous V) (hF : Continuous F)
    (hΓ : Continuous Γ) (hΓ0 : ∀ x, 0 ≤ Γ x)
    (hV_sc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      V (fun i ↦ (x i + y i) / 2) ≤
        (V x + V y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hloc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |F x - F y| ≤ Real.sqrt (Γ x) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) +
        M * ∑ i : Fin D, (x i - y i) ^ 2)
    (hFb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F x| ≤ BF) :
    boxProbExpect D a b V (fun x ↦ F x ^ 2) - (boxProbExpect D a b V F) ^ 2 ≤
      boxProbExpect D a b V Γ / κ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b V F := ⟨_, rfl⟩
  obtain ⟨Vv, hVv⟩ : ∃ Vv : ℝ, Vv = boxProbExpect D a b V (fun x ↦ (F x - m) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = boxProbExpect D a b V Γ := ⟨_, rfl⟩
  have hh : Continuous fun x : Fin D → ℝ ↦ F x - m := hF.sub continuous_const
  have hhn : Continuous fun x : Fin D → ℝ ↦ -(F x - m) := hh.neg
  rw [← hm, ← boxProbExpect_centered_sq hlt hV hF m hm, ← hVv, ← hG]
  have hmean : boxProbExpect D a b V (fun x ↦ F x - m) = 0 := by
    rw [boxProbExpect_sub hV hF continuous_const, boxProbExpect_const hlt hV, ← hm, sub_self]
  have hmlo : -BF ≤ m := by
    have h := boxProbExpect_mono hlt hV (continuous_const (y := -BF)) hF
      (fun x hx ↦ (abs_le.mp (hFb x hx)).1)
    rwa [boxProbExpect_const hlt hV, ← hm] at h
  have hmhi : m ≤ BF := by
    have h := boxProbExpect_mono hlt hV hF (continuous_const (y := BF))
      (fun x hx ↦ (abs_le.mp (hFb x hx)).2)
    rwa [boxProbExpect_const hlt hV, ← hm] at h
  -- the estimate at every small `ε`
  have hstep : ∀ ε : ℝ, 0 < ε → 0 < κ - 4 * ε * M →
      Real.exp (2 * ε * BF) * (ε ^ 2 * G / (κ - 4 * ε * M)) ≤ 2 →
      Vv ≤ Real.exp (2 * ε * BF) * (G / (κ - 4 * ε * M)) * (1 + ε ^ 2 * Vv / 2) := by
    intro ε hε hκ' hη2
    obtain ⟨A, hA⟩ : ∃ A : ℝ,
        A = boxProbExpect D a b V (fun x ↦ Real.exp (ε * (F x - m))) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ,
        B = boxProbExpect D a b V (fun x ↦ Real.exp (-(ε * (F x - m)))) := ⟨_, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η : ℝ,
        η = Real.exp (2 * ε * BF) * (ε ^ 2 * G / (κ - 4 * ε * M)) := ⟨_, rfl⟩
    rw [← hη] at hη2
    have eBm : (fun x : Fin D → ℝ ↦ Real.exp (ε * -(F x - m))) =
        fun x ↦ Real.exp (-(ε * (F x - m))) := by
      funext x
      congr 1
      ring
    have eAm : (fun x : Fin D → ℝ ↦ Real.exp (-(ε * -(F x - m)))) =
        fun x ↦ Real.exp (ε * (F x - m)) := by
      funext x
      congr 1
      ring
    have hA1 : 1 ≤ A := by
      rw [hA]
      exact one_le_boxProbExpect_exp_of_mean_zero hlt hV hh hmean ε
    have hB1 : 1 ≤ B := by
      have hmean' : boxProbExpect D a b V (fun x ↦ -(F x - m)) = 0 := by
        have e : (fun x : Fin D → ℝ ↦ -(F x - m)) = fun x ↦ (-1) * (F x - m) := by
          funext x
          ring
        rw [e, boxProbExpect_const_mul (φ := fun x ↦ F x - m) hV hh (-1), hmean, mul_zero]
      have h := one_le_boxProbExpect_exp_of_mean_zero hlt hV hhn hmean' ε
      rw [eBm, ← hB] at h
      exact h
    have hAB : 2 + ε ^ 2 * Vv ≤ A + B := by
      have h := two_add_sq_le_boxProbExpect_exp_add hlt hV hh ε
      rw [← hVv, ← hA, ← hB] at h
      exact h
    -- the two product inequalities
    have hp1 : boxProbExpect D a b V
          (fun x ↦ Real.exp (ε * (F x - m) - ε ^ 2 * Γ x / (κ - 4 * ε * M))) * B ≤ 1 := by
      have h := boxProbExpect_local_maurey_product (M := M) hlt hε.le hκ' hV hh hΓ hΓ0 hV_sc
        (fun x y hx hy ↦ by
          have h1 := hloc x y hx hy
          have h2 : (F x - m) - (F y - m) ≤ |F x - F y| := by
            have e : (F x - m) - (F y - m) = F x - F y := by ring
            rw [e]
            exact le_abs_self _
          exact h2.trans h1)
      rw [← hB] at h
      exact h
    have hp2 : boxProbExpect D a b V
          (fun x ↦ Real.exp (ε * -(F x - m) - ε ^ 2 * Γ x / (κ - 4 * ε * M))) * A ≤ 1 := by
      have h := boxProbExpect_local_maurey_product (M := M) hlt hε.le hκ' hV hhn hΓ hΓ0
        hV_sc (fun x y hx hy ↦ by
          have h1 := hloc x y hx hy
          have h2 : -(F x - m) - -(F y - m) ≤ |F x - F y| := by
            have e : -(F x - m) - -(F y - m) = -(F x - F y) := by ring
            rw [e]
            exact neg_le_abs _
          exact h2.trans h1)
      rw [eAm, ← hA] at h
      exact h
    -- the two lower bounds
    have hl1 : A - η ≤ boxProbExpect D a b V
        (fun x ↦ Real.exp (ε * (F x - m) - ε ^ 2 * Γ x / (κ - 4 * ε * M))) := by
      have h := boxProbExpect_exp_sub_ge (ε := ε) (C := 2 * ε * BF) hlt hκ' hV hh hΓ hΓ0
        (fun x hx ↦ by
          have h1 : F x - m ≤ 2 * BF := by linarith [(abs_le.mp (hFb x hx)).2]
          have h2 := mul_le_mul_of_nonneg_left h1 hε.le
          linarith)
      rw [← hA, ← hG, ← hη] at h
      exact h
    have hl2 : B - η ≤ boxProbExpect D a b V
        (fun x ↦ Real.exp (ε * -(F x - m) - ε ^ 2 * Γ x / (κ - 4 * ε * M))) := by
      have h := boxProbExpect_exp_sub_ge (ε := ε) (C := 2 * ε * BF) hlt hκ' hV hhn hΓ hΓ0
        (fun x hx ↦ by
          have h1 : -(F x - m) ≤ 2 * BF := by linarith [(abs_le.mp (hFb x hx)).1]
          have h2 := mul_le_mul_of_nonneg_left h1 hε.le
          linarith)
      rw [eBm, ← hB, ← hG, ← hη] at h
      exact h
    have hG0 : 0 ≤ G := by
      rw [hG]
      exact boxProbExpect_nonneg hlt hV hΓ (fun x _ ↦ hΓ0 x)
    have hη0 : 0 ≤ η := by
      rw [hη]
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (mul_nonneg (sq_nonneg ε) hG0) hκ'.le)
    have hVv0 : 0 ≤ Vv := by
      rw [hVv]
      exact boxProbExpect_nonneg hlt hV (hh.pow 2) (fun x _ ↦ sq_nonneg _)
    have h1 : (A - η) * B ≤ 1 :=
      (mul_le_mul_of_nonneg_right hl1 (by linarith)).trans hp1
    have h2 : (B - η) * A ≤ 1 :=
      (mul_le_mul_of_nonneg_right hl2 (by linarith)).trans hp2
    have h3 : A + B - 1 ≤ A * B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1)]
    have h4 : (A + B) * (2 - η) ≤ 4 := by nlinarith [h1, h2, h3]
    have h5 : (2 + ε ^ 2 * Vv) * (2 - η) ≤ 4 :=
      (mul_le_mul_of_nonneg_right hAB (by linarith)).trans h4
    have h6 : ε ^ 2 * Vv ≤ η * (1 + ε ^ 2 * Vv / 2) := by nlinarith [h5]
    have e : η * (1 + ε ^ 2 * Vv / 2) =
        ε ^ 2 * (Real.exp (2 * ε * BF) * (G / (κ - 4 * ε * M)) * (1 + ε ^ 2 * Vv / 2)) := by
      rw [hη]
      ring
    rw [e] at h6
    exact le_of_mul_le_mul_left h6 (pow_pos hε 2)
  -- the limit `ε → 0+`
  have hden : ContinuousAt (fun ε : ℝ ↦ κ - 4 * ε * M) 0 :=
    (continuous_const.sub ((continuous_const.mul continuous_id').mul continuous_const)).continuousAt
  have hden0 : (fun ε : ℝ ↦ κ - 4 * ε * M) 0 ≠ 0 := by
    simp only [mul_zero, zero_mul, sub_zero]
    exact hκ.ne'
  have hexp : ContinuousAt (fun ε : ℝ ↦ Real.exp (2 * ε * BF)) 0 :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id').mul continuous_const)).continuousAt
  have t1 : Tendsto (fun ε : ℝ ↦ 4 * ε * M) (𝓝[>] 0) (𝓝 (4 * 0 * M)) :=
    (((continuous_const.mul continuous_id').mul continuous_const).continuousAt (x := (0 : ℝ))
      ).tendsto.mono_left nhdsWithin_le_nhds
  have e1 : (4 : ℝ) * 0 * M = 0 := by ring
  rw [e1] at t1
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 4 * ε * M < κ := t1.eventually_lt_const hκ
  have cη : ContinuousAt
      (fun ε : ℝ ↦ Real.exp (2 * ε * BF) * (ε ^ 2 * G / (κ - 4 * ε * M))) 0 :=
    hexp.mul (ContinuousAt.div
      ((continuous_id'.pow 2).mul continuous_const).continuousAt hden hden0)
  have t2 : Tendsto (fun ε : ℝ ↦ Real.exp (2 * ε * BF) * (ε ^ 2 * G / (κ - 4 * ε * M)))
      (𝓝[>] 0) (𝓝 (Real.exp (2 * 0 * BF) * ((0 : ℝ) ^ 2 * G / (κ - 4 * 0 * M)))) :=
    cη.tendsto.mono_left nhdsWithin_le_nhds
  have e2 : Real.exp (2 * 0 * BF) * ((0 : ℝ) ^ 2 * G / (κ - 4 * 0 * M)) = 0 := by simp
  rw [e2] at t2
  have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (2 * ε * BF) * (ε ^ 2 * G / (κ - 4 * ε * M)) < 2 :=
    t2.eventually_lt_const zero_lt_two
  have cR : ContinuousAt (fun ε : ℝ ↦
      Real.exp (2 * ε * BF) * (G / (κ - 4 * ε * M)) * (1 + ε ^ 2 * Vv / 2)) 0 :=
    (hexp.mul (ContinuousAt.div continuousAt_const hden hden0)).mul
      (continuous_const.add
        (((continuous_id'.pow 2).mul continuous_const).div_const 2)).continuousAt
  have t3 : Tendsto (fun ε : ℝ ↦
      Real.exp (2 * ε * BF) * (G / (κ - 4 * ε * M)) * (1 + ε ^ 2 * Vv / 2)) (𝓝[>] 0)
      (𝓝 (Real.exp (2 * 0 * BF) * (G / (κ - 4 * 0 * M)) * (1 + (0 : ℝ) ^ 2 * Vv / 2))) :=
    cR.tendsto.mono_left nhdsWithin_le_nhds
  have e3 : Real.exp (2 * 0 * BF) * (G / (κ - 4 * 0 * M)) * (1 + (0 : ℝ) ^ 2 * Vv / 2) =
      G / κ := by simp
  rw [e3] at t3
  refine ge_of_tendsto t3 ?_
  filter_upwards [eventually_mem_nhdsWithin, ev1, ev2] with ε hε h1 h2
  exact hstep ε hε (sub_pos.mpr h1) h2.le

end

end Aperanton.LocalLipschitzL2PoincareOnBox4D
