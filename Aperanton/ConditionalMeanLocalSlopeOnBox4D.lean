/-
  Aperanton.ConditionalMeanLocalSlopeOnBox4D
  The local slope of a conditional mean: its square is at most the cross constant squared
  over the modulus, times the conditional variance.
-/
import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

/-!
# The local slope of a conditional mean

WHY. Along a chain of shells, the influence of the exterior on a shell is carried by the
conditional mean `F y = E_y u` of a function `u` of the next shell outward, under the fibre
density `x ↦ A y x + E₀ x`. The decay of this influence from shell to shell rests on one fact:
the slope of `F` at `y` is controlled by the VARIANCE of `u` under the fibre at `y`, with the
constant `ℓ / sqrt κ` (`ℓ` the cross constant of `A`, `κ` the modulus of the fibres).

WHAT THE MODULE PROVES.

* `CMS0` (`boxProbExpect_mean_response_sq_le_variance`). THE RESPONSE OF A MEAN, WITH THE
  VARIANCE. For two continuous densities `W`, `W'` on a box, `W'` midpoint convex with the
  modulus `κ'`, the difference `W' - W` `L_b`-Lipschitz, and any continuous `g`:
  `(E_W' g - E_W g)^2 ≤ (E_W g^2 - (E_W g)^2) * (exp (L_b^2 / κ') - 1)`. No convexity of `W`
  and no Lipschitz bound of `g` is used.
* `CMS1` (`sqrt_sum_sq_sub_le_diam`, `condMeanSlopeConst`, `condMean_local_slope`). Two points
  of a box are at distance at most `sqrt D * (b - a)`; and for `y, y'` in the box of the
  parameter:
  `|F y - F y'| ≤ sqrt ((ℓ^2 / κ) * Var_y u) * |y - y'| + M * |y - y'|^2`,
  with the constant `M = condMeanSlopeConst` of the box, of `κ`, `ℓ` and of a bound of `|u|`.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; fibres of
modulus `κ > 0`; the cross constant `ℓ` of `A` between the box of the parameter and the box of
the fibre; `u` continuous and bounded on the box of the fibre.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

namespace Aperanton.ConditionalMeanLocalSlopeOnBox4D

noncomputable section

/-! ## Section 0 (`CMS0`). The response of a mean, with the variance -/

/-- **`CMS0` (`boxProbExpect_mean_response_sq_le_variance`).** THE RESPONSE OF A MEAN, WITH THE
    VARIANCE OF THE FUNCTION IN THE PLACE OF ITS LIPSCHITZ CONSTANT. -/
theorem boxProbExpect_mean_response_sq_le_variance {D : ℕ} {a b κ' L_b : ℝ} (hlt : a < b)
    (hκ' : 0 < κ') (hLb : 0 ≤ L_b) {W W' g : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hW' : Continuous W') (hg : Continuous g)
    (hW'_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W' (fun i ↦ (x i + y i) / 2) ≤
        (W' x + W' y) / 2 - (κ' / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hb_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(W' x - W x) - (W' y - W y)| ≤ L_b * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    (boxProbExpect D a b W' g - boxProbExpect D a b W g) ^ 2 ≤
      (boxProbExpect D a b W (fun x ↦ g x ^ 2) - (boxProbExpect D a b W g) ^ 2) *
        (Real.exp (L_b ^ 2 / κ') - 1) := by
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
  have hCS := boxProbExpect_mul_sq_le hlt hW hgm heq
  have hVar0 : 0 ≤ boxProbExpect D a b W (fun x ↦ (g x - m) ^ 2) :=
    boxProbExpect_nonneg hlt hW (hgm.pow 2) (fun x _ ↦ sq_nonneg _)
  have hE2 := boxProbExpect_centered_sq hlt hW he q hq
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
  have hM := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ' hLb hW' hbf hW'_sc
    hb_lip 1).1
  simp only [one_mul, one_pow, mul_one] at hM
  rw [hT2, hT1] at hM
  have he1 : 1 ≤ Real.exp (L_b ^ 2 / κ') :=
    Real.one_le_exp (div_nonneg (sq_nonneg L_b) hκ'.le)
  have key := response_algebra hq_pos hX hCS hVar0 (le_refl _) hE2 hM he1
  rw [boxProbExpect_centered_sq hlt hW hg m hm, hm] at key
  exact key

/-! ## Section 1 (`CMS1`). The local slope of a conditional mean -/

/-- Two points of the box `[a, b]^D` are at distance at most `sqrt D * (b - a)`. -/
theorem sqrt_sum_sq_sub_le_diam {D : ℕ} {a b : ℝ} (hab : a ≤ b) {y y' : Fin D → ℝ}
    (hy : ∀ j, y j ∈ Set.Icc a b) (hy' : ∀ j, y' j ∈ Set.Icc a b) :
    Real.sqrt (∑ j : Fin D, (y' j - y j) ^ 2) ≤ Real.sqrt D * (b - a) := by
  have h1 : ∑ j : Fin D, (y' j - y j) ^ 2 ≤ ∑ _j : Fin D, (b - a) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by
      have h2 : |y' j - y j| ≤ b - a := by
        rw [abs_le]
        constructor <;> linarith [(hy j).1, (hy j).2, (hy' j).1, (hy' j).2]
      calc (y' j - y j) ^ 2 = |y' j - y j| ^ 2 := (sq_abs _).symm
        _ ≤ (b - a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc Real.sqrt (∑ j : Fin D, (y' j - y j) ^ 2)
      ≤ Real.sqrt ((D : ℝ) * (b - a) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt D * (b - a) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq (by linarith)]

/-- The constant of the second-order term of the local slope of a conditional mean. -/
def condMeanSlopeConst (D' : ℕ) (a b κ ℓ Bu : ℝ) : ℝ :=
  Real.sqrt (ℓ ^ 2 / κ * Bu ^ 2) * (ℓ ^ 2 / κ / 2) *
    Real.exp (ℓ ^ 2 / κ * (Real.sqrt D' * (b - a)) ^ 2 / 2) * (Real.sqrt D' * (b - a))

/-- `exp s - 1 ≤ s * exp s`. -/
theorem exp_sub_one_le_mul_exp (s : ℝ) : Real.exp s - 1 ≤ s * Real.exp s := by
  have h1 := Real.add_one_le_exp (-s)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
  have h3 : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h3] at h2
  linarith

/-- **`CMS1` (`condMean_local_slope`).** THE LOCAL SLOPE OF A CONDITIONAL MEAN IS CONTROLLED BY
    THE CONDITIONAL VARIANCE. -/
theorem condMean_local_slope {D D' : ℕ} {a b κ ℓ Bu : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {E₀ u : (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, Continuous fun x ↦ A y x + E₀ x) (hu : Continuous u)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A y (fun i ↦ (x i + x' i) / 2) + E₀ (fun i ↦ (x i + x' i) / 2) ≤
        ((A y x + E₀ x) + (A y x' + E₀ x')) / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hA : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hub : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |u x| ≤ Bu)
    (y y' : Fin D' → ℝ) (hy : ∀ j, y j ∈ Set.Icc a b) (hy' : ∀ j, y' j ∈ Set.Icc a b) :
    |boxProbExpect D a b (fun x ↦ A y x + E₀ x) u -
        boxProbExpect D a b (fun x ↦ A y' x + E₀ x) u| ≤
      Real.sqrt (ℓ ^ 2 / κ *
          (boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
            (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2)) *
        Real.sqrt (∑ j : Fin D', (y j - y' j) ^ 2) +
      condMeanSlopeConst D' a b κ ℓ Bu * ∑ j : Fin D', (y j - y' j) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (∑ j : Fin D', (y j - y' j) ^ 2) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact Real.sqrt_nonneg _
  have ht2 : t ^ 2 = ∑ j : Fin D', (y j - y' j) ^ 2 := by
    rw [ht]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsw : ∑ j : Fin D', (y' j - y j) ^ 2 = ∑ j : Fin D', (y j - y' j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.sqrt D' * (b - a) := ⟨_, rfl⟩
  have htT : t ≤ T := by
    rw [ht, hT]
    exact sqrt_sum_sq_sub_le_diam hlt.le hy' hy
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = ℓ ^ 2 / κ := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by
    rw [hc₀]
    exact div_nonneg (sq_nonneg ℓ) hκ.le
  obtain ⟨Fy, hFy⟩ : ∃ Fy : ℝ, Fy = boxProbExpect D a b (fun x ↦ A y x + E₀ x) u := ⟨_, rfl⟩
  obtain ⟨Fy', hFy'⟩ : ∃ Fy' : ℝ, Fy' = boxProbExpect D a b (fun x ↦ A y' x + E₀ x) u :=
    ⟨_, rfl⟩
  obtain ⟨Vy, hVy⟩ : ∃ Vy : ℝ,
      Vy = boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) - Fy ^ 2 := ⟨_, rfl⟩
  have hMc : condMeanSlopeConst D' a b κ ℓ Bu =
      Real.sqrt (c₀ * Bu ^ 2) * (c₀ / 2) * Real.exp (c₀ * T ^ 2 / 2) * T := by
    rw [hc₀, hT]
    rfl
  rw [← hFy, ← hFy', ← hVy, ← ht, ← ht2, ← hc₀, hMc]
  -- the response in variance form
  have hresp := boxProbExpect_mean_response_sq_le_variance (L_b := ℓ * t) hlt hκ
    (mul_nonneg hℓ ht0) (W := fun x ↦ A y x + E₀ x) (W' := fun x ↦ A y' x + E₀ x) (hc y)
    (hc y') hu (hsc y' hy') (fun x x' hx hx' ↦ by
      have h := hA y y' hy hy' x x' hx hx'
      rw [hsw, ← ht] at h
      exact (le_of_eq (by congr 1; ring)).trans h)
  rw [← hFy, ← hFy', ← hVy] at hresp
  -- the variance at `y`
  have hVy0 : 0 ≤ Vy := by
    have hcc : Continuous fun x : Fin D → ℝ ↦ (u x - Fy) ^ 2 :=
      (hu.sub continuous_const).pow 2
    have h := boxProbExpect_nonneg hlt (hc y) (φ := fun x ↦ (u x - Fy) ^ 2) hcc
      (fun x _ ↦ sq_nonneg (u x - Fy))
    rw [boxProbExpect_centered_sq hlt (hc y) hu Fy hFy, ← hVy] at h
    exact h
  have hVyB : Vy ≤ Bu ^ 2 := by
    have hcu2 : Continuous fun x : Fin D → ℝ ↦ u x ^ 2 := hu.pow 2
    have h := boxProbExpect_mono hlt (hc y) (φ := fun x ↦ u x ^ 2) (ψ := fun _ ↦ Bu ^ 2) hcu2
      continuous_const
      (fun x hx ↦ by
        calc u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
          _ ≤ Bu ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hub x hx) 2)
    rw [boxProbExpect_const hlt (hc y)] at h
    rw [hVy]
    nlinarith [sq_nonneg Fy]
  -- the algebra
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = c₀ * t ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact mul_nonneg hc₀0 (sq_nonneg t)
  have es : (ℓ * t) ^ 2 / κ = s := by
    rw [hs, hc₀]
    ring
  rw [es] at hresp
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (c₀ * Vy) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact Real.sqrt_nonneg _
  have hR2 : R ^ 2 = c₀ * Vy := by
    rw [hR]
    exact Real.sq_sqrt (mul_nonneg hc₀0 hVy0)
  obtain ⟨Eh, hEh⟩ : ∃ Eh : ℝ, Eh = Real.exp (s / 2) := ⟨_, rfl⟩
  have hEh0 : 0 < Eh := by
    rw [hEh]
    exact Real.exp_pos _
  have hEh2 : Eh ^ 2 = Real.exp s := by
    rw [hEh, sq, ← Real.exp_add]
    congr 1
    ring
  have h1 : (Fy' - Fy) ^ 2 ≤ (R * t * Eh) ^ 2 := by
    have h2 := exp_sub_one_le_mul_exp s
    have h3 : Vy * (Real.exp s - 1) ≤ Vy * (s * Real.exp s) :=
      mul_le_mul_of_nonneg_left h2 hVy0
    have e : (R * t * Eh) ^ 2 = Vy * (s * Real.exp s) := by
      rw [mul_pow, mul_pow, hR2, hEh2, hs]
      ring
    rw [e]
    exact hresp.trans h3
  have h4 : |Fy' - Fy| ≤ R * t * Eh :=
    abs_le_of_sq_le_sq h1 (mul_nonneg (mul_nonneg hR0 ht0) hEh0.le)
  -- `Eh ≤ 1 + (s / 2) * ET`
  obtain ⟨ET, hET⟩ : ∃ ET : ℝ, ET = Real.exp (c₀ * T ^ 2 / 2) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := ht0.trans htT
  have hEhET : Eh ≤ ET := by
    rw [hEh, hET]
    refine Real.exp_le_exp.mpr ?_
    rw [hs]
    have h5 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 htT 2
    nlinarith [mul_le_mul_of_nonneg_left h5 hc₀0]
  have h6 : Eh ≤ 1 + s / 2 * ET := by
    have h7 := exp_sub_one_le_mul_exp (s / 2)
    rw [← hEh] at h7
    have h8 : s / 2 * Eh ≤ s / 2 * ET := mul_le_mul_of_nonneg_left hEhET (by linarith)
    linarith
  -- `R ≤ sqrt (c₀ Bu^2)`
  obtain ⟨RB, hRB⟩ : ∃ RB : ℝ, RB = Real.sqrt (c₀ * Bu ^ 2) := ⟨_, rfl⟩
  have hRRB : R ≤ RB := by
    rw [hR, hRB]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVyB hc₀0)
  rw [← hR, ← hRB, ← hET]
  have hET0 : 0 < ET := by
    rw [hET]
    exact Real.exp_pos _
  have h9 : R * t * Eh ≤ R * t + RB * (c₀ / 2) * ET * T * t ^ 2 := by
    have h10 : R * t * Eh ≤ R * t * (1 + s / 2 * ET) :=
      mul_le_mul_of_nonneg_left h6 (mul_nonneg hR0 ht0)
    have h11 : R * t * (s / 2 * ET) ≤ RB * (c₀ / 2) * ET * T * t ^ 2 := by
      have e : R * t * (s / 2 * ET) = (c₀ / 2 * ET * t ^ 2) * (R * t) := by
        rw [hs]
        ring
      have e' : RB * (c₀ / 2) * ET * T * t ^ 2 = (c₀ / 2 * ET * t ^ 2) * (RB * T) := by ring
      rw [e, e']
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg (by linarith) hET0.le) (sq_nonneg t))
      exact mul_le_mul hRRB htT ht0 (hR0.trans hRRB)
    have e2 : R * t * (1 + s / 2 * ET) = R * t + R * t * (s / 2 * ET) := by ring
    rw [e2] at h10
    linarith
  rw [abs_sub_comm]
  exact h4.trans h9

end

end Aperanton.ConditionalMeanLocalSlopeOnBox4D
