/-
  Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
  Under Wilson's measure, the exponential moment of the annulus mean is read at the inner
  radius: with a weight that reads the outside of the largest ball, and on the event of the
  exteriors from which the complement of a soft good weight has small conditional weight.
-/
import Aperanton.BallConditionalJensenAndAllOrderMoments4D
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# The exponential moment of the annulus mean, read at the inner radius

`annulusCondCentred G s β M R ψ z U` is the average over the radii `R, R + 1, …, 2 R - 1` of
the centred conditional expectations `ballCondExpect (R + j) z (ψ z) U - fieldMean`. The balls
grow with `j`: an event of the links of the annulus that lies outside the ball of radius `R`
lies partly inside the larger balls, so its indicator does not pass through their conditional
expectations.

WHAT THE MODULE PROVES (every expectation is Wilson's on the box `cube4 M`; `ψ z` continuous).

* `AWM0` (`exp_abs_annulusCondCentred_le_sum`). At every configuration and for `a ≥ 0`,
  `exp (a |annulusCondCentred R|)` is at most the average over the radii of
  `exp (a |ballCondExpect (R + j) - fieldMean|)`.
* `AWM1` (`ymExpect4D_weight_mul_exp_abs_annulusCondCentred_le`). For a continuous weight
  `wt ≥ 0` that reads only the links outside the ball of radius `2 R - 1`:

      E[wt exp (a |annulusCondCentred R|)] ≤ E[wt exp (a |ballCondExpect R - fieldMean|)].

  `AWM2` (`ymExpect4D_exp_abs_annulusCondCentred_le`) is the same with no weight.
* `AWM3` (`exp_abs_ballCondExpect_sub_le_of_softCompl`). THE STEP AT ONE CONFIGURATION. Let
  `r ≤ ρ`, `χ` continuous with `0 ≤ χ ≤ 1`, `|ballCondExpect r Φ - c| ≤ B` everywhere and
  `a ≥ 0`. At every configuration `W` where the conditional expectation over the ball of radius
  `ρ` of `1 - χ` is at most `t`:

      exp (a |ballCondExpect ρ Φ W - c|) ≤
        exp (a B t) * ballCondExpect ρ (χ exp (a |ballCondExpect r Φ - c|) + 1) W.

  (The tower law writes the left side with the conditional expectation over the smaller ball;
  that one is split by `χ`; the part off `χ` is at most `B` times the conditional weight of
  `1 - χ`; Jensen and the convexity of the exponential treat the part on `χ`.)
* `AWM4` (`ymExpect4D_indicator_exp_abs_ballCondExpect_sub_le_of_softCompl` and
  `ymExpect4D_indicator_exp_abs_annulusCondCentred_le_of_softCompl`). On every measurable event
  `E` of configurations at which those conditional weights are at most `t` (at the radius `ρ`;
  for the annulus at every radius `R + j`, `j < R`):

      E[1_E exp (a |annulusCondCentred R|)] ≤
        exp (a B t) (E[χ exp (a |ballCondExpect R - fieldMean|)] + 1).

* `AWM5` (`softGoodExteriorEvent`, `isClosed_softGoodExteriorEvent`,
  `measurableSet_softGoodExteriorEvent`,
  `ymExpect4D_indicator_compl_softGoodExteriorEvent_le`). The event of the configurations at
  which the conditional expectation of `1 - χ` over each of the balls of radius `R + j`,
  `j < R`, is at most `t` is closed, and for `t > 0` its complement has weight at most
  `(R / t) E[1 - χ]`.
* `AWM6` (`ymExpect4D_softWeight_mul_le_indicator`). For a measurable set `S`, a continuous
  `χ ≤ 1` that vanishes off `S` and a continuous `H ≥ 0`: `E[χ H] ≤ E[1_S H]`.
* `AWM7` (`ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall`). THE TWO CLAUSES OF
  THE WINDOW BUNDLE FROM THE SINGLE BALL OF THE INNER RADIUS. If
  `E[χ exp (a |ballCondExpect R - fieldMean|)] ≤ M₀`, then the event
  `softGoodExteriorEvent … χ (1 / (a B + 1))` is measurable, on it
  `E[1 exp (a |annulusCondCentred R|)] ≤ e (M₀ + 1)`, and its complement has weight at most
  `R (a B + 1) E[1 - χ]`.

HOW IT MEETS THE STATEMENT `hmgf`. The bundle `CoverUVWindowGoodEventTwoLoopLayer2AHyp` of
`RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D` asks, for a family of measurable events,
the bound of the exponential moment of the annulus mean on the event and the weight of the
complement. `AWM7` gives both, for the event it names, from two facts about the single ball of
the inner radius and a continuous weight `χ`: the bound of `E[χ exp (a |ballCondExpect R -
fieldMean|)]` and the size of `E[1 - χ]`.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every coupling `β`, every box `cube4 M`, every radius `R ≥ 1`, every centre `z`; `ψ z`
continuous; `a ≥ 0`; `χ` continuous with values in `[0, 1]`; `B` a bound of the centred
conditional expectation over the ball of the inner radius.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

/-! ## Section 0 (`AWM0`). Jensen over the radii, at one configuration -/

/-- **`AWM0` (`exp_abs_annulusCondCentred_le_sum`).** At every configuration, the exponential of
    `a` times the absolute value of the annulus mean is at most the average over the radii of
    the exponentials of `a` times the absolute values of the centred conditional
    expectations. -/
theorem exp_abs_annulusCondCentred_le_sum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (z : Site4D (cube4 M))
    {a : ℝ} (ha : 0 ≤ a) (U : Link4D (cube4 M) → G) :
    Real.exp (a * |annulusCondCentred G s β M R ψ z U|) ≤
      ∑ j : Fin R, 1 / (R : ℝ) *
        Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ|) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hw1 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hsum1 : ∑ _j : Fin R, 1 / (R : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hRne
  have habs : |annulusCondCentred G s β M R ψ z U| ≤
      ∑ j : Fin R, 1 / (R : ℝ) * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ| := by
    unfold annulusCondCentred
    rw [abs_mul, abs_of_nonneg hw1, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw1
  have hjen := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin R ↦ 1 / (R : ℝ))
    (p := fun j : Fin R ↦ a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
      fieldMean s β (cube4 M) ψ|)
    (fun _ _ ↦ hw1) hsum1 (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjen
  have hle : a * |annulusCondCentred G s β M R ψ z U| ≤
      ∑ j : Fin R, 1 / (R : ℝ) * (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ|) := by
    have h1 := mul_le_mul_of_nonneg_left habs ha
    rw [Finset.mul_sum] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    ring
  exact (Real.exp_le_exp.mpr hle).trans hjen

/-! ## Section 1 (`AWM1`, `AWM2`). A weight that reads the outside of the largest ball -/

/-- **`AWM1` (`ymExpect4D_weight_mul_exp_abs_annulusCondCentred_le`).** THE WEIGHTED
    EXPONENTIAL MOMENT OF THE ANNULUS MEAN IS AT MOST THE ONE OF THE CENTRED CONDITIONAL
    EXPECTATION OVER THE BALL OF THE INNER RADIUS, FOR A WEIGHT THAT READS THE OUTSIDE OF THE
    LARGEST BALL. -/
theorem ymExpect4D_weight_mul_exp_abs_annulusCondCentred_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) {a : ℝ} (ha : 0 ≤ a)
    {wt : (Link4D (cube4 M) → G) → ℝ} (hwt : Continuous wt) (hwt0 : ∀ U, 0 ≤ wt U)
    (hwt_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * R - 1) z e → U₁ e = U₂ e) →
      wt U₁ = wt U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ wt U * Real.exp (a * |annulusCondCentred G s β M R ψ z U|)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ wt U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hw1 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hFR : Continuous (ballCondExpect G s β M R z (ψ z)) :=
    (continuous_ballCondExpect G hs β M R z hψ).2
  have hcen : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ) :=
    hFR.sub continuous_const
  have hd : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ) := fun j ↦
    (continuous_ballCondExpect G hs β M (R + j.1) z hψ).2.sub continuous_const
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      annulusCondCentred G s β M R ψ z U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ hd j)
  have hΞ : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ|)) :=
    Real.continuous_exp.comp (continuous_const.mul hcen.abs)
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      wt U * Real.exp (a * |annulusCondCentred G s β M R ψ z U|)) :=
    hwt.mul (Real.continuous_exp.comp (continuous_const.mul hX.abs))
  have hterm : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      1 / (R : ℝ) * (wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ|))) := fun j ↦
    continuous_const.mul
      (hwt.mul (Real.continuous_exp.comp (continuous_const.mul (hd j).abs)))
  have hS : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ j : Fin R, 1 / (R : ℝ) *
        (wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ|))) :=
    continuous_finsetSum Finset.univ fun j _ ↦ hterm j
  -- Jensen over the radii, at every configuration
  have hpt : ∀ U : Link4D (cube4 M) → G,
      wt U * Real.exp (a * |annulusCondCentred G s β M R ψ z U|) ≤
        ∑ j : Fin R, 1 / (R : ℝ) *
          (wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
            fieldMean s β (cube4 M) ψ|)) := by
    intro U
    have h2 := mul_le_mul_of_nonneg_left
      (exp_abs_annulusCondCentred_le_sum G s β hR ψ z ha U) (hwt0 U)
    rw [Finset.mul_sum] at h2
    refine h2.trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    ring
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hS hpt
  have hsum := Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ
    (fun (j : Fin R) (U : Link4D (cube4 M) → G) ↦
      1 / (R : ℝ) * (wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ|)))
    (fun j _ ↦ hterm j)
  rw [hsum] at hmono
  -- each radius, read at the inner radius
  have hj : ∀ j : Fin R,
      ymExpect4D G s β (cube4 M) (fun U ↦ 1 / (R : ℝ) *
        (wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ|))) ≤
      1 / (R : ℝ) * ymExpect4D G s β (cube4 M)
        (fun U ↦ wt U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) := by
    intro j
    have hjlt : j.1 < R := j.2
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (1 / (R : ℝ))
      (fun U ↦ wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
        fieldMean s β (cube4 M) ψ|))]
    refine mul_le_mul_of_nonneg_left ?_ hw1
    have hptj : ∀ U : Link4D (cube4 M) → G,
        wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
            fieldMean s β (cube4 M) ψ|) ≤
          wt U * ballCondExpect G s β M (R + j.1) z
            (fun U' ↦ Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
              fieldMean s β (cube4 M) ψ|)) U := by
      intro U
      refine mul_le_mul_of_nonneg_left ?_ (hwt0 U)
      have htow := ballCondExpect_tower G hs β (r := R) (R := R + j.1) (by omega) z hψ U
      have haff := ballCondExpect_affine G hs β (r := R + j.1) z hFR
        (-(fieldMean s β (cube4 M) ψ)) 1 U
      have hid : ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ =
          ballCondExpect G s β M (R + j.1) z
            (fun U' ↦ ballCondExpect G s β M R z (ψ z) U' - fieldMean s β (cube4 M) ψ)
            U := by
        have e : (fun U' : Link4D (cube4 M) → G ↦
            ballCondExpect G s β M R z (ψ z) U' - fieldMean s β (cube4 M) ψ) =
            fun U' ↦ -(fieldMean s β (cube4 M) ψ) +
              1 * ballCondExpect G s β M R z (ψ z) U' := by
          funext U'
          ring
        rw [e, haff, htow]
        ring
      rw [hid]
      exact ballCondExpect_exp_abs_le G hs β (r := R + j.1) z hcen ha U
    have hcj : Continuous (fun U : Link4D (cube4 M) → G ↦
        wt U * Real.exp (a * |ballCondExpect G s β M (R + j.1) z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) :=
      hwt.mul (Real.continuous_exp.comp (continuous_const.mul (hd j).abs))
    have hcb : Continuous (fun U : Link4D (cube4 M) → G ↦
        wt U * ballCondExpect G s β M (R + j.1) z
          (fun U' ↦ Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
            fieldMean s β (cube4 M) ψ|)) U) :=
      hwt.mul (continuous_ballCondExpect G hs β M (R + j.1) z hΞ).2
    have h1 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hcj hcb hptj
    have hext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + j.1) z e → U₁ e = U₂ e) →
        wt U₁ = wt U₂ := by
      intro U₁ U₂ h
      exact hwt_ext U₁ U₂ fun e he ↦
        h e fun hin ↦ he (ballLinkPred_mono (by omega) z hin)
    have h2 := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R + j.1) z hwt hΞ hext
    exact h1.trans (le_of_eq h2.symm)
  refine hmono.trans ((Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hRne, one_mul]

/-- **`AWM2` (`ymExpect4D_exp_abs_annulusCondCentred_le`).** The exponential moment of the
    annulus mean is at most the exponential moment of the centred conditional expectation over
    the ball of the inner radius. -/
theorem ymExpect4D_exp_abs_annulusCondCentred_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) {a : ℝ} (ha : 0 ≤ a) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R ψ z U|)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) := by
  have h := ymExpect4D_weight_mul_exp_abs_annulusCondCentred_le G hs β hR z hψ ha
    (wt := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
  simpa using h

/-! ## Section 2. Two rules of the conditional expectation over a ball -/

/-- The conditional expectation over a ball of a nonnegative continuous function is
    nonnegative. -/
theorem ballCondExpect_nonneg_of_nonneg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {h : (Link4D (cube4 M) → G) → ℝ} (hh : Continuous h) (h0 : ∀ U, 0 ≤ h U)
    (W : Link4D (cube4 M) → G) :
    0 ≤ ballCondExpect G s β M r z h W := by
  have hz := ballCondExpect_affine G hs β (r := r) z hh 0 0 W
  have hmono := ballCondExpect_mono G hs β (r := r) z
    (h₁ := fun U ↦ (0 : ℝ) + 0 * h U) (h₂ := h)
    (continuous_const.add (continuous_const.mul hh)) hh
    (fun U ↦ by
      show (0 : ℝ) + 0 * h U ≤ h U
      rw [zero_mul, zero_add]
      exact h0 U) W
  rw [hz, zero_mul, zero_add] at hmono
  exact hmono

/-- The conditional expectation over a ball of `f + B * g`, for continuous `f` and `g`. -/
theorem ballCondExpect_add_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {f g : (Link4D (cube4 M) → G) → ℝ} (hf : Continuous f) (hg : Continuous g) (B : ℝ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z (fun U ↦ f U + B * g U) W =
      ballCondExpect G s β M r z f W + B * ballCondExpect G s β M r z g W := by
  have e : (fun U : Link4D (cube4 M) → G ↦ f U + B * g U) =
      fun U ↦ f U - (0 + (-B) * g U) := by
    funext U
    ring
  have hc : Continuous (fun U : Link4D (cube4 M) → G ↦ (0 : ℝ) + (-B) * g U) :=
    continuous_const.add (continuous_const.mul hg)
  have hsub := ballCondExpect_sub G hs β (r := r) z hf hc W
  have haff := ballCondExpect_affine G hs β (r := r) z hg 0 (-B) W
  rw [e, hsub, haff]
  ring

/-! ## Section 3 (`AWM3`). The step at one configuration -/

/-- **`AWM3` (`exp_abs_ballCondExpect_sub_le_of_softCompl`).** THE STEP AT ONE CONFIGURATION:
    where the conditional expectation over the ball of radius `ρ` of `1 - χ` is at most `t`,
    the exponential of the centred conditional expectation over that ball is at most
    `exp (a B t)` times the conditional expectation of `χ exp (a |·|) + 1` read at the smaller
    radius. -/
theorem exp_abs_ballCondExpect_sub_le_of_softCompl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r ρ : ℕ} [NeZero M] (hrρ : r ≤ ρ)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {a B t : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β M r z Φ U - c| ≤ B)
    {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1) (W : Link4D (cube4 M) → G)
    (hW : ballCondExpect G s β M ρ z (fun U ↦ 1 - χ U) W ≤ t) :
    Real.exp (a * |ballCondExpect G s β M ρ z Φ W - c|) ≤
      Real.exp (a * B * t) * ballCondExpect G s β M ρ z
        (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|) + 1) W := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB W)
  have hFr : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M r z Φ U - c) := hFr.sub continuous_const
  have hχX : Continuous (fun U : Link4D (cube4 M) → G ↦
      χ U * |ballCondExpect G s β M r z Φ U - c|) := hχ.mul hX.abs
  have h1χ : Continuous (fun U : Link4D (cube4 M) → G ↦ 1 - χ U) := continuous_const.sub hχ
  -- the centred conditional expectation over the larger ball, by the tower law
  have hid : ballCondExpect G s β M ρ z Φ W - c =
      ballCondExpect G s β M ρ z (fun U ↦ ballCondExpect G s β M r z Φ U - c) W := by
    have htow := ballCondExpect_tower G hs β hrρ z hΦ W
    have haff := ballCondExpect_affine G hs β (r := ρ) z hFr (-c) 1 W
    have e : (fun U : Link4D (cube4 M) → G ↦ ballCondExpect G s β M r z Φ U - c) =
        fun U ↦ -c + 1 * ballCondExpect G s β M r z Φ U := by
      funext U
      ring
    rw [e, haff, htow]
    ring
  -- the absolute value, split by the soft weight
  have hstep1 : |ballCondExpect G s β M ρ z Φ W - c| ≤
      ballCondExpect G s β M ρ z
          (fun U ↦ χ U * |ballCondExpect G s β M r z Φ U - c|) W +
        B * ballCondExpect G s β M ρ z (fun U ↦ 1 - χ U) W := by
    rw [hid]
    have habs := abs_ballCondExpect_le_ballCondExpect_abs G hs β (r := ρ) z hX W
    have hmono := ballCondExpect_mono G hs β (r := ρ) z
      (h₁ := fun U ↦ |ballCondExpect G s β M r z Φ U - c|)
      (h₂ := fun U ↦ χ U * |ballCondExpect G s β M r z Φ U - c| + B * (1 - χ U))
      hX.abs (hχX.add (continuous_const.mul h1χ))
      (fun U ↦ by
        show |ballCondExpect G s β M r z Φ U - c| ≤
          χ U * |ballCondExpect G s β M r z Φ U - c| + B * (1 - χ U)
        have h1 := mul_le_mul_of_nonneg_left (hB U) (sub_nonneg.mpr (hχ1 U))
        nlinarith [h1]) W
    have hadd := ballCondExpect_add_const_mul G hs β (r := ρ) z hχX h1χ B W
    rw [hadd] at hmono
    exact habs.trans hmono
  have hstep2 : a * |ballCondExpect G s β M ρ z Φ W - c| ≤
      a * B * t + a * ballCondExpect G s β M ρ z
        (fun U ↦ χ U * |ballCondExpect G s β M r z Φ U - c|) W := by
    have h1 := mul_le_mul_of_nonneg_left hstep1 ha
    have h2 : a * (B * ballCondExpect G s β M ρ z (fun U ↦ 1 - χ U) W) ≤ a * (B * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hB0) ha
    nlinarith [h1, h2]
  -- Jensen over the ball, and the convexity of the exponential
  have hjen := ballCondExpect_exp_le G hs β (r := ρ) z hχX a W
  have hptw : ∀ U : Link4D (cube4 M) → G,
      Real.exp (a * (χ U * |ballCondExpect G s β M r z Φ U - c|)) ≤
        χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|) + 1 := by
    intro U
    have hconv := convexOn_exp.2
      (Set.mem_univ (a * |ballCondExpect G s β M r z Φ U - c|))
      (Set.mem_univ (0 : ℝ)) (hχ0 U) (sub_nonneg.mpr (hχ1 U)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    have harg : a * (χ U * |ballCondExpect G s β M r z Φ U - c|) =
        χ U * (a * |ballCondExpect G s β M r z Φ U - c|) := by ring
    rw [harg]
    linarith [hconv, hχ0 U]
  have hY : Continuous (fun U : Link4D (cube4 M) → G ↦
      χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|) + 1) :=
    (hχ.mul (Real.continuous_exp.comp (continuous_const.mul hX.abs))).add continuous_const
  have hexpc : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * (χ U * |ballCondExpect G s β M r z Φ U - c|))) :=
    Real.continuous_exp.comp (continuous_const.mul hχX)
  have hmono2 := ballCondExpect_mono G hs β (r := ρ) z hexpc hY hptw W
  calc Real.exp (a * |ballCondExpect G s β M ρ z Φ W - c|)
      ≤ Real.exp (a * B * t + a * ballCondExpect G s β M ρ z
          (fun U ↦ χ U * |ballCondExpect G s β M r z Φ U - c|) W) :=
        Real.exp_le_exp.mpr hstep2
    _ = Real.exp (a * B * t) * Real.exp (a * ballCondExpect G s β M ρ z
          (fun U ↦ χ U * |ballCondExpect G s β M r z Φ U - c|) W) := Real.exp_add _ _
    _ ≤ Real.exp (a * B * t) * ballCondExpect G s β M ρ z
          (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|) + 1) W :=
        mul_le_mul_of_nonneg_left (hjen.trans hmono2) (Real.exp_pos _).le

/-! ## Section 4 (`AWM4`). The exponential moment on an event of good exteriors -/

/-- **`AWM4`, one radius (`ymExpect4D_indicator_exp_abs_ballCondExpect_sub_le_of_softCompl`).**
    On a measurable event of configurations at which the conditional expectation over the ball
    of radius `ρ` of `1 - χ` is at most `t`, the exponential moment of the centred conditional
    expectation over that ball is at most `exp (a B t)` times the `χ`-weighted exponential
    moment at the smaller radius plus one. -/
theorem ymExpect4D_indicator_exp_abs_ballCondExpect_sub_le_of_softCompl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r ρ : ℕ} [NeZero M] (hrρ : r ≤ ρ)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {a B t : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β M r z Φ U - c| ≤ B)
    {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    (hEsub : ∀ U ∈ E, ballCondExpect G s β M ρ z (fun U' ↦ 1 - χ U') U ≤ t) :
    ymExpect4D G s β (cube4 M)
        (E.indicator (fun U ↦ Real.exp (a * |ballCondExpect G s β M ρ z Φ U - c|))) ≤
      Real.exp (a * B * t) *
        (ymExpect4D G s β (cube4 M)
          (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|)) + 1) := by
  have hFr : Continuous (ballCondExpect G s β M r z Φ) :=
    (continuous_ballCondExpect G hs β M r z hΦ).2
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M r z Φ U - c) := hFr.sub continuous_const
  have hχexp : Continuous (fun U : Link4D (cube4 M) → G ↦
      χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|)) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hX.abs))
  have hY : Continuous (fun U : Link4D (cube4 M) → G ↦
      χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|) + 1) :=
    hχexp.add continuous_const
  have hY0 : ∀ U : Link4D (cube4 M) → G,
      0 ≤ χ U * Real.exp (a * |ballCondExpect G s β M r z Φ U - c|) + 1 := fun U ↦
    add_nonneg (mul_nonneg (hχ0 U) (Real.exp_pos _).le) zero_le_one
  have hH₁ : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |ballCondExpect G s β M ρ z Φ U - c|)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (((continuous_ballCondExpect G hs β M ρ z hΦ).2.sub continuous_const).abs))
  have hH₂ : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * B * t) * ballCondExpect G s β M ρ z
        (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M r z Φ U' - c|) + 1) U) :=
    continuous_const.mul (continuous_ballCondExpect G hs β M ρ z hY).2
  have hmono := ymExpect4D_indicator_mono G hs β (cube4 M) hE MeasurableSet.univ
    (Set.subset_univ E) hH₁ hH₂
    (fun U _ ↦ mul_nonneg (Real.exp_pos _).le
      (ballCondExpect_nonneg_of_nonneg G hs β z hY hY0 U))
    (fun U hU ↦ exp_abs_ballCondExpect_sub_le_of_softCompl G hs β hrρ z hΦ c ha hB
      hχ hχ0 hχ1 U (hEsub U hU))
  rw [Set.indicator_univ] at hmono
  refine hmono.trans (le_of_eq ?_)
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
      (Real.exp (a * B * t)) (ballCondExpect G s β M ρ z
        (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M r z Φ U' - c|) + 1)),
    ymExpect4D_ballCondExpect_eq G hs β (r := ρ) z hY,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hχexp
      (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ)),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1]

/-- **`AWM4`, the annulus
    (`ymExpect4D_indicator_exp_abs_annulusCondCentred_le_of_softCompl`).** ON A MEASURABLE EVENT
    OF CONFIGURATIONS AT WHICH THE CONDITIONAL EXPECTATION OF `1 - χ` OVER EVERY BALL OF THE
    ANNULUS IS AT MOST `t`, THE EXPONENTIAL MOMENT OF THE ANNULUS MEAN IS AT MOST `exp (a B t)`
    TIMES THE `χ`-WEIGHTED EXPONENTIAL MOMENT AT THE INNER RADIUS PLUS ONE. -/
theorem ymExpect4D_indicator_exp_abs_annulusCondCentred_le_of_softCompl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) {a B t : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ≤ B)
    {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    (hEsub : ∀ U ∈ E, ∀ j : Fin R,
      ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U ≤ t) :
    ymExpect4D G s β (cube4 M)
        (E.indicator (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R ψ z U|))) ≤
      Real.exp (a * B * t) *
        (ymExpect4D G s β (cube4 M)
          (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
            fieldMean s β (cube4 M) ψ|)) + 1) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hw1 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hFR : Continuous (ballCondExpect G s β M R z (ψ z)) :=
    (continuous_ballCondExpect G hs β M R z hψ).2
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ) :=
    hFR.sub continuous_const
  have hχexp : Continuous (fun U : Link4D (cube4 M) → G ↦
      χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
        fieldMean s β (cube4 M) ψ|)) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hX.abs))
  have hY : Continuous (fun U : Link4D (cube4 M) → G ↦
      χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
        fieldMean s β (cube4 M) ψ|) + 1) := hχexp.add continuous_const
  have hY0 : ∀ U : Link4D (cube4 M) → G,
      0 ≤ χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
        fieldMean s β (cube4 M) ψ|) + 1 := fun U ↦
    add_nonneg (mul_nonneg (hχ0 U) (Real.exp_pos _).le) zero_le_one
  have hd : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M (R + j.1) z (ψ z) U - fieldMean s β (cube4 M) ψ) := fun j ↦
    (continuous_ballCondExpect G hs β M (R + j.1) z hψ).2.sub continuous_const
  have hAnn : Continuous (fun U : Link4D (cube4 M) → G ↦
      annulusCondCentred G s β M R ψ z U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ hd j)
  have hH₁ : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |annulusCondCentred G s β M R ψ z U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hAnn.abs)
  have hterm : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      1 / (R : ℝ) * (Real.exp (a * B * t) * ballCondExpect G s β M (R + j.1) z
        (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
          fieldMean s β (cube4 M) ψ|) + 1) U)) := fun j ↦
    continuous_const.mul
      (continuous_const.mul (continuous_ballCondExpect G hs β M (R + j.1) z hY).2)
  have hH₂ : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ j : Fin R, 1 / (R : ℝ) * (Real.exp (a * B * t) *
        ballCondExpect G s β M (R + j.1) z
          (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
            fieldMean s β (cube4 M) ψ|) + 1) U)) :=
    continuous_finsetSum Finset.univ fun j _ ↦ hterm j
  have hmono := ymExpect4D_indicator_mono G hs β (cube4 M) hE MeasurableSet.univ
    (Set.subset_univ E) hH₁ hH₂
    (fun U _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg hw1
      (mul_nonneg (Real.exp_pos _).le
        (ballCondExpect_nonneg_of_nonneg G hs β z hY hY0 U)))
    (fun U hU ↦ (exp_abs_annulusCondCentred_le_sum G s β hR ψ z ha U).trans
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (exp_abs_ballCondExpect_sub_le_of_softCompl G hs β (r := R) (ρ := R + j.1)
          (by omega) z hψ (fieldMean s β (cube4 M) ψ) ha hB hχ hχ0 hχ1 U (hEsub U hU j))
        hw1))
  rw [Set.indicator_univ] at hmono
  have hsum := Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ
    (fun (j : Fin R) (U : Link4D (cube4 M) → G) ↦
      1 / (R : ℝ) * (Real.exp (a * B * t) * ballCondExpect G s β M (R + j.1) z
        (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
          fieldMean s β (cube4 M) ψ|) + 1) U))
    (fun j _ ↦ hterm j)
  have hj : ∀ j : Fin R,
      ymExpect4D G s β (cube4 M) (fun U ↦ 1 / (R : ℝ) *
        (Real.exp (a * B * t) * ballCondExpect G s β M (R + j.1) z
          (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
            fieldMean s β (cube4 M) ψ|) + 1) U)) =
      1 / (R : ℝ) * (Real.exp (a * B * t) *
        (ymExpect4D G s β (cube4 M)
          (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
            fieldMean s β (cube4 M) ψ|)) + 1)) := by
    intro j
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (1 / (R : ℝ))
        (fun U ↦ Real.exp (a * B * t) * ballCondExpect G s β M (R + j.1) z
          (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
            fieldMean s β (cube4 M) ψ|) + 1) U),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
        (Real.exp (a * B * t)) (ballCondExpect G s β M (R + j.1) z
          (fun U' ↦ χ U' * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U' -
            fieldMean s β (cube4 M) ψ|) + 1)),
      ymExpect4D_ballCondExpect_eq G hs β (r := R + j.1) z hY,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hχexp
        (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ)),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1]
  refine hmono.trans (le_of_eq (hsum.trans
    ((Finset.sum_congr rfl fun j _ ↦ hj j).trans ?_)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hRne, one_mul]

/-! ## Section 5 (`AWM5`). The event of the good exteriors, and the weight of its complement -/

/-- **`AWM5` (`softGoodExteriorEvent`).** The configurations at which the conditional
    expectation of `1 - χ` over each of the balls of radius `R + j`, `j < R`, is at most
    `t`. -/
def softGoodExteriorEvent (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (χ : (Link4D (cube4 M) → G) → ℝ) (t : ℝ) : Set (Link4D (cube4 M) → G) :=
  {U | ∀ j : Fin R, ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U ≤ t}

/-- **`AWM5` (`isClosed_softGoodExteriorEvent`).** The event of the good exteriors is closed. -/
theorem isClosed_softGoodExteriorEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} (R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (t : ℝ) :
    IsClosed (softGoodExteriorEvent G s β M R z χ t) := by
  have heq : softGoodExteriorEvent G s β M R z χ t =
      ⋂ j : Fin R, {U | ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U ≤ t} := by
    ext U
    constructor
    · intro h
      exact Set.mem_iInter.mpr fun j ↦ h j
    · intro h
      change ∀ j : Fin R, ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U ≤ t
      exact fun j ↦ Set.mem_iInter.mp h j
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le
    (continuous_ballCondExpect G hs β M (R + j.1) z (continuous_const.sub hχ)).2
    continuous_const

/-- **`AWM5` (`measurableSet_softGoodExteriorEvent`).** The event of the good exteriors is
    measurable. -/
theorem measurableSet_softGoodExteriorEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} (R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (t : ℝ) :
    MeasurableSet (softGoodExteriorEvent G s β M R z χ t) :=
  (isClosed_softGoodExteriorEvent G hs β R z hχ t).measurableSet

/-- **`AWM5` (`ymExpect4D_indicator_compl_softGoodExteriorEvent_le`).** THE WEIGHT OF THE
    COMPLEMENT OF THE EVENT OF THE GOOD EXTERIORS IS AT MOST `(R / t)` TIMES THE WEIGHT OF
    `1 - χ`. -/
theorem ymExpect4D_indicator_compl_softGoodExteriorEvent_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} (R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ U, χ U ≤ 1) {t : ℝ} (ht : 0 < t) :
    ymExpect4D G s β (cube4 M)
        ((softGoodExteriorEvent G s β M R z χ t)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) / t * ymExpect4D G s β (cube4 M) (fun U ↦ 1 - χ U) := by
  have h1χ : Continuous (fun U : Link4D (cube4 M) → G ↦ 1 - χ U) := continuous_const.sub hχ
  have h1χ0 : ∀ U : Link4D (cube4 M) → G, 0 ≤ 1 - χ U := fun U ↦ sub_nonneg.mpr (hχ1 U)
  have hq : ∀ j : Fin R, Continuous
      (ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U')) := fun j ↦
    (continuous_ballCondExpect G hs β M (R + j.1) z h1χ).2
  have hq0 : ∀ (j : Fin R) (U : Link4D (cube4 M) → G),
      0 ≤ ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U := fun j U ↦
    ballCondExpect_nonneg_of_nonneg G hs β z h1χ h1χ0 U
  have hti : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.mpr ht.le
  have hterm : ∀ j : Fin R, Continuous (fun U : Link4D (cube4 M) → G ↦
      t⁻¹ * ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U) := fun j ↦
    continuous_const.mul (hq j)
  have hH₂ : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ j : Fin R, t⁻¹ * ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U) :=
    continuous_finsetSum Finset.univ fun j _ ↦ hterm j
  have hmono := ymExpect4D_indicator_mono G hs β (cube4 M)
    (measurableSet_softGoodExteriorEvent G hs β R z hχ t).compl MeasurableSet.univ
    (Set.subset_univ _)
    (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ)) hH₂
    (fun U _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg hti (hq0 j U))
    (fun U hU ↦ by
      have hex : ∃ j : Fin R,
          t < ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U := by
        by_contra hcon
        have hmem : U ∈ softGoodExteriorEvent G s β M R z χ t := by
          change ∀ j : Fin R,
            ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U ≤ t
          exact fun j ↦ not_lt.mp fun hlt ↦ hcon ⟨j, hlt⟩
        exact hU hmem
      obtain ⟨j, hj⟩ := hex
      have h1 : (1 : ℝ) ≤
          t⁻¹ * ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U := by
        have h2 := mul_le_mul_of_nonneg_left hj.le hti
        rwa [inv_mul_cancel₀ ht.ne'] at h2
      exact h1.trans (Finset.single_le_sum
        (f := fun i : Fin R ↦
          t⁻¹ * ballCondExpect G s β M (R + i.1) z (fun U' ↦ 1 - χ U') U)
        (fun i _ ↦ mul_nonneg hti (hq0 i U)) (Finset.mem_univ j)))
  rw [Set.indicator_univ] at hmono
  have hsum := Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ
    (fun (j : Fin R) (U : Link4D (cube4 M) → G) ↦
      t⁻¹ * ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U)
    (fun j _ ↦ hterm j)
  have hj : ∀ j : Fin R,
      ymExpect4D G s β (cube4 M) (fun U ↦
        t⁻¹ * ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U') U) =
      t⁻¹ * ymExpect4D G s β (cube4 M) (fun U ↦ 1 - χ U) := by
    intro j
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) t⁻¹
        (ballCondExpect G s β M (R + j.1) z (fun U' ↦ 1 - χ U')),
      ymExpect4D_ballCondExpect_eq G hs β (r := R + j.1) z h1χ]
  refine hmono.trans (le_of_eq (hsum.trans
    ((Finset.sum_congr rfl fun j _ ↦ hj j).trans ?_)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Section 6 (`AWM6`). A soft weight under a set -/

/-- **`AWM6` (`ymExpect4D_softWeight_mul_le_indicator`).** For a measurable set `S`, a
    continuous `χ ≤ 1` that vanishes off `S` and a continuous `H ≥ 0`, the expectation of
    `χ H` is at most the expectation of `H` on `S`. -/
theorem ymExpect4D_softWeight_mul_le_indicator
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S : Set (Link4D N → G)} (hS : MeasurableSet S)
    {χ H : (Link4D N → G) → ℝ} (hχ : Continuous χ) (hH : Continuous H)
    (hH0 : ∀ U, 0 ≤ H U) (hχ1 : ∀ U, χ U ≤ 1) (hoff : ∀ U, U ∉ S → χ U = 0) :
    ymExpect4D G s β N (fun U ↦ χ U * H U) ≤ ymExpect4D G s β N (S.indicator H) := by
  have e : (fun U : Link4D N → G ↦ χ U * H U) = S.indicator (fun U ↦ χ U * H U) := by
    funext U
    by_cases hU : U ∈ S
    · rw [Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem hU, hoff U hU, zero_mul]
  rw [e]
  exact ymExpect4D_indicator_mono G hs β N hS hS (Set.Subset.refl S) (hχ.mul hH) hH
    (fun U _ ↦ hH0 U) (fun U _ ↦ mul_le_of_le_one_left (hH0 U) (hχ1 U))

/-! ## Section 7 (`AWM7`). The two clauses of the window bundle from the single ball -/

/-- **`AWM7` (`ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall`).** THE TWO
    CLAUSES OF THE WINDOW BUNDLE FROM THE SINGLE BALL OF THE INNER RADIUS: from the bound `M₀`
    of the `χ`-weighted exponential moment of the centred conditional expectation over the ball
    of radius `R`, the event `softGoodExteriorEvent … χ (1 / (a B + 1))` is measurable, the
    exponential moment of the annulus mean on it is at most `e (M₀ + 1)`, and its complement
    has weight at most `R (a B + 1)` times the weight of `1 - χ`. -/
theorem ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) {a B M₀ : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ≤ B)
    {χ : (Link4D (cube4 M) → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    (hsingle : ymExpect4D G s β (cube4 M)
      (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
        fieldMean s β (cube4 M) ψ|)) ≤ M₀) :
    MeasurableSet (softGoodExteriorEvent G s β M R z χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β (cube4 M)
        ((softGoodExteriorEvent G s β M R z χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R ψ z U|))) ≤
      Real.exp 1 * (M₀ + 1) ∧
    ymExpect4D G s β (cube4 M)
        ((softGoodExteriorEvent G s β M R z χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β (cube4 M) (fun U ↦ 1 - χ U) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ ↦ 1))
  have hden : 0 < a * B + 1 := by positivity
  have ht : 0 < 1 / (a * B + 1) := by positivity
  have hmeas := measurableSet_softGoodExteriorEvent G hs β R z hχ (1 / (a * B + 1))
  refine ⟨hmeas, ?_, ?_⟩
  · have h := ymExpect4D_indicator_exp_abs_annulusCondCentred_le_of_softCompl G hs β hR z hψ
      (t := 1 / (a * B + 1)) ha hB hχ hχ0 hχ1 hmeas (fun U hU j ↦ hU j)
    have hE0 : 0 ≤ ymExpect4D G s β (cube4 M)
        (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β M R z (ψ z) U -
          fieldMean s β (cube4 M) ψ|)) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β (cube4 M) fun U ↦
        mul_nonneg (hχ0 U) (Real.exp_pos _).le
    have hexp : Real.exp (a * B * (1 / (a * B + 1))) ≤ Real.exp 1 := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_one_div, div_le_one hden]
      linarith
    exact h.trans (mul_le_mul hexp (by linarith) (by linarith) (Real.exp_pos _).le)
  · have h := ymExpect4D_indicator_compl_softGoodExteriorEvent_le G hs β R z hχ hχ1 ht
    have hrw : (R : ℝ) / (1 / (a * B + 1)) = (R : ℝ) * (a * B + 1) := by
      field_simp
    rw [hrw] at h
    exact h

end

end Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
