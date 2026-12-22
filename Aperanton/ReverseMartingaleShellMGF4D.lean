/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConditionalVarianceShellDecomposition4D
import Aperanton.SpanningCutSetMomentCouplingRadii4D

/-!
# Reverse-Martingale Exponential Moment Telescoping, Exterior Shell Cutoffs, and Bernstein Bounds
# Across Nested Concentric Shells (`Aperanton.ReverseMartingaleShellMGF4D`)

Manual attack on `hoffB` (`ColdPairSpanningCutSetMGFHyp` / `CoverSpanningCutSetLayer2AHyp`'s
`hmgf` conjunct), advancing `ConditionalVarianceShellDecomposition4D` (`S1`–`S4`) and
`AnnulusMeanIncrementDecomposition4D` (`Z1`–`Z2`) from order-two variances to all-order
exponential moment generating functions on `ymExpect4D`.

`W = 0`: Hoeffding's conditional sub-Gaussian inequality (1963) and Azuma's martingale
exponential-moment induction (1967).

## What this file proves

- `RM0` (`avg_exp_neg_le_exp_sq_half`, `exp_mul_le_affine_cosh`, `hoeffding_secant_le_exp_sq_half`):
  for every real `u`, `(exp u + exp (-u)) / 2 ≤ exp (u ^ 2 / 2)`; and for `0 < b`, `|x| ≤ b` and
  every real `t`, `exp (t * x) ≤ (exp (t * b) + exp (-(t * b))) / 2 +
  ((exp (t * b) - exp (-(t * b))) / (2 * b)) * x`.
- `RM1` (`ballCondExpect_exp_increment_le_of_osc`): under Wilson's measure, for `r ≤ R` and
  continuous `s` and `Φ`, if the reverse-martingale increment
  `d U = ballCondExpect r Φ U - ballCondExpect R Φ U` has `|d U| ≤ b` (`0 < b`) on all
  configurations agreeing with `W` outside `B_R(z)`, then
  `ballCondExpect R (fun U ↦ exp (t * d U)) W ≤ exp (t ^ 2 * b ^ 2 / 2)`.
  Unconditionally at `b = 2 * s 1` (or `b = 2` for `plaqCubeCellField`), this holds at every
  configuration `W`, every coupling `β` and every radius.
- `RM2` (`ymExpect4D_exp_sum_shell_increments_le`): multiplicative reverse-martingale peel-off
  across `n` concentric shells `[R, R + n)` using `ymExpect4D_mul_ballCondExpect_eq` and
  `ballCondExpect_congr_exterior`: if each single-shell increment `d (R + i)` satisfies
  `ballCondExpect (R + i + 1) (exp (w i * d (R + i))) W ≤ exp (φ i)` for all `W`, then
  `ymExpect4D (exp (∑ i < n, w i * d (R + i))) ≤ exp (∑ i < n, φ i)`.
- `RM3` (`annulusCondCentred_eq_all_shells`,
  `ymExpect4D_exp_abs_annulusCondCentred_le_of_shell_mgf`):
  when `M ≤ 2 * R + n`, `annulusCondCentred R ψ 0` equals the pure weighted sum of single-shell
  increments from `R` to `2 * R + n` (outer remainder `0` by `S1`), and two-sided conditional
  shell MGF bounds `exp (t ^ 2 * σ_r ^ 2 / 2)` yield
  `ymExpect4D (exp (a * |annulusCondCentred R ψ 0|)) ≤
    2 * exp ((a ^ 2 / 2) * (∑ i : Fin R, ((i + 1) / R) ^ 2 * σ (R + i) ^ 2 +
      ∑ j ∈ range n, σ (2 * R + j) ^ 2))`.
- `RM4` (`coldPair_mgf_of_shell_subgaussian`): reduces `ColdPairSpanningCutSetMGFHyp` directly to
  weighted conditional sub-Gaussian shell parameters summing to at most `C_sh * R ^ (-8)`.
- `RM5` (`ymExpect4D_exp_cutoff_shell_increments_le`): multiplicative reverse-martingale peel-off
  under continuous `[0, 1]` exterior shell cutoffs `χ k` supported outside `B_{R + k + 1}(z)` and
  single-point conditional Bernstein cumulants `φ k` (requiring neither `∀ t` sub-Gaussianity —
  defeating the 4D free Maxwell `χ²` finite-pole foil — nor `∀ W` bounds on rough exterior saddles).
- `RM6` (`ymExpect4D_exp_abs_annulusCondCentred_le_of_cutoff_shells`): two-sided foil-proof bound
  `ymExpect4D (exp (a * |annulusCondCentred R ψ 0|)) ≤ exp (∑ φ_pos) + exp (∑ φ_neg) +
  exp (2 * a) * ∑ ymExpect4D (1 - χ k)`.
- `RM7` (`ymExpect4D_exp_riccati_cutoff_shells_le`): Riccati exterior-potential reverse-martingale
  peel-off with exterior-measurable drift potentials `V k` outside `B_{R + k}(z)`, allowing
  configuration-dependent harmonic-collar quadratic drifts `V k` (`V 0 = 0`) that telescope cleanly
  into `exp (∑ φ i) * ymExpect4D (G_out * exp (V n))`.

## What this file does not prove

No `O(r ^ (-9/2))` decay of the conditional shell increment `ballCondExpect r (ψ 0) -
ballCondExpect (r + 1) (ψ 0)` on Wilson's measure is proved unconditionally here: `RM1` proves
the unconditional `b = 2` shell MGF bound, while `RM3`–`RM6` take the `r`-dependent shell MGF /
Bernstein rates (`hshell`, `hpos`, `hneg`) as explicit hypotheses. Nothing here concludes
`ColdPairSpanningCutSetMGFHyp` or `(UNB)` outright.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ReverseMartingaleShellMGF4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.ConditionalVarianceShellDecomposition4D
open Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

noncomputable section

/-! ## Section 1 (`RM0`). Elementary Hoeffding secant and `cosh u ≤ exp (u ^ 2 / 2)` -/

/-- For `0 ≤ u`, `(exp u - exp (-u)) / 2 ≤ u * ((exp u + exp (-u)) / 2)`. -/
private lemma sinh_le_mul_cosh_nonneg {u : ℝ} (hu : 0 ≤ u) :
    (Real.exp u - Real.exp (-u)) / 2 ≤ u * ((Real.exp u + Real.exp (-u)) / 2) := by
  let h : ℝ → ℝ := fun x ↦
    (Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (-x * ((Real.exp x - Real.exp (-x)) / 2)) x := by
    intro x
    have he1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have he2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      have hcomp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
      exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hs : HasDerivAt (fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) / 2)
        ((Real.exp x - -Real.exp (-x)) / 2) x := (he1.sub he2).div_const 2
    have hc : HasDerivAt (fun y : ℝ ↦ (Real.exp y + Real.exp (-y)) / 2)
        ((Real.exp x + -Real.exp (-x)) / 2) x := (he1.add he2).div_const 2
    have hmul : HasDerivAt (fun y : ℝ ↦ y * ((Real.exp y + Real.exp (-y)) / 2))
        (1 * ((Real.exp x + Real.exp (-x)) / 2) + x * ((Real.exp x + -Real.exp (-x)) / 2)) x :=
      (hasDerivAt_id x).mul hc
    exact (hs.sub hmul).congr_deriv (by ring)
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hh_deriv x).deriv]
    have hexp_ge : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    have hsinh_nn : 0 ≤ (Real.exp x - Real.exp (-x)) / 2 := by linarith
    nlinarith [hx.le, hsinh_nn]
  have hle : h u ≤ h 0 := hanti (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [h] at hle
  simp only [neg_zero, Real.exp_zero, sub_self, zero_div, zero_mul] at hle
  linarith

/-- **`RM0`, first part (`avg_exp_neg_le_exp_sq_half`).** For every real `u`,
    `(exp u + exp (-u)) / 2 ≤ exp (u ^ 2 / 2)`. -/
theorem avg_exp_neg_le_exp_sq_half (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v →
      (Real.exp v + Real.exp (-v)) / 2 ≤ Real.exp (v ^ 2 / 2) := by
    intro v hv
    let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
    have hg_deriv : ∀ x : ℝ, HasDerivAt g
        (Real.exp (-(x ^ 2 / 2)) *
          ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2))) x := by
      intro x
      have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
          (hasDerivAt_id x).mul (hasDerivAt_id x)
        have h2 : HasDerivAt (fun y : ℝ ↦ -(y * y / 2)) (-((1 * x + x * 1) / 2)) x :=
          (h1.div_const 2).neg
        refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ ?_)
        change -(y ^ 2 / 2) = -(y * y / 2)
        ring
      have hexp_sq : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-x)) x := (Real.hasDerivAt_exp _).comp x hsq
      have he1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
      have he2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
        have hcomp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
        exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hc : HasDerivAt (fun y : ℝ ↦ (Real.exp y + Real.exp (-y)) / 2)
          ((Real.exp x + -Real.exp (-x)) / 2) x := (he1.add he2).div_const 2
      exact (hexp_sq.mul hc).congr_deriv (by ring)
    have hanti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hg_deriv x).deriv]
      have hdiff := sinh_le_mul_cosh_nonneg hx.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hle : g v ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) hv hv
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (v ^ 2 / 2)).le
    have hcancel : Real.exp (v ^ 2 / 2) * g v = (Real.exp v + Real.exp (-v)) / 2 := by
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add]
      have hz : v ^ 2 / 2 + -(v ^ 2 / 2) = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    rwa [hcancel, mul_one] at hmul
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have h := hnonneg (-u) (by linarith)
    have heq1 : (Real.exp (-u) + Real.exp (- -u)) / 2 = (Real.exp u + Real.exp (-u)) / 2 := by
      rw [neg_neg, add_comm]
    have heq2 : (-u) ^ 2 / 2 = u ^ 2 / 2 := by ring
    rwa [heq1, heq2] at h

/-- **`RM0`, second part (`exp_mul_le_affine_cosh`).** Convexity of `exp` across `[-b, b]`
    (`0 < b`): for `|x| ≤ b` and any `t : ℝ`,
    `exp (t * x) ≤ (exp (t * b) + exp (-(t * b))) / 2 +
      ((exp (t * b) - exp (-(t * b))) / (2 * b)) * x`. -/
theorem exp_mul_le_affine_cosh {b x : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (t : ℝ) :
    Real.exp (t * x) ≤
      (Real.exp (t * b) + Real.exp (-(t * b))) / 2 +
        ((Real.exp (t * b) - Real.exp (-(t * b))) / (2 * b)) * x := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hne : b ≠ 0 := hb.ne'
  let α : ℝ := (b + x) / (2 * b)
  let γ : ℝ := (b - x) / (2 * b)
  have hα : 0 ≤ α := div_nonneg (by linarith) (by positivity)
  have hγ : 0 ≤ γ := div_nonneg (by linarith) (by positivity)
  have hsum : α + γ = 1 := by
    dsimp only [α, γ]; field_simp; ring
  have hcomb : α * (t * b) + γ * (-(t * b)) = t * x := by
    dsimp only [α, γ]; field_simp; ring
  have he1 : 1 + (t * b - t * x) ≤ Real.exp (t * b - t * x) := by
    linarith [Real.add_one_le_exp (t * b - t * x)]
  have he2 : 1 + (-(t * b) - t * x) ≤ Real.exp (-(t * b) - t * x) := by
    linarith [Real.add_one_le_exp (-(t * b) - t * x)]
  have haff : 1 ≤ α * Real.exp (t * b - t * x) + γ * Real.exp (-(t * b) - t * x) := by
    have h1 := mul_le_mul_of_nonneg_left he1 hα
    have h2 := mul_le_mul_of_nonneg_left he2 hγ
    have hzero : α * (1 + (t * b - t * x)) + γ * (1 + (-(t * b) - t * x)) = 1 := by
      linear_combination (1 - t * x) * hsum + hcomb
    linarith
  have hmul := mul_le_mul_of_nonneg_left haff (Real.exp_pos (t * x)).le
  have hrw1 : Real.exp (t * x) * Real.exp (t * b - t * x) = Real.exp (t * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrw2 : Real.exp (t * x) * Real.exp (-(t * b) - t * x) = Real.exp (-(t * b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hconv : Real.exp (t * x) ≤ α * Real.exp (t * b) + γ * Real.exp (-(t * b)) := by
    calc Real.exp (t * x)
        = Real.exp (t * x) * 1 := (mul_one _).symm
      _ ≤ Real.exp (t * x) *
            (α * Real.exp (t * b - t * x) + γ * Real.exp (-(t * b) - t * x)) := hmul
      _ = α * (Real.exp (t * x) * Real.exp (t * b - t * x)) +
            γ * (Real.exp (t * x) * Real.exp (-(t * b) - t * x)) := by ring
      _ = α * Real.exp (t * b) + γ * Real.exp (-(t * b)) := by rw [hrw1, hrw2]
  have hlin : α * Real.exp (t * b) + γ * Real.exp (-(t * b)) =
      (Real.exp (t * b) + Real.exp (-(t * b))) / 2 +
        ((Real.exp (t * b) - Real.exp (-(t * b))) / (2 * b)) * x := by
    dsimp only [α, γ]; field_simp; ring
  linarith

/-! ## Section 2 (`RM1`). Conditional Hoeffding MGF bound on `ballCondExpect` -/

/-- **`RM1` (`ballCondExpect_exp_increment_le_of_osc`).** Under Wilson's measure, for `r ≤ R` and
    continuous `s` and `Φ`, if `|ballCondExpect r Φ U - ballCondExpect R Φ U| ≤ b` (`0 < b`) at
    every configuration `U` (or every `U` agreeing with `W` outside `B_R(z)`), then
    `ballCondExpect R (fun U ↦ exp (t * (ballCondExpect r Φ U - ballCondExpect R Φ U))) W ≤
      exp (t ^ 2 * b ^ 2 / 2)`. -/
theorem ballCondExpect_exp_increment_le_of_osc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r R : ℕ} [NeZero M] (hrR : r ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {b : ℝ} (hb : 0 < b)
    (hosc : ∀ U : Link4D (cube4 M) → G,
      |ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U| ≤ b)
    (t : ℝ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M R z
        (fun U ↦ Real.exp (t * (ballCondExpect G s β M r z Φ U -
          ballCondExpect G s β M R z Φ U))) W ≤
      Real.exp (t ^ 2 * b ^ 2 / 2) := by
  let d : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M r z Φ U - ballCondExpect G s β M R z Φ U
  have hd_cont : Continuous d :=
    ((continuous_ballCondExpect G hs β M r z hΦ).2).sub
      ((continuous_ballCondExpect G hs β M R z hΦ).2)
  have hexp_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (t * d U)) :=
    Real.continuous_exp.comp (continuous_const.mul hd_cont)
  let A : ℝ := (Real.exp (t * b) + Real.exp (-(t * b))) / 2
  let B : ℝ := (Real.exp (t * b) - Real.exp (-(t * b))) / (2 * b)
  have hlin_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ A + B * d U) :=
    continuous_const.add (continuous_const.mul hd_cont)
  have hpt : ∀ U : Link4D (cube4 M) → G, Real.exp (t * d U) ≤ A + B * d U :=
    fun U ↦ exp_mul_le_affine_cosh hb (hosc U) t
  have hmono := ballCondExpect_mono G hs β (r := R) z hexp_cont hlin_cont hpt W
  rw [ballCondExpect_affine G hs β z hd_cont A B W] at hmono
  have hzero : ballCondExpect G s β M R z d W = 0 :=
    ballCondExpect_increment_condMean_zero G hs β hrR z hΦ W
  rw [hzero, mul_zero, add_zero] at hmono
  have hcosh : A ≤ Real.exp ((t * b) ^ 2 / 2) := avg_exp_neg_le_exp_sq_half (t * b)
  have hsq : (t * b) ^ 2 / 2 = t ^ 2 * b ^ 2 / 2 := by ring
  rw [hsq] at hcosh
  exact hmono.trans hcosh

/-! ## Section 3 (`RM2`). Multiplicative reverse-martingale peel-off across `n` shells -/

/-- Any `ballCondExpect` at radius `k ≥ r` is invariant under changes inside `B_r(z)`. -/
private lemma ballCondExpect_congr_of_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r k : ℕ} [NeZero M] (hrk : r ≤ k) (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) {U₁ U₂ : Link4D (cube4 M) → G}
    (hU : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) :
    ballCondExpect G s β M k z Φ U₁ = ballCondExpect G s β M k z Φ U₂ :=
  ballCondExpect_congr_exterior G s β z Φ fun e he ↦
    hU e fun her ↦ he (ballLinkPred_mono hrk z her)

/-- **`RM2` (`ymExpect4D_exp_mul_shell_increments_le`).** Reverse-martingale MGF telescoping with an
    exterior factor `G_out` outside `B_{R + n}(z)`: if for each `i < n`,
    `ballCondExpect (R + i + 1) (exp (w i * d (R + i))) W ≤ exp (φ i)` for all `W`, then
    `ymExpect4D (G_out * exp (∑ i < n, w i * d (R + i))) ≤
      ymExpect4D G_out * exp (∑ i < n, φ i)` whenever `0 ≤ G_out`. -/
theorem ymExpect4D_exp_mul_shell_increments_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (w φ : ℕ → ℝ) (R n : ℕ)
    {G_out : (Link4D (cube4 M) → G) → ℝ} (hG_cont : Continuous G_out)
    (hG_nn : ∀ U, 0 ≤ G_out U)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + n) z e → U₁ e = U₂ e) →
        G_out U₁ = G_out U₂)
    (hcond : ∀ i : ℕ, i < n → ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M (R + i + 1) z
        (fun U ↦ Real.exp (w i *
          (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + i + 1) z Φ U))) W ≤ Real.exp (φ i)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ G_out U * Real.exp (∑ i ∈ Finset.range n, w i *
          (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + i + 1) z Φ U))) ≤
      ymExpect4D G s β (cube4 M) G_out * Real.exp (∑ i ∈ Finset.range n, φ i) := by
  induction n generalizing R w φ G_out with
  | zero =>
    simp
  | succ n ih =>
    let d0 : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ballCondExpect G s β M R z Φ U - ballCondExpect G s β M (R + 1) z Φ U
    let S_tail : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ∑ j ∈ Finset.range n, w (j + 1) *
        (ballCondExpect G s β M (R + 1 + j) z Φ U -
          ballCondExpect G s β M (R + 1 + j + 1) z Φ U)
    let G_mid : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ G_out U * Real.exp (S_tail U)
    have hcont_r : ∀ r : ℕ, Continuous (ballCondExpect G s β M r z Φ) :=
      fun r ↦ (continuous_ballCondExpect G hs β M r z hΦ).2
    have hd0_cont : Continuous d0 := (hcont_r R).sub (hcont_r (R + 1))
    have hS_cont : Continuous S_tail := by
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact continuous_const.mul ((hcont_r (R + 1 + j)).sub (hcont_r (R + 1 + j + 1)))
    have hG_mid_cont : Continuous G_mid := hG_cont.mul (Real.continuous_exp.comp hS_cont)
    have hG_mid_nn : ∀ U, 0 ≤ G_mid U :=
      fun U ↦ mul_nonneg (hG_nn U) (Real.exp_pos _).le
    have hG_mid_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1) z e → U₁ e = U₂ e) →
          G_mid U₁ = G_mid U₂ := by
      intro U₁ U₂ hU
      have hout : G_out U₁ = G_out U₂ :=
        hG_ext U₁ U₂ fun e he ↦ hU e fun her1 ↦
          he (ballLinkPred_mono (by omega : R + 1 ≤ R + (n + 1)) z her1)
      have htail : S_tail U₁ = S_tail U₂ := by
        dsimp only [S_tail]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ballCondExpect_congr_of_le G s β (by omega : R + 1 ≤ R + 1 + j) z Φ hU,
          ballCondExpect_congr_of_le G s β (by omega : R + 1 ≤ R + 1 + j + 1) z Φ hU]
      dsimp only [G_mid]
      rw [hout, htail]
    have hsplit_sum : ∀ U : Link4D (cube4 M) → G,
        G_out U * Real.exp (∑ i ∈ Finset.range (n + 1), w i *
          (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + i + 1) z Φ U)) =
        G_mid U * Real.exp (w 0 * d0 U) := by
      intro U
      rw [Finset.sum_range_succ']
      have heq_s : (∑ k ∈ Finset.range n, w (k + 1) *
          (ballCondExpect G s β M (R + (k + 1)) z Φ U -
            ballCondExpect G s β M (R + (k + 1) + 1) z Φ U)) = S_tail U := by
        dsimp only [S_tail]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have e1 : R + (k + 1) = R + 1 + k := by omega
        rw [e1]
      rw [heq_s, add_comm, Real.exp_add]
      dsimp only [G_mid, d0]
      simp only [Nat.add_zero]
      ring
    have hexp0_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (w 0 * d0 U)) :=
      Real.continuous_exp.comp (continuous_const.mul hd0_cont)
    have htower := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R + 1) z
      hG_mid_cont hexp0_cont hG_mid_ext
    have hpt_cond : ∀ U : Link4D (cube4 M) → G,
        G_mid U * ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U ≤
          Real.exp (φ 0) * G_mid U := by
      intro U
      have hc0 := hcond 0 (Nat.zero_lt_succ n) U
      simp only [Nat.add_zero] at hc0
      calc G_mid U * ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U
          ≤ G_mid U * Real.exp (φ 0) := mul_le_mul_of_nonneg_left hc0 (hG_mid_nn U)
        _ = Real.exp (φ 0) * G_mid U := mul_comm _ _
    have hcond_cont : Continuous
        (fun U : Link4D (cube4 M) → G ↦
          G_mid U * ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U) :=
      hG_mid_cont.mul ((continuous_ballCondExpect G hs β M (R + 1) z hexp0_cont).2)
    have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
      (F' := fun U ↦ Real.exp (φ 0) * G_mid U)
      hcond_cont (continuous_const.mul hG_mid_cont) hpt_cond
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
      (Real.exp (φ 0)) G_mid] at hmono
    have hG_ext' : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1 + n) z e → U₁ e = U₂ e) →
          G_out U₁ = G_out U₂ := by
      have heq_rn : R + 1 + n = R + (n + 1) := by omega
      rw [heq_rn]
      exact hG_ext
    have hcond' : ∀ j : ℕ, j < n → ∀ W : Link4D (cube4 M) → G,
        ballCondExpect G s β M (R + 1 + j + 1) z
          (fun U ↦ Real.exp (w (j + 1) *
            (ballCondExpect G s β M (R + 1 + j) z Φ U -
              ballCondExpect G s β M (R + 1 + j + 1) z Φ U))) W ≤ Real.exp (φ (j + 1)) := by
      intro j hj W
      have h := hcond (j + 1) (Nat.succ_lt_succ hj) W
      have e1 : R + (j + 1) = R + 1 + j := by omega
      rwa [e1] at h
    have hIH := ih (fun j ↦ w (j + 1)) (fun j ↦ φ (j + 1)) (R + 1)
      hG_cont hG_nn hG_ext' hcond'
    calc ymExpect4D G s β (cube4 M)
          (fun U ↦ G_out U * Real.exp (∑ i ∈ Finset.range (n + 1), w i *
            (ballCondExpect G s β M (R + i) z Φ U -
              ballCondExpect G s β M (R + i + 1) z Φ U)))
        = ymExpect4D G s β (cube4 M) (fun U ↦ G_mid U * Real.exp (w 0 * d0 U)) := by
          congr 1; funext U; exact hsplit_sum U
      _ = ymExpect4D G s β (cube4 M)
          (fun U ↦ G_mid U *
            ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U) := htower
      _ ≤ Real.exp (φ 0) * ymExpect4D G s β (cube4 M) G_mid := hmono
      _ ≤ Real.exp (φ 0) *
          (ymExpect4D G s β (cube4 M) G_out * Real.exp (∑ j ∈ Finset.range n, φ (j + 1))) :=
        mul_le_mul_of_nonneg_left hIH (Real.exp_pos _).le
      _ = ymExpect4D G s β (cube4 M) G_out *
          Real.exp (∑ i ∈ Finset.range (n + 1), φ i) := by
        rw [Finset.sum_range_succ', add_comm (∑ j ∈ Finset.range n, φ (j + 1)) (φ 0),
          Real.exp_add]
        ring

/-- **`RM2`, pure form (`ymExpect4D_exp_sum_shell_increments_le`).** Setting `G_out = 1` gives
    `ymExpect4D (exp (∑ i < n, w i * d (R + i))) ≤ exp (∑ i < n, φ i)`. -/
theorem ymExpect4D_exp_sum_shell_increments_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (w φ : ℕ → ℝ) (R n : ℕ)
    (hcond : ∀ i : ℕ, i < n → ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M (R + i + 1) z
        (fun U ↦ Real.exp (w i *
          (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + i + 1) z Φ U))) W ≤ Real.exp (φ i)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (∑ i ∈ Finset.range n, w i *
          (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + i + 1) z Φ U))) ≤
      Real.exp (∑ i ∈ Finset.range n, φ i) := by
  have h := ymExpect4D_exp_mul_shell_increments_le G hs β z hΦ w φ R n
    (G_out := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl) hcond
  simp only [one_mul, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1] at h
  exact h

/-! ## Section 4 (`RM3`, `RM4`). All-shell MGF bound for `annulusCondCentred` and `ColdPair` -/

/-- Telescoping of `ballCondExpect A Φ - ymExpect4D Φ` into `n` consecutive shell increments when
    `M ≤ A + n`. -/
private lemma ballCondExpect_sub_mean_eq_sum_shells
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M A n : ℕ} [NeZero M] (hcov : M ≤ A + n)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (U : Link4D (cube4 M) → G) :
    ballCondExpect G s β M A z Φ U - ymExpect4D G s β (cube4 M) Φ =
      ∑ j ∈ Finset.range n,
        (ballCondExpect G s β M (A + j) z Φ U - ballCondExpect G s β M (A + j + 1) z Φ U) := by
  have htel : ∀ m : ℕ,
      ∑ j ∈ Finset.range m,
        (ballCondExpect G s β M (A + j) z Φ U - ballCondExpect G s β M (A + j + 1) z Φ U) =
      ballCondExpect G s β M A z Φ U - ballCondExpect G s β M (A + m) z Φ U := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htel n, ballCondExpect_eq_ymExpect4D_of_side_le G hs β hcov z hΦ U]

/-- **`RM3`, exact decomposition (`annulusCondCentred_eq_all_shells`).** At the origin `0`, when
    `1 ≤ R` and `M ≤ R + R + n`, `annulusCondCentred R ψ 0 U` equals the sum over `k < R + n` of
    `annShellWeight R k * (ballCondExpect (R + k) (ψ 0) U - ballCondExpect (R + k + 1) (ψ 0) U)`,
    where `annShellWeight R k = (k + 1) / R` for `k < R` and `1` for `R ≤ k`. -/
def annShellWeight (R k : ℕ) : ℝ :=
  if k < R then ((k : ℝ) + 1) / (R : ℝ) else 1

theorem annulusCondCentred_eq_all_shells
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R n : ℕ} [NeZero M] (hR : 1 ≤ R)
    (hcov : M ≤ R + R + n)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0))
    (U : Link4D (cube4 M) → G) :
    annulusCondCentred G s β M R ψ 0 U =
      ∑ k ∈ Finset.range (R + n), annShellWeight R k *
        (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
          ballCondExpect G s β M (R + k + 1) 0 (ψ 0) U) := by
  rw [annulusCondCentred_eq_outer_add_weighted_increments G s β hR ψ 0 U]
  have hm : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) (ψ 0) := rfl
  rw [hm, ballCondExpect_sub_mean_eq_sum_shells G hs β hcov 0 hψ U, Finset.sum_range_add]
  have h1 : (∑ i : Fin R, (((i : ℕ) : ℝ) + 1) / (R : ℝ) *
      (ballCondExpect G s β M (R + i.1) 0 (ψ 0) U -
        ballCondExpect G s β M (R + (i.1 + 1)) 0 (ψ 0) U)) =
      ∑ k ∈ Finset.range R, annShellWeight R k *
        (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
          ballCondExpect G s β M (R + k + 1) 0 (ψ 0) U) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ ((k : ℝ) + 1) / (R : ℝ) *
        (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
          ballCondExpect G s β M (R + (k + 1)) 0 (ψ 0) U)) R]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < R := Finset.mem_range.mp hk
    simp only [annShellWeight, hlt, ↓reduceIte]
    have e : R + (k + 1) = R + k + 1 := by omega
    rw [e]
  have h2 : (∑ j ∈ Finset.range n,
      (ballCondExpect G s β M (R + R + j) 0 (ψ 0) U -
        ballCondExpect G s β M (R + R + j + 1) 0 (ψ 0) U)) =
      ∑ j ∈ Finset.range n, annShellWeight R (R + j) *
        (ballCondExpect G s β M (R + (R + j)) 0 (ψ 0) U -
          ballCondExpect G s β M (R + (R + j) + 1) 0 (ψ 0) U) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hge : ¬ (R + j < R) := by omega
    simp only [annShellWeight, hge, ↓reduceIte, one_mul]
    have e : R + R + j = R + (R + j) := by omega
    rw [e]
  rw [h1, h2, add_comm]

/-- **`RM3`, exponential moment (`ymExpect4D_exp_abs_annulusCondCentred_le_of_shell_mgf`).**
    Under two-sided conditional sub-Gaussian shell bounds `exp (t ^ 2 * σ r ^ 2 / 2)` for
    `R ≤ r < R + (R + n)` (`M ≤ R + R + n`, `0 ≤ a`):
    `ymExpect4D (exp (a * |annulusCondCentred R ψ 0|)) ≤
      2 * exp ((a ^ 2 / 2) * ∑ k ∈ range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2)`. -/
theorem ymExpect4D_exp_abs_annulusCondCentred_le_of_shell_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R n : ℕ} [NeZero M] (hR : 1 ≤ R)
    (hcov : M ≤ R + R + n)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0))
    (σ : ℕ → ℝ) {a : ℝ} (_ha : 0 ≤ a)
    (hshell : ∀ k : ℕ, k < R + n → ∀ (t : ℝ) (W : Link4D (cube4 M) → G),
      ballCondExpect G s β M (R + k + 1) 0
        (fun U ↦ Real.exp (t *
          (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
            ballCondExpect G s β M (R + k + 1) 0 (ψ 0) U))) W ≤
        Real.exp (t ^ 2 * σ (R + k) ^ 2 / 2)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R ψ 0 U|)) ≤
      2 * Real.exp (a ^ 2 / 2 *
        ∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2) := by
  let V : ℝ := a ^ 2 / 2 *
    ∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2
  have hsum_phi : (∑ k ∈ Finset.range (R + n),
      (a * annShellWeight R k) ^ 2 * σ (R + k) ^ 2 / 2) = V := by
    dsimp only [V]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_phi_neg : (∑ k ∈ Finset.range (R + n),
      (-(a * annShellWeight R k)) ^ 2 * σ (R + k) ^ 2 / 2) = V := by
    rw [← hsum_phi]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hpos_mgf : ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (a * annulusCondCentred G s β M R ψ 0 U)) ≤ Real.exp V := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (a * annulusCondCentred G s β M R ψ 0 U)) =
        fun U ↦ Real.exp (∑ k ∈ Finset.range (R + n), (a * annShellWeight R k) *
          (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
            ballCondExpect G s β M (R + k + 1) 0 (ψ 0) U)) := by
      funext U
      rw [annulusCondCentred_eq_all_shells G hs β hR hcov hψ U, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, ← hsum_phi]
    exact ymExpect4D_exp_sum_shell_increments_le G hs β 0 hψ
      (fun k ↦ a * annShellWeight R k)
      (fun k ↦ (a * annShellWeight R k) ^ 2 * σ (R + k) ^ 2 / 2) R (R + n)
      (fun k hk W ↦ hshell k hk (a * annShellWeight R k) W)
  have hneg_mgf : ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (-(a * annulusCondCentred G s β M R ψ 0 U))) ≤ Real.exp V := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (-(a * annulusCondCentred G s β M R ψ 0 U))) =
        fun U ↦ Real.exp (∑ k ∈ Finset.range (R + n), (-(a * annShellWeight R k)) *
          (ballCondExpect G s β M (R + k) 0 (ψ 0) U -
            ballCondExpect G s β M (R + k + 1) 0 (ψ 0) U)) := by
      funext U
      rw [annulusCondCentred_eq_all_shells G hs β hR hcov hψ U, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, ← hsum_phi_neg]
    exact ymExpect4D_exp_sum_shell_increments_le G hs β 0 hψ
      (fun k ↦ -(a * annShellWeight R k))
      (fun k ↦ (-(a * annShellWeight R k)) ^ 2 * σ (R + k) ^ 2 / 2) R (R + n)
      (fun k hk W ↦ hshell k hk (-(a * annShellWeight R k)) W)
  have hann0_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      annulusCondCentred G s β M R ψ 0 U) := by
    unfold annulusCondCentred
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    exact ((continuous_ballCondExpect G hs β M (R + j.1) 0 hψ).2).sub continuous_const
  have hpt_abs : ∀ U : Link4D (cube4 M) → G,
      Real.exp (a * |annulusCondCentred G s β M R ψ 0 U|) ≤
        Real.exp (a * annulusCondCentred G s β M R ψ 0 U) +
          Real.exp (-(a * annulusCondCentred G s β M R ψ 0 U)) := by
    intro U
    rcases le_total 0 (annulusCondCentred G s β M R ψ 0 U) with hnn | hnp
    · rw [abs_of_nonneg hnn]
      linarith [Real.exp_pos (-(a * annulusCondCentred G s β M R ψ 0 U))]
    · rw [abs_of_nonpos hnp]
      have heq : a * -annulusCondCentred G s β M R ψ 0 U =
          -(a * annulusCondCentred G s β M R ψ 0 U) := by ring
      rw [heq]
      linarith [Real.exp_pos (a * annulusCondCentred G s β M R ψ 0 U)]
  have hc_abs : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |annulusCondCentred G s β M R ψ 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hann0_cont.abs)
  have hc_p : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * annulusCondCentred G s β M R ψ 0 U)) :=
    Real.continuous_exp.comp (continuous_const.mul hann0_cont)
  have hc_m : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (-(a * annulusCondCentred G s β M R ψ 0 U))) :=
    Real.continuous_exp.comp (continuous_const.mul hann0_cont).neg
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    (F' := fun U ↦ Real.exp (a * annulusCondCentred G s β M R ψ 0 U) +
      Real.exp (-(a * annulusCondCentred G s β M R ψ 0 U)))
    hc_abs (hc_p.add hc_m) hpt_abs
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hc_p hc_m] at hmono
  linarith

/-- **`RM4` (`coldPair_mgf_of_shell_subgaussian`).** Reduction of `ColdPairSpanningCutSetMGFHyp`
    to conditional sub-Gaussian shell bounds summing to
    `(F.c_R * C_ann₀) ^ 2 * (2 * log (M_mgf / 2)) * R ^ (-8)`. -/
theorem coldPair_mgf_of_shell_subgaussian
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {η C_ann₀ M_mgf ε₀ : ℝ}
    (hC₀ : 0 < C_ann₀) (hM2 : 2 ≤ M_mgf)
    (hshell_cold : ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ),
      swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
        ∃ (n : ℕ) (σ : ℕ → ℝ),
          twoLoopTorusSide M₁ K m ≤ R + R + n ∧
          (∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2 ≤
            2 * Real.log (M_mgf / 2) * (F.c_R * C_ann₀) ^ 2 / (R : ℝ) ^ 8) ∧
          ∀ k : ℕ, k < R + n → ∀ (t : ℝ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
            ballCondExpect G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
              (fun U ↦ Real.exp (t *
                (ballCondExpect G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                  ballCondExpect G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U))) W ≤
              Real.exp (t ^ 2 * σ (R + k) ^ 2 / 2)) :
    ColdPairSpanningCutSetMGFHyp F η C_ann₀ M_mgf ε₀ := by
  intro M₁ _ K m β hcold R hR1 hRη
  obtain ⟨n, σ, hcov, hsum_le, hsh⟩ := hshell_cold M₁ K m β hcold R hR1 hRη
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq
      (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) :=
    continuous_plaqCubeCellField hs_cont 0
  let a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  have hc_pos : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀
  have ha_nn : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hc_pos.le) (by positivity)
  have hall := ymExpect4D_exp_abs_annulusCondCentred_le_of_shell_mgf G hs_cont β hR1 hcov
    (ψ := plaqCubeCellField F.wilsonPlaq) hψ0 σ ha_nn hsh
  have hann_cont : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      Real.exp (a * |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
        (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_annulusCondCentred G hs_cont β
        (fun z ↦ continuous_plaqCubeCellField hs_cont z) 0).abs))
  have hind_le : ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
      (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
        (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
          (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
      ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)) := by
    have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 (twoLoopTorusSide M₁ K m))
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos F.wilsonPlaq β U).le
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U))
      (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs_cont β
        (cube4 (twoLoopTorusSide M₁ K m)) hann_cont)
      (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
        (Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) U)
        (wilsonBoltzmann4D_pos F.wilsonPlaq β U).le)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hR8_ne : (R : ℝ) ^ 8 ≠ 0 := (pow_pos hR_pos 8).ne'
  have hc2_ne : (F.c_R * C_ann₀) ^ 2 ≠ 0 := (pow_pos hc_pos 2).ne'
  have hexp_le : a ^ 2 / 2 *
      ∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2 ≤
      Real.log (M_mgf / 2) := by
    calc a ^ 2 / 2 * ∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2
        ≤ a ^ 2 / 2 * (2 * Real.log (M_mgf / 2) * (F.c_R * C_ann₀) ^ 2 / (R : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = Real.log (M_mgf / 2) := by
          have hcR_ne : F.c_R ≠ 0 := F.hc_R_pos.ne'
          have hC0_ne : C_ann₀ ≠ 0 := hC₀.ne'
          dsimp only [a]
          rw [mul_pow, inv_pow, mul_pow]
          field_simp [hcR_ne, hC0_ne, hR8_ne]
  have hM2_pos : 0 < M_mgf / 2 := by linarith
  have hbound : 2 * Real.exp (a ^ 2 / 2 *
      ∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2) ≤ M_mgf := by
    calc 2 * Real.exp (a ^ 2 / 2 *
          ∑ k ∈ Finset.range (R + n), annShellWeight R k ^ 2 * σ (R + k) ^ 2)
        ≤ 2 * Real.exp (Real.log (M_mgf / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
      _ = 2 * (M_mgf / 2) := by rw [Real.exp_log hM2_pos]
      _ = M_mgf := by ring
  exact hind_le.trans (hall.trans hbound)

/-! ## Section 5 (`RM5`, `RM6`). Foil-Proof Exterior-Cutoff Sub-Exponential Shell MGF Telescoping

    Addresses BOTH foils on `hmgf`:
    - Free 4D Maxwell `χ²` sub-exponential MGF (`Trap B-Foil-1`): evaluates the shell cumulant `φ k`
      only at the target parameter `w k = ± a * annShellWeight R k` (accommodating Bernstein /
      Hanson–Wright cumulants `t ^ 2 * v_r ^ 2 / (2 * (1 - b_r * |t|))` with finite pole);
    - `SCHF4` constant small magnetic field `U_mag ∈ spanningCutSetGoodEvent4D` (`Trap B-Foil-2`):
      restricts each conditional shell bound to a `[0, 1]`-valued continuous exterior cutoff `χ k`
      outside `B_{R + k + 1}(z)`, paying `exp (2 * a) * ∑ ymExpect4D (1 - χ k)` on the rare
      high-action exterior complement. -/

/-- For `χ k ∈ [0, 1]`, `1 - ∏ k < m, χ k ≤ ∑ k < m, (1 - χ k)`. -/
private lemma one_sub_prod_le_sum_one_sub {m : ℕ} (χ : ℕ → ℝ)
    (h0 : ∀ k < m, 0 ≤ χ k) (h1 : ∀ k < m, χ k ≤ 1) :
    1 - (∏ k ∈ Finset.range m, χ k) ≤ ∑ k ∈ Finset.range m, (1 - χ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hih := ih (fun k hk ↦ h0 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ h1 k (Nat.lt_succ_of_lt hk))
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.range m, χ k :=
      Finset.prod_nonneg fun k hk ↦ h0 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    have hprod_le1 : ∏ k ∈ Finset.range m, χ k ≤ 1 :=
      Finset.prod_le_one₀
        (fun k hk ↦ h0 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
        (fun k hk ↦ h1 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hxm0 : 0 ≤ χ m := h0 m (Nat.lt_succ_self m)
    have hxm1 : χ m ≤ 1 := h1 m (Nat.lt_succ_self m)
    have hstep : 1 - (∏ k ∈ Finset.range m, χ k) * χ m ≤
        (1 - ∏ k ∈ Finset.range m, χ k) + (1 - χ m) := by
      have hnonneg : 0 ≤ (1 - ∏ k ∈ Finset.range m, χ k) * (1 - χ m) :=
        mul_nonneg (sub_nonneg.mpr hprod_le1) (sub_nonneg.mpr hxm1)
      linarith
    linarith

/-- **`RM5` (`ymExpect4D_exp_cutoff_shell_increments_le`).** Reverse-martingale MGF peel-off with
    per-shell continuous `[0, 1]` exterior cutoffs `χ i` outside `B_{R + i + 1}(z)` and single-point
    cumulants `φ i`:
    `ymExpect4D ((∏ i < n, χ i) * exp (∑ i < n, w i * d (R + i))) ≤ exp (∑ i < n, φ i)`. -/
theorem ymExpect4D_exp_cutoff_shell_increments_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (w φ : ℕ → ℝ) (χ : ℕ → (Link4D (cube4 M) → G) → ℝ) (R n : ℕ)
    {G_out : (Link4D (cube4 M) → G) → ℝ} (hG_cont : Continuous G_out)
    (hG_nn : ∀ U, 0 ≤ G_out U)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + n) z e → U₁ e = U₂ e) →
        G_out U₁ = G_out U₂)
    (hχ_cont : ∀ i < n, Continuous (χ i))
    (hχ_nn : ∀ i < n, ∀ U, 0 ≤ χ i U)
    (hχ_le1 : ∀ i < n, ∀ U, χ i U ≤ 1)
    (hχ_ext : ∀ i < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + i + 1) z e → U₁ e = U₂ e) →
        χ i U₁ = χ i U₂)
    (hcond : ∀ i : ℕ, i < n → ∀ W : Link4D (cube4 M) → G,
      χ i W * ballCondExpect G s β M (R + i + 1) z
        (fun U ↦ Real.exp (w i *
          (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + i + 1) z Φ U))) W ≤
        χ i W * Real.exp (φ i)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ G_out U * (∏ i ∈ Finset.range n, χ i U) *
          Real.exp (∑ i ∈ Finset.range n, w i *
            (ballCondExpect G s β M (R + i) z Φ U -
              ballCondExpect G s β M (R + i + 1) z Φ U))) ≤
      ymExpect4D G s β (cube4 M) G_out * Real.exp (∑ i ∈ Finset.range n, φ i) := by
  induction n generalizing R w φ χ G_out with
  | zero =>
    simp
  | succ n ih =>
    let d0 : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ballCondExpect G s β M R z Φ U - ballCondExpect G s β M (R + 1) z Φ U
    let P_tail : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ∏ j ∈ Finset.range n, χ (j + 1) U
    let S_tail : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ∑ j ∈ Finset.range n, w (j + 1) *
        (ballCondExpect G s β M (R + 1 + j) z Φ U -
          ballCondExpect G s β M (R + 1 + j + 1) z Φ U)
    let G_rest : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ G_out U * P_tail U * Real.exp (S_tail U)
    let G_mid : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ G_rest U * χ 0 U
    have hcont_r : ∀ r : ℕ, Continuous (ballCondExpect G s β M r z Φ) :=
      fun r ↦ (continuous_ballCondExpect G hs β M r z hΦ).2
    have hd0_cont : Continuous d0 := (hcont_r R).sub (hcont_r (R + 1))
    have hP_cont : Continuous P_tail :=
      continuous_finsetProd _ fun j hj ↦
        hχ_cont (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
    have hS_cont : Continuous S_tail :=
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((hcont_r (R + 1 + j)).sub (hcont_r (R + 1 + j + 1)))
    have hG_rest_cont : Continuous G_rest :=
      (hG_cont.mul hP_cont).mul (Real.continuous_exp.comp hS_cont)
    have hG_mid_cont : Continuous G_mid :=
      hG_rest_cont.mul (hχ_cont 0 (Nat.zero_lt_succ n))
    have hG_rest_nn : ∀ U, 0 ≤ G_rest U := fun U ↦
      mul_nonneg (mul_nonneg (hG_nn U)
        (Finset.prod_nonneg fun j hj ↦
          hχ_nn (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)) U))
        (Real.exp_pos _).le
    have hG_mid_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1) z e → U₁ e = U₂ e) →
          G_mid U₁ = G_mid U₂ := by
      intro U₁ U₂ hU
      have hout : G_out U₁ = G_out U₂ :=
        hG_ext U₁ U₂ fun e he ↦ hU e fun her1 ↦
          he (ballLinkPred_mono (by omega : R + 1 ≤ R + (n + 1)) z her1)
      have hptail : P_tail U₁ = P_tail U₂ := by
        dsimp only [P_tail]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        exact hχ_ext (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)) U₁ U₂
          fun e he ↦ hU e fun her1 ↦
            he (ballLinkPred_mono (by omega : R + 1 ≤ R + (j + 1) + 1) z her1)
      have hstail : S_tail U₁ = S_tail U₂ := by
        dsimp only [S_tail]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ballCondExpect_congr_of_le G s β (by omega : R + 1 ≤ R + 1 + j) z Φ hU,
          ballCondExpect_congr_of_le G s β (by omega : R + 1 ≤ R + 1 + j + 1) z Φ hU]
      have hχ0 : χ 0 U₁ = χ 0 U₂ := by
        have h := hχ_ext 0 (Nat.zero_lt_succ n) U₁ U₂
        simp only [Nat.add_zero] at h
        exact h hU
      dsimp only [G_mid, G_rest]
      rw [hout, hptail, hstail, hχ0]
    have hsplit : ∀ U : Link4D (cube4 M) → G,
        G_out U * (∏ i ∈ Finset.range (n + 1), χ i U) *
          Real.exp (∑ i ∈ Finset.range (n + 1), w i *
            (ballCondExpect G s β M (R + i) z Φ U -
              ballCondExpect G s β M (R + i + 1) z Φ U)) =
        G_mid U * Real.exp (w 0 * d0 U) := by
      intro U
      rw [Finset.prod_range_succ', Finset.sum_range_succ']
      have heq_s : (∑ k ∈ Finset.range n, w (k + 1) *
          (ballCondExpect G s β M (R + (k + 1)) z Φ U -
            ballCondExpect G s β M (R + (k + 1) + 1) z Φ U)) = S_tail U := by
        dsimp only [S_tail]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have e1 : R + (k + 1) = R + 1 + k := by omega
        rw [e1]
      rw [heq_s, add_comm, Real.exp_add]
      dsimp only [G_mid, G_rest, P_tail, d0]
      simp only [Nat.add_zero]
      ring
    have hexp0_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (w 0 * d0 U)) :=
      Real.continuous_exp.comp (continuous_const.mul hd0_cont)
    have htower := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R + 1) z
      hG_mid_cont hexp0_cont hG_mid_ext
    have hpt_cond : ∀ U : Link4D (cube4 M) → G,
        G_mid U * ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U ≤
          Real.exp (φ 0) * G_rest U := by
      intro U
      have hc0 := hcond 0 (Nat.zero_lt_succ n) U
      simp only [Nat.add_zero] at hc0
      have hχ0_le1 := hχ_le1 0 (Nat.zero_lt_succ n) U
      have h1 : G_rest U * (χ 0 U *
          ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U) ≤
          G_rest U * (χ 0 U * Real.exp (φ 0)) :=
        mul_le_mul_of_nonneg_left hc0 (hG_rest_nn U)
      have h2 : G_rest U * (χ 0 U * Real.exp (φ 0)) ≤ G_rest U * (1 * Real.exp (φ 0)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hχ0_le1 (Real.exp_pos _).le) (hG_rest_nn U)
      dsimp only [G_mid]
      linarith
    have hcond_cont : Continuous
        (fun U : Link4D (cube4 M) → G ↦
          G_mid U * ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U) :=
      hG_mid_cont.mul ((continuous_ballCondExpect G hs β M (R + 1) z hexp0_cont).2)
    have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
      (F' := fun U ↦ Real.exp (φ 0) * G_rest U)
      hcond_cont (continuous_const.mul hG_rest_cont) hpt_cond
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
      (Real.exp (φ 0)) G_rest] at hmono
    have hG_ext' : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1 + n) z e → U₁ e = U₂ e) →
          G_out U₁ = G_out U₂ := by
      have heq_rn : R + 1 + n = R + (n + 1) := by omega
      rw [heq_rn]
      exact hG_ext
    have hχ_ext' : ∀ j < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1 + j + 1) z e → U₁ e = U₂ e) →
          χ (j + 1) U₁ = χ (j + 1) U₂ := by
      intro j hj U₁ U₂ hU
      have e1 : R + (j + 1) + 1 = R + 1 + j + 1 := by omega
      exact hχ_ext (j + 1) (Nat.succ_lt_succ hj) U₁ U₂ (fun e he ↦ hU e (by rwa [← e1]))
    have hcond' : ∀ j : ℕ, j < n → ∀ W : Link4D (cube4 M) → G,
        χ (j + 1) W * ballCondExpect G s β M (R + 1 + j + 1) z
          (fun U ↦ Real.exp (w (j + 1) *
            (ballCondExpect G s β M (R + 1 + j) z Φ U -
              ballCondExpect G s β M (R + 1 + j + 1) z Φ U))) W ≤
          χ (j + 1) W * Real.exp (φ (j + 1)) := by
      intro j hj W
      have h := hcond (j + 1) (Nat.succ_lt_succ hj) W
      have e1 : R + (j + 1) = R + 1 + j := by omega
      rwa [e1] at h
    have hIH := ih (fun j ↦ w (j + 1)) (fun j ↦ φ (j + 1)) (fun j ↦ χ (j + 1)) (R + 1)
      hG_cont hG_nn hG_ext'
      (fun j hj ↦ hχ_cont (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ hχ_nn (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ hχ_le1 (j + 1) (Nat.succ_lt_succ hj))
      hχ_ext' hcond'
    calc ymExpect4D G s β (cube4 M)
          (fun U ↦ G_out U * (∏ i ∈ Finset.range (n + 1), χ i U) *
            Real.exp (∑ i ∈ Finset.range (n + 1), w i *
              (ballCondExpect G s β M (R + i) z Φ U -
                ballCondExpect G s β M (R + i + 1) z Φ U)))
        = ymExpect4D G s β (cube4 M) (fun U ↦ G_mid U * Real.exp (w 0 * d0 U)) := by
          congr 1; funext U; exact hsplit U
      _ = ymExpect4D G s β (cube4 M)
          (fun U ↦ G_mid U *
            ballCondExpect G s β M (R + 1) z (fun V ↦ Real.exp (w 0 * d0 V)) U) := htower
      _ ≤ Real.exp (φ 0) * ymExpect4D G s β (cube4 M) G_rest := hmono
      _ ≤ Real.exp (φ 0) *
          (ymExpect4D G s β (cube4 M) G_out * Real.exp (∑ j ∈ Finset.range n, φ (j + 1))) :=
        mul_le_mul_of_nonneg_left hIH (Real.exp_pos _).le
      _ = ymExpect4D G s β (cube4 M) G_out *
          Real.exp (∑ i ∈ Finset.range (n + 1), φ i) := by
        rw [Finset.sum_range_succ', add_comm (∑ j ∈ Finset.range n, φ (j + 1)) (φ 0),
          Real.exp_add]
        ring

/-- **`RM6` (`ymExpect4D_exp_abs_annulusCondCentred_le_of_cutoff_shells`).** Foil-proof all-shell
    MGF bound for `plaqCubeCellField s` (`|s u| ≤ s 1`, `0 < s 1`, `1 ≤ R`, `M ≤ R + R + n`,
    `0 ≤ a`): combines exterior-cutoff Bernstein/sub-exponential shell cumulants `φ_pos, φ_neg`
    with the exterior rare-event tail `exp (2 * a) * ∑ ymExpect4D (1 - χ k)`. -/
theorem ymExpect4D_exp_abs_annulusCondCentred_le_of_cutoff_shells
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (β : ℝ) {M R n : ℕ} [NeZero M] (hR : 1 ≤ R) (hcov : M ≤ R + R + n)
    (φ_pos φ_neg : ℕ → ℝ) (χ : ℕ → (Link4D (cube4 M) → G) → ℝ)
    {a : ℝ} (ha : 0 ≤ a)
    (hχ_cont : ∀ k < R + n, Continuous (χ k))
    (hχ_nn : ∀ k < R + n, ∀ U, 0 ≤ χ k U)
    (hχ_le1 : ∀ k < R + n, ∀ U, χ k U ≤ 1)
    (hχ_ext : ∀ k < R + n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + k + 1) 0 e → U₁ e = U₂ e) →
        χ k U₁ = χ k U₂)
    (hcond_pos : ∀ k < R + n, ∀ W : Link4D (cube4 M) → G,
      χ k W * ballCondExpect G s β M (R + k + 1) 0
        (fun U ↦ Real.exp ((a * annShellWeight R k) *
          (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
            ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U))) W ≤
        χ k W * Real.exp (φ_pos k))
    (hcond_neg : ∀ k < R + n, ∀ W : Link4D (cube4 M) → G,
      χ k W * ballCondExpect G s β M (R + k + 1) 0
        (fun U ↦ Real.exp ((-(a * annShellWeight R k)) *
          (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
            ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U))) W ≤
        χ k W * Real.exp (φ_neg k)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)) ≤
      Real.exp (∑ k ∈ Finset.range (R + n), φ_pos k) +
        Real.exp (∑ k ∈ Finset.range (R + n), φ_neg k) +
        Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n),
          ymExpect4D G s β (cube4 M) (fun U ↦ 1 - χ k U) := by
  have hψ : ∀ z : Site4D (cube4 M), Continuous (plaqCubeCellField s z) :=
    fun z ↦ continuous_plaqCubeCellField hs z
  have hann_cont : Continuous (annulusCondCentred G s β M R (plaqCubeCellField s) 0) :=
    continuous_annulusCondCentred G hs β hψ 0
  have hX2 : ∀ U : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ≤ 2 := fun U ↦
    (abs_annulusCondCentred_le_collar_osc_and_two G hs β M R 0 0 (plaqCubeCellField s) hψ
      (fun x v W ↦ plaqCubeCellField_shift s x v W) U).2.2.2 habs hs1
  have hpos_cut : ymExpect4D G s β (cube4 M)
      (fun U ↦ (∏ k ∈ Finset.range (R + n), χ k U) *
        Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) ≤
      Real.exp (∑ k ∈ Finset.range (R + n), φ_pos k) := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        (∏ k ∈ Finset.range (R + n), χ k U) *
          Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) =
        fun U ↦ 1 * (∏ k ∈ Finset.range (R + n), χ k U) *
          Real.exp (∑ k ∈ Finset.range (R + n), (a * annShellWeight R k) *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U)) := by
      funext U
      rw [one_mul, annulusCondCentred_eq_all_shells G hs β hR hcov (hψ 0) U, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    have h := ymExpect4D_exp_cutoff_shell_increments_le G hs β 0 (hψ 0)
      (fun k ↦ a * annShellWeight R k) φ_pos χ R (R + n)
      (G_out := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
      hχ_cont hχ_nn hχ_le1 hχ_ext hcond_pos
    simpa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1] using h
  have hneg_cut : ymExpect4D G s β (cube4 M)
      (fun U ↦ (∏ k ∈ Finset.range (R + n), χ k U) *
        Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) ≤
      Real.exp (∑ k ∈ Finset.range (R + n), φ_neg k) := by
    have hfun : (fun U : Link4D (cube4 M) → G ↦
        (∏ k ∈ Finset.range (R + n), χ k U) *
          Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) =
        fun U ↦ 1 * (∏ k ∈ Finset.range (R + n), χ k U) *
          Real.exp (∑ k ∈ Finset.range (R + n), (-(a * annShellWeight R k)) *
            (ballCondExpect G s β M (R + k) 0 (plaqCubeCellField s 0) U -
              ballCondExpect G s β M (R + k + 1) 0 (plaqCubeCellField s 0) U)) := by
      funext U
      rw [one_mul, annulusCondCentred_eq_all_shells G hs β hR hcov (hψ 0) U, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    have h := ymExpect4D_exp_cutoff_shell_increments_le G hs β 0 (hψ 0)
      (fun k ↦ -(a * annShellWeight R k)) φ_neg χ R (R + n)
      (G_out := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
      hχ_cont hχ_nn hχ_le1 hχ_ext hcond_neg
    simpa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1] using h
  let P_all : (Link4D (cube4 M) → G) → ℝ := fun U ↦ ∏ k ∈ Finset.range (R + n), χ k U
  have hP_cont : Continuous P_all :=
    continuous_finsetProd _ fun k hk ↦ hχ_cont k (Finset.mem_range.mp hk)
  have hpt : ∀ U : Link4D (cube4 M) → G,
      Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
          P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) +
          Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n), (1 - χ k U) := by
    intro U
    have hP_nn : 0 ≤ P_all U :=
      Finset.prod_nonneg fun k hk ↦ hχ_nn k (Finset.mem_range.mp hk) U
    have h1_sub : 1 - P_all U ≤ ∑ k ∈ Finset.range (R + n), (1 - χ k U) :=
      one_sub_prod_le_sum_one_sub (fun k ↦ χ k U) (fun k hk ↦ hχ_nn k hk U)
        (fun k hk ↦ hχ_le1 k hk U)
    have h1P_nn : 0 ≤ 1 - P_all U := by
      have hle1 : P_all U ≤ 1 := Finset.prod_le_one₀
        (fun k hk ↦ hχ_nn k (Finset.mem_range.mp hk) U)
        (fun k hk ↦ hχ_le1 k (Finset.mem_range.mp hk) U)
      linarith
    have hexp_2a : Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        Real.exp (2 * a) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (hX2 U) ha
      linarith
    have habs_split : Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
          Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) := by
      rcases le_total 0 (annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        linarith [Real.exp_pos (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))]
      · rw [abs_of_nonpos hnp]
        have heq : a * -annulusCondCentred G s β M R (plaqCubeCellField s) 0 U =
            -(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) := by ring
        rw [heq]
        linarith [Real.exp_pos (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)]
    have hsplit1 : Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) =
        P_all U * Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) +
          (1 - P_all U) *
            Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) := by ring
    have hp1 := mul_le_mul_of_nonneg_left habs_split hP_nn
    have hp2 : (1 - P_all U) *
        Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ≤
        Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n), (1 - χ k U) := by
      calc (1 - P_all U) *
            Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)
          ≤ (1 - P_all U) * Real.exp (2 * a) := mul_le_mul_of_nonneg_left hexp_2a h1P_nn
        _ = Real.exp (2 * a) * (1 - P_all U) := mul_comm _ _
        _ ≤ Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n), (1 - χ k U) :=
          mul_le_mul_of_nonneg_left h1_sub (Real.exp_pos _).le
    linarith
  have hcL : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hann_cont.abs)
  have hc1 : Continuous (fun U : Link4D (cube4 M) → G ↦
      P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U)) :=
    hP_cont.mul (Real.continuous_exp.comp (continuous_const.mul hann_cont))
  have hc2 : Continuous (fun U : Link4D (cube4 M) → G ↦
      P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) :=
    hP_cont.mul (Real.continuous_exp.comp (continuous_const.mul hann_cont).neg)
  have hc3_sum : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ k ∈ Finset.range (R + n), (1 - χ k U)) :=
    continuous_finsetSum _ fun k hk ↦ continuous_const.sub (hχ_cont k (Finset.mem_range.mp hk))
  have hc3 : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n), (1 - χ k U)) :=
    continuous_const.mul hc3_sum
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    (F' := fun U ↦
      (P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
        P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) +
      Real.exp (2 * a) * ∑ k ∈ Finset.range (R + n), (1 - χ k U))
    hcL ((hc1.add hc2).add hc3) fun U ↦ by
      linarith [hpt U]
  have h12_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      P_all U * Real.exp (a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) +
        P_all U * Real.exp (-(a * annulusCondCentred G s β M R (plaqCubeCellField s) 0 U))) :=
    hc1.add hc2
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) h12_cont hc3,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hc1 hc2,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (Real.exp (2 * a)),
    Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) (Finset.range (R + n))
      (fun (k : ℕ) (U : Link4D (cube4 M) → G) ↦ 1 - χ k U)
      (fun k hk ↦ continuous_const.sub (hχ_cont k (Finset.mem_range.mp hk)))] at hmono
  linarith

/-! ## Section 6 (`RM7`). Riccati Exterior-Potential Reverse-Martingale Peel-Off -/

/-- **`RM7` (`ymExpect4D_exp_riccati_cutoff_shells_le`).**
    Riccati quadratic/potential reverse-martingale peel-off across `n` shells `[R, R + n)`:
    for continuous potentials `V i` (`i ≤ n`, where `V (i + 1)` reads only outside
    `ballLinkPred M (R + i + 1) z`) and continuous `[0, 1]` exterior cutoffs `χ i` outside
    `ballLinkPred M (R + i + 1) z`, if at each shell `i < n`,
    `χ i W * ballCondExpect (R + i + 1) (exp (w i * d (R + i) + V i)) W ≤
      χ i W * exp (φ i + V (i + 1) W)`,
    then all intermediate potentials `V 1, …, V (n - 1)` telescope identically:
    `ymExpect4D (G_out * (∏ i < n, χ i) * exp (V 0 + ∑ i < n, w i * d (R + i))) ≤
      ymExpect4D (G_out * exp (V n)) * exp (∑ i < n, φ i)`. -/
theorem ymExpect4D_exp_riccati_cutoff_shells_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (w φ : ℕ → ℝ) (χ V : ℕ → (Link4D (cube4 M) → G) → ℝ) (R n : ℕ)
    {G_out : (Link4D (cube4 M) → G) → ℝ} (hG_cont : Continuous G_out)
    (hG_nn : ∀ U, 0 ≤ G_out U)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + n) z e → U₁ e = U₂ e) →
        G_out U₁ = G_out U₂)
    (hV_cont : ∀ i ≤ n, Continuous (V i))
    (hV_ext : ∀ i < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + i + 1) z e → U₁ e = U₂ e) →
        V (i + 1) U₁ = V (i + 1) U₂)
    (hχ_cont : ∀ i < n, Continuous (χ i))
    (hχ_nn : ∀ i < n, ∀ U, 0 ≤ χ i U)
    (hχ_le1 : ∀ i < n, ∀ U, χ i U ≤ 1)
    (hχ_ext : ∀ i < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + i + 1) z e → U₁ e = U₂ e) →
        χ i U₁ = χ i U₂)
    (hcond : ∀ i < n, ∀ W : Link4D (cube4 M) → G,
      χ i W * ballCondExpect G s β M (R + i + 1) z
        (fun U ↦ Real.exp (w i * (ballCondExpect G s β M (R + i) z Φ U -
          ballCondExpect G s β M (R + i + 1) z Φ U) + V i U)) W ≤
        χ i W * Real.exp (φ i + V (i + 1) W)) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ G_out U * (∏ i ∈ Finset.range n, χ i U) *
        Real.exp (V 0 U + ∑ i ∈ Finset.range n, w i *
          (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + i + 1) z Φ U))) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ G_out U * Real.exp (V n U)) *
        Real.exp (∑ i ∈ Finset.range n, φ i) := by
  induction n generalizing R w φ χ V G_out with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, mul_one, add_zero,
      Real.exp_zero]
    exact le_rfl
  | succ n ih =>
    let d0 : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ballCondExpect G s β M R z Φ U - ballCondExpect G s β M (R + 1) z Φ U
    let P_tail : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ∏ j ∈ Finset.range n, χ (j + 1) U
    let S_tail : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ ∑ j ∈ Finset.range n, w (j + 1) *
        (ballCondExpect G s β M (R + 1 + j) z Φ U -
          ballCondExpect G s β M (R + 1 + j + 1) z Φ U)
    let G_rest : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ G_out U * P_tail U * Real.exp (S_tail U)
    let G_mid : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ G_rest U * χ 0 U
    have hcont_r : ∀ r : ℕ, Continuous (ballCondExpect G s β M r z Φ) :=
      fun r ↦ (continuous_ballCondExpect G hs β M r z hΦ).2
    have hd0_cont : Continuous d0 := (hcont_r R).sub (hcont_r (R + 1))
    have hP_cont : Continuous P_tail :=
      continuous_finsetProd _ fun j hj ↦
        hχ_cont (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
    have hS_cont : Continuous S_tail :=
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((hcont_r (R + 1 + j)).sub (hcont_r (R + 1 + j + 1)))
    have hG_rest_cont : Continuous G_rest :=
      (hG_cont.mul hP_cont).mul (Real.continuous_exp.comp hS_cont)
    have hG_mid_cont : Continuous G_mid := hG_rest_cont.mul (hχ_cont 0 (Nat.zero_lt_succ n))
    have hG_rest_nn : ∀ U, 0 ≤ G_rest U := fun U ↦
      mul_nonneg (mul_nonneg (hG_nn U)
        (Finset.prod_nonneg fun j hj ↦
          hχ_nn (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)) U))
        (Real.exp_pos _).le
    have hG_mid_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1) z e → U₁ e = U₂ e) →
          G_mid U₁ = G_mid U₂ := by
      intro U₁ U₂ hU
      have hG_eq : G_out U₁ = G_out U₂ := hG_ext U₁ U₂ fun e he ↦
        hU e fun h1 ↦ he (ballLinkPred_mono (by omega : R + 1 ≤ R + (n + 1)) z h1)
      have hP_eq : P_tail U₁ = P_tail U₂ := Finset.prod_congr rfl fun j hj ↦
        hχ_ext (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)) U₁ U₂ fun e he ↦
          hU e fun h1 ↦ he (ballLinkPred_mono (by omega : R + 1 ≤ R + (j + 1) + 1) z h1)
      have hS_eq : S_tail U₁ = S_tail U₂ := Finset.sum_congr rfl fun j _ ↦ by
        have e1 : ballCondExpect G s β M (R + 1 + j) z Φ U₁ =
            ballCondExpect G s β M (R + 1 + j) z Φ U₂ :=
          ballCondExpect_congr_exterior G s β z Φ fun e he ↦
            hU e fun h1 ↦ he (ballLinkPred_mono (by omega : R + 1 ≤ R + 1 + j) z h1)
        have e2 : ballCondExpect G s β M (R + 1 + j + 1) z Φ U₁ =
            ballCondExpect G s β M (R + 1 + j + 1) z Φ U₂ :=
          ballCondExpect_congr_exterior G s β z Φ fun e he ↦
            hU e fun h1 ↦ he (ballLinkPred_mono (by omega : R + 1 ≤ R + 1 + j + 1) z h1)
        rw [e1, e2]
      have hχ0_eq : χ 0 U₁ = χ 0 U₂ := by
        have h := hχ_ext 0 (Nat.zero_lt_succ n) U₁ U₂
        simpa only [Nat.add_zero] using h hU
      dsimp only [G_mid, G_rest]
      rw [hG_eq, hP_eq, hS_eq, hχ0_eq]
    have hsplit : ∀ U : Link4D (cube4 M) → G,
        G_out U * (∏ i ∈ Finset.range (n + 1), χ i U) *
          Real.exp (V 0 U + ∑ i ∈ Finset.range (n + 1), w i *
            (ballCondExpect G s β M (R + i) z Φ U -
              ballCondExpect G s β M (R + i + 1) z Φ U)) =
          G_mid U * Real.exp (w 0 * d0 U + V 0 U) := by
      intro U
      rw [Finset.prod_range_succ', Finset.sum_range_succ']
      have hS_congr : (∑ k ∈ Finset.range n, w (k + 1) *
          (ballCondExpect G s β M (R + (k + 1)) z Φ U -
            ballCondExpect G s β M (R + (k + 1) + 1) z Φ U)) = S_tail U :=
        Finset.sum_congr rfl fun k _ ↦ by
          have e1 : R + (k + 1) = R + 1 + k := by omega
          rw [e1]
      have hd_congr : w 0 * (ballCondExpect G s β M (R + 0) z Φ U -
          ballCondExpect G s β M (R + 0 + 1) z Φ U) = w 0 * d0 U := by
        simp only [Nat.add_zero]; rfl
      rw [hS_congr, hd_congr]
      have hexp_split : Real.exp (V 0 U + (S_tail U + w 0 * d0 U)) =
          Real.exp (S_tail U) * Real.exp (w 0 * d0 U + V 0 U) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      dsimp only [G_mid, G_rest, P_tail]
      ring
    have hexp0_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
        Real.exp (w 0 * d0 U + V 0 U)) :=
      Real.continuous_exp.comp ((continuous_const.mul hd0_cont).add (hV_cont 0 (Nat.zero_le _)))
    have htower := ymExpect4D_mul_ballCondExpect_eq G hs β (r := R + 1) z
      hG_mid_cont hexp0_cont hG_mid_ext
    have hpt_cond : ∀ U : Link4D (cube4 M) → G,
        G_mid U * ballCondExpect G s β M (R + 1) z
          (fun U' ↦ Real.exp (w 0 * d0 U' + V 0 U')) U ≤
          Real.exp (φ 0) *
            (G_out U * P_tail U * Real.exp (V 1 U + S_tail U)) := by
      intro U
      have hc0 := hcond 0 (Nat.zero_lt_succ n) U
      simp only [Nat.add_zero] at hc0
      have hχ0_le1 : χ 0 U ≤ 1 := hχ_le1 0 (Nat.zero_lt_succ n) U
      have h1 : G_rest U * (χ 0 U * ballCondExpect G s β M (R + 1) z
          (fun U' ↦ Real.exp (w 0 * d0 U' + V 0 U')) U) ≤
          G_rest U * (χ 0 U * Real.exp (φ 0 + V 1 U)) :=
        mul_le_mul_of_nonneg_left hc0 (hG_rest_nn U)
      have h2 : G_rest U * (χ 0 U * Real.exp (φ 0 + V 1 U)) ≤
          G_rest U * (1 * Real.exp (φ 0 + V 1 U)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hχ0_le1 (Real.exp_pos _).le) (hG_rest_nn U)
      have h3 : G_rest U * (1 * Real.exp (φ 0 + V 1 U)) =
          Real.exp (φ 0) * (G_out U * P_tail U * Real.exp (V 1 U + S_tail U)) := by
        dsimp only [G_rest]
        rw [one_mul, Real.exp_add, Real.exp_add]
        ring
      have h0 : G_mid U * ballCondExpect G s β M (R + 1) z
          (fun U' ↦ Real.exp (w 0 * d0 U' + V 0 U')) U =
          G_rest U * (χ 0 U * ballCondExpect G s β M (R + 1) z
            (fun U' ↦ Real.exp (w 0 * d0 U' + V 0 U')) U) := by
        dsimp only [G_mid]; ring
      linarith
    have hcond_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
        G_mid U * ballCondExpect G s β M (R + 1) z
          (fun U' ↦ Real.exp (w 0 * d0 U' + V 0 U')) U) :=
      hG_mid_cont.mul ((continuous_ballCondExpect G hs β M (R + 1) z hexp0_cont).2)
    have hrhs_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
        G_out U * P_tail U * Real.exp (V 1 U + S_tail U)) :=
      (hG_cont.mul hP_cont).mul
        (Real.continuous_exp.comp ((hV_cont 1 (Nat.succ_le_succ (Nat.zero_le n))).add hS_cont))
    have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
      (F' := fun U ↦ Real.exp (φ 0) * (G_out U * P_tail U * Real.exp (V 1 U + S_tail U)))
      hcond_cont (continuous_const.mul hrhs_cont) hpt_cond
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
      (Real.exp (φ 0))] at hmono
    have hG_ext' : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1 + n) z e → U₁ e = U₂ e) →
          G_out U₁ = G_out U₂ := by
      have heq_rn : R + 1 + n = R + (n + 1) := by omega
      rw [heq_rn]; exact hG_ext
    have hV_ext' : ∀ j < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1 + j + 1) z e → U₁ e = U₂ e) →
          V (j + 1 + 1) U₁ = V (j + 1 + 1) U₂ := by
      intro j hj U₁ U₂
      have h := hV_ext (j + 1) (Nat.succ_lt_succ hj) U₁ U₂
      have e1 : R + (j + 1) = R + 1 + j := by omega
      rwa [e1] at h
    have hχ_ext' : ∀ j < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (R + 1 + j + 1) z e → U₁ e = U₂ e) →
          χ (j + 1) U₁ = χ (j + 1) U₂ := by
      intro j hj U₁ U₂
      have h := hχ_ext (j + 1) (Nat.succ_lt_succ hj) U₁ U₂
      have e1 : R + (j + 1) = R + 1 + j := by omega
      rwa [e1] at h
    have hcond' : ∀ j < n, ∀ W : Link4D (cube4 M) → G,
        χ (j + 1) W * ballCondExpect G s β M (R + 1 + j + 1) z
          (fun U ↦ Real.exp (w (j + 1) *
            (ballCondExpect G s β M (R + 1 + j) z Φ U -
              ballCondExpect G s β M (R + 1 + j + 1) z Φ U) + V (j + 1) U)) W ≤
          χ (j + 1) W * Real.exp (φ (j + 1) + V (j + 1 + 1) W) := by
      intro j hj W
      have h := hcond (j + 1) (Nat.succ_lt_succ hj) W
      have e1 : R + (j + 1) = R + 1 + j := by omega
      rwa [e1] at h
    have hIH := ih (fun j ↦ w (j + 1)) (fun j ↦ φ (j + 1)) (fun j ↦ χ (j + 1))
      (fun j ↦ V (j + 1)) (R + 1) hG_cont hG_nn hG_ext'
      (fun j hj ↦ hV_cont (j + 1) (Nat.succ_le_succ hj)) hV_ext'
      (fun j hj ↦ hχ_cont (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ hχ_nn (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ hχ_le1 (j + 1) (Nat.succ_lt_succ hj))
      hχ_ext' hcond'
    have hlhs : ymExpect4D G s β (cube4 M)
        (fun U ↦ G_out U * (∏ i ∈ Finset.range (n + 1), χ i U) *
          Real.exp (V 0 U + ∑ i ∈ Finset.range (n + 1), w i *
            (ballCondExpect G s β M (R + i) z Φ U -
              ballCondExpect G s β M (R + i + 1) z Φ U))) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ G_mid U * Real.exp (w 0 * d0 U + V 0 U)) := by
      congr 1; funext U; exact hsplit U
    rw [hlhs, htower]
    have hexp_sum : Real.exp (∑ i ∈ Finset.range (n + 1), φ i) =
        Real.exp (φ 0) * Real.exp (∑ j ∈ Finset.range n, φ (j + 1)) := by
      rw [Finset.sum_range_succ', Real.exp_add, mul_comm]
    rw [hexp_sum]
    have hmul_IH := mul_le_mul_of_nonneg_left hIH (Real.exp_pos (φ 0)).le
    exact hmono.trans (hmul_IH.trans_eq (by ring))

end

end Aperanton.ReverseMartingaleShellMGF4D
