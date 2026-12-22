/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MarkedWilsonSecondMomentsBeyondTheFourthRootScale4D

/-!
# Higher moments of the marked Wilson annulus beyond the fourth root

Keep the sparse restriction, the ball denominators and the mean on
that restriction. For any positive integer q and any integer p at
least two, the p-th marked moment of R⁴ times the absolute conditional
mean is at most (B q p)^p in the range

    R^(20 p q) ≤ β^(5 p q + q - 1).

The statement concerns the part of the window above the reference
crossover, and holds simultaneously for all orders in this range.
The mark may be any measurable event. The constant B is independent
of the order, the coupling, the radius, the torus and the mark.

Use the second moment at the largest scale t with t^40 ≤ β together
with the exponential moment at rate β. Split the scalar inequality
at exp(x/2) = t^8 before integrating on the original event.
-/

namespace Aperanton.HigherMarkedWilsonOrdersBeyondTheFourthRootOfTheCoupling4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos box)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.NormalizedSparseWilsonAnnulus4D
  (restrictMean retained retained_bound measurable_retained)
open Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D (restrictedMoment full_change)
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D (su2_annulus)
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
  (markedDensity marked_integral marked_integrable)
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D (marked_product_integrable)
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D (marked_power_scale)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (prob_nn raw raw_nonneg raw_anti halfSide half_side linear_cap cont four sparse_tail unit_bound)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (prob targetSet target_open target_mass cubeSource cube_continuous cube_bounded
    marked_second signal_factor schedule_lower)
open Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
  (uniformConstant uniformConstant_pos)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (all_radii)
open Aperanton.MarkedWilsonSecondMomentsBeyondTheFourthRootScale4D (event_bound)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section
variable {M m R t p q : ℕ} [NeZero M] {β ε : ℝ}
local notation "Ω" => (Link4D (cube4 M) → SU2Group)
variable {S D : Set (Link4D (cube4 M) → SU2Group)}

/-! ## Scalar interpolation with a moving order -/

theorem exp_power {x : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {k : ℕ} (hk : k ≤ p) :
    x^k ≤ (2 * (q:ℝ) * p)^p * Real.exp (x / (2*q)) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr : (1 : ℝ) ≤ 2 * q := by linarith only [hq₁]
  let z := x / (2 * (q:ℝ))
  have hz : 0 ≤ z := by unfold z; positivity
  have hf : (k.factorial : ℝ) ≤ (p:ℝ)^k := by
    exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k)
  have he := (div_le_iff₀' (show 0 < (k.factorial : ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp z hz k)
  have h := he.trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  calc
    x^k = (2 * (q:ℝ))^k * z^k := by
      rw [←mul_pow,show 2 * (q:ℝ) * z = x by unfold z; field_simp]
    _ ≤ (2 * (q:ℝ))^k * ((p:ℝ)^k * Real.exp z) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc,←mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hr hp₁) hk) (Real.exp_pos _).le

theorem weighted_power {x L T : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ L) (ht : 1 ≤ T)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (h : L ^ q ≤ T ^ (q - 1)) :
    L * x ^ p ≤ (2 * (q:ℝ) * p)^p * (T * x^2 + Real.exp x) := by
  have ht' := zero_le_one.trans ht
  have hp' : 1 ≤ p := by omega
  let z := Real.exp (x / (2 * q))
  have hz : z ^ q = Real.exp (x/2) := by
    unfold z
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp
  have hz' : 1 ≤ z := Real.one_le_exp_iff.mpr (by positivity)
  let A := (2 * (q:ℝ) * p)^p
  have ha : 0 ≤ A := by unfold A; positivity
  rcases le_total (Real.exp (x/2)) T with h₁|h₁
  · have hlz : L * z ≤ T := by
      apply le_of_pow_le_pow_left₀ (by omega : q ≠ 0) ht'
      rw [mul_pow,hz]
      exact (mul_le_mul h h₁ (Real.exp_pos _).le (by positivity)).trans_eq (by
        rw [←pow_succ,Nat.sub_add_cancel hq])
    calc
      L * x^p = L * (x^(p-2) * x^2) := by rw [←pow_add,Nat.sub_add_cancel hp]
      _ ≤ L * (A * z * x^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (exp_power hx hp' hq (Nat.sub_le p 2)) (sq_nonneg _)) hl
      _ = A * (L * z * x^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hlz (sq_nonneg x)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)) ha
  have hlt : L ≤ T := by
    apply le_of_pow_le_pow_left₀ (by omega : q ≠ 0) ht'
    exact h.trans (pow_le_pow_right₀ ht (Nat.sub_le _ _))
  have hzz : z ≤ Real.exp (x/2) := (le_self_pow₀ hz' (by omega : q ≠ 0)).trans_eq hz
  calc
    L * x^p ≤ L * (A * z) :=
      mul_le_mul_of_nonneg_left (exp_power hx hp' hq le_rfl) hl
    _ = A * (L * z) := by ring
    _ ≤ A * (Real.exp (x/2) * Real.exp (x/2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hlt.trans h₁) hzz (zero_le_one.trans hz') (Real.exp_pos _).le) ha
    _ ≤ _ := by
      rw [←Real.exp_add,add_halves]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) ha

theorem choose_scale (hb : 1 ≤ β) :
    ∃ t : ℕ, 1 ≤ t ∧ (t:ℝ)^40 ≤ β ∧ β ≤ (2 * (t : ℝ)) ^ 40 := by
  obtain ⟨n,hn⟩ := exists_nat_gt β
  have h : ∃ m : ℕ, β < (m:ℝ)^40 := ⟨n,hn.trans_le
    (le_self_pow₀ (hb.trans hn.le) (by decide : 40 ≠ 0))⟩
  have hm := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hm
    norm_num at hm
    linarith only [hm,hb]
  | succ t =>
    rw [he] at hm
    have ht : 1 ≤ t := by
      by_contra! h'
      rw [show t = 0 by omega] at hm
      norm_num at hm
      linarith only [hm,hb]
    exact ⟨t,ht,le_of_not_gt (Nat.find_min h (show t < Nat.find h by omega)),
      hm.le.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast
        (show t+1 ≤ 2*t by omega)) _)⟩

def gain (R p : ℕ) (β : ℝ) := (((R:ℝ)^4 / β)^p) / 256

theorem gain_bound (hb : 0 < β) (ht : β ≤ (2 * (t : ℝ)) ^ 40)
    (h : (R : ℝ) ^ (20 * p * q) ≤ β ^ (5 * p * q + (q - 1))) :
    gain R p β ^ q ≤ ((t : ℝ) ^ 8) ^ (q - 1) := by
  have h₀ : (((R:ℝ)^4 / β)^p)^(q*5) ≤ β ^ (q - 1) := by
    rw [←pow_mul,div_pow,←pow_mul,div_le_iff₀ (by positivity),←pow_add]
    rwa [show 4*(p*(q*5)) = 20*p*q by ring,show q - 1+p*(q*5) = 5*p*q+(q - 1) by ring]
  have h₁ : β ^ (q - 1) ≤ 256^(q*5) * (((t : ℝ) ^ 8) ^ (q - 1))^5 := by
    refine (pow_le_pow_left₀ hb.le ht (q - 1)).trans ?_
    have hx : (((t : ℝ) ^ 8) ^ (q - 1))^5 = ((t:ℝ)^40) ^ (q - 1) := by
      rw [←pow_mul,←pow_mul,←pow_mul]
      congr 1
      ring
    have hy : (256:ℝ)^(q*5) = (2^40)^q := by rw [mul_comm q 5,pow_mul]; norm_num
    rw [mul_pow,mul_pow,hx,hy]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (Nat.sub_le _ _))
      (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [gain,←pow_mul,div_pow,div_le_iff₀' (by positivity)]
  exact h₀.trans h₁

theorem scaling (hb : 0 < β) (ht : 1 ≤ t) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : gain R p β ^ q ≤ ((t : ℝ) ^ 8) ^ (q - 1)) (y : ℝ) :
    ((R:ℝ)^4 * |y|)^p ≤ 256 * (2 * (q:ℝ) * p)^p *
      ((t : ℝ) ^ 8 * (β * |y|)^2 + Real.exp (β * |y|)) := by
  have hc : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hg : 0 ≤ gain R p β := by unfold gain; positivity
  have H := weighted_power (show 0 ≤ β * |y| by positivity) hg (one_le_pow₀ hc) hp hq h
  rw [mul_assoc 256]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by norm_num))
  apply le_of_eq
  unfold gain
  rw [←mul_assoc,show 256 * ((((R:ℝ)^4 / β)^p) / 256) = ((R:ℝ)^4 / β)^p by ring,←mul_pow]
  field_simp

/-! ## Two integrals on the same restricted Wilson law -/

abbrev Y (β : ℝ) (R : ℕ) (S : Set Ω) :=
  retained chi β R S (plaqCubeCellField chi 0)

theorem exponential (he : M = 2 * m) (hm : 2 ≤ m) (hR : 1 ≤ R) (hb : 0 < β)
    (hS : MeasurableSet S) (hq : prob chi β Sᶜ ≤ Real.exp (-(1024 * β))) :
    restrictedMoment chi β β R S Set.univ (plaqCubeCellField chi 0) ≤
      3 + Real.exp 50 := by
  have h₁ := full_change cont β hR hS MeasurableSet.univ
    (ψ := plaqCubeCellField chi) (continuous_plaqCubeCellField cont) unit_bound hb.le
  dsimp only at h₁
  rw [Set.indicator_univ] at h₁
  have h₂ := su2_annulus he hm hR hb hb.le (by linarith only [hb])
  have h₃ : (2 + 4 * β) * (Real.exp (2*β) * prob chi β Sᶜ) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le) (by positivity)).trans ?_
    rw [←Real.exp_add,show 2 * β + -(1024 * β) = -(1022 * β) by ring,
      Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [hb,Real.add_one_le_exp (1022 * β)]
  have h₅ := (neg_le_neg h₃).trans (abs_le.mp h₁).1
  refine le_trans ?_ (add_le_add (le_refl (2:ℝ)) h₂ |>.trans_eq
    (show 2 + (1 + Real.exp 50) = 3 + Real.exp 50 by ring))
  linarith only [h₅]

theorem quadratic (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t) (htR : t ≤ R)
    (hM : t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β)
    (hS : IsOpen S) (hp : 1 / 2 ≤ prob chi β S) (hq : β ^ 3 * prob chi β Sᶜ ≤ 1) :
    (t:ℝ)^8 * restrictMean (ymExpect4D SU2Group chi β (cube4 M)) S
      (Set.univ.indicator fun U ↦ (β * |Y β R S U|)^2) ≤ 2 * (uniformConstant + 4) := by
  have hR := ht.trans htR
  have h := marked_second cont β hR hS MeasurableSet.univ
    (continuous_plaqCubeCellField cont 0) unit_bound
  rw [marked_power_scale cont,signal_factor cont,←pow_mul] at h
  have h₁ : restrictMean (ymExpect4D SU2Group chi β (cube4 M)) S
      (Set.univ.indicator fun U ↦ |Y β R S U|^2) ≤ raw β S R :=
    le_of_mul_le_mul_left h (by positivity : 0 < (R:ℝ)^8)
  rw [marked_power_scale cont]
  have h₂ := h₁.trans (raw_anti β hS.measurableSet htR)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (sq_nonneg β))
    (by positivity)).trans (event_bound he hm ht hM hb hS hp hq)

def constant := 256 * (2 * (uniformConstant + 4) + (3 + Real.exp 50))

theorem constant_ge : 1 ≤ constant := by
  unfold constant
  linarith only [uniformConstant_pos,Real.exp_pos 50]

theorem domination (hS : MeasurableSet S) (U : Ω) :
    markedDensity chi β S D U ≤ markedDensity chi β S Set.univ U := by
  by_cases h : U ∈ S ∩ D
  · simp only [markedDensity,Set.indicator_of_mem h,Set.inter_univ,
      Set.indicator_of_mem h.1,le_refl]
  have he : markedDensity chi β S D U = 0 := by
    simp only [markedDensity,Set.indicator_of_notMem h,zero_div]
  rw [he]
  exact (marked_integrable cont β hS MeasurableSet.univ).2.1 U

theorem integrate (hb : 0 < β) (hR : 1 ≤ R) (hS : MeasurableSet S)
    (ht : 1 ≤ t) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : gain R p β ^ q ≤ ((t : ℝ) ^ 8) ^ (q - 1))
    (h₂ : (t : ℝ) ^ 8 * restrictMean (ymExpect4D SU2Group chi β (cube4 M)) S
      (Set.univ.indicator fun U ↦ (β * |Y β R S U|) ^ 2) ≤ 2 * (uniformConstant + 4))
    (he : restrictedMoment chi β β R S Set.univ (plaqCubeCellField chi 0) ≤
      3 + Real.exp 50) (hD : MeasurableSet D) :
    restrictMean (ymExpect4D SU2Group chi β (cube4 M)) S (D.indicator
      fun U ↦ ((R:ℝ)^4 * |Y β R S U|)^p) ≤ (constant * 2 * q * p)^p := by
  let w := markedDensity chi β S Set.univ
  let X := fun U ↦ β * |Y β R S U|
  let A := 256 * (2 * (q:ℝ) * p)^p
  let μ := linkHaar4D SU2Group (cube4 M)
  have hy := (continuous_plaqCubeCellField cont (0 : Site4D (cube4 M))).measurable
  have hx : Measurable X := measurable_const.mul (measurable_retained cont β R hS hy).abs
  have h₀ (U) : 0 ≤ X U := by unfold X; positivity
  have hc (U) : X U ≤ 2 * β := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (retained_bound cont β hR hS hy unit_bound U) hb.le
  have hi : Integrable (fun U ↦ w U * (X U)^2) μ :=
    marked_product_integrable cont β hS MeasurableSet.univ (hx.pow_const 2)
      (B := (2*β)^2) (fun U ↦ (abs_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (h₀ U) (hc U) 2))
  have hj : Integrable (fun U ↦ w U * Real.exp (X U)) μ :=
    marked_product_integrable cont β hS MeasurableSet.univ (Real.continuous_exp.measurable.comp hx)
      (B := Real.exp (2*β)) (fun U ↦ (abs_of_pos (Real.exp_pos _)).trans_le
        (Real.exp_le_exp.mpr (hc U)))
  have hw (U) : 0 ≤ w U := (marked_integrable cont β hS MeasurableSet.univ).2.1 U
  have ha : 0 ≤ A := by unfold A; positivity
  rw [←marked_integral cont]
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun U ↦ mul_nonneg ((marked_integrable cont β hS hD).2.1 U)
      (by positivity)) (((hi.const_mul ((t : ℝ) ^ 8)).add hj).const_mul A)
        (Eventually.of_forall fun U ↦ ?_)).trans ?_
  · have h₁ := scaling hb ht hp hq h (Y β R S U)
    refine (mul_le_mul (domination hS U) h₁ (by positivity) (hw U)).trans_eq ?_
    change w U * (A * ((t : ℝ) ^ 8 * X U ^ 2 + Real.exp (X U))) =
      A * ((t : ℝ) ^ 8 * (w U * X U^2) + w U * Real.exp (X U))
    ring
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) hj,integral_const_mul]
  rw [←marked_integral cont] at h₂
  unfold restrictedMoment at he
  rw [←marked_integral cont] at he
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ he) ha).trans ?_
  have hn := le_self_pow₀ constant_ge (show p ≠ 0 by omega)
  rw [show constant * 2 * q * p = constant * (2 * q * p) by ring,mul_pow constant]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  unfold constant A
  exact le_of_eq (by ring)

theorem on_torus (he : M = 2 * m) (hm : 2 ≤ m)
    (hb : 1 ≤ β) (hM : β ≤ M) (hr : β ≤ (R : ℝ) ^ 4)
    (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : (R : ℝ) ^ (20 * p * q) ≤ β ^ (5 * p * q + (q - 1)))
    (hS : IsOpen S) (hs : 1 / 2 ≤ prob chi β S) (hc : β ^ 3 * prob chi β Sᶜ ≤ 1)
    (hd : prob chi β Sᶜ ≤ Real.exp (-(1024 * β))) (hD : MeasurableSet D) :
    restrictMean (ymExpect4D SU2Group chi β (cube4 M)) S (D.indicator
      fun U ↦ ((R:ℝ)^4 * |Y β R S U|)^p) ≤ (constant * 2 * q * p)^p := by
  obtain ⟨t,ht,htb,hbt⟩ := choose_scale hb
  have hh : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu := (pow_le_pow_right₀ hh (by decide : 4 ≤ 40)).trans htb
  have htR : t ≤ R := by
    exact_mod_cast (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
      (Nat.cast_nonneg _) (hu.trans hr))
  have htM : t ^ 4 ≤ M := by exact_mod_cast hu.trans hM
  have hv := zero_lt_one.trans_le hb
  exact integrate hv (ht.trans htR) hS.measurableSet ht hp hq (gain_bound hv hbt h)
    (quadratic he hm ht htR htM htb hS hs hc)
    (exponential he hm (ht.trans htR) hv hS.measurableSet hd) hD

theorem higher_marked (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R:ℝ)^4 →
      ∀ p q : ℕ, 2 ≤ p → 1 ≤ q →
      (R : ℝ) ^ (20 * p * q) ≤ b j ^ (5 * p * q + (q - 1)) →
      ∀ D : Set (Link4D (box M j) → SU2Group), MeasurableSet D →
        let S := targetSet M ε j R
        let X := fun U ↦ (R:ℝ)^4 * |retained F₂.wilsonPlaq (b j) R S (cubeSource M j) U|
        let T := ymExpect4D SU2Group F₂.wilsonPlaq (b j) (box M j)
        restrictMean T S (D.indicator fun U ↦ X U ^ p) ≤ (constant * 2 * q * p)^p := by
  intro b
  obtain ⟨A,_,hcap⟩ := linear_cap hb hu ht
  filter_upwards [all_radii M he,sparse_tail M he,target_mass M he,
    (SparseWilson.grows (slope_pos F₂)).eventually (eventually_ge_atTop 4),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)]
      with j h₁ h₂ h₃ hh hA
  intro R hR p q hp hq h D hD S X T
  have hl : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (schedule_lower hb hu j)
  have hm : b j ≤ ↑(2 * halfSide M j : ℕ) := by
    apply (hcap j).trans
    refine le_trans ?_ (half_side M j)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
  have hg : 4 ≤ b j := hh.trans hl
  have hf : 2 ≤ halfSide M j := by
    have hh' : 4 ≤ 2 * halfSide M j := by exact_mod_cast hg.trans hm
    omega
  have hr : b j ≤ (R:ℝ)^4 := by
    rw [four] at hR
    linarith only [hR,hg]
  exact on_torus (M := 2 * halfSide M j) rfl hf (by linarith only [hg] : 1 ≤ b j)
    hm hr hp hq h (target_open M ε j R) (h₃ _ hl R hR) (h₁ _ hl R).2 (h₂ _ hl R hR) hD

end
end Aperanton.HigherMarkedWilsonOrdersBeyondTheFourthRootOfTheCoupling4D
