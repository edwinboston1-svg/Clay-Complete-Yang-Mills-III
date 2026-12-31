/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.SignedConditionalTraceDerivativesOfTheSU2WilsonMove4D

/-!
# Decay of the full conditional derivative at the Wilson endpoint

At a single resampled link compare the Wilson densities at β and β / 2.
The logarithmic derivative of the SU(2) class integral gives a uniform
factor of four for half the increase in the local energy. Subtracting the
constant trace two before integration leaves the plaquette deficit.
This controls the whole signed sum of the six incident responses.

Under the interacting measure the exponential moment of the union of
the stars pays for all links simultaneously. For any finite set T of
distinct links of an even torus, the second moment of the product of
the conditional derivatives is bounded by
`((7/5) * 2304^2 / sqrt β)^|T|` for all sufficiently large β.
The threshold is independent of the torus, T and the closing fields.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonConditionalResponse
open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (ymExpect4D_sum ymExpect4D_const)
open Aperanton.BondMoveDecimation4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul ymExpect4D_add)
open Filter
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy)
open Aperanton.WilsonTraceDerivative
open Aperanton.CarrierSmallBallRate4D (carrierRateConst)
open private cost cost_cont faces energy_eq energy_cont from
  Aperanton.ProductsOfConditionalTraceResponsesAcrossAnInteractingSU2WilsonCut4D
open private scaleCost discounted chi_ct from
  Aperanton.MeanSquareContractionOfProductsOnArbitrarySetsOfWilsonLinksAtLargeCoupling4D
open private centered_zero from Aperanton.SignedConditionalTraceDerivativesOfTheSU2WilsonMove4D

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {β : ℝ}
local notation "X" => (Link4D N → G)
local notation "E" => ymExpect4D G χ β N

private lemma deficit (x : ℝ) (hx : 0 ≤ x) :
    x * (1 - vm x) ≤ 2 := by
  obtain ⟨hn, _, h, _⟩ := normalised_bounds hx
  have h₁ : vm x ≤ 1 := by nlinarith only [hn, vq_pos x, sq_nonneg (vm x - 1)]
  apply le_of_mul_le_mul_right _ (by linarith [vm_nonneg hx] : 0 < 1 + vm x)
  linarith only [mul_le_mul_of_nonneg_left h hx, vm_eq x, h₁]

private lemma half_J (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (x / 2) * hbJ 2 (x / 2) ≤ 4 * hbJ 2 x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp only [zero_div, Real.exp_zero, one_mul]
    linarith [J_pos 2 0]
  let F (y : ℝ) := y ^ 2 * Real.exp (-y) * hbJ 2 y
  let d (y : ℝ) := y * Real.exp (-y) * hbJ 2 y * (2 - y * (1 - vm y))
  have hd (y : ℝ) : HasDerivAt F (d y) y := by
    have hh := (((hasDerivAt_id' y).pow 2).mul (hasDerivAt_id' y).neg.exp).mul
      (hasDerivAt_J 2 y)
    refine hh.congr_deriv ?_
    rw [hbK2_eq_vm]
    simp only [d, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
    ring
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F d (show x / 2 < x by linarith)
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ hd y)
  have hz' : 0 ≤ z := by linarith [hz.1]
  have hu : 0 ≤ d z := mul_nonneg (mul_nonneg (mul_nonneg hz' (Real.exp_pos _).le)
    (J_pos _ _).le) (sub_nonneg.mpr (deficit z hz'))
  rw [he] at hu
  have hm := (le_div_iff₀ (by linarith : 0 < x - x / 2)).mp hu
  unfold F at hm
  have hi := mul_le_mul_of_nonneg_left hm (Real.exp_pos x).le
  have h₀ := Real.exp_add x (-x)
  have h₂ := Real.exp_add x (-(x / 2))
  rw [add_neg_cancel, Real.exp_zero] at h₀
  rw [show x + -(x / 2) = x / 2 by ring] at h₂
  rw [h₂]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linear_combination 4 * hi - 4 * x ^ 2 * hbJ 2 x * h₀

private lemma half_total (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x * total (x / 2) ≤ 4 * total x := by
  rw [total_eq, total_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h := half_J (2 * x) (by positivity)
  rw [mul_div_cancel_left₀ x (by norm_num : (2 : ℝ) ≠ 0)] at h
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / Real.pi)]

/-- Exponentially tilting half the energy increase of an updated link
costs at most four, with no dependence on its exterior. -/
theorem half_resampling (hN : ∀ i, 2 ≤ N i) (hβ : 0 ≤ β)
    (e : Link4D N) (U : X) (g : G) :
    bond β e U g * Real.exp ((energy β e (Function.update U e g) - energy β e U) / 2)
      ≤ 4 * bond (β / 2) e U g := by
  obtain ⟨r,v,hr,hr',hp⟩ := staple_pole hN U e
  have he (β : ℝ) : bond β e U = shifted (β * r) v := by
    funext g
    have ha (y : G) : Real.exp (β * stapleEnergy χ U e y) = weight (β * r) (v * y) := by
      rw [hp, weight, mul_assoc]
    unfold bond
    rw [cond_eq]
    simp_rw [ha]
    rw [integral_mul_left_eq_self]
    rfl
  let x := β * r
  have hx : 0 ≤ x := mul_nonneg hβ hr
  have hc : x * χ (v * U e) / 2 ≤ x := by
    linarith only [mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (su2_abs_charPlaq_le_two (v * U e))) hx]
  have hd : energy β e (Function.update U e g) = β * (12 - r * χ (v * g)) := by
    rw [energy, Function.update_self, ← hp]
    simp only [stapleEnergy, Function.update_idem]
  rw [hd, energy, hp, he, he, show β / 2 * r = x / 2 by unfold x; ring]
  unfold shifted weight
  rw [div_mul_eq_mul_div, ← Real.exp_add, ← mul_div_assoc,
    show β * r * χ (v * g) + (β * (12 - r * χ (v * g)) -
      β * (12 - r * χ (v * U e))) / 2 =
        x / 2 * χ (v * g) + x * χ (v * U e) / 2 by unfold x; ring,
    Real.exp_add, div_le_div_iff₀ (total_pos _) (total_pos _)]
  have ht := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc)
    (total_pos (x/2)).le).trans (half_total x hx)
  change _ ≤ _ * total x
  linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (x / 2 * χ (v * g))).le]

private lemma second_price {x y z r q k : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : z ≤ y)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hk : 1 ≤ k)
    (hp : r * Real.exp ((y - x) / 2) ≤ 4 * q) (w : ℝ) :
    k * |r * w * z| ≤ (k ^ 4 / 2) * (r * w ^ 2) +
      2 * Real.exp (x / k) * r + 32 * q := by
  have hk₀ : 0 < k := by linarith
  have hz' : z ^ 2 ≤ 2 * x ^ 2 + 16 * Real.exp ((y - x) / 2) := by
    rcases le_total y x with h|h
    · linarith only [pow_le_pow_left₀ hz (hy.trans h) 2, sq_nonneg x,
        Real.exp_pos ((y - x) / 2)]
    · have hu := Real.pow_div_factorial_le_exp ((y - x) / 2) (by linarith) 2
      norm_num at hu
      linarith only [pow_le_pow_left₀ hz hy 2, sq_nonneg (2 * x - y), hu]
  have hx' : x ^ 2 ≤ 2 * k ^ 2 * Real.exp (x / k) := by
    have hu := Real.pow_div_factorial_le_exp (x / k) (by positivity) 2
    norm_num at hu
    rw [div_pow] at hu
    field_simp at hu
    linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hz]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * k ^ 2)
  have hm := mul_le_mul_of_nonneg_left (sq_nonneg (k ^ 3 * |w| - z)) hr
  rw [sub_sq, mul_pow, sq_abs] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left hz' hr, mul_le_mul_of_nonneg_left hx' hr,
    hp, mul_le_mul_of_nonneg_right (show 1 ≤ k ^ 2 by nlinarith) hq]

private lemma resp_price (h : ∀ i, 2 ≤ N i) {k : ℝ} (hk : 1 ≤ k)
    (hb : β = k ^ 4) (e : Link4D N) (U : X) (w : G) :
    response β e U w ≤ Real.exp (energy β e U / k) := by
  have hk₀ : 0 < k := by linarith
  have hβ : 0 < β := by rw [hb]; positivity
  obtain ⟨hr, hx, hd, hd'⟩ := local_estimate h hβ.le e U w
  by_cases hh : energy β e U ≤ 6 * β
  · refine le_trans (b := 1) ?_ (Real.one_le_exp (by positivity))
    apply le_of_mul_le_mul_left _ hβ
    linarith only [hd', mul_le_mul_of_nonneg_right hh hr, hβ]
  · have hh' : k ^ 2 ≤ energy β e U / k := by
      apply (le_div_iff₀ hk₀).mpr
      linarith only [show k ^ 3 ≤ k ^ 4 from pow_le_pow_right₀ hk (by decide : 3 ≤ 4),
        hβ, hb, hh]
    have hu := Real.pow_div_factorial_le_exp (energy β e U / k) (by positivity) 2
    norm_num at hu
    linarith only [hu, hx, hb, pow_le_pow_left₀ (sq_nonneg k) hh' 2]

set_option maxHeartbeats 800000 in
-- The integral comparison expands three densities and the updated plaquette terms together.
theorem impact_price (h : ∀ i, 2 ≤ N i) {k : ℝ} (hk : 1 ≤ k)
    (hb : β = k ^ 4) (e : Link4D N) (U : X) (w : G)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e) :
    k * |impact β e U w p| ≤ 18 * Real.exp (energy β e U / k) := by
  have hk₀ : 0 < k := by linarith
  have hβ : 0 < β := by rw [hb]; positivity
  let f := bond β e U
  let q := bond (β / 2) e U
  let z (g : G) := cost β p (Function.update U e g)
  let c := centered f w
  let t := Real.exp (energy β e U / k)
  have hf : Density f := bond_density β e U
  have hq : Density q := bond_density _ _ _
  have hc : Continuous c := (continuous_chi.comp (continuous_const_mul w)).sub continuous_const
  have hz : Continuous z := (cost_cont _ _).comp (continuous_const.update e continuous_id)
  have hd := (local_estimate h hβ.le e U w).2.2.1
  have h₀ (V : X) (a : Plaquette4D N) : 0 ≤ cost β a V :=
    mul_nonneg hβ.le (sub_nonneg.mpr ((le_abs_self _).trans (su2_abs_charPlaq_le_two _)))
  have hi (g : G) : z g ≤ energy β e (Function.update U e g) := by
    rw [energy_eq h]
    exact Finset.single_le_sum (f := fun a ↦ cost β a (Function.update U e g))
      (fun a _ ↦ h₀ _ a) (mem_filter.mpr ⟨mem_univ p, (mem_linkStaplePlaquettes_iff e p).mp hp⟩)
  have hpt (g : G) : k * |f g * c g * z g| ≤
      (β / 2) * (f g * c g ^ 2) + 2 * t * f g + 32 * q g := by
    have hh := second_price hd (h₀ (Function.update U e g) p) (hi g)
      (hf.nn g) (hq.nn g) hk (half_resampling h hβ.le e U g) (c g)
    rw [← hb] at hh
    exact hh
  have hi₁ : Integrable (fun g ↦ f g * c g ^ 2) μH :=
    integrable_haar (hf.cont.mul (hc.pow 2))
  have hi₂ : Integrable f μH := integrable_haar hf.cont
  have hi₃ : Integrable q μH := integrable_haar hq.cont
  have hi₄ : Integrable (fun g ↦ f g * c g * z g) μH :=
    integrable_haar ((hf.cont.mul hc).mul hz)
  have hs := integral_mono (hi₄.abs.const_mul k)
    (((hi₁.const_mul (β / 2)).add (hi₂.const_mul (2 * t))).add (hi₃.const_mul 32)) hpt
  rw [integral_const_mul, integral_add' ((hi₁.const_mul _).add (hi₂.const_mul _))
    (hi₃.const_mul _), integral_add' (hi₁.const_mul _) (hi₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hf.one, hq.one] at hs
  have he : impact β e U w p = -(∫ g, f g * c g * z g ∂μH) / 2 := by
    have hs' (g : G) : f g * c g * face β p (Function.update U e g) =
        f g * c g * (2 * β) - f g * c g * z g := by unfold z face cost; ring
    rw [impact_eq, drift]
    change (∫ g, f g * c g * face β p (Function.update U e g) ∂μH) / 2 = _
    simp_rw [hs']
    have ib : Integrable (fun g ↦ f g * c g) μH := integrable_haar (hf.cont.mul hc)
    rw [integral_sub (ib.mul_const (2 * β)) hi₄,
      integral_mul_const, show (∫ g, f g * c g ∂μH) = 0 from centered_zero hf w]
    ring
  have hr : β / 2 * (∫ g, f g * c g ^ 2 ∂μH) ≤ t := by
    rw [show β / 2 * (∫ g, f g * c g ^ 2 ∂μH) = response β e U w from
      (response_eq β e U w).symm]
    exact resp_price h hk hb e U w
  have ht : 1 ≤ t := Real.one_le_exp (by positivity)
  rw [he, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hs, hr, ht, mul_le_mul_of_nonneg_left
    (abs_integral_le_integral_abs (μ := μH) (f := fun g ↦ f g * c g * z g)) hk₀.le]

private lemma quarter_price (A : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∃ s : ℝ, A ≤ s ∧ β = (2304 * s) ^ 4 ∧
      Real.exp (-s) * scaleCost β ≤ 1 / 5 := by
  let K := 24 * ((1 + |carrierRateConst 2|) * ((2304 : ℝ) ^ 4) ^ 64) ^ 6
  have ht : Tendsto (fun β : ℝ ↦ Real.sqrt (Real.sqrt β) / 2304) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).atTop_div_const (by norm_num)
  have hu := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * 64 * 6)).comp ht).const_mul K
  filter_upwards [eventually_ge_atTop 0, ht.eventually (eventually_ge_atTop A),
    hu.eventually (gt_mem_nhds (by norm_num : K * 0 < (1 : ℝ) / 5))] with β hb hs hv
  let s := Real.sqrt (Real.sqrt β) / 2304
  have he : β = (2304 * s) ^ 4 := by
    unfold s
    rw [mul_div_cancel₀ _ (by norm_num : (2304 : ℝ) ≠ 0), show 4 = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg β), Real.sq_sqrt hb]
  refine ⟨s, hs, he, ?_⟩
  change K * (s ^ (4 * 64 * 6) * Real.exp (-s)) < 1 / 5 at hv
  refine le_trans (le_of_eq ?_) hv.le
  rw [he]
  unfold scaleCost K
  rw [mul_pow (2304 : ℝ), mul_pow ((2304 : ℝ) ^ 4), ← mul_assoc (1 + |carrierRateConst 2|),
    mul_pow ((1 + |carrierRateConst 2|) * _), pow_mul s, pow_mul s]
  ac_rfl

/-- Sum the charged derivatives over the entire star of the link. -/
def starResponse (β : ℝ) (e : Link4D N) (U : X) (w : G) :=
  ∑ p ∈ linkStaplePlaquettes N e, charge p * impact β e U w p

private lemma star_cont (h : ∀ i, 2 ≤ N i) (β : ℝ) (e : Link4D N)
    {w : X → G} (hw : Continuous w) :
    Continuous (fun U ↦ starResponse β e U (w U)) := by
  apply continuous_finsetSum
  intro p hp
  obtain ⟨v,hv,he⟩ := impact_mixed h e hp
  simp_rw [he]
  exact continuous_const.mul (mixed_cont β e hw hv)

private lemma star_point (h : ∀ i, 2 ≤ N i) {s : ℝ} (hs : 1 ≤ s)
    (hb : β = (2304 * s) ^ 4) (e : Link4D N) (U : X) (w : G) :
    starResponse β e U w ^ 2 ≤ (1 / s) ^ 2 *
      Real.exp (energy β e U / (1152 * s)) := by
  let k := 2304 * s
  have hk : 1 ≤ k := by unfold k; linarith
  have hs' : 0 < s := by linarith
  let t := energy β e U / k
  have h₀ : k * |starResponse β e U w| ≤ 324 * Real.exp t := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (by linarith : 0 ≤ k)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ ↦ 54 * Real.exp t) ?_).trans_eq ?_
    · intro p hp
      rw [abs_mul, mul_left_comm]
      have hc : |charge p| ≤ 3 := by unfold charge; split <;> norm_num
      exact (mul_le_mul hc (impact_price h hk hb e U w hp)
        (mul_nonneg (by linarith) (abs_nonneg _)) (by norm_num)).trans_eq (by unfold t k; ring)
    · rw [sum_const, card_linkStaplePlaquettes h e, nsmul_eq_mul]
      norm_num
      ring
  have hm : |starResponse β e U w| ≤ 1 / s * Real.exp t := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hs']
    unfold k at h₀
    linarith only [h₀, Real.exp_pos t]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs, mul_pow, sq (Real.exp _), ← Real.exp_add] at hh
  have ht : t + t = energy β e U / (1152 * s) := by unfold t k; field_simp; ring
  rwa [ht] at hh

/-- A single threshold works on every even torus and for every finite set
of distinct links, even when the stars of the links overlap. -/
theorem star_product_rate :
    ∀ᶠ β : ℝ in atTop, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (n : Fin 4 → ℕ),
      (∀ i, N i = 2 * n i) → ∀ (T : Finset (Link4D N))
      (w : Link4D N → (Link4D N → G) → G), (∀ e, Continuous (w e)) →
      ymExpect4D G χ β N (fun U ↦ (∏ e ∈ T, starResponse β e U (w e U)) ^ 2) ≤
        ((7 / 5) * 2304 ^ 2 / Real.sqrt β) ^ T.card := by
  filter_upwards [quarter_price 1, eventually_ge_atTop 1] with β hp hβ
  obtain ⟨s, hs, hb, hp⟩ := hp
  have hs' : 0 < s := by linarith
  intro N _ n hn T w hw
  have h : ∀ i, 2 ≤ N i := fun i ↦ by
    have := NeZero.pos (N i)
    have := hn i
    omega
  have hf : Continuous (fun U ↦ (∏ e ∈ T, starResponse β e U (w e U)) ^ 2) :=
    (continuous_finsetProd _ fun e _ ↦ star_cont h β e (hw e)).pow 2
  have hg : Continuous (fun U ↦ Real.exp ((∑ e ∈ T, energy β e U) / (1152 * s))) :=
    ((continuous_finsetSum _ fun e _ ↦ energy_cont h β e).div_const _).rexp
  have he (U : Link4D N → G) :
      (∏ e ∈ T, starResponse β e U (w e U)) ^ 2 ≤
      ((1 / s) ^ 2) ^ T.card * Real.exp ((∑ e ∈ T, energy β e U) / (1152 * s)) := by
    rw [← prod_pow, sum_div, Real.exp_sum, ← Finset.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun e _ ↦ sq_nonneg _) (fun e _ ↦ star_point h hs hb e U _)
  have hu := ymExpect4D_mono G chi_ct β N
    (F' := fun U ↦ ((1 / s) ^ 2) ^ T.card * Real.exp ((∑ e ∈ T, energy β e U) / (1152 * s)))
    hf (continuous_const.mul hg) he
  rw [ymExpect4D_const_mul] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (discounted n hn h hβ T hs hp)
    (by positivity : 0 ≤ ((1 / s) ^ 2) ^ T.card)).trans ?_)
  rw [← mul_pow]
  have e : Real.sqrt β = (2304 * s) ^ 2 := by
    rw [hb, show 4 = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
  rw [e]
  apply le_of_eq
  congr 1
  field_simp

theorem star_product {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (n : Fin 4 → ℕ),
      (∀ i, N i = 2 * n i) → ∀ (T : Finset (Link4D N))
      (w : Link4D N → (Link4D N → G) → G), (∀ e, Continuous (w e)) →
      ymExpect4D G χ β N (fun U ↦ (∏ e ∈ T, starResponse β e U (w e U)) ^ 2) ≤
        ε ^ T.card := by
  have ht : Tendsto (fun β : ℝ ↦ (7 / 5) * 2304 ^ 2 / Real.sqrt β) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [star_product_rate, ht.eventually (gt_mem_nhds hε)] with β h hlt
  intro N _ n hn T w hw
  exact (h n hn T w hw).trans (pow_le_pow_left₀ (by positivity) hlt.le _)

/-- The full product of derivatives of the normalized traces at the Wilson
endpoint. No selection of one face per link occurs in the statement. -/
theorem move_derivative_product {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)],
      (∀ i, N i = 2 * M i) → ∀ (T : Finset (Link4D N))
      (w : Link4D N → (Link4D N → G) → G), (∀ e, Continuous (w e)) →
      ymExpect4D G χ β N (fun U ↦
        (∏ e ∈ T, deriv (fun t ↦ first (moving β e U
          (moveEnergy M χ β) t) (w e U) / 2) 0) ^ 2) ≤ ε ^ T.card := by
  filter_upwards [star_product hε] with β h
  intro N M _ _ hn T w hw
  simp_rw [fun e U ↦ (derivative_move_zero hn β e U (w e U)).deriv]
  exact h M hn T w hw

end Aperanton.WilsonConditionalResponse
