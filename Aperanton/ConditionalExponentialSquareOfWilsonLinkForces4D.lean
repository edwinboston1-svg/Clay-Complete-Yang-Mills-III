/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

/-!
# Conditional exponential square of Wilson link forces

All links whose base points lie in the ball may enter the sum. The
directions are diagonal rotations. Their mixed derivatives are quarter
turns on shared plaquettes, including for a repeated link. The absolute
row sum of the Wilson Hessian is bounded by 48 at every configuration.

A single integration by parts with the test x exp(β x² / 192) bounds
the exponential square by 2 for a source of squared norm at most one.
The final estimate applies this bound to the signed quadratic observable
whose conditional mean equals that of the physical cube field.
-/

namespace Aperanton.ConditionalExponentialSquareOfWilsonLinkForces4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

/-! ## Diagonal rotations and the Hessian along the links -/

omit [NeZero M] in
theorem turns (e f : L) (t u : ℝ) (U : Ω) :
    turn f t (turn e u U) = turn e u (turn f t U) := by
  by_cases h : e = f
  · subst f
    unfold turn
    rw [linkMul_linkMul,linkMul_linkMul,su2DiagRot_mul,su2DiagRot_mul,add_comm]
  exact turn_comm h t u U

theorem deficit_deriv (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ -χ (plaquetteHolonomy4D (turn e τ U) p)) (pulse e p (turn e t U)) t := by
  have hN : ∀ i, 2 ≤ N i := fun _ ↦ hm
  rw [pulse_rot hm hp]
  have h := (((Real.hasDerivAt_cos t).mul_const (χ (plaquetteHolonomy4D U p))).add
    ((Real.hasDerivAt_sin t).mul_const (χ (plaquetteHolonomy4D (turn e (Real.pi / 2) U) p)))).neg
  have he (τ : ℝ) : χ (plaquetteHolonomy4D (turn e τ U) p) =
      Real.cos τ * χ (plaquetteHolonomy4D U p) +
        Real.sin τ * χ (plaquetteHolonomy4D (turn e (Real.pi / 2) U) p) :=
    su2_plaq_rotation hN e U hp τ
  rw [show (fun τ ↦ -χ (plaquetteHolonomy4D (turn e τ U) p)) =
      (fun τ ↦ -(Real.cos τ * χ (plaquetteHolonomy4D U p) +
        Real.sin τ * χ (plaquetteHolonomy4D (turn e (Real.pi / 2) U) p))) from
    funext fun τ ↦ congrArg Neg.neg (he τ)]
  exact h.congr_deriv (by unfold pulse; ring)

def mixed (e f : L) (p : P) (U : Ω) :=
  if p ∈ linkStaplePlaquettes N e then pulse e p (turn f (Real.pi / 2) U) else 0

theorem mixed_deriv (hm : 2 ≤ M) (e f : L) (p : P) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ pulse f p (turn e τ U)) (mixed e f p (turn e t U)) t := by
  unfold mixed
  by_cases hp : p ∈ linkStaplePlaquettes N e
  · rw [ite_eq_left hp,turns e f]
    have he (τ : ℝ) : pulse f p (turn e τ U) =
        -χ (plaquetteHolonomy4D (turn e τ (turn f (Real.pi / 2) U)) p) := by
      rw [pulse,turns e f]
    simp_rw [he]
    exact deficit_deriv hm hp _ _
  rw [ite_eq_right hp]
  have he (τ : ℝ) : pulse f p (turn e τ U) = pulse f p U := by
    unfold pulse
    rw [turns e f]
    exact congrArg (fun g ↦ -χ g)
      (plaquetteHolonomy4D_linkMul_of_not_mem_staple _ _ _ hp)
  simp_rw [he]
  exact hasDerivAt_const t _

theorem mixed_cont (e f : L) (p : P) : Continuous (mixed e f p) := by
  unfold mixed
  split_ifs
  · exact (continuous_pulse _ _).comp (continuous_turn _ _)
  exact continuous_const

def entry (e f : L) (U : Ω) := ∑ p ∈ linkStaplePlaquettes N f, mixed e f p U

theorem entry_cont (e f : L) : Continuous (entry e f) :=
  continuous_finsetSum _ fun p _ ↦ mixed_cont e f p

theorem force_deriv (hm : 2 ≤ M) (e f : L) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ linkForce f (turn e τ U)) (entry e f (turn e t U)) t := by
  simp_rw [← sum_pulse f]
  exact HasDerivAt.fun_sum (u := linkStaplePlaquettes N f)
    fun p _ ↦ mixed_deriv hm e f p U t

/-- The overlap counts the plaquettes incident on both links. -/
def overlap (e f : L) : ℝ :=
  ∑ p ∈ linkStaplePlaquettes N f, if p ∈ linkStaplePlaquettes N e then (1 : ℝ) else 0

theorem overlap_nonneg (e f : L) : 0 ≤ overlap e f :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem overlap_eq (e f : L) :
    overlap e f = ((linkStaplePlaquettes N f ∩ linkStaplePlaquettes N e).card : ℝ) := by
  unfold overlap
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.filter_mem_eq_inter]

theorem overlap_symm (e f : L) : overlap e f = overlap f e := by
  rw [overlap_eq,overlap_eq,Finset.inter_comm]

theorem overlap_row (hm : 2 ≤ M) (e : L) : ∑ f, overlap e f = 24 := by
  have hN : ∀ i, 2 ≤ N i := fun _ ↦ hm
  have h := sum_staple_eq_four_mul hN
    (fun p ↦ if p ∈ linkStaplePlaquettes N e then (1 : ℝ) else 0)
  refine h.trans ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,card_linkStaplePlaquettes hN]
  norm_num

theorem abs_entry (e f : L) (U : Ω) : |entry e f U| ≤ 2 * overlap e f := by
  unfold entry overlap
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  unfold mixed
  split_ifs
  · rw [mul_one,pulse,abs_neg]
    exact su2_abs_charPlaq_le_two _
  simp

def value (w : L → ℝ) (U : Ω) := ∑ f, w f * linkForce f U

def gradient (w : L → ℝ) (e : L) (U : Ω) := ∑ f, w f * entry e f U

def form (w : L → ℝ) (U : Ω) := ∑ e, w e * gradient w e U

theorem value_cont (w : L → ℝ) : Continuous (value w) :=
  continuous_finsetSum _ fun f _ ↦ continuous_const.mul (continuous_linkForce f)

theorem gradient_cont (w : L → ℝ) (e : L) : Continuous (gradient w e) :=
  continuous_finsetSum _ fun f _ ↦ continuous_const.mul (entry_cont e f)

theorem form_cont (w : L → ℝ) : Continuous (form w) :=
  continuous_finsetSum _ fun e _ ↦ continuous_const.mul (gradient_cont w e)

theorem value_deriv (hm : 2 ≤ M) (w : L → ℝ) (e : L) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ value w (turn e τ U)) (gradient w e (turn e t U)) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun f _ ↦
    (force_deriv hm e f U t).const_mul (w f)

theorem form_bound (hm : 2 ≤ M) (w : L → ℝ) (U : Ω) :
    |form w U| ≤ 48 * ∑ e, w e ^ 2 := by
  have hc (e f : L) :
      |w e * (w f * entry e f U)| ≤ w e ^ 2 * overlap e f + w f ^ 2 * overlap e f := by
    rw [abs_mul,abs_mul]
    have hb := mul_le_mul_of_nonneg_left (abs_entry e f U)
      (mul_nonneg (abs_nonneg (w e)) (abs_nonneg (w f)))
    have hs := sq_nonneg (|w e| - |w f|)
    rw [sub_sq,sq_abs,sq_abs] at hs
    linarith only [hb,mul_nonneg hs (overlap_nonneg e f)]
  have h₁ : ∑ e, ∑ f, w e ^ 2 * overlap e f = 24 * ∑ e, w e ^ 2 := by
    simp_rw [← Finset.mul_sum,overlap_row hm,← Finset.sum_mul]
    ring
  have h₂ : ∑ e, ∑ f, w f ^ 2 * overlap e f = 24 * ∑ e, w e ^ 2 := by
    rw [Finset.sum_comm,← h₁]
    exact Finset.sum_congr rfl fun e _ ↦
      Finset.sum_congr rfl fun f _ ↦ by rw [overlap_symm f e]
  calc
    |form w U| ≤ ∑ e, ∑ f, (w e ^ 2 * overlap e f + w f ^ 2 * overlap e f) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      unfold gradient
      rw [Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ hc e f)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [h₁,h₂]
      ring

/-! ## One-dimensional tests under any exterior -/

/-- The error made by replacing the conditional force sum by a centered
Gaussian in integration by parts is given exactly by its random curvature. -/
theorem conditional_stein (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) (W : Ω) (w : L → ℝ)
    (hs : ∀ e, ¬ballLinkPred M r z e → w e = 0) {g dg : ℝ → ℝ}
    (hg : Continuous g) (hd : Continuous dg) (hdiff : ∀ x, HasDerivAt g (dg x) x) :
    ∫ U, dg (value w U) * form w U - β * g (value w U) * value w U
      ∂ballCondGibbsMeasure G₂ χ β M r z W = 0 := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W
  have : IsProbabilityMeasure μ := hμ
  let f (U : Ω) := g (value w U)
  let df (e : L) (U : Ω) := dg (value w U) * gradient w e U
  let Y (e : L) (U : Ω) := df e U - β * f U * linkForce e U
  have hf : Continuous f := hg.comp (value_cont w)
  have hdf (e) : Continuous (df e) := (hd.comp (value_cont w)).mul (gradient_cont _ _)
  have hY (e) : Continuous (Y e) :=
    (hdf e).sub ((continuous_const.mul hf).mul (continuous_linkForce e))
  have h (e : L) : ∫ U, w e * Y e U ∂μ = 0 := by
    rw [integral_const_mul]
    by_cases he : ballLinkPred M r z e
    · have hd' (U t) : HasDerivAt (fun τ ↦ f (turn e τ U)) (df e (turn e t U)) t :=
        (hdiff _).comp t (value_deriv hm w e U t)
      have hz : (∫ U, Y e U ∂μ) = 0 :=
        (hi _ (hY e)).trans (interior_ward hm β z he W hf (hdf e) hd')
      rw [hz,mul_zero]
    rw [hs e he,zero_mul]
  have heq : (fun U ↦ dg (value w U) * form w U - β * g (value w U) * value w U) =
      (fun U ↦ ∑ e, w e * Y e U) := by
    funext U
    have hx : β * g (value w U) * value w U =
        ∑ e, β * g (value w U) * (w e * linkForce e U) := Finset.mul_sum _ _ _
    rw [hx,form,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by unfold Y df f; ring
  rw [heq]
  change (∫ U, ∑ e, w e * Y e U ∂μ) = 0
  have hint (e : L) (_ : e ∈ Finset.univ) : Integrable (fun U ↦ w e * Y e U) μ :=
    ((hY e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_finsetSum _ hint]
  simp only [h,Finset.sum_const_zero]

theorem exp_tangent (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

theorem exponential_barrier {a : ℝ} (ha : a ≤ 48) (x β : ℝ) (hb : 0 ≤ β) :
    48 * Real.exp (β / 192 * x ^ 2) +
      ((1 + 2 * (β / 192 * x ^ 2)) * Real.exp (β / 192 * x ^ 2) * a -
        β * (x * Real.exp (β / 192 * x ^ 2)) * x) ≤ 96 := by
  have h := mul_le_mul_of_nonneg_left ha (show 0 ≤
    (1 + 2 * (β / 192 * x ^ 2)) * Real.exp (β / 192 * x ^ 2) by positivity)
  linarith only [h,exp_tangent (β / 192 * x ^ 2)]

/-- The exponential square is bounded under every conditional Wilson measure.
No upper bound on the support cardinality appears. -/
theorem exponential_square (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    (z : Site4D N) (W : Ω) (w : L → ℝ) (hw : ∑ e, w e ^ 2 ≤ 1)
    (hs : ∀ e, ¬ballLinkPred M r z e → w e = 0) :
    ballCondExpect G₂ χ β M r z (fun U ↦ Real.exp (β / 192 * value w U ^ 2)) W ≤ 2 := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W
  have : IsProbabilityMeasure μ := hμ
  let E (x : ℝ) := Real.exp (β / 192 * x ^ 2)
  let g (x : ℝ) := x * E x
  let dg (x : ℝ) := (1 + 2 * (β / 192 * x ^ 2)) * E x
  have hE : Continuous E := Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hg : Continuous g := continuous_id.mul hE
  have hd : Continuous dg := by unfold dg; fun_prop
  have hd' (x : ℝ) : HasDerivAt g (dg x) x := by
    have h := (hasDerivAt_id' x).mul ((((hasDerivAt_id' x).pow 2).const_mul (β / 192)).exp)
    exact h.congr_deriv (by dsimp only [dg,E,Pi.pow_apply]; push_cast; ring)
  let V (U : Ω) := E (value w U)
  let Y (U : Ω) := dg (value w U) * form w U - β * g (value w U) * value w U
  have hv : Continuous V := hE.comp (value_cont w)
  have hy : Continuous Y := ((hd.comp (value_cont w)).mul (form_cont w)).sub
    ((continuous_const.mul (hg.comp (value_cont w))).mul (value_cont w))
  have hY : (∫ U, Y U ∂μ) = 0 := conditional_stein hm β z W w hs hg hd hd'
  have hv' : Integrable V μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hy' : Integrable Y μ :=
    hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ U, 48 * V U + Y U ∂μ) ≤ ∫ _U, (96 : ℝ) ∂μ := by
    refine integral_mono ((hv'.const_mul _).add hy') (integrable_const _) fun U ↦ ?_
    have h : form w U ≤ 48 :=
      (le_abs_self _).trans ((form_bound hm w U).trans
        (mul_le_of_le_one_right (by norm_num) hw))
    exact exponential_barrier h _ _ hb
  rw [integral_add (hv'.const_mul _) hy',integral_const_mul,hY,integral_const,
    probReal_univ,one_smul] at he
  change ballCondExpect G₂ χ β M r z V W ≤ 2
  rw [← hi V hv]
  change (∫ U, V U ∂μ) ≤ 2
  linarith only [he]

theorem mean_square (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) (W : Ω) (w : L → ℝ)
    (hs : ∀ e, ¬ballLinkPred M r z e → w e = 0) :
    β * ballCondExpect G₂ χ β M r z (fun U ↦ value w U ^ 2) W ≤
      48 * ∑ e, w e ^ 2 := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W
  have : IsProbabilityMeasure μ := hμ
  have h₀ := conditional_stein hm β z W w hs
    (g := fun x ↦ x) (dg := fun _ ↦ 1) continuous_id continuous_const hasDerivAt_id'
  have h : (∫ U, form w U - β * (value w U ^ 2) ∂μ) = 0 := by
    refine Eq.trans ?_ h₀
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; ring)
  have ht : Integrable (form w) μ :=
    (form_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : Continuous (fun U ↦ value w U ^ 2) := (value_cont w).pow 2
  have hv' : Integrable (fun U ↦ value w U ^ 2) μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub ht (hv'.const_mul _),integral_const_mul] at h
  have hb := integral_mono (μ := μ) ht (integrable_const (48 * ∑ e, w e ^ 2)) fun U ↦
    (le_abs_self _).trans (form_bound hm w U)
  rw [integral_const,probReal_univ,one_smul] at hb
  rw [← hi _ hv]
  exact (sub_eq_zero.mp h).symm.le.trans hb

theorem single_exp (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (z : Site4D N)
    (W : Ω) {e : L} (he : ballLinkPred M r z e) :
    ballCondExpect G₂ χ β M r z (fun U ↦ Real.exp (β / 192 * linkForce e U ^ 2)) W ≤ 2 := by
  let w (f : L) := if f = e then (1 : ℝ) else 0
  have hw : ∑ f, w f ^ 2 ≤ 1 := by simp [w]
  have hs (f) (h : ¬ballLinkPred M r z f) : w f = 0 :=
    ite_eq_right (show f ≠ e from fun heq ↦ h (heq.symm ▸ he))
  have h := exponential_square hm hb z W w hw hs
  have hx : value w = linkForce e := by
    funext U
    simp [value,w]
  rwa [hx] at h

theorem exp_product {β : ℝ} (hb : 0 ≤ β) (x y : ℝ) :
    Real.exp (|β * -x * y| / 192) ≤
      (Real.exp (β / 192 * x ^ 2) + Real.exp (β / 192 * y ^ 2)) / 2 := by
  let u := β / 192 * x ^ 2
  let v := β / 192 * y ^ 2
  have hx : |β * -x * y| / 192 ≤ (u + v) / 2 := by
    have h := sq_nonneg (|x| - |y|)
    rw [sub_sq,sq_abs,sq_abs] at h
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hb]
    unfold u v
    linarith only [mul_nonneg hb h]
  have h := Real.one_le_cosh ((u - v) / 2)
  rw [Real.cosh_eq] at h
  have hu := mul_le_mul_of_nonneg_left h (Real.exp_pos ((u + v) / 2)).le
  rw [mul_one,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add,
    show (u + v) / 2 + (u - v) / 2 = u by ring,
    show (u + v) / 2 + -((u - v) / 2) = v by ring] at hu
  exact (Real.exp_le_exp.mpr hx).trans hu

theorem corner_exponential (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (z : Site4D N) (W : Ω)
    (p : P) (he : ballLinkPred M r z (first p)) :
    ballCondExpect G₂ χ β M r z (fun U ↦ Real.exp (|corner β p U| / 192)) W ≤ 2 := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W
  have : IsProbabilityMeasure μ := hμ
  let F (e : L) (U : Ω) := Real.exp (β / 192 * linkForce e U ^ 2)
  have hf (e) : Continuous (F e) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_linkForce e).pow 2))
  have hi' (e) : Integrable (F e) μ :=
    (hf e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he' : ballLinkPred M r z (fourth p) := he
  have h' (e) (h : ballLinkPred M r z e) : ∫ U, F e U ∂μ ≤ 2 :=
    (hi _ (hf e)).trans_le (single_exp hm hb z W h)
  have hc : Continuous (fun U ↦ Real.exp (|corner β p U| / 192)) :=
    Real.continuous_exp.comp ((continuous_corner β p).abs.div_const _)
  rw [← hi _ hc]
  have hh : (∫ U, Real.exp (|corner β p U| / 192) ∂μ) ≤
      ∫ U, (F (fourth p) U + F (first p) U) / 2 ∂μ :=
    integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((hi' _).add (hi' _)).div_const _) fun U ↦ exp_product hb _ _
  rw [integral_div,integral_add (hi' _) (hi' _)] at hh
  exact hh.trans (by linarith only [h' _ he,h' _ he'])

theorem mean_exp {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 24) (f : ι → ℝ) :
    Real.exp (|(∑ a, f a) / 48| / 96) ≤
      (∑ a, Real.exp (|f a| / 192)) / 24 := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : ι ↦ (1 / 24 : ℝ)) (p := fun a ↦ |f a| / 192) (fun _ _ ↦ by norm_num)
    (by rw [Finset.sum_const,Finset.card_univ,hcard]; norm_num)
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul,← Finset.mul_sum,← Finset.sum_div] at h
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 48)]
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [Real.exp_le_exp]
  linarith only [Finset.abs_sum_le_sum_abs f Finset.univ]

/-- The signed insertion with exactly the conditional expectation of
the 24-face Wilson field has a uniform conditional exponential moment. -/
theorem source_exponential (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (z : Site4D N) (W : Ω)
    (hr : 1 ≤ r) :
    ballCondExpect G₂ χ β M r z (fun U ↦ Real.exp (|source β z U| / 96)) W ≤ 2 := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W
  have : IsProbabilityMeasure μ := hμ
  let F (a : CubeFace4D) (U : Ω) := Real.exp (|corner β (tile z a) U| / 192)
  have hf (a) : Continuous (F a) :=
    Real.continuous_exp.comp ((continuous_corner β (tile z a)).abs.div_const _)
  have hint (a) (_ : a ∈ Finset.univ) : Integrable (F a) μ :=
    (hf a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Continuous (fun U ↦ Real.exp (|source β z U| / 96)) :=
    Real.continuous_exp.comp ((continuous_source β z).abs.div_const _)
  have ht : Continuous (fun U ↦ (∑ a, F a U) / 24) :=
    (continuous_finsetSum _ (fun a _ ↦ hf a)).div_const _
  have h : (∫ U, Real.exp (|source β z U| / 96) ∂μ) ≤ ∫ U, (∑ a, F a U) / 24 ∂μ :=
    integral_mono (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun U ↦ mean_exp card_cubeFace4D (fun a ↦ corner β (tile z a) U)
  rw [integral_div,integral_finsetSum _ hint] at h
  have hu (a) (_ : a ∈ Finset.univ) : (∫ U, F a U ∂μ) ≤ 2 :=
    (hi _ (hf a)).trans_le (corner_exponential hm hb z W _ (tile_inside hm hr z a))
  rw [← hi _ hs]
  refine h.trans (div_le_iff₀ (by norm_num : (0 : ℝ) < 24) |>.mpr ?_)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
  norm_num

end
end Aperanton.ConditionalExponentialSquareOfWilsonLinkForces4D
