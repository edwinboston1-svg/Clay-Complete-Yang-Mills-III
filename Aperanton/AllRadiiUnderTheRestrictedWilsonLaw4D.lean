/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NormalizedSparseWilsonAnnulus4D

/-!
# Wilson annulus moments with the sparse law at every integration

The cutoff in each ball is a hard event. Both the observable and its
centering use the conditional probability law on that event. Estimate the
error by the mean discarded mass instead of a worst-case inverse probability.
-/
namespace Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D

open Aperanton.NormalizedSparseWilsonAnnulus4D
open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)


private lemma integrate_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hw : Integrable w μ) (hp : ∀ x, 0 < w x)
    {R : ℕ} (hR : 1 ≤ R) {f g : X → ℝ}
    (hi : Integrable (fun x ↦ w x * f x) μ) (hj : Integrable (fun x ↦ w x * g x) μ)
    {u : Fin R → X → ℝ} (hu : ∀ j, Integrable (fun x ↦ w x * u j x) μ)
    {p c : ℝ} (he : ∀ j, (∫ x, w x * u j x ∂μ) = p * ∫ x, w x ∂μ)
    (hb : ∀ x, |f x - g x| ≤ c * (1 / (R : ℝ) * ∑ j : Fin R, (2 * u j x + 2 * p))) :
    |(∫ x, w x * f x ∂μ) - ∫ x, w x * g x ∂μ| ≤
      4 * c * p * ∫ x, w x ∂μ := by
  let v := fun j x ↦ 2 * (w x * u j x) + 2 * p * w x
  have hv (j) : Integrable (v j) μ := ((hu j).const_mul 2).add (hw.const_mul _)
  have hv' (j) : (∫ x, v j x ∂μ) = 4 * p * ∫ x, w x ∂μ := by
    unfold v
    rw [integral_add ((hu j).const_mul 2) (hw.const_mul _),
      integral_const_mul, integral_const_mul, he]
    ring
  have hs : Integrable (fun x ↦ ∑ j, v j x) μ :=
    integrable_finsetSum _ fun j _ ↦ hv j
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hs.const_mul (1 / (R : ℝ))).const_mul c)
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (hp x)]
    refine (mul_le_mul_of_nonneg_left (hb x) (hp x).le).trans_eq ?_
    have hs' : w x * (∑ j, (2 * u j x + 2 * p)) = ∑ j, v j x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by unfold v; ring
    rw [← hs']
    ring
  · rw [integral_const_mul, integral_const_mul, integral_finsetSum _ (fun j _ ↦ hv j)]
    simp only [hv', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc (1 / (R : ℝ)), one_div_mul_cancel hr.ne']
    ring

private lemma cut_bound {X : Type} {A : Set X} {a : ℝ} (ha : 0 ≤ a) {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 2) (x : X) :
    |A.indicator (fun y ↦ Real.exp (a * |f y|)) x| ≤ Real.exp (2 * a) := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hf x) ha
  rw [Set.indicator_of_notMem hx, abs_zero]
  exact (Real.exp_pos _).le

/-- The cost of restricting and renormalizing the ball integrals and centering.
The event D in the outer expectation may depend on every link. -/
theorem integrated_change (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {ψ : Site4D (cube4 M) → Ω → ℝ} (hf : ∀ z, Continuous (ψ z))
    (hb : ∀ U, |ψ 0 U| ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    let E := ymExpect4D G s β (cube4 M)
    let X := annulusCondCentred G s β M R ψ 0
    let Y := retained s β R S (ψ 0)
    |E (D.indicator fun U ↦ Real.exp (a * |X U|)) -
      E (D.indicator fun U ↦ Real.exp (a * |Y U|))| ≤
        4 * (a * Real.exp (2 * a)) * E (Sᶜ.indicator fun _ ↦ 1) := by
  intro E X Y
  let b := Sᶜ.indicator (fun _ ↦ (1 : ℝ))
  let p := E b
  let u := fun j : Fin R ↦ ballCondExpect G s β M (R + j.val) 0 b
  let w := wilsonBoltzmann4D s β (N := cube4 M)
  let μ := linkHaar4D G (cube4 M)
  have hz := wilsonPartition4D_pos G hs β (cube4 M)
  have hw : Integrable w μ := integrable_continuous_linkHaar4D G
    (continuous_wilsonBoltzmann4D G hs β)
  have hm : Measurable b := measurable_const.indicator hS.compl
  have hn (U) : |b U| ≤ 1 := by by_cases h : U ∈ S <;> simp [b,h]
  have hu (j) : Integrable (fun U ↦ w U * u j U) μ :=
    hw.mul_bdd (measurable_ball hs β _ _ hm).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun U ↦ by
        rw [Real.norm_eq_abs]; exact ball_bound hs β _ _ hn U)
  have he (j) : (∫ U, w U * u j U ∂μ) = p * ∫ U, w U ∂μ :=
    (div_eq_iff hz.ne').mp (measurable_ball_tower hs β (R + j.val) 0 hm hn)
  have hX : Continuous X := continuous_annulusCondCentred G hs β hf 0
  have hY : Measurable Y := measurable_retained hs β R hS (hf 0).measurable
  have hX' (U) : |X U| ≤ 2 := by
    have hr : (0 : ℝ) < R := by exact_mod_cast hR
    unfold X annulusCondCentred
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / R by positivity)]
    have ht (j : Fin R) : |ballCondExpect G s β M (R + j.val) 0 (ψ 0) U -
        fieldMean s β (cube4 M) ψ| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (ball_bound hs β _ _ hb U)
        (WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β _ (hf 0) hb)).trans_eq (by norm_num))
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ht j)) (by positivity : (0 : ℝ) ≤ 1 / R)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]
  have hi (f : Ω → ℝ) (hmf : Measurable f) (hbf : ∀ U, |f U| ≤ 2) :
      Integrable (fun U ↦ w U * D.indicator (fun V ↦ Real.exp (a * |f V|)) U) μ :=
    hw.mul_bdd ((Real.continuous_exp.measurable.comp
      (measurable_const.mul hmf.abs)).indicator hD).aestronglyMeasurable
      (c := Real.exp (2 * a)) (Eventually.of_forall fun U ↦ by
        rw [Real.norm_eq_abs]; exact cut_bound ha hbf U)
  have h := integrate_bound hw (fun _ ↦ wilsonBoltzmann4D_pos _ _ _) hR
    (hi X hX.measurable hX') (hi Y hY (retained_bound hs β hR hS (hf 0).measurable hb))
    hu he (c := a * Real.exp (2 * a)) (fun U ↦ by
      have ht := annulus_change hs β hR hS (ψ := ψ) (hf 0) hb ha U
      by_cases h : U ∈ D
      · simp only [Set.indicator_of_mem h]; exact ht
      · simp only [Set.indicator_of_notMem h, sub_self, abs_zero]
        exact (abs_nonneg _).trans ht)
  change |(_ / wilsonPartition4D G s β (cube4 M)) - (_ / wilsonPartition4D G s β (cube4 M))| ≤
    4 * (a * Real.exp (2 * a)) * p
  rw [← sub_div, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  exact h

/-- Restrict the outer probability law as well. -/
private lemma outer_change (hs : Continuous s) (β : ℝ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    {A : ℝ} (ha : 0 < A) (hb : ∀ U, |f U| ≤ A) :
    let E := ymExpect4D G s β (cube4 M)
    |E f - restrictMean E S f| ≤ 2 * A * E (Sᶜ.indicator fun _ ↦ 1) := by
  intro E
  let g := fun U ↦ A⁻¹ * f U
  have hg (U) : |g U| ≤ 1 := by
    unfold g
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_one]
    exact hb U
  have h := (restricted_mean_estimate hs β hS (f := g) (measurable_const.mul hf) hg).2
  have ht : S.indicator g = fun U ↦ A⁻¹ * S.indicator f U := by
    funext U
    by_cases hU : U ∈ S <;> simp [g,hU]
  change |E g - E (S.indicator g) / E (S.indicator fun _ ↦ 1)| ≤ _ at h
  rw [ht] at h
  unfold E g at h
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul, WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha] at h
  exact h.trans_eq (by unfold E; ring)

/-- Exponential moment under the fully restricted law. The same event S
occurs in all three normalizations. -/
def restrictedMoment (s : G → ℝ) (β a : ℝ) (R : ℕ) (S D : Set Ω) (f : Ω → ℝ) : ℝ :=
  restrictMean (ymExpect4D G s β (cube4 M)) S
    (D.indicator fun U ↦ Real.exp (a * |retained s β R S f U|))

theorem full_change (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {ψ : Site4D (cube4 M) → Ω → ℝ} (hf : ∀ z, Continuous (ψ z))
    (hb : ∀ U, |ψ 0 U| ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    let E := ymExpect4D G s β (cube4 M)
    let X := annulusCondCentred G s β M R ψ 0
    |E (D.indicator fun U ↦ Real.exp (a * |X U|)) -
        restrictedMoment s β a R S D (ψ 0)| ≤
      (2 + 4 * a) * (Real.exp (2 * a) * E (Sᶜ.indicator fun _ ↦ 1)) := by
  intro E X
  let Y := retained s β R S (ψ 0)
  let H := D.indicator fun U ↦ Real.exp (a * |Y U|)
  have hY : Measurable Y := measurable_retained hs β R hS (hf 0).measurable
  have hH : Measurable H :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hY.abs)).indicator hD
  have hi := integrated_change hs β hR hS hD hf hb ha
  have ho := outer_change hs β hS hH (Real.exp_pos (2 * a))
    (cut_bound ha (retained_bound hs β hR hS (hf 0).measurable hb))
  refine (abs_sub_le _ (E H) _).trans ((add_le_add hi ho).trans_eq ?_)
  unfold E
  ring

open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D

/-- At one scale threshold, uniformly in the radius, the strength and
the coupling above the slope floor. The cap is unchanged from root 1555. -/
theorem normalized_sparse_excision {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β →
      ∀ c : ℝ, 0 ≤ c → ∀ (ε₀ : ℝ) (R : ℕ), 1 ≤ R →
        let L := twoLoopTorusSide M (fun j ↦ j) m
        let W := annulusWeight F L β c ε₀ R
        let S := sparse F ε (2 * R) (annulusCap F ε c m R) (box M m)
        let D := spanningCutSetGoodEvent4D F ε₀ L R
        let a := c * (R : ℝ) ^ 4
        |ymExpect4D G F.wilsonPlaq β (box M m) W -
          restrictedMoment F.wilsonPlaq β a R S D (plaqCubeCellField F.wilsonPlaq 0)| ≤
          (2 + 4 * a) * ((2 * (M : ℝ)) ^ 4 * Real.exp (-((R : ℝ) ^ 4))) := by
  filter_upwards [weighted_escape F M hε 0] with m hm
  intro β hβ c hc ε₀ R hR L W S D a
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hS : MeasurableSet S := sparse_meas F ε _ _
  have hD : MeasurableSet D := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    F ε₀ (M := L) (R := R)).2.1
  have hb := abs_wilsonPlaq_le_and_one_pos F
  have ha : 0 ≤ a := by unfold a; positivity
  have hi := full_change hs β hR hS hD (ψ := plaqCubeCellField F.wilsonPlaq)
    (continuous_plaqCubeCellField hs) (abs_plaqCubeCellField_le _ hb.1 hb.2 0) ha
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx := hm β hβ (2 * R) (2 * c * (R : ℝ) ^ 4 + (R : ℝ) ^ 4)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one, Real.exp_add] at hx
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_right_comm,
    show 2 * a = 2 * c * (R : ℝ) ^ 4 by unfold a; ring]
  exact hx

/-- The full error has a uniform exponential envelope, independent of the
lattice coupling and the side of the expanding torus. -/
theorem radius_envelope {c : ℝ} (hc : 0 ≤ c) (M R : ℕ) :
    (2 + 4 * (c * (R : ℝ) ^ 4)) * ((2 * (M : ℝ)) ^ 4 * Real.exp (-((R : ℝ) ^ 4))) ≤
      (2 + 8 * c) * (2 * (M : ℝ)) ^ 4 * Real.exp (-((R : ℝ) ^ 4) / 2) := by
  let t := (R : ℝ) ^ 4
  have ht : 0 ≤ t := by unfold t; positivity
  have h := Real.add_one_le_exp (t / 2)
  have hb : 2 + 4 * (c * t) ≤ (2 + 8 * c) * Real.exp (t / 2) := by
    nlinarith only [h, ht, hc, mul_le_mul_of_nonneg_left h hc]
  refine (mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (2 * (M : ℝ)) ^ 4 * Real.exp (-t))).trans_eq ?_
  have he : Real.exp (-t / 2) = Real.exp (t / 2) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  change _ = _ * Real.exp (-t / 2)
  rw [he]
  ring

end
end Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
