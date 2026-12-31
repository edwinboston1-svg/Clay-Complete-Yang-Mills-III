/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ProductsOfConditionalTraceResponsesAcrossAnInteractingSU2WilsonCut4D
import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

/-!
# Products of Wilson responses on arbitrary sets of links

A product may turn between axes, leave a reflection plane or contain all links
of a four-dimensional region. Charge the union of the incident plaquettes in
the 24 transverse classes. Each face is used at most four times. At sufficiently
large coupling the cost of all classes together leaves a square coefficient
strictly smaller than 1/25 per distinct link.
-/

set_option autoImplicit false
noncomputable section

namespace Aperanton.WilsonConditionalResponse

open MeasureTheory Finset Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.Peristrophe (ymExpect4D_sum ymExpect4D_const)
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul ymExpect4D_add)
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D (su2FaithfulCarrierETCM)
open Aperanton.CarrierSmallBallRate4D (carrierRateConst)
open private cost cost_cont faces six energy_eq energy_cont sum_uses useCount from
  Aperanton.ProductsOfConditionalTraceResponsesAcrossAnInteractingSU2WilsonCut4D

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {β : ℝ}
local notation "X" => (Link4D N → G)
local notation "E" => ymExpect4D G χ β N

private lemma chi_ct : Continuous χ := continuous_charPlaq G su2FundRep

private def cluster (T : Finset (Link4D N)) := T.biUnion faces

private def clusterPart (T : Finset (Link4D N)) (c : PlaqClass24) :=
  (cluster T).filter (fun p ↦ plaqTransverseClass p = c)

private lemma cluster_max (h : ∀ i, 2 ≤ N i) (hβ : 0 ≤ β)
    (T : Finset (Link4D N)) (U : X) :
    ∃ c, (∑ e ∈ T, energy β e U) / 96 ≤ ∑ p ∈ clusterPart T c, cost β p U := by
  classical
  let V := fun c ↦ ∑ p ∈ clusterPart T c, cost β p U
  have hc : Fintype.card PlaqClass24 = 24 := by decide
  obtain ⟨c, _, hm⟩ := Finset.exists_max_image Finset.univ V
    (Finset.card_pos.mp (by rw [card_univ, hc]; decide))
  have hb : ∑ p ∈ cluster T, cost β p U ≤ 24 * V c := by
    rw [← Finset.sum_fiberwise (cluster T) plaqTransverseClass]
    simpa only [V, clusterPart, sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat] using
      sum_le_sum (s := Finset.univ) (fun i hi ↦ hm i hi)
  refine ⟨c, ?_⟩
  have he : ∑ e ∈ T, energy β e U ≤ 4 * ∑ p ∈ cluster T, cost β p U := by
    have hout (p : Plaquette4D N) (_ : p ∈ univ) (hp : p ∉ cluster T) :
        (useCount T p : ℝ) * cost β p U = 0 := by
      have hz : T.filter (fun e ↦ e ∈ plaqBoundary p) = ∅ :=
        eq_empty_of_forall_notMem fun e he ↦ hp (mem_biUnion.mpr
          ⟨e, (mem_filter.mp he).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩⟩)
      simp [useCount, hz]
    simp only [energy_eq h]
    rw [← sum_uses T (fun p ↦ cost β p U), ← sum_subset (subset_univ (cluster T))
      hout, Finset.mul_sum]
    · refine sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ ?_
      · have hi : useCount T p ≤ 4 := by
          apply (Finset.card_le_card (show T.filter (fun e ↦ e ∈ plaqBoundary p) ⊆
            plaqBoundary p from fun e he ↦ (mem_filter.mp he).2)).trans
          unfold plaqBoundary
          exact (card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ
              ((card_insert_le _ _).trans (by simp)))))
        exact_mod_cast hi
      · exact mul_nonneg hβ (sub_nonneg.mpr ((le_abs_self _).trans
          (by simpa only [Nat.cast_ofNat] using
            abs_charPlaq_le_dim G su2FundRep (plaquetteHolonomy4D U p))))
  change _ ≤ V c
  linarith only [he, hb]

private def scaleCost (β : ℝ) := 24 * ((1 + |carrierRateConst 2|) * β ^ 64) ^ 6

private lemma cluster_bound (n : Fin 4 → ℕ) (hN : ∀ i, N i = 2 * n i)
    (h : ∀ i, 2 ≤ N i) (hβ : 1 ≤ β) (T : Finset (Link4D N)) (ht : 1 ≤ T.card) :
    E (fun U ↦ Real.exp ((∑ e ∈ T, energy β e U) / 96)) ≤ (scaleCost β) ^ T.card := by
  classical
  let B := (1 + |carrierRateConst 2|) * β ^ 64
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (by linarith [abs_nonneg (carrierRateConst 2)]) (one_le_pow₀ hβ)
  let V := fun (c : PlaqClass24) (U : X) ↦ Real.exp (∑ p ∈ clusterPart T c, cost β p U)
  have hv (c) : Continuous (V c) :=
    (continuous_finsetSum _ fun p _ ↦ cost_cont β p).rexp
  have hm (c) : E (V c) ≤ (B ^ 6) ^ T.card := by
    let J := clusterPart T c
    have hj : J.card ≤ 6 * T.card := by
      apply (card_le_card (filter_subset _ (cluster T))).trans
      apply (Finset.card_biUnion_le (s := T) (t := faces)).trans
      simp [six h, Nat.mul_comm]
    have hn := (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox
      su2FaithfulCarrierETCM).2 n hN hβ (zero_le_one.trans hβ) le_rfl c J
      (fun p hp ↦ (mem_filter.mp hp).2)
    have hr : E (V c) ≤ (carrierRateConst 2 * β ^ 64) ^ J.card := by
      simp only [V, Real.exp_sum]
      exact hn
    rw [← pow_mul]
    refine hr.trans ((pow_le_pow_left₀ ?_ ?_ J.card).trans (pow_le_pow_right₀ hB hj))
    · unfold carrierRateConst
      positivity
    · exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (carrierRateConst 2)])
        (by positivity : 0 ≤ β ^ 64)
  have hu := ymExpect4D_mono G chi_ct β N
    (F := fun U ↦ Real.exp ((∑ e ∈ T, energy β e U) / 96))
    (F' := fun U ↦ ∑ c, V c U)
    ((continuous_finsetSum _ fun e _ ↦ energy_cont h β e).div_const _).rexp
    (continuous_finsetSum _ fun c _ ↦ hv c) (fun U ↦ by
      obtain ⟨c, hc⟩ := cluster_max h (zero_le_one.trans hβ) T U
      exact (Real.exp_le_exp.mpr hc).trans (single_le_sum
        (f := fun i ↦ V i U) (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ c)))
  rw [ymExpect4D_sum chi_ct β _ V (fun c _ ↦ hv c)] at hu
  refine hu.trans ((sum_le_sum (fun c _ ↦ hm c)).trans ?_)
  have hc : Fintype.card PlaqClass24 = 24 := by decide
  change _ ≤ (24 * B ^ 6) ^ T.card
  rw [sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat, mul_pow (24 : ℝ) (B ^ 6) T.card]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 24) (by omega : T.card ≠ 0))
    (by positivity : 0 ≤ (B ^ 6) ^ T.card)

private lemma price_eventually :
    ∀ᶠ β : ℝ in atTop, ∃ s : ℝ, 1 ≤ s ∧ β = (2304 * s) ^ 2 ∧
      Real.exp (-s) * scaleCost β ≤ 1 / 5 := by
  let K := 24 * ((1 + |carrierRateConst 2|) * ((2304 : ℝ) ^ 2) ^ 64) ^ 6
  have ht : Tendsto (fun β : ℝ ↦ Real.sqrt β / 2304) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num)
  have hu := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * 64 * 6)).comp ht).const_mul K
  filter_upwards [eventually_ge_atTop 0, ht.eventually (eventually_ge_atTop 1),
    hu.eventually (gt_mem_nhds (by norm_num : K * 0 < (1 : ℝ) / 5))] with β hb hs hv
  let s := Real.sqrt β / 2304
  have he : β = (2304 * s) ^ 2 := by
    unfold s
    rw [mul_div_cancel₀ _ (by norm_num : (2304 : ℝ) ≠ 0), Real.sq_sqrt hb]
  refine ⟨s, hs, he, ?_⟩
  change K * (s ^ (2 * 64 * 6) * Real.exp (-s)) < 1 / 5 at hv
  refine le_trans (le_of_eq ?_) hv.le
  rw [he]
  unfold scaleCost K
  rw [mul_pow (2304 : ℝ), mul_pow ((2304 : ℝ) ^ 2), ← mul_assoc (1 + |carrierRateConst 2|),
    mul_pow ((1 + |carrierRateConst 2|) * _), pow_mul s, pow_mul s]
  ac_rfl

private lemma split_price {s A : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    Real.exp (A / (1152 * s)) ≤
      (6 / 5 : ℝ) ^ k + Real.exp (-s) ^ k * Real.exp (A / 96) := by
  have hs0 : 0 < s := by linarith
  have hd : 0 < 1152 * s := by linarith
  rcases le_total (A / (1152 * s)) ((k : ℝ) * (1 / 6)) with h|h
  · refine (Real.exp_le_exp.mpr h).trans ?_
    rw [Real.exp_nat_mul]
    have hx : Real.exp (1 / 6) ≤ 6 / 5 := by
      rw [← neg_neg (1 / 6 : ℝ), Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (-(1 / 6))]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hx k).trans
      (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hm := (le_div_iff₀ hd).mp h
    have ha : 0 ≤ A := le_trans (by positivity) hm
    have hb : A / (1152 * s) ≤ A / 192 := by
      exact div_le_div_of_nonneg_left ha (by norm_num) (by linarith)
    linarith only [hm, hb]

private lemma discounted (n : Fin 4 → ℕ) (hN : ∀ i, N i = 2 * n i)
    (h : ∀ i, 2 ≤ N i) (hβ : 1 ≤ β) (T : Finset (Link4D N))
    {s : ℝ} (hs : 1 ≤ s) (hp : Real.exp (-s) * scaleCost β ≤ 1 / 5) :
    E (fun U ↦ Real.exp ((∑ e ∈ T, energy β e U) / (1152 * s))) ≤ (7 / 5) ^ T.card := by
  by_cases ht : T = ∅
  · subst T
    simp only [sum_empty, zero_div, Real.exp_zero, card_empty, pow_zero]
    exact (ymExpect4D_const (N := N) chi_ct β 1).le
  have hk : 1 ≤ T.card := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  let F := fun U ↦ ∑ e ∈ T, energy β e U
  have hf : Continuous F := continuous_finsetSum _ fun e _ ↦ energy_cont h β e
  have hc : Continuous (fun U ↦ Real.exp (-s) ^ T.card * Real.exp (F U / 96)) :=
    continuous_const.mul (hf.div_const _).rexp
  have hv := ymExpect4D_mono G chi_ct β N
    (F := fun U ↦ Real.exp (F U / (1152 * s)))
    (F' := fun U ↦ (6 / 5 : ℝ) ^ T.card + Real.exp (-s) ^ T.card * Real.exp (F U / 96))
    (hf.div_const _).rexp (continuous_const.add hc) (fun U ↦ split_price hs T.card)
  rw [ymExpect4D_add G chi_ct β N continuous_const hc, ymExpect4D_const chi_ct β,
    ymExpect4D_const_mul] at hv
  have hu := mul_le_mul_of_nonneg_left (cluster_bound n hN h hβ T hk)
    (by positivity : 0 ≤ Real.exp (-s) ^ T.card)
  rw [← mul_pow] at hu
  refine hv.trans ((add_le_add le_rfl (hu.trans
    (pow_le_pow_left₀ (by unfold scaleCost; positivity) hp _))).trans ?_)
  obtain ⟨k, he⟩ := Nat.exists_eq_succ_of_ne_zero (show T.card ≠ 0 by omega)
  rw [he, pow_succ, pow_succ, pow_succ]
  linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5)
    (by norm_num : (6 : ℝ) / 5 ≤ 7 / 5) k, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 : ℝ) / 5 ≤ 7 / 5) k]

private lemma arbitrary_response (h : ∀ i, 2 ≤ N i) {s : ℝ} (hs : 1 ≤ s)
    (hb : β = (2304 * s) ^ 2) (e : Link4D N) (U : X) (w v : G) :
    mixed β e U w v ^ 2 ≤ 1 / 36 * Real.exp (energy β e U / (1152 * s)) := by
  have hs' : 0 < s := by linarith
  have hβ : 0 < β := by rw [hb]; positivity
  let t := energy β e U / (2304 * s)
  have ht : t * (2304 * s) = energy β e U := div_mul_cancel₀ _ (by positivity)
  have he (z : G) : response β e U z ≤ 1 / 6 * Real.exp t := by
    obtain ⟨hr, hx, hd, hd'⟩ := local_estimate h hβ.le e U z
    by_cases hh : energy β e U ≤ 6 * β
    · have hr' : response β e U z ≤ 1 / 3 := by
        apply le_of_mul_le_mul_left _ hβ
        linarith only [hd', mul_le_mul_of_nonneg_right hh hr]
      have h1 : 0 ≤ t := div_nonneg hd (by positivity)
      have h2 : 2304 * s ≤ β := by nlinarith [mul_le_mul_of_nonneg_right hs hs'.le]
      apply le_of_mul_le_mul_left _ hβ
      linarith only [hd', mul_le_mul_of_nonneg_left hr' hd, ht,
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hβ.le,
        mul_le_mul_of_nonneg_left h2 h1, hd]
    · have ht' : 6 * (2304 * s) ≤ t := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (2304 : ℝ) * s)
        linarith only [hb, ht, hh]
      have h2 := pow_le_pow_left₀ (by positivity) ht' 2
      have hm := Real.pow_div_factorial_le_exp t (by linarith) 2
      norm_num at hm
      linarith only [hm, hx, h2, hb, hβ]
  have hm : |mixed β e U w v| ≤ 1 / 6 * Real.exp t := by
    linarith only [mixed_le hβ.le e U w v, he w, he v]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs, mul_pow, sq (Real.exp _), ← Real.exp_add] at hsq
  have ht' : t + t = energy β e U / (1152 * s) := by
    apply (eq_div_iff (by positivity : (1152 : ℝ) * s ≠ 0)).mpr
    linarith only [ht]
  exact hsq.trans_eq (by rw [ht']; norm_num)

/-- The coupling threshold is independent of all four dimensions, the number
and placement of links, and both fields of trace directions. -/
theorem arbitrary_link_product :
    ∀ᶠ β : ℝ in atTop, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (n : Fin 4 → ℕ),
      (∀ i, N i = 2 * n i) → ∀ (T : Finset (Link4D N))
      (w v : Link4D N → (Link4D N → G) → G),
      (∀ e, Continuous (w e)) → (∀ e, Continuous (v e)) →
      ymExpect4D G χ β N (fun U ↦ (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2) ≤
        (7 / 180) ^ T.card := by
  filter_upwards [price_eventually, eventually_ge_atTop 1] with β hp hβ
  obtain ⟨s, hs, hb, hp⟩ := hp
  intro N _ n hn T w v hw hv
  have h : ∀ i, 2 ≤ N i := fun i ↦ by
    have := NeZero.pos (N i)
    have := hn i
    omega
  have hf : Continuous (fun U ↦ (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2) :=
    (continuous_finsetProd _ fun e _ ↦ mixed_cont β e (hw e) (hv e)).pow 2
  have hg : Continuous (fun U ↦ Real.exp ((∑ e ∈ T, energy β e U) / (1152 * s))) :=
    ((continuous_finsetSum _ fun e _ ↦ energy_cont h β e).div_const _).rexp
  have he (U : Link4D N → G) :
      (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2 ≤
      (1 / 36) ^ T.card * Real.exp ((∑ e ∈ T, energy β e U) / (1152 * s)) := by
    rw [← prod_pow, sum_div, Real.exp_sum, ← Finset.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun e _ ↦ sq_nonneg _) (fun e _ ↦ arbitrary_response h hs hb e U _ _)
  have hu := ymExpect4D_mono G chi_ct β N
    (F' := fun U ↦ (1 / 36) ^ T.card * Real.exp ((∑ e ∈ T, energy β e U) / (1152 * s)))
    hf (continuous_const.mul hg) he
  rw [ymExpect4D_const_mul] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (discounted n hn h hβ T hs hp)
    (by positivity : 0 ≤ (1 / 36 : ℝ) ^ T.card)).trans ?_)
  rw [← mul_pow]
  norm_num

/-- Up to five choices per step are allowed. Products in different summands may
share any number of links. Their mixed responses are evaluated on the same field. -/
theorem arbitrary_link_sum :
    ∀ᶠ β : ℝ in atTop, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (n : Fin 4 → ℕ),
      (∀ i, N i = 2 * n i) → ∀ k m : ℕ, m ≤ 5 ^ k →
      ∀ (T : Fin m → Finset (Link4D N)), (∀ j, k ≤ (T j).card) →
      ∀ (w v : Fin m → Link4D N → (Link4D N → G) → G),
      (∀ j e, Continuous (w j e)) → (∀ j e, Continuous (v j e)) →
      ymExpect4D G χ β N (fun U ↦
        (∑ j, ∏ e ∈ T j, mixed β e U (w j e U) (v j e U)) ^ 2) ≤ (35 / 36) ^ k := by
  filter_upwards [arbitrary_link_product] with β hp
  intro N _ n hn k m hm T ht w v hw hv
  let F (j : Fin m) (U : Link4D N → G) := ∏ e ∈ T j, mixed β e U (w j e U) (v j e U)
  have hf (j) : Continuous (F j) :=
    continuous_finsetProd _ fun e _ ↦ mixed_cont β e (hw j e) (hv j e)
  have hb (j) : ymExpect4D G χ β N (fun U ↦ F j U ^ 2) ≤ (7 / 180) ^ k :=
    (hp n hn (T j) (w j) (v j) (hw j) (hv j)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (ht j))
  have hu := ymExpect4D_mono G chi_ct β N
    (F := fun U ↦ (∑ j, F j U) ^ 2)
    (F' := fun U ↦ (m : ℝ) * ∑ j, F j U ^ 2)
    ((continuous_finsetSum _ fun j _ ↦ hf j).pow 2)
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hf j).pow 2)) (fun U ↦ by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, card_univ,
        Fintype.card_fin, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) (fun j ↦ F j U))
  rw [ymExpect4D_const_mul, ymExpect4D_sum chi_ct β _ (fun j U ↦ F j U ^ 2)
    (fun j _ ↦ (hf j).pow 2)] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ ↦ hb j)
    (Nat.cast_nonneg m)).trans ?_)
  have hm' : (m : ℝ) ≤ 5 ^ k := by exact_mod_cast hm
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2)
    (by positivity : (0 : ℝ) ≤ (7 / 180) ^ k)).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm k, pow_mul, ← mul_pow]
  norm_num

end Aperanton.WilsonConditionalResponse
