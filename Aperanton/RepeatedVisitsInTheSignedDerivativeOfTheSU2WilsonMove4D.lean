/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.UniformDecayOfTheFullSignedSU2WilsonMoveDerivativeOnSetsOfLinks4D

/-!
# Products of Wilson move derivatives with repeated links

Each visit can use its own continuous closing field. Count the local energy
once per visit, then use the maximum multiplicity to compare with the energy
of the set of links. For each fixed bound on that multiplicity the same
large-coupling rate holds per visit. Only the threshold changes.

The L² norms of the sums of absolute products over exponentially many paths
are summable in the length, even if the torus varies with the length.
The test paths need no independence. This does not represent the derivative
of an iterated resampling as a path sum.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonRepeatedResponse

open Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
open Aperanton.WilsonConditionalResponse Aperanton.WilsonTraceDerivative
open Aperanton.CarrierSmallBallRate4D (carrierRateConst)
open Aperanton.Peristrophe (ymExpect4D_sum)
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy)
open private energy_cont from
  Aperanton.ProductsOfConditionalTraceResponsesAcrossAnInteractingSU2WilsonCut4D
open private scaleCost discounted chi_ct from
  Aperanton.MeanSquareContractionOfProductsOnArbitrarySetsOfWilsonLinksAtLargeCoupling4D
open private star_cont star_point from
  Aperanton.UniformDecayOfTheFullSignedSU2WilsonMoveDerivativeOnSetsOfLinks4D

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

/-- Bound the multiplicity of a list of links indexed by a finite set. -/
def Visits {ι : Type} {N : Fin 4 → ℕ} (D : ℕ) (T : Finset ι)
    (e : ι → Link4D N) : Prop :=
  ∀ a, (T.filter fun i ↦ e i = a).card ≤ D

private lemma count_energy {ι : Type} {N : Fin 4 → ℕ} {T : Finset ι}
    {e : ι → Link4D N} {D : ℕ} (h : Visits D T e)
    (f : Link4D N → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ i ∈ T, f (e i) ≤ ((D : ℝ) + 1) * ∑ a ∈ T.image e, f a := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := T) (t := T.image e)
    (g := e) (fun _ ↦ mem_image_of_mem e) f, Finset.mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (h a)).trans
    (le_add_of_nonneg_right zero_le_one)) (hf a)

private lemma price_eventually (C : ℝ) (hC : 0 < C) :
    ∀ᶠ β : ℝ in atTop, ∃ s : ℝ, 1 ≤ s ∧ β = (C * s) ^ 4 ∧
      Real.exp (-s) * scaleCost β ≤ 1 / 5 := by
  let K := 24 * ((1 + |carrierRateConst 2|) * (C ^ 4) ^ 64) ^ 6
  have ht : Tendsto (fun β : ℝ ↦ Real.sqrt (Real.sqrt β) / C) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).atTop_div_const hC
  have hu := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * 64 * 6)).comp ht).const_mul K
  filter_upwards [eventually_ge_atTop 0, ht.eventually (eventually_ge_atTop 1),
    hu.eventually (gt_mem_nhds (by norm_num : K * 0 < (1 : ℝ) / 5))] with β hb hs hv
  let s := Real.sqrt (Real.sqrt β) / C
  have he : β = (C * s) ^ 4 := by
    unfold s
    rw [mul_div_cancel₀ _ hC.ne', show 4 = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg β), Real.sq_sqrt hb]
  refine ⟨s, hs, he, ?_⟩
  change K * (s ^ (4 * 64 * 6) * Real.exp (-s)) < 1 / 5 at hv
  refine le_trans (le_of_eq ?_) hv.le
  rw [he]
  unfold scaleCost K
  rw [mul_pow C, mul_pow (C ^ 4), ← mul_assoc (1 + |carrierRateConst 2|),
    mul_pow ((1 + |carrierRateConst 2|) * _), pow_mul s, pow_mul s]
  ac_rfl

/-- The exponent counts visits, including repeated traversals of a link. -/
theorem star_product_rate (D : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (n : Fin 4 → ℕ),
      (∀ i, N i = 2 * n i) → ∀ {ι : Type} (T : Finset ι) (e : ι → Link4D N),
      Visits D T e → ∀ (w : ι → (Link4D N → G) → G), (∀ i, Continuous (w i)) →
      ymExpect4D G χ β N (fun U ↦ (∏ i ∈ T, starResponse β (e i) U (w i U)) ^ 2) ≤
        ((7 / 5) * 2304 ^ 2 / Real.sqrt β) ^ T.card := by
  let d := (D : ℝ) + 1
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg D)
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  filter_upwards [price_eventually (2304 * d) (by positivity),
    eventually_ge_atTop 1] with β hp hβ
  obtain ⟨s, hs, hb, hp⟩ := hp
  have hs' : 0 < s := by linarith
  let r := d * s
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hd hs
  have hr' : 0 < r := by linarith
  rw [mul_assoc] at hb
  intro N _ n hn ι T e he w hw
  have h : ∀ i, 2 ≤ N i := fun i ↦ by
    have := NeZero.pos (N i)
    have := hn i
    omega
  let A := T.image e
  have hf : Continuous (fun U ↦ (∏ i ∈ T, starResponse β (e i) U (w i U)) ^ 2) :=
    (continuous_finsetProd _ fun i _ ↦ star_cont h β (e i) (hw i)).pow 2
  have hg : Continuous (fun U ↦ Real.exp ((∑ a ∈ A, energy β a U) / (1152 * s))) :=
    ((continuous_finsetSum _ fun a _ ↦ energy_cont h β a).div_const _).rexp
  have hpt (U : Link4D N → G) :
      (∏ i ∈ T, starResponse β (e i) U (w i U)) ^ 2 ≤
      ((1 / r) ^ 2) ^ T.card * Real.exp ((∑ a ∈ A, energy β a U) / (1152 * s)) := by
    have hc : ∑ i ∈ T, energy β (e i) U ≤ d * ∑ a ∈ A, energy β a U :=
      count_energy he (fun a ↦ energy β a U)
        (fun a ↦ (local_estimate h (by linarith : 0 ≤ β) a U 1).2.2.1)
    refine le_trans (b := ((1 / r) ^ 2) ^ T.card *
      Real.exp ((∑ i ∈ T, energy β (e i) U) / (1152 * r))) ?_ ?_
    · rw [← prod_pow, sum_div, Real.exp_sum, ← Finset.prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦ star_point h hr hb (e i) U _)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [show 1152 * r = d * (1152 * s) by unfold r; ring, ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hd').mpr (hc.trans_eq (mul_comm _ _)))
        (by positivity)
  have hu := ymExpect4D_mono G chi_ct β N
    (F' := fun U ↦ ((1 / r) ^ 2) ^ T.card * Real.exp ((∑ a ∈ A, energy β a U) / (1152 * s)))
    hf (continuous_const.mul hg) hpt
  rw [ymExpect4D_const_mul] at hu
  have hm := (discounted n hn h hβ A hs hp).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7 / 5) (show A.card ≤ T.card from card_image_le))
  refine hu.trans ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ ((1 / r) ^ 2) ^ T.card)).trans ?_)
  rw [← mul_pow]
  have hsq : Real.sqrt β = (2304 * r) ^ 2 := by
    rw [hb, show 4 = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
  rw [hsq]
  apply le_of_eq
  congr 1
  field_simp

theorem star_product (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (n : Fin 4 → ℕ),
      (∀ i, N i = 2 * n i) → ∀ {ι : Type} (T : Finset ι) (e : ι → Link4D N),
      Visits D T e → ∀ (w : ι → (Link4D N → G) → G), (∀ i, Continuous (w i)) →
      ymExpect4D G χ β N (fun U ↦ (∏ i ∈ T, starResponse β (e i) U (w i U)) ^ 2) ≤
        ε ^ T.card := by
  have ht : Tendsto (fun β : ℝ ↦ (7 / 5) * 2304 ^ 2 / Real.sqrt β) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [star_product_rate D, ht.eventually (gt_mem_nhds hε)] with β h hlt
  intro N _ n hn ι T e he w hw
  exact (h n hn T e he w hw).trans (pow_le_pow_left₀ (by positivity) hlt.le _)

/-- The product of the actual signed conditional derivatives at zero tilt. -/
theorem move_derivative_product (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)],
      (∀ i, N i = 2 * M i) → ∀ {ι : Type} (T : Finset ι) (e : ι → Link4D N),
      Visits D T e → ∀ (w : ι → (Link4D N → G) → G), (∀ i, Continuous (w i)) →
      ymExpect4D G χ β N (fun U ↦
        (∏ i ∈ T, deriv (fun t ↦ first (moving β (e i) U
          (moveEnergy M χ β) t) (w i U) / 2) 0) ^ 2) ≤ ε ^ T.card := by
  filter_upwards [star_product D hε] with β h
  intro N M _ _ hn ι T e he w hw
  simp_rw [fun i U ↦ (derivative_move_zero hn β (e i) U (w i U)).deriv]
  exact h M hn T e he w hw

/-- Sum the absolute products over the indicated length-k test paths.
All paths are evaluated on the same interacting field. -/
def pathSum {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (β : ℝ) {k m : ℕ}
    (e : Fin m → Fin k → Link4D N) (w : Fin m → Fin k → (Link4D N → G) → G)
    (U : Link4D N → G) : ℝ :=
  ∑ j, |∏ i, deriv (fun t ↦ first (moving β (e j i) U
    (moveEnergy M χ β) t) (w j i U) / 2) 0|

/-- Any fixed exponential growth of the number of test paths is allowed. -/
theorem move_path_bound (D B : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ β : ℝ in atTop, ∀ {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)],
      (∀ i, N i = 2 * M i) → ∀ {k m : ℕ}, m ≤ B ^ k →
      ∀ (e : Fin m → Fin k → Link4D N), (∀ j, Visits D univ (e j)) →
      ∀ (w : Fin m → Fin k → (Link4D N → G) → G), (∀ j i, Continuous (w j i)) →
      Real.sqrt (ymExpect4D G χ β N (fun U ↦ pathSum M β e w U ^ 2)) ≤ q ^ k := by
  let b := (B : ℝ) + 1
  have hb : 0 < b := by unfold b; positivity
  let c := (q / b) ^ 2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [star_product D hc] with β hp
  intro N M _ _ hn k m hm e he w hw
  have h : ∀ i, 2 ≤ N i := fun i ↦ by
    have := NeZero.pos (N i)
    have := hn i
    omega
  let F (j : Fin m) (U : Link4D N → G) := |∏ i, starResponse β (e j i) U (w j i U)|
  have hf (j) : Continuous (F j) :=
    (continuous_finsetProd _ fun i _ ↦ star_cont h β (e j i) (hw j i)).abs
  have hF (j) : ymExpect4D G χ β N (fun U ↦ F j U ^ 2) ≤ c ^ k := by
    simpa only [F, sq_abs, card_univ, Fintype.card_fin] using
      hp M hn univ (e j) (he j) (w j) (hw j)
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
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold pathSum
  simp_rw [fun j i U ↦ (derivative_move_zero hn β (e j i) U (w j i U)).deriv]
  refine hu.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ ↦ hF j)
    (Nat.cast_nonneg m)).trans ?_)
  have hm' : (m : ℝ) ≤ b ^ k := by
    refine le_trans (b := (B : ℝ) ^ k) (by exact_mod_cast hm) ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg B) (le_add_of_nonneg_right zero_le_one) _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2)
    (by positivity : (0 : ℝ) ≤ c ^ k)).trans_eq ?_
  unfold c
  rw [← pow_mul, Nat.mul_comm k, pow_mul, ← mul_pow, ← mul_pow,
    mul_div_cancel₀ _ hb.ne', ← pow_mul, Nat.mul_comm 2, pow_mul]

/-- The sum over lengths converges for paths on any sequence of even tori. -/
theorem move_path_summable (D B : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ {N M : ℕ → Fin 4 → ℕ}
      [∀ k i, NeZero (N k i)] [∀ k i, NeZero (M k i)],
      (∀ k i, N k i = 2 * M k i) → ∀ (m : ℕ → ℕ), (∀ k, m k ≤ B ^ k) →
      ∀ (e : ∀ k, Fin (m k) → Fin k → Link4D (N k)), (∀ k j, Visits D univ (e k j)) →
      ∀ (w : ∀ k, Fin (m k) → Fin k → (Link4D (N k) → G) → G),
      (∀ k j i, Continuous (w k j i)) →
      Summable (fun k ↦ Real.sqrt (ymExpect4D G χ β (N k)
        (fun U ↦ pathSum (M k) β (e k) (w k) U ^ 2))) := by
  filter_upwards [move_path_bound D B (by norm_num : (0 : ℝ) < 1 / 2)] with β h
  intro N M _ _ hn m hm e he w hw
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
    (fun k ↦ h (hn k) (hm k) (e k) (he k) (w k) (hw k))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

end Aperanton.WilsonRepeatedResponse
