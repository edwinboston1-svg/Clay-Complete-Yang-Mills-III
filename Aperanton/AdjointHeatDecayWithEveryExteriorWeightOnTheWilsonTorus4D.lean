/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D

/-!
# Adjoint heat decay at fixed exterior data

A nonnegative exterior weight passes unchanged through the two private link
integrals on each square. Only the sites in the propagation region require
noncommuting plaquettes. Cut off the initial field at the backwards reach
of the observation and use the local Dirichlet estimate at every forward
step. The estimate for the terminal term uses the size of this region
and is proportional to the mean of the weight, even for weights of
arbitrarily small support.
-/

namespace Aperanton.AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
open Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D

open Aperanton.Psychrotes (linkMul)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (even_overlap)

open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (heatStep)
set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)
local notation "hol" => plaquetteHolonomy4D

variable [∀ i, NeZero (N i)]

section Pairs

variable {ι : Type*}

theorem weighted_pairs (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    {H : Ω → ℝ} (hc : Continuous H) (hn : ∀ U, 0 ≤ H U)
    {s : Finset ι} {p q : ι → Plaquette4D N} (hs : privatePair s p q)
    (hw : ∀ i ∈ s, Free (pivot (p i)) H ∧ Free (pivot (q i)) H) :
    E t N (fun U ↦ H U * ∏ i ∈ s, Real.exp (-pairScore (p i) (q i) t U)) ≤
      (3041/3042 : ℝ)^s.card * E t N H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsub : s ⊆ insert i s := subset_insert _ _
    have h' := hs i (mem_insert_self _ _)
    have hs' : privatePair s p q := fun j hj ↦
      ⟨(hs j (hsub hj)).1,fun k hk ↦ (hs j (hsub hj)).2 k (hsub hk)⟩
    let F : Ω → ℝ := fun U ↦ H U * ∏ j ∈ s, Real.exp (-pairScore (p j) (q j) t U)
    have both (e : Link4D N) (hf : Free e H) (he : ∀ j ∈ s, i ≠ j →
        p j ∉ linkStaplePlaquettes N e ∧ q j ∉ linkStaplePlaquettes N e) : Free e F := by
      intro g U
      refine congrArg₂ (· * ·) (hf g U) (prod_congr rfl fun j hj ↦ ?_)
      obtain ⟨hp,hq⟩ := he j hj (fun h ↦ hi (h.symm ▸ hj))
      have hp' : hol (linkMul e g U) (p j) = hol U (p j) := free_hol e hp g U
      have hq' : hol (linkMul e g U) (q j) = hol U (q j) := free_hol e hq g U
      rw [pairScore,hp',hq',pairScore]
    obtain ⟨wp,wq⟩ := hw i (mem_insert_self _ _)
    have hp := both (pivot (p i)) wp (fun j hj h ↦ (h'.2 j (hsub hj) h).1)
    have hq := both (pivot (q i)) wq (fun j hj h ↦ (h'.2 j (hsub hj) h).2)
    have hf : ∀ U, 0 ≤ F U := fun U ↦ mul_nonneg (hn U)
      (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hd : Continuous F := hc.mul (continuous_finsetProd _ fun j _ ↦
      Real.continuous_exp.comp (pair_cont ht (p j) (q j)).neg)
    have h := pair_integral hN ht h'.1 hp hq hf hd
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    simp_rw [mul_comm (Real.exp (-pairScore (p i) (q i) t _)),← mul_assoc (H _)]
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (ih hs' fun j hj ↦ hw j (hsub hj)) (by norm_num))

end Pairs

def OffLinks (r : Λ → ℕ) (b : ℕ) (H : Ω → ℝ) :=
  ∀ (x : Λ), r x ≤ b → ∀ i, Free (x,i) H

omit [∀ i, NeZero (N i)] in
theorem forward {r : Λ → ℕ} (hr : Radius r) (x : Λ) (i : Fin 4) (n : ℕ) :
    r (x + n • unitStep i) ≤ r x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    have h := hr.neg (x + n • unitStep i + unitStep i) i
    rw [add_sub_cancel_right] at h
    omega

omit [∀ i, NeZero (N i)] in
theorem patch_inside {r : Λ → ℕ} (hr : Radius r) (x : Λ) {k : ℕ} {i : Cell}
    (hi : i ∈ grid k) : r (atCell row x i) ≤ r x + 2*k := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  rw [mem_range] at ha hb
  unfold atCell
  have h := forward hr (x + i.1 • unitStep row.a) row.c i.2
  have := forward hr x row.a i.1
  omega

theorem weighted_patch (hN : ∀ i, 2 ≤ N i) {k : ℕ} (hk : ∀ i, k ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) {H : Ω → ℝ} (hc : Continuous H) (hn : ∀ U, 0 ≤ H U)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hw : OffLinks r (b + 2 * k) H)
    {x : Λ} (hx : r x ≤ b) :
    E t N (fun U ↦ H U * patch k t x U) ≤
      Real.exp (-(k : ℝ)^2 / 6084) * E t N H := by
  have h := weighted_pairs hN ht hc hn (private_grid hk x) (fun i hi ↦ by
    have hh := hw _ ((patch_inside hr x hi).trans (Nat.add_le_add_right hx _))
    exact ⟨hh row.a,hh col.a⟩)
  have hu : 3041 / 3042 ≤ Real.exp (-(1 : ℝ) / 3042) := by
    linarith only [Real.add_one_le_exp (-(1 : ℝ) / 3042)]
  rw [grid_card] at h
  have hp := pow_le_pow_left₀ (by norm_num) hu (k^2)
  rw [← Real.exp_nat_mul,Nat.cast_pow] at hp
  have hm := ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t N hn
  unfold patch
  simp_rw [← sum_neg_distrib,Real.exp_sum,mul_left_comm (H _)
    (Real.exp ((k : ℝ)^2 / 6084))]
  rw [ymExpect4D_const_mul]
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_) hm
  rw [← Real.exp_add]
  congr 1
  ring

def region (r : Λ → ℕ) (b : ℕ) := univ.filter (fun x ↦ r x ≤ b)

def risk (r : Λ → ℕ) (b k : ℕ) (t : ℝ) (U : Ω) :=
  ∑ x ∈ region r b, patch k t x U

theorem risk_cont (r : Λ → ℕ) (b k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (risk r b k t) :=
  continuous_finsetSum _ fun x _ ↦ patch_cont k ht x

theorem risk_nn (r : Λ → ℕ) (b k : ℕ) (t : ℝ) (U : Ω) : 0 ≤ risk r b k t U :=
  sum_nonneg fun _ _ ↦ patch_nn _ _ _ _

theorem weighted_risk (hN : ∀ i, 2 ≤ N i) {j : ℕ} (hk : ∀ i, radius j ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) {H : Ω → ℝ} (hc : Continuous H) (hn : ∀ U, 0 ≤ H U)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hw : OffLinks r (b + 2 * radius j) H) :
    E t N (fun U ↦ H U * risk r b (radius j) t U) ≤
      (region r b).card * Real.exp (-30 * j) * E t N H := by
  unfold risk
  simp_rw [mul_sum]
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t (region r b)
    (fun x U ↦ H U * patch (radius j) t x U) (fun x _ ↦ hc.mul (patch_cont _ ht x))]
  refine (sum_le_sum fun x hx ↦
    weighted_patch hN hk ht hc hn hr hw (mem_filter.mp hx).2).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have hm := ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t N hn
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hm
  rw [radius]
  push_cast
  linarith only [side_lower j,Nat.cast_nonneg (α := ℝ) j]

def Within (r : Λ → ℕ) (b : ℕ) (X : Y) := ∀ x, b < r x → X x = 0

omit [∀ i, NeZero (N i)] in
theorem within_step {r : Λ → ℕ} (hr : Radius r) (U : Ω)
    {X : Y} {b : ℕ} (hx : Within r b X) : Within r (b+1) (heatStep U 0 X) := by
  intro x ht
  exact step_zero U x (hx x (by omega)) (fun i ↦ hx _ (by have := hr.pos x i; omega))
    (fun i ↦ hx _ (by have := hr.neg x i; omega))

omit [∀ i, NeZero (N i)] in
theorem within_evolve {r : Λ → ℕ} (hr : Radius r) (U : Ω)
    {X : Y} {b : ℕ} (hx : Within r b X) (n : ℕ) :
    Within r (b+n) (evolve U 0 n X) := by
  induction n with
  | zero => simpa only [evolve_zero,Nat.add_zero] using hx
  | succ n ih =>
    rw [evolve_succ,← Nat.add_assoc]
    exact within_step hr U ih

theorem local_coercive {U : Ω} {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k)
    {r : Λ → ℕ} {b : ℕ} (h : risk r b k t U < 1)
    {X : Y} (hx : Traceless X) (hw : Within r b X) :
    mass X ≤ price k t * energy U 0 X := by
  let W (i : Cell) (x : Λ) := localPair U t (atCell row x i) * ‖X x‖ ^ 2
  have he (x : Λ) : (k : ℝ)^2 * ‖X x‖^2 ≤ 6084 * ∑ i ∈ grid k, W i x := by
    by_cases hxb : b < r x
    · simp [W,hw x hxb]
    have hi : x ∈ region r b := mem_filter.mpr ⟨mem_univ _,le_of_not_gt hxb⟩
    have hp : patch k t x U < 1 := lt_of_le_of_lt
      (single_le_sum (f := fun y ↦ patch k t y U) (fun _ _ ↦ patch_nn _ _ _ _) hi) h
    rw [patch,← Real.exp_add,Real.exp_lt_one_iff] at hp
    have hl : (k : ℝ)^2 ≤ 6084 * ∑ i ∈ grid k, localPair U t (atCell row x i) := by
      linarith only [hp]
    have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖X x‖)
    rw [mul_assoc,sum_mul] at hh
    exact hh
  have h₁ := sum_le_sum (s := univ) fun x _ ↦ he x
  rw [← mul_sum,← mul_sum,sum_comm (s := univ) (t := grid k)] at h₁
  have h₂ := sum_le_sum (s := grid k) fun i hi ↦ cell_weight U hx ht hi
  rw [sum_const,grid_card,nsmul_eq_mul,Nat.cast_pow] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)^2 by positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans ?_)
  unfold price
  exact le_of_eq (by ring)

theorem local_decay {U : Ω} {j : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (h : risk r b (radius j) t U < 1)
    {X : Y} (hx : Traceless X) {a : ℕ} (hw : Within r a X) {n : ℕ} (hn : a + n ≤ b) :
    mass (evolve U 0 n X) ≤ Real.exp (-rateAt j t * n) * mass X := by
  induction n with
  | zero => simp [evolve_zero]
  | succ n ih =>
    have hz := pure_evolve U n hx
    have hy : Within r b (evolve U 0 n X) :=
      fun x hh ↦ within_evolve hr U hw n x (by omega)
    have hc := price_pos (radius j) ht
    have he : rateAt j t * mass (evolve U 0 n X) ≤ energy U 0 (evolve U 0 n X) / 16 := by
      rw [rateAt,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [local_coercive ht (radius_pos j) h hz hy]
    rw [evolve_succ,Nat.cast_succ,mul_add,mul_one,add_comm,Real.exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le)
    linarith only [dissipation4 U 0 (evolve U 0 n X),he,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-rateAt j t))
        (mass_nn (evolve U 0 n X))]

def factor (r : Λ → ℕ) (b j : ℕ) (t : ℝ) (U : Ω) :=
  Real.exp (-30 * j) + risk r b (radius j) t U

theorem factor_nn (r : Λ → ℕ) (b j : ℕ) (t : ℝ) (U : Ω) : 0 ≤ factor r b j t U :=
  add_nonneg (Real.exp_pos _).le (risk_nn _ _ _ _ _)

theorem local_terminal (U : Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {r : Λ → ℕ} (hr : Radius r) {X : Y} (hx : Traceless X)
    {a b : ℕ} (hw : Within r a X) (hn : a + depth j t ≤ b) :
    mass (evolve U 0 (depth j t) X) ≤ factor r b j t U * mass X := by
  by_cases h : 1 ≤ risk r b (radius j) t U
  · exact (evolve_mass _ _ _ _).trans (le_mul_of_one_le_left (mass_nn _)
      (h.trans (le_add_of_nonneg_left (Real.exp_pos _).le)))
  exact (local_decay ht hr (lt_of_not_ge h) hx hw hn).trans (mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (deep ht)).trans (le_add_of_nonneg_right (risk_nn _ _ _ _ _)))
    (mass_nn X))

omit [∀ i, NeZero (N i)] in
theorem inner_zero {r : Λ → ℕ} (hr : Radius r) (U : Ω) {X : Y}
    {a : ℕ} (hw : ∀ x, r x ≤ a → X x = 0) (n : ℕ) {x : Λ} (hx : r x + n ≤ a) :
    evolve U 0 n X x = 0 := by
  induction n generalizing x with
  | zero => rw [evolve_zero]; exact hw x (by omega)
  | succ n ih =>
    rw [evolve_succ]
    refine step_zero U x (ih (by omega)) (fun i ↦ ih ?_) (fun i ↦ ih ?_)
    · have h := hr.neg (x + unitStep i) i
      rw [add_sub_cancel_right] at h
      omega
    have h := hr.pos (x - unitStep i) i
    rw [sub_add_cancel] at h
    omega

def restrictField (r : Λ → ℕ) (a : ℕ) (X : Y) : Y :=
  fun x ↦ if r x ≤ a then X x else 0

omit [∀ i, NeZero (N i)] in
theorem restrict_evolve {r : Λ → ℕ} (hr : Radius r) (U : Ω) (X : Y)
    {a : ℕ} (n : ℕ) {x : Λ} (hx : r x + n ≤ a) :
    evolve U 0 n (restrictField r a X) x = evolve U 0 n X x := by
  have hh : ∀ y, r y ≤ a → (restrictField r a X - X) y = 0 :=
    fun y hy ↦ by simp [restrictField,hy]
  have he := inner_zero hr U hh n hx
  rwa [map_sub,Pi.sub_apply,sub_eq_zero] at he

theorem restrict_cost (r : Λ → ℕ) {a b : ℕ} (hab : a ≤ b)
    {X : Y} (hx : ∀ x, ‖X x‖ ^ 2 ≤ 1) : mass (restrictField r a X) ≤ (region r b).card := by
  have hh : mass (restrictField r a X) =
      ∑ x ∈ region r b, ‖restrictField r a X x‖ ^ 2 := by
    unfold mass
    refine (sum_subset (subset_univ _) fun x _ h ↦ ?_).symm
    have he : ¬ r x ≤ a := fun he ↦ h (mem_filter.mpr ⟨mem_univ _,he.trans hab⟩)
    simp [restrictField,he]
  rw [hh]
  refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) fun x _ ↦ ?_).trans_eq (by simp)
  by_cases h : r x ≤ a
  · simpa [restrictField,h] using hx x
  simp [restrictField,h]

variable (z : Site4D N)

theorem local_boundary (U : Ω) (i l : Fin 4) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + 3 * depth j t ≤ b) :
    |boundary z i l (depth j t + depth j t) U| ≤
      (region r b).card * factor r b j t U := by
  let a := r z + (depth j t + depth j t)
  let X := restrictField r a (magnetic U i l)
  have he : mass X ≤ (region r b).card := by
    refine restrict_cost r (show a ≤ b by unfold a; omega) ?_
    intro x
    nlinarith only [magnetic_square U i l x,sq_nonneg (lossAt U i l x - 2)]
  have hx : Traceless X := by
    intro x
    unfold X restrictField
    split
    · exact magnetic_pure U i l x
    rfl
  have hw : Within r a X := fun x h ↦ by simp [X,restrictField,not_le.mpr h]
  have hp : Within r a (pin z X) := by
    intro x h
    have hn : x ≠ z := by intro hh; subst x; unfold a at h; omega
    simp [pin_val,spike,hn]
  have ha : a + depth j t ≤ b := by unfold a; omega
  have hx' := (local_terminal U j ht hr hx hw ha).trans
    (mul_le_mul_of_nonneg_left he (factor_nn _ _ _ _ _))
  have hp' := (local_terminal U j ht hr (pin_pure z hx) hp ha).trans
    (mul_le_mul_of_nonneg_left ((pin_mass z X).trans he) (factor_nn _ _ _ _ _))
  have hh := (overlap U (pin z X) X (depth j t)).trans (add_le_add hp' hx')
  have hz : X z = magnetic U i l z := ite_eq_left (show r z ≤ a by unfold a; omega)
  have hm : evolve U 0 (depth j t + depth j t) X z =
      evolve U 0 (depth j t + depth j t) (magnetic U i l) z :=
    restrict_evolve hr U _ _ le_rfl
  rw [pin_val,spike_pair,hz,hm] at hh
  unfold boundary
  linarith only [hh]

theorem local_returns (U : Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + depth j t ≤ b) :
    |returns z (depth j t + depth j t) U| ≤ 3 * factor r b j t U := by
  unfold returns
  simp_rw [even_overlap]
  rw [abs_of_nonneg (sum_nonneg (fun _ _ ↦ mass_nn _))]
  have he (a : Fin 3) : Traceless (pauli (z,a)) := vector_pure (fun _ ↦ 1) z a
  have hw (a : Fin 3) : Within r (r z) (pauli (z,a)) := by
    intro x h
    have hn : x ≠ z := by intro hh; subst x; omega
    change spike z _ x = 0
    simp [spike,hn]
  refine (sum_le_sum fun a _ ↦ local_terminal U j ht hr (he a) (hw a) hb).trans_eq ?_
  have ha (a : Fin 3) : mass (pauli (z,a)) = 1 := vector_mass (fun _ ↦ 1) z a
  simp_rw [ha,mul_one]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem local_remnant (U : Ω) (j : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + 3 * depth j t ≤ b) :
    |remnant z (depth j t + depth j t) t U| ≤
      (6 * (region r b).card + 9) * factor r b j t U := by
  have ht' : 0 ≤ t := by linarith
  have hp := factor_nn r b j t U
  have ha : |(2 * t)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  unfold remnant
  refine (abs_sub _ _).trans ?_
  let n := depth j t + depth j t
  have hx : |∑ p : Plane, boundary z p.val.1 p.val.2 n U| ≤
      6 * (region r b).card * factor r b j t U := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
      local_boundary z U p.val.1 p.val.2 j ht' hr hb).trans_eq ?_)
    rw [sum_planes]
    ring
  have hy : |(2 * t)⁻¹ * (3 * returns z n U)| ≤ 9 * factor r b j t U := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    refine (mul_le_mul ha (mul_le_mul_of_nonneg_left
      (local_returns z U j ht' hr (b := b) (by omega)) (by norm_num))
      (by positivity) (by norm_num)).trans_eq ?_
    ring
  rw [add_mul]
  exact add_le_add hx hy

def toll (c j : ℕ) : ℝ := (6 * (c:ℝ) + 9) * (1 + c) * Real.exp (-30 * j)

theorem weighted_remnant (hN : ∀ i, 2 ≤ N i) {j : ℕ} (hk : ∀ i, radius j ≤ N i)
    {t : ℝ} (ht : 1 / 2 ≤ t) {H : Ω → ℝ} (hc : Continuous H) (hn : ∀ U, 0 ≤ H U)
    {r : Λ → ℕ} (hr : Radius r) {b : ℕ} (hb : r z + 3 * depth j t ≤ b)
    (hw : OffLinks r (b + 2 * radius j) H) :
    E t N (fun U ↦ H U * |remnant z (depth j t + depth j t) t U|) ≤
      toll (region r b).card j * E t N H := by
  have ht' : 0 ≤ t := by linarith
  have hχ := continuous_charPlaq G su2FundRep
  let c := 6 * ((region r b).card:ℝ) + 9
  have ha : Continuous (fun U : Ω ↦ Real.exp (-30 * j) * H U) := continuous_const.mul hc
  have hd : Continuous (fun U : Ω ↦ H U * risk r b (radius j) t U) :=
    hc.mul (risk_cont _ _ _ ht')
  have hg : Continuous (fun U : Ω ↦ c *
      (Real.exp (-30 * j) * H U + H U * risk r b (radius j) t U)) :=
    continuous_const.mul (ha.add hd)
  refine (ymExpect4D_mono G hχ t N (hc.mul (remnant_cont z _ _).abs) hg ?_).trans ?_
  · intro U
    refine (mul_le_mul_of_nonneg_left (local_remnant z U j ht hr hb) (hn U)).trans_eq ?_
    unfold factor c
    ring
  rw [ymExpect4D_const_mul,ymExpect4D_add G hχ t N ha hd,ymExpect4D_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (weighted_risk hN hk ht' hc hn hr hw)) (show 0 ≤ c by unfold c; positivity)).trans_eq ?_
  unfold toll c
  ring

end
end Aperanton.AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D
