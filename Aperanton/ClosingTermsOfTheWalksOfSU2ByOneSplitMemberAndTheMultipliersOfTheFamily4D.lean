/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOneOfAFamilyOfSU2ByTheNetArrivalsWithTheConstantFifteenAndTheFirstRungFromIt4D
import Aperanton.MeanOfAFamilyOfSU2AgainstACeilingWithItsMembersSplitAlongAListOfLinks4D

/-!
# The closing terms of the walks of SU(2), by one split member and the multipliers of the family

Namespace `Aperanton.ClosingTermsByOneSplitMember4D`.

A closing term of the walks of root 2254 is the mean, against the weight of the slice, of the
square of the character of a closed walk times `linkPP` of the family that the walk leaves. Here
that mean is bounded by numbers: two ceilings and two means of families, and the mean of a
family by the product of the multipliers of its members over a second family.

* `linkPP_smul_fam`, `famMean_smul_fam`: `linkPP` and its mean of the family `λ e · G e` are the
  product of the `λ e` over all the links times those of `G`.
* `famMean_le_prod_mul`: THE FAMILY BY ITS MULTIPLIERS. If `λ e · G e − F e` is in the cone at
  every link, with `λ e ≥ 0`, the mean of `F` is at most the product of the `λ e` times the mean
  of `G`.
* `dom_derivative`: THE STEP OF A WALK KEEPS THE MULTIPLIER. If `b · H − H'` and `λ · H − Q` are
  in the cone, so is `b λ · H − Q'`. `dom_h2P_derivative`: for the weight cut at the spin one,
  `b · h2P − h2P'` is in the cone as soon as `c₁ ≤ b` and `2 c₂ ≤ b c₁`.
* `nuC_zero`, `ceilOff_le_four`, `ceilOff_compl_singleton_le`, `ceilOn_ceilOff`: the ceiling of
  a walk on a set `S` of links is `ceilOff Sᶜ p`: at most `4`, and at most `nuC 1 = 1.6105` on
  the set of one link that the walk meets once.
* `wmean_sq_linkPP_le_one_split`: ONE WALK. If the walk `p` meets the link `x` once and the
  member at `x` is `a + B` with `a ≥ 0` and `B` in the cone, the mean of
  `χ(p)² · linkPP F` is at most `4 · famMean F[x := B] + a · nuC 1 · famMean F[x := 1]`.
* `wmean_two_sq_linkPP_le_one_split`: TWO WALKS. If the first walk meets a link `y` once, the
  member at `y` is a constant, the second walk meets once a link `x` off the first walk and the
  member at `x` is `a + B`, the mean of `χ(p₁)² χ(p₂)² · linkPP F` is at most
  `4 · nuC 1 · famMean F[x := B] + a · nuC 1 · nuC 1 · famMean F[x := 1]`.

The statements on the ceilings hold on a slice of even sides at `0.32956 ≤ β ≤ 0.32957`
(`momentCeilingOff_ceilOff` of the module of the layer with the spin one at one link).

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the closing numbers `κ` that
`wmean_closSum_le_potSum` (root 2263) asks, in the form with one split member: a walk of the
sea `1 + c₁ X + c₂ S₂` multiplies the product of the multipliers by at most `β₂ = 2 c₂ / c₁` at
every step, and a closing term is at most `(nuC 1 · c₁ + 4 · 2 c₂ · d) / β₂` times that product
times the mean of the sea, `d` the density of `X` at a link of the sea.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.ClosingTermsByOneSplitMember4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.WeightsByTheNumbersOfWalks4D (offLen OnceOff)
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (nuC nuC_nonneg nuC_anti ceilOff
  ceilOff_of_onceOff ceilOff_nonneg momentCeilingOff_ceilOff)
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D
open Aperanton.MeanAgainstACeilingWithSplitMembers4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. A family by its multipliers -/

/-- `linkPP` of the family `λ e · G e` is the product of the multipliers times `linkPP` of
`G`. -/
theorem linkPP_smul_fam {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (lam : Link3D M → ℝ)
    (G : Link3D M → ℝ[X]) (V : Link3D M → SU2Group) :
    linkPP (fun e ↦ C (lam e) * G e) V = (∏ e, lam e) * linkPP G V := by
  unfold linkPP PP
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF (fun e ↦ C (lam e) * G e) (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
    (∏ e, lam e) * polyF G (fun e : Link3D M ↦ e.1) far V Finset.univ τ
  unfold polyF
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [eval_mul, eval_C]

/-- The mean of the family `λ e · G e`. -/
theorem famMean_smul_fam {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (lam : Link3D M → ℝ) (G : Link3D M → ℝ[X]) :
    famMean w (fun e ↦ C (lam e) * G e) = (∏ e, lam e) * famMean w G := by
  unfold famMean
  have e : (fun V : Link3D M → SU2Group ↦ linkPP (fun e ↦ C (lam e) * G e) V) =
      fun V ↦ (∏ e, lam e) * linkPP G V := funext fun V ↦ linkPP_smul_fam lam G V
  rw [e]
  exact wmean_const_mul w (fun _ ↦ 1) (fun V ↦ linkPP G V) (∏ e, lam e)

/-- **The family by its multipliers.** If `λ e · G e − F e` is in the cone at every link, the
mean of `F` is at most the product of the multipliers times the mean of `G`. -/
theorem famMean_le_prod_mul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) {F G : Link3D M → ℝ[X]}
    (hF : ∀ e, SNN (F e)) (hG : ∀ e, SNN (G e)) {lam : Link3D M → ℝ} (hlam : ∀ e, 0 ≤ lam e)
    (hdom : ∀ e, SNN (C (lam e) * G e - F e)) :
    famMean w F ≤ (∏ e, lam e) * famMean w G := by
  rw [← famMean_smul_fam w lam G]
  exact famMean_mono hw hw0 hF (fun e ↦ (hG e).smul (hlam e)) hdom

/-! ## Section 2. The step of a walk keeps the multiplier -/

/-- **The derivative of a member under a multiple of `H`.** If `b · H − H'` and `λ · H − Q` are
in the cone, with `λ ≥ 0`, so is `b λ · H − Q'`. -/
theorem dom_derivative {H Q : ℝ[X]} {lam b : ℝ} (hlam : 0 ≤ lam)
    (hH : SNN (C b * H - derivative H)) (h : SNN (C lam * H - Q)) :
    SNN (C (b * lam) * H - derivative Q) := by
  have h1 := (hH.smul hlam).add' h.deriv_mem
  have e : C lam * (C b * H - derivative H) + derivative (C lam * H - Q) =
      C (b * lam) * H - derivative Q := by
    rw [C_mul, derivative_sub, derivative_C_mul]
    ring
  rwa [e] at h1

/-- **The weight cut at the spin one under a multiple of itself.** With `c₁ ≤ b` and
`2 c₂ ≤ b c₁`, the polynomial `b · h2P − h2P'` is in the cone. -/
theorem dom_h2P_derivative {β b : ℝ} (hβ : 0 ≤ β) (hb1 : 2 * spinLevel 1 β ≤ b)
    (hb2 : cJ β 2 + cJ β 2 ≤ b * (2 * spinLevel 1 β)) :
    SNN (C b * h2P β - derivative (h2P β)) := by
  have hc1 : 0 ≤ 2 * spinLevel 1 β := mul_nonneg zero_le_two (spinLevel_nonneg 1 hβ)
  have hc2 := cJ_nonneg 2 hβ
  have hb : 0 ≤ b := hc1.trans hb1
  have e : C b * h2P β - derivative (h2P β) =
      C (b - 2 * spinLevel 1 β) + C (b * (2 * spinLevel 1 β) - (cJ β 2 + cJ β 2)) * X +
        C (b * cJ β 2) * sP 2 := by
    rw [h2P_eq, sP_two_eq]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_one, C_sub, C_mul, C_add, C_1]
    ring
  rw [e]
  exact ((SNN.const_mem (sub_nonneg.mpr hb1)).add'
    (SNN.X_mem.smul (sub_nonneg.mpr hb2))).add' (SNN.single (mul_nonneg hb hc2) 2)

/-! ## Section 3. The ceilings of a walk on a set of links -/

/-- The ceiling of a walk with no free link is four. -/
theorem nuC_zero : nuC 0 = 4 := by
  unfold nuC
  norm_num

/-- The ceiling of a walk off a set is at most four. -/
theorem ceilOff_le_four {M : Fin 3 → ℕ} (D : Finset (Link3D M)) (p : List (Step M)) :
    ceilOff D p ≤ 4 := by
  unfold ceilOff
  split_ifs
  · have h := nuC_anti 0 (offLen D p) (Nat.zero_le _)
    rw [nuC_zero] at h
    exact h
  · exact le_rfl

/-- The ceiling on the set of one link that the walk meets once. -/
theorem ceilOff_compl_singleton_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {x : Link3D M}
    {p : List (Step M)}
    (h1 : OnceOff ({x} : Finset (Link3D M))ᶜ p)
    (h2 : 1 ≤ offLen ({x} : Finset (Link3D M))ᶜ p) :
    ceilOff ({x} : Finset (Link3D M))ᶜ p ≤ nuC 1 := by
  rw [ceilOff_of_onceOff h1]
  exact nuC_anti 1 _ h2

/-- **The ceiling of the square of the character of a walk on a set of links**, on a slice of
even sides at the window: `ceilOff` of the walk off the complement. -/
theorem ceilOn_ceilOff {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : List (Step M))
    (S : Finset (Link3D M)) :
    CeilOn (wilsonP χ β) (fun V ↦ χ (walkVal p V) ^ 2) S (ceilOff Sᶜ p) :=
  ceilOn_of_momentCeilingOff (momentCeilingOff_ceilOff hM hβ1 hβ2 Sᶜ p)
    (fun e _ he ↦ by
      by_contra h
      exact he (Finset.mem_compl.mpr h))

/-! ## Section 4. One walk, one split member -/

/-- **One walk.** If the walk `p` meets the link `x` once and the member at `x` is `a + B`, the
mean of the square of the character of `p` times `linkPP F` is at most four times the mean of
the family with `B` at `x`, plus `a · nuC 1` times the mean of the family with `1` at `x`. -/
theorem wmean_sq_linkPP_le_one_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : List (Step M))
    {x : Link3D M} (hx1 : OnceOff ({x} : Finset (Link3D M))ᶜ p)
    (hx2 : 1 ≤ offLen ({x} : Finset (Link3D M))ᶜ p) (F : Link3D M → ℝ[X])
    (hF : ∀ e, SNN (F e)) {a : ℝ} {B : ℝ[X]} (ha : 0 ≤ a) (hB : SNN B)
    (hFx : F x = C a + B) :
    wmean (wilsonP χ β) (fun V ↦ χ (walkVal p V) ^ 2) (fun V ↦ linkPP F V) ≤
      4 * famMean (wilsonP χ β) (Function.update F x B) +
        a * (nuC 1 * famMean (wilsonP χ β) (Function.update F x 1)) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  have hΘ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p)).pow 2
  have hok : SplitOK (∅ : Finset (Link3D M)) F [(x, a, B)] := by
    rw [SplitOK]
    refine ⟨Finset.notMem_empty x, ha, hB, hFx, ?_⟩
    rw [SplitOK]
    trivial
  have h := wmean_linkPP_le_teleSum hw hΘ (fun S ↦ ceilOff Sᶜ p)
    (fun S ↦ ceilOn_ceilOff hM hβ1 hβ2 p S) [(x, a, B)] ∅ F hF
    (fun e he ↦ absurd he (Finset.notMem_empty e)) hok
  rw [teleSum, teleSum] at h
  dsimp only at h
  have hins : insert x (∅ : Finset (Link3D M)) = {x} := by simp
  rw [hins] at h
  have hfB := famMean_nonneg hw0 (snn_upd hF x hB)
  have hf1 := famMean_nonneg hw0 (snn_upd hF x SNN.one_mem)
  have hc0 := ceilOff_le_four (∅ : Finset (Link3D M))ᶜ p
  have hc1 := ceilOff_compl_singleton_le hx1 hx2
  have h1 := mul_le_mul_of_nonneg_right hc0 hfB
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hf1) ha
  linarith

/-! ## Section 5. Two walks, one split member -/

/-- **Two walks.** If the first walk meets a link `y` once and the member at `y` is a constant,
the second walk meets once a link `x` off the first walk and the member at `x` is `a + B`, the
mean of the squares of the two characters times `linkPP F` is at most `4 · nuC 1` times the mean
of the family with `B` at `x`, plus `a · nuC 1 · nuC 1` times the mean of the family with `1` at
`x`. -/
theorem wmean_two_sq_linkPP_le_one_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (p₁ p₂ : List (Step M)) {y x : Link3D M}
    (hy1 : OnceOff ({y} : Finset (Link3D M))ᶜ p₁)
    (hy2 : 1 ≤ offLen ({y} : Finset (Link3D M))ᶜ p₁) (hyp : y ∈ p₁.map Prod.fst)
    (hx1 : OnceOff ({x} : Finset (Link3D M))ᶜ p₂)
    (hx2 : 1 ≤ offLen ({x} : Finset (Link3D M))ᶜ p₂) (hxp : x ∉ p₁.map Prod.fst)
    (F : Link3D M → ℝ[X]) (hF : ∀ e, SNN (F e)) {k : ℝ} (hFy : F y = C k) {a : ℝ}
    {B : ℝ[X]} (ha : 0 ≤ a) (hB : SNN B) (hFx : F x = C a + B) :
    wmean (wilsonP χ β) (fun V ↦ χ (walkVal p₁ V) ^ 2 * χ (walkVal p₂ V) ^ 2)
        (fun V ↦ linkPP F V) ≤
      4 * nuC 1 * famMean (wilsonP χ β) (Function.update F x B) +
        a * (nuC 1 * nuC 1 * famMean (wilsonP χ β) (Function.update F x 1)) := by
  have hxy : x ≠ y := by
    intro h
    rw [h] at hxp
    exact hxp hyp
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  have hΘ1 : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p₁ V) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p₁)).pow 2
  have hΘ2 : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p₂ V) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p₂)).pow 2
  have hcl : ∀ S : Finset (Link3D M),
      CeilOn (wilsonP χ β) (fun V ↦ χ (walkVal p₁ V) ^ 2 * χ (walkVal p₂ V) ^ 2) S
        (ceilOff (S.filter fun e ↦ e ∉ p₁.map Prod.fst)ᶜ p₂ *
          ceilOff (S.filter fun e ↦ e = y)ᶜ p₁) := by
    intro S
    refine ceilOn_mono (ceilOn_mul hΘ1 (fun V ↦ sq_nonneg _) (ceilOff_nonneg _ _)
      (ceilOn_ceilOff hM hβ1 hβ2 p₁ (S.filter fun e ↦ e = y))
      (ceilOn_ceilOff hM hβ1 hβ2 p₂ (S.filter fun e ↦ e ∉ p₁.map Prod.fst)) ?_) ?_
    · intro e he V z
      have hep : e ∉ p₁.map Prod.fst := (Finset.mem_filter.mp he).2
      change χ (walkVal p₁ (Function.update V e z)) ^ 2 = χ (walkVal p₁ V) ^ 2
      rw [walkVal_update_off p₁ hep V z]
    · exact Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
  have hok : SplitOK ({y} : Finset (Link3D M)) F [(x, a, B)] := by
    rw [SplitOK]
    refine ⟨fun h ↦ hxy (Finset.mem_singleton.mp h), ha, hB, hFx, ?_⟩
    rw [SplitOK]
    trivial
  have hΘ : Continuous fun V : Link3D M → SU2Group ↦
      χ (walkVal p₁ V) ^ 2 * χ (walkVal p₂ V) ^ 2 := hΘ1.mul hΘ2
  have h := wmean_linkPP_le_teleSum hw hΘ
    (fun S ↦ ceilOff (S.filter fun e ↦ e ∉ p₁.map Prod.fst)ᶜ p₂ *
      ceilOff (S.filter fun e ↦ e = y)ᶜ p₁) hcl [(x, a, B)] {y} F hF
    (fun e he ↦ ⟨k, by
      rw [Finset.mem_singleton.mp he]
      exact hFy⟩) hok
  rw [teleSum, teleSum] at h
  dsimp only at h
  have f1 : ({y} : Finset (Link3D M)).filter (fun e ↦ e ∉ p₁.map Prod.fst) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
    rw [Finset.mem_singleton.mp h1] at h2
    exact h2 hyp
  have f2 : ({y} : Finset (Link3D M)).filter (fun e ↦ e = y) = {y} := by
    refine Finset.ext fun e ↦ ⟨fun he ↦ (Finset.mem_filter.mp he).1, fun he ↦ ?_⟩
    exact Finset.mem_filter.mpr ⟨he, Finset.mem_singleton.mp he⟩
  have f3 : (insert x ({y} : Finset (Link3D M))).filter (fun e ↦ e ∉ p₁.map Prod.fst) =
      {x} := by
    refine Finset.ext fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_insert.mp h1 with h | h
      · rw [h]
        exact Finset.mem_singleton_self x
      · rw [Finset.mem_singleton.mp h] at h2
        exact absurd hyp h2
    · rw [Finset.mem_singleton.mp he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self x {y}, hxp⟩
  have f4 : (insert x ({y} : Finset (Link3D M))).filter (fun e ↦ e = y) = {y} := by
    refine Finset.ext fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · rw [(Finset.mem_filter.mp he).2]
      exact Finset.mem_singleton_self y
    · rw [Finset.mem_singleton.mp he]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), rfl⟩
  rw [f1, f2, f3, f4] at h
  have hfB := famMean_nonneg hw0 (snn_upd hF x hB)
  have hf1 := famMean_nonneg hw0 (snn_upd hF x SNN.one_mem)
  have hc0 := ceilOff_le_four (∅ : Finset (Link3D M))ᶜ p₂
  have hcy := ceilOff_compl_singleton_le hy1 hy2
  have hcx := ceilOff_compl_singleton_le hx1 hx2
  have hA : ceilOff (∅ : Finset (Link3D M))ᶜ p₂ * ceilOff ({y} : Finset (Link3D M))ᶜ p₁ ≤
      4 * nuC 1 :=
    mul_le_mul hc0 hcy (ceilOff_nonneg _ _) (by norm_num)
  have hC : ceilOff ({x} : Finset (Link3D M))ᶜ p₂ * ceilOff ({y} : Finset (Link3D M))ᶜ p₁ ≤
      nuC 1 * nuC 1 :=
    mul_le_mul hcx hcy (ceilOff_nonneg _ _) (nuC_nonneg 1)
  have h1 := mul_le_mul_of_nonneg_right hA hfB
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hf1) ha
  linarith

end

end Aperanton.ClosingTermsByOneSplitMember4D
