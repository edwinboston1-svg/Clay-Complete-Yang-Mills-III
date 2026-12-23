/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromTheSumOverThePairsOfLinksInTheCutLayer4D
import Aperanton.RulesOfABondThroughTheLinksOfASliceOfSU2AgainstTheWeightOfTheSlice4D

/-!
# The first rung of SU(2) from the cut part at one link with the whole cut weight at the others

Namespace `Aperanton.FirstRungFromTheCutPartAtOneLink4D`.

The weight of a link cut at the spin three is `1 + 2 t x + rJ β x`: the part of the spins zero
and one half and the cut part `rJ β x` of the spins one to three. `hiTermJ β V B` is the
integral over the gauge members with the cut part at the links of `B` and the part of the spins
zero and one half at the others, and `hiLayerJ β V` is the sum of `hiTermJ β V B` over the sets
`B` that are not empty.

* `rP β`, `hP t`, `wP β`: the polynomials of the cut part, of the part of the spins zero and one
  half, and of the weight cut at the spin three; they are sums of the polynomials of the spins
  with coefficients that are not negative (`snn_rP`, `snn_hP`, `snn_wP`).
* `hiTermJ_eq_linkPP`, `hiTermJ_nonneg`: the term of a set of links is the integral of a family
  of such polynomials on the links, and it is not negative.
* `fullJ β e V`: the integral over the gauge members with the cut part at the link `e` and the
  WHOLE weight cut at the spin three at every other link. `fullJ_eq_sum`: it is the sum of
  `hiTermJ β V (insert e B)` over the sets `B` of other links. `sum_fullJ_eq`: summed over the
  links, every set of links counts as many times as it has links. `fullJ_eq_linkPP`,
  `cutLayer_eq_linkPP`: `fullJ` and the whole cut layer as integrals of families on the links.
* `two_mul_hiLayerJ_le`: `2 · hiLayerJ β V` is at most the sum over the links of `fullJ β e V`
  plus the sum of the terms of the single links.
* `integral_hiLayerJ_le_of_full`: on the slice of side four at the window: if the sum over the
  links of the integrals of `fullJ β e` against the weight of the slice is at most `Y` times the
  total of the weight, the integral of `hiLayerJ β V` is at most
  `(Y + 1139 / 100000 + 303 / 1000000) / 2` times the total.
* `su2_first_rung_from_tenth_of_full`: THE STATEMENT. If on the window `0.32956 ≤ β ≤ 0.32957`
  the sum over the links of the integrals of `fullJ β e` is at most `629 / 10000` of the total of
  the weight, then the coupling one step after `1 / 10` is a cold coupling, and from a size on
  the swap defect at `1 / 10` is at most `1 / 700` and the step loses at most `1 / 700`.

The hypothesis holds no rank of the links and no pair of links: one link carries the cut part
and every other link the same weight.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.FirstRungFromTheCutPartAtOneLink4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (continuous_weight)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D (oneLayer)
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D
  (lead_side_four_window_le oneLayerAll_eq_erase)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D
  (lead_family_eq integral_spatW_nonneg)
open Aperanton.OneLinkAtASpinFromThreeHalvesOnTheSliceOfSideFour4D
  (sum_oneJ_side_four_window_le)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulFRC (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The polynomials of the parts of the weight -/

section Polys

/-- The polynomial of the cut part of the weight: the spins one to three with their
coefficients. -/
def rP (β : ℝ) : ℝ[X] := ∑ m ∈ Finset.Icc (2 : ℕ) 6, C (cJ β m) * sP m

theorem eval_rP (β x : ℝ) : (rP β).eval x = rJ β x := by
  unfold rP rJ
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_mul, eval_C, cJ_eq]
  rfl

/-- A finite sum of members of the cone is a member. -/
theorem snn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (h : ∀ i ∈ s, SNN (f i)) :
    SNN (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact SNN.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add'
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem snn_rP {β : ℝ} (hβ : 0 ≤ β) : SNN (rP β) :=
  snn_sum _ _ fun m _ ↦ SNN.single (cJ_nonneg m hβ) m

/-- The polynomial of the part of the spins zero and one half. -/
def hP (t : ℝ) : ℝ[X] := 1 + C (2 * t) * X

theorem eval_hP (t x : ℝ) : (hP t).eval x = 1 + 2 * t * x := by
  unfold hP
  rw [eval_add, eval_one, eval_mul, eval_C, eval_X]

theorem snn_hP {t : ℝ} (ht : 0 ≤ t) : SNN (hP t) :=
  SNN.one_mem.add' (SNN.X_mem.smul (by positivity))

/-- The polynomial of the weight cut at the spin three. -/
def wP (β : ℝ) : ℝ[X] := hP (spinLevel 1 β) + rP β

theorem eval_wP (β x : ℝ) : (wP β).eval x = 1 + 2 * spinLevel 1 β * x + rJ β x := by
  unfold wP
  rw [eval_add, eval_hP, eval_rP]

theorem snn_wP {β : ℝ} (hβ : 0 ≤ β) : SNN (wP β) :=
  (snn_hP (spinLevel_nonneg 1 hβ)).add' (snn_rP hβ)

end Polys

/-! ## Section 2. The terms of the sets of links are not negative -/

section Terms

variable {M : Fin 3 → ℕ}

/-- The family of a set `B` of links: the cut part on `B`, the part of the spins zero and one
half off `B`. -/
def famB (β : ℝ) (B : Finset (Link3D M)) : Link3D M → ℝ[X] :=
  fun e ↦ if e ∈ B then rP β else hP (spinLevel 1 β)

theorem snn_famB {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link3D M)) (e : Link3D M) :
    SNN (famB β B e) := by
  unfold famB
  by_cases h : e ∈ B
  · rw [ite_eq_left h]
    exact snn_rP hβ
  · rw [ite_eq_right h]
    exact snn_hP (spinLevel_nonneg 1 hβ)

/-- The term of a set of links is the integral of the family of the set. -/
theorem hiTermJ_eq_linkPP [∀ a, NeZero (M a)] (β : ℝ) (V : Link3D M → SU2Group)
    (B : Finset (Link3D M)) : hiTermJ β V B = linkPP (famB β B) V := by
  unfold hiTermJ linkPP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (∏ e ∈ B, rJ β (linkF V τ e)) *
      ∏ e ∈ Finset.univ \ B, (1 + 2 * spinLevel 1 β * linkF V τ e) =
    polyF (famB β B) (fun e : Link3D M ↦ e.1) far V Finset.univ τ
  refine (mul_comm _ _).trans ?_
  unfold polyF
  rw [← Finset.prod_sdiff (Finset.subset_univ B)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he ↦ ?_)
    (Finset.prod_congr rfl fun e he ↦ ?_)
  · have hne : e ∉ B := (Finset.mem_sdiff.mp he).2
    change 1 + 2 * spinLevel 1 β * linkF V τ e =
      (famB β B e).eval (bondF τ e.1 (far e) (V e))
    unfold famB
    rw [ite_eq_right hne, eval_hP]
    rfl
  · change rJ β (linkF V τ e) = (famB β B e).eval (bondF τ e.1 (far e) (V e))
    unfold famB
    rw [ite_eq_left he, eval_rP]
    rfl

/-- **The term of a set of links is not negative.** -/
theorem hiTermJ_nonneg [∀ a, NeZero (M a)] {β : ℝ} (hβ : 0 ≤ β) (V : Link3D M → SU2Group)
    (B : Finset (Link3D M)) : 0 ≤ hiTermJ β V B := by
  rw [hiTermJ_eq_linkPP]
  exact linkPP_nonneg _ (fun e ↦ snn_famB hβ B e) V

end Terms

/-! ## Section 3. The layer with the cut part at one link and the whole cut weight at the
others -/

section Full

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The integrand with the cut part at the link `e` and the weight cut at the spin three at
every other link. -/
def fullF (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) : ℝ :=
  rJ β (linkF V τ e) * ∏ f ∈ Finset.univ.erase e,
    (1 + 2 * spinLevel 1 β * linkF V τ f + rJ β (linkF V τ f))

/-- The layer with the cut part at the link `e` and the whole weight cut at the spin three at
every other link. -/
def fullJ (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) : ℝ :=
  ∫ τ, fullF β e V τ ∂(siteHaar3D SU2Group M)

theorem continuous_fullF_joint (β : ℝ) (e : Link3D M) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      fullF β e q.1 q.2 := by
  unfold fullF
  exact ((continuous_rJ β).comp (continuous_linkF_joint e)).mul (continuous_cutOn_joint β _)

theorem continuous_fullJ (β : ℝ) (e : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ fullJ β e V := by
  change Continuous fun V : Link3D M → SU2Group ↦
    ∫ τ, fullF β e V τ ∂(siteHaar3D SU2Group M)
  exact continuous_integral_compact (siteHaar3D SU2Group M) (fun V τ ↦ fullF β e V τ)
    (continuous_fullF_joint β e)

/-- The integrand, set by set: the sum over the sets `B` of the other links of the cut part on
`insert e B` and the part of the spins zero and one half off it. -/
theorem fullF_eq_sum (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) :
    fullF β e V τ = ∑ B ∈ (Finset.univ.erase e).powerset,
      (∏ f ∈ insert e B, rJ β (linkF V τ f)) *
        ∏ f ∈ Finset.univ \ insert e B, (1 + 2 * spinLevel 1 β * linkF V τ f) := by
  unfold fullF
  have h1 : ∏ f ∈ Finset.univ.erase e,
        (1 + 2 * spinLevel 1 β * linkF V τ f + rJ β (linkF V τ f)) =
      ∑ B ∈ (Finset.univ.erase e).powerset, (∏ f ∈ B, rJ β (linkF V τ f)) *
        ∏ f ∈ Finset.univ.erase e \ B, (1 + 2 * spinLevel 1 β * linkF V τ f) :=
    (Finset.prod_congr rfl fun f _ ↦ add_comm _ _).trans (Finset.prod_add _ _ _)
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have heB : e ∉ B := fun h ↦
    Finset.notMem_erase e Finset.univ (Finset.mem_powerset.mp hB h)
  have hs : Finset.univ.erase e \ B = Finset.univ \ insert e B := by
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_insert]
    tauto
  rw [Finset.prod_insert heB, hs, mul_assoc]

/-- **The layer with the cut part at one link, set by set.** -/
theorem fullJ_eq_sum (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    fullJ β e V = ∑ B ∈ (Finset.univ.erase e).powerset, hiTermJ β V (insert e B) := by
  unfold fullJ hiTermJ
  rw [← integral_finsetSum _ fun B _ ↦
    integrable_of_continuous_site
      (continuous_termJ_site β V (insert e B) (Finset.univ \ insert e B))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ fullF_eq_sum β e V τ)

/-- A sum over the subsets of the other elements, taken at the subset with `e` put in, is the
sum over the sets that hold `e`. -/
theorem sum_powerset_insert {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (g : Finset ι → ℝ) :
    ∑ B ∈ (Finset.univ.erase e).powerset, g (insert e B) =
      ∑ T ∈ (Finset.univ : Finset ι).powerset, if e ∈ T then g T else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun B _ ↦ insert e B) (fun T _ ↦ T.erase e) ?_ ?_ ?_ ?_ ?_
  · intro B _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_insert_self e B⟩
  · intro T _
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase e (Finset.subset_univ T))
  · intro B hB
    have heB : e ∉ B := fun h ↦
      Finset.notMem_erase e Finset.univ (Finset.mem_powerset.mp hB h)
    exact Finset.erase_insert heB
  · intro T hT
    exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro B _
    rfl

/-- **The sum over the links of the layers with the cut part at one link.** Every set of links
counts as many times as it has links. -/
theorem sum_fullJ_eq (β : ℝ) (V : Link3D M → SU2Group) :
    ∑ e : Link3D M, fullJ β e V =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset, (T.card : ℝ) * hiTermJ β V T := by
  have h1 : ∀ e : Link3D M, fullJ β e V =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset,
        if e ∈ T then hiTermJ β V T else 0 := fun e ↦
    (fullJ_eq_sum β e V).trans (sum_powerset_insert e (hiTermJ β V))
  rw [Finset.sum_congr rfl fun e _ ↦ h1 e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hT : (Finset.univ.filter fun e : Link3D M ↦ e ∈ T) = T := by
    ext e
    simp
  rw [← Finset.sum_filter, hT, Finset.sum_const, nsmul_eq_mul]

/-- The sum of a function that is not negative over the sets with one element is at most its
sum over the single elements. -/
theorem sum_card_one_le {ι : Type*} [Fintype ι] (h : Finset ι → ℝ)
    (h0 : ∀ T, 0 ≤ h T) :
    ∑ T ∈ (Finset.univ : Finset ι).powerset, (if T.card = 1 then h T else 0) ≤
      ∑ e : ι, h {e} := by
  classical
  rw [← Finset.sum_filter]
  have hsub : (Finset.univ : Finset ι).powerset.filter (fun T ↦ T.card = 1) ⊆
      (Finset.univ : Finset ι).image (fun e ↦ ({e} : Finset ι)) := by
    intro T hT
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩
  have himg : ∑ T ∈ (Finset.univ : Finset ι).image (fun e ↦ ({e} : Finset ι)), h T =
      ∑ e : ι, h {e} :=
    Finset.sum_image fun x _ y _ hxy ↦ Finset.singleton_injective hxy
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ ↦ h0 T

/-- **Twice the cut layer.** `2 · hiLayerJ β V` is at most the sum over the links of the layers
with the cut part at one link and the whole cut weight at the others, plus the sum of the terms
of the single links. -/
theorem two_mul_hiLayerJ_le {β : ℝ} (hβ : 0 ≤ β) (V : Link3D M → SU2Group) :
    2 * hiLayerJ β V ≤
      ∑ e : Link3D M, fullJ β e V + ∑ e : Link3D M, hiTermJ β V {e} := by
  have h0 : ∀ T : Finset (Link3D M), 0 ≤ hiTermJ β V T := fun T ↦ hiTermJ_nonneg hβ V T
  have hS := sum_card_one_le (hiTermJ β V) h0
  have hE : ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset,
        (T.card : ℝ) * hiTermJ β V T =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅,
        (T.card : ℝ) * hiTermJ β V T := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.card_empty,
      Nat.cast_zero, zero_mul, zero_add]
  have hI : ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset,
        (if T.card = 1 then hiTermJ β V T else 0) =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅,
        (if T.card = 1 then hiTermJ β V T else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp
  have hT : ∀ T ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅,
      2 * hiTermJ β V T ≤
        (T.card : ℝ) * hiTermJ β V T + (if T.card = 1 then hiTermJ β V T else 0) := by
    intro T hTm
    have hne : T ≠ ∅ := Finset.ne_of_mem_erase hTm
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    by_cases h1 : T.card = 1
    · rw [ite_eq_left h1, h1]
      push_cast
      linarith
    · rw [ite_eq_right h1, add_zero]
      have h2 : (2 : ℝ) ≤ (T.card : ℝ) := by
        have h3 : 2 ≤ T.card := by omega
        exact_mod_cast h3
      exact mul_le_mul_of_nonneg_right h2 (h0 T)
  rw [hiLayerJ_eq_sum, sum_fullJ_eq, hE, Finset.mul_sum]
  have hsum := Finset.sum_le_sum hT
  rw [Finset.sum_add_distrib, ← hI] at hsum
  linarith

/-- **The term of one link.** It is `cJ β 2` times the layer with the spin one at the link plus
the layer with the link at a spin from three halves. -/
theorem hiTermJ_singleton (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    hiTermJ β V {e} =
      cJ β 2 * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V + oneJ β e V := by
  have hs : (Finset.univ : Finset (Link3D M)) \ {e} = Finset.univ.erase e :=
    Finset.sdiff_singleton_eq_erase e Finset.univ
  have ha : Integrable
      (fun τ : Site3D M → SU2Group ↦ cJ β 2 * leadF (spinLevel 1 β) e V τ)
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site
      (continuous_const.mul (continuous_leadF_site (spinLevel 1 β) e V))
  have hb : Integrable (fun τ : Site3D M → SU2Group ↦ oneF β e V τ)
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_oneF_site β e V)
  unfold hiTermJ oneJ
  rw [oneLayer_eq_integral_leadF, ← integral_const_mul, ← integral_add ha hb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (∏ f ∈ ({e} : Finset (Link3D M)), rJ β (linkF V τ f)) *
      ∏ f ∈ Finset.univ \ {e}, (1 + 2 * spinLevel 1 β * linkF V τ f) =
    cJ β 2 * leadF (spinLevel 1 β) e V τ + oneF β e V τ
  rw [Finset.prod_singleton, hs]
  unfold leadF oneF
  ring

/-- The layer with the cut part at one link is the integral of the family with the cut part
at the link and the weight cut at the spin three at the others. -/
theorem fullJ_eq_linkPP (β : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    fullJ β e V = linkPP (Function.update (fun _ : Link3D M ↦ wP β) e (rP β)) V := by
  unfold fullJ linkPP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change fullF β e V τ =
    polyF (Function.update (fun _ : Link3D M ↦ wP β) e (rP β)) (fun f : Link3D M ↦ f.1) far V
      Finset.univ τ
  unfold fullF polyF
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun f hf ↦ ?_)
  · have hu : Function.update (fun _ : Link3D M ↦ wP β) e (rP β) e = rP β :=
      Function.update_self e _ _
    change rJ β (linkF V τ e) =
      (Function.update (fun _ : Link3D M ↦ wP β) e (rP β) e).eval
        (bondF τ e.1 (far e) (V e))
    rw [hu, eval_rP]
    rfl
  · have hne : f ≠ e := Finset.ne_of_mem_erase hf
    have hu : Function.update (fun _ : Link3D M ↦ wP β) e (rP β) f = wP β :=
      Function.update_of_ne hne _ _
    change 1 + 2 * spinLevel 1 β * linkF V τ f + rJ β (linkF V τ f) =
      (Function.update (fun _ : Link3D M ↦ wP β) e (rP β) f).eval
        (bondF τ f.1 (far f) (V f))
    rw [hu, eval_wP]
    rfl

/-- The spin one half part and the cut layer together are the integral of the family with the
weight cut at the spin three at every link. -/
theorem cutLayer_eq_linkPP (β : ℝ) (V : Link3D M → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayerJ β V = linkPP (fun _ : Link3D M ↦ wP β) V := by
  rw [half_add_hiJ]
  unfold linkPP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) =
    polyF (fun _ : Link3D M ↦ wP β) (fun f : Link3D M ↦ f.1) far V Finset.univ τ
  unfold polyF
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  change 1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e) =
    (wP β).eval (bondF τ e.1 (far e) (V e))
  rw [eval_wP]
  rfl

end Full

/-! ## Section 4. Against the weight of the slice -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The integral of a sum of three finite sums. -/
theorem integral_sum_add_three {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    {a b c : ι → α → ℝ} (ha : ∀ e, Integrable (a e) μ) (hb : ∀ e, Integrable (b e) μ)
    (hc : ∀ e, Integrable (c e) μ) :
    ∫ x, (∑ e, a e x + (∑ e, b e x + ∑ e, c e x)) ∂μ =
      ∑ e, ∫ x, a e x ∂μ + (∑ e, ∫ x, b e x ∂μ + ∑ e, ∫ x, c e x ∂μ) := by
  have hA : Integrable (fun x ↦ ∑ e, a e x) μ := integrable_finsetSum _ fun e _ ↦ ha e
  have hB : Integrable (fun x ↦ ∑ e, b e x) μ := integrable_finsetSum _ fun e _ ↦ hb e
  have hC : Integrable (fun x ↦ ∑ e, c e x) μ := integrable_finsetSum _ fun e _ ↦ hc e
  have hBC : Integrable (fun x ↦ ∑ e, b e x + ∑ e, c e x) μ := hB.add hC
  rw [integral_add hA hBC, integral_add hB hC, integral_finsetSum _ fun e _ ↦ ha e,
    integral_finsetSum _ fun e _ ↦ hb e, integral_finsetSum _ fun e _ ↦ hc e]

/-- **Twice the integral of the cut layer against the weight of the slice.** It is at most the
sum over the links of the integrals of the layers with the cut part at one link and the whole
cut weight at the others, plus `cJ β 2` times the sum of the integrals of the layers with the
spin one at one link, plus the sum of the integrals of the layers with one link at a spin from
three halves. -/
theorem two_mul_integral_hiLayerJ_le {β : ℝ} (hβ : 0 ≤ β) :
    2 * ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∑ e : Link3D M, ∫ V, fullJ β e V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) +
        (cJ β 2 * ∑ e : Link3D M,
            ∫ V, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
              spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
          ∑ e : Link3D M,
            ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦
    spatW_nonneg SU2Group (fun _ _ ↦ (Real.exp_pos _).le) V
  have hf : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      fullJ β e V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice ((continuous_fullJ β e).mul hS)
  have hl : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
        spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice
      (continuous_const.mul ((continuous_oneLayer_slice (spinLevel 1 β) e).mul hS))
  have ho : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      oneJ β e V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice ((continuous_oneJ β e).mul hS)
  have hh : Integrable (fun V : Link3D M → SU2Group ↦
      2 * (hiLayerJ β V * spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) :=
    integrable_of_continuous_slice (continuous_const.mul ((continuous_hiLayerJ β).mul hS))
  have hpt : ∀ V : Link3D M → SU2Group,
      2 * (hiLayerJ β V * spatW SU2Group (wilsonP χ β) V) ≤
        ∑ e : Link3D M, fullJ β e V * spatW SU2Group (wilsonP χ β) V +
          (∑ e : Link3D M, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
              spatW SU2Group (wilsonP χ β) V) +
            ∑ e : Link3D M, oneJ β e V * spatW SU2Group (wilsonP χ β) V) := by
    intro V
    have h2 := two_mul_hiLayerJ_le hβ V
    have e1 : ∑ e : Link3D M, hiTermJ β V {e} =
        ∑ e : Link3D M,
          (cJ β 2 * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V + oneJ β e V) :=
      Finset.sum_congr rfl fun e _ ↦ hiTermJ_singleton β e V
    rw [e1, Finset.sum_add_distrib] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (hS0 V)
    have e2 : (∑ e : Link3D M, fullJ β e V +
          (∑ e : Link3D M, cJ β 2 * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V +
            ∑ e : Link3D M, oneJ β e V)) * spatW SU2Group (wilsonP χ β) V =
        ∑ e : Link3D M, fullJ β e V * spatW SU2Group (wilsonP χ β) V +
          (∑ e : Link3D M, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
              spatW SU2Group (wilsonP χ β) V) +
            ∑ e : Link3D M, oneJ β e V * spatW SU2Group (wilsonP χ β) V) := by
      rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· + ·) rfl
        (congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ mul_assoc _ _ _) rfl)
    rw [e2] at h3
    have e3 : 2 * hiLayerJ β V * spatW SU2Group (wilsonP χ β) V =
        2 * (hiLayerJ β V * spatW SU2Group (wilsonP χ β) V) := mul_assoc _ _ _
    rw [e3] at h3
    exact h3
  have hR : Integrable (fun V : Link3D M → SU2Group ↦
      ∑ e : Link3D M, fullJ β e V * spatW SU2Group (wilsonP χ β) V +
        (∑ e : Link3D M, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
            spatW SU2Group (wilsonP χ β) V) +
          ∑ e : Link3D M, oneJ β e V * spatW SU2Group (wilsonP χ β) V))
      (sliceHaar3D SU2Group M) :=
    (integrable_finsetSum _ fun e _ ↦ hf e).add
      ((integrable_finsetSum _ fun e _ ↦ hl e).add (integrable_finsetSum _ fun e _ ↦ ho e))
  have hint := integral_mono hh hR hpt
  rw [integral_const_mul, integral_sum_add_three hf hl ho] at hint
  have e4 : ∀ e : Link3D M,
      ∫ V, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V) ∂(sliceHaar3D SU2Group M) =
        cJ β 2 * ∫ V, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := fun e ↦
    integral_const_mul _ _
  rw [Finset.sum_congr rfl fun e _ ↦ e4 e, ← Finset.mul_sum] at hint
  exact hint

end Slice

/-! ## Section 5. The slice of side four at the window, and the first rung -/

section Rung

open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung

/-- **The ceiling of the cut layer from the layers with the cut part at one link.** On the
slice of side four at the window: if the sum over the links of the integrals of the layers with
the cut part at one link and the whole cut weight at the others is at most `Y` times the total
of the weight, the integral of `hiLayerJ β V` is at most
`(Y + 1139 / 100000 + 303 / 1000000) / 2` times the total. -/
theorem integral_hiLayerJ_le_of_full {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {Y : ℝ}
    (hfull : ∑ e : Link3D M4, ∫ V, fullJ β e V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) ≤
      Y * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      (Y + 1139 / 100000 + 303 / 1000000) / 2 *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ0 : 0 ≤ β := by linarith
  have h2 := two_mul_integral_hiLayerJ_le (M := M4) hβ0
  rw [lead_family_eq β] at h2
  have hlead := lead_side_four_window_le hβ1 hβ2
  simp only [oneLayerAll_eq_erase] at hlead
  have hone := sum_oneJ_side_four_window_le hβ1 hβ2
  linarith

/-- **The first rung of SU(2) from the layers with the cut part at one link.** On the slice
`fun _ ↦ 2 * 2`: if on the window `0.32956 ≤ β ≤ 0.32957` the sum over the links `e` of the
integrals against the weight of the slice of the layer with the cut part at `e` and the whole
weight cut at the spin three at every other link is at most `629 / 10000` of the total of the
weight, then the coupling one step after `1 / 10` is a cold coupling, and from a size on the
swap defect at `1 / 10` is at most `1 / 700` and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_full
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∑ e : Link3D M4, ∫ V, fullJ β e V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) ≤
        629 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_from_tenth_of_hiLayerJ_number fun β hβ1 hβ2 ↦ by
    have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
      integral_spatW_nonneg β
    have h1 := integral_hiLayerJ_le_of_full hβ1 hβ2 (h β hβ1 hβ2)
    have hc : ((629 / 10000 : ℝ) + 1139 / 100000 + 303 / 1000000) / 2 ≤ 373 / 10000 := by
      norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right hc hq)

end Rung

end

end Aperanton.FirstRungFromTheCutPartAtOneLink4D
