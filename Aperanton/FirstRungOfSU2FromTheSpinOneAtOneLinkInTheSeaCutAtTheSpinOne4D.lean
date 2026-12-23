/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromTheCutPartAtOneLinkWithTheWholeCutWeightAtTheOtherLinks4D

/-!
# The first rung of SU(2) from the spin one at one link in the sea cut at the spin one

Namespace `Aperanton.FirstRungFromTheSpinOneSea4D`.

The weight of a link cut at the spin three is `wP β = hP t + rP β` (root 2167), `t` the level of
the spin one half. Here the cut part is split once more: `s2P β` is the spin one with its
coefficient, `h2P β = hP t + s2P β` the weight cut at the spin ONE, and `r3P β` the spins from
three halves to three, so that `wP β = h2P β + r3P β` (`rP_eq`, `wP_eq`).

* `setFam A B T`: the family with `B` on the links of `T` and `A` on the others.
  `linkPP_const_add_eq_sum`, `linkPP_update_const_add_eq_sum`, `sum_linkPP_update_eq`,
  `linkPP_const_add_sub`: for two polynomials `A`, `B`, the integral of the family `A + B` at
  every link is the sum over the sets `T` of the integrals of `setFam A B T`; with `B` at one
  link `e` the sum over the sets that hold `e`; summed over the links every set counts as many
  times as it has links.
* `two_mul_sum_nonempty_le`, `sum_nonempty_le_card`: for a function of the sets that is not
  negative, twice the sum over the sets that are not empty is at most the sum with the numbers
  of elements plus the sum over the single elements; the sum is at most the sum with the
  numbers of elements.
* `two_mul_linkPP_sub_le`, `linkPP_sub_le_sum`: for `A`, `B` in the cone, twice
  `linkPP (A + B) − linkPP A` is at most the sum over the links of `linkPP` with `B` at the link
  and `A + B` at the others plus the sum with `B` at the link and `A` at the others; and
  `linkPP (A + B) − linkPP A` is at most the first sum.
* `halfLayer_eq_linkPP`, `linkPP_half_spin_one`, `hiLayerJ_eq_sub`: the part of the spins zero
  and one half is `linkPP` of `hP t`; `linkPP` with `c · S_2` at one link and `hP t` at the
  others is `c` times the layer with the spin one at the link; the cut layer is
  `(linkPP wP − linkPP h2P) + (linkPP h2P − linkPP hP)`.
* `integral_hiLayerJ_le_of_spin_one_sea`: on the slice of side four at the window: if the sum
  over the links of the integrals with `s2P β` at one link and `h2P β` at every other link is
  at most `A₂` times the total of the weight, and the integral of
  `linkPP wP − linkPP h2P` is at most `B₃` times the total, the integral of `hiLayerJ β V` is at
  most `(A₂ + 1139 / 100000) / 2 + B₃` times the total.
* `su2_first_rung_from_tenth_of_spin_one_sea`: THE STATEMENT. With
  `(A₂ + 1139 / 100000) / 2 + B₃ ≤ 373 / 10000` and the two bounds on the window
  `0.32956 ≤ β ≤ 0.32957`, the coupling one step after `1 / 10` is a cold coupling, and from a
  size on the swap defect at `1 / 10` is at most `1 / 700` and the step loses at most `1 / 700`.
  `su2_first_rung_from_tenth_of_spin_one_sea_sources`: the same with the second bound asked of
  the sum over the links of the integrals with `r3P β` at one link and `wP β` at the others
  (`integral_cut_sub_spin_one_le_sum`).

In the first hypothesis the sea is `h2P β = 1 + c_1 X + c_2 S_2`: its second derivative less
`X` times its first derivative plus itself less one is `− c_2 S_2`, so the rules of a bond with
the whole term of `X` (roots 2199, 2204) hold in that sea with no term of the step straight
back, and its step weight is `c_1 / 2 = t`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.FirstRungFromTheSpinOneSea4D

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
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.FirstRungFromTheCutPartAtOneLink4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulSOS (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The polynomials of the weight cut at the spin one -/

section Polys

/-- The polynomial of the spin one with its coefficient in the weight. -/
def s2P (β : ℝ) : ℝ[X] := C (cJ β 2) * sP 2

/-- The polynomial of the weight cut at the spin one. -/
def h2P (β : ℝ) : ℝ[X] := hP (spinLevel 1 β) + s2P β

/-- The polynomial of the spins from three halves to three with their coefficients. -/
def r3P (β : ℝ) : ℝ[X] := ∑ m ∈ Finset.Icc (3 : ℕ) 6, C (cJ β m) * sP m

theorem snn_s2P {β : ℝ} (hβ : 0 ≤ β) : SNN (s2P β) :=
  SNN.single (cJ_nonneg 2 hβ) 2

theorem snn_h2P {β : ℝ} (hβ : 0 ≤ β) : SNN (h2P β) :=
  (snn_hP (spinLevel_nonneg 1 hβ)).add' (snn_s2P hβ)

theorem snn_r3P {β : ℝ} (hβ : 0 ≤ β) : SNN (r3P β) :=
  snn_sum _ _ fun m _ ↦ SNN.single (cJ_nonneg m hβ) m

/-- The cut part is the spin one plus the spins from three halves. -/
theorem rP_eq (β : ℝ) : rP β = s2P β + r3P β := by
  unfold rP s2P r3P
  have h : Finset.Icc (2 : ℕ) 6 = insert 2 (Finset.Icc (3 : ℕ) 6) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : (2 : ℕ) ∉ Finset.Icc (3 : ℕ) 6 := by
    simp only [Finset.mem_Icc]
    omega
  rw [h, Finset.sum_insert h2]

/-- The weight cut at the spin three is the weight cut at the spin one plus the spins from
three halves. -/
theorem wP_eq (β : ℝ) : wP β = h2P β + r3P β := by
  unfold wP h2P
  rw [rP_eq, add_assoc]

/-- The value of the polynomial of the spin one. -/
theorem eval_sP_two (x : ℝ) : (sP 2).eval x = x ^ 2 - 1 := by
  have h : sP 2 = X * sP 1 - sP 0 := sP_add_two 0
  rw [h, sP_one, sP_zero, eval_sub, eval_mul, eval_X, eval_one]
  ring

end Polys

/-! ## Section 2. Sums over the sets of a function that is not negative -/

section Combinatorics

/-- **Twice the sum over the sets that are not empty.** For a function of the sets that is not
negative it is at most the sum with the numbers of elements plus the sum over the single
elements. -/
theorem two_mul_sum_nonempty_le {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Finset ι → ℝ)
    (h0 : ∀ T, 0 ≤ g T) :
    2 * ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, g T ≤
      ∑ T ∈ (Finset.univ : Finset ι).powerset, (T.card : ℝ) * g T + ∑ e : ι, g {e} := by
  have hS := sum_card_one_le g h0
  have hE : ∑ T ∈ (Finset.univ : Finset ι).powerset, (T.card : ℝ) * g T =
      ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, (T.card : ℝ) * g T := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.card_empty,
      Nat.cast_zero, zero_mul, zero_add]
  have hI : ∑ T ∈ (Finset.univ : Finset ι).powerset, (if T.card = 1 then g T else 0) =
      ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, (if T.card = 1 then g T else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp
  have hT : ∀ T ∈ (Finset.univ : Finset ι).powerset.erase ∅,
      2 * g T ≤ (T.card : ℝ) * g T + (if T.card = 1 then g T else 0) := by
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
  rw [hE, Finset.mul_sum]
  have hsum := Finset.sum_le_sum hT
  rw [Finset.sum_add_distrib, ← hI] at hsum
  linarith

/-- The sum over the sets that are not empty is at most the sum with the numbers of
elements. -/
theorem sum_nonempty_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Finset ι → ℝ)
    (h0 : ∀ T, 0 ≤ g T) :
    ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, g T ≤
      ∑ T ∈ (Finset.univ : Finset ι).powerset, (T.card : ℝ) * g T := by
  have hE : ∑ T ∈ (Finset.univ : Finset ι).powerset, (T.card : ℝ) * g T =
      ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, (T.card : ℝ) * g T := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.card_empty,
      Nat.cast_zero, zero_mul, zero_add]
  rw [hE]
  refine Finset.sum_le_sum fun T hTm ↦ ?_
  have hne : T ≠ ∅ := Finset.ne_of_mem_erase hTm
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hpos
  have h2 := mul_le_mul_of_nonneg_right h1 (h0 T)
  rw [one_mul] at h2
  exact h2

/-- The integral of the sum of two finite sums. -/
theorem integral_sum_add_two {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    {a b : ι → α → ℝ} (ha : ∀ e, Integrable (a e) μ) (hb : ∀ e, Integrable (b e) μ) :
    ∫ x, (∑ e, a e x + ∑ e, b e x) ∂μ = ∑ e, ∫ x, a e x ∂μ + ∑ e, ∫ x, b e x ∂μ := by
  have hA : Integrable (fun x ↦ ∑ e, a e x) μ := integrable_finsetSum _ fun e _ ↦ ha e
  have hB : Integrable (fun x ↦ ∑ e, b e x) μ := integrable_finsetSum _ fun e _ ↦ hb e
  rw [integral_add hA hB, integral_finsetSum _ fun e _ ↦ ha e,
    integral_finsetSum _ fun e _ ↦ hb e]

end Combinatorics

/-! ## Section 3. The family of a sum of two polynomials, set by set -/

section Sets

variable {M : Fin 3 → ℕ}

/-- The family of a set `T` of links: `B` on `T`, `A` on the other links. -/
def setFam (A B : ℝ[X]) (T : Finset (Link3D M)) : Link3D M → ℝ[X] :=
  fun e ↦ if e ∈ T then B else A

theorem snn_setFam {A B : ℝ[X]} (hA : SNN A) (hB : SNN B) (T : Finset (Link3D M))
    (e : Link3D M) : SNN (setFam A B T e) := by
  change SNN (if e ∈ T then B else A)
  by_cases h : e ∈ T
  · rw [ite_eq_left h]
    exact hB
  · rw [ite_eq_right h]
    exact hA

theorem setFam_empty (A B : ℝ[X]) :
    setFam A B (∅ : Finset (Link3D M)) = fun _ : Link3D M ↦ A := by
  funext e
  change (if e ∈ (∅ : Finset (Link3D M)) then B else A) = A
  rw [ite_eq_right (Finset.notMem_empty e)]

theorem update_const_eq_setFam (A B : ℝ[X]) (e : Link3D M) :
    Function.update (fun _ : Link3D M ↦ A) e B = setFam A B {e} := by
  funext f
  change Function.update (fun _ : Link3D M ↦ A) e B f =
    if f ∈ ({e} : Finset (Link3D M)) then B else A
  by_cases h : f = e
  · rw [h, Function.update_self, ite_eq_left (Finset.mem_singleton_self e)]
  · rw [Function.update_of_ne h, ite_eq_right fun hm ↦ h (Finset.mem_singleton.mp hm)]

variable [∀ a, NeZero (M a)]

/-- The integrand of the family of a set: the product of `B` over the set times the product of
`A` over the other links. -/
theorem polyF_setFam (A B : ℝ[X]) (T : Finset (Link3D M)) (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) :
    polyF (setFam A B T) (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
      (∏ e ∈ T, B.eval (bondF τ e.1 (far e) (V e))) *
        ∏ e ∈ Finset.univ \ T, A.eval (bondF τ e.1 (far e) (V e)) := by
  symm
  refine (mul_comm _ _).trans ?_
  unfold polyF
  rw [← Finset.prod_sdiff (Finset.subset_univ T)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he ↦ ?_)
    (Finset.prod_congr rfl fun e he ↦ ?_)
  · have hne : e ∉ T := (Finset.mem_sdiff.mp he).2
    change A.eval (bondF τ e.1 (far e) (V e)) =
      (if e ∈ T then B else A).eval (bondF τ e.1 (far e) (V e))
    rw [ite_eq_right hne]
  · change B.eval (bondF τ e.1 (far e) (V e)) =
      (if e ∈ T then B else A).eval (bondF τ e.1 (far e) (V e))
    rw [ite_eq_left he]

/-- The integrand of the family `A + B` at every link, set by set. -/
theorem polyF_const_add_eq_sum (A B : ℝ[X]) (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) :
    polyF (fun _ : Link3D M ↦ A + B) (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset,
        polyF (setFam A B T) (fun e : Link3D M ↦ e.1) far V Finset.univ τ := by
  have h1 : polyF (fun _ : Link3D M ↦ A + B) (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
      ∏ e : Link3D M, (B.eval (bondF τ e.1 (far e) (V e)) +
        A.eval (bondF τ e.1 (far e) (V e))) := by
    unfold polyF
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    change (A + B).eval (bondF τ e.1 (far e) (V e)) =
      B.eval (bondF τ e.1 (far e) (V e)) + A.eval (bondF τ e.1 (far e) (V e))
    exact eval_add.trans (add_comm _ _)
  rw [h1, Finset.prod_add]
  exact Finset.sum_congr rfl fun T _ ↦ (polyF_setFam A B T V τ).symm

/-- The integrand with `B` at the link `e` and `A + B` at every other link, set by set. -/
theorem polyF_update_const_add_eq_sum (A B : ℝ[X]) (e : Link3D M) (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) :
    polyF (Function.update (fun _ : Link3D M ↦ A + B) e B) (fun f : Link3D M ↦ f.1) far V
        Finset.univ τ =
      ∑ T ∈ (Finset.univ.erase e).powerset,
        polyF (setFam A B (insert e T)) (fun f : Link3D M ↦ f.1) far V Finset.univ τ := by
  have h0 : polyF (Function.update (fun _ : Link3D M ↦ A + B) e B) (fun f : Link3D M ↦ f.1)
        far V Finset.univ τ =
      B.eval (bondF τ e.1 (far e) (V e)) *
        ∏ f ∈ Finset.univ.erase e, (B.eval (bondF τ f.1 (far f) (V f)) +
          A.eval (bondF τ f.1 (far f) (V f))) := by
    unfold polyF
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun f hf ↦ ?_)
    · change (Function.update (fun _ : Link3D M ↦ A + B) e B e).eval
          (bondF τ e.1 (far e) (V e)) = B.eval (bondF τ e.1 (far e) (V e))
      rw [Function.update_self]
    · have hne : f ≠ e := Finset.ne_of_mem_erase hf
      change (Function.update (fun _ : Link3D M ↦ A + B) e B f).eval
          (bondF τ f.1 (far f) (V f)) =
        B.eval (bondF τ f.1 (far f) (V f)) + A.eval (bondF τ f.1 (far f) (V f))
      rw [Function.update_of_ne hne]
      exact eval_add.trans (add_comm _ _)
  rw [h0, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have heT : e ∉ T := fun h ↦
    Finset.notMem_erase e Finset.univ (Finset.mem_powerset.mp hT h)
  have hs : Finset.univ.erase e \ T = Finset.univ \ insert e T := by
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_insert]
    tauto
  rw [polyF_setFam, Finset.prod_insert heT, hs, mul_assoc]

/-- **The integral of the family `A + B` at every link, set by set.** -/
theorem linkPP_const_add_eq_sum (A B : ℝ[X]) (V : Link3D M → SU2Group) :
    linkPP (fun _ : Link3D M ↦ A + B) V =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset, linkPP (setFam A B T) V := by
  unfold linkPP PP
  rw [← integral_finsetSum _ fun T _ ↦
    integrable_of_continuous_site
      (continuous_polyF (setFam A B T) (fun e : Link3D M ↦ e.1) far V Finset.univ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ polyF_const_add_eq_sum A B V τ)

/-- **The integral with `B` at one link and `A + B` at the others, set by set.** -/
theorem linkPP_update_const_add_eq_sum (A B : ℝ[X]) (e : Link3D M) (V : Link3D M → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M ↦ A + B) e B) V =
      ∑ T ∈ (Finset.univ.erase e).powerset, linkPP (setFam A B (insert e T)) V := by
  unfold linkPP PP
  rw [← integral_finsetSum _ fun T _ ↦
    integrable_of_continuous_site
      (continuous_polyF (setFam A B (insert e T)) (fun f : Link3D M ↦ f.1) far V Finset.univ)]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun τ ↦ polyF_update_const_add_eq_sum A B e V τ)

/-- **The sum over the links of the integrals with `B` at one link.** Every set of links counts
as many times as it has links. -/
theorem sum_linkPP_update_eq (A B : ℝ[X]) (V : Link3D M → SU2Group) :
    ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ A + B) e B) V =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset,
        (T.card : ℝ) * linkPP (setFam A B T) V := by
  have h1 : ∀ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ A + B) e B) V =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset,
        if e ∈ T then linkPP (setFam A B T) V else 0 := fun e ↦
    (linkPP_update_const_add_eq_sum A B e V).trans
      (sum_powerset_insert e fun T ↦ linkPP (setFam A B T) V)
  rw [Finset.sum_congr rfl fun e _ ↦ h1 e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hT : (Finset.univ.filter fun e : Link3D M ↦ e ∈ T) = T := by
    ext e
    simp
  rw [← Finset.sum_filter, hT, Finset.sum_const, nsmul_eq_mul]

/-- The integral of `A + B` at every link less the integral of `A` at every link is the sum
over the sets that are not empty. -/
theorem linkPP_const_add_sub (A B : ℝ[X]) (V : Link3D M → SU2Group) :
    linkPP (fun _ : Link3D M ↦ A + B) V - linkPP (fun _ : Link3D M ↦ A) V =
      ∑ T ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅, linkPP (setFam A B T) V := by
  rw [linkPP_const_add_eq_sum, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
    setFam_empty]
  ring

/-- **Twice the difference of the two integrals.** For `A`, `B` in the cone, twice
`linkPP (A + B) − linkPP A` is at most the sum over the links of the integrals with `B` at the
link and `A + B` at the others, plus the sum of the integrals with `B` at the link and `A` at
the others. -/
theorem two_mul_linkPP_sub_le {A B : ℝ[X]} (hA : SNN A) (hB : SNN B)
    (V : Link3D M → SU2Group) :
    2 * (linkPP (fun _ : Link3D M ↦ A + B) V - linkPP (fun _ : Link3D M ↦ A) V) ≤
      ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ A + B) e B) V +
        ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ A) e B) V := by
  have h0 : ∀ T : Finset (Link3D M), 0 ≤ linkPP (setFam A B T) V := fun T ↦
    linkPP_nonneg _ (fun e ↦ snn_setFam hA hB T e) V
  have h := two_mul_sum_nonempty_le (fun T : Finset (Link3D M) ↦ linkPP (setFam A B T) V) h0
  have e1 : ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ A) e B) V =
      ∑ e : Link3D M, linkPP (setFam A B {e}) V :=
    Finset.sum_congr rfl fun e _ ↦ by rw [update_const_eq_setFam]
  rw [linkPP_const_add_sub, sum_linkPP_update_eq, e1]
  exact h

/-- **The difference of the two integrals.** For `A`, `B` in the cone, `linkPP (A + B) −
linkPP A` is at most the sum over the links of the integrals with `B` at the link and `A + B`
at the others. -/
theorem linkPP_sub_le_sum {A B : ℝ[X]} (hA : SNN A) (hB : SNN B) (V : Link3D M → SU2Group) :
    linkPP (fun _ : Link3D M ↦ A + B) V - linkPP (fun _ : Link3D M ↦ A) V ≤
      ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ A + B) e B) V := by
  have h0 : ∀ T : Finset (Link3D M), 0 ≤ linkPP (setFam A B T) V := fun T ↦
    linkPP_nonneg _ (fun e ↦ snn_setFam hA hB T e) V
  rw [linkPP_const_add_sub, sum_linkPP_update_eq]
  exact sum_nonempty_le_card (fun T : Finset (Link3D M) ↦ linkPP (setFam A B T) V) h0

end Sets

/-! ## Section 4. The layers of the spins zero, one half and one as integrals of families -/

section Layers

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The part of the spins zero and one half is the integral of the family with `hP t` at every
link. -/
theorem halfLayer_eq_linkPP (t : ℝ) (V : Link3D M → SU2Group) :
    halfLayer t V = linkPP (fun _ : Link3D M ↦ hP t) V := by
  unfold halfLayer linkPP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change ∏ e : Link3D M, (1 + 2 * t * linkF V τ e) =
    polyF (fun _ : Link3D M ↦ hP t) (fun f : Link3D M ↦ f.1) far V Finset.univ τ
  unfold polyF
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  change 1 + 2 * t * linkF V τ e = (hP t).eval (bondF τ e.1 (far e) (V e))
  rw [eval_hP]
  rfl

/-- The integral with `c · S_2` at one link and the part of the spins zero and one half at the
others is `c` times the layer with the spin one at the link. -/
theorem linkPP_half_spin_one (t c : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M ↦ hP t) e (C c * sP 2)) V =
      c * oneLayer t e (Finset.univ.erase e) V := by
  rw [oneLayer_eq_integral_leadF, ← integral_const_mul]
  unfold linkPP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF (Function.update (fun _ : Link3D M ↦ hP t) e (C c * sP 2))
      (fun f : Link3D M ↦ f.1) far V Finset.univ τ = c * leadF t e V τ
  unfold polyF leadF
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun f hf ↦ ?_)
  · change (Function.update (fun _ : Link3D M ↦ hP t) e (C c * sP 2) e).eval
        (bondF τ e.1 (far e) (V e)) = c * (linkF V τ e ^ 2 - 1)
    rw [Function.update_self, eval_mul, eval_C, eval_sP_two]
    rfl
  · have hne : f ≠ e := Finset.ne_of_mem_erase hf
    change (Function.update (fun _ : Link3D M ↦ hP t) e (C c * sP 2) f).eval
        (bondF τ f.1 (far f) (V f)) = 1 + 2 * t * linkF V τ f
    rw [Function.update_of_ne hne, eval_hP]
    rfl

/-- **The cut layer in two parts.** It is the integral of the weight cut at the spin three
less the integral of the weight cut at the spin one, plus the integral of the weight cut at the
spin one less the part of the spins zero and one half. -/
theorem hiLayerJ_eq_sub (β : ℝ) (V : Link3D M → SU2Group) :
    hiLayerJ β V =
      (linkPP (fun _ : Link3D M ↦ wP β) V - linkPP (fun _ : Link3D M ↦ h2P β) V) +
        (linkPP (fun _ : Link3D M ↦ h2P β) V -
          linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) := by
  have h1 := cutLayer_eq_linkPP β V
  have h2 := halfLayer_eq_linkPP (spinLevel 1 β) V
  linarith

end Layers

/-! ## Section 5. Against the weight of the slice -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The integral of the cut layer against the weight of the slice, in its two parts. -/
theorem integral_hiLayerJ_eq_add (β : ℝ) :
    ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∫ V, (linkPP (fun _ : Link3D M ↦ wP β) V - linkPP (fun _ : Link3D M ↦ h2P β) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        ∫ V, (linkPP (fun _ : Link3D M ↦ h2P β) V -
            linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hD : Integrable (fun V : Link3D M → SU2Group ↦
      (linkPP (fun _ : Link3D M ↦ wP β) V - linkPP (fun _ : Link3D M ↦ h2P β) V) *
        spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    integrable_of_continuous_slice
      (((continuous_linkPP _).sub (continuous_linkPP _)).mul hS)
  have hE : Integrable (fun V : Link3D M → SU2Group ↦
      (linkPP (fun _ : Link3D M ↦ h2P β) V -
          linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
        spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    integrable_of_continuous_slice
      (((continuous_linkPP _).sub (continuous_linkPP _)).mul hS)
  rw [← integral_add hD hE]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change hiLayerJ β V * spatW SU2Group (wilsonP χ β) V =
    (linkPP (fun _ : Link3D M ↦ wP β) V - linkPP (fun _ : Link3D M ↦ h2P β) V) *
        spatW SU2Group (wilsonP χ β) V +
      (linkPP (fun _ : Link3D M ↦ h2P β) V -
          linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
        spatW SU2Group (wilsonP χ β) V
  rw [hiLayerJ_eq_sub β V]
  ring

/-- **Twice the integral of the part of the spin one.** Twice the integral against the weight
of the slice of the weight cut at the spin one less the part of the spins zero and one half is
at most the sum over the links of the integrals with the spin one at the link and the weight
cut at the spin one at the others, plus `cJ β 2` times the sum of the integrals of the layers
with the spin one at one link. -/
theorem two_mul_integral_spin_one_sub_le {β : ℝ} (hβ : 0 ≤ β) :
    2 * ∫ V, (linkPP (fun _ : Link3D M ↦ h2P β) V -
          linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∑ e : Link3D M,
          ∫ V, linkPP (Function.update (fun _ : Link3D M ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        cJ β 2 * ∑ e : Link3D M,
          ∫ V, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦
    spatW_nonneg SU2Group (fun _ _ ↦ (Real.exp_pos _).le) V
  have hf : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      linkPP (Function.update (fun _ : Link3D M ↦ h2P β) e (s2P β)) V *
        spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have hl : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
        spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice
      (continuous_const.mul ((continuous_oneLayer_slice (spinLevel 1 β) e).mul hS))
  have hh : Integrable (fun V : Link3D M → SU2Group ↦
      2 * ((linkPP (fun _ : Link3D M ↦ h2P β) V -
          linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
        spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) :=
    integrable_of_continuous_slice
      (continuous_const.mul (((continuous_linkPP _).sub (continuous_linkPP _)).mul hS))
  have hpt : ∀ V : Link3D M → SU2Group,
      2 * ((linkPP (fun _ : Link3D M ↦ h2P β) V -
          linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
        spatW SU2Group (wilsonP χ β) V) ≤
        ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V +
          ∑ e : Link3D M, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
            spatW SU2Group (wilsonP χ β) V) := by
    intro V
    have h2 : 2 * (linkPP (fun _ : Link3D M ↦ h2P β) V -
          linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) ≤
        ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ h2P β) e (s2P β)) V +
          ∑ e : Link3D M,
            linkPP (Function.update (fun _ : Link3D M ↦ hP (spinLevel 1 β)) e (s2P β)) V :=
      two_mul_linkPP_sub_le (snn_hP (spinLevel_nonneg 1 hβ)) (snn_s2P hβ) V
    have e1 : ∑ e : Link3D M,
          linkPP (Function.update (fun _ : Link3D M ↦ hP (spinLevel 1 β)) e (s2P β)) V =
        ∑ e : Link3D M, cJ β 2 * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V :=
      Finset.sum_congr rfl fun e _ ↦ linkPP_half_spin_one (spinLevel 1 β) (cJ β 2) e V
    rw [e1] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (hS0 V)
    have e2 : (∑ e : Link3D M,
            linkPP (Function.update (fun _ : Link3D M ↦ h2P β) e (s2P β)) V +
          ∑ e : Link3D M, cJ β 2 * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V) *
          spatW SU2Group (wilsonP χ β) V =
        ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V +
          ∑ e : Link3D M, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
            spatW SU2Group (wilsonP χ β) V) := by
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun e _ ↦ mul_assoc _ _ _)
    rw [e2] at h3
    have e3 : 2 * (linkPP (fun _ : Link3D M ↦ h2P β) V -
            linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
          spatW SU2Group (wilsonP χ β) V =
        2 * ((linkPP (fun _ : Link3D M ↦ h2P β) V -
            linkPP (fun _ : Link3D M ↦ hP (spinLevel 1 β)) V) *
          spatW SU2Group (wilsonP χ β) V) := mul_assoc _ _ _
    rw [e3] at h3
    exact h3
  have hR : Integrable (fun V : Link3D M → SU2Group ↦
      ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ h2P β) e (s2P β)) V *
          spatW SU2Group (wilsonP χ β) V +
        ∑ e : Link3D M, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) :=
    (integrable_finsetSum _ fun e _ ↦ hf e).add (integrable_finsetSum _ fun e _ ↦ hl e)
  have hint := integral_mono hh hR hpt
  rw [integral_const_mul, integral_sum_add_two hf hl] at hint
  have e4 : ∀ e : Link3D M,
      ∫ V, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V) ∂(sliceHaar3D SU2Group M) =
        cJ β 2 * ∫ V, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := fun e ↦
    integral_const_mul _ _
  rw [Finset.sum_congr rfl fun e _ ↦ e4 e, ← Finset.mul_sum] at hint
  exact hint

/-- **The integral of the weight cut at the spin three less the weight cut at the spin one.**
It is at most the sum over the links of the integrals with the spins from three halves at the
link and the weight cut at the spin three at the others. -/
theorem integral_cut_sub_spin_one_le_sum {β : ℝ} (hβ : 0 ≤ β) :
    ∫ V, (linkPP (fun _ : Link3D M ↦ wP β) V - linkPP (fun _ : Link3D M ↦ h2P β) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∑ e : Link3D M,
        ∫ V, linkPP (Function.update (fun _ : Link3D M ↦ wP β) e (r3P β)) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦
    spatW_nonneg SU2Group (fun _ _ ↦ (Real.exp_pos _).le) V
  have hf : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      linkPP (Function.update (fun _ : Link3D M ↦ wP β) e (r3P β)) V *
        spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have hD : Integrable (fun V : Link3D M → SU2Group ↦
      (linkPP (fun _ : Link3D M ↦ wP β) V - linkPP (fun _ : Link3D M ↦ h2P β) V) *
        spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    integrable_of_continuous_slice
      (((continuous_linkPP _).sub (continuous_linkPP _)).mul hS)
  have hfam : (fun _ : Link3D M ↦ wP β) = fun _ : Link3D M ↦ h2P β + r3P β :=
    funext fun _ ↦ wP_eq β
  have hpt : ∀ V : Link3D M → SU2Group,
      (linkPP (fun _ : Link3D M ↦ wP β) V - linkPP (fun _ : Link3D M ↦ h2P β) V) *
          spatW SU2Group (wilsonP χ β) V ≤
        ∑ e : Link3D M, linkPP (Function.update (fun _ : Link3D M ↦ wP β) e (r3P β)) V *
          spatW SU2Group (wilsonP χ β) V := by
    intro V
    have h2 := linkPP_sub_le_sum (snn_h2P hβ) (snn_r3P hβ) V
    rw [← hfam] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (hS0 V)
    rw [Finset.sum_mul] at h3
    exact h3
  have hint := integral_mono hD (integrable_finsetSum _ fun e _ ↦ hf e) hpt
  rw [integral_finsetSum _ fun e _ ↦ hf e] at hint
  exact hint

end Slice

/-! ## Section 6. The slice of side four at the window, and the first rung -/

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

/-- **The ceiling of the cut layer from the sea cut at the spin one.** On the slice of side
four at the window: if the sum over the links of the integrals with the spin one at one link
and the weight cut at the spin one at the others is at most `A₂` times the total of the weight,
and the integral of the weight cut at the spin three less the weight cut at the spin one is at
most `B₃` times the total, the integral of `hiLayerJ β V` is at most
`(A₂ + 1139 / 100000) / 2 + B₃` times the total. -/
theorem integral_hiLayerJ_le_of_spin_one_sea {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {A₂ B₃ : ℝ}
    (hA : ∑ e : Link3D M4,
          ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        A₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
    (hB : ∫ V, (linkPP (fun _ : Link3D M4 ↦ wP β) V -
            linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        B₃ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      ((A₂ + 1139 / 100000) / 2 + B₃) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ0 : 0 ≤ β := by linarith
  have hsplit := integral_hiLayerJ_eq_add (M := M4) β
  have h2 := two_mul_integral_spin_one_sub_le (M := M4) hβ0
  rw [lead_family_eq β] at h2
  have hlead := lead_side_four_window_le hβ1 hβ2
  simp only [oneLayerAll_eq_erase] at hlead
  linarith

/-- **The first rung of SU(2) from the sea cut at the spin one.** On the slice
`fun _ ↦ 2 * 2`, with `(A₂ + 1139 / 100000) / 2 + B₃ ≤ 373 / 10000`: if on the window
`0.32956 ≤ β ≤ 0.32957` the sum over the links `e` of the integrals against the weight of the
slice with the spin one at `e` and the weight cut at the spin one at every other link is at
most `A₂` times the total of the weight, and the integral of the weight cut at the spin three
less the weight cut at the spin one is at most `B₃` times the total, then the coupling one step
after `1 / 10` is a cold coupling, and from a size on the swap defect at `1 / 10` is at most
`1 / 700` and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_spin_one_sea {A₂ B₃ : ℝ}
    (hnum : (A₂ + 1139 / 100000) / 2 + B₃ ≤ 373 / 10000)
    (hA : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∑ e : Link3D M4,
          ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        A₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
    (hB : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, (linkPP (fun _ : Link3D M4 ↦ wP β) V -
            linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        B₃ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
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
    exact (integral_hiLayerJ_le_of_spin_one_sea hβ1 hβ2 (hA β hβ1 hβ2) (hB β hβ1 hβ2)).trans
      (mul_le_mul_of_nonneg_right hnum hq)

/-- **The same with the second bound asked of the sources.** The second hypothesis is the bound
`B₃` of the sum over the links of the integrals with the spins from three halves at one link
and the weight cut at the spin three at every other link. -/
theorem su2_first_rung_from_tenth_of_spin_one_sea_sources {A₂ B₃ : ℝ}
    (hnum : (A₂ + 1139 / 100000) / 2 + B₃ ≤ 373 / 10000)
    (hA : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∑ e : Link3D M4,
          ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        A₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
    (hB : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∑ e : Link3D M4,
          ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        B₃ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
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
  su2_first_rung_from_tenth_of_spin_one_sea hnum hA fun β hβ1 hβ2 ↦
    (integral_cut_sub_spin_one_le_sum (M := M4) (by linarith)).trans (hB β hβ1 hβ2)

end Rung

end

end Aperanton.FirstRungFromTheSpinOneSea4D
