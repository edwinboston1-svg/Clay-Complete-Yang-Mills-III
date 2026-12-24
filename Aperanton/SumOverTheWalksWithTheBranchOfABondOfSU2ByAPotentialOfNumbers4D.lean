/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LoweredNetArrivalOfABondOfSU2ByTheSumOverItsWalksWithTheBranch4D
import Aperanton.LinkForceSchwingerDyson4D

/-!
# The sum over the walks with the branch of a bond of SU(2) by a potential of numbers

Namespace `Aperanton.BranchSumByAPotentialOfNumbers4D`.

The sum over the walks with the branch (`brSum`) of a bond in a sea of members with one marked
link `g` is bounded, at every field, by numbers on the states (a level of `g`, a site, a link)
that satisfy a finite system of inequalities, times the integral of the family of the sea.

The setting. The members of the links other than `g` are members of the sea: each has a
multiplier `ml x ≥ 0` with `ml x · Q0 − poly x` in the cone (`Q0` the member of the sea), the
member that goes on has `ml (nxt x) ≤ b · ml x`, the member of the branch is flat with
`ml (brn x) ≤ lamc · ml x`. The member of `g` runs through states `lev s`, `s` in an index
type: where `lev s` is not flat, the member that goes on is `lev (nx s)` and the member of the
branch is `lev (br s)`; and `R s` is the density of `poly (lev s)` at `g`: the integral of the
family of the sea with `poly (lev s)` at `g` is at most `R s` times the integral of the family
of the sea, at every field.

* `chi_sq_le_four`: the square of the character of SU(2) is at most four.
* `linkPP_eq_zero_of_member`, `linkPP_scale`, `linkPP_mono`: the integral of a family with a
  zero member, of a family of multiples, and its growth in the order of the cone.
* `Dead`, `brSum_eq_zero_of_dead`, `brSum_eq_zero_of_flat`: the sum over the walks is zero in a
  state with a flat member whose polynomial is zero, and through a link with a flat member.
* `seaWt`, `seaWtOff`, `seaWt_eq`, `seaWt_update_ne`, `seaWt_update_g`: the product of the
  multipliers of the links other than `g`.
* `linkPP_fam_le`: the integral of the family of a state is at most the product of the
  multipliers times the integral of the family of the sea with the member of `g` at `g`.
* `brSum_le_potential`: THE STATEMENT. If the numbers `A s c i ≥ 0` satisfy, for the first
  site `a`:
  at a link `i ≠ g` at `c`:
  `[oth c i = a] 4 b R s + (b / 2) Σ_{k ≠ i at oth c i} A s (oth c i) k
  + eps Σ_{k ≠ i at c} A s c k + [c = a] 2 lamc R s ≤ A s c i`, with `lamc ≤ eps (4 − θ)`;
  at `g`, where `lev s` is not flat:
  `[oth c g = a] 4 R (nx s) + (1 / 2) Σ_{k ≠ g at oth c g} A (nx s) (oth c g) k
  + [c = a] 2 R (br s) + epsg Σ_{k at c} A (br s) c k ≤ A s c g`, with `1 ≤ epsg (4 − θ)`;
  then for every state with `lev s` at `g` and members of the sea at the other links,
  `brSum K n st a c p i V ≤ seaWt st · A s c i · linkPP (sea) V`.
* `seaWt_const`: in the state with one member of the sea of multiplier one at every link other
  than `g`, the product of the multipliers is one.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the ceiling of the square of the character is
`4`, its supremum; the weights `1 / 2`, `1 / 4`, `1 / (4 − θ)` are those of `brSum`. For the
weight cut at the spin three on the window of the first rung (`b = 0.3297`, `θ = 1 / 25`,
`lamc = 0.00192`) the least numbers of the system give the densities `0.1073`, `0.01275`,
`0.00276` of `X`, `S₂`, `S₃` at a link (the tables of the potentials on the side four).

THE CONTROLS: where the member of `g` is flat the sum through `g` is zero and nothing is asked
of `A s c g`; the term `k = i` of the branch sum at a link of the sea is zero because the member
of the branch of a member of the sea is flat, so the system holds the sum over `k ≠ i` there; at
`g` the member of the branch may be any member (for `S₃` it is `2 X`), and its sum runs over
all the links at the site, `g` among them. With a state whose polynomial is zero as the branch
of `g` (`R = 0`, `A = 0`) the inequality at `g` is the one of a chain of levels.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the densities of the spins from
three halves at a link of the weight cut at the spin three, pointwise in the field.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.BranchSumByAPotentialOfNumbers4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.StartOfTheLinesOfALink4D (PP_mono_fam)
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.NetArrivalThroughTheLinks4D
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.SumOverTheWalksWithTheBranch4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The character, a zero member, a family of multiples -/

/-- The square of the character of SU(2) is at most four. -/
theorem chi_sq_le_four (y : SU2Group) : χ y ^ 2 ≤ 4 := by
  have h := abs_le.mp (su2_abs_charPlaq_le_two y)
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]

/-- The integral of a family with a zero member is zero. -/
theorem linkPP_eq_zero_of_member {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    {e0 : Link3D M} (h : P e0 = 0) (V : Link3D M → SU2Group) : linkPP P V = 0 := by
  unfold linkPP PP
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF P (fun e : Link3D M ↦ e.1) far V Finset.univ τ = 0
  unfold polyF
  refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
  rw [h, eval_zero]

/-- The integral of a family of multiples is the product of the factors times the integral of
the family. -/
theorem linkPP_scale {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Link3D M → ℝ)
    (F : Link3D M → ℝ[X]) (V : Link3D M → SU2Group) :
    linkPP (fun e ↦ C (w e) * F e) V = (∏ e, w e) * linkPP F V := by
  unfold linkPP PP
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF (fun e ↦ C (w e) * F e) (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
    (∏ e, w e) * polyF F (fun e : Link3D M ↦ e.1) far V Finset.univ τ
  unfold polyF
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [eval_mul, eval_C]

/-- The integral of a family grows with the family, in the order of the cone. -/
theorem linkPP_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {P P' : Link3D M → ℝ[X]}
    (hP : ∀ e, SNN (P e)) (hP' : ∀ e, SNN (P' e)) (h : ∀ e, SNN (P' e - P e))
    (V : Link3D M → SU2Group) : linkPP P V ≤ linkPP P' V :=
  PP_mono_fam _ far V (fun i _ ↦ hP i) (fun i _ ↦ hP' i) fun i _ ↦ h i

/-! ## Section 2. States with a dead member -/

/-- A dead member: flat, with the polynomial zero. -/
def Dead {κ : Type} {θ : ℝ} (K : Chain κ θ) (x : κ) : Prop :=
  K.flat x ∧ K.poly x = 0

/-- **The sum over the walks is zero in a state with a dead member.** -/
theorem brSum_eq_zero_of_dead {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (K : Chain κ θ) (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x)) (V : Link3D M → SU2Group) :
    ∀ (n : ℕ) (st : Link3D M → κ), (∀ e, K.adm (st e)) → ∀ e0 : Link3D M, Dead K (st e0) →
      ∀ (a c : Site3D M) (p : List (Step M)) (i : Link3D M), brSum K n st a c p i V = 0 := by
  intro n
  induction n with
  | zero =>
    intro st _ e0 _ a c p i
    rw [brSum]
  | succ m ih =>
    intro st hst e0 hd a c p i
    have hdN : Dead K (stepSt K st i e0) := by
      unfold stepSt
      by_cases h : e0 = i
      · rw [h, Function.update_self]
        rw [h] at hd
        exact ⟨hfn _ (hst i) hd.1, K.flat_nxt _ (hst i) hd.1⟩
      · rw [Function.update_of_ne h]
        exact hd
    have hdB : Dead K (brSt K st i e0) := by
      unfold brSt
      by_cases h : e0 = i
      · rw [h, Function.update_self]
        rw [h] at hd
        exact ⟨hfb _ (hst i) hd.1, K.flat_brn _ (hst i) hd.1⟩
      · rw [Function.update_of_ne h]
        exact hd
    have z1 : linkPP (fam K (stepSt K st i)) V = 0 :=
      linkPP_eq_zero_of_member (fam K (stepSt K st i)) (e0 := e0) hdN.2 V
    have z3 : linkPP (fam K (brSt K st i)) V = 0 :=
      linkPP_eq_zero_of_member (fam K (brSt K st i)) (e0 := e0) hdB.2 V
    have s2 : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        brSum K m (stepSt K st i) a (oth c i) (p ++ [(i, stB c i)]) k V = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ih _ (adm_stepSt K hst i) e0 hdN a (oth c i) _ k
    have s4 : ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ih _ (adm_brSt K hst i) e0 hdB a c p k
    rw [brSum, z1, z3, s2, s4]
    split_ifs <;> ring

/-- **The sum over the walks through a link with a flat member is zero.** -/
theorem brSum_eq_zero_of_flat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (K : Chain κ θ) (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x)) (V : Link3D M → SU2Group) (n : ℕ)
    (st : Link3D M → κ) (hst : ∀ e, K.adm (st e)) (a c : Site3D M) (p : List (Step M))
    {i : Link3D M} (hf : K.flat (st i)) : brSum K n st a c p i V = 0 := by
  cases n with
  | zero => rw [brSum]
  | succ m =>
    have hdN : Dead K (stepSt K st i i) := by
      unfold stepSt
      rw [Function.update_self]
      exact ⟨hfn _ (hst i) hf, K.flat_nxt _ (hst i) hf⟩
    have hdB : Dead K (brSt K st i i) := by
      unfold brSt
      rw [Function.update_self]
      exact ⟨hfb _ (hst i) hf, K.flat_brn _ (hst i) hf⟩
    have z1 : linkPP (fam K (stepSt K st i)) V = 0 :=
      linkPP_eq_zero_of_member (fam K (stepSt K st i)) (e0 := i) hdN.2 V
    have z3 : linkPP (fam K (brSt K st i)) V = 0 :=
      linkPP_eq_zero_of_member (fam K (brSt K st i)) (e0 := i) hdB.2 V
    have s2 : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        brSum K m (stepSt K st i) a (oth c i) (p ++ [(i, stB c i)]) k V = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        brSum_eq_zero_of_dead K hfn hfb V m _ (adm_stepSt K hst i) i hdN a (oth c i) _ k
    have s4 : ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        brSum_eq_zero_of_dead K hfn hfb V m _ (adm_brSt K hst i) i hdB a c p k
    rw [brSum, z1, z3, s2, s4]
    split_ifs <;> ring

/-! ## Section 3. The product of the multipliers -/

/-- The product of the multipliers of the links other than `g`. -/
def seaWt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M) (ml : κ → ℝ)
    (st : Link3D M → κ) : ℝ :=
  ∏ e, (if e = g then 1 else ml (st e))

/-- The same product without the link `i`. -/
def seaWtOff {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M) (ml : κ → ℝ)
    (st : Link3D M → κ) (i : Link3D M) : ℝ :=
  ∏ e ∈ Finset.univ.erase i, (if e = g then 1 else ml (st e))

theorem seaWt_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M) (ml : κ → ℝ)
    (st : Link3D M → κ) {i : Link3D M} (hig : i ≠ g) :
    seaWt g ml st = ml (st i) * seaWtOff g ml st i := by
  unfold seaWt seaWtOff
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_right hig]

theorem seaWt_update_ne {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M)
    (ml : κ → ℝ) (st : Link3D M → κ) {i : Link3D M} (hig : i ≠ g) (x : κ) :
    seaWt g ml (Function.update st i x) = ml x * seaWtOff g ml st i := by
  unfold seaWt seaWtOff
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_right hig,
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun e he ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]

theorem seaWt_update_g {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M)
    (ml : κ → ℝ) (st : Link3D M → κ) (x : κ) :
    seaWt g ml (Function.update st g x) = seaWt g ml st := by
  unfold seaWt
  exact Finset.prod_congr rfl fun e _ ↦ by
    by_cases h : e = g
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Function.update_of_ne h]

theorem seaWtOff_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M)
    (ml : κ → ℝ) (st : Link3D M → κ) (h : ∀ e, e ≠ g → 0 ≤ ml (st e)) (i : Link3D M) :
    0 ≤ seaWtOff g ml st i := by
  unfold seaWtOff
  refine Finset.prod_nonneg fun e _ ↦ ?_
  by_cases he : e = g
  · rw [ite_eq_left he]
    exact zero_le_one
  · rw [ite_eq_right he]
    exact h e he

theorem seaWt_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M)
    (ml : κ → ℝ) (st : Link3D M → κ) (h : ∀ e, e ≠ g → 0 ≤ ml (st e)) : 0 ≤ seaWt g ml st := by
  unfold seaWt
  refine Finset.prod_nonneg fun e _ ↦ ?_
  by_cases he : e = g
  · rw [ite_eq_left he]
    exact zero_le_one
  · rw [ite_eq_right he]
    exact h e he

/-- In the state with one member of multiplier one at every link other than `g`, the product of
the multipliers is one. -/
theorem seaWt_const {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} (g : Link3D M) (ml : κ → ℝ)
    {x0 : κ} (hx0 : ml x0 = 1) (y : κ) :
    seaWt g ml (Function.update (fun _ : Link3D M ↦ x0) g y) = 1 := by
  unfold seaWt
  refine Finset.prod_eq_one fun e _ ↦ ?_
  by_cases he : e = g
  · rw [ite_eq_left he]
  · rw [ite_eq_right he, Function.update_of_ne he, hx0]

/-! ## Section 4. The family of a state against the family of the sea -/

/-- **The integral of the family of a state** is at most the product of the multipliers times
the integral of the family of the sea with the member of `g` at `g`. -/
theorem linkPP_fam_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ} (K : Chain κ θ)
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (g : Link3D M) (ml : κ → ℝ) (st : Link3D M → κ)
    (hg : K.adm (st g))
    (hsea : ∀ e, e ≠ g → K.adm (st e) ∧ 0 ≤ ml (st e) ∧
      SNN (C (ml (st e)) * Q0 - K.poly (st e)))
    (V : Link3D M → SU2Group) :
    linkPP (fam K st) V ≤
      seaWt g ml st * linkPP (Function.update (fun _ : Link3D M ↦ Q0) g (K.poly (st g))) V := by
  have hmono : linkPP (fam K st) V ≤
      linkPP (fun e ↦ C (if e = g then 1 else ml (st e)) *
        Function.update (fun _ : Link3D M ↦ Q0) g (K.poly (st g)) e) V := by
    refine linkPP_mono (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ?_) V
    · by_cases he : e = g
      · rw [he]
        exact K.snn _ hg
      · exact K.snn _ (hsea e he).1
    · by_cases he : e = g
      · rw [he, ite_eq_left rfl, Function.update_self, C_1, one_mul]
        exact K.snn _ hg
      · rw [ite_eq_right he, Function.update_of_ne he]
        exact hQ0.smul (hsea e he).2.1
    · by_cases he : e = g
      · rw [he, ite_eq_left rfl, Function.update_self, C_1, one_mul]
        change SNN (K.poly (st g) - K.poly (st g))
        rw [sub_self]
        exact SNN.zero
      · rw [ite_eq_right he, Function.update_of_ne he]
        exact (hsea e he).2.2
  exact le_of_le_of_eq hmono
    (linkPP_scale (fun e ↦ if e = g then 1 else ml (st e))
      (Function.update (fun _ : Link3D M ↦ Q0) g (K.poly (st g))) V)

/-! ## Section 5. The sum over the walks by a potential of numbers -/

/-- **THE STATEMENT. Numbers that satisfy the system bound the sum over the walks with the
branch**, at every field. -/
theorem brSum_le_potential {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (g : Link3D M) (a : Site3D M)
    (sea : κ → Prop) (ml : κ → ℝ) (hsa : ∀ x, sea x → K.adm x)
    (hsn : ∀ x, sea x → sea (K.nxt x)) (hsb : ∀ x, sea x → sea (K.brn x))
    (hm0 : ∀ x, sea x → 0 ≤ ml x) (hdom : ∀ x, sea x → SNN (C (ml x) * Q0 - K.poly x))
    {b lamc eps epsg : ℝ} (hl0 : 0 ≤ lamc) (heps : lamc ≤ eps * (4 - θ))
    (hepsg : 1 ≤ epsg * (4 - θ))
    (hmn : ∀ x, sea x → ml (K.nxt x) ≤ b * ml x)
    (hmb : ∀ x, sea x → ml (K.brn x) ≤ lamc * ml x) (hbf : ∀ x, sea x → K.flat (K.brn x))
    {σ : Type} (lev : σ → κ) (nx br : σ → σ) (hla : ∀ s, K.adm (lev s))
    (hnx : ∀ s, ¬ K.flat (lev s) → K.nxt (lev s) = lev (nx s))
    (hbr : ∀ s, ¬ K.flat (lev s) → K.brn (lev s) = lev (br s))
    (R : σ → ℝ) (hR0 : ∀ s, 0 ≤ R s)
    (hR : ∀ s, ∀ V : Link3D M → SU2Group,
      linkPP (Function.update (fun _ : Link3D M ↦ Q0) g (K.poly (lev s))) V ≤
        R s * linkPP (fun _ : Link3D M ↦ Q0) V)
    (A : σ → Site3D M → Link3D M → ℝ) (hA0 : ∀ s c i, 0 ≤ A s c i)
    (hsys : ∀ (s : σ) (c : Site3D M) (i : Link3D M), i ∈ atS Finset.univ c → i ≠ g →
      (if oth c i = a then 4 * b * R s else 0) +
          b / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i, A s (oth c i) k +
          eps * ∑ k ∈ (atS Finset.univ c).erase i, A s c k +
          (if c = a then 2 * lamc * R s else 0) ≤ A s c i)
    (hsysg : ∀ s : σ, ¬ K.flat (lev s) → ∀ c : Site3D M, g ∈ atS Finset.univ c →
      (if oth c g = a then 4 * R (nx s) else 0) +
          1 / 2 * ∑ k ∈ (atS Finset.univ (oth c g)).erase g, A (nx s) (oth c g) k +
          (if c = a then 2 * R (br s) else 0) +
          epsg * ∑ k ∈ atS Finset.univ c, A (br s) c k ≤ A s c g)
    (V : Link3D M → SU2Group) :
    ∀ (n : ℕ) (st : Link3D M → κ) (s : σ), st g = lev s →
      (∀ e, e ≠ g → sea (st e)) → ∀ (c : Site3D M) (p : List (Step M)) (i : Link3D M),
        i ∈ atS Finset.univ c →
          brSum K n st a c p i V ≤
            seaWt g ml st * A s c i * linkPP (fun _ : Link3D M ↦ Q0) V := by
  have hZ0 : 0 ≤ linkPP (fun _ : Link3D M ↦ Q0) V :=
    linkPP_nonneg (fun _ : Link3D M ↦ Q0) (fun _ ↦ hQ0) V
  have h5 : 0 < 4 - θ := by linarith [hθ1]
  have hinv0 : 0 ≤ 1 / (4 - θ) := div_nonneg zero_le_one h5.le
  intro n
  induction n with
  | zero =>
    intro st s _ hs c p i _
    rw [brSum]
    exact mul_nonneg (mul_nonneg (seaWt_nonneg g ml st fun e he ↦ hm0 _ (hs e he))
      (hA0 s c i)) hZ0
  | succ m ih =>
    intro st s hg hs c p i hi
    have hadm : ∀ e, K.adm (st e) := by
      intro e
      by_cases he : e = g
      · rw [he, hg]
        exact hla s
      · exact hsa _ (hs e he)
    have hW0 : 0 ≤ seaWt g ml st := seaWt_nonneg g ml st fun e he ↦ hm0 _ (hs e he)
    have hY0 : 0 ≤ seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V := mul_nonneg hW0 hZ0
    by_cases hig : i = g
    · -- the step through the marked link
      rw [hig] at hi ⊢
      by_cases hf : K.flat (lev s)
      · have hf' : K.flat (st g) := by
          rw [hg]
          exact hf
        rw [brSum_eq_zero_of_flat K hfn hfb V (m + 1) st hadm a c p hf']
        exact mul_nonneg (mul_nonneg hW0 (hA0 s c g)) hZ0
      · -- the state after the step
        have hgN : stepSt K st g g = lev (nx s) := by
          unfold stepSt
          rw [Function.update_self, hg]
          exact hnx s hf
        have hsN : ∀ e, e ≠ g → sea (stepSt K st g e) := by
          intro e he
          unfold stepSt
          rw [Function.update_of_ne he]
          exact hs e he
        have hwN : seaWt g ml (stepSt K st g) = seaWt g ml st := seaWt_update_g g ml st _
        have hadmN := adm_stepSt K hadm g
        have hD := linkPP_fam_le K Q0 hQ0 g ml (stepSt K st g) (hadmN g)
          (fun e he ↦ ⟨hadmN e, hm0 _ (hsN e he), hdom _ (hsN e he)⟩) V
        rw [hgN, hwN] at hD
        have hclose : χ (walkVal (p ++ [(g, stB c g)]) V) ^ 2 *
            linkPP (fam K (stepSt K st g)) V ≤
            4 * R (nx s) * (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
          have h4 := chi_sq_le_four (walkVal (p ++ [(g, stB c g)]) V)
          have hPP0 := linkPP_nonneg (fam K (stepSt K st g)) (fun e ↦ K.snn _ (hadmN e)) V
          have h1 : linkPP (fam K (stepSt K st g)) V ≤
              seaWt g ml st * (R (nx s) * linkPP (fun _ : Link3D M ↦ Q0) V) :=
            le_trans hD (mul_le_mul_of_nonneg_left (hR (nx s) V) hW0)
          have h2 := mul_le_mul h4 h1 hPP0 (by norm_num : (0 : ℝ) ≤ 4)
          linarith
        have hcont : ∑ k ∈ (atS Finset.univ (oth c g)).erase g,
            brSum K m (stepSt K st g) a (oth c g) (p ++ [(g, stB c g)]) k V ≤
            (∑ k ∈ (atS Finset.univ (oth c g)).erase g, A (nx s) (oth c g) k) *
              (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have h := ih (stepSt K st g) (nx s) hgN hsN (oth c g) (p ++ [(g, stB c g)]) k
            (Finset.mem_of_mem_erase hk)
          rw [hwN] at h
          linarith
        -- the state after the branch
        have hgB : brSt K st g g = lev (br s) := by
          unfold brSt
          rw [Function.update_self, hg]
          exact hbr s hf
        have hsB : ∀ e, e ≠ g → sea (brSt K st g e) := by
          intro e he
          unfold brSt
          rw [Function.update_of_ne he]
          exact hs e he
        have hwB : seaWt g ml (brSt K st g) = seaWt g ml st := seaWt_update_g g ml st _
        have hadmB := adm_brSt K hadm g
        have hD2 := linkPP_fam_le K Q0 hQ0 g ml (brSt K st g) (hadmB g)
          (fun e he ↦ ⟨hadmB e, hm0 _ (hsB e he), hdom _ (hsB e he)⟩) V
        rw [hgB, hwB] at hD2
        have hcloseB : χ (walkVal p V) ^ 2 * linkPP (fam K (brSt K st g)) V ≤
            4 * R (br s) * (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
          have h4 := chi_sq_le_four (walkVal p V)
          have hPP0 := linkPP_nonneg (fam K (brSt K st g)) (fun e ↦ K.snn _ (hadmB e)) V
          have h1 : linkPP (fam K (brSt K st g)) V ≤
              seaWt g ml st * (R (br s) * linkPP (fun _ : Link3D M ↦ Q0) V) :=
            le_trans hD2 (mul_le_mul_of_nonneg_left (hR (br s) V) hW0)
          have h2 := mul_le_mul h4 h1 hPP0 (by norm_num : (0 : ℝ) ≤ 4)
          linarith
        have hsumB : ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st g) a c p k V ≤
            (∑ k ∈ atS Finset.univ c, A (br s) c k) *
              (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have h := ih (brSt K st g) (br s) hgB hsB c p k hk
          rw [hwB] at h
          linarith
        have hSA0 : 0 ≤ ∑ k ∈ atS Finset.univ c, A (br s) c k :=
          Finset.sum_nonneg fun k _ ↦ hA0 (br s) c k
        have hSY0 : 0 ≤ (∑ k ∈ atS Finset.univ c, A (br s) c k) *
            (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := mul_nonneg hSA0 hY0
        have hbr' : (if c = a then
              1 / 4 * (2 * (χ (walkVal p V) ^ 2 * linkPP (fam K (brSt K st g)) V) +
                ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st g) a c p k V)
            else
              1 / (4 - θ) * ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st g) a c p k V) ≤
            ((if c = a then 2 * R (br s) else 0) +
              epsg * ∑ k ∈ atS Finset.univ c, A (br s) c k) *
              (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
          by_cases hca : c = a
          · rw [ite_eq_left hca, ite_eq_left hca]
            have h7 : 1 ≤ 4 * epsg := by
              have h10 : 0 ≤ epsg := by
                by_contra hneg
                exact absurd (mul_neg_of_neg_of_pos (not_le.mp hneg) h5)
                  (not_lt.mpr (le_trans zero_le_one hepsg))
              have h8 := mul_nonneg h10 hθ0
              linarith
            have h8 := mul_le_mul_of_nonneg_right h7 hSY0
            linarith
          · rw [ite_eq_right hca, ite_eq_right hca, zero_add]
            have h6 := mul_le_mul_of_nonneg_left hsumB hinv0
            have h7 : 1 / (4 - θ) ≤ epsg := by
              rw [div_le_iff₀ h5]
              exact hepsg
            have h8 := mul_le_mul_of_nonneg_right h7 hSY0
            linarith
        have hs2 := mul_le_mul_of_nonneg_right (hsysg s hf c hi) hY0
        rw [brSum]
        by_cases hua : oth c g = a
        · rw [ite_eq_left hua] at hs2 ⊢
          linarith
        · rw [ite_eq_right hua] at hs2 ⊢
          linarith
    · -- a step through a link of the sea
      have hx : sea (st i) := hs i hig
      have hgi : g ≠ i := Ne.symm hig
      have hoff0 : 0 ≤ seaWtOff g ml st i := seaWtOff_nonneg g ml st (fun e he ↦ hm0 _ (hs e he)) i
      -- the state after the step
      have hgN : stepSt K st i g = lev s := by
        unfold stepSt
        rw [Function.update_of_ne hgi, hg]
      have hsN : ∀ e, e ≠ g → sea (stepSt K st i e) := by
        intro e he
        unfold stepSt
        by_cases hei : e = i
        · rw [hei, Function.update_self]
          exact hsn _ hx
        · rw [Function.update_of_ne hei]
          exact hs e he
      have hwN : seaWt g ml (stepSt K st i) ≤ b * seaWt g ml st := by
        unfold stepSt
        rw [seaWt_update_ne g ml st hig, seaWt_eq g ml st hig]
        have h1 := mul_le_mul_of_nonneg_right (hmn _ hx) hoff0
        linarith
      have hWN0 : 0 ≤ seaWt g ml (stepSt K st i) :=
        seaWt_nonneg g ml _ fun e he ↦ hm0 _ (hsN e he)
      have hadmN := adm_stepSt K hadm i
      -- the state after the branch
      have hgB : brSt K st i g = lev s := by
        unfold brSt
        rw [Function.update_of_ne hgi, hg]
      have hsB : ∀ e, e ≠ g → sea (brSt K st i e) := by
        intro e he
        unfold brSt
        by_cases hei : e = i
        · rw [hei, Function.update_self]
          exact hsb _ hx
        · rw [Function.update_of_ne hei]
          exact hs e he
      have hwB : seaWt g ml (brSt K st i) ≤ lamc * seaWt g ml st := by
        unfold brSt
        rw [seaWt_update_ne g ml st hig, seaWt_eq g ml st hig]
        have h1 := mul_le_mul_of_nonneg_right (hmb _ hx) hoff0
        linarith
      have hWB0 : 0 ≤ seaWt g ml (brSt K st i) :=
        seaWt_nonneg g ml _ fun e he ↦ hm0 _ (hsB e he)
      have hadmB := adm_brSt K hadm i
      have hRl := hR s V
      have hRZ0 : 0 ≤ R s * linkPP (fun _ : Link3D M ↦ Q0) V := mul_nonneg (hR0 s) hZ0
      -- the closing term of the step
      have hD := linkPP_fam_le K Q0 hQ0 g ml (stepSt K st i) (hadmN g)
        (fun e he ↦ ⟨hadmN e, hm0 _ (hsN e he), hdom _ (hsN e he)⟩) V
      rw [hgN] at hD
      have hclose : χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (fam K (stepSt K st i)) V ≤
          4 * b * R s * (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
        have h4 := chi_sq_le_four (walkVal (p ++ [(i, stB c i)]) V)
        have hPP0 := linkPP_nonneg (fam K (stepSt K st i)) (fun e ↦ K.snn _ (hadmN e)) V
        have h1 : linkPP (fam K (stepSt K st i)) V ≤
            seaWt g ml (stepSt K st i) * (R s * linkPP (fun _ : Link3D M ↦ Q0) V) :=
          le_trans hD (mul_le_mul_of_nonneg_left hRl hWN0)
        have h2 : seaWt g ml (stepSt K st i) * (R s * linkPP (fun _ : Link3D M ↦ Q0) V) ≤
            b * seaWt g ml st * (R s * linkPP (fun _ : Link3D M ↦ Q0) V) :=
          mul_le_mul_of_nonneg_right hwN hRZ0
        have h3 := mul_le_mul h4 (le_trans h1 h2) hPP0 (by norm_num : (0 : ℝ) ≤ 4)
        linarith
      -- the sums of the next step
      have hcont : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          brSum K m (stepSt K st i) a (oth c i) (p ++ [(i, stB c i)]) k V ≤
          (∑ k ∈ (atS Finset.univ (oth c i)).erase i, A s (oth c i) k) *
            (b * (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have h := ih (stepSt K st i) s hgN hsN (oth c i) (p ++ [(i, stB c i)]) k
          (Finset.mem_of_mem_erase hk)
        have h2 : seaWt g ml (stepSt K st i) * A s (oth c i) k *
              linkPP (fun _ : Link3D M ↦ Q0) V ≤
            b * seaWt g ml st * A s (oth c i) k * linkPP (fun _ : Link3D M ↦ Q0) V :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hwN (hA0 s (oth c i) k)) hZ0
        linarith
      -- the closing term of the branch
      have hD2 := linkPP_fam_le K Q0 hQ0 g ml (brSt K st i) (hadmB g)
        (fun e he ↦ ⟨hadmB e, hm0 _ (hsB e he), hdom _ (hsB e he)⟩) V
      rw [hgB] at hD2
      have hcloseB : χ (walkVal p V) ^ 2 * linkPP (fam K (brSt K st i)) V ≤
          4 * lamc * R s * (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
        have h4 := chi_sq_le_four (walkVal p V)
        have hPP0 := linkPP_nonneg (fam K (brSt K st i)) (fun e ↦ K.snn _ (hadmB e)) V
        have h1 : linkPP (fam K (brSt K st i)) V ≤
            seaWt g ml (brSt K st i) * (R s * linkPP (fun _ : Link3D M ↦ Q0) V) :=
          le_trans hD2 (mul_le_mul_of_nonneg_left hRl hWB0)
        have h2 : seaWt g ml (brSt K st i) * (R s * linkPP (fun _ : Link3D M ↦ Q0) V) ≤
            lamc * seaWt g ml st * (R s * linkPP (fun _ : Link3D M ↦ Q0) V) :=
          mul_le_mul_of_nonneg_right hwB hRZ0
        have h3 := mul_le_mul h4 (le_trans h1 h2) hPP0 (by norm_num : (0 : ℝ) ≤ 4)
        linarith
      -- the sums of the branch
      have hbi : brSum K m (brSt K st i) a c p i V = 0 := by
        refine brSum_eq_zero_of_flat K hfn hfb V m (brSt K st i) hadmB a c p ?_
        unfold brSt
        rw [Function.update_self]
        exact hbf _ hx
      have hsumB : ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V ≤
          (∑ k ∈ (atS Finset.univ c).erase i, A s c k) *
            (lamc * (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V)) := by
        rw [← Finset.add_sum_erase _ _ hi, hbi, zero_add, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have h := ih (brSt K st i) s hgB hsB c p k (Finset.mem_of_mem_erase hk)
        have h2 : seaWt g ml (brSt K st i) * A s c k * linkPP (fun _ : Link3D M ↦ Q0) V ≤
            lamc * seaWt g ml st * A s c k * linkPP (fun _ : Link3D M ↦ Q0) V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwB (hA0 s c k)) hZ0
        linarith
      have hSA0 : 0 ≤ ∑ k ∈ (atS Finset.univ c).erase i, A s c k :=
        Finset.sum_nonneg fun k _ ↦ hA0 s c k
      have hSY0 : 0 ≤ (∑ k ∈ (atS Finset.univ c).erase i, A s c k) *
          (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := mul_nonneg hSA0 hY0
      have hbr' : (if c = a then
            1 / 4 * (2 * (χ (walkVal p V) ^ 2 * linkPP (fam K (brSt K st i)) V) +
              ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V)
          else
            1 / (4 - θ) * ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V) ≤
          ((if c = a then 2 * lamc * R s else 0) +
            eps * ∑ k ∈ (atS Finset.univ c).erase i, A s c k) *
            (seaWt g ml st * linkPP (fun _ : Link3D M ↦ Q0) V) := by
        by_cases hca : c = a
        · rw [ite_eq_left hca, ite_eq_left hca]
          have h7 : lamc ≤ 4 * eps := by
            have h10 : 0 ≤ eps := by
              by_contra hneg
              exact absurd (mul_neg_of_neg_of_pos (not_le.mp hneg) h5)
                (not_lt.mpr (le_trans hl0 heps))
            have h8 := mul_nonneg h10 hθ0
            linarith
          have h8 := mul_le_mul_of_nonneg_right h7 hSY0
          linarith
        · rw [ite_eq_right hca, ite_eq_right hca, zero_add]
          have h6 := mul_le_mul_of_nonneg_left hsumB hinv0
          have h7 : 1 / (4 - θ) * lamc ≤ eps := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h5]
            exact heps
          have h8 := mul_le_mul_of_nonneg_right h7 hSY0
          linarith
      have hs2 := mul_le_mul_of_nonneg_right (hsys s c i hi hig) hY0
      rw [brSum]
      by_cases hua : oth c i = a
      · rw [ite_eq_left hua] at hs2 ⊢
        linarith
      · rw [ite_eq_right hua] at hs2 ⊢
        linarith

end

end Aperanton.BranchSumByAPotentialOfNumbers4D
