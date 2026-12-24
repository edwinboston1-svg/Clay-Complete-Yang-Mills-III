/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NetArrivalOfABondOfSU2LoweredByTheBondWithXAtItsLink4D
import Aperanton.NetArrivalOfABondThroughTheLinksOfASliceOfSU2ByTheClosingTermsOfItsWalks4D

/-!
# The lowered net arrival of a bond of SU(2) by the sum over its walks with the branch

Namespace `Aperanton.SumOverTheWalksWithTheBranch4D`.

The rule of a step of the lowered net arrival (`linkLow_le_open`, `linkLow_le_closed` of the
module of the lowered net arrival) bounds the lowered net arrival of a bond through a link `i`
by one half of the lowered net arrivals of the next step, in the family with the member that
goes on at `i`, plus the bond before the step with the member of the branch at `i`; the start
(`linkLow_start_open`, `linkLow_start_closed`) bounds that bond by the lowered net arrivals of
its own family at the same site. Here the two are iterated to the end.

* `Chain κ θ`: THE MEMBERS. An index type `κ` of members with the polynomial `poly`, the
  member that goes on `nxt`, the member of the branch `brn`, and the constants of the rule:
  `sc` (taken off the member), `mc` (the coefficient of `X` taken off the net arrival), `tc`
  (taken off the derivative), `rc` (taken off the member that goes on; of either sign), `dc`
  (the constant of the second-derivative term), a rank `rk` and the predicate `flat` of the
  members that are constants; with the statements of the cone that the rule and the start ask,
  for the members of the predicate `adm`, which `nxt` and `brn` keep.
* `fam K st`: the family of the polynomials of a state `st : Link3D M → κ`; `stepSt`, `brSt`:
  the state after a step through `i` and after the branch at `i`.
* `brSum K n st a c p i V`: THE SUM OVER THE WALKS WITH THE BRANCH. Where the other site of `i`
  is the first site `a`: the square of the character of the closed walk times the integral of
  the family after the step; plus one half of the sum over the other links `k` at the other
  site of the sums of the state after the step; plus the branch: at `c ≠ a`, `1 / (4 − θ)`
  times the sum over ALL links `k` at `c` of the sums of the state after the branch, with the
  walk as it stands; at `c = a`, one quarter of twice the square of the character of the walk
  times the integral of the family after the branch plus the same sum.
* `brSum_nonneg`: the sum is not negative.
* `linkLow_le_brSum`: THE STATEMENT. For a state of admissible members, `0 ≤ θ ≤ 1` and `n`
  from the measure `stRk` of the state on (the sum of the ranks of its members), the lowered
  net arrival through a link at the site is at most the sum over the walks with the branch.
* `linkTP_le_brSum_open`, `linkTP_le_brSum_closed`: a bond by the sums over its walks:
  `(4 − θ) linkTP ≤ Σ_i brSum` at a site that is not the first site; at the first site
  `4 linkTP ≤ 2 χ² linkPP + Σ_i brSum`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no constant is chosen here; the weights
`1 / 2`, `1 / 4`, `1 / (4 − θ)` are those of the rule and of the start. With the member of the
branch the zero polynomial and `θ = 0` the sum is `closSum` of the module of the closing terms
plus terms that are zero.

THE CONTROLS: for a flat member the lowered net arrival is zero (`linkLow_eq_zero_of_const`)
and nothing is asked of the step; the measure of the state falls at a step and at a branch
(`rk_nxt`, `rk_brn` of the members that are not flat), so the recursion of depth `n` reaches
every walk when `n` is at least the measure.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the densities of the spins from
three halves at a link of the weight cut at the spin three, pointwise in the field.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SumOverTheWalksWithTheBranch4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.NetArrivalThroughTheLinks4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.LoweredNetArrival4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The members and their constants -/

/-- **The members of the links with the constants of the rule of a step.** For the members of
`adm`: the polynomial is in the cone; `sc`, `mc`, `tc` are not negative; the polynomial less
`sc`, `θ` times that less `mc X`, the polynomial less `sc` less `mc X`, and the derivative less
`tc` are in the cone; the member that goes on is the derivative less `rc`;
`rc ≤ (1 − θ) tc`, `4 rc + θ tc ≤ dc`, `(4 − θ) rc + θ tc ≤ dc`; `X Q'' − (Q' − tc) − dc` is
in the cone; the member of the branch is at least `Q'' − (X Q' − (Q − sc)) − mc X` in the order
of the cone; a flat member is the constant `sc`, has `mc = 0`, and the member that goes on and
the member of the branch are zero; at a member that is not flat the ranks of the member that
goes on and of the member of the branch are below its rank. -/
structure Chain (κ : Type) (θ : ℝ) where
  /-- The members of which the statements are asked. -/
  adm : κ → Prop
  /-- The polynomial of a member. -/
  poly : κ → ℝ[X]
  /-- The member that goes on after a passage. -/
  nxt : κ → κ
  /-- The member of the branch. -/
  brn : κ → κ
  /-- The constant taken off a member. -/
  sc : κ → ℝ
  /-- The coefficient of `X` taken off the net arrival. -/
  mc : κ → ℝ
  /-- The constant taken off the derivative of a member. -/
  tc : κ → ℝ
  /-- The constant taken off the member that goes on. -/
  rc : κ → ℝ
  /-- The constant of the second-derivative term. -/
  dc : κ → ℝ
  /-- The members that are constants. -/
  flat : κ → Prop
  /-- The rank of a member: it falls at a step and at a branch. -/
  rk : κ → ℕ
  adm_nxt : ∀ x, adm x → adm (nxt x)
  adm_brn : ∀ x, adm x → adm (brn x)
  snn : ∀ x, adm x → SNN (poly x)
  sc_nonneg : ∀ x, adm x → 0 ≤ sc x
  mc_nonneg : ∀ x, adm x → 0 ≤ mc x
  tc_nonneg : ∀ x, adm x → 0 ≤ tc x
  sub_snn : ∀ x, adm x → SNN (poly x - C (sc x))
  low_snn : ∀ x, adm x → SNN (C θ * (poly x - C (sc x)) - C (mc x) * X)
  up_snn : ∀ x, adm x → SNN (poly x - C (sc x) - C (mc x) * X)
  der_snn : ∀ x, adm x → SNN (derivative (poly x) - C (tc x))
  nxt_poly : ∀ x, adm x → poly (nxt x) = derivative (poly x) - C (rc x)
  rc_le : ∀ x, adm x → rc x ≤ (1 - θ) * tc x
  rc_dc : ∀ x, adm x → 4 * rc x + θ * tc x ≤ dc x
  rc_dc' : ∀ x, adm x → (4 - θ) * rc x + θ * tc x ≤ dc x
  dc_snn : ∀ x, adm x → SNN (X * derivative (derivative (poly x)) -
    (derivative (poly x) - C (tc x)) - C (dc x))
  brn_snn : ∀ x, adm x → SNN (poly (brn x) - (derivative (derivative (poly x)) -
    (X * derivative (poly x) - (poly x - C (sc x))) - C (mc x) * X))
  flat_eq : ∀ x, adm x → flat x → poly x = C (sc x)
  flat_mc : ∀ x, adm x → flat x → mc x = 0
  flat_nxt : ∀ x, adm x → flat x → poly (nxt x) = 0
  flat_brn : ∀ x, adm x → flat x → poly (brn x) = 0
  rk_nxt : ∀ x, adm x → ¬ flat x → rk (nxt x) < rk x
  rk_brn : ∀ x, adm x → ¬ flat x → rk (brn x) < rk x

/-- The family of the polynomials of a state. -/
def fam {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) (st : Link3D M → κ) :
    Link3D M → ℝ[X] :=
  fun e ↦ K.poly (st e)

/-- The state after a step through the link `i`. -/
def stepSt {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) (st : Link3D M → κ)
    (i : Link3D M) : Link3D M → κ :=
  Function.update st i (K.nxt (st i))

/-- The state after the branch at the link `i`. -/
def brSt {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) (st : Link3D M → κ)
    (i : Link3D M) : Link3D M → κ :=
  Function.update st i (K.brn (st i))

/-- The family of a state with one member changed. -/
theorem fam_update {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) (st : Link3D M → κ)
    (i : Link3D M) (x : κ) :
    fam K (Function.update st i x) = Function.update (fam K st) i (K.poly x) := by
  funext e
  by_cases h : e = i
  · rw [h]
    unfold fam
    rw [Function.update_self, Function.update_self]
  · unfold fam
    rw [Function.update_of_ne h, Function.update_of_ne h]

theorem fam_stepSt {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) (st : Link3D M → κ)
    (i : Link3D M) :
    fam K (stepSt K st i) = Function.update (fam K st) i (K.poly (K.nxt (st i))) :=
  fam_update K st i _

theorem fam_brSt {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) (st : Link3D M → κ)
    (i : Link3D M) :
    fam K (brSt K st i) = Function.update (fam K st) i (K.poly (K.brn (st i))) :=
  fam_update K st i _

/-- A state of admissible members with one member changed to an admissible member. -/
theorem adm_upd {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) {st : Link3D M → κ}
    (hst : ∀ e, K.adm (st e)) (i : Link3D M) {x : κ} (hx : K.adm x) :
    ∀ e, K.adm (Function.update st i x e) := by
  intro e
  by_cases h : e = i
  · rw [h, Function.update_self]
    exact hx
  · rw [Function.update_of_ne h]
    exact hst e

theorem adm_stepSt {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) {st : Link3D M → κ}
    (hst : ∀ e, K.adm (st e)) (i : Link3D M) : ∀ e, K.adm (stepSt K st i e) :=
  adm_upd K hst i (K.adm_nxt _ (hst i))

theorem adm_brSt {M : Fin 3 → ℕ} {κ : Type} {θ : ℝ} (K : Chain κ θ) {st : Link3D M → κ}
    (hst : ∀ e, K.adm (st e)) (i : Link3D M) : ∀ e, K.adm (brSt K st i e) :=
  adm_upd K hst i (K.adm_brn _ (hst i))

/-- The measure of a state: the sum of the ranks of its members. -/
def stRk {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ} (K : Chain κ θ)
    (st : Link3D M → κ) : ℕ :=
  ∑ e, K.rk (st e)

/-- The measure of a state with one member changed to a member of a lower rank. -/
theorem stRk_update_lt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (K : Chain κ θ) (st : Link3D M → κ) {i : Link3D M} {x : κ} (h1 : K.rk x < K.rk (st i)) :
    stRk K (Function.update st i x) < stRk K st := by
  have e1 : stRk K (Function.update st i x) =
      K.rk x + ∑ e ∈ Finset.univ.erase i, K.rk (st e) := by
    unfold stRk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun e he ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have e2 : stRk K st = K.rk (st i) + ∑ e ∈ Finset.univ.erase i, K.rk (st e) := by
    unfold stRk
    exact (Finset.add_sum_erase Finset.univ (fun e ↦ K.rk (st e)) (Finset.mem_univ i)).symm
  rw [e1, e2]
  exact Nat.add_lt_add_right h1 _

theorem stRk_stepSt_lt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (K : Chain κ θ) {st : Link3D M → κ} {i : Link3D M} (hx : K.adm (st i))
    (hf : ¬ K.flat (st i)) : stRk K (stepSt K st i) < stRk K st :=
  stRk_update_lt K st (K.rk_nxt _ hx hf)

theorem stRk_brSt_lt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (K : Chain κ θ) {st : Link3D M → κ} {i : Link3D M} (hx : K.adm (st i))
    (hf : ¬ K.flat (st i)) : stRk K (brSt K st i) < stRk K st :=
  stRk_update_lt K st (K.rk_brn _ hx hf)

/-! ## Section 2. The sum over the walks with the branch -/

/-- **The sum over the walks with the branch** of a bond that leaves the site `c` through the
link `i`, with the first site `a` and the walk `p` behind it. -/
def brSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ} (K : Chain κ θ) :
    ℕ → (Link3D M → κ) → Site3D M → Site3D M → List (Step M) → Link3D M →
      (Link3D M → SU2Group) → ℝ
  | 0, _, _, _, _, _, _ => 0
  | n + 1, st, a, c, p, i, V =>
    (if oth c i = a then
        χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 * linkPP (fam K (stepSt K st i)) V
      else 0) +
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        brSum K n (stepSt K st i) a (oth c i) (p ++ [(i, stB c i)]) k V +
      (if c = a then
        1 / 4 * (2 * (χ (walkVal p V) ^ 2 * linkPP (fam K (brSt K st i)) V) +
          ∑ k ∈ atS Finset.univ c, brSum K n (brSt K st i) a c p k V)
      else
        1 / (4 - θ) * ∑ k ∈ atS Finset.univ c, brSum K n (brSt K st i) a c p k V)

theorem brSum_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ} (K : Chain κ θ)
    (hθ1 : θ ≤ 1) (V : Link3D M → SU2Group) :
    ∀ (n : ℕ) (st : Link3D M → κ), (∀ e, K.adm (st e)) → ∀ (a c : Site3D M)
      (p : List (Step M)) (i : Link3D M), 0 ≤ brSum K n st a c p i V := by
  intro n
  induction n with
  | zero =>
    intro st _ a c p i
    exact le_of_eq (by rw [brSum])
  | succ m ih =>
    intro st hst a c p i
    have hn := adm_stepSt K hst i
    have hb := adm_brSt K hst i
    have h1 : 0 ≤ χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
        linkPP (fam K (stepSt K st i)) V :=
      mul_nonneg (sq_nonneg _) (linkPP_nonneg _ (fun e ↦ K.snn _ (hn e)) V)
    have h2 : 0 ≤ ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        brSum K m (stepSt K st i) a (oth c i) (p ++ [(i, stB c i)]) k V :=
      Finset.sum_nonneg fun k _ ↦ ih _ hn a (oth c i) _ k
    have h3 : 0 ≤ χ (walkVal p V) ^ 2 * linkPP (fam K (brSt K st i)) V :=
      mul_nonneg (sq_nonneg _) (linkPP_nonneg _ (fun e ↦ K.snn _ (hb e)) V)
    have h4 : 0 ≤ ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V :=
      Finset.sum_nonneg fun k _ ↦ ih _ hb a c _ k
    have h5 : 0 < 4 - θ := by linarith [hθ1]
    have h6 : 0 ≤ 1 / (4 - θ) * ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V :=
      mul_nonneg (div_nonneg zero_le_one h5.le) h4
    rw [brSum]
    split_ifs <;> linarith

/-! ## Section 3. The lowered net arrival through a flat member -/

/-- The lowered net arrival holds the constants `s`, `μ` at its own link alone. -/
theorem linkLow_congr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) {s s' μ μ' : Link3D M → ℝ} {i : Link3D M}
    (hs : s i = s' i) (hμ : μ i = μ' i) (V : Link3D M → SU2Group) :
    linkLow P a c p s μ i V = linkLow P a c p s' μ' i V := by
  unfold linkLow linkArrX
  rw [hs, hμ]

/-- **The lowered net arrival through a constant is zero.** -/
theorem linkLow_eq_zero_of_const {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (s μ : Link3D M → ℝ) {i : Link3D M}
    (hc : P i = C (s i)) (hm : μ i = 0) (V : Link3D M → SU2Group) :
    linkLow P a c p s μ i V = 0 := by
  have hd : derivative (P i) = 0 := by rw [hc, derivative_C]
  have e : X * derivative (P i) - (P i - C (s i)) = 0 := by
    rw [hd, mul_zero, hc, sub_self, sub_zero]
  unfold linkLow linkArrX
  rw [e, hd, linkTP_update_zero, linkTP_update_zero, hm]
  ring

/-- A bound of a multiple gives the bound of the quantity. -/
theorem le_inv_mul_of_mul_le {d T S : ℝ} (hd : 0 < d) (h : d * T ≤ S) : T ≤ 1 / d * S := by
  have h8 := mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one hd.le)
  have e9 : 1 / d * (d * T) = T := by
    rw [← mul_assoc, one_div_mul_cancel hd.ne', one_mul]
  rw [e9] at h8
  exact h8

/-! ## Section 4. The lowered net arrival by the sum over the walks with the branch -/

/-- **THE STATEMENT. The lowered net arrival of a bond is at most the sum over its walks with
the branch.** For a state of admissible members and `n` from the measure of the family on. -/
theorem linkLow_le_brSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (V : Link3D M → SU2Group) :
    ∀ (n : ℕ) (st : Link3D M → κ), (∀ e, K.adm (st e)) → stRk K st ≤ n →
      ∀ (a c : Site3D M) (p : List (Step M)) (i : Link3D M), i ∈ atS Finset.univ c →
        linkLow (fam K st) a c p (fun e ↦ K.sc (st e)) (fun e ↦ K.mc (st e)) i V ≤
          brSum K n st a c p i V := by
  intro n
  induction n with
  | zero =>
    intro st hst hn a c p i _
    by_cases hf : K.flat (st i)
    · exact le_of_eq_of_le
        (linkLow_eq_zero_of_const (fam K st) a c p (fun e ↦ K.sc (st e))
          (fun e ↦ K.mc (st e)) (K.flat_eq _ (hst i) hf) (K.flat_mc _ (hst i) hf) V)
        (brSum_nonneg K hθ1 V 0 st hst a c p i)
    · exfalso
      have h1 := stRk_stepSt_lt K (hst i) hf
      omega
  | succ m ih =>
    intro st hst hn a c p i hi
    by_cases hf : K.flat (st i)
    · exact le_of_eq_of_le
        (linkLow_eq_zero_of_const (fam K st) a c p (fun e ↦ K.sc (st e))
          (fun e ↦ K.mc (st e)) (K.flat_eq _ (hst i) hf) (K.flat_mc _ (hst i) hf) V)
        (brSum_nonneg K hθ1 V (m + 1) st hst a c p i)
    · have hx := hst i
      have hsnn : ∀ e, SNN (fam K st e) := fun e ↦ K.snn _ (hst e)
      have h5 : 0 < 4 - θ := by linarith [hθ1]
      have hadmN := adm_stepSt K hst i
      have hadmB := adm_brSt K hst i
      have hdegN : stRk K (stepSt K st i) ≤ m := by
        have h1 := stRk_stepSt_lt K hx hf
        omega
      have hdegB : stRk K (brSt K st i) ≤ m := by
        have h1 := stRk_brSt_lt K hx hf
        omega
      -- the constants of the next site
      have hsi : Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) i = K.tc (st i) :=
        Function.update_self i _ _
      have hs' : ∀ k, 0 ≤ Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) k := by
        intro k
        by_cases hki : k = i
        · rw [hki, hsi]
          exact K.tc_nonneg _ hx
        · rw [Function.update_of_ne hki]
          exact K.sc_nonneg _ (hst k)
      have hμ' : ∀ k, 0 ≤ (fun e ↦ K.mc (st e)) k := fun k ↦ K.mc_nonneg _ (hst k)
      have hq' : ∀ k, SNN (Function.update (fam K st) i (derivative (fam K st i)) k -
          C (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) k)) := by
        intro k
        by_cases hki : k = i
        · rw [hki, hsi, Function.update_self]
          exact K.der_snn _ hx
        · rw [Function.update_of_ne hki, Function.update_of_ne hki]
          exact K.sub_snn _ (hst k)
      have hθ' : ∀ k, k ≠ i → SNN (C θ * (fam K st k -
          C (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) k)) -
            C ((fun e ↦ K.mc (st e)) k) * X) := by
        intro k hki
        rw [Function.update_of_ne hki]
        exact K.low_snn _ (hst k)
      have hB : SNN (K.poly (K.brn (st i)) - (derivative (derivative (fam K st i)) -
          (X * derivative (fam K st i) - (fam K st i - C ((fun e ↦ K.sc (st e)) i))) -
            C ((fun e ↦ K.mc (st e)) i) * X)) := K.brn_snn _ hx
      have hρq : K.rc (st i) ≤
          (1 - θ) * Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) i := by
        rw [hsi]
        exact K.rc_le _ hx
      have hρd : 4 * K.rc (st i) +
          θ * Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) i ≤ K.dc (st i) := by
        rw [hsi]
        exact K.rc_dc _ hx
      have hρd' : (4 - θ) * K.rc (st i) +
          θ * Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) i ≤ K.dc (st i) := by
        rw [hsi]
        exact K.rc_dc' _ hx
      have hρ4 : 4 * K.rc (st i) ≤ K.dc (st i) := by
        have h1 := K.rc_dc _ hx
        have h2 := mul_nonneg hθ0 (K.tc_nonneg _ hx)
        linarith
      have hs'i : 0 ≤ Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) i := hs' i
      have hD0 : SNN (X * derivative (derivative (fam K st i)) -
          (derivative (fam K st i) -
            C (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) i)) -
          C (K.dc (st i))) := by
        rw [hsi]
        exact K.dc_snn _ hx
      -- the family after the step and after the branch
      have eN : Function.update (fam K st) i (derivative (fam K st i) - C (K.rc (st i))) =
          fam K (stepSt K st i) :=
        ((fam_stepSt K st i).trans
          (congrArg (Function.update (fam K st) i) (K.nxt_poly _ hx))).symm
      have eB : Function.update (fam K st) i (K.poly (K.brn (st i))) = fam K (brSt K st i) :=
        (fam_brSt K st i).symm
      -- the lowered net arrivals of the next step by the sums of the state after the step
      have hnext : ∀ (c' : Site3D M) (k : Link3D M), k ∈ (atS Finset.univ c').erase i →
          linkLow (fam K (stepSt K st i)) a c' (p ++ [(i, stB c i)])
              (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)))
              (fun e ↦ K.mc (st e)) k V ≤
            brSum K m (stepSt K st i) a c' (p ++ [(i, stB c i)]) k V := by
        intro c' k hk
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have e1 : stepSt K st i k = st k := Function.update_of_ne hki _ _
        have hs1 : Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) k =
            (fun e ↦ K.sc (stepSt K st i e)) k := by
          change Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)) k =
            K.sc (stepSt K st i k)
          rw [e1]
          exact Function.update_of_ne hki _ _
        have hm1 : (fun e ↦ K.mc (st e)) k = (fun e ↦ K.mc (stepSt K st i e)) k := by
          change K.mc (st k) = K.mc (stepSt K st i k)
          rw [e1]
        have hcg := linkLow_congr (fam K (stepSt K st i)) a c' (p ++ [(i, stB c i)])
          (s := Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)))
          (s' := fun e ↦ K.sc (stepSt K st i e)) (μ := fun e ↦ K.mc (st e))
          (μ' := fun e ↦ K.mc (stepSt K st i e)) (i := k) hs1 hm1 V
        rw [hcg]
        exact ih _ hadmN hdegN a c' _ k (Finset.mem_of_mem_erase hk)
      -- the step
      have hstep : linkLow (fam K st) a c p (fun e ↦ K.sc (st e)) (fun e ↦ K.mc (st e)) i V ≤
          (if oth c i = a then
              χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 * linkPP (fam K (stepSt K st i)) V
            else 0) +
            1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              brSum K m (stepSt K st i) a (oth c i) (p ++ [(i, stB c i)]) k V +
            linkTP (fam K (brSt K st i)) a c p V := by
        by_cases hua : oth c i = a
        · have h := linkLow_le_closed hloop (fam K st) hsnn p hi hua (fun e ↦ K.sc (st e))
            (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i))) (fun e ↦ K.mc (st e))
            (fun e ↦ K.mc (st e)) hμ' (fun k _ ↦ hq' k) hθ1
            (fun k hk ↦ hθ' k (Finset.ne_of_mem_erase hk)) (K.poly (K.brn (st i))) hB hs'i
            (K.rc (st i)) (K.dc (st i)) hρq hρ4 hD0 V
          rw [eN, eB] at h
          have hsum : ∑ k ∈ (atS Finset.univ a).erase i,
              linkLow (fam K (stepSt K st i)) a a (p ++ [(i, stB c i)])
                (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)))
                (fun e ↦ K.mc (st e)) k V ≤
              ∑ k ∈ (atS Finset.univ a).erase i,
                brSum K m (stepSt K st i) a a (p ++ [(i, stB c i)]) k V :=
            Finset.sum_le_sum fun k hk ↦ hnext a k hk
          rw [ite_eq_left hua, hua]
          linarith
        · have h := linkLow_le_open hloop (fam K st) hsnn p hi hua (fun e ↦ K.sc (st e))
            (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i))) (fun e ↦ K.mc (st e))
            (fun e ↦ K.mc (st e)) hs' hμ' (fun k _ ↦ hq' k) hθ1
            (fun k hk ↦ hθ' k (Finset.ne_of_mem_erase hk)) (K.poly (K.brn (st i))) hB
            (K.rc (st i)) (K.dc (st i)) hρq hρd hρd' hD0 V
          rw [eN, eB] at h
          have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              linkLow (fam K (stepSt K st i)) a (oth c i) (p ++ [(i, stB c i)])
                (Function.update (fun e ↦ K.sc (st e)) i (K.tc (st i)))
                (fun e ↦ K.mc (st e)) k V ≤
              ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
                brSum K m (stepSt K st i) a (oth c i) (p ++ [(i, stB c i)]) k V :=
            Finset.sum_le_sum fun k hk ↦ hnext (oth c i) k hk
          rw [ite_eq_right hua, zero_add]
          linarith
      -- the branch
      have hsB : ∀ k, 0 ≤ (fun e ↦ K.sc (brSt K st i e)) k := fun k ↦
        K.sc_nonneg _ (hadmB k)
      have hsnnB : ∀ e, SNN (fam K (brSt K st i) e) := fun e ↦ K.snn _ (hadmB e)
      have hbr : linkTP (fam K (brSt K st i)) a c p V ≤
          (if c = a then
            1 / 4 * (2 * (χ (walkVal p V) ^ 2 * linkPP (fam K (brSt K st i)) V) +
              ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V)
          else
            1 / (4 - θ) * ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V) := by
        have hsum : ∑ k ∈ atS Finset.univ c,
            linkLow (fam K (brSt K st i)) a c p (fun e ↦ K.sc (brSt K st i e))
              (fun e ↦ K.mc (brSt K st i e)) k V ≤
            ∑ k ∈ atS Finset.univ c, brSum K m (brSt K st i) a c p k V :=
          Finset.sum_le_sum fun k hk ↦ ih _ hadmB hdegB a c p k hk
        by_cases hca : c = a
        · rw [ite_eq_left hca]
          subst hca
          have h := linkLow_start_closed hloop (fam K (brSt K st i)) hsnnB c p
            (fun e ↦ K.sc (brSt K st i e)) (fun e ↦ K.mc (brSt K st i e))
            (fun k _ ↦ K.up_snn _ (hadmB k)) V
          linarith
        · rw [ite_eq_right hca]
          have h := linkLow_start_open hloop (fam K (brSt K st i)) hsnnB hca p
            (fun e ↦ K.sc (brSt K st i e)) (fun e ↦ K.mc (brSt K st i e)) hsB
            (fun k _ ↦ K.sub_snn _ (hadmB k)) hθ1 (fun k _ ↦ K.low_snn _ (hadmB k)) V
          exact le_inv_mul_of_mul_le h5 (le_trans h hsum)
      rw [brSum]
      linarith

/-! ## Section 5. A bond by the sums over its walks -/

/-- **A bond at a site that is not its first site**: `4 − θ` times it is at most the sum over
the links at its end of the sums over the walks with the branch. -/
theorem linkTP_le_brSum_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (V : Link3D M → SU2Group) (n : ℕ) (st : Link3D M → κ) (hst : ∀ e, K.adm (st e))
    (hn : stRk K st ≤ n) {a c : Site3D M} (hca : c ≠ a) (p : List (Step M)) :
    (4 - θ) * linkTP (fam K st) a c p V ≤ ∑ i ∈ atS Finset.univ c, brSum K n st a c p i V := by
  have h := linkLow_start_open hloop (fam K st) (fun e ↦ K.snn _ (hst e)) hca p
    (fun e ↦ K.sc (st e)) (fun e ↦ K.mc (st e)) (fun k ↦ K.sc_nonneg _ (hst k))
    (fun k _ ↦ K.sub_snn _ (hst k)) hθ1 (fun k _ ↦ K.low_snn _ (hst k)) V
  exact le_trans h (Finset.sum_le_sum fun i hi ↦
    linkLow_le_brSum hloop K hθ0 hθ1 V n st hst hn a c p i hi)

/-- **A bond at its first site**: four times it is at most twice the square of the character of
its walk times the integral of the family, plus the sum over the links at the site of the sums
over the walks with the branch. -/
theorem linkTP_le_brSum_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (V : Link3D M → SU2Group) (n : ℕ) (st : Link3D M → κ) (hst : ∀ e, K.adm (st e))
    (hn : stRk K st ≤ n) (a : Site3D M) (p : List (Step M)) :
    4 * linkTP (fam K st) a a p V ≤
      2 * (χ (walkVal p V) ^ 2 * linkPP (fam K st) V) +
        ∑ i ∈ atS Finset.univ a, brSum K n st a a p i V := by
  have h := linkLow_start_closed hloop (fam K st) (fun e ↦ K.snn _ (hst e)) a p
    (fun e ↦ K.sc (st e)) (fun e ↦ K.mc (st e)) (fun k _ ↦ K.up_snn _ (hst k)) V
  have h2 : ∑ i ∈ atS Finset.univ a,
        linkLow (fam K st) a a p (fun e ↦ K.sc (st e)) (fun e ↦ K.mc (st e)) i V ≤
      ∑ i ∈ atS Finset.univ a, brSum K n st a a p i V :=
    Finset.sum_le_sum fun i hi ↦ linkLow_le_brSum hloop K hθ0 hθ1 V n st hst hn a a p i hi
  linarith

end

end Aperanton.SumOverTheWalksWithTheBranch4D
