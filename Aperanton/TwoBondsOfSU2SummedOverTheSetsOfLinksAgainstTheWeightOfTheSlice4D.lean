/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SquareOfABondLessOneInAFamilyOfBondsOfSU2WithItsTwoEndsIntegrated4D
import Aperanton.ExponentOfTheSpinOneHalfTraceAsASumOverRootedClosedTrailsAndTheNumbersOfClosedWalks4D

/-!
# Two bonds of SU(2) summed over the sets of links, against the weight of the slice

Namespace `Aperanton.TwoBondsSummedOverTheSets4D`.

On a slice with no link from a site to itself, `t ≥ 0`, and a weight of the planes that is
continuous and not negative. `TtL t V A a c W` is the integral over the gauge members of the bond
`bondF τ a c W` times the product over the set `A` of links of `2 t` times the factor of the
link, and `T2L` the same with two bonds. `wmean w (fun _ ↦ 1) F` is the integral of `F` against
the weight of the slice.

* `TtL_le`, `T2L_le`: a bond by its next steps, with no bound on the ends at a site; for two
  bonds the first may close, go on along a link, or go on along the second bond, in either
  direction of it.
* `MomentCeilingOff w p D m`: `m` is a ceiling of the second moment of the walk `p` against the
  functions free of the links of `p` that are not in `D`.
* `L1`, `sum_TtL_le`: ONE BOND, EVERY WALK. With a ceiling `m p` of every walk `p`, the sum over
  the subsets `A` of a set `U'` of the means of `TtL t V A a c (walkVal p V)` is at most
  `L1 t m a U' c p · E`, for the links of `p` off `U'`; `L1` is `m / 2` where the walk closes and
  `t` times the sum over the next links, and `E` bounds the sums of the means of `Pt`.
* `L2`, `sum_T2L_le`: TWO BONDS. The second bond is along a walk `p₂` from `a₂` to `c₂` with
  links off the set; the sum over the subsets of the means of `T2L` is at most `L2 · E`. `L2` is
  `m1 p / 2 · L1 (the closed trails that go on from p₂)` where the first walk closes, `t` times
  the sum over the next links, and half of `L1` of the first walk with `p₂`, or with `p₂` in the
  other direction, where the first walk meets an end of the second bond.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.TwoBondsSummedOverTheSets4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SquareOfABondLessOneInAFamily4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The member along two walks, and along a walk in the other direction -/

theorem walkVal_append_two {M : Fin 3 → ℕ} (g₁ g₂ : List (Step M)) (V : Link3D M → SU2Group) :
    walkVal (g₁ ++ g₂) V = walkVal g₁ V * walkVal g₂ V := by
  unfold walkVal
  rw [List.map_append, List.prod_append]

theorem dirVal_not_bool (b : Bool) (v : SU2Group) : dirVal (!b) v = (dirVal b v)⁻¹ := by
  cases b
  · rfl
  · exact (inv_inv v).symm

theorem walkVal_revWalk_inv {M : Fin 3 → ℕ} (g : List (Step M)) (V : Link3D M → SU2Group) :
    walkVal (revWalk g) V = (walkVal g V)⁻¹ := by
  have h : (fun x : Step M ↦ dirVal x.2 (V x.1)) ∘ revStep =
      (fun y : SU2Group ↦ y⁻¹) ∘ fun x : Step M ↦ dirVal x.2 (V x.1) := by
    funext s
    exact dirVal_not_bool s.2 (V s.1)
  unfold walkVal revWalk
  rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map, h]

theorem map_fst_revWalk {M : Fin 3 → ℕ} (g : List (Step M)) :
    (revWalk g).map Prod.fst = (g.map Prod.fst).reverse := by
  unfold revWalk
  rw [List.map_reverse, List.map_map]
  rfl

theorem mem_map_fst_revWalk {M : Fin 3 → ℕ} (g : List (Step M)) (e : Link3D M) :
    e ∈ (revWalk g).map Prod.fst ↔ e ∈ g.map Prod.fst := by
  rw [map_fst_revWalk, List.mem_reverse]

theorem mem_map_fst_append {M : Fin 3 → ℕ} {p q : List (Step M)} {e : Link3D M}
    (h : e ∈ (p ++ q).map Prod.fst) : e ∈ p.map Prod.fst ∨ e ∈ q.map Prod.fst := by
  rw [List.map_append, List.mem_append] at h
  exact h

theorem mem_map_fst_snoc {M : Fin 3 → ℕ} {p : List (Step M)} {f : Link3D M} {b : Bool}
    {e : Link3D M} (h : e ∈ (p ++ [(f, b)]).map Prod.fst) : e ∈ p.map Prod.fst ∨ e = f := by
  rcases mem_map_fst_append h with h1 | h1
  · exact Or.inl h1
  · right
    simpa using h1

/-! ## Section 2. The integrals of the links with one bond and with two bonds -/

/-- The integral over the gauge members of a bond times the product over a set of links. -/
def TtL {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a c : Site3D M) (W : SU2Group) : ℝ :=
  TtF (fun _ : Link3D M ↦ t) (fun e : Link3D M ↦ e.1) far V A a c W

/-- The integral over the gauge members of two bonds times the product over a set of links. -/
def T2L {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a₁ c₁ : Site3D M) (W₁ : SU2Group) (a₂ c₂ : Site3D M)
    (W₂ : SU2Group) : ℝ :=
  T2F (fun _ : Link3D M ↦ t) (fun e : Link3D M ↦ e.1) far V A a₁ c₁ W₁ a₂ c₂ W₂

theorem TtL_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a c : Site3D M) (W : SU2Group) :
    TtL t V A a c W = ∫ τ, bondF τ a c W * prodLink t V A τ ∂(siteHaar3D SU2Group M) := rfl

theorem T2L_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a₁ c₁ : Site3D M) (W₁ : SU2Group) (a₂ c₂ : Site3D M)
    (W₂ : SU2Group) :
    T2L t V A a₁ c₁ W₁ a₂ c₂ W₂ =
      ∫ τ, bondF τ a₁ c₁ W₁ * bondF τ a₂ c₂ W₂ * prodLink t V A τ
        ∂(siteHaar3D SU2Group M) := rfl

theorem Pt_nonneg_all {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) : 0 ≤ Pt t V A := by
  rw [Pt_eq_PtF]
  exact PtF_nonneg _ _ _ _ (fun _ _ ↦ ht) (fun i _ h ↦ hloop i h.symm)

theorem TtL_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a c : Site3D M) (W : SU2Group) : 0 ≤ TtL t V A a c W :=
  TtF_nonneg _ _ _ _ (fun _ _ ↦ ht) (fun i _ h ↦ hloop i h.symm) a c W

theorem T2L_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a₁ c₁ : Site3D M) (W₁ : SU2Group) {a₂ c₂ : Site3D M}
    (h₂ : a₂ ≠ c₂) (W₂ : SU2Group) : 0 ≤ T2L t V A a₁ c₁ W₁ a₂ c₂ W₂ :=
  T2F_nonneg _ _ _ _ (fun _ _ ↦ ht) (fun i _ h ↦ hloop i h.symm) a₁ c₁ W₁ h₂ W₂

/-- **One bond by its next steps**, with no bound on the ends at a site. -/
theorem TtL_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hloop : ∀ e : Link3D M, far e ≠ e.1)
    {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (a c : Site3D M) (W : SU2Group) :
    TtL t V A a c W ≤ (if c = a then χ W ^ 2 / 2 * Pt t V A else 0) +
      t * ∑ f ∈ atS A c, TtL t V (A.erase f) a (oth c f) (W * holL V c f) := by
  have h := TtF_le (fun _ : Link3D M ↦ t) (fun e : Link3D M ↦ e.1) far V (B := A)
    (fun _ _ ↦ ht) (fun i _ h ↦ hloop i h.symm) a c W
  rw [Finset.mul_sum]
  exact h

/-- **Two bonds: the first by its next steps.** -/
theorem T2L_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hloop : ∀ e : Link3D M, far e ≠ e.1)
    {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (a₀ c : Site3D M) (W₁ : SU2Group) {a₂ c₂ : Site3D M} (h₂ : a₂ ≠ c₂) (W₂ : SU2Group) :
    T2L t V A a₀ c W₁ a₂ c₂ W₂ ≤
      (if c = a₀ then χ W₁ ^ 2 / 2 * TtL t V A a₂ c₂ W₂ else 0) +
        t * ∑ f ∈ atS A c,
          T2L t V (A.erase f) a₀ (oth c f) (W₁ * holL V c f) a₂ c₂ W₂ +
        (if a₂ = c then 1 / 2 * TtL t V A a₀ c₂ (W₁ * W₂) else 0) +
        (if c₂ = c then 1 / 2 * TtL t V A a₀ a₂ (W₁ * W₂⁻¹) else 0) := by
  have h := T2F_le (fun _ : Link3D M ↦ t) (fun e : Link3D M ↦ e.1) far V (S := A)
    (fun _ _ ↦ ht) (fun i _ h ↦ hloop i h.symm) a₀ c W₁ h₂ W₂
  rw [Finset.mul_sum]
  exact h

/-! ## Section 3. The two integrals as functions of the field -/

theorem continuous_bondF_joint {M : Fin 3 → ℕ} (a c : Site3D M)
    {Wf : (Link3D M → SU2Group) → SU2Group} (hW : Continuous Wf) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      bondF q.2 a c (Wf q.1) := by
  unfold bondF
  exact (continuous_charPlaq SU2Group su2FundRep).comp
    (((((continuous_apply a).comp continuous_snd).mul (hW.comp continuous_fst)).mul
      ((continuous_apply c).comp continuous_snd).inv).mul (hW.comp continuous_fst).inv)

theorem continuous_TtL {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (A : Finset (Link3D M))
    (a c : Site3D M) {Wf : (Link3D M → SU2Group) → SU2Group} (hW : Continuous Wf) :
    Continuous fun V : Link3D M → SU2Group ↦ TtL t V A a c (Wf V) := by
  have hj : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      bondF q.2 a c (Wf q.1) * prodLink t q.1 A q.2 :=
    (continuous_bondF_joint a c hW).mul (continuous_prodLink_joint t A)
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ bondF τ a c (Wf V) * prodLink t V A τ) hj

theorem continuous_T2L {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (A : Finset (Link3D M))
    (a₁ c₁ : Site3D M) {W₁ : (Link3D M → SU2Group) → SU2Group} (hW₁ : Continuous W₁)
    (a₂ c₂ : Site3D M) {W₂ : (Link3D M → SU2Group) → SU2Group} (hW₂ : Continuous W₂) :
    Continuous fun V : Link3D M → SU2Group ↦ T2L t V A a₁ c₁ (W₁ V) a₂ c₂ (W₂ V) := by
  have hj : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      bondF q.2 a₁ c₁ (W₁ q.1) * bondF q.2 a₂ c₂ (W₂ q.1) * prodLink t q.1 A q.2 :=
    ((continuous_bondF_joint a₁ c₁ hW₁).mul (continuous_bondF_joint a₂ c₂ hW₂)).mul
      (continuous_prodLink_joint t A)
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ bondF τ a₁ c₁ (W₁ V) * bondF τ a₂ c₂ (W₂ V) * prodLink t V A τ) hj

theorem TtL_update_field {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (V : Link3D M → SU2Group) {A : Finset (Link3D M)} {e : Link3D M} (he : e ∉ A)
    (y : SU2Group) (a c : Site3D M) (W : SU2Group) :
    TtL t (Function.update V e y) A a c W = TtL t V A a c W := by
  rw [TtL_eq, TtL_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c W * prodLink t (Function.update V e y) A τ =
    bondF τ a c W * prodLink t V A τ
  rw [prodLink_update_field t V he y τ]

/-! ## Section 4. Means against the weight of the slice -/

/-- A ceiling of the second moment of the character along a walk, against every continuous
function that is not negative and is free of the links of the walk that are not in `D`. -/
def MomentCeilingOff {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (p : List (Step M)) (D : Finset (Link3D M)) (m : ℝ) : Prop :=
  ∀ Ψ : (Link3D M → SU2Group) → ℝ, Continuous Ψ → (∀ V, 0 ≤ Ψ V) →
    (∀ e ∈ p.map Prod.fst, e ∉ D → ∀ (V : Link3D M → SU2Group) (y : SU2Group),
      Ψ (Function.update V e y) = Ψ V) →
    ∫ V, χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) ≤
      m * ∫ V, Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M)

/-- The mean of half the square of the character along a walk times a function, from a ceiling
of the second moment. -/
theorem wmean_half_sq_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (p : List (Step M)) (Ψ : (Link3D M → SU2Group) → ℝ) {m : ℝ}
    (h : ∫ V, χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) ≤
      m * ∫ V, Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) :
    wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Ψ V) ≤
      m / 2 * wmean w (fun _ ↦ 1) Ψ := by
  have eL : wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Ψ V) =
      1 / 2 * ∫ V, χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V
        ∂(sliceHaar3D SU2Group M) := by
    unfold wmean
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change χ (walkVal p V) ^ 2 / 2 * Ψ V * 1 * spatW SU2Group w V =
      1 / 2 * (χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V)
    ring
  have eR : wmean w (fun _ ↦ 1) Ψ =
      ∫ V, Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change Ψ V * 1 * spatW SU2Group w V = Ψ V * spatW SU2Group w V
    ring
  rw [eL, eR]
  linarith

/-! ## Section 5. One bond along every walk -/

/-- The weight of the closed walks that continue a walk from `a` to `c` through the links of
`U`: `t` for every step, and half the number `m` of the closed walk where it closes. -/
def L1 {M : Fin 3 → ℕ} (t : ℝ) (m : List (Step M) → ℝ) (a : Site3D M)
    (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M)) : ℝ :=
  (if c = a then m p / 2 else 0) +
    t * ∑ f ∈ (atS U c).attach,
      L1 t m a (U.erase f.1) (oth c f.1) (p ++ [(f.1, stB c f.1)])
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (mem_of_mem_atS f.2)

theorem L1_eq {M : Fin 3 → ℕ} (t : ℝ) (m : List (Step M) → ℝ) (a : Site3D M)
    (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M)) :
    L1 t m a U c p = (if c = a then m p / 2 else 0) +
      t * ∑ f ∈ atS U c, L1 t m a (U.erase f) (oth c f) (p ++ [(f, stB c f)]) := by
  rw [L1, Finset.sum_attach (atS U c)
    (fun f ↦ L1 t m a (U.erase f) (oth c f) (p ++ [(f, stB c f)]))]

theorem L1_nonneg {M : Fin 3 → ℕ} {t : ℝ} (ht : 0 ≤ t) {m : List (Step M) → ℝ}
    (hm0 : ∀ p, 0 ≤ m p) (a : Site3D M) :
    ∀ n : ℕ, ∀ U : Finset (Link3D M), U.card = n → ∀ (c : Site3D M) (p : List (Step M)),
      0 ≤ L1 t m a U c p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU c p
    rw [L1_eq]
    refine add_nonneg ?_ (mul_nonneg ht (Finset.sum_nonneg fun f hf ↦ ?_))
    · split_ifs
      · exact div_nonneg (hm0 p) (by norm_num)
      · exact le_rfl
    · have hc : (U.erase f).card < n := by
        rw [← hU]
        exact Finset.card_erase_lt_of_mem (mem_of_mem_atS hf)
      exact ih _ hc (U.erase f) rfl _ _

/-- **One bond along every walk.** -/
theorem sum_TtL_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (m : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p) (hm : ∀ p, MomentCeiling w p (m p))
    (a : Site3D M) (T : Finset (Link3D M)) (E : ℝ)
    (hE : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    ∀ n : ℕ, ∀ U' : Finset (Link3D M), U'.card = n → U' ⊆ T →
      ∀ (c : Site3D M) (p : List (Step M)), (∀ e ∈ p.map Prod.fst, e ∉ U') →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a c (walkVal p V)) ≤
        L1 t m a U' c p * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U' hcard hU'T c p hdisj
    have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
    have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
    have cW : Continuous fun V : Link3D M → SU2Group ↦ walkVal p V := continuous_walkVal p
    have cχ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 / 2 :=
      (((continuous_charPlaq SU2Group su2FundRep).comp cW).pow 2).div_const 2
    have cNext : ∀ (B : Finset (Link3D M)) (f : Link3D M),
        Continuous fun V : Link3D M → SU2Group ↦
          TtL t V B a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
      fun B f ↦ continuous_TtL t B a (oth c f) (continuous_walkVal _)
    -- one subset: the bond by its next steps
    have h1 : ∀ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a c (walkVal p V)) ≤
        (if c = a then wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Pt t V A)
          else 0) +
          t * ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
            TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) := by
      intro A _
      have cP : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 / 2 * Pt t V A :=
        cχ.mul (continuous_Pt t A)
      have cS : Continuous fun V : Link3D M → SU2Group ↦ ∑ f ∈ atS A c,
          TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
        continuous_finsetSum _ fun f _ ↦ cNext (A.erase f) f
      have cT : Continuous fun V : Link3D M → SU2Group ↦ t * ∑ f ∈ atS A c,
          TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
        continuous_const.mul cS
      have hpt : ∀ V : Link3D M → SU2Group, TtL t V A a c (walkVal p V) ≤
          (if c = a then χ (walkVal p V) ^ 2 / 2 * Pt t V A else 0) +
            t * ∑ f ∈ atS A c,
              TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) := by
        intro V
        have h := TtL_le hloop ht V A a c (walkVal p V)
        have e : ∑ f ∈ atS A c, TtL t V (A.erase f) a (oth c f) (walkVal p V * holL V c f) =
            ∑ f ∈ atS A c,
              TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
          Finset.sum_congr rfl fun f _ ↦ by rw [walkVal_step]
        rw [e] at h
        exact h
      by_cases hca : c = a
      · have cR : Continuous fun V : Link3D M → SU2Group ↦
            χ (walkVal p V) ^ 2 / 2 * Pt t V A + t * ∑ f ∈ atS A c,
              TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
          cP.add cT
        have hmono := wmean_mono hw hw0 hΦc hΦ0
          (continuous_TtL t A a c cW) cR fun V ↦ by
            have h := hpt V
            simp only [eq_true hca, ↓reduceIte] at h
            exact h
        rw [wmean_add hw hΦc cP cT, wmean_const_mul,
          wmean_sum hw hΦc _ _ fun f ↦ cNext (A.erase f) f] at hmono
        simp only [eq_true hca, ↓reduceIte]
        exact hmono
      · have hmono := wmean_mono hw hw0 hΦc hΦ0
          (continuous_TtL t A a c cW) cT fun V ↦ by
            have h := hpt V
            simp only [eq_false hca, ↓reduceIte, zero_add] at h
            exact h
        rw [wmean_const_mul, wmean_sum hw hΦc _ _ fun f ↦ cNext (A.erase f) f] at hmono
        simp only [eq_false hca, ↓reduceIte, zero_add]
        exact hmono
    -- the closing term: the ceiling of the second moment, then the bound `E`
    have h2 : ∑ A ∈ U'.powerset,
        wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Pt t V A) ≤
        m p / 2 * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      have h2a : ∀ A ∈ U'.powerset,
          wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Pt t V A) ≤
          m p / 2 * wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) := by
        intro A hA
        have hAU : A ⊆ U' := Finset.mem_powerset.mp hA
        have hΨf : ∀ e ∈ p.map Prod.fst, ∀ (V : Link3D M → SU2Group) (y : SU2Group),
            Pt t (Function.update V e y) A = Pt t V A := fun e he V y ↦
          Pt_update_field t V (fun h ↦ hdisj e he (hAU h)) y
        exact wmean_half_sq_le w p (fun V ↦ Pt t V A)
          (hm p (fun V ↦ Pt t V A) (continuous_Pt t A) (fun V ↦ Pt_nonneg_all hloop ht V A)
            hΨf)
      calc ∑ A ∈ U'.powerset,
            wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Pt t V A)
          ≤ ∑ A ∈ U'.powerset, m p / 2 * wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) :=
            Finset.sum_le_sum h2a
        _ = m p / 2 * ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) := by
            rw [Finset.mul_sum]
        _ ≤ m p / 2 * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :=
            mul_le_mul_of_nonneg_left (hE U' hU'T) (div_nonneg (hm0 p) (by norm_num))
    -- the next steps: the double sum, then the induction
    have h3 : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
        TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) ≤
        ∑ f ∈ atS U' c, L1 t m a (U'.erase f) (oth c f) (p ++ [(f, stB c f)]) *
          (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      have hre := sum_powerset_filter_erase U' (fun f : Link3D M ↦ f.1 = c ∨ far f = c)
        (fun B f ↦ wmean w (fun _ ↦ 1) (fun V ↦
          TtL t V B a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)))
      have hre' : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
          TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) =
          ∑ f ∈ atS U' c, ∑ B ∈ (U'.erase f).powerset, wmean w (fun _ ↦ 1) (fun V ↦
            TtL t V B a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) := hre
      rw [hre']
      refine Finset.sum_le_sum fun f hf ↦ ?_
      have hfU : f ∈ U' := mem_of_mem_atS hf
      have hc : (U'.erase f).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hfU
      refine ih _ hc (U'.erase f) rfl ((Finset.erase_subset f U').trans hU'T) (oth c f)
        (p ++ [(f, stB c f)]) ?_
      intro e he
      rcases mem_map_fst_snoc he with he | he
      · exact fun h ↦ hdisj e he (Finset.mem_of_mem_erase h)
      · rw [he]
        exact Finset.notMem_erase f U'
    -- the assembly
    calc ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a c (walkVal p V))
        ≤ ∑ A ∈ U'.powerset,
          ((if c = a then wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Pt t V A)
            else 0) +
            t * ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
              TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V))) :=
          Finset.sum_le_sum h1
      _ = (if c = a then
              ∑ A ∈ U'.powerset,
                wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * Pt t V A) else 0) +
            t * ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
              TtL t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          by_cases hca : c = a
          · simp only [eq_true hca, ↓reduceIte]
          · simp only [eq_false hca, ↓reduceIte, Finset.sum_const_zero]
      _ ≤ (if c = a then m p / 2 * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) else 0) +
            t * ∑ f ∈ atS U' c, L1 t m a (U'.erase f) (oth c f) (p ++ [(f, stB c f)]) *
              (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left h3 ht)
          by_cases hca : c = a
          · simp only [eq_true hca, ↓reduceIte]
            exact h2
          · simp only [eq_false hca, ↓reduceIte]
            exact le_rfl
      _ = L1 t m a U' c p * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
          rw [L1_eq, ← Finset.sum_mul]
          by_cases hca : c = a
          · simp only [eq_true hca, ↓reduceIte]
            ring
          · simp only [eq_false hca, ↓reduceIte]
            ring

/-! ## Section 6. Two bonds -/

/-- The weight of the closed walks of two bonds. The first bond is along the walk `p` from `a₀`
to `c`; the second is along the walk `p₂` from `a₂` to `c₂`. Where the first walk closes, half
its number `m1` times the weight of the closed walks that go on from `p₂`; `t` times the sum
over the next links; and where the first walk is at an end of the second bond, half the weight
of the closed walks that go on from the first walk with `p₂`, in the direction that starts at
that end. -/
def L2 {M : Fin 3 → ℕ} (t : ℝ) (m m1 : List (Step M) → ℝ) (a₂ c₂ : Site3D M)
    (p₂ : List (Step M)) (a₀ : Site3D M) (U : Finset (Link3D M)) (c : Site3D M)
    (p : List (Step M)) : ℝ :=
  (if c = a₀ then 1 else 0) * (m1 p / 2 * L1 t m a₂ U c₂ p₂) +
    t * ∑ f ∈ (atS U c).attach,
      L2 t m m1 a₂ c₂ p₂ a₀ (U.erase f.1) (oth c f.1) (p ++ [(f.1, stB c f.1)]) +
    (if a₂ = c then 1 else 0) * (1 / 2 * L1 t m a₀ U c₂ (p ++ p₂)) +
    (if c₂ = c then 1 else 0) * (1 / 2 * L1 t m a₀ U a₂ (p ++ revWalk p₂))
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (mem_of_mem_atS f.2)

theorem L2_eq {M : Fin 3 → ℕ} (t : ℝ) (m m1 : List (Step M) → ℝ) (a₂ c₂ : Site3D M)
    (p₂ : List (Step M)) (a₀ : Site3D M) (U : Finset (Link3D M)) (c : Site3D M)
    (p : List (Step M)) :
    L2 t m m1 a₂ c₂ p₂ a₀ U c p =
      (if c = a₀ then 1 else 0) * (m1 p / 2 * L1 t m a₂ U c₂ p₂) +
        t * ∑ f ∈ atS U c,
          L2 t m m1 a₂ c₂ p₂ a₀ (U.erase f) (oth c f) (p ++ [(f, stB c f)]) +
        (if a₂ = c then 1 else 0) * (1 / 2 * L1 t m a₀ U c₂ (p ++ p₂)) +
        (if c₂ = c then 1 else 0) * (1 / 2 * L1 t m a₀ U a₂ (p ++ revWalk p₂)) := by
  rw [L2, Finset.sum_attach (atS U c)
    (fun f ↦ L2 t m m1 a₂ c₂ p₂ a₀ (U.erase f) (oth c f) (p ++ [(f, stB c f)]))]

theorem ite_one_zero_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem ite_eq_ind_mul (P : Prop) [Decidable P] (x : ℝ) :
    (if P then x else 0) = (if P then 1 else 0) * x := by
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

/-- **Two bonds summed over the sets.** -/
theorem sum_T2L_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (m m1 : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p) (hm10 : ∀ p, 0 ≤ m1 p)
    (hm : ∀ p, MomentCeiling w p (m p)) {a₂ c₂ : Site3D M} (h₂ : a₂ ≠ c₂)
    (p₂ : List (Step M))
    (hm1 : ∀ p, MomentCeilingOff w p (p₂.map Prod.fst).toFinset (m1 p))
    (a₀ : Site3D M) (T : Finset (Link3D M)) (hp₂ : ∀ e ∈ p₂.map Prod.fst, e ∉ T) (E : ℝ)
    (hE : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    ∀ n : ℕ, ∀ U' : Finset (Link3D M), U'.card = n → U' ⊆ T →
      ∀ (c : Site3D M) (p : List (Step M)), (∀ e ∈ p.map Prod.fst, e ∉ U') →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
          (fun V ↦ T2L t V A a₀ c (walkVal p V) a₂ c₂ (walkVal p₂ V)) ≤
        L2 t m m1 a₂ c₂ p₂ a₀ U' c p * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U' hcard hU'T c p hdisj
    have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
    have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
    have hI0 : 0 ≤ wmean w (fun _ ↦ (1 : ℝ)) (fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) :=
      wmean_nonneg hw0 hΦ0 fun _ ↦ zero_le_one
    have hp₂U : ∀ e ∈ p₂.map Prod.fst, e ∉ U' := fun e he h ↦ hp₂ e he (hU'T h)
    have cW : Continuous fun V : Link3D M → SU2Group ↦ walkVal p V := continuous_walkVal p
    have cW₂ : Continuous fun V : Link3D M → SU2Group ↦ walkVal p₂ V := continuous_walkVal p₂
    have cχ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 / 2 :=
      (((continuous_charPlaq SU2Group su2FundRep).comp cW).pow 2).div_const 2
    -- the four parts of the bound of one subset, as functions of the field
    have cCl : ∀ A : Finset (Link3D M), Continuous fun V : Link3D M → SU2Group ↦
        χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V) :=
      fun A ↦ cχ.mul (continuous_TtL t A a₂ c₂ cW₂)
    have cNext : ∀ (B : Finset (Link3D M)) (f : Link3D M),
        Continuous fun V : Link3D M → SU2Group ↦
          T2L t V B a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V) a₂ c₂ (walkVal p₂ V) :=
      fun B f ↦ continuous_T2L t B a₀ (oth c f) (continuous_walkVal _) a₂ c₂ cW₂
    have cFw : ∀ A : Finset (Link3D M), Continuous fun V : Link3D M → SU2Group ↦
        TtL t V A a₀ c₂ (walkVal (p ++ p₂) V) :=
      fun A ↦ continuous_TtL t A a₀ c₂ (continuous_walkVal _)
    have cBw : ∀ A : Finset (Link3D M), Continuous fun V : Link3D M → SU2Group ↦
        TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V) :=
      fun A ↦ continuous_TtL t A a₀ a₂ (continuous_walkVal _)
    -- one subset
    have h1 : ∀ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
        (fun V ↦ T2L t V A a₀ c (walkVal p V) a₂ c₂ (walkVal p₂ V)) ≤
        (if c = a₀ then 1 else 0) * wmean w (fun _ ↦ 1)
            (fun V ↦ χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) +
          t * ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
            T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
              a₂ c₂ (walkVal p₂ V)) +
          (if a₂ = c then 1 else 0) * (1 / 2 * wmean w (fun _ ↦ 1)
            (fun V ↦ TtL t V A a₀ c₂ (walkVal (p ++ p₂) V))) +
          (if c₂ = c then 1 else 0) * (1 / 2 * wmean w (fun _ ↦ 1)
            (fun V ↦ TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V))) := by
      intro A _
      have cS : Continuous fun V : Link3D M → SU2Group ↦ ∑ f ∈ atS A c,
          T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
            a₂ c₂ (walkVal p₂ V) :=
        continuous_finsetSum _ fun f _ ↦ cNext (A.erase f) f
      have c1 : Continuous fun V : Link3D M → SU2Group ↦ (if c = a₀ then (1 : ℝ) else 0) *
          (χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) :=
        continuous_const.mul (cCl A)
      have c2 : Continuous fun V : Link3D M → SU2Group ↦ t * ∑ f ∈ atS A c,
          T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
            a₂ c₂ (walkVal p₂ V) :=
        continuous_const.mul cS
      have c3h : Continuous fun V : Link3D M → SU2Group ↦
          1 / 2 * TtL t V A a₀ c₂ (walkVal (p ++ p₂) V) := continuous_const.mul (cFw A)
      have c3 : Continuous fun V : Link3D M → SU2Group ↦ (if a₂ = c then (1 : ℝ) else 0) *
          (1 / 2 * TtL t V A a₀ c₂ (walkVal (p ++ p₂) V)) := continuous_const.mul c3h
      have c4h : Continuous fun V : Link3D M → SU2Group ↦
          1 / 2 * TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V) :=
        continuous_const.mul (cBw A)
      have c4 : Continuous fun V : Link3D M → SU2Group ↦ (if c₂ = c then (1 : ℝ) else 0) *
          (1 / 2 * TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V)) :=
        continuous_const.mul c4h
      have c12 : Continuous fun V : Link3D M → SU2Group ↦ (if c = a₀ then (1 : ℝ) else 0) *
          (χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) +
          t * ∑ f ∈ atS A c,
            T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
              a₂ c₂ (walkVal p₂ V) := c1.add c2
      have c123 : Continuous fun V : Link3D M → SU2Group ↦ (if c = a₀ then (1 : ℝ) else 0) *
          (χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) +
          t * ∑ f ∈ atS A c,
            T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
              a₂ c₂ (walkVal p₂ V) +
          (if a₂ = c then (1 : ℝ) else 0) *
            (1 / 2 * TtL t V A a₀ c₂ (walkVal (p ++ p₂) V)) := c12.add c3
      have cAll : Continuous fun V : Link3D M → SU2Group ↦ (if c = a₀ then (1 : ℝ) else 0) *
          (χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) +
          t * ∑ f ∈ atS A c,
            T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
              a₂ c₂ (walkVal p₂ V) +
          (if a₂ = c then (1 : ℝ) else 0) *
            (1 / 2 * TtL t V A a₀ c₂ (walkVal (p ++ p₂) V)) +
          (if c₂ = c then (1 : ℝ) else 0) *
            (1 / 2 * TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V)) := c123.add c4
      have hpt : ∀ V : Link3D M → SU2Group,
          T2L t V A a₀ c (walkVal p V) a₂ c₂ (walkVal p₂ V) ≤
          (if c = a₀ then (1 : ℝ) else 0) *
            (χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) +
          t * ∑ f ∈ atS A c,
            T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
              a₂ c₂ (walkVal p₂ V) +
          (if a₂ = c then (1 : ℝ) else 0) *
            (1 / 2 * TtL t V A a₀ c₂ (walkVal (p ++ p₂) V)) +
          (if c₂ = c then (1 : ℝ) else 0) *
            (1 / 2 * TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V)) := by
        intro V
        have h := T2L_le hloop ht V A a₀ c (walkVal p V) h₂ (walkVal p₂ V)
        have e : ∑ f ∈ atS A c, T2L t V (A.erase f) a₀ (oth c f)
            (walkVal p V * holL V c f) a₂ c₂ (walkVal p₂ V) =
            ∑ f ∈ atS A c, T2L t V (A.erase f) a₀ (oth c f)
              (walkVal (p ++ [(f, stB c f)]) V) a₂ c₂ (walkVal p₂ V) :=
          Finset.sum_congr rfl fun f _ ↦ by rw [walkVal_step]
        rw [e, ite_eq_ind_mul (c = a₀), ite_eq_ind_mul (a₂ = c), ite_eq_ind_mul (c₂ = c),
          ← walkVal_append_two, ← walkVal_revWalk_inv, ← walkVal_append_two] at h
        exact h
      have hmono := wmean_mono hw hw0 hΦc hΦ0
        (continuous_T2L t A a₀ c cW a₂ c₂ cW₂) cAll hpt
      rw [wmean_add hw hΦc c123 c4, wmean_add hw hΦc c12 c3, wmean_add hw hΦc c1 c2,
        wmean_const_mul, wmean_const_mul, wmean_const_mul, wmean_const_mul,
        wmean_const_mul, wmean_const_mul,
        wmean_sum hw hΦc _ _ fun f ↦ cNext (A.erase f) f] at hmono
      exact hmono
    -- the closing term
    have h2 : ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
        (fun V ↦ χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) ≤
        m1 p / 2 * L1 t m a₂ U' c₂ p₂ * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      have h2a : ∀ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
          (fun V ↦ χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) ≤
          m1 p / 2 * wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a₂ c₂ (walkVal p₂ V)) := by
        intro A hA
        have hAU : A ⊆ U' := Finset.mem_powerset.mp hA
        have hΨf : ∀ e ∈ p.map Prod.fst, e ∉ (p₂.map Prod.fst).toFinset →
            ∀ (V : Link3D M → SU2Group) (y : SU2Group),
            TtL t (Function.update V e y) A a₂ c₂ (walkVal p₂ (Function.update V e y)) =
              TtL t V A a₂ c₂ (walkVal p₂ V) := by
          intro e he he₂ V y
          have he₂' : e ∉ p₂.map Prod.fst := fun h ↦ he₂ (List.mem_toFinset.mpr h)
          have heA : e ∉ A := fun h ↦ hdisj e he (hAU h)
          rw [walkVal_update_off p₂ he₂' V y, TtL_update_field t V heA y]
        exact wmean_half_sq_le w p (fun V ↦ TtL t V A a₂ c₂ (walkVal p₂ V))
          (hm1 p (fun V ↦ TtL t V A a₂ c₂ (walkVal p₂ V)) (continuous_TtL t A a₂ c₂ cW₂)
            (fun V ↦ TtL_nonneg hloop ht V A a₂ c₂ _) hΨf)
      have hB := sum_TtL_le hloop ht hw hw0 m hm0 hm a₂ T E hE U'.card U' rfl hU'T c₂ p₂ hp₂U
      calc ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
            (fun V ↦ χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V))
          ≤ ∑ A ∈ U'.powerset, m1 p / 2 *
              wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a₂ c₂ (walkVal p₂ V)) :=
            Finset.sum_le_sum h2a
        _ = m1 p / 2 * ∑ A ∈ U'.powerset,
              wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a₂ c₂ (walkVal p₂ V)) := by
            rw [Finset.mul_sum]
        _ ≤ m1 p / 2 * (L1 t m a₂ U' c₂ p₂ * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) :=
            mul_le_mul_of_nonneg_left hB (div_nonneg (hm10 p) (by norm_num))
        _ = m1 p / 2 * L1 t m a₂ U' c₂ p₂ * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
            ring
    -- the next steps
    have h3 : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
        T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
          a₂ c₂ (walkVal p₂ V)) ≤
        ∑ f ∈ atS U' c,
          L2 t m m1 a₂ c₂ p₂ a₀ (U'.erase f) (oth c f) (p ++ [(f, stB c f)]) *
            (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      have hre := sum_powerset_filter_erase U' (fun f : Link3D M ↦ f.1 = c ∨ far f = c)
        (fun B f ↦ wmean w (fun _ ↦ 1) (fun V ↦
          T2L t V B a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V) a₂ c₂ (walkVal p₂ V)))
      have hre' : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
          T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
            a₂ c₂ (walkVal p₂ V)) =
          ∑ f ∈ atS U' c, ∑ B ∈ (U'.erase f).powerset, wmean w (fun _ ↦ 1) (fun V ↦
            T2L t V B a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
              a₂ c₂ (walkVal p₂ V)) := hre
      rw [hre']
      refine Finset.sum_le_sum fun f hf ↦ ?_
      have hfU : f ∈ U' := mem_of_mem_atS hf
      have hc : (U'.erase f).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hfU
      refine ih _ hc (U'.erase f) rfl ((Finset.erase_subset f U').trans hU'T) (oth c f)
        (p ++ [(f, stB c f)]) ?_
      intro e he
      rcases mem_map_fst_snoc he with he | he
      · exact fun h ↦ hdisj e he (Finset.mem_of_mem_erase h)
      · rw [he]
        exact Finset.notMem_erase f U'
    -- the two ways along the second bond
    have h4 : ∑ A ∈ U'.powerset,
        wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a₀ c₂ (walkVal (p ++ p₂) V)) ≤
        L1 t m a₀ U' c₂ (p ++ p₂) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      refine sum_TtL_le hloop ht hw hw0 m hm0 hm a₀ T E hE U'.card U' rfl hU'T c₂ (p ++ p₂) ?_
      intro e he
      rcases mem_map_fst_append he with he | he
      · exact hdisj e he
      · exact hp₂U e he
    have h5 : ∑ A ∈ U'.powerset,
        wmean w (fun _ ↦ 1) (fun V ↦ TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V)) ≤
        L1 t m a₀ U' a₂ (p ++ revWalk p₂) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      refine sum_TtL_le hloop ht hw hw0 m hm0 hm a₀ T E hE U'.card U' rfl hU'T a₂
        (p ++ revWalk p₂) ?_
      intro e he
      rcases mem_map_fst_append he with he | he
      · exact hdisj e he
      · exact hp₂U e ((mem_map_fst_revWalk p₂ e).mp he)
    -- the assembly
    have hd1 := ite_one_zero_nonneg (c = a₀)
    have hd2 := ite_one_zero_nonneg (a₂ = c)
    have hd3 := ite_one_zero_nonneg (c₂ = c)
    calc ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
          (fun V ↦ T2L t V A a₀ c (walkVal p V) a₂ c₂ (walkVal p₂ V))
        ≤ ∑ A ∈ U'.powerset,
          ((if c = a₀ then 1 else 0) * wmean w (fun _ ↦ 1)
              (fun V ↦ χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) +
            t * ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
              T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
                a₂ c₂ (walkVal p₂ V)) +
            (if a₂ = c then 1 else 0) * (1 / 2 * wmean w (fun _ ↦ 1)
              (fun V ↦ TtL t V A a₀ c₂ (walkVal (p ++ p₂) V))) +
            (if c₂ = c then 1 else 0) * (1 / 2 * wmean w (fun _ ↦ 1)
              (fun V ↦ TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V)))) :=
          Finset.sum_le_sum h1
      _ = (if c = a₀ then 1 else 0) * ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
              (fun V ↦ χ (walkVal p V) ^ 2 / 2 * TtL t V A a₂ c₂ (walkVal p₂ V)) +
            t * ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
              T2L t V (A.erase f) a₀ (oth c f) (walkVal (p ++ [(f, stB c f)]) V)
                a₂ c₂ (walkVal p₂ V)) +
            (if a₂ = c then 1 else 0) * (1 / 2 * ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
              (fun V ↦ TtL t V A a₀ c₂ (walkVal (p ++ p₂) V))) +
            (if c₂ = c then 1 else 0) * (1 / 2 * ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
              (fun V ↦ TtL t V A a₀ a₂ (walkVal (p ++ revWalk p₂) V))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (if c = a₀ then 1 else 0) *
              (m1 p / 2 * L1 t m a₂ U' c₂ p₂ * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) +
            t * ∑ f ∈ atS U' c,
              L2 t m m1 a₂ c₂ p₂ a₀ (U'.erase f) (oth c f) (p ++ [(f, stB c f)]) *
                (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) +
            (if a₂ = c then 1 else 0) * (1 / 2 *
              (L1 t m a₀ U' c₂ (p ++ p₂) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)))) +
            (if c₂ = c then 1 else 0) * (1 / 2 *
              (L1 t m a₀ U' a₂ (p ++ revWalk p₂) *
                (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)))) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left h2 hd1
          · exact mul_le_mul_of_nonneg_left h3 ht
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h4 (by norm_num)) hd2
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h5 (by norm_num)) hd3
      _ = L2 t m m1 a₂ c₂ p₂ a₀ U' c p * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
          rw [L2_eq, ← Finset.sum_mul]
          ring

end

end Aperanton.TwoBondsSummedOverTheSets4D
