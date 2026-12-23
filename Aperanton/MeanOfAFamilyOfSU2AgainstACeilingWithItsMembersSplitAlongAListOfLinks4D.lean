/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NetArrivalOfABondThroughTheLinksOfASliceOfSU2ByTheClosingTermsOfItsWalks4D

/-!
# The mean of a family of SU(2) against a ceiling, with its members split along a list of links

Namespace `Aperanton.MeanAgainstACeilingWithSplitMembers4D`.

The links of the slice carry sums `F e` of the polynomials of the spins with coefficients that
are not negative; `linkPP F V` is the integral over the gauge members of the product of the
members at the field `V` (root 2165), and `wmean w Θ Ψ` is the integral of `Ψ Θ` against the
weight of the slice.

* `CeilOn w Θ S m`: `m` IS A CEILING OF THE FACTOR `Θ` against the functions that are
  continuous, not negative and free of the links of `S`:
  `wmean w Θ Ψ ≤ m · wmean w 1 Ψ`. `ceilOn_mono`: a larger set of links keeps the ceiling.
* `ceilOn_of_momentCeilingOff`: a ceiling of the second moment of a walk off a set `D` of links
  (`MomentCeilingOff` of the kernel) is a ceiling of the square of the character of the walk on
  every set that holds the links of the walk off `D`.
* `ceilOn_mul`: THE PRODUCT OF TWO FACTORS. If `Θ₁` is free of the links of `S₂`, the product
  `Θ₁ Θ₂` has the ceiling `m₂ m₁` on `S₁ ∪ S₂`.
* `famMean w F`: the mean of `linkPP F`. `teleSum w cl S F L`: for a list `L` of links `l` with
  a constant `a` and a rest `B`: `cl S` times the mean of the family with `B` at the first link,
  plus `a` times the same sum for the family with `1` at that link, the set `S` with that link
  and the rest of the list; at the end of the list `cl S` times the mean of the family.
* `SplitOK S F L`: every link of the list is off `S` and off the links before it, the member at
  it is `a + B` with `a ≥ 0` and `B` in the cone.
* `wmean_linkPP_le_teleSum`: THE STATEMENT. If `cl S` is a ceiling of `Θ` on every set `S`, the
  family is in the cone and is constant on `S`, and the list splits the members:

      wmean w Θ (linkPP F)  ≤  teleSum w cl S F L.

The proof: the integral of the family is additive in the member of one link, so the family is
the family with the constant `a` at the first link plus the family with the rest `B` there; the
second is a function free of the links of `S` (a link that carries a constant does not enter
`linkPP`), to which the ceiling of `S` applies; the first is `a` times the family with `1` at
the link, which is constant on `S` with that link.

THE FIELD IT WORKS TOWARDS: the hypothesis (hA) of `su2_first_rung_from_tenth_of_spin_one_sea`
(root 2225). The closing terms of roots 2254 and 2258 are means of the square of the character
of a closed walk (or of the product of two such squares) times `linkPP` of a family whose
members on the links passed once are `c₁ + 2 c₂ X`. With the constants `c₁` split off link by
link, the ceilings of the kernel (`MomentCeilingOff`) apply to every term: the term with all
the constants has the ceiling of all the links passed once, and the term with the rest at the
`j`-th link the ceiling of the links before it.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.MeanAgainstACeilingWithSplitMembers4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_smul)
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Ceilings of a factor on a set of links -/

/-- `m` is a ceiling of the factor `Θ` against the functions that are continuous, not negative
and free of the links of `S`. -/
def CeilOn {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (Θ : (Link3D M → SU2Group) → ℝ) (S : Finset (Link3D M)) (m : ℝ) : Prop :=
  ∀ Ψ : (Link3D M → SU2Group) → ℝ, Continuous Ψ → (∀ V, 0 ≤ Ψ V) →
    (∀ e ∈ S, ∀ (V : Link3D M → SU2Group) (y : SU2Group),
      Ψ (Function.update V e y) = Ψ V) →
    wmean w Θ Ψ ≤ m * wmean w (fun _ ↦ 1) Ψ

/-- A larger set of links keeps the ceiling. -/
theorem ceilOn_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    {Θ : (Link3D M → SU2Group) → ℝ} {S S' : Finset (Link3D M)} {m : ℝ}
    (h : CeilOn w Θ S m) (hS : S ⊆ S') : CeilOn w Θ S' m :=
  fun Ψ hΨc hΨ0 hΨf ↦ h Ψ hΨc hΨ0 fun e he V y ↦ hΨf e (hS he) V y

/-- **A ceiling of the second moment of a walk** off a set `D` of links is a ceiling of the
square of its character on every set that holds the links of the walk off `D`. -/
theorem ceilOn_of_momentCeilingOff {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → SU2Group → ℝ} {p : List (Step M)} {D : Finset (Link3D M)} {m : ℝ}
    (h : MomentCeilingOff w p D m) {S : Finset (Link3D M)}
    (hS : ∀ e ∈ p.map Prod.fst, e ∉ D → e ∈ S) :
    CeilOn w (fun V ↦ χ (walkVal p V) ^ 2) S m := by
  intro Ψ hΨc hΨ0 hΨf
  have h1 := h Ψ hΨc hΨ0 (fun e he hD V y ↦ hΨf e (hS e he hD) V y)
  have eL : wmean w (fun V ↦ χ (walkVal p V) ^ 2) Ψ =
      ∫ V, χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change Ψ V * χ (walkVal p V) ^ 2 * spatW SU2Group w V =
      χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V
    ring
  have eR : wmean w (fun _ ↦ 1) Ψ =
      ∫ V, Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change Ψ V * 1 * spatW SU2Group w V = Ψ V * spatW SU2Group w V
    ring
  rw [eL, eR]
  exact h1

/-- **The product of two factors.** If the first factor is continuous, not negative and free of
the links of `S₂`, the product has the ceiling `m₂ m₁` on `S₁ ∪ S₂`. -/
theorem ceilOn_mul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    {Θ₁ Θ₂ : (Link3D M → SU2Group) → ℝ} (hΘ₁c : Continuous Θ₁) (hΘ₁0 : ∀ V, 0 ≤ Θ₁ V)
    {S₁ S₂ : Finset (Link3D M)} {m₁ m₂ : ℝ} (hm₂ : 0 ≤ m₂) (h₁ : CeilOn w Θ₁ S₁ m₁)
    (h₂ : CeilOn w Θ₂ S₂ m₂)
    (hfree : ∀ e ∈ S₂, ∀ (V : Link3D M → SU2Group) (y : SU2Group),
      Θ₁ (Function.update V e y) = Θ₁ V) :
    CeilOn w (fun V ↦ Θ₁ V * Θ₂ V) (S₁ ∪ S₂) (m₂ * m₁) := by
  intro Ψ hΨc hΨ0 hΨf
  have e1 : wmean w (fun V ↦ Θ₁ V * Θ₂ V) Ψ = wmean w Θ₂ (fun V ↦ Θ₁ V * Ψ V) := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change Ψ V * (Θ₁ V * Θ₂ V) * spatW SU2Group w V =
      Θ₁ V * Ψ V * Θ₂ V * spatW SU2Group w V
    ring
  have e2 : wmean w (fun _ ↦ 1) (fun V ↦ Θ₁ V * Ψ V) = wmean w Θ₁ Ψ := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change Θ₁ V * Ψ V * 1 * spatW SU2Group w V = Ψ V * Θ₁ V * spatW SU2Group w V
    ring
  have ha := h₂ (fun V ↦ Θ₁ V * Ψ V) (hΘ₁c.mul hΨc) (fun V ↦ mul_nonneg (hΘ₁0 V) (hΨ0 V))
    (fun e he V y ↦ by
      rw [hfree e he V y, hΨf e (Finset.mem_union_right S₁ he) V y])
  have hb := h₁ Ψ hΨc hΨ0 (fun e he V y ↦ hΨf e (Finset.mem_union_left S₂ he) V y)
  rw [e2] at ha
  rw [e1]
  have hc := mul_le_mul_of_nonneg_left hb hm₂
  linarith

/-! ## Section 2. The members split along a list of links -/

/-- The mean of `linkPP` of a family against the weight of the slice. -/
def famMean {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (F : Link3D M → ℝ[X]) : ℝ :=
  wmean w (fun _ ↦ 1) (fun V ↦ linkPP F V)

theorem famMean_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw0 : ∀ q g, 0 ≤ w q g) {F : Link3D M → ℝ[X]} (hF : ∀ e, SNN (F e)) :
    0 ≤ famMean w F :=
  wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun V ↦ linkPP_nonneg F hF V

/-- The mean of a family grows with the family, in the order of the cone. -/
theorem famMean_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) {F F' : Link3D M → ℝ[X]}
    (hF : ∀ e, SNN (F e)) (hF' : ∀ e, SNN (F' e)) (h : ∀ e, SNN (F' e - F e)) :
    famMean w F ≤ famMean w F' :=
  wmean_linkPP_mono hw hw0 hF hF' h

/-- **The sum of the split**: along a list of links `l` with a constant `a` and a rest `B`. -/
def teleSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (cl : Finset (Link3D M) → ℝ) :
    Finset (Link3D M) → (Link3D M → ℝ[X]) → List (Link3D M × ℝ × ℝ[X]) → ℝ
  | S, F, [] => cl S * famMean w F
  | S, F, x :: rest =>
    cl S * famMean w (Function.update F x.1 x.2.2) +
      x.2.1 * teleSum w cl (insert x.1 S) (Function.update F x.1 1) rest

/-- The list splits the members: every link of the list is off `S` and off the links before it,
and the member at it is the constant plus the rest. -/
def SplitOK {M : Fin 3 → ℕ} :
    Finset (Link3D M) → (Link3D M → ℝ[X]) → List (Link3D M × ℝ × ℝ[X]) → Prop
  | _, _, [] => True
  | S, F, x :: rest =>
    x.1 ∉ S ∧ 0 ≤ x.2.1 ∧ SNN x.2.2 ∧ F x.1 = C x.2.1 + x.2.2 ∧
      SplitOK (insert x.1 S) (Function.update F x.1 1) rest

/-- The integral of a family is the constant at a link times the integral with `1` there, plus
the integral with the rest there. -/
theorem linkPP_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (F : Link3D M → ℝ[X])
    {l : Link3D M} {a : ℝ} {B : ℝ[X]} (hFl : F l = C a + B) (V : Link3D M → SU2Group) :
    linkPP F V = a * linkPP (Function.update F l 1) V + linkPP (Function.update F l B) V := by
  have eF : Function.update F l (C a + B) = F := by
    rw [← hFl]
    exact Function.update_eq_self l F
  have h1 := PP_update_add F (fun e : Link3D M ↦ e.1) far V (Finset.mem_univ l) (C a) B
  have h2 := PP_update_smul F (fun e : Link3D M ↦ e.1) far V (Finset.mem_univ l) a 1
  rw [mul_one] at h2
  rw [eF] at h1
  unfold linkPP
  rw [h1, h2]

/-- **THE STATEMENT. The mean of a factor times a family, by the split of the members along a
list of links.** -/
theorem wmean_linkPP_le_teleSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q))
    {Θ : (Link3D M → SU2Group) → ℝ} (hΘ : Continuous Θ) (cl : Finset (Link3D M) → ℝ)
    (hcl : ∀ S, CeilOn w Θ S (cl S)) :
    ∀ (L : List (Link3D M × ℝ × ℝ[X])) (S : Finset (Link3D M)) (F : Link3D M → ℝ[X]),
      (∀ e, SNN (F e)) → (∀ e ∈ S, ∃ k : ℝ, F e = C k) → SplitOK S F L →
      wmean w Θ (fun V ↦ linkPP F V) ≤ teleSum w cl S F L := by
  intro L
  induction L with
  | nil =>
    intro S F hF hS _
    rw [teleSum]
    unfold famMean
    exact hcl S (fun V ↦ linkPP F V) (continuous_linkPP F) (fun V ↦ linkPP_nonneg F hF V)
      (fun e he V y ↦ by
        obtain ⟨k, hk⟩ := hS e he
        exact linkPP_update_field F hk V y)
  | cons x rest ih =>
    intro S F hF hS hok
    rw [SplitOK] at hok
    obtain ⟨hxS, ha, hB, hFx, hrest⟩ := hok
    have hFB : ∀ e, SNN (Function.update F x.1 x.2.2 e) := snn_upd hF x.1 hB
    have hF1 : ∀ e, SNN (Function.update F x.1 1 e) := snn_upd hF x.1 SNN.one_mem
    have hflag := hcl S (fun V ↦ linkPP (Function.update F x.1 x.2.2) V)
      (continuous_linkPP _) (fun V ↦ linkPP_nonneg _ hFB V)
      (fun e he V y ↦ by
        obtain ⟨k, hk⟩ := hS e he
        have hne : e ≠ x.1 := fun h ↦ hxS (h ▸ he)
        have hk' : Function.update F x.1 x.2.2 e = C k := by
          rw [Function.update_of_ne hne]
          exact hk
        exact linkPP_update_field _ hk' V y)
    have hS1 : ∀ e ∈ insert x.1 S, ∃ k : ℝ, Function.update F x.1 1 e = C k := by
      intro e he
      by_cases h : e = x.1
      · refine ⟨1, ?_⟩
        rw [h, Function.update_self, C_1]
      · obtain ⟨k, hk⟩ := hS e (Finset.mem_of_mem_insert_of_ne he h)
        refine ⟨k, ?_⟩
        rw [Function.update_of_ne h]
        exact hk
    have hclean := ih (insert x.1 S) (Function.update F x.1 1) hF1 hS1 hrest
    have e1 : (fun V : Link3D M → SU2Group ↦ linkPP F V) = fun V ↦
        x.2.1 * linkPP (Function.update F x.1 1) V +
          linkPP (Function.update F x.1 x.2.2) V :=
      funext fun V ↦ linkPP_split F hFx V
    have e2 : wmean w Θ (fun V ↦ x.2.1 * linkPP (Function.update F x.1 1) V +
          linkPP (Function.update F x.1 x.2.2) V) =
        wmean w Θ (fun V ↦ x.2.1 * linkPP (Function.update F x.1 1) V) +
          wmean w Θ (fun V ↦ linkPP (Function.update F x.1 x.2.2) V) :=
      wmean_add hw hΘ (continuous_const.mul (continuous_linkPP _)) (continuous_linkPP _)
    have e3 : wmean w Θ (fun V ↦ x.2.1 * linkPP (Function.update F x.1 1) V) =
        x.2.1 * wmean w Θ (fun V ↦ linkPP (Function.update F x.1 1) V) :=
      wmean_const_mul w Θ (fun V ↦ linkPP (Function.update F x.1 1) V) x.2.1
    have hmul := mul_le_mul_of_nonneg_left hclean ha
    rw [e1, e2, e3, teleSum]
    unfold famMean
    linarith

end

end Aperanton.MeanAgainstACeilingWithSplitMembers4D
