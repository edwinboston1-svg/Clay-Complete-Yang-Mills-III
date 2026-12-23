/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoBondsOfSU2SummedOverTheSetsOfLinksAgainstTheWeightOfTheSlice4D

/-!
# One bond of SU(2) with further bonds, summed over the sets of links, against the weight of
the slice

Namespace `Aperanton.BondWithFurtherBondsOverTheSets4D`.

A further bond `k` of a type `κ` has a first site `bs k`, a last site `be k` and a walk `bw k`;
its member of the group is the member along its walk. `TX t bs be bw V A X a c W` is the
integral over the gauge members of a bond from `a` to `c` with the member `W` times the product
over a set `A` of links (factors `2 t ·` the bond of the link) and over a set `X` of further
bonds (factors the bond itself); `PX` is the same with no first bond.

* `prodF_disjSum`, `TX_eq`, `PX_eq`, `PX_empty`, `PX_eq_TX`: the two integrals in the family of
  bonds over the sum of the two types of indices, and `PX` as `TX` with one of the further bonds
  taken as the first bond.
* `TX_le`: the bond by its next steps: where it closes, half the square of the character of its
  member times `PX`; a link at its last site, with the coefficient `t`; a further bond at its
  last site, with the coefficient `1 / 2`, walked from that site to its other site.
* `LX t mc bs be bw a X U c p`: the weight of the continuations of a walk `p` from `a` to `c`
  through the links of `U` and the further bonds of `X`; where the walk closes, half the ceiling
  `mc D p` of its second moment against the functions free of its links off the links `D` of the
  walks of the bonds of `X`, times the weight of the bonds of `X` with one of them as the first
  bond.
* `sum_TX_le`: THE STATEMENT. With ceilings `mc D p` of the second moments, further bonds whose
  two sites differ and whose walks have no link in `T`, and `E` a bound of the sums of the means
  of the product over the subsets of every subset of `T`: for a set `X` of further bonds, a
  subset `U'` of `T` and a walk `p` with no link in `U'`, the sum over the subsets `A` of `U'`
  of the mean of `TX` with the member along `p` is at most `LX` times `E` times the mean of one.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.BondWithFurtherBondsOverTheSets4D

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
open Aperanton.TwoBondsSummedOverTheSets4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The family of the links and the further bonds -/

/-- The coefficients: `t` at a link, one half at a further bond. -/
def xt {M : Fin 3 → ℕ} {κ : Type*} (t : ℝ) : Link3D M ⊕ κ → ℝ :=
  Sum.elim (fun _ ↦ t) (fun _ ↦ 1 / 2)

/-- The first sites. -/
def xsrc {M : Fin 3 → ℕ} {κ : Type*} (bs : κ → Site3D M) : Link3D M ⊕ κ → Site3D M :=
  Sum.elim (fun e ↦ e.1) bs

/-- The last sites. -/
def xdst {M : Fin 3 → ℕ} {κ : Type*} (be : κ → Site3D M) : Link3D M ⊕ κ → Site3D M :=
  Sum.elim far be

/-- The members of the group: the field at a link, the member along its walk at a further
bond. -/
def xW {M : Fin 3 → ℕ} {κ : Type*} (bw : κ → List (Step M)) (V : Link3D M → SU2Group) :
    Link3D M ⊕ κ → SU2Group :=
  Sum.elim V (fun k ↦ walkVal (bw k) V)

/-- The site of a further bond away from a site. -/
def xoth {M : Fin 3 → ℕ} {κ : Type*} (bs be : κ → Site3D M) (c : Site3D M) (k : κ) :
    Site3D M :=
  if bs k = c then be k else bs k

/-- The walk of a further bond from a site. -/
def xwalk {M : Fin 3 → ℕ} {κ : Type*} (bs : κ → Site3D M) (bw : κ → List (Step M))
    (c : Site3D M) (k : κ) : List (Step M) :=
  if bs k = c then bw k else revWalk (bw k)

/-- The links of the walks of a set of further bonds. -/
def xlinks {M : Fin 3 → ℕ} {κ : Type*} (bw : κ → List (Step M)) (X : Finset κ) :
    Finset (Link3D M) :=
  X.biUnion fun k ↦ ((bw k).map Prod.fst).toFinset

theorem prodF_disjSum {M : Fin 3 → ℕ} {κ : Type*} (t : ℝ) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (X : Finset κ) (τ : Site3D M → SU2Group) :
    prodF (xt t) (xsrc bs) (xdst be) (xW bw V) (A.disjSum X) τ =
      prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V) := by
  unfold prodF
  rw [Finset.prod_disjSum]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ ↦ ?_)
  change 2 * (1 / 2 : ℝ) * bondF τ (bs k) (be k) (walkVal (bw k) V) = _
  ring

theorem disjSum_erase_inl {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (X : Finset β) (f : α) : (A.disjSum X).erase (Sum.inl f) = (A.erase f).disjSum X := by
  ext x
  rcases x with x | x
  · simp
  · simp

theorem disjSum_erase_inr {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (X : Finset β) (k : β) : (A.disjSum X).erase (Sum.inr k) = A.disjSum (X.erase k) := by
  ext x
  rcases x with x | x
  · simp
  · simp

theorem sum_atF_disjSum {M : Fin 3 → ℕ} {κ : Type*} (bs be : κ → Site3D M)
    (A : Finset (Link3D M)) (X : Finset κ) (c : Site3D M) (g : Link3D M ⊕ κ → ℝ) :
    ∑ i ∈ atF (xsrc bs) (xdst be) (A.disjSum X) c, g i =
      ∑ f ∈ atS A c, g (Sum.inl f) +
        ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c), g (Sum.inr k) := by
  have h : atF (xsrc bs) (xdst be) (A.disjSum X) c =
      (atS A c).disjSum (X.filter fun k ↦ bs k = c ∨ be k = c) := by
    ext x
    unfold atF atS
    rcases x with x | x
    · rw [Finset.mem_filter, Finset.inl_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_filter]
      exact Iff.rfl
    · rw [Finset.mem_filter, Finset.inr_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_filter]
      exact Iff.rfl
  rw [h, Finset.sum_disjSum]

theorem xt_nonneg {M : Fin 3 → ℕ} {κ : Type*} {t : ℝ} (ht : 0 ≤ t) (i : Link3D M ⊕ κ) :
    0 ≤ xt t i := by
  rcases i with e | k
  · exact ht
  · change (0 : ℝ) ≤ 1 / 2
    norm_num

theorem x_ne {M : Fin 3 → ℕ} {κ : Type*} (hloop : ∀ e : Link3D M, far e ≠ e.1)
    (bs be : κ → Site3D M) (A : Finset (Link3D M)) {X : Finset κ}
    (hX : ∀ k ∈ X, bs k ≠ be k) : ∀ i ∈ A.disjSum X, xsrc bs i ≠ xdst be i := by
  intro i hi
  rcases i with e | k
  · exact fun h ↦ hloop e h.symm
  · exact hX k (Finset.inr_mem_disjSum.mp hi)

theorem holF_inr {M : Fin 3 → ℕ} {κ : Type*} (bs : κ → Site3D M) (bw : κ → List (Step M))
    (V : Link3D M → SU2Group) (c : Site3D M) (k : κ) :
    holF (xsrc bs) (xW bw V) c (Sum.inr k : Link3D M ⊕ κ) = walkVal (xwalk bs bw c k) V := by
  unfold holF xwalk
  by_cases h : bs k = c
  · rw [ite_eq_left h]
    change (if bs k = c then walkVal (bw k) V else (walkVal (bw k) V)⁻¹) = walkVal (bw k) V
    rw [ite_eq_left h]
  · rw [ite_eq_right h, walkVal_revWalk_inv]
    change (if bs k = c then walkVal (bw k) V else (walkVal (bw k) V)⁻¹) = (walkVal (bw k) V)⁻¹
    rw [ite_eq_right h]

theorem walkVal_update_notMem {M : Fin 3 → ℕ} (g : List (Step M)) (V : Link3D M → SU2Group)
    {e : Link3D M} (he : e ∉ g.map Prod.fst) (y : SU2Group) :
    walkVal g (Function.update V e y) = walkVal g V := by
  unfold walkVal
  congr 1
  refine List.map_congr_left fun x hx ↦ ?_
  have hxe : x.1 ≠ e := fun h ↦ he (List.mem_map.mpr ⟨x, hx, h⟩)
  rw [Function.update_of_ne hxe]


/-! ## Section 2. The two integrals -/

/-- The integral over the gauge members of a bond times the product over a set of links and a
set of further bonds. -/
def TX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (X : Finset κ) (a c : Site3D M) (W : SU2Group) : ℝ :=
  TtF (xt t) (xsrc bs) (xdst be) (xW bw V) (A.disjSum X) a c W

/-- The integral over the gauge members of the product over a set of links and a set of
further bonds. -/
def PX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (X : Finset κ) : ℝ :=
  PtF (xt t) (xsrc bs) (xdst be) (xW bw V) (A.disjSum X)

theorem TX_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (X : Finset κ) (a c : Site3D M) (W : SU2Group) :
    TX t bs be bw V A X a c W =
      ∫ τ, bondF τ a c W *
        (prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V))
        ∂(siteHaar3D SU2Group M) := by
  unfold TX TtF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c W * prodF (xt t) (xsrc bs) (xdst be) (xW bw V) (A.disjSum X) τ = _
  rw [prodF_disjSum]

theorem PX_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (X : Finset κ) :
    PX t bs be bw V A X =
      ∫ τ, prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V)
        ∂(siteHaar3D SU2Group M) := by
  unfold PX PtF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact prodF_disjSum t bs be bw V A X τ

theorem PX_empty {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ)
    (bs be : κ → Site3D M) (bw : κ → List (Step M)) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) : PX t bs be bw V A ∅ = Pt t V A := by
  rw [PX_eq]
  unfold Pt
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change prodLink t V A τ * ∏ k ∈ (∅ : Finset κ), bondF τ (bs k) (be k) (walkVal (bw k) V) =
    prodLink t V A τ
  rw [Finset.prod_empty, mul_one]

theorem TX_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    {X : Finset κ} (hX : ∀ k ∈ X, bs k ≠ be k) (a c : Site3D M) (W : SU2Group) :
    0 ≤ TX t bs be bw V A X a c W :=
  TtF_nonneg _ _ _ _ (fun i _ ↦ xt_nonneg ht i) (x_ne hloop bs be A hX) a c W

theorem PX_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    {X : Finset κ} (hX : ∀ k ∈ X, bs k ≠ be k) : 0 ≤ PX t bs be bw V A X :=
  PtF_nonneg _ _ _ _ (fun i _ ↦ xt_nonneg ht i) (x_ne hloop bs be A hX)

/-- The product over the links and the further bonds is the integral with one of the further
bonds as the first bond. -/
theorem PX_eq_TX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} [DecidableEq κ] (t : ℝ)
    (bs be : κ → Site3D M) (bw : κ → List (Step M)) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) {X : Finset κ} {k : κ} (hk : k ∈ X) :
    PX t bs be bw V A X =
      TX t bs be bw V A (X.erase k) (bs k) (be k) (walkVal (bw k) V) := by
  unfold PX TX
  rw [PtF_eq_TtF (xt t) (xsrc bs) (xdst be) (xW bw V) (Finset.inr_mem_disjSum.mpr hk),
    disjSum_erase_inr]
  change 2 * (1 / 2 : ℝ) * TtF (xt t) (xsrc bs) (xdst be) (xW bw V) (A.disjSum (X.erase k))
    (bs k) (be k) (walkVal (bw k) V) = _
  ring

/-- **The bond by its next steps.** -/
theorem TX_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} [DecidableEq κ]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    {X : Finset κ} (hX : ∀ k ∈ X, bs k ≠ be k) (a c : Site3D M) (W : SU2Group) :
    TX t bs be bw V A X a c W ≤
      (if c = a then 1 else 0) * (χ W ^ 2 / 2 * PX t bs be bw V A X) +
        (t * ∑ f ∈ atS A c, TX t bs be bw V (A.erase f) X a (oth c f) (W * holL V c f) +
          1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
            TX t bs be bw V A (X.erase k) a (xoth bs be c k)
              (W * walkVal (xwalk bs bw c k) V)) := by
  have h := TtF_le (xt t) (xsrc bs) (xdst be) (xW bw V) (B := A.disjSum X)
    (fun i _ ↦ xt_nonneg ht i) (x_ne hloop bs be A hX) a c W
  rw [sum_atF_disjSum, ite_eq_ind_mul] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun f _ ↦ ?_) (Finset.sum_congr rfl fun k _ ↦ ?_))
  · rw [disjSum_erase_inl]
    rfl
  · rw [disjSum_erase_inr, holF_inr]
    rfl


/-! ## Section 3. The two integrals as functions of the field -/

theorem continuous_TX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ)
    (bs be : κ → Site3D M) (bw : κ → List (Step M)) (A : Finset (Link3D M)) (X : Finset κ)
    (a c : Site3D M) {Wf : (Link3D M → SU2Group) → SU2Group} (hW : Continuous Wf) :
    Continuous fun V : Link3D M → SU2Group ↦ TX t bs be bw V A X a c (Wf V) := by
  have hj : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      bondF q.2 a c (Wf q.1) *
        (prodLink t q.1 A q.2 * ∏ k ∈ X, bondF q.2 (bs k) (be k) (walkVal (bw k) q.1)) :=
    (continuous_bondF_joint a c hW).mul ((continuous_prodLink_joint t A).mul
      (continuous_finsetProd X fun k _ ↦
        continuous_bondF_joint (bs k) (be k) (continuous_walkVal (bw k))))
  have he : (fun V : Link3D M → SU2Group ↦ TX t bs be bw V A X a c (Wf V)) =
      fun V ↦ ∫ τ, bondF τ a c (Wf V) *
        (prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V))
        ∂(siteHaar3D SU2Group M) := by
    funext V
    exact TX_eq t bs be bw V A X a c (Wf V)
  rw [he]
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ bondF τ a c (Wf V) *
      (prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V))) hj

theorem continuous_PX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ)
    (bs be : κ → Site3D M) (bw : κ → List (Step M)) (A : Finset (Link3D M)) (X : Finset κ) :
    Continuous fun V : Link3D M → SU2Group ↦ PX t bs be bw V A X := by
  have hj : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      prodLink t q.1 A q.2 * ∏ k ∈ X, bondF q.2 (bs k) (be k) (walkVal (bw k) q.1) :=
    (continuous_prodLink_joint t A).mul
      (continuous_finsetProd X fun k _ ↦
        continuous_bondF_joint (bs k) (be k) (continuous_walkVal (bw k)))
  have he : (fun V : Link3D M → SU2Group ↦ PX t bs be bw V A X) =
      fun V ↦ ∫ τ, prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V)
        ∂(siteHaar3D SU2Group M) := by
    funext V
    exact PX_eq t bs be bw V A X
  rw [he]
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V)) hj

/-- The product over the links and the further bonds does not see the field at a link that is
not in the set and not on the walks of the further bonds. -/
theorem PX_update_field {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} (t : ℝ)
    (bs be : κ → Site3D M) (bw : κ → List (Step M)) (V : Link3D M → SU2Group)
    {A : Finset (Link3D M)} {X : Finset κ} {e : Link3D M} (he : e ∉ A)
    (hX : e ∉ xlinks bw X) (y : SU2Group) :
    PX t bs be bw (Function.update V e y) A X = PX t bs be bw V A X := by
  rw [PX_eq, PX_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change prodLink t (Function.update V e y) A τ *
      ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) (Function.update V e y)) =
    prodLink t V A τ * ∏ k ∈ X, bondF τ (bs k) (be k) (walkVal (bw k) V)
  rw [prodLink_update_field t V he y τ]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k hk ↦ ?_)
  rw [walkVal_update_notMem]
  intro hmem
  exact hX (Finset.mem_biUnion.mpr ⟨k, hk, List.mem_toFinset.mpr hmem⟩)


/-! ## Section 4. The weight of the continuations of a walk -/

/-- The weight of the continuations of a walk `p` from `a` to `c` through the links of `U`
and the further bonds of `X`: `t` for a link, one half for a further bond; where the walk closes,
half the ceiling of its second moment off the links of the walks of the bonds of `X`, times the
weight of the bonds of `X` with one of them as the first bond. -/
def LX {M : Fin 3 → ℕ} {κ : Type*} [DecidableEq κ] (t : ℝ)
    (mc : Finset (Link3D M) → List (Step M) → ℝ) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (a : Site3D M) (X : Finset κ) (U : Finset (Link3D M))
    (c : Site3D M) (p : List (Step M)) : ℝ :=
  (if c = a then 1 else 0) * (mc (xlinks bw X) p / 2 *
      (if h : X.Nonempty then
        LX t mc bs be bw (bs h.choose) (X.erase h.choose) U (be h.choose) (bw h.choose)
      else 1)) +
    (t * ∑ f ∈ (atS U c).attach,
        LX t mc bs be bw a X (U.erase f.1) (oth c f.1) (p ++ [(f.1, stB c f.1)]) +
      1 / 2 * ∑ k ∈ (X.filter fun k ↦ bs k = c ∨ be k = c).attach,
        LX t mc bs be bw a (X.erase k.1) U (xoth bs be c k.1) (p ++ xwalk bs bw c k.1))
termination_by X.card + U.card
decreasing_by
  all_goals
    first
      | exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem h.choose_spec) _
      | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem (mem_of_mem_atS f.2)) _
      | exact Nat.add_lt_add_right
          (Finset.card_erase_lt_of_mem (Finset.mem_of_mem_filter _ k.2)) _

theorem LX_eq {M : Fin 3 → ℕ} {κ : Type*} [DecidableEq κ] (t : ℝ)
    (mc : Finset (Link3D M) → List (Step M) → ℝ) (bs be : κ → Site3D M)
    (bw : κ → List (Step M)) (a : Site3D M) (X : Finset κ) (U : Finset (Link3D M))
    (c : Site3D M) (p : List (Step M)) :
    LX t mc bs be bw a X U c p =
      (if c = a then 1 else 0) * (mc (xlinks bw X) p / 2 *
        (if h : X.Nonempty then
          LX t mc bs be bw (bs h.choose) (X.erase h.choose) U (be h.choose) (bw h.choose)
        else 1)) +
      (t * ∑ f ∈ atS U c,
          LX t mc bs be bw a X (U.erase f) (oth c f) (p ++ [(f, stB c f)]) +
        1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
          LX t mc bs be bw a (X.erase k) U (xoth bs be c k) (p ++ xwalk bs bw c k)) := by
  rw [LX, Finset.sum_attach (atS U c)
      (fun f ↦ LX t mc bs be bw a X (U.erase f) (oth c f) (p ++ [(f, stB c f)])),
    Finset.sum_attach (X.filter fun k ↦ bs k = c ∨ be k = c)
      (fun k ↦ LX t mc bs be bw a (X.erase k) U (xoth bs be c k) (p ++ xwalk bs bw c k))]

theorem LX_nonneg {M : Fin 3 → ℕ} {κ : Type*} [DecidableEq κ] {t : ℝ} (ht : 0 ≤ t)
    {mc : Finset (Link3D M) → List (Step M) → ℝ} (hmc0 : ∀ D p, 0 ≤ mc D p)
    (bs be : κ → Site3D M) (bw : κ → List (Step M)) :
    ∀ n : ℕ, ∀ (X : Finset κ) (U : Finset (Link3D M)), X.card + U.card = n →
      ∀ (a c : Site3D M) (p : List (Step M)), 0 ≤ LX t mc bs be bw a X U c p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X U hn a c p
    rw [LX_eq]
    refine add_nonneg (mul_nonneg (ite_one_zero_nonneg _)
      (mul_nonneg (div_nonneg (hmc0 _ _) (by norm_num)) ?_))
      (add_nonneg (mul_nonneg ht (Finset.sum_nonneg fun f hf ↦ ?_))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)))
    · by_cases h : X.Nonempty
      · rw [dite_eq_left h]
        have hc : (X.erase h.choose).card + U.card < n := by
          rw [← hn]
          exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem h.choose_spec) _
        exact ih _ hc _ _ rfl _ _ _
      · rw [dite_eq_right h]
        exact zero_le_one
    · have hc : X.card + (U.erase f).card < n := by
        rw [← hn]
        exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem (mem_of_mem_atS hf)) _
      exact ih _ hc _ _ rfl _ _ _
    · have hc : (X.erase k).card + U.card < n := by
        rw [← hn]
        exact Nat.add_lt_add_right
          (Finset.card_erase_lt_of_mem (Finset.mem_of_mem_filter _ hk)) _
      exact ih _ hc _ _ rfl _ _ _


/-! ## Section 5. One bond with further bonds along every walk -/

/-- **One bond with further bonds, summed over the sets of links.** -/
theorem sum_TX_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type*} [DecidableEq κ]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (mc : Finset (Link3D M) → List (Step M) → ℝ) (hmc0 : ∀ D p, 0 ≤ mc D p)
    (hmc : ∀ D p, MomentCeilingOff w p D (mc D p))
    (bs be : κ → Site3D M) (bw : κ → List (Step M)) (X₀ : Finset κ)
    (hXne : ∀ k ∈ X₀, bs k ≠ be k) (T : Finset (Link3D M))
    (hXT : ∀ k ∈ X₀, ∀ e ∈ (bw k).map Prod.fst, e ∉ T) (E : ℝ)
    (hE : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    ∀ n : ℕ, ∀ (X : Finset κ) (U' : Finset (Link3D M)), X ⊆ X₀ → U' ⊆ T →
      X.card + U'.card = n → ∀ (a c : Site3D M) (p : List (Step M)),
      (∀ e ∈ p.map Prod.fst, e ∉ U') →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
          (fun V ↦ TX t bs be bw V A X a c (walkVal p V)) ≤
        LX t mc bs be bw a X U' c p *
          (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X U' hXX hU'T hcard a c p hdisj
    have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
    have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
    have hXne' : ∀ k ∈ X, bs k ≠ be k := fun k hk ↦ hXne k (hXX hk)
    have cW : Continuous fun V : Link3D M → SU2Group ↦ walkVal p V := continuous_walkVal p
    have cχ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 / 2 :=
      (((continuous_charPlaq SU2Group su2FundRep).comp cW).pow 2).div_const 2
    have cN : ∀ (B : Finset (Link3D M)) (f : Link3D M),
        Continuous fun V : Link3D M → SU2Group ↦
          TX t bs be bw V B X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
      fun B f ↦ continuous_TX t bs be bw B X a (oth c f) (continuous_walkVal _)
    have cM : ∀ (B : Finset (Link3D M)) (k : κ),
        Continuous fun V : Link3D M → SU2Group ↦
          TX t bs be bw V B (X.erase k) a (xoth bs be c k)
            (walkVal (p ++ xwalk bs bw c k) V) :=
      fun B k ↦ continuous_TX t bs be bw B (X.erase k) a (xoth bs be c k)
        (continuous_walkVal _)
    -- one subset: the bond by its next steps
    have h1 : ∀ A ∈ U'.powerset,
        wmean w (fun _ ↦ 1) (fun V ↦ TX t bs be bw V A X a c (walkVal p V)) ≤
        (if c = a then 1 else 0) *
            wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) +
          (t * ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
              TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) +
            1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
              wmean w (fun _ ↦ 1) (fun V ↦ TX t bs be bw V A (X.erase k) a (xoth bs be c k)
                (walkVal (p ++ xwalk bs bw c k) V))) := by
      intro A _
      have c1 : Continuous fun V : Link3D M → SU2Group ↦
          (if c = a then (1 : ℝ) else 0) * (χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) :=
        continuous_const.mul (cχ.mul (continuous_PX t bs be bw A X))
      have c2 : Continuous fun V : Link3D M → SU2Group ↦ t * ∑ f ∈ atS A c,
          TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
        continuous_const.mul (continuous_finsetSum _ fun f _ ↦ cN (A.erase f) f)
      have c3 : Continuous fun V : Link3D M → SU2Group ↦
          1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
            TX t bs be bw V A (X.erase k) a (xoth bs be c k)
              (walkVal (p ++ xwalk bs bw c k) V) :=
        continuous_const.mul (continuous_finsetSum _ fun k _ ↦ cM A k)
      have c23 : Continuous fun V : Link3D M → SU2Group ↦
          t * ∑ f ∈ atS A c,
              TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) +
            1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
              TX t bs be bw V A (X.erase k) a (xoth bs be c k)
                (walkVal (p ++ xwalk bs bw c k) V) := c2.add c3
      have cG : Continuous fun V : Link3D M → SU2Group ↦
          (if c = a then (1 : ℝ) else 0) * (χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) +
            (t * ∑ f ∈ atS A c,
                TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) +
              1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
                TX t bs be bw V A (X.erase k) a (xoth bs be c k)
                  (walkVal (p ++ xwalk bs bw c k) V)) := c1.add c23
      have hpt : ∀ V : Link3D M → SU2Group, TX t bs be bw V A X a c (walkVal p V) ≤
          (if c = a then (1 : ℝ) else 0) * (χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) +
            (t * ∑ f ∈ atS A c,
                TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) +
              1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
                TX t bs be bw V A (X.erase k) a (xoth bs be c k)
                  (walkVal (p ++ xwalk bs bw c k) V)) := by
        intro V
        have h := TX_le hloop ht bs be bw V A hXne' a c (walkVal p V)
        have e1 : ∑ f ∈ atS A c,
            TX t bs be bw V (A.erase f) X a (oth c f) (walkVal p V * holL V c f) =
            ∑ f ∈ atS A c,
              TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V) :=
          Finset.sum_congr rfl fun f _ ↦ by rw [walkVal_step]
        have e2 : ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
            TX t bs be bw V A (X.erase k) a (xoth bs be c k)
              (walkVal p V * walkVal (xwalk bs bw c k) V) =
            ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
              TX t bs be bw V A (X.erase k) a (xoth bs be c k)
                (walkVal (p ++ xwalk bs bw c k) V) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [walkVal_append_two]
        rw [e1, e2] at h
        exact h
      have hmono := wmean_mono hw hw0 hΦc hΦ0
        (continuous_TX t bs be bw A X a c cW) cG hpt
      rw [wmean_add hw hΦc c1 c23, wmean_add hw hΦc c2 c3, wmean_const_mul, wmean_const_mul,
        wmean_const_mul, wmean_sum hw hΦc _ _ (fun f ↦ cN (A.erase f) f),
        wmean_sum hw hΦc _ _ (fun k ↦ cM A k)] at hmono
      exact hmono
    -- the closing term: the ceiling of the second moment, then the further bonds
    have h2 : ∑ A ∈ U'.powerset,
        wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) ≤
        mc (xlinks bw X) p / 2 *
          ((if h : X.Nonempty then
              LX t mc bs be bw (bs h.choose) (X.erase h.choose) U' (be h.choose) (bw h.choose)
            else 1) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) := by
      have h2a : ∀ A ∈ U'.powerset,
          wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) ≤
          mc (xlinks bw X) p / 2 * wmean w (fun _ ↦ 1) (fun V ↦ PX t bs be bw V A X) := by
        intro A hA
        have hAU : A ⊆ U' := Finset.mem_powerset.mp hA
        have hΨf : ∀ e ∈ p.map Prod.fst, e ∉ xlinks bw X →
            ∀ (V : Link3D M → SU2Group) (y : SU2Group),
            PX t bs be bw (Function.update V e y) A X = PX t bs be bw V A X :=
          fun e he heD V y ↦
            PX_update_field t bs be bw V (fun h ↦ hdisj e he (hAU h)) heD y
        exact wmean_half_sq_le w p (fun V ↦ PX t bs be bw V A X)
          (hmc (xlinks bw X) p (fun V ↦ PX t bs be bw V A X) (continuous_PX t bs be bw A X)
            (fun V ↦ PX_nonneg hloop ht bs be bw V A hXne') hΨf)
      have h2b : ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ PX t bs be bw V A X) ≤
          (if h : X.Nonempty then
              LX t mc bs be bw (bs h.choose) (X.erase h.choose) U' (be h.choose) (bw h.choose)
            else 1) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
        by_cases h : X.Nonempty
        · rw [dite_eq_left h]
          have hk : h.choose ∈ X := h.choose_spec
          have hc : (X.erase h.choose).card + U'.card < n := by
            rw [← hcard]
            exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hk) _
          have hfun : ∀ A : Finset (Link3D M),
              (fun V : Link3D M → SU2Group ↦ PX t bs be bw V A X) =
              fun V ↦ TX t bs be bw V A (X.erase h.choose) (bs h.choose) (be h.choose)
                (walkVal (bw h.choose) V) :=
            fun A ↦ funext fun V ↦ PX_eq_TX t bs be bw V A hk
          rw [Finset.sum_congr rfl fun A _ ↦ by rw [hfun A]]
          exact ih _ hc (X.erase h.choose) U' ((Finset.erase_subset _ X).trans hXX) hU'T rfl
            (bs h.choose) (be h.choose) (bw h.choose)
            (fun e he hU ↦ hXT h.choose (hXX hk) e he (hU'T hU))
        · rw [dite_eq_right h, one_mul]
          have hX0 : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          have hfun : ∀ A : Finset (Link3D M),
              (fun V : Link3D M → SU2Group ↦ PX t bs be bw V A X) = fun V ↦ Pt t V A :=
            fun A ↦ funext fun V ↦ by rw [hX0, PX_empty]
          rw [Finset.sum_congr rfl fun A _ ↦ by rw [hfun A]]
          exact hE U' hU'T
      calc ∑ A ∈ U'.powerset,
            wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X)
          ≤ ∑ A ∈ U'.powerset,
              mc (xlinks bw X) p / 2 * wmean w (fun _ ↦ 1) (fun V ↦ PX t bs be bw V A X) :=
            Finset.sum_le_sum h2a
        _ = mc (xlinks bw X) p / 2 *
              ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ PX t bs be bw V A X) := by
            rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2b (div_nonneg (hmc0 _ _) (by norm_num))
    -- the next links: the double sum, then the induction
    have h3 : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
        TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) ≤
        ∑ f ∈ atS U' c, LX t mc bs be bw a X (U'.erase f) (oth c f) (p ++ [(f, stB c f)]) *
          (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      have hre : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
          TX t bs be bw V (A.erase f) X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) =
          ∑ f ∈ atS U' c, ∑ B ∈ (U'.erase f).powerset, wmean w (fun _ ↦ 1) (fun V ↦
            TX t bs be bw V B X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)) :=
        sum_powerset_filter_erase U' (fun f : Link3D M ↦ f.1 = c ∨ far f = c)
          (fun B f ↦ wmean w (fun _ ↦ 1) (fun V ↦
            TX t bs be bw V B X a (oth c f) (walkVal (p ++ [(f, stB c f)]) V)))
      rw [hre]
      refine Finset.sum_le_sum fun f hf ↦ ?_
      have hfU : f ∈ U' := mem_of_mem_atS hf
      have hc : X.card + (U'.erase f).card < n := by
        rw [← hcard]
        exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hfU) _
      refine ih _ hc X (U'.erase f) hXX ((Finset.erase_subset f U').trans hU'T) rfl a
        (oth c f) (p ++ [(f, stB c f)]) ?_
      intro e he
      rcases mem_map_fst_snoc he with he | he
      · exact fun h ↦ hdisj e he (Finset.mem_of_mem_erase h)
      · rw [he]
        exact Finset.notMem_erase f U'
    -- the further bonds at the last site: the induction
    have h4 : ∑ A ∈ U'.powerset, ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
        wmean w (fun _ ↦ 1) (fun V ↦ TX t bs be bw V A (X.erase k) a (xoth bs be c k)
          (walkVal (p ++ xwalk bs bw c k) V)) ≤
        ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
          LX t mc bs be bw a (X.erase k) U' (xoth bs be c k) (p ++ xwalk bs bw c k) *
            (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkX : k ∈ X := Finset.mem_of_mem_filter _ hk
      have hc : (X.erase k).card + U'.card < n := by
        rw [← hcard]
        exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hkX) _
      refine ih _ hc (X.erase k) U' ((Finset.erase_subset _ X).trans hXX) hU'T rfl a
        (xoth bs be c k) (p ++ xwalk bs bw c k) ?_
      intro e he hU
      rcases mem_map_fst_append he with he | he
      · exact hdisj e he hU
      · have hbw : e ∈ (bw k).map Prod.fst := by
          unfold xwalk at he
          by_cases hb : bs k = c
          · rw [ite_eq_left hb] at he
            exact he
          · rw [ite_eq_right hb] at he
            exact (mem_map_fst_revWalk (bw k) e).mp he
        exact hXT k (hXX hkX) e hbw (hU'T hU)
    -- the assembly
    calc ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1)
          (fun V ↦ TX t bs be bw V A X a c (walkVal p V))
        ≤ ∑ A ∈ U'.powerset,
          ((if c = a then 1 else 0) *
              wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) +
            (t * ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
                TX t bs be bw V (A.erase f) X a (oth c f)
                  (walkVal (p ++ [(f, stB c f)]) V)) +
              1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
                wmean w (fun _ ↦ 1) (fun V ↦ TX t bs be bw V A (X.erase k) a
                  (xoth bs be c k) (walkVal (p ++ xwalk bs bw c k) V)))) :=
          Finset.sum_le_sum h1
      _ = (if c = a then 1 else 0) * ∑ A ∈ U'.powerset,
              wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 / 2 * PX t bs be bw V A X) +
            (t * ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w (fun _ ↦ 1) (fun V ↦
                TX t bs be bw V (A.erase f) X a (oth c f)
                  (walkVal (p ++ [(f, stB c f)]) V)) +
              1 / 2 * ∑ A ∈ U'.powerset, ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
                wmean w (fun _ ↦ 1) (fun V ↦ TX t bs be bw V A (X.erase k) a
                  (xoth bs be c k) (walkVal (p ++ xwalk bs bw c k) V))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (if c = a then 1 else 0) * (mc (xlinks bw X) p / 2 *
              ((if h : X.Nonempty then
                  LX t mc bs be bw (bs h.choose) (X.erase h.choose) U' (be h.choose)
                    (bw h.choose)
                else 1) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)))) +
            (t * ∑ f ∈ atS U' c,
                LX t mc bs be bw a X (U'.erase f) (oth c f) (p ++ [(f, stB c f)]) *
                  (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) +
              1 / 2 * ∑ k ∈ X.filter (fun k ↦ bs k = c ∨ be k = c),
                LX t mc bs be bw a (X.erase k) U' (xoth bs be c k) (p ++ xwalk bs bw c k) *
                  (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (ite_one_zero_nonneg _))
            (add_le_add (mul_le_mul_of_nonneg_left h3 ht)
              (mul_le_mul_of_nonneg_left h4 (by norm_num)))
      _ = LX t mc bs be bw a X U' c p *
            (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
          rw [LX_eq, ← Finset.sum_mul, ← Finset.sum_mul]
          ring

end

end Aperanton.BondWithFurtherBondsOverTheSets4D
