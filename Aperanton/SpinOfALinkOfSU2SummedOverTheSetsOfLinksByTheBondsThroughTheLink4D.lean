/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneBondWithFurtherBondsThroughALinkByTheNumbersOfTheWalksWithNoBacktracking4D
import Aperanton.RecursionOfTheSpinCharacterOfALinkOfSU2AtBothItsEndsInAFamilyOfBonds4D

/-!
# The spin of a link of SU(2), summed over the sets of the other links, by the bonds through it

Namespace `Aperanton.SpinOfALinkOverTheSetsOfLinks4D`.

On a slice, a link `e` and a set `U` of other links. The family of root 2129 has an index for
every link and, for a pair `(f, f')` of links, an index for the bond through `e` from the other
site of `f` at the far end of `e` to the other site of `f'` at the base of `e`.

* `LinkEnds e`: no link of the slice joins a site to itself, no link other than `e` joins the two
  ends of `e`, and the other ends of a link at the far end of `e` and of a link at its base differ.
* `spinS t e V k A X`: the integral over the gauge members of the character of the spin `k / 2`
  of the bond of `e`, times `2 t` times the bond of every link of `A`, times the bonds through `e`
  of the pairs of `X`.
* `peelable_slice`: the family of the links of `A` and of the bonds of `X` has the standing
  conditions of root 2125 at the link `e`.
* `spinS_step`: `(m + 2)² · spinS (m + 1) A X` is at most four times the sum over a link `f` of
  `A` at the far end of `e` and a link `f'` of `A` at its base of `t²` times `spinS m` at `A` less
  `f`, `f'` and `X` with the pair `(f, f')`.
* `SP w t e k U X`: the sum over the subsets `A` of `U` of the mean of `spinS t e V k A X` against
  the weight of the slice. `QS w t e k U X`: the sum over `k` successive choices of a link at the
  far end of `e` and a link at its base, among the links left, of `t²` for each choice times the
  sum over the subsets `A` of the links left of the mean of `PX` at `A` and the pairs chosen.
* `SP_le_QS`: THE STATEMENT. `SP w t e k U X ≤ (2 ^ k / (k + 1)!)² · QS w t e k U X`.
* `QS_le_crude`: with `4 t ≤ 1`, the sums over the subsets of the means of `Pt` at most `E` times
  the total of the weight, and at most `n` links of `U` at each end of `e`:
  `QS w t e k U X ≤ (n (n − 1) ⋯ (n − k + 1))² · t ^ (2 k) · 2 ^ (|X| + k) · E` times the total.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinOfALinkOverTheSetsOfLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D (thru walkVal_thru)
open Aperanton.BondWithFurtherBondsOverTheSets4D
open Aperanton.BondsThroughALinkByTheNumbersOfWalks4D (tbs tbe tbw ThruConfig)
open Aperanton.ConeOfTheSpinCharacters4D (sP)
open Aperanton.SpinOfALinkAtBothItsEnds4D (spinF spinF_zero spinF_step Peelable)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol

/-! ## Section 1. The links at the two ends of a link and the pairs of links -/

section Ends

variable {M : Fin 3 → ℕ}

/-- The conditions on the slice at the link `e`: no link joins a site to itself, no link other
than `e` joins the two ends of `e`, and the other ends of a link at the far end of `e` and of a
link at its base differ. -/
structure LinkEnds (e : Link3D M) : Prop where
  loop : ∀ f : Link3D M, far f ≠ f.1
  par : ∀ i : Link3D M, i ≠ e → (i.1 = far e ∨ far i = far e) → ¬(i.1 = e.1 ∨ far i = e.1)
  tri : ∀ f f' : Link3D M, (f.1 = far e ∨ far f = far e) → (f'.1 = e.1 ∨ far f' = e.1) →
    oth (far e) f ≠ oth e.1 f'

/-- The pairs of a set have their first link at the far end of `e` and their second link at its
base. -/
def AtEnds (e : Link3D M) (X : Finset (Link3D M × Link3D M)) : Prop :=
  ∀ k ∈ X, (k.1.1 = far e ∨ far k.1 = far e) ∧ (k.2.1 = e.1 ∨ far k.2 = e.1)

theorem atEnds_empty (e : Link3D M) : AtEnds e ∅ :=
  fun k hk ↦ absurd hk (Finset.notMem_empty k)

theorem thruConfig_empty {e : Link3D M} {U : Finset (Link3D M)} (heU : e ∉ U) :
    ThruConfig e U ∅ :=
  ⟨heU, fun k hk ↦ absurd hk (Finset.notMem_empty k),
    fun k hk ↦ absurd hk (Finset.notMem_empty k),
    fun k hk ↦ absurd hk (Finset.notMem_empty k)⟩

/-- The bond through `e` of a pair of links at its two ends has no site at an end of `e`. -/
theorem bond_not_at {e : Link3D M} (hE : LinkEnds e) {k : Link3D M × Link3D M}
    (h1 : k.1 ≠ e) (h1c : k.1.1 = far e ∨ far k.1 = far e) (h2 : k.2 ≠ e)
    (h2a : k.2.1 = e.1 ∨ far k.2 = e.1) :
    ¬(tbs e k = far e ∨ tbe e k = far e) ∧ ¬(tbs e k = e.1 ∨ tbe e k = e.1) := by
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · have h' : oth (far e) k.1 = far e := h
      exact oth_ne hE.loop h'
    · have h' : oth e.1 k.2 = far e := h
      have h3 : k.2.1 = far e ∨ far k.2 = far e := by
        rcases oth_end e.1 k.2 with h4 | h4
        · exact Or.inl (h4.trans h')
        · exact Or.inr (h4.trans h')
      exact hE.par k.2 h2 h3 h2a
  · rintro (h | h)
    · have h' : oth (far e) k.1 = e.1 := h
      have h3 : k.1.1 = e.1 ∨ far k.1 = e.1 := by
        rcases oth_end (far e) k.1 with h4 | h4
        · exact Or.inl (h4.trans h')
        · exact Or.inr (h4.trans h')
      exact hE.par k.1 h1 h1c h3
    · have h' : oth e.1 k.2 = e.1 := h
      exact oth_ne hE.loop h'

/-- The pairs after the choice of a link at the far end and a link at the base. -/
theorem thruConfig_step {e : Link3D M} (hE : LinkEnds e) {U : Finset (Link3D M)}
    {X : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e U X) {f f' : Link3D M}
    (hf : f ∈ atS U (far e)) (hf' : f' ∈ atS (U.erase f) e.1) :
    ThruConfig e ((U.erase f).erase f') (insert (f, f') X) := by
  have hfU : f ∈ U := mem_of_mem_atS hf
  have hf'U1 : f' ∈ U.erase f := mem_of_mem_atS hf'
  have hf'U : f' ∈ U := Finset.mem_of_mem_erase hf'U1
  have hfc : f.1 = far e ∨ far f = far e := (Finset.mem_filter.mp hf).2
  have hf'a : f'.1 = e.1 ∨ far f' = e.1 := (Finset.mem_filter.mp hf').2
  have hfe : f ≠ e := fun h ↦ hcfg.eT (h ▸ hfU)
  have hf'e : f' ≠ e := fun h ↦ hcfg.eT (h ▸ hf'U)
  have hff' : f ≠ f' := fun h ↦ hE.par f hfe hfc (h ▸ hf'a)
  have hsub : (U.erase f).erase f' ⊆ U :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  refine ⟨fun h ↦ hcfg.eT (hsub h), ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with hk | hk
    · rw [hk]
      change f ∉ (U.erase f).erase f' ∧ f' ∉ (U.erase f).erase f'
      exact ⟨fun h ↦ Finset.notMem_erase f U (Finset.mem_of_mem_erase h),
        fun h ↦ Finset.notMem_erase f' (U.erase f) h⟩
    · exact ⟨fun h ↦ (hcfg.legsT k hk).1 (hsub h), fun h ↦ (hcfg.legsT k hk).2 (hsub h)⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with hk | hk
    · rw [hk]
      exact ⟨hfe, hf'e, hff'⟩
    · exact hcfg.legsE k hk
  · intro k hk k' hk' hne
    rcases Finset.mem_insert.mp hk with hk | hk
    · rcases Finset.mem_insert.mp hk' with hk' | hk'
      · exact absurd (hk.trans hk'.symm) hne
      · obtain ⟨l1, l2⟩ := hcfg.legsT k' hk'
        rw [hk]
        change f ≠ k'.1 ∧ f ≠ k'.2 ∧ f' ≠ k'.1 ∧ f' ≠ k'.2
        exact ⟨fun h ↦ l1 (h ▸ hfU), fun h ↦ l2 (h ▸ hfU), fun h ↦ l1 (h ▸ hf'U),
          fun h ↦ l2 (h ▸ hf'U)⟩
    · rcases Finset.mem_insert.mp hk' with hk' | hk'
      · obtain ⟨l1, l2⟩ := hcfg.legsT k hk
        rw [hk']
        change k.1 ≠ f ∧ k.1 ≠ f' ∧ k.2 ≠ f ∧ k.2 ≠ f'
        exact ⟨fun h ↦ l1 (h ▸ hfU), fun h ↦ l1 (h ▸ hf'U), fun h ↦ l2 (h ▸ hfU),
          fun h ↦ l2 (h ▸ hf'U)⟩
      · exact hcfg.distinct k hk k' hk' hne

theorem atEnds_step {e : Link3D M} {U : Finset (Link3D M)}
    {X : Finset (Link3D M × Link3D M)} (hat : AtEnds e X) {f f' : Link3D M}
    (hf : f ∈ atS U (far e)) (hf' : f' ∈ atS (U.erase f) e.1) :
    AtEnds e (insert (f, f') X) := by
  intro k hk
  rcases Finset.mem_insert.mp hk with hk | hk
  · rw [hk]
    exact ⟨(Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hf').2⟩
  · exact hat k hk

/-- After the two links are taken out, fewer links are left at the far end. -/
theorem card_atS_far_lt {U : Finset (Link3D M)} {c : Site3D M} {f : Link3D M}
    (hf : f ∈ atS U c) (f' : Link3D M) :
    (atS ((U.erase f).erase f') c).card < (atS U c).card := by
  have hsub : atS ((U.erase f).erase f') c ⊆ (atS U c).erase f := by
    intro x hx
    obtain ⟨hxU, hxc⟩ := Finset.mem_filter.mp hx
    have hx1 := Finset.mem_erase.mp (Finset.mem_of_mem_erase hxU)
    exact Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_filter.mpr ⟨hx1.2, hxc⟩⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hf)

/-- After the two links are taken out, fewer links are left at the base. -/
theorem card_atS_base_lt {U : Finset (Link3D M)} {a : Site3D M} {f f' : Link3D M}
    (hf' : f' ∈ atS (U.erase f) a) :
    (atS ((U.erase f).erase f') a).card < (atS U a).card := by
  have hsub : atS ((U.erase f).erase f') a ⊆ (atS U a).erase f' := by
    intro x hx
    obtain ⟨hxU, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxf', hx1⟩ := Finset.mem_erase.mp hxU
    exact Finset.mem_erase.mpr
      ⟨hxf', Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx1, hxc⟩⟩
  have hf'U : f' ∈ atS U a := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hf'
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h1, h2⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hf'U)

theorem card_atS_erase_le (U : Finset (Link3D M)) (a : Site3D M) (f : Link3D M) :
    (atS (U.erase f) a).card ≤ (atS U a).card := by
  refine Finset.card_le_card fun x hx ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h1, h2⟩

theorem insert_inr_disjSum {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (X : Finset β) (b : β) : insert (Sum.inr b) (A.disjSum X) = A.disjSum (insert b X) := by
  ext x
  rcases x with x | x
  · simp
  · simp

/-- The link of an index: the link itself, and `e` at a bond. -/
def legOf (e : Link3D M) : Link3D M ⊕ (Link3D M × Link3D M) → Link3D M :=
  Sum.elim id fun _ ↦ e

/-- The index of the bond through `e` of the links of two indices. -/
def thetaS (e : Link3D M) (x y : Link3D M ⊕ (Link3D M × Link3D M)) :
    Link3D M ⊕ (Link3D M × Link3D M) :=
  Sum.inr (legOf e x, legOf e y)

/-- **The standing conditions on the slice.** The family of the links of a subset of `U` and
of the bonds through `e` of pairs of links off `U` has the standing conditions of the recursion
of the spin of `e` at both its ends. -/
theorem peelable_slice {e : Link3D M} (hE : LinkEnds e) {t : ℝ} (ht : 0 ≤ t)
    (V : Link3D M → SU2Group) {U : Finset (Link3D M)} {X : Finset (Link3D M × Link3D M)}
    (hcfg : ThruConfig e U X) (hat : AtEnds e X) {A : Finset (Link3D M)} (hA : A ⊆ U) :
    Peelable (xt t) (xsrc (tbs e)) (xdst (tbe e)) (xW (tbw e) V)
      (Sum.inl e : Link3D M ⊕ (Link3D M × Link3D M)) (thetaS e) (A.disjSum X) := by
  have heA : e ∉ A := fun h ↦ hcfg.eT (hA h)
  have hbond : ∀ k ∈ X, ¬(tbs e k = far e ∨ tbe e k = far e) ∧
      ¬(tbs e k = e.1 ∨ tbe e k = e.1) := fun k hk ↦
    bond_not_at hE (hcfg.legsE k hk).1 (hat k hk).1 (hcfg.legsE k hk).2.1 (hat k hk).2
  have hXne : ∀ k ∈ X, tbs e k ≠ tbe e k := fun k hk ↦
    hE.tri k.1 k.2 (hat k hk).1 (hat k hk).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact heA (Finset.inl_mem_disjSum.mp h)
  · exact fun i _ ↦ xt_nonneg ht i
  · exact x_ne hE.loop (tbs e) (tbe e) A hXne
  · intro i hi hc
    rcases i with f | k
    · have hf : f ∈ A := Finset.inl_mem_disjSum.mp hi
      exact hE.par f (fun h ↦ heA (h ▸ hf)) hc
    · exact absurd hc (hbond k (Finset.inr_mem_disjSum.mp hi)).1
  · intro i hi j hj
    obtain ⟨hiB, hic⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjB, hja⟩ := Finset.mem_filter.mp hj
    rcases i with f | k
    · rcases j with f' | k'
      · have hf : f ∈ A := Finset.inl_mem_disjSum.mp hiB
        refine ⟨?_, Sum.inr_ne_inl, rfl, rfl, rfl, ?_, ?_⟩
        · intro hm
          have hX : (f, f') ∈ X := Finset.inr_mem_disjSum.mp hm
          exact (hcfg.legsT _ hX).1 (hA hf)
        · exact walkVal_thru e f f' V
        · exact hE.tri f f' hic hja
      · exact absurd hja (hbond k' (Finset.inr_mem_disjSum.mp hjB)).2
    · exact absurd hic (hbond k (Finset.inr_mem_disjSum.mp hiB)).1

end Ends


/-! ## Section 2. The spin of a link with the links of a set and the bonds through the link -/

section Spin

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The integral over the gauge members of the character of the spin `k / 2` of the bond of the
link `e`, times the product over the links of `A` and the bonds through `e` of the pairs of
`X`. -/
def spinS (t : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) (k : ℕ) (A : Finset (Link3D M))
    (X : Finset (Link3D M × Link3D M)) : ℝ :=
  spinF (xt t) (xsrc (tbs e)) (xdst (tbe e)) (xW (tbw e) V)
    (Sum.inl e : Link3D M ⊕ (Link3D M × Link3D M)) k (A.disjSum X)

theorem spinS_eq (t : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) (k : ℕ)
    (A : Finset (Link3D M)) (X : Finset (Link3D M × Link3D M)) :
    spinS t e V k A X =
      ∫ τ, (sP k).eval (linkF V τ e) *
        (prodLink t V A τ * ∏ p ∈ X, bondF τ (tbs e p) (tbe e p) (walkVal (tbw e p) V))
        ∂(siteHaar3D SU2Group M) := by
  unfold spinS spinF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (sP k).eval (linkF V τ e) *
      prodF (xt t) (xsrc (tbs e)) (xdst (tbe e)) (xW (tbw e) V) (A.disjSum X) τ = _
  rw [prodF_disjSum]

theorem spinS_zero (t : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (X : Finset (Link3D M × Link3D M)) :
    spinS t e V 0 A X = PX t (tbs e) (tbe e) (tbw e) V A X := by
  unfold spinS PX
  exact spinF_zero _ _ _ _ _ _

theorem continuous_spinS (t : ℝ) (e : Link3D M) (k : ℕ) (A : Finset (Link3D M))
    (X : Finset (Link3D M × Link3D M)) :
    Continuous fun V : Link3D M → SU2Group ↦ spinS t e V k A X := by
  have hj : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      (sP k).eval (linkF q.1 q.2 e) *
        (prodLink t q.1 A q.2 *
          ∏ p ∈ X, bondF q.2 (tbs e p) (tbe e p) (walkVal (tbw e p) q.1)) :=
    ((sP k).continuous.comp (continuous_linkF_joint e)).mul
      ((continuous_prodLink_joint t A).mul
        (continuous_finsetProd X fun p _ ↦
          continuous_bondF_joint (tbs e p) (tbe e p) (continuous_walkVal (tbw e p))))
  have he : (fun V : Link3D M → SU2Group ↦ spinS t e V k A X) =
      fun V ↦ ∫ τ, (sP k).eval (linkF V τ e) *
        (prodLink t V A τ * ∏ p ∈ X, bondF τ (tbs e p) (tbe e p) (walkVal (tbw e p) V))
        ∂(siteHaar3D SU2Group M) := funext fun V ↦ spinS_eq t e V k A X
  rw [he]
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ (sP k).eval (linkF V τ e) *
      (prodLink t V A τ * ∏ p ∈ X, bondF τ (tbs e p) (tbe e p) (walkVal (tbw e p) V))) hj

/-- **The step of the spin of a link on the slice.** -/
theorem spinS_step {e : Link3D M} (hE : LinkEnds e) {t : ℝ} (ht : 0 ≤ t)
    (V : Link3D M → SU2Group) {U : Finset (Link3D M)} {X : Finset (Link3D M × Link3D M)}
    (hcfg : ThruConfig e U X) (hat : AtEnds e X) {A : Finset (Link3D M)} (hA : A ⊆ U)
    (m : ℕ) :
    ((m : ℝ) + 2) ^ 2 * spinS t e V (m + 1) A X ≤
      4 * ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1,
        t * t * spinS t e V m ((A.erase f).erase f') (insert (f, f') X) := by
  have hP := peelable_slice hE ht V hcfg hat hA
  have hea : xsrc (tbs e) (Sum.inl e : Link3D M ⊕ (Link3D M × Link3D M)) ≠
      xdst (tbe e) (Sum.inl e) := fun h ↦ hE.loop e h.symm
  have hs := spinF_step (xt t) (xsrc (tbs e)) (xdst (tbe e)) (xW (tbw e) V) hP hea m
  have hbond : ∀ k ∈ X, ¬(tbs e k = far e ∨ tbe e k = far e) ∧
      ¬(tbs e k = e.1 ∨ tbe e k = e.1) := fun k hk ↦
    bond_not_at hE (hcfg.legsE k hk).1 (hat k hk).1 (hcfg.legsE k hk).2.1 (hat k hk).2
  have hF1 : X.filter (fun k ↦ tbs e k = far e ∨ tbe e k = far e) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ (hbond k hk).1
  have hF2 : X.filter (fun k ↦ tbs e k = e.1 ∨ tbe e k = e.1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ (hbond k hk).2
  -- the sums over the indices at an end are sums over the links at that end
  have hsum : ∀ (c : Site3D M), X.filter (fun k ↦ tbs e k = c ∨ tbe e k = c) = ∅ →
      ∀ g : Link3D M ⊕ (Link3D M × Link3D M) → ℝ,
      ∑ i ∈ atF (xsrc (tbs e)) (xdst (tbe e)) (A.disjSum X) c, g i =
        ∑ f ∈ atS A c, g (Sum.inl f) := by
    intro c hF g
    rw [sum_atF_disjSum, hF, Finset.sum_empty, add_zero]
  refine hs.trans (le_of_eq ?_)
  congr 1
  change ∑ i ∈ atF (xsrc (tbs e)) (xdst (tbe e)) (A.disjSum X) (far e),
      ∑ j ∈ atF (xsrc (tbs e)) (xdst (tbe e)) (A.disjSum X) e.1,
        xt t i * xt t j *
          spinF (xt t) (xsrc (tbs e)) (xdst (tbe e)) (xW (tbw e) V)
            (Sum.inl e : Link3D M ⊕ (Link3D M × Link3D M)) m
            (insert (thetaS e i j) (((A.disjSum X).erase i).erase j)) = _
  rw [hsum (far e) hF1]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hsum e.1 hF2]
  refine Finset.sum_congr rfl fun f' _ ↦ ?_
  have hset : insert (thetaS e (Sum.inl f) (Sum.inl f'))
      (((A.disjSum X).erase (Sum.inl f)).erase (Sum.inl f')) =
      ((A.erase f).erase f').disjSum (insert (f, f') X) := by
    rw [disjSum_erase_inl, disjSum_erase_inl]
    exact insert_inr_disjSum _ X (f, f')
  rw [hset]
  rfl

end Spin


/-! ## Section 3. The sums over the subsets of the links -/

section Sums

variable {M : Fin 3 → ℕ}

/-- The sum over the subsets of a set of links, the links of the subset at the far end of `e`
and the links of the subset at its base, by the two links first. -/
theorem sum_powerset_two_ends {e : Link3D M}
    (hpar : ∀ i : Link3D M, i ≠ e → (i.1 = far e ∨ far i = far e) →
      ¬(i.1 = e.1 ∨ far i = e.1))
    {U : Finset (Link3D M)} (heU : e ∉ U)
    (G : Finset (Link3D M) → Link3D M → Link3D M → ℝ) :
    ∑ A ∈ U.powerset, ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1,
        G ((A.erase f).erase f') f f' =
      ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
        ∑ B ∈ ((U.erase f).erase f').powerset, G B f f' := by
  have h1 : ∀ A ∈ U.powerset,
      ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1, G ((A.erase f).erase f') f f' =
        ∑ f ∈ A.filter (fun f ↦ f.1 = far e ∨ far f = far e),
          ∑ f' ∈ atS (A.erase f) e.1, G ((A.erase f).erase f') f f' := by
    intro A hA
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfA : f ∈ A := (Finset.mem_filter.mp hf).1
    have hfc : f.1 = far e ∨ far f = far e := (Finset.mem_filter.mp hf).2
    have hfe : f ≠ e := fun h ↦ heU (h ▸ Finset.mem_powerset.mp hA hfA)
    have hna : f ∉ atS A e.1 := fun h ↦ hpar f hfe hfc (Finset.mem_filter.mp h).2
    rw [atS_erase, Finset.erase_eq_of_notMem hna]
  rw [Finset.sum_congr rfl h1,
    sum_powerset_filter_erase U (fun f ↦ f.1 = far e ∨ far f = far e)
      (fun B f ↦ ∑ f' ∈ atS B e.1, G (B.erase f') f f')]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact sum_powerset_filter_erase (U.erase f) (fun f' ↦ f'.1 = e.1 ∨ far f' = e.1)
    (fun B f' ↦ G B f f')

variable [∀ a, NeZero (M a)]

/-- The sum over the subsets `A` of `U` of the mean, against the weight of the slice, of the
integral with the character of the spin `k / 2` at the link `e`, the links of `A` and the bonds
through `e` of the pairs of `X`. -/
def SP (w : Plane4 → SU2Group → ℝ) (t : ℝ) (e : Link3D M) (k : ℕ) (U : Finset (Link3D M))
    (X : Finset (Link3D M × Link3D M)) : ℝ :=
  ∑ A ∈ U.powerset, wmean w (fun _ ↦ 1) fun V ↦ spinS t e V k A X

/-- The sum over `k` successive choices of a link at the far end of `e` and a link at its
base, among the links left, of `t²` for each choice times the sum over the subsets of the links
left of the mean of the integral of the links of the subset and the bonds through `e` of the
pairs chosen. -/
def QS (w : Plane4 → SU2Group → ℝ) (t : ℝ) (e : Link3D M) :
    ℕ → Finset (Link3D M) → Finset (Link3D M × Link3D M) → ℝ
  | 0, U, X => ∑ A ∈ U.powerset, wmean w (fun _ ↦ 1) fun V ↦
      PX t (tbs e) (tbe e) (tbw e) V A X
  | (k + 1), U, X => ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
      t * t * QS w t e k ((U.erase f).erase f') (insert (f, f') X)

theorem QS_zero (w : Plane4 → SU2Group → ℝ) (t : ℝ) (e : Link3D M) (U : Finset (Link3D M))
    (X : Finset (Link3D M × Link3D M)) :
    QS w t e 0 U X = ∑ A ∈ U.powerset, wmean w (fun _ ↦ 1) fun V ↦
      PX t (tbs e) (tbe e) (tbw e) V A X := rfl

theorem QS_succ (w : Plane4 → SU2Group → ℝ) (t : ℝ) (e : Link3D M) (k : ℕ)
    (U : Finset (Link3D M)) (X : Finset (Link3D M × Link3D M)) :
    QS w t e (k + 1) U X = ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
      t * t * QS w t e k ((U.erase f).erase f') (insert (f, f') X) := rfl

/-- The step of the sums over the subsets. -/
theorem SP_step {e : Link3D M} (hE : LinkEnds e) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {U : Finset (Link3D M)} {X : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e U X)
    (hat : AtEnds e X) (m : ℕ) :
    ((m : ℝ) + 2) ^ 2 * SP w t e (m + 1) U X ≤
      4 * ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
        t * t * SP w t e m ((U.erase f).erase f') (insert (f, f') X) := by
  have hΦ : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have c2 : ∀ (A : Finset (Link3D M)) (f f' : Link3D M),
      Continuous fun V : Link3D M → SU2Group ↦
        t * t * spinS t e V m ((A.erase f).erase f') (insert (f, f') X) := fun A f f' ↦
    continuous_const.mul (continuous_spinS t e m _ _)
  have hA : ∀ A ∈ U.powerset,
      ((m : ℝ) + 2) ^ 2 * wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V (m + 1) A X) ≤
        4 * ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1,
          t * t * wmean w (fun _ ↦ 1)
            (fun V ↦ spinS t e V m ((A.erase f).erase f') (insert (f, f') X)) := by
    intro A hA
    have hAU := Finset.mem_powerset.mp hA
    have cF : Continuous fun V : Link3D M → SU2Group ↦
        ((m : ℝ) + 2) ^ 2 * spinS t e V (m + 1) A X :=
      continuous_const.mul (continuous_spinS t e (m + 1) A X)
    have cS : Continuous fun V : Link3D M → SU2Group ↦
        ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1,
          t * t * spinS t e V m ((A.erase f).erase f') (insert (f, f') X) :=
      continuous_finsetSum _ fun f _ ↦ continuous_finsetSum _ fun f' _ ↦ c2 A f f'
    have cG : Continuous fun V : Link3D M → SU2Group ↦
        4 * ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1,
          t * t * spinS t e V m ((A.erase f).erase f') (insert (f, f') X) :=
      continuous_const.mul cS
    have hmono := wmean_mono hw hw0 hΦ (fun _ ↦ zero_le_one) cF cG
      (fun V ↦ spinS_step hE ht V hcfg hat hAU m)
    rw [wmean_const_mul, wmean_const_mul] at hmono
    refine hmono.trans (le_of_eq ?_)
    congr 1
    rw [wmean_sum hw hΦ (atS A (far e))
      (fun f V ↦ ∑ f' ∈ atS A e.1,
        t * t * spinS t e V m ((A.erase f).erase f') (insert (f, f') X))
      (fun f ↦ continuous_finsetSum _ fun f' _ ↦ c2 A f f')]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [wmean_sum hw hΦ (atS A e.1)
      (fun f' V ↦ t * t * spinS t e V m ((A.erase f).erase f') (insert (f, f') X))
      (fun f' ↦ c2 A f f')]
    refine Finset.sum_congr rfl fun f' _ ↦ ?_
    exact wmean_const_mul w _ _ (t * t)
  have hex := sum_powerset_two_ends hE.par hcfg.eT
    (fun B f f' ↦ t * t * wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V m B (insert (f, f') X)))
  change ((m : ℝ) + 2) ^ 2 *
      ∑ A ∈ U.powerset, wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V (m + 1) A X) ≤
    4 * ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
      t * t * ∑ B ∈ ((U.erase f).erase f').powerset,
        wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V m B (insert (f, f') X))
  calc ((m : ℝ) + 2) ^ 2 *
        ∑ A ∈ U.powerset, wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V (m + 1) A X)
      = ∑ A ∈ U.powerset,
          ((m : ℝ) + 2) ^ 2 * wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V (m + 1) A X) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ A ∈ U.powerset, 4 * ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1,
          t * t * wmean w (fun _ ↦ 1)
            (fun V ↦ spinS t e V m ((A.erase f).erase f') (insert (f, f') X)) :=
        Finset.sum_le_sum hA
    _ = 4 * ∑ A ∈ U.powerset, ∑ f ∈ atS A (far e), ∑ f' ∈ atS A e.1,
          t * t * wmean w (fun _ ↦ 1)
            (fun V ↦ spinS t e V m ((A.erase f).erase f') (insert (f, f') X)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 4 * ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
          ∑ B ∈ ((U.erase f).erase f').powerset,
            t * t * wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V m B (insert (f, f') X)) := by
        rw [hex]
    _ = 4 * ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
          t * t * ∑ B ∈ ((U.erase f).erase f').powerset,
            wmean w (fun _ ↦ 1) (fun V ↦ spinS t e V m B (insert (f, f') X)) := by
        congr 1
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun f' _ ↦ ?_
        rw [Finset.mul_sum]

/-- **The spin of a link, summed over the sets of the other links, by the bonds through the
link.** -/
theorem SP_le_QS {e : Link3D M} (hE : LinkEnds e) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) :
    ∀ (k : ℕ) (U : Finset (Link3D M)) (X : Finset (Link3D M × Link3D M)),
      ThruConfig e U X → AtEnds e X →
      SP w t e k U X ≤ ((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 * QS w t e k U X := by
  intro k
  induction k with
  | zero =>
    intro U X _ _
    have h : SP w t e 0 U X = QS w t e 0 U X := by
      rw [QS_zero]
      unfold SP
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      congr 1
      funext V
      exact spinS_zero t e V A X
    rw [h]
    norm_num [Nat.factorial]
  | succ k ih =>
    intro U X hcfg hat
    have hs := SP_step hE ht hw hw0 hcfg hat k
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k + 1)
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hsum : 4 * ∑ f ∈ atS U (far e), ∑ f' ∈ atS (U.erase f) e.1,
          t * t * SP w t e k ((U.erase f).erase f') (insert (f, f') X) ≤
        4 * (((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 * QS w t e (k + 1) U X) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [QS_succ, Finset.mul_sum]
      refine Finset.sum_le_sum fun f hf ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f' hf' ↦ ?_
      have hij := ih _ _ (thruConfig_step hE hcfg hf hf') (atEnds_step hat hf hf')
      calc t * t * SP w t e k ((U.erase f).erase f') (insert (f, f') X)
          ≤ t * t * (((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 *
              QS w t e k ((U.erase f).erase f') (insert (f, f') X)) :=
            mul_le_mul_of_nonneg_left hij (mul_nonneg ht ht)
        _ = ((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 *
              (t * t * QS w t e k ((U.erase f).erase f') (insert (f, f') X)) := by ring
    have hfac : ((2 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) ^ 2 * ((k : ℝ) + 2) ^ 2 =
        4 * ((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 := by
      rw [Nat.factorial_succ (k + 1)]
      push_cast
      field_simp
      ring
    have hpos : (0 : ℝ) < ((k : ℝ) + 2) ^ 2 := by positivity
    have hmain : ((k : ℝ) + 2) ^ 2 * SP w t e (k + 1) U X ≤
        ((k : ℝ) + 2) ^ 2 * (((2 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) ^ 2 *
          QS w t e (k + 1) U X) := by
      calc ((k : ℝ) + 2) ^ 2 * SP w t e (k + 1) U X
          ≤ 4 * (((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 * QS w t e (k + 1) U X) :=
            le_trans hs hsum
        _ = ((k : ℝ) + 2) ^ 2 * (((2 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) ^ 2 *
              QS w t e (k + 1) U X) := by
            rw [← mul_assoc 4, ← hfac]
            ring
    exact le_of_mul_le_mul_left hmain hpos

end Sums


/-! ## Section 4. The sums of the bonds through the link by the bound of a bond -/

section Crude

variable {M : Fin 3 → ℕ}

theorem abs_bondF_le_two (τ : Site3D M → SU2Group) (a c : Site3D M) (W : SU2Group) :
    |bondF τ a c W| ≤ 2 :=
  Aperanton.LinkForceSchwingerDyson4D.su2_abs_charPlaq_le_two _

variable [∀ a, NeZero (M a)]

/-- The sum over the subsets of the integrals with the bonds through the link is at most two
to the number of the bonds times the sum of the integrals of the links alone. -/
theorem sum_PX_le {t : ℝ} (ht : 0 ≤ t) (ht4 : 4 * t ≤ 1) (e : Link3D M)
    (V : Link3D M → SU2Group) (U : Finset (Link3D M)) (X : Finset (Link3D M × Link3D M)) :
    ∑ A ∈ U.powerset, PX t (tbs e) (tbe e) (tbw e) V A X ≤
      2 ^ X.card * ∑ A ∈ U.powerset, Pt t V A := by
  have hI1 : ∀ A : Finset (Link3D M), Integrable (fun τ : Site3D M → SU2Group ↦
      prodLink t V A τ * ∏ p ∈ X, bondF τ (tbs e p) (tbe e p) (walkVal (tbw e p) V))
      (siteHaar3D SU2Group M) := fun A ↦
    integrable_of_continuous_site ((continuous_prodLink t V A).mul
      (continuous_finsetProd X fun p _ ↦ continuous_bondF (tbs e p) (tbe e p) _))
  have hI2 : ∀ A : Finset (Link3D M), Integrable
      (fun τ : Site3D M → SU2Group ↦ prodLink t V A τ) (siteHaar3D SU2Group M) := fun A ↦
    integrable_of_continuous_site (continuous_prodLink t V A)
  have e1 : ∑ A ∈ U.powerset, PX t (tbs e) (tbe e) (tbw e) V A X =
      ∫ τ, ∑ A ∈ U.powerset, prodLink t V A τ *
        ∏ p ∈ X, bondF τ (tbs e p) (tbe e p) (walkVal (tbw e p) V)
        ∂(siteHaar3D SU2Group M) := by
    rw [integral_finsetSum _ fun A _ ↦ hI1 A]
    exact Finset.sum_congr rfl fun A _ ↦ PX_eq t (tbs e) (tbe e) (tbw e) V A X
  have e2 : (2 : ℝ) ^ X.card * ∑ A ∈ U.powerset, Pt t V A =
      ∫ τ, 2 ^ X.card * ∑ A ∈ U.powerset, prodLink t V A τ ∂(siteHaar3D SU2Group M) := by
    unfold Pt
    rw [integral_const_mul, integral_finsetSum _ fun A _ ↦ hI2 A]
  rw [e1, e2]
  refine integral_mono (integrable_finsetSum _ fun A _ ↦ hI1 A)
    ((integrable_finsetSum _ fun A _ ↦ hI2 A).const_mul _) fun τ ↦ ?_
  have hsum : ∑ A ∈ U.powerset, prodLink t V A τ = ∏ f ∈ U, (1 + 2 * t * linkF V τ f) := by
    unfold prodLink
    exact (Finset.prod_one_add U).symm
  have hpos : 0 ≤ ∏ f ∈ U, (1 + 2 * t * linkF V τ f) := by
    refine Finset.prod_nonneg fun f _ ↦ ?_
    have h2 := abs_le.mp (abs_bondF_le_two τ f.1 (far f) (V f))
    have h3 : linkF V τ f = bondF τ f.1 (far f) (V f) := rfl
    have h4 : 0 ≤ t * (bondF τ f.1 (far f) (V f) + 2) := mul_nonneg ht (by linarith [h2.1])
    rw [h3]
    nlinarith [h4]
  have hb : ∏ p ∈ X, bondF τ (tbs e p) (tbe e p) (walkVal (tbw e p) V) ≤ 2 ^ X.card := by
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg _)
      fun p _ ↦ abs_bondF_le_two τ _ _ _).trans (le_of_eq (Finset.prod_const 2))
  change ∑ A ∈ U.powerset, prodLink t V A τ *
      ∏ p ∈ X, bondF τ (tbs e p) (tbe e p) (walkVal (tbw e p) V) ≤
    2 ^ X.card * ∑ A ∈ U.powerset, prodLink t V A τ
  rw [← Finset.sum_mul, hsum, mul_comm]
  exact mul_le_mul_of_nonneg_right hb hpos

/-- The sum over the subsets of the means of the integrals with the bonds through the link. -/
theorem QS_zero_le {t : ℝ} (ht : 0 ≤ t) (ht4 : 4 * t ≤ 1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) (e : Link3D M)
    {U : Finset (Link3D M)} (X : Finset (Link3D M × Link3D M)) {E : ℝ}
    (hEb : ∑ A ∈ U.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
      E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    QS w t e 0 U X ≤ 2 ^ X.card * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hΦ : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  rw [QS_zero, ← wmean_sum hw hΦ U.powerset (fun A V ↦ PX t (tbs e) (tbe e) (tbw e) V A X)
    (fun A ↦ continuous_PX t (tbs e) (tbe e) (tbw e) A X)]
  have h1 : wmean w (fun _ ↦ 1)
      (fun V ↦ ∑ A ∈ U.powerset, PX t (tbs e) (tbe e) (tbw e) V A X) ≤
      wmean w (fun _ ↦ 1) (fun V ↦ 2 ^ X.card * ∑ A ∈ U.powerset, Pt t V A) :=
    wmean_mono hw hw0 hΦ (fun _ ↦ zero_le_one)
      (continuous_finsetSum _ fun A _ ↦ continuous_PX t (tbs e) (tbe e) (tbw e) A X)
      (continuous_const.mul (continuous_finsetSum _ fun A _ ↦ continuous_Pt t A))
      (fun V ↦ sum_PX_le ht ht4 e V U X)
  rw [wmean_const_mul,
    wmean_sum hw hΦ U.powerset (fun A V ↦ Pt t V A) (fun A ↦ continuous_Pt t A)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hEb (by positivity))

/-- **The sums of the bonds through the link by the bound of a bond.** -/
theorem QS_le_crude {t : ℝ} (ht : 0 ≤ t) (ht4 : 4 * t ≤ 1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) (e : Link3D M)
    {T : Finset (Link3D M)} {E : ℝ} (hE0 : 0 ≤ E)
    (hEb : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    ∀ (k n : ℕ) (U : Finset (Link3D M)) (X : Finset (Link3D M × Link3D M)), U ⊆ T →
      (atS U (far e)).card ≤ n → (atS U e.1).card ≤ n →
      QS w t e k U X ≤ ((n.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k * 2 ^ (X.card + k) *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hW0 : 0 ≤ wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hEW : 0 ≤ E * wmean (M := M) w (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    mul_nonneg hE0 hW0
  intro k
  induction k with
  | zero =>
    intro n U X hUT _ _
    have h := QS_zero_le ht ht4 hw hw0 e X (hEb U hUT)
    rw [Nat.descFactorial_zero]
    simpa using h
  | succ k ih =>
    intro n U X hUT hc ha
    rcases Nat.eq_zero_or_pos n with hn | hn
    · -- no link at the far end
      have hemp : atS U (far e) = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [QS_succ, hemp, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (pow_nonneg (mul_nonneg ht ht) _)) (pow_nonneg (by norm_num) _)) hEW
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hB0 : 0 ≤ ((n'.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k *
          2 ^ (X.card + 1 + k) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg ht ht) _))
          (pow_nonneg (by norm_num) _)) hEW
      have hK0 : 0 ≤ t * t * (((n'.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k *
          2 ^ (X.card + 1 + k) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) :=
        mul_nonneg (mul_nonneg ht ht) hB0
      have hterm : ∀ f ∈ atS U (far e), ∀ f' ∈ atS (U.erase f) e.1,
          t * t * QS w t e k ((U.erase f).erase f') (insert (f, f') X) ≤
            t * t * (((n'.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k *
              2 ^ (X.card + 1 + k) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) := by
        intro f hf f' hf'
        have hsub : (U.erase f).erase f' ⊆ T :=
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hUT
        have h1 := card_atS_far_lt hf f'
        have h2 := card_atS_base_lt hf'
        have hi := ih n' ((U.erase f).erase f') (insert (f, f') X) hsub (by omega) (by omega)
        have hcard : (insert (f, f') X).card ≤ X.card + 1 := Finset.card_insert_le _ _
        have hpow : (2 : ℝ) ^ ((insert (f, f') X).card + k) ≤ 2 ^ (X.card + 1 + k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hd0 : 0 ≤ ((n'.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k :=
          mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg ht ht) _)
        refine mul_le_mul_of_nonneg_left (hi.trans ?_) (mul_nonneg ht ht)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hd0) hEW
      have hinner : ∀ f ∈ atS U (far e),
          ∑ f' ∈ atS (U.erase f) e.1,
            t * t * QS w t e k ((U.erase f).erase f') (insert (f, f') X) ≤
          ((n' : ℝ) + 1) * (t * t * (((n'.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k *
            2 ^ (X.card + 1 + k) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)))) := by
        intro f hf
        have h1 := Finset.sum_le_card_nsmul _ _ _ (hterm f hf)
        rw [nsmul_eq_mul] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hK0)
        have h2 : (atS (U.erase f) e.1).card ≤ n' + 1 := (card_atS_erase_le U e.1 f).trans ha
        exact_mod_cast h2
      have houter := Finset.sum_le_card_nsmul _ _ _ hinner
      rw [nsmul_eq_mul] at houter
      have hc' : ((atS U (far e)).card : ℝ) ≤ (n' : ℝ) + 1 := by exact_mod_cast hc
      have hfin : ((atS U (far e)).card : ℝ) * (((n' : ℝ) + 1) *
          (t * t * (((n'.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k *
            2 ^ (X.card + 1 + k) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))))) ≤
          ((n' : ℝ) + 1) * (((n' : ℝ) + 1) *
            (t * t * (((n'.descFactorial k : ℕ) : ℝ) ^ 2 * (t * t) ^ k *
              2 ^ (X.card + 1 + k) * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))))) :=
        mul_le_mul_of_nonneg_right hc' (mul_nonneg (by positivity) hK0)
      rw [QS_succ]
      refine (houter.trans hfin).trans (le_of_eq ?_)
      rw [Nat.succ_descFactorial_succ]
      push_cast
      ring

end Crude

end

end Aperanton.SpinOfALinkOverTheSetsOfLinks4D
