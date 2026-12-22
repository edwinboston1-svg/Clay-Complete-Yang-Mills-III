/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoBondsOfSU2SummedOverTheSetsOfLinksAgainstTheWeightOfTheSlice4D

/-!
# The layer with the spin one at one link, summed over the sets of the other links

Namespace `Aperanton.SpinOneAtOneLinkOfTheLayer4D`.

The character of the spin one is `χ ^ 2 - 1`. `oneLayer t e T V` is the integral over the gauge
members of `linkF V τ e ^ 2 - 1` times the product over the links `f` of `T` of
`1 + 2 t · linkF V τ f`: the layer on the diagonal with the spin one at the link `e` and the
spins zero and one half at the links of `T`.

* `thru e f f'`: the walk of three steps through `e` against its direction, along `f` to the far
  end of `e` and along `f'` from its base; `walkVal_thru`: its member.
* `oneTerm t e V A`: the term of a set `A` of links; `oneLayer_eq_sum`: the layer is the sum of
  the terms of the subsets of `T`.
* `oneTerm_le`: THE TWO ENDS OF THE LINK. On a slice where no link of `A` joins the two ends of
  `e` and no site is joined to both ends by links of `A`, the term is at most `4 / 9 · t ^ 4`
  times the sum over the links `f`, `g` of `A` at the far end and `g'`, `f'` at the base, all
  different, of the integral with two bonds: one along `thru e f f'`, one along `thru e g g'`,
  over `A` less the four links.
* `sum_powerset_four`: the sum over the subsets with four links taken out one after the other,
  as a sum over the four links and the subsets of the rest.
* `sum_oneTerm_le`, `wmean_oneLayer_le`: THE STATEMENT. Against the weight of the slice, the sum
  over the subsets of `T` of the terms, and so the layer, is at most `4 / 9 · t ^ 4` times the
  sum over the four links of the weight `L2` of the closed walks of the two bonds, times a bound
  `E` of the sums of the means of `Pt`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinOneAtOneLinkOfTheLayer4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SquareOfABondLessOneInAFamily4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The walk of three steps through a link -/

/-- The walk of three steps through the link `e` against its direction: along `f` to the far
end of `e`, along `e` to its base, and along `f'` from the base. -/
def thru {M : Fin 3 → ℕ} (e f f' : Link3D M) : List (Step M) :=
  [(f, !stB (far e) f), (e, true), (f', stB e.1 f')]

theorem map_fst_thru {M : Fin 3 → ℕ} (e f f' : Link3D M) :
    (thru e f f').map Prod.fst = [f, e, f'] := rfl

theorem walkVal_thru {M : Fin 3 → ℕ} (e f f' : Link3D M) (V : Link3D M → SU2Group) :
    walkVal (thru e f f') V = (V e * holL V (far e) f)⁻¹ * holL V e.1 f' := by
  have h1 : dirVal (!stB (far e) f) (V f) = (holL V (far e) f)⁻¹ := by
    rw [dirVal_not_bool, dirVal_stepB]
  have h2 : dirVal (stB e.1 f') (V f') = holL V e.1 f' := dirVal_stepB V e.1 f'
  have h3 : dirVal true (V e) = (V e)⁻¹ := rfl
  unfold thru
  rw [walkVal_cons, walkVal_cons, walkVal_cons]
  change dirVal (!stB (far e) f) (V f) *
      (dirVal true (V e) * (dirVal (stB e.1 f') (V f') * 1)) = _
  rw [h1, h2, h3]
  group

/-! ## Section 2. The links of a set at a site, and the family of the links -/

theorem atS_subset {M : Fin 3 → ℕ} {A T : Finset (Link3D M)} (h : A ⊆ T) {c : Site3D M}
    {f : Link3D M} (hf : f ∈ atS A c) : f ∈ atS T c :=
  Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩

theorem mem_atS_of_erase {M : Fin 3 → ℕ} {S : Finset (Link3D M)} {x : Site3D M}
    {i j : Link3D M} (h : j ∈ atS (S.erase i) x) : j ∈ atS S x :=
  atS_subset (Finset.erase_subset i S) h

theorem atF_slice {M : Fin 3 → ℕ} (A : Finset (Link3D M)) (c : Site3D M) :
    atF (fun i : Link3D M ↦ i.1) far A c = atS A c := rfl

theorem othF_slice {M : Fin 3 → ℕ} (c : Site3D M) (f : Link3D M) :
    othF (fun i : Link3D M ↦ i.1) far c f = oth c f := rfl

theorem holF_slice {M : Fin 3 → ℕ} (V : Link3D M → SU2Group) (c : Site3D M) (f : Link3D M) :
    holF (fun i : Link3D M ↦ i.1) V c f = holL V c f := rfl

theorem T2F_slice {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (S : Finset (Link3D M)) (a₁ c₁ : Site3D M) (W₁ : SU2Group) (a₂ c₂ : Site3D M)
    (W₂ : SU2Group) :
    T2F (fun _ : Link3D M ↦ t) (fun i : Link3D M ↦ i.1) far V S a₁ c₁ W₁ a₂ c₂ W₂ =
      T2L t V S a₁ c₁ W₁ a₂ c₂ W₂ := rfl

/-! ## Section 3. The term of a set of links -/

/-- The integral over the gauge members of the character of the spin one at the link `e` times
the product over a set of links. -/
def oneTerm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) (A : Finset (Link3D M)) : ℝ :=
  ∫ τ, (linkF V τ e ^ 2 - 1) * prodLink t V A τ ∂(siteHaar3D SU2Group M)

/-- The layer with the spin one at the link `e` and the spins zero and one half at the links
of `T`. -/
def oneLayer {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (T : Finset (Link3D M)) (V : Link3D M → SU2Group) : ℝ :=
  ∫ τ, (linkF V τ e ^ 2 - 1) * ∏ f ∈ T, (1 + 2 * t * linkF V τ f) ∂(siteHaar3D SU2Group M)

theorem oneLayer_eq_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (T : Finset (Link3D M)) (V : Link3D M → SU2Group) :
    oneLayer t e T V = ∑ A ∈ T.powerset, oneTerm t e V A := by
  have hc : ∀ A : Finset (Link3D M), Continuous fun τ : Site3D M → SU2Group ↦
      (linkF V τ e ^ 2 - 1) * prodLink t V A τ := fun A ↦
    (((continuous_bondF e.1 (far e) (V e)).pow 2).sub continuous_const).mul
      (continuous_prodLink t V A)
  unfold oneLayer oneTerm
  rw [← integral_finsetSum _ fun A _ ↦ integrable_of_continuous_site (hc A)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (linkF V τ e ^ 2 - 1) * ∏ f ∈ T, (1 + 2 * t * linkF V τ f) =
    ∑ A ∈ T.powerset, (linkF V τ e ^ 2 - 1) * prodLink t V A τ
  rw [Finset.prod_one_add, Finset.mul_sum]
  rfl

theorem continuous_oneTerm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (A : Finset (Link3D M)) :
    Continuous fun V : Link3D M → SU2Group ↦ oneTerm t e V A := by
  have hj : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      (linkF q.1 q.2 e ^ 2 - 1) * prodLink t q.1 A q.2 :=
    (((continuous_linkF_joint e).pow 2).sub continuous_const).mul
      (continuous_prodLink_joint t A)
  unfold oneTerm
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ (linkF V τ e ^ 2 - 1) * prodLink t V A τ) hj

/-- The integral with two bonds through the link `e`: one along `f` and `f'`, one along `g` and
`g'`. -/
def legs {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) (B : Finset (Link3D M)) (f g g' f' : Link3D M) : ℝ :=
  T2L t V B (oth (far e) f) (oth e.1 f') (walkVal (thru e f f') V)
    (oth (far e) g) (oth e.1 g') (walkVal (thru e g g') V)

theorem continuous_legs {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (B : Finset (Link3D M)) (f g g' f' : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ legs t e V B f g g' f' := by
  unfold legs
  exact continuous_T2L t B (oth (far e) f) (oth e.1 f') (continuous_walkVal (thru e f f'))
    (oth (far e) g) (oth e.1 g') (continuous_walkVal (thru e g g'))

/-- **The two ends of the link.** -/
theorem oneTerm_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (e : Link3D M)
    (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (hpar : ∀ i ∈ A, (i.1 = far e ∨ far i = far e) → ¬(i.1 = e.1 ∨ far i = e.1))
    (htri : ∀ f ∈ atS A (far e), ∀ f' ∈ atS A e.1, oth (far e) f ≠ oth e.1 f') :
    oneTerm t e V A ≤ 4 / 9 * (t ^ 4 * ∑ f ∈ atS A (far e), ∑ g ∈ atS (A.erase f) (far e),
      ∑ g' ∈ atS ((A.erase f).erase g) e.1,
        ∑ f' ∈ atS (((A.erase f).erase g).erase g') e.1,
          legs t e V ((((A.erase f).erase g).erase g').erase f') f g g' f') := by
  have h := sq_sub_one_two_ends_le (fun _ : Link3D M ↦ t) (fun i : Link3D M ↦ i.1) far V
    (B := A) (fun _ _ ↦ ht) (fun i _ h ↦ hloop i h.symm) (a := e.1) (c := far e)
    (fun h ↦ hloop e h.symm) (V e) hpar htri
  simp only [atF_slice, othF_slice, holF_slice, T2F_slice, ← walkVal_thru,
    ← Finset.mul_sum] at h
  have e4 : ∀ S : ℝ, 4 / 9 * (t * (t * (t * (t * S)))) = 4 / 9 * (t ^ 4 * S) := fun S ↦ by
    ring
  rw [e4] at h
  unfold oneTerm legs
  exact h

/-! ## Section 4. Sums over the subsets with four links taken out -/

/-- The sum over the subsets `A` of `T` and over four links of `A`, taken out one after the
other at the sites `c`, `c`, `a`, `a`, as a sum over four links of `T` and the subsets of the
rest. -/
theorem sum_powerset_four {M : Fin 3 → ℕ} (T : Finset (Link3D M)) (c a : Site3D M)
    (G : Finset (Link3D M) → Link3D M → Link3D M → Link3D M → Link3D M → ℝ) :
    ∑ A ∈ T.powerset, ∑ f ∈ atS A c, ∑ g ∈ atS (A.erase f) c,
        ∑ g' ∈ atS ((A.erase f).erase g) a, ∑ f' ∈ atS (((A.erase f).erase g).erase g') a,
          G ((((A.erase f).erase g).erase g').erase f') f g g' f' =
      ∑ f ∈ atS T c, ∑ g ∈ atS (T.erase f) c, ∑ g' ∈ atS ((T.erase f).erase g) a,
        ∑ f' ∈ atS (((T.erase f).erase g).erase g') a,
          ∑ B ∈ ((((T.erase f).erase g).erase g').erase f').powerset, G B f g g' f' := by
  have h1 := sum_powerset_filter_erase T (fun f : Link3D M ↦ f.1 = c ∨ far f = c)
    (fun B f ↦ ∑ g ∈ atS B c, ∑ g' ∈ atS (B.erase g) a,
      ∑ f' ∈ atS ((B.erase g).erase g') a, G (((B.erase g).erase g').erase f') f g g' f')
  have h1' : ∑ A ∈ T.powerset, ∑ f ∈ atS A c, ∑ g ∈ atS (A.erase f) c,
        ∑ g' ∈ atS ((A.erase f).erase g) a, ∑ f' ∈ atS (((A.erase f).erase g).erase g') a,
          G ((((A.erase f).erase g).erase g').erase f') f g g' f' =
      ∑ f ∈ atS T c, ∑ B ∈ (T.erase f).powerset, ∑ g ∈ atS B c, ∑ g' ∈ atS (B.erase g) a,
        ∑ f' ∈ atS ((B.erase g).erase g') a,
          G (((B.erase g).erase g').erase f') f g g' f' := h1
  rw [h1']
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have h2 := sum_powerset_filter_erase (T.erase f) (fun g : Link3D M ↦ g.1 = c ∨ far g = c)
    (fun B g ↦ ∑ g' ∈ atS B a, ∑ f' ∈ atS (B.erase g') a,
      G ((B.erase g').erase f') f g g' f')
  have h2' : ∑ B ∈ (T.erase f).powerset, ∑ g ∈ atS B c, ∑ g' ∈ atS (B.erase g) a,
        ∑ f' ∈ atS ((B.erase g).erase g') a,
          G (((B.erase g).erase g').erase f') f g g' f' =
      ∑ g ∈ atS (T.erase f) c, ∑ B ∈ ((T.erase f).erase g).powerset, ∑ g' ∈ atS B a,
        ∑ f' ∈ atS (B.erase g') a, G ((B.erase g').erase f') f g g' f' := h2
  rw [h2']
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have h3 := sum_powerset_filter_erase ((T.erase f).erase g)
    (fun g' : Link3D M ↦ g'.1 = a ∨ far g' = a)
    (fun B g' ↦ ∑ f' ∈ atS B a, G (B.erase f') f g g' f')
  have h3' : ∑ B ∈ ((T.erase f).erase g).powerset, ∑ g' ∈ atS B a,
        ∑ f' ∈ atS (B.erase g') a, G ((B.erase g').erase f') f g g' f' =
      ∑ g' ∈ atS ((T.erase f).erase g) a,
        ∑ B ∈ (((T.erase f).erase g).erase g').powerset,
          ∑ f' ∈ atS B a, G (B.erase f') f g g' f' := h3
  rw [h3']
  refine Finset.sum_congr rfl fun g' _ ↦ ?_
  exact sum_powerset_filter_erase (((T.erase f).erase g).erase g')
    (fun f' : Link3D M ↦ f'.1 = a ∨ far f' = a) (fun B f' ↦ G B f g g' f')

/-- The mean of four sums, one inside the other, is the four sums of the means. -/
theorem wmean_four_sums {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ)
    {ι : Type*} (s1 : Finset ι) (s2 : ι → Finset ι) (s3 : ι → ι → Finset ι)
    (s4 : ι → ι → ι → Finset ι) (F : ι → ι → ι → ι → (Link3D M → SU2Group) → ℝ)
    (hF : ∀ i j k l, Continuous (F i j k l)) :
    wmean w Φ (fun V ↦ ∑ i ∈ s1, ∑ j ∈ s2 i, ∑ k ∈ s3 i j, ∑ l ∈ s4 i j k, F i j k l V) =
      ∑ i ∈ s1, ∑ j ∈ s2 i, ∑ k ∈ s3 i j, ∑ l ∈ s4 i j k, wmean w Φ (F i j k l) := by
  rw [wmean_sum hw hΦ s1 (fun i V ↦ ∑ j ∈ s2 i, ∑ k ∈ s3 i j, ∑ l ∈ s4 i j k, F i j k l V)
    (fun i ↦ continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
      continuous_finsetSum _ fun l _ ↦ hF i j k l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wmean_sum hw hΦ (s2 i) (fun j V ↦ ∑ k ∈ s3 i j, ∑ l ∈ s4 i j k, F i j k l V)
    (fun j ↦ continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦ hF i j k l)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wmean_sum hw hΦ (s3 i j) (fun k V ↦ ∑ l ∈ s4 i j k, F i j k l V)
    (fun k ↦ continuous_finsetSum _ fun l _ ↦ hF i j k l)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact wmean_sum hw hΦ (s4 i j k) (fun l V ↦ F i j k l V) (fun l ↦ hF i j k l)

/-! ## Section 5. The statement -/

/-- **The terms of the subsets, against the weight of the slice.** -/
theorem sum_oneTerm_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (m : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p) (hm : ∀ p, MomentCeiling w p (m p))
    (m1 : Finset (Link3D M) → List (Step M) → ℝ) (hm10 : ∀ D p, 0 ≤ m1 D p)
    (hm1 : ∀ D p, MomentCeilingOff w p D (m1 D p))
    (e : Link3D M) (T : Finset (Link3D M)) (heT : e ∉ T)
    (hpar : ∀ i ∈ T, (i.1 = far e ∨ far i = far e) → ¬(i.1 = e.1 ∨ far i = e.1))
    (htri : ∀ f ∈ atS T (far e), ∀ f' ∈ atS T e.1, oth (far e) f ≠ oth e.1 f')
    (E : ℝ)
    (hE : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    ∑ A ∈ T.powerset, wmean w (fun _ ↦ 1) (fun V ↦ oneTerm t e V A) ≤
      4 / 9 * (t ^ 4 * ∑ f ∈ atS T (far e), ∑ g ∈ atS (T.erase f) (far e),
        ∑ g' ∈ atS ((T.erase f).erase g) e.1,
          ∑ f' ∈ atS (((T.erase f).erase g).erase g') e.1,
            L2 t m (m1 ((thru e g g').map Prod.fst).toFinset) (oth (far e) g) (oth e.1 g')
              (thru e g g') (oth (far e) f) ((((T.erase f).erase g).erase g').erase f')
              (oth e.1 f') (thru e f f') * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  -- one subset: the two ends of the link, then the mean
  have h1 : ∀ A ∈ T.powerset, wmean w (fun _ ↦ 1) (fun V ↦ oneTerm t e V A) ≤
      4 / 9 * (t ^ 4 * ∑ f ∈ atS A (far e), ∑ g ∈ atS (A.erase f) (far e),
        ∑ g' ∈ atS ((A.erase f).erase g) e.1,
          ∑ f' ∈ atS (((A.erase f).erase g).erase g') e.1,
            wmean w (fun _ ↦ 1) (fun V ↦
              legs t e V ((((A.erase f).erase g).erase g').erase f') f g g' f')) := by
    intro A hA
    have hAT : A ⊆ T := Finset.mem_powerset.mp hA
    have cS : Continuous fun V : Link3D M → SU2Group ↦
        ∑ f ∈ atS A (far e), ∑ g ∈ atS (A.erase f) (far e),
          ∑ g' ∈ atS ((A.erase f).erase g) e.1,
            ∑ f' ∈ atS (((A.erase f).erase g).erase g') e.1,
              legs t e V ((((A.erase f).erase g).erase g').erase f') f g g' f' :=
      continuous_finsetSum _ fun f _ ↦ continuous_finsetSum _ fun g _ ↦
        continuous_finsetSum _ fun g' _ ↦ continuous_finsetSum _ fun f' _ ↦
          continuous_legs t e _ f g g' f'
    have cT : Continuous fun V : Link3D M → SU2Group ↦
        t ^ 4 * ∑ f ∈ atS A (far e), ∑ g ∈ atS (A.erase f) (far e),
          ∑ g' ∈ atS ((A.erase f).erase g) e.1,
            ∑ f' ∈ atS (((A.erase f).erase g).erase g') e.1,
              legs t e V ((((A.erase f).erase g).erase g').erase f') f g g' f' :=
      continuous_const.mul cS
    have cR : Continuous fun V : Link3D M → SU2Group ↦
        4 / 9 * (t ^ 4 * ∑ f ∈ atS A (far e), ∑ g ∈ atS (A.erase f) (far e),
          ∑ g' ∈ atS ((A.erase f).erase g) e.1,
            ∑ f' ∈ atS (((A.erase f).erase g).erase g') e.1,
              legs t e V ((((A.erase f).erase g).erase g').erase f') f g g' f') :=
      continuous_const.mul cT
    have hmono := wmean_mono hw hw0 hΦc hΦ0 (continuous_oneTerm t e A) cR fun V ↦
      oneTerm_le hloop ht e V A (fun i hi ↦ hpar i (hAT hi))
        (fun f hf f' hf' ↦ htri f (atS_subset hAT hf) f' (atS_subset hAT hf'))
    rw [wmean_const_mul, wmean_const_mul,
      wmean_four_sums hw hΦc (atS A (far e)) (fun f ↦ atS (A.erase f) (far e))
        (fun f g ↦ atS ((A.erase f).erase g) e.1)
        (fun f g g' ↦ atS (((A.erase f).erase g).erase g') e.1)
        (fun f g g' f' V ↦ legs t e V ((((A.erase f).erase g).erase g').erase f') f g g' f')
        (fun f g g' f' ↦ continuous_legs t e _ f g g' f')] at hmono
    exact hmono
  -- the sum over the subsets, with the four links taken out
  have h2 : ∑ A ∈ T.powerset, wmean w (fun _ ↦ 1) (fun V ↦ oneTerm t e V A) ≤
      4 / 9 * (t ^ 4 * ∑ f ∈ atS T (far e), ∑ g ∈ atS (T.erase f) (far e),
        ∑ g' ∈ atS ((T.erase f).erase g) e.1,
          ∑ f' ∈ atS (((T.erase f).erase g).erase g') e.1,
            ∑ B ∈ ((((T.erase f).erase g).erase g').erase f').powerset,
              wmean w (fun _ ↦ 1) (fun V ↦ legs t e V B f g g' f')) := by
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      sum_powerset_four T (far e) e.1
        (fun B f g g' f' ↦ wmean w (fun _ ↦ 1) (fun V ↦ legs t e V B f g g' f'))]
  refine h2.trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht 4))
    (by norm_num)
  refine Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun g hg ↦
    Finset.sum_le_sum fun g' hg' ↦ Finset.sum_le_sum fun f' hf' ↦ ?_
  have hgc : g ∈ atS T (far e) := mem_atS_of_erase hg
  have hg'a : g' ∈ atS T e.1 := mem_atS_of_erase (mem_atS_of_erase hg')
  have hsub : (((T.erase f).erase g).erase g').erase f' ⊆ T := fun x hx ↦
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hx)))
  have hp₂ : ∀ x ∈ (thru e g g').map Prod.fst,
      x ∉ (((T.erase f).erase g).erase g').erase f' := by
    intro x hx
    rw [map_fst_thru] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase h))).1 rfl
    · exact fun h ↦ heT (hsub h)
    · exact fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hdisj : ∀ x ∈ (thru e f f').map Prod.fst,
      x ∉ (((T.erase f).erase g).erase g').erase f' := by
    intro x hx
    rw [map_fst_thru] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))).1 rfl
    · exact fun h ↦ heT (hsub h)
    · exact fun h ↦ (Finset.mem_erase.mp h).1 rfl
  exact sum_T2L_le hloop ht hw hw0 m (m1 ((thru e g g').map Prod.fst).toFinset) hm0
    (hm10 _) hm (htri g hgc g' hg'a) (thru e g g') (hm1 _) (oth (far e) f)
    ((((T.erase f).erase g).erase g').erase f') hp₂ E
    (fun U' hU' ↦ hE U' (hU'.trans hsub)) _ _ rfl (Finset.Subset.refl _) (oth e.1 f')
    (thru e f f') hdisj

/-- **The layer with the spin one at one link, against the weight of the slice.** -/
theorem wmean_oneLayer_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (m : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p) (hm : ∀ p, MomentCeiling w p (m p))
    (m1 : Finset (Link3D M) → List (Step M) → ℝ) (hm10 : ∀ D p, 0 ≤ m1 D p)
    (hm1 : ∀ D p, MomentCeilingOff w p D (m1 D p))
    (e : Link3D M) (T : Finset (Link3D M)) (heT : e ∉ T)
    (hpar : ∀ i ∈ T, (i.1 = far e ∨ far i = far e) → ¬(i.1 = e.1 ∨ far i = e.1))
    (htri : ∀ f ∈ atS T (far e), ∀ f' ∈ atS T e.1, oth (far e) f ≠ oth e.1 f')
    (E : ℝ)
    (hE : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    wmean w (fun _ ↦ 1) (fun V ↦ oneLayer t e T V) ≤
      4 / 9 * (t ^ 4 * ∑ f ∈ atS T (far e), ∑ g ∈ atS (T.erase f) (far e),
        ∑ g' ∈ atS ((T.erase f).erase g) e.1,
          ∑ f' ∈ atS (((T.erase f).erase g).erase g') e.1,
            L2 t m (m1 ((thru e g g').map Prod.fst).toFinset) (oth (far e) g) (oth e.1 g')
              (thru e g g') (oth (far e) f) ((((T.erase f).erase g).erase g').erase f')
              (oth e.1 f') (thru e f f') * (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1))) := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have e1 : (fun V : Link3D M → SU2Group ↦ oneLayer t e T V) =
      fun V ↦ ∑ A ∈ T.powerset, oneTerm t e V A := funext fun V ↦ oneLayer_eq_sum t e T V
  rw [e1, wmean_sum hw hΦc T.powerset (fun A V ↦ oneTerm t e V A)
    (fun A ↦ continuous_oneTerm t e A)]
  exact sum_oneTerm_le hloop ht hw hw0 m hm0 hm m1 hm10 hm1 e T heT hpar htri E hE

end

end Aperanton.SpinOneAtOneLinkOfTheLayer4D
