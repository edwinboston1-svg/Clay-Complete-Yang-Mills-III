/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BondOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceOneSiteAtATime4D
import Aperanton.BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D
import Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

/-!
# The spin one half part of the trace of one step of the layer of SU(2) under the law of the
slice

Namespace `Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D`.

On a slice with no link from a site to itself, with `t ≥ 0` and a weight of the planes that is
continuous and not negative:

    halfLayer t V = ∫ dτ ∏_e (1 + 2 t χ (τ_s V_e τ_s'⁻¹ V_e⁻¹)),

the product over all links `e = (s → s')` and the integral over the gauge members of the sites.
It is the layer on the diagonal with the weight of every plaquette cut to its parts of the
spins zero and one half.

* `MomentCeiling w p m`: `m` is a ceiling of the second moment of the character along the walk
  `p`: `∫ χ (walkVal p V) ^ 2 Ψ spatW ≤ m ∫ Ψ spatW` for every continuous `Ψ ≥ 0` free of the
  links of `p`.
* `Lc t m a U c p`: the weight of the closed trails that continue the walk `p` (from the site
  `a` to the site `c`) through the links of `U`: `t` for every step, and the ceiling `m` of the
  closed trail at the step that closes it. `Lc_eq`, `Lc_nonneg`.
* `xL t m ℓ`: for a list `ℓ` of links, the sum over its members `e` of `Lc` from `e` through
  the later members: every closed trail in the list once, at its first link in the list.
* `sum_Pt_le`: for a list of different links and a continuous `Φ ≥ 0` free of them,
  `∑_{A in the list} ∫ Pt t V A Φ spatW ≤ exp (xL t m ℓ) ∫ Φ spatW`.
* `halfLayer_le`: THE STATEMENT. For a list `ℓ` that holds every link once,
  `∫ halfLayer t V · spatW ≤ exp (xL t m ℓ) ∫ spatW`.

The proof follows one bond at a time (`Tt_open`, `Tt_closed` of the module of the bond): every
factor `rr` is at most one and every term is not negative, so the integral of a set of links
with a bond is at most `t` times the sum over the next links, plus, where the bond closes,
`t χ (W)²` times the integral of the set. The mean of `χ (W)²` against the rest is paid by the
ceiling of the closed trail.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol

/-! ## Section 1. The member of the group along a walk that grows by one step -/

/-- The direction of a step along a link from a site: along the link from its base, against
it from its far end. -/
def stepB {M : Fin 3 → ℕ} (c : Site3D M) (f : Link3D M) : Bool :=
  if f.1 = c then false else true

theorem dirVal_stepB {M : Fin 3 → ℕ} (V : Link3D M → SU2Group) (c : Site3D M)
    (f : Link3D M) : dirVal (stepB c f) (V f) = holL V c f := by
  unfold stepB BondThroughTheGaugeMembersOfTheSlice4D.hol
  by_cases h : f.1 = c
  · simp [h, dirVal]
  · simp [h, dirVal]

theorem walkVal_snoc {M : Fin 3 → ℕ} (p : List (Link3D M × Bool)) (x : Link3D M × Bool)
    (V : Link3D M → SU2Group) : walkVal (p ++ [x]) V = walkVal p V * dirVal x.2 (V x.1) := by
  unfold walkVal
  rw [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]

theorem walkVal_step {M : Fin 3 → ℕ} (p : List (Link3D M × Bool)) (c : Site3D M)
    (f : Link3D M) (V : Link3D M → SU2Group) :
    walkVal (p ++ [(f, stepB c f)]) V = walkVal p V * holL V c f := by
  rw [walkVal_snoc, dirVal_stepB]

theorem walkVal_single {M : Fin 3 → ℕ} (e : Link3D M) (V : Link3D M → SU2Group) :
    walkVal [(e, false)] V = V e := by
  unfold walkVal
  simp [dirVal]

theorem walkVal_update_off {M : Fin 3 → ℕ} (p : List (Link3D M × Bool)) {e : Link3D M}
    (he : e ∉ p.map Prod.fst) (V : Link3D M → SU2Group) (y : SU2Group) :
    walkVal p (Function.update V e y) = walkVal p V := by
  unfold walkVal
  congr 1
  refine List.map_congr_left fun x hx ↦ ?_
  have hne : x.1 ≠ e := by
    intro h
    apply he
    rw [← h]
    exact List.mem_map_of_mem hx
  rw [Function.update_of_ne hne]

/-! ## Section 2. The two integrals as functions of the field -/

theorem linkF_update_field {M : Fin 3 → ℕ} (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) {e e' : Link3D M} (h : e' ≠ e) (y : SU2Group) :
    linkF (Function.update V e y) τ e' = linkF V τ e' := by
  unfold linkF
  rw [Function.update_of_ne h]

theorem prodLink_update_field {M : Fin 3 → ℕ} (t : ℝ) (V : Link3D M → SU2Group)
    {A : Finset (Link3D M)} {e : Link3D M} (he : e ∉ A) (y : SU2Group)
    (τ : Site3D M → SU2Group) :
    prodLink t (Function.update V e y) A τ = prodLink t V A τ := by
  unfold prodLink
  refine Finset.prod_congr rfl fun e' he' ↦ ?_
  have hne : e' ≠ e := by
    intro h
    apply he
    rw [← h]
    exact he'
  rw [linkF_update_field V τ hne y]

theorem Pt_update_field {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (V : Link3D M → SU2Group) {A : Finset (Link3D M)} {e : Link3D M} (he : e ∉ A)
    (y : SU2Group) : Pt t (Function.update V e y) A = Pt t V A := by
  unfold Pt
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact prodLink_update_field t V he y τ

theorem Tt_update_field {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (V : Link3D M → SU2Group) {A : Finset (Link3D M)} {e : Link3D M} (he : e ∉ A)
    (y : SU2Group) (a c : Site3D M) (W : SU2Group) :
    Tt t (Function.update V e y) A a c W = Tt t V A a c W := by
  unfold Tt
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change 2 * t * bondF τ a c W * prodLink t (Function.update V e y) A τ =
    2 * t * bondF τ a c W * prodLink t V A τ
  rw [prodLink_update_field t V he y τ]

theorem continuous_linkF_joint {M : Fin 3 → ℕ} (e : Link3D M) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦ linkF q.1 q.2 e := by
  unfold linkF bondF
  exact (continuous_charPlaq SU2Group su2FundRep).comp
    (((((continuous_apply e.1).comp continuous_snd).mul
      ((continuous_apply e).comp continuous_fst)).mul
      ((continuous_apply (far e)).comp continuous_snd).inv).mul
      ((continuous_apply e).comp continuous_fst).inv)

theorem continuous_prodLink_joint {M : Fin 3 → ℕ} (t : ℝ) (A : Finset (Link3D M)) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      prodLink t q.1 A q.2 := by
  unfold prodLink
  exact continuous_finsetProd A fun e _ ↦ continuous_const.mul (continuous_linkF_joint e)

theorem continuous_Pt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (A : Finset (Link3D M)) :
    Continuous fun V : Link3D M → SU2Group ↦ Pt t V A := by
  unfold Pt
  exact continuous_integral_compact (siteHaar3D SU2Group M) (fun V τ ↦ prodLink t V A τ)
    (continuous_prodLink_joint t A)

theorem continuous_Tt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (A : Finset (Link3D M))
    (a c : Site3D M) {Wf : (Link3D M → SU2Group) → SU2Group} (hW : Continuous Wf) :
    Continuous fun V : Link3D M → SU2Group ↦ Tt t V A a c (Wf V) := by
  have hb : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      bondF q.2 a c (Wf q.1) := by
    unfold bondF
    exact (continuous_charPlaq SU2Group su2FundRep).comp
      (((((continuous_apply a).comp continuous_snd).mul (hW.comp continuous_fst)).mul
        ((continuous_apply c).comp continuous_snd).inv).mul (hW.comp continuous_fst).inv)
  unfold Tt
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ 2 * t * bondF τ a c (Wf V) * prodLink t V A τ)
    ((continuous_const.mul hb).mul (continuous_prodLink_joint t A))

/-! ## Section 3. The bound of a bond by its next steps -/

theorem ends_mono {M : Fin 3 → ℕ} {A U : Finset (Link3D M)} (h : A ⊆ U) (a c s : Site3D M) :
    ends A a c s ≤ ends U a c s := by
  unfold ends atS
  have h1 := Finset.card_le_card
    (Finset.filter_subset_filter (fun f : Link3D M ↦ f.1 = s ∨ far f = s) h)
  omega

/-- The integral of a set of links with a bond is at most `t` times the sum over the next
links, plus `t χ (W)²` times the integral of the set where the bond closes. -/
theorem Tt_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hloop : ∀ e : Link3D M, far e ≠ e.1)
    {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (a c : Site3D M) (W : SU2Group) (hinv : ∀ s, ends A a c s ≤ 6) :
    Tt t V A a c W ≤ t * ((if c = a then χ W ^ 2 * Pt t V A else 0) +
      ∑ f ∈ atS A c, Tt t V (A.erase f) a (oth c f) (W * holL V c f)) := by
  have hP : 0 ≤ Pt t V A := (Pt_Tt_nonneg hloop ht V A.card A rfl).1
  have hsum : ∀ f ∈ atS A c, 0 ≤ Tt t V (A.erase f) a (oth c f) (W * holL V c f) :=
    fun f hf ↦ (Pt_Tt_nonneg hloop ht V (A.erase f).card (A.erase f) rfl).2 _ _ _
      (ends_step hf hinv)
  have hc6 := hinv c
  unfold ends at hc6
  by_cases hca : c = a
  · subst hca
    have hk : (atS A c).card ≤ 4 := by
      simp only [ite_true] at hc6
      omega
    rw [Tt_closed hloop t V A c W hk]
    simp only [↓reduceIte]
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg ht (add_nonneg (mul_nonneg (sq_nonneg _) hP)
      (Finset.sum_nonneg hsum))) (rr_le_one _)
  · have hk : (atS A c).card ≤ 5 := by
      simp only [ite_true] at hc6
      omega
    rw [Tt_open hloop t V A hca W hk]
    simp only [hca, ↓reduceIte, zero_add]
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg ht (Finset.sum_nonneg hsum)) (rr_le_one _)

/-! ## Section 4. A double sum over the subsets of a set -/

/-- The sum over the subsets `A` of `U` and the members `f` of `A` with a property, of a
function of `A` less `f` and of `f`, as a sum over the members of `U` with the property and the
subsets of `U` less the member. -/
theorem sum_powerset_filter_erase {ι : Type*} [DecidableEq ι] (U : Finset ι) (q : ι → Prop)
    [DecidablePred q] (G : Finset ι → ι → ℝ) :
    ∑ A ∈ U.powerset, ∑ f ∈ A.filter q, G (A.erase f) f =
      ∑ f ∈ U.filter q, ∑ B ∈ (U.erase f).powerset, G B f := by
  have ha : ∀ A ∈ U.powerset, ∑ f ∈ A.filter q, G (A.erase f) f =
      ∑ f ∈ U.filter q, (if f ∈ A then G (A.erase f) f else 0) := by
    intro A hA
    have hsub : A ⊆ U := Finset.mem_powerset.mp hA
    have e : A.filter q = (U.filter q).filter (fun f ↦ f ∈ A) := by
      ext f
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hsub h1, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩
        exact ⟨h1, h2⟩
    rw [e, Finset.sum_filter]
  rw [Finset.sum_congr rfl ha, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hfU : f ∈ U := (Finset.mem_filter.mp hf).1
  have hnot : f ∉ U.erase f := Finset.notMem_erase f U
  have e1 : ∑ A ∈ U.powerset, (if f ∈ A then G (A.erase f) f else 0) =
      ∑ A ∈ (insert f (U.erase f)).powerset, (if f ∈ A then G (A.erase f) f else 0) := by
    rw [Finset.insert_erase hfU]
  rw [e1, Finset.sum_powerset_insert hnot]
  have z : ∑ A ∈ (U.erase f).powerset, (if f ∈ A then G (A.erase f) f else 0) = 0 := by
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    have hfA : f ∉ A := fun h ↦ hnot (Finset.mem_powerset.mp hA h)
    simp [hfA]
  rw [z, zero_add]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hfB : f ∉ B := fun h ↦ hnot (Finset.mem_powerset.mp hB h)
  simp [Finset.erase_insert hfB]

/-! ## Section 5. The weight of the closed trails that continue a walk -/

theorem mem_of_mem_atS {M : Fin 3 → ℕ} {U : Finset (Link3D M)} {c : Site3D M}
    {f : Link3D M} (h : f ∈ atS U c) : f ∈ U :=
  (Finset.mem_filter.mp h).1

/-- The weight of the closed trails that continue a walk from `a` to `c` through the links of
`U`: `t` for every step, and the number `m` of the closed trail at the step that closes it. -/
def Lc {M : Fin 3 → ℕ} (t : ℝ) (m : List (Link3D M × Bool) → ℝ) (a : Site3D M)
    (U : Finset (Link3D M)) (c : Site3D M) (p : List (Link3D M × Bool)) : ℝ :=
  t * ((if c = a then m p else 0) +
    ∑ f ∈ (atS U c).attach,
      Lc t m a (U.erase f.1) (oth c f.1) (p ++ [(f.1, stepB c f.1)]))
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (mem_of_mem_atS f.2)

theorem Lc_eq {M : Fin 3 → ℕ} (t : ℝ) (m : List (Link3D M × Bool) → ℝ) (a : Site3D M)
    (U : Finset (Link3D M)) (c : Site3D M) (p : List (Link3D M × Bool)) :
    Lc t m a U c p = t * ((if c = a then m p else 0) +
      ∑ f ∈ atS U c, Lc t m a (U.erase f) (oth c f) (p ++ [(f, stepB c f)])) := by
  rw [Lc, Finset.sum_attach (atS U c)
    (fun f ↦ Lc t m a (U.erase f) (oth c f) (p ++ [(f, stepB c f)]))]

theorem Lc_nonneg {M : Fin 3 → ℕ} {t : ℝ} (ht : 0 ≤ t) {m : List (Link3D M × Bool) → ℝ}
    (hm0 : ∀ p, 0 ≤ m p) (a : Site3D M) :
    ∀ n : ℕ, ∀ U : Finset (Link3D M), U.card = n → ∀ (c : Site3D M)
      (p : List (Link3D M × Bool)), 0 ≤ Lc t m a U c p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU c p
    rw [Lc_eq]
    refine mul_nonneg ht (add_nonneg ?_ (Finset.sum_nonneg fun f hf ↦ ?_))
    · split_ifs
      · exact hm0 p
      · exact le_rfl
    · have hc : (U.erase f).card < n := by
        rw [← hU]
        exact Finset.card_erase_lt_of_mem (mem_of_mem_atS hf)
      exact ih _ hc (U.erase f) rfl _ _

/-! ## Section 6. Integrals against a function and the weight of the slice -/

/-- The integral of a function times `Φ` times the weight of the slice. -/
def wmean {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (Φ F : (Link3D M → SU2Group) → ℝ) : ℝ :=
  ∫ V, F V * Φ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M)

theorem integrable_of_continuous_slice {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {F : (Link3D M → SU2Group) → ℝ} (hF : Continuous F) :
    Integrable F (sliceHaar3D SU2Group M) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem wmean_integrable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) {Φ F : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (hF : Continuous F) :
    Integrable (fun V : Link3D M → SU2Group ↦ F V * Φ V * spatW SU2Group w V)
      (sliceHaar3D SU2Group M) :=
  integrable_of_continuous_slice ((hF.mul hΦ).mul (continuous_spatW SU2Group hw))

theorem wmean_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ F G : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (hF : Continuous F) (hG : Continuous G) (h : ∀ V, F V ≤ G V) :
    wmean w Φ F ≤ wmean w Φ G :=
  integral_mono (wmean_integrable hw hΦ hF) (wmean_integrable hw hΦ hG) fun V ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h V) (hΦ0 V))
      (spatW_nonneg SU2Group hw0 V)

theorem wmean_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw0 : ∀ q g, 0 ≤ w q g) {Φ F : (Link3D M → SU2Group) → ℝ} (hΦ0 : ∀ V, 0 ≤ Φ V)
    (hF0 : ∀ V, 0 ≤ F V) : 0 ≤ wmean w Φ F :=
  integral_nonneg fun V ↦ mul_nonneg (mul_nonneg (hF0 V) (hΦ0 V)) (spatW_nonneg SU2Group hw0 V)

theorem wmean_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) {Φ F G : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (hF : Continuous F) (hG : Continuous G) :
    wmean w Φ (fun V ↦ F V + G V) = wmean w Φ F + wmean w Φ G := by
  unfold wmean
  rw [← integral_add (wmean_integrable hw hΦ hF) (wmean_integrable hw hΦ hG)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change (F V + G V) * Φ V * spatW SU2Group w V =
    F V * Φ V * spatW SU2Group w V + G V * Φ V * spatW SU2Group w V
  ring

theorem wmean_const_mul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (Φ F : (Link3D M → SU2Group) → ℝ) (k : ℝ) :
    wmean w Φ (fun V ↦ k * F V) = k * wmean w Φ F := by
  unfold wmean
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change k * F V * Φ V * spatW SU2Group w V = k * (F V * Φ V * spatW SU2Group w V)
  ring

theorem wmean_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ)
    {ι : Type*} (s : Finset ι) (F : ι → (Link3D M → SU2Group) → ℝ)
    (hF : ∀ i, Continuous (F i)) :
    wmean w Φ (fun V ↦ ∑ i ∈ s, F i V) = ∑ i ∈ s, wmean w Φ (F i) := by
  unfold wmean
  rw [← integral_finsetSum s fun i _ ↦ wmean_integrable hw hΦ (hF i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change (∑ i ∈ s, F i V) * Φ V * spatW SU2Group w V =
    ∑ i ∈ s, F i V * Φ V * spatW SU2Group w V
  rw [Finset.sum_mul, Finset.sum_mul]

theorem wmean_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (Φ : (Link3D M → SU2Group) → ℝ) : wmean w Φ (fun _ ↦ 0) = 0 := by
  unfold wmean
  simp

/-! ## Section 7. The ceiling of the second moment of a walk, and the sum over the sets with a
bond -/

/-- `m` is a ceiling of the second moment of the character along the walk `p`, against every
continuous function that is not negative and is free of the links of `p`. -/
def MomentCeiling {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (p : List (Link3D M × Bool)) (m : ℝ) : Prop :=
  ∀ Ψ : (Link3D M → SU2Group) → ℝ, Continuous Ψ → (∀ V, 0 ≤ Ψ V) →
    (∀ e ∈ p.map Prod.fst, ∀ (V : Link3D M → SU2Group) (y : SU2Group),
      Ψ (Function.update V e y) = Ψ V) →
    ∫ V, χ (walkVal p V) ^ 2 * Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) ≤
      m * ∫ V, Ψ V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M)

/-- The sum over the subsets of `U'` of the integrals with a bond along the walk `p`, against
`Φ` and the weight of the slice, is at most the weight of the closed trails that continue `p`
times a bound `E` of the sums of the integrals of the subsets with no bond. -/
theorem sum_bond_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (m : List (Link3D M × Bool) → ℝ) (hm0 : ∀ p, 0 ≤ m p)
    (hm : ∀ p : List (Link3D M × Bool), (p.map Prod.fst).Nodup → MomentCeiling w p (m p))
    (a : Site3D M) (T : Finset (Link3D M)) (E : ℝ)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (hE : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ Pt t V A) ≤ E * wmean w Φ (fun _ ↦ 1)) :
    ∀ n : ℕ, ∀ U' : Finset (Link3D M), U'.card = n → U' ⊆ T →
      ∀ (c : Site3D M) (p : List (Link3D M × Bool)),
      (∀ s, ends U' a c s ≤ 6) → (p.map Prod.fst).Nodup →
      (∀ e ∈ p.map Prod.fst, e ∉ U') →
      (∀ e ∈ U', ∀ (V : Link3D M → SU2Group) (y : SU2Group),
        Φ (Function.update V e y) = Φ V) →
      (∀ e ∈ p.map Prod.fst, ∀ (V : Link3D M → SU2Group) (y : SU2Group),
        Φ (Function.update V e y) = Φ V) →
      ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ Tt t V A a c (walkVal p V)) ≤
        Lc t m a U' c p * (E * wmean w Φ (fun _ ↦ 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U' hcard hU'T c p hinv hnd hdisj hΦU hΦp
    -- the continuity of the functions of the field
    have cW : Continuous fun V : Link3D M → SU2Group ↦ walkVal p V := continuous_walkVal p
    have cχ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 :=
      ((continuous_charPlaq SU2Group su2FundRep).comp cW).pow 2
    have cNext : ∀ (B : Finset (Link3D M)) (f : Link3D M),
        Continuous fun V : Link3D M → SU2Group ↦
          Tt t V B a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V) :=
      fun B f ↦ continuous_Tt t B a (oth c f) (continuous_walkVal _)
    -- one subset: the bond by its next steps
    have h1 : ∀ A ∈ U'.powerset, wmean w Φ (fun V ↦ Tt t V A a c (walkVal p V)) ≤
        t * ((if c = a then wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * Pt t V A) else 0) +
          ∑ f ∈ atS A c, wmean w Φ (fun V ↦
            Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V))) := by
      intro A hA
      have hAU : A ⊆ U' := Finset.mem_powerset.mp hA
      have hinvA : ∀ s, ends A a c s ≤ 6 := fun s ↦ (ends_mono hAU a c s).trans (hinv s)
      have cP : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 * Pt t V A :=
        cχ.mul (continuous_Pt t A)
      have cS : Continuous fun V : Link3D M → SU2Group ↦ ∑ f ∈ atS A c,
          Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V) :=
        continuous_finsetSum _ fun f _ ↦ cNext (A.erase f) f
      have hpt : ∀ V : Link3D M → SU2Group, Tt t V A a c (walkVal p V) ≤
          t * ((if c = a then χ (walkVal p V) ^ 2 * Pt t V A else 0) +
            ∑ f ∈ atS A c,
              Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V)) := by
        intro V
        have h := Tt_le hloop ht V A a c (walkVal p V) hinvA
        have e : ∑ f ∈ atS A c, Tt t V (A.erase f) a (oth c f) (walkVal p V * holL V c f) =
            ∑ f ∈ atS A c,
              Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V) :=
          Finset.sum_congr rfl fun f _ ↦ by rw [walkVal_step]
        rw [e] at h
        exact h
      by_cases hca : c = a
      · have cR : Continuous fun V : Link3D M → SU2Group ↦
            t * (χ (walkVal p V) ^ 2 * Pt t V A + ∑ f ∈ atS A c,
              Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V)) :=
          continuous_const.mul (cP.add cS)
        have hmono := wmean_mono hw hw0 hΦc hΦ0
          (continuous_Tt t A a c cW) cR fun V ↦ by
            have h := hpt V
            simp only [eq_true hca, ↓reduceIte] at h
            exact h
        rw [wmean_const_mul, wmean_add hw hΦc cP cS,
          wmean_sum hw hΦc _ _ fun f ↦ cNext (A.erase f) f] at hmono
        simp only [eq_true hca, ↓reduceIte]
        exact hmono
      · have cR : Continuous fun V : Link3D M → SU2Group ↦
            t * ∑ f ∈ atS A c,
              Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V) :=
          continuous_const.mul cS
        have hmono := wmean_mono hw hw0 hΦc hΦ0
          (continuous_Tt t A a c cW) cR fun V ↦ by
            have h := hpt V
            simp only [hca, ↓reduceIte, zero_add] at h
            exact h
        rw [wmean_const_mul, wmean_sum hw hΦc _ _ fun f ↦ cNext (A.erase f) f] at hmono
        simp only [hca, ↓reduceIte, zero_add]
        exact hmono
    -- the closing term: the ceiling of the second moment, then the bound `E`
    have h2 : ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * Pt t V A) ≤
        m p * (E * wmean w Φ (fun _ ↦ 1)) := by
      have h2a : ∀ A ∈ U'.powerset, wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * Pt t V A) ≤
          m p * wmean w Φ (fun V ↦ Pt t V A) := by
        intro A hA
        have hAU : A ⊆ U' := Finset.mem_powerset.mp hA
        have hΨc : Continuous fun V : Link3D M → SU2Group ↦ Pt t V A * Φ V :=
          (continuous_Pt t A).mul hΦc
        have hΨ0 : ∀ V : Link3D M → SU2Group, 0 ≤ Pt t V A * Φ V := fun V ↦
          mul_nonneg (Pt_Tt_nonneg hloop ht V A.card A rfl).1 (hΦ0 V)
        have hΨf : ∀ e ∈ p.map Prod.fst, ∀ (V : Link3D M → SU2Group) (y : SU2Group),
            Pt t (Function.update V e y) A * Φ (Function.update V e y) = Pt t V A * Φ V := by
          intro e he V y
          have heA : e ∉ A := fun h ↦ hdisj e he (hAU h)
          rw [Pt_update_field t V heA y, hΦp e he V y]
        have h := hm p hnd (fun V ↦ Pt t V A * Φ V) hΨc hΨ0 hΨf
        have eL : wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * Pt t V A) =
            ∫ V, χ (walkVal p V) ^ 2 * (Pt t V A * Φ V) * spatW SU2Group w V
              ∂(sliceHaar3D SU2Group M) := by
          unfold wmean
          refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
          change χ (walkVal p V) ^ 2 * Pt t V A * Φ V * spatW SU2Group w V =
            χ (walkVal p V) ^ 2 * (Pt t V A * Φ V) * spatW SU2Group w V
          ring
        rw [eL]
        exact h
      calc ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * Pt t V A)
          ≤ ∑ A ∈ U'.powerset, m p * wmean w Φ (fun V ↦ Pt t V A) := Finset.sum_le_sum h2a
        _ = m p * ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ Pt t V A) := by
            rw [Finset.mul_sum]
        _ ≤ m p * (E * wmean w Φ (fun _ ↦ 1)) :=
            mul_le_mul_of_nonneg_left (hE U' hU'T) (hm0 p)
    -- the next steps: the double sum, then the induction
    have h3 : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w Φ (fun V ↦
        Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V)) ≤
        ∑ f ∈ atS U' c, Lc t m a (U'.erase f) (oth c f) (p ++ [(f, stepB c f)]) *
          (E * wmean w Φ (fun _ ↦ 1)) := by
      have hre := sum_powerset_filter_erase U' (fun f : Link3D M ↦ f.1 = c ∨ far f = c)
        (fun B f ↦ wmean w Φ (fun V ↦
          Tt t V B a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V)))
      have hre' : ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w Φ (fun V ↦
          Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V)) =
          ∑ f ∈ atS U' c, ∑ B ∈ (U'.erase f).powerset, wmean w Φ (fun V ↦
            Tt t V B a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V)) := hre
      rw [hre']
      refine Finset.sum_le_sum fun f hf ↦ ?_
      have hfU : f ∈ U' := mem_of_mem_atS hf
      have hc : (U'.erase f).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hfU
      have hfp : f ∉ p.map Prod.fst := fun h ↦ hdisj f h hfU
      have hmap : (p ++ [(f, stepB c f)]).map Prod.fst = p.map Prod.fst ++ [f] := by
        rw [List.map_append]
        rfl
      refine ih _ hc (U'.erase f) rfl ((Finset.erase_subset f U').trans hU'T) (oth c f)
        (p ++ [(f, stepB c f)]) (ends_step hf hinv) ?_ ?_ ?_ ?_
      · rw [hmap]
        refine List.Nodup.append hnd (List.nodup_singleton f) ?_
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        exact hfp (hx' ▸ hx)
      · intro e he
        rw [hmap, List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact fun h ↦ hdisj e he (Finset.mem_of_mem_erase h)
        · rw [he]
          exact Finset.notMem_erase f U'
      · exact fun e he ↦ hΦU e (Finset.mem_of_mem_erase he)
      · intro e he
        rw [hmap, List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact hΦp e he
        · rw [he]
          exact hΦU f hfU
    -- the assembly
    have hI0 : 0 ≤ wmean w Φ (fun _ ↦ (1 : ℝ)) :=
      wmean_nonneg hw0 hΦ0 fun _ ↦ zero_le_one
    calc ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ Tt t V A a c (walkVal p V))
        ≤ ∑ A ∈ U'.powerset,
          t * ((if c = a then wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * Pt t V A) else 0) +
            ∑ f ∈ atS A c, wmean w Φ (fun V ↦
              Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V))) :=
          Finset.sum_le_sum h1
      _ = t * ((if c = a then
              ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * Pt t V A) else 0) +
            ∑ A ∈ U'.powerset, ∑ f ∈ atS A c, wmean w Φ (fun V ↦
              Tt t V (A.erase f) a (oth c f) (walkVal (p ++ [(f, stepB c f)]) V))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 2
          by_cases hca : c = a
          · simp only [eq_true hca, ↓reduceIte]
          · simp only [hca, ↓reduceIte, Finset.sum_const_zero]
      _ ≤ t * ((if c = a then m p * (E * wmean w Φ (fun _ ↦ 1)) else 0) +
            ∑ f ∈ atS U' c, Lc t m a (U'.erase f) (oth c f) (p ++ [(f, stepB c f)]) *
              (E * wmean w Φ (fun _ ↦ 1))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ h3) ht
          by_cases hca : c = a
          · simp only [eq_true hca, ↓reduceIte]
            exact h2
          · simp only [hca, ↓reduceIte]
            exact le_rfl
      _ = Lc t m a U' c p * (E * wmean w Φ (fun _ ↦ 1)) := by
          rw [Lc_eq, ← Finset.sum_mul]
          by_cases hca : c = a
          · simp only [eq_true hca, ↓reduceIte]
            ring
          · simp only [hca, ↓reduceIte]
            ring

/-! ## Section 8. The sum over the sets of links, and the statement -/

/-- The exponent: for a list of links, the sum over its members `e` of the weight of the closed
trails that start along `e` and go through the later members. -/
def xL {M : Fin 3 → ℕ} (t : ℝ) (m : List (Link3D M × Bool) → ℝ) : List (Link3D M) → ℝ
  | [] => 0
  | e :: ℓ => Lc t m e.1 ℓ.toFinset (far e) [(e, false)] + xL t m ℓ

/-- **The sum over the sets of links.** For a list of different links and a continuous
function `Φ ≥ 0` free of them, the sum over the sets of links of the list of the integrals of
`Pt` against `Φ` and the weight of the slice is at most `exp (xL t m ℓ)` times the integral of
`Φ` against the weight of the slice. -/
theorem sum_Pt_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (m : List (Link3D M × Bool) → ℝ) (hm0 : ∀ p, 0 ≤ m p)
    (hm : ∀ p : List (Link3D M × Bool), (p.map Prod.fst).Nodup → MomentCeiling w p (m p)) :
    ∀ ℓ : List (Link3D M), ℓ.Nodup → ∀ Φ : (Link3D M → SU2Group) → ℝ, Continuous Φ →
      (∀ V, 0 ≤ Φ V) →
      (∀ e ∈ ℓ, ∀ (V : Link3D M → SU2Group) (y : SU2Group), Φ (Function.update V e y) = Φ V) →
      ∑ A ∈ ℓ.toFinset.powerset, wmean w Φ (fun V ↦ Pt t V A) ≤
        Real.exp (xL t m ℓ) * wmean w Φ (fun _ ↦ 1) := by
  intro ℓ
  induction ℓ with
  | nil =>
    intro _ Φ _ _ _
    have e : (fun V : Link3D M → SU2Group ↦ Pt t V (∅ : Finset (Link3D M))) =
        fun _ ↦ (1 : ℝ) := by
      funext V
      exact Pt_empty t V
    simp only [List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton, xL,
      Real.exp_zero, one_mul]
    rw [e]
  | cons e ℓ ih =>
    intro hnd Φ hΦc hΦ0 hΦf
    have hnd' : ℓ.Nodup := (List.nodup_cons.mp hnd).2
    have heℓ : e ∉ ℓ := (List.nodup_cons.mp hnd).1
    have heT : e ∉ ℓ.toFinset := fun h ↦ heℓ (List.mem_toFinset.mp h)
    have hΦℓ : ∀ e' ∈ ℓ, ∀ (V : Link3D M → SU2Group) (y : SU2Group),
        Φ (Function.update V e' y) = Φ V := fun e' he' ↦ hΦf e' (List.mem_cons_of_mem e he')
    have hI0 : 0 ≤ wmean w Φ (fun _ ↦ (1 : ℝ)) :=
      wmean_nonneg hw0 hΦ0 fun _ ↦ zero_le_one
    have hS := ih hnd' Φ hΦc hΦ0 hΦℓ
    -- the sums over the subsets of every subset of the later links
    have hE : ∀ U' : Finset (Link3D M), U' ⊆ ℓ.toFinset →
        ∑ A ∈ U'.powerset, wmean w Φ (fun V ↦ Pt t V A) ≤
          Real.exp (xL t m ℓ) * wmean w Φ (fun _ ↦ 1) := by
      intro U' hU'
      refine le_trans ?_ hS
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hU') ?_
      intro A _ _
      exact wmean_nonneg hw0 hΦ0 fun V ↦ (Pt_Tt_nonneg hloop ht V A.card A rfl).1
    -- the sets that hold `e`: a bond along `e`
    have hB := sum_bond_le hloop ht hw hw0 m hm0 hm e.1 ℓ.toFinset (Real.exp (xL t m ℓ))
      hΦc hΦ0 hE ℓ.toFinset.card ℓ.toFinset rfl (Finset.Subset.refl _) (far e) [(e, false)]
      (fun s ↦ by
        have h := ends_init hloop (Finset.mem_insert_self e ℓ.toFinset) s
        rw [Finset.erase_insert heT] at h
        exact h)
      (by simp)
      (fun e' he' ↦ by
        have : e' = e := by simpa using he'
        rw [this]
        exact heT)
      (fun e' he' ↦ hΦℓ e' (List.mem_toFinset.mp he'))
      (fun e' he' ↦ by
        have : e' = e := by simpa using he'
        rw [this]
        exact hΦf e (List.mem_cons_self))
    have hins : ∑ A ∈ ℓ.toFinset.powerset, wmean w Φ (fun V ↦ Pt t V (insert e A)) =
        ∑ A ∈ ℓ.toFinset.powerset,
          wmean w Φ (fun V ↦ Tt t V A e.1 (far e) (walkVal [(e, false)] V)) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have heA : e ∉ A := fun h ↦ heT (Finset.mem_powerset.mp hA h)
      congr 1
      funext V
      rw [Pt_eq_Tt t V (Finset.mem_insert_self e A), Finset.erase_insert heA, walkVal_single]
    rw [List.toFinset_cons, Finset.sum_powerset_insert heT, hins]
    have hx : xL t m (e :: ℓ) = Lc t m e.1 ℓ.toFinset (far e) [(e, false)] + xL t m ℓ := rfl
    have hL0 : 0 ≤ Lc t m e.1 ℓ.toFinset (far e) [(e, false)] :=
      Lc_nonneg ht hm0 e.1 _ _ rfl _ _
    have hexp : 1 + Lc t m e.1 ℓ.toFinset (far e) [(e, false)] ≤
        Real.exp (Lc t m e.1 ℓ.toFinset (far e) [(e, false)]) := by
      have := Real.add_one_le_exp (Lc t m e.1 ℓ.toFinset (far e) [(e, false)])
      linarith
    have hE0 : 0 ≤ Real.exp (xL t m ℓ) * wmean w Φ (fun _ ↦ (1 : ℝ)) :=
      mul_nonneg (Real.exp_pos _).le hI0
    calc ∑ A ∈ ℓ.toFinset.powerset, wmean w Φ (fun V ↦ Pt t V A) +
          ∑ A ∈ ℓ.toFinset.powerset,
            wmean w Φ (fun V ↦ Tt t V A e.1 (far e) (walkVal [(e, false)] V))
        ≤ Real.exp (xL t m ℓ) * wmean w Φ (fun _ ↦ 1) +
          Lc t m e.1 ℓ.toFinset (far e) [(e, false)] *
            (Real.exp (xL t m ℓ) * wmean w Φ (fun _ ↦ 1)) := add_le_add hS hB
      _ = (1 + Lc t m e.1 ℓ.toFinset (far e) [(e, false)]) *
            (Real.exp (xL t m ℓ) * wmean w Φ (fun _ ↦ 1)) := by ring
      _ ≤ Real.exp (Lc t m e.1 ℓ.toFinset (far e) [(e, false)]) *
            (Real.exp (xL t m ℓ) * wmean w Φ (fun _ ↦ 1)) :=
          mul_le_mul_of_nonneg_right hexp hE0
      _ = Real.exp (xL t m (e :: ℓ)) * wmean w Φ (fun _ ↦ 1) := by
          rw [hx, Real.exp_add]
          ring

/-- The layer on the diagonal with the weight of every plaquette cut to the spins zero and
one half: the integral over the gauge members of the product over the links of
`1 + 2 t` times the factor of the link. -/
def halfLayer {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group) : ℝ :=
  ∫ τ, ∏ e : Link3D M, (1 + 2 * t * linkF V τ e) ∂(siteHaar3D SU2Group M)

theorem halfLayer_eq_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (V : Link3D M → SU2Group) :
    halfLayer t V = ∑ A ∈ (Finset.univ : Finset (Link3D M)).powerset, Pt t V A := by
  unfold halfLayer Pt
  rw [← integral_finsetSum _ fun A _ ↦
    integrable_of_continuous_site (continuous_prodLink t V A)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change ∏ e : Link3D M, (1 + 2 * t * linkF V τ e) =
    ∑ A ∈ (Finset.univ : Finset (Link3D M)).powerset, prodLink t V A τ
  rw [Finset.prod_one_add]
  rfl

/-- **The spin one half part of the trace of one step under the law of the slice.** For a list
that holds every link of the slice once: the integral of `halfLayer` against the weight of the
slice is at most `exp (xL t m ℓ)` times the total of the weight of the slice. -/
theorem halfLayer_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (m : List (Link3D M × Bool) → ℝ) (hm0 : ∀ p, 0 ≤ m p)
    (hm : ∀ p : List (Link3D M × Bool), (p.map Prod.fst).Nodup → MomentCeiling w p (m p))
    (ℓ : List (Link3D M)) (hnd : ℓ.Nodup) (hall : ∀ e : Link3D M, e ∈ ℓ) :
    ∫ V, halfLayer t V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) ≤
      Real.exp (xL t m ℓ) * ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
  have hS := sum_Pt_le hloop ht hw hw0 m hm0 hm ℓ hnd (fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ rfl)
  have huniv : ℓ.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun e ↦ List.mem_toFinset.mpr (hall e)
  rw [huniv] at hS
  have e1 : ∑ A ∈ (Finset.univ : Finset (Link3D M)).powerset,
      wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) =
      ∫ V, halfLayer t V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
    rw [← wmean_sum hw continuous_const _ (fun A V ↦ Pt t V A) fun A ↦ continuous_Pt t A]
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (∑ A ∈ (Finset.univ : Finset (Link3D M)).powerset, Pt t V A) * 1 *
      spatW SU2Group w V = halfLayer t V * spatW SU2Group w V
    rw [halfLayer_eq_sum, mul_one]
  have e2 : wmean w (fun _ ↦ (1 : ℝ)) (fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) =
      ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (1 : ℝ) * 1 * spatW SU2Group w V = spatW SU2Group w V
    ring
  rw [e1, e2] at hS
  exact hS

end

end Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
