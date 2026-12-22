/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HaarIntegralOfAProductOfCharactersOnSU2WithAnOpenOrAClosedBondByItsFirstFactor4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
import Aperanton.LayerReflectionConfig4D

/-!
# A bond of SU(2) followed through the gauge members of the sites of the slice, one site at a
time

Namespace `Aperanton.BondThroughTheGaugeMembersOfTheSlice4D`.

`τ` is a gauge member at every site of the slice and `V` a field on its links. The factor of a
link `e = (s → s')` is `linkF V τ e = χ (τ s * V e * (τ s')⁻¹ * (V e)⁻¹)`: the character at the
plaquette of the layer over `e` when the two slices carry the same field. A bond is
`bondF τ a c W = χ (τ a * W * (τ c)⁻¹ * W⁻¹)`; a link is the bond of its two ends with `V e`.
With `t` a real number, a finite set `A` of links, and the integrals over `τ` under the Haar
measure at every site:

    Pt t V A = ∫ ∏_{e ∈ A} 2 t (linkF V τ e),
    Tt t V A a c W = ∫ 2 t (bondF τ a c W) ∏_{e ∈ A} 2 t (linkF V τ e).

* `Pt_empty`, `Pt_eq_Tt`: `Pt ∅ = 1`, and for `e₁ ∈ A`, `Pt A` is `Tt` of `A` less `e₁` with the
  bond of `e₁`.
* `Tt_open`: THE OPEN BOND. On a slice with no link from a site to itself, for `c ≠ a` and at
  most five links of `A` at `c`: `Tt A a c W` is `rr n · t` times the sum over the links `f` of
  `A` at `c` of `Tt (A less f) a (the other end of f) (W · the member along f)`, `n` the number
  of those links.
* `Tt_closed`: THE CLOSED BOND. For at most four links of `A` at `a`: `Tt A a a W` is
  `rr (n + 1) · t` times `χ W ^ 2 · Pt A` plus the same sum.
* `ends`, `ends_step`, `ends_init`, `card_atS_le`: the number of ends at a site (the links of
  `A` at it and the ends of the bond) is at most six at the start and does not rise.
* `Pt_Tt_nonneg`: for `t ≥ 0`, `Pt t V A ≥ 0`, and `Tt t V A a c W ≥ 0` when no site holds more
  than six ends.

The proofs integrate over the gauge member of the site `c` alone. Every factor at `c` is
`χ (x * X)` with `X` free of `x = τ c`, and the two site integrals are those of the module of
the Haar integral of a product of characters by its first factor.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.BondThroughTheGaugeMembersOfTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open Aperanton.LayerReflectionConfig4D (shiftSite3D_ne)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. Bonds, links, and the links at a site -/

/-- The far end of a link of the slice. -/
def far {M : Fin 3 → ℕ} (e : Link3D M) : Site3D M := shiftSite3D e.1 e.2

/-- On a slice of sides at least two no link joins a site to itself. -/
theorem far_ne_of_two_le {M : Fin 3 → ℕ} (hM : ∀ a, 2 ≤ M a) (e : Link3D M) : far e ≠ e.1 :=
  shiftSite3D_ne e.2 (hM e.2) e.1

/-- The bond of two gauge members with a member of the group between them. -/
def bondF {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) (a c : Site3D M) (W : SU2Group) : ℝ :=
  χ (τ a * W * (τ c)⁻¹ * W⁻¹)

/-- The factor of a link: the bond of its two ends with the field on it. -/
def linkF {M : Fin 3 → ℕ} (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group)
    (e : Link3D M) : ℝ :=
  bondF τ e.1 (far e) (V e)

/-- The other end of a link at a site. -/
def oth {M : Fin 3 → ℕ} (c : Site3D M) (f : Link3D M) : Site3D M :=
  if f.1 = c then far f else f.1

/-- The member of the group along a link, walked from a site. -/
def hol {M : Fin 3 → ℕ} (V : Link3D M → SU2Group) (c : Site3D M) (f : Link3D M) : SU2Group :=
  if f.1 = c then V f else (V f)⁻¹

/-- The links of a set at a site. -/
def atS {M : Fin 3 → ℕ} (A : Finset (Link3D M)) (c : Site3D M) : Finset (Link3D M) :=
  A.filter fun f ↦ f.1 = c ∨ far f = c

theorem oth_base {M : Fin 3 → ℕ} {c : Site3D M} {f : Link3D M} (h : f.1 = c) :
    oth c f = far f := by
  unfold oth
  simp [h]

theorem oth_far {M : Fin 3 → ℕ} {c : Site3D M} {f : Link3D M} (h : f.1 ≠ c) :
    oth c f = f.1 := by
  unfold oth
  simp [h]

theorem hol_base {M : Fin 3 → ℕ} (V : Link3D M → SU2Group) {c : Site3D M} {f : Link3D M}
    (h : f.1 = c) : hol V c f = V f := by
  unfold hol
  simp [h]

theorem hol_far {M : Fin 3 → ℕ} (V : Link3D M → SU2Group) {c : Site3D M} {f : Link3D M}
    (h : f.1 ≠ c) : hol V c f = (V f)⁻¹ := by
  unfold hol
  simp [h]

/-- The other end of a link at a site is not that site. -/
theorem oth_ne {M : Fin 3 → ℕ} (hloop : ∀ e : Link3D M, far e ≠ e.1) {c : Site3D M}
    {f : Link3D M} : oth c f ≠ c := by
  by_cases h1 : f.1 = c
  · rw [oth_base h1]
    exact fun h ↦ hloop f (h.trans h1.symm)
  · rw [oth_far h1]
    exact h1

/-- The other end of a link at a site is an end of the link. -/
theorem oth_end {M : Fin 3 → ℕ} (c : Site3D M) (f : Link3D M) :
    f.1 = oth c f ∨ far f = oth c f := by
  by_cases h1 : f.1 = c
  · rw [oth_base h1]
    exact Or.inr rfl
  · rw [oth_far h1]
    exact Or.inl rfl

theorem atS_erase {M : Fin 3 → ℕ} (A : Finset (Link3D M)) (c : Site3D M) (f : Link3D M) :
    atS (A.erase f) c = (atS A c).erase f := by
  unfold atS
  ext g
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

theorem filter_not_erase {M : Fin 3 → ℕ} (A : Finset (Link3D M)) (c : Site3D M)
    {f : Link3D M} (hf : f.1 = c ∨ far f = c) :
    (A.erase f).filter (fun g ↦ ¬(g.1 = c ∨ far g = c)) =
      A.filter (fun g ↦ ¬(g.1 = c ∨ far g = c)) := by
  ext g
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun h ↦ h2 ?_, h1⟩, h2⟩
    rw [h]
    exact hf

/-! ## Section 2. A change of the gauge member of one site -/

theorem linkF_update_off {M : Fin 3 → ℕ} (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) {c : Site3D M} {e : Link3D M}
    (he : ¬(e.1 = c ∨ far e = c)) (x : SU2Group) :
    linkF V (Function.update τ c x) e = linkF V τ e := by
  have h1 : e.1 ≠ c := fun h ↦ he (Or.inl h)
  have h2 : far e ≠ c := fun h ↦ he (Or.inr h)
  unfold linkF bondF
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

/-- A link at the site `c` as a character of the gauge member of `c` times a member of the
group free of it. -/
theorem linkF_update_at {M : Fin 3 → ℕ} (hloop : ∀ e : Link3D M, far e ≠ e.1)
    (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) {c : Site3D M} {f : Link3D M}
    (hf : f.1 = c ∨ far f = c) (x : SU2Group) :
    linkF V (Function.update τ c x) f =
      χ (x * (hol V c f * (τ (oth c f))⁻¹ * (hol V c f)⁻¹)) := by
  by_cases h1 : f.1 = c
  · have h2 : far f ≠ c := fun h ↦ hloop f (h.trans h1.symm)
    rw [oth_base h1, hol_base V h1]
    unfold linkF bondF
    rw [Function.update_of_ne h2, h1, Function.update_self]
    congr 1
    group
  · have h2 : far f = c := hf.resolve_left h1
    rw [oth_far h1, hol_far V h1]
    unfold linkF bondF
    rw [Function.update_of_ne h1, h2, Function.update_self,
      ← chi_inv (τ f.1 * V f * x⁻¹ * (V f)⁻¹)]
    have e : (τ f.1 * V f * x⁻¹ * (V f)⁻¹)⁻¹ = V f * (x * (V f)⁻¹ * (τ f.1)⁻¹) := by group
    rw [e, chi_mul_comm (V f) (x * (V f)⁻¹ * (τ f.1)⁻¹)]
    congr 1
    group

theorem bondF_update_end {M : Fin 3 → ℕ} {a c : Site3D M} (hca : c ≠ a)
    (τ : Site3D M → SU2Group) (W x : SU2Group) :
    bondF (Function.update τ c x) a c W = χ (x * (W⁻¹ * (τ a)⁻¹ * W)) := by
  unfold bondF
  rw [Function.update_self, Function.update_of_ne (Ne.symm hca),
    ← chi_inv (τ a * W * x⁻¹ * W⁻¹)]
  have e : (τ a * W * x⁻¹ * W⁻¹)⁻¹ = W * (x * W⁻¹ * (τ a)⁻¹) := by group
  rw [e, chi_mul_comm W (x * W⁻¹ * (τ a)⁻¹)]
  congr 1
  group

theorem bondF_update_self {M : Fin 3 → ℕ} (a : Site3D M) (τ : Site3D M → SU2Group)
    (W x : SU2Group) :
    bondF (Function.update τ a x) a a W = χ (x * W * x⁻¹ * W⁻¹) := by
  unfold bondF
  rw [Function.update_self]

theorem bondF_update_off {M : Fin 3 → ℕ} {a o c : Site3D M} (ha : a ≠ c) (ho : o ≠ c)
    (τ : Site3D M → SU2Group) (W x : SU2Group) :
    bondF (Function.update τ c x) a o W = bondF τ a o W := by
  unfold bondF
  rw [Function.update_of_ne ha, Function.update_of_ne ho]

theorem bondF_update_start {M : Fin 3 → ℕ} {a o : Site3D M} (ho : o ≠ a)
    (τ : Site3D M → SU2Group) (W x : SU2Group) :
    bondF (Function.update τ a x) a o W = χ (x * (W * (τ o)⁻¹ * W⁻¹)) := by
  unfold bondF
  rw [Function.update_self, Function.update_of_ne ho]
  congr 1
  group

/-- The gluing of a bond and a link at their common site. -/
theorem bondF_glue {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) (a o : Site3D M)
    (W h : SU2Group) :
    χ ((h * (τ o)⁻¹ * h⁻¹)⁻¹ * (W⁻¹ * (τ a)⁻¹ * W)) = bondF τ a o (W * h) := by
  unfold bondF
  rw [← chi_inv (τ a * (W * h) * (τ o)⁻¹ * (W * h)⁻¹)]
  have e : (τ a * (W * h) * (τ o)⁻¹ * (W * h)⁻¹)⁻¹ =
      W * (h * τ o * h⁻¹ * W⁻¹ * (τ a)⁻¹) := by group
  rw [e, chi_mul_comm W (h * τ o * h⁻¹ * W⁻¹ * (τ a)⁻¹)]
  congr 1
  group

/-! ## Section 3. The product over the links and its split at a site -/

/-- The product over a set of links of `2 t` times the factor of the link. -/
def prodLink {M : Fin 3 → ℕ} (t : ℝ) (V : Link3D M → SU2Group) (A : Finset (Link3D M))
    (τ : Site3D M → SU2Group) : ℝ :=
  ∏ e ∈ A, (2 * t * linkF V τ e)

theorem continuous_bondF {M : Fin 3 → ℕ} (a c : Site3D M) (W : SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ bondF τ a c W := by
  unfold bondF
  exact (continuous_charPlaq SU2Group su2FundRep).comp
    ((((continuous_apply a).mul continuous_const).mul (continuous_apply c).inv).mul
      continuous_const)

theorem continuous_prodLink {M : Fin 3 → ℕ} (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) : Continuous fun τ : Site3D M → SU2Group ↦ prodLink t V A τ := by
  unfold prodLink
  exact continuous_finsetProd A fun e _ ↦
    continuous_const.mul (continuous_bondF e.1 (far e) (V e))

/-- The product over the links after a change of the gauge member of `c`: the links at `c`
as characters of the new member, the other links as they were. -/
theorem prodLink_update {M : Fin 3 → ℕ} (hloop : ∀ e : Link3D M, far e ≠ e.1) (t : ℝ)
    (V : Link3D M → SU2Group) (A : Finset (Link3D M)) (c : Site3D M)
    (τ : Site3D M → SU2Group) (x : SU2Group) :
    prodLink t V A (Function.update τ c x) =
      (∏ f ∈ atS A c, (2 * t * χ (x * (hol V c f * (τ (oth c f))⁻¹ * (hol V c f)⁻¹)))) *
        ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = c ∨ far f = c)), (2 * t * linkF V τ e) := by
  have hA : ∏ f ∈ A.filter (fun f ↦ f.1 = c ∨ far f = c),
      (2 * t * linkF V (Function.update τ c x) f) =
      ∏ f ∈ A.filter (fun f ↦ f.1 = c ∨ far f = c),
        (2 * t * χ (x * (hol V c f * (τ (oth c f))⁻¹ * (hol V c f)⁻¹))) :=
    Finset.prod_congr rfl fun f hf ↦ by
      rw [linkF_update_at hloop V τ (Finset.mem_filter.mp hf).2 x]
  have hB : ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = c ∨ far f = c)),
      (2 * t * linkF V (Function.update τ c x) e) =
      ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = c ∨ far f = c)), (2 * t * linkF V τ e) :=
    Finset.prod_congr rfl fun e he ↦ by
      rw [linkF_update_off V τ (Finset.mem_filter.mp he).2 x]
  unfold prodLink atS
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun f ↦ f.1 = c ∨ far f = c)
    (fun e ↦ 2 * t * linkF V (Function.update τ c x) e), hA, hB]

/-! ## Section 4. The site integrals with the factors `2 t` -/

theorem prod_two_t {ι : Type*} (t : ℝ) (T : Finset ι) (g : ι → ℝ) :
    ∏ f ∈ T, (2 * t * g f) = (2 * t) ^ T.card * ∏ f ∈ T, g f := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- The open bond with the factors `2 t`. -/
theorem integral_scaled_first {ι : Type*} [DecidableEq ι] (t : ℝ) (Y : SU2Group)
    (S : Finset ι) (hS : S.card ≤ 5) (X : ι → SU2Group) :
    ∫ x, 2 * t * χ (x * Y) * ∏ f ∈ S, (2 * t * χ (x * X f)) ∂μH =
      rr S.card * t * ∑ f ∈ S, 2 * t * χ ((X f)⁻¹ * Y) *
        ∫ x, ∏ j ∈ S.erase f, (2 * t * χ (x * X j)) ∂μH := by
  have eL : (fun x : SU2Group ↦ 2 * t * χ (x * Y) * ∏ f ∈ S, (2 * t * χ (x * X f))) =
      fun x ↦ (2 * t) ^ (S.card + 1) * (χ (x * Y) * ∏ f ∈ S, χ (x * X f)) := by
    funext x
    rw [prod_two_t]
    ring
  have eR : ∀ f, (fun x : SU2Group ↦ ∏ j ∈ S.erase f, (2 * t * χ (x * X j))) =
      fun x ↦ (2 * t) ^ (S.erase f).card * ∏ j ∈ S.erase f, χ (x * X j) := by
    intro f
    funext x
    rw [prod_two_t]
  rw [eL, integral_const_mul, integral_chi_first Y S hS X, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [eR f, integral_const_mul, ← Finset.card_erase_add_one hf]
  ring

/-- The closed bond with the factors `2 t`. -/
theorem integral_scaled_closed {ι : Type*} [DecidableEq ι] (t : ℝ) (W : SU2Group)
    (S : Finset ι) (hS : S.card ≤ 4) (X : ι → SU2Group) :
    ∫ x, 2 * t * χ (x * W * x⁻¹ * W⁻¹) * ∏ f ∈ S, (2 * t * χ (x * X f)) ∂μH =
      rr (S.card + 1) * t * (χ W ^ 2 * ∫ x, ∏ f ∈ S, (2 * t * χ (x * X f)) ∂μH +
        ∑ f ∈ S, ∫ x, 2 * t * χ (x * (W * X f * W⁻¹)) *
          ∏ j ∈ S.erase f, (2 * t * χ (x * X j)) ∂μH) := by
  have eL : (fun x : SU2Group ↦ 2 * t * χ (x * W * x⁻¹ * W⁻¹) *
      ∏ f ∈ S, (2 * t * χ (x * X f))) =
      fun x ↦ (2 * t) ^ (S.card + 1) * (χ (x * W * x⁻¹ * W⁻¹) * ∏ f ∈ S, χ (x * X f)) := by
    funext x
    rw [prod_two_t]
    ring
  have eI : ∫ x, ∏ f ∈ S, (2 * t * χ (x * X f)) ∂μH =
      (2 * t) ^ S.card * ∫ x, ∏ f ∈ S, χ (x * X f) ∂μH := by
    have e : (fun x : SU2Group ↦ ∏ f ∈ S, (2 * t * χ (x * X f))) =
        fun x ↦ (2 * t) ^ S.card * ∏ f ∈ S, χ (x * X f) := by
      funext x
      rw [prod_two_t]
    rw [e, integral_const_mul]
  have eJ : ∀ f ∈ S, ∫ x, 2 * t * χ (x * (W * X f * W⁻¹)) *
      ∏ j ∈ S.erase f, (2 * t * χ (x * X j)) ∂μH =
      (2 * t) ^ S.card * ∫ x, χ (x * (W * X f * W⁻¹)) *
        ∏ j ∈ S.erase f, χ (x * X j) ∂μH := by
    intro f hf
    have e : (fun x : SU2Group ↦ 2 * t * χ (x * (W * X f * W⁻¹)) *
        ∏ j ∈ S.erase f, (2 * t * χ (x * X j))) =
        fun x ↦ (2 * t) ^ S.card * (χ (x * (W * X f * W⁻¹)) *
          ∏ j ∈ S.erase f, χ (x * X j)) := by
      funext x
      rw [prod_two_t, ← Finset.card_erase_add_one hf]
      ring
    rw [e, integral_const_mul]
  rw [eL, integral_const_mul, integral_chi_closed W S hS X, eI, Finset.sum_congr rfl eJ,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ## Section 5. The integral over the gauge member of one site -/

theorem integrable_of_continuous_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {H : (Site3D M → SU2Group) → ℝ} (hH : Continuous H) :
    Integrable H (siteHaar3D SU2Group M) :=
  hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The gauge member of one site integrated first. -/
theorem integral_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (c : Site3D M)
    {H : (Site3D M → SU2Group) → ℝ} (hH : Continuous H) :
    ∫ τ, H τ ∂(siteHaar3D SU2Group M) =
      ∫ τ, ∫ x, H (Function.update τ c x) ∂μH ∂(siteHaar3D SU2Group M) := by
  have hi : Integrable H (siteHaar3D SU2Group M) := integrable_of_continuous_site hH
  unfold siteHaar3D at hi ⊢
  exact integral_eq_integral_integral_update (probHaar SU2Group) c hH.measurable hi

theorem continuous_inner {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (c : Site3D M)
    {H : (Site3D M → SU2Group) → ℝ} (hH : Continuous H) :
    Continuous fun τ : Site3D M → SU2Group ↦ ∫ x, H (Function.update τ c x) ∂μH :=
  continuous_integral_compact μH (fun τ x ↦ H (Function.update τ c x))
    (hH.comp (continuous_fst.update c continuous_snd))

/-- The integral over the gauge member of `c`, for a bond that ends at `c` and starts at
another site. -/
theorem inner_open {M : Fin 3 → ℕ} (hloop : ∀ e : Link3D M, far e ≠ e.1) (t : ℝ)
    (V : Link3D M → SU2Group) (A : Finset (Link3D M)) {a c : Site3D M} (hca : c ≠ a)
    (W : SU2Group) (hk : (atS A c).card ≤ 5) (τ : Site3D M → SU2Group) :
    ∫ x, 2 * t * bondF (Function.update τ c x) a c W *
        prodLink t V A (Function.update τ c x) ∂μH =
      rr (atS A c).card * t * ∑ f ∈ atS A c,
        ∫ x, 2 * t * bondF (Function.update τ c x) a (oth c f) (W * hol V c f) *
          prodLink t V (A.erase f) (Function.update τ c x) ∂μH := by
  have eL : (fun x : SU2Group ↦ 2 * t * bondF (Function.update τ c x) a c W *
      prodLink t V A (Function.update τ c x)) =
      fun x ↦ (2 * t * χ (x * (W⁻¹ * (τ a)⁻¹ * W)) *
        ∏ f ∈ atS A c, (2 * t * χ (x * (hol V c f * (τ (oth c f))⁻¹ * (hol V c f)⁻¹)))) *
        ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = c ∨ far f = c)), (2 * t * linkF V τ e) := by
    funext x
    rw [prodLink_update hloop t V A c τ x, bondF_update_end hca τ W x]
    ring
  have eR : ∀ f ∈ atS A c,
      ∫ x, 2 * t * bondF (Function.update τ c x) a (oth c f) (W * hol V c f) *
        prodLink t V (A.erase f) (Function.update τ c x) ∂μH =
      2 * t * χ ((hol V c f * (τ (oth c f))⁻¹ * (hol V c f)⁻¹)⁻¹ * (W⁻¹ * (τ a)⁻¹ * W)) *
        (∫ x, ∏ j ∈ (atS A c).erase f,
          (2 * t * χ (x * (hol V c j * (τ (oth c j))⁻¹ * (hol V c j)⁻¹))) ∂μH) *
        ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = c ∨ far f = c)), (2 * t * linkF V τ e) := by
    intro f hf
    have hfp : f.1 = c ∨ far f = c := (Finset.mem_filter.mp hf).2
    have e : (fun x : SU2Group ↦
        2 * t * bondF (Function.update τ c x) a (oth c f) (W * hol V c f) *
          prodLink t V (A.erase f) (Function.update τ c x)) =
        fun x ↦ 2 * t *
          χ ((hol V c f * (τ (oth c f))⁻¹ * (hol V c f)⁻¹)⁻¹ * (W⁻¹ * (τ a)⁻¹ * W)) *
          ((∏ j ∈ (atS A c).erase f,
            (2 * t * χ (x * (hol V c j * (τ (oth c j))⁻¹ * (hol V c j)⁻¹)))) *
          ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = c ∨ far f = c)), (2 * t * linkF V τ e)) := by
      funext x
      rw [prodLink_update hloop t V (A.erase f) c τ x, atS_erase, filter_not_erase A c hfp,
        bondF_update_off (Ne.symm hca) (oth_ne hloop) τ (W * hol V c f) x, bondF_glue]
    rw [e, integral_const_mul, integral_mul_const]
    ring
  rw [eL, integral_mul_const,
    integral_scaled_first t (W⁻¹ * (τ a)⁻¹ * W) (atS A c) hk
      (fun f ↦ hol V c f * (τ (oth c f))⁻¹ * (hol V c f)⁻¹),
    Finset.sum_congr rfl eR, mul_assoc, Finset.sum_mul]

/-- The integral over the gauge member of `a`, for a bond that starts and ends at `a`. -/
theorem inner_closed {M : Fin 3 → ℕ} (hloop : ∀ e : Link3D M, far e ≠ e.1) (t : ℝ)
    (V : Link3D M → SU2Group) (A : Finset (Link3D M)) (a : Site3D M)
    (W : SU2Group) (hk : (atS A a).card ≤ 4) (τ : Site3D M → SU2Group) :
    ∫ x, 2 * t * bondF (Function.update τ a x) a a W *
        prodLink t V A (Function.update τ a x) ∂μH =
      rr ((atS A a).card + 1) * t *
        (χ W ^ 2 * ∫ x, prodLink t V A (Function.update τ a x) ∂μH +
          ∑ f ∈ atS A a,
            ∫ x, 2 * t * bondF (Function.update τ a x) a (oth a f) (W * hol V a f) *
              prodLink t V (A.erase f) (Function.update τ a x) ∂μH) := by
  have eL : (fun x : SU2Group ↦ 2 * t * bondF (Function.update τ a x) a a W *
      prodLink t V A (Function.update τ a x)) =
      fun x ↦ (2 * t * χ (x * W * x⁻¹ * W⁻¹) *
        ∏ f ∈ atS A a, (2 * t * χ (x * (hol V a f * (τ (oth a f))⁻¹ * (hol V a f)⁻¹)))) *
        ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = a ∨ far f = a)), (2 * t * linkF V τ e) := by
    funext x
    rw [prodLink_update hloop t V A a τ x, bondF_update_self a τ W x]
    ring
  have eP : ∫ x, prodLink t V A (Function.update τ a x) ∂μH =
      (∫ x, ∏ f ∈ atS A a,
        (2 * t * χ (x * (hol V a f * (τ (oth a f))⁻¹ * (hol V a f)⁻¹))) ∂μH) *
        ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = a ∨ far f = a)), (2 * t * linkF V τ e) := by
    have e : (fun x : SU2Group ↦ prodLink t V A (Function.update τ a x)) =
        fun x ↦ (∏ f ∈ atS A a,
          (2 * t * χ (x * (hol V a f * (τ (oth a f))⁻¹ * (hol V a f)⁻¹)))) *
          ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = a ∨ far f = a)), (2 * t * linkF V τ e) := by
      funext x
      rw [prodLink_update hloop t V A a τ x]
    rw [e, integral_mul_const]
  have eR : ∀ f ∈ atS A a,
      ∫ x, 2 * t * bondF (Function.update τ a x) a (oth a f) (W * hol V a f) *
        prodLink t V (A.erase f) (Function.update τ a x) ∂μH =
      (∫ x, 2 * t *
          χ (x * (W * (hol V a f * (τ (oth a f))⁻¹ * (hol V a f)⁻¹) * W⁻¹)) *
          ∏ j ∈ (atS A a).erase f,
            (2 * t * χ (x * (hol V a j * (τ (oth a j))⁻¹ * (hol V a j)⁻¹))) ∂μH) *
        ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = a ∨ far f = a)), (2 * t * linkF V τ e) := by
    intro f hf
    have hfp : f.1 = a ∨ far f = a := (Finset.mem_filter.mp hf).2
    have e : (fun x : SU2Group ↦
        2 * t * bondF (Function.update τ a x) a (oth a f) (W * hol V a f) *
          prodLink t V (A.erase f) (Function.update τ a x)) =
        fun x ↦ (2 * t *
          χ (x * (W * (hol V a f * (τ (oth a f))⁻¹ * (hol V a f)⁻¹) * W⁻¹)) *
          ∏ j ∈ (atS A a).erase f,
            (2 * t * χ (x * (hol V a j * (τ (oth a j))⁻¹ * (hol V a j)⁻¹)))) *
          ∏ e ∈ A.filter (fun f ↦ ¬(f.1 = a ∨ far f = a)), (2 * t * linkF V τ e) := by
      funext x
      rw [prodLink_update hloop t V (A.erase f) a τ x, atS_erase, filter_not_erase A a hfp,
        bondF_update_start (oth_ne hloop) τ (W * hol V a f) x]
      have eg : W * hol V a f * (τ (oth a f))⁻¹ * (W * hol V a f)⁻¹ =
          W * (hol V a f * (τ (oth a f))⁻¹ * (hol V a f)⁻¹) * W⁻¹ := by group
      rw [eg]
      ring
    rw [e, integral_mul_const]
  rw [eL, integral_mul_const,
    integral_scaled_closed t W (atS A a) hk
      (fun f ↦ hol V a f * (τ (oth a f))⁻¹ * (hol V a f)⁻¹),
    eP, Finset.sum_congr rfl eR, ← Finset.sum_mul]
  ring

/-! ## Section 6. The two integrals and their recursion -/

/-- The integral over the gauge members of the product over a set of links. -/
def Pt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) : ℝ :=
  ∫ τ, prodLink t V A τ ∂(siteHaar3D SU2Group M)

/-- The integral over the gauge members of a bond times the product over a set of links. -/
def Tt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a c : Site3D M) (W : SU2Group) : ℝ :=
  ∫ τ, 2 * t * bondF τ a c W * prodLink t V A τ ∂(siteHaar3D SU2Group M)

theorem Pt_empty {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group) :
    Pt t V (∅ : Finset (Link3D M)) = 1 := by
  unfold Pt prodLink
  simp

theorem Pt_eq_Tt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    {A : Finset (Link3D M)} {e₁ : Link3D M} (he : e₁ ∈ A) :
    Pt t V A = Tt t V (A.erase e₁) e₁.1 (far e₁) (V e₁) := by
  unfold Pt Tt prodLink
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact (Finset.mul_prod_erase A (fun e ↦ 2 * t * linkF V τ e) he).symm

/-- **The open bond.** For `c ≠ a` and at most five links of `A` at `c`. -/
theorem Tt_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hloop : ∀ e : Link3D M, far e ≠ e.1)
    (t : ℝ) (V : Link3D M → SU2Group) (A : Finset (Link3D M)) {a c : Site3D M}
    (hca : c ≠ a) (W : SU2Group) (hk : (atS A c).card ≤ 5) :
    Tt t V A a c W = rr (atS A c).card * t *
      ∑ f ∈ atS A c, Tt t V (A.erase f) a (oth c f) (W * hol V c f) := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      2 * t * bondF τ a c W * prodLink t V A τ :=
    (continuous_const.mul (continuous_bondF a c W)).mul (continuous_prodLink t V A)
  have cf : ∀ f : Link3D M, Continuous fun τ : Site3D M → SU2Group ↦
      2 * t * bondF τ a (oth c f) (W * hol V c f) * prodLink t V (A.erase f) τ :=
    fun f ↦ (continuous_const.mul (continuous_bondF _ _ _)).mul (continuous_prodLink t V _)
  have e : (fun τ : Site3D M → SU2Group ↦
      ∫ x, 2 * t * bondF (Function.update τ c x) a c W *
        prodLink t V A (Function.update τ c x) ∂μH) =
      fun τ ↦ rr (atS A c).card * t * ∑ f ∈ atS A c,
        ∫ x, 2 * t * bondF (Function.update τ c x) a (oth c f) (W * hol V c f) *
          prodLink t V (A.erase f) (Function.update τ c x) ∂μH := by
    funext τ
    exact inner_open hloop t V A hca W hk τ
  have hs : ∫ τ, ∑ f ∈ atS A c,
      (∫ x, 2 * t * bondF (Function.update τ c x) a (oth c f) (W * hol V c f) *
        prodLink t V (A.erase f) (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) =
      ∑ f ∈ atS A c, ∫ τ,
        (∫ x, 2 * t * bondF (Function.update τ c x) a (oth c f) (W * hol V c f) *
          prodLink t V (A.erase f) (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun f _ ↦ integrable_of_continuous_site (continuous_inner c (cf f))
  unfold Tt
  rw [integral_site c c0, e, integral_const_mul, hs]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact (integral_site c (cf f)).symm

/-- **The closed bond.** For at most four links of `A` at `a`. -/
theorem Tt_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hloop : ∀ e : Link3D M, far e ≠ e.1)
    (t : ℝ) (V : Link3D M → SU2Group) (A : Finset (Link3D M)) (a : Site3D M)
    (W : SU2Group) (hk : (atS A a).card ≤ 4) :
    Tt t V A a a W = rr ((atS A a).card + 1) * t * (χ W ^ 2 * Pt t V A +
      ∑ f ∈ atS A a, Tt t V (A.erase f) a (oth a f) (W * hol V a f)) := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      2 * t * bondF τ a a W * prodLink t V A τ :=
    (continuous_const.mul (continuous_bondF a a W)).mul (continuous_prodLink t V A)
  have cP : Continuous fun τ : Site3D M → SU2Group ↦ prodLink t V A τ :=
    continuous_prodLink t V A
  have cf : ∀ f : Link3D M, Continuous fun τ : Site3D M → SU2Group ↦
      2 * t * bondF τ a (oth a f) (W * hol V a f) * prodLink t V (A.erase f) τ :=
    fun f ↦ (continuous_const.mul (continuous_bondF _ _ _)).mul (continuous_prodLink t V _)
  have e : (fun τ : Site3D M → SU2Group ↦
      ∫ x, 2 * t * bondF (Function.update τ a x) a a W *
        prodLink t V A (Function.update τ a x) ∂μH) =
      fun τ ↦ rr ((atS A a).card + 1) * t *
        (χ W ^ 2 * ∫ x, prodLink t V A (Function.update τ a x) ∂μH +
          ∑ f ∈ atS A a,
            ∫ x, 2 * t * bondF (Function.update τ a x) a (oth a f) (W * hol V a f) *
              prodLink t V (A.erase f) (Function.update τ a x) ∂μH) := by
    funext τ
    exact inner_closed hloop t V A a W hk τ
  have i1 : Integrable (fun τ : Site3D M → SU2Group ↦
      χ W ^ 2 * ∫ x, prodLink t V A (Function.update τ a x) ∂μH)
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_const.mul (continuous_inner a cP))
  have i2 : Integrable (fun τ : Site3D M → SU2Group ↦ ∑ f ∈ atS A a,
      ∫ x, 2 * t * bondF (Function.update τ a x) a (oth a f) (W * hol V a f) *
        prodLink t V (A.erase f) (Function.update τ a x) ∂μH) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site
      (continuous_finsetSum _ fun f _ ↦ continuous_inner a (cf f))
  have hs : ∫ τ, ∑ f ∈ atS A a,
      (∫ x, 2 * t * bondF (Function.update τ a x) a (oth a f) (W * hol V a f) *
        prodLink t V (A.erase f) (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) =
      ∑ f ∈ atS A a, ∫ τ,
        (∫ x, 2 * t * bondF (Function.update τ a x) a (oth a f) (W * hol V a f) *
          prodLink t V (A.erase f) (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun f _ ↦ integrable_of_continuous_site (continuous_inner a (cf f))
  unfold Tt Pt
  rw [integral_site a c0, e, integral_const_mul, integral_add i1 i2, integral_const_mul, hs,
    ← integral_site a cP]
  congr 2
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact (integral_site a (cf f)).symm

/-! ## Section 7. The ends at a site -/

/-- The number of ends at a site: the links of the set at it and the ends of the bond. -/
def ends {M : Fin 3 → ℕ} (A : Finset (Link3D M)) (a c s : Site3D M) : ℕ :=
  (atS A s).card + (if s = a then 1 else 0) + (if s = c then 1 else 0)

/-- A site of the slice holds at most six links. -/
theorem card_atS_le {M : Fin 3 → ℕ} (A : Finset (Link3D M)) (s : Site3D M) :
    (atS A s).card ≤ 6 := by
  have h : (atS A s).card ≤ (Finset.univ : Finset (Fin 3 × Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun f ↦ (f.2, decide (f.1 = s)))
      (fun f _ ↦ Finset.mem_univ _) ?_
    intro f hf g hg hfg
    have hf' : f.1 = s ∨ far f = s := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
    have hg' : g.1 = s ∨ far g = s := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    have h2 : f.2 = g.2 := congrArg Prod.fst hfg
    have h3 : decide (f.1 = s) = decide (g.1 = s) := congrArg Prod.snd hfg
    have h1 : f.1 = g.1 := by
      by_cases hfs : f.1 = s
      · have hgs : g.1 = s := by
          have := h3
          simp only [hfs, decide_true] at this
          exact of_decide_eq_true this.symm
        rw [hfs, hgs]
      · have hgs : g.1 ≠ s := by
          intro hgs
          have := h3
          simp only [hfs, hgs, decide_true, decide_false] at this
          exact Bool.false_ne_true this
        have hff : far f = s := hf'.resolve_left hfs
        have hgf : far g = s := hg'.resolve_left hgs
        have hsh : shiftSite3D f.1 f.2 = shiftSite3D g.1 f.2 := by
          have := hff.trans hgf.symm
          unfold far at this
          rw [this, h2]
        funext b
        by_cases hb : b = f.2
        · have := congrFun hsh f.2
          unfold shiftSite3D at this
          rw [Function.update_self, Function.update_self] at this
          rw [hb]
          exact add_right_cancel this
        · have := congrFun hsh b
          unfold shiftSite3D at this
          rw [Function.update_of_ne hb, Function.update_of_ne hb] at this
          exact this
    exact Prod.ext h1 h2
  have h6 : (Finset.univ : Finset (Fin 3 × Bool)).card = 6 := by
    simp
  omega

/-- A step along a link at the end of the bond does not raise the number of ends. -/
theorem ends_step {M : Fin 3 → ℕ} {A : Finset (Link3D M)} {a c : Site3D M} {f : Link3D M}
    (hf : f ∈ atS A c) (hinv : ∀ s, ends A a c s ≤ 6) (s : Site3D M) :
    ends (A.erase f) a (oth c f) s ≤ 6 := by
  have h0 := hinv s
  unfold ends at h0 ⊢
  rw [atS_erase]
  have hfA : f ∈ A := (Finset.mem_filter.mp hf).1
  by_cases hs : s = oth c f
  · have hmem : f ∈ atS A s := by
      rw [hs]
      exact Finset.mem_filter.mpr ⟨hfA, oth_end c f⟩
    have h1 := Finset.card_erase_add_one hmem
    split_ifs at h0 ⊢ <;> omega
  · have hle : ((atS A s).erase f).card ≤ (atS A s).card := Finset.card_erase_le
    split_ifs at h0 ⊢ <;> omega

/-- At the start, with one link of the set as the bond, no site holds more than six ends. -/
theorem ends_init {M : Fin 3 → ℕ} (hloop : ∀ e : Link3D M, far e ≠ e.1)
    {A : Finset (Link3D M)} {e₁ : Link3D M} (he : e₁ ∈ A) (s : Site3D M) :
    ends (A.erase e₁) e₁.1 (far e₁) s ≤ 6 := by
  have hd := card_atS_le A s
  unfold ends
  rw [atS_erase]
  have hle : ((atS A s).erase e₁).card ≤ (atS A s).card := Finset.card_erase_le
  by_cases h1 : s = e₁.1
  · have hmem : e₁ ∈ atS A s := Finset.mem_filter.mpr ⟨he, Or.inl h1.symm⟩
    have h2 := Finset.card_erase_add_one hmem
    have h3 : s ≠ far e₁ := fun h ↦ hloop e₁ (h.symm.trans h1)
    split_ifs
    omega
  · by_cases h2 : s = far e₁
    · have hmem : e₁ ∈ atS A s := Finset.mem_filter.mpr ⟨he, Or.inr h2.symm⟩
      have h3 := Finset.card_erase_add_one hmem
      split_ifs
      omega
    · split_ifs
      omega

/-! ## Section 8. The signs -/

/-- **The two integrals are not negative.** For `t ≥ 0` on a slice with no link from a site to
itself: `Pt t V A ≥ 0`, and `Tt t V A a c W ≥ 0` when no site holds more than six ends. -/
theorem Pt_Tt_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group) :
    ∀ n : ℕ, ∀ A : Finset (Link3D M), A.card = n →
      0 ≤ Pt t V A ∧ ∀ (a c : Site3D M) (W : SU2Group), (∀ s, ends A a c s ≤ 6) →
        0 ≤ Tt t V A a c W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA
    have hP : 0 ≤ Pt t V A := by
      by_cases hne : A = ∅
      · rw [hne, Pt_empty]
        norm_num
      · obtain ⟨e₁, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        rw [Pt_eq_Tt t V he]
        have hc : (A.erase e₁).card < n := by
          have := Finset.card_erase_add_one he
          omega
        exact (ih _ hc (A.erase e₁) rfl).2 _ _ _ (ends_init hloop he)
    refine ⟨hP, ?_⟩
    intro a c W hinv
    have hsum : ∀ f ∈ atS A c, 0 ≤ Tt t V (A.erase f) a (oth c f) (W * hol V c f) := by
      intro f hf
      have hfA : f ∈ A := (Finset.mem_filter.mp hf).1
      have hc : (A.erase f).card < n := by
        have := Finset.card_erase_add_one hfA
        omega
      exact (ih _ hc (A.erase f) rfl).2 _ _ _ (ends_step hf hinv)
    have hc6 := hinv c
    unfold ends at hc6
    by_cases hca : c = a
    · subst hca
      have hk : (atS A c).card ≤ 4 := by
        simp only [ite_true] at hc6
        omega
      rw [Tt_closed hloop t V A c W hk]
      exact mul_nonneg (mul_nonneg (rr_nonneg _) ht)
        (add_nonneg (mul_nonneg (sq_nonneg _) hP) (Finset.sum_nonneg hsum))
    · have hk : (atS A c).card ≤ 5 := by
        simp only [ite_true] at hc6
        omega
      rw [Tt_open hloop t V A hca W hk]
      exact mul_nonneg (mul_nonneg (rr_nonneg _) ht) (Finset.sum_nonneg hsum)

end

end Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
