/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CharacterOfSU2AgainstPolynomialsOfCharactersAtASiteByTheDerivativesOfThePolynomials4D
import Aperanton.FamilyOfBondsOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceAtEveryNumberOfEnds4D
import Aperanton.MeanOverTheGaugeMembersOfAProductOfCharactersOfEverySpinOfBondsOfSU2IsNotNegative4D

/-!
# Polynomials of the bonds of a family of SU(2), with a bond through the gauge members at a site

Namespace `Aperanton.PolynomialsOfTheBondsOfAFamily4D`.

`τ` is a gauge member at every site of the slice. An index `i` of a family carries two sites
`src i ≠ dst i`, a member `W i` of the group and a real polynomial `P i`; its factor is
`P i` at the bond `bondF τ (src i) (dst i) (W i)`. With a finite set `B` of indices and the
integrals over `τ` under the Haar measure at every site:

    PP B = ∫ ∏_{i ∈ B} P i (bond of i),
    TP B a c W0 = ∫ bondF τ a c W0 ∏_{i ∈ B} P i (bond of i).

* `TP_open`: THE OPEN BOND. For `c ≠ a`: `3 · TP B a c W0`, plus the sum over the indices `i`
  of `B` at `c` of `TP` with `X · (P i)'` in the place of `P i`, is twice the sum over the same
  indices of `TP` with `(P i)'` in the place of `P i` and the bond gone on along `i`
  (to the other site of `i`, with the member `W0 ·` the member along `i`).
* `TP_closed`: THE CLOSED BOND. The same at `c = a` with `4` in the place of `3` and the term
  `2 χ(W0)² · PP B` on the right.
* `PosType F`: the function `F` of the gauge members has, at `σ⁻¹ τ`, a kernel that is a finite
  sum of products of a function and its conjugate. Constants that are not negative, sums,
  products, the bonds and the characters of every spin of the bonds are of this type, and the
  integral of such a function is not negative (`integral_nonneg_of_posType`).
* `PP_nonneg`, `TP_nonneg`: for a family whose factors are of this type, `PP B ≥ 0` and
  `TP B a c W0 ≥ 0`.

A family of single bonds with coefficients is the case `P i = 2 t i · X`; a link at the spin one
is the case `P i = X² − 1`; a link with the weight of the spins zero and one half is
`P i = 1 + 2 t X`.

The proofs integrate over the gauge member of the site `c` alone, with the rule of a character
against polynomials of characters at a site.
-/

set_option autoImplicit false

open MeasureTheory Polynomial
open scoped ComplexConjugate

namespace Aperanton.PolynomialsOfTheBondsOfAFamily4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite
open Aperanton.PositivityOfTheSpinCharactersOfBonds4D
open Aperanton.SpinsOfSU2OnTheLattice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. Kernels: sums and constants, and the functions of positive type -/

theorem isGram_add {Ω : Type*} [TopologicalSpace Ω] {H K : Ω → Ω → ℂ} (hH : IsGram H)
    (hK : IsGram K) : IsGram fun σ τ ↦ H σ τ + K σ τ := by
  obtain ⟨κ₁, _, U, hU, eH⟩ := hH
  obtain ⟨κ₂, _, V, hV, eK⟩ := hK
  refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim U V, ?_, fun σ τ ↦ ?_⟩
  · rintro (j | j)
    · exact hU j
    · exact hV j
  · change H σ τ + K σ τ = ∑ p : κ₁ ⊕ κ₂, Sum.elim U V p τ * conj (Sum.elim U V p σ)
    rw [Fintype.sum_sum_type, eH, eK]
    simp only [Sum.elim_inl, Sum.elim_inr]

theorem isGram_const {Ω : Type*} [TopologicalSpace Ω] {c : ℝ} (hc : 0 ≤ c) :
    IsGram fun _ _ : Ω ↦ ((c : ℝ) : ℂ) := by
  refine ⟨Unit, inferInstance, fun _ _ ↦ ((Real.sqrt c : ℝ) : ℂ), fun _ ↦ continuous_const,
    fun _ _ ↦ ?_⟩
  change ((c : ℝ) : ℂ) = ∑ _j : Unit, ((Real.sqrt c : ℝ) : ℂ) * conj ((Real.sqrt c : ℝ) : ℂ)
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

/-- The function `F` of the gauge members has, at `σ⁻¹ τ`, a kernel that is a finite sum of
products of a function and its conjugate. -/
def PosType {M : Fin 3 → ℕ} (F : (Site3D M → SU2Group) → ℝ) : Prop :=
  IsGram fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) : ℝ) : ℂ)

theorem posType_const {M : Fin 3 → ℕ} {c : ℝ} (hc : 0 ≤ c) :
    PosType fun _ : Site3D M → SU2Group ↦ c :=
  isGram_const hc

theorem posType_add {M : Fin 3 → ℕ} {F G : (Site3D M → SU2Group) → ℝ} (hF : PosType F)
    (hG : PosType G) : PosType fun τ ↦ F τ + G τ := by
  have hF' : IsGram fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) : ℝ) : ℂ) := hF
  have hG' : IsGram fun σ τ : Site3D M → SU2Group ↦ ((G (σ⁻¹ * τ) : ℝ) : ℂ) := hG
  have e : (fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) + G (σ⁻¹ * τ) : ℝ) : ℂ)) =
      fun σ τ ↦ ((F (σ⁻¹ * τ) : ℝ) : ℂ) + ((G (σ⁻¹ * τ) : ℝ) : ℂ) := by
    funext σ τ
    exact Complex.ofReal_add _ _
  change IsGram fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) + G (σ⁻¹ * τ) : ℝ) : ℂ)
  rw [e]
  exact isGram_add hF' hG'

theorem posType_mul {M : Fin 3 → ℕ} {F G : (Site3D M → SU2Group) → ℝ} (hF : PosType F)
    (hG : PosType G) : PosType fun τ ↦ F τ * G τ := by
  have hF' : IsGram fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) : ℝ) : ℂ) := hF
  have hG' : IsGram fun σ τ : Site3D M → SU2Group ↦ ((G (σ⁻¹ * τ) : ℝ) : ℂ) := hG
  have e : (fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) * G (σ⁻¹ * τ) : ℝ) : ℂ)) =
      fun σ τ ↦ ((F (σ⁻¹ * τ) : ℝ) : ℂ) * ((G (σ⁻¹ * τ) : ℝ) : ℂ) := by
    funext σ τ
    exact Complex.ofReal_mul _ _
  change IsGram fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) * G (σ⁻¹ * τ) : ℝ) : ℂ)
  rw [e]
  exact hF'.mul hG'

theorem posType_smul {M : Fin 3 → ℕ} {F : (Site3D M → SU2Group) → ℝ} (hF : PosType F) {c : ℝ}
    (hc : 0 ≤ c) : PosType fun τ ↦ c * F τ :=
  posType_mul (posType_const hc) hF

theorem posType_prod {M : Fin 3 → ℕ} {ι : Type*} (B : Finset ι)
    (F : ι → (Site3D M → SU2Group) → ℝ) (h : ∀ i ∈ B, PosType (F i)) :
    PosType fun τ ↦ ∏ i ∈ B, F i τ := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have e : (fun τ : Site3D M → SU2Group ↦ ∏ i ∈ (∅ : Finset ι), F i τ) =
        fun _ ↦ (1 : ℝ) := by
      funext τ
      exact Finset.prod_empty
    rw [e]
    exact posType_const zero_le_one
  | insert i B hi ih =>
    have e : (fun τ : Site3D M → SU2Group ↦ ∏ j ∈ insert i B, F j τ) =
        fun τ ↦ F i τ * ∏ j ∈ B, F j τ := by
      funext τ
      exact Finset.prod_insert hi
    rw [e]
    exact posType_mul (h i (Finset.mem_insert_self i B))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The character of a spin of a bond is of positive type. -/
theorem posType_spinChar_bond {M : Fin 3 → ℕ} (m : ℕ) (a c : Site3D M) (W0 : SU2Group) :
    PosType fun τ : Site3D M → SU2Group ↦ spinChar m (τ a * W0 * (τ c)⁻¹ * W0⁻¹) :=
  isGram_bond m a c W0

/-- A bond is of positive type. -/
theorem posType_bond {M : Fin 3 → ℕ} (a c : Site3D M) (W0 : SU2Group) :
    PosType fun τ : Site3D M → SU2Group ↦ bondF τ a c W0 := by
  have h := posType_spinChar_bond 1 a c W0
  have e : (fun τ : Site3D M → SU2Group ↦ bondF τ a c W0) =
      fun τ ↦ spinChar 1 (τ a * W0 * (τ c)⁻¹ * W0⁻¹) := by
    funext τ
    rw [spinChar_one]
    rfl
  rw [e]
  exact h

/-- **The integral over the gauge members of a function of positive type is not negative.** -/
theorem integral_nonneg_of_posType {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {F : (Site3D M → SU2Group) → ℝ} (hF : PosType F) :
    0 ≤ ∫ τ, F τ ∂(siteHaar3D SU2Group M) := by
  let _inst : Measure.IsMulLeftInvariant (siteHaar3D SU2Group M) := by
    unfold siteHaar3D; infer_instance
  have hF' : IsGram fun σ τ : Site3D M → SU2Group ↦ ((F (σ⁻¹ * τ) : ℝ) : ℂ) := hF
  obtain ⟨r, hr0, hr⟩ := hF'.integral_site
  have h1 : ∀ σ : Site3D M → SU2Group,
      ∫ τ, ((F (σ⁻¹ * τ) : ℝ) : ℂ) ∂(siteHaar3D SU2Group M) =
        ((∫ τ, F τ ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) := by
    intro σ
    rw [integral_mul_left_eq_self
      (fun τ : Site3D M → SU2Group ↦ ((F τ : ℝ) : ℂ)) σ⁻¹]
    exact integral_ofReal
  simp only [h1] at hr
  have h2 : ((∫ τ, F τ ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) = (r : ℂ) := by
    rw [← hr]
    simp
  have h3 : ∫ τ, F τ ∂(siteHaar3D SU2Group M) = r := Complex.ofReal_injective h2
  rw [h3]
  exact hr0

/-! ## Section 2. The product of the polynomials of the bonds and the two integrals -/

/-- The product over a set of indices of the polynomials of the bonds. -/
def polyF {M : Fin 3 → ℕ} {ι : Type*} (P : ι → ℝ[X]) (src dst : ι → Site3D M)
    (W : ι → SU2Group) (B : Finset ι) (τ : Site3D M → SU2Group) : ℝ :=
  ∏ i ∈ B, (P i).eval (bondF τ (src i) (dst i) (W i))

theorem continuous_polyF {M : Fin 3 → ℕ} {ι : Type*} (P : ι → ℝ[X]) (src dst : ι → Site3D M)
    (W : ι → SU2Group) (B : Finset ι) :
    Continuous fun τ : Site3D M → SU2Group ↦ polyF P src dst W B τ := by
  unfold polyF
  exact continuous_finsetProd B fun i _ ↦
    (P i).continuous.comp (continuous_bondF (src i) (dst i) (W i))

/-- The integral over the gauge members of the product of the polynomials of the bonds. -/
def PP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) : ℝ :=
  ∫ τ, polyF P src dst W B τ ∂(siteHaar3D SU2Group M)

/-- The integral over the gauge members of a bond times the product of the polynomials of the
bonds. -/
def TP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M)
    (W0 : SU2Group) : ℝ :=
  ∫ τ, bondF τ a c W0 * polyF P src dst W B τ ∂(siteHaar3D SU2Group M)

theorem posType_polyF {M : Fin 3 → ℕ} {ι : Type*} (P : ι → ℝ[X]) (src dst : ι → Site3D M)
    (W : ι → SU2Group) (B : Finset ι)
    (hP : ∀ i ∈ B, PosType fun τ : Site3D M → SU2Group ↦
      (P i).eval (bondF τ (src i) (dst i) (W i))) :
    PosType fun τ : Site3D M → SU2Group ↦ polyF P src dst W B τ := by
  unfold polyF
  exact posType_prod B _ hP

/-- For a family whose factors are of positive type, `PP` is not negative. -/
theorem PP_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι)
    (hP : ∀ i ∈ B, PosType fun τ : Site3D M → SU2Group ↦
      (P i).eval (bondF τ (src i) (dst i) (W i))) :
    0 ≤ PP P src dst W B :=
  integral_nonneg_of_posType (posType_polyF P src dst W B hP)

/-- For a family whose factors are of positive type, `TP` is not negative. -/
theorem TP_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι)
    (hP : ∀ i ∈ B, PosType fun τ : Site3D M → SU2Group ↦
      (P i).eval (bondF τ (src i) (dst i) (W i))) (a c : Site3D M) (W0 : SU2Group) :
    0 ≤ TP P src dst W B a c W0 :=
  integral_nonneg_of_posType
    (posType_mul (posType_bond a c W0) (posType_polyF P src dst W B hP))

/-! ## Section 3. A change of the gauge member of one site -/

/-- The product at a site with the polynomial of one index changed. -/
theorem polyProd_update_mem {κ : Type*} [DecidableEq κ] {R : Finset κ} {g : κ} (hg : g ∈ R)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) (Q : ℝ[X]) (x : SU2Group) :
    polyProd R Z (Function.update P g Q) x =
      Q.eval (χ (x * Z g)) * polyProd (R.erase g) Z P x := by
  unfold polyProd
  rw [← Finset.mul_prod_erase R
    (fun h ↦ ((Function.update P g Q) h).eval (χ (x * Z h))) hg, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun h hh ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]

/-- The product over the indices after a change of the gauge member of `c`: the indices at `c`
as polynomials of characters of the new member, the other indices as they were. -/
theorem polyF_update {M : Fin 3 → ℕ} {ι : Type*} (P : ι → ℝ[X]) (src dst : ι → Site3D M)
    (W : ι → SU2Group) {B : Finset ι} (hne : ∀ i ∈ B, src i ≠ dst i) (c : Site3D M)
    (τ : Site3D M → SU2Group) (x : SU2Group) :
    polyF P src dst W B (Function.update τ c x) =
      polyProd (atF src dst B c)
          (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹) P x *
        ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
          (P i).eval (bondF τ (src i) (dst i) (W i)) := by
  have hA : ∏ i ∈ B.filter (fun i ↦ src i = c ∨ dst i = c),
      (P i).eval (bondF (Function.update τ c x) (src i) (dst i) (W i)) =
      ∏ i ∈ B.filter (fun i ↦ src i = c ∨ dst i = c), (P i).eval
        (χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹))) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [bond_update_at src dst W τ (hne i (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hi).2 x]
  have hB : ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
      (P i).eval (bondF (Function.update τ c x) (src i) (dst i) (W i)) =
      ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
        (P i).eval (bondF τ (src i) (dst i) (W i)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have h := (Finset.mem_filter.mp hi).2
      rw [bondF_update_off (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr h2)) τ (W i) x]
  unfold polyF polyProd atF
  rw [← Finset.prod_filter_mul_prod_filter_not B (fun i ↦ src i = c ∨ dst i = c)
    (fun i ↦ (P i).eval (bondF (Function.update τ c x) (src i) (dst i) (W i))), hA, hB]

/-- The factors of the indices off a site, with the polynomial of an index at the site
changed. -/
theorem prod_off_update {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (c : Site3D M) {i : ι}
    (hi : src i = c ∨ dst i = c) (Q : ℝ[X]) (τ : Site3D M → SU2Group) :
    ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
        ((Function.update P i Q) j).eval (bondF τ (src j) (dst j) (W j)) =
      ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
        (P j).eval (bondF τ (src j) (dst j) (W j)) := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := by
    intro h
    apply (Finset.mem_filter.mp hj).2
    rw [h]
    exact hi
  rw [Function.update_of_ne hji]

/-! ## Section 4. The rule at a site with no single factor -/

/-- The open bond against polynomials of characters at a site. -/
theorem poly_site_open {κ : Type*} [DecidableEq κ] (Y : SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) :
    3 * ∫ x, χ (x * Y) * polyProd R Z P x ∂μH +
        ∑ g ∈ R, ∫ x, χ (x * Y) *
          ((X * derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x) ∂μH =
      2 * ∑ g ∈ R, χ ((Z g)⁻¹ * Y) *
        ∫ x, (derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x ∂μH := by
  have h0 : PolyRuleAt.{0} (fun τ ↦ χ (τ * Y)) 3 0 (fun U _ ↦ χ (U⁻¹ * Y)) R Z P :=
    polyRule_open Y R Z P
  have h := h0 Empty ∅ Empty.elim
  have e1 : ∫ x, restI (fun τ ↦ χ (τ * Y)) (∅ : Finset Empty) Empty.elim R Z P x ∂μH =
      ∫ x, χ (x * Y) * polyProd R Z P x ∂μH := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [restI, prodS, Finset.prod_empty, one_mul]
  have e2 : ∀ g ∈ R,
      ∫ x, restId (fun τ ↦ χ (τ * Y)) (∅ : Finset Empty) Empty.elim R Z P g x ∂μH =
        ∫ x, χ (x * Y) *
          ((X * derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x) ∂μH := by
    intro g _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [restId, prodS, Finset.prod_empty, one_mul]
  have e3 : ∀ g ∈ R,
      ∫ x, restGd (fun U _ ↦ χ (U⁻¹ * Y)) (∅ : Finset Empty) Empty.elim R Z P g x ∂μH =
        χ ((Z g)⁻¹ * Y) *
          ∫ x, (derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x ∂μH := by
    intro g _
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [restGd, prodS, Finset.prod_empty, one_mul]
  rw [e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.sum_empty, mul_zero, add_zero,
    zero_mul] at h
  exact h

/-- The closed bond against polynomials of characters at a site. -/
theorem poly_site_closed {κ : Type*} [DecidableEq κ] (W0 : SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) :
    4 * ∫ x, χ (x * W0 * x⁻¹ * W0⁻¹) * polyProd R Z P x ∂μH +
        ∑ g ∈ R, ∫ x, χ (x * W0 * x⁻¹ * W0⁻¹) *
          ((X * derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x) ∂μH =
      2 * χ W0 ^ 2 * ∫ x, polyProd R Z P x ∂μH +
        2 * ∑ g ∈ R, ∫ x, χ (x * (W0 * Z g * W0⁻¹)) *
          ((derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x) ∂μH := by
  have h0 : PolyRuleAt.{0} (fun τ ↦ χ (τ * W0 * τ⁻¹ * W0⁻¹)) 4 (2 * χ W0 ^ 2)
      (fun U τ ↦ χ (τ * (W0 * U * W0⁻¹))) R Z P := polyRule_closed W0 R Z P
  have h := h0 Empty ∅ Empty.elim
  have e1 : ∫ x, restI (fun τ ↦ χ (τ * W0 * τ⁻¹ * W0⁻¹)) (∅ : Finset Empty) Empty.elim R Z P x
      ∂μH = ∫ x, χ (x * W0 * x⁻¹ * W0⁻¹) * polyProd R Z P x ∂μH := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [restI, prodS, Finset.prod_empty, one_mul]
  have e2 : ∀ g ∈ R,
      ∫ x, restId (fun τ ↦ χ (τ * W0 * τ⁻¹ * W0⁻¹)) (∅ : Finset Empty) Empty.elim R Z P g x
        ∂μH = ∫ x, χ (x * W0 * x⁻¹ * W0⁻¹) *
          ((X * derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x) ∂μH := by
    intro g _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [restId, prodS, Finset.prod_empty, one_mul]
  have e0 : ∫ x, rest0 (∅ : Finset Empty) Empty.elim R Z P x ∂μH =
      ∫ x, polyProd R Z P x ∂μH := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [rest0, prodS, Finset.prod_empty, one_mul]
  have e3 : ∀ g ∈ R,
      ∫ x, restGd (fun U τ ↦ χ (τ * (W0 * U * W0⁻¹))) (∅ : Finset Empty) Empty.elim R Z P g x
        ∂μH = ∫ x, χ (x * (W0 * Z g * W0⁻¹)) *
          ((derivative (P g)).eval (χ (x * Z g)) * polyProd (R.erase g) Z P x) ∂μH := by
    intro g _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [restGd, prodS, Finset.prod_empty, one_mul]
  rw [e1, Finset.sum_congr rfl e2, e0, Finset.sum_congr rfl e3] at h
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.sum_empty, mul_zero,
    add_zero] at h
  exact h

/-! ## Section 5. The integral over the gauge member of one site -/

/-- The integral over the gauge member of `c`, for a bond that ends at `c` and starts at
another site. -/
theorem inner_poly_open {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group)
    (τ : Site3D M → SU2Group) :
    3 * ∫ x, bondF (Function.update τ c x) a c W0 *
          polyF P src dst W B (Function.update τ c x) ∂μH +
        ∑ i ∈ atF src dst B c, ∫ x, bondF (Function.update τ c x) a c W0 *
          polyF (Function.update P i (X * derivative (P i))) src dst W B
            (Function.update τ c x) ∂μH =
      2 * ∑ i ∈ atF src dst B c, ∫ x,
        bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
          polyF (Function.update P i (derivative (P i))) src dst W B
            (Function.update τ c x) ∂μH := by
  have e0 : (fun x : SU2Group ↦ bondF (Function.update τ c x) a c W0 *
      polyF P src dst W B (Function.update τ c x)) =
      fun x ↦ (χ (x * (W0⁻¹ * (τ a)⁻¹ * W0)) *
        polyProd (atF src dst B c)
          (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹) P x) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
          (P j).eval (bondF τ (src j) (dst j) (W j)) := by
    funext x
    rw [polyF_update P src dst W hne c τ x, bondF_update_end hca τ W0 x]
    ring
  have hX : ∀ i ∈ atF src dst B c, ∫ x, bondF (Function.update τ c x) a c W0 *
      polyF (Function.update P i (X * derivative (P i))) src dst W B
        (Function.update τ c x) ∂μH =
      (∫ x, χ (x * (W0⁻¹ * (τ a)⁻¹ * W0)) *
        ((X * derivative (P i)).eval
            (χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹))) *
          polyProd ((atF src dst B c).erase i)
            (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹) P x)
        ∂μH) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
          (P j).eval (bondF τ (src j) (dst j) (W j)) := by
    intro i hi
    have hip : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change bondF (Function.update τ c x) a c W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ c x) =
      χ (x * (W0⁻¹ * (τ a)⁻¹ * W0)) *
        ((X * derivative (P i)).eval
            (χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹))) *
          polyProd ((atF src dst B c).erase i)
            (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹) P x) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
          (P j).eval (bondF τ (src j) (dst j) (W j))
    rw [polyF_update (Function.update P i (X * derivative (P i))) src dst W hne c τ x,
      bondF_update_end hca τ W0 x, polyProd_update_mem hi,
      prod_off_update P src dst W B c hip]
    ring
  have hG : ∀ i ∈ atF src dst B c, ∫ x,
      bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
        polyF (Function.update P i (derivative (P i))) src dst W B
          (Function.update τ c x) ∂μH =
      (χ ((holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹)⁻¹ *
          (W0⁻¹ * (τ a)⁻¹ * W0)) *
        ∫ x, (derivative (P i)).eval
            (χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹))) *
          polyProd ((atF src dst B c).erase i)
            (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹) P x
          ∂μH) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
          (P j).eval (bondF τ (src j) (dst j) (W j)) := by
    intro i hi
    have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
    have hip : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
        polyF (Function.update P i (derivative (P i))) src dst W B (Function.update τ c x) =
      χ ((holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹)⁻¹ *
          (W0⁻¹ * (τ a)⁻¹ * W0)) *
        ((derivative (P i)).eval
            (χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹))) *
          polyProd ((atF src dst B c).erase i)
            (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹) P x) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
          (P j).eval (bondF τ (src j) (dst j) (W j))
    rw [polyF_update (Function.update P i (derivative (P i))) src dst W hne c τ x,
      polyProd_update_mem hi, prod_off_update P src dst W B c hip,
      bondF_update_off (Ne.symm hca) (othF_ne src dst (hne i hiB)) τ
        (W0 * holF src W c i) x, bondF_glue]
    ring
  have hs := poly_site_open (W0⁻¹ * (τ a)⁻¹ * W0) (atF src dst B c)
    (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹) P
  rw [e0, integral_mul_const, Finset.sum_congr rfl hX, Finset.sum_congr rfl hG,
    ← Finset.sum_mul, ← Finset.sum_mul]
  linear_combination (∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
    (P j).eval (bondF τ (src j) (dst j) (W j))) * hs

/-- The integral over the gauge member of `a`, for a bond that starts and ends at `a`. -/
theorem inner_poly_closed {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (a : Site3D M) (W0 : SU2Group)
    (τ : Site3D M → SU2Group) :
    4 * ∫ x, bondF (Function.update τ a x) a a W0 *
          polyF P src dst W B (Function.update τ a x) ∂μH +
        ∑ i ∈ atF src dst B a, ∫ x, bondF (Function.update τ a x) a a W0 *
          polyF (Function.update P i (X * derivative (P i))) src dst W B
            (Function.update τ a x) ∂μH =
      2 * χ W0 ^ 2 * ∫ x, polyF P src dst W B (Function.update τ a x) ∂μH +
        2 * ∑ i ∈ atF src dst B a, ∫ x,
          bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
            polyF (Function.update P i (derivative (P i))) src dst W B
              (Function.update τ a x) ∂μH := by
  have e0 : (fun x : SU2Group ↦ bondF (Function.update τ a x) a a W0 *
      polyF P src dst W B (Function.update τ a x)) =
      fun x ↦ (χ (x * W0 * x⁻¹ * W0⁻¹) *
        polyProd (atF src dst B a)
          (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) P x) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (P j).eval (bondF τ (src j) (dst j) (W j)) := by
    funext x
    rw [polyF_update P src dst W hne a τ x, bondF_update_self a τ W0 x]
    ring
  have eP : (fun x : SU2Group ↦ polyF P src dst W B (Function.update τ a x)) =
      fun x ↦ polyProd (atF src dst B a)
          (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) P x *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (P j).eval (bondF τ (src j) (dst j) (W j)) := by
    funext x
    rw [polyF_update P src dst W hne a τ x]
  have hX : ∀ i ∈ atF src dst B a, ∫ x, bondF (Function.update τ a x) a a W0 *
      polyF (Function.update P i (X * derivative (P i))) src dst W B
        (Function.update τ a x) ∂μH =
      (∫ x, χ (x * W0 * x⁻¹ * W0⁻¹) *
        ((X * derivative (P i)).eval
            (χ (x * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹))) *
          polyProd ((atF src dst B a).erase i)
            (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) P x)
        ∂μH) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (P j).eval (bondF τ (src j) (dst j) (W j)) := by
    intro i hi
    have hip : src i = a ∨ dst i = a := (Finset.mem_filter.mp hi).2
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change bondF (Function.update τ a x) a a W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ a x) =
      χ (x * W0 * x⁻¹ * W0⁻¹) *
        ((X * derivative (P i)).eval
            (χ (x * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹))) *
          polyProd ((atF src dst B a).erase i)
            (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) P x) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (P j).eval (bondF τ (src j) (dst j) (W j))
    rw [polyF_update (Function.update P i (X * derivative (P i))) src dst W hne a τ x,
      bondF_update_self a τ W0 x, polyProd_update_mem hi,
      prod_off_update P src dst W B a hip]
    ring
  have hG : ∀ i ∈ atF src dst B a, ∫ x,
      bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
        polyF (Function.update P i (derivative (P i))) src dst W B
          (Function.update τ a x) ∂μH =
      (∫ x, χ (x * (W0 * (holF src W a i * (τ (othF src dst a i))⁻¹ *
            (holF src W a i)⁻¹) * W0⁻¹)) *
        ((derivative (P i)).eval
            (χ (x * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹))) *
          polyProd ((atF src dst B a).erase i)
            (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) P x)
        ∂μH) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (P j).eval (bondF τ (src j) (dst j) (W j)) := by
    intro i hi
    have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
    have hip : src i = a ∨ dst i = a := (Finset.mem_filter.mp hi).2
    have eg : W0 * holF src W a i * (τ (othF src dst a i))⁻¹ * (W0 * holF src W a i)⁻¹ =
        W0 * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) * W0⁻¹ := by
      group
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
        polyF (Function.update P i (derivative (P i))) src dst W B (Function.update τ a x) =
      χ (x * (W0 * (holF src W a i * (τ (othF src dst a i))⁻¹ *
            (holF src W a i)⁻¹) * W0⁻¹)) *
        ((derivative (P i)).eval
            (χ (x * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹))) *
          polyProd ((atF src dst B a).erase i)
            (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) P x) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (P j).eval (bondF τ (src j) (dst j) (W j))
    rw [polyF_update (Function.update P i (derivative (P i))) src dst W hne a τ x,
      polyProd_update_mem hi, prod_off_update P src dst W B a hip,
      bondF_update_start (othF_ne src dst (hne i hiB)) τ (W0 * holF src W a i) x, eg]
    ring
  have hs := poly_site_closed W0 (atF src dst B a)
    (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) P
  rw [e0, integral_mul_const, eP, integral_mul_const, Finset.sum_congr rfl hX,
    Finset.sum_congr rfl hG, ← Finset.sum_mul, ← Finset.sum_mul]
  linear_combination (∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
    (P j).eval (bondF τ (src j) (dst j) (W j))) * hs

/-! ## Section 6. The two statements -/

/-- **The open bond.** For `c ≠ a`. -/
theorem TP_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group) :
    3 * TP P src dst W B a c W0 +
        ∑ i ∈ atF src dst B c,
          TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 =
      2 * ∑ i ∈ atF src dst B c,
        TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a c W0 * polyF P src dst W B τ :=
    (continuous_bondF a c W0).mul (continuous_polyF P src dst W B)
  have cX : ∀ i : ι, Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a c W0 * polyF (Function.update P i (X * derivative (P i))) src dst W B τ :=
    fun i ↦ (continuous_bondF a c W0).mul (continuous_polyF _ src dst W B)
  have cG : ∀ i : ι, Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a (othF src dst c i) (W0 * holF src W c i) *
        polyF (Function.update P i (derivative (P i))) src dst W B τ :=
    fun i ↦ (continuous_bondF _ _ _).mul (continuous_polyF _ src dst W B)
  have e : (fun τ : Site3D M → SU2Group ↦
      3 * (∫ x, bondF (Function.update τ c x) a c W0 *
          polyF P src dst W B (Function.update τ c x) ∂μH) +
        ∑ i ∈ atF src dst B c, ∫ x, bondF (Function.update τ c x) a c W0 *
          polyF (Function.update P i (X * derivative (P i))) src dst W B
            (Function.update τ c x) ∂μH) =
      fun τ ↦ 2 * ∑ i ∈ atF src dst B c, ∫ x,
        bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
          polyF (Function.update P i (derivative (P i))) src dst W B
            (Function.update τ c x) ∂μH := by
    funext τ
    exact inner_poly_open P src dst W hne hca W0 τ
  have iA : Integrable (fun τ : Site3D M → SU2Group ↦
      3 * (∫ x, bondF (Function.update τ c x) a c W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH)) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_const.mul (continuous_inner c c0))
  have iB : Integrable (fun τ : Site3D M → SU2Group ↦
      ∑ i ∈ atF src dst B c, ∫ x, bondF (Function.update τ c x) a c W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ c x) ∂μH) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site
      (continuous_finsetSum _ fun i _ ↦ continuous_inner c (cX i))
  have hsX : ∫ τ, ∑ i ∈ atF src dst B c, (∫ x, bondF (Function.update τ c x) a c W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) =
      ∑ i ∈ atF src dst B c, ∫ τ, (∫ x, bondF (Function.update τ c x) a c W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun i _ ↦
      integrable_of_continuous_site (continuous_inner c (cX i))
  have hsG : ∫ τ, ∑ i ∈ atF src dst B c, (∫ x,
        bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
          polyF (Function.update P i (derivative (P i))) src dst W B
            (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) =
      ∑ i ∈ atF src dst B c, ∫ τ, (∫ x,
        bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
          polyF (Function.update P i (derivative (P i))) src dst W B
            (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun i _ ↦
      integrable_of_continuous_site (continuous_inner c (cG i))
  have hX : ∀ i ∈ atF src dst B c,
      TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 =
        ∫ τ, (∫ x, bondF (Function.update τ c x) a c W0 *
          polyF (Function.update P i (X * derivative (P i))) src dst W B
            (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    fun i _ ↦ integral_site c (cX i)
  have hG : ∀ i ∈ atF src dst B c,
      TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) =
        ∫ τ, (∫ x,
          bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
            polyF (Function.update P i (derivative (P i))) src dst W B
              (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    fun i _ ↦ integral_site c (cG i)
  have h0 : TP P src dst W B a c W0 =
      ∫ τ, (∫ x, bondF (Function.update τ c x) a c W0 *
        polyF P src dst W B (Function.update τ c x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_site c c0
  rw [h0, Finset.sum_congr rfl hX, Finset.sum_congr rfl hG, ← integral_const_mul, ← hsX,
    ← integral_add iA iB, e, integral_const_mul, hsG]

/-- **The closed bond.** -/
theorem TP_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (a : Site3D M) (W0 : SU2Group) :
    4 * TP P src dst W B a a W0 +
        ∑ i ∈ atF src dst B a,
          TP (Function.update P i (X * derivative (P i))) src dst W B a a W0 =
      2 * χ W0 ^ 2 * PP P src dst W B +
        2 * ∑ i ∈ atF src dst B a,
          TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst a i)
            (W0 * holF src W a i) := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a a W0 * polyF P src dst W B τ :=
    (continuous_bondF a a W0).mul (continuous_polyF P src dst W B)
  have cP : Continuous fun τ : Site3D M → SU2Group ↦ polyF P src dst W B τ :=
    continuous_polyF P src dst W B
  have cX : ∀ i : ι, Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a a W0 * polyF (Function.update P i (X * derivative (P i))) src dst W B τ :=
    fun i ↦ (continuous_bondF a a W0).mul (continuous_polyF _ src dst W B)
  have cG : ∀ i : ι, Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a (othF src dst a i) (W0 * holF src W a i) *
        polyF (Function.update P i (derivative (P i))) src dst W B τ :=
    fun i ↦ (continuous_bondF _ _ _).mul (continuous_polyF _ src dst W B)
  have e : (fun τ : Site3D M → SU2Group ↦
      4 * (∫ x, bondF (Function.update τ a x) a a W0 *
          polyF P src dst W B (Function.update τ a x) ∂μH) +
        ∑ i ∈ atF src dst B a, ∫ x, bondF (Function.update τ a x) a a W0 *
          polyF (Function.update P i (X * derivative (P i))) src dst W B
            (Function.update τ a x) ∂μH) =
      fun τ ↦ 2 * χ W0 ^ 2 * (∫ x, polyF P src dst W B (Function.update τ a x) ∂μH) +
        2 * ∑ i ∈ atF src dst B a, ∫ x,
          bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
            polyF (Function.update P i (derivative (P i))) src dst W B
              (Function.update τ a x) ∂μH := by
    funext τ
    exact inner_poly_closed P src dst W hne a W0 τ
  have iA : Integrable (fun τ : Site3D M → SU2Group ↦
      4 * (∫ x, bondF (Function.update τ a x) a a W0 *
        polyF P src dst W B (Function.update τ a x) ∂μH)) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_const.mul (continuous_inner a c0))
  have iB : Integrable (fun τ : Site3D M → SU2Group ↦
      ∑ i ∈ atF src dst B a, ∫ x, bondF (Function.update τ a x) a a W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ a x) ∂μH) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site
      (continuous_finsetSum _ fun i _ ↦ continuous_inner a (cX i))
  have iC : Integrable (fun τ : Site3D M → SU2Group ↦
      2 * χ W0 ^ 2 * (∫ x, polyF P src dst W B (Function.update τ a x) ∂μH))
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_const.mul (continuous_inner a cP))
  have iD : Integrable (fun τ : Site3D M → SU2Group ↦
      2 * ∑ i ∈ atF src dst B a, ∫ x,
        bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
          polyF (Function.update P i (derivative (P i))) src dst W B
            (Function.update τ a x) ∂μH) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_inner a (cG i)))
  have hsX : ∫ τ, ∑ i ∈ atF src dst B a, (∫ x, bondF (Function.update τ a x) a a W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) =
      ∑ i ∈ atF src dst B a, ∫ τ, (∫ x, bondF (Function.update τ a x) a a W0 *
        polyF (Function.update P i (X * derivative (P i))) src dst W B
          (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun i _ ↦
      integrable_of_continuous_site (continuous_inner a (cX i))
  have hsG : ∫ τ, ∑ i ∈ atF src dst B a, (∫ x,
        bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
          polyF (Function.update P i (derivative (P i))) src dst W B
            (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) =
      ∑ i ∈ atF src dst B a, ∫ τ, (∫ x,
        bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
          polyF (Function.update P i (derivative (P i))) src dst W B
            (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun i _ ↦
      integrable_of_continuous_site (continuous_inner a (cG i))
  have hX : ∀ i ∈ atF src dst B a,
      TP (Function.update P i (X * derivative (P i))) src dst W B a a W0 =
        ∫ τ, (∫ x, bondF (Function.update τ a x) a a W0 *
          polyF (Function.update P i (X * derivative (P i))) src dst W B
            (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    fun i _ ↦ integral_site a (cX i)
  have hG : ∀ i ∈ atF src dst B a,
      TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst a i)
          (W0 * holF src W a i) =
        ∫ τ, (∫ x,
          bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
            polyF (Function.update P i (derivative (P i))) src dst W B
              (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    fun i _ ↦ integral_site a (cG i)
  have h0 : TP P src dst W B a a W0 =
      ∫ τ, (∫ x, bondF (Function.update τ a x) a a W0 *
        polyF P src dst W B (Function.update τ a x) ∂μH) ∂(siteHaar3D SU2Group M) :=
    integral_site a c0
  have hP : PP P src dst W B =
      ∫ τ, (∫ x, polyF P src dst W B (Function.update τ a x) ∂μH)
        ∂(siteHaar3D SU2Group M) :=
    integral_site a cP
  rw [h0, hP, Finset.sum_congr rfl hX, Finset.sum_congr rfl hG, ← integral_const_mul, ← hsX,
    ← integral_add iA iB, e, integral_add iC iD, integral_const_mul, integral_const_mul, hsG]

end

end Aperanton.PolynomialsOfTheBondsOfAFamily4D
