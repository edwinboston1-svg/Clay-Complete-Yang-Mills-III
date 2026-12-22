/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HaarIntegralOfAProductOfCharactersOnSU2ByItsFirstFactorAtEveryNumberOfFactors4D
import Aperanton.BondOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceOneSiteAtATime4D

/-!
# A family of bonds of SU(2) followed through the gauge members of the sites of the slice, at
every number of ends at a site

Namespace `Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D`.

`τ` is a gauge member at every site of the slice. An index `i` of a family carries two sites
`src i ≠ dst i`, a member `W i` of the group and a real coefficient `t i`; its factor is
`2 t i · bondF τ (src i) (dst i) (W i)`, with `bondF τ a c W = χ (τ a * W * (τ c)⁻¹ * W⁻¹)`.
Several indices may carry the same two sites: two bonds through one link are two indices. With
a finite set `B` of indices and the integrals over `τ` under the Haar measure at every site:

    PtF B = ∫ ∏_{i ∈ B} 2 t i (bond of i),
    TtF B a c W0 = ∫ bondF τ a c W0 ∏_{i ∈ B} 2 t i (bond of i).

* `PtF_empty`, `PtF_eq_TtF`: `PtF ∅ = 1`, and for `i ∈ B`, `PtF B` is `2 t i` times `TtF` of
  `B` less `i` with the bond of `i`.
* `TtF_open`: THE OPEN BOND. For `c ≠ a`: `TtF B a c W0` is `4 / (n + 3)` times the sum over
  the indices `i` of `B` at `c` of `t i · TtF (B less i) a (the other site of i)
  (W0 · the member along i)`, `n` the number of those indices. No bound on `n` is asked.
* `TtF_closed`: THE CLOSED BOND. `TtF B a a W0` is `4 / (n + 4)` times
  `χ W0 ^ 2 / 2 · PtF B` plus the same sum.
* `PtF_TtF_nonneg`: for coefficients `t i ≥ 0` on `B`: `PtF B ≥ 0` and `TtF B a c W0 ≥ 0`.
* `TtF_le`: with the factors `4 / (n + 3)` and `4 / (n + 4)` left out:
  `TtF B a c W0 ≤ [c = a] χ W0 ^ 2 / 2 · PtF B + ∑ t i · TtF (B less i) …`.
* `Pt_eq_PtF`, `Tt_eq_TtF`: the two integrals of a set of links are those of the family of the
  links with one coefficient.
* `prodF_copies`, `PtF_copies`, `integral_prod_pow_nonneg`: with the indices `(e, k)`,
  `k < m e`, the product of the family is `∏_e (2 t · linkF V τ e) ^ m e`, and the integral over
  the gauge members of this product of powers is not negative for `t ≥ 0`.

The proofs integrate over the gauge member of the site `c` alone, with the two site integrals at
every number of factors.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.SiteIntegralOfCharactersOfSU2AtEveryNumberOfFactors4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The indices at a site -/

/-- The other site of an index at a site. -/
def othF {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) (c : Site3D M) (i : ι) :
    Site3D M :=
  if src i = c then dst i else src i

/-- The member of the group along an index, walked from a site. -/
def holF {M : Fin 3 → ℕ} {ι : Type*} (src : ι → Site3D M) (W : ι → SU2Group) (c : Site3D M)
    (i : ι) : SU2Group :=
  if src i = c then W i else (W i)⁻¹

/-- The indices of a set at a site. -/
def atF {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) (B : Finset ι) (c : Site3D M) :
    Finset ι :=
  B.filter fun i ↦ src i = c ∨ dst i = c

theorem othF_base {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) {c : Site3D M} {i : ι}
    (h : src i = c) : othF src dst c i = dst i := by
  unfold othF
  simp [h]

theorem othF_far {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) {c : Site3D M} {i : ι}
    (h : src i ≠ c) : othF src dst c i = src i := by
  unfold othF
  simp [h]

theorem holF_base {M : Fin 3 → ℕ} {ι : Type*} (src : ι → Site3D M) (W : ι → SU2Group)
    {c : Site3D M} {i : ι} (h : src i = c) : holF src W c i = W i := by
  unfold holF
  simp [h]

theorem holF_far {M : Fin 3 → ℕ} {ι : Type*} (src : ι → Site3D M) (W : ι → SU2Group)
    {c : Site3D M} {i : ι} (h : src i ≠ c) : holF src W c i = (W i)⁻¹ := by
  unfold holF
  simp [h]

/-- The other site of an index with two different sites is not the site. -/
theorem othF_ne {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) {c : Site3D M} {i : ι}
    (hi : src i ≠ dst i) : othF src dst c i ≠ c := by
  by_cases h1 : src i = c
  · rw [othF_base src dst h1]
    exact fun h ↦ hi (h1.trans h.symm)
  · rw [othF_far src dst h1]
    exact h1

theorem atF_erase {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    (B : Finset ι) (c : Site3D M) (i : ι) :
    atF src dst (B.erase i) c = (atF src dst B c).erase i := by
  unfold atF
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

theorem filter_not_erase_F {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι]
    (src dst : ι → Site3D M) (B : Finset ι) (c : Site3D M) {i : ι}
    (hi : src i = c ∨ dst i = c) :
    (B.erase i).filter (fun j ↦ ¬(src j = c ∨ dst j = c)) =
      B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun h ↦ h2 ?_, h1⟩, h2⟩
    rw [h]
    exact hi

/-! ## Section 2. A change of the gauge member of one site -/

/-- The bond of an index at the site `c` as a character of the gauge member of `c` times a
member of the group free of it. -/
theorem bond_update_at {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M)
    (W : ι → SU2Group) (τ : Site3D M → SU2Group) {c : Site3D M} {i : ι}
    (hi : src i ≠ dst i) (hat : src i = c ∨ dst i = c) (x : SU2Group) :
    bondF (Function.update τ c x) (src i) (dst i) (W i) =
      χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹)) := by
  by_cases h1 : src i = c
  · have h2 : dst i ≠ c := fun h ↦ hi (h1.trans h.symm)
    rw [othF_base src dst h1, holF_base src W h1, h1]
    exact bondF_update_start h2 τ (W i) x
  · have h2 : dst i = c := hat.resolve_left h1
    rw [othF_far src dst h1, holF_far src W h1, h2,
      bondF_update_end (Ne.symm h1) τ (W i) x, inv_inv]

/-! ## Section 3. The product over the indices and its split at a site -/

/-- The product over a set of indices of `2 t i` times the bond of the index. -/
def prodF {M : Fin 3 → ℕ} {ι : Type*} (t : ι → ℝ) (src dst : ι → Site3D M)
    (W : ι → SU2Group) (B : Finset ι) (τ : Site3D M → SU2Group) : ℝ :=
  ∏ i ∈ B, (2 * t i * bondF τ (src i) (dst i) (W i))

theorem continuous_prodF {M : Fin 3 → ℕ} {ι : Type*} (t : ι → ℝ) (src dst : ι → Site3D M)
    (W : ι → SU2Group) (B : Finset ι) :
    Continuous fun τ : Site3D M → SU2Group ↦ prodF t src dst W B τ := by
  unfold prodF
  exact continuous_finsetProd B fun i _ ↦
    continuous_const.mul (continuous_bondF (src i) (dst i) (W i))

/-- The product over the indices after a change of the gauge member of `c`: the indices at `c`
as characters of the new member, the other indices as they were. -/
theorem prodF_update {M : Fin 3 → ℕ} {ι : Type*} (t : ι → ℝ) (src dst : ι → Site3D M)
    (W : ι → SU2Group) {B : Finset ι} (hne : ∀ i ∈ B, src i ≠ dst i) (c : Site3D M)
    (τ : Site3D M → SU2Group) (x : SU2Group) :
    prodF t src dst W B (Function.update τ c x) =
      (∏ i ∈ atF src dst B c, (2 * t i *
        χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹)))) *
        ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
          (2 * t i * bondF τ (src i) (dst i) (W i)) := by
  have hA : ∏ i ∈ B.filter (fun i ↦ src i = c ∨ dst i = c),
      (2 * t i * bondF (Function.update τ c x) (src i) (dst i) (W i)) =
      ∏ i ∈ B.filter (fun i ↦ src i = c ∨ dst i = c), (2 * t i *
        χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹))) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [bond_update_at src dst W τ (hne i (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hi).2 x]
  have hB : ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
      (2 * t i * bondF (Function.update τ c x) (src i) (dst i) (W i)) =
      ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
        (2 * t i * bondF τ (src i) (dst i) (W i)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have h := (Finset.mem_filter.mp hi).2
      rw [bondF_update_off (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr h2)) τ (W i) x]
  unfold prodF atF
  rw [← Finset.prod_filter_mul_prod_filter_not B (fun i ↦ src i = c ∨ dst i = c)
    (fun i ↦ 2 * t i * bondF (Function.update τ c x) (src i) (dst i) (W i)), hA, hB]

/-! ## Section 4. The site integrals with the coefficients -/

/-- The open bond with the coefficients. -/
theorem integral_coef_first {ι : Type*} [DecidableEq ι] (t : ι → ℝ) (Y : SU2Group)
    (S : Finset ι) (X : ι → SU2Group) :
    ∫ x, χ (x * Y) * ∏ f ∈ S, (2 * t f * χ (x * X f)) ∂μH =
      4 / ((S.card : ℝ) + 3) * ∑ f ∈ S, t f * (χ ((X f)⁻¹ * Y) *
        ∫ x, ∏ j ∈ S.erase f, (2 * t j * χ (x * X j)) ∂μH) := by
  have eL : (fun x : SU2Group ↦ χ (x * Y) * ∏ f ∈ S, (2 * t f * χ (x * X f))) =
      fun x ↦ (∏ g ∈ S, (2 * t g)) * (χ (x * Y) * ∏ f ∈ S, χ (x * X f)) := by
    funext x
    rw [Finset.prod_mul_distrib]
    ring
  have eR : ∀ f, (fun x : SU2Group ↦ ∏ j ∈ S.erase f, (2 * t j * χ (x * X j))) =
      fun x ↦ (∏ j ∈ S.erase f, (2 * t j)) * ∏ j ∈ S.erase f, χ (x * X j) := by
    intro f
    funext x
    rw [Finset.prod_mul_distrib]
  rw [eL, integral_const_mul, integral_chi_first_all Y S X, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [eR f, integral_const_mul, ← Finset.mul_prod_erase S (fun g ↦ 2 * t g) hf]
  ring

/-- The closed bond with the coefficients. -/
theorem integral_coef_closed {ι : Type*} [DecidableEq ι] (t : ι → ℝ) (W0 : SU2Group)
    (S : Finset ι) (X : ι → SU2Group) :
    ∫ x, χ (x * W0 * x⁻¹ * W0⁻¹) * ∏ f ∈ S, (2 * t f * χ (x * X f)) ∂μH =
      4 / ((S.card : ℝ) + 4) * (χ W0 ^ 2 / 2 * ∫ x, ∏ f ∈ S, (2 * t f * χ (x * X f)) ∂μH +
        ∑ f ∈ S, t f * ∫ x, χ (x * (W0 * X f * W0⁻¹)) *
          ∏ j ∈ S.erase f, (2 * t j * χ (x * X j)) ∂μH) := by
  have eL : (fun x : SU2Group ↦ χ (x * W0 * x⁻¹ * W0⁻¹) *
      ∏ f ∈ S, (2 * t f * χ (x * X f))) =
      fun x ↦ (∏ g ∈ S, (2 * t g)) *
        (χ (x * W0 * x⁻¹ * W0⁻¹) * ∏ f ∈ S, χ (x * X f)) := by
    funext x
    rw [Finset.prod_mul_distrib]
    ring
  have eI : ∫ x, ∏ f ∈ S, (2 * t f * χ (x * X f)) ∂μH =
      (∏ g ∈ S, (2 * t g)) * ∫ x, ∏ f ∈ S, χ (x * X f) ∂μH := by
    have e : (fun x : SU2Group ↦ ∏ f ∈ S, (2 * t f * χ (x * X f))) =
        fun x ↦ (∏ g ∈ S, (2 * t g)) * ∏ f ∈ S, χ (x * X f) := by
      funext x
      rw [Finset.prod_mul_distrib]
    rw [e, integral_const_mul]
  have eJ : ∀ f ∈ S, t f * ∫ x, χ (x * (W0 * X f * W0⁻¹)) *
      ∏ j ∈ S.erase f, (2 * t j * χ (x * X j)) ∂μH =
      (∏ g ∈ S, (2 * t g)) * (1 / 2 * ∫ x, χ (x * (W0 * X f * W0⁻¹)) *
        ∏ j ∈ S.erase f, χ (x * X j) ∂μH) := by
    intro f hf
    have e : (fun x : SU2Group ↦ χ (x * (W0 * X f * W0⁻¹)) *
        ∏ j ∈ S.erase f, (2 * t j * χ (x * X j))) =
        fun x ↦ (∏ j ∈ S.erase f, (2 * t j)) * (χ (x * (W0 * X f * W0⁻¹)) *
          ∏ j ∈ S.erase f, χ (x * X j)) := by
      funext x
      rw [Finset.prod_mul_distrib]
      ring
    rw [e, integral_const_mul, ← Finset.mul_prod_erase S (fun g ↦ 2 * t g) hf]
    ring
  have eS : ∑ f ∈ S, t f * ∫ x, χ (x * (W0 * X f * W0⁻¹)) *
      ∏ j ∈ S.erase f, (2 * t j * χ (x * X j)) ∂μH =
      (∏ g ∈ S, (2 * t g)) * ∑ f ∈ S, 1 / 2 * ∫ x, χ (x * (W0 * X f * W0⁻¹)) *
        ∏ j ∈ S.erase f, χ (x * X j) ∂μH := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl eJ
  rw [eL, integral_const_mul, integral_chi_closed_all W0 S X, eI, eS]
  ring

/-! ## Section 5. The integral over the gauge member of one site -/

/-- The integral over the gauge member of `c`, for a bond that ends at `c` and starts at
another site. -/
theorem inner_open_F {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group)
    (τ : Site3D M → SU2Group) :
    ∫ x, bondF (Function.update τ c x) a c W0 *
        prodF t src dst W B (Function.update τ c x) ∂μH =
      4 / (((atF src dst B c).card : ℝ) + 3) * ∑ i ∈ atF src dst B c,
        t i * ∫ x, bondF (Function.update τ c x) a (othF src dst c i)
            (W0 * holF src W c i) *
          prodF t src dst W (B.erase i) (Function.update τ c x) ∂μH := by
  have eL : (fun x : SU2Group ↦ bondF (Function.update τ c x) a c W0 *
      prodF t src dst W B (Function.update τ c x)) =
      fun x ↦ (χ (x * (W0⁻¹ * (τ a)⁻¹ * W0)) *
        ∏ i ∈ atF src dst B c, (2 * t i *
          χ (x * (holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹)))) *
        ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
          (2 * t i * bondF τ (src i) (dst i) (W i)) := by
    funext x
    rw [prodF_update t src dst W hne c τ x, bondF_update_end hca τ W0 x]
    ring
  have eR : ∀ i ∈ atF src dst B c,
      ∫ x, bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
        prodF t src dst W (B.erase i) (Function.update τ c x) ∂μH =
      χ ((holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹)⁻¹ *
          (W0⁻¹ * (τ a)⁻¹ * W0)) *
        (∫ x, ∏ j ∈ (atF src dst B c).erase i, (2 * t j *
          χ (x * (holF src W c j * (τ (othF src dst c j))⁻¹ * (holF src W c j)⁻¹))) ∂μH) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
          (2 * t j * bondF τ (src j) (dst j) (W j)) := by
    intro i hi
    have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
    have hip : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
    have hne' : ∀ j ∈ B.erase i, src j ≠ dst j :=
      fun j hj ↦ hne j (Finset.mem_of_mem_erase hj)
    have e : (fun x : SU2Group ↦
        bondF (Function.update τ c x) a (othF src dst c i) (W0 * holF src W c i) *
          prodF t src dst W (B.erase i) (Function.update τ c x)) =
        fun x ↦ χ ((holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹)⁻¹ *
            (W0⁻¹ * (τ a)⁻¹ * W0)) *
          ((∏ j ∈ (atF src dst B c).erase i, (2 * t j *
            χ (x * (holF src W c j * (τ (othF src dst c j))⁻¹ * (holF src W c j)⁻¹)))) *
          ∏ j ∈ B.filter (fun j ↦ ¬(src j = c ∨ dst j = c)),
            (2 * t j * bondF τ (src j) (dst j) (W j))) := by
      funext x
      rw [prodF_update t src dst W hne' c τ x, atF_erase, filter_not_erase_F src dst B c hip,
        bondF_update_off (Ne.symm hca) (othF_ne src dst (hne i hiB)) τ
          (W0 * holF src W c i) x, bondF_glue]
    rw [e, integral_const_mul, integral_mul_const]
    ring
  rw [eL, integral_mul_const,
    integral_coef_first t (W0⁻¹ * (τ a)⁻¹ * W0) (atF src dst B c)
      (fun i ↦ holF src W c i * (τ (othF src dst c i))⁻¹ * (holF src W c i)⁻¹),
    mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eR i hi]
  ring

/-- The integral over the gauge member of `a`, for a bond that starts and ends at `a`. -/
theorem inner_closed_F {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (a : Site3D M) (W0 : SU2Group)
    (τ : Site3D M → SU2Group) :
    ∫ x, bondF (Function.update τ a x) a a W0 *
        prodF t src dst W B (Function.update τ a x) ∂μH =
      4 / (((atF src dst B a).card : ℝ) + 4) *
        (χ W0 ^ 2 / 2 * ∫ x, prodF t src dst W B (Function.update τ a x) ∂μH +
          ∑ i ∈ atF src dst B a,
            t i * ∫ x, bondF (Function.update τ a x) a (othF src dst a i)
                (W0 * holF src W a i) *
              prodF t src dst W (B.erase i) (Function.update τ a x) ∂μH) := by
  have eL : (fun x : SU2Group ↦ bondF (Function.update τ a x) a a W0 *
      prodF t src dst W B (Function.update τ a x)) =
      fun x ↦ (χ (x * W0 * x⁻¹ * W0⁻¹) *
        ∏ i ∈ atF src dst B a, (2 * t i *
          χ (x * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹)))) *
        ∏ i ∈ B.filter (fun i ↦ ¬(src i = a ∨ dst i = a)),
          (2 * t i * bondF τ (src i) (dst i) (W i)) := by
    funext x
    rw [prodF_update t src dst W hne a τ x, bondF_update_self a τ W0 x]
    ring
  have eP : ∫ x, prodF t src dst W B (Function.update τ a x) ∂μH =
      (∫ x, ∏ i ∈ atF src dst B a, (2 * t i *
        χ (x * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹))) ∂μH) *
        ∏ i ∈ B.filter (fun i ↦ ¬(src i = a ∨ dst i = a)),
          (2 * t i * bondF τ (src i) (dst i) (W i)) := by
    have e : (fun x : SU2Group ↦ prodF t src dst W B (Function.update τ a x)) =
        fun x ↦ (∏ i ∈ atF src dst B a, (2 * t i *
          χ (x * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹)))) *
          ∏ i ∈ B.filter (fun i ↦ ¬(src i = a ∨ dst i = a)),
            (2 * t i * bondF τ (src i) (dst i) (W i)) := by
      funext x
      rw [prodF_update t src dst W hne a τ x]
    rw [e, integral_mul_const]
  have eR : ∀ i ∈ atF src dst B a,
      ∫ x, bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
        prodF t src dst W (B.erase i) (Function.update τ a x) ∂μH =
      (∫ x, χ (x * (W0 * (holF src W a i * (τ (othF src dst a i))⁻¹ *
            (holF src W a i)⁻¹) * W0⁻¹)) *
          ∏ j ∈ (atF src dst B a).erase i, (2 * t j *
            χ (x * (holF src W a j * (τ (othF src dst a j))⁻¹ *
              (holF src W a j)⁻¹))) ∂μH) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (2 * t j * bondF τ (src j) (dst j) (W j)) := by
    intro i hi
    have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
    have hip : src i = a ∨ dst i = a := (Finset.mem_filter.mp hi).2
    have hne' : ∀ j ∈ B.erase i, src j ≠ dst j :=
      fun j hj ↦ hne j (Finset.mem_of_mem_erase hj)
    have e : (fun x : SU2Group ↦
        bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
          prodF t src dst W (B.erase i) (Function.update τ a x)) =
        fun x ↦ (χ (x * (W0 * (holF src W a i * (τ (othF src dst a i))⁻¹ *
            (holF src W a i)⁻¹) * W0⁻¹)) *
          ∏ j ∈ (atF src dst B a).erase i, (2 * t j *
            χ (x * (holF src W a j * (τ (othF src dst a j))⁻¹ * (holF src W a j)⁻¹)))) *
          ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
            (2 * t j * bondF τ (src j) (dst j) (W j)) := by
      funext x
      rw [prodF_update t src dst W hne' a τ x, atF_erase, filter_not_erase_F src dst B a hip,
        bondF_update_start (othF_ne src dst (hne i hiB)) τ (W0 * holF src W a i) x]
      have eg : W0 * holF src W a i * (τ (othF src dst a i))⁻¹ * (W0 * holF src W a i)⁻¹ =
          W0 * (holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹) * W0⁻¹ := by
        group
      rw [eg]
      ring
    rw [e, integral_mul_const]
  have hsum : ∑ i ∈ atF src dst B a,
      t i * ∫ x, bondF (Function.update τ a x) a (othF src dst a i) (W0 * holF src W a i) *
        prodF t src dst W (B.erase i) (Function.update τ a x) ∂μH =
      (∑ i ∈ atF src dst B a, t i * ∫ x,
        χ (x * (W0 * (holF src W a i * (τ (othF src dst a i))⁻¹ *
            (holF src W a i)⁻¹) * W0⁻¹)) *
          ∏ j ∈ (atF src dst B a).erase i, (2 * t j *
            χ (x * (holF src W a j * (τ (othF src dst a j))⁻¹ *
              (holF src W a j)⁻¹))) ∂μH) *
        ∏ j ∈ B.filter (fun j ↦ ¬(src j = a ∨ dst j = a)),
          (2 * t j * bondF τ (src j) (dst j) (W j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [eR i hi]
    ring
  rw [eL, integral_mul_const,
    integral_coef_closed t W0 (atF src dst B a)
      (fun i ↦ holF src W a i * (τ (othF src dst a i))⁻¹ * (holF src W a i)⁻¹),
    eP, hsum]
  ring

/-! ## Section 6. The two integrals and their recursion -/

/-- The integral over the gauge members of the product over a set of indices. -/
def PtF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) : ℝ :=
  ∫ τ, prodF t src dst W B τ ∂(siteHaar3D SU2Group M)

/-- The integral over the gauge members of a bond times the product over a set of indices. -/
def TtF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M)
    (W0 : SU2Group) : ℝ :=
  ∫ τ, bondF τ a c W0 * prodF t src dst W B τ ∂(siteHaar3D SU2Group M)

theorem PtF_empty {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) :
    PtF t src dst W (∅ : Finset ι) = 1 := by
  unfold PtF prodF
  simp

theorem PtF_eq_TtF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) :
    PtF t src dst W B =
      2 * t i * TtF t src dst W (B.erase i) (src i) (dst i) (W i) := by
  unfold PtF TtF prodF
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change ∏ j ∈ B, (2 * t j * bondF τ (src j) (dst j) (W j)) =
    2 * t i * (bondF τ (src i) (dst i) (W i) *
      ∏ j ∈ B.erase i, (2 * t j * bondF τ (src j) (dst j) (W j)))
  rw [← Finset.mul_prod_erase B (fun j ↦ 2 * t j * bondF τ (src j) (dst j) (W j)) hi]
  ring

/-- **The open bond.** For `c ≠ a`, at every number of indices at `c`. -/
theorem TtF_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group) :
    TtF t src dst W B a c W0 = 4 / (((atF src dst B c).card : ℝ) + 3) *
      ∑ i ∈ atF src dst B c,
        t i * TtF t src dst W (B.erase i) a (othF src dst c i) (W0 * holF src W c i) := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a c W0 * prodF t src dst W B τ :=
    (continuous_bondF a c W0).mul (continuous_prodF t src dst W B)
  have cf : ∀ i : ι, Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a (othF src dst c i) (W0 * holF src W c i) *
        prodF t src dst W (B.erase i) τ :=
    fun i ↦ (continuous_bondF _ _ _).mul (continuous_prodF t src dst W _)
  have e : (fun τ : Site3D M → SU2Group ↦
      ∫ x, bondF (Function.update τ c x) a c W0 *
        prodF t src dst W B (Function.update τ c x) ∂μH) =
      fun τ ↦ 4 / (((atF src dst B c).card : ℝ) + 3) * ∑ i ∈ atF src dst B c,
        t i * ∫ x, bondF (Function.update τ c x) a (othF src dst c i)
            (W0 * holF src W c i) *
          prodF t src dst W (B.erase i) (Function.update τ c x) ∂μH := by
    funext τ
    exact inner_open_F t src dst W hne hca W0 τ
  have hs : ∫ τ, ∑ i ∈ atF src dst B c,
      t i * (∫ x, bondF (Function.update τ c x) a (othF src dst c i)
          (W0 * holF src W c i) *
        prodF t src dst W (B.erase i) (Function.update τ c x) ∂μH)
        ∂(siteHaar3D SU2Group M) =
      ∑ i ∈ atF src dst B c, ∫ τ,
        t i * (∫ x, bondF (Function.update τ c x) a (othF src dst c i)
            (W0 * holF src W c i) *
          prodF t src dst W (B.erase i) (Function.update τ c x) ∂μH)
          ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun i _ ↦
      integrable_of_continuous_site (continuous_const.mul (continuous_inner c (cf i)))
  unfold TtF
  rw [integral_site c c0, e, integral_const_mul, hs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact (integral_site c (cf i)).symm

/-- **The closed bond.** At every number of indices at `a`. -/
theorem TtF_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (a : Site3D M) (W0 : SU2Group) :
    TtF t src dst W B a a W0 = 4 / (((atF src dst B a).card : ℝ) + 4) *
      (χ W0 ^ 2 / 2 * PtF t src dst W B +
        ∑ i ∈ atF src dst B a,
          t i * TtF t src dst W (B.erase i) a (othF src dst a i) (W0 * holF src W a i)) := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a a W0 * prodF t src dst W B τ :=
    (continuous_bondF a a W0).mul (continuous_prodF t src dst W B)
  have cP : Continuous fun τ : Site3D M → SU2Group ↦ prodF t src dst W B τ :=
    continuous_prodF t src dst W B
  have cf : ∀ i : ι, Continuous fun τ : Site3D M → SU2Group ↦
      bondF τ a (othF src dst a i) (W0 * holF src W a i) *
        prodF t src dst W (B.erase i) τ :=
    fun i ↦ (continuous_bondF _ _ _).mul (continuous_prodF t src dst W _)
  have e : (fun τ : Site3D M → SU2Group ↦
      ∫ x, bondF (Function.update τ a x) a a W0 *
        prodF t src dst W B (Function.update τ a x) ∂μH) =
      fun τ ↦ 4 / (((atF src dst B a).card : ℝ) + 4) *
        (χ W0 ^ 2 / 2 * ∫ x, prodF t src dst W B (Function.update τ a x) ∂μH +
          ∑ i ∈ atF src dst B a,
            t i * ∫ x, bondF (Function.update τ a x) a (othF src dst a i)
                (W0 * holF src W a i) *
              prodF t src dst W (B.erase i) (Function.update τ a x) ∂μH) := by
    funext τ
    exact inner_closed_F t src dst W hne a W0 τ
  have i1 : Integrable (fun τ : Site3D M → SU2Group ↦
      χ W0 ^ 2 / 2 * ∫ x, prodF t src dst W B (Function.update τ a x) ∂μH)
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_const.mul (continuous_inner a cP))
  have i2 : Integrable (fun τ : Site3D M → SU2Group ↦ ∑ i ∈ atF src dst B a,
      t i * ∫ x, bondF (Function.update τ a x) a (othF src dst a i)
          (W0 * holF src W a i) *
        prodF t src dst W (B.erase i) (Function.update τ a x) ∂μH)
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_inner a (cf i)))
  have hs : ∫ τ, ∑ i ∈ atF src dst B a,
      t i * (∫ x, bondF (Function.update τ a x) a (othF src dst a i)
          (W0 * holF src W a i) *
        prodF t src dst W (B.erase i) (Function.update τ a x) ∂μH)
        ∂(siteHaar3D SU2Group M) =
      ∑ i ∈ atF src dst B a, ∫ τ,
        t i * (∫ x, bondF (Function.update τ a x) a (othF src dst a i)
            (W0 * holF src W a i) *
          prodF t src dst W (B.erase i) (Function.update τ a x) ∂μH)
          ∂(siteHaar3D SU2Group M) :=
    integral_finsetSum _ fun i _ ↦
      integrable_of_continuous_site (continuous_const.mul (continuous_inner a (cf i)))
  unfold TtF PtF
  rw [integral_site a c0, e, integral_const_mul, integral_add i1 i2, integral_const_mul, hs,
    ← integral_site a cP]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact (integral_site a (cf i)).symm

/-! ## Section 7. The signs, and the recursion with the factors left out -/

/-- **The two integrals are not negative.** For coefficients that are not negative on the set
and two different sites at every index of it. -/
theorem PtF_TtF_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) :
    ∀ n : ℕ, ∀ B : Finset ι, B.card = n → (∀ i ∈ B, 0 ≤ t i) → (∀ i ∈ B, src i ≠ dst i) →
      0 ≤ PtF t src dst W B ∧
        ∀ (a c : Site3D M) (W0 : SU2Group), 0 ≤ TtF t src dst W B a c W0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB ht hne
    have hP : 0 ≤ PtF t src dst W B := by
      by_cases hemp : B = ∅
      · rw [hemp, PtF_empty]
        norm_num
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        rw [PtF_eq_TtF t src dst W hi]
        have hc : (B.erase i).card < n := by
          have := Finset.card_erase_add_one hi
          omega
        exact mul_nonneg (mul_nonneg (by norm_num) (ht i hi))
          ((ih _ hc (B.erase i) rfl (fun j hj ↦ ht j (Finset.mem_of_mem_erase hj))
            (fun j hj ↦ hne j (Finset.mem_of_mem_erase hj))).2 _ _ _)
    refine ⟨hP, ?_⟩
    intro a c W0
    have hsum : ∀ i ∈ atF src dst B c,
        0 ≤ t i * TtF t src dst W (B.erase i) a (othF src dst c i)
          (W0 * holF src W c i) := by
      intro i hi
      have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
      have hc : (B.erase i).card < n := by
        have := Finset.card_erase_add_one hiB
        omega
      exact mul_nonneg (ht i hiB)
        ((ih _ hc (B.erase i) rfl (fun j hj ↦ ht j (Finset.mem_of_mem_erase hj))
          (fun j hj ↦ hne j (Finset.mem_of_mem_erase hj))).2 _ _ _)
    by_cases hca : c = a
    · subst hca
      rw [TtF_closed t src dst W hne c W0]
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (by positivity) hP) (Finset.sum_nonneg hsum))
    · rw [TtF_open t src dst W hne hca W0]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg hsum)

theorem PtF_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (ht : ∀ i ∈ B, 0 ≤ t i) (hne : ∀ i ∈ B, src i ≠ dst i) : 0 ≤ PtF t src dst W B :=
  (PtF_TtF_nonneg t src dst W _ B rfl ht hne).1

theorem TtF_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (ht : ∀ i ∈ B, 0 ≤ t i) (hne : ∀ i ∈ B, src i ≠ dst i) (a c : Site3D M)
    (W0 : SU2Group) : 0 ≤ TtF t src dst W B a c W0 :=
  (PtF_TtF_nonneg t src dst W _ B rfl ht hne).2 a c W0

/-- **The recursion with the factors left out.** -/
theorem TtF_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (ht : ∀ i ∈ B, 0 ≤ t i) (hne : ∀ i ∈ B, src i ≠ dst i) (a c : Site3D M)
    (W0 : SU2Group) :
    TtF t src dst W B a c W0 ≤
      (if c = a then χ W0 ^ 2 / 2 * PtF t src dst W B else 0) +
        ∑ i ∈ atF src dst B c,
          t i * TtF t src dst W (B.erase i) a (othF src dst c i) (W0 * holF src W c i) := by
  have hP : 0 ≤ PtF t src dst W B := PtF_nonneg t src dst W ht hne
  have hsum : 0 ≤ ∑ i ∈ atF src dst B c,
      t i * TtF t src dst W (B.erase i) a (othF src dst c i) (W0 * holF src W c i) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
    exact mul_nonneg (ht i hiB)
      (TtF_nonneg t src dst W (fun j hj ↦ ht j (Finset.mem_of_mem_erase hj))
        (fun j hj ↦ hne j (Finset.mem_of_mem_erase hj)) _ _ _)
  by_cases hca : c = a
  · simp only [eq_true hca, ↓reduceIte]
    subst hca
    rw [TtF_closed t src dst W hne c W0]
    have hk : 4 / (((atF src dst B c).card : ℝ) + 4) ≤ 1 := by
      have h0 : (0 : ℝ) ≤ ((atF src dst B c).card : ℝ) := Nat.cast_nonneg _
      rw [div_le_one (by linarith)]
      linarith
    exact mul_le_of_le_one_left (add_nonneg (mul_nonneg (by positivity) hP) hsum) hk
  · simp only [eq_false hca, ↓reduceIte, zero_add]
    rw [TtF_open t src dst W hne hca W0]
    by_cases h0 : (atF src dst B c).card = 0
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · have hk : 4 / (((atF src dst B c).card : ℝ) + 3) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ ((atF src dst B c).card : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        rw [div_le_one (by linarith)]
        linarith
      exact mul_le_of_le_one_left hsum hk

/-! ## Section 8. The family of the links, and the copies of the links -/

/-- The product over a set of links is the product of the family of the links with one
coefficient. -/
theorem prodLink_eq_prodF {M : Fin 3 → ℕ} (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (τ : Site3D M → SU2Group) :
    prodLink t V A τ = prodF (fun _ ↦ t) (fun e : Link3D M ↦ e.1) far V A τ := rfl

theorem Pt_eq_PtF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) :
    Pt t V A = PtF (fun _ ↦ t) (fun e : Link3D M ↦ e.1) far V A := rfl

theorem Tt_eq_TtF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) (a c : Site3D M) (W0 : SU2Group) :
    Tt t V A a c W0 =
      2 * t * TtF (fun _ ↦ t) (fun e : Link3D M ↦ e.1) far V A a c W0 := by
  unfold Tt TtF
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change 2 * t * bondF τ a c W0 * prodLink t V A τ =
    2 * t * (bondF τ a c W0 * prodF (fun _ ↦ t) (fun e : Link3D M ↦ e.1) far V A τ)
  rw [prodLink_eq_prodF]
  ring

/-- The copies of the links: the index `(e, k)` is the `k`-th bond through the link `e`, for
`k` below the multiplicity of `e`. -/
def copies {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (m : Link3D M → ℕ) :
    Finset (Link3D M × ℕ) :=
  (Finset.univ : Finset (Link3D M)).biUnion fun e ↦
    (Finset.range (m e)).image fun k ↦ (e, k)

theorem mem_copies {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (m : Link3D M → ℕ)
    (p : Link3D M × ℕ) : p ∈ copies m ↔ p.2 < m p.1 := by
  unfold copies
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨e, k, hk, rfl⟩
    exact hk
  · intro h
    exact ⟨p.1, p.2, h, rfl⟩

/-- The product of the family of the copies of the links is the product over the links of the
powers of their factors. -/
theorem prodF_copies {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (V : Link3D M → SU2Group) (m : Link3D M → ℕ) (τ : Site3D M → SU2Group) :
    prodF (fun _ ↦ t) (fun p : Link3D M × ℕ ↦ p.1.1) (fun p ↦ far p.1) (fun p ↦ V p.1)
        (copies m) τ =
      ∏ e : Link3D M, (2 * t * linkF V τ e) ^ m e := by
  unfold prodF copies
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hl : linkF V τ e = bondF τ e.1 (far e) (V e) := rfl
    rw [hl, Finset.prod_image]
    · dsimp only
      rw [Finset.prod_const, Finset.card_range]
    · intro k _ k' _ h
      exact (Prod.mk.inj h).2
  · intro e _ e' _ hee
    change Disjoint ((Finset.range (m e)).image fun k ↦ (e, k))
      ((Finset.range (m e')).image fun k ↦ (e', k))
    refine Finset.disjoint_left.mpr fun p hp hp' ↦ hee ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k', _, h⟩ := Finset.mem_image.mp hp'
    exact ((Prod.mk.inj h).1).symm

theorem PtF_copies {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (V : Link3D M → SU2Group)
    (m : Link3D M → ℕ) :
    PtF (fun _ ↦ t) (fun p : Link3D M × ℕ ↦ p.1.1) (fun p ↦ far p.1) (fun p ↦ V p.1)
        (copies m) =
      ∫ τ, ∏ e : Link3D M, (2 * t * linkF V τ e) ^ m e ∂(siteHaar3D SU2Group M) := by
  unfold PtF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact prodF_copies t V m τ

/-- **A product of powers of the factors of the links has an integral over the gauge members
that is not negative.** On a slice with no link from a site to itself, for `t ≥ 0`. -/
theorem integral_prod_pow_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t) (V : Link3D M → SU2Group)
    (m : Link3D M → ℕ) :
    0 ≤ ∫ τ, ∏ e : Link3D M, (2 * t * linkF V τ e) ^ m e ∂(siteHaar3D SU2Group M) := by
  rw [← PtF_copies t V m]
  exact PtF_nonneg _ _ _ _ (fun _ _ ↦ ht) (fun p _ h ↦ hloop p.1 h.symm)

end

end Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
