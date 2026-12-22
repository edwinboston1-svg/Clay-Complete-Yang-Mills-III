/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FamilyOfBondsOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceAtEveryNumberOfEnds4D

/-!
# The square of a bond of SU(2) less one in a family of bonds, with its two ends integrated

Namespace `Aperanton.SquareOfABondLessOneInAFamily4D`.

The character of the spin one is `χ ^ 2 - 1`. A link with the spin one among single factors is
the integral over the gauge members `τ` of `(bondF τ a c V₀ ^ 2 - 1) · prodF B τ`, for a family
of bonds with the set `B` of indices and two sites `a ≠ c`.

* `T2F`: the integral of two bonds times the product of a family. `T2F_open_off`,
  `T2F_open_at`: the first bond by its next steps, with the second bond off its end site and
  with the second bond starting at it. `T2F_le`: the same steps with the factors left out.
* `T2F_from_site`: TWO BONDS FROM ONE SITE `x`, to `o₁` and to `o₂`, with `n` indices of the set
  at `x`: `4 / (n + 4)` times (half the one bond from `o₁` to `o₂`, plus `4 / (n + 2)` times the
  sum over the ordered pairs `i ≠ j` of the indices at `x` of `t i · t j` times the two bonds
  that go on along `i` and along `j`).
* `card_mul_PtF_eq`: `n · PtF S` is `8 / (n + 2)` times the sum over the ordered pairs of the
  indices at `x` of `t i · t j` times the bond that joins their other sites.
* `sq_sub_one_two_ends`: THE TWO ENDS. With `n`, `n'` the numbers of the indices of `B` at `c`
  and at `a`, no index of `B` at both, and no index at `c` and index at `a` with one other site:
  the integral is `- (n / (n + 4)) (n' / (n' + 4)) · PtF B` plus
  `256 / ((n + 4)(n + 2)(n' + 4)(n' + 2))` times the sum over the ordered pairs `f ≠ g` at `c`
  and `g' ≠ f'` at `a` of `t f · t g · t g' · t f'` times the two bonds through `a` and `c`: one
  along `f` and `f'`, one along `g` and `g'`, over `B` less the four.
* `sq_sub_one_two_ends_le`: for coefficients that are not negative the integral is at most
  `4 / 9` times that sum.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SquareOfABondLessOneInAFamily4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The bond in the other direction, and the bond with the member one -/

theorem chi_one : χ (1 : SU2Group) = 2 := by
  unfold charPlaq ContUnitaryRep.char
  rw [su2FundRep.ρ_one, Matrix.trace_one]
  simp

/-- A bond is the bond in the other direction with the inverse member. -/
theorem bondF_symm {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) (a c : Site3D M)
    (W0 : SU2Group) : bondF τ a c W0 = bondF τ c a W0⁻¹ := by
  unfold bondF
  rw [← chi_inv (τ a * W0 * (τ c)⁻¹ * W0⁻¹)]
  have e : (τ a * W0 * (τ c)⁻¹ * W0⁻¹)⁻¹ = W0 * (τ c * W0⁻¹ * (τ a)⁻¹) := by group
  rw [e, chi_mul_comm W0 (τ c * W0⁻¹ * (τ a)⁻¹)]
  congr 1
  group

theorem bondF_one {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) (a : Site3D M) :
    bondF τ a a 1 = 2 := by
  unfold bondF
  have e : τ a * 1 * (τ a)⁻¹ * (1 : SU2Group)⁻¹ = 1 := by group
  rw [e, chi_one]

theorem TtF_symm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M)
    (W0 : SU2Group) : TtF t src dst W B a c W0 = TtF t src dst W B c a W0⁻¹ := by
  unfold TtF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c W0 * prodF t src dst W B τ = bondF τ c a W0⁻¹ * prodF t src dst W B τ
  rw [bondF_symm τ a c W0]

/-- The bond from a site to itself with the member one is the number two. -/
theorem TtF_one {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a : Site3D M) :
    TtF t src dst W B a a 1 = 2 * PtF t src dst W B := by
  unfold TtF PtF
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a a 1 * prodF t src dst W B τ = 2 * prodF t src dst W B τ
  rw [bondF_one]

/-! ## Section 2. Two bonds and a family -/

/-- The integral over the gauge members of two bonds times the product over a set of
indices. -/
def T2F {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (S : Finset ι) (a₁ c₁ : Site3D M)
    (W₁ : SU2Group) (a₂ c₂ : Site3D M) (W₂ : SU2Group) : ℝ :=
  ∫ τ, bondF τ a₁ c₁ W₁ * bondF τ a₂ c₂ W₂ * prodF t src dst W S τ
    ∂(siteHaar3D SU2Group M)

theorem T2F_swap {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (S : Finset ι) (a₁ c₁ : Site3D M)
    (W₁ : SU2Group) (a₂ c₂ : Site3D M) (W₂ : SU2Group) :
    T2F t src dst W S a₁ c₁ W₁ a₂ c₂ W₂ = T2F t src dst W S a₂ c₂ W₂ a₁ c₁ W₁ := by
  unfold T2F
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a₁ c₁ W₁ * bondF τ a₂ c₂ W₂ * prodF t src dst W S τ =
    bondF τ a₂ c₂ W₂ * bondF τ a₁ c₁ W₁ * prodF t src dst W S τ
  ring

theorem T2F_symm_left {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (S : Finset ι) (a₁ c₁ : Site3D M)
    (W₁ : SU2Group) (a₂ c₂ : Site3D M) (W₂ : SU2Group) :
    T2F t src dst W S a₁ c₁ W₁ a₂ c₂ W₂ = T2F t src dst W S c₁ a₁ W₁⁻¹ a₂ c₂ W₂ := by
  unfold T2F
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a₁ c₁ W₁ * bondF τ a₂ c₂ W₂ * prodF t src dst W S τ =
    bondF τ c₁ a₁ W₁⁻¹ * bondF τ a₂ c₂ W₂ * prodF t src dst W S τ
  rw [bondF_symm τ a₁ c₁ W₁]

theorem T2F_symm_right {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (S : Finset ι) (a₁ c₁ : Site3D M)
    (W₁ : SU2Group) (a₂ c₂ : Site3D M) (W₂ : SU2Group) :
    T2F t src dst W S a₁ c₁ W₁ a₂ c₂ W₂ = T2F t src dst W S a₁ c₁ W₁ c₂ a₂ W₂⁻¹ := by
  unfold T2F
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a₁ c₁ W₁ * bondF τ a₂ c₂ W₂ * prodF t src dst W S τ =
    bondF τ a₁ c₁ W₁ * bondF τ c₂ a₂ W₂⁻¹ * prodF t src dst W S τ
  rw [bondF_symm τ a₂ c₂ W₂]

/-! ## Section 3. The family with one more index -/

/-- A function on the indices and one more value. -/
def optG {ι : Type*} {α : Type*} (z : α) (x : ι → α) : Option ι → α
  | none => z
  | some i => x i

theorem mem_optSet_some {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} :
    some i ∈ optSet S ↔ i ∈ S := by
  simp [optSet]

theorem none_mem_optSet {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (none : Option ι) ∈ optSet S := by
  simp [optSet]

theorem ne_optSet {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] {src dst : ι → Site3D M}
    {S : Finset ι} (hne : ∀ i ∈ S, src i ≠ dst i) {a₂ c₂ : Site3D M} (h₂ : a₂ ≠ c₂) :
    ∀ o ∈ optSet S, optG a₂ src o ≠ optG c₂ dst o := by
  intro o ho
  cases o with
  | none => exact h₂
  | some i => exact hne i (mem_optSet_some.mp ho)

theorem nonneg_optSet {ι : Type*} [DecidableEq ι] {t : ι → ℝ} {S : Finset ι}
    (ht : ∀ i ∈ S, 0 ≤ t i) : ∀ o ∈ optSet S, 0 ≤ optG (1 / 2 : ℝ) t o := by
  intro o ho
  cases o with
  | none => exact (by norm_num : (0 : ℝ) ≤ 1 / 2)
  | some i => exact ht i (mem_optSet_some.mp ho)

/-- The product of the family with one more index over the set with one more member. -/
theorem prodF_optSet {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (a₂ c₂ : Site3D M) (W₂ : SU2Group)
    (S : Finset ι) (τ : Site3D M → SU2Group) :
    prodF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W) (optSet S) τ =
      bondF τ a₂ c₂ W₂ * prodF t src dst W S τ := by
  unfold prodF
  rw [prod_optSet]
  change 2 * (1 / 2 : ℝ) * bondF τ a₂ c₂ W₂ *
      ∏ f ∈ S, (2 * t f * bondF τ (src f) (dst f) (W f)) =
    bondF τ a₂ c₂ W₂ * ∏ f ∈ S, (2 * t f * bondF τ (src f) (dst f) (W f))
  ring

theorem prodF_optG_map_some {M : Fin 3 → ℕ} {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (a₂ c₂ : Site3D M) (W₂ : SU2Group)
    (S : Finset ι) (τ : Site3D M → SU2Group) :
    prodF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W)
        (S.map Function.Embedding.some) τ = prodF t src dst W S τ := by
  unfold prodF
  rw [Finset.prod_map]
  rfl

theorem TtF_optSet {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) (a₂ c₂ : Site3D M)
    (W₂ : SU2Group) (S : Finset ι) (a₁ c₁ : Site3D M) (W₁ : SU2Group) :
    TtF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W) (optSet S) a₁ c₁ W₁ =
      T2F t src dst W S a₁ c₁ W₁ a₂ c₂ W₂ := by
  unfold TtF T2F
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a₁ c₁ W₁ *
      prodF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W) (optSet S) τ =
    bondF τ a₁ c₁ W₁ * bondF τ a₂ c₂ W₂ * prodF t src dst W S τ
  rw [prodF_optSet]
  ring

theorem PtF_optSet {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) (a₂ c₂ : Site3D M)
    (W₂ : SU2Group) (S : Finset ι) :
    PtF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W) (optSet S) =
      TtF t src dst W S a₂ c₂ W₂ := by
  unfold PtF TtF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact prodF_optSet t src dst W a₂ c₂ W₂ S τ

theorem TtF_erase_none {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) (a₂ c₂ : Site3D M)
    (W₂ : SU2Group) (S : Finset ι) (a₁ c₁ : Site3D M) (W₁ : SU2Group) :
    TtF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W) ((optSet S).erase none)
        a₁ c₁ W₁ = TtF t src dst W S a₁ c₁ W₁ := by
  have e3 : (optSet S).erase none = S.map Function.Embedding.some := by
    unfold optSet
    exact Finset.erase_insert (none_notMem_map S)
  rw [e3]
  unfold TtF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a₁ c₁ W₁ *
      prodF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W)
        (S.map Function.Embedding.some) τ = bondF τ a₁ c₁ W₁ * prodF t src dst W S τ
  rw [prodF_optG_map_some]

/-- The term of an index of the set in a step of the family with one more index. -/
theorem TtF_erase_some {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) (a₂ c₂ : Site3D M)
    (W₂ : SU2Group) (S : Finset ι) (a₁ c : Site3D M) (W₁ : SU2Group) (i : ι) :
    optG (1 / 2 : ℝ) t (some i) *
        TtF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W)
          ((optSet S).erase (some i)) a₁ (othF (optG a₂ src) (optG c₂ dst) c (some i))
          (W₁ * holF (optG a₂ src) (optG W₂ W) c (some i)) =
      t i * T2F t src dst W (S.erase i) a₁ (othF src dst c i) (W₁ * holF src W c i)
        a₂ c₂ W₂ := by
  rw [optSet_erase_some, ← TtF_optSet t src dst W a₂ c₂ W₂ (S.erase i)]
  rfl

/-- The indices at a site, when the one more index is off the site. -/
theorem atF_optSet_off {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    (S : Finset ι) {a₂ c₂ c : Site3D M} (ha : a₂ ≠ c) (hc : c₂ ≠ c) :
    atF (optG a₂ src) (optG c₂ dst) (optSet S) c =
      (atF src dst S c).map Function.Embedding.some := by
  ext o
  unfold atF
  rw [Finset.mem_filter, Finset.mem_map]
  cases o with
  | none =>
    constructor
    · rintro ⟨_, h⟩
      rcases h with h | h
      · exact absurd h ha
      · exact absurd h hc
    · rintro ⟨i, _, h⟩
      exact absurd h (Option.some_ne_none i)
  | some i =>
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨mem_optSet_some.mp h1, h2⟩, rfl⟩
    · rintro ⟨j, hj, hji⟩
      have hj' := Finset.mem_filter.mp hj
      have e : j = i := Option.some.inj hji
      rw [e] at hj'
      exact ⟨mem_optSet_some.mpr hj'.1, hj'.2⟩

/-- The indices at a site, when the one more index is at the site. -/
theorem atF_optSet_at {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    (S : Finset ι) {a₂ c₂ c : Site3D M} (h : a₂ = c ∨ c₂ = c) :
    atF (optG a₂ src) (optG c₂ dst) (optSet S) c = optSet (atF src dst S c) := by
  ext o
  unfold atF
  rw [Finset.mem_filter]
  cases o with
  | none =>
    constructor
    · intro _
      exact none_mem_optSet _
    · intro _
      exact ⟨none_mem_optSet _, h⟩
  | some i =>
    rw [mem_optSet_some, mem_optSet_some, Finset.mem_filter]
    exact Iff.rfl

theorem othF_none_src {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M)
    {a₂ c₂ c : Site3D M} (h : a₂ = c) :
    othF (optG a₂ src) (optG c₂ dst) c (none : Option ι) = c₂ := by
  unfold othF
  simp [optG, h]

theorem othF_none_dst {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M)
    {a₂ c₂ c : Site3D M} (h : a₂ ≠ c) :
    othF (optG a₂ src) (optG c₂ dst) c (none : Option ι) = a₂ := by
  unfold othF
  simp [optG, h]

theorem holF_none_src {M : Fin 3 → ℕ} {ι : Type*} (src : ι → Site3D M) (W : ι → SU2Group)
    {a₂ c : Site3D M} (W₂ : SU2Group) (h : a₂ = c) :
    holF (optG a₂ src) (optG W₂ W) c (none : Option ι) = W₂ := by
  unfold holF
  simp [optG, h]

theorem holF_none_dst {M : Fin 3 → ℕ} {ι : Type*} (src : ι → Site3D M) (W : ι → SU2Group)
    {a₂ c : Site3D M} (W₂ : SU2Group) (h : a₂ ≠ c) :
    holF (optG a₂ src) (optG W₂ W) c (none : Option ι) = W₂⁻¹ := by
  unfold holF
  simp [optG, h]

/-! ## Section 4. The first of two bonds by its next steps -/

theorem T2F_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {S : Finset ι}
    (ht : ∀ i ∈ S, 0 ≤ t i) (hne : ∀ i ∈ S, src i ≠ dst i) (a₁ c₁ : Site3D M)
    (W₁ : SU2Group) {a₂ c₂ : Site3D M} (h₂ : a₂ ≠ c₂) (W₂ : SU2Group) :
    0 ≤ T2F t src dst W S a₁ c₁ W₁ a₂ c₂ W₂ := by
  classical
  rw [← TtF_optSet t src dst W a₂ c₂ W₂ S a₁ c₁ W₁]
  exact TtF_nonneg _ _ _ _ (nonneg_optSet ht) (ne_optSet hne h₂) a₁ c₁ W₁

/-- **The second bond off the end site of the first.** -/
theorem T2F_open_off {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {S : Finset ι}
    (hne : ∀ i ∈ S, src i ≠ dst i) {a₁ c : Site3D M} (hca : c ≠ a₁) (W₁ : SU2Group)
    {a₂ c₂ : Site3D M} (h₂ : a₂ ≠ c₂) (ha₂ : a₂ ≠ c) (hc₂ : c₂ ≠ c) (W₂ : SU2Group) :
    T2F t src dst W S a₁ c W₁ a₂ c₂ W₂ = 4 / (((atF src dst S c).card : ℝ) + 3) *
      ∑ i ∈ atF src dst S c, t i *
        T2F t src dst W (S.erase i) a₁ (othF src dst c i) (W₁ * holF src W c i)
          a₂ c₂ W₂ := by
  rw [← TtF_optSet t src dst W a₂ c₂ W₂ S a₁ c W₁,
    TtF_open (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W)
      (ne_optSet hne h₂) hca W₁,
    atF_optSet_off src dst S ha₂ hc₂, Finset.card_map, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact TtF_erase_some t src dst W a₂ c₂ W₂ S a₁ c W₁ i

/-- **The second bond from the end site of the first.** -/
theorem T2F_open_at {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {S : Finset ι}
    (hne : ∀ i ∈ S, src i ≠ dst i) {a₁ c : Site3D M} (hca : c ≠ a₁) (W₁ : SU2Group)
    {c₂ : Site3D M} (hc₂ : c₂ ≠ c) (W₂ : SU2Group) :
    T2F t src dst W S a₁ c W₁ c c₂ W₂ = 4 / (((atF src dst S c).card : ℝ) + 4) *
      (1 / 2 * TtF t src dst W S a₁ c₂ (W₁ * W₂) +
        ∑ i ∈ atF src dst S c, t i *
          T2F t src dst W (S.erase i) a₁ (othF src dst c i) (W₁ * holF src W c i)
            c c₂ W₂) := by
  have hsome : ∀ i ∈ atF src dst S c, optG (1 / 2 : ℝ) t (some i) *
      TtF (optG (1 / 2 : ℝ) t) (optG c src) (optG c₂ dst) (optG W₂ W)
        ((optSet S).erase (some i)) a₁ (othF (optG c src) (optG c₂ dst) c (some i))
        (W₁ * holF (optG c src) (optG W₂ W) c (some i)) =
      t i * T2F t src dst W (S.erase i) a₁ (othF src dst c i) (W₁ * holF src W c i)
        c c₂ W₂ := fun i _ ↦ TtF_erase_some t src dst W c c₂ W₂ S a₁ c W₁ i
  have hstep := TtF_open (optG (1 / 2 : ℝ) t) (optG c src) (optG c₂ dst) (optG W₂ W)
    (ne_optSet hne (Ne.symm hc₂)) hca W₁
  rw [TtF_optSet, atF_optSet_at src dst S (Or.inl rfl), card_optSet, sum_optSet,
    Finset.sum_congr rfl hsome, othF_none_src src dst rfl, holF_none_src src W W₂ rfl,
    TtF_erase_none] at hstep
  have e : (((atF src dst S c).card + 1 : ℕ) : ℝ) + 3 = ((atF src dst S c).card : ℝ) + 4 := by
    push_cast
    ring
  have e0 : optG (1 / 2 : ℝ) t (none : Option ι) = 1 / 2 := rfl
  rw [e, e0] at hstep
  exact hstep

/-- **Two bonds: the first by its next steps, with the factors left out.** -/
theorem T2F_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {S : Finset ι}
    (ht : ∀ i ∈ S, 0 ≤ t i) (hne : ∀ i ∈ S, src i ≠ dst i) (a₀ c : Site3D M)
    (W₁ : SU2Group) {a₂ c₂ : Site3D M} (h₂ : a₂ ≠ c₂) (W₂ : SU2Group) :
    T2F t src dst W S a₀ c W₁ a₂ c₂ W₂ ≤
      (if c = a₀ then χ W₁ ^ 2 / 2 * TtF t src dst W S a₂ c₂ W₂ else 0) +
        ∑ i ∈ atF src dst S c, t i *
          T2F t src dst W (S.erase i) a₀ (othF src dst c i) (W₁ * holF src W c i)
            a₂ c₂ W₂ +
        (if a₂ = c then 1 / 2 * TtF t src dst W S a₀ c₂ (W₁ * W₂) else 0) +
        (if c₂ = c then 1 / 2 * TtF t src dst W S a₀ a₂ (W₁ * W₂⁻¹) else 0) := by
  have hle := TtF_le (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W)
    (nonneg_optSet ht) (ne_optSet hne h₂) a₀ c W₁
  rw [TtF_optSet, PtF_optSet] at hle
  have hsome : ∀ i ∈ atF src dst S c, optG (1 / 2 : ℝ) t (some i) *
      TtF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W)
        ((optSet S).erase (some i)) a₀ (othF (optG a₂ src) (optG c₂ dst) c (some i))
        (W₁ * holF (optG a₂ src) (optG W₂ W) c (some i)) =
      t i * T2F t src dst W (S.erase i) a₀ (othF src dst c i) (W₁ * holF src W c i)
        a₂ c₂ W₂ := fun i _ ↦ TtF_erase_some t src dst W a₂ c₂ W₂ S a₀ c W₁ i
  by_cases hA : a₂ = c
  · have hC : c₂ ≠ c := fun h ↦ h₂ (hA.trans h.symm)
    rw [atF_optSet_at src dst S (Or.inl hA), sum_optSet, Finset.sum_congr rfl hsome,
      othF_none_src src dst hA, holF_none_src src W W₂ hA, TtF_erase_none] at hle
    have e : optG (1 / 2 : ℝ) t (none : Option ι) = 1 / 2 := rfl
    rw [e] at hle
    simp only [eq_true hA, eq_false hC, ↓reduceIte, add_zero]
    linarith
  · by_cases hC : c₂ = c
    · rw [atF_optSet_at src dst S (Or.inr hC), sum_optSet, Finset.sum_congr rfl hsome,
        othF_none_dst src dst hA, holF_none_dst src W W₂ hA, TtF_erase_none] at hle
      have e : optG (1 / 2 : ℝ) t (none : Option ι) = 1 / 2 := rfl
      rw [e] at hle
      simp only [eq_false hA, eq_true hC, ↓reduceIte, add_zero]
      linarith
    · rw [atF_optSet_off src dst S hA hC, Finset.sum_map] at hle
      have hs : ∑ i ∈ atF src dst S c, optG (1 / 2 : ℝ) t (Function.Embedding.some i) *
          TtF (optG (1 / 2 : ℝ) t) (optG a₂ src) (optG c₂ dst) (optG W₂ W)
            ((optSet S).erase (Function.Embedding.some i)) a₀
            (othF (optG a₂ src) (optG c₂ dst) c (Function.Embedding.some i))
            (W₁ * holF (optG a₂ src) (optG W₂ W) c (Function.Embedding.some i)) =
          ∑ i ∈ atF src dst S c, t i *
            T2F t src dst W (S.erase i) a₀ (othF src dst c i) (W₁ * holF src W c i)
              a₂ c₂ W₂ := Finset.sum_congr rfl hsome
      rw [hs] at hle
      simp only [eq_false hA, eq_false hC, ↓reduceIte, add_zero]
      exact hle

/-! ## Section 5. Two bonds from one site, and the family by the pairs at a site -/

/-- The number of the indices at a site, with one of them taken out of the set. -/
theorem card_atF_erase_add_three {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι]
    (src dst : ι → Site3D M) {S : Finset ι} {x : Site3D M} {i : ι}
    (hi : i ∈ atF src dst S x) :
    ((atF src dst (S.erase i) x).card : ℝ) + 3 = ((atF src dst S x).card : ℝ) + 2 := by
  have h1 : 1 ≤ (atF src dst S x).card := Finset.card_pos.mpr ⟨i, hi⟩
  rw [atF_erase, Finset.card_erase_of_mem hi, Nat.cast_sub h1]
  push_cast
  ring

/-- **Two bonds from one site.** -/
theorem T2F_from_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {S : Finset ι}
    (hne : ∀ i ∈ S, src i ≠ dst i) {x o₁ o₂ : Site3D M} (h₁ : o₁ ≠ x) (h₂ : o₂ ≠ x)
    (hT : ∀ i ∈ atF src dst S x, o₁ ≠ othF src dst x i) (W₁ W₂ : SU2Group) :
    T2F t src dst W S x o₁ W₁ x o₂ W₂ = 4 / (((atF src dst S x).card : ℝ) + 4) *
      (1 / 2 * TtF t src dst W S o₁ o₂ (W₁⁻¹ * W₂) +
        4 / (((atF src dst S x).card : ℝ) + 2) * ∑ i ∈ atF src dst S x, t i *
          ∑ j ∈ atF src dst (S.erase i) x, t j *
            T2F t src dst W ((S.erase i).erase j) o₂ (othF src dst x j)
              (W₂⁻¹ * holF src W x j) o₁ (othF src dst x i) (W₁⁻¹ * holF src W x i)) := by
  have hi : ∀ i ∈ atF src dst S x,
      T2F t src dst W (S.erase i) o₁ (othF src dst x i) (W₁⁻¹ * holF src W x i) x o₂ W₂ =
        4 / (((atF src dst S x).card : ℝ) + 2) * ∑ j ∈ atF src dst (S.erase i) x, t j *
          T2F t src dst W ((S.erase i).erase j) o₂ (othF src dst x j)
            (W₂⁻¹ * holF src W x j) o₁ (othF src dst x i) (W₁⁻¹ * holF src W x i) := by
    intro i hi
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    have hne' : ∀ k ∈ S.erase i, src k ≠ dst k :=
      fun k hk ↦ hne k (Finset.mem_of_mem_erase hk)
    have hcard : ((atF src dst (S.erase i) x).card : ℝ) + 3 =
        ((atF src dst S x).card : ℝ) + 2 := card_atF_erase_add_three src dst hi
    rw [T2F_swap t src dst W (S.erase i) o₁ (othF src dst x i) (W₁⁻¹ * holF src W x i)
        x o₂ W₂,
      T2F_symm_left t src dst W (S.erase i) x o₂ W₂ o₁ (othF src dst x i)
        (W₁⁻¹ * holF src W x i),
      T2F_open_off t src dst W hne' (Ne.symm h₂) W₂⁻¹ (hT i hi) h₁
        (othF_ne src dst (hne i hiS)) (W₁⁻¹ * holF src W x i), hcard]
  rw [T2F_symm_left t src dst W S x o₁ W₁ x o₂ W₂,
    T2F_open_at t src dst W hne (Ne.symm h₁) W₁⁻¹ h₂ W₂]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi' ↦ ?_
  rw [hi i hi']
  ring

/-- **The integral of a family by the pairs of its indices at a site.** -/
theorem card_mul_PtF_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {S : Finset ι}
    (hne : ∀ i ∈ S, src i ≠ dst i) (x : Site3D M) :
    ((atF src dst S x).card : ℝ) * PtF t src dst W S =
      8 / (((atF src dst S x).card : ℝ) + 2) * ∑ i ∈ atF src dst S x, t i *
        ∑ j ∈ atF src dst (S.erase i) x, t j *
          TtF t src dst W ((S.erase i).erase j) (othF src dst x i) (othF src dst x j)
            ((holF src W x i)⁻¹ * holF src W x j) := by
  have hi : ∀ i ∈ atF src dst S x, PtF t src dst W S =
      8 / (((atF src dst S x).card : ℝ) + 2) * (t i *
        ∑ j ∈ atF src dst (S.erase i) x, t j *
          TtF t src dst W ((S.erase i).erase j) (othF src dst x i) (othF src dst x j)
            ((holF src W x i)⁻¹ * holF src W x j)) := by
    intro i hi
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    have hix : src i = x ∨ dst i = x := (Finset.mem_filter.mp hi).2
    have hne' : ∀ k ∈ S.erase i, src k ≠ dst k :=
      fun k hk ↦ hne k (Finset.mem_of_mem_erase hk)
    have hb : TtF t src dst W (S.erase i) (src i) (dst i) (W i) =
        TtF t src dst W (S.erase i) (othF src dst x i) x (holF src W x i)⁻¹ := by
      by_cases h1 : src i = x
      · rw [othF_base src dst h1, holF_base src W h1,
          TtF_symm t src dst W (S.erase i) (src i) (dst i) (W i), h1]
      · have h2 : dst i = x := hix.resolve_left h1
        rw [othF_far src dst h1, holF_far src W h1, inv_inv, h2]
    have hcard : ((atF src dst (S.erase i) x).card : ℝ) + 3 =
        ((atF src dst S x).card : ℝ) + 2 := card_atF_erase_add_three src dst hi
    rw [PtF_eq_TtF t src dst W hiS, hb,
      TtF_open t src dst W hne' (Ne.symm (othF_ne src dst (hne i hiS))) (holF src W x i)⁻¹,
      hcard]
    ring
  have hs := Finset.sum_congr (rfl : atF src dst S x = atF src dst S x) hi
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  exact hs

/-! ## Section 6. Sums with coefficients -/

theorem sum_lin_of {α : Type*} (s : Finset α) (u F : α → ℝ) (K c₁ K' : ℝ) (β ρ : α → ℝ)
    (h : ∀ g ∈ s, F g = K * (c₁ * β g + K' * ρ g)) :
    ∑ g ∈ s, u g * F g = K * (c₁ * ∑ g ∈ s, u g * β g + K' * ∑ g ∈ s, u g * ρ g) := by
  have e : ∀ g ∈ s, u g * F g = K * c₁ * (u g * β g) + K * K' * (u g * ρ g) := by
    intro g hg
    rw [h g hg]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem sum_mul_eq_zero {α : Type*} (s : Finset α) (u G : α → ℝ) (h : ∀ x ∈ s, G x = 0) :
    ∑ x ∈ s, u x * G x = 0 :=
  Finset.sum_eq_zero fun x hx ↦ by rw [h x hx, mul_zero]

theorem sum_mul_nonneg {α : Type*} (s : Finset α) (u G : α → ℝ) (hu : ∀ x ∈ s, 0 ≤ u x)
    (hG : ∀ x ∈ s, 0 ≤ G x) : 0 ≤ ∑ x ∈ s, u x * G x :=
  Finset.sum_nonneg fun x hx ↦ mul_nonneg (hu x hx) (hG x hx)

theorem sum_erase_of_card_le_one {α : Type*} [DecidableEq α] {s : Finset α}
    (h : s.card ≤ 1) {i : α} (hi : i ∈ s) (F : α → ℝ) : ∑ j ∈ s.erase i, F j = 0 := by
  have e : s.erase i = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [Finset.card_erase_of_mem hi]
    omega
  rw [e, Finset.sum_empty]

/-! ## Section 7. The square of a bond less one, with its two ends integrated -/

theorem mem_atF_of_erase {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι]
    {src dst : ι → Site3D M} {S : Finset ι} {x : Site3D M} {i j : ι}
    (h : j ∈ atF src dst (S.erase i) x) : j ∈ atF src dst S x :=
  Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1,
    (Finset.mem_filter.mp h).2⟩

/-- **The two ends.** -/
theorem sq_sub_one_two_ends {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hac : a ≠ c) (V₀ : SU2Group)
    (hB : ∀ i ∈ B, (src i = c ∨ dst i = c) → ¬(src i = a ∨ dst i = a))
    (hTri : ∀ f ∈ atF src dst B c, ∀ f' ∈ atF src dst B a,
      othF src dst c f ≠ othF src dst a f') :
    ∫ τ, (bondF τ a c V₀ ^ 2 - 1) * prodF t src dst W B τ ∂(siteHaar3D SU2Group M) =
      -(((atF src dst B c).card : ℝ) / (((atF src dst B c).card : ℝ) + 4) *
          (((atF src dst B a).card : ℝ) / (((atF src dst B a).card : ℝ) + 4))) *
          PtF t src dst W B +
        256 / ((((atF src dst B c).card : ℝ) + 4) * (((atF src dst B c).card : ℝ) + 2) *
            ((((atF src dst B a).card : ℝ) + 4) * (((atF src dst B a).card : ℝ) + 2))) *
          ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
            ∑ g' ∈ atF src dst ((B.erase f).erase g) a, t g' *
              ∑ f' ∈ atF src dst (((B.erase f).erase g).erase g') a, t f' *
                T2F t src dst W ((((B.erase f).erase g).erase g').erase f')
                  (othF src dst c f) (othF src dst a f')
                  ((V₀ * holF src W c f)⁻¹ * holF src W a f')
                  (othF src dst c g) (othF src dst a g')
                  ((V₀ * holF src W c g)⁻¹ * holF src W a g') := by
  have hnotA : ∀ f ∈ atF src dst B c, f ∉ atF src dst B a := by
    intro f hf hfa
    exact hB f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
      (Finset.mem_filter.mp hfa).2
  have hoa : ∀ f ∈ atF src dst B c, othF src dst c f ≠ a := by
    intro f hf h
    refine hB f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2 ?_
    unfold othF at h
    split_ifs at h
    · exact Or.inr h
    · exact Or.inl h
  -- the integrand: the two bonds less the family
  have h0 : ∫ τ, (bondF τ a c V₀ ^ 2 - 1) * prodF t src dst W B τ
      ∂(siteHaar3D SU2Group M) =
      T2F t src dst W B a c V₀ a c V₀ - PtF t src dst W B := by
    have i1 : Integrable (fun τ : Site3D M → SU2Group ↦
        bondF τ a c V₀ * bondF τ a c V₀ * prodF t src dst W B τ)
        (siteHaar3D SU2Group M) :=
      integrable_of_continuous_site (((continuous_bondF a c V₀).mul
        (continuous_bondF a c V₀)).mul (continuous_prodF t src dst W B))
    have i2 : Integrable (fun τ : Site3D M → SU2Group ↦ prodF t src dst W B τ)
        (siteHaar3D SU2Group M) :=
      integrable_of_continuous_site (continuous_prodF t src dst W B)
    unfold T2F PtF
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    change (bondF τ a c V₀ ^ 2 - 1) * prodF t src dst W B τ =
      bondF τ a c V₀ * bondF τ a c V₀ * prodF t src dst W B τ - prodF t src dst W B τ
    ring
  -- the site `c`: the two bonds from `c` to `a`
  have hc1 : T2F t src dst W B a c V₀ a c V₀ = 4 / (((atF src dst B c).card : ℝ) + 4) *
      (PtF t src dst W B + 4 / (((atF src dst B c).card : ℝ) + 2) *
        ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
          T2F t src dst W ((B.erase f).erase g) a (othF src dst c g)
            (V₀ * holF src W c g) a (othF src dst c f) (V₀ * holF src W c f)) := by
    rw [T2F_symm_left t src dst W B a c V₀ a c V₀,
      T2F_symm_right t src dst W B c a V₀⁻¹ a c V₀,
      T2F_from_site t src dst W hne hac hac (fun f hf ↦ Ne.symm (hoa f hf)) V₀⁻¹ V₀⁻¹]
    simp only [inv_inv]
    rw [mul_inv_cancel, TtF_one]
    ring
  -- the site `a`: the two bonds from `a`
  have ha1 : ∀ f ∈ atF src dst B c, ∀ g ∈ atF src dst (B.erase f) c,
      T2F t src dst W ((B.erase f).erase g) a (othF src dst c g) (V₀ * holF src W c g)
          a (othF src dst c f) (V₀ * holF src W c f) =
        4 / (((atF src dst B a).card : ℝ) + 4) *
          (1 / 2 * TtF t src dst W ((B.erase f).erase g) (othF src dst c f)
              (othF src dst c g) ((holF src W c f)⁻¹ * holF src W c g) +
            4 / (((atF src dst B a).card : ℝ) + 2) *
              ∑ g' ∈ atF src dst ((B.erase f).erase g) a, t g' *
                ∑ f' ∈ atF src dst (((B.erase f).erase g).erase g') a, t f' *
                  T2F t src dst W ((((B.erase f).erase g).erase g').erase f')
                    (othF src dst c f) (othF src dst a f')
                    ((V₀ * holF src W c f)⁻¹ * holF src W a f')
                    (othF src dst c g) (othF src dst a g')
                    ((V₀ * holF src W c g)⁻¹ * holF src W a g')) := by
    intro f hf g hg
    have hgc : g ∈ atF src dst B c := mem_atF_of_erase hg
    have hne'' : ∀ i ∈ (B.erase f).erase g, src i ≠ dst i := fun i hi ↦
      hne i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    have hat : atF src dst ((B.erase f).erase g) a = atF src dst B a := by
      rw [atF_erase, atF_erase, Finset.erase_eq_of_notMem (hnotA f hf),
        Finset.erase_eq_of_notMem (hnotA g hgc)]
    have hcard : ((atF src dst ((B.erase f).erase g) a).card : ℝ) =
        ((atF src dst B a).card : ℝ) := by
      rw [hat]
    have hT : ∀ i ∈ atF src dst ((B.erase f).erase g) a,
        othF src dst c g ≠ othF src dst a i := by
      intro i hi
      rw [hat] at hi
      exact hTri g hgc i hi
    have eb : TtF t src dst W ((B.erase f).erase g) (othF src dst c g) (othF src dst c f)
        ((V₀ * holF src W c g)⁻¹ * (V₀ * holF src W c f)) =
        TtF t src dst W ((B.erase f).erase g) (othF src dst c f) (othF src dst c g)
          ((holF src W c f)⁻¹ * holF src W c g) := by
      rw [TtF_symm t src dst W ((B.erase f).erase g) (othF src dst c g) (othF src dst c f)]
      congr 1
      group
    rw [T2F_from_site t src dst W hne'' (hoa g hgc) (hoa f hf) hT (V₀ * holF src W c g)
      (V₀ * holF src W c f), hcard, eb]
  -- the family by the pairs at `c`
  have hp := card_mul_PtF_eq t src dst W hne c
  -- the double sum over the pairs at `c`
  have hsum : ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
      T2F t src dst W ((B.erase f).erase g) a (othF src dst c g) (V₀ * holF src W c g)
        a (othF src dst c f) (V₀ * holF src W c f) =
      4 / (((atF src dst B a).card : ℝ) + 4) *
        (1 / 2 * ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
            TtF t src dst W ((B.erase f).erase g) (othF src dst c f) (othF src dst c g)
              ((holF src W c f)⁻¹ * holF src W c g) +
          4 / (((atF src dst B a).card : ℝ) + 2) *
            ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
              ∑ g' ∈ atF src dst ((B.erase f).erase g) a, t g' *
                ∑ f' ∈ atF src dst (((B.erase f).erase g).erase g') a, t f' *
                  T2F t src dst W ((((B.erase f).erase g).erase g').erase f')
                    (othF src dst c f) (othF src dst a f')
                    ((V₀ * holF src W c f)⁻¹ * holF src W a f')
                    (othF src dst c g) (othF src dst a g')
                    ((V₀ * holF src W c g)⁻¹ * holF src W a g')) := by
    refine sum_lin_of _ _ _ _ _ _ _ _ fun f hf ↦ ?_
    exact sum_lin_of _ _ _ _ _ _ _ _ fun g hg ↦ ha1 f hf g hg
  rw [h0, hc1, hsum]
  have hnc0 : (0 : ℝ) ≤ ((atF src dst B c).card : ℝ) := Nat.cast_nonneg _
  have hna0 : (0 : ℝ) ≤ ((atF src dst B a).card : ℝ) := Nat.cast_nonneg _
  generalize ((atF src dst B c).card : ℝ) = nc at hp hnc0 ⊢
  generalize ((atF src dst B a).card : ℝ) = na at hna0 ⊢
  generalize PtF t src dst W B = P at hp ⊢
  generalize (∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
      TtF t src dst W ((B.erase f).erase g) (othF src dst c f) (othF src dst c g)
        ((holF src W c f)⁻¹ * holF src W c g)) = Bs at hp ⊢
  have h2 : nc + 2 ≠ 0 := by positivity
  have h4 : nc + 4 ≠ 0 := by positivity
  have h2' : na + 2 ≠ 0 := by positivity
  have h4' : na + 4 ≠ 0 := by positivity
  have hBs : Bs = nc * (nc + 2) / 8 * P := by
    field_simp at hp
    linarith
  rw [hBs]
  field_simp
  ring

/-- **The square of a bond less one is at most the two bonds through its two ends.** For
coefficients that are not negative. -/
theorem sq_sub_one_two_ends_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (ht : ∀ i ∈ B, 0 ≤ t i) (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hac : a ≠ c)
    (V₀ : SU2Group)
    (hB : ∀ i ∈ B, (src i = c ∨ dst i = c) → ¬(src i = a ∨ dst i = a))
    (hTri : ∀ f ∈ atF src dst B c, ∀ f' ∈ atF src dst B a,
      othF src dst c f ≠ othF src dst a f') :
    ∫ τ, (bondF τ a c V₀ ^ 2 - 1) * prodF t src dst W B τ ∂(siteHaar3D SU2Group M) ≤
      4 / 9 * ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
        ∑ g' ∈ atF src dst ((B.erase f).erase g) a, t g' *
          ∑ f' ∈ atF src dst (((B.erase f).erase g).erase g') a, t f' *
            T2F t src dst W ((((B.erase f).erase g).erase g').erase f')
              (othF src dst c f) (othF src dst a f')
              ((V₀ * holF src W c f)⁻¹ * holF src W a f')
              (othF src dst c g) (othF src dst a g')
              ((V₀ * holF src W c g)⁻¹ * holF src W a g') := by
  rw [sq_sub_one_two_ends t src dst W hne hac V₀ hB hTri]
  have hP : 0 ≤ PtF t src dst W B := PtF_nonneg t src dst W ht hne
  have htc : ∀ f ∈ atF src dst B c, 0 ≤ t f := fun f hf ↦ ht f (Finset.mem_filter.mp hf).1
  have hta : ∀ f ∈ atF src dst B a, 0 ≤ t f := fun f hf ↦ ht f (Finset.mem_filter.mp hf).1
  have hR : 0 ≤ ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
      ∑ g' ∈ atF src dst ((B.erase f).erase g) a, t g' *
        ∑ f' ∈ atF src dst (((B.erase f).erase g).erase g') a, t f' *
          T2F t src dst W ((((B.erase f).erase g).erase g').erase f')
            (othF src dst c f) (othF src dst a f')
            ((V₀ * holF src W c f)⁻¹ * holF src W a f')
            (othF src dst c g) (othF src dst a g')
            ((V₀ * holF src W c g)⁻¹ * holF src W a g') := by
    refine sum_mul_nonneg _ _ _ htc fun f _ ↦ ?_
    refine sum_mul_nonneg _ _ _ (fun g hg ↦ htc g (mem_atF_of_erase hg)) fun g hg ↦ ?_
    refine sum_mul_nonneg _ _ _
      (fun g' hg' ↦ hta g' (mem_atF_of_erase (mem_atF_of_erase hg'))) fun g' hg' ↦ ?_
    refine sum_mul_nonneg _ _ _ (fun f' hf' ↦ hta f' (mem_atF_of_erase
      (mem_atF_of_erase (mem_atF_of_erase hf')))) fun f' _ ↦ ?_
    exact T2F_nonneg t src dst W
      (fun i hi ↦ ht i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))))
      (fun i hi ↦ hne i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))))) _ _ _
      (hTri g (mem_atF_of_erase hg) g' (mem_atF_of_erase (mem_atF_of_erase hg'))) _
  have hnc0 : (0 : ℝ) ≤ ((atF src dst B c).card : ℝ) := Nat.cast_nonneg _
  have hna0 : (0 : ℝ) ≤ ((atF src dst B a).card : ℝ) := Nat.cast_nonneg _
  have hθ : 0 ≤ ((atF src dst B c).card : ℝ) / (((atF src dst B c).card : ℝ) + 4) *
      (((atF src dst B a).card : ℝ) / (((atF src dst B a).card : ℝ) + 4)) := by positivity
  by_cases hbig : 2 ≤ (atF src dst B c).card ∧ 2 ≤ (atF src dst B a).card
  · have hc2 : (2 : ℝ) ≤ ((atF src dst B c).card : ℝ) := by exact_mod_cast hbig.1
    have ha2 : (2 : ℝ) ≤ ((atF src dst B a).card : ℝ) := by exact_mod_cast hbig.2
    have h24c : (24 : ℝ) ≤ (((atF src dst B c).card : ℝ) + 4) *
        (((atF src dst B c).card : ℝ) + 2) := by nlinarith
    have h24a : (24 : ℝ) ≤ (((atF src dst B a).card : ℝ) + 4) *
        (((atF src dst B a).card : ℝ) + 2) := by nlinarith
    have hprod : (576 : ℝ) ≤ (((atF src dst B c).card : ℝ) + 4) *
        (((atF src dst B c).card : ℝ) + 2) * ((((atF src dst B a).card : ℝ) + 4) *
          (((atF src dst B a).card : ℝ) + 2)) := by nlinarith
    have hC : 256 / ((((atF src dst B c).card : ℝ) + 4) *
        (((atF src dst B c).card : ℝ) + 2) * ((((atF src dst B a).card : ℝ) + 4) *
          (((atF src dst B a).card : ℝ) + 2))) ≤ 4 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hC hR, mul_nonneg hθ hP]
  · have hR0 : ∑ f ∈ atF src dst B c, t f * ∑ g ∈ atF src dst (B.erase f) c, t g *
        ∑ g' ∈ atF src dst ((B.erase f).erase g) a, t g' *
          ∑ f' ∈ atF src dst (((B.erase f).erase g).erase g') a, t f' *
            T2F t src dst W ((((B.erase f).erase g).erase g').erase f')
              (othF src dst c f) (othF src dst a f')
              ((V₀ * holF src W c f)⁻¹ * holF src W a f')
              (othF src dst c g) (othF src dst a g')
              ((V₀ * holF src W c g)⁻¹ * holF src W a g') = 0 := by
      by_cases hc : 2 ≤ (atF src dst B c).card
      · have ha : (atF src dst B a).card ≤ 1 := by
          by_contra h
          exact hbig ⟨hc, by omega⟩
        refine sum_mul_eq_zero _ _ _ fun f _ ↦ ?_
        refine sum_mul_eq_zero _ _ _ fun g _ ↦ ?_
        refine sum_mul_eq_zero _ _ _ fun g' hg' ↦ ?_
        have hsub : atF src dst ((B.erase f).erase g) a ⊆ atF src dst B a :=
          fun i hi ↦ mem_atF_of_erase (mem_atF_of_erase hi)
        have hle : (atF src dst ((B.erase f).erase g) a).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) ha
        rw [atF_erase]
        exact sum_erase_of_card_le_one hle hg' _
      · have hc' : (atF src dst B c).card ≤ 1 := by omega
        refine sum_mul_eq_zero _ _ _ fun f hf ↦ ?_
        rw [atF_erase]
        exact sum_erase_of_card_le_one hc' hf _
    rw [hR0, mul_zero, mul_zero, add_zero]
    nlinarith [mul_nonneg hθ hP]

end

end Aperanton.SquareOfABondLessOneInAFamily4D
