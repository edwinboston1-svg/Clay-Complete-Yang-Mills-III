/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HaarIntegralOfAProductOfCharactersOnSU2ByItsFirstFactorAtEveryNumberOfFactors4D
import Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOfTheLayerOfSU2UnderTheLawOfTheSlice4D

/-!
# Powers of one character against a product at a site of SU(2), by the number of fused factors

Namespace `Aperanton.PowersOfOneCharacterAtASiteOfSU2`.

With `χ` the character of the defining representation of SU(2) and the integrals over `τ` under
the Haar measure, for every `m`, every finite set `S` of indices and `Y`, `X f` in SU(2):

* `integral_chi_pow_succ`: THE STEP.
  `∫ χ (τ Y)^(m+1) ∏_{f ∈ S} χ (τ X f)` is `4 / (m + card S + 3)` times
  `m ∫ χ (τ Y)^(m-1) ∏_S + ∑_{f ∈ S} χ ((X f)⁻¹ Y) / 2 · ∫ χ (τ Y)^m ∏_{S less f}`.
* `wF m j N`: the weight of `j` fused factors among `N`, by the recursion
  `wF (m+2) j N = 4 / (m + N + 4) · ((m+1) wF m j N + j wF (m+1) (j-1) (N-1))`,
  `wF 0 j N = [j = 0]`, `wF 1 j N = [j = 1] · 4 / (N + 3)`. `wF_nonneg`, `wF_anti` (it falls
  when `N` rises).
* `integral_chi_pow_prod`: THE STATEMENT.
  `∫ χ (τ Y)^m ∏_{f ∈ S} χ (τ X f) = ∑_{T ⊆ S} wF m (card T) (card S) ·
  ∏_{f ∈ T} χ ((X f)⁻¹ Y) / 2 · ∫ ∏_{f ∈ S less T} χ (τ X f)`:
  the factors of `T` are fused with `Y`, the others are left.
* `wF_zero_zero`, `wF_one_one`: `wF m 0 0 = ∫ χ^m` and `wF m 1 1 = ∫ χ^(m+1)`.
* `integral_chi_pow_mul_chi`: `∫ χ (τ Y)^m χ (τ X) = (∫ χ^(m+1)) · χ (X⁻¹ Y) / 2`.

The step is `integral_chi_first_all` at the index set of `m` copies of `Y` and `S`; the
statement follows by induction on `m`, with the sum over the subsets and their members
rearranged by `sum_powerset_filter_erase`.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PowersOfOneCharacterAtASiteOfSU2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.SiteIntegralOfCharactersOfSU2AtEveryNumberOfFactors4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D (sum_powerset_filter_erase)
open Aperanton.SU2HotWitness (charPlaq_eq)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The step -/

theorem chi_one : χ (1 : SU2Group) = 2 := by
  rw [charPlaq_eq]
  simp

/-- The member of the family of `m` copies of `Y` and the members `X f`. -/
def copyFun {ι : Type*} (m : ℕ) (Y : SU2Group) (X : ι → SU2Group) : Fin m ⊕ ι → SU2Group :=
  Sum.elim (fun _ ↦ Y) X

/-- The index set of `m` copies and the set `S`. -/
def copySet {ι : Type*} (m : ℕ) (S : Finset ι) : Finset (Fin m ⊕ ι) :=
  (Finset.univ : Finset (Fin m)).disjSum S

theorem card_copySet {ι : Type*} (m : ℕ) (S : Finset ι) :
    (copySet m S).card = m + S.card := by
  unfold copySet
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]

theorem prod_copySet {ι : Type*} (m : ℕ) (S : Finset ι) (Y : SU2Group) (X : ι → SU2Group)
    (τ : SU2Group) :
    ∏ b ∈ copySet m S, χ (τ * copyFun m Y X b) = χ (τ * Y) ^ m * ∏ f ∈ S, χ (τ * X f) := by
  unfold copySet copyFun
  rw [Finset.prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem copySet_erase_inl {ι : Type*} [DecidableEq ι] (m : ℕ) (S : Finset ι) (a : Fin m) :
    (copySet m S).erase (Sum.inl a) = ((Finset.univ : Finset (Fin m)).erase a).disjSum S := by
  unfold copySet
  ext x
  cases x with
  | inl b => simp [Finset.inl_mem_disjSum]
  | inr f => simp [Finset.inr_mem_disjSum]

theorem copySet_erase_inr {ι : Type*} [DecidableEq ι] (m : ℕ) (S : Finset ι) (f : ι) :
    (copySet m S).erase (Sum.inr f) = copySet m (S.erase f) := by
  unfold copySet
  ext x
  cases x with
  | inl b => simp [Finset.inl_mem_disjSum]
  | inr g => simp [Finset.inr_mem_disjSum]

theorem prod_copySet_erase_inl {ι : Type*} [DecidableEq ι] (m : ℕ) (S : Finset ι) (a : Fin m)
    (Y : SU2Group) (X : ι → SU2Group) (τ : SU2Group) :
    ∏ b ∈ (copySet m S).erase (Sum.inl a), χ (τ * copyFun m Y X b) =
      χ (τ * Y) ^ (m - 1) * ∏ f ∈ S, χ (τ * X f) := by
  rw [copySet_erase_inl]
  unfold copyFun
  rw [Finset.prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const]
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

/-- **The step.** One more power of `χ (τ Y)` against a product. -/
theorem integral_chi_pow_succ {ι : Type*} [DecidableEq ι] (Y : SU2Group) (m : ℕ) (S : Finset ι)
    (X : ι → SU2Group) :
    ∫ τ, χ (τ * Y) ^ (m + 1) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      4 / ((m : ℝ) + S.card + 3) *
        ((m : ℝ) * ∫ τ, χ (τ * Y) ^ (m - 1) * ∏ f ∈ S, χ (τ * X f) ∂μH +
          ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
            ∫ τ, χ (τ * Y) ^ m * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH) := by
  have h := integral_chi_first_all Y (copySet m S) (copyFun m Y X)
  have e1 : (fun τ : SU2Group ↦ χ (τ * Y) * ∏ b ∈ copySet m S, χ (τ * copyFun m Y X b)) =
      fun τ ↦ χ (τ * Y) ^ (m + 1) * ∏ f ∈ S, χ (τ * X f) := by
    funext τ
    rw [prod_copySet, pow_succ]
    ring
  rw [e1] at h
  rw [h, card_copySet]
  have ec : (((m + S.card : ℕ) : ℝ)) + 3 = (m : ℝ) + S.card + 3 := by
    push_cast
    ring
  rw [ec]
  congr 1
  unfold copySet
  rw [Finset.sum_disjSum]
  have hl : ∑ a ∈ (Finset.univ : Finset (Fin m)),
      χ ((copyFun m Y X (Sum.inl a))⁻¹ * Y) / 2 *
        ∫ τ, ∏ j ∈ ((Finset.univ : Finset (Fin m)).disjSum S).erase (Sum.inl a),
          χ (τ * copyFun m Y X j) ∂μH =
      (m : ℝ) * ∫ τ, χ (τ * Y) ^ (m - 1) * ∏ f ∈ S, χ (τ * X f) ∂μH := by
    have hterm : ∀ a ∈ (Finset.univ : Finset (Fin m)),
        χ ((copyFun m Y X (Sum.inl a))⁻¹ * Y) / 2 *
          ∫ τ, ∏ j ∈ ((Finset.univ : Finset (Fin m)).disjSum S).erase (Sum.inl a),
            χ (τ * copyFun m Y X j) ∂μH =
        ∫ τ, χ (τ * Y) ^ (m - 1) * ∏ f ∈ S, χ (τ * X f) ∂μH := by
      intro a _
      have e2 : χ ((copyFun m Y X (Sum.inl a))⁻¹ * Y) / 2 = 1 := by
        unfold copyFun
        simp only [Sum.elim_inl, inv_mul_cancel, chi_one]
        norm_num
      have e3 : (fun τ : SU2Group ↦
          ∏ j ∈ ((Finset.univ : Finset (Fin m)).disjSum S).erase (Sum.inl a),
            χ (τ * copyFun m Y X j)) =
          fun τ ↦ χ (τ * Y) ^ (m - 1) * ∏ f ∈ S, χ (τ * X f) := by
        funext τ
        exact prod_copySet_erase_inl m S a Y X τ
      rw [e2, e3, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hr : ∑ f ∈ S, χ ((copyFun m Y X (Sum.inr f))⁻¹ * Y) / 2 *
        ∫ τ, ∏ j ∈ ((Finset.univ : Finset (Fin m)).disjSum S).erase (Sum.inr f),
          χ (τ * copyFun m Y X j) ∂μH =
      ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
        ∫ τ, χ (τ * Y) ^ m * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have e3 : (fun τ : SU2Group ↦
        ∏ j ∈ ((Finset.univ : Finset (Fin m)).disjSum S).erase (Sum.inr f),
          χ (τ * copyFun m Y X j)) =
        fun τ ↦ χ (τ * Y) ^ m * ∏ j ∈ S.erase f, χ (τ * X j) := by
      funext τ
      have e4 := copySet_erase_inr m S f
      unfold copySet at e4
      rw [e4]
      exact prod_copySet m (S.erase f) Y X τ
    rw [e3]
    rfl
  rw [hl, hr]

/-! ## Section 2. The weights -/

/-- The weight of `j` fused factors among `N`, at the power `m`. -/
def wF : ℕ → ℕ → ℕ → ℝ
  | 0, j, _ => if j = 0 then 1 else 0
  | 1, j, N => if j = 1 then 4 / ((N : ℝ) + 3) else 0
  | (m + 2), j, N =>
    4 / ((m : ℝ) + N + 4) *
      (((m : ℝ) + 1) * wF m j N + (j : ℝ) * wF (m + 1) (j - 1) (N - 1))

theorem wF_zero (j N : ℕ) : wF 0 j N = if j = 0 then 1 else 0 := by
  rw [wF]

theorem wF_one (j N : ℕ) : wF 1 j N = if j = 1 then 4 / ((N : ℝ) + 3) else 0 := by
  rw [wF]

theorem wF_succ_succ (m j N : ℕ) :
    wF (m + 2) j N = 4 / ((m : ℝ) + N + 4) *
      (((m : ℝ) + 1) * wF m j N + (j : ℝ) * wF (m + 1) (j - 1) (N - 1)) := by
  rw [wF]

/-- The weights are not negative. -/
theorem wF_nonneg : ∀ (n m j N : ℕ), m ≤ n → 0 ≤ wF m j N := by
  intro n
  induction n with
  | zero =>
    intro m j N hm
    have h0 : m = 0 := Nat.le_zero.mp hm
    subst h0
    rw [wF_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    intro m j N hm
    match m, hm with
    | 0, _ =>
      rw [wF_zero]
      split_ifs <;> norm_num
    | 1, _ =>
      rw [wF_one]
      split_ifs
      · positivity
      · exact le_rfl
    | (k + 2), hk =>
      rw [wF_succ_succ]
      have h1 : 0 ≤ wF k j N := ih k j N (by omega)
      have h2 : 0 ≤ wF (k + 1) (j - 1) (N - 1) := ih (k + 1) (j - 1) (N - 1) (by omega)
      positivity

theorem wF_nonneg' (m j N : ℕ) : 0 ≤ wF m j N := wF_nonneg m m j N le_rfl

/-- The weights fall when the number of the other factors rises. -/
theorem wF_anti : ∀ (n m j N N' : ℕ), m ≤ n → N' ≤ N → wF m j N ≤ wF m j N' := by
  intro n
  induction n with
  | zero =>
    intro m j N N' hm _
    have h0 : m = 0 := Nat.le_zero.mp hm
    subst h0
    rw [wF_zero, wF_zero]
  | succ n ih =>
    intro m j N N' hm hN
    match m, hm with
    | 0, _ => rw [wF_zero, wF_zero]
    | 1, _ =>
      rw [wF_one, wF_one]
      split_ifs
      · have hc : ((N' : ℝ)) ≤ N := by exact_mod_cast hN
        have hp : (0 : ℝ) < (N' : ℝ) + 3 := by positivity
        exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
      · exact le_rfl
    | (k + 2), hk =>
      rw [wF_succ_succ, wF_succ_succ]
      have hc : ((N' : ℝ)) ≤ N := by exact_mod_cast hN
      have h1 : wF k j N ≤ wF k j N' := ih k j N N' (by omega) hN
      have h2 : wF (k + 1) (j - 1) (N - 1) ≤ wF (k + 1) (j - 1) (N' - 1) :=
        ih (k + 1) (j - 1) (N - 1) (N' - 1) (by omega) (by omega)
      have p1 : 0 ≤ wF k j N := wF_nonneg' k j N
      have p2 : 0 ≤ wF (k + 1) (j - 1) (N - 1) := wF_nonneg' _ _ _
      have hpos : (0 : ℝ) < (k : ℝ) + N' + 4 := by positivity
      have hf : 4 / ((k : ℝ) + N + 4) ≤ 4 / ((k : ℝ) + N' + 4) :=
        div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      have hs : ((k : ℝ) + 1) * wF k j N + (j : ℝ) * wF (k + 1) (j - 1) (N - 1) ≤
          ((k : ℝ) + 1) * wF k j N' + (j : ℝ) * wF (k + 1) (j - 1) (N' - 1) := by
        have a1 : ((k : ℝ) + 1) * wF k j N ≤ ((k : ℝ) + 1) * wF k j N' :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have a2 : (j : ℝ) * wF (k + 1) (j - 1) (N - 1) ≤
            (j : ℝ) * wF (k + 1) (j - 1) (N' - 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have hs0 : 0 ≤ ((k : ℝ) + 1) * wF k j N + (j : ℝ) * wF (k + 1) (j - 1) (N - 1) := by
        positivity
      have hf0 : (0 : ℝ) ≤ 4 / ((k : ℝ) + N' + 4) := by positivity
      exact mul_le_mul hf hs hs0 hf0

/-- The recursion of the weights in one form for every power. -/
theorem wF_succ (m j N : ℕ) :
    wF (m + 1) j N = 4 / ((m : ℝ) + N + 3) *
      ((m : ℝ) * wF (m - 1) j N + (j : ℝ) * wF m (j - 1) (N - 1)) := by
  cases m with
  | zero =>
    have e0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    rw [zero_add, wF_one, wF_zero, e0, zero_mul, zero_add, zero_add]
    rcases j with _ | _ | j <;> simp [wF_zero]
  | succ k =>
    have h := wF_succ_succ k j N
    have e2 : k + 1 + 1 = k + 2 := rfl
    have e3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      push_cast
      ring
    have e4 : (k : ℝ) + 1 + N + 3 = (k : ℝ) + N + 4 := by ring
    rw [e2, h, Nat.add_sub_cancel, e3, e4]

/-! ## Section 3. The statement -/

/-- The product of the fused factors of a set. -/
def fuse {ι : Type*} (Y : SU2Group) (X : ι → SU2Group) (T : Finset ι) : ℝ :=
  ∏ f ∈ T, (χ ((X f)⁻¹ * Y) / 2)

/-- The integral of the product of the characters over a set. -/
def rest {ι : Type*} (X : ι → SU2Group) (R : Finset ι) : ℝ :=
  ∫ τ, ∏ f ∈ R, χ (τ * X f) ∂μH

theorem fuse_mul_erase {ι : Type*} [DecidableEq ι] (Y : SU2Group) (X : ι → SU2Group)
    {A : Finset ι} {f : ι} (hf : f ∈ A) :
    χ ((X f)⁻¹ * Y) / 2 * fuse Y X (A.erase f) = fuse Y X A := by
  unfold fuse
  exact Finset.mul_prod_erase A (fun g ↦ χ ((X g)⁻¹ * Y) / 2) hf

theorem erase_sdiff_erase {ι : Type*} [DecidableEq ι] {S A : Finset ι} {f : ι} (hf : f ∈ A) :
    S.erase f \ A.erase f = S \ A := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hxf, hxS⟩, hx⟩
    exact ⟨hxS, fun hxA ↦ hx ⟨hxf, hxA⟩⟩
  · rintro ⟨hxS, hxA⟩
    exact ⟨⟨fun h ↦ hxA (h ▸ hf), hxS⟩, fun h ↦ hxA h.2⟩

/-- The sum over the members of a set and the subsets of the set less the member, as a sum over
the subsets with a member taken out. -/
theorem sum_fuse_erase {ι : Type*} [DecidableEq ι] (Y : SU2Group) (X : ι → SU2Group)
    (S : Finset ι) (k : ℕ) :
    ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
        ∑ B ∈ (S.erase f).powerset,
          wF k B.card (S.card - 1) * fuse Y X B * rest X (S.erase f \ B) =
      ∑ A ∈ S.powerset,
        (A.card : ℝ) * (wF k (A.card - 1) (S.card - 1) * fuse Y X A * rest X (S \ A)) := by
  have hre := sum_powerset_filter_erase S (fun _ : ι ↦ True)
    (fun B f ↦ χ ((X f)⁻¹ * Y) / 2 *
      (wF k B.card (S.card - 1) * fuse Y X B * rest X (S.erase f \ B)))
  have eT : ∀ A : Finset ι, A.filter (fun _ : ι ↦ True) = A := fun A ↦
    Finset.filter_true_of_mem fun _ _ ↦ trivial
  simp only [eT] at hre
  have e1 : ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
        ∑ B ∈ (S.erase f).powerset,
          wF k B.card (S.card - 1) * fuse Y X B * rest X (S.erase f \ B) =
      ∑ f ∈ S, ∑ B ∈ (S.erase f).powerset, χ ((X f)⁻¹ * Y) / 2 *
        (wF k B.card (S.card - 1) * fuse Y X B * rest X (S.erase f \ B)) :=
    Finset.sum_congr rfl fun f _ ↦ Finset.mul_sum _ _ _
  rw [e1, ← hre]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hA : ∀ f ∈ A, χ ((X f)⁻¹ * Y) / 2 *
      (wF k (A.erase f).card (S.card - 1) * fuse Y X (A.erase f) *
        rest X (S.erase f \ A.erase f)) =
      wF k (A.card - 1) (S.card - 1) * fuse Y X A * rest X (S \ A) := by
    intro f hf
    rw [Finset.card_erase_of_mem hf, erase_sdiff_erase hf, ← fuse_mul_erase Y X hf]
    ring
  rw [Finset.sum_congr rfl hA, Finset.sum_const, nsmul_eq_mul]

/-- **The statement.** A power of `χ (τ Y)` against a product, by the fused factors. -/
theorem integral_chi_pow_prod_aux {ι : Type*} [DecidableEq ι] (Y : SU2Group)
    (X : ι → SU2Group) :
    ∀ (n m : ℕ), m ≤ n → ∀ S : Finset ι,
      ∫ τ, χ (τ * Y) ^ m * ∏ f ∈ S, χ (τ * X f) ∂μH =
        ∑ T ∈ S.powerset, wF m T.card S.card * fuse Y X T * rest X (S \ T) := by
  intro n
  induction n with
  | zero =>
    intro m hm S
    have h0 : m = 0 := Nat.le_zero.mp hm
    subst h0
    simp only [pow_zero, one_mul]
    rw [Finset.sum_eq_single (∅ : Finset ι)]
    · simp [wF_zero, fuse, rest]
    · intro T _ hT
      have hc : T.card ≠ 0 := fun h ↦ hT (Finset.card_eq_zero.mp h)
      simp [wF_zero, hc]
    · intro h
      exact absurd (Finset.empty_mem_powerset S) h
  | succ n ih =>
    intro m hm S
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact ih 0 (Nat.zero_le n) S
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk : k ≤ n := by omega
      have ih1 := ih (k - 1) (by omega) S
      have ih2 : ∀ f ∈ S, ∫ τ, χ (τ * Y) ^ k * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
          ∑ B ∈ (S.erase f).powerset,
            wF k B.card (S.card - 1) * fuse Y X B * rest X (S.erase f \ B) := by
        intro f hf
        rw [ih k hk (S.erase f), Finset.card_erase_of_mem hf]
      have e2 : ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
            ∫ τ, χ (τ * Y) ^ k * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
          ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
            ∑ B ∈ (S.erase f).powerset,
              wF k B.card (S.card - 1) * fuse Y X B * rest X (S.erase f \ B) :=
        Finset.sum_congr rfl fun f hf ↦ by rw [ih2 f hf]
      rw [integral_chi_pow_succ Y k S X, ih1, e2, sum_fuse_erase Y X S k, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [wF_succ k T.card S.card]
      ring

theorem integral_chi_pow_prod {ι : Type*} [DecidableEq ι] (Y : SU2Group) (m : ℕ)
    (S : Finset ι) (X : ι → SU2Group) :
    ∫ τ, χ (τ * Y) ^ m * ∏ f ∈ S, χ (τ * X f) ∂μH =
      ∑ T ∈ S.powerset, wF m T.card S.card * fuse Y X T * rest X (S \ T) :=
  integral_chi_pow_prod_aux Y X m m le_rfl S

/-! ## Section 4. The weights at no factor and at one factor are moments -/

theorem rest_empty {ι : Type*} (X : ι → SU2Group) : rest X (∅ : Finset ι) = 1 := by
  have : IsProbabilityMeasure (probHaar SU2Group) := ⟨probHaar_univ SU2Group⟩
  unfold rest
  simp

/-- The weight of no fused factor among none is the moment of the character. -/
theorem wF_zero_zero (m : ℕ) : wF m 0 0 = ∫ τ, χ τ ^ m ∂μH := by
  have h := integral_chi_pow_prod (1 : SU2Group) m (∅ : Finset Unit) (fun _ ↦ (1 : SU2Group))
  simp only [mul_one, Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton,
    Finset.card_empty, Finset.sdiff_self] at h
  rw [h, rest_empty]
  simp [fuse]

/-- The weight of one fused factor among one is the next moment of the character. -/
theorem wF_one_one (m : ℕ) : wF m 1 1 = ∫ τ, χ τ ^ (m + 1) ∂μH := by
  have h := integral_chi_pow_prod (1 : SU2Group) m ({()} : Finset Unit)
    (fun _ ↦ (1 : SU2Group))
  have hp : ({()} : Finset Unit).powerset = {∅, {()}} := by decide
  have hne : (∅ : Finset Unit) ≠ {()} := by decide
  have e1 : (fun τ : SU2Group ↦ χ (τ * 1) ^ m * ∏ f ∈ ({()} : Finset Unit), χ (τ * 1)) =
      fun τ ↦ χ τ ^ (m + 1) := by
    funext τ
    simp only [mul_one, Finset.prod_singleton]
    rw [pow_succ]
  rw [e1] at h
  rw [h, hp, Finset.sum_pair hne]
  have r1 : rest (fun _ : Unit ↦ (1 : SU2Group)) ({()} \ ∅) = 0 := by
    unfold rest
    simp only [Finset.sdiff_empty, Finset.prod_singleton]
    exact integral_chi_one 1
  have r2 : rest (fun _ : Unit ↦ (1 : SU2Group)) ({()} \ {()}) = 1 := by
    rw [Finset.sdiff_self]
    exact rest_empty _
  rw [r1, r2]
  simp [fuse, chi_one]

/-- A power of one character against one more character. -/
theorem integral_chi_pow_mul_chi (Y X : SU2Group) (m : ℕ) :
    ∫ τ, χ (τ * Y) ^ m * χ (τ * X) ∂μH =
      (∫ τ, χ τ ^ (m + 1) ∂μH) * (χ (X⁻¹ * Y) / 2) := by
  have h := integral_chi_pow_prod Y m ({()} : Finset Unit) (fun _ ↦ X)
  have hp : ({()} : Finset Unit).powerset = {∅, {()}} := by decide
  have hne : (∅ : Finset Unit) ≠ {()} := by decide
  simp only [Finset.prod_singleton] at h
  rw [h, hp, Finset.sum_pair hne]
  have r1 : rest (fun _ : Unit ↦ X) ({()} \ ∅) = 0 := by
    unfold rest
    simp only [Finset.sdiff_empty, Finset.prod_singleton]
    exact integral_chi_one X
  have r2 : rest (fun _ : Unit ↦ X) ({()} \ {()}) = 1 := by
    rw [Finset.sdiff_self]
    exact rest_empty _
  rw [r1, r2, ← wF_one_one]
  simp [fuse]

end

end Aperanton.PowersOfOneCharacterAtASiteOfSU2
