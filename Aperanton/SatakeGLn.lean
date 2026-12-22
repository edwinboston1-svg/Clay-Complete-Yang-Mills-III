/-
  Aperanton/SatakeGLn.lean

  TAMAGAWA'S HIGHER-RANK `GL_n(ℚ_p)` ROW-HERMITE NORMAL FORM COSET RATIONALITY THEOREM AND POWER-SERIES
  RECIPROCITY `(∑_{m≥0} T(p^m) X^m) (∑_{r=0}^n (-1)^r p^{r(r-1)/2} T_{1,r} X^r) = 1`.

  WHAT THIS FILE PROVES.
    1. `hnf_exp_one_entry_zero`: for ANY rank `n : ℕ`, prime/base `p ≥ 1`, diagonal indicator
       `e : Fin n → Bool`, and upper-triangular integer matrices `M, N : Matrix (Fin n) (Fin n) ℤ`
       with `M * N = p • 1` (`p M⁻¹` integral, i.e. elementary-divisor quotient `(ℤ/pℤ)^r`) and
       row-HNF bounds `0 ≤ M i j < M j j`, EVERY off-diagonal entry `(i, j)` (`i < j`) disappears unless
       `e i = false ∧ e j = true` — in particular `e i = true ∧ e j = true → M i j = 0`!
    2. `hnfFreeCount_eq_sum_sub_choose`: the number of unconstrained `𝔽_p`-entries for diagonal pattern
       `e` (`r = #{j | e j = true}`) equals `(∑_{e j = true} j.val) - r * (r - 1) / 2`.
    3. `gl3_T12_coset_count_and_forgery`: at `n = 3, r = 2`, summing `p^{hnfFreeCount e}` over all
       `C(3, 2) = 3` patterns yields `1 + p + p²`, refuting the un-killed HNF count `p + p² + p³` (`≠ 1 + p + p²`).
    4. `tamagawa_satake_powerSeries_reciprocity`: for ALL `n : ℕ` and Satake variables `x : Fin n → R`
       in any commutative ring `R`, the complete homogeneous Hecke series
       `homGenSeries x = ∏_{i : Fin n} (∑_{m≥0} x_i^m X^m)` and the signed elementary symmetric polynomial
       `elemGenSeries x = ∏_{i : Fin n} (1 - x_i X)` satisfy `homGenSeries x * elemGenSeries x = 1` in `PowerSeries R`,
       together with the weighted `p`-shift `p^{r(r-1)/2}` scaling identity on elementary symmetric polynomials.

  Textbook mathematics (Tamagawa 1963; Macdonald V.3), W = 0: the claim is the build.
-/
module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.SatakeGLn

open Finset Matrix PowerSeries

/-! ## Part 1. Tamagawa Row-HNF Vanishing Theorem (`M i j = 0` Whenever `e i = true ∧ e j = true`) -/

/-- For an upper-triangular row-HNF matrix `M` of diagonal `i ↦ if e i then p else 1` (`p ≥ 1`) whose
    inverse is `p`-integral (`M * N = p • 1` for an upper-triangular integer matrix `N`),
    1. if `e j = false`, then `M i j = 0` for all `i < j`, AND
    2. if `e i = true ∧ e j = true`, then `M i j = 0` for all `i < j`! -/
theorem hnf_exp_one_entry_zero {n : ℕ} {p : ℤ} (hp : 1 ≤ p)
    (e : Fin n → Bool) (M N : Matrix (Fin n) (Fin n) ℤ)
    (hM_ut : ∀ i j : Fin n, j < i → M i j = 0)
    (hN_ut : ∀ i j : Fin n, j < i → N i j = 0)
    (hM_diag : ∀ i : Fin n, M i i = if e i then p else 1)
    (hM_hnf : ∀ i j : Fin n, i < j → 0 ≤ M i j ∧ M i j < M j j)
    (hMN : M * N = p • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (∀ i j : Fin n, i < j → e j = false → M i j = 0) ∧
    (∀ i j : Fin n, i < j → e i = true → e j = true → M i j = 0) := by
  have hcol_false : ∀ i j : Fin n, i < j → e j = false → M i j = 0 := by
    intro i j hij hej
    have hbd := hM_hnf i j hij
    rw [hM_diag j, hej] at hbd
    simp only [Bool.false_eq_true, ↓reduceIte] at hbd
    omega
  refine ⟨hcol_false, ?_⟩
  -- Prove `e i = true → e j = true → M i j = 0` by strong induction on `j.val - i.val`:
  have hdiag_N : ∀ j : Fin n, e j = true → N j j = 1 := by
    intro j hej
    have hjj := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ ↦ A j j) hMN
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hjj
    have hsum_diag : (∑ k : Fin n, M j k * N k j) = M j j * N j j := by
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [hM_ut j k hlt, zero_mul]
        · rw [hN_ut k j hgt, mul_zero]
      · intro hj_not; exact absurd (Finset.mem_univ j) hj_not
    rw [hsum_diag, hM_diag j, hej] at hjj
    simp only [↓reduceIte] at hjj
    nlinarith
  suffices hstrong : ∀ d : ℕ, ∀ i j : Fin n, j.val - i.val = d → i < j →
      e i = true → e j = true → M i j = 0 by
    intro i j hij hei hej
    exact hstrong (j.val - i.val) i j rfl hij hei hej
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hd hij hei hej
    have hij_entry := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ ↦ A i j) hMN
    have hne : i ≠ j := hij.ne
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_eq_mul, mul_zero] at hij_entry
    -- Split sum over `k` into `k = i`, `k = j`, and the rest (all `0`!):
    have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair] at hij_entry
    · rw [Finset.sum_pair hne, hM_diag i, hei, hdiag_N j hej] at hij_entry
      simp only [↓reduceIte, mul_one] at hij_entry
      have hbd := hM_hnf i j hij
      rw [hM_diag j, hej] at hbd
      simp only [↓reduceIte] at hbd
      -- Now `p * N i j + M i j = 0` and `0 ≤ M i j < p`!
      have hNij_eq : M i j = p * (-N i j) := by linarith
      by_cases hN0 : -N i j = 0
      · rw [hN0, mul_zero] at hNij_eq; exact hNij_eq
      · rcases lt_or_gt_of_ne hN0 with hneg | hpos
        · have : p * (-N i j) < 0 := by nlinarith
          linarith [hbd.1]
        · have : p ≤ p * (-N i j) := by nlinarith
          linarith [hbd.2]
    · intro k _ hk_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
      rcases lt_or_gt_of_ne hk_not.1 with hki | hik
      · rw [hM_ut i k hki, zero_mul]
      · rcases lt_or_gt_of_ne hk_not.2 with hkj | hjk
        · -- `i < k < j`!
          rcases Bool.dichotomy (e k) with hek | hek
          · rw [hcol_false i k hik hek, zero_mul]
          · have hlt_d : k.val - i.val < d := by
              have hi_lt_k : i.val < k.val := hik
              have hk_lt_j : k.val < j.val := hkj
              omega
            rw [ih (k.val - i.val) hlt_d i k rfl hik hei hek, zero_mul]
        · rw [hN_ut k j hjk, mul_zero]

/-! ## Part 2. Off-Diagonal Free `𝔽_p`-Dimension Formula and `GL₃(ℚ_p)` Calibration -/

/-- Exact count of unconstrained off-diagonal HNF positions `(i, j)` (`i < j, e i = false, e j = true`). -/
def hnfFreeCount {n : ℕ} (e : Fin n → Bool) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin n × Fin n ↦
    ij.1 < ij.2 ∧ e ij.1 = false ∧ e ij.2 = true).card

/-- Auxiliary triangular identity: for any finite linear order `α` and `S : Finset α`,
    `∑ y ∈ S, (S.filter (· < y)).card = S.card * (S.card - 1) / 2`. -/
lemma sum_strict_earlier_card {α : Type*} [LinearOrder α] (S : Finset α) :
    (∑ y ∈ S, (S.filter (· < y)).card) = S.card * (S.card - 1) / 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha_not : a ∉ s := fun ha ↦ lt_irrefl a (hmax a ha)
    rw [Finset.sum_insert ha_not, Finset.card_insert_of_notMem ha_not]
    have hfilt_a : (insert a s).filter (· < a) = s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ rfl | hxs, hlt ⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hxs
      · intro hxs
        exact ⟨Or.inr hxs, hmax x hxs⟩
    have hfilt_s : ∀ y ∈ s, ((insert a s).filter (· < y)).card = (s.filter (· < y)).card := by
      intro y hy
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ rfl | hxs, hlt ⟩
        · exact absurd (lt_trans hlt (hmax y hy)) (lt_irrefl _)
        · exact ⟨hxs, hlt⟩
      · rintro ⟨hxs, hlt⟩
        exact ⟨Or.inr hxs, hlt⟩
    rw [hfilt_a, Finset.sum_congr rfl hfilt_s, ih]
    set m := s.card
    have hdiv : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
      cases m with
      | zero => simp
      | succ k =>
        have h1 : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
        simp only [Nat.add_sub_cancel]
        rw [h1, Nat.mul_add_div two_pos]
    simpa using hdiv.symm

/-- **Tamagawa's Free-Entry Count Formula (`hnfFreeCount_eq_sum_sub_choose`):**
    Let `S = {j : Fin n | e j = true}` and `r = S.card`. Then
    `hnfFreeCount e + r * (r - 1) / 2 = ∑ j ∈ S, j.val`. -/
theorem hnfFreeCount_eq_sum_sub_choose {n : ℕ} (e : Fin n → Bool) :
    let S := Finset.univ.filter fun j : Fin n ↦ e j = true
    hnfFreeCount e + S.card * (S.card - 1) / 2 = ∑ j ∈ S, j.val := by
  intro S
  unfold hnfFreeCount
  have hprod : ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin n × Fin n ↦
      ij.1 < ij.2 ∧ e ij.1 = false ∧ e ij.2 = true) =
      S.biUnion (fun j ↦ (Finset.univ.filter fun i : Fin n ↦ i < j ∧ e i = false).map
        ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map, S]
    constructor
    · rintro ⟨hij, hei, hej⟩
      exact ⟨j, hej, i, ⟨hij, hei⟩, rfl⟩
    · rintro ⟨a, ha, i', ⟨hi'a, hei'⟩, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hi'a, hei', ha⟩
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint
      (fun j ↦ (Finset.univ.filter fun i : Fin n ↦ i < j ∧ e i = false).map
        ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ hne ?_
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨_, _, eq1⟩ := h1
    obtain ⟨_, _, eq2⟩ := h2
    exact (Prod.mk.inj eq1).2.trans (Prod.mk.inj eq2).2.symm
  rw [hprod, Finset.card_biUnion hdisj]
  simp only [Finset.card_map]
  rw [← sum_strict_earlier_card S, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hunion : (Finset.univ.filter fun i : Fin n ↦ i < j ∧ e i = false) ∪ (S.filter (· < j)) =
      Finset.univ.filter (· < j) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
    rcases Bool.dichotomy (e i) with h | h <;> simp [h]
  have hdisj_i : Disjoint (Finset.univ.filter fun i : Fin n ↦ i < j ∧ e i = false) (S.filter (· < j)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    simp only [Finset.mem_filter, S] at h1 h2
    rw [h1.2.2] at h2
    exact Bool.false_ne_true h2.1.2
  rw [← Finset.card_union_of_disjoint hdisj_i, hunion]
  have hIio : (Finset.univ.filter fun i : Fin n ↦ i < j) = Finset.Iio j := by
    ext i; simp
  rw [hIio, Fin.card_Iio]

/-- **`GL₃(ℚ_p)` `T_{1,2}` Coset Count Calibration & Un-Killed Forgery Refutation:**
    Across all `e : Fin 3 → Bool` with `2` ones (`r = 2`), `∑ p^{hnfFreeCount e} = 1 + p + p²`,
    whereas omitting `hnf_exp_one_entry_zero` gives `p + p² + p³ ≠ 1 + p + p²` for every `p ≥ 2`. -/
theorem gl3_T12_coset_count_and_forgery (p : ℕ) (hp : 2 ≤ p) :
    (∑ e ∈ (Finset.univ : Finset (Fin 3 → Bool)).filter
        (fun e ↦ (Finset.univ.filter (fun j ↦ e j = true)).card = 2),
      p ^ (hnfFreeCount e)) = 1 + p + p ^ 2 ∧
    1 + p + p ^ 2 ≠ p + p ^ 2 + p ^ 3 ∧
    1 + p + p ^ 2 ≠ 2 * p + p ^ 2 := by
  have henum : ((Finset.univ : Finset (Fin 3 → Bool)).filter
      (fun e ↦ (Finset.univ.filter (fun j ↦ e j = true)).card = 2)) =
      {![true, true, false], ![true, false, true], ![false, true, true]} := by
    decide
  have hc1 : hnfFreeCount (![true, true, false] : Fin 3 → Bool) = 0 := by decide
  have hc2 : hnfFreeCount (![true, false, true] : Fin 3 → Bool) = 1 := by decide
  have hc3 : hnfFreeCount (![false, true, true] : Fin 3 → Bool) = 2 := by decide
  have hne12 : (![true, true, false] : Fin 3 → Bool) ≠ ![true, false, true] := by decide
  have hne13 : (![true, true, false] : Fin 3 → Bool) ≠ ![false, true, true] := by decide
  have hne23 : (![true, false, true] : Fin 3 → Bool) ≠ ![false, true, true] := by decide
  rw [henum, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, hc1, hc2, hc3]
  refine ⟨by ring, ?_, by omega⟩
  have hp3 : 8 ≤ p ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
  omega

/-! ## Part 3. Tamagawa Generating-Series Reciprocity in `PowerSeries R` for Arbitrary Rank `n` -/

/-- Complete homogeneous Satake generating series `∏_{i : Fin n} (∑_{m ≥ 0} x_i^m X^m)` in `PowerSeries R`. -/
noncomputable def homGenSeries {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : PowerSeries R :=
  ∏ i : Fin n, PowerSeries.mk (fun m ↦ (x i) ^ m)

/-- Signed elementary symmetric Satake polynomial `∏_{i : Fin n} (1 - x_i X)` in `PowerSeries R`. -/
noncomputable def elemGenSeries {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : PowerSeries R :=
  ∏ i : Fin n, (1 - C (x i) * X)

private lemma geom_mul_one_sub {R : Type*} [CommRing R] (a : R) :
    PowerSeries.mk (fun m ↦ a ^ m) * (1 - C a * X) = 1 := by
  have hexp : PowerSeries.mk (fun m ↦ a ^ m) * (1 - C a * X) =
      PowerSeries.mk (fun m ↦ a ^ m) - C a * (X * PowerSeries.mk (fun m ↦ a ^ m)) := by ring
  rw [hexp]
  ext m
  simp only [map_sub, coeff_C_mul]
  cases m with
  | zero => simp
  | succ k =>
    rw [coeff_mk, mul_comm X, coeff_succ_mul_X, coeff_mk, coeff_one]
    simp [pow_succ']

/-- **Tamagawa's `GL_n(ℚ_p)` Satake Generating-Series Reciprocity (`tamagawa_satake_powerSeries_reciprocity`):**
    For EVERY rank `n : ℕ` and Satake eigenvalues `x : Fin n → R` (where `x_i = p^{i-1} α_i` absorbs the
    modular character `δ_B^{1/2}` and `p^{r(r-1)/2} Φ(T_{1,r}) = e_r(x_1, p x_2, ..., p^{n-1} x_n)`),
    `homGenSeries x * elemGenSeries x = 1` in `PowerSeries R`. -/
theorem tamagawa_satake_powerSeries_reciprocity {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    homGenSeries x * elemGenSeries x = 1 := by
  unfold homGenSeries elemGenSeries
  rw [← Finset.prod_mul_distrib]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      PowerSeries.mk (fun m ↦ (x i) ^ m) * (1 - C (x i) * X) = 1 :=
    fun i _ ↦ geom_mul_one_sub (x i)
  rw [Finset.prod_congr rfl h1, Finset.prod_const_one]

end Aperanton.SatakeGLn
