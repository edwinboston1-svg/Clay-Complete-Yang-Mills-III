/-
  Aperanton/ComplexValuationPlace.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Module 13 (`(F1)`):
    1. `isAlgClosed_residueField_of_isAlgClosed`: for ANY algebraically closed field `K` and ANY
       valuation subring `A : ValuationSubring K`, `IsLocalRing.ResidueField A` is algebraically
       closed (`IsAlgClosed (IsLocalRing.ResidueField A)`);
    2. `exists_complex_place_above_prime`: for EVERY prime `p`, constructs `A : ValuationSubring ℂ`
       dominating `ℤ_{(p)}` such that `(p : A) ∈ IsLocalRing.maximalIdeal A`,
       `CharP (IsLocalRing.ResidueField A) p`, `IsAlgClosed (IsLocalRing.ResidueField A)`, and
       (for `5 ≤ p`) `IsUnit (2 : A) ∧ IsUnit (3 : A)`;
    3. `omega_or_conj_mem_maximalIdeal`: for any quadratic CM root `ω : ℂ` of `ω² - t ω + p = 0`,
       selects `ω₀ ∈ {ω, t - ω}` satisfying `ω₀² - t ω₀ + p = 0` AND lying in `maximalIdeal A`
       (`IsLocalRing.residue A w = 0`), discharging the maximal-ideal branch of Langlands §49.2 `C3`.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.L2GoodReduction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.ComplexValuationPlace

open IsLocalRing Polynomial Aperanton.L2GoodReduction

/-- The prime ideal `(p)` in `ℤ`. -/
def primeIdealInt (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

theorem primeIdealInt_isPrime (p : ℕ) [Fact p.Prime] : (primeIdealInt p).IsPrime := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hne : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (Ideal.span_singleton_prime hne).mpr hp_int

/-- Canonical ring embedding `ℤ_{(p)} →+* ℂ` sending `a / b` (`p ∤ b`) to `(a : ℂ) / (b : ℂ)`. -/
noncomputable def intAtPrimeToComplex (p : ℕ) [Fact p.Prime] :
    haveI : (primeIdealInt p).IsPrime := primeIdealInt_isPrime p
    Localization.AtPrime (primeIdealInt p) →+* ℂ := by
  letI : (primeIdealInt p).IsPrime := primeIdealInt_isPrime p
  refine IsLocalization.lift (M := (primeIdealInt p).primeCompl) (g := Int.castRingHom ℂ) ?_
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := fun h0 ↦ hy (h0 ▸ Ideal.zero_mem (primeIdealInt p))
  have hyC : (Int.castRingHom ℂ) y ≠ 0 := by
    change (y : ℂ) ≠ 0
    exact Int.cast_ne_zero.mpr hy0
  exact Ne.isUnit hyC

/-- **Universal Residue Algebraic Closure (`isAlgClosed_residueField_of_isAlgClosed`):**
    The residue field of ANY valuation subring `A` of an algebraically closed field `K` is
    algebraically closed. -/
theorem isAlgClosed_residueField_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) :
    IsAlgClosed (ResidueField A) := by
  letI : Nontrivial A := ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsAlgClosed.of_exists_root _ fun q hq_monic hq_irr ↦ ?_
  set n : ℕ := q.natDegree
  have hn_pos : 0 < n := hq_irr.natDegree_pos
  have hc_surj : ∀ i : ℕ, ∃ a : A, residue A a = q.coeff i :=
    fun i ↦ Ideal.Quotient.mk_surjective (q.coeff i)
  choose c hc using hc_surj
  let P : A[X] := X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i
  have hP_deg_lt :
      (∑ i ∈ Finset.range n, C (c i) * (X : A[X]) ^ i).degree < (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_)
    have hi_lt : i < n := Finset.mem_range.mp hi
    calc (C (c i) * (X : A[X]) ^ i).degree
        ≤ (C (c i)).degree + ((X : A[X]) ^ i).degree := degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
      _ = (i : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hi_lt
  have hP_monic : P.Monic := monic_X_pow_add hP_deg_lt
  have hP_natDeg : P.natDegree = n := by
    dsimp [P]
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hP_map_res : P.map (residue A) = q := by
    ext k
    rw [coeff_map]
    dsimp [P]
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk_lt : k < n
    · have hk_ne : ¬ (k = n) := ne_of_lt hk_lt
      simp [hk_ne, Finset.mem_range.mpr hk_lt, hc k]
    · by_cases hk_eq : k = n
      · subst hk_eq
        simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_range, lt_self_iff_false, add_zero, map_one]
        exact hq_monic.coeff_natDegree.symm
      · have hk_gt : n < k := by omega
        have hk_not : k ∉ Finset.range n := fun hm ↦ hk_lt (Finset.mem_range.mp hm)
        simp [hk_eq, hk_not, coeff_eq_zero_of_natDegree_lt hk_gt]
  let P_K : K[X] := P.map A.subtype
  have hPK_monic : P_K.Monic := hP_monic.map A.subtype
  have hPK_natDeg : P_K.natDegree = n := (hP_monic.natDegree_map A.subtype).trans hP_natDeg
  have hPK_deg_ne : P_K.degree ≠ 0 := by
    rw [degree_eq_natDegree hPK_monic.ne_zero, hPK_natDeg]
    exact_mod_cast hn_pos.ne'
  obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root P_K hPK_deg_ne
  have hev_zero : z ^ n + ∑ i ∈ Finset.range n, (c i : K) * z ^ i = 0 := by
    have h1 : P_K.eval z = 0 := hz_root
    dsimp [P_K, P] at h1
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, eval_add, eval_pow, eval_X, eval_finsetSum,
      eval_mul, eval_C] at h1
    exact h1
  have hz_mem : z ∈ A := by
    by_contra hz_not
    have hz0 : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ zero_mem A)
    have hinv_mem : z⁻¹ ∈ A := (A.mem_or_inv_mem z).resolve_left hz_not
    let u : A := ⟨z⁻¹, hinv_mem⟩
    have hu_nu : ¬ IsUnit u := by
      intro hU
      obtain ⟨v, hv⟩ := hU.exists_right_inv
      have hv_eq : z⁻¹ * (v : K) = 1 := congrArg Subtype.val hv
      have hzv : z = (v : K) := by
        calc z = z * (z⁻¹ * (v : K)) := by rw [hv_eq, mul_one]
          _ = (z * z⁻¹) * (v : K) := by ring
          _ = (v : K) := by rw [mul_inv_cancel₀ hz0, one_mul]
      exact hz_not (hzv ▸ v.2)
    have hsum_K : (1 : K) + ∑ i ∈ Finset.range n, (c i : K) * (z⁻¹) ^ (n - i) = 0 := by
      have hmul := congrArg (· * (z⁻¹) ^ n) hev_zero
      simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
      have hzn : z ^ n * (z⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
      rw [hzn] at hmul
      rw [← hmul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
      have hsplit : (z⁻¹) ^ n = (z⁻¹) ^ i * (z⁻¹) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      have hzi : z ^ i * (z⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
      calc (c i : K) * (z⁻¹) ^ (n - i)
          = (c i : K) * (z ^ i * (z⁻¹) ^ i) * (z⁻¹) ^ (n - i) := by rw [hzi, mul_one]
        _ = (c i : K) * z ^ i * ((z⁻¹) ^ i * (z⁻¹) ^ (n - i)) := by ring
        _ = (c i : K) * z ^ i * (z⁻¹) ^ n := by rw [← hsplit]
    let w : A := ∑ i ∈ Finset.range n, c i * u ^ (n - i - 1)
    refine hu_nu (IsUnit.of_mul_eq_one (-w) ?_)
    apply Subtype.ext
    push_cast [u, w]
    have hmul_sum : z⁻¹ * ∑ i ∈ Finset.range n, (c i : K) * (z⁻¹) ^ (n - i - 1) =
        ∑ i ∈ Finset.range n, (c i : K) * (z⁻¹) ^ (n - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hpow_eq : z⁻¹ * (z⁻¹) ^ (n - i - 1) = (z⁻¹) ^ (n - i) := by
        have hk : n - i = (n - i - 1) + 1 := by omega
        conv_rhs => rw [hk, pow_succ']
      calc z⁻¹ * ((c i : K) * (z⁻¹) ^ (n - i - 1))
          = (c i : K) * (z⁻¹ * (z⁻¹) ^ (n - i - 1)) := by ring
        _ = (c i : K) * (z⁻¹) ^ (n - i) := by rw [hpow_eq]
    calc z⁻¹ * -(∑ i ∈ Finset.range n, (c i : K) * (z⁻¹) ^ (n - i - 1))
        = -(z⁻¹ * ∑ i ∈ Finset.range n, (c i : K) * (z⁻¹) ^ (n - i - 1)) := mul_neg _ _
      _ = -(∑ i ∈ Finset.range n, (c i : K) * (z⁻¹) ^ (n - i)) := by rw [hmul_sum]
      _ = 1 := by linear_combination -hsum_K
  let zA : A := ⟨z, hz_mem⟩
  have heval_A : zA ^ n + ∑ i ∈ Finset.range n, c i * zA ^ i = 0 := by
    apply Subtype.ext
    push_cast [zA]
    exact hev_zero
  refine ⟨residue A zA, ?_⟩
  rw [← hP_map_res]
  dsimp [P]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eval_add, eval_pow, eval_X, eval_finsetSum,
    eval_mul, eval_C]
  have hres0 := congrArg (residue A) heval_A
  simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using hres0

/-- Elementary Bezout characteristic certification: any field `F` in which `(p : F) = 0` (`p` prime)
    has `CharP F p`. -/
theorem charP_field_of_prime_cast_eq_zero {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    (hp0 : (p : F) = 0) : CharP F p := by
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun hdvd ↦ ?_⟩⟩
  · by_contra hndvd
    have hcop : Nat.Coprime x p :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).symm
    have hbez : ((Nat.gcd x p : ℕ) : ℤ) = (x : ℤ) * Nat.gcdA x p + (p : ℤ) * Nat.gcdB x p :=
      Nat.gcd_eq_gcd_ab x p
    rw [hcop.gcd_eq_one] at hbez
    have hcast := congrArg (Int.cast : ℤ → F) hbez
    push_cast at hcast
    rw [hx, hp0, zero_mul, zero_mul, add_zero] at hcast
    exact one_ne_zero hcast
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.cast_mul, hp0, zero_mul]

/-- **(`F1`) Existence of a Complex Valuation Place Above Every Prime `p`
    (`exists_complex_place_above_prime`):**
    For every prime `p`, there exists a valuation subring `A : ValuationSubring ℂ` such that:
    1. `(p : A) ∈ maximalIdeal A` (`residue A (p : A) = 0`);
    2. `CharP (ResidueField A) p`;
    3. `IsAlgClosed (ResidueField A)`;
    4. Whenever `5 ≤ p`, `IsUnit (2 : A) ∧ IsUnit (3 : A)`. -/
theorem exists_complex_place_above_prime (p : ℕ) [Fact p.Prime] :
    ∃ A : ValuationSubring ℂ,
      (p : A) ∈ maximalIdeal A ∧
      CharP (ResidueField A) p ∧
      IsAlgClosed (ResidueField A) ∧
      (5 ≤ p → IsUnit (2 : A) ∧ IsUnit (3 : A)) := by
  letI : (primeIdealInt p).IsPrime := primeIdealInt_isPrime p
  let f := intAtPrimeToComplex p
  obtain ⟨A, hmem, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict A.toSubring hmem
  have hp_mem_P : (p : ℤ) ∈ primeIdealInt p := Ideal.mem_span_singleton_self (p : ℤ)
  have hp_not_unit_loc : ¬ IsUnit (algebraMap ℤ (Localization.AtPrime (primeIdealInt p)) (p : ℤ)) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (primeIdealInt p))
      (primeIdealInt p) (p : ℤ)]
    exact fun hc ↦ hc hp_mem_P
  have hg_p : g (algebraMap ℤ (Localization.AtPrime (primeIdealInt p)) (p : ℤ)) = (p : A) := by
    apply Subtype.ext
    change f (algebraMap ℤ (Localization.AtPrime (primeIdealInt p)) (p : ℤ)) = (p : ℂ)
    dsimp [f, intAtPrimeToComplex]
    rw [IsLocalization.lift_eq]
    simp
  have hp_not_unit_A : ¬ IsUnit (p : A) := by
    intro hU
    rw [← hg_p] at hU
    exact hp_not_unit_loc (hloc.1 _ hU)
  have hp_max : (p : A) ∈ maximalIdeal A := by
    by_contra hnot
    exact hp_not_unit_A (notMem_maximalIdeal.mp hnot)
  have hp_res0_A : residue A (p : A) = 0 := by
    by_contra hne
    exact hp_not_unit_A (Aperanton.ReductionOfPoints.isUnit_of_residue_ne_zero hne)
  have hp_res0 : ((p : ResidueField A)) = 0 := by
    rwa [← map_natCast (residue A) p]
  have hchar : CharP (ResidueField A) p := charP_field_of_prime_cast_eq_zero p hp_res0
  have halg : IsAlgClosed (ResidueField A) := isAlgClosed_residueField_of_isAlgClosed A
  refine ⟨A, hp_max, hchar, halg, fun hp5 ↦ ?_⟩
  haveI : CharP (ResidueField A) p := hchar
  have h2_res : residue A (2 : A) ≠ 0 := by
    rw [show (2 : A) = ((2 : ℕ) : A) by norm_num, map_natCast]
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ResidueField A) p 2).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3_res : residue A (3 : A) ≠ 0 := by
    rw [show (3 : A) = ((3 : ℕ) : A) by norm_num, map_natCast]
    intro h0
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff (ResidueField A) p 3).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  exact ⟨Aperanton.ReductionOfPoints.isUnit_of_residue_ne_zero h2_res,
    Aperanton.ReductionOfPoints.isUnit_of_residue_ne_zero h3_res⟩

private lemma quad_root_mem_valuationSubring (A : ValuationSubring ℂ) {p : ℕ} {t : ℤ} {z : ℂ}
    (hq : z ^ 2 - (t : ℂ) * z + (p : ℂ) = 0) : z ∈ A := by
  by_contra hz_not
  have hz0 : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ zero_mem A)
  have hinv_mem : z⁻¹ ∈ A := (A.mem_or_inv_mem z).resolve_left hz_not
  let u : A := ⟨z⁻¹, hinv_mem⟩
  have hu_nu : ¬ IsUnit u := by
    intro hU
    obtain ⟨v, hv⟩ := hU.exists_right_inv
    have hv_eq : z⁻¹ * (v : ℂ) = 1 := congrArg Subtype.val hv
    have hzv : z = (v : ℂ) := by
      calc z = z * (z⁻¹ * (v : ℂ)) := by rw [hv_eq, mul_one]
        _ = (z * z⁻¹) * (v : ℂ) := by ring
        _ = (v : ℂ) := by rw [mul_inv_cancel₀ hz0, one_mul]
    exact hz_not (hzv ▸ v.2)
  refine hu_nu (IsUnit.of_mul_eq_one ((t : A) - (p : A) * u) ?_)
  apply Subtype.ext
  push_cast [u]
  have hmul := congrArg (· * (z⁻¹) ^ 2) hq
  simp only [zero_mul] at hmul
  have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have hz2 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by rw [← mul_pow, hz1, one_pow]
  have hzt : z * (z⁻¹) ^ 2 = z⁻¹ := by rw [sq, ← mul_assoc, hz1, one_mul]
  calc z⁻¹ * ((t : ℂ) - (p : ℂ) * z⁻¹)
      = (t : ℂ) * (z * (z⁻¹) ^ 2) - (p : ℂ) * (z⁻¹) ^ 2 := by rw [hzt]; ring
    _ = z ^ 2 * (z⁻¹) ^ 2 - (z ^ 2 - (t : ℂ) * z + (p : ℂ)) * (z⁻¹) ^ 2 := by ring
    _ = 1 := by rw [hz2, hmul, sub_zero]

/-- **Maximal-Ideal Selection Between `ω` and `t - ω` (`omega_or_conj_mem_maximalIdeal`):**
    If `ω² - t ω + p = 0` in `ℂ` and `(p : A) ∈ maximalIdeal A` for `A : ValuationSubring ℂ`,
    then BOTH `ω` and `t - ω` belong to `A` and at least one of them maps to `0`
    in `ResidueField A` while preserving `ω₀² - t ω₀ + p = 0`! -/
theorem omega_or_conj_mem_maximalIdeal
    {p : ℕ} {t : ℤ} {ω : ℂ}
    (hquad : ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0)
    (A : ValuationSubring ℂ)
    (hp_max : (p : A) ∈ maximalIdeal A) :
    ∃ ω₀ : ℂ,
      (ω₀ = ω ∨ ω₀ = (t : ℂ) - ω) ∧
      ω₀ ^ 2 - (t : ℂ) * ω₀ + (p : ℂ) = 0 ∧
      ∃ w : A, (w : ℂ) = ω₀ ∧ residue A w = 0 := by
  have hquad_conj : ((t : ℂ) - ω) ^ 2 - (t : ℂ) * ((t : ℂ) - ω) + (p : ℂ) = 0 := by
    linear_combination hquad
  let w₁ : A := ⟨ω, quad_root_mem_valuationSubring A hquad⟩
  let w₂ : A := ⟨(t : ℂ) - ω, quad_root_mem_valuationSubring A hquad_conj⟩
  have hprod : w₁ * w₂ = (p : A) := by
    apply Subtype.ext
    change ω * ((t : ℂ) - ω) = (p : ℂ)
    linear_combination -hquad
  have hp_res0 : residue A (p : A) = 0 := by
    by_contra hne
    exact notMem_maximalIdeal.mpr (Aperanton.ReductionOfPoints.isUnit_of_residue_ne_zero hne) hp_max
  have hmul0 : residue A w₁ * residue A w₂ = 0 := by
    rw [← map_mul, hprod, hp_res0]
  rcases mul_eq_zero.mp hmul0 with hm1 | hm2
  · exact ⟨ω, Or.inl rfl, hquad, w₁, rfl, hm1⟩
  · exact ⟨(t : ℂ) - ω, Or.inr rfl, hquad_conj, w₂, rfl, hm2⟩

end Aperanton.ComplexValuationPlace
