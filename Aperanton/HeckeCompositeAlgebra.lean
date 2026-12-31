/-
  Aperanton/HeckeCompositeAlgebra.lean

  COMPOSITE HECKE PRIME-POWER RECURRENCE (`apophasis.iii` & `archimedeion.iii` AUDIT), COPRIME
  MULTIPLICATIVITY, POPA–ZAGIER BASE IDENTITY `6 T̃₁`, AND IMAGINARY-RAY POLYNOMIAL UNIQUENESS.

  WHAT THIS FILE PROVES.
    1. `popaZagier_sixT1_identities`: `6 T̃₁ = 6 - 3(1 + S) - 2(1 + U + U²)` satisfies Property `(B)`
       and coset sum `-6` in any associative ring `R` with `S² = 1, U³ = 1`.
    2. `poly_imag_tendsto_zero_imp_coeff_zero` & `poly10_unique_of_tendsto_imag_atTop`: asymptotic
       uniqueness of polynomial coefficients along the imaginary ray `z = i y → i∞`.
    3. `heckeSeq_zero_q_eq_pow` & `apophasis_archimedeion_prime_power_audit`: unites good-prime
       3-term recurrence `heckeSeq ap p k` (`p ∤ N`) and bad-prime geometric power
       `heckeSeq ap 0 k = ap^k` (`p ∣ N`).
    4. `compositeAn_coprime_mul`: multiplicative prime-power assembly on coprime indices `m, n`.

  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Aperanton.DeltaLaw
public import Mathlib.Data.Nat.Factorization.Basic

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.HeckeCompositeAlgebra

open Finset Filter Topology Aperanton.HeckeSatake

/-- Cleared-denominator Popa–Zagier level-`1` element `6 T̃₁ = 6 - 3(1 + S) - 2(1 + U + U²)`. -/
def sixT1 {R : Type*} [Ring R] (S U : R) : R :=
  6 - 3 * (1 + S) - 2 * (1 + U + U * U)

/-- Popa–Zagier `N1` Property `(B)` and coset sum `-6` in any ring `R` with `S² = 1, U³ = 1`. -/
theorem popaZagier_sixT1_identities {R : Type*} [Ring R] (S U : R)
    (hS : S * S = 1) (hU : U * U * U = 1) :
    sixT1 S U * (1 + S) = (1 + U + U * U) * (-2 * (1 + S)) ∧
    sixT1 S U * (1 + U + U * U) = (1 + S) * (-3 * (1 + U + U * U)) ∧
    ∀ (ε : R →+* ℤ), ε S = 1 → ε U = 1 → ε (sixT1 S U) = -6 := by
  have hS_idem : (1 + S) * (1 + S) = 2 * (1 + S) := by
    calc (1 + S) * (1 + S)
      _ = 1 * (1 + S) + S * (1 + S) := add_mul 1 S (1 + S)
      _ = (1 + S) + (S * 1 + S * S) := by rw [one_mul, mul_add]
      _ = (1 + S) + (1 + S) := by rw [mul_one, hS, add_comm S 1]
      _ = 2 * (1 + S) := (two_mul (1 + S)).symm
  let W : R := 1 + U + U * U
  have hU_W : U * W = W := by
    dsimp [W]
    calc U * (1 + U + U * U)
      _ = U * (1 + U) + U * (U * U) := mul_add U (1 + U) (U * U)
      _ = (U * 1 + U * U) + (U * U * U) := by rw [mul_add, ← mul_assoc]
      _ = U + U * U + 1 := by rw [mul_one, hU]
      _ = 1 + U + U * U := by abel
  have hU2_W : (U * U) * W = W := by
    rw [mul_assoc, hU_W, hU_W]
  have hW_idem : W * W = 3 * W := by
    calc W * W
      _ = (1 + U) * W + (U * U) * W := add_mul (1 + U) (U * U) W
      _ = (1 * W + U * W) + (U * U) * W := by rw [add_mul]
      _ = W + W + W := by rw [one_mul, hU_W, hU2_W]
      _ = (1 + 1 + 1) * W := by simp [add_mul]
      _ = 3 * W := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold sixT1
    change (6 - 3 * (1 + S) - 2 * W) * (1 + S) = W * (-2 * (1 + S))
    have hc2 : (2 : R) * W = W * 2 := (Nat.cast_commute 2 W).eq
    calc (6 - 3 * (1 + S) - 2 * W) * (1 + S)
      _ = (6 - 3 * (1 + S)) * (1 + S) - (2 * W) * (1 + S) := sub_mul _ _ _
      _ = 6 * (1 + S) - (3 * (1 + S)) * (1 + S) - (2 * W) * (1 + S) := by rw [sub_mul]
      _ = 6 * (1 + S) - 3 * ((1 + S) * (1 + S)) - (2 * W) * (1 + S) := by rw [mul_assoc 3]
      _ = 6 * (1 + S) - (3 * 2) * (1 + S) - (2 * W) * (1 + S) := by rw [hS_idem, ← mul_assoc 3]
      _ = 6 * (1 + S) - 6 * (1 + S) - (2 * W) * (1 + S) := by norm_num
      _ = - ((2 * W) * (1 + S)) := by abel
      _ = - ((W * 2) * (1 + S)) := by rw [hc2]
      _ = W * (- (2 * (1 + S))) := by rw [mul_assoc W 2, ← mul_neg]
      _ = W * (-2 * (1 + S)) := by rw [neg_mul]
  · unfold sixT1
    change (6 - 3 * (1 + S) - 2 * W) * W = (1 + S) * (-3 * W)
    have hc3 : (3 : R) * (1 + S) = (1 + S) * 3 := (Nat.cast_commute 3 (1 + S)).eq
    calc (6 - 3 * (1 + S) - 2 * W) * W
      _ = (6 - 3 * (1 + S)) * W - (2 * W) * W := sub_mul _ _ _
      _ = 6 * W - (3 * (1 + S)) * W - (2 * W) * W := by rw [sub_mul]
      _ = 6 * W - (3 * (1 + S)) * W - 2 * (W * W) := by rw [mul_assoc 2]
      _ = 6 * W - (3 * (1 + S)) * W - (2 * 3) * W := by rw [hW_idem, ← mul_assoc 2]
      _ = 6 * W - (3 * (1 + S)) * W - 6 * W := by norm_num
      _ = - ((3 * (1 + S)) * W) := by abel
      _ = - (((1 + S) * 3) * W) := by rw [hc3]
      _ = (1 + S) * (- (3 * W)) := by rw [mul_assoc (1 + S) 3, ← mul_neg]
      _ = (1 + S) * (-3 * W) := by rw [neg_mul]
  · intro ε hεS hεU
    unfold sixT1
    simp only [map_sub, map_add, map_mul, map_ofNat, map_one, hεS, hεU]
    norm_num

private theorem tendsto_inv_I_mul_atTop :
    Tendsto (fun y : ℝ ↦ (Complex.I * (y : ℂ))⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_inv_atTop_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change y⁻¹ = ‖(Complex.I * (y : ℂ))⁻¹‖
  rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]

/-- Asymptotic coefficient uniqueness along the imaginary ray `z = i y → i∞`. -/
theorem poly_imag_tendsto_zero_imp_coeff_zero :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℂ),
      Tendsto (fun y : ℝ ↦ ∑ j : Fin (m + 1), c j * (Complex.I * (y : ℂ)) ^ (m - j.val))
        atTop (𝓝 0) →
      ∀ j : Fin (m + 1), c j = 0
  | 0, c, hlim, j => by
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    have hconst : (fun y : ℝ ↦ ∑ k : Fin 1, c k * (Complex.I * (y : ℂ)) ^ (0 - k.val)) =
        fun _ : ℝ ↦ c 0 := by
      funext y
      simp
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  | m + 1, c, hlim, j => by
    have hinv_pow : Tendsto (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (m + 1)) atTop (𝓝 0) := by
      simpa using tendsto_inv_I_mul_atTop.pow (m + 1)
    have hprod_zero : Tendsto
        (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (m + 1) *
          ∑ k : Fin (m + 2), c k * (Complex.I * (y : ℂ)) ^ (m + 1 - k.val))
        atTop (𝓝 0) := by
      simpa using hinv_pow.mul hlim
    have htail_lim : Tendsto
        (fun y : ℝ ↦ c 0 + ∑ k : Fin (m + 1), c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
        atTop (𝓝 (c 0)) := by
      have hsum_raw : Tendsto
          (fun y : ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))),
            c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
          atTop (𝓝 (∑ _k ∈ (Finset.univ : Finset (Fin (m + 1))), (0 : ℂ))) :=
        tendsto_finsetSum Finset.univ fun (k : Fin (m + 1)) _ ↦ by
          have hp : Tendsto (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1)) atTop (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero k.val)] using tendsto_inv_I_mul_atTop.pow (k.val + 1)
          simpa using (tendsto_const_nhds (x := c k.succ)).mul hp
      have hsum0 : Tendsto
          (fun y : ℝ ↦ ∑ k : Fin (m + 1), c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
          atTop (𝓝 0) := by
        simpa using hsum_raw
      simpa using (tendsto_const_nhds (x := c 0)).add hsum0
    have hev_eq : (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (m + 1) *
          ∑ k : Fin (m + 2), c k * (Complex.I * (y : ℂ)) ^ (m + 1 - k.val)) =ᶠ[atTop]
        fun y : ℝ ↦ c 0 + ∑ k : Fin (m + 1), c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hy_ne : Complex.I * (y : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      set z : ℂ := Complex.I * (y : ℂ)
      congr 1
      · simp only [Fin.val_zero, Nat.sub_zero]
        have hz_inv : z⁻¹ ^ (m + 1) * z ^ (m + 1) = 1 := by
          rw [inv_pow]
          exact inv_mul_cancel₀ (pow_ne_zero (m + 1) hy_ne)
        calc z⁻¹ ^ (m + 1) * (c 0 * z ^ (m + 1))
          _ = c 0 * (z⁻¹ ^ (m + 1) * z ^ (m + 1)) := by ring
          _ = c 0 := by rw [hz_inv, mul_one]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : m + 1 - k.succ.val + (k.val + 1) = m + 1 := by
          have hk_le : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
          simp only [Fin.val_succ]
          omega
        set r : ℕ := m + 1 - k.succ.val
        have hzr : z⁻¹ ^ r * z ^ r = 1 := by
          rw [inv_pow]
          exact inv_mul_cancel₀ (pow_ne_zero r hy_ne)
        have hpow_split : z⁻¹ ^ (m + 1) = z⁻¹ ^ r * z⁻¹ ^ (k.val + 1) := by
          rw [← pow_add, hsub]
        calc z⁻¹ ^ (m + 1) * (c k.succ * z ^ r)
          _ = (z⁻¹ ^ r * z⁻¹ ^ (k.val + 1)) * (c k.succ * z ^ r) := by rw [hpow_split]
          _ = c k.succ * z⁻¹ ^ (k.val + 1) * (z⁻¹ ^ r * z ^ r) := by ring
          _ = c k.succ * z⁻¹ ^ (k.val + 1) := by rw [hzr, mul_one]
    have hc0 : c 0 = 0 := tendsto_nhds_unique (htail_lim.congr' hev_eq.symm) hprod_zero
    cases j using Fin.cases with
    | zero => exact hc0
    | succ k =>
      have hrest : Tendsto
          (fun y : ℝ ↦ ∑ r : Fin (m + 1), c r.succ * (Complex.I * (y : ℂ)) ^ (m - r.val))
          atTop (𝓝 0) := by
        refine hlim.congr fun y ↦ ?_
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      exact poly_imag_tendsto_zero_imp_coeff_zero m (fun r ↦ c r.succ) hrest k

/-- Two degree-`≤ 10` polynomials whose difference along `z = i y` tends to `0` as `y → +∞` are identical. -/
theorem poly10_unique_of_tendsto_imag_atTop (c d : Fin 11 → ℂ)
    (hlim : Tendsto
      (fun y : ℝ ↦
        (∑ j : Fin 11, c j * (Complex.I * (y : ℂ)) ^ (10 - j.val)) -
        (∑ j : Fin 11, d j * (Complex.I * (y : ℂ)) ^ (10 - j.val)))
      atTop (𝓝 0)) :
    c = d := by
  have hsub : Tendsto
      (fun y : ℝ ↦ ∑ j : Fin 11, (c j - d j) * (Complex.I * (y : ℂ)) ^ (10 - j.val))
      atTop (𝓝 0) := by
    refine hlim.congr fun y ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  ext j
  exact sub_eq_zero.mp (poly_imag_tendsto_zero_imp_coeff_zero 10 (fun k ↦ c k - d k) hsub j)

/-- Local prime-power Dirichlet coefficient `a_{p^k}` at level `N`. -/
def localAn (N p : ℕ) (ap : ℤ) (k : ℕ) : ℤ :=
  heckeSeq ap (if p ∣ N then 0 else (p : ℤ)) k

/-- At bad primes (`p ∣ N`), `heckeSeq ap 0 k = ap ^ k` for all `k : ℕ`. -/
theorem heckeSeq_zero_q_eq_pow (ap : ℤ) : ∀ k : ℕ, heckeSeq ap 0 k = ap ^ k
  | 0 => by simp [heckeSeq]
  | 1 => by simp [heckeSeq]
  | k + 2 => by
    rw [heckeSeq, zero_mul, sub_zero, heckeSeq_zero_q_eq_pow ap (k + 1)]
    ring

/-- Audit of `apophasis.iii` & `archimedeion.iii` prime-power loops across good and bad primes. -/
theorem apophasis_archimedeion_prime_power_audit (N p : ℕ) (ap : ℤ) :
    localAn N p ap 0 = 1 ∧
    localAn N p ap 1 = ap ∧
    (p ∣ N → ∀ k : ℕ, localAn N p ap k = ap ^ k ∧ localAn N p ap (k + 1) = ap * localAn N p ap k) ∧
    (¬ p ∣ N → ∀ k : ℕ, localAn N p ap (k + 2) = ap * localAn N p ap (k + 1) - (p : ℤ) * localAn N p ap k) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro hbad k
    simp only [localAn, hbad, ↓reduceIte]
    exact ⟨heckeSeq_zero_q_eq_pow ap k, by
      rw [heckeSeq_zero_q_eq_pow, heckeSeq_zero_q_eq_pow]
      ring⟩
  · intro hgood k
    simp only [localAn, hgood, ↓reduceIte]
    rfl

/-- Composite Dirichlet coefficient `a_n` assembled multiplicatively across prime powers `p^{v_p(n)}`. -/
noncomputable def compositeAn (N : ℕ) (ap : ℕ → ℤ) (n : ℕ) : ℤ :=
  n.factorization.prod fun p k ↦ localAn N p (ap p) k

/-- Coprime multiplicativity `a_{m * n} = a_m * a_n` for `m ≠ 0, n ≠ 0, Nat.Coprime m n`. -/
theorem compositeAn_coprime_mul (N : ℕ) (ap : ℕ → ℤ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    compositeAn N ap (m * n) = compositeAn N ap m * compositeAn N ap n := by
  unfold compositeAn
  rw [Nat.factorization_mul hm hn]
  set fm := m.factorization
  set fn := n.factorization
  have hdisj : Disjoint fm.support fn.support := by
    refine Finset.disjoint_left.mpr fun p hpm hpn ↦ ?_
    have hm_pr : p ∈ m.primeFactors := Nat.support_factorization m ▸ hpm
    have hn_pr : p ∈ n.primeFactors := Nat.support_factorization n ▸ hpn
    exact (Nat.prime_of_mem_primeFactors hm_pr).not_dvd_one
      (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hm_pr) (Nat.dvd_of_mem_primeFactors hn_pr))
  have hsupp : (fm + fn).support = fm.support ∪ fn.support := by
    ext p
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
    by_cases h1 : fm p = 0
    · simp [h1]
    · have h2 : fn p = 0 := by
        by_contra h2
        exact Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr h1)
          (Finsupp.mem_support_iff.mpr h2)
      simp [h1, h2]
  simp only [Finsupp.prod, hsupp]
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hpm ↦ ?_
    have hfn0 : fn p = 0 := by
      by_contra h2
      exact Finset.disjoint_left.mp hdisj hpm (Finsupp.mem_support_iff.mpr h2)
    simp [hfn0]
  · refine Finset.prod_congr rfl fun p hpn ↦ ?_
    have hfm0 : fm p = 0 := by
      by_contra h1
      exact Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr h1) hpn
    simp [hfm0]

end Aperanton.HeckeCompositeAlgebra
