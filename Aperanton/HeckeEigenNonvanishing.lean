/-
  Aperanton/HeckeEigenNonvanishing.lean

  THE DIRICHLET SERIES OF AN EIGENFORM OF EVERY PRIME DOES NOT VANISH WHERE IT CONVERGES ABSOLUTELY, AND THE
  COEFFICIENTS OF AN EIGENFORM ARE FIXED BY ITS EIGENVALUES UP TO THE FIRST ONE.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 67, items EN1 to EN4 (the node N4 of the route of 63.3), staked at 5d9598bd14 before this file
  existed.  Seat bb5b99c7, 2026-11-17.

  `heckeOp p c 1` is the operator of the prime `p` on sequences (`HeckeSatakeRankOne`):
  `(T a) m = a (p m) + [p ∣ m] c a (m / p)`.  An eigen-sequence at every prime is a sequence `a` with
  `heckeOp p (c p) 1 a = lam p • a` at every prime `p`.

  WHAT THIS FILE PROVES.
    EN1  `eigen_tsum_ne_zero`: in a complete normed field, an eigen-sequence at every prime with `a 0 = 0`,
         `a 1 = 1` and `∑ ‖a n‖` finite has `∑ a n ≠ 0`.  (`eigen_twist_tsum_ne_zero`: the same for
         `∑ a n · w n`, `w` completely multiplicative with `w 1 = 1`, and `a 1 ≠ 0` in the place of `a 1 = 1`.)
    EN2  `eigen_rigid`: two eigen-sequences at every prime with the same `lam`, `c` have
         `a n · b 1 = b n · a 1` at every `n ≥ 1`.  `eigen_eq_zero_of_one`: if `a 1 = 0` then `a n = 0` at
         every `n ≥ 1`.
    EN3  `coeffSeq_one_ne_zero`, `dirichletVal_ne_zero`: a cusp form `f ≠ 0` of weight `k` and level one with
         `heckeMF p k f = lam p • f` at every prime has `coeffSeq f 1 ≠ 0`, and `dirichletVal f s ≠ 0` at every
         natural `s` with `k + 2 < 2 s`.
    EN4  `dirichletVal_conj_eigen`: if `g` has the eigenvalues `conj (lam p)`, then
         `dirichletVal g s · conj (coeffSeq f 1) = coeffSeq g 1 · conj (dirichletVal f s)`.

  HOW.  EN1: by `hecke_eulerProduct` the sum is the product over the primes of `(1 - lam p + c p)⁻¹`, which is
  `∑_e a (p^e) = 1 + ∑_e a (p^(e+1))`; no factor is zero (`heckeSeq_tsum`); the sum over the primes of
  `‖∑_e a (p^(e+1))‖` is at most the sum of `‖a‖` over the prime powers; Mathlib's
  `tprod_one_add_ne_zero_of_summable`.  EN2: every `n > 1` is `p^v m` with `p ∤ m`, `v ≥ 1`, `m < n`
  (`prime_power_peel_induction`), and `heckeOp_eigen_coeff_mul`.  EN4: the conjugate of an eigen-sequence is an
  eigen-sequence for the conjugate eigenvalues when `c` is fixed by conjugation, and `p^(k-1)` is.

  NOT IN THIS FILE: the Hecke operators on the period vector, the independence of the periods, the trace formula.

  Textbook mathematics (Hecke 1937), W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.HeckeEulerProduct
public import Aperanton.EichlerPeriodWeightK

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.HeckeEigenNonvanishing

open Complex Finset Filter Set Topology UpperHalfPlane ModularForm
open scoped MatrixGroups ComplexConjugate
open Aperanton.HeckeSatake Aperanton.HeckeEuler Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen
  Aperanton.EichlerPeriodWeightK

noncomputable section

/-! ### A. EN1: the sum of an eigen-sequence is not zero -/

section Nonvanishing

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- The sum of `‖a‖` over the powers `p^(e+1)` of the primes is finite. -/
theorem summable_norm_prime_pow {a : ℕ → 𝕜} (hsum : Summable fun n ↦ ‖a n‖) :
    Summable fun p : Nat.Primes ↦ ∑' e : ℕ, ‖a ((p : ℕ) ^ (e + 1))‖ := by
  have h1 : Summable fun q : {n : ℕ // IsPrimePow n} ↦ ‖a (q : ℕ)‖ := hsum.subtype _
  have h2 : Summable fun pe : Nat.Primes × ℕ ↦ ‖a ((pe.1 : ℕ) ^ (pe.2 + 1))‖ :=
    (h1.comp_injective Nat.Primes.prodNatEquiv.injective).congr fun _ ↦ rfl
  exact h2.prod

/-- **EN1.** An eigen-sequence at every prime with `a 0 = 0`, `a 1 = 1` and a finite sum of norms has a sum
that is not zero. -/
theorem eigen_tsum_ne_zero {c lam : ℕ → 𝕜} {a : ℕ → 𝕜}
    (h : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 a = lam p • a) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (hsum : Summable fun n ↦ ‖a n‖) : ∑' n, a n ≠ 0 := by
  have hprod := hecke_eulerProduct h h0 h1 hsum
  have hseq : ∀ p : Nat.Primes, (fun e ↦ a ((p : ℕ) ^ e)) = heckeSeq (lam p) (c p) := by
    intro p
    funext e
    rw [heckeOp_eigen_coeff p.2.two_le (h p p.2) e, h1, mul_one]
  have hsa : ∀ p : Nat.Primes, Summable fun e ↦ a ((p : ℕ) ^ e) := fun p ↦
    hsum.of_norm.comp_injective (Nat.pow_right_injective p.2.two_le)
  have hs : ∀ p : Nat.Primes, Summable (heckeSeq (lam (p : ℕ)) (c p)) := by
    intro p
    rw [← hseq p]
    exact hsa p
  have hne : ∀ p : Nat.Primes, (1 - lam (p : ℕ) + c p) ≠ 0 := by
    intro p hz
    have ht := heckeSeq_tsum (lam (p : ℕ)) (c p) (hs p)
    rw [hz, mul_zero] at ht
    exact zero_ne_one ht
  have hsplit : ∀ p : Nat.Primes,
      (1 - lam (p : ℕ) + c p)⁻¹ = 1 + ∑' e : ℕ, a ((p : ℕ) ^ (e + 1)) := by
    intro p
    have hfac : (1 - lam (p : ℕ) + c p)⁻¹ = ∑' e, a ((p : ℕ) ^ e) := by
      rw [hseq p]
      exact (eq_inv_of_mul_eq_one_left (heckeSeq_tsum _ _ (hs p))).symm
    rw [hfac, (hsa p).tsum_eq_zero_add, pow_zero, h1]
  have hfsum : Summable fun p : Nat.Primes ↦ ‖∑' e : ℕ, a ((p : ℕ) ^ (e + 1))‖ := by
    refine (summable_norm_prime_pow hsum).of_nonneg_of_le (fun p ↦ norm_nonneg _) fun p ↦ ?_
    have hsn : Summable fun e : ℕ ↦ ‖a ((p : ℕ) ^ (e + 1))‖ :=
      hsum.comp_injective (i := fun e : ℕ ↦ (p : ℕ) ^ (e + 1)) fun e₁ e₂ he ↦ by
        have h2 : e₁ + 1 = e₂ + 1 := Nat.pow_right_injective p.2.two_le he
        omega
    exact norm_tsum_le_tsum_norm hsn
  have hnz := tprod_one_add_ne_zero_of_summable
    (f := fun p : Nat.Primes ↦ ∑' e : ℕ, a ((p : ℕ) ^ (e + 1)))
    (fun p ↦ by
      change 1 + ∑' e : ℕ, a ((p : ℕ) ^ (e + 1)) ≠ 0
      rw [← hsplit p]
      exact inv_ne_zero (hne p)) hfsum
  have heq : ∑' n, a n = ∏' p : Nat.Primes, (1 + ∑' e : ℕ, a ((p : ℕ) ^ (e + 1))) := by
    rw [← hprod.tprod_eq]
    exact tprod_congr fun p ↦ hsplit p
  rw [heq]
  exact hnz

/-- **EN1, with a weight.** An eigen-sequence with `a 0 = 0` and `a 1 ≠ 0`, against a completely multiplicative
weight `w` with `w 1 = 1`: if `∑ ‖a n · w n‖` is finite then `∑ a n · w n ≠ 0`. -/
theorem eigen_twist_tsum_ne_zero {c lam : ℕ → 𝕜} {a w : ℕ → 𝕜}
    (h : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 a = lam p • a) (h0 : a 0 = 0) (h1 : a 1 ≠ 0)
    (hw : ∀ m n : ℕ, w (m * n) = w m * w n) (hw1 : w 1 = 1)
    (hsum : Summable fun n ↦ ‖a n * w n‖) : ∑' n, a n * w n ≠ 0 := by
  have hg : ∀ p : ℕ, p.Prime →
      heckeOp p (c p * w p ^ 2) 1 ((a 1)⁻¹ • fun n ↦ a n * w n)
        = (lam p * w p) • ((a 1)⁻¹ • fun n ↦ a n * w n) := by
    intro p hp
    rw [map_smul, heckeOp_eigen_twist hw (h p hp), smul_comm]
  have hb0 : ((a 1)⁻¹ • fun n ↦ a n * w n) 0 = 0 := by
    rw [Pi.smul_apply, smul_eq_mul, h0, zero_mul, mul_zero]
  have hb1 : ((a 1)⁻¹ • fun n ↦ a n * w n) 1 = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, hw1, mul_one, inv_mul_cancel₀ h1]
  have hbs : Summable fun n ↦ ‖((a 1)⁻¹ • fun n ↦ a n * w n) n‖ :=
    (hsum.mul_left ‖(a 1)⁻¹‖).congr fun n ↦ (norm_mul _ _).symm
  have hne := eigen_tsum_ne_zero hg hb0 hb1 hbs
  intro hz
  apply hne
  have e : ∑' n, ((a 1)⁻¹ • fun n ↦ a n * w n) n = (a 1)⁻¹ * ∑' n, a n * w n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [Pi.smul_apply, smul_eq_mul]
  rw [e, hz, mul_zero]

end Nonvanishing

/-! ### B. EN2: rigidity -/

section Rigidity

/-- Every `n > 1` is `p^v · m` with `p` a prime, `p ∤ m`, `v ≥ 1`, `m ≥ 1`: an induction on the positive
integers. -/
theorem prime_power_peel_induction {P : ℕ → Prop} (h1 : P 1)
    (hstep : ∀ p v m : ℕ, p.Prime → ¬ p ∣ m → 1 ≤ m → 1 ≤ v → P m → P (p ^ v * m)) :
    ∀ n : ℕ, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with hgt | hle
    · have hn1 : n ≠ 1 := by omega
      have hp : (n.minFac).Prime := Nat.minFac_prime hn1
      obtain ⟨v, m, hpm, hnm⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) n.minFac hp.ne_one
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact absurd (dvd_zero _) hpm
        · exact hm
      have hv1 : 1 ≤ v := by
        rcases Nat.eq_zero_or_pos v with rfl | hv
        · rw [pow_zero, one_mul] at hnm
          exact absurd (hnm ▸ Nat.minFac_dvd n) hpm
        · exact hv
      have h2 : 1 < n.minFac ^ v :=
        lt_of_lt_of_le hp.one_lt
          (calc n.minFac = n.minFac ^ 1 := (pow_one _).symm
            _ ≤ n.minFac ^ v := Nat.pow_le_pow_right hp.pos hv1)
      have hmn : m < n := by
        calc m < n.minFac ^ v * m := lt_mul_of_one_lt_left hm1 h2
          _ = n := hnm.symm
      have hP : P (n.minFac ^ v * m) := hstep n.minFac v m hp hpm hm1 hv1 (ih m hmn hm1)
      rw [← hnm] at hP
      exact hP
    · have h1n : n = 1 := by omega
      rw [h1n]
      exact h1

variable {R : Type*} [CommRing R]

/-- **EN2.** Two eigen-sequences at every prime with the same eigenvalues are proportional on the positive
integers. -/
theorem eigen_rigid {c lam : ℕ → R} {a b : ℕ → R}
    (ha : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 a = lam p • a)
    (hb : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 b = lam p • b) :
    ∀ n : ℕ, 1 ≤ n → a n * b 1 = b n * a 1 := by
  refine prime_power_peel_induction (P := fun n ↦ a n * b 1 = b n * a 1) (mul_comm _ _)
    fun p v m hp hpm _ _ ih ↦ ?_
  have ih' : a m * b 1 = b m * a 1 := ih
  rw [heckeOp_eigen_coeff_mul hp.two_le (ha p hp) hpm v,
    heckeOp_eigen_coeff_mul hp.two_le (hb p hp) hpm v]
  linear_combination heckeSeq (lam p) (c p) v * ih'

/-- **EN2, the first value.** An eigen-sequence at every prime with `a 1 = 0` vanishes on the positive
integers. -/
theorem eigen_eq_zero_of_one {c lam : ℕ → R} {a : ℕ → R}
    (ha : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 a = lam p • a) (h1 : a 1 = 0) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 := by
  refine prime_power_peel_induction (P := fun n ↦ a n = 0) h1 fun p v m hp hpm _ _ ih ↦ ?_
  have ih' : a m = 0 := ih
  rw [heckeOp_eigen_coeff_mul hp.two_le (ha p hp) hpm v, ih', mul_zero]

end Rigidity

/-! ### C. EN3: forms -/

section Forms

variable {k : ℕ}

/-- The eigen-equations of a form are those of its coefficients, with `c p = p ^ (k - 1)`. -/
theorem coeffSeq_eigen (f : ModularForm 𝒮ℒ (k : ℤ)) {lam : ℕ → ℂ}
    (h : ∀ (p : ℕ) [Fact p.Prime], heckeMF p (k : ℤ) f = lam p • f) (p : ℕ) (hp : p.Prime) :
    heckeOp p ((p : ℂ) ^ ((k : ℤ) - 1)) 1 (coeffSeq f) = lam p • coeffSeq f := by
  have : Fact p.Prime := ⟨hp⟩
  funext n
  have h1 := qExpansion_heckeMF p (k : ℤ) f n
  rw [h p] at h1
  exact h1.symm.trans (coeffSeq_smul (lam p) f n)

/-- A form of level one all of whose coefficients vanish is zero. -/
theorem eq_zero_of_coeffSeq_eq_zero {k' : ℤ} (f : ModularForm 𝒮ℒ k')
    (h : ∀ n : ℕ, coeffSeq f n = 0) : f = 0 := by
  refine (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL f).mp ?_
  ext n
  rw [map_zero]
  exact h n

/-- **EN3, the first coefficient.** A cusp form `f ≠ 0` that is an eigenform of every prime has
`coeffSeq f 1 ≠ 0`. -/
theorem coeffSeq_one_ne_zero (f : ModularForm 𝒮ℒ (k : ℤ)) (hf : IsCuspForm f) (hf0 : f ≠ 0)
    {lam : ℕ → ℂ} (h : ∀ (p : ℕ) [Fact p.Prime], heckeMF p (k : ℤ) f = lam p • f) :
    coeffSeq f 1 ≠ 0 := by
  intro h1
  apply hf0
  refine eq_zero_of_coeffSeq_eq_zero f fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (isCuspForm_iff_coeffZero_eq_zero f).mp hf
  · exact eigen_eq_zero_of_one (fun p hp ↦ coeffSeq_eigen f h p hp) h1 n hn

/-- **EN3, the Dirichlet series.** A cusp form `f ≠ 0` of weight `k` that is an eigenform of every prime has
`∑ a n · n^(-s) ≠ 0` at every natural `s` with `k + 2 < 2 s`. -/
theorem dirichletVal_ne_zero (f : ModularForm 𝒮ℒ (k : ℤ)) (hf : IsCuspForm f) (hf0 : f ≠ 0)
    {lam : ℕ → ℂ} (h : ∀ (p : ℕ) [Fact p.Prime], heckeMF p (k : ℤ) f = lam p • f)
    (s : ℕ) (hs : k + 2 < 2 * s) : dirichletVal f s ≠ 0 :=
  eigen_twist_tsum_ne_zero (w := fun n : ℕ ↦ ((n : ℂ)⁻¹) ^ s)
    (fun p hp ↦ coeffSeq_eigen f h p hp) ((isCuspForm_iff_coeffZero_eq_zero f).mp hf)
    (coeffSeq_one_ne_zero f hf hf0 h)
    (fun m n ↦ by simp only [Nat.cast_mul, mul_inv, mul_pow]) (by simp)
    (summable_coeff_mul_inv_pow f hf s hs).norm

end Forms

/-! ### D. EN4: the conjugate eigenvalues -/

section Conjugate

/-- The conjugate of an eigen-sequence is an eigen-sequence for the conjugate eigenvalue, when `c` is fixed by
conjugation. -/
theorem heckeOp_eigen_conj {p : ℕ} {c lam : ℂ} {a : ℕ → ℂ} (hc : conj c = c)
    (h : heckeOp p c 1 a = lam • a) :
    heckeOp p c 1 (fun n ↦ conj (a n)) = conj lam • fun n ↦ conj (a n) := by
  funext m
  have hm := congrFun h m
  rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul] at hm
  rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs at hm ⊢ with hd
  · have hcj := congrArg conj hm
    rw [map_add, map_mul, map_mul, hc] at hcj
    exact hcj
  · have hcj := congrArg conj hm
    rw [map_add, map_zero, map_mul] at hcj
    exact hcj

variable {k : ℕ}

/-- **EN4.** If `f` has the eigenvalues `lam p` and `g` the eigenvalues `conj (lam p)`, the Dirichlet series
of `g` is the conjugate of that of `f`, up to the first coefficients. -/
theorem dirichletVal_conj_eigen (f g : ModularForm 𝒮ℒ (k : ℤ)) (hf : IsCuspForm f)
    (hg : IsCuspForm g) {lam : ℕ → ℂ}
    (h : ∀ (p : ℕ) [Fact p.Prime], heckeMF p (k : ℤ) f = lam p • f)
    (h' : ∀ (p : ℕ) [Fact p.Prime], heckeMF p (k : ℤ) g = conj (lam p) • g) (s : ℕ) :
    dirichletVal g s * conj (coeffSeq f 1) = coeffSeq g 1 * conj (dirichletVal f s) := by
  have hc : ∀ p : ℕ, conj ((p : ℂ) ^ ((k : ℤ) - 1)) = (p : ℂ) ^ ((k : ℤ) - 1) := fun p ↦ by
    rw [map_zpow₀, map_natCast]
  have hfb : ∀ p : ℕ, p.Prime →
      heckeOp p ((p : ℂ) ^ ((k : ℤ) - 1)) 1 (fun n ↦ conj (coeffSeq f n))
        = conj (lam p) • fun n ↦ conj (coeffSeq f n) :=
    fun p hp ↦ heckeOp_eigen_conj (hc p) (coeffSeq_eigen f h p hp)
  have hrig := eigen_rigid (fun p hp ↦ coeffSeq_eigen g h' p hp) hfb
  have hterm : ∀ n : ℕ, coeffSeq g n * ((n : ℂ)⁻¹) ^ s * conj (coeffSeq f 1)
      = coeffSeq g 1 * conj (coeffSeq f n * ((n : ℂ)⁻¹) ^ s) := by
    intro n
    have hcw : conj (((n : ℂ)⁻¹) ^ s) = ((n : ℂ)⁻¹) ^ s := by
      rw [map_pow, map_inv₀, map_natCast]
    rw [map_mul, hcw]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hg0 : coeffSeq g 0 = 0 := (isCuspForm_iff_coeffZero_eq_zero g).mp hg
      have hf0 : coeffSeq f 0 = 0 := (isCuspForm_iff_coeffZero_eq_zero f).mp hf
      rw [hg0, hf0, map_zero]
      ring
    · have hr : coeffSeq g n * conj (coeffSeq f 1) = conj (coeffSeq f n) * coeffSeq g 1 :=
        hrig n hn
      linear_combination ((n : ℂ)⁻¹) ^ s * hr
  unfold dirichletVal
  rw [← tsum_mul_right, Complex.conj_tsum, ← tsum_mul_left]
  exact tsum_congr hterm

end Conjugate

end

end Aperanton.HeckeEigenNonvanishing
