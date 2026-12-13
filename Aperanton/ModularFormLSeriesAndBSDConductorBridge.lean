/-
  Aperanton/ModularFormLSeriesAndBSDConductorBridge.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Module 7 (`LG-BSD`):
    1. Exact Weight-2 Hecke-to-Euler Coefficient Induction (`hecke_recurrence_implies_coeff_eq_all_n`),
       Computable Prime-Factorization Realization (`buildHeckeSeq`), Bad-Prime Finiteness under
       `Δ_bad ≠ 0`, and Wiles's Incomplete-vs-Complete `L`-Series Theorem at Multiplicative Bad Primes;
    2. Shifted & `LSeries` Absolute Convergence on `{ s : ℂ | 2 < s.re }` and `{ s : ℂ | 3 < s.re }`,
       Identity-Theorem Uniqueness of Entire Analytic Continuations on `ℂ` from Agreement on `(3, ∞) ⊂ ℝ`,
       Discrete-Integer Counterexample Foil (`exp(2πi s) - 1`), Non-Identical Vanishing (`L ≠ 0`) &
       Finite Order at `s = 1`, and Schwarz Reflection Real-Valuedness of All Taylor Derivatives at `s = 1`;
    3. Functional Equation Root-Number Parity of Vanishing Order (`even_or_odd_order_of_functional_eq_at_one`),
       Proving `(w_E = -1 → Odd r ∧ 1 ≤ r)` and `(w_E = 1 → Even r)` and `w_E = +1 ∧ Λ(1) = 0 → 2 ≤ r`
       (Refuting Analytic Rank `1` on Even-Sign Central-Vanishing Curves such as `389a1`), with
       Degenerate-Cofactor (`g 1 = 0`) Foil;
    4. Welding `ClayMillenniumSpecBSD.completedLMellinAtkinLehner`, `TrytaneManinSymbolsBSD` (`11a1`),
       `WilesModularityBridgeWitness`, and `WilesAnalyticBoundBSD` to `CurveBoundBSDPackage M` and
       `WeierstrassHeightParallelogram` on `minimalModel389a1` and `curve11a1`.

  Serves: `DOCS/III-DEKASTYLON-THE-CLAY-STANDARD-MICRO-OPEN-PROBLEMS-ACROSS-YANG-MILLS-BSD-NAVIER-STOKES-AND-MODULARITY-PREREGISTRATION.md` (`70669b0a34`).
  Law 51 Scope: All coefficient inductions, Dirichlet convergence bounds, identity-theorem uniqueness
  results, Schwarz real-derivative locks, incomplete-vs-complete bad-prime factor theorems, and
  functional-equation vanishing-order parity theorems are proved unconditionally in Lean 4. The general
  Wiles/BCDT modularity theorem from scratch over `ℚ` and general BSD rank/Sha conjectures for arbitrary
  elliptic curves over `ℚ` remain explicit typed hypotheses (`WilesModularityBridgeWitness`,
  `WilesAnalyticBoundBSD`) and are never claimed as unconditionally solved.
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ClayMillenniumSpecBSD
public import Aperanton.TrytaneManinSymbolsBSD
public import Aperanton.WeierstrassRationalReduction
public import Aperanton.NeronTateBilinearRegulator
public import Aperanton.WeierstrassHeightParallelogram
public import Aperanton.CurveBoundBSDAndRankTwoSelmer
public import Aperanton.WeierstrassLocalEulerFactorsBSD
public import Aperanton.RealWeierstrassPeriodAndGaloisShaBSD

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.flexible false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.ModularFormLSeriesAndBSDConductorBridge

open Filter Set Complex LSeries
open scoped Topology ComplexConjugate
open Aperanton.ClayMillenniumSpecBSD
open Aperanton.TrytaneManinSymbolsBSD
open Aperanton.WeierstrassRationalReduction
open Aperanton.NeronTateBilinearRegulator
open Aperanton.WeierstrassHeightParallelogram
open Aperanton.CurveBoundBSDAndRankTwoSelmer
open Aperanton.WeierstrassLocalEulerFactorsBSD
open Aperanton.RealWeierstrassPeriodAndGaloisShaBSD

/-! ## Section 1. Weight-2 Hecke-to-Euler Coefficient Induction & Wiles Incomplete-vs-Complete `L`-Series -/

/-- Weight-2 Hecke / local Hasse–Weil Euler arithmetic sequence predicate relative to bad-prime
    discriminant/conductor multiple `Δ_bad : ℤ`: normalized (`f 1 = 1`), coprime-multiplicative, and
    satisfying the weight-2 prime-power recurrence at every prime `p` and exponent `k : ℕ`. -/
structure IsWeightTwoHeckeSeq (Δ_bad : ℤ) (f : ℕ → ℤ) : Prop where
  map_one : f 1 = 1
  map_mul_coprime : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n
  map_prime_pow_succ_succ : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
    f (p ^ (k + 2)) =
      f p * f (p ^ (k + 1)) - (if (p : ℤ) ∣ Δ_bad then 0 else (p : ℤ)) * f (p ^ k)

/-- Prime-power two-step induction: if two sequences satisfy `c 1 = 1`, `a 1 = 1`, `c p = a p`, and the
    same weight-2 prime-power recurrence at `p`, then `c (p ^ k) = a (p ^ k)` for all `k : ℕ`. -/
theorem hecke_prime_pow_eq_of_prime_eq
    {c a : ℕ → ℤ} {Δ_bad : ℤ} {p : ℕ}
    (hc1 : c 1 = 1) (ha1 : a 1 = 1) (hp_eq : c p = a p)
    (hc_rec : ∀ k : ℕ, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if (p : ℤ) ∣ Δ_bad then 0 else (p : ℤ)) * c (p ^ k))
    (ha_rec : ∀ k : ℕ, a (p ^ (k + 2)) =
      a p * a (p ^ (k + 1)) - (if (p : ℤ) ∣ Δ_bad then 0 else (p : ℤ)) * a (p ^ k)) :
    ∀ k : ℕ, c (p ^ k) = a (p ^ k) := by
  suffices hpair : ∀ k : ℕ, c (p ^ k) = a (p ^ k) ∧ c (p ^ (k + 1)) = a (p ^ (k + 1)) by
    exact fun k ↦ (hpair k).1
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, zero_add, pow_one]
    exact ⟨hc1.trans ha1.symm, hp_eq⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [hc_rec k, ha_rec k, hp_eq, ih.1, ih.2]

/-- **Exact Hecke-to-Euler Coefficient Induction (`hecke_recurrence_implies_coeff_eq_all_n`):**
    Any two normalized, coprime-multiplicative arithmetic sequences `c a : ℕ → ℤ` satisfying `c p = a p`
    at all primes `p` and the weight-2 local Euler / Hecke prime-power recurrence relative to `Δ_bad`
    satisfy `c n = a n` for EVERY integer `n ≥ 1` (proved via `Nat.recOnPosPrimePosCoprime`). -/
theorem hecke_recurrence_implies_coeff_eq_all_n
    {c a : ℕ → ℤ} {Δ_bad : ℤ}
    (hc1 : c 1 = 1) (ha1 : a 1 = 1)
    (hc_cop : ∀ {m n : ℕ}, Nat.Coprime m n → c (m * n) = c m * c n)
    (ha_cop : ∀ {m n : ℕ}, Nat.Coprime m n → a (m * n) = a m * a n)
    (hprime : ∀ p : ℕ, p.Prime → c p = a p)
    (hc_rec : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if (p : ℤ) ∣ Δ_bad then 0 else (p : ℤ)) * c (p ^ k))
    (ha_rec : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, a (p ^ (k + 2)) =
      a p * a (p ^ (k + 1)) - (if (p : ℤ) ∣ Δ_bad then 0 else (p : ℤ)) * a (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → c n = a n := by
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun n ↦ 1 ≤ n → c n = a n)
    (fun p k hp _ _ ↦ hecke_prime_pow_eq_of_prime_eq hc1 ha1 (hprime p hp) (hc_rec hp) (ha_rec hp) k)
    (fun h0 ↦ absurd h0 (by decide))
    (fun _ ↦ hc1.trans ha1.symm)
    (fun m n hm hn hcop ihm ihn _ ↦ ?_)
  rw [hc_cop hcop, ha_cop hcop, ihm (by omega), ihn (by omega)]

/-- Structured wrapper for `hecke_recurrence_implies_coeff_eq_all_n` on `IsWeightTwoHeckeSeq Δ_bad`. -/
theorem IsWeightTwoHeckeSeq.eq_of_prime_eq
    {Δ_bad : ℤ} {c a : ℕ → ℤ}
    (hc : IsWeightTwoHeckeSeq Δ_bad c) (ha : IsWeightTwoHeckeSeq Δ_bad a)
    (hprime : ∀ p : ℕ, p.Prime → c p = a p) :
    ∀ n : ℕ, 1 ≤ n → c n = a n :=
  hecke_recurrence_implies_coeff_eq_all_n hc.map_one ha.map_one hc.map_mul_coprime
    ha.map_mul_coprime hprime hc.map_prime_pow_succ_succ ha.map_prime_pow_succ_succ

/-- **Two-Sided Bad-Locus Non-Degeneracy (`finite_bad_primes_and_infinite_good_primes_of_ne_zero`):**
    1. Whenever `Δ_bad ≠ 0`, `{ p : ℕ | p.Prime ∧ (p : ℤ) ∣ Δ_bad }` is finite and there exist
       arbitrarily large good primes `p ≥ N` with `¬ ((p : ℤ) ∣ Δ_bad)` (carrying degree-2 Euler
       recurrences);
    2. Conversely, at the degenerate singular value `Δ_bad = 0`, EVERY prime divides `Δ_bad`. -/
theorem finite_bad_primes_and_infinite_good_primes_of_ne_zero
    {Δ_bad : ℤ} (hΔ : Δ_bad ≠ 0) :
    { p : ℕ | p.Prime ∧ (p : ℤ) ∣ Δ_bad }.Finite ∧
    (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ¬ ((p : ℤ) ∣ Δ_bad)) ∧
    (∀ p : ℕ, (p : ℤ) ∣ (0 : ℤ)) := by
  have hpos : 0 < Δ_bad.natAbs := Int.natAbs_pos.mpr hΔ
  have hsub : { p : ℕ | p.Prime ∧ (p : ℤ) ∣ Δ_bad } ⊆ Finset.Iic Δ_bad.natAbs := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_Iic]
    have hdvd_nat : p ∣ Δ_bad.natAbs := Int.ofNat_dvd_left.mp hp.2
    exact Nat.le_of_dvd hpos hdvd_nat
  refine ⟨(Finset.finite_toSet _).subset hsub, fun N ↦ ?_, fun p ↦ dvd_zero (p : ℤ)⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N (Δ_bad.natAbs + 1))
  refine ⟨p, le_trans (le_max_left _ _) hp_ge, hp_prime, fun hdvd ↦ ?_⟩
  have hle : p ≤ Δ_bad.natAbs := Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp hdvd)
  have hgt : Δ_bad.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
  omega

/-- Computable prime-power evaluator for weight-2 Hecke / local Euler recurrences. -/
def heckePrimePow (Δ_bad : ℤ) (ap_val : ℤ) (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => ap_val
  | k + 2 =>
      ap_val * heckePrimePow Δ_bad ap_val p (k + 1) -
        (if (p : ℤ) ∣ Δ_bad then 0 else (p : ℤ)) * heckePrimePow Δ_bad ap_val p k

/-- Computable multiplicative sequence `buildHeckeSeq Δ_bad ap : ℕ → ℤ` generated by any prime-trace
    table `ap : ℕ → ℤ` and bad-prime locus `Δ_bad : ℤ` (`buildHeckeSeq Δ_bad ap 0 = 0`). -/
def buildHeckeSeq (Δ_bad : ℤ) (ap : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, heckePrimePow Δ_bad (ap p) p (n.primeFactorsList.count p)

@[simp]
theorem buildHeckeSeq_zero (Δ_bad : ℤ) (ap : ℕ → ℤ) : buildHeckeSeq Δ_bad ap 0 = 0 := rfl

@[simp]
theorem buildHeckeSeq_one (Δ_bad : ℤ) (ap : ℕ → ℤ) : buildHeckeSeq Δ_bad ap 1 = 1 := by
  simp [buildHeckeSeq]

theorem buildHeckeSeq_eq_factorization_prod (Δ_bad : ℤ) (ap : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    buildHeckeSeq Δ_bad ap n =
      n.factorization.prod (fun p k ↦ heckePrimePow Δ_bad (ap p) p k) := by
  simp only [buildHeckeSeq, hn, ↓reduceIte, Nat.primeFactorsList_count_eq]
  rfl

theorem buildHeckeSeq_prime_pow (Δ_bad : ℤ) (ap : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    buildHeckeSeq Δ_bad ap (p ^ k) = heckePrimePow Δ_bad (ap p) p k := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [buildHeckeSeq_eq_factorization_prod Δ_bad ap hne, hp.factorization_pow,
    Finsupp.prod_single_index rfl]

@[simp]
theorem buildHeckeSeq_prime (Δ_bad : ℤ) (ap : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    buildHeckeSeq Δ_bad ap p = ap p := by
  simpa [heckePrimePow] using buildHeckeSeq_prime_pow Δ_bad ap hp 1

/-- **Existence of Weight-2 Hecke Sequences (`buildHeckeSeq_isWeightTwoHeckeSeq`):**
    For EVERY `Δ_bad : ℤ` and prime-trace assignment `ap : ℕ → ℤ`, `buildHeckeSeq Δ_bad ap`
    satisfies `IsWeightTwoHeckeSeq Δ_bad (buildHeckeSeq Δ_bad ap)`. -/
theorem buildHeckeSeq_isWeightTwoHeckeSeq (Δ_bad : ℤ) (ap : ℕ → ℤ) :
    IsWeightTwoHeckeSeq Δ_bad (buildHeckeSeq Δ_bad ap) where
  map_one := buildHeckeSeq_one Δ_bad ap
  map_mul_coprime := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm
    · rw [Nat.coprime_zero_left] at hcop
      subst hcop
      simp
    · rcases eq_or_ne n 0 with rfl | hn
      · rw [Nat.coprime_zero_right] at hcop
        subst hcop
        simp
      · rw [buildHeckeSeq_eq_factorization_prod Δ_bad ap (mul_ne_zero hm hn),
          buildHeckeSeq_eq_factorization_prod Δ_bad ap hm,
          buildHeckeSeq_eq_factorization_prod Δ_bad ap hn,
          Nat.factorization_mul_of_coprime hcop,
          Finsupp.prod_add_index_of_disjoint hcop.disjoint_primeFactors]
  map_prime_pow_succ_succ := by
    intro p hp k
    rw [buildHeckeSeq_prime_pow Δ_bad ap hp (k + 2),
      buildHeckeSeq_prime Δ_bad ap hp,
      buildHeckeSeq_prime_pow Δ_bad ap hp (k + 1),
      buildHeckeSeq_prime_pow Δ_bad ap hp k]
    rfl

/-- At any bad prime `p₀ ∣ Δ_bad`, the weight-2 recurrence reduces to pure geometric powers
    `f (p₀ ^ k) = (f p₀) ^ k` for all `k : ℕ`. -/
theorem bad_prime_pow_geometric
    {Δ_bad : ℤ} {f : ℕ → ℤ} (hf : IsWeightTwoHeckeSeq Δ_bad f)
    {p₀ : ℕ} (hp₀ : p₀.Prime) (hbad : (p₀ : ℤ) ∣ Δ_bad) :
    ∀ k : ℕ, f (p₀ ^ k) = (f p₀) ^ k := by
  suffices hpair : ∀ k : ℕ, f (p₀ ^ k) = (f p₀) ^ k ∧ f (p₀ ^ (k + 1)) = (f p₀) ^ (k + 1) by
    exact fun k ↦ (hpair k).1
  intro k
  induction k with
  | zero =>
    simp [hf.map_one]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := hf.map_prime_pow_succ_succ hp₀ k
    simp only [hbad, ↓reduceIte, zero_mul, sub_zero] at hrec
    rw [hrec, ih.2]
    ring

/-- Local multiplicative bad-prime Euler factor `(1 - a_{p₀} / p₀)⁻¹` evaluated at `s = 1` in `ℝ`. -/
noncomputable def eulerBadFactorAtOne (p₀ : ℕ) (ap₀ : ℤ) : ℝ :=
  (1 - (ap₀ : ℝ) / (p₀ : ℝ))⁻¹

/-- Complex Euler reciprocal factor `1 - a_{p₀} p₀^{-s}` (`L_inc(s) = (1 - a_{p₀} p₀^{-s}) L_comp(s)`). -/
noncomputable def missingBadEulerFactor (p₀ : ℕ) (ap₀ : ℤ) (s : ℂ) : ℂ :=
  1 - (ap₀ : ℂ) * ((p₀ : ℂ) ^ (-s))

/-- `missingBadEulerFactor p₀ ap₀` is entire (`Differentiable ℂ` and `AnalyticAt ℂ _ z` everywhere)
    whenever `1 ≤ p₀`. -/
theorem missingBadEulerFactor_entire {p₀ : ℕ} (hp₀ : 1 ≤ p₀) (ap₀ : ℤ) :
    Differentiable ℂ (missingBadEulerFactor p₀ ap₀) ∧
    ∀ z : ℂ, AnalyticAt ℂ (missingBadEulerFactor p₀ ap₀) z := by
  have hp_ne : (p₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : Differentiable ℂ (missingBadEulerFactor p₀ ap₀) := by
    intro s
    unfold missingBadEulerFactor
    have hcpow : (fun w : ℂ ↦ (p₀ : ℂ) ^ (-w)) = (fun w : ℂ ↦ Complex.exp (Complex.log (p₀ : ℂ) * (-w))) := by
      ext w
      rw [cpow_def_of_ne_zero hp_ne]
    rw [show (fun w : ℂ ↦ (1 : ℂ) - (ap₀ : ℂ) * (p₀ : ℂ) ^ (-w)) =
        (fun w : ℂ ↦ (1 : ℂ) - (ap₀ : ℂ) * Complex.exp (Complex.log (p₀ : ℂ) * (-w))) by
      ext w; rw [cpow_def_of_ne_zero hp_ne]]
    fun_prop
  exact ⟨hdiff, fun z ↦ hdiff.analyticAt z⟩

/-- Exact complex geometric `HasSum` of the bad-prime local Dirichlet factor
    `∑_{k=0}^∞ a_{p₀}^k / (p₀^k)^s = (1 - a_{p₀} p₀^{-s})⁻¹` across the entire right half-plane
    `0 < s.re` (including the critical point `s = 1`!) whenever `2 ≤ p₀` and `a_{p₀} ∈ {1, -1}`. -/
theorem localBadDirichletSeries_hasSum
    {p₀ : ℕ} (hp₀ : 2 ≤ p₀) {ap₀ : ℤ} (hap₀ : ap₀ ∈ ({1, -1} : Set ℤ))
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ ↦ ((ap₀ ^ k : ℤ) : ℂ) / (((p₀ ^ k : ℕ) : ℂ) ^ s))
      (missingBadEulerFactor p₀ ap₀ s)⁻¹ := by
  let r : ℂ := (ap₀ : ℂ) * ((p₀ : ℂ) ^ (-s))
  have hp_pos : 0 < p₀ := by omega
  have hp_gt1 : (1 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀
  have hap_norm : ‖(ap₀ : ℂ)‖ = 1 := by
    rcases Set.mem_insert_iff.mp hap₀ with rfl | hneg
    · simp
    · rw [Set.mem_singleton_iff.mp hneg]
      simp
  have hr_norm : ‖r‖ < 1 := by
    dsimp [r]
    rw [norm_mul, hap_norm, one_mul, cpow_neg, norm_inv, norm_natCast_cpow_of_pos hp_pos]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs)
  have hgeom : HasSum (fun k : ℕ ↦ r ^ k) (1 - r)⁻¹ := hasSum_geometric_of_norm_lt_one hr_norm
  refine hgeom.congr_fun fun k ↦ ?_
  have hp_nn : (0 : ℝ) ≤ (p₀ : ℝ) := Nat.cast_nonneg p₀
  have hpow : ((p₀ : ℂ) ^ (-s)) ^ k = (((p₀ ^ k : ℕ) : ℂ) ^ s)⁻¹ := by
    calc ((p₀ : ℂ) ^ (-s)) ^ k
        = ((p₀ : ℝ) : ℂ) ^ (-s * (k : ℂ)) := by
            rw [← cpow_nat_mul]
            push_cast
            ring_nf
      _ = ((((p₀ : ℝ) ^ k : ℝ) : ℂ)) ^ (-s) := by
            have hk : -s * (k : ℂ) = (k : ℝ) * (-s) := by push_cast; ring
            rw [hk, cpow_mul_ofReal_nonneg hp_nn, Real.rpow_natCast]
      _ = (((p₀ ^ k : ℕ) : ℂ) ^ s)⁻¹ := by
            rw [cpow_neg]
            push_cast
            rfl
  dsimp [r]
  rw [mul_pow, hpow, Int.cast_pow, div_eq_mul_inv]

/-- **Wiles Incomplete-vs-Complete `L`-Series Theorem at a Multiplicative Bad Prime
    (`wiles_incomplete_vs_complete_bad_prime_L_theorem`):**
    Suppose `c` (incomplete `L`-series dropping bad prime `p₀`, `c p₀ = 0`) and `a` (complete Wiles
    `L`-series with multiplicative reduction `a p₀ ∈ {1, -1}`) both satisfy `IsWeightTwoHeckeSeq Δ_bad`
    with `p₀.Prime` and `(p₀ : ℤ) ∣ Δ_bad`:
    1. `c p₀ ≠ a p₀`, every positive prime power disagrees (`c (p₀^(k+1)) = 0 ≠ (a p₀)^(k+1) = a (p₀^(k+1))`),
       and `¬ (∀ n, 1 ≤ n → c n = a n)`;
    2. At `s = 1`, the local `p₀`-Dirichlet sum of `c` equals `1` whereas that of `a` converges to
       `eulerBadFactorAtOne p₀ (a p₀)` (`= p₀ / (p₀ - 1)` if `a p₀ = 1`, `= p₀ / (p₀ + 1)` if `a p₀ = -1`),
       which satisfies `eulerBadFactorAtOne p₀ (a p₀) ≠ 1` and `eulerBadFactorAtOne p₀ (a p₀) ≠ 0`;
    3. Multiplying any `L_comp : ℂ → ℂ` analytic at `1` by `missingBadEulerFactor p₀ (a p₀)`
       (`L_inc = (1 - a_{p₀} p₀^{-s}) L_comp`) **preserves** `analyticOrderAt · 1` and `analyticOrderNatAt · 1`
       while **strictly altering** any non-zero leading coefficient `g 1 ≠ 0`
       (`missingBadEulerFactor p₀ (a p₀) 1 * g 1 ≠ g 1`)! -/
theorem wiles_incomplete_vs_complete_bad_prime_L_theorem
    {Δ_bad : ℤ} {c a : ℕ → ℤ}
    (hc : IsWeightTwoHeckeSeq Δ_bad c) (ha : IsWeightTwoHeckeSeq Δ_bad a)
    {p₀ : ℕ} (hp₀ : p₀.Prime) (hbad : (p₀ : ℤ) ∣ Δ_bad)
    (hc_drop : c p₀ = 0) (ha_mult : a p₀ ∈ ({1, -1} : Set ℤ)) :
    c p₀ ≠ a p₀ ∧
    (∀ k : ℕ, c (p₀ ^ (k + 1)) = 0 ∧ a (p₀ ^ (k + 1)) = (a p₀) ^ (k + 1) ∧
      c (p₀ ^ (k + 1)) ≠ a (p₀ ^ (k + 1))) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → c n = a n) ∧
    HasSum (fun k : ℕ ↦ (c (p₀ ^ k) : ℂ) / (((p₀ ^ k : ℕ) : ℂ) ^ (1 : ℂ))) 1 ∧
    HasSum (fun k : ℕ ↦ (a (p₀ ^ k) : ℂ) / (((p₀ ^ k : ℕ) : ℂ) ^ (1 : ℂ)))
      (eulerBadFactorAtOne p₀ (a p₀) : ℂ) ∧
    ((a p₀ = 1 → eulerBadFactorAtOne p₀ (a p₀) = (p₀ : ℝ) / ((p₀ : ℝ) - 1)) ∧
     (a p₀ = -1 → eulerBadFactorAtOne p₀ (a p₀) = (p₀ : ℝ) / ((p₀ : ℝ) + 1))) ∧
    eulerBadFactorAtOne p₀ (a p₀) ≠ 1 ∧
    eulerBadFactorAtOne p₀ (a p₀) ≠ 0 ∧
    (∀ (L_comp : ℂ → ℂ), AnalyticAt ℂ L_comp 1 →
      analyticOrderAt (fun s ↦ missingBadEulerFactor p₀ (a p₀) s * L_comp s) 1 =
        analyticOrderAt L_comp 1 ∧
      analyticOrderNatAt (fun s ↦ missingBadEulerFactor p₀ (a p₀) s * L_comp s) 1 =
        analyticOrderNatAt L_comp 1 ∧
      ∀ g_lead : ℂ, g_lead ≠ 0 →
        missingBadEulerFactor p₀ (a p₀) 1 * g_lead ≠ g_lead) := by
  have hp2 : 2 ≤ p₀ := hp₀.two_le
  have hap_ne0 : a p₀ ≠ 0 := by
    rcases Set.mem_insert_iff.mp ha_mult with h1 | hm1
    · omega
    · have hm1' := Set.mem_singleton_iff.mp hm1
      omega
  have hc_ne_a : c p₀ ≠ a p₀ := by rw [hc_drop]; exact hap_ne0.symm
  have hc_geom := bad_prime_pow_geometric hc hp₀ hbad
  have ha_geom := bad_prime_pow_geometric ha hp₀ hbad
  have hpow_disagree : ∀ k : ℕ, c (p₀ ^ (k + 1)) = 0 ∧ a (p₀ ^ (k + 1)) = (a p₀) ^ (k + 1) ∧
      c (p₀ ^ (k + 1)) ≠ a (p₀ ^ (k + 1)) := fun k ↦ by
    have hc_k : c (p₀ ^ (k + 1)) = 0 := by rw [hc_geom (k + 1), hc_drop, zero_pow (by omega)]
    have ha_k : a (p₀ ^ (k + 1)) = (a p₀) ^ (k + 1) := ha_geom (k + 1)
    exact ⟨hc_k, ha_k, by rw [hc_k, ha_k]; exact (pow_ne_zero (k + 1) hap_ne0).symm⟩
  have hnot_all : ¬ ∀ n : ℕ, 1 ≤ n → c n = a n := fun hall ↦
    hc_ne_a (hall p₀ (by omega))
  have hc_sum : HasSum (fun k : ℕ ↦ (c (p₀ ^ k) : ℂ) / (((p₀ ^ k : ℕ) : ℂ) ^ (1 : ℂ))) 1 := by
    convert hasSum_single (α := ℂ) 0 (fun k hk ↦ ?_) using 1
    · simp [hc.map_one]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [(hpow_disagree j).1]
  have hpR_gt1 : (1 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp2
  have hpR_ne0 : (p₀ : ℝ) ≠ 0 := by linarith
  have hpC_ne0 : (p₀ : ℂ) ≠ 0 := by exact_mod_cast hpR_ne0
  have hmiss_at_one : missingBadEulerFactor p₀ (a p₀) 1 = ((1 - (a p₀ : ℝ) / (p₀ : ℝ) : ℝ) : ℂ) := by
    unfold missingBadEulerFactor
    rw [cpow_neg_one, ← div_eq_mul_inv]
    push_cast
    rfl
  have hone_sub_ne0 : (1 : ℝ) - (a p₀ : ℝ) / (p₀ : ℝ) ≠ 0 := by
    have hpR_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
    rcases Set.mem_insert_iff.mp ha_mult with h1 | hm1
    · rw [h1]; push_cast
      have hdiv_lt : (1 : ℝ) / (p₀ : ℝ) < 1 := (div_lt_one hpR_pos).mpr hpR_gt1
      linarith
    · rw [Set.mem_singleton_iff.mp hm1]; push_cast
      have hdiv_pos : 0 < (1 : ℝ) / (p₀ : ℝ) := by positivity
      have hrew : (1 : ℝ) - (-1 : ℝ) / (p₀ : ℝ) = 1 + 1 / (p₀ : ℝ) := by ring
      rw [hrew]
      linarith
  have ha_sum : HasSum (fun k : ℕ ↦ (a (p₀ ^ k) : ℂ) / (((p₀ ^ k : ℕ) : ℂ) ^ (1 : ℂ)))
      (eulerBadFactorAtOne p₀ (a p₀) : ℂ) := by
    have h0 := localBadDirichletSeries_hasSum hp2 ha_mult (s := 1) (by simp)
    rw [hmiss_at_one, ← Complex.ofReal_inv] at h0
    unfold eulerBadFactorAtOne
    refine h0.congr_fun fun k ↦ ?_
    rw [ha_geom k]
  have hforms : (a p₀ = 1 → eulerBadFactorAtOne p₀ (a p₀) = (p₀ : ℝ) / ((p₀ : ℝ) - 1)) ∧
      (a p₀ = -1 → eulerBadFactorAtOne p₀ (a p₀) = (p₀ : ℝ) / ((p₀ : ℝ) + 1)) := by
    constructor
    · intro h1
      unfold eulerBadFactorAtOne
      rw [h1]; push_cast
      have hsub_ne : (p₀ : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hpR_ne0, hsub_ne]
    · intro hm1
      unfold eulerBadFactorAtOne
      rw [hm1]; push_cast
      have hadd_ne : (p₀ : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hpR_ne0, hadd_ne]
      ring
  have hfac_ne1 : eulerBadFactorAtOne p₀ (a p₀) ≠ 1 := by
    unfold eulerBadFactorAtOne
    intro heq
    have h1 : (1 : ℝ) - (a p₀ : ℝ) / (p₀ : ℝ) = 1 := inv_eq_one.mp heq
    have h2 : (a p₀ : ℝ) / (p₀ : ℝ) = 0 := by linarith
    rcases div_eq_zero_iff.mp h2 with ha0 | hp0
    · exact hap_ne0 (by exact_mod_cast ha0)
    · exact hpR_ne0 hp0
  have hfac_ne0 : eulerBadFactorAtOne p₀ (a p₀) ≠ 0 :=
    inv_ne_zero hone_sub_ne0
  refine ⟨hc_ne_a, hpow_disagree, hnot_all, hc_sum, ha_sum, hforms, hfac_ne1, hfac_ne0, ?_⟩
  intro L_comp hL_an
  have hmiss_an : AnalyticAt ℂ (missingBadEulerFactor p₀ (a p₀)) 1 :=
    (missingBadEulerFactor_entire (by omega) (a p₀)).2 1
  have hmiss_ne0 : missingBadEulerFactor p₀ (a p₀) 1 ≠ 0 := by
    rw [hmiss_at_one]
    exact_mod_cast hone_sub_ne0
  have hmiss_ne1 : missingBadEulerFactor p₀ (a p₀) 1 ≠ 1 := by
    rw [hmiss_at_one]
    intro h1
    have h1R : (1 : ℝ) - (a p₀ : ℝ) / (p₀ : ℝ) = 1 := by exact_mod_cast h1
    have hdiv0 : (a p₀ : ℝ) / (p₀ : ℝ) = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv0 with ha0 | hp0
    · exact hap_ne0 (by exact_mod_cast ha0)
    · exact hpR_ne0 hp0
  have hord_miss : analyticOrderAt (missingBadEulerFactor p₀ (a p₀)) 1 = 0 :=
    hmiss_an.analyticOrderAt_eq_zero.mpr hmiss_ne0
  have hord_eq : analyticOrderAt (fun s ↦ missingBadEulerFactor p₀ (a p₀) s * L_comp s) 1 =
      analyticOrderAt L_comp 1 := by
    change analyticOrderAt (missingBadEulerFactor p₀ (a p₀) * L_comp) 1 = analyticOrderAt L_comp 1
    rw [analyticOrderAt_mul hmiss_an hL_an, hord_miss, zero_add]
  refine ⟨hord_eq, congrArg ENat.toNat hord_eq, fun g_lead hg_ne heq ↦ ?_⟩
  apply hmiss_ne1
  exact mul_right_cancel₀ hg_ne (heq.trans (one_mul g_lead).symm)

/-- Concrete conductor-389 non-split multiplicative prime-trace benchmark (`Δ_bad = 389`,
    `a_2 = -2, a_3 = -2, a_5 = -2`, non-split bad prime `a_389 = -1`, e.g. `389b1`). -/
def sampleTrace389 (p : ℕ) : ℤ :=
  match p with
  | 2 => -2
  | 3 => -2
  | 5 => -2
  | 389 => -1
  | _ => 0

/-- Complete Hecke/Euler sequence on `Δ = 389` vs incomplete sequence dropping `p = 389`. -/
def aComp389 : ℕ → ℤ := buildHeckeSeq 389 sampleTrace389
def cInc389 : ℕ → ℤ := buildHeckeSeq 389 (fun p ↦ if p = 389 then 0 else sampleTrace389 p)

/-- `cInc389` and `aComp389` agree on EVERY good prime `¬ ((p : ℤ) ∣ 389)`, yet disagree at `389`! -/
theorem cInc389_good_primes_eq_and_bad_389_foil :
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ 389) → cInc389 p = aComp389 p) ∧
    aComp389 1 = 1 ∧
    aComp389 2 = -2 ∧
    aComp389 4 = 2 ∧
    aComp389 6 = 4 ∧
    aComp389 8 = 0 ∧
    aComp389 389 = -1 ∧
    cInc389 389 = 0 ∧
    cInc389 389 ≠ aComp389 389 ∧
    (¬ ∀ n : ℕ, 1 ≤ n → cInc389 n = aComp389 n) ∧
    eulerBadFactorAtOne 389 (-1) = 389 / 390 ∧
    eulerBadFactorAtOne 11 1 = 11 / 10 ∧
    heilbronnT2_11 (some 2) = (0, -2, 0) ∧
    (3 : ℤ) - (pointCount11a1 2 : ℤ) = -2 := by
  have hgood : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ 389) → cInc389 p = aComp389 p := by
    intro p hp hndvd
    unfold cInc389 aComp389
    rw [buildHeckeSeq_prime _ _ hp, buildHeckeSeq_prime _ _ hp]
    have hp_ne : p ≠ 389 := fun heq ↦ hndvd (by subst heq; exact dvd_refl 389)
    simp [hp_ne]
  have ha389 : aComp389 389 = -1 := by decide +kernel
  have hc389 : cInc389 389 = 0 := by decide +kernel
  refine ⟨hgood, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ha389, hc389, by omega, fun hall ↦ ?_, ?_, ?_,
    trytane_x011_bsd_sha_one.2.1, trytane_x011_bsd_sha_one.2.2.2.1⟩
  · have h := hall 389 (by decide)
    omega
  · unfold eulerBadFactorAtOne
    norm_num
  · unfold eulerBadFactorAtOne
    norm_num

/-! ## Section 2. Dirichlet `tsum` / `LSeries` Convergence & Identity-Theorem Continuation Uniqueness -/

/-- Shifted Dirichlet series `∑' n : ℕ, (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s` starting at `n + 1 ≥ 1`. -/
noncomputable def shiftedDirichletSum (a : ℕ → ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s

/-- Exact equality `shiftedDirichletSum a s = LSeries (fun n ↦ (a n : ℂ)) s` whenever `LSeriesSummable`. -/
theorem shiftedDirichletSum_eq_LSeries_of_summable {a : ℕ → ℤ} {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ (a n : ℂ)) s) :
    shiftedDirichletSum a s = LSeries (fun n ↦ (a n : ℂ)) s ∧
    Summable (fun n : ℕ ↦ ‖(a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖) ∧
    Summable (fun n : ℕ ↦ (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) := by
  let g : ℕ → ℂ := LSeries.term (fun n ↦ (a n : ℂ)) s
  have hg_sum : Summable g := hs
  have hshift_eq : (fun n : ℕ ↦ (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) = (fun n : ℕ ↦ g (n + 1)) := by
    ext n
    dsimp [g]
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  have hshift_sum : Summable (fun n : ℕ ↦ (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) := by
    rw [hshift_eq]
    exact (summable_nat_add_iff 1).mpr hg_sum
  have hshift_norm : Summable (fun n : ℕ ↦ ‖(a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖) :=
    hshift_sum.norm
  have htsum : shiftedDirichletSum a s = LSeries (fun n ↦ (a n : ℂ)) s := by
    unfold shiftedDirichletSum LSeries
    rw [hshift_eq]
    have h0 : g 0 = 0 := LSeries.term_zero _ _
    have hsplit := hg_sum.tsum_eq_zero_add
    change ∑' n : ℕ, g (n + 1) = ∑' n : ℕ, g n
    rw [hsplit, h0, zero_add]
  exact ⟨htsum, hshift_norm, hshift_sum⟩

/-- **Absolute Convergence of `∑' n, a(n+1)/(n+1)^s` on `{ s : ℂ | 2 < s.re }` (`dirichlet_shifted_abs_summable_of_linear_bound`):**
    For any `a : ℕ → ℤ` with `|(a n : ℝ)| ≤ C * (n : ℝ)` (`1 ≤ n`), the shifted Dirichlet series
    converges absolutely for all `2 < s.re` (and a fortiori for all `3 < s.re`) and equals
    `LSeries (fun n ↦ (a n : ℂ)) s`, with `abscissaOfAbsConv ≤ 2`. -/
theorem dirichlet_shifted_abs_summable_of_linear_bound
    {a : ℕ → ℤ} {C : ℝ} (hbdd : ∀ n : ℕ, 1 ≤ n → |(a n : ℝ)| ≤ C * (n : ℝ)) :
    LSeries.abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 2 ∧
    ∀ {s : ℂ}, 2 < s.re →
      Summable (fun n : ℕ ↦ ‖(a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖) ∧
      Summable (fun n : ℕ ↦ (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) ∧
      LSeriesSummable (fun n ↦ (a n : ℂ)) s ∧
      shiftedDirichletSum a s = LSeries (fun n ↦ (a n : ℂ)) s := by
  have hpow : ∃ C' : ℝ, ∀ n ≠ 0, ‖(a n : ℂ)‖ ≤ C' * (n : ℝ) ^ ((2 : ℝ) - 1) := by
    refine ⟨C, fun n hn ↦ ?_⟩
    have h1 : (2 : ℝ) - 1 = 1 := by ring
    rw [h1, Real.rpow_one]
    have hnorm : ‖(a n : ℂ)‖ = |(a n : ℝ)| := by simp
    rw [hnorm]
    exact hbdd n (Nat.one_le_iff_ne_zero.mpr hn)
  have habs_le : LSeries.abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 2 := by
    have h := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := fun n ↦ (a n : ℂ)) (x := 1)
      ⟨C, fun n hn ↦ by
        rw [Real.rpow_one]
        simpa using hbdd n (Nat.one_le_iff_ne_zero.mpr hn)⟩
    norm_num at h
    exact h
  refine ⟨habs_le, fun {s} hs ↦ ?_⟩
  have hL : LSeriesSummable (fun n ↦ (a n : ℂ)) s :=
    LSeriesSummable_of_le_const_mul_rpow hs hpow
  obtain ⟨heq, hnorm, hsum⟩ := shiftedDirichletSum_eq_LSeries_of_summable hL
  exact ⟨hnorm, hsum, hL, heq⟩

/-- Unconditional quadratic coefficient bound `(a n).natAbs ≤ n ^ 2` for ANY `IsWeightTwoHeckeSeq Δ_bad a`
    whose prime traces satisfy the elementary mod-`p` point-count bound `(a p).natAbs ≤ p + 1`. -/
theorem heckeSeq_quadratic_bound_of_prime_trace_bound
    {Δ_bad : ℤ} {a : ℕ → ℤ} (ha : IsWeightTwoHeckeSeq Δ_bad a)
    (hprime_bdd : ∀ p : ℕ, p.Prime → (a p).natAbs ≤ p + 1) :
    ∀ n : ℕ, 1 ≤ n → (a n).natAbs ≤ n ^ 2 := by
  have hppow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, (a (p ^ k)).natAbs ≤ (p ^ k) ^ 2 := by
    intro p hp
    have hp2 : 2 ≤ p := hp.two_le
    suffices hpair : ∀ k : ℕ,
        (a (p ^ k)).natAbs ≤ (p ^ k) ^ 2 ∧ (a (p ^ (k + 1))).natAbs ≤ (p ^ (k + 1)) ^ 2 by
      exact fun k ↦ (hpair k).1
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_pow, zero_add, pow_one, ha.map_one]
      refine ⟨by decide, ?_⟩
      have hb := hprime_bdd p hp
      nlinarith
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [ha.map_prime_pow_succ_succ hp k]
      set χ : ℤ := if (p : ℤ) ∣ Δ_bad then 0 else (p : ℤ)
      have hχ : χ.natAbs ≤ p := by
        dsimp [χ]
        split_ifs <;> simp
      have htri : (a p * a (p ^ (k + 1)) - χ * a (p ^ k)).natAbs ≤
          (a p).natAbs * (a (p ^ (k + 1))).natAbs + χ.natAbs * (a (p ^ k)).natAbs := by
        calc (a p * a (p ^ (k + 1)) - χ * a (p ^ k)).natAbs
            = (a p * a (p ^ (k + 1)) + -(χ * a (p ^ k))).natAbs := by rw [sub_eq_add_neg]
          _ ≤ (a p * a (p ^ (k + 1))).natAbs + (-(χ * a (p ^ k))).natAbs := Int.natAbs_add_le _ _
          _ = (a p).natAbs * (a (p ^ (k + 1))).natAbs + χ.natAbs * (a (p ^ k)).natAbs := by
                rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]
      have hterm1 : (a p).natAbs * (a (p ^ (k + 1))).natAbs ≤ (p + 1) * (p ^ (k + 1)) ^ 2 :=
        Nat.mul_le_mul (hprime_bdd p hp) ih.2
      have hterm2 : χ.natAbs * (a (p ^ k)).natAbs ≤ p * (p ^ k) ^ 2 :=
        Nat.mul_le_mul hχ ih.1
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = d + 2 := ⟨p - 2, by omega⟩
      have hp4 : (d + 2 + 1) * ((d + 2) ^ (k + 1)) ^ 2 + (d + 2) * ((d + 2) ^ k) ^ 2 ≤
          ((d + 2) ^ (k + 2)) ^ 2 := by
        have hstep : (d + 2) ^ 3 + (d + 2) ^ 2 + (d + 2) ≤ (d + 2) ^ 4 := by
          have hpoly : (d + 2) ^ 4 =
              ((d + 2) ^ 3 + (d + 2) ^ 2 + (d + 2)) +
                (d ^ 4 + 7 * d ^ 3 + 17 * d ^ 2 + 15 * d + 2) := by ring
          rw [hpoly]
          exact Nat.le_add_right _ _
        calc (d + 2 + 1) * ((d + 2) ^ (k + 1)) ^ 2 + (d + 2) * ((d + 2) ^ k) ^ 2
            = ((d + 2) ^ k) ^ 2 * ((d + 2) ^ 3 + (d + 2) ^ 2 + (d + 2)) := by ring
          _ ≤ ((d + 2) ^ k) ^ 2 * (d + 2) ^ 4 := Nat.mul_le_mul_left _ hstep
          _ = ((d + 2) ^ (k + 2)) ^ 2 := by ring
      exact le_trans htri (le_trans (Nat.add_le_add hterm1 hterm2) hp4)
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun n ↦ 1 ≤ n → (a n).natAbs ≤ n ^ 2)
    (fun p k hp _ _ ↦ hppow p hp k)
    (fun h0 ↦ absurd h0 (by decide))
    (fun _ ↦ by simp [ha.map_one])
    (fun m n hm hn hcop ihm ihn _ ↦ ?_)
  rw [ha.map_mul_coprime hcop, Int.natAbs_mul, mul_pow]
  exact Nat.mul_le_mul (ihm (by omega)) (ihn (by omega))

/-- Elementary identity `|(z : ℝ)| = (z.natAbs : ℝ)` for `z : ℤ`. -/
theorem abs_intCast_real (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (by exact_mod_cast hz)]
    have h1 := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hz)
    simpa only [Int.cast_natCast] using h1.symm
  · rw [abs_of_nonpos (by exact_mod_cast hz), ← Int.natAbs_neg]
    have h1 := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (neg_nonneg.mpr hz))
    simpa only [Int.cast_natCast, Int.cast_neg] using h1.symm

/-- **Absolute Convergence on `{ s : ℂ | 3 < s.re }` under Quadratic Growth (`dirichlet_shifted_abs_summable_of_quadratic_bound`):** -/
theorem dirichlet_shifted_abs_summable_of_quadratic_bound
    {a : ℕ → ℤ} {C : ℝ} (hbdd : ∀ n : ℕ, 1 ≤ n → |(a n : ℝ)| ≤ C * (n : ℝ) ^ 2) :
    LSeries.abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 3 ∧
    ∀ {s : ℂ}, 3 < s.re →
      Summable (fun n : ℕ ↦ ‖(a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖) ∧
      Summable (fun n : ℕ ↦ (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) ∧
      LSeriesSummable (fun n ↦ (a n : ℂ)) s ∧
      shiftedDirichletSum a s = LSeries (fun n ↦ (a n : ℂ)) s := by
  have hpow : ∃ C' : ℝ, ∀ n ≠ 0, ‖(a n : ℂ)‖ ≤ C' * (n : ℝ) ^ ((3 : ℝ) - 1) := by
    refine ⟨C, fun n hn ↦ ?_⟩
    have h2 : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]
    simpa using hbdd n (Nat.one_le_iff_ne_zero.mpr hn)
  have habs_le : LSeries.abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 3 := by
    have h := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := fun n ↦ (a n : ℂ)) (x := 2)
      ⟨C, fun n hn ↦ by
        have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2, Real.rpow_natCast]
        simpa using hbdd n (Nat.one_le_iff_ne_zero.mpr hn)⟩
    have h21 : ((2 : ℝ) : EReal) + 1 = 3 := by
      change ((2 : ℝ) : EReal) + ((1 : ℝ) : EReal) = ((3 : ℝ) : EReal)
      rw [← EReal.coe_add]
      norm_num
    rwa [h21] at h
  refine ⟨habs_le, fun {s} hs ↦ ?_⟩
  have hL : LSeriesSummable (fun n ↦ (a n : ℂ)) s :=
    LSeriesSummable_of_le_const_mul_rpow hs hpow
  obtain ⟨heq, hnorm, hsum⟩ := shiftedDirichletSum_eq_LSeries_of_summable hL
  exact ⟨hnorm, hsum, hL, heq⟩

/-- Matching weight-2 Hecke/Euler sequences at all primes yields identical `LSeries` and
    `shiftedDirichletSum` across all `s : ℂ`. -/
theorem LSeries_eq_of_hecke_euler_match
    {Δ_bad : ℤ} {c a : ℕ → ℤ}
    (hc : IsWeightTwoHeckeSeq Δ_bad c) (ha : IsWeightTwoHeckeSeq Δ_bad a)
    (hprime : ∀ p : ℕ, p.Prime → c p = a p) :
    LSeries (fun n ↦ (c n : ℂ)) = LSeries (fun n ↦ (a n : ℂ)) ∧
    shiftedDirichletSum c = shiftedDirichletSum a := by
  have hall := hc.eq_of_prime_eq ha hprime
  constructor
  · ext s
    refine LSeries_congr (fun {n} hn ↦ ?_) s
    exact_mod_cast hall n (Nat.one_le_iff_ne_zero.mpr hn)
  · ext s
    unfold shiftedDirichletSum
    refine tsum_congr fun n ↦ ?_
    rw [hall (n + 1) (by omega)]

/-- Direct weld to `WeierstrassLocalEulerFactorsBSD`: for EVERY `E : WeierstrassCurve ℤ`,
    `weierstrassAn E` satisfies `IsWeightTwoHeckeSeq E.Δ (weierstrassAn E)`. -/
theorem weierstrassAn_isWeightTwoHeckeSeq (E : WeierstrassCurve ℤ) :
    IsWeightTwoHeckeSeq E.Δ (weierstrassAn E) where
  map_one := weierstrassAn_one E
  map_mul_coprime := fun {m n} hcop ↦ weierstrassAn_mul_coprime E hcop
  map_prime_pow_succ_succ := fun {p} hp k ↦ by
    rw [weierstrassAn_prime E hp]
    exact weierstrassAn_prime_pow_succ_succ E hp k

/-- **Curve-Bound Modularity `c_n = a_n(E)` & `L(f, s) = L(E, s)` Identity
    (`hecke_eigenform_eq_weierstrassAn_and_LSeries`):**
    Any weight-2 Hecke sequence `c_mod` (`IsWeightTwoHeckeSeq E.Δ c_mod`) matching the curve's
    smooth-locus Frobenius traces `c_mod p = weierstrassAp E p` at all primes `p` satisfies
    `c_mod n = weierstrassAn E n` for ALL `n ≥ 1`, `LSeries c_mod = weierstrassLSeries E`, and
    `shiftedDirichletSum c_mod s = weierstrassLSeries E s` across `{ s : ℂ | 2 < s.re }`! -/
theorem hecke_eigenform_eq_weierstrassAn_and_LSeries
    (E : WeierstrassCurve ℤ) {c_mod : ℕ → ℤ}
    (hc : IsWeightTwoHeckeSeq E.Δ c_mod)
    (hprime : ∀ p : ℕ, p.Prime → c_mod p = weierstrassAp E p) :
    (∀ n : ℕ, 1 ≤ n → c_mod n = weierstrassAn E n) ∧
    LSeries (fun n ↦ (c_mod n : ℂ)) = weierstrassLSeries E ∧
    shiftedDirichletSum c_mod = shiftedDirichletSum (weierstrassAn E) ∧
    (∀ {s : ℂ}, 2 < s.re → shiftedDirichletSum c_mod s = weierstrassLSeries E s) := by
  have ha := weierstrassAn_isWeightTwoHeckeSeq E
  have hp' : ∀ p : ℕ, p.Prime → c_mod p = weierstrassAn E p := fun p hp ↦
    (hprime p hp).trans (weierstrassAn_prime E hp).symm
  have hall := hc.eq_of_prime_eq ha hp'
  obtain ⟨hL, hsh⟩ := LSeries_eq_of_hecke_euler_match hc ha hp'
  have hL_E : LSeries (fun n ↦ (c_mod n : ℂ)) = weierstrassLSeries E := hL
  refine ⟨hall, hL_E, hsh, fun {s} hs ↦ ?_⟩
  have hsum_E := (weierstrassLSeriesSummable_of_two_lt_re E hs).1
  rw [hsh, (shiftedDirichletSum_eq_LSeries_of_summable hsum_E).1]
  rfl

/-- **Identity-Theorem Uniqueness of Entire Analytic Continuations (`entire_L_continuation_unique_of_agree_after`):**
    If `L₁ L₂ : ℂ → ℂ` are complex-differentiable everywhere on `ℂ` and agree on the real ray
    `(σ₀, ∞) ⊂ ℝ`, then `L₁ = L₂` everywhere on `ℂ` (via `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`). -/
theorem entire_L_continuation_unique_of_agree_after
    {L₁ L₂ : ℂ → ℂ} {σ₀ : ℝ}
    (hL₁ : Differentiable ℂ L₁) (hL₂ : Differentiable ℂ L₂)
    (hagree : ∀ x : ℝ, σ₀ < x → L₁ x = L₂ x) :
    L₁ = L₂ := by
  have hA₁ : AnalyticOnNhd ℂ L₁ Set.univ := fun z _ ↦ hL₁.analyticAt z
  have hA₂ : AnalyticOnNhd ℂ L₂ Set.univ := fun z _ ↦ hL₂.analyticAt z
  let z₀ : ℂ := ((σ₀ + 1 : ℝ) : ℂ)
  let u : ℕ → ℂ := fun k ↦ ((σ₀ + 1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hu_lim : Tendsto u atTop (𝓝 z₀) := by
    have hreal : Tendsto (fun k : ℕ ↦ (σ₀ + 1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (σ₀ + 1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hreal
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hu_ne : ∀ k : ℕ, u k ≠ z₀ := fun k heq ↦ by
    have hr : σ₀ + 1 + 1 / ((k : ℝ) + 1) = σ₀ + 1 := Complex.ofReal_injective heq
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hu_nhds : Tendsto u atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall fun k ↦ hu_ne k)
  have hu_eq : ∀ k : ℕ, L₁ (u k) = L₂ (u k) := fun k ↦ by
    apply hagree
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, L₁ z = L₂ z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨k, hk⟩ := (hu_nhds.eventually hU).exists
    exact ⟨u k, hk, hu_eq k⟩
  have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hA₁ hA₂
    isPreconnected_univ (Set.mem_univ z₀) hfreq
  exact funext fun s ↦ heqOn (Set.mem_univ s)

/-- **Uniqueness of Analytic Continuation to `s = 1` & All Taylor Derivatives (`entire_L_continuation_unique_of_agree_after_three`):**
    Any two entire functions `L₁ L₂ : ℂ → ℂ` agreeing on `(3, ∞) ⊂ ℝ` are equal everywhere on `ℂ`,
    locking `L₁ 1 = L₂ 1`, `analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1`,
    `analyticOrderNatAt L₁ 1 = analyticOrderNatAt L₂ 1`, and `iteratedDeriv r L₁ 1 = iteratedDeriv r L₂ 1`
    for ALL `r : ℕ`. -/
theorem entire_L_continuation_unique_of_agree_after_three
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : Differentiable ℂ L₁) (hL₂ : Differentiable ℂ L₂)
    (hagree : ∀ x : ℝ, 3 < x → L₁ x = L₂ x) :
    L₁ = L₂ ∧
    (∀ s : ℂ, L₁ s = L₂ s) ∧
    L₁ 1 = L₂ 1 ∧
    analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
    analyticOrderNatAt L₁ 1 = analyticOrderNatAt L₂ 1 ∧
    (∀ r : ℕ, iteratedDeriv r L₁ 1 = iteratedDeriv r L₂ 1) := by
  have heq : L₁ = L₂ := entire_L_continuation_unique_of_agree_after hL₁ hL₂ hagree
  subst heq
  exact ⟨rfl, fun _ ↦ rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- **Non-Vanishing & Automatic Finite Vanishing Order at `s = 1` (`entire_L_continuation_nonzero_and_finite_order_at_one`):**
    Any entire analytic continuation `L` of a normalized Dirichlet series (`a 1 = 1`, `abscissaOfAbsConv ≤ 3`)
    satisfies `lim_{x → ∞} L(x) = 1`, hence `L ≠ 0`, `analyticOrderAt L 1 ≠ ⊤`,
    `analyticOrderAt L 1 = (analyticOrderNatAt L 1 : ℕ∞)`, and `iteratedDeriv (analyticOrderNatAt L 1) L 1 ≠ 0`! -/
theorem entire_L_continuation_nonzero_and_finite_order_at_one
    {a : ℕ → ℤ} {L : ℂ → ℂ}
    (ha1 : a 1 = 1)
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 3)
    (hL : Differentiable ℂ L)
    (hdir : ∀ x : ℝ, 3 < x → L x = LSeries (fun n ↦ (a n : ℂ)) x) :
    Tendsto (fun x : ℝ ↦ L x) atTop (𝓝 1) ∧
    L ≠ 0 ∧
    analyticOrderAt L 1 ≠ ⊤ ∧
    analyticOrderAt L 1 = (analyticOrderNatAt L 1 : ℕ∞) ∧
    (∀ k < analyticOrderNatAt L 1, iteratedDeriv k L 1 = 0) ∧
    iteratedDeriv (analyticOrderNatAt L 1) L 1 ≠ 0 := by
  have hlt_top : LSeries.abscissaOfAbsConv (fun n ↦ (a n : ℂ)) < ⊤ :=
    lt_of_le_of_lt habsc (EReal.coe_lt_top 3)
  have hlim_LSeries : Tendsto (fun x : ℝ ↦ LSeries (fun n ↦ (a n : ℂ)) x) atTop (𝓝 1) := by
    simpa [ha1] using LSeries.tendsto_atTop hlt_top
  have hev : (fun x : ℝ ↦ LSeries (fun n ↦ (a n : ℂ)) x) =ᶠ[atTop] (fun x : ℝ ↦ L x) := by
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    exact (hdir x hx).symm
  have hlim_L : Tendsto (fun x : ℝ ↦ L x) atTop (𝓝 1) := hlim_LSeries.congr' hev
  have hL_ne0 : L ≠ 0 := by
    intro h0
    have hlim0 : Tendsto (fun x : ℝ ↦ L x) atTop (𝓝 0) := by
      simp [h0]
    have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique hlim_L hlim0
    exact one_ne_zero h10
  have hL_an_all : ∀ z : ℂ, AnalyticAt ℂ L z := fun z ↦ hL.analyticAt z
  have hord_ne_top : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    exact hL_ne0 ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL_an_all).mp htop)
  have hcast : analyticOrderAt L 1 = (analyticOrderNatAt L 1 : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hord_ne_top).symm
  obtain ⟨hzeros, hlead_ne⟩ :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL_an_all 1)).mp hcast
  exact ⟨hlim_L, hL_ne0, hord_ne_top, hcast, hzeros, hlead_ne⟩

/-- **Schwarz Reflection & Lossless Real Taylor Derivatives at `s = 1` (`entire_L_schwarz_reflection_and_real_derivatives`):**
    Because `a n ∈ ℤ ⊂ ℝ`, any entire continuation `L` agreeing with `LSeries a` on `(3, ∞) ⊂ ℝ`
    satisfies `conj (L (conj s)) = L s` for ALL `s ∈ ℂ`, hence `(L x).im = 0` for all `x ∈ ℝ`
    and `(iteratedDeriv r L 1).im = 0` for ALL `r : ℕ`. -/
theorem entire_L_schwarz_reflection_and_real_derivatives
    {a : ℕ → ℤ} {L : ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (hdir : ∀ x : ℝ, 3 < x → L x = LSeries (fun n ↦ (a n : ℂ)) x) :
    (∀ s : ℂ, conj (L (conj s)) = L s) ∧
    (∀ x : ℝ, (L x).im = 0) ∧
    (∀ r : ℕ, (iteratedDeriv r L 1).im = 0 ∧ ((iteratedDeriv r L 1).re : ℂ) = iteratedDeriv r L 1) := by
  let Lc : ℂ → ℂ := conj ∘ L ∘ conj
  have hLc_diff : Differentiable ℂ Lc := fun z ↦
    differentiableAt_conj_conj_iff.mpr (hL (conj z))
  have hLc_agree : ∀ x : ℝ, 3 < x → Lc x = L x := by
    intro x hx
    change conj (L (conj (x : ℂ))) = L (x : ℂ)
    rw [conj_ofReal, hdir x hx]
    unfold LSeries
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      have hterm_real : ((a n : ℂ) / (n : ℂ) ^ (x : ℂ)) = (((a n : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← ofReal_cpow n.cast_nonneg x]
        push_cast
        rfl
      rw [hterm_real, conj_ofReal]
  have hLc_eq : Lc = L := entire_L_continuation_unique_of_agree_after hLc_diff hL hLc_agree
  have hrefl : ∀ s : ℂ, conj (L (conj s)) = L s := fun s ↦ congrFun hLc_eq s
  have him_real : ∀ x : ℝ, (L x).im = 0 := fun x ↦ by
    have h := hrefl (x : ℂ)
    rw [conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h
  have hiter_refl : ∀ r : ℕ, conj ∘ (iteratedDeriv r L) ∘ conj = iteratedDeriv r L := by
    intro r
    induction r with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact hLc_eq
    | succ r ih =>
      rw [iteratedDeriv_succ]
      calc conj ∘ deriv (iteratedDeriv r L) ∘ conj
          = deriv (conj ∘ iteratedDeriv r L ∘ conj) := deriv_conj_conj.symm
        _ = deriv (iteratedDeriv r L) := by rw [ih]
  refine ⟨hrefl, him_real, fun r ↦ ?_⟩
  have hr1 : conj (iteratedDeriv r L 1) = iteratedDeriv r L 1 := by
    have h := congrFun (hiter_refl r) 1
    simpa only [Function.comp_apply, map_one] using h
  exact ⟨Complex.conj_eq_iff_im.mp hr1, Complex.conj_eq_iff_re.mp hr1⟩

/-- Sighted Discrete-Integer Foil `entireSinFoil s := exp(2πi s) - 1`: entire and zero at EVERY
    natural number `n : ℕ` (including all `n > 3`), yet non-zero (`= -2` at `s = 1/2`, `deriv = 2πi ≠ 0`
    at `s = 1`), proving agreement merely at integers `n > 3` CANNOT substitute for `(3, ∞) ⊂ ℝ`! -/
noncomputable def entireSinFoil (s : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * s) - 1

theorem entireSinFoil_discrete_insufficient :
    Differentiable ℂ entireSinFoil ∧
    (∀ n : ℕ, entireSinFoil (n : ℂ) = 0) ∧
    (∀ n : ℕ, 3 < n → entireSinFoil (n : ℂ) = 0) ∧
    entireSinFoil (1 / 2 : ℂ) = -2 ∧
    entireSinFoil ≠ 0 ∧
    deriv entireSinFoil 1 = 2 * (Real.pi : ℂ) * Complex.I ∧
    deriv entireSinFoil 1 ≠ 0 := by
  have hdiff : Differentiable ℂ entireSinFoil := by
    unfold entireSinFoil
    fun_prop
  have hnat : ∀ n : ℕ, entireSinFoil (n : ℂ) = 0 := fun n ↦ by
    unfold entireSinFoil
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, sub_self]
  have hhalf : entireSinFoil (1 / 2 : ℂ) = -2 := by
    unfold entireSinFoil
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) * Complex.I := by
      ring
    rw [hexp, Complex.exp_pi_mul_I]
    norm_num
  have hne0 : entireSinFoil ≠ 0 := fun h0 ↦ by
    have h : entireSinFoil (1 / 2 : ℂ) = 0 := congrFun h0 (1 / 2 : ℂ)
    rw [hhalf] at h
    norm_num at h
  have hderiv : deriv entireSinFoil 1 = 2 * (Real.pi : ℂ) * Complex.I := by
    unfold entireSinFoil
    have hd : HasDerivAt (fun s : ℂ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * s) - 1)
        (Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * 1) * (2 * (Real.pi : ℂ) * Complex.I)) 1 := by
      simpa using (((hasDerivAt_id (1 : ℂ)).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).sub_const (1 : ℂ)
    rw [hd.deriv, mul_one]
    have h1 := Complex.exp_nat_mul_two_pi_mul_I 1
    simp only [Nat.cast_one, one_mul] at h1
    rw [h1, one_mul]
  have hderiv_ne : deriv entireSinFoil 1 ≠ 0 := by
    rw [hderiv]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  exact ⟨hdiff, hnat, fun n _ ↦ hnat n, hhalf, hne0, hderiv, hderiv_ne⟩

/-! ## Section 3. Functional Equation Parity of Vanishing Order at `s = 1` & Sighted Controls -/

/-- Local factorization `Λ =ᶠ[𝓝 1] fun s ↦ (s - 1)^r * g s` with `ContinuousAt g 1` and `g 1 ≠ 0`
    locks `analyticOrderAt Λ 1 = (r : ℕ∞)` and `analyticOrderNatAt Λ 1 = r` whenever `AnalyticAt ℂ Λ 1`. -/
theorem analyticOrderAt_eq_of_pow_mul_continuousAt
    {Λ g : ℂ → ℂ} {r : ℕ}
    (hΛ_an : AnalyticAt ℂ Λ 1)
    (h_loc : Λ =ᶠ[𝓝 (1 : ℂ)] fun s ↦ (s - 1) ^ r * g s)
    (hg_cont : ContinuousAt g 1)
    (hg_ne : g 1 ≠ 0) :
    analyticOrderAt Λ 1 = (r : ℕ∞) ∧ analyticOrderNatAt Λ 1 = r := by
  have hnot_top : analyticOrderAt Λ 1 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    have hg_ev_ne : ∀ᶠ s in 𝓝 (1 : ℂ), g s ≠ 0 := hg_cont.eventually_ne hg_ne
    have h_punc : ∀ᶠ s in 𝓝[≠] (1 : ℂ), False := by
      filter_upwards [self_mem_nhdsWithin,
        hzero.filter_mono nhdsWithin_le_nhds,
        h_loc.filter_mono nhdsWithin_le_nhds,
        hg_ev_ne.filter_mono nhdsWithin_le_nhds] with s hs_ne hΛ0 hloc_s hgs_ne
      rw [hΛ0] at hloc_s
      exact mul_ne_zero (pow_ne_zero r (sub_ne_zero.mpr hs_ne)) hgs_ne hloc_s.symm
    obtain ⟨s, hs⟩ := h_punc.exists
    exact hs
  obtain ⟨G, hG_an, hG_ne, hG_loc⟩ := hΛ_an.analyticOrderAt_ne_top.mp hnot_top
  set n : ℕ := analyticOrderNatAt Λ 1
  have hr_eq_n : r = n := by
    rcases lt_trichotomy r n with hlt | heq | hgt
    · exfalso
      have hd_pos : 0 < n - r := Nat.sub_pos_of_lt hlt
      have hev_eq : (fun s : ℂ ↦ g s) =ᶠ[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ (s - 1) ^ (n - r) * G s) := by
        filter_upwards [self_mem_nhdsWithin,
          h_loc.filter_mono nhdsWithin_le_nhds,
          hG_loc.filter_mono nhdsWithin_le_nhds] with s hs_ne h1 h2
        have hpow_ne : (s - 1) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hs_ne)
        apply mul_left_cancel₀ hpow_ne
        calc (s - 1) ^ r * g s = Λ s := h1.symm
          _ = (s - 1) ^ n * G s := by simpa [smul_eq_mul] using h2
          _ = (s - 1) ^ r * ((s - 1) ^ (n - r) * G s) := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
      have hlim1 : Tendsto g (𝓝[≠] (1 : ℂ)) (𝓝 (g 1)) := hg_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2_cont : ContinuousAt (fun s : ℂ ↦ (s - 1) ^ (n - r) * G s) 1 :=
        ((continuousAt_id.sub continuousAt_const).pow (n - r)).mul hG_an.continuousAt
      have hlim2 : Tendsto (fun s : ℂ ↦ (s - 1) ^ (n - r) * G s) (𝓝[≠] (1 : ℂ))
          (𝓝 (((1 : ℂ) - 1) ^ (n - r) * G 1)) :=
        hlim2_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hg0 : g 1 = ((1 : ℂ) - 1) ^ (n - r) * G 1 :=
        tendsto_nhds_unique hlim1 (hlim2.congr' hev_eq.symm)
      rw [sub_self, zero_pow hd_pos.ne', zero_mul] at hg0
      exact hg_ne hg0
    · exact heq
    · exfalso
      have hd_pos : 0 < r - n := Nat.sub_pos_of_lt hgt
      have hev_eq : (fun s : ℂ ↦ G s) =ᶠ[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ (s - 1) ^ (r - n) * g s) := by
        filter_upwards [self_mem_nhdsWithin,
          h_loc.filter_mono nhdsWithin_le_nhds,
          hG_loc.filter_mono nhdsWithin_le_nhds] with s hs_ne h1 h2
        have hpow_ne : (s - 1) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hs_ne)
        apply mul_left_cancel₀ hpow_ne
        calc (s - 1) ^ n * G s = Λ s := by simpa [smul_eq_mul] using h2.symm
          _ = (s - 1) ^ r * g s := h1
          _ = (s - 1) ^ n * ((s - 1) ^ (r - n) * g s) := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]
      have hlim1 : Tendsto G (𝓝[≠] (1 : ℂ)) (𝓝 (G 1)) := hG_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2_cont : ContinuousAt (fun s : ℂ ↦ (s - 1) ^ (r - n) * g s) 1 :=
        ((continuousAt_id.sub continuousAt_const).pow (r - n)).mul hg_cont
      have hlim2 : Tendsto (fun s : ℂ ↦ (s - 1) ^ (r - n) * g s) (𝓝[≠] (1 : ℂ))
          (𝓝 (((1 : ℂ) - 1) ^ (r - n) * g 1)) :=
        hlim2_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hG0 : G 1 = ((1 : ℂ) - 1) ^ (r - n) * g 1 :=
        tendsto_nhds_unique hlim1 (hlim2.congr' hev_eq.symm)
      rw [sub_self, zero_pow hd_pos.ne', zero_mul] at hG0
      exact hG_ne hG0
  refine ⟨?_, hr_eq_n.symm⟩
  rw [hr_eq_n]
  exact (Nat.cast_analyticOrderNatAt hnot_top).symm

/-- **Functional Equation Parity of Vanishing Order (`even_or_odd_order_of_functional_eq_at_one`):**
    Suppose `Λ : ℂ → ℂ` is analytic at `1`, satisfies `∀ s : ℂ, Λ (2 - s) = (w_E : ℂ) * Λ s` with
    `w_E ∈ ({1, -1} : Set ℤ)`, and `Λ =ᶠ[𝓝 1] fun s ↦ (s - 1) ^ r * g s` with `ContinuousAt g 1`
    and `g 1 ≠ 0`. Then:
    1. `analyticOrderAt Λ 1 = (r : ℕ∞)` and `analyticOrderNatAt Λ 1 = r`;
    2. `(-1 : ℂ) ^ r = (w_E : ℂ)` and `(r : ℤ) % 2 = (1 - w_E) / 2`;
    3. `w_E = -1 → Odd r ∧ 1 ≤ r ∧ Λ 1 = 0`;
    4. `w_E = 1 → Even r`;
    5. `w_E = 1 → Λ 1 = 0 → 2 ≤ r ∧ r ≠ 0 ∧ r ≠ 1 ∧ deriv Λ 1 = 0`! -/
theorem even_or_odd_order_of_functional_eq_at_one
    {Λ g : ℂ → ℂ} {w_E : ℤ} {r : ℕ}
    (hΛ_an : AnalyticAt ℂ Λ 1)
    (hfe : ∀ s : ℂ, Λ (2 - s) = (w_E : ℂ) * Λ s)
    (hw : w_E ∈ ({1, -1} : Set ℤ))
    (h_loc : Λ =ᶠ[𝓝 (1 : ℂ)] fun s ↦ (s - 1) ^ r * g s)
    (hg_cont : ContinuousAt g 1)
    (hg_ne : g 1 ≠ 0) :
    analyticOrderAt Λ 1 = (r : ℕ∞) ∧
    analyticOrderNatAt Λ 1 = r ∧
    (-1 : ℂ) ^ r = (w_E : ℂ) ∧
    (r : ℤ) % 2 = (1 - w_E) / 2 ∧
    (w_E = -1 → Odd r ∧ 1 ≤ r ∧ Λ 1 = 0) ∧
    (w_E = 1 → Even r) ∧
    (w_E = 1 → Λ 1 = 0 → 2 ≤ r ∧ r ≠ 0 ∧ r ≠ 1 ∧ deriv Λ 1 = 0) := by
  obtain ⟨hord_cast, hord_nat⟩ := analyticOrderAt_eq_of_pow_mul_continuousAt hΛ_an h_loc hg_cont hg_ne
  let ε : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  let s_plus : ℕ → ℂ := fun k ↦ 1 + ε k
  let s_minus : ℕ → ℂ := fun k ↦ 1 - ε k
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [ofReal_zero] using h0
  have hs_plus_lim : Tendsto s_plus atTop (𝓝 (1 : ℂ)) := by
    simpa [s_plus] using tendsto_const_nhds.add hε_lim
  have hs_minus_lim : Tendsto s_minus atTop (𝓝 (1 : ℂ)) := by
    simpa [s_minus] using tendsto_const_nhds.sub hε_lim
  have hε_ne : ∀ k : ℕ, ε k ≠ 0 := fun k ↦ by
    dsimp [ε]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact_mod_cast hpos.ne'
  have hev_plus : ∀ᶠ k in atTop, Λ (s_plus k) = (ε k) ^ r * g (s_plus k) := by
    filter_upwards [hs_plus_lim.eventually h_loc] with k hk
    simpa [s_plus] using hk
  have hev_minus : ∀ᶠ k in atTop, Λ (s_minus k) = (-1 : ℂ) ^ r * (ε k) ^ r * g (s_minus k) := by
    filter_upwards [hs_minus_lim.eventually h_loc] with k hk
    have hsub : s_minus k - 1 = -ε k := by dsimp [s_minus]; ring
    rw [hk, hsub]
    have hneg_pow : (-ε k) ^ r = (-1 : ℂ) ^ r * (ε k) ^ r := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg_pow]
  have hev_cancel : ∀ᶠ k in atTop, (-1 : ℂ) ^ r * g (s_minus k) = (w_E : ℂ) * g (s_plus k) := by
    filter_upwards [hev_plus, hev_minus] with k hp hm
    have h2 : (2 : ℂ) - s_plus k = s_minus k := by dsimp [s_plus, s_minus]; ring
    have hfe_k := hfe (s_plus k)
    rw [h2, hm, hp] at hfe_k
    have hpow_ne : (ε k) ^ r ≠ 0 := pow_ne_zero r (hε_ne k)
    apply mul_left_cancel₀ hpow_ne
    linear_combination hfe_k
  have hlim_lhs : Tendsto (fun k : ℕ ↦ (-1 : ℂ) ^ r * g (s_minus k)) atTop (𝓝 ((-1 : ℂ) ^ r * g 1)) :=
    tendsto_const_nhds.mul (hg_cont.tendsto.comp hs_minus_lim)
  have hlim_rhs : Tendsto (fun k : ℕ ↦ (w_E : ℂ) * g (s_plus k)) atTop (𝓝 ((w_E : ℂ) * g 1)) :=
    tendsto_const_nhds.mul (hg_cont.tendsto.comp hs_plus_lim)
  have hlim_eq : (-1 : ℂ) ^ r * g 1 = (w_E : ℂ) * g 1 :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hev_cancel.mono fun _ hk ↦ hk.symm))
  have hsign : (-1 : ℂ) ^ r = (w_E : ℂ) := mul_right_cancel₀ hg_ne hlim_eq
  have hodd_branch : w_E = -1 → Odd r ∧ 1 ≤ r ∧ Λ 1 = 0 := by
    intro hw_neg
    have hpow_neg : (-1 : ℂ) ^ r = -1 := by simpa [hw_neg] using hsign
    have hodd : Odd r := by
      rw [← Nat.not_even_iff_odd]
      intro heven
      rw [heven.neg_one_pow] at hpow_neg
      norm_num at hpow_neg
    have hr_pos : 1 ≤ r := by
      rcases hodd with ⟨m, rfl⟩
      omega
    have hΛ1 : Λ 1 = 0 := by
      have hself : Λ 1 = ((1 : ℂ) - 1) ^ r * g 1 := h_loc.self_of_nhds
      rw [hself, sub_self, zero_pow (by omega), zero_mul]
    exact ⟨hodd, hr_pos, hΛ1⟩
  have heven_branch : w_E = 1 → Even r := by
    intro hw_pos
    have hpow_pos : (-1 : ℂ) ^ r = 1 := by simpa [hw_pos] using hsign
    rw [← Nat.not_odd_iff_even]
    intro hodd
    rw [hodd.neg_one_pow] at hpow_pos
    norm_num at hpow_pos
  have hmod2 : (r : ℤ) % 2 = (1 - w_E) / 2 := by
    rcases Set.mem_insert_iff.mp hw with hw1 | hwm1
    · obtain ⟨m, hm⟩ := heven_branch hw1
      rw [hw1, hm]
      omega
    · have hwm1' := Set.mem_singleton_iff.mp hwm1
      obtain ⟨⟨m, hm⟩, _, _⟩ := hodd_branch hwm1'
      rw [hwm1', hm]
      omega
  have hr2_branch : w_E = 1 → Λ 1 = 0 → 2 ≤ r ∧ r ≠ 0 ∧ r ≠ 1 ∧ deriv Λ 1 = 0 := by
    intro hw1 hΛ1
    obtain ⟨m, hm⟩ := heven_branch hw1
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      have hself : Λ 1 = ((1 : ℂ) - 1) ^ r * g 1 := h_loc.self_of_nhds
      rw [hr0, pow_zero, one_mul, hΛ1] at hself
      exact hg_ne hself.symm
    have hr_ge2 : 2 ≤ r := by omega
    obtain ⟨hzeros, _⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hΛ_an).mp hord_cast
    have hd1 : deriv Λ 1 = 0 := by
      simpa [iteratedDeriv_one] using hzeros 1 (by omega)
    exact ⟨hr_ge2, hr_ne0, by omega, hd1⟩
  exact ⟨hord_cast, hord_nat, hsign, hmod2, hodd_branch, heven_branch, hr2_branch⟩

/-- **Intrinsic `analyticOrderNatAt` Functional Equation Parity (`analyticOrderNatAt_parity_of_functional_eq`):**
    Requires ONLY `AnalyticAt ℂ Λ 1`, `¬ ∀ᶠ s in 𝓝 1, Λ s = 0`, and `Λ(2 - s) = w_E * Λ(s)` (`w_E ∈ {1, -1}`),
    extracting the local `(s - 1)^r * g(s)` factorization automatically via `AnalyticAt.analyticOrderAt_ne_top`. -/
theorem analyticOrderNatAt_parity_of_functional_eq
    {Λ : ℂ → ℂ} {w_E : ℤ}
    (hΛ_an : AnalyticAt ℂ Λ 1)
    (hΛ_nz : ¬ ∀ᶠ s in 𝓝 (1 : ℂ), Λ s = 0)
    (hfe : ∀ s : ℂ, Λ (2 - s) = (w_E : ℂ) * Λ s)
    (hw : w_E ∈ ({1, -1} : Set ℤ)) :
    let r := analyticOrderNatAt Λ 1
    analyticOrderAt Λ 1 = (r : ℕ∞) ∧
    (r : ℤ) % 2 = (1 - w_E) / 2 ∧
    (w_E = -1 → Odd r ∧ 1 ≤ r ∧ Λ 1 = 0) ∧
    (w_E = 1 → Even r) ∧
    (w_E = 1 → Λ 1 = 0 → 2 ≤ r ∧ r ≠ 0 ∧ r ≠ 1 ∧ deriv Λ 1 = 0) := by
  have hnot_top : analyticOrderAt Λ 1 ≠ ⊤ := mt analyticOrderAt_eq_top.mp hΛ_nz
  obtain ⟨g, hg_an, hg_ne, hg_loc⟩ := hΛ_an.analyticOrderAt_ne_top.mp hnot_top
  have hg_loc' : Λ =ᶠ[𝓝 (1 : ℂ)] fun s ↦ (s - 1) ^ analyticOrderNatAt Λ 1 * g s := by
    simpa [smul_eq_mul] using hg_loc
  obtain ⟨hcast, _, _, hmod2, hodd, heven, hr2⟩ :=
    even_or_odd_order_of_functional_eq_at_one hΛ_an hfe hw hg_loc' hg_an.continuousAt hg_ne
  exact ⟨hcast, hmod2, hodd, heven, hr2⟩

/-- **Impossibility of Analytic Rank `1` under `w_E = +1` and Central Vanishing (`no_rank_one_of_root_plus_one_and_vanishing_at_one`):**
    No analytic function `Λ` at `1` (not locally zero) satisfying `Λ(2 - s) = +Λ(s)` and `Λ(1) = 0`
    can have `analyticOrderNatAt Λ 1 = 1`! -/
theorem no_rank_one_of_root_plus_one_and_vanishing_at_one :
    ¬ ∃ Λ : ℂ → ℂ, AnalyticAt ℂ Λ 1 ∧ (¬ ∀ᶠ s in 𝓝 (1 : ℂ), Λ s = 0) ∧
      (∀ s : ℂ, Λ (2 - s) = (1 : ℂ) * Λ s) ∧ Λ 1 = 0 ∧ analyticOrderNatAt Λ 1 = 1 := by
  rintro ⟨Λ, hΛ_an, hΛ_nz, hfe, hΛ1, hr1⟩
  have hfeZ : ∀ s : ℂ, Λ (2 - s) = ((1 : ℤ) : ℂ) * Λ s := by simpa using hfe
  have hp := analyticOrderNatAt_parity_of_functional_eq hΛ_an hΛ_nz hfeZ (Set.mem_insert 1 _)
  exact (hp.2.2.2.2 rfl hΛ1).2.2.1 hr1

/-- Concrete even-order (`r = 2`, `w_E = +1`) witness `evenFuncEqWitness s := (s - 1)^2 * exp((s - 1)^2)`,
    odd-order (`r = 1`, `w_E = -1`) witness `oddFuncEqWitness s := (s - 1) * exp((s - 1)^2)`,
    and degenerate cofactor `degCofactor s := (s - 1) * exp((s - 1)^2)` (`degCofactor 1 = 0`, showing
    dropping `g 1 ≠ 0` lets `evenFuncEqWitness = (s - 1)^1 * degCofactor` with odd `r_forged = 1`!). -/
noncomputable def evenFuncEqWitness (s : ℂ) : ℂ :=
  (s - 1) ^ 2 * Complex.exp ((s - 1) ^ 2)

noncomputable def oddFuncEqWitness (s : ℂ) : ℂ :=
  (s - 1) * Complex.exp ((s - 1) ^ 2)

noncomputable def degCofactor (s : ℂ) : ℂ :=
  (s - 1) * Complex.exp ((s - 1) ^ 2)

theorem functional_eq_concrete_witnesses_and_deg_cofactor_foil :
    Differentiable ℂ evenFuncEqWitness ∧
    (∀ s : ℂ, evenFuncEqWitness (2 - s) = (1 : ℂ) * evenFuncEqWitness s) ∧
    evenFuncEqWitness 1 = 0 ∧
    analyticOrderAt evenFuncEqWitness 1 = 2 ∧
    analyticOrderNatAt evenFuncEqWitness 1 = 2 ∧
    Differentiable ℂ oddFuncEqWitness ∧
    (∀ s : ℂ, oddFuncEqWitness (2 - s) = (-1 : ℂ) * oddFuncEqWitness s) ∧
    analyticOrderAt oddFuncEqWitness 1 = 1 ∧
    analyticOrderNatAt oddFuncEqWitness 1 = 1 ∧
    (∀ s : ℂ, evenFuncEqWitness s = (s - 1) ^ 1 * degCofactor s) ∧
    ContinuousAt degCofactor 1 ∧
    degCofactor 1 = 0 ∧
    ¬ Even 1 := by
  have he_diff : Differentiable ℂ evenFuncEqWitness := by unfold evenFuncEqWitness; fun_prop
  have ho_diff : Differentiable ℂ oddFuncEqWitness := by unfold oddFuncEqWitness; fun_prop
  have hg_cont : ContinuousAt (fun s : ℂ ↦ Complex.exp ((s - 1) ^ 2)) 1 := by fun_prop
  have hg_ne : Complex.exp (((1 : ℂ) - 1) ^ 2) ≠ 0 := Complex.exp_ne_zero _
  have he_fe : ∀ s : ℂ, evenFuncEqWitness (2 - s) = (1 : ℂ) * evenFuncEqWitness s := fun s ↦ by
    unfold evenFuncEqWitness
    have hsq : ((2 : ℂ) - s - 1) ^ 2 = (s - 1) ^ 2 := by ring
    rw [hsq, one_mul]
  have ho_fe : ∀ s : ℂ, oddFuncEqWitness (2 - s) = (-1 : ℂ) * oddFuncEqWitness s := fun s ↦ by
    unfold oddFuncEqWitness
    have hsq : ((2 : ℂ) - s - 1) ^ 2 = (s - 1) ^ 2 := by ring
    have hlin : (2 : ℂ) - s - 1 = -(s - 1) := by ring
    rw [hsq, hlin]
    ring
  have he_ord := analyticOrderAt_eq_of_pow_mul_continuousAt (r := 2) (he_diff.analyticAt 1)
    (Eventually.of_forall fun s ↦ rfl) hg_cont hg_ne
  have ho_ord := analyticOrderAt_eq_of_pow_mul_continuousAt (r := 1) (ho_diff.analyticAt 1)
    (Eventually.of_forall fun s ↦ by unfold oddFuncEqWitness; simp) hg_cont hg_ne
  have hdeg_cont : ContinuousAt degCofactor 1 := by unfold degCofactor; fun_prop
  refine ⟨he_diff, he_fe, by simp [evenFuncEqWitness], he_ord.1, he_ord.2,
    ho_diff, ho_fe, ho_ord.1, ho_ord.2,
    fun s ↦ by unfold evenFuncEqWitness degCofactor; ring,
    hdeg_cont, by simp [degCofactor], by decide⟩

/-! ## Section 4. Welding Atkin–Lehner Mellin Split, `WilesModularityBridgeWitness`, & `WilesAnalyticBoundBSD` -/

/-- **Atkin–Lehner Mellin Vanishing-Order Parity (`completedLMellinAtkinLehner_order_parity`):**
    Welds `ClayMillenniumSpecBSD.completedLMellinAtkinLehner I_upper ε_AL` (`w_E = -ε_AL`) to
    `analyticOrderNatAt_parity_of_functional_eq`:
    - When `ε_AL = +1` (root number `w_E = -1`), `Odd r_an ∧ 1 ≤ r_an ∧ Λ(1) = 0`;
    - When `ε_AL = -1` (root number `w_E = +1`), `Even r_an`, and if `I_upper 1 = 0` (`Λ(1) = 0`),
      `2 ≤ r_an ∧ r_an ≠ 1 ∧ deriv Λ 1 = 0`! -/
theorem completedLMellinAtkinLehner_order_parity
    {I_upper : ℂ → ℂ} {ε_AL : ℤ}
    (hI_diff : Differentiable ℂ I_upper)
    (hε : ε_AL ∈ ({1, -1} : Set ℤ))
    (h_not_zero : completedLMellinAtkinLehner I_upper ε_AL ≠ 0) :
    let Λ := completedLMellinAtkinLehner I_upper ε_AL
    let r_an := analyticOrderNatAt Λ 1
    Differentiable ℂ Λ ∧
    analyticOrderAt Λ 1 = (r_an : ℕ∞) ∧
    (r_an : ℤ) % 2 = (1 + ε_AL) / 2 ∧
    (ε_AL = 1 → Odd r_an ∧ 1 ≤ r_an ∧ Λ 1 = 0) ∧
    (ε_AL = -1 → Even r_an) ∧
    (ε_AL = -1 → I_upper 1 = 0 → 2 ≤ r_an ∧ r_an ≠ 0 ∧ r_an ≠ 1 ∧ deriv Λ 1 = 0) := by
  let Λ := completedLMellinAtkinLehner I_upper ε_AL
  have hΛ_diff : Differentiable ℂ Λ := by
    intro s
    unfold Λ completedLMellinAtkinLehner
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ I_upper (2 - z)) s :=
      (hI_diff (2 - s)).comp s (differentiableAt_const (2 : ℂ) |>.sub differentiableAt_id)
    exact (hI_diff s).sub ((differentiableAt_const _).mul h2)
  have hε_sq : ε_AL ^ 2 = 1 := by
    rcases Set.mem_insert_iff.mp hε with rfl | hm1
    · norm_num
    · rw [Set.mem_singleton_iff.mp hm1]; norm_num
  have hal := atkin_lehner_functional_equation_and_parity_zero I_upper hε_sq
  have hw_mem : (-ε_AL) ∈ ({1, -1} : Set ℤ) := by
    rcases Set.mem_insert_iff.mp hε with rfl | hm1
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton (-1))
    · rw [Set.mem_singleton_iff.mp hm1]
      simp
  have hfe : ∀ s : ℂ, Λ (2 - s) = ((-ε_AL : ℤ) : ℂ) * Λ s := by
    intro s
    simpa [Int.cast_neg] using hal.1 s
  have hΛ_nz : ¬ ∀ᶠ s in 𝓝 (1 : ℂ), Λ s = 0 := by
    intro hloc0
    have htop : analyticOrderAt Λ 1 = ⊤ := analyticOrderAt_eq_top.mpr hloc0
    exact h_not_zero ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1
      (fun z ↦ hΛ_diff.analyticAt z)).mp htop)
  obtain ⟨hcast, hmod2, hodd, heven, hr2⟩ :=
    analyticOrderNatAt_parity_of_functional_eq (hΛ_diff.analyticAt 1) hΛ_nz hfe hw_mem
  have hmod2' : (analyticOrderNatAt Λ 1 : ℤ) % 2 = (1 + ε_AL) / 2 := by
    simpa [sub_neg_eq_add] using hmod2
  refine ⟨hΛ_diff, hcast, hmod2', ?_, ?_, ?_⟩
  · intro h1
    exact hodd (by omega)
  · intro hm1
    exact heven (by omega)
  · intro hm1 hI1
    have hΛ1 : Λ 1 = 0 := by
      dsimp [Λ]
      rw [hm1, hal.2.2, hI1, mul_zero]
    exact hr2 (by omega) hΛ1

/-- **Wiles Modularity `L(f, s) = L(E, s)` Bridge Witness (`WilesModularityBridgeWitness M a_E`):**
    Captures Wiles's modularity bridge from a weight-2 Hecke eigenform Fourier sequence `c_mod : ℕ → ℤ`
    matching `a_E` at primes, its entire Mellin continuation `L_mod : ℂ → ℂ`, non-vanishing archimedean/conductor
    factor `gammaFactor` at `s = 1`, and root-number functional equation `gammaFactor(2-s) L_mod(2-s) = w_root gammaFactor(s) L_mod(s)`. -/
structure WilesModularityBridgeWitness (M : GlobalMinimalWeierstrassModel) (a_E : ℕ → ℤ) where
  c_mod : ℕ → ℤ
  h_hecke : IsWeightTwoHeckeSeq M.E.Δ c_mod
  h_ap_eq : ∀ p : ℕ, p.Prime → c_mod p = a_E p
  L_mod : ℂ → ℂ
  h_entire : Differentiable ℂ L_mod
  h_dirichlet_gt_three : ∀ x : ℝ, 3 < x → L_mod x = LSeries (fun n ↦ (c_mod n : ℂ)) x
  gammaFactor : ℂ → ℂ
  h_gamma_an : AnalyticAt ℂ gammaFactor 1
  h_gamma_one_ne : gammaFactor 1 ≠ 0
  w_root : ℤ
  h_root_pm : w_root ∈ ({1, -1} : Set ℤ)
  h_func_eq : ∀ s : ℂ,
    gammaFactor (2 - s) * L_mod (2 - s) = (w_root : ℂ) * (gammaFactor s * L_mod s)

/-- Intrinsic modular analytic rank `ord_{s=1} L_mod ∈ ℕ`. -/
noncomputable def WilesModularityBridgeWitness.analyticRank
    {M : GlobalMinimalWeierstrassModel} {a_E : ℕ → ℤ}
    (W : WilesModularityBridgeWitness M a_E) : ℕ :=
  analyticOrderNatAt W.L_mod 1

/-- Intrinsic real leading Taylor coefficient `L^{(r)}(E, 1) / r! ∈ ℝ` at `s = 1`. -/
noncomputable def WilesModularityBridgeWitness.leadingTaylorCoeff
    {M : GlobalMinimalWeierstrassModel} {a_E : ℕ → ℤ}
    (W : WilesModularityBridgeWitness M a_E) : ℝ :=
  (iteratedDeriv W.analyticRank W.L_mod 1).re / (W.analyticRank.factorial : ℝ)

/-- **Master Theorem of `WilesModularityBridgeWitness` (`WilesModularityBridgeWitness.master_properties`):**
    Given `IsWeightTwoHeckeSeq M.E.Δ a_E` and elementary trace bound `∀ p, p.Prime → (a_E p).natAbs ≤ p + 1`:
    1. `W.c_mod n = a_E n` for ALL `n ≥ 1`, and `W.L_mod x = LSeries a_E x` on `(3, ∞)`;
    2. For ANY second witness `W'`, `W.L_mod = W'.L_mod`, `W.analyticRank = W'.analyticRank`, and
       `W.leadingTaylorCoeff = W'.leadingTaylorCoeff` (uniqueness of analytic continuation!);
    3. `W.L_mod ≠ 0`, `analyticOrderAt W.L_mod 1 = (W.analyticRank : ℕ∞)`, `(W.L_mod x).im = 0` on `ℝ`,
       and `W.leadingTaylorCoeff ≠ 0` with lossless lift `(W.leadingTaylorCoeff : ℂ) * r! = iteratedDeriv r W.L_mod 1`;
    4. Root-number parity: `(W.analyticRank : ℤ) % 2 = (1 - W.w_root) / 2`,
       `W.w_root = -1 → Odd W.analyticRank ∧ 1 ≤ W.analyticRank ∧ W.L_mod 1 = 0`,
       `W.w_root = 1 → Even W.analyticRank`, and
       `W.w_root = 1 → W.L_mod 1 = 0 → 2 ≤ W.analyticRank ∧ W.analyticRank ≠ 1 ∧ deriv W.L_mod 1 = 0`! -/
theorem WilesModularityBridgeWitness.master_properties
    {M : GlobalMinimalWeierstrassModel} {a_E : ℕ → ℤ}
    (ha_E : IsWeightTwoHeckeSeq M.E.Δ a_E)
    (ha_bdd : ∀ p : ℕ, p.Prime → (a_E p).natAbs ≤ p + 1)
    (W : WilesModularityBridgeWitness M a_E) :
    (∀ n : ℕ, 1 ≤ n → W.c_mod n = a_E n) ∧
    (∀ x : ℝ, 3 < x → W.L_mod x = LSeries (fun n ↦ (a_E n : ℂ)) x) ∧
    (∀ W' : WilesModularityBridgeWitness M a_E,
      W.L_mod = W'.L_mod ∧ W.analyticRank = W'.analyticRank ∧
      W.leadingTaylorCoeff = W'.leadingTaylorCoeff) ∧
    W.L_mod ≠ 0 ∧
    analyticOrderAt W.L_mod 1 = (W.analyticRank : ℕ∞) ∧
    W.leadingTaylorCoeff ≠ 0 ∧
    ((W.leadingTaylorCoeff : ℂ) * (W.analyticRank.factorial : ℂ) =
      iteratedDeriv W.analyticRank W.L_mod 1) ∧
    (W.analyticRank : ℤ) % 2 = (1 - W.w_root) / 2 ∧
    (W.w_root = -1 → Odd W.analyticRank ∧ 1 ≤ W.analyticRank ∧ W.L_mod 1 = 0) ∧
    (W.w_root = 1 → Even W.analyticRank) ∧
    (W.w_root = 1 → W.L_mod 1 = 0 →
      2 ≤ W.analyticRank ∧ W.analyticRank ≠ 0 ∧ W.analyticRank ≠ 1 ∧ deriv W.L_mod 1 = 0) := by
  have hcoeff : ∀ n : ℕ, 1 ≤ n → W.c_mod n = a_E n :=
    W.h_hecke.eq_of_prime_eq ha_E W.h_ap_eq
  have hL_eq : LSeries (fun n ↦ (W.c_mod n : ℂ)) = LSeries (fun n ↦ (a_E n : ℂ)) :=
    (LSeries_eq_of_hecke_euler_match W.h_hecke ha_E W.h_ap_eq).1
  have hdir_aE : ∀ x : ℝ, 3 < x → W.L_mod x = LSeries (fun n ↦ (a_E n : ℂ)) x := fun x hx ↦ by
    rw [W.h_dirichlet_gt_three x hx, hL_eq]
  have huniq : ∀ W' : WilesModularityBridgeWitness M a_E,
      W.L_mod = W'.L_mod ∧ W.analyticRank = W'.analyticRank ∧
      W.leadingTaylorCoeff = W'.leadingTaylorCoeff := fun W' ↦ by
    have hL'_eq : LSeries (fun n ↦ (W'.c_mod n : ℂ)) = LSeries (fun n ↦ (a_E n : ℂ)) :=
      (LSeries_eq_of_hecke_euler_match W'.h_hecke ha_E W'.h_ap_eq).1
    have hagree : ∀ x : ℝ, 3 < x → W.L_mod x = W'.L_mod x := fun x hx ↦ by
      rw [hdir_aE x hx, W'.h_dirichlet_gt_three x hx, hL'_eq]
    have heq := entire_L_continuation_unique_of_agree_after W.h_entire W'.h_entire hagree
    refine ⟨heq, ?_, ?_⟩
    · unfold WilesModularityBridgeWitness.analyticRank
      rw [heq]
    · unfold WilesModularityBridgeWitness.leadingTaylorCoeff WilesModularityBridgeWitness.analyticRank
      rw [heq]
  have hquad_c : ∀ n : ℕ, 1 ≤ n → |(W.c_mod n : ℝ)| ≤ 1 * (n : ℝ) ^ 2 := by
    have hq_a := heckeSeq_quadratic_bound_of_prime_trace_bound ha_E ha_bdd
    intro n hn
    rw [hcoeff n hn, one_mul, abs_intCast_real]
    have h1 : ((a_E n).natAbs : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hq_a n hn
    simpa using h1
  have habsc : LSeries.abscissaOfAbsConv (fun n ↦ (W.c_mod n : ℂ)) ≤ 3 :=
    (dirichlet_shifted_abs_summable_of_quadratic_bound hquad_c).1
  obtain ⟨_, hL_ne0, hord_ne_top, hord_cast, hzeros_L, hlead_ne_C⟩ :=
    entire_L_continuation_nonzero_and_finite_order_at_one W.h_hecke.map_one habsc
      W.h_entire W.h_dirichlet_gt_three
  obtain ⟨_, _, hreal_iter⟩ :=
    entire_L_schwarz_reflection_and_real_derivatives W.h_entire W.h_dirichlet_gt_three
  have hre_lift : ((iteratedDeriv W.analyticRank W.L_mod 1).re : ℂ) =
      iteratedDeriv W.analyticRank W.L_mod 1 :=
    (hreal_iter W.analyticRank).2
  have hfac_ne_R : (W.analyticRank.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero W.analyticRank
  have hfac_ne_C : (W.analyticRank.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero W.analyticRank
  have hlead_ne_R : W.leadingTaylorCoeff ≠ 0 := by
    unfold WilesModularityBridgeWitness.leadingTaylorCoeff
    refine div_ne_zero ?_ hfac_ne_R
    intro hre0
    apply hlead_ne_C
    change iteratedDeriv W.analyticRank W.L_mod 1 = 0
    rw [← hre_lift, hre0, ofReal_zero]
  have hlead_mul : (W.leadingTaylorCoeff : ℂ) * (W.analyticRank.factorial : ℂ) =
      iteratedDeriv W.analyticRank W.L_mod 1 := by
    unfold WilesModularityBridgeWitness.leadingTaylorCoeff
    push_cast
    rw [div_mul_cancel₀ _ hfac_ne_C, hre_lift]
  let Λ : ℂ → ℂ := fun s ↦ W.gammaFactor s * W.L_mod s
  have hΛ_an : AnalyticAt ℂ Λ 1 := W.h_gamma_an.mul (W.h_entire.analyticAt 1)
  have hord_gamma : analyticOrderAt W.gammaFactor 1 = 0 :=
    W.h_gamma_an.analyticOrderAt_eq_zero.mpr W.h_gamma_one_ne
  have hord_Λ_eq_L : analyticOrderAt Λ 1 = analyticOrderAt W.L_mod 1 := by
    change analyticOrderAt (W.gammaFactor * W.L_mod) 1 = analyticOrderAt W.L_mod 1
    rw [analyticOrderAt_mul W.h_gamma_an (W.h_entire.analyticAt 1), hord_gamma, zero_add]
  have hnat_Λ_eq_L : analyticOrderNatAt Λ 1 = W.analyticRank := by
    unfold WilesModularityBridgeWitness.analyticRank analyticOrderNatAt
    rw [hord_Λ_eq_L]
  have hΛ_nz : ¬ ∀ᶠ s in 𝓝 (1 : ℂ), Λ s = 0 := by
    intro h0
    have htop : analyticOrderAt Λ 1 = ⊤ := analyticOrderAt_eq_top.mpr h0
    rw [hord_Λ_eq_L] at htop
    exact hord_ne_top htop
  obtain ⟨_, hmod2, hodd, heven, hr2⟩ :=
    analyticOrderNatAt_parity_of_functional_eq hΛ_an hΛ_nz W.h_func_eq W.h_root_pm
  rw [hnat_Λ_eq_L] at hmod2 hodd heven hr2
  refine ⟨hcoeff, hdir_aE, huniq, hL_ne0, hord_cast, hlead_ne_R, hlead_mul, hmod2, ?_, heven, ?_⟩
  · intro hwm1
    obtain ⟨ho, hr1, hΛ1⟩ := hodd hwm1
    have hL1 : W.L_mod 1 = 0 := (mul_eq_zero.mp hΛ1).resolve_left W.h_gamma_one_ne
    exact ⟨ho, hr1, hL1⟩
  · intro hw1 hL1
    have hΛ1 : Λ 1 = 0 := by dsimp [Λ]; rw [hL1, mul_zero]
    obtain ⟨hge2, hne0, hne1, _⟩ := hr2 hw1 hΛ1
    have h1_lt : 1 < analyticOrderNatAt W.L_mod 1 := by
      change 1 < W.analyticRank
      omega
    have hdL1 : deriv W.L_mod 1 = 0 := by
      simpa [iteratedDeriv_one] using hzeros_L 1 h1_lt
    exact ⟨hge2, hne0, hne1, hdL1⟩

/-- **Wiles Modular-Bound Clay BSD Package (`WilesModularBoundBSD M a_E`):**
    Transfers modular `analyticOrderNatAt W.L_mod 1` and `W.leadingTaylorCoeff` from
    `W : WilesModularityBridgeWitness M a_E` directly into `CurveBoundBSDPackage M`, using the
    zero-hypothesis short-model canonical height from `WeierstrassHeightParallelogram`! -/
structure WilesModularBoundBSD (M : GlobalMinimalWeierstrassModel) (a_E : ℕ → ℤ) where
  modBridge : WilesModularityBridgeWitness M a_E
  omega_period : ℝ
  h_omega : 0 < omega_period
  tamagawa_prod : ℕ
  h_tam : 0 < tamagawa_prod
  mw_rank : ℕ
  basis : Fin mw_rank → (M.E.baseChange ℚ).toAffine.Point
  h_indep : LinearIndependent ℤ basis
  h_exhausts_mod_tors : ∀ P : (M.E.baseChange ℚ).toAffine.Point,
    ∃ T ∈ torsionSubgroup M.E, ∃ c : Fin mw_rank → ℤ, P = T + ∑ i, c i • basis i
  h_tors_finite : Finite (torsionSubgroup M.E)
  Sha : Type
  [instAddCommGroupSha : AddCommGroup Sha]
  I_sha : AddSubgroup Sha
  h_cassels_tate : Nat.card (Sha ⧸ I_sha) = Nat.card I_sha

attribute [instance] WilesModularBoundBSD.instAddCommGroupSha

/-- Bounded mutual difference `|weierstrassShortModelHeight E P - weierstrassNaiveHeight E P| ≤ C_ht`
    across all rational points `P ∈ E(ℚ)`, proved directly from `X = 36 x + 3 b₂` and `x = (X - 3 b₂) / 36`. -/
theorem weierstrassShortModelHeight_sub_naiveHeight_bounded (E : WeierstrassCurve ℤ) :
    ∃ C_ht : ℝ, 0 ≤ C_ht ∧
      ∀ P : (E.baseChange ℚ).toAffine.Point,
        |weierstrassShortModelHeight E P - weierstrassNaiveHeight E P| ≤ C_ht := by
  let K : ℕ := 36 + 3 * E.b₂.natAbs
  have hK_ge1 : 1 ≤ K := by dsimp [K]; omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hC_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK_ge1)
  refine ⟨Real.log (K : ℝ), hC_nn, fun P ↦ ?_⟩
  cases P with
  | zero =>
    change |weierstrassShortModelHeight E 0 - weierstrassNaiveHeight E 0| ≤ Real.log (K : ℝ)
    unfold weierstrassShortModelHeight
    rw [toShortPointEquiv_zero, shortNaiveHeight_zero, weierstrassNaiveHeight_zero,
      sub_self, abs_zero]
    exact hC_nn
  | some x y h =>
    unfold weierstrassShortModelHeight
    rw [toShortPointEquiv_some, shortNaiveHeight_some, weierstrassNaiveHeight_some]
    set X : ℚ := toShortX E x
    have hx_pos : (0 : ℝ) < (Aperanton.NeronTateBilinearRegulator.ratMultHeight x : ℝ) := by
      exact_mod_cast Aperanton.NeronTateBilinearRegulator.one_le_ratMultHeight x
    have hX_pos : (0 : ℝ) < (Aperanton.NeronTateBilinearRegulator.ratMultHeight X : ℝ) := by
      exact_mod_cast Aperanton.NeronTateBilinearRegulator.one_le_ratMultHeight X
    have h_fwd : Aperanton.NeronTateBilinearRegulator.ratMultHeight X ≤
        K * Aperanton.NeronTateBilinearRegulator.ratMultHeight x := by
      have hX_eq : X = ((36 * x.num + 3 * E.b₂ * (x.den : ℤ) : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
        dsimp [X, toShortX]
        have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        nth_rw 1 [← Rat.num_div_den x]
        push_cast
        field_simp [hxd]
      rw [hX_eq]
      have hle := Aperanton.NeronTateBilinearRegulator.ratMultHeight_div_int_le
        (36 * x.num + 3 * E.b₂ * (x.den : ℤ)) (x.den : ℤ) (Int.natCast_ne_zero.mpr x.den_nz)
      have htri : (36 * x.num + 3 * E.b₂ * (x.den : ℤ)).natAbs ≤
          36 * x.num.natAbs + 3 * E.b₂.natAbs * x.den := by
        calc (36 * x.num + 3 * E.b₂ * (x.den : ℤ)).natAbs
            ≤ (36 * x.num).natAbs + (3 * E.b₂ * (x.den : ℤ)).natAbs := Int.natAbs_add_le _ _
          _ = 36 * x.num.natAbs + 3 * E.b₂.natAbs * x.den := by
                simp [Int.natAbs_mul]
      have hm1 : x.num.natAbs ≤ Aperanton.NeronTateBilinearRegulator.ratMultHeight x :=
        le_max_left _ _
      have hm2 : x.den ≤ Aperanton.NeronTateBilinearRegulator.ratMultHeight x :=
        le_max_right _ _
      have hnum_le : (36 * x.num + 3 * E.b₂ * (x.den : ℤ)).natAbs ≤
          K * Aperanton.NeronTateBilinearRegulator.ratMultHeight x := by
        calc (36 * x.num + 3 * E.b₂ * (x.den : ℤ)).natAbs
            ≤ 36 * x.num.natAbs + (3 * E.b₂.natAbs) * x.den := htri
          _ ≤ 36 * Aperanton.NeronTateBilinearRegulator.ratMultHeight x +
                (3 * E.b₂.natAbs) * Aperanton.NeronTateBilinearRegulator.ratMultHeight x :=
                Nat.add_le_add (Nat.mul_le_mul_left 36 hm1) (Nat.mul_le_mul_left _ hm2)
          _ = K * Aperanton.NeronTateBilinearRegulator.ratMultHeight x := by dsimp [K]; ring
      have hden_le : (x.den : ℤ).natAbs ≤ K * Aperanton.NeronTateBilinearRegulator.ratMultHeight x := by
        rw [Int.natAbs_natCast]
        calc x.den = 1 * x.den := (one_mul _).symm
          _ ≤ K * Aperanton.NeronTateBilinearRegulator.ratMultHeight x := Nat.mul_le_mul hK_ge1 hm2
      exact le_trans hle (max_le hnum_le hden_le)
    have h_bwd : Aperanton.NeronTateBilinearRegulator.ratMultHeight x ≤
        K * Aperanton.NeronTateBilinearRegulator.ratMultHeight X := by
      have hx_eq : x = ((X.num - 3 * E.b₂ * (X.den : ℤ) : ℤ) : ℚ) / ((36 * (X.den : ℤ) : ℤ) : ℚ) := by
        have hX_def : X = 36 * x + 3 * (E.b₂ : ℚ) := rfl
        have hXd : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
        have hx_from_X : x = (X - 3 * (E.b₂ : ℚ)) / 36 := by
          rw [hX_def]; ring
        rw [hx_from_X]
        nth_rw 1 [← Rat.num_div_den X]
        push_cast
        field_simp [hXd]
      rw [hx_eq]
      have h36d_ne : (36 * (X.den : ℤ) : ℤ) ≠ 0 :=
        mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr X.den_nz)
      have hle := Aperanton.NeronTateBilinearRegulator.ratMultHeight_div_int_le
        (X.num - 3 * E.b₂ * (X.den : ℤ)) (36 * (X.den : ℤ)) h36d_ne
      have htri : (X.num - 3 * E.b₂ * (X.den : ℤ)).natAbs ≤
          X.num.natAbs + 3 * E.b₂.natAbs * X.den := by
        calc (X.num - 3 * E.b₂ * (X.den : ℤ)).natAbs
            = (X.num + -(3 * E.b₂ * (X.den : ℤ))).natAbs := by rw [sub_eq_add_neg]
          _ ≤ X.num.natAbs + (-(3 * E.b₂ * (X.den : ℤ))).natAbs := Int.natAbs_add_le _ _
          _ = X.num.natAbs + 3 * E.b₂.natAbs * X.den := by
                simp [Int.natAbs_neg, Int.natAbs_mul]
      have hm1 : X.num.natAbs ≤ Aperanton.NeronTateBilinearRegulator.ratMultHeight X :=
        le_max_left _ _
      have hm2 : X.den ≤ Aperanton.NeronTateBilinearRegulator.ratMultHeight X :=
        le_max_right _ _
      have hnum_le : (X.num - 3 * E.b₂ * (X.den : ℤ)).natAbs ≤
          K * Aperanton.NeronTateBilinearRegulator.ratMultHeight X := by
        calc (X.num - 3 * E.b₂ * (X.den : ℤ)).natAbs
            ≤ X.num.natAbs + (3 * E.b₂.natAbs) * X.den := htri
          _ ≤ 36 * Aperanton.NeronTateBilinearRegulator.ratMultHeight X +
                (3 * E.b₂.natAbs) * Aperanton.NeronTateBilinearRegulator.ratMultHeight X :=
                Nat.add_le_add
                  (le_trans hm1 (Nat.le_mul_of_pos_left _ (by decide : 0 < 36)))
                  (Nat.mul_le_mul_left _ hm2)
          _ = K * Aperanton.NeronTateBilinearRegulator.ratMultHeight X := by dsimp [K]; ring
      have hden_le : (36 * (X.den : ℤ)).natAbs ≤
          K * Aperanton.NeronTateBilinearRegulator.ratMultHeight X := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        change 36 * X.den ≤ K * Aperanton.NeronTateBilinearRegulator.ratMultHeight X
        exact Nat.mul_le_mul (by dsimp [K]; omega) hm2
      exact le_trans hle (max_le hnum_le hden_le)
    unfold ratLogHeight
    rw [abs_le]
    constructor
    · have hlog := Real.log_le_log hx_pos (by exact_mod_cast h_bwd :
        (Aperanton.NeronTateBilinearRegulator.ratMultHeight x : ℝ) ≤
          (K : ℝ) * (Aperanton.NeronTateBilinearRegulator.ratMultHeight X : ℝ))
      rw [Real.log_mul hK_pos.ne' hX_pos.ne'] at hlog
      linarith
    · have hlog := Real.log_le_log hX_pos (by exact_mod_cast h_fwd :
        (Aperanton.NeronTateBilinearRegulator.ratMultHeight X : ℝ) ≤
          (K : ℝ) * (Aperanton.NeronTateBilinearRegulator.ratMultHeight x : ℝ))
      rw [Real.log_mul hK_pos.ne' hx_pos.ne'] at hlog
      linarith

/-- Canonical projection `WilesModularBoundBSD M a_E → CurveBoundBSDPackage M` binding `ord_L_at_one`
    and `leading_L_coeff` directly to `B.modBridge.L_mod` and binding `height_fn` to the zero-hypothesis
    `weierstrassShortModelHeight M.E` (tied to `weierstrassNaiveHeight M.E`). -/
noncomputable def WilesModularBoundBSD.toCurveBoundBSDPackage
    {M : GlobalMinimalWeierstrassModel} {a_E : ℕ → ℤ}
    (B : WilesModularBoundBSD M a_E) : CurveBoundBSDPackage M :=
  let hbounds := weierstrassShortModelHeight_bounds_and_northcott M.E M.h_disc_ne_zero
  let htied := weierstrassShortModelHeight_sub_naiveHeight_bounded M.E
  { ord_L_at_one := B.modBridge.analyticRank
    leading_L_coeff := B.modBridge.leadingTaylorCoeff
    omega_period := B.omega_period
    h_omega := B.h_omega
    tamagawa_prod := B.tamagawa_prod
    h_tam := B.h_tam
    mw_rank := B.mw_rank
    basis := B.basis
    h_indep := B.h_indep
    h_exhausts_mod_tors := B.h_exhausts_mod_tors
    h_tors_finite := B.h_tors_finite
    Sha := B.Sha
    instAddCommGroupSha := B.instAddCommGroupSha
    I_sha := B.I_sha
    h_cassels_tate := B.h_cassels_tate
    height_fn := weierstrassShortModelHeight M.E
    h_height_doubling := hbounds.2.2.1
    h_height_parallelogram := by
      obtain ⟨C_par, _, hpar⟩ := hbounds.2.2.2
      exact ⟨C_par, hpar⟩
    h_height_tied := htied }

/-- Full Wiles Modular Clay BSD predicate on `B : WilesModularBoundBSD M a_E`. -/
def SatisfiesWilesModularBSD
    {M : GlobalMinimalWeierstrassModel} {a_E : ℕ → ℤ}
    (B : WilesModularBoundBSD M a_E) : Prop :=
  SatisfiesCurveBoundBSD B.toCurveBoundBSDPackage

/-- Exact Regulator & Analytic-Order Transfer (`WilesModularBoundBSD.transfers_analytic_order_and_regulator`):
    `B.toCurveBoundBSDPackage` locks `ord_L_at_one = analyticOrderNatAt B.modBridge.L_mod 1`,
    `leading_L_coeff = B.modBridge.leadingTaylorCoeff`, and `curveRegulator = weierstrassRegulator M.E B.basis`. -/
theorem WilesModularBoundBSD.transfers_analytic_order_and_regulator
    {M : GlobalMinimalWeierstrassModel} {a_E : ℕ → ℤ}
    (B : WilesModularBoundBSD M a_E) :
    B.toCurveBoundBSDPackage.ord_L_at_one = analyticOrderNatAt B.modBridge.L_mod 1 ∧
    B.toCurveBoundBSDPackage.leading_L_coeff = B.modBridge.leadingTaylorCoeff ∧
    B.toCurveBoundBSDPackage.curveRegulator = weierstrassRegulator M.E B.basis :=
  ⟨rfl, rfl, rfl⟩

/-- **Global `ℂ`-Uniqueness on `WilesAnalyticBoundBSDPackage M` (`wilesAnalyticBoundBSDPackage_global_unique`):**
    Upgrades `RealWeierstrassPeriodAndGaloisShaBSD.wiles_dirichlet_coeffs_and_right_half_plane_unique`
    from `{ s : ℂ | 3 < s.re }` to ALL of `ℂ` via the analytic identity theorem, locking
    `L_analytic`, `ord_L_at_one`, and `leading_L_coeff` across any two packages on `M`! -/
theorem wilesAnalyticBoundBSDPackage_global_unique
    {M : GlobalMinimalWeierstrassModel}
    (W₁ W₂ : WilesAnalyticBoundBSDPackage M) :
    (∀ n : ℕ, 1 ≤ n → W₁.a_dirichlet n = W₂.a_dirichlet n) ∧
    W₁.pkg.L_analytic = W₂.pkg.L_analytic ∧
    W₁.pkg.ord_L_at_one = W₂.pkg.ord_L_at_one ∧
    W₁.pkg.leading_L_coeff = W₂.pkg.leading_L_coeff := by
  obtain ⟨han, hrhp⟩ := wiles_dirichlet_coeffs_and_right_half_plane_unique W₁ W₂
  have hagree : ∀ x : ℝ, 3 < x → W₁.pkg.L_analytic x = W₂.pkg.L_analytic x := fun x hx ↦
    hrhp (x : ℂ) (by simpa using hx)
  have hL := entire_L_continuation_unique_of_agree_after W₁.pkg.h_L_entire W₂.pkg.h_L_entire hagree
  obtain ⟨hord, hlead⟩ :=
    IntrinsicCurveBoundBSDPackage.ord_and_leading_unique_of_same_L W₁.pkg W₂.pkg hL
  exact ⟨han, hL, hord, hlead⟩

/-- **Direct Modularity Transfer into `RealWeierstrassPeriodAndGaloisShaBSD.WilesAnalyticBoundBSD`
    (`transfer_modular_analyticOrderAt_to_wilesAnalyticBoundBSD`):**
    Welds `W_mod : WilesModularityBridgeWitness M W_bsd.a_dirichlet` directly to
    `W_bsd : WilesAnalyticBoundBSDPackage M`:
    1. `∀ n ≥ 1, W_mod.c_mod n = W_bsd.a_dirichlet n` and `W_mod.L_mod = W_bsd.pkg.L_analytic` on all of `ℂ`;
    2. `analyticOrderAt W_mod.L_mod 1 = (W_bsd.pkg.ord_L_at_one : ℕ∞)` and `W_mod.analyticRank = W_bsd.pkg.ord_L_at_one`;
    3. Root-number parity transfers directly onto `W_bsd.pkg.ord_L_at_one`;
    4. Modular `analyticOrderAt W_mod.L_mod 1 = (W_bsd.pkg.mw_rank : ℕ∞)` + Euler-system sublattice
       index-square data discharges `WilesAnalyticBoundBSD W_bsd`! -/
theorem transfer_modular_analyticOrderAt_to_wilesAnalyticBoundBSD
    {M : GlobalMinimalWeierstrassModel}
    (W_bsd : WilesAnalyticBoundBSDPackage M)
    (W_mod : WilesModularityBridgeWitness M W_bsd.a_dirichlet) :
    (∀ n : ℕ, 1 ≤ n → W_mod.c_mod n = W_bsd.a_dirichlet n) ∧
    W_mod.L_mod = W_bsd.pkg.L_analytic ∧
    analyticOrderAt W_mod.L_mod 1 = (W_bsd.pkg.ord_L_at_one : ℕ∞) ∧
    W_mod.analyticRank = W_bsd.pkg.ord_L_at_one ∧
    (W_bsd.pkg.ord_L_at_one : ℤ) % 2 = (1 - W_mod.w_root) / 2 ∧
    (W_mod.w_root = -1 → Odd W_bsd.pkg.ord_L_at_one ∧ 1 ≤ W_bsd.pkg.ord_L_at_one ∧
      W_bsd.pkg.L_analytic 1 = 0) ∧
    (W_mod.w_root = 1 → Even W_bsd.pkg.ord_L_at_one) ∧
    (W_mod.w_root = 1 → W_mod.L_mod 1 = 0 →
      2 ≤ W_bsd.pkg.ord_L_at_one ∧ W_bsd.pkg.ord_L_at_one ≠ 1) ∧
    (Finite W_bsd.pkg.Sha →
     ∀ A_mat : Matrix (Fin W_bsd.pkg.mw_rank) (Fin W_bsd.pkg.mw_rank) ℤ,
       analyticOrderAt W_mod.L_mod 1 = (W_bsd.pkg.mw_rank : ℕ∞) →
       A_mat.det ≠ 0 →
       Nat.card W_bsd.pkg.I_sha = A_mat.det.natAbs →
       0 < weierstrassRegulator M.E
         (fun i ↦ ∑ j : Fin W_bsd.pkg.mw_rank, A_mat i j • W_bsd.pkg.basis j) →
       W_bsd.pkg.leading_L_coeff / W_bsd.pkg.intrinsicPeriod =
         (weierstrassRegulator M.E
           (fun i ↦ ∑ j : Fin W_bsd.pkg.mw_rank, A_mat i j • W_bsd.pkg.basis j) *
             (W_bsd.pkg.tamagawa_prod : ℝ)) /
           ((Nat.card (torsionSubgroup M.E) : ℝ) ^ 2) →
       WilesAnalyticBoundBSD W_bsd) := by
  have ha_hecke : IsWeightTwoHeckeSeq M.E.Δ W_bsd.a_dirichlet :=
    { map_one := W_bsd.h_a_one
      map_mul_coprime := fun {m n} hcop ↦ W_bsd.h_a_coprime m n hcop
      map_prime_pow_succ_succ := fun {p} hp k ↦ W_bsd.h_a_prime_rec p k hp }
  have hcoeff : ∀ n : ℕ, 1 ≤ n → W_mod.c_mod n = W_bsd.a_dirichlet n :=
    W_mod.h_hecke.eq_of_prime_eq ha_hecke W_mod.h_ap_eq
  have hagree : ∀ x : ℝ, 3 < x → W_mod.L_mod x = W_bsd.pkg.L_analytic x := by
    intro x hx
    have hs_re : 3 < ((x : ℂ)).re := by simpa using hx
    have hhas_a := W_bsd.h_dirichlet_hasSum (x : ℂ) hs_re
    have hhas_c : HasSum (fun n : ℕ ↦ (W_mod.c_mod (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (x : ℂ))
        (W_bsd.pkg.L_analytic x) :=
      hhas_a.congr_fun fun n ↦ by rw [hcoeff (n + 1) (by omega)]
    have hterm_eq : (fun n : ℕ ↦ LSeries.term (fun k ↦ (W_mod.c_mod k : ℂ)) (x : ℂ) (n + 1)) =
        (fun n : ℕ ↦ (W_mod.c_mod (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (x : ℂ)) := by
      ext n
      exact LSeries.term_of_ne_zero (Nat.succ_ne_zero n) _ _
    have hL_sum : LSeriesSummable (fun k ↦ (W_mod.c_mod k : ℂ)) (x : ℂ) := by
      unfold LSeriesSummable
      rw [← summable_nat_add_iff 1, hterm_eq]
      exact hhas_c.summable
    have hshift_eq := (shiftedDirichletSum_eq_LSeries_of_summable hL_sum).1
    rw [W_mod.h_dirichlet_gt_three x hx, ← hshift_eq]
    exact hhas_c.tsum_eq
  have hL_eq : W_mod.L_mod = W_bsd.pkg.L_analytic :=
    entire_L_continuation_unique_of_agree_after W_mod.h_entire W_bsd.pkg.h_L_entire hagree
  have hord_eq : analyticOrderAt W_mod.L_mod 1 = (W_bsd.pkg.ord_L_at_one : ℕ∞) := by
    rw [hL_eq]
    exact W_bsd.pkg.analyticOrderAt_L_eq_ord
  have hrank_eq : W_mod.analyticRank = W_bsd.pkg.ord_L_at_one := by
    unfold WilesModularityBridgeWitness.analyticRank
    rw [hL_eq]
    exact W_bsd.pkg.analyticOrderNatAt_L_eq_ord
  let Λ : ℂ → ℂ := fun s ↦ W_mod.gammaFactor s * W_mod.L_mod s
  have hΛ_an : AnalyticAt ℂ Λ 1 := W_mod.h_gamma_an.mul (W_mod.h_entire.analyticAt 1)
  have hord_gamma : analyticOrderAt W_mod.gammaFactor 1 = 0 :=
    W_mod.h_gamma_an.analyticOrderAt_eq_zero.mpr W_mod.h_gamma_one_ne
  have hord_Λ : analyticOrderAt Λ 1 = (W_bsd.pkg.ord_L_at_one : ℕ∞) := by
    change analyticOrderAt (W_mod.gammaFactor * W_mod.L_mod) 1 = _
    rw [analyticOrderAt_mul W_mod.h_gamma_an (W_mod.h_entire.analyticAt 1), hord_gamma,
      zero_add, hord_eq]
  have hnat_Λ : analyticOrderNatAt Λ 1 = W_bsd.pkg.ord_L_at_one := by
    unfold analyticOrderNatAt
    rw [hord_Λ]
    rfl
  have hΛ_nz : ¬ ∀ᶠ s in 𝓝 (1 : ℂ), Λ s = 0 := by
    intro h0
    have htop : analyticOrderAt Λ 1 = ⊤ := analyticOrderAt_eq_top.mpr h0
    rw [hord_Λ] at htop
    exact ENat.natCast_ne_top _ htop
  obtain ⟨_, hmod2, hodd, heven, hr2⟩ :=
    analyticOrderNatAt_parity_of_functional_eq hΛ_an hΛ_nz W_mod.h_func_eq W_mod.h_root_pm
  rw [hnat_Λ] at hmod2 hodd heven hr2
  refine ⟨hcoeff, hL_eq, hord_eq, hrank_eq, hmod2, ?_, heven, ?_, ?_⟩
  · intro hwm1
    obtain ⟨ho, hr1, hΛ1⟩ := hodd hwm1
    have hL1 : W_bsd.pkg.L_analytic 1 = 0 := by
      rw [← hL_eq]
      exact (mul_eq_zero.mp hΛ1).resolve_left W_mod.h_gamma_one_ne
    exact ⟨ho, hr1, hL1⟩
  · intro hw1 hL1
    have hΛ1 : Λ 1 = 0 := by dsimp [Λ]; rw [hL1, mul_zero]
    obtain ⟨hge2, _, hne1, _⟩ := hr2 hw1 hΛ1
    exact ⟨hge2, hne1⟩
  · intro h_sha_fin A_mat hord_mw h_det_ne h_idx h_sys_reg_pos h_euler_leading
    rw [hL_eq] at hord_mw
    exact intrinsic_bsd_of_euler_system_sublattice W_bsd.pkg h_sha_fin hord_mw
      A_mat h_det_ne h_idx h_sys_reg_pos h_euler_leading

/-- **Concrete `389a1` Modularity + Mordell–Weil Rank `≥ 2` Parity Lock
    (`curve389a1_modular_root_plus_one_locks_analytic_and_mw_rank_ge_two`):**
    On `minimalModel389a1`, for ANY `B : WilesModularBoundBSD minimalModel389a1 a_389` (with
    `IsWeightTwoHeckeSeq 389 a_389` and `(a_389 p).natAbs ≤ p + 1`):
    1. Algebraically, `#E(ℚ)_tors = 1` and `2 ≤ B.mw_rank` (`B.mw_rank ≠ 0`, `B.mw_rank ≠ 1`);
    2. Analytically, whenever `B.modBridge.w_root = 1` and `B.modBridge.L_mod 1 = 0`, modularity +
       functional equation parity independently force `Even B.modBridge.analyticRank`,
       `2 ≤ B.modBridge.analyticRank` (`analyticRank ≠ 0`, `analyticRank ≠ 1`), and
       `deriv B.modBridge.L_mod 1 = 0`! -/
theorem curve389a1_modular_root_plus_one_locks_analytic_and_mw_rank_ge_two
    {a_389 : ℕ → ℤ}
    (ha_hecke : IsWeightTwoHeckeSeq minimalModel389a1.E.Δ a_389)
    (ha_bdd : ∀ p : ℕ, p.Prime → (a_389 p).natAbs ≤ p + 1)
    (B : WilesModularBoundBSD minimalModel389a1 a_389)
    (hw_pos : B.modBridge.w_root = 1)
    (hL_zero : B.modBridge.L_mod 1 = 0) :
    Nat.card (torsionSubgroup curve389a1) = 1 ∧
    2 ≤ B.mw_rank ∧
    B.mw_rank ≠ 0 ∧
    B.mw_rank ≠ 1 ∧
    Even B.modBridge.analyticRank ∧
    2 ≤ B.modBridge.analyticRank ∧
    B.modBridge.analyticRank ≠ 0 ∧
    B.modBridge.analyticRank ≠ 1 ∧
    deriv B.modBridge.L_mod 1 = 0 := by
  have h389 := anti_R4_389a1_torsion_eq_one_and_rank_ge_two
  have hpkg := h389.2.2 B.toCurveBoundBSDPackage
  have hmod := B.modBridge.master_properties ha_hecke ha_bdd
  have heven := hmod.2.2.2.2.2.2.2.2.2.1 hw_pos
  obtain ⟨hge2, hne0, hne1, hd0⟩ := hmod.2.2.2.2.2.2.2.2.2.2 hw_pos hL_zero
  exact ⟨h389.1, hpkg.1, hpkg.2.1, hpkg.2.2.1, heven, hge2, hne0, hne1, hd0⟩

end Aperanton.ModularFormLSeriesAndBSDConductorBridge

#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.hecke_prime_pow_eq_of_prime_eq
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.hecke_recurrence_implies_coeff_eq_all_n
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.IsWeightTwoHeckeSeq.eq_of_prime_eq
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.finite_bad_primes_and_infinite_good_primes_of_ne_zero
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.buildHeckeSeq_zero
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.buildHeckeSeq_one
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.buildHeckeSeq_eq_factorization_prod
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.buildHeckeSeq_prime_pow
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.buildHeckeSeq_prime
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.buildHeckeSeq_isWeightTwoHeckeSeq
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.bad_prime_pow_geometric
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.missingBadEulerFactor_entire
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.localBadDirichletSeries_hasSum
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.wiles_incomplete_vs_complete_bad_prime_L_theorem
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.cInc389_good_primes_eq_and_bad_389_foil
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.shiftedDirichletSum_eq_LSeries_of_summable
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.dirichlet_shifted_abs_summable_of_linear_bound
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.heckeSeq_quadratic_bound_of_prime_trace_bound
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.abs_intCast_real
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.dirichlet_shifted_abs_summable_of_quadratic_bound
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.LSeries_eq_of_hecke_euler_match
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.weierstrassAn_isWeightTwoHeckeSeq
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.hecke_eigenform_eq_weierstrassAn_and_LSeries
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.entire_L_continuation_unique_of_agree_after
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.entire_L_continuation_unique_of_agree_after_three
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.entire_L_continuation_nonzero_and_finite_order_at_one
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.entire_L_schwarz_reflection_and_real_derivatives
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.entireSinFoil_discrete_insufficient
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.analyticOrderAt_eq_of_pow_mul_continuousAt
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.even_or_odd_order_of_functional_eq_at_one
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.analyticOrderNatAt_parity_of_functional_eq
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.no_rank_one_of_root_plus_one_and_vanishing_at_one
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.functional_eq_concrete_witnesses_and_deg_cofactor_foil
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.completedLMellinAtkinLehner_order_parity
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.WilesModularityBridgeWitness.master_properties
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.weierstrassShortModelHeight_sub_naiveHeight_bounded
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.WilesModularBoundBSD.transfers_analytic_order_and_regulator
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.wilesAnalyticBoundBSDPackage_global_unique
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.transfer_modular_analyticOrderAt_to_wilesAnalyticBoundBSD
#print axioms Aperanton.ModularFormLSeriesAndBSDConductorBridge.curve389a1_modular_root_plus_one_locks_analytic_and_mw_rank_ge_two
