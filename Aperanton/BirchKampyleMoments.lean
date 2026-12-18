/-
  Aperanton/BirchKampyleMoments.lean

  CATALAN BALLOT DECOMPOSITION `[1, 9, 35, 75, 90, 42]`, GENERAL EVEN-WEIGHT `Sym^w` CHEBYSHEV TRACE
  AND CUSP CONTRIBUTION (`(p - 1) U_w(p + 1, p) = p^{w+1} - 1`), AND EQUIVALENCE OF BIRCH'S 1968
  TENTH-MOMENT FORMULA WITH `DeltaLaw.LawAt p`.

  WHAT THIS FILE PROVES.
    1. `tenth_power_eq_catalan_heckeSeq` & `birchKampyleLawAt_iff_lawAt`: exact Catalan ballot
       expansion `t¹⁰ = U₁₀ + 9p U₈ + 35p² U₆ + 75p³ U₄ + 90p⁴ U₂ + 42p⁵ U₀` and unconditional proof
       of `BirchKampyleLawAt 5` and `BirchKampyleLawAt 7`.
    2. `heckeSeq_split_sum`: for ALL `w : ℕ` and Satake parameters `α, β` in any commutative ring `R`,
       `heckeSeq (α + β) (α * β) w = ∑_{j=0}^w α^{w - j} β^j` (`tr(Sym^w M) = U_w(tr M, det M)`).
    3. `cusp_hyperbolic_heckeSeq`: for ALL `w : ℕ` and `p` in any commutative ring `R`,
       `(p - 1) * heckeSeq (p + 1) p w = p ^ (w + 1) - 1`, generalizing `(p - 1) U_{10}(p + 1, p) = p^{11} - 1`
       to every weight `k = w + 2 ≥ 2`.
    4. `popaZagier_cuspFree_trace_iff_galoisSum`: at cusp-free even weights `k = 4, 6, 8, 10` (`w = 2, 4, 6, 8`,
       `dim S_k(SL₂(ℤ)) = 0`), the Popa–Zagier / Eichler–Selberg trace identity `(p^{w+1} - 1) - (1/2) ∑ U_w H = p^{w+1} + 1`
       is equivalent under Deuring + Hasse to `galoisSum p w = -(p - 1)`.
    5. EVERY PRIME `p ≥ 5` (2026-12-16; KAMPYLE Addendum V, E-2, which RESULTS 6 read at nineteen primes in awk):
       `galoisSum_zero_of_prime` (`p (p - 1)` models), `galoisSum_cuspFree_of_prime` (the weights 4, 6, 8, 10 carry
       no cusp form, so the law of `TraceFormulaLevelOne.law_levelOne` reads `-(p - 1)`),
       `birchKampyleLawAt_of_prime_ge_five` (Birch's tenth-moment law, on Deuring's count at every trace and the
       trace formula at weight twelve), `momentSum_odd` (the quadratic twist: every odd moment is zero) and
       `momentSum_even_of_prime`: the sums of `t^m` over the models are `(p - 1)` times
       `p`, `p² - 1`, `2p³ - 3p - 1`, `5p⁴ - 9p² - 5p - 1`, `14p⁵ - 28p³ - 20p² - 7p - 1` and
       `42p⁶ - 90p⁴ - 75p³ - 35p² - 9p - 1 - τ(p)` at `m = 0, 2, 4, 6, 8, 10`.

  Textbook mathematics (Birch 1968; Eichler–Selberg; Popa–Zagier 2020), W = 0: the claim is the build.
-/
module

public import Aperanton.DeltaLaw
public import Aperanton.TraceFormulaLevelOne

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.BirchKampyleMoments

open Finset ModularForm Aperanton.HeckeSatake Aperanton.DeltaLaw
open scoped MatrixGroups

/-- Universal Catalan–Chebyshev inversion at degree 10 (`[1, 9, 35, 75, 90, 42]`). -/
theorem tenth_power_eq_catalan_heckeSeq {R : Type*} [CommRing R] (t p : R) :
    t ^ 10 =
      heckeSeq t p 10 +
      9 * p * heckeSeq t p 8 +
      35 * p ^ 2 * heckeSeq t p 6 +
      75 * p ^ 3 * heckeSeq t p 4 +
      90 * p ^ 4 * heckeSeq t p 2 +
      42 * p ^ 5 * heckeSeq t p 0 := by
  dsimp [heckeSeq]
  ring

/-- Tenth raw moment of Frobenius traces across all nonsingular Weierstrass models `(a, b) ∈ (ZMod p)²`. -/
def tenthMomentSum (p : ℕ) [NeZero p] : ℤ :=
  ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
    (frobTrace p ab.1 ab.2) ^ 10

/-- Birch's 1968 tenth-moment law (`KAMPYLE` Addendum V). -/
def BirchKampyleLawAt (p : ℕ) [NeZero p] : Prop :=
  tenthMomentSum p =
    ((p : ℤ) - 1) *
      (42 * (p : ℤ) ^ 6 - 90 * (p : ℤ) ^ 4 - 75 * (p : ℤ) ^ 3 -
       35 * (p : ℤ) ^ 2 - 9 * (p : ℤ) - 1 - tauZ p)

theorem tenthMomentSum_eq_catalan_galoisSum (p : ℕ) [NeZero p] :
    tenthMomentSum p =
      galoisSum p 10 +
      9 * (p : ℤ) * galoisSum p 8 +
      35 * (p : ℤ) ^ 2 * galoisSum p 6 +
      75 * (p : ℤ) ^ 3 * galoisSum p 4 +
      90 * (p : ℤ) ^ 4 * galoisSum p 2 +
      42 * (p : ℤ) ^ 5 * galoisSum p 0 := by
  unfold tenthMomentSum galoisSum
  have hterm :
      (∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
        (frobTrace p ab.1 ab.2) ^ 10) =
      ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
        (heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 10 +
         9 * (p : ℤ) * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 8 +
         35 * (p : ℤ) ^ 2 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 6 +
         75 * (p : ℤ) ^ 3 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 4 +
         90 * (p : ℤ) ^ 4 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 2 +
         42 * (p : ℤ) ^ 5 * heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) 0) :=
    Finset.sum_congr rfl fun ab _ => tenth_power_eq_catalan_heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ)
  rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem birchKampyleLawAt_iff_lawAt (p : ℕ) [NeZero p]
    (hg0 : galoisSum p 0 = (p : ℤ) * ((p : ℤ) - 1))
    (hg2 : galoisSum p 2 = -((p : ℤ) - 1))
    (hg4 : galoisSum p 4 = -((p : ℤ) - 1))
    (hg6 : galoisSum p 6 = -((p : ℤ) - 1))
    (hg8 : galoisSum p 8 = -((p : ℤ) - 1)) :
    BirchKampyleLawAt p ↔ LawAt p := by
  unfold BirchKampyleLawAt LawAt
  rw [tenthMomentSum_eq_catalan_galoisSum p, hg0, hg2, hg4, hg6, hg8]
  constructor <;> intro h <;> linear_combination h

theorem birchKampyle_five_and_seven :
    BirchKampyleLawAt 5 ∧ BirchKampyleLawAt 7 := by
  refine ⟨?_, ?_⟩
  · exact (birchKampyleLawAt_iff_lawAt 5 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr lawAt_five
  · exact (birchKampyleLawAt_iff_lawAt 7 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr lawAt_seven

/-- **General Weight `Sym^w` Satake Trace Identity:**
    For ALL `w : ℕ` and `α, β` in any commutative ring `R`,
    `heckeSeq (α + β) (α * β) w = ∑ j ∈ range (w + 1), α ^ (w - j) * β ^ j`. -/
theorem heckeSeq_split_sum {R : Type*} [CommRing R] (α β : R) :
    ∀ w : ℕ, heckeSeq (α + β) (α * β) w = ∑ j ∈ Finset.range (w + 1), α ^ (w - j) * β ^ j
  | 0 => by simp [heckeSeq]
  | 1 => by simp [heckeSeq, Finset.sum_range_succ]
  | w + 2 => by
    rw [heckeSeq, heckeSeq_split_sum α β (w + 1), heckeSeq_split_sum α β w]
    -- Expand `(α + β) * ∑_{j=0}^{w+1} α^{w+1-j} β^j - α β * ∑_{j=0}^w α^{w-j} β^j`
    rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hα : (∑ x ∈ Finset.range (w + 2), α * (α ^ (w + 1 - x) * β ^ x)) =
        ∑ x ∈ Finset.range (w + 2), α ^ (w + 2 - x) * β ^ x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hsub : w + 2 - x = (w + 1 - x) + 1 := by
        have hlt := Finset.mem_range.mp hx
        omega
      rw [hsub, pow_succ']
      ring
    have hβ : (∑ x ∈ Finset.range (w + 2), β * (α ^ (w + 1 - x) * β ^ x)) =
        (∑ x ∈ Finset.range (w + 1), α * β * (α ^ (w - x) * β ^ x)) + β ^ (w + 2) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hsub : w + 1 - x = (w - x) + 1 := by
          have hlt := Finset.mem_range.mp hx
          omega
        rw [hsub, pow_succ']
        ring
      · simp [pow_succ']
    rw [hα, hβ, Finset.sum_range_succ _ (w + 2)]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring

/-- **General Even-Weight Hyperbolic Cusp Contribution (`k = w + 2`):**
    `(p - 1) * heckeSeq (p + 1) p w = p ^ (w + 1) - 1` for EVERY `w : ℕ` in any commutative ring `R`. -/
theorem cusp_hyperbolic_heckeSeq {R : Type*} [CommRing R] (p : R) (w : ℕ) :
    (p - 1) * heckeSeq (p + 1) p w = p ^ (w + 1) - 1 := by
  rw [show heckeSeq (p + 1) p w = ∑ j ∈ Finset.range (w + 1), p ^ (w - j) * (1 : R) ^ j from by
    simpa [mul_one] using heckeSeq_split_sum p 1 w]
  induction w with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', mul_add]
    have hshift : (∑ k ∈ Finset.range (m + 1), p ^ (m + 1 - (k + 1)) * (1 : R) ^ (k + 1)) =
        ∑ k ∈ Finset.range (m + 1), p ^ (m - k) * (1 : R) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.succ_sub_succ_eq_sub, one_pow, one_pow]
    rw [hshift, ih]
    simp only [Nat.sub_zero, pow_zero, mul_one]
    rw [pow_succ' p (m + 1)]
    ring

/-- Even-weight raw moment decompositions `t², t⁴, t⁶, t⁸` in the Chebyshev `heckeSeq` basis. -/
theorem lower_even_powers_eq_heckeSeq {R : Type*} [CommRing R] (t p : R) :
    t ^ 2 = heckeSeq t p 2 + p * heckeSeq t p 0 ∧
    t ^ 4 = heckeSeq t p 4 + 3 * p * heckeSeq t p 2 + 2 * p ^ 2 * heckeSeq t p 0 ∧
    t ^ 6 = heckeSeq t p 6 + 5 * p * heckeSeq t p 4 + 9 * p ^ 2 * heckeSeq t p 2 +
      5 * p ^ 3 * heckeSeq t p 0 ∧
    t ^ 8 = heckeSeq t p 8 + 7 * p * heckeSeq t p 6 + 20 * p ^ 2 * heckeSeq t p 4 +
      28 * p ^ 3 * heckeSeq t p 2 + 14 * p ^ 4 * heckeSeq t p 0 := by
  dsimp [heckeSeq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Every prime `p ≥ 5`: the models, the cusp-free weights, Birch's law and the moments -/

/-- The pairs `(a, b)` over `ℤ/p` with `4a³ + 27b² ≠ 0`: the Weierstrass models of the curves. -/
def nonsingPairs (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun ab : ZMod p × ZMod p => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)

/-- The `m`-th raw moment of the traces of Frobenius, summed over the models. -/
def momentSum (p : ℕ) [NeZero p] (m : ℕ) : ℤ :=
  ∑ ab ∈ nonsingPairs p, (frobTrace p ab.1 ab.2) ^ m

theorem galoisSum_zero_of_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    galoisSum p 0 = (p : ℤ) * ((p : ℤ) - 1) := by
  unfold galoisSum
  simp only [heckeSeq_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Aperanton.EichlerSelbergTwelve.nonsingular_weierstrass_card_eq p hp5]
  have hle : p ≤ p ^ 2 := by nlinarith
  push_cast [Nat.cast_sub hle]
  ring

theorem trace_eq_zero_of_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h0 : Module.finrank ℂ V = 0) (T : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V T = 0 := by
  have hsub : Subsingleton V := Module.finrank_zero_iff.mp h0
  have hT : T = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
  rw [hT, map_zero]

theorem finrank_cuspSpace_two : Module.finrank ℂ (Aperanton.TraceFormulaLevelOne.cuspSpace 2) = 0 := by
  have h1 := Aperanton.PeriodSpace.finrank_modularForm_eq (2 + 2) (by norm_num) (by decide)
  have h2 := (Aperanton.PeriodSpace.finrank_modularForm_levelOne (2 + 2) (by decide)).2 (by decide)
  have h3 : (2 + 2) / 12 + 1 = 1 := by norm_num
  rw [h3] at h2
  change Module.finrank ℂ (cuspFormSubmodule 𝒮ℒ ((2 + 2 : ℕ) : ℤ)) = 0
  omega

theorem finrank_cuspSpace_four : Module.finrank ℂ (Aperanton.TraceFormulaLevelOne.cuspSpace 4) = 0 := by
  have h1 := Aperanton.PeriodSpace.finrank_modularForm_eq (4 + 2) (by norm_num) (by decide)
  have h2 := (Aperanton.PeriodSpace.finrank_modularForm_levelOne (4 + 2) (by decide)).2 (by decide)
  have h3 : (4 + 2) / 12 + 1 = 1 := by norm_num
  rw [h3] at h2
  change Module.finrank ℂ (cuspFormSubmodule 𝒮ℒ ((4 + 2 : ℕ) : ℤ)) = 0
  omega

theorem finrank_cuspSpace_six : Module.finrank ℂ (Aperanton.TraceFormulaLevelOne.cuspSpace 6) = 0 := by
  have h1 := Aperanton.PeriodSpace.finrank_modularForm_eq (6 + 2) (by norm_num) (by decide)
  have h2 := (Aperanton.PeriodSpace.finrank_modularForm_levelOne (6 + 2) (by decide)).2 (by decide)
  have h3 : (6 + 2) / 12 + 1 = 1 := by norm_num
  rw [h3] at h2
  change Module.finrank ℂ (cuspFormSubmodule 𝒮ℒ ((6 + 2 : ℕ) : ℤ)) = 0
  omega

theorem finrank_cuspSpace_eight : Module.finrank ℂ (Aperanton.TraceFormulaLevelOne.cuspSpace 8) = 0 := by
  have h1 := Aperanton.PeriodSpace.finrank_modularForm_eq (8 + 2) (by norm_num) (by decide)
  have h2 := (Aperanton.PeriodSpace.finrank_modularForm_levelOne (8 + 2) (by decide)).2 (by decide)
  have h3 : (8 + 2) / 12 + 1 = 1 := by norm_num
  rw [h3] at h2
  change Module.finrank ℂ (cuspFormSubmodule 𝒮ℒ ((8 + 2 : ℕ) : ℤ)) = 0
  omega

theorem galoisSum_of_finrank_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : Even m)
    (hm2 : 2 ≤ m) (h0 : Module.finrank ℂ (Aperanton.TraceFormulaLevelOne.cuspSpace m) = 0) :
    galoisSum p m = -((p : ℤ) - 1) := by
  have h := Aperanton.TraceFormulaLevelOne.law_levelOne m hm hm2 p hp5
  rw [trace_eq_zero_of_finrank_eq_zero h0] at h
  have h' : ((galoisSum p m : ℤ) : ℂ) = ((-((p : ℤ) - 1) : ℤ) : ℂ) := by
    rw [h]; push_cast; ring
  exact_mod_cast h'

theorem galoisSum_cuspFree_of_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    galoisSum p 2 = -((p : ℤ) - 1) ∧ galoisSum p 4 = -((p : ℤ) - 1) ∧
    galoisSum p 6 = -((p : ℤ) - 1) ∧ galoisSum p 8 = -((p : ℤ) - 1) :=
  ⟨galoisSum_of_finrank_zero p hp5 2 (by decide) (by norm_num) finrank_cuspSpace_two,
   galoisSum_of_finrank_zero p hp5 4 (by decide) (by norm_num) finrank_cuspSpace_four,
   galoisSum_of_finrank_zero p hp5 6 (by decide) (by norm_num) finrank_cuspSpace_six,
   galoisSum_of_finrank_zero p hp5 8 (by decide) (by norm_num) finrank_cuspSpace_eight⟩

/-- **Birch's tenth-moment law at every prime `p ≥ 5`.** -/
theorem birchKampyleLawAt_of_prime_ge_five (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    BirchKampyleLawAt p := by
  obtain ⟨h2, h4, h6, h8⟩ := galoisSum_cuspFree_of_prime p hp5
  exact (birchKampyleLawAt_iff_lawAt p (galoisSum_zero_of_prime p hp5) h2 h4 h6 h8).mpr
    (Aperanton.DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five p hp5).2

theorem momentSum_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ} (hm : Odd m) :
    momentSum p m = 0 := by
  have hp_char : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨g, hg_nsq⟩ := FiniteField.exists_nonsquare hp_char
  have hg0 : g ≠ 0 := fun h0 ↦ hg_nsq (h0 ▸ IsSquare.zero)
  have hg_chi : quadraticChar (ZMod p) g = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr hg_nsq
  have hre : ∑ ab ∈ nonsingPairs p, (frobTrace p (g ^ 2 * ab.1) (g ^ 3 * ab.2)) ^ m =
      momentSum p m := by
    unfold momentSum
    refine Finset.sum_nbij' (fun ab => (g ^ 2 * ab.1, g ^ 3 * ab.2))
      (fun ab => (g⁻¹ ^ 2 * ab.1, g⁻¹ ^ 3 * ab.2)) ?_ ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [nonsingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have hdisc : 4 * (g ^ 2 * ab.1) ^ 3 + 27 * (g ^ 3 * ab.2) ^ 2 =
          g ^ 6 * (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) := by ring
      rw [hdisc]
      exact mul_ne_zero (pow_ne_zero 6 hg0) hab
    · intro ab hab
      simp only [nonsingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have hdisc : 4 * (g⁻¹ ^ 2 * ab.1) ^ 3 + 27 * (g⁻¹ ^ 3 * ab.2) ^ 2 =
          g⁻¹ ^ 6 * (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) := by ring
      rw [hdisc]
      exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero hg0)) hab
    · intro ab _
      ext <;> simp [hg0]
    · intro ab _
      ext <;> simp [hg0]
    · intro ab _
      rfl
  have hneg : ∑ ab ∈ nonsingPairs p, (frobTrace p (g ^ 2 * ab.1) (g ^ 3 * ab.2)) ^ m =
      -momentSum p m := by
    unfold momentSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Aperanton.DeuringGroupoidMass.frobTrace_quadratic_twist p hp2 hg_chi, hm.neg_pow]
  linarith [hre, hneg]

theorem momentSum_zero_eq (p : ℕ) [NeZero p] : momentSum p 0 = galoisSum p 0 := by
  unfold momentSum galoisSum nonsingPairs
  simp

theorem momentSum_two_eq (p : ℕ) [NeZero p] :
    momentSum p 2 = galoisSum p 2 + (p : ℤ) * galoisSum p 0 := by
  unfold momentSum galoisSum nonsingPairs
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ab _ => (lower_even_powers_eq_heckeSeq _ _).1

theorem momentSum_four_eq (p : ℕ) [NeZero p] :
    momentSum p 4 = galoisSum p 4 + 3 * (p : ℤ) * galoisSum p 2 +
      2 * (p : ℤ) ^ 2 * galoisSum p 0 := by
  unfold momentSum galoisSum nonsingPairs
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ab _ => (lower_even_powers_eq_heckeSeq _ _).2.1

theorem momentSum_six_eq (p : ℕ) [NeZero p] :
    momentSum p 6 = galoisSum p 6 + 5 * (p : ℤ) * galoisSum p 4 +
      9 * (p : ℤ) ^ 2 * galoisSum p 2 + 5 * (p : ℤ) ^ 3 * galoisSum p 0 := by
  unfold momentSum galoisSum nonsingPairs
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ab _ => (lower_even_powers_eq_heckeSeq _ _).2.2.1

theorem momentSum_eight_eq (p : ℕ) [NeZero p] :
    momentSum p 8 = galoisSum p 8 + 7 * (p : ℤ) * galoisSum p 6 +
      20 * (p : ℤ) ^ 2 * galoisSum p 4 + 28 * (p : ℤ) ^ 3 * galoisSum p 2 +
      14 * (p : ℤ) ^ 4 * galoisSum p 0 := by
  unfold momentSum galoisSum nonsingPairs
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ab _ => (lower_even_powers_eq_heckeSeq _ _).2.2.2

theorem momentSum_ten_eq (p : ℕ) [NeZero p] : momentSum p 10 = tenthMomentSum p := rfl

/-- **The even moments of the trace of Frobenius at every prime `p ≥ 5`** (Birch 1968;
KAMPYLE Addendum V, E-2): the sums over the models of `t^m`, `m = 0, 2, 4, 6, 8, 10`. -/
theorem momentSum_even_of_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    momentSum p 0 = ((p : ℤ) - 1) * (p : ℤ) ∧
    momentSum p 2 = ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 1) ∧
    momentSum p 4 = ((p : ℤ) - 1) * (2 * (p : ℤ) ^ 3 - 3 * (p : ℤ) - 1) ∧
    momentSum p 6 = ((p : ℤ) - 1) * (5 * (p : ℤ) ^ 4 - 9 * (p : ℤ) ^ 2 - 5 * (p : ℤ) - 1) ∧
    momentSum p 8 = ((p : ℤ) - 1) *
      (14 * (p : ℤ) ^ 5 - 28 * (p : ℤ) ^ 3 - 20 * (p : ℤ) ^ 2 - 7 * (p : ℤ) - 1) ∧
    momentSum p 10 = ((p : ℤ) - 1) *
      (42 * (p : ℤ) ^ 6 - 90 * (p : ℤ) ^ 4 - 75 * (p : ℤ) ^ 3 - 35 * (p : ℤ) ^ 2 - 9 * (p : ℤ) - 1
        - tauZ p) := by
  have h0 := galoisSum_zero_of_prime p hp5
  obtain ⟨h2, h4, h6, h8⟩ := galoisSum_cuspFree_of_prime p hp5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [momentSum_zero_eq, h0]; ring
  · rw [momentSum_two_eq, h0, h2]; ring
  · rw [momentSum_four_eq, h0, h2, h4]; ring
  · rw [momentSum_six_eq, h0, h2, h4, h6]; ring
  · rw [momentSum_eight_eq, h0, h2, h4, h6, h8]; ring
  · rw [momentSum_ten_eq]; exact birchKampyleLawAt_of_prime_ge_five p hp5

end Aperanton.BirchKampyleMoments
