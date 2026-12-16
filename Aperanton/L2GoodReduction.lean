/-
  Aperanton/L2GoodReduction.lean

  COMPLETING L2 TO GOOD REDUCTION AND DEGREE NON-RISE UNDER REDUCTION (L2-SCALE, L2-QUAD, AND L3-DEG).

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md
  (section 29.2, staked at 30749df5b4 strictly before repository code).  Seat agy-r2, 2026-11-17.
  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES.
    LQ1  `normSq_eq_of_quadratic_neg_disc` and `isIntegral_jInv_of_quadratic`: for `ω : ℂ`, `t : ℤ`, `p : ℕ` with
         `t ^ 2 < 4 * p` and `ω ^ 2 - t * ω + p = 0`, `Complex.normSq ω = p`; hence for any `PeriodPair` `L` with
         `ω · L.lattice ⊆ L.lattice` and `p` prime, `1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)` is integral over `ℤ`
         (closing the quadratic-norm gap noted in Section 26.1 of `III-THE-LANGLANDS-KERNEL`).
    LQ2  `mem_valuationSubring_of_isIntegral_int`: every element `x : K` integral over `ℤ` lies in every valuation
         subring `A : ValuationSubring K`.
    LQ3  `exists_scale_good_of_j_mem` and `exists_scale_good_of_integral_j`: over any algebraically closed field `K`
         and valuation subring `A` in which `2` and `3` are units, every nonsingular short Weierstrass pair `(a₀, b₀)`
         whose `j`-invariant `1728 * (4 a₀³) / (4 a₀³ + 27 b₀²)` lies in `A` (in particular, is integral over `ℤ`) admits
         `u ∈ Kˣ` such that `a = u ^ 4 * a₀ ∈ A`, `b = u ^ 6 * b₀ ∈ A`, and `Good A ⟨a, ha⟩ ⟨b, hb⟩` holds with
         `4 a³ + 27 b² = 1` (closing the scaling-to-good-reduction node of `L2`, Section 26.1 & 28).
    LD1  `uDeg_red_resG_le` and `eq_of_le_of_mul_eq_sq`: along `resG A`, the degree of a reduced twist point never rises:
           `uDeg (residue A a) (residue A b) (f.map (residue A)) (red_twist P) ≤ uDeg (a : K) (b : K) (f.map A.subtype) P`,
         and whenever a dual pair satisfies `x ≤ d`, `y ≤ d`, and `x * y = d ^ 2` (`0 < d`), `x = d ∧ y = d` (`I-deg` squeeze).

  Textbook mathematics (Deuring 1941, Serre–Tate 1968), W = 0: the claim is the build.
-/

module

public import Mathlib
public import Aperanton.SingularLattice
public import Aperanton.GaussValuation

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.L2GoodReduction

open IsLocalRing Polynomial Aperanton.ReductionOfPoints Aperanton.TwistDegree Aperanton.GaussValuation
open Aperanton.SingularLattice

noncomputable section

/-! ### LQ1: `ω² - tω + p = 0` (`t² < 4p`) implies `Complex.normSq ω = p` and integrality of `j(Λ)` -/

/-- **LQ1a.** Any complex root `ω` of `ω² - tω + n = 0` with `t² < 4n` satisfies `Complex.normSq ω = n`
and `ω.re = t / 2`, `ω.im ≠ 0`. -/
theorem normSq_eq_of_quadratic_neg_disc {ω : ℂ} {t : ℤ} {n : ℕ}
    (hdisc : t ^ 2 < 4 * (n : ℤ))
    (hquad : ω ^ 2 - (t : ℂ) * ω + (n : ℂ) = 0) :
    Complex.normSq ω = (n : ℝ) ∧ ω.im ≠ 0 := by
  have him0 : (ω ^ 2 - (t : ℂ) * ω + (n : ℂ)).im = 0 := by rw [hquad, Complex.zero_im]
  have hre0 : (ω ^ 2 - (t : ℂ) * ω + (n : ℂ)).re = 0 := by rw [hquad, Complex.zero_re]
  rw [sq] at him0 hre0
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.natCast_im, zero_mul, add_zero,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re, sub_zero] at him0 hre0
  have hdiscR : (t : ℝ) ^ 2 < 4 * (n : ℝ) := by exact_mod_cast hdisc
  have hy_ne : ω.im ≠ 0 := by
    intro hy0
    rw [hy0] at hre0
    have hpos : 0 < (2 * ω.re - (t : ℝ)) ^ 2 + (4 * (n : ℝ) - (t : ℝ) ^ 2) := by
      have : 0 ≤ (2 * ω.re - (t : ℝ)) ^ 2 := sq_nonneg _
      linarith
    linarith
  have h2x : 2 * ω.re - (t : ℝ) = 0 := by
    have hfac : ω.im * (2 * ω.re - (t : ℝ)) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hy_ne
  refine ⟨?_, hy_ne⟩
  have hx_re : ω.re = (t : ℝ) / 2 := by linarith
  rw [Complex.normSq_apply]
  rw [hx_re] at hre0 ⊢
  nlinarith

/-- **LQ1b.** Direct quadratic-order corollary of `SingularLattice.isIntegral_jInv_of_mul`:
if `ω · L.lattice ⊆ L.lattice` and `ω² - tω + p = 0` with `t² < 4p` (`p` prime), then
`1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)` is integral over `ℤ`. -/
theorem isIntegral_jInv_of_quadratic (L : PeriodPair) {p : ℕ} [Fact p.Prime] {t : ℤ} {ω : ℂ}
    (hdisc : t ^ 2 < 4 * (p : ℤ))
    (hquad : ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0)
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) :
    IsIntegral ℤ (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)) :=
  isIntegral_jInv_of_mul L hω (normSq_eq_of_quadratic_neg_disc hdisc hquad).1

/-! ### LQ2 & LQ3: Valuation subrings are integrally closed and integral `j` scales to `Good` reduction -/

section GoodScale

variable {K : Type*} [Field K]

/-- Every power `x ^ m ∈ A` (`0 < m`) in a valuation subring forces `x ∈ A`. -/
theorem mem_of_pow_mem (A : ValuationSubring K) {x : K} {m : ℕ} (hm : 0 < m) (hpow : x ^ m ∈ A) :
    x ∈ A := by
  by_contra hx_not
  have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ zero_mem A)
  have hinv_mem : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hx_not
  let u : A := ⟨x⁻¹, hinv_mem⟩
  have hu_nu : ¬ IsUnit u := by
    intro hU
    obtain ⟨v, hv⟩ := hU.exists_right_inv
    have hv_eq : x⁻¹ * (v : K) = 1 := congrArg Subtype.val hv
    have hxv : x = (v : K) := by
      calc x = x * (x⁻¹ * (v : K)) := by rw [hv_eq, mul_one]
        _ = (x * x⁻¹) * (v : K) := by ring
        _ = (v : K) := by rw [mul_inv_cancel₀ hx0, one_mul]
    exact hx_not (hxv ▸ v.2)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine hu_nu (IsUnit.of_mul_eq_one (u ^ k * ⟨x ^ (k + 1), hpow⟩) ?_)
  apply Subtype.ext
  push_cast [u]
  have h1 : x⁻¹ * (x⁻¹) ^ k = (x⁻¹) ^ (k + 1) := by rw [pow_succ']
  calc x⁻¹ * ((x⁻¹) ^ k * x ^ (k + 1))
      = (x⁻¹ * (x⁻¹) ^ k) * x ^ (k + 1) := by ring
    _ = (x⁻¹ * x) ^ (k + 1) := by rw [h1, ← mul_pow]
    _ = 1 := by rw [inv_mul_cancel₀ hx0, one_pow]

/-- **LQ2.** Every element of `K` integral over `ℤ` belongs to every valuation subring `A : ValuationSubring K`. -/
theorem mem_valuationSubring_of_isIntegral_int (A : ValuationSubring K) {x : K} (hx : IsIntegral ℤ x) :
    x ∈ A := by
  by_contra hx_not
  have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ zero_mem A)
  have hinv_mem : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hx_not
  let u : A := ⟨x⁻¹, hinv_mem⟩
  have hu_nu : ¬ IsUnit u := by
    intro hU
    obtain ⟨v, hv⟩ := hU.exists_right_inv
    have hv_eq : x⁻¹ * (v : K) = 1 := congrArg Subtype.val hv
    have hxv : x = (v : K) := by
      calc x = x * (x⁻¹ * (v : K)) := by rw [hv_eq, mul_one]
        _ = (x * x⁻¹) * (v : K) := by ring
        _ = (v : K) := by rw [mul_inv_cancel₀ hx0, one_mul]
    exact hx_not (hxv ▸ v.2)
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  set n := P.natDegree
  have hn_pos : 0 < n := by
    by_contra hn0
    have hd0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd0, Polynomial.eval₂_one] at hP_eval
    exact one_ne_zero hP_eval
  -- Multiply `P(x) = 0` by `(x⁻¹)^n` in `K`:
  have hsum_K : (1 : K) + ∑ i ∈ Finset.range n, (P.coeff i : K) * (x⁻¹) ^ (n - i) = 0 := by
    have hev : P.eval₂ (algebraMap ℤ K) x =
        ∑ i ∈ Finset.range n.succ, (algebraMap ℤ K) (P.coeff i) * x ^ i :=
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ K) (Nat.lt_succ_self n) x
    rw [hP_eval, Finset.sum_range_succ, show P.coeff n = 1 from hP_monic.coeff_natDegree,
      map_one, one_mul, add_comm] at hev
    have hmul := congrArg (· * (x⁻¹) ^ n) hev.symm
    simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
    have h1 : x ^ n * (x⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    rw [h1] at hmul
    rw [← hmul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hsplit : (x⁻¹) ^ n = (x⁻¹) ^ i * (x⁻¹) ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hxi : x ^ i * (x⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    rw [eq_intCast (algebraMap ℤ K), hsplit]
    exact (calc (P.coeff i : K) * x ^ i * ((x⁻¹) ^ i * (x⁻¹) ^ (n - i))
        = (P.coeff i : K) * (x ^ i * (x⁻¹) ^ i) * (x⁻¹) ^ (n - i) := by ring
      _ = (P.coeff i : K) * (x⁻¹) ^ (n - i) := by rw [hxi, mul_one]).symm
  -- Lift to `A` and note `u` divides `-1`:
  let S : A := ∑ i ∈ Finset.range n, (P.coeff i : A) * u ^ (n - i - 1)
  have h1A : (1 : A) + u * S = 0 := by
    apply Subtype.ext
    push_cast [S, u]
    rw [Finset.mul_sum]
    have hterm : (∑ i ∈ Finset.range n, x⁻¹ * ((P.coeff i : K) * (x⁻¹) ^ (n - i - 1))) =
        ∑ i ∈ Finset.range n, (P.coeff i : K) * (x⁻¹) ^ (n - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hpos : 0 < n - i := by have := Finset.mem_range.mp hi; omega
      have hpow : (x⁻¹) ^ (n - i) = x⁻¹ * (x⁻¹) ^ (n - i - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ']
        rfl
      rw [hpow]; ring
    rw [hterm]
    exact hsum_K
  exact hu_nu (IsUnit.of_mul_eq_one (-S) (by linear_combination -h1A))

/-- **LQ3a (`exists_scale_good_of_j_mem`).** Over an algebraically closed field `K` and valuation subring `A` where
`2` and `3` are units, any nonsingular Weierstrass pair `(a₀, b₀)` whose `j`-invariant
`1728 * (4 a₀³) / (4 a₀³ + 27 b₀²)` lies in `A` scales by `u ∈ Kˣ` (`u¹² = (4 a₀³ + 27 b₀²)⁻¹`) to an integral pair
`(u⁴ a₀, u⁶ b₀)` in `A × A` with discriminant `1` (hence `Good A`). -/
theorem exists_scale_good_of_j_mem [IsAlgClosed K] (A : ValuationSubring K)
    (h2 : IsUnit (2 : A)) (h3 : IsUnit (3 : A))
    {a₀ b₀ : K} (hΔ₀ : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0)
    (hj : 1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2) ∈ A) :
    ∃ (u : Kˣ) (a b : A),
      (a : K) = (u : K) ^ 4 * a₀ ∧
      (b : K) = (u : K) ^ 6 * b₀ ∧
      4 * a ^ 3 + 27 * b ^ 2 = 1 ∧
      Good A a b := by
  set Δ₀ : K := 4 * a₀ ^ 3 + 27 * b₀ ^ 2
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq Δ₀⁻¹ (by decide : 0 < 12)
  have hu₀_ne : u₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 12 ≠ 0)] at hu₀
    exact (inv_ne_zero hΔ₀) hu₀.symm
  set aK : K := u₀ ^ 4 * a₀
  set bK : K := u₀ ^ 6 * b₀
  have hdisc1 : 4 * aK ^ 3 + 27 * bK ^ 2 = 1 := by
    calc 4 * (u₀ ^ 4 * a₀) ^ 3 + 27 * (u₀ ^ 6 * b₀) ^ 2
        = u₀ ^ 12 * Δ₀ := by dsimp [Δ₀]; ring
      _ = Δ₀⁻¹ * Δ₀ := by rw [hu₀]
      _ = 1 := inv_mul_cancel₀ hΔ₀
  have hj_eq : (6912 : K) * aK ^ 3 = 1728 * (4 * a₀ ^ 3) / Δ₀ := by
    calc (6912 : K) * (u₀ ^ 4 * a₀) ^ 3
        = 1728 * (4 * a₀ ^ 3) * u₀ ^ 12 := by ring
      _ = 1728 * (4 * a₀ ^ 3) / Δ₀ := by rw [hu₀, div_eq_mul_inv]
  have h6912_unit : IsUnit (6912 : A) := by
    rw [show (6912 : A) = (2 : A) ^ 8 * (3 : A) ^ 3 by norm_num]
    exact (h2.pow 8).mul (h3.pow 3)
  have h27_unit : IsUnit (27 : A) := by
    rw [show (27 : A) = (3 : A) ^ 3 by norm_num]
    exact h3.pow 3
  have ha3_mem : aK ^ 3 ∈ A := by
    obtain ⟨v6912, hv6912⟩ := h6912_unit.exists_left_inv
    have hvK : (v6912 : K) * 6912 = 1 := by
      have := congrArg Subtype.val hv6912
      push_cast at this
      exact this
    have heq : aK ^ 3 = (v6912 : K) * (1728 * (4 * a₀ ^ 3) / Δ₀) := by
      rw [← hj_eq, ← mul_assoc, hvK, one_mul]
    rw [heq]
    exact mul_mem v6912.2 hj
  have ha_mem : aK ∈ A := mem_of_pow_mem A (by decide : 0 < 3) ha3_mem
  have hb2_mem : bK ^ 2 ∈ A := by
    obtain ⟨v27, hv27⟩ := h27_unit.exists_left_inv
    have hvK : (v27 : K) * 27 = 1 := by
      have := congrArg Subtype.val hv27
      push_cast at this
      exact this
    have h27b2_mem : 27 * bK ^ 2 ∈ A := by
      have heq : 27 * bK ^ 2 = 1 - 4 * aK ^ 3 := by linear_combination hdisc1
      rw [heq]
      exact sub_mem (one_mem A) (mul_mem (natCast_mem A 4) ha3_mem)
    have heq : bK ^ 2 = (v27 : K) * (27 * bK ^ 2) := by
      rw [← mul_assoc, hvK, one_mul]
    rw [heq]
    exact mul_mem v27.2 h27b2_mem
  have hb_mem : bK ∈ A := mem_of_pow_mem A (by decide : 0 < 2) hb2_mem
  let aA : A := ⟨aK, ha_mem⟩
  let bA : A := ⟨bK, hb_mem⟩
  have hdiscA : 4 * aA ^ 3 + 27 * bA ^ 2 = 1 := Subtype.ext (by push_cast [aA, bA]; exact hdisc1)
  exact ⟨Units.mk0 u₀ hu₀_ne, aA, bA, rfl, rfl, hdiscA, ⟨h2, hdiscA ▸ isUnit_one⟩⟩

/-- **LQ3a-converse (`j_mem_of_exists_scale_good`).** Conversely, over any field `K` and valuation subring `A`,
if `(a₀, b₀)` scales by `u ∈ Kˣ` to `(a, b) ∈ A × A` satisfying `Good A a b`, then `1728 * (4 a₀³) / (4 a₀³ + 27 b₀²) ∈ A`. -/
theorem j_mem_of_exists_scale_good (A : ValuationSubring K) {a₀ b₀ : K} {u : Kˣ} {a b : A}
    (ha : (a : K) = (u : K) ^ 4 * a₀) (hb : (b : K) = (u : K) ^ 6 * b₀) (hg : Good A a b) :
    1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2) ∈ A := by
  obtain ⟨vΔ, hvΔ⟩ := hg.hΔ.exists_right_inv
  have hvΔ_K : (4 * (a : K) ^ 3 + 27 * (b : K) ^ 2) * (vΔ : K) = 1 := by
    have := congrArg Subtype.val hvΔ
    push_cast at this
    exact this
  have hΔ_scale : 4 * (a : K) ^ 3 + 27 * (b : K) ^ 2 = (u : K) ^ 12 * (4 * a₀ ^ 3 + 27 * b₀ ^ 2) := by
    rw [ha, hb]; ring
  have hΔ₀_ne : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 := fun h0 ↦ by
    rw [hΔ_scale, h0, mul_zero, zero_mul] at hvΔ_K
    exact zero_ne_one hvΔ_K
  have hj_K : 1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2) =
      1728 * (4 * (a : K) ^ 3) * (vΔ : K) := by
    rw [div_eq_iff hΔ₀_ne, ha]
    calc 1728 * (4 * a₀ ^ 3)
        = 1728 * (4 * a₀ ^ 3) * 1 := (mul_one _).symm
      _ = 1728 * (4 * a₀ ^ 3) * (((u : K) ^ 12 * (4 * a₀ ^ 3 + 27 * b₀ ^ 2)) * (vΔ : K)) := by
          rw [← hΔ_scale, hvΔ_K]
      _ = 1728 * (4 * ((u : K) ^ 4 * a₀) ^ 3) * (vΔ : K) * (4 * a₀ ^ 3 + 27 * b₀ ^ 2) := by ring
  rw [hj_K]
  exact mul_mem (mul_mem (natCast_mem A 1728) (mul_mem (natCast_mem A 4) (pow_mem a.2 3))) vΔ.2

/-- **LQ3-iff (`exists_scale_good_iff_j_mem`).** Over an algebraically closed field `K` and valuation subring `A`
with `2, 3 ∈ Aˣ`, a nonsingular pair `(a₀, b₀)` scales to `Good A` if and only if its `j`-invariant lies in `A`. -/
theorem exists_scale_good_iff_j_mem [IsAlgClosed K] (A : ValuationSubring K)
    (h2 : IsUnit (2 : A)) (h3 : IsUnit (3 : A))
    {a₀ b₀ : K} (hΔ₀ : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0) :
    (∃ (u : Kˣ) (a b : A), (a : K) = (u : K) ^ 4 * a₀ ∧ (b : K) = (u : K) ^ 6 * b₀ ∧ Good A a b) ↔
      1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2) ∈ A := by
  constructor
  · rintro ⟨u, a, b, ha, hb, hg⟩
    exact j_mem_of_exists_scale_good A ha hb hg
  · intro hj
    obtain ⟨u, a, b, ha, hb, _, hg⟩ := exists_scale_good_of_j_mem A h2 h3 hΔ₀ hj
    exact ⟨u, a, b, ha, hb, hg⟩

/-- **LQ3b (`exists_scale_good_of_integral_j`).** Specializing `LQ3a` to `IsIntegral ℤ j`:
any curve over an algebraically closed field `K` (such as `ℂ` or `AlgebraicClosure ℚ`) whose `j`-invariant is integral
over `ℤ` scales to good reduction over every valuation subring `A` of residue characteristic `≠ 2, 3`. -/
theorem exists_scale_good_of_integral_j [IsAlgClosed K] (A : ValuationSubring K)
    (h2 : IsUnit (2 : A)) (h3 : IsUnit (3 : A))
    {a₀ b₀ : K} (hΔ₀ : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0)
    (hj : IsIntegral ℤ (1728 * (4 * a₀ ^ 3) / (4 * a₀ ^ 3 + 27 * b₀ ^ 2))) :
    ∃ (u : Kˣ) (a b : A),
      (a : K) = (u : K) ^ 4 * a₀ ∧
      (b : K) = (u : K) ^ 6 * b₀ ∧
      4 * a ^ 3 + 27 * b ^ 2 = 1 ∧
      Good A a b :=
  exists_scale_good_of_j_mem A h2 h3 hΔ₀ (mem_valuationSubring_of_isIntegral_int A hj)

/-- **LQ3c (`exists_scale_good_of_cm_lattice`).** Complete `L2` chain on `ℂ`: for any `PeriodPair` `L` with
`ω · L.lattice ⊆ L.lattice` and `ω² - tω + p = 0` (`t² < 4p`, `p` prime), and any valuation subring `A : ValuationSubring ℂ`
in which `2` and `3` are units, the Weierstrass curve `y² = x³ - (g₂/4)x - g₃/4` of `L` scales by `u ∈ ℂˣ` to
`Good A a b` with discriminant `1`. -/
theorem exists_scale_good_of_cm_lattice (L : PeriodPair) {p : ℕ} [Fact p.Prime] {t : ℤ} {ω : ℂ}
    (hdisc : t ^ 2 < 4 * (p : ℤ))
    (hquad : ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0)
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice)
    (A : ValuationSubring ℂ) (h2 : IsUnit (2 : A)) (h3 : IsUnit (3 : A)) :
    ∃ (u : ℂˣ) (a b : A),
      (a : ℂ) = (u : ℂ) ^ 4 * (-L.g₂ / 4) ∧
      (b : ℂ) = (u : ℂ) ^ 6 * (-L.g₃ / 4) ∧
      4 * a ^ 3 + 27 * b ^ 2 = 1 ∧
      Good A a b := by
  have hL_disc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    rcases lt_or_gt_of_ne (Aperanton.LatticeEisenstein.im_ratio_ne_zero L) with hneg | hpos
    · have h := Aperanton.LatticeEisenstein.disc_ne_zero (Aperanton.LatticeEisenstein.swap L)
        (Aperanton.LatticeEisenstein.im_swap_pos L hneg)
      rwa [Aperanton.LatticeEisenstein.g₂_swap, Aperanton.LatticeEisenstein.g₃_swap] at h
    · exact Aperanton.LatticeEisenstein.disc_ne_zero L hpos
  have hΔ₀ : 4 * (-L.g₂ / 4) ^ 3 + 27 * (-L.g₃ / 4) ^ 2 ≠ 0 := by
    have hfac : 4 * (-L.g₂ / 4) ^ 3 + 27 * (-L.g₃ / 4) ^ 2 = -(L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / 16 := by ring
    rw [hfac]
    exact div_ne_zero (neg_ne_zero.mpr hL_disc) (by norm_num)
  have hj_eq : 1728 * (4 * (-L.g₂ / 4) ^ 3) / (4 * (-L.g₂ / 4) ^ 3 + 27 * (-L.g₃ / 4) ^ 2) =
      1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
    have hnum : 1728 * (4 * (-L.g₂ / 4) ^ 3) = -(1728 * L.g₂ ^ 3) / 16 := by ring
    have hden : 4 * (-L.g₂ / 4) ^ 3 + 27 * (-L.g₃ / 4) ^ 2 = -(L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / 16 := by ring
    rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (16 : ℂ) ≠ 0), neg_div_neg_eq]
  refine exists_scale_good_of_integral_j A h2 h3 hΔ₀ ?_
  rw [hj_eq]
  exact isIntegral_jInv_of_quadratic L hdisc hquad hω

end GoodScale

/-! ### LD1: Degree of a reduced twist point does not rise (`uDeg (red resG P) ≤ uDeg P`), and dual degree squeeze -/

section DegreeReduction

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- For any fraction `G / H` in `RatFunc F` (`H ≠ 0`), `max(num.natDegree, denom.natDegree) ≤ max(G.natDegree, H.natDegree)`. -/
theorem max_num_denom_le_natDegree {F : Type*} [Field F] (G H : F[X]) (hH : H ≠ 0) :
    max (algebraMap F[X] (RatFunc F) G / algebraMap F[X] (RatFunc F) H).num.natDegree
        (algebraMap F[X] (RatFunc F) G / algebraMap F[X] (RatFunc F) H).denom.natDegree ≤
      max G.natDegree H.natDegree := by
  set q := algebraMap F[X] (RatFunc F) G / algebraMap F[X] (RatFunc F) H
  by_cases hG : G = 0
  · subst hG
    have hq0 : q = 0 := by dsimp [q]; rw [map_zero, zero_div]
    rw [hq0, RatFunc.num_zero, RatFunc.denom_zero, natDegree_zero, natDegree_one, max_self]
    exact Nat.zero_le _
  · have hq_ne : q ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hG) (RatFunc.algebraMap_ne_zero hH)
    have hnum_ne : q.num ≠ 0 := RatFunc.num_ne_zero hq_ne
    have hden_ne : q.denom ≠ 0 := q.denom_ne_zero
    have heq : algebraMap F[X] (RatFunc F) q.num / algebraMap F[X] (RatFunc F) q.denom = q :=
      RatFunc.num_div_denom q
    have hcross : q.num * H = G * q.denom := by
      apply RatFunc.algebraMap_injective F
      simp only [map_mul]
      exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero hden_ne) (RatFunc.algebraMap_ne_zero hH)).mp heq
    have hdvd_den : q.denom ∣ H :=
      q.isCoprime_num_denom.symm.dvd_of_dvd_mul_left (Dvd.intro_left G hcross.symm)
    have hdvd_num : q.num ∣ G :=
      q.isCoprime_num_denom.dvd_of_dvd_mul_right (Dvd.intro H hcross)
    exact max_le
      ((Polynomial.natDegree_le_of_dvd hdvd_num hG).trans (le_max_left _ _))
      ((Polynomial.natDegree_le_of_dvd hdvd_den hH).trans (le_max_right _ _))

/-- Transport a point across equal curves `C₁ = C₂`. -/
def castCurvePoint {F : Type*} [Field F] {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂) :
    C₁.Point → C₂.Point :=
  h ▸ id

theorem castCurvePoint_zero {F : Type*} [Field F] {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂) :
    castCurvePoint h 0 = 0 := by
  subst h; rfl

theorem castCurvePoint_some {F : Type*} [Field F] {C₁ C₂ : WeierstrassCurve.Affine F} (h : C₁ = C₂)
    {x y : F} (hns : C₁.Nonsingular x y) :
    ∃ hns' : C₂.Nonsingular x y, castCurvePoint h (.some x y hns) = .some x y hns' := by
  subst h; exact ⟨hns, rfl⟩

/-- **LD1a (`uDeg_red_resG_le`).** Under good reduction along `resG A`, the degree `uDeg` of a twist point never rises. -/
theorem uDeg_red_resG_le
    {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic)
    (P : (curveK (gaussSubring A) (polyG A (C a * f ^ 2)) (polyG A (C b * f ^ 3))).Point) :
    uDeg (residue A a) (residue A b) (f.map (residue A))
        (castCurvePoint (curveAlong_resG_twist a b f) (red (resG A) (good_twist hg f hf) P)) ≤
      uDeg (a : K) (b : K) (f.map A.subtype) (castCurvePoint (curveK_eq_twist a b f) P) := by
  classical
  by_cases hred0 : red (resG A) (good_twist hg f hf) P = 0
  · rw [hred0, castCurvePoint_zero (curveAlong_resG_twist a b f), uDeg_zero]
    exact Nat.zero_le _
  · obtain ⟨X, Y, hXY, rfl, hX_mem⟩ := exists_of_red_ne_zero (resG A) (good_twist hg f hf) hred0
    have hf_unit : IsUnit (polyG A f) := isUnit_polyG A f (by rw [rho_apply]; exact (hf.map _).ne_zero)
    obtain ⟨vf, hvf⟩ := hf_unit.exists_right_inv
    have hf_emb : iota A f ≠ 0 := iota_ne_zero A (by rw [rho_apply]; exact (hf.map _).ne_zero)
    have hvf_eq : (vf : RatFunc K) = (iota A f)⁻¹ := by
      have h1 : iota A f * (vf : RatFunc K) = 1 := congrArg Subtype.val hvf
      exact mul_left_cancel₀ hf_emb (h1.trans (mul_inv_cancel₀ hf_emb).symm)
    -- `u = X / iota A f` belongs to `gaussSubring A`, and `resG A u = resG A X / emb (f.map (residue A))`:
    let uG : gaussSubring A := ⟨X, hX_mem⟩ * vf
    have huG_val : (uG : RatFunc K) = X / iota A f := by
      change X * (vf : RatFunc K) = X / iota A f
      rw [hvf_eq, div_eq_mul_inv]
    have hEqXY : (curveK (gaussSubring A) (polyG A (C a * f ^ 2)) (polyG A (C b * f ^ 3))).Equation X Y :=
      And.left hXY
    by_cases hu0 : (uG : RatFunc K) = 0
    · have huG0 : uG = 0 := Subtype.ext hu0
      have hresX0 : resG A ⟨X, hX_mem⟩ = 0 := by
        have hmul1 : ⟨X, hX_mem⟩ = uG * polyG A f := Subtype.ext (by
          change X = (uG : RatFunc K) * iota A f
          rw [huG_val, div_mul_cancel₀ _ hf_emb])
        rw [hmul1, huG0, zero_mul, map_zero]
      have hns_red := nonsingular_res (resG A) (good_twist hg f hf)
        (x := ⟨X, hX_mem⟩) (y := ⟨Y, y_mem_of_x_mem hEqXY hX_mem⟩) hEqXY
      have hred_eq := red_some_eq (resG A) (good_twist hg f hf) hXY
        ⟨X, hX_mem⟩ ⟨Y, y_mem_of_x_mem hEqXY hX_mem⟩ rfl rfl hns_red
      rw [hred_eq]
      obtain ⟨h', hc_red⟩ := castCurvePoint_some (curveAlong_resG_twist a b f) hns_red
      rw [hc_red]
      change max (resG A ⟨X, hX_mem⟩ / algebraMap _ _ (f.map (residue A))).num.natDegree
          (resG A ⟨X, hX_mem⟩ / algebraMap _ _ (f.map (residue A))).denom.natDegree ≤ _
      rw [hresX0]
      simp [zero_div, RatFunc.num_zero, RatFunc.denom_zero]
    · -- Nonzero `u = X / iota A f`: use `exists_primitive` on `u.num` and `u.denom`!
      set u : RatFunc K := X / iota A f
      have hu_ne : u ≠ 0 := by rwa [← huG_val]
      obtain ⟨c, P', hc0, nP, eP⟩ := exists_primitive A u.num (RatFunc.num_ne_zero hu_ne)
      obtain ⟨d, Q', hd0, nQ, eQ⟩ := exists_primitive A u.denom u.denom_ne_zero
      have hdegP' : u.num.natDegree = P'.natDegree := by
        rw [eP, Polynomial.natDegree_C_mul hc0,
          Polynomial.natDegree_map_eq_of_injective (fun x y h ↦ Subtype.ext h)]
      have hdegQ' : u.denom.natDegree = Q'.natDegree := by
        rw [eQ, Polynomial.natDegree_C_mul hd0,
          Polynomial.natDegree_map_eq_of_injective (fun x y h ↦ Subtype.ext h)]
      have hiP : iota A P' ≠ 0 := iota_ne_zero A nP
      have hiQ : iota A Q' ≠ 0 := iota_ne_zero A nQ
      have hu_frac : RatFunc.C c * iota A P' / (RatFunc.C d * iota A Q') = u := by
        have hr' := RatFunc.num_div_denom u
        rw [eP, eQ, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C] at hr'
        exact hr'
      -- Show `c / d ∈ A`: if `(c / d)⁻¹ ∈ maximalIdeal A`, then `uG` could not have `u * iota Q' = C(c/d) * iota P'` in `A`!
      have hcd_mem : c / d ∈ A := by
        by_contra hnot
        have hinv_mem : (c / d)⁻¹ ∈ A := (A.mem_or_inv_mem (c / d)).resolve_left hnot
        let w : A := ⟨(c / d)⁻¹, hinv_mem⟩
        have hw_nu : ¬ IsUnit w := by
          intro hU; obtain ⟨v, hv⟩ := hU.exists_right_inv
          have hv_eq : (c / d)⁻¹ * (v : K) = 1 := congrArg Subtype.val hv
          have hcd_ne : c / d ≠ 0 := div_ne_zero hc0 hd0
          have heq : c / d = (v : K) := by
            calc c / d = (c / d) * ((c / d)⁻¹ * (v : K)) := by rw [hv_eq, mul_one]
              _ = ((c / d) * (c / d)⁻¹) * (v : K) := by ring
              _ = (v : K) := by rw [mul_inv_cancel₀ hcd_ne, one_mul]
          exact hnot (heq ▸ v.2)
        have hres_w0 : residue A w = 0 := (residue_eq_zero_iff w).mpr ((mem_maximalIdeal w).mpr hw_nu)
        have hrel_G : polyG A P' = polyG A (C w * Q') * uG := by
          apply Subtype.ext
          rw [MulMemClass.coe_mul, coe_polyG, coe_polyG, huG_val, ← hu_frac, iota_C_mk_mul]
          have hd_C : RatFunc.C d ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr hd0
          have hc_C : RatFunc.C c ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr hc0
          rw [map_inv₀, map_div₀]
          field_simp [hd_C, hc_C, hiQ]
        have hunitP : IsUnit (polyG A P') := isUnit_polyG A P' nP
        rw [hrel_G] at hunitP
        have hunit_wQ : IsUnit (polyG A (C w * Q')) := isUnit_of_mul_isUnit_left hunitP
        have hrho0 : rho A (C w * Q') = 0 := by rw [map_mul, rho_apply, Polynomial.map_C, hres_w0, C_0, zero_mul]
        exact not_isUnit_polyG A (C w * Q') hrho0 hunit_wQ
      let cdA : A := ⟨c / d, hcd_mem⟩
      have huG_rel : (uG : RatFunc K) * iota A Q' = iota A (C cdA * P') := by
        rw [huG_val, ← hu_frac, iota_C_mk_mul, map_div₀]
        have hd_C : RatFunc.C d ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr hd0
        field_simp [hd_C, hiQ]
      have hres_uG : resG A uG =
          algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A (C cdA * P')) /
            algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A Q') :=
        resG_apply A uG nQ huG_rel
      -- Relate `resG A ⟨X, hX_mem⟩ / emb (f.map (residue A))` to `resG A uG`:
      have hX_eq_uGf : (⟨X, hX_mem⟩ : gaussSubring A) = uG * polyG A f := Subtype.ext (by
        rw [MulMemClass.coe_mul, huG_val, coe_polyG, div_mul_cancel₀ _ hf_emb])
      have hres_div : resG A ⟨X, hX_mem⟩ /
          algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (f.map (residue A)) = resG A uG := by
        rw [hX_eq_uGf, map_mul, resG_polyG, rho_apply]
        exact mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (hf.map _).ne_zero)
      have hns_red := nonsingular_res (resG A) (good_twist hg f hf)
        (x := ⟨X, hX_mem⟩) (y := ⟨Y, y_mem_of_x_mem hEqXY hX_mem⟩) hEqXY
      have hred_eq := red_some_eq (resG A) (good_twist hg f hf) hXY
        ⟨X, hX_mem⟩ ⟨Y, y_mem_of_x_mem hEqXY hX_mem⟩ rfl rfl hns_red
      rw [hred_eq]
      obtain ⟨h', hc_red⟩ := castCurvePoint_some (curveAlong_resG_twist a b f) hns_red
      obtain ⟨hK, hc_P⟩ := castCurvePoint_some (curveK_eq_twist a b f) hXY
      rw [hc_red, hc_P]
      change max (resG A ⟨X, hX_mem⟩ / algebraMap _ _ (f.map (residue A))).num.natDegree
          (resG A ⟨X, hX_mem⟩ / algebraMap _ _ (f.map (residue A))).denom.natDegree ≤
        max (X / algebraMap _ _ (f.map A.subtype)).num.natDegree
          (X / algebraMap _ _ (f.map A.subtype)).denom.natDegree
      have hmap_sub : algebraMap K[X] (RatFunc K) (f.map A.subtype) = iota A f := rfl
      rw [hres_div, hres_uG, hmap_sub]
      calc max (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A (C cdA * P')) /
                algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A Q')).num.natDegree
              (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A (C cdA * P')) /
                algebraMap (ResidueField A)[X] (RatFunc (ResidueField A)) (rho A Q')).denom.natDegree
          ≤ max (rho A (C cdA * P')).natDegree (rho A Q').natDegree :=
            max_num_denom_le_natDegree _ _ nQ
        _ ≤ max P'.natDegree Q'.natDegree := by
            refine max_le ?_ ((Polynomial.natDegree_map_le).trans (le_max_right _ _))
            calc (rho A (C cdA * P')).natDegree
                ≤ (C cdA * P').natDegree := Polynomial.natDegree_map_le
              _ ≤ P'.natDegree := Polynomial.natDegree_C_mul_le _ _
              _ ≤ max P'.natDegree Q'.natDegree := le_max_left _ _
        _ = max u.num.natDegree u.denom.natDegree := by rw [hdegP', hdegQ']

/-- **LD1b (`eq_of_le_of_mul_eq_sq`, `I-deg` dual-isogeny squeeze).**
If `x ≤ d`, `y ≤ d`, and `x * y = d ^ 2` with `0 < d`, then `x = d ∧ y = d`. -/
theorem eq_of_le_of_mul_eq_sq {x y d : ℕ} (hd : 0 < d) (hx : x ≤ d) (hy : y ≤ d) (hmul : x * y = d ^ 2) :
    x = d ∧ y = d := by
  constructor
  · by_contra hne
    have hlt : x < d := lt_of_le_of_ne hx hne
    have hprod_lt : x * y < d ^ 2 := by
      rcases Nat.eq_zero_or_pos y with rfl | hy_pos
      · rw [mul_zero]; exact sq_pos_of_pos hd
      · calc x * y < d * y := Nat.mul_lt_mul_of_pos_right hlt hy_pos
          _ ≤ d * d := Nat.mul_le_mul_left d hy
          _ = d ^ 2 := (sq d).symm
    omega
  · by_contra hne
    have hlt : y < d := lt_of_le_of_ne hy hne
    have hprod_lt : x * y < d ^ 2 := by
      rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · rw [zero_mul]; exact sq_pos_of_pos hd
      · calc x * y < x * d := Nat.mul_lt_mul_of_pos_left hlt hx_pos
          _ ≤ d * d := Nat.mul_le_mul_right d hx
          _ = d ^ 2 := (sq d).symm
    omega

end DegreeReduction

end

end Aperanton.L2GoodReduction

#print axioms Aperanton.L2GoodReduction.normSq_eq_of_quadratic_neg_disc
#print axioms Aperanton.L2GoodReduction.isIntegral_jInv_of_quadratic
#print axioms Aperanton.L2GoodReduction.mem_valuationSubring_of_isIntegral_int
#print axioms Aperanton.L2GoodReduction.exists_scale_good_of_j_mem
#print axioms Aperanton.L2GoodReduction.exists_scale_good_of_integral_j
#print axioms Aperanton.L2GoodReduction.exists_scale_good_of_cm_lattice
#print axioms Aperanton.L2GoodReduction.uDeg_red_resG_le
#print axioms Aperanton.L2GoodReduction.eq_of_le_of_mul_eq_sq
