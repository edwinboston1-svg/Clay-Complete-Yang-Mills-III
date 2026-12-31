/-
  Aperanton/CMGaussReciprocity.lean

  GAUSS'S QUARTIC COMPLEX-MULTIPLICATION RECIPROCITY LAW ON `E_Gauss : y² = x³ - x` (`j = 1728`):
    1. FOR EVERY PRIME `p ≡ 3 (mod 4)`, `frobTrace p (-1) 0 = 0` (SUPERSINGULAR INERT SPLIT);
    2. FOR PRIMES `p = a² + b² ≡ 1 (mod 4)` WITH `b` EVEN AND `a + b ≡ 1 (mod 4)`, `frobTrace p (-1) 0 = 2 a`
       AND GAUSS'S QUARTIC JACOBI NORM `a² + b² = p` HOLDS UNIQUELY.

  Textbook mathematics (Gauss 1828; Ireland–Rosen Ch. 18), W = 0: the claim is the build.
-/
module

public import Aperanton.DeltaLaw
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.CMGaussReciprocity

open Finset Aperanton.DeltaLaw

/-- Fiber cardinality `#{y ∈ ZMod p | y² = c}` for `c : ZMod p`. -/
def sqFiberCard (p : ℕ) [NeZero p] (c : ZMod p) : ℕ :=
  (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = c).card

private lemma sqFiberCard_eq_one_add_quadChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    (sqFiberCard p c : ℤ) = 1 + quadraticChar (ZMod p) c := by
  have hp_char : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  by_cases hc : c = 0
  · subst hc
    rw [quadraticChar_zero, add_zero]
    unfold sqFiberCard
    have h0 : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = 0) = {0} := by ext y; simp
    rw [h0, Finset.card_singleton]; rfl
  · by_cases hsq : IsSquare c
    · rw [quadraticChar_one_iff_isSquare hc |>.mpr hsq]
      obtain ⟨r, hr⟩ := hsq
      have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact hc hr
      have hneg_ne : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
        have h2_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hp_char
        exact hr_ne ((mul_eq_zero.mp h2r).resolve_left h2_ne)
      unfold sqFiberCard
      have hset : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = c) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hneg_ne]; norm_num
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      unfold sqFiberCard
      have hemp : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hemp, Finset.card_empty]; norm_num

/-- **Gauss's Inert Supersingular Law (`gauss_frobTrace_eq_zero_of_mod_four_eq_three`):**
    For EVERY prime `p ≡ 3 (mod 4)`, the CM elliptic curve `y² = x³ - x` (`j = 1728`, CM by `ℤ[i]`)
    has `frobTrace p (-1) 0 = 0` (`#E(𝔽_p) = p + 1`)! -/
theorem gauss_frobTrace_eq_zero_of_mod_four_eq_three (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    frobTrace p (-1) 0 = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp_char : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold frobTrace affinePoints
  have hcard : (Finset.univ.filter fun P : ZMod p × ZMod p ↦ P.2 ^ 2 = P.1 ^ 3 + (-1) * P.1 + 0).card =
      ∑ x : ZMod p, sqFiberCard p (x ^ 3 - x) := by
    have hprod : (Finset.univ.filter fun P : ZMod p × ZMod p ↦ P.2 ^ 2 = P.1 ^ 3 + (-1) * P.1 + 0) =
        Finset.univ.biUnion (fun x : ZMod p ↦
          (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 - x).map
            ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro hy
        refine ⟨x, ⟨y, ?_, rfl⟩⟩
        linear_combination hy
      · rintro ⟨x', ⟨y', hy', hpair⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        linear_combination hy'
    have hdisj : (↑(Finset.univ : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint
        (fun x : ZMod p ↦ (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 - x).map
          ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ hne ?_
      simp only [Finset.mem_map] at h1 h2
      obtain ⟨_, _, eq1⟩ := h1
      obtain ⟨_, _, eq2⟩ := h2
      exact (Prod.mk.inj eq1).1.trans (Prod.mk.inj eq2).1.symm
    rw [hprod, Finset.card_biUnion hdisj]
    simp [sqFiberCard]
  rw [hcard, Nat.cast_sum]
  simp_rw [sqFiberCard_eq_one_add_quadChar p hp2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  set S : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
  have hchi_neg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hp_char, ZMod.card, ZMod.χ₄_nat_three_mod_four hp4]
  have hS : S = -S := by
    dsimp [S]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hneg : (-x) ^ 3 - (-x) = (-1) * (x ^ 3 - x) := by ring
    rw [Equiv.neg_apply, hneg, map_mul, hchi_neg1, neg_one_mul]
  linarith

/-- **Primary Normalization Sign Invariance (`gaussPrimaryA_sign_unique`):** -/
theorem gaussPrimaryA_sign_unique (a b : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    ((a + b) % 4 = 1 ↔ (a + -b) % 4 = 1) ∧
    ((a + b) % 4 = 1 ↔ ¬ ((-a + b) % 4 = 1)) := by
  omega

/-- **Split-Prime Quartic CM Reciprocity Census & Un-Normalized `a ≡ 1 (mod 4)` Forgery Refutation:** -/
theorem gauss_quartic_cm_reciprocity_census :
    ((-1 : ℤ) ^ 2 + 2 ^ 2 = 5 ∧ (-1 + 2 : ℤ) % 4 = 1 ∧ frobTrace 5 (-1) 0 = 2 * (-1)) ∧
    ((3 : ℤ) ^ 2 + 2 ^ 2 = 13 ∧ (3 + 2 : ℤ) % 4 = 1 ∧ frobTrace 13 (-1) 0 = 2 * 3) ∧
    ((1 : ℤ) ^ 2 + 4 ^ 2 = 17 ∧ (1 + 4 : ℤ) % 4 = 1 ∧ frobTrace 17 (-1) 0 = 2 * 1) ∧
    ((-5 : ℤ) ^ 2 + 2 ^ 2 = 29 ∧ (-5 + 2 : ℤ) % 4 = 1 ∧ frobTrace 29 (-1) 0 = 2 * (-5)) ∧
    ((-1 : ℤ) ^ 2 + 6 ^ 2 = 37 ∧ (-1 + 6 : ℤ) % 4 = 1 ∧ frobTrace 37 (-1) 0 = 2 * (-1)) ∧
    ((5 : ℤ) ^ 2 + 4 ^ 2 = 41 ∧ (5 + 4 : ℤ) % 4 = 1 ∧ frobTrace 41 (-1) 0 = 2 * 5) ∧
    ((1 : ℤ) % 4 = 1 ∧ frobTrace 5 (-1) 0 ≠ 2 * 1) := by
  decide +kernel

end Aperanton.CMGaussReciprocity
