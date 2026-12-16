/-
  Aperanton/BSD389a1RankTwoCert.lean -- THE LEAN BLOCK OF THE OPERATOR'S PASTE OF 2026-11-17 FOR
  LANE 3: POINT COUNTS AND DOUBLING TESTS OF `y² + y = x³ + x² − 2x` OVER FOUR FINITE FIELDS, DECIDED
  IN THE KERNEL, AND A LEMMA ON ABELIAN GROUPS: TWO ELEMENTS SEPARATED BY TWO MAPS TO `ℤ/2` IN A
  GROUP WITH NO 2-TORSION ARE INDEPENDENT OVER `ℤ`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 40 (staked before this module, commit 18a9b28353).  The statements are the paste's; the
  module is landed by seat iii-6f, 2026-11-17.

  WHAT THIS IS NOT.  A statement on the rational points of the curve: no reduction homomorphism
  on `E(ℚ)` is in this module, so the rank of `E(ℚ)` is not bounded here.  A term of
  `Lane3ClayBSDClosure.HigherRankSelmerRegulatorWall` for the invariants of the curve.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

@[expose] public section

namespace Aperanton.BSD389a1RankTwoCert

/-- The number of affine points of `y² + y = x³ + x² − 2x` over `ZMod q`. -/
def affCount389 (q : ℕ) [NeZero q] : ℕ :=
  ((Finset.univ : Finset (ZMod q × ZMod q)).filter fun p =>
    p.2 ^ 2 + p.2 = p.1 ^ 3 + p.1 ^ 2 - 2 * p.1).card

/-- The doubling test with denominators cleared: `(xP, yP)` is twice an affine point of the curve
over `ZMod q` that is not of order two. -/
def inTwoE389 (q : ℕ) [NeZero q] (xP yP : ZMod q) : Prop :=
  ∃ p : ZMod q × ZMod q,
    p.2 ^ 2 + p.2 = p.1 ^ 3 + p.1 ^ 2 - 2 * p.1 ∧
    2 * p.2 + 1 ≠ 0 ∧
    (3 * p.1 ^ 2 + 2 * p.1 - 2) ^ 2 = (xP + 2 * p.1 + 1) * (2 * p.2 + 1) ^ 2 ∧
    (3 * p.1 ^ 2 + 2 * p.1 - 2) * (p.1 - xP) = (yP + p.2 + 1) * (2 * p.2 + 1)

instance (q : ℕ) [NeZero q] (xP yP : ZMod q) : Decidable (inTwoE389 q xP yP) := by
  unfold inTwoE389; infer_instance

/-- Decided in the kernel: `#E(F₅) = 9`, `#E(F₇) = 13`, coprime, and the doubling tests of
`(0, 0)` and `(−1, 1)` at `23` and `31`. -/
theorem curve389a1_torsion_and_mod23_mod31_coset_split :
    affCount389 5 + 1 = 9 ∧
    affCount389 7 + 1 = 13 ∧
    Nat.Coprime 9 13 ∧
    ¬ inTwoE389 23 0 0 ∧ inTwoE389 23 (-1) 1 ∧
    inTwoE389 31 0 0 ∧ ¬ inTwoE389 31 (-1) 1 := by
  decide +kernel

/-- Two elements of an abelian group with no 2-torsion, separated by two maps to `ℤ/2`, are
independent over `ℤ`. -/
theorem z_linearIndependent_of_mod2_split
    {A : Type*} [AddCommGroup A]
    (htors2 : ∀ a : A, (2 : ℤ) • a = 0 → a = 0)
    (π1 π2 : A →+ ZMod 2) (P1 P2 : A)
    (h11 : π1 P1 = 1) (h12 : π1 P2 = 0)
    (h21 : π2 P1 = 0) (h22 : π2 P2 = 1) :
    ∀ c1 c2 : ℤ, c1 • P1 + c2 • P2 = 0 → c1 = 0 ∧ c2 = 0 := by
  suffices h_ind : ∀ n : ℕ, ∀ c1 c2 : ℤ, c1.natAbs + c2.natAbs = n →
      c1 • P1 + c2 • P2 = 0 → c1 = 0 ∧ c2 = 0 by
    intro c1 c2 hrel; exact h_ind (c1.natAbs + c2.natAbs) c1 c2 rfl hrel
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c1 c2 hn hrel
    by_cases h0 : n = 0
    · subst h0
      exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
    · have hc1_mod : (c1 : ZMod 2) = 0 := by
        have h := congr_arg π1 hrel
        simp [map_add, map_zsmul, h11, h12, zsmul_eq_mul] at h
        exact h
      have hc2_mod : (c2 : ZMod 2) = 0 := by
        have h := congr_arg π2 hrel
        simp [map_add, map_zsmul, h21, h22, zsmul_eq_mul] at h
        exact h
      obtain ⟨d1, rfl⟩ : (2 : ℤ) ∣ c1 := (ZMod.intCast_zmod_eq_zero_iff_dvd c1 2).mp hc1_mod
      obtain ⟨d2, rfl⟩ : (2 : ℤ) ∣ c2 := (ZMod.intCast_zmod_eq_zero_iff_dvd c2 2).mp hc2_mod
      have h2rel : (2 : ℤ) • (d1 • P1 + d2 • P2) = 0 := by
        simpa [smul_add, mul_smul] using hrel
      have hd_rel : d1 • P1 + d2 • P2 = 0 := htors2 _ h2rel
      have hlt : d1.natAbs + d2.natAbs < n := by
        rw [← hn]
        omega
      obtain ⟨rfl, rfl⟩ := ih _ hlt d1 d2 rfl hd_rel
      exact ⟨by simp, by simp⟩

end Aperanton.BSD389a1RankTwoCert

#print axioms Aperanton.BSD389a1RankTwoCert.curve389a1_torsion_and_mod23_mod31_coset_split
#print axioms Aperanton.BSD389a1RankTwoCert.z_linearIndependent_of_mod2_split
