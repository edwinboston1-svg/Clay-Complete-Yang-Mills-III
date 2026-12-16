/-
  Aperanton/DeuringLattice.lean

  AN INTEGER `2 × 2` MATRIX THAT CARRIES ONE INTEGRAL BINARY QUADRATIC FORM TO ANOTHER, REFLECTS DIVISIBILITY BY EVERY
  PRIME BUT `p`, AND WHOSE SOURCE FORM HAS A DISCRIMINANT NOT DIVISIBLE BY `p²`, HAS DETERMINANT `±1`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 19.3 and 19.4 item DL, staked at a48632f4e9 before this file existed.  Seat iii-6f, 2026-11-16.

  It is one step of the proof of the node L5 of the page's 17.4 (the reduction of `Hom` is onto): the step at `ℓ = p`,
  at every trace, the trace zero included.  With `M` the maps between two curves, `M̃` the maps over `𝔽_p` between their
  reductions, `R` the reduction in bases and `q, q̃` the degree forms: `disc q = (det R)² disc q̃`, the discriminant of
  `q` divides `t² − 4p`, and `p²` does not divide `t² − 4p`.

  WHAT THIS FILE PROVES.
    `disc_comp`                 `disc (q̃ ∘ R) = (det R)² · disc q̃`.
    `det_eq_one_or_neg_one`     DL: under (a) and (b), `det R = 1` or `det R = −1`.
    `surjective_of_det`         then `R` is onto `ℤ²`.

  WHAT IT DOES NOT PROVE.  None of the four inputs of the page's 19.3: that the maps over `𝔽_p` have rank two, that the
  reduction preserves the degree, the hypothesis (a) for the reduction of maps, the discriminant of the degree form.
  L5 is not proved by this file.  Linear algebra over `ℤ`, W = 0: the claim is the build.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.DeuringLattice

/-- The binary form `A x² + B x y + C y²`. -/
def bq (A B C x y : ℤ) : ℤ := A * x ^ 2 + B * x * y + C * y ^ 2

/-- Its discriminant. -/
def disc (A B C : ℤ) : ℤ := B ^ 2 - 4 * A * C

/-- The discriminant of `q̃ ∘ R` is `(det R)²` times the discriminant of `q̃`. -/
theorem disc_comp (A B C A' B' C' r₁₁ r₁₂ r₂₁ r₂₂ : ℤ)
    (h : ∀ x y : ℤ, bq A' B' C' x y = bq A B C (r₁₁ * x + r₁₂ * y) (r₂₁ * x + r₂₂ * y)) :
    disc A' B' C' = (r₁₁ * r₂₂ - r₁₂ * r₂₁) ^ 2 * disc A B C := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [bq] at h10 h01 h11
  have hA : A' = A * r₁₁ ^ 2 + B * r₁₁ * r₂₁ + C * r₂₁ ^ 2 := by linear_combination h10
  have hC : C' = A * r₁₂ ^ 2 + B * r₁₂ * r₂₂ + C * r₂₂ ^ 2 := by linear_combination h01
  have hB : B' = 2 * A * r₁₁ * r₁₂ + B * (r₁₁ * r₂₂ + r₁₂ * r₂₁) + 2 * C * r₂₁ * r₂₂ := by
    linear_combination h11 - h10 - h01
  unfold disc
  rw [hA, hB, hC]
  ring

/-- **DL.** For any natural number `p` (its primality is not used): if `q = q̃ ∘ R`, (a) `R` reflects divisibility by
every prime `ℓ ≠ p`, and (b) `p²` does not divide the
discriminant of `q`, then `det R = ±1`. -/
theorem det_eq_one_or_neg_one (p : ℕ) (A B C A' B' C' r₁₁ r₁₂ r₂₁ r₂₂ : ℤ)
    (h : ∀ x y : ℤ, bq A' B' C' x y = bq A B C (r₁₁ * x + r₁₂ * y) (r₂₁ * x + r₂₂ * y))
    (ha : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ x y : ℤ,
      (ℓ : ℤ) ∣ r₁₁ * x + r₁₂ * y → (ℓ : ℤ) ∣ r₂₁ * x + r₂₂ * y → (ℓ : ℤ) ∣ x ∧ (ℓ : ℤ) ∣ y)
    (hb : ¬((p : ℤ) ^ 2 ∣ disc A' B' C')) :
    r₁₁ * r₂₂ - r₁₂ * r₂₁ = 1 ∨ r₁₁ * r₂₂ - r₁₂ * r₂₁ = -1 := by
  have hd := disc_comp A B C A' B' C' r₁₁ r₁₂ r₂₁ r₂₂ h
  have hnat : (r₁₁ * r₂₂ - r₁₂ * r₂₁).natAbs = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro ℓ hℓ hdvd
    have hdvd' : (ℓ : ℤ) ∣ r₁₁ * r₂₂ - r₁₂ * r₂₁ := Int.natCast_dvd.mpr hdvd
    by_cases hℓp : ℓ = p
    · -- (b): `p` divides the determinant, so `p²` divides the discriminant
      apply hb
      rw [hd, ← hℓp]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hdvd' 2) _
    · -- (a): three vectors
      have h1 := ha ℓ hℓ hℓp r₂₂ (-r₂₁)
        (by have e : r₁₁ * r₂₂ + r₁₂ * -r₂₁ = r₁₁ * r₂₂ - r₁₂ * r₂₁ := by ring
            rw [e]; exact hdvd')
        (by have e : r₂₁ * r₂₂ + r₂₂ * -r₂₁ = 0 := by ring
            rw [e]; exact dvd_zero _)
      have h2 := ha ℓ hℓ hℓp (-r₁₂) r₁₁
        (by have e : r₁₁ * -r₁₂ + r₁₂ * r₁₁ = 0 := by ring
            rw [e]; exact dvd_zero _)
        (by have e : r₂₁ * -r₁₂ + r₂₂ * r₁₁ = r₁₁ * r₂₂ - r₁₂ * r₂₁ := by ring
            rw [e]; exact hdvd')
      have h3 := ha ℓ hℓ hℓp 1 0
        (by have e : r₁₁ * 1 + r₁₂ * 0 = r₁₁ := by ring
            rw [e]; exact h2.2)
        (by have e : r₂₁ * 1 + r₂₂ * 0 = r₂₁ := by ring
            rw [e]; exact (dvd_neg.mp h1.2))
      have h4 : ℓ ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h3.1)
      exact hℓ.one_lt.ne' (Nat.dvd_one.mp h4)
  generalize r₁₁ * r₂₂ - r₁₂ * r₂₁ = d at hnat ⊢
  omega

/-- A matrix of determinant `±1` is onto `ℤ²`. -/
theorem surjective_of_det (r₁₁ r₁₂ r₂₁ r₂₂ : ℤ)
    (hdet : r₁₁ * r₂₂ - r₁₂ * r₂₁ = 1 ∨ r₁₁ * r₂₂ - r₁₂ * r₂₁ = -1) (u v : ℤ) :
    ∃ x y : ℤ, r₁₁ * x + r₁₂ * y = u ∧ r₂₁ * x + r₂₂ * y = v := by
  rcases hdet with hd | hd
  · exact ⟨r₂₂ * u - r₁₂ * v, -r₂₁ * u + r₁₁ * v, by linear_combination u * hd, by linear_combination v * hd⟩
  · exact ⟨-(r₂₂ * u - r₁₂ * v), -(-r₂₁ * u + r₁₁ * v), by linear_combination (-u) * hd,
      by linear_combination (-v) * hd⟩

end Aperanton.DeuringLattice

#print axioms Aperanton.DeuringLattice.disc_comp
#print axioms Aperanton.DeuringLattice.det_eq_one_or_neg_one
#print axioms Aperanton.DeuringLattice.surjective_of_det
