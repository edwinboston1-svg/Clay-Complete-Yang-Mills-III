/-
  Aperanton/SingularLattice.lean

  THE INVARIANT OF A LATTICE WITH A MULTIPLICATION OF PRIME NORM IS AN ALGEBRAIC INTEGER (L2, THE LATTICE FORM).

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 24.5 (the fourteenth stake), the nodes H1, BR2′, BR2-a, BR2-b.  Staked at af726aad06 before this file
  existed.  Seat iii-6f, 2026-11-17.

  WHAT THIS FILE PROVES.
    H1   `hermite`: integers `a, b, c, d` with `ad − bc = p`, `p` prime, are the entries of `γ·M` with
         `γ ∈ SL₂(ℤ)` and `M` one of `(p, 0; 0, 1)`, `(1, m; 0, p)`, `0 ≤ m < p`.
    BR2′ `isIntegral_kleinJ_of_fixed`: if `(aτ + b) = τ·(cτ + d)` with `ad − bc = p`, then `j(τ)` is integral
         over `ℤ` (H1, the invariance of `j`, and the heart `isIntegral_kleinJ`).
    BR2-a, BR2-b `isIntegral_jInv_of_mul`: for a pair of periods with lattice `Λ` and `ω ∈ ℂ` with `ω·Λ ⊆ Λ`
         and `ω·ω̄ = p`: `1728·g₂³/(g₂³ − 27g₃²)` is integral over `ℤ`.

  WHAT IT DOES NOT PROVE.  BR2-c (the same with the index of `ωΛ` in `Λ` in the place of `ω·ω̄`); L1; anything
  of L5; the scaling to good reduction; a multiplication of composite norm.  Classical (Kronecker, Weber), W = 0:
  the claim is the build.
-/
module

public import Mathlib
public import Aperanton.LatticeEisenstein

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.SingularLattice

open UpperHalfPlane ModularForm
open scoped MatrixGroups Real
open Aperanton.HeckeLevelOne Aperanton.JNorm Aperanton.SingularModulus Aperanton.LatticeEisenstein

noncomputable section

/-! ### H1. Hermite's decomposition of an integer matrix of prime determinant -/

theorem hermite {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (hdet : a * d - b * c = p) :
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
      ((a = α * p ∧ b = β ∧ c = γ * p ∧ d = δ) ∨
        ∃ m : ℕ, m < p ∧ a = α ∧ b = α * m + β * p ∧ c = γ ∧ d = γ * m + δ * p) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hga : ((Int.gcd a c : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left _ _
  have hgc : ((Int.gcd a c : ℕ) : ℤ) ∣ c := Int.gcd_dvd_right _ _
  have hgp : ((Int.gcd a c : ℕ) : ℤ) ∣ (p : ℤ) := by
    rw [← hdet]
    exact Dvd.dvd.sub (hga.mul_right d) (hgc.mul_left b)
  have hgp' : Int.gcd a c ∣ p := Int.natCast_dvd_natCast.mp hgp
  obtain ⟨x, y, hbez⟩ : ∃ x y : ℤ, ((Int.gcd a c : ℕ) : ℤ) = a * x + c * y :=
    ⟨_, _, Int.gcd_eq_gcd_ab a c⟩
  rcases (Nat.dvd_prime hp).mp hgp' with h1 | hpg
  · -- the first column is primitive: the diagonal is `(1, p)`
    rw [h1] at hbez
    have hb1 : a * x + c * y = 1 := by
      have := hbez
      push_cast at this
      linarith
    have hnn : 0 ≤ (x * b + y * d) % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
    have hm : (((x * b + y * d) % (p : ℤ)).toNat : ℤ) = (x * b + y * d) % (p : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hdm : (x * b + y * d) % (p : ℤ) + (p : ℤ) * ((x * b + y * d) / (p : ℤ)) = x * b + y * d := by
      have hdef := Int.emod_def (x * b + y * d) (p : ℤ)
      linarith
    refine ⟨a, a * ((x * b + y * d) / (p : ℤ)) - y, c, c * ((x * b + y * d) / (p : ℤ)) + x, ?_,
      Or.inr ⟨((x * b + y * d) % (p : ℤ)).toNat, ?_, rfl, ?_, rfl, ?_⟩⟩
    · linear_combination hb1
    · zify
      rw [hm]
      exact Int.emod_lt_of_pos _ hp0
    · rw [hm]
      linear_combination (-a) * hdm + (-y) * hdet + (-b) * hb1
    · rw [hm]
      linear_combination (-c) * hdm + x * hdet + (-d) * hb1
  · -- `p` divides the first column: the diagonal is `(p, 1)`
    rw [hpg] at hbez hga hgc
    obtain ⟨a', ha'⟩ := hga
    obtain ⟨c', hc'⟩ := hgc
    have hb' : a' * x + c' * y = 1 := by
      apply mul_left_cancel₀ hp0.ne'
      linear_combination (-1 : ℤ) * hbez + (-x) * ha' + (-y) * hc'
    have hd' : a' * d - b * c' = 1 := by
      apply mul_left_cancel₀ hp0.ne'
      linear_combination hdet + (-d) * ha' + b * hc'
    refine ⟨a', a' * (x * b + y * d) - y, c', c' * (x * b + y * d) + x, ?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · linear_combination hb'
    · linear_combination ha'
    · linear_combination (-b) * hb' + (-y) * hd'
    · linear_combination hc'
    · linear_combination (-d) * hb' + x * hd'

/-! ### BR2′. The heart, for an integer matrix of prime determinant that fixes `τ` -/

/-- The element of `SL₂(ℤ)` with the entries `α, β; γ, δ`. -/
def sl (α β γ δ : ℤ) (h : α * δ - β * γ = 1) : SL(2, ℤ) :=
  ⟨!![α, β; γ, δ], by rw [Matrix.det_fin_two_of]; exact h⟩

theorem denom_ne_zero_of_ne (τ : ℍ) {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) : (c : ℂ) * (τ : ℂ) + d ≠ 0 := by
  intro h0
  have him : ((c : ℂ) * (τ : ℂ) + d).im = (c : ℝ) * (τ : ℂ).im := by simp
  have hre : ((c : ℂ) * (τ : ℂ) + d).re = (c : ℝ) * (τ : ℂ).re + d := by simp
  rw [h0] at him hre
  have hy : 0 < (τ : ℂ).im := τ.2
  have hc0 : (c : ℝ) = 0 := by
    have h1 : (c : ℝ) * (τ : ℂ).im = 0 := by rw [← him]; simp
    exact (mul_eq_zero.mp h1).resolve_right hy.ne'
  have hd0 : (d : ℝ) = 0 := by
    have h2 : (c : ℝ) * (τ : ℂ).re + d = 0 := by rw [← hre]; simp
    rw [hc0] at h2
    simpa using h2
  rcases h with h | h
  · exact h (by exact_mod_cast hc0)
  · exact h (by exact_mod_cast hd0)

theorem smul_sl_eq (α β γ δ : ℤ) (h : α * δ - β * γ = 1) (z τ : ℍ)
    (hz : (α : ℂ) * (z : ℂ) + β = (τ : ℂ) * ((γ : ℂ) * (z : ℂ) + δ)) : sl α β γ δ h • z = τ := by
  have hne : γ ≠ 0 ∨ δ ≠ 0 := by
    by_contra hh
    obtain ⟨h1, h2⟩ := not_or.mp hh
    rw [not_not.mp h1, not_not.mp h2] at h
    simp at h
  have hden := denom_ne_zero_of_ne z hne
  have e00 : (sl α β γ δ h) 0 0 = α := rfl
  have e01 : (sl α β γ δ h) 0 1 = β := rfl
  have e10 : (sl α β γ δ h) 1 0 = γ := rfl
  have e11 : (sl α β γ δ h) 1 1 = δ := rfl
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, e00, e01, e10, e11]
  simp only [eq_intCast]
  push_cast
  rw [div_eq_iff hden]
  exact hz

/-- **BR2′.**  If the integer matrix `(a, b; c, d)` of prime determinant `p` fixes `τ`, then `j(τ)` is integral
over `ℤ`. -/
theorem isIntegral_kleinJ_of_fixed {p : ℕ} [hp : Fact p.Prime] {a b c d : ℤ} (hdet : a * d - b * c = p)
    (τ : ℍ) (hfix : (a : ℂ) * (τ : ℂ) + b = (τ : ℂ) * ((c : ℂ) * (τ : ℂ) + d)) :
    IsIntegral ℤ (kleinJ τ) := by
  obtain ⟨α, β, γ, δ, h1, hcase⟩ := hermite hp.out hdet
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rcases hcase with ⟨ha, hb, hc, hd⟩ | ⟨m, hm, ha, hb, hc, hd⟩
  · have hz : sl α β γ δ h1 • (matD p • τ) = τ := by
      apply smul_sl_eq
      rw [coe_matD_smul]
      have h2 := hfix
      rw [ha, hb, hc, hd] at h2
      push_cast at h2
      linear_combination h2
    refine isIntegral_kleinJ p τ (Or.inl ?_)
    calc kleinJ (matD p • τ) = kleinJ (sl α β γ δ h1 • (matD p • τ)) := (kleinJ_smul _ _).symm
      _ = kleinJ τ := by rw [hz]
  · have hz : sl α β γ δ h1 • (matV p (m : ℤ) • τ) = τ := by
      apply smul_sl_eq
      rw [coe_matV_smul]
      have h2 := hfix
      rw [ha, hb, hc, hd] at h2
      push_cast at h2
      have hu : ((τ : ℂ) + ((m : ℤ) : ℂ)) / (p : ℂ) * (p : ℂ) = (τ : ℂ) + ((m : ℤ) : ℂ) := by field_simp
      apply mul_right_cancel₀ hp0
      push_cast at hu ⊢
      linear_combination ((α : ℂ) - (τ : ℂ) * γ) * hu + h2
    refine isIntegral_kleinJ p τ (Or.inr ⟨m, hm, ?_⟩)
    calc kleinJ (matV p (m : ℤ) • τ) = kleinJ (sl α β γ δ h1 • (matV p (m : ℤ) • τ)) :=
          (kleinJ_smul _ _).symm
      _ = kleinJ τ := by rw [hz]

/-! ### BR2-a and BR2-b. The lattice form -/

/-- The lattice form, for a pair of periods whose ratio lies in the upper half plane. -/
theorem isIntegral_jInv_of_mul_of_pos (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) {p : ℕ} [Fact p.Prime]
    {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) (hN : Complex.normSq ω = p) :
    IsIntegral ℤ (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)) := by
  rw [jInv_eq L h]
  have h1 := ω₁_ne_zero L
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hω _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hω _ L.ω₂_mem_lattice)
  have hτc : ((tau L h : ℍ) : ℂ) = L.ω₂ / L.ω₁ := coe_tau L h
  generalize tau L h = τ at hτc ⊢
  have h2 : L.ω₂ = (τ : ℂ) * L.ω₁ := by rw [hτc]; field_simp
  have e1 : ω = a + b * (τ : ℂ) := by
    apply mul_right_cancel₀ h1
    rw [h2] at hab
    linear_combination (-1 : ℂ) * hab
  have e2 : ω * (τ : ℂ) = c + d * (τ : ℂ) := by
    apply mul_right_cancel₀ h1
    rw [h2] at hcd
    linear_combination (-1 : ℂ) * hcd
  have hfix : (d : ℂ) * (τ : ℂ) + c = (τ : ℂ) * ((b : ℂ) * (τ : ℂ) + a) := by
    linear_combination (τ : ℂ) * e1 - e2
  -- the determinant is the norm of `ω`
  have hy : 0 < (τ : ℂ).im := τ.2
  have key : ((a : ℂ) + b * (τ : ℂ)) * (τ : ℂ) = c + d * (τ : ℂ) := by rw [← e1]; exact e2
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  rw [e1, Complex.normSq_apply] at hN
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im] at hre him hN
  have hE2 : (a : ℝ) + 2 * b * (τ : ℂ).re - d = 0 := by
    apply mul_left_cancel₀ hy.ne'
    linear_combination him
  have hdetR : (d : ℝ) * a - c * b = (p : ℝ) := by
    linear_combination (b : ℝ) * hre - ((a : ℝ) + b * (τ : ℂ).re) * hE2 + hN
  have hdetZ : d * a - c * b = (p : ℤ) := by exact_mod_cast hdetR
  exact isIntegral_kleinJ_of_fixed hdetZ τ hfix

/-- **L2, the lattice form.**  For a pair of periods with lattice `Λ`, a prime `p` and `ω` with `ω·Λ ⊆ Λ` and
`ω·ω̄ = p`, the invariant `1728·g₂³/(g₂³ − 27g₃²)` is integral over `ℤ`. -/
theorem isIntegral_jInv_of_mul (L : PeriodPair) {p : ℕ} [Fact p.Prime] {ω : ℂ}
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) (hN : Complex.normSq ω = p) :
    IsIntegral ℤ (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)) := by
  rcases lt_or_gt_of_ne (im_ratio_ne_zero L) with hneg | hpos
  · have hs := im_swap_pos L hneg
    have hω' : ∀ z ∈ (swap L).lattice, ω * z ∈ (swap L).lattice := by
      rw [lattice_swap]
      exact hω
    have hint := isIntegral_jInv_of_mul_of_pos (swap L) hs hω' hN
    rwa [g₂_swap, g₃_swap] at hint
  · exact isIntegral_jInv_of_mul_of_pos L hpos hω hN

end

end Aperanton.SingularLattice

#print axioms Aperanton.SingularLattice.hermite
#print axioms Aperanton.SingularLattice.isIntegral_kleinJ_of_fixed
#print axioms Aperanton.SingularLattice.isIntegral_jInv_of_mul
