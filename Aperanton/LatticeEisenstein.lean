/-
  Aperanton/LatticeEisenstein.lean

  THE INVARIANTS OF A PAIR OF PERIODS ARE EISENSTEIN SERIES, AND `1728·g₂³/(g₂³ − 27g₃²)` IS `j`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 24.5 (the fourteenth stake, the lattice form of L2), the nodes BR1-a, BR1-b, BR1-c.  Staked at af726aad06
  before this file existed.  Seat iii-6f, 2026-11-17.

  WHAT THIS FILE PROVES.
    `riemannZeta_six`: `ζ(6) = π⁶/945` (from Mathlib's formula at the even integers and `bernoulli' 6 = 1/42`).
    BR1-a `G_eq`: for a pair of periods whose ratio `τ = ω₂/ω₁` lies in the upper half plane and `k ≥ 3`,
        Mathlib's lattice sum `G k = Σ l⁻ᵏ` is `ω₁⁻ᵏ·2ζ(k)·E_k(τ)`.
    BR1-b `g₂_eq`, `g₃_eq`: `g₂ = (4π⁴/3)·ω₁⁻⁴·E₄(τ)` and `g₃ = (8π⁶/27)·ω₁⁻⁶·E₆(τ)`.
    BR1-c `disc_eq`, `disc_ne_zero`, `jInv_eq`: `g₂³ − 27g₃² = (64π¹²/27)·1728·ω₁⁻¹²·Δ(τ) ≠ 0` and
        `1728·g₂³/(g₂³ − 27g₃²) = j(τ)`; and `exists_tau_jInv`: the same for every pair of periods (when the ratio
        lies in the lower half plane the pair with its two periods exchanged has the same lattice).

  WHAT IT DOES NOT PROVE.  H1, BR2′, BR2-a to BR2-c of 24.5 (the lattice form itself); L1; anything of L5.
  Classical (Eisenstein; Weierstrass; Hurwitz), W = 0: the claim is the build.  Mathlib's file of the pairs of
  periods says: TODO, establish connections with the ModularForm library.
-/
module

public import Mathlib
public import Aperanton.SingularModulus

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.LatticeEisenstein

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups Real
open Aperanton.JNorm

noncomputable section

local notation "Δ" => ModularForm.discriminant

/-! ### The value of the zeta function at 6 -/

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, c2, c3, c4, c5, h5]

theorem riemannZeta_six : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli (2 * 3) = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
    exact bernoulli'_six
  have hf : (2 * 3).factorial = 720 := by decide
  rw [hb, hf] at h
  have h6 : (6 : ℂ) = 2 * ((3 : ℕ) : ℂ) := by norm_num
  rw [h6, h]
  push_cast
  ring

/-! ### A pair of periods whose ratio lies in the upper half plane -/

variable (L : PeriodPair)

theorem ω₁_ne_zero : L.ω₁ ≠ 0 := by
  have h := L.indep.ne_zero 0
  simpa using h

/-- The point of the upper half plane of a pair of periods whose ratio lies there. -/
def tau (h : 0 < (L.ω₂ / L.ω₁).im) : ℍ := UpperHalfPlane.mk (L.ω₂ / L.ω₁) h

theorem coe_tau (h : 0 < (L.ω₂ / L.ω₁).im) : ((tau L h : ℍ) : ℂ) = L.ω₂ / L.ω₁ :=
  UpperHalfPlane.coe_mk _ _

/-- The lattice of a pair of periods, indexed by the pairs of integers: `v` goes to `v 1 · ω₁ + v 0 · ω₂`. -/
def pairEquiv : (Fin 2 → ℤ) ≃ L.lattice where
  toFun v := L.latticeEquivProd.symm (v 1, v 0)
  invFun l := ![(L.latticeEquivProd l).2, (L.latticeEquivProd l).1]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv l := by simp

theorem coe_pairEquiv (v : Fin 2 → ℤ) :
    ((pairEquiv L v : L.lattice) : ℂ) = (v 1 : ℂ) * L.ω₁ + (v 0 : ℂ) * L.ω₂ :=
  L.latticeEquiv_symm_apply (v 1, v 0)

theorem coe_pairEquiv_tau (h : 0 < (L.ω₂ / L.ω₁).im) (v : Fin 2 → ℤ) :
    ((pairEquiv L v : L.lattice) : ℂ) = L.ω₁ * ((v 0 : ℂ) * (tau L h : ℂ) + v 1) := by
  have hω := ω₁_ne_zero L
  have key : L.ω₁ * (L.ω₂ / L.ω₁) = L.ω₂ := by field_simp
  rw [coe_pairEquiv, coe_tau]
  linear_combination (-(v 0 : ℂ)) * key

/-! ### BR1-a. The lattice sums are Eisenstein series -/

theorem G_eq (h : 0 < (L.ω₂ / L.ω₁).im) {k : ℕ} (hk : 3 ≤ k) :
    L.G k = (L.ω₁ ^ k)⁻¹ * (2 * riemannZeta k * E hk (tau L h)) := by
  have hterm : ∀ v : Fin 2 → ℤ,
      (((pairEquiv L v : L.lattice) : ℂ) ^ k)⁻¹ = (L.ω₁ ^ k)⁻¹ * eisSummand k v (tau L h) := by
    intro v
    rw [coe_pairEquiv_tau L h v, mul_pow, mul_inv, eisSummand, zpow_neg, zpow_natCast]
  have hE : E hk (tau L h) = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k (tau L h) := rfl
  have hsum : L.G k = ∑' v : Fin 2 → ℤ, (L.ω₁ ^ k)⁻¹ * eisSummand k v (tau L h) := by
    rw [PeriodPair.G, ← (pairEquiv L).tsum_eq (fun l : L.lattice => ((l : ℂ) ^ k)⁻¹)]
    exact tsum_congr hterm
  rw [hsum, tsum_mul_left, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk, hE]
  ring

/-! ### BR1-b. `g₂` and `g₃` -/

theorem g₂_eq (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ = 4 * (π : ℂ) ^ 4 / 3 * (L.ω₁ ^ 4)⁻¹ * E₄ (tau L h) := by
  have hz : riemannZeta ((4 : ℕ) : ℂ) = (π : ℂ) ^ 4 / 90 := by
    rw [show ((4 : ℕ) : ℂ) = 4 by norm_num]
    exact riemannZeta_four
  rw [PeriodPair.g₂, G_eq L h (by norm_num : 3 ≤ 4), hz]
  ring

theorem g₃_eq (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₃ = 8 * (π : ℂ) ^ 6 / 27 * (L.ω₁ ^ 6)⁻¹ * E₆ (tau L h) := by
  have hz : riemannZeta ((6 : ℕ) : ℂ) = (π : ℂ) ^ 6 / 945 := by
    rw [show ((6 : ℕ) : ℂ) = 6 by norm_num]
    exact riemannZeta_six
  rw [PeriodPair.g₃, G_eq L h (by norm_num : 3 ≤ 6), hz]
  ring

/-! ### BR1-c. The discriminant and the invariant -/

theorem disc_eq (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 64 * (π : ℂ) ^ 12 / 27 * 1728 * (L.ω₁ ^ 12)⁻¹ * Δ (tau L h) := by
  rw [g₂_eq L h, g₃_eq L h, discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem disc_ne_zero (h : 0 < (L.ω₂ / L.ω₁).im) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hω := ω₁_ne_zero L
  have hΔ := discriminant_ne_zero (tau L h)
  rw [disc_eq L h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 hπ))
    (by norm_num)) (by norm_num)) (inv_ne_zero (pow_ne_zero 12 hω))) hΔ

theorem jInv_eq (h : 0 < (L.ω₂ / L.ω₁).im) :
    1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = kleinJ (tau L h) := by
  have hd := disc_ne_zero L h
  have hΔ := discriminant_ne_zero (tau L h)
  rw [kleinJ, div_eq_div_iff hd hΔ, disc_eq L h, g₂_eq L h]
  ring

/-! ### Every pair of periods: the ratio is not real, and the exchange of the two periods -/

theorem im_ratio_ne_zero : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h0
  have hω := ω₁_ne_zero L
  have h1 : L.ω₂ / L.ω₁ = ((L.ω₂ / L.ω₁).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [h0]
  have h2 : L.ω₂ = L.ω₂ / L.ω₁ * L.ω₁ := by field_simp
  have hreal : L.ω₂ = ((L.ω₂ / L.ω₁).re : ℂ) * L.ω₁ :=
    h2.trans (congrArg (fun z => z * L.ω₁) h1)
  have hind := LinearIndependent.pair_iff.mp L.indep ((L.ω₂ / L.ω₁).re) (-1) (by
    simp only [Complex.real_smul]
    push_cast
    linear_combination (-1 : ℂ) * hreal)
  exact absurd hind.2 (by norm_num)

/-- The pair with its two periods exchanged. -/
def swap : PeriodPair := ⟨L.ω₂, L.ω₁, LinearIndependent.pair_symm_iff.mp L.indep⟩

theorem lattice_swap : (swap L).lattice = L.lattice := by
  simp [PeriodPair.lattice, swap, Set.pair_comm]

theorem G_swap (n : ℕ) : (swap L).G n = L.G n := by
  unfold PeriodPair.G
  rw [lattice_swap]

theorem g₂_swap : (swap L).g₂ = L.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, G_swap]

theorem g₃_swap : (swap L).g₃ = L.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, G_swap]

theorem im_swap_pos (hneg : (L.ω₂ / L.ω₁).im < 0) : 0 < ((swap L).ω₂ / (swap L).ω₁).im := by
  change 0 < (L.ω₁ / L.ω₂).im
  have hinv : L.ω₁ / L.ω₂ = (L.ω₂ / L.ω₁)⁻¹ := by rw [inv_div]
  have hpos : 0 < Complex.normSq (L.ω₂ / L.ω₁) := by
    apply Complex.normSq_pos.mpr
    intro h0
    rw [h0] at hneg
    simp at hneg
  rw [hinv, Complex.inv_im]
  exact div_pos (neg_pos.mpr hneg) hpos

/-- **BR1-c for every pair of periods.**  The discriminant is not zero, and the invariant is a value of `j`. -/
theorem exists_tau_jInv :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧
      ∃ τ : ℍ, 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = kleinJ τ := by
  rcases lt_or_gt_of_ne (im_ratio_ne_zero L) with hneg | hpos
  · have hs := im_swap_pos L hneg
    have e2 := g₂_swap L
    have e3 := g₃_swap L
    refine ⟨?_, tau (swap L) hs, ?_⟩
    · rw [← e2, ← e3]
      exact disc_ne_zero (swap L) hs
    · rw [← e2, ← e3]
      exact jInv_eq (swap L) hs
  · exact ⟨disc_ne_zero L hpos, tau L hpos, jInv_eq L hpos⟩

end

end Aperanton.LatticeEisenstein

#print axioms Aperanton.LatticeEisenstein.riemannZeta_six
#print axioms Aperanton.LatticeEisenstein.G_eq
#print axioms Aperanton.LatticeEisenstein.g₂_eq
#print axioms Aperanton.LatticeEisenstein.g₃_eq
#print axioms Aperanton.LatticeEisenstein.disc_eq
#print axioms Aperanton.LatticeEisenstein.jInv_eq
#print axioms Aperanton.LatticeEisenstein.exists_tau_jInv
