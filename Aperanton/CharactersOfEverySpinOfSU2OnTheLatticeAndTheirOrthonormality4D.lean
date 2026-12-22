/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LevelOfSU2RisesWithTheTiltAndTheBoundOfAWordAtTheLevelOfFourCouplings4D

/-!
# The characters of every spin of SU(2) on the lattice, and their orthonormality

## What it binds
`SU2Group`, `su2FundRep` and `charPlaq` of `Aperanton.LatticeGaugeModel4D` (the group and the
plaquette function of Wilson's weight of SU(2)); `su2SpinRep`, `su2SpinRep_char_eq_chebyshev`,
`schur_intertwiner_zero` of `Aperanton.PeterWeylSU2`; `schur_character_orthog`,
`schur_self_character_norm` of `Aperanton.CompactHaarPeterWeyl`; `integral_translate_sandwich`
of root 1974; `tiltZ` of root 1985.

## The statement it supplies
The facts of section 0 of `hand_20261210b/d2_1221/PROOF.md` that sections 4 to 7 use, on the
group of the lattice: the character `χ_j` of every spin as a real function, the rule
`χ χ_j = χ_{j+1/2} + χ_{j−1/2}` (CG), the orthonormality of the characters, the level
`u_j(κ)` of the weight `exp (κ χ)` as a real number, and Lemma V in every spin for a link in
either direction. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `spinRep`, `spinRep_isSchurIrreducible`: the representation of the spin `m / 2` on the group
  of the lattice.
* `spinChar`, `spinRep_char`, `spinChar_zero`, `spinChar_one`, `spinChar_add_two`,
  `charPlaq_mul_spinChar`: its character is the Chebyshev polynomial `S_m` of `χ`; (CG).
* `continuous_spinChar`, `spinChar_conj`, `spinChar_inv`: a continuous class function.
* `integral_spinChar_mul_self`, `integral_spinChar_mul_of_ne`: orthonormality under Haar.
* `spinLevel`, `integral_exp_mul_spinRep_char`: the level of `exp (κ χ)` in the spin `m / 2`.
* `spin_tilted_link`, `spin_tilted_link_inv`: for a link `x` with the weight
  `exp (κ χ(x S))`, the integral of `A ρ_m(x) B` is `u_m(κ) Z(κ) A ρ_m(S⁻¹) B`, and the
  integral of `A ρ_m(x⁻¹) B` is `u_m(κ) Z(κ) A ρ_m(S) B`.

## From which hypotheses
None.

## The domain of the theorems
SU(2), every spin `m / 2`, every real `κ`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace Aperanton.SpinsOfSU2OnTheLattice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MeanOfATiltedLink4D (integral_translate_sandwich su2SpinRep_isSchurIrreducible)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The spins on the group of the lattice -/

/-- The representation of the spin `m / 2` of SU(2), on the group of the lattice. -/
def spinRep (m : ℕ) : ContUnitaryRep SU2Group (m + 1) :=
  Aperanton.PeterWeylSU2.su2SpinRep m

theorem spinRep_isSchurIrreducible (m : ℕ) : (spinRep m).IsSchurIrreducible :=
  su2SpinRep_isSchurIrreducible m

/-- The character of the spin `m / 2`: the Chebyshev polynomial `S_m` of the character of the
defining representation. -/
def spinChar (m : ℕ) (g : SU2Group) : ℝ :=
  (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (χ g)

/-- The character of `spinRep m` is real and equal to `spinChar m`. -/
theorem spinRep_char (m : ℕ) (g : SU2Group) :
    (spinRep m).char g = ((spinChar m g : ℝ) : ℂ) := by
  have h := Aperanton.PeterWeylSU2.su2SpinRep_char_eq_chebyshev m g
  unfold spinChar
  rw [Aperanton.SU2HotWitness.charPlaq_eq g]
  exact h

theorem spinChar_zero (g : SU2Group) : spinChar 0 g = 1 := by
  unfold spinChar
  simp [Polynomial.Chebyshev.S_zero]

theorem spinChar_one (g : SU2Group) : spinChar 1 g = χ g := by
  unfold spinChar
  simp [Polynomial.Chebyshev.S_one]

theorem spinChar_add_two (m : ℕ) (g : SU2Group) :
    spinChar (m + 2) g = χ g * spinChar (m + 1) g - spinChar m g := by
  unfold spinChar
  have h := Polynomial.Chebyshev.S_add_two ℝ (m : ℤ)
  have e1 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
  have e2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  rw [e1, e2, h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

/-- **(CG).** `χ χ_j = χ_{j + 1/2} + χ_{j − 1/2}`. -/
theorem charPlaq_mul_spinChar (m : ℕ) (g : SU2Group) :
    χ g * spinChar (m + 1) g = spinChar (m + 2) g + spinChar m g := by
  rw [spinChar_add_two]
  ring

theorem continuous_spinChar (m : ℕ) : Continuous (spinChar m) := by
  unfold spinChar
  exact (Polynomial.continuous _).comp (continuous_charPlaq SU2Group su2FundRep)

theorem spinChar_conj (m : ℕ) (h g : SU2Group) : spinChar m (h * g * h⁻¹) = spinChar m g := by
  unfold spinChar
  rw [charPlaq_conj SU2Group su2FundRep h g]

theorem spinChar_inv (m : ℕ) (g : SU2Group) : spinChar m g⁻¹ = spinChar m g := by
  unfold spinChar
  rw [charPlaq_inv SU2Group su2FundRep g]

/-! ## Section 2. Orthonormality -/

theorem integral_spinChar_mul_self (m : ℕ) :
    ∫ g, spinChar m g * spinChar m g ∂(probHaar SU2Group) = 1 := by
  have h := schur_self_character_norm (Nat.succ_pos m) (spinRep m)
    (spinRep_isSchurIrreducible m)
  simp only [spinRep_char, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change spinChar m g * spinChar m g = spinChar m g ^ 2
  ring

theorem integral_spinChar_mul_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ g, spinChar m g * spinChar n g ∂(probHaar SU2Group) = 0 := by
  have hno : ∀ M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ,
      (∀ h : SU2Group, (spinRep m).ρ h * M = M * (spinRep n).ρ h) → M = 0 := fun M hM ↦
    Aperanton.PeterWeylSU2.schur_intertwiner_zero (Aperanton.PeterWeylSU2.su2SpinRep m)
      (Aperanton.PeterWeylSU2.su2SpinRep n)
      (Aperanton.PeterWeylSU2.su2SpinRep_isSubspaceIrreducible m)
      (Aperanton.PeterWeylSU2.su2SpinRep_isSubspaceIrreducible n)
      (Aperanton.PeterWeylSU2.not_isEquivRep_of_ne_dim _ _ (by omega)) M hM
  have h := schur_character_orthog (spinRep m) (spinRep n) hno
  simp only [spinRep_char, Complex.conj_ofReal] at h
  have h2 : ∫ g, ((spinChar m g * spinChar n g : ℝ) : ℂ) ∂(probHaar SU2Group) = 0 := by
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change ((spinChar m g * spinChar n g : ℝ) : ℂ) =
      ((spinChar m g : ℝ) : ℂ) * ((spinChar n g : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

/-! ## Section 3. The level of the weight `exp (κ χ)` in every spin -/

/-- The level of the weight `exp (κ χ)` in the spin `m / 2`:
`∫ exp (κ χ) χ_m / ((m + 1) ∫ exp (κ χ))`. -/
def spinLevel (m : ℕ) (κ : ℝ) : ℝ :=
  (∫ g, Real.exp (κ * χ g) * spinChar m g ∂(probHaar SU2Group)) /
    (((m : ℝ) + 1) * tiltZ χ κ)

/-- The integral of the weight against the character of the spin `m / 2`, over the dimension,
is the level times the total of the weight. -/
theorem integral_exp_mul_spinRep_char (m : ℕ) (κ : ℝ) :
    (∫ g, ((Real.exp (κ * χ g) : ℝ) : ℂ) * (spinRep m).char g ∂(probHaar SU2Group)) /
        ((m + 1 : ℕ) : ℂ) = ((spinLevel m κ * tiltZ χ κ : ℝ) : ℂ) := by
  have hZ : tiltZ χ κ ≠ 0 := (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ).ne'
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ∫ g, ((Real.exp (κ * χ g) : ℝ) : ℂ) * (spinRep m).char g ∂(probHaar SU2Group) =
      ((∫ g, Real.exp (κ * χ g) * spinChar m g ∂(probHaar SU2Group) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change ((Real.exp (κ * χ g) : ℝ) : ℂ) * (spinRep m).char g =
      ((Real.exp (κ * χ g) * spinChar m g : ℝ) : ℂ)
    rw [spinRep_char, Complex.ofReal_mul]
  have h2 : spinLevel m κ * tiltZ χ κ =
      (∫ g, Real.exp (κ * χ g) * spinChar m g ∂(probHaar SU2Group)) / ((m : ℝ) + 1) := by
    unfold spinLevel
    field_simp
  rw [h1, h2]
  push_cast
  ring

/-- **Lemma V in the spin `m / 2`.** For a link `x` with the weight `exp (κ χ(x S))`, the
integral of `A ρ_m(x) B` is the level times the total of the weight times `A ρ_m(S⁻¹) B`. -/
theorem spin_tilted_link (m : ℕ) (κ : ℝ) (S : SU2Group)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i l : Fin (m + 1)) :
    ∫ x, ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) * (A * (spinRep m).ρ x * B) i l
        ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ : ℝ) : ℂ) * (A * (spinRep m).ρ S⁻¹ * B) i l := by
  have hfc : Continuous fun g : SU2Group ↦ ((Real.exp (κ * χ g) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)))
  have hcl : ∀ h u : SU2Group, ((Real.exp (κ * χ (h * u * h⁻¹)) : ℝ) : ℂ) =
      ((Real.exp (κ * χ u) : ℝ) : ℂ) := fun h u ↦ by
    rw [charPlaq_conj SU2Group su2FundRep h u]
  have key := integral_translate_sandwich (Nat.succ_pos m) (spinRep m)
    (spinRep_isSchurIrreducible m) hfc hcl S A B i l
  beta_reduce at key
  rw [key, integral_exp_mul_spinRep_char]

/-- **Lemma V for a link in the other direction.** The integral of `A ρ_m(x⁻¹) B` against the
weight `exp (κ χ(x S))` is the level times the total of the weight times `A ρ_m(S) B`. -/
theorem spin_tilted_link_inv (m : ℕ) (κ : ℝ) (S : SU2Group)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i l : Fin (m + 1)) :
    ∫ x, ((Real.exp (κ * χ (x * S)) : ℝ) : ℂ) * (A * (spinRep m).ρ x⁻¹ * B) i l
        ∂(probHaar SU2Group) =
      ((spinLevel m κ * tiltZ χ κ : ℝ) : ℂ) * (A * (spinRep m).ρ S * B) i l := by
  have e := integral_inv_eq_self (μ := probHaar SU2Group)
    (fun x : SU2Group ↦ ((Real.exp (κ * χ (x⁻¹ * S)) : ℝ) : ℂ) *
      (A * (spinRep m).ρ x * B) i l)
  simp only [inv_inv] at e
  have hχ : ∀ x : SU2Group, χ (x⁻¹ * S) = χ (x * S⁻¹) := fun x ↦ by
    have h1 := charPlaq_inv SU2Group su2FundRep (x⁻¹ * S)
    have h2 := charPlaq_conj SU2Group su2FundRep x (S⁻¹ * x)
    rw [mul_inv_rev, inv_inv] at h1
    rw [show x * (S⁻¹ * x) * x⁻¹ = x * S⁻¹ by group] at h2
    rw [← h1, ← h2]
  rw [e]
  simp only [hχ]
  have h := spin_tilted_link m κ S⁻¹ A B i l
  rw [inv_inv] at h
  exact h

end

end Aperanton.SpinsOfSU2OnTheLattice4D
