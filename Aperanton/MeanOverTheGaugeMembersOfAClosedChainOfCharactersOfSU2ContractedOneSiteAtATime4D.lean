/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FunctionsOfTheSpinExpansionOfTheLayerOfSU2VanishAtASiteWithOneLinkOfASpinAboveZero4D
import Aperanton.HaarIntegralOfAProductOfCharactersOnSU2WithAnOpenOrAClosedBondByItsFirstFactor4D

/-!
# The mean over the gauge members of a closed chain of characters of SU(2), contracted one site
# at a time

WHAT IT BINDS. `χ`, the character of the defining representation of SU(2); the Haar measure of
SU(2) and the Haar measure `siteHaar3D` of the gauge members at the sites of a slice, with the
integral over one site first (`integral_site`); the Haar mean of two characters
(`integral_charPlaq_mul_two`); the Haar mean of a matrix over the conjugation by an irreducible
representation (`haar_conj_intertwiner_scalar`).

WHAT IT PROVES. A link of a chain from the site `a` to the site `c` is the factor
`χ (τ a * A * (τ c)⁻¹ * B)` with `A`, `B` free of the gauge members `τ`: the form of the
character at the time-like plaquette over a link of the slice, `A` the member of one slice on the
link and `B` the inverse of the member of the other.
* `integral_chi_conj`: THE MEAN OVER A CONJUGATION. `∫ χ (u * A * u⁻¹ * B) du = χ A * χ B / 2`.
* `integral_chi_inv_pair`: `∫ χ (P * u⁻¹ * B) * χ (u * Q) du = χ (B * P * Q) / 2`.
* `integral_contract_site`: A SITE IN THE MIDDLE OF A CHAIN. For `b ≠ a`, `b ≠ c` and a continuous
  function `R` of the gauge members that does not read the member at `b`: the integral of
  `χ (τ a * A * (τ b)⁻¹ * B) * (χ (τ b * C * (τ c)⁻¹ * D) * R τ)` is one half of the integral of
  `χ (τ a * (A * C) * (τ c)⁻¹ * (D * B)) * R τ`: the two links join into one link from `a` to `c`.
  `integral_contract_site_pair`: the same with no further factor and `c = a`.
* `integral_close_site`: THE LAST SITE. `∫ χ (τ a * A * (τ a)⁻¹ * B) dτ = χ A * χ B / 2`.
* `integral_four_chain`: A CLOSED CHAIN OF FOUR LINKS through four different sites
  `s₀ → s₁ → s₂ → s₃ → s₀`: the integral of the product of its four factors is
  `χ (A₀ * A₁ * A₂ * A₃) * χ (B₃ * B₂ * B₁ * B₀) / 16`.

THE PROOF. The mean over a conjugation is the trace of the Haar mean of `ρ(u) ρ(A) ρ(u)ᴴ`, a
multiple `χ A / 2` of the unit (Schur), against `ρ(B)`. At a site in the middle of a chain the
gauge member enters two factors, once inverted: `χ (P u⁻¹ B) = χ (u P⁻¹ B⁻¹)` and the Haar mean
of two characters at translates of `u` gives one character at the product. Three sites of the
closed chain of four are contracted in turn and the last is a conjugation.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `1/16 = 2⁻⁴`, one factor `1/2` for each site; at
`A i = B i = 1` the right side is `4 / 16 = 1/4`, the mean of the product of the four characters
`χ (τ s_i (τ s_(i+1))⁻¹)`.

THE FIELD IT WORKS TOWARDS. The rest of the layer of SU(2) as a sum of products with coefficients
that are not negative (the hypothesis `hrest` of the second rung, root 2405): in the expansion of
the cut layer over the choices of a spin on every link (root 2261) the choice of the spin one
half on the four links of a closed walk through four different sites has the sector
`∫ ∏ χ (linkArg τ V W e) dτ`, a closed chain of four links; by `integral_four_chain` it is the
product of the characters of the walk at the two slices over sixteen, the term of the walk in
the family of the four-link walks. `integral_contract_site` and `integral_close_site` contract a
closed chain of any length through different sites the same way.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.ClosedChainOfCharactersContracted4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
  (integral_charPlaq_mul_two)
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D (chi_mul_comm chi_inv)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D (integral_site)
open Aperanton.LevelOfSU2Rises4D (su2_char_eq)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. Two Haar means on SU(2) -/

/-- **The Haar mean of a character over a conjugation.** -/
theorem integral_chi_conj (A B : SU2Group) :
    ∫ u, χ (u * A * u⁻¹ * B) ∂μH = χ A * χ B / 2 := by
  have hirr : su2FundRep.IsSchurIrreducible :=
    su2FundRep_isSubspaceIrreducible.toIsSchurIrreducible
  have hexpand : ∀ x : SU2Group, su2FundRep.char (x * A * x⁻¹ * B) =
      ∑ i : Fin 2, ∑ k : Fin 2,
        (su2FundRep.ρ x * su2FundRep.ρ A * (su2FundRep.ρ x)ᴴ) i k * su2FundRep.ρ B k i := by
    intro x
    unfold ContUnitaryRep.char
    rw [su2FundRep.ρ_mul, su2FundRep.ρ_mul, su2FundRep.ρ_mul, su2FundRep.ρ_inv]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hC : ∫ x, su2FundRep.char (x * A * x⁻¹ * B) ∂μH =
      su2FundRep.char A / ((2 : ℕ) : ℂ) * su2FundRep.char B := by
    simp_rw [hexpand]
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun i x ↦ ∑ k : Fin 2,
        (su2FundRep.ρ x * su2FundRep.ρ A * (su2FundRep.ρ x)ᴴ) i k * su2FundRep.ρ B k i)
      (fun i _ ↦ integrable_finsetSum _ fun k _ ↦
        (continuous_integrable_probHaar
          (continuous_sandwich_entry su2FundRep su2FundRep (su2FundRep.ρ A) i k)).mul_const _)]
    have hinner : (∑ i : Fin 2, ∫ x : SU2Group, (∑ k : Fin 2,
        (su2FundRep.ρ x * su2FundRep.ρ A * (su2FundRep.ρ x)ᴴ) i k * su2FundRep.ρ B k i)
          ∂μH) =
        (haarIntertwiner su2FundRep su2FundRep (su2FundRep.ρ A) * su2FundRep.ρ B).trace := by
      change (∑ i : Fin 2, ∫ x : SU2Group, (∑ k : Fin 2,
          (su2FundRep.ρ x * su2FundRep.ρ A * (su2FundRep.ρ x)ᴴ) i k * su2FundRep.ρ B k i)
            ∂μH) =
        ∑ i : Fin 2, ∑ k : Fin 2,
          haarIntertwiner su2FundRep su2FundRep (su2FundRep.ρ A) i k * su2FundRep.ρ B k i
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ
        (f := fun k x ↦
          (su2FundRep.ρ x * su2FundRep.ρ A * (su2FundRep.ρ x)ᴴ) i k * su2FundRep.ρ B k i)
        (fun k _ ↦ (continuous_integrable_probHaar
          (continuous_sandwich_entry su2FundRep su2FundRep (su2FundRep.ρ A) i k)).mul_const _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MeasureTheory.integral_mul_const]
      rfl
    rw [hinner, haar_conj_intertwiner_scalar (by norm_num : 0 < 2) su2FundRep hirr A,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rfl
  have e1 : (fun x : SU2Group ↦ su2FundRep.char (x * A * x⁻¹ * B)) =
      fun x ↦ ((χ (x * A * x⁻¹ * B) : ℝ) : ℂ) := by
    funext x
    exact su2_char_eq _
  have hof : ∫ x, ((χ (x * A * x⁻¹ * B) : ℝ) : ℂ) ∂μH =
      ((∫ x, χ (x * A * x⁻¹ * B) ∂μH : ℝ) : ℂ) := integral_ofReal
  rw [e1, hof, su2_char_eq A, su2_char_eq B] at hC
  have h3 : ((∫ u, χ (u * A * u⁻¹ * B) ∂μH : ℝ) : ℂ) = ((χ A * χ B / 2 : ℝ) : ℂ) := by
    rw [hC]
    push_cast
    ring
  exact_mod_cast h3

/-- The Haar mean of two characters, the member inverted in the first. -/
theorem integral_chi_inv_pair (P B Q : SU2Group) :
    ∫ u, χ (P * u⁻¹ * B) * χ (u * Q) ∂μH = χ (B * P * Q) / 2 := by
  have h1 : ∀ u : SU2Group, χ (P * u⁻¹ * B) = χ (u * (P⁻¹ * B⁻¹)) := fun u ↦ by
    have e : (u * (P⁻¹ * B⁻¹))⁻¹ = B * (P * u⁻¹) := by group
    rw [← chi_inv (u * (P⁻¹ * B⁻¹)), e, chi_mul_comm B]
  simp only [h1]
  rw [integral_charPlaq_mul_two]
  have e2 : Q⁻¹ * (P⁻¹ * B⁻¹) = (B * P * Q)⁻¹ := by group
  rw [e2, chi_inv]

/-! ## Section 2. The gauge members of the sites: a site in the middle of a chain, the last
site -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [∀ a, NeZero (M a)] in
/-- The factor of a link of a chain is continuous in the gauge members. -/
theorem continuous_chain (a c : Site3D M) (A B : SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ χ (τ a * A * (τ c)⁻¹ * B) :=
  (continuous_charPlaq SU2Group su2FundRep).comp
    ((((continuous_apply a).mul continuous_const).mul (continuous_apply c).inv).mul
      continuous_const)

/-- **A site in the middle of a chain.** The gauge member at `b` enters the link from `a` to `b`
and the link from `b` to `c`; its mean joins them into one link from `a` to `c`, with the
factor one half. -/
theorem integral_contract_site {a b c : Site3D M} (hba : b ≠ a) (hbc : b ≠ c)
    (A B C D : SU2Group) {R : (Site3D M → SU2Group) → ℝ} (hR : Continuous R)
    (hRb : ∀ (τ : Site3D M → SU2Group) (u : SU2Group), R (Function.update τ b u) = R τ) :
    ∫ τ, χ (τ a * A * (τ b)⁻¹ * B) * (χ (τ b * C * (τ c)⁻¹ * D) * R τ)
        ∂(siteHaar3D SU2Group M) =
      1 / 2 * ∫ τ, χ (τ a * (A * C) * (τ c)⁻¹ * (D * B)) * R τ ∂(siteHaar3D SU2Group M) := by
  have hH : Continuous fun τ : Site3D M → SU2Group ↦
      χ (τ a * A * (τ b)⁻¹ * B) * (χ (τ b * C * (τ c)⁻¹ * D) * R τ) :=
    (continuous_chain a b A B).mul ((continuous_chain b c C D).mul hR)
  rw [integral_site b hH, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  have hin : ∀ u : SU2Group,
      χ (Function.update τ b u a * A * (Function.update τ b u b)⁻¹ * B) *
          (χ (Function.update τ b u b * C * (Function.update τ b u c)⁻¹ * D) *
            R (Function.update τ b u)) =
        χ (τ a * A * u⁻¹ * B) * χ (u * (C * (τ c)⁻¹ * D)) * R τ := fun u ↦ by
    have e0 : u * C * (τ c)⁻¹ * D = u * (C * (τ c)⁻¹ * D) := by group
    rw [Function.update_self, Function.update_of_ne hba.symm, Function.update_of_ne hbc.symm,
      hRb, e0]
    ring
  simp only [hin]
  rw [integral_mul_const, integral_chi_inv_pair (τ a * A) B (C * (τ c)⁻¹ * D)]
  have e : χ (B * (τ a * A) * (C * (τ c)⁻¹ * D)) =
      χ (τ a * (A * C) * (τ c)⁻¹ * (D * B)) := by
    have e1 : B * (τ a * A) * (C * (τ c)⁻¹ * D) = B * (τ a * (A * C) * (τ c)⁻¹ * D) := by
      group
    have e2 : τ a * (A * C) * (τ c)⁻¹ * D * B = τ a * (A * C) * (τ c)⁻¹ * (D * B) := by group
    rw [e1, chi_mul_comm B, e2]
  rw [e]
  ring

/-- A site in the middle of a closed chain of two links: the two links join into a link from
`a` to `a`. -/
theorem integral_contract_site_pair {a b : Site3D M} (hba : b ≠ a) (A B C D : SU2Group) :
    ∫ τ, χ (τ a * A * (τ b)⁻¹ * B) * χ (τ b * C * (τ a)⁻¹ * D) ∂(siteHaar3D SU2Group M) =
      1 / 2 * ∫ τ, χ (τ a * (A * C) * (τ a)⁻¹ * (D * B)) ∂(siteHaar3D SU2Group M) := by
  have h := integral_contract_site hba hba A B C D
    (R := fun _ : Site3D M → SU2Group ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl)
  simpa only [mul_one] using h

/-- **The last site of a closed chain**: a mean over a conjugation. -/
theorem integral_close_site (a : Site3D M) (A B : SU2Group) :
    ∫ τ, χ (τ a * A * (τ a)⁻¹ * B) ∂(siteHaar3D SU2Group M) = χ A * χ B / 2 := by
  have hH : Continuous fun τ : Site3D M → SU2Group ↦ χ (τ a * A * (τ a)⁻¹ * B) :=
    continuous_chain a a A B
  have hin : ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
      χ (Function.update τ a u a * A * (Function.update τ a u a)⁻¹ * B) =
        χ (u * A * u⁻¹ * B) := fun τ u ↦ by
    rw [Function.update_self]
  rw [integral_site a hH]
  simp only [hin, integral_chi_conj]
  simp

/-! ## Section 3. A closed chain of four links -/

/-- **The mean over the gauge members of a closed chain of four links through four different
sites** is the product of the characters of the two words over sixteen. -/
theorem integral_four_chain {s₀ s₁ s₂ s₃ : Site3D M} (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂)
    (h03 : s₀ ≠ s₃) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : SU2Group) :
    ∫ τ, χ (τ s₀ * A₀ * (τ s₁)⁻¹ * B₀) * (χ (τ s₁ * A₁ * (τ s₂)⁻¹ * B₁) *
        (χ (τ s₂ * A₂ * (τ s₃)⁻¹ * B₂) * χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃)))
      ∂(siteHaar3D SU2Group M) =
      χ (A₀ * A₁ * A₂ * A₃) * χ (B₃ * B₂ * B₁ * B₀) / 16 := by
  have hR1 : Continuous fun τ : Site3D M → SU2Group ↦
      χ (τ s₂ * A₂ * (τ s₃)⁻¹ * B₂) * χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) :=
    (continuous_chain s₂ s₃ A₂ B₂).mul (continuous_chain s₃ s₀ A₃ B₃)
  have hR1b : ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
      χ (Function.update τ s₁ u s₂ * A₂ * (Function.update τ s₁ u s₃)⁻¹ * B₂) *
          χ (Function.update τ s₁ u s₃ * A₃ * (Function.update τ s₁ u s₀)⁻¹ * B₃) =
        χ (τ s₂ * A₂ * (τ s₃)⁻¹ * B₂) * χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) := fun τ u ↦ by
    rw [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h01]
  have hR2 : Continuous fun τ : Site3D M → SU2Group ↦ χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) :=
    continuous_chain s₃ s₀ A₃ B₃
  have hR2b : ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
      χ (Function.update τ s₂ u s₃ * A₃ * (Function.update τ s₂ u s₀)⁻¹ * B₃) =
        χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) := fun τ u ↦ by
    rw [Function.update_of_ne h23.symm, Function.update_of_ne h02]
  have eB : B₃ * (B₂ * (B₁ * B₀)) = B₃ * B₂ * B₁ * B₀ := by group
  rw [integral_contract_site h01.symm h12 A₀ B₀ A₁ B₁ hR1 hR1b,
    integral_contract_site h02.symm h23 (A₀ * A₁) (B₁ * B₀) A₂ B₂ hR2 hR2b,
    integral_contract_site_pair h03.symm (A₀ * A₁ * A₂) (B₂ * (B₁ * B₀)) A₃ B₃,
    integral_close_site, eB]
  ring

end

end Aperanton.ClosedChainOfCharactersContracted4D
