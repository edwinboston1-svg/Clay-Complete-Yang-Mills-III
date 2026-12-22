/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
import Aperanton.CentrelessAdjointFrustration
import Aperanton.LevelOfSU2RisesWithTheTiltAndTheBoundOfAWordAtTheLevelOfFourCouplings4D

/-!
# The Haar integral of a product of characters on SU(2), with an open or a closed bond, by its
first factor

Namespace `Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D`.

`χ` is the character of the defining representation of SU(2) and the integrals are Haar
integrals over `τ`. The factors are characters `χ (τ * X)` with `X` free of `τ`: the form that
every plaquette of a layer takes at a gauge member of one site.

* `rr`: the factor of the recursion, `rr 1 = 1`, `rr 3 = 2/3`, `rr 5 = 1/2`, zero otherwise;
  `rr_nonneg`, `rr_le_one`.
* `integral_chi_first`: THE OPEN BOND. For a finite set `S` of at most five indices,
  `∫ χ (τ * Y) ∏_{f ∈ S} χ (τ * X f)` is `rr (card S)` times the sum over `f ∈ S` of
  `χ ((X f)⁻¹ * Y) / 2` times `∫ ∏_{j ∈ S, j ≠ f} χ (τ * X j)`.
* `integral_commutator`: `∫ χ (τ * W * τ⁻¹ * W⁻¹) = χ W ^ 2 / 2`.
* `integral_chi_closed`: THE CLOSED BOND. For a finite set `S` of at most four indices,
  `∫ χ (τ * W * τ⁻¹ * W⁻¹) ∏_{f ∈ S} χ (τ * X f)` is `rr (card S + 1)` times the sum of
  `χ W ^ 2 / 2` times `∫ ∏_{f ∈ S} χ (τ * X f)` and, over `f ∈ S`, of `1/2` times
  `∫ χ (τ * (W * X f * W⁻¹)) ∏_{j ∈ S, j ≠ f} χ (τ * X j)`.

The closed bond is the open bond with one more index. With the four units `qUnit` (the
elements of SU(2) with the first columns `(1, 0)`, `(i, 0)`, `(0, 1)`, `(0, i)`),
`∑_a χ (A * q_a) χ (B * q_a) = 2 χ (B⁻¹ * A)` (`sum_qUnit`), because the four numbers
`χ (A * q_a)` are twice the real coordinates of the first column of `A`. Hence
`χ (τ * W * τ⁻¹ * W⁻¹) = ½ ∑_a χ (τ * (W * q_a)) χ (τ * (q_a * W))` (`chi_commutator_eq`) and
`∑_a χ (X⁻¹ * q_a * W) χ (τ * (W * q_a)) = 2 χ (τ * (W * X * W⁻¹))` (`sum_qUnit_glue`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
open Aperanton.SU2HotWitness (charPlaq_eq su2_entry01)
open Aperanton.LevelOfSU2Rises4D (su2_char_eq)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The factor of the recursion -/

/-- The factor of the recursion on the first factor, at `n` other factors. -/
def rr : ℕ → ℝ
  | 1 => 1
  | 3 => 2 / 3
  | 5 => 1 / 2
  | _ => 0

theorem rr_nonneg (n : ℕ) : 0 ≤ rr n := by
  unfold rr
  split <;> norm_num

theorem rr_le_one (n : ℕ) : rr n ≤ 1 := by
  unfold rr
  split <;> norm_num

/-! ## Section 2. The character: class function, inverse, continuity -/

theorem chi_mul_comm (x y : SU2Group) : χ (x * y) = χ (y * x) := by
  have hcp : ∀ z : SU2Group, χ z = (Matrix.trace (su2FundRep.ρ z)).re := fun _ ↦ rfl
  rw [hcp, hcp, su2FundRep.ρ_mul, su2FundRep.ρ_mul, Matrix.trace_mul_comm]

theorem chi_inv (x : SU2Group) : χ x⁻¹ = χ x :=
  charPlaq_inv SU2Group su2FundRep x

theorem continuous_chi_mul (X : SU2Group) : Continuous fun τ : SU2Group ↦ χ (τ * X) := by
  have h : (fun τ : SU2Group ↦ χ (τ * X)) = fun τ ↦ lin (col X) τ := by
    funext τ
    rw [charPlaq_mul_eq_lin]
  rw [h]
  exact continuous_lin (col X)

/-- A continuous function on SU(2) is integrable for the Haar measure. -/
theorem integrable_of_continuous_su2 {f : SU2Group → ℝ} (hf : Continuous f) :
    Integrable f μH :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_prod_chi {ι : Type*} (S : Finset ι) (X : ι → SU2Group) :
    Continuous fun τ : SU2Group ↦ ∏ f ∈ S, χ (τ * X f) :=
  continuous_finsetProd S fun f _ ↦ continuous_chi_mul (X f)

/-! ## Section 3. An odd number of factors -/

theorem integral_chi_one (Y : SU2Group) : ∫ τ, χ (τ * Y) ∂μH = 0 := by
  have h : (fun τ : SU2Group ↦ χ (τ * Y)) = fun τ ↦ lin (col Y) τ := by
    funext τ
    rw [charPlaq_mul_eq_lin]
  rw [h, integral_lin_one]

theorem integral_chi_three (Y X0 X1 : SU2Group) :
    ∫ τ, χ (τ * Y) * χ (τ * X0) * χ (τ * X1) ∂μH = 0 := by
  have h : (fun τ : SU2Group ↦ χ (τ * Y) * χ (τ * X0) * χ (τ * X1)) =
      fun τ ↦ lin (col Y) τ * lin (col X0) τ * lin (col X1) τ := by
    funext τ
    simp only [charPlaq_mul_eq_lin]
  rw [h, integral_lin_three]

theorem integral_chi_five (Y X0 X1 X2 X3 : SU2Group) :
    ∫ τ, χ (τ * Y) * χ (τ * X0) * χ (τ * X1) * χ (τ * X2) * χ (τ * X3) ∂μH = 0 := by
  have h : (fun τ : SU2Group ↦ χ (τ * Y) * χ (τ * X0) * χ (τ * X1) * χ (τ * X2) * χ (τ * X3)) =
      fun τ ↦ lin (col Y) τ * lin (col X0) τ * lin (col X1) τ * lin (col X2) τ *
        lin (col X3) τ := by
    funext τ
    simp only [charPlaq_mul_eq_lin]
  rw [h, integral_lin_five]

/-! ## Section 4. The open bond, for factors indexed by `Fin n` -/

/-- The recursion on the first factor, for `n ≤ 5` other factors indexed by `Fin n`. -/
theorem integral_chi_first_fin (Y : SU2Group) (n : ℕ) (hn : n ≤ 5) (X : Fin n → SU2Group) :
    ∫ τ, χ (τ * Y) * ∏ i, χ (τ * X i) ∂μH =
      rr n * ∑ i, χ ((X i)⁻¹ * Y) / 2 *
        ∫ τ, ∏ j, (if j = i then 1 else χ (τ * X j)) ∂μH := by
  interval_cases n
  · -- no other factor
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_empty, mul_zero]
    exact integral_chi_one Y
  · -- one other factor
    have hL : (fun τ : SU2Group ↦ χ (τ * Y) * ∏ i : Fin 1, χ (τ * X i)) =
        fun τ ↦ χ (τ * Y) * χ (τ * X 0) := by
      funext τ
      rw [Fin.prod_univ_one]
    have h0 : (fun τ : SU2Group ↦ ∏ j : Fin 1, (if j = 0 then 1 else χ (τ * X j))) =
        fun _ ↦ (1 : ℝ) := by
      funext τ
      rw [Fin.prod_univ_one]
      simp
    rw [hL, Fin.sum_univ_one, h0, integral_charPlaq_mul_two]
    simp [rr]
  · -- two other factors
    have hL : (fun τ : SU2Group ↦ χ (τ * Y) * ∏ i : Fin 2, χ (τ * X i)) =
        fun τ ↦ χ (τ * Y) * χ (τ * X 0) * χ (τ * X 1) := by
      funext τ
      rw [Fin.prod_univ_two]
      ring
    rw [hL, integral_chi_three]
    simp [rr]
  · -- three other factors
    have hL : (fun τ : SU2Group ↦ χ (τ * Y) * ∏ i : Fin 3, χ (τ * X i)) =
        fun τ ↦ χ (τ * Y) * χ (τ * X 0) * χ (τ * X 1) * χ (τ * X 2) := by
      funext τ
      rw [Fin.prod_univ_three]
      ring
    have h0 : (fun τ : SU2Group ↦ ∏ j : Fin 3, (if j = 0 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 1) * χ (τ * X 2) := by
      funext τ
      rw [Fin.prod_univ_three]
      simp
    have h1 : (fun τ : SU2Group ↦ ∏ j : Fin 3, (if j = 1 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 0) * χ (τ * X 2) := by
      funext τ
      rw [Fin.prod_univ_three]
      simp
    have h2 : (fun τ : SU2Group ↦ ∏ j : Fin 3, (if j = 2 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 0) * χ (τ * X 1) := by
      funext τ
      rw [Fin.prod_univ_three]
      simp
    rw [hL, Fin.sum_univ_three, h0, h1, h2, integral_charPlaq_mul_four,
      integral_charPlaq_mul_two, integral_charPlaq_mul_two, integral_charPlaq_mul_two]
    simp only [← gr_col]
    have hr : rr 3 = 2 / 3 := rfl
    rw [hr]
  · -- four other factors
    have hL : (fun τ : SU2Group ↦ χ (τ * Y) * ∏ i : Fin 4, χ (τ * X i)) =
        fun τ ↦ χ (τ * Y) * χ (τ * X 0) * χ (τ * X 1) * χ (τ * X 2) * χ (τ * X 3) := by
      funext τ
      rw [Fin.prod_univ_four]
      ring
    rw [hL, integral_chi_five]
    simp [rr]
  · -- five other factors
    have hL : (fun τ : SU2Group ↦ χ (τ * Y) * ∏ i : Fin 5, χ (τ * X i)) =
        fun τ ↦ χ (τ * Y) * χ (τ * X 0) * χ (τ * X 1) * χ (τ * X 2) * χ (τ * X 3) *
          χ (τ * X 4) := by
      funext τ
      rw [Fin.prod_univ_five]
      ring
    have h0 : (fun τ : SU2Group ↦ ∏ j : Fin 5, (if j = 0 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 1) * χ (τ * X 2) * χ (τ * X 3) * χ (τ * X 4) := by
      funext τ
      rw [Fin.prod_univ_five]
      simp
    have h1 : (fun τ : SU2Group ↦ ∏ j : Fin 5, (if j = 1 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 0) * χ (τ * X 2) * χ (τ * X 3) * χ (τ * X 4) := by
      funext τ
      rw [Fin.prod_univ_five]
      simp
    have h2 : (fun τ : SU2Group ↦ ∏ j : Fin 5, (if j = 2 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 0) * χ (τ * X 1) * χ (τ * X 3) * χ (τ * X 4) := by
      funext τ
      rw [Fin.prod_univ_five]
      simp
    have h3 : (fun τ : SU2Group ↦ ∏ j : Fin 5, (if j = 3 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 0) * χ (τ * X 1) * χ (τ * X 2) * χ (τ * X 4) := by
      funext τ
      rw [Fin.prod_univ_five]
      simp
    have h4 : (fun τ : SU2Group ↦ ∏ j : Fin 5, (if j = 4 then 1 else χ (τ * X j))) =
        fun τ ↦ χ (τ * X 0) * χ (τ * X 1) * χ (τ * X 2) * χ (τ * X 3) := by
      funext τ
      rw [Fin.prod_univ_five]
      simp
    rw [hL, Fin.sum_univ_five, h0, h1, h2, h3, h4, integral_charPlaq_mul_six,
      integral_charPlaq_mul_four, integral_charPlaq_mul_four, integral_charPlaq_mul_four,
      integral_charPlaq_mul_four, integral_charPlaq_mul_four]
    simp only [← gr_col]
    have hr : rr 5 = 1 / 2 := rfl
    rw [hr]
    ring

/-! ## Section 5. The open bond, for factors indexed by a finite set -/

/-- A product over a finite set less one member, as a product over the set. -/
theorem prod_erase_eq_prod_ite {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℝ)
    (f₀ : ι) : ∏ j ∈ S.erase f₀, F j = ∏ j ∈ S, (if j = f₀ then 1 else F j) := by
  have h1 : ∏ j ∈ S.erase f₀, (if j = f₀ then 1 else F j) =
      ∏ j ∈ S, (if j = f₀ then 1 else F j) :=
    Finset.prod_erase S (by simp)
  rw [← h1]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [Finset.ne_of_mem_erase hj]

/-- A product over a finite set as a product over `Fin` of its number of members. -/
theorem prod_eq_prod_fin {ι : Type*} (S : Finset ι) (F : ι → ℝ) :
    ∏ f ∈ S, F f = ∏ i : Fin S.card, F (S.equivFin.symm i).1 := by
  rw [← Finset.prod_coe_sort S F]
  exact (Equiv.prod_comp S.equivFin.symm fun s : S ↦ F s.1).symm

/-- A sum over a finite set as a sum over `Fin` of its number of members. -/
theorem sum_eq_sum_fin {ι : Type*} (S : Finset ι) (F : ι → ℝ) :
    ∑ f ∈ S, F f = ∑ i : Fin S.card, F (S.equivFin.symm i).1 := by
  rw [← Finset.sum_coe_sort S F]
  exact (Equiv.sum_comp S.equivFin.symm fun s : S ↦ F s.1).symm

/-- **The open bond.** For a finite set `S` of at most five indices, the Haar integral of
`χ (τ * Y)` times the product over `S` of the `χ (τ * X f)` is `rr (card S)` times the sum
over `f ∈ S` of `χ ((X f)⁻¹ * Y) / 2` times the integral of the product over the other
indices. -/
theorem integral_chi_first {ι : Type*} [DecidableEq ι] (Y : SU2Group) (S : Finset ι)
    (hS : S.card ≤ 5) (X : ι → SU2Group) :
    ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      rr S.card * ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
        ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH := by
  have hL : (fun τ : SU2Group ↦ χ (τ * Y) * ∏ f ∈ S, χ (τ * X f)) =
      fun τ ↦ χ (τ * Y) * ∏ i : Fin S.card, χ (τ * X (S.equivFin.symm i).1) := by
    funext τ
    rw [prod_eq_prod_fin S fun f ↦ χ (τ * X f)]
  rw [hL, integral_chi_first_fin Y S.card hS fun i ↦ X (S.equivFin.symm i).1,
    sum_eq_sum_fin S fun f ↦ χ ((X f)⁻¹ * Y) / 2 * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change ∏ j : Fin S.card, (if j = i then 1 else χ (τ * X (S.equivFin.symm j).1)) =
    ∏ j ∈ S.erase (S.equivFin.symm i).1, χ (τ * X j)
  rw [prod_erase_eq_prod_ite S (fun j ↦ χ (τ * X j)) (S.equivFin.symm i).1,
    prod_eq_prod_fin S fun j ↦ if j = (S.equivFin.symm i).1 then 1 else χ (τ * X j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hiff : ((S.equivFin.symm j).1 = (S.equivFin.symm i).1) ↔ j = i :=
    ⟨fun h ↦ S.equivFin.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
  by_cases hji : j = i
  · subst hji
    simp
  · have hne : ¬ ((S.equivFin.symm j).1 = (S.equivFin.symm i).1) := fun h ↦ hji (hiff.mp h)
    simp [hji, hne]

/-! ## Section 6. The four units and the three sums -/

/-- The four units: the elements of SU(2) with the first columns `(1, 0)`, `(i, 0)`, `(0, 1)`,
`(0, i)`. -/
def qUnit : Fin 4 → SU2Group :=
  ![su2OfPair 1 0 (by simp), su2OfPair Complex.I 0 (by simp), su2OfPair 0 1 (by simp),
    su2OfPair 0 Complex.I (by simp)]

theorem col_qUnit_zero : col (qUnit 0) = (1, 0) := rfl

theorem col_qUnit_one : col (qUnit 1) = (Complex.I, 0) := rfl

theorem col_qUnit_two : col (qUnit 2) = (0, 1) := rfl

theorem col_qUnit_three : col (qUnit 3) = (0, Complex.I) := rfl

/-- **The sum over the four units.** `∑_a χ (A * q_a) χ (B * q_a) = 2 χ (B⁻¹ * A)`. -/
theorem sum_qUnit (A B : SU2Group) :
    ∑ a, χ (A * qUnit a) * χ (B * qUnit a) = 2 * χ (B⁻¹ * A) := by
  have hgr : χ (B⁻¹ * A) = 2 * gr (col A) (col B) := by
    rw [gr_col]
    ring
  rw [hgr, Fin.sum_univ_four]
  simp only [charPlaq_mul_eq_lin, col_qUnit_zero, col_qUnit_one, col_qUnit_two,
    col_qUnit_three]
  unfold lin gr col
  rw [su2_entry01 A, su2_entry01 B]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, mul_one, add_zero, zero_add,
    zero_sub, neg_neg, mul_neg, neg_mul, sub_neg_eq_add]
  ring

/-- The character at a commutator as a sum over the four units. -/
theorem chi_commutator_eq (τ W : SU2Group) :
    χ (τ * W * τ⁻¹ * W⁻¹) =
      1 / 2 * ∑ a, χ (τ * (W * qUnit a)) * χ (τ * (qUnit a * W)) := by
  have h1 := sum_qUnit (τ * W) (W * τ)
  have e1 : ∀ a, χ (τ * (W * qUnit a)) * χ (τ * (qUnit a * W)) =
      χ (τ * W * qUnit a) * χ (W * τ * qUnit a) := by
    intro a
    have ea : τ * (W * qUnit a) = τ * W * qUnit a := by group
    have eb : χ (τ * (qUnit a * W)) = χ (W * τ * qUnit a) := by
      have e : τ * (qUnit a * W) = (τ * qUnit a) * W := by group
      rw [e, chi_mul_comm]
      congr 1
      group
    rw [ea, eb]
  have e2 : χ ((W * τ)⁻¹ * (τ * W)) = χ (τ * W * τ⁻¹ * W⁻¹) := by
    have e : (W * τ)⁻¹ * (τ * W) = τ⁻¹ * (W⁻¹ * τ * W) := by group
    rw [e, chi_mul_comm]
    have e' : W⁻¹ * τ * W * τ⁻¹ = W⁻¹ * (τ * W * τ⁻¹) := by group
    rw [e', chi_mul_comm]
  rw [Finset.sum_congr rfl fun a _ ↦ e1 a, h1, e2]
  ring

/-- The gluing sum over the four units. -/
theorem sum_qUnit_glue (τ W X : SU2Group) :
    ∑ a, χ (X⁻¹ * (qUnit a * W)) * χ (τ * (W * qUnit a)) =
      2 * χ (τ * (W * X * W⁻¹)) := by
  have h1 := sum_qUnit (τ * W) (W * X⁻¹)
  have e1 : ∀ a, χ (X⁻¹ * (qUnit a * W)) * χ (τ * (W * qUnit a)) =
      χ (τ * W * qUnit a) * χ (W * X⁻¹ * qUnit a) := by
    intro a
    have ea : τ * (W * qUnit a) = τ * W * qUnit a := by group
    have eb : χ (X⁻¹ * (qUnit a * W)) = χ (W * X⁻¹ * qUnit a) := by
      have e : X⁻¹ * (qUnit a * W) = (X⁻¹ * qUnit a) * W := by group
      rw [e, chi_mul_comm]
      congr 1
      group
    rw [ea, eb]
    ring
  have e2 : χ ((W * X⁻¹)⁻¹ * (τ * W)) = χ (τ * (W * X * W⁻¹)) := by
    have e : (W * X⁻¹)⁻¹ * (τ * W) = (X * W⁻¹) * (τ * W) := by group
    rw [e, chi_mul_comm]
    congr 1
    group
  rw [Finset.sum_congr rfl fun a _ ↦ e1 a, h1, e2]

/-! ## Section 7. The commutator alone -/

theorem continuous_chi_commutator (W : SU2Group) :
    Continuous fun τ : SU2Group ↦ χ (τ * W * τ⁻¹ * W⁻¹) := by
  have h : (fun τ : SU2Group ↦ χ (τ * W * τ⁻¹ * W⁻¹)) =
      fun τ ↦ 1 / 2 * ∑ a, χ (τ * (W * qUnit a)) * χ (τ * (qUnit a * W)) := by
    funext τ
    exact chi_commutator_eq τ W
  rw [h]
  exact continuous_const.mul (continuous_finsetSum _ fun a _ ↦
    (continuous_chi_mul (W * qUnit a)).mul (continuous_chi_mul (qUnit a * W)))

/-- **The Haar mean of the character at a commutator.** -/
theorem integral_commutator (W : SU2Group) :
    ∫ τ, χ (τ * W * τ⁻¹ * W⁻¹) ∂μH = χ W ^ 2 / 2 := by
  have hirr : su2FundRep.IsSchurIrreducible :=
    su2FundRep_isSubspaceIrreducible.toIsSchurIrreducible
  have h := haar_commutator_char_fixed_right (by norm_num : 0 < 2) su2FundRep hirr W
  have e1 : (fun x : SU2Group ↦ su2FundRep.char (x * W * x⁻¹ * W⁻¹)) =
      fun x ↦ ((χ (x * W * x⁻¹ * W⁻¹) : ℝ) : ℂ) := by
    funext x
    exact su2_char_eq _
  have hof : ∫ x, ((χ (x * W * x⁻¹ * W⁻¹) : ℝ) : ℂ) ∂μH =
      ((∫ x, χ (x * W * x⁻¹ * W⁻¹) ∂μH : ℝ) : ℂ) := integral_ofReal
  rw [e1, hof, su2_char_eq W] at h
  have h2 : ‖((χ W : ℝ) : ℂ)‖ ^ 2 = χ W ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h2] at h
  have h3 : ((∫ τ, χ (τ * W * τ⁻¹ * W⁻¹) ∂μH : ℝ) : ℂ) = ((χ W ^ 2 / 2 : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h3

/-! ## Section 8. The closed bond -/

/-- A finite set of indices with one more member. -/
def optSet {ι : Type*} [DecidableEq ι] (S : Finset ι) : Finset (Option ι) :=
  insert none (S.map Function.Embedding.some)

theorem none_notMem_map {ι : Type*} (S : Finset ι) :
    (none : Option ι) ∉ S.map Function.Embedding.some := by
  simp

theorem card_optSet {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (optSet S).card = S.card + 1 := by
  unfold optSet
  rw [Finset.card_insert_of_notMem (none_notMem_map S), Finset.card_map]

theorem prod_optSet {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : Option ι → ℝ) :
    ∏ o ∈ optSet S, F o = F none * ∏ f ∈ S, F (some f) := by
  unfold optSet
  rw [Finset.prod_insert (none_notMem_map S), Finset.prod_map]
  rfl

theorem sum_optSet {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : Option ι → ℝ) :
    ∑ o ∈ optSet S, F o = F none + ∑ f ∈ S, F (some f) := by
  unfold optSet
  rw [Finset.sum_insert (none_notMem_map S), Finset.sum_map]
  rfl

theorem prod_optSet_erase_none {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : Option ι → ℝ) : ∏ o ∈ (optSet S).erase none, F o = ∏ f ∈ S, F (some f) := by
  unfold optSet
  rw [Finset.erase_insert (none_notMem_map S), Finset.prod_map]
  rfl

theorem optSet_erase_some {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι) :
    (optSet S).erase (some f) = optSet (S.erase f) := by
  ext o
  cases o with
  | none => simp [optSet]
  | some g => simp [optSet]

/-- The factors over the set with one more member. -/
def optFun {ι : Type*} (Z : SU2Group) (X : ι → SU2Group) : Option ι → SU2Group
  | none => Z
  | some f => X f

theorem optFun_none {ι : Type*} (Z : SU2Group) (X : ι → SU2Group) : optFun Z X none = Z :=
  rfl

theorem optFun_some {ι : Type*} (Z : SU2Group) (X : ι → SU2Group) (f : ι) :
    optFun Z X (some f) = X f :=
  rfl

/-- The open bond with the first factor at a unit and one more factor. -/
theorem integral_chi_first_unit {ι : Type*} [DecidableEq ι] (W : SU2Group) (S : Finset ι)
    (hS : S.card ≤ 4) (X : ι → SU2Group) (a : Fin 4) :
    ∫ τ, χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) ∂μH =
      rr (S.card + 1) * (χ ((W * qUnit a)⁻¹ * (qUnit a * W)) / 2 *
          ∫ τ, ∏ f ∈ S, χ (τ * X f) ∂μH +
        ∑ f ∈ S, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          ∫ τ, χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH) := by
  have h := integral_chi_first (qUnit a * W) (optSet S) (by rw [card_optSet]; omega)
    (optFun (W * qUnit a) X)
  simp only [prod_optSet, sum_optSet, card_optSet, prod_optSet_erase_none, optSet_erase_some,
    optFun_none, optFun_some] at h
  exact h

/-- **The closed bond.** For a finite set `S` of at most four indices, the Haar integral of the
character at the commutator of `τ` and `W` times the product over `S` of the `χ (τ * X f)`. -/
theorem integral_chi_closed {ι : Type*} [DecidableEq ι] (W : SU2Group) (S : Finset ι)
    (hS : S.card ≤ 4) (X : ι → SU2Group) :
    ∫ τ, χ (τ * W * τ⁻¹ * W⁻¹) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      rr (S.card + 1) * (χ W ^ 2 / 2 * ∫ τ, ∏ f ∈ S, χ (τ * X f) ∂μH +
        ∑ f ∈ S, 1 / 2 * ∫ τ, χ (τ * (W * X f * W⁻¹)) *
          ∏ j ∈ S.erase f, χ (τ * X j) ∂μH) := by
  have cP : Continuous fun τ : SU2Group ↦ ∏ f ∈ S, χ (τ * X f) := continuous_prod_chi S X
  have cT : ∀ a : Fin 4, Continuous fun τ : SU2Group ↦
      χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) :=
    fun a ↦ (continuous_chi_mul _).mul ((continuous_chi_mul _).mul cP)
  -- the integrand as a sum over the units
  have hI : (fun τ : SU2Group ↦ χ (τ * W * τ⁻¹ * W⁻¹) * ∏ f ∈ S, χ (τ * X f)) =
      fun τ ↦ 1 / 2 * ∑ a : Fin 4,
        χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) := by
    funext τ
    rw [chi_commutator_eq τ W, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hsum : ∫ τ, ∑ a : Fin 4,
      χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) ∂μH =
      ∑ a : Fin 4, ∫ τ,
        χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) ∂μH :=
    integral_finsetSum _ fun a _ ↦ integrable_of_continuous_su2 (cT a)
  -- the closing term
  have hclose : ∑ a : Fin 4, χ ((W * qUnit a)⁻¹ * (qUnit a * W)) / 2 = χ W ^ 2 := by
    have c2 : ∀ a : Fin 4, Continuous fun τ : SU2Group ↦
        χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) :=
      fun a ↦ (continuous_chi_mul _).mul (continuous_chi_mul _)
    have h2 : ∀ a : Fin 4, χ ((W * qUnit a)⁻¹ * (qUnit a * W)) / 2 =
        ∫ τ, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) ∂μH := fun a ↦
      (integral_charPlaq_mul_two (qUnit a * W) (W * qUnit a)).symm
    have h3 : ∫ τ, ∑ a : Fin 4, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) ∂μH =
        ∑ a : Fin 4, ∫ τ, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) ∂μH :=
      integral_finsetSum _ fun a _ ↦ integrable_of_continuous_su2 (c2 a)
    have h4 : (fun τ : SU2Group ↦ ∑ a : Fin 4,
        χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a))) =
        fun τ ↦ 2 * χ (τ * W * τ⁻¹ * W⁻¹) := by
      funext τ
      rw [chi_commutator_eq τ W]
      have e : ∑ a : Fin 4, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) =
          ∑ a : Fin 4, χ (τ * (W * qUnit a)) * χ (τ * (qUnit a * W)) :=
        Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [e]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← h3, h4, integral_const_mul,
      integral_commutator]
    ring
  -- the continuing terms
  have hcont : ∀ f : ι, ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
      ∫ τ, χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
      ∫ τ, χ (τ * (W * X f * W⁻¹)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH := by
    intro f
    have cE : Continuous fun τ : SU2Group ↦ ∏ j ∈ S.erase f, χ (τ * X j) :=
      continuous_prod_chi (S.erase f) X
    have c3 : ∀ a : Fin 4, Continuous fun τ : SU2Group ↦ χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) :=
      fun a ↦ continuous_const.mul ((continuous_chi_mul _).mul cE)
    have h2 : ∀ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        ∫ τ, χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
        ∫ τ, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH := fun a ↦
      (integral_const_mul _ _).symm
    have h3 : ∫ τ, ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH =
        ∑ a : Fin 4, ∫ τ, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH :=
      integral_finsetSum _ fun a _ ↦ integrable_of_continuous_su2 (c3 a)
    have h4 : (fun τ : SU2Group ↦ ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j))) =
        fun τ ↦ χ (τ * (W * X f * W⁻¹)) * ∏ j ∈ S.erase f, χ (τ * X j) := by
      funext τ
      have h5 := sum_qUnit_glue τ W (X f)
      have h6 : ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) =
          (1 / 2 * ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) * χ (τ * (W * qUnit a))) *
            ∏ j ∈ S.erase f, χ (τ * X j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [h6, h5]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← h3, h4]
  rw [hI, integral_const_mul, hsum,
    Finset.sum_congr rfl fun a _ ↦ integral_chi_first_unit W S hS X a, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, hclose, Finset.sum_comm,
    Finset.sum_congr rfl fun f _ ↦ hcont f, ← Finset.mul_sum]
  ring

end

end Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
