/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RuleOfABondOfSU2ThroughASeaOfSumsOfSpinCharactersWithNoStepBack4D
import Aperanton.SquareOfABondLessOneInAFamilyOfBondsOfSU2WithItsTwoEndsIntegrated4D

/-!
# The recursion of the spin character of a link of SU(2) at both its ends, in a family of bonds

Namespace `Aperanton.SpinOfALinkAtBothItsEnds4D`.

A family of bonds has an index `e₀` (the link), with the base `src e₀` and the far end
`dst e₀`. The other indices at the two ends of the link carry monomials `s i · X` of their
bonds, and no index other than `e₀` has an end at both ends of the link. `PP` is the integral
over the gauge members of the product of the polynomials of the bonds, `TP` the same with one
more bond.

* `sq_sub_four_mul_dS`, `sq_sub_four_mul_derivative_dS`, `one_end_sP`, `twoD_sP`: four
  identities of the polynomials `sP m` of the spins; the last one is
  `twoD ν ν' (sP (m + 1)) = (ν + m + 4)(ν' + m + 4) · sP (m + 2) + (ν − m)(ν' − m) · sP m`.
* `rule_far`: the rule of a bond at the far end of the link, for any polynomial `R` at the
  link; `rule_base`: the rule at the base, for the bond that has left the far end along an
  index `i`; `rule_both`: the two together: four times the sum over an index `i` at the far end
  and an index `j` at the base of `s i · s j` times the integral with `R` at the link and a bond
  from the other site of `i` to the other site of `j` through the link (`Tthru`), is `PP` with
  `twoD n n' R` at the link, `n` and `n'` the numbers of the indices at the two ends.
* `spin_far`, `spin_both`: the two rules for `R = sP (m + 1)`:
  `(n + m + 4)(n' + m + 4) · PP[sP (m + 2)] + (n − m)(n' − m) · PP[sP m] = 4 · Σ Σ s i · s j ·
  Tthru[sP (m + 1)] i j`.
* `spin_vanish`, `spin_vanish_base`: with fewer than `k` indices at one end of the link,
  `PP[sP k] = 0`.
* `spin_step`: `(m + 2)² · PP[sP (m + 1)] ≤ Σ Σ s i · s j · Tthru[sP m] i j`.
* `spinF k B`: the integral of the character of the spin `k / 2` of the bond of the link times
  the product of a family of monomials `2 t i · X`; `spinF_step`: for a family with an index
  `θ i j` that carries, with the coefficient `1 / 2`, the bond through the link from the other
  site of `i` to the other site of `j`,
  `(m + 2)² · spinF (m + 1) B ≤ 4 · Σ Σ t i · t j · spinF m (B less i and j, with θ i j)`.
* `peel k B`: the sum over `k` successive choices of an index at the far end and an index at
  the base, of the product of the coefficients times the integral `PtF` of the family left with
  the `k` bonds through the link; `spinF_le_peel`: THE STATEMENT.
  `spinF k B ≤ (2 ^ k / (k + 1)!)² · peel k B`.
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinOfALinkAtBothItsEnds4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.SquareOfABondLessOneInAFamily4D

noncomputable section

/-! ## Section 1. Four identities of the polynomials of the spins -/

/-- `(X² − 4) · dS (m + 1) = (m + 1) · sP (m + 2) − (m + 3) · sP m`. -/
theorem sq_sub_four_mul_dS : ∀ m : ℕ,
    (X ^ 2 - 4) * dS (m + 1) = C ((m : ℝ) + 1) * sP (m + 2) - C ((m : ℝ) + 3) * sP m
  | 0 => by
    have s2 : sP 2 = X * sP 1 - sP 0 := sP_add_two 0
    rw [dS_one, s2, sP_one, sP_zero]
    simp only [Nat.cast_zero, zero_add, map_one, map_ofNat]
    ring
  | 1 => by
    have e2 : dS 2 = C ((0 : ℕ) + 2 : ℝ) * sP 1 + dS 0 := dS_add_two 0
    have s2 : sP 2 = X * sP 1 - sP 0 := sP_add_two 0
    have s3 : sP 3 = X * sP 2 - sP 1 := sP_add_two 1
    rw [e2, s3, s2, dS_zero, sP_one, sP_zero]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, map_add, map_one, map_ofNat]
    ring
  | (m + 2) => by
    have ih := sq_sub_four_mul_dS m
    have e3 : dS (m + 3) = C (((m + 1 : ℕ) : ℝ) + 2) * sP (m + 2) + dS (m + 1) :=
      dS_add_two (m + 1)
    have h1 : X * sP (m + 2) = sP (m + 3) + sP (m + 1) := X_mul_sP_succ (m + 1)
    have h2 : X * sP (m + 3) = sP (m + 4) + sP (m + 2) := X_mul_sP_succ (m + 2)
    have h3 : X * sP (m + 1) = sP (m + 2) + sP m := X_mul_sP_succ m
    change (X ^ 2 - 4) * dS (m + 3) =
      C (((m + 2 : ℕ) : ℝ) + 1) * sP (m + 4) - C (((m + 2 : ℕ) : ℝ) + 3) * sP (m + 2)
    rw [e3]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat,
      map_natCast] at ih ⊢
    linear_combination ih + ((m : ℝ[X]) + 3) * (X * h1 + h2 + h3)

/-- `(X² − 4) · (dS (m + 1))' = (m + 1)(m + 3) · sP (m + 1) − 3 · X · dS (m + 1)`. -/
theorem sq_sub_four_mul_derivative_dS (m : ℕ) :
    (X ^ 2 - 4) * derivative (dS (m + 1)) =
      C (((m : ℝ) + 1) * ((m : ℝ) + 3)) * sP (m + 1) - 3 * (X * dS (m + 1)) := by
  have h := sq_sub_four_mul_dS m
  have e2 : dS (m + 2) = C ((m : ℝ) + 2) * sP (m + 1) + dS m := dS_add_two m
  have hx := X_mul_dS_succ m
  rw [show (4 : ℝ[X]) = C 4 from (map_ofNat C 4).symm] at h
  apply_fun derivative at h
  simp only [derivative_mul, derivative_sub, derivative_X_sq, derivative_C, derivative_sP] at h
  rw [e2] at h
  simp only [map_add, map_mul, map_one, map_ofNat, map_natCast] at h hx ⊢
  linear_combination h + hx

/-- The rule at one end, on the polynomial of a spin. -/
theorem one_end_sP (ν : ℝ) (m : ℕ) :
    C (3 + ν) * (X * sP (m + 1)) + X * (X * derivative (sP (m + 1))) -
        C 4 * derivative (sP (m + 1)) =
      C (ν + m + 4) * sP (m + 2) + C (ν - m) * sP m := by
  have ha := X_mul_sP_succ m
  have hb := sq_sub_four_mul_dS m
  rw [derivative_sP]
  simp only [map_add, map_sub, map_ofNat, map_one, map_natCast] at hb ⊢
  linear_combination (3 + C ν) * ha + hb

/-- The operator on the polynomial of the link of the rule at both ends. -/
def twoD (ν ν' : ℝ) (R : ℝ[X]) : ℝ[X] :=
  C (3 + ν') * (C (3 + ν) * (X * R) + X * (X * derivative R) - C 4 * derivative R) +
    (C (3 + ν) * (X * (X * derivative R)) + X * (X * derivative (X * derivative R)) -
      C 4 * derivative (X * derivative R)) - C (4 * ν) * derivative R

/-- The rule at both ends, on the polynomial of a spin. -/
theorem twoD_sP (ν ν' : ℝ) (m : ℕ) :
    twoD ν ν' (sP (m + 1)) =
      C ((ν + m + 4) * (ν' + m + 4)) * sP (m + 2) + C ((ν - m) * (ν' - m)) * sP m := by
  have ha := X_mul_sP_succ m
  have hb := sq_sub_four_mul_dS m
  have hc := sq_sub_four_mul_derivative_dS m
  unfold twoD
  rw [derivative_sP, derivative_mul, derivative_X, one_mul]
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one, map_natCast] at hb hc ⊢
  linear_combination X * hc + (C ν + C ν' + 4) * hb +
    ((3 + C ν) * (3 + C ν') + ((m : ℝ[X]) + 1) * ((m : ℝ[X]) + 3)) * ha

/-- The rule at both ends, on the constant one. -/
theorem twoD_one (ν ν' : ℝ) : twoD ν ν' 1 = C ((3 + ν) * (3 + ν')) * X := by
  unfold twoD
  simp only [derivative_one, mul_zero, mul_one, map_zero, add_zero, sub_zero]
  rw [map_mul]
  ring


/-! ## Section 2. The integrals of a family as functions of the polynomial of one index -/

theorem PP_update_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (Q₁ Q₂ : ℝ[X]) :
    PP (Function.update P i (Q₁ + Q₂)) src dst W B =
      PP (Function.update P i Q₁) src dst W B + PP (Function.update P i Q₂) src dst W B := by
  have i1 : Integrable (fun τ : Site3D M → SU2Group ↦
      polyF (Function.update P i Q₁) src dst W B τ) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_polyF _ src dst W B)
  have i2 : Integrable (fun τ : Site3D M → SU2Group ↦
      polyF (Function.update P i Q₂) src dst W B τ) (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site (continuous_polyF _ src dst W B)
  unfold PP
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF (Function.update P i (Q₁ + Q₂)) src dst W B τ =
    polyF (Function.update P i Q₁) src dst W B τ + polyF (Function.update P i Q₂) src dst W B τ
  rw [polyF_update_state P src dst W hi (Q₁ + Q₂), polyF_update_state P src dst W hi Q₁,
    polyF_update_state P src dst W hi Q₂, eval_add]
  ring

theorem PP_update_smul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (k : ℝ) (Q : ℝ[X]) :
    PP (Function.update P i (C k * Q)) src dst W B =
      k * PP (Function.update P i Q) src dst W B := by
  unfold PP
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF (Function.update P i (C k * Q)) src dst W B τ =
    k * polyF (Function.update P i Q) src dst W B τ
  rw [polyF_update_state P src dst W hi (C k * Q), polyF_update_state P src dst W hi Q,
    eval_mul, eval_C]
  ring

/-- The integral `PP` as a linear function of the polynomial of one index of the set. -/
def slot {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun Q := PP (Function.update P i Q) src dst W B
  map_add' Q₁ Q₂ := PP_update_add P src dst W hi Q₁ Q₂
  map_smul' k Q := by
    change PP (Function.update P i (k • Q)) src dst W B =
      k * PP (Function.update P i Q) src dst W B
    rw [smul_eq_C_mul]
    exact PP_update_smul P src dst W hi k Q

theorem slot_apply {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (Q : ℝ[X]) :
    slot P src dst W hi Q = PP (Function.update P i Q) src dst W B := rfl

/-- A bond along an index is one more factor `X` at the index. -/
theorem TP_along {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (R : ℝ[X]) :
    TP (Function.update P i R) src dst W B (src i) (dst i) (W i) =
      PP (Function.update P i (X * R)) src dst W B := by
  unfold TP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ (src i) (dst i) (W i) * polyF (Function.update P i R) src dst W B τ =
    polyF (Function.update P i (X * R)) src dst W B τ
  rw [polyF_update_state P src dst W hi R, polyF_update_state P src dst W hi (X * R),
    eval_mul, eval_X]
  ring

theorem TP_one {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a : Site3D M) :
    TP P src dst W B a a 1 = 2 * PP P src dst W B := by
  unfold TP PP
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a a 1 * polyF P src dst W B τ = 2 * polyF P src dst W B τ
  rw [bondF_one]

theorem TP_symm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M)
    (W0 : SU2Group) : TP P src dst W B a c W0 = TP P src dst W B c a W0⁻¹ := by
  unfold TP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c W0 * polyF P src dst W B τ = bondF τ c a W0⁻¹ * polyF P src dst W B τ
  rw [bondF_symm τ a c W0]

/-- The bond of an index, written from its other site. -/
theorem TP_back {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) {c : Site3D M} (hat : src i = c ∨ dst i = c) (R : ℝ[X]) :
    TP (Function.update P i R) src dst W B (othF src dst c i) c (holF src W c i)⁻¹ =
      PP (Function.update P i (X * R)) src dst W B := by
  have hb : ∀ τ : Site3D M → SU2Group,
      bondF τ (othF src dst c i) c (holF src W c i)⁻¹ = bondF τ (src i) (dst i) (W i) := by
    intro τ
    by_cases h1 : src i = c
    · rw [othF_base src dst h1, holF_base src W h1, ← h1]
      exact (bondF_symm τ (src i) (dst i) (W i)).symm
    · have h2 : dst i = c := hat.resolve_left h1
      rw [othF_far src dst h1, holF_far src W h1, inv_inv, h2]
  rw [← TP_along P src dst W hi R]
  unfold TP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ (othF src dst c i) c (holF src W c i)⁻¹ *
      polyF (Function.update P i R) src dst W B τ =
    bondF τ (src i) (dst i) (W i) * polyF (Function.update P i R) src dst W B τ
  rw [hb τ]

/-- A bond times a family with the constant one at an index is the family with the bond at
that index. -/
theorem TP_reuse {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (a' c' : Site3D M) (W' : SU2Group) :
    TP (Function.update P i 1) src dst W B a' c' W' =
      PP (Function.update P i X) (Function.update src i a') (Function.update dst i c')
        (Function.update W i W') B := by
  unfold TP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a' c' W' * polyF (Function.update P i 1) src dst W B τ =
    polyF (Function.update P i X) (Function.update src i a') (Function.update dst i c')
      (Function.update W i W') B τ
  rw [polyF_update_state P src dst W hi 1,
    polyF_update_state P (Function.update src i a') (Function.update dst i c')
      (Function.update W i W') hi X, eval_one, one_mul, eval_X, Function.update_self,
    Function.update_self, Function.update_self]
  congr 1
  unfold polyF
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  rw [Function.update_of_ne hji, Function.update_of_ne hji, Function.update_of_ne hji]

/-- The integral of a family is the same with one index walked in the other direction. -/
theorem PP_reverse {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (e₀ : ι) :
    PP P (Function.update src e₀ (dst e₀)) (Function.update dst e₀ (src e₀))
        (Function.update W e₀ (W e₀)⁻¹) B = PP P src dst W B := by
  unfold PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  unfold polyF
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = e₀
  · rw [hj, Function.update_self, Function.update_self, Function.update_self,
      ← bondF_symm τ (src e₀) (dst e₀) (W e₀)]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]

/-- A family with the cone at every index but one, and a member of the cone put there. -/
theorem snn_at {ι : Type*} [DecidableEq ι] {P : ι → ℝ[X]} {F : Finset ι} {e₀ : ι}
    (hP : ∀ i ∈ F, i ≠ e₀ → SNN (P i)) {Q : ℝ[X]} (hQ : SNN Q) :
    ∀ i ∈ F, SNN ((Function.update P e₀ Q) i) := by
  intro i hi
  by_cases h : i = e₀
  · rw [h, Function.update_self]
    exact hQ
  · rw [Function.update_of_ne h]
    exact hP i hi h

/-- The other site of an index with no end at a site is not that site. -/
theorem othF_not_at {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) {a c : Site3D M}
    {i : ι} (hia : ¬(src i = a ∨ dst i = a)) : a ≠ othF src dst c i := by
  unfold othF
  split_ifs with h
  · exact fun h' ↦ hia (Or.inr h'.symm)
  · exact fun h' ↦ hia (Or.inl h'.symm)


/-! ## Section 3. The indices at the two ends of the link, and the three bonds -/

/-- The indices of a set at the far end of the index `e₀`, other than `e₀`. -/
def farSet {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    (F : Finset ι) (e₀ : ι) : Finset ι :=
  (atF src dst F (dst e₀)).erase e₀

/-- The indices of a set at the base of the index `e₀`, other than `e₀`. -/
def baseSet {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    (F : Finset ι) (e₀ : ι) : Finset ι :=
  (atF src dst F (src e₀)).erase e₀

theorem mem_farSet {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] {src dst : ι → Site3D M}
    {F : Finset ι} {e₀ i : ι} :
    i ∈ farSet src dst F e₀ ↔ i ≠ e₀ ∧ i ∈ F ∧ (src i = dst e₀ ∨ dst i = dst e₀) := by
  unfold farSet atF
  rw [Finset.mem_erase, Finset.mem_filter]

theorem mem_baseSet {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] {src dst : ι → Site3D M}
    {F : Finset ι} {e₀ i : ι} :
    i ∈ baseSet src dst F e₀ ↔ i ≠ e₀ ∧ i ∈ F ∧ (src i = src e₀ ∨ dst i = src e₀) := by
  unfold baseSet atF
  rw [Finset.mem_erase, Finset.mem_filter]

/-- The integral with the polynomial `R` at the link, the constant one at the index `i`, and a
bond from the base of the link along the link and along `i`. -/
def Tfar {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (F : Finset ι) (e₀ : ι) (R : ℝ[X]) (i : ι) : ℝ :=
  TP (Function.update (Function.update P e₀ R) i 1) src dst W F (src e₀)
    (othF src dst (dst e₀) i) (W e₀ * holF src W (dst e₀) i)

/-- The integral with the polynomial `R` at the link, the constant one at the indices `i` and
`j`, and a bond from the other site of `i` along `i`, back along the link, and along `j`. -/
def Tthru {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (F : Finset ι) (e₀ : ι) (R : ℝ[X]) (i j : ι) :
    ℝ :=
  TP (Function.update (Function.update (Function.update P e₀ R) i 1) j 1) src dst W F
    (othF src dst (dst e₀) i) (othF src dst (src e₀) j)
    ((W e₀ * holF src W (dst e₀) i)⁻¹ * holF src W (src e₀) j)

/-- **The rule at the far end of the link.** -/
theorem rule_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {F : Finset ι}
    (hne : ∀ i ∈ F, src i ≠ dst i) {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ)
    (hc : ∀ i ∈ farSet src dst F e₀, P i = C (s i) * X) (R : ℝ[X]) :
    (3 + ((farSet src dst F e₀).card : ℝ)) * PP (Function.update P e₀ (X * R)) src dst W F +
        PP (Function.update P e₀ (X * (X * derivative R))) src dst W F =
      4 * PP (Function.update P e₀ (derivative R)) src dst W F +
        2 * ∑ i ∈ farSet src dst F e₀, s i * Tfar P src dst W F e₀ R i := by
  have hea : src e₀ ≠ dst e₀ := hne e₀ he
  have he_at : e₀ ∈ atF src dst F (dst e₀) := Finset.mem_filter.mpr ⟨he, Or.inr rfl⟩
  have key := TP_open (Function.update P e₀ R) src dst W hne (Ne.symm hea) (W e₀)
  rw [← Finset.add_sum_erase _ _ he_at, ← Finset.add_sum_erase _ _ he_at] at key
  have t0 : TP (Function.update P e₀ R) src dst W F (src e₀) (dst e₀) (W e₀) =
      PP (Function.update P e₀ (X * R)) src dst W F := TP_along P src dst W he R
  have t1 : TP (Function.update (Function.update P e₀ R) e₀
        (X * derivative (Function.update P e₀ R e₀))) src dst W F (src e₀) (dst e₀) (W e₀) =
      PP (Function.update P e₀ (X * (X * derivative R))) src dst W F := by
    rw [Function.update_self, Function.update_idem]
    exact TP_along P src dst W he (X * derivative R)
  have hW : W e₀ * (W e₀)⁻¹ = 1 := by group
  have t2 : TP (Function.update (Function.update P e₀ R) e₀
        (derivative (Function.update P e₀ R e₀))) src dst W F (src e₀)
        (othF src dst (dst e₀) e₀) (W e₀ * holF src W (dst e₀) e₀) =
      2 * PP (Function.update P e₀ (derivative R)) src dst W F := by
    rw [Function.update_self, Function.update_idem, othF_far src dst hea, holF_far src W hea,
      hW]
    exact TP_one _ src dst W F (src e₀)
  have tl : ∀ i ∈ (atF src dst F (dst e₀)).erase e₀,
      TP (Function.update (Function.update P e₀ R) i
        (X * derivative (Function.update P e₀ R i))) src dst W F (src e₀) (dst e₀) (W e₀) =
      PP (Function.update P e₀ (X * R)) src dst W F := by
    intro i hi
    have hie : i ≠ e₀ := Finset.ne_of_mem_erase hi
    have hPi : Function.update P e₀ R i = C (s i) * X := by
      rw [Function.update_of_ne hie]
      exact hc i hi
    have hd : X * derivative (Function.update P e₀ R i) = Function.update P e₀ R i := by
      rw [hPi, derivative_C_mul, derivative_X, mul_one, mul_comm X (C (s i))]
    rw [hd, Function.update_eq_self]
    exact t0
  have tr : ∀ i ∈ (atF src dst F (dst e₀)).erase e₀,
      TP (Function.update (Function.update P e₀ R) i
        (derivative (Function.update P e₀ R i))) src dst W F (src e₀)
        (othF src dst (dst e₀) i) (W e₀ * holF src W (dst e₀) i) =
      s i * Tfar P src dst W F e₀ R i := by
    intro i hi
    have hie : i ≠ e₀ := Finset.ne_of_mem_erase hi
    have hiF : i ∈ F := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
    have hPi : Function.update P e₀ R i = C (s i) * X := by
      rw [Function.update_of_ne hie]
      exact hc i hi
    have hd : derivative (Function.update P e₀ R i) = C (s i) * 1 := by
      rw [hPi, derivative_C_mul, derivative_X]
    rw [hd]
    exact TP_update_smul _ src dst W hiF (s i) 1 _ _ _
  rw [t0, t1, t2, Finset.sum_congr rfl tl, Finset.sum_congr rfl tr, Finset.sum_const,
    nsmul_eq_mul] at key
  unfold farSet
  linear_combination key

/-- **The rule at the base of the link**, for the bond that has left the far end along the
index `i`. -/
theorem rule_base {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {F : Finset ι}
    (hne : ∀ i ∈ F, src i ≠ dst i) {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ)
    (ha : ∀ j ∈ baseSet src dst F e₀, P j = C (s j) * X) {i : ι}
    (hi : i ∈ farSet src dst F e₀) (hia : ¬(src i = src e₀ ∨ dst i = src e₀)) (R : ℝ[X]) :
    (3 + ((baseSet src dst F e₀).card : ℝ)) * Tfar P src dst W F e₀ R i +
        Tfar P src dst W F e₀ (X * derivative R) i =
      2 * PP (Function.update (Function.update P e₀ (derivative R)) i X) src dst W F +
        2 * ∑ j ∈ baseSet src dst F e₀, s j * Tthru P src dst W F e₀ R i j := by
  obtain ⟨hie, hiF, hic⟩ := mem_farSet.mp hi
  have he_at : e₀ ∈ atF src dst F (src e₀) := Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩
  have hao : src e₀ ≠ othF src dst (dst e₀) i := othF_not_at src dst hia
  have key := TP_open (Function.update (Function.update P e₀ R) i 1) src dst W hne hao
    (W e₀ * holF src W (dst e₀) i)⁻¹
  rw [← Finset.add_sum_erase _ _ he_at, ← Finset.add_sum_erase _ _ he_at] at key
  have hPe : Function.update (Function.update P e₀ R) i 1 e₀ = R := by
    rw [Function.update_of_ne hie.symm, Function.update_self]
  have te1 : TP (Function.update (Function.update (Function.update P e₀ R) i 1) e₀
        (X * derivative (Function.update (Function.update P e₀ R) i 1 e₀))) src dst W F
        (othF src dst (dst e₀) i) (src e₀) (W e₀ * holF src W (dst e₀) i)⁻¹ =
      Tfar P src dst W F e₀ (X * derivative R) i := by
    rw [hPe, Function.update_comm hie, Function.update_idem]
    exact (TP_symm _ src dst W F (src e₀) _ _).symm
  have hUW : (W e₀ * holF src W (dst e₀) i)⁻¹ * W e₀ = (holF src W (dst e₀) i)⁻¹ := by group
  have te2 : TP (Function.update (Function.update (Function.update P e₀ R) i 1) e₀
        (derivative (Function.update (Function.update P e₀ R) i 1 e₀))) src dst W F
        (othF src dst (dst e₀) i) (othF src dst (src e₀) e₀)
        ((W e₀ * holF src W (dst e₀) i)⁻¹ * holF src W (src e₀) e₀) =
      PP (Function.update (Function.update P e₀ (derivative R)) i X) src dst W F := by
    rw [hPe, Function.update_comm hie, Function.update_idem,
      othF_base src dst (rfl : src e₀ = src e₀), holF_base src W (rfl : src e₀ = src e₀), hUW,
      TP_back (Function.update P e₀ (derivative R)) src dst W hiF hic 1, mul_one]
  have tjl : ∀ j ∈ (atF src dst F (src e₀)).erase e₀,
      TP (Function.update (Function.update (Function.update P e₀ R) i 1) j
        (X * derivative (Function.update (Function.update P e₀ R) i 1 j))) src dst W F
        (othF src dst (dst e₀) i) (src e₀) (W e₀ * holF src W (dst e₀) i)⁻¹ =
      Tfar P src dst W F e₀ R i := by
    intro j hj
    have hje : j ≠ e₀ := Finset.ne_of_mem_erase hj
    have hj' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)
    have hji : j ≠ i := fun h ↦ hia (h ▸ hj'.2)
    have hPj : Function.update (Function.update P e₀ R) i 1 j = C (s j) * X := by
      rw [Function.update_of_ne hji, Function.update_of_ne hje]
      exact ha j hj
    have hd : X * derivative (Function.update (Function.update P e₀ R) i 1 j) =
        Function.update (Function.update P e₀ R) i 1 j := by
      rw [hPj, derivative_C_mul, derivative_X, mul_one, mul_comm X (C (s j))]
    rw [hd, Function.update_eq_self]
    exact (TP_symm _ src dst W F (src e₀) _ _).symm
  have tjr : ∀ j ∈ (atF src dst F (src e₀)).erase e₀,
      TP (Function.update (Function.update (Function.update P e₀ R) i 1) j
        (derivative (Function.update (Function.update P e₀ R) i 1 j))) src dst W F
        (othF src dst (dst e₀) i) (othF src dst (src e₀) j)
        ((W e₀ * holF src W (dst e₀) i)⁻¹ * holF src W (src e₀) j) =
      s j * Tthru P src dst W F e₀ R i j := by
    intro j hj
    have hje : j ≠ e₀ := Finset.ne_of_mem_erase hj
    have hj' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)
    have hji : j ≠ i := fun h ↦ hia (h ▸ hj'.2)
    have hPj : Function.update (Function.update P e₀ R) i 1 j = C (s j) * X := by
      rw [Function.update_of_ne hji, Function.update_of_ne hje]
      exact ha j hj
    have hd : derivative (Function.update (Function.update P e₀ R) i 1 j) = C (s j) * 1 := by
      rw [hPj, derivative_C_mul, derivative_X]
    rw [hd]
    exact TP_update_smul _ src dst W hj'.1 (s j) 1 _ _ _
  have hT : TP (Function.update (Function.update P e₀ R) i 1) src dst W F
      (othF src dst (dst e₀) i) (src e₀) (W e₀ * holF src W (dst e₀) i)⁻¹ =
      Tfar P src dst W F e₀ R i := (TP_symm _ src dst W F (src e₀) _ _).symm
  rw [hT, te1, te2, Finset.sum_congr rfl tjl, Finset.sum_congr rfl tjr, Finset.sum_const,
    nsmul_eq_mul] at key
  unfold baseSet
  linear_combination key

/-- `PP` with the operator of the rule at both ends at the link, in the terms of the two rules
at one end. -/
theorem PP_twoD {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {F : Finset ι} {e₀ : ι}
    (he : e₀ ∈ F) (ν ν' : ℝ) (R : ℝ[X]) :
    PP (Function.update P e₀ (twoD ν ν' R)) src dst W F =
      (3 + ν') * ((3 + ν) * PP (Function.update P e₀ (X * R)) src dst W F +
          PP (Function.update P e₀ (X * (X * derivative R))) src dst W F -
          4 * PP (Function.update P e₀ (derivative R)) src dst W F) +
        ((3 + ν) * PP (Function.update P e₀ (X * (X * derivative R))) src dst W F +
          PP (Function.update P e₀ (X * (X * derivative (X * derivative R)))) src dst W F -
          4 * PP (Function.update P e₀ (derivative (X * derivative R))) src dst W F) -
        4 * ν * PP (Function.update P e₀ (derivative R)) src dst W F := by
  change slot P src dst W he (twoD ν ν' R) = _
  unfold twoD
  simp only [← smul_eq_C_mul]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, slot_apply]

/-- **The rule at both ends of the link.** -/
theorem rule_both {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {F : Finset ι}
    (hne : ∀ i ∈ F, src i ≠ dst i) {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ)
    (hc : ∀ i ∈ farSet src dst F e₀, P i = C (s i) * X)
    (ha : ∀ j ∈ baseSet src dst F e₀, P j = C (s j) * X)
    (hB : ∀ i ∈ farSet src dst F e₀, ¬(src i = src e₀ ∨ dst i = src e₀)) (R : ℝ[X]) :
    4 * ∑ i ∈ farSet src dst F e₀, ∑ j ∈ baseSet src dst F e₀,
        s i * s j * Tthru P src dst W F e₀ R i j =
      PP (Function.update P e₀ (twoD ((farSet src dst F e₀).card : ℝ)
        ((baseSet src dst F e₀).card : ℝ) R)) src dst W F := by
  have h1 := rule_far P src dst W hne he s hc R
  have h2 := rule_far P src dst W hne he s hc (X * derivative R)
  have h3 : ∑ i ∈ farSet src dst F e₀, s i *
      ((3 + ((baseSet src dst F e₀).card : ℝ)) * Tfar P src dst W F e₀ R i +
        Tfar P src dst W F e₀ (X * derivative R) i) =
      ∑ i ∈ farSet src dst F e₀,
        (2 * PP (Function.update P e₀ (derivative R)) src dst W F +
          2 * ∑ j ∈ baseSet src dst F e₀, s i * s j * Tthru P src dst W F e₀ R i j) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hie, hiF, -⟩ := mem_farSet.mp hi
    have hb := rule_base P src dst W hne he s ha hi (hB i hi) R
    have hpp : s i * PP (Function.update (Function.update P e₀ (derivative R)) i X)
        src dst W F = PP (Function.update P e₀ (derivative R)) src dst W F := by
      rw [← PP_update_smul (Function.update P e₀ (derivative R)) src dst W hiF (s i) X]
      have hPi : C (s i) * X = Function.update P e₀ (derivative R) i := by
        rw [Function.update_of_ne hie]
        exact (hc i hi).symm
      rw [hPi, Function.update_eq_self]
    have hsum : s i * ∑ j ∈ baseSet src dst F e₀, s j * Tthru P src dst W F e₀ R i j =
        ∑ j ∈ baseSet src dst F e₀, s i * s j * Tthru P src dst W F e₀ R i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hb, ← hsum, ← hpp]
    ring
  have h3l : ∑ i ∈ farSet src dst F e₀, s i *
      ((3 + ((baseSet src dst F e₀).card : ℝ)) * Tfar P src dst W F e₀ R i +
        Tfar P src dst W F e₀ (X * derivative R) i) =
      (3 + ((baseSet src dst F e₀).card : ℝ)) *
          ∑ i ∈ farSet src dst F e₀, s i * Tfar P src dst W F e₀ R i +
        ∑ i ∈ farSet src dst F e₀, s i * Tfar P src dst W F e₀ (X * derivative R) i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3r : ∑ i ∈ farSet src dst F e₀,
        (2 * PP (Function.update P e₀ (derivative R)) src dst W F +
          2 * ∑ j ∈ baseSet src dst F e₀, s i * s j * Tthru P src dst W F e₀ R i j) =
      2 * ((farSet src dst F e₀).card : ℝ) *
          PP (Function.update P e₀ (derivative R)) src dst W F +
        2 * ∑ i ∈ farSet src dst F e₀, ∑ j ∈ baseSet src dst F e₀,
          s i * s j * Tthru P src dst W F e₀ R i j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [h3l, h3r] at h3
  rw [PP_twoD P src dst W he]
  linear_combination (-2 : ℝ) * h3 - (3 + ((baseSet src dst F e₀).card : ℝ)) * h1 - h2


/-! ## Section 4. The two rules for the polynomials of the spins -/

/-- **The rule at the far end, for the spins.** -/
theorem spin_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {F : Finset ι}
    (hne : ∀ i ∈ F, src i ≠ dst i) {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ)
    (hc : ∀ i ∈ farSet src dst F e₀, P i = C (s i) * X) (m : ℕ) :
    (((farSet src dst F e₀).card : ℝ) + m + 4) *
          PP (Function.update P e₀ (sP (m + 2))) src dst W F +
        (((farSet src dst F e₀).card : ℝ) - m) * PP (Function.update P e₀ (sP m)) src dst W F =
      2 * ∑ i ∈ farSet src dst F e₀, s i * Tfar P src dst W F e₀ (sP (m + 1)) i := by
  have h := rule_far P src dst W hne he s hc (sP (m + 1))
  have hΦ := congrArg (slot P src dst W he) (one_end_sP ((farSet src dst F e₀).card : ℝ) m)
  simp only [← smul_eq_C_mul] at hΦ
  simp only [map_add, map_sub, map_smul, smul_eq_mul, slot_apply] at hΦ
  linear_combination h - hΦ

/-- **The rule at both ends, for the spins.** -/
theorem spin_both {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {F : Finset ι}
    (hne : ∀ i ∈ F, src i ≠ dst i) {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ)
    (hc : ∀ i ∈ farSet src dst F e₀, P i = C (s i) * X)
    (ha : ∀ j ∈ baseSet src dst F e₀, P j = C (s j) * X)
    (hB : ∀ i ∈ farSet src dst F e₀, ¬(src i = src e₀ ∨ dst i = src e₀)) (m : ℕ) :
    (((farSet src dst F e₀).card : ℝ) + m + 4) * (((baseSet src dst F e₀).card : ℝ) + m + 4) *
          PP (Function.update P e₀ (sP (m + 2))) src dst W F +
        (((farSet src dst F e₀).card : ℝ) - m) * (((baseSet src dst F e₀).card : ℝ) - m) *
          PP (Function.update P e₀ (sP m)) src dst W F =
      4 * ∑ i ∈ farSet src dst F e₀, ∑ j ∈ baseSet src dst F e₀,
        s i * s j * Tthru P src dst W F e₀ (sP (m + 1)) i j := by
  rw [rule_both P src dst W hne he s hc ha hB (sP (m + 1)), twoD_sP,
    PP_update_add P src dst W he, PP_update_smul P src dst W he,
    PP_update_smul P src dst W he]

/-- The indices at the far end of the link after an index has been given a bond with no end
there. -/
theorem farSet_reuse {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    (F : Finset ι) {e₀ i : ι} (hie : i ≠ e₀) {a' c' : Site3D M} (ha' : a' ≠ dst e₀)
    (hc' : c' ≠ dst e₀) :
    farSet (Function.update src i a') (Function.update dst i c') F e₀ =
      (farSet src dst F e₀).erase i := by
  ext j
  rw [Finset.mem_erase, mem_farSet, mem_farSet, Function.update_of_ne hie.symm]
  by_cases hji : j = i
  · rw [hji, Function.update_self, Function.update_self]
    constructor
    · rintro ⟨_, _, h | h⟩
      · exact absurd h ha'
      · exact absurd h hc'
    · rintro ⟨h, _⟩
      exact absurd rfl h
  · rw [Function.update_of_ne hji, Function.update_of_ne hji]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨hji, h1, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨h1, h2, h3⟩

/-- The indices at the far end of the link walked in the other direction are the indices at
its base. -/
theorem farSet_reverse {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    (F : Finset ι) (e₀ : ι) :
    farSet (Function.update src e₀ (dst e₀)) (Function.update dst e₀ (src e₀)) F e₀ =
      baseSet src dst F e₀ := by
  ext j
  rw [mem_farSet, mem_baseSet, Function.update_self]
  by_cases hj : j = e₀
  · constructor <;> rintro ⟨h, _⟩ <;> exact absurd hj h
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- **A spin above the number of the indices at the far end of the link.** With fewer than
`k` indices at the far end, the integral with `sP k` at the link is zero. -/
theorem spin_vanish {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    {F : Finset ι} {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ) :
    ∀ (k : ℕ) (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group),
      (∀ i ∈ F, src i ≠ dst i) → (∀ i ∈ F, i ≠ e₀ → SNN (P i)) →
      (∀ i ∈ farSet src dst F e₀,
        0 ≤ s i ∧ P i = C (s i) * X ∧ ¬(src i = src e₀ ∨ dst i = src e₀)) →
      (farSet src dst F e₀).card < k →
      PP (Function.update P e₀ (sP k)) src dst W F = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P src dst W hne hP hN hcard
    have hc' : ∀ i ∈ farSet src dst F e₀, P i = C (s i) * X := fun i hi ↦ (hN i hi).2.1
    have hea : src e₀ ≠ dst e₀ := hne e₀ he
    rcases k with _ | _ | m
    · exact absurd hcard (Nat.not_lt_zero _)
    · change PP (Function.update P e₀ (sP 1)) src dst W F = 0
      have h := rule_far P src dst W hne he s hc' 1
      have h0 : farSet src dst F e₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      have z : PP (Function.update P e₀ 0) src dst W F = 0 := (slot P src dst W he).map_zero
      rw [h0] at h
      simp only [derivative_one, mul_zero, mul_one, Finset.card_empty, Nat.cast_zero, add_zero,
        Finset.sum_empty, z] at h
      rw [sP_one]
      linarith
    · change PP (Function.update P e₀ (sP (m + 2))) src dst W F = 0
      have h := spin_far P src dst W hne he s hc' m
      have hz : ∀ i ∈ farSet src dst F e₀,
          s i * Tfar P src dst W F e₀ (sP (m + 1)) i = 0 := by
        intro i hi
        obtain ⟨hie, hiF, -⟩ := mem_farSet.mp hi
        obtain ⟨-, -, hia⟩ := hN i hi
        have hao : src e₀ ≠ othF src dst (dst e₀) i := othF_not_at src dst hia
        have hfs : farSet (Function.update src i (src e₀))
            (Function.update dst i (othF src dst (dst e₀) i)) F e₀ =
            (farSet src dst F e₀).erase i :=
          farSet_reuse src dst F hie hea (othF_ne src dst (hne i hiF))
        have key : PP (Function.update (Function.update P i X) e₀ (sP (m + 1)))
            (Function.update src i (src e₀)) (Function.update dst i (othF src dst (dst e₀) i))
            (Function.update W i (W e₀ * holF src W (dst e₀) i)) F = 0 := by
          refine ih (m + 1) (by omega) (Function.update P i X) _ _ _ ?_ ?_ ?_ ?_
          · intro j hj
            by_cases hji : j = i
            · rw [hji, Function.update_self, Function.update_self]
              exact hao
            · rw [Function.update_of_ne hji, Function.update_of_ne hji]
              exact hne j hj
          · intro j hj hje
            by_cases hji : j = i
            · rw [hji, Function.update_self]
              exact SNN.X_mem
            · rw [Function.update_of_ne hji]
              exact hP j hj hje
          · rw [hfs]
            intro j hj
            obtain ⟨hji, hjf⟩ := Finset.mem_erase.mp hj
            rw [Function.update_of_ne hji, Function.update_of_ne hji,
              Function.update_of_ne hji, Function.update_of_ne hie.symm]
            exact hN j hjf
          · rw [hfs, Finset.card_erase_of_mem hi]
            have := Finset.card_pos.mpr ⟨i, hi⟩
            omega
        unfold Tfar
        rw [TP_reuse (Function.update P e₀ (sP (m + 1))) src dst W hiF,
          Function.update_comm hie.symm, key, mul_zero]
      rw [Finset.sum_eq_zero hz, mul_zero] at h
      have hx : 0 ≤ PP (Function.update P e₀ (sP (m + 2))) src dst W F :=
        PP_nonneg_snn _ src dst W F (snn_at hP (SNN.sP_mem _))
      have hy : 0 ≤ PP (Function.update P e₀ (sP m)) src dst W F :=
        PP_nonneg_snn _ src dst W F (snn_at hP (SNN.sP_mem _))
      have hpos : (0 : ℝ) < ((farSet src dst F e₀).card : ℝ) + m + 4 := by positivity
      by_cases hlt : (farSet src dst F e₀).card < m
      · have hm0 := ih m (by omega) P src dst W hne hP hN hlt
        rw [hm0, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hpos.ne'
      · have hge : (m : ℝ) ≤ ((farSet src dst F e₀).card : ℝ) := by
          exact_mod_cast not_lt.mp hlt
        by_contra hne0
        have hxpos : 0 < PP (Function.update P e₀ (sP (m + 2))) src dst W F :=
          lt_of_le_of_ne hx (Ne.symm hne0)
        linarith [mul_pos hpos hxpos, mul_nonneg (sub_nonneg.mpr hge) hy]

/-- **A spin above the number of the indices at the base of the link.** -/
theorem spin_vanish_base {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    {F : Finset ι} {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ) (k : ℕ) (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (hne : ∀ i ∈ F, src i ≠ dst i)
    (hP : ∀ i ∈ F, i ≠ e₀ → SNN (P i))
    (hN : ∀ j ∈ baseSet src dst F e₀,
      0 ≤ s j ∧ P j = C (s j) * X ∧ ¬(src j = dst e₀ ∨ dst j = dst e₀))
    (hcard : (baseSet src dst F e₀).card < k) :
    PP (Function.update P e₀ (sP k)) src dst W F = 0 := by
  rw [← PP_reverse (Function.update P e₀ (sP k)) src dst W F e₀]
  have hfs := farSet_reverse src dst F e₀
  refine spin_vanish he s k P _ _ _ ?_ hP ?_ ?_
  · intro j hj
    by_cases h : j = e₀
    · rw [h, Function.update_self, Function.update_self]
      exact (hne e₀ he).symm
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact hne j hj
  · rw [hfs]
    intro j hj
    obtain ⟨hje, -, -⟩ := mem_baseSet.mp hj
    rw [Function.update_of_ne hje, Function.update_of_ne hje, Function.update_self]
    exact hN j hj
  · rw [hfs]
    exact hcard

/-- **The step of the spin of the link at both its ends.** -/
theorem spin_step {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {F : Finset ι}
    (hne : ∀ i ∈ F, src i ≠ dst i) {e₀ : ι} (he : e₀ ∈ F) (s : ι → ℝ)
    (hP : ∀ i ∈ F, i ≠ e₀ → SNN (P i))
    (hc : ∀ i ∈ farSet src dst F e₀,
      0 ≤ s i ∧ P i = C (s i) * X ∧ ¬(src i = src e₀ ∨ dst i = src e₀))
    (ha : ∀ j ∈ baseSet src dst F e₀, 0 ≤ s j ∧ P j = C (s j) * X) (m : ℕ) :
    ((m : ℝ) + 2) ^ 2 * PP (Function.update P e₀ (sP (m + 1))) src dst W F ≤
      ∑ i ∈ farSet src dst F e₀, ∑ j ∈ baseSet src dst F e₀,
        s i * s j * Tthru P src dst W F e₀ (sP m) i j := by
  have hc1 : ∀ i ∈ farSet src dst F e₀, P i = C (s i) * X := fun i hi ↦ (hc i hi).2.1
  have ha1 : ∀ j ∈ baseSet src dst F e₀, P j = C (s j) * X := fun j hj ↦ (ha j hj).2
  have hB : ∀ i ∈ farSet src dst F e₀, ¬(src i = src e₀ ∨ dst i = src e₀) :=
    fun i hi ↦ (hc i hi).2.2
  have hsum : 0 ≤ ∑ i ∈ farSet src dst F e₀, ∑ j ∈ baseSet src dst F e₀,
      s i * s j * Tthru P src dst W F e₀ (sP m) i j := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    refine mul_nonneg (mul_nonneg (hc i hi).1 (ha j hj).1) ?_
    unfold Tthru
    exact TP_nonneg_snn _ src dst W F
      (snn_update (snn_update (snn_at hP (SNN.sP_mem m)) i SNN.one_mem) j SNN.one_mem) _ _ _
  have hx : ∀ k : ℕ, 0 ≤ PP (Function.update P e₀ (sP k)) src dst W F :=
    fun k ↦ PP_nonneg_snn _ src dst W F (snn_at hP (SNN.sP_mem k))
  rcases m with _ | m
  · have hb := rule_both P src dst W hne he s hc1 ha1 hB (sP 0)
    rw [sP_zero, twoD_one, PP_update_smul P src dst W he] at hb
    rw [sP_zero] at hsum ⊢
    have e1 : sP (0 + 1) = X := sP_one
    have h2 : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
    rw [e1, h2]
    have hx1 := hx 1
    rw [sP_one] at hx1
    by_cases h0 : (farSet src dst F e₀).card = 0 ∨ (baseSet src dst F e₀).card = 0
    · have hD : ∑ i ∈ farSet src dst F e₀, ∑ j ∈ baseSet src dst F e₀,
          s i * s j * Tthru P src dst W F e₀ 1 i j = 0 := by
        rcases h0 with h0 | h0
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        · rw [Finset.card_eq_zero.mp h0]
          simp only [Finset.sum_empty, Finset.sum_const_zero]
      rw [hD, mul_zero] at hb
      have hpos : (0 : ℝ) < (3 + ((farSet src dst F e₀).card : ℝ)) *
          (3 + ((baseSet src dst F e₀).card : ℝ)) := by positivity
      have hz : PP (Function.update P e₀ X) src dst W F = 0 :=
        (mul_eq_zero.mp hb.symm).resolve_left hpos.ne'
      rw [hz, hD]
      norm_num
    · rw [not_or] at h0
      have hn : (1 : ℝ) ≤ ((farSet src dst F e₀).card : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
      have hn' : (1 : ℝ) ≤ ((baseSet src dst F e₀).card : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
      have h16 : (0 : ℝ) ≤ (3 + ((farSet src dst F e₀).card : ℝ)) *
          (3 + ((baseSet src dst F e₀).card : ℝ)) - 16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn')]
      have h16x := mul_nonneg h16 hx1
      nlinarith [h16x, hb]
  · change ((((m + 1 : ℕ) : ℝ)) + 2) ^ 2 * PP (Function.update P e₀ (sP (m + 2))) src dst W F ≤
      ∑ i ∈ farSet src dst F e₀, ∑ j ∈ baseSet src dst F e₀,
        s i * s j * Tthru P src dst W F e₀ (sP (m + 1)) i j
    have hb := spin_both P src dst W hne he s hc1 ha1 hB m
    have hcast : (((m + 1 : ℕ) : ℝ)) + 2 = (m : ℝ) + 3 := by
      push_cast
      ring
    rw [hcast]
    by_cases h1 : (farSet src dst F e₀).card < m + 2
    · rw [spin_vanish he s (m + 2) P src dst W hne hP hc h1, mul_zero]
      exact hsum
    · by_cases h2 : (baseSet src dst F e₀).card < m + 2
      · have hN : ∀ j ∈ baseSet src dst F e₀,
            0 ≤ s j ∧ P j = C (s j) * X ∧ ¬(src j = dst e₀ ∨ dst j = dst e₀) := by
          intro j hj
          refine ⟨(ha j hj).1, (ha j hj).2, fun hjc ↦ ?_⟩
          obtain ⟨hje, hjF, hja⟩ := mem_baseSet.mp hj
          exact hB j (mem_farSet.mpr ⟨hje, hjF, hjc⟩) hja
        rw [spin_vanish_base he s (m + 2) P src dst W hne hP hN h2, mul_zero]
        exact hsum
      · have hn : (m : ℝ) + 2 ≤ ((farSet src dst F e₀).card : ℝ) := by
          exact_mod_cast not_lt.mp h1
        have hn' : (m : ℝ) + 2 ≤ ((baseSet src dst F e₀).card : ℝ) := by
          exact_mod_cast not_lt.mp h2
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hA : (0 : ℝ) ≤ (((farSet src dst F e₀).card : ℝ) + m + 4) *
            (((baseSet src dst F e₀).card : ℝ) + m + 4) - 4 * ((m : ℝ) + 3) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn'),
            mul_nonneg hm (sub_nonneg.mpr hn), mul_nonneg hm (sub_nonneg.mpr hn')]
        have hBn : (0 : ℝ) ≤ (((farSet src dst F e₀).card : ℝ) - m) *
            (((baseSet src dst F e₀).card : ℝ) - m) :=
          mul_nonneg (by linarith) (by linarith)
        have t1 := mul_nonneg hA (hx (m + 2))
        have t2 := mul_nonneg hBn (hx m)
        nlinarith [t1, t2, hb]


/-! ## Section 5. A family of monomials with the bonds through the link among its indices -/

/-- The polynomials of a family of monomials. -/
def monoP {ι : Type*} (t : ι → ℝ) : ι → ℝ[X] := fun i ↦ C (2 * t i) * X

theorem polyF_monomials {M : Fin 3 → ℕ} {ι : Type*} (t : ι → ℝ) (src dst : ι → Site3D M)
    (W : ι → SU2Group) (B : Finset ι) (τ : Site3D M → SU2Group) :
    polyF (monoP t) src dst W B τ = prodF t src dst W B τ := by
  unfold polyF prodF monoP
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_X]

/-- The integral over the gauge members of the character of the spin `k / 2` of the bond of
the index `e₀` times the product over a set of indices. -/
def spinF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (e₀ : ι) (k : ℕ) (B : Finset ι) : ℝ :=
  ∫ τ, (sP k).eval (bondF τ (src e₀) (dst e₀) (W e₀)) * prodF t src dst W B τ
    ∂(siteHaar3D SU2Group M)

theorem spinF_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (e₀ : ι) (B : Finset ι) :
    spinF t src dst W e₀ 0 B = PtF t src dst W B := by
  unfold spinF PtF
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (sP 0).eval (bondF τ (src e₀) (dst e₀) (W e₀)) * prodF t src dst W B τ =
    prodF t src dst W B τ
  rw [sP_zero, eval_one, one_mul]

theorem spinF_eq_PP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {e₀ : ι} {B : Finset ι}
    (h : e₀ ∉ B) (k : ℕ) :
    spinF t src dst W e₀ k B =
      PP (Function.update (monoP t) e₀ (sP k)) src dst W (insert e₀ B) := by
  unfold spinF PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (sP k).eval (bondF τ (src e₀) (dst e₀) (W e₀)) * prodF t src dst W B τ =
    polyF (Function.update (monoP t) e₀ (sP k)) src dst W (insert e₀ B) τ
  rw [polyF_update_state (monoP t) src dst W (Finset.mem_insert_self e₀ B) (sP k),
    Finset.erase_insert h, polyF_monomials]

theorem farSet_insert {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    {B : Finset ι} {e₀ : ι} (h : e₀ ∉ B) :
    farSet src dst (insert e₀ B) e₀ = atF src dst B (dst e₀) := by
  ext i
  rw [mem_farSet, Finset.mem_insert]
  unfold atF
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hie, hi, hat⟩
    exact ⟨hi.resolve_left hie, hat⟩
  · rintro ⟨hi, hat⟩
    exact ⟨fun hh ↦ h (hh ▸ hi), Or.inr hi, hat⟩

theorem baseSet_insert {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (src dst : ι → Site3D M)
    {B : Finset ι} {e₀ : ι} (h : e₀ ∉ B) :
    baseSet src dst (insert e₀ B) e₀ = atF src dst B (src e₀) := by
  ext i
  rw [mem_baseSet, Finset.mem_insert]
  unfold atF
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hie, hi, hat⟩
    exact ⟨hi.resolve_left hie, hat⟩
  · rintro ⟨hi, hat⟩
    exact ⟨fun hh ↦ h (hh ▸ hi), Or.inr hi, hat⟩

/-- The integral with a bond through the link from the other site of `i` to the other site of
`j` is the integral of the family less `i` and `j`, with an index that carries that bond. -/
theorem Tthru_eq_spinF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {e₀ : ι}
    (h0 : e₀ ∉ B) {i j θ : ι} (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j) (hθB : θ ∉ B)
    (htθ : t θ = 1 / 2) (hsθ : src θ = othF src dst (dst e₀) i)
    (hdθ : dst θ = othF src dst (src e₀) j)
    (hWθ : W θ = (W e₀ * holF src W (dst e₀) i)⁻¹ * holF src W (src e₀) j) (m : ℕ) :
    Tthru (monoP t) src dst W (insert e₀ B) e₀ (sP m) i j =
      spinF t src dst W e₀ m (insert θ ((B.erase i).erase j)) := by
  unfold Tthru spinF TP
  rw [← hsθ, ← hdθ, ← hWθ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  have hjF : j ∈ insert e₀ B := Finset.mem_insert_of_mem hj
  have hiF : i ∈ (insert e₀ B).erase j :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_insert_of_mem hi⟩
  have heF : e₀ ∈ ((insert e₀ B).erase j).erase i :=
    Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hi),
      Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hj), Finset.mem_insert_self e₀ B⟩⟩
  have hset : (((insert e₀ B).erase j).erase i).erase e₀ = (B.erase i).erase j := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxe, hxi, hxj, hx⟩
      exact ⟨hxj, hxi, hx.resolve_left hxe⟩
    · rintro ⟨hxj, hxi, hx⟩
      exact ⟨fun h ↦ h0 (h ▸ hx), hxi, hxj, Or.inr hx⟩
  have hθS : θ ∉ (B.erase i).erase j :=
    fun h ↦ hθB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  change bondF τ (src θ) (dst θ) (W θ) *
      polyF (Function.update (Function.update (Function.update (monoP t) e₀ (sP m)) i 1) j 1)
        src dst W (insert e₀ B) τ =
    (sP m).eval (bondF τ (src e₀) (dst e₀) (W e₀)) *
      prodF t src dst W (insert θ ((B.erase i).erase j)) τ
  rw [polyF_update_state _ src dst W hjF 1, polyF_update_state _ src dst W hiF 1,
    polyF_update_state _ src dst W heF (sP m), hset, polyF_monomials]
  simp only [eval_one, one_mul]
  unfold prodF
  rw [Finset.prod_insert hθS, htθ]
  ring

/-- The standing conditions of the recursion at both ends, for a family of monomials: the link
`e₀` is not in the set; the coefficients are not negative and the two sites of an index differ;
no index has an end at both ends of the link; for an index `i` at the far end and an index `j`
at the base, `θ i j` is an index off the set that carries, with the coefficient one half, the
bond from the other site of `i` to the other site of `j` through the link, and those two sites
differ. -/
structure Peelable {M : Fin 3 → ℕ} {ι : Type*} (t : ι → ℝ) (src dst : ι → Site3D M)
    (W : ι → SU2Group) (e₀ : ι) (θ : ι → ι → ι) (B : Finset ι) : Prop where
  notMem : e₀ ∉ B
  nonneg : ∀ i ∈ B, 0 ≤ t i
  ne : ∀ i ∈ B, src i ≠ dst i
  oneEnd : ∀ i ∈ B, (src i = dst e₀ ∨ dst i = dst e₀) → ¬(src i = src e₀ ∨ dst i = src e₀)
  thru : ∀ i ∈ atF src dst B (dst e₀), ∀ j ∈ atF src dst B (src e₀),
    θ i j ∉ B ∧ θ i j ≠ e₀ ∧ t (θ i j) = 1 / 2 ∧ src (θ i j) = othF src dst (dst e₀) i ∧
      dst (θ i j) = othF src dst (src e₀) j ∧
      W (θ i j) = (W e₀ * holF src W (dst e₀) i)⁻¹ * holF src W (src e₀) j ∧
      othF src dst (dst e₀) i ≠ othF src dst (src e₀) j

/-- **The step for a family of monomials.** -/
theorem spinF_step {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {e₀ : ι} {θ : ι → ι → ι}
    {B : Finset ι} (h : Peelable t src dst W e₀ θ B) (hea : src e₀ ≠ dst e₀) (m : ℕ) :
    ((m : ℝ) + 2) ^ 2 * spinF t src dst W e₀ (m + 1) B ≤
      4 * ∑ i ∈ atF src dst B (dst e₀), ∑ j ∈ atF src dst B (src e₀),
        t i * t j * spinF t src dst W e₀ m (insert (θ i j) ((B.erase i).erase j)) := by
  have hfar : farSet src dst (insert e₀ B) e₀ = atF src dst B (dst e₀) :=
    farSet_insert src dst h.notMem
  have hbase : baseSet src dst (insert e₀ B) e₀ = atF src dst B (src e₀) :=
    baseSet_insert src dst h.notMem
  have hne : ∀ i ∈ insert e₀ B, src i ≠ dst i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hie | hiB
    · rw [hie]
      exact hea
    · exact h.ne i hiB
  have hP : ∀ i ∈ insert e₀ B, i ≠ e₀ → SNN (monoP t i) := by
    intro i hi hie
    have hiB : i ∈ B := (Finset.mem_insert.mp hi).resolve_left hie
    exact SNN.smul SNN.X_mem (mul_nonneg (by norm_num) (h.nonneg i hiB))
  have hc : ∀ i ∈ farSet src dst (insert e₀ B) e₀,
      0 ≤ 2 * t i ∧ monoP t i = C (2 * t i) * X ∧ ¬(src i = src e₀ ∨ dst i = src e₀) := by
    rw [hfar]
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact ⟨mul_nonneg (by norm_num) (h.nonneg i hi'.1), rfl, h.oneEnd i hi'.1 hi'.2⟩
  have ha : ∀ j ∈ baseSet src dst (insert e₀ B) e₀,
      0 ≤ 2 * t j ∧ monoP t j = C (2 * t j) * X := by
    rw [hbase]
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact ⟨mul_nonneg (by norm_num) (h.nonneg j hj'.1), rfl⟩
  have key := spin_step (monoP t) src dst W hne (Finset.mem_insert_self e₀ B)
    (fun i ↦ 2 * t i) hP hc ha m
  rw [hfar, hbase, ← spinF_eq_PP t src dst W h.notMem (m + 1)] at key
  have hterm : ∀ i ∈ atF src dst B (dst e₀), ∀ j ∈ atF src dst B (src e₀),
      2 * t i * (2 * t j) * Tthru (monoP t) src dst W (insert e₀ B) e₀ (sP m) i j =
        4 * (t i * t j *
          spinF t src dst W e₀ m (insert (θ i j) ((B.erase i).erase j))) := by
    intro i hi j hj
    obtain ⟨hθB, -, htθ, hsθ, hdθ, hWθ, -⟩ := h.thru i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hij : i ≠ j := fun hh ↦ h.oneEnd i hi'.1 hi'.2 (hh ▸ hj'.2)
    rw [Tthru_eq_spinF t src dst W h.notMem hi'.1 hj'.1 hij hθB htθ hsθ hdθ hWθ m]
    ring
  calc ((m : ℝ) + 2) ^ 2 * spinF t src dst W e₀ (m + 1) B
      ≤ ∑ i ∈ atF src dst B (dst e₀), ∑ j ∈ atF src dst B (src e₀),
          2 * t i * (2 * t j) * Tthru (monoP t) src dst W (insert e₀ B) e₀ (sP m) i j := key
    _ = ∑ i ∈ atF src dst B (dst e₀), ∑ j ∈ atF src dst B (src e₀),
          4 * (t i * t j *
            spinF t src dst W e₀ m (insert (θ i j) ((B.erase i).erase j))) :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
    _ = 4 * ∑ i ∈ atF src dst B (dst e₀), ∑ j ∈ atF src dst B (src e₀),
          t i * t j * spinF t src dst W e₀ m (insert (θ i j) ((B.erase i).erase j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

/-- The standing conditions hold again after a step. -/
theorem peelable_step {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] {t : ι → ℝ}
    {src dst : ι → Site3D M} {W : ι → SU2Group} {e₀ : ι} {θ : ι → ι → ι} {B : Finset ι}
    (h : Peelable t src dst W e₀ θ B)
    (hθ : ∀ i j i' j' : ι, θ i j = θ i' j' → i = i' ∧ j = j') {i j : ι}
    (hi : i ∈ atF src dst B (dst e₀)) (hj : j ∈ atF src dst B (src e₀)) :
    Peelable t src dst W e₀ θ (insert (θ i j) ((B.erase i).erase j)) := by
  obtain ⟨hθB, hθe, htθ, hsθ, hdθ, -, hoo⟩ := h.thru i hi j hj
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hia : ¬(src i = src e₀ ∨ dst i = src e₀) := h.oneEnd i hi'.1 hi'.2
  have hjc : ¬(src j = dst e₀ ∨ dst j = dst e₀) := fun hc ↦ h.oneEnd j hj'.1 hc hj'.2
  -- the new index has no end at either end of the link
  have hθc : ¬(src (θ i j) = dst e₀ ∨ dst (θ i j) = dst e₀) := by
    rw [hsθ, hdθ]
    rintro (hh | hh)
    · exact othF_ne src dst (h.ne i hi'.1) hh
    · exact othF_not_at src dst hjc hh.symm
  have hθa : ¬(src (θ i j) = src e₀ ∨ dst (θ i j) = src e₀) := by
    rw [hsθ, hdθ]
    rintro (hh | hh)
    · exact othF_not_at src dst hia hh.symm
    · exact othF_ne src dst (h.ne j hj'.1) hh
  have hsub : ∀ x ∈ (B.erase i).erase j, x ∈ B ∧ x ≠ i ∧ x ≠ j := by
    intro x hx
    obtain ⟨hxj, hx1⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxi, hxB⟩ := Finset.mem_erase.mp hx1
    exact ⟨hxB, hxi, hxj⟩
  have hfar' : ∀ x ∈ atF src dst (insert (θ i j) ((B.erase i).erase j)) (dst e₀),
      x ∈ atF src dst B (dst e₀) ∧ x ≠ i := by
    intro x hx
    obtain ⟨hxm, hxat⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp hxm with hxθ | hxS
    · rw [hxθ] at hxat
      exact absurd hxat hθc
    · obtain ⟨hxB, hxi, -⟩ := hsub x hxS
      exact ⟨Finset.mem_filter.mpr ⟨hxB, hxat⟩, hxi⟩
  have hbase' : ∀ x ∈ atF src dst (insert (θ i j) ((B.erase i).erase j)) (src e₀),
      x ∈ atF src dst B (src e₀) := by
    intro x hx
    obtain ⟨hxm, hxat⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp hxm with hxθ | hxS
    · rw [hxθ] at hxat
      exact absurd hxat hθa
    · exact Finset.mem_filter.mpr ⟨(hsub x hxS).1, hxat⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    rcases Finset.mem_insert.mp hm with hh | hh
    · exact hθe hh.symm
    · exact h.notMem (hsub e₀ hh).1
  · intro x hx
    rcases Finset.mem_insert.mp hx with hh | hh
    · rw [hh, htθ]
      norm_num
    · exact h.nonneg x (hsub x hh).1
  · intro x hx
    rcases Finset.mem_insert.mp hx with hh | hh
    · rw [hh, hsθ, hdθ]
      exact hoo
    · exact h.ne x (hsub x hh).1
  · intro x hx hxc
    rcases Finset.mem_insert.mp hx with hh | hh
    · rw [hh] at hxc
      exact absurd hxc hθc
    · exact h.oneEnd x (hsub x hh).1 hxc
  · intro x hx y hy
    obtain ⟨hxB, hxi⟩ := hfar' x hx
    have hyB := hbase' y hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.thru x hxB y hyB
    refine ⟨fun hm ↦ ?_, h2, h3, h4, h5, h6, h7⟩
    rcases Finset.mem_insert.mp hm with hh | hh
    · exact hxi (hθ x y i j hh).1
    · exact h1 (hsub _ hh).1

/-- The sum over `k` successive choices of an index at the far end of the link and an index
at its base, of the product of the coefficients of the chosen indices times the integral of
the family left, with the `k` bonds through the link in the place of the chosen indices. -/
def peel {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (e₀ : ι) (θ : ι → ι → ι) :
    ℕ → Finset ι → ℝ
  | 0, B => PtF t src dst W B
  | (k + 1), B => ∑ i ∈ atF src dst B (dst e₀), ∑ j ∈ atF src dst B (src e₀),
      t i * t j * peel t src dst W e₀ θ k (insert (θ i j) ((B.erase i).erase j))

theorem peel_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (e₀ : ι) (θ : ι → ι → ι) (B : Finset ι) :
    peel t src dst W e₀ θ 0 B = PtF t src dst W B := rfl

theorem peel_succ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (t : ι → ℝ)
    (src dst : ι → Site3D M) (W : ι → SU2Group) (e₀ : ι) (θ : ι → ι → ι) (k : ℕ)
    (B : Finset ι) :
    peel t src dst W e₀ θ (k + 1) B =
      ∑ i ∈ atF src dst B (dst e₀), ∑ j ∈ atF src dst B (src e₀),
        t i * t j * peel t src dst W e₀ θ k (insert (θ i j) ((B.erase i).erase j)) := rfl

/-- **The spin of a link by the bonds through it.** For a family of monomials with the
standing conditions, the integral with the character of the spin `k / 2` at the link is at most
`(2 ^ k / (k + 1)!)²` times the sum over `k` successive choices of an index at each end of the
link of the product of their coefficients times the integral of the family left with the `k`
bonds through the link. -/
theorem spinF_le_peel {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (src dst : ι → Site3D M) (W : ι → SU2Group) {e₀ : ι} {θ : ι → ι → ι}
    (hea : src e₀ ≠ dst e₀) (hθ : ∀ i j i' j' : ι, θ i j = θ i' j' → i = i' ∧ j = j') :
    ∀ (k : ℕ) (B : Finset ι), Peelable t src dst W e₀ θ B →
      spinF t src dst W e₀ k B ≤
        ((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 * peel t src dst W e₀ θ k B := by
  intro k
  induction k with
  | zero =>
    intro B _
    rw [spinF_zero, peel_zero]
    norm_num [Nat.factorial]
  | succ k ih =>
    intro B h
    have hs := spinF_step t src dst W h hea k
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k + 1)
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hsum : 4 * ∑ i ∈ atF src dst B (dst e₀), ∑ j ∈ atF src dst B (src e₀),
          t i * t j * spinF t src dst W e₀ k (insert (θ i j) ((B.erase i).erase j)) ≤
        4 * (((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 *
          peel t src dst W e₀ θ (k + 1) B) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [peel_succ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hij := ih _ (peelable_step h hθ hi hj)
      have ht : 0 ≤ t i * t j :=
        mul_nonneg (h.nonneg i (Finset.mem_filter.mp hi).1)
          (h.nonneg j (Finset.mem_filter.mp hj).1)
      calc t i * t j * spinF t src dst W e₀ k (insert (θ i j) ((B.erase i).erase j))
          ≤ t i * t j * (((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 *
              peel t src dst W e₀ θ k (insert (θ i j) ((B.erase i).erase j))) :=
            mul_le_mul_of_nonneg_left hij ht
        _ = ((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 *
              (t i * t j * peel t src dst W e₀ θ k (insert (θ i j) ((B.erase i).erase j))) := by
            ring
    have hfac : ((2 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) ^ 2 * ((k : ℝ) + 2) ^ 2 =
        4 * ((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 := by
      rw [Nat.factorial_succ (k + 1)]
      push_cast
      field_simp
      ring
    have hpos : (0 : ℝ) < ((k : ℝ) + 2) ^ 2 := by positivity
    have hmain : ((k : ℝ) + 2) ^ 2 * spinF t src dst W e₀ (k + 1) B ≤
        ((k : ℝ) + 2) ^ 2 * (((2 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) ^ 2 *
          peel t src dst W e₀ θ (k + 1) B) := by
      calc ((k : ℝ) + 2) ^ 2 * spinF t src dst W e₀ (k + 1) B
          ≤ 4 * (((2 : ℝ) ^ k / ((k + 1).factorial : ℝ)) ^ 2 *
              peel t src dst W e₀ θ (k + 1) B) := le_trans hs hsum
        _ = ((k : ℝ) + 2) ^ 2 * (((2 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) ^ 2 *
              peel t src dst W e₀ θ (k + 1) B) := by
            rw [← mul_assoc 4, ← hfac]
            ring
    exact le_of_mul_le_mul_left hmain hpos

end

end Aperanton.SpinOfALinkAtBothItsEnds4D
