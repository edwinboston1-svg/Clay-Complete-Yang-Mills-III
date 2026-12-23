/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PolynomialsOfTheBondsOfAFamilyOfSU2WithABondThroughTheGaugeMembersAtASite4D
import Aperanton.DerivativesOfTheSpinCharactersOfSU2AndTheConeOfTheirSumsWithCoefficientsNotNegative4D

/-!
# The rule of a bond of SU(2) through a sea of sums of spin characters, with no step back

Namespace `Aperanton.BondThroughASeaOfSpinCharacters4D`.

A family of bonds carries at every index `i` a polynomial `P i` of the bond of `i` that is a
sum of the polynomials of the spins with coefficients that are not negative (`SNN`). `TP` is the
integral over the gauge members of a bond times the factors of the family, `PP` the same with
no bond.

* `posType_eval_bond`, `TP_nonneg_snn`, `PP_nonneg_snn`: the two integrals are not negative.
* `TP_update_add`, `TP_update_smul`, `TP_update_mono`: `TP` is additive in the polynomial of one
  index, and grows with it in the order of the cone.
* `TP_eq_zero_of_const`: A BOND ALONE AT A SITE. For `c ≠ a`, if every index at `c` carries a
  constant, `TP B a c W0 = 0`.
* `TP_le_sum_parts`: for `c ≠ a` and constants `s i ≥ 0` with `P i − s i` in the cone,
  `TP` is at most the sum over the indices `i` at `c` of `TP` with `P i − s i` in the place of
  `P i`.
* `TP_open_le`: THE STEP. `4 · TP B a c W0` is at most twice the sum over the indices `i` at
  `c` of `TP` with `(P i)'` in the place of `P i` and the bond gone on along `i`.
* `TPX_open_le`, `TPX_closed_le`: a bond that has gone on along `i` and left the single
  character `X` there: four times it (five where it closes) is at most twice the bond before the
  step with `1` at `i`, plus twice the sum over the other indices `j` at the new site of the
  bond gone on along `j`.
* `TP_open_le2`, `TP_closed_le2`: THE STEP WITH NO STEP BACK. With `(P i)' = σ i · X + Q i`
  (`σ i ≥ 0`, `Q i` in the cone, as in `SNN.decomp`): `4 · TP B a c W0` is at most the sum over
  the indices `i` at `c` of twice `TP` with `Q i` at `i` and the bond gone on along `i`, plus
  `σ i` times the sum over the indices `j ≠ i` at the other site of `i` of `TP` with `X` at
  `i`, `(P j)'` at `j` and the bond gone on along `i` and `j` (and a closing term where the
  other site of `i` is the first site of the bond). The step straight back along `i` is paid by
  the term `σ i · TP (1 at i)` of the left side of the rule of a bond at a site.
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.BondThroughASeaOfSpinCharacters4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The signs -/

/-- A member of the cone at a bond is of positive type. -/
theorem posType_eval_bond {M : Fin 3 → ℕ} {P : ℝ[X]} (hP : SNN P) (a c : Site3D M)
    (W0 : SU2Group) : PosType fun τ : Site3D M → SU2Group ↦ P.eval (bondF τ a c W0) := by
  induction hP with
  | zero =>
    have e : (fun τ : Site3D M → SU2Group ↦ (0 : ℝ[X]).eval (bondF τ a c W0)) =
        fun _ ↦ (0 : ℝ) := by
      funext τ
      exact eval_zero
    rw [e]
    exact posType_const le_rfl
  | add P k m hk _ ih =>
    have e : (fun τ : Site3D M → SU2Group ↦ (P + C k * sP m).eval (bondF τ a c W0)) =
        fun τ ↦ P.eval (bondF τ a c W0) + k * spinChar m (τ a * W0 * (τ c)⁻¹ * W0⁻¹) := by
      funext τ
      rw [eval_add, eval_mul, eval_C]
      rfl
    rw [e]
    exact posType_add ih (posType_smul (posType_spinChar_bond m a c W0) hk)

theorem TP_nonneg_snn {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (hP : ∀ i ∈ B, SNN (P i))
    (a c : Site3D M) (W0 : SU2Group) : 0 ≤ TP P src dst W B a c W0 :=
  TP_nonneg P src dst W B
    (fun i hi ↦ posType_eval_bond (hP i hi) (src i) (dst i) (W i)) a c W0

theorem PP_nonneg_snn {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (hP : ∀ i ∈ B, SNN (P i)) :
    0 ≤ PP P src dst W B :=
  PP_nonneg P src dst W B (fun i hi ↦ posType_eval_bond (hP i hi) (src i) (dst i) (W i))

/-- A family of members of the cone with the polynomial of one index changed to a member. -/
theorem snn_update {ι : Type*} [DecidableEq ι] {P : ι → ℝ[X]} {B : Finset ι}
    (hP : ∀ j ∈ B, SNN (P j)) (i : ι) {Q : ℝ[X]} (hQ : SNN Q) :
    ∀ j ∈ B, SNN ((Function.update P i Q) j) := by
  intro j hj
  by_cases h : j = i
  · rw [h, Function.update_self]
    exact hQ
  · rw [Function.update_of_ne h]
    exact hP j hj

/-! ## Section 2. The polynomial of one index -/

/-- The product of the family with the polynomial of one index changed. -/
theorem polyF_update_state {M : Fin 3 → ℕ} {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι} (hi : i ∈ B)
    (Q : ℝ[X]) (τ : Site3D M → SU2Group) :
    polyF (Function.update P i Q) src dst W B τ =
      Q.eval (bondF τ (src i) (dst i) (W i)) * polyF P src dst W (B.erase i) τ := by
  unfold polyF
  rw [← Finset.mul_prod_erase B
    (fun j ↦ ((Function.update P i Q) j).eval (bondF τ (src j) (dst j) (W j))) hi,
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem TP_update_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (Q₁ Q₂ : ℝ[X]) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i (Q₁ + Q₂)) src dst W B a c W0 =
      TP (Function.update P i Q₁) src dst W B a c W0 +
        TP (Function.update P i Q₂) src dst W B a c W0 := by
  have i1 : Integrable (fun τ : Site3D M → SU2Group ↦
      bondF τ a c W0 * polyF (Function.update P i Q₁) src dst W B τ)
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site
      ((continuous_bondF a c W0).mul (continuous_polyF _ src dst W B))
  have i2 : Integrable (fun τ : Site3D M → SU2Group ↦
      bondF τ a c W0 * polyF (Function.update P i Q₂) src dst W B τ)
      (siteHaar3D SU2Group M) :=
    integrable_of_continuous_site
      ((continuous_bondF a c W0).mul (continuous_polyF _ src dst W B))
  unfold TP
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c W0 * polyF (Function.update P i (Q₁ + Q₂)) src dst W B τ =
    bondF τ a c W0 * polyF (Function.update P i Q₁) src dst W B τ +
      bondF τ a c W0 * polyF (Function.update P i Q₂) src dst W B τ
  rw [polyF_update_state P src dst W hi (Q₁ + Q₂), polyF_update_state P src dst W hi Q₁,
    polyF_update_state P src dst W hi Q₂, eval_add]
  ring

theorem TP_update_smul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (k : ℝ) (Q : ℝ[X]) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i (C k * Q)) src dst W B a c W0 =
      k * TP (Function.update P i Q) src dst W B a c W0 := by
  unfold TP
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c W0 * polyF (Function.update P i (C k * Q)) src dst W B τ =
    k * (bondF τ a c W0 * polyF (Function.update P i Q) src dst W B τ)
  rw [polyF_update_state P src dst W hi (C k * Q), polyF_update_state P src dst W hi Q,
    eval_mul, eval_C]
  ring

/-- With the zero polynomial at one index of the set the integral is zero. -/
theorem TP_update_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i 0) src dst W B a c W0 = 0 := by
  have h := TP_update_smul P src dst W hi 0 0 a c W0
  rw [mul_zero, zero_mul] at h
  exact h

/-- **`TP` grows with the polynomial of one index, in the order of the cone.** -/
theorem TP_update_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ j ∈ B, SNN (P j)) {i : ι} (hi : i ∈ B) {Q₁ Q₂ : ℝ[X]} (h : SNN (Q₂ - Q₁))
    (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i Q₁) src dst W B a c W0 ≤
      TP (Function.update P i Q₂) src dst W B a c W0 := by
  have e : Q₁ + (Q₂ - Q₁) = Q₂ := by ring
  have hadd := TP_update_add P src dst W hi Q₁ (Q₂ - Q₁) a c W0
  rw [e] at hadd
  have h0 := TP_nonneg_snn (Function.update P i (Q₂ - Q₁)) src dst W B
    (snn_update hP i h) a c W0
  linarith

/-! ## Section 3. A bond alone at a site, and the parts of the factors at a site -/

/-- **A bond alone at a site.** For `c ≠ a`, if every index at `c` carries a constant, the
integral is zero. -/
theorem TP_eq_zero_of_const {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group)
    (hc : ∀ i ∈ atF src dst B c, ∃ k : ℝ, P i = C k) :
    TP P src dst W B a c W0 = 0 := by
  classical
  have h := TP_open P src dst W hne hca W0
  have e1 : ∀ i ∈ atF src dst B c,
      TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 = 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := hc i hi
    rw [hk, derivative_C, mul_zero]
    exact TP_update_zero P src dst W (Finset.mem_filter.mp hi).1 a c W0
  have e2 : ∀ i ∈ atF src dst B c,
      TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) = 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := hc i hi
    rw [hk, derivative_C]
    exact TP_update_zero P src dst W (Finset.mem_filter.mp hi).1 a _ _
  rw [Finset.sum_eq_zero e1, Finset.sum_eq_zero e2] at h
  linarith

/-- **The parts of the factors at a site.** For `c ≠ a`: with constants `s i ≥ 0` and
`P i − s i` in the cone at the indices of `S` (a set of indices at `c`), and constants at the
other indices at `c`, the integral is at most the sum over `S` of the integrals with `P i − s i`
in the place of `P i`. -/
theorem TP_le_sum_parts_aux {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∀ S : Finset ι, S ⊆ atF src dst B c → ∀ P : ι → ℝ[X], (∀ i ∈ B, SNN (P i)) →
      (∀ i ∈ S, SNN (P i - C (s i))) →
      (∀ i ∈ atF src dst B c, i ∉ S → ∃ k : ℝ, P i = C k) →
      TP P src dst W B a c W0 ≤
        ∑ i ∈ S, TP (Function.update P i (P i - C (s i))) src dst W B a c W0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ P _ _ hfr
    rw [Finset.sum_empty]
    exact le_of_eq (TP_eq_zero_of_const P src dst W hne hca W0
      (fun i hi ↦ hfr i hi (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro hS P hP hq hfr
    have hjat : j ∈ atF src dst B c := hS (Finset.mem_insert_self j S)
    have hjB : j ∈ B := (Finset.mem_filter.mp hjat).1
    have hS' : S ⊆ atF src dst B c := fun i hi ↦ hS (Finset.mem_insert_of_mem hi)
    have hP0 : ∀ i ∈ B, SNN ((Function.update P j (C (s j))) i) :=
      snn_update hP j (SNN.const_mem (hs j))
    have hq0 : ∀ i ∈ S, SNN ((Function.update P j (C (s j))) i - C (s i)) := by
      intro i hi
      have hij : i ≠ j := by
        intro h
        rw [h] at hi
        exact hj hi
      rw [Function.update_of_ne hij]
      exact hq i (Finset.mem_insert_of_mem hi)
    have hfr0 : ∀ i ∈ atF src dst B c, i ∉ S →
        ∃ k : ℝ, (Function.update P j (C (s j))) i = C k := by
      intro i hi hiS
      by_cases hij : i = j
      · exact ⟨s j, by rw [hij, Function.update_self]⟩
      · rw [Function.update_of_ne hij]
        exact hfr i hi (fun h ↦ (Finset.mem_insert.mp h).elim hij hiS)
    have h1 := ih hS' (Function.update P j (C (s j))) hP0 hq0 hfr0
    -- the split of the polynomial of `j`
    have eP : Function.update P j (C (s j) + (P j - C (s j))) = P := by
      have e : C (s j) + (P j - C (s j)) = P j := by ring
      rw [e]
      exact Function.update_eq_self j P
    have hsplit := TP_update_add P src dst W hjB (C (s j)) (P j - C (s j)) a c W0
    rw [eP] at hsplit
    -- every term of the sum grows when the polynomial of `j` is put back
    have hmono : ∀ i ∈ S,
        TP (Function.update (Function.update P j (C (s j))) i
            ((Function.update P j (C (s j))) i - C (s i))) src dst W B a c W0 ≤
          TP (Function.update P i (P i - C (s i))) src dst W B a c W0 := by
      intro i hi
      have hij : i ≠ j := by
        intro h
        rw [h] at hi
        exact hj hi
      have hji : j ≠ i := fun h ↦ hij h.symm
      have hfam : ∀ k ∈ B, SNN ((Function.update P i (P i - C (s i))) k) :=
        snn_update hP i (hq i (Finset.mem_insert_of_mem hi))
      have hm := TP_update_mono (Function.update P i (P i - C (s i))) src dst W hfam hjB
        (Q₁ := C (s j)) (Q₂ := P j) (hq j (Finset.mem_insert_self j S)) a c W0
      have e1 : Function.update (Function.update P i (P i - C (s i))) j (P j) =
          Function.update P i (P i - C (s i)) := by
        have e : (Function.update P i (P i - C (s i))) j = P j := Function.update_of_ne hji _ _
        rw [← e]
        exact Function.update_eq_self j _
      rw [e1] at hm
      rw [Function.update_of_ne hij, Function.update_comm hji]
      exact hm
    rw [Finset.sum_insert hj]
    have h2 := Finset.sum_le_sum hmono
    linarith

theorem TP_le_sum_parts {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M} (hca : c ≠ a)
    (W0 : SU2Group) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ atF src dst B c, SNN (P i - C (s i))) :
    TP P src dst W B a c W0 ≤
      ∑ i ∈ atF src dst B c,
        TP (Function.update P i (P i - C (s i))) src dst W B a c W0 :=
  TP_le_sum_parts_aux src dst W hne hca W0 s hs (atF src dst B c) (Finset.Subset.refl _) P hP hq
    (fun _ hi h ↦ absurd hi h)

/-! ## Section 4. The step -/

/-- **The step.** For `c ≠ a`, with constants `s i ≥ 0` such that `P i − s i` and
`X (P i)' − (P i − s i)` are in the cone at the indices at `c`. -/
theorem TP_open_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M} (hca : c ≠ a)
    (W0 : SU2Group) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ atF src dst B c, SNN (P i - C (s i)))
    (hx : ∀ i ∈ atF src dst B c, SNN (X * derivative (P i) - (P i - C (s i)))) :
    4 * TP P src dst W B a c W0 ≤
      2 * ∑ i ∈ atF src dst B c,
        TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) := by
  have h := TP_open P src dst W hne hca W0
  have hF := TP_le_sum_parts P src dst W hne hP hca W0 s hs hq
  have hm : ∀ i ∈ atF src dst B c,
      TP (Function.update P i (P i - C (s i))) src dst W B a c W0 ≤
        TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 :=
    fun i hi ↦ TP_update_mono P src dst W hP (Finset.mem_filter.mp hi).1 (hx i hi) a c W0
  have h2 := Finset.sum_le_sum hm
  linarith

/-! ## Section 5. The other site of an index -/

theorem mem_atF_othF {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) {B : Finset ι}
    {c : Site3D M} {i : ι} (hi : i ∈ atF src dst B c) :
    i ∈ atF src dst B (othF src dst c i) := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  refine Finset.mem_filter.mpr ⟨hiB, ?_⟩
  by_cases h : src i = c
  · rw [othF_base src dst h]
    exact Or.inr rfl
  · rw [othF_far src dst h]
    exact Or.inl rfl

theorem othF_othF {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) {c : Site3D M}
    {i : ι} (hne : src i ≠ dst i) (hat : src i = c ∨ dst i = c) :
    othF src dst (othF src dst c i) i = c := by
  by_cases h : src i = c
  · rw [othF_base src dst h, othF_far src dst hne]
    exact h
  · rw [othF_far src dst h, othF_base src dst rfl]
    exact hat.resolve_left h

theorem holF_othF {M : Fin 3 → ℕ} {ι : Type*} (src dst : ι → Site3D M) (W : ι → SU2Group)
    {c : Site3D M} {i : ι} (hne : src i ≠ dst i) :
    holF src W (othF src dst c i) i = (holF src W c i)⁻¹ := by
  by_cases h : src i = c
  · rw [othF_base src dst h, holF_far src W hne, holF_base src W h]
  · rw [othF_far src dst h, holF_base src W rfl, holF_far src W h, inv_inv]

/-! ## Section 6. A bond that has left a single character at an index -/

/-- A bond that has gone on along `i` and left `X` there, at a site that is not its first
site. -/
theorem TPX_open_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i ≠ a) :
    4 * TP (Function.update P i X) src dst W B a (othF src dst c i) (W0 * holF src W c i) ≤
      2 * TP (Function.update P i 1) src dst W B a c W0 +
        2 * ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
          TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
            (othF src dst (othF src dst c i) j)
            (W0 * holF src W c i * holF src W (othF src dst c i) j) := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B (othF src dst c i) := mem_atF_othF src dst hi
  have h := TP_open (Function.update P i X) src dst W hne hua (W0 * holF src W c i)
  have hI : TP (Function.update (Function.update P i X) i
      (X * derivative ((Function.update P i X) i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) =
      TP (Function.update P i X) src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
    rw [Function.update_self, derivative_X, mul_one, Function.update_idem]
  have hR : TP (Function.update (Function.update P i X) i
      (derivative ((Function.update P i X) i))) src dst W B a
      (othF src dst (othF src dst c i) i)
      (W0 * holF src W c i * holF src W (othF src dst c i) i) =
      TP (Function.update P i 1) src dst W B a c W0 := by
    rw [Function.update_self, derivative_X, Function.update_idem, othF_othF src dst hneI hat,
      holF_othF src dst W hneI, mul_inv_cancel_right]
  have hS1 : ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i X) j
        (X * derivative ((Function.update P i X) j))) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) =
      ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i X) j (X * derivative (P j))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hS2 : ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i X) j
        (derivative ((Function.update P i X) j))) src dst W B a
        (othF src dst (othF src dst c i) j)
        (W0 * holF src W c i * holF src W (othF src dst c i) j) =
      ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
          (othF src dst (othF src dst c i) j)
          (W0 * holF src W c i * holF src W (othF src dst c i) j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h0 : 0 ≤ ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i X) j (X * derivative (P j))) src dst W B a
        (othF src dst c i) (W0 * holF src W c i) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
    exact TP_nonneg_snn _ src dst W B
      (snn_update (snn_update hP i SNN.X_mem) j ((hP j hjB).deriv_mem.X_mul_mem)) _ _ _
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu, hI, hR, hS1, hS2] at h
  linarith

/-- A bond that has gone on along `i` and left `X` there, at its first site. -/
theorem TPX_closed_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i = a) :
    5 * TP (Function.update P i X) src dst W B a a (W0 * holF src W c i) ≤
      2 * χ (W0 * holF src W c i) ^ 2 * PP (Function.update P i X) src dst W B +
        2 * TP (Function.update P i 1) src dst W B a c W0 +
        2 * ∑ j ∈ (atF src dst B a).erase i,
          TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
            (othF src dst a j) (W0 * holF src W c i * holF src W a j) := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B a := by
    have h := mem_atF_othF src dst hi
    rw [hua] at h
    exact h
  have ho : othF src dst a i = c := by
    have h := othF_othF src dst hneI hat
    rw [hua] at h
    exact h
  have hh : holF src W a i = (holF src W c i)⁻¹ := by
    have h := holF_othF src dst W (c := c) hneI
    rw [hua] at h
    exact h
  have h := TP_closed (Function.update P i X) src dst W hne a (W0 * holF src W c i)
  have hI : TP (Function.update (Function.update P i X) i
      (X * derivative ((Function.update P i X) i))) src dst W B a a (W0 * holF src W c i) =
      TP (Function.update P i X) src dst W B a a (W0 * holF src W c i) := by
    rw [Function.update_self, derivative_X, mul_one, Function.update_idem]
  have hR : TP (Function.update (Function.update P i X) i
      (derivative ((Function.update P i X) i))) src dst W B a (othF src dst a i)
      (W0 * holF src W c i * holF src W a i) =
      TP (Function.update P i 1) src dst W B a c W0 := by
    rw [Function.update_self, derivative_X, Function.update_idem, ho, hh, mul_inv_cancel_right]
  have hS1 : ∑ j ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i X) j
        (X * derivative ((Function.update P i X) j))) src dst W B a a
        (W0 * holF src W c i) =
      ∑ j ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i X) j (X * derivative (P j))) src dst W B a a
          (W0 * holF src W c i) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hS2 : ∑ j ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i X) j
        (derivative ((Function.update P i X) j))) src dst W B a (othF src dst a j)
        (W0 * holF src W c i * holF src W a j) =
      ∑ j ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
          (othF src dst a j) (W0 * holF src W c i * holF src W a j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h0 : 0 ≤ ∑ j ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i X) j (X * derivative (P j))) src dst W B a a
        (W0 * holF src W c i) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
    exact TP_nonneg_snn _ src dst W B
      (snn_update (snn_update hP i SNN.X_mem) j ((hP j hjB).deriv_mem.X_mul_mem)) _ _ _
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu, hI, hR, hS1, hS2] at h
  linarith

/-! ## Section 7. The step with no step back -/

/-- The terms of the step with no step back at one index `i` at the site `c`. -/
def stepTerm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M)
    (W0 : SU2Group) (σ : ι → ℝ) (Q : ι → ℝ[X]) (i : ι) : ℝ :=
  2 * TP (Function.update P i (Q i)) src dst W B a (othF src dst c i) (W0 * holF src W c i) +
    σ i * ((if othF src dst c i = a then
        4 / 5 * χ (W0 * holF src W c i) ^ 2 * PP (Function.update P i X) src dst W B
      else 0) +
      ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
          (othF src dst (othF src dst c i) j)
          (W0 * holF src W c i * holF src W (othF src dst c i) j))

/-- Twice the integral with `(P i)'` at `i` and the bond gone on along `i`, by the bond before
the step with `1` at `i` and the terms with no step back. -/
theorem two_mul_TP_derivative_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group)
    {B : Finset ι} (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i))
    (a c : Site3D M) (W0 : SU2Group) (σ : ι → ℝ) (Q : ι → ℝ[X]) {i : ι}
    (hi : i ∈ atF src dst B c) (hσ : 0 ≤ σ i) (hd : derivative (P i) = C (σ i) * X + Q i) :
    2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) ≤
      σ i * TP (Function.update P i 1) src dst W B a c W0 +
        stepTerm P src dst W B a c W0 σ Q i := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hlin : TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) =
      σ i * TP (Function.update P i X) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) +
        TP (Function.update P i (Q i)) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) := by
    rw [hd, TP_update_add P src dst W hiB, TP_update_smul P src dst W hiB]
  have hI1 : 0 ≤ TP (Function.update P i 1) src dst W B a c W0 :=
    TP_nonneg_snn _ src dst W B (snn_update hP i SNN.one_mem) a c W0
  have hK : 0 ≤ ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
        (othF src dst (othF src dst c i) j)
        (W0 * holF src W c i * holF src W (othF src dst c i) j) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
    exact TP_nonneg_snn _ src dst W B
      (snn_update (snn_update hP i SNN.X_mem) j (hP j hjB).deriv_mem) _ _ _
  unfold stepTerm
  by_cases hua : othF src dst c i = a
  · have h5 := TPX_closed_le P src dst W hne hP W0 hi hua
    have hPP : 0 ≤ PP (Function.update P i X) src dst W B :=
      PP_nonneg_snn _ src dst W B (snn_update hP i SNN.X_mem)
    have hχ : 0 ≤ χ (W0 * holF src W c i) ^ 2 * PP (Function.update P i X) src dst W B :=
      mul_nonneg (sq_nonneg _) hPP
    have hJ : 0 ≤ TP (Function.update P i X) src dst W B a a (W0 * holF src W c i) :=
      TP_nonneg_snn _ src dst W B (snn_update hP i SNN.X_mem) a a _
    simp only [hua, ↓reduceIte] at hlin hK ⊢
    have key : 2 * TP (Function.update P i X) src dst W B a a (W0 * holF src W c i) ≤
        4 / 5 * χ (W0 * holF src W c i) ^ 2 * PP (Function.update P i X) src dst W B +
          TP (Function.update P i 1) src dst W B a c W0 +
          ∑ j ∈ (atF src dst B a).erase i,
            TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
              (othF src dst a j) (W0 * holF src W c i * holF src W a j) := by
      nlinarith [h5, hχ, hI1, hK, hJ]
    rw [hlin]
    nlinarith [key, hσ, mul_le_mul_of_nonneg_left key hσ]
  · have h4 := TPX_open_le P src dst W hne hP W0 hi hua
    simp only [hua, ↓reduceIte, zero_add]
    have key : 2 * TP (Function.update P i X) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) ≤
        TP (Function.update P i 1) src dst W B a c W0 +
          ∑ j ∈ (atF src dst B (othF src dst c i)).erase i,
            TP (Function.update (Function.update P i X) j (derivative (P j))) src dst W B a
              (othF src dst (othF src dst c i) j)
              (W0 * holF src W c i * holF src W (othF src dst c i) j) := by
      linarith
    rw [hlin]
    nlinarith [key, hσ, mul_le_mul_of_nonneg_left key hσ]

/-- The integral with `X (P i)'` at `i` is at least the integral with `P i − s i` at `i` plus
`σ i` times the integral with `1` at `i`. -/
theorem TP_X_derivative_ge {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ i ∈ B, SNN (P i)) (a c : Site3D M) (W0 : SU2Group) (s σ : ι → ℝ) {i : ι}
    (hiB : i ∈ B)
    (hρ : SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    TP (Function.update P i (P i - C (s i))) src dst W B a c W0 +
        σ i * TP (Function.update P i 1) src dst W B a c W0 ≤
      TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 := by
  have e : X * derivative (P i) =
      (P i - C (s i)) + (C (σ i) * 1 +
        (X * derivative (P i) - (P i - C (s i)) - C (σ i))) := by ring
  have h1 := TP_update_add P src dst W hiB (P i - C (s i))
    (C (σ i) * 1 + (X * derivative (P i) - (P i - C (s i)) - C (σ i))) a c W0
  have h2 := TP_update_add P src dst W hiB (C (σ i) * 1)
    (X * derivative (P i) - (P i - C (s i)) - C (σ i)) a c W0
  have h3 := TP_update_smul P src dst W hiB (σ i) 1 a c W0
  have h0 := TP_nonneg_snn
    (Function.update P i (X * derivative (P i) - (P i - C (s i)) - C (σ i))) src dst W B
    (snn_update hP i hρ) a c W0
  rw [← e] at h1
  linarith

/-- **The step with no step back, for a bond that ends off its first site.** -/
theorem TP_open_le2 {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M} (hca : c ≠ a)
    (W0 : SU2Group) (s σ : ι → ℝ) (Q : ι → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ atF src dst B c, 0 ≤ σ i)
    (hq : ∀ i ∈ atF src dst B c, SNN (P i - C (s i)))
    (hd : ∀ i ∈ atF src dst B c, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ atF src dst B c,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    4 * TP P src dst W B a c W0 ≤
      ∑ i ∈ atF src dst B c, stepTerm P src dst W B a c W0 σ Q i := by
  have h := TP_open P src dst W hne hca W0
  have hF := TP_le_sum_parts P src dst W hne hP hca W0 s hs hq
  have hA : ∑ i ∈ atF src dst B c,
      (TP (Function.update P i (P i - C (s i))) src dst W B a c W0 +
        σ i * TP (Function.update P i 1) src dst W B a c W0) ≤
      ∑ i ∈ atF src dst B c,
        TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 :=
    Finset.sum_le_sum fun i hi ↦
      TP_X_derivative_ge P src dst W hP a c W0 s σ (Finset.mem_filter.mp hi).1 (hρ i hi)
  have hB : ∑ i ∈ atF src dst B c,
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) ≤
      ∑ i ∈ atF src dst B c,
        (σ i * TP (Function.update P i 1) src dst W B a c W0 +
          stepTerm P src dst W B a c W0 σ Q i) :=
    Finset.sum_le_sum fun i hi ↦
      two_mul_TP_derivative_le P src dst W hne hP a c W0 σ Q hi (hσ i hi) (hd i hi)
  rw [Finset.sum_add_distrib] at hA hB
  rw [← Finset.mul_sum] at hB
  linarith

/-- **The step with no step back, for a bond that ends at its first site.** -/
theorem TP_closed_le2 {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) (a : Site3D M)
    (W0 : SU2Group) (s σ : ι → ℝ) (Q : ι → ℝ[X])
    (hσ : ∀ i ∈ atF src dst B a, 0 ≤ σ i)
    (hq : ∀ i ∈ atF src dst B a, SNN (P i - C (s i)))
    (hd : ∀ i ∈ atF src dst B a, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ atF src dst B a,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    4 * TP P src dst W B a a W0 ≤
      2 * χ W0 ^ 2 * PP P src dst W B +
        ∑ i ∈ atF src dst B a, stepTerm P src dst W B a a W0 σ Q i := by
  have h := TP_closed P src dst W hne a W0
  have hA : ∑ i ∈ atF src dst B a,
      (TP (Function.update P i (P i - C (s i))) src dst W B a a W0 +
        σ i * TP (Function.update P i 1) src dst W B a a W0) ≤
      ∑ i ∈ atF src dst B a,
        TP (Function.update P i (X * derivative (P i))) src dst W B a a W0 :=
    Finset.sum_le_sum fun i hi ↦
      TP_X_derivative_ge P src dst W hP a a W0 s σ (Finset.mem_filter.mp hi).1 (hρ i hi)
  have hB : ∑ i ∈ atF src dst B a,
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst a i)
        (W0 * holF src W a i) ≤
      ∑ i ∈ atF src dst B a,
        (σ i * TP (Function.update P i 1) src dst W B a a W0 +
          stepTerm P src dst W B a a W0 σ Q i) :=
    Finset.sum_le_sum fun i hi ↦
      two_mul_TP_derivative_le P src dst W hne hP a a W0 σ Q hi (hσ i hi) (hd i hi)
  have hC : 0 ≤ ∑ i ∈ atF src dst B a,
      TP (Function.update P i (P i - C (s i))) src dst W B a a W0 :=
    Finset.sum_nonneg fun i hi ↦
      TP_nonneg_snn _ src dst W B (snn_update hP i (hq i hi)) a a W0
  rw [Finset.sum_add_distrib] at hA hB
  rw [← Finset.mul_sum] at hB
  linarith

end

end Aperanton.BondThroughASeaOfSpinCharacters4D
