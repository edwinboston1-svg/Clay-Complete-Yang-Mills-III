/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RuleOfABondOfSU2ThroughASeaOfSumsOfSpinCharactersWithNoStepBack4D

/-!
# The start of the lines of a link at a spin of SU(2), in a sea of sums of spin characters

Namespace `Aperanton.StartOfTheLinesOfALink4D`.

A family of bonds carries at every index a sum of the polynomials of the spins with
coefficients that are not negative. `PP` is the integral over the gauge members of the factors
of the family and `TP` the same with a bond.

* `PP_update_add`, `PP_update_smul`, `PP_update_mono`: `PP` is additive in the polynomial of one
  index and grows with it in the order of the cone; `TP_mono_fam`, `PP_mono_fam`: the two
  integrals grow with the whole family.
* `PP_update_X_mul`, `TP_along_eq`: `PP` with `X · Q` at an index `g` is `TP` with `Q` at `g`
  and the bond along `g`; `TP_self_one`: a bond from a site to itself with the member one is
  twice `PP`.
* `TP_le_const_add_sum_parts`: for a set `S` of indices and constants `s i ≥ 0` with
  `P i − s i` in the cone, `TP` is at most `TP` with the constants at the indices of `S`, plus
  the sum over `S` of `TP` with `P i − s i` in the place of `P i`.
* `PP_eq_zero_of_alone`: A LINK AT A SPIN FROM ONE HALF, ALONE AT A SITE. If an index `g` at
  the site `c` carries the polynomial of a spin from one half and every other index at `c`
  carries a constant, `PP = 0`.
* `spin_one_start`: THE START AT THE SPIN ONE. With the polynomial `X² − 1` of the spin one at
  `g`: `5 · PP` is at most the sum over the other indices `i` at the far site of `g` of the
  terms of the step with no step back, for the family with `X` at `g` and the bond along `g`.
* `spin_start`: THE START AT A SPIN FROM THREE HALVES. With the polynomial of the spin
  `(k + 3) / 2` at `g`: `(k + 6) · PP` is at most `k` times `PP` with the spin `(k + 1) / 2`
  at `g`, plus the sum over the other indices at the far site of `g` of the terms of the step
  with no step back, for the family with the spin `(k + 2) / 2` at `g` and the bond along `g`.
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.StartOfTheLinesOfALink4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The integral with no bond, in the polynomial of one index -/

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

/-- **`PP` grows with the polynomial of one index, in the order of the cone.** -/
theorem PP_update_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ j ∈ B, SNN (P j)) {i : ι} (hi : i ∈ B) {Q₁ Q₂ : ℝ[X]} (h : SNN (Q₂ - Q₁)) :
    PP (Function.update P i Q₁) src dst W B ≤ PP (Function.update P i Q₂) src dst W B := by
  have e : Q₁ + (Q₂ - Q₁) = Q₂ := by ring
  have hadd := PP_update_add P src dst W hi Q₁ (Q₂ - Q₁)
  rw [e] at hadd
  have h0 := PP_nonneg_snn (Function.update P i (Q₂ - Q₁)) src dst W B (snn_update hP i h)
  linarith

/-! ## Section 2. The two integrals grow with the family -/

theorem polyF_congr {M : Fin 3 → ℕ} {ι : Type*} {P P' : ι → ℝ[X]} (src dst : ι → Site3D M)
    (W : ι → SU2Group) {B : Finset ι} (h : ∀ i ∈ B, P i = P' i) (τ : Site3D M → SU2Group) :
    polyF P src dst W B τ = polyF P' src dst W B τ := by
  unfold polyF
  exact Finset.prod_congr rfl fun i hi ↦ by rw [h i hi]

theorem TP_congr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} {P P' : ι → ℝ[X]}
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} (h : ∀ i ∈ B, P i = P' i)
    (a c : Site3D M) (W0 : SU2Group) :
    TP P src dst W B a c W0 = TP P' src dst W B a c W0 := by
  unfold TP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c W0 * polyF P src dst W B τ = bondF τ a c W0 * polyF P' src dst W B τ
  rw [polyF_congr src dst W h τ]

theorem PP_congr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} {P P' : ι → ℝ[X]}
    (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} (h : ∀ i ∈ B, P i = P' i) :
    PP P src dst W B = PP P' src dst W B := by
  unfold PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact polyF_congr src dst W h τ

/-- A number that depends on the family through its values on `B` and grows with the polynomial
of one index grows with the whole family. -/
theorem mono_fam_of_update {ι : Type*} [DecidableEq ι] (F : (ι → ℝ[X]) → ℝ) (B : Finset ι)
    (hcongr : ∀ P P' : ι → ℝ[X], (∀ i ∈ B, P i = P' i) → F P = F P')
    (hmono : ∀ P : ι → ℝ[X], (∀ j ∈ B, SNN (P j)) → ∀ i ∈ B, ∀ Q₁ Q₂ : ℝ[X], SNN (Q₂ - Q₁) →
      F (Function.update P i Q₁) ≤ F (Function.update P i Q₂))
    {P P' : ι → ℝ[X]} (hP : ∀ i ∈ B, SNN (P i)) (hP' : ∀ i ∈ B, SNN (P' i))
    (h : ∀ i ∈ B, SNN (P' i - P i)) : F P ≤ F P' := by
  have key : ∀ S : Finset ι, S ⊆ B → F P ≤ F (fun i ↦ if i ∈ S then P' i else P i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have e : (fun i ↦ if i ∈ (∅ : Finset ι) then P' i else P i) = P := by
        funext i
        rw [ite_eq_right (Finset.notMem_empty i)]
      rw [e]
    | insert j S hj ih =>
      intro hS
      have hjB : j ∈ B := hS (Finset.mem_insert_self j S)
      have hS' : S ⊆ B := fun i hi ↦ hS (Finset.mem_insert_of_mem hi)
      have h1 := ih hS'
      have hH : ∀ i ∈ B, SNN ((fun i ↦ if i ∈ S then P' i else P i) i) := by
        intro i hi
        change SNN (if i ∈ S then P' i else P i)
        by_cases hiS : i ∈ S
        · rw [ite_eq_left hiS]
          exact hP' i hi
        · rw [ite_eq_right hiS]
          exact hP i hi
      have e1 : Function.update (fun i ↦ if i ∈ S then P' i else P i) j (P j) =
          fun i ↦ if i ∈ S then P' i else P i := by
        funext i
        by_cases hij : i = j
        · rw [hij, Function.update_self, ite_eq_right hj]
        · rw [Function.update_of_ne hij]
      have e2 : Function.update (fun i ↦ if i ∈ S then P' i else P i) j (P' j) =
          fun i ↦ if i ∈ insert j S then P' i else P i := by
        funext i
        by_cases hij : i = j
        · rw [hij, Function.update_self, ite_eq_left (Finset.mem_insert_self j S)]
        · rw [Function.update_of_ne hij]
          by_cases hiS : i ∈ S
          · rw [ite_eq_left hiS, ite_eq_left (Finset.mem_insert_of_mem hiS)]
          · rw [ite_eq_right hiS, ite_eq_right (fun h ↦ (Finset.mem_insert.mp h).elim hij hiS)]
      have hm := hmono (fun i ↦ if i ∈ S then P' i else P i) hH j hjB (P j) (P' j) (h j hjB)
      rw [e1, e2] at hm
      exact le_trans h1 hm
  have h2 := key B (Finset.Subset.refl B)
  have e : F (fun i ↦ if i ∈ B then P' i else P i) = F P' :=
    hcongr _ _ fun i hi ↦ by rw [ite_eq_left hi]
  rw [e] at h2
  exact h2

/-- **`TP` grows with the family, in the order of the cone.** -/
theorem TP_mono_fam {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    {P P' : ι → ℝ[X]} (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ i ∈ B, SNN (P i)) (hP' : ∀ i ∈ B, SNN (P' i)) (h : ∀ i ∈ B, SNN (P' i - P i))
    (a c : Site3D M) (W0 : SU2Group) :
    TP P src dst W B a c W0 ≤ TP P' src dst W B a c W0 := by
  classical
  exact mono_fam_of_update (fun R ↦ TP R src dst W B a c W0) B
    (fun _ _ hRR ↦ TP_congr src dst W hRR a c W0)
    (fun R hR _ hi _ _ hQ ↦ TP_update_mono R src dst W hR hi hQ a c W0) hP hP' h

/-- **`PP` grows with the family, in the order of the cone.** -/
theorem PP_mono_fam {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    {P P' : ι → ℝ[X]} (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ i ∈ B, SNN (P i)) (hP' : ∀ i ∈ B, SNN (P' i)) (h : ∀ i ∈ B, SNN (P' i - P i)) :
    PP P src dst W B ≤ PP P' src dst W B := by
  classical
  exact mono_fam_of_update (fun R ↦ PP R src dst W B) B
    (fun _ _ hRR ↦ PP_congr src dst W hRR)
    (fun R hR _ hi _ _ hQ ↦ PP_update_mono R src dst W hR hi hQ) hP hP' h

/-! ## Section 3. A bond along an index, and a bond from a site to itself -/

/-- `PP` with `X · Q` at an index is `TP` with `Q` there and the bond along the index. -/
theorem PP_update_X_mul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {g : ι}
    (hg : g ∈ B) (Q : ℝ[X]) :
    PP (Function.update P g (X * Q)) src dst W B =
      TP (Function.update P g Q) src dst W B (src g) (dst g) (W g) := by
  unfold PP TP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change polyF (Function.update P g (X * Q)) src dst W B τ =
    bondF τ (src g) (dst g) (W g) * polyF (Function.update P g Q) src dst W B τ
  rw [polyF_update_state P src dst W hg (X * Q), polyF_update_state P src dst W hg Q,
    eval_mul, eval_X]
  ring

/-- `TP` with the bond along an index `g` is `PP` with `X` times the polynomial of `g` at
`g`. -/
theorem TP_along_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {g : ι}
    (hg : g ∈ B) :
    TP H src dst W B (src g) (dst g) (W g) =
      PP (Function.update H g (X * H g)) src dst W B := by
  have h := PP_update_X_mul H src dst W hg (H g)
  rw [Function.update_eq_self] at h
  exact h.symm

theorem bondF_self_one {M : Fin 3 → ℕ} (τ : Site3D M → SU2Group) (a : Site3D M) :
    bondF τ a a 1 = 2 := by
  unfold bondF
  have e : τ a * 1 * (τ a)⁻¹ * (1 : SU2Group)⁻¹ = 1 := by group
  rw [e]
  unfold charPlaq ContUnitaryRep.char
  rw [su2FundRep.ρ_one, Matrix.trace_one]
  simp

/-- A bond from a site to itself with the member one is twice `PP`. -/
theorem TP_self_one {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a : Site3D M) :
    TP P src dst W B a a 1 = 2 * PP P src dst W B := by
  unfold TP PP
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a a 1 * polyF P src dst W B τ = 2 * polyF P src dst W B τ
  rw [bondF_self_one]

/-! ## Section 4. The parts of the factors of a set of indices -/

/-- For a set `S` of indices and constants `s i ≥ 0` with `P i − s i` in the cone, `TP` is at
most `TP` with the constants at the indices of `S`, plus the sum over `S` of `TP` with
`P i − s i` in the place of `P i`. -/
theorem TP_le_const_add_sum_parts {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (a c : Site3D M) (W0 : SU2Group) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∀ S : Finset ι, S ⊆ B → ∀ P : ι → ℝ[X], (∀ i ∈ B, SNN (P i)) →
      (∀ i ∈ S, SNN (P i - C (s i))) →
      TP P src dst W B a c W0 ≤
        TP (fun i ↦ if i ∈ S then C (s i) else P i) src dst W B a c W0 +
          ∑ i ∈ S, TP (Function.update P i (P i - C (s i))) src dst W B a c W0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ P _ _
    have e : (fun i ↦ if i ∈ (∅ : Finset ι) then C (s i) else P i) = P := by
      funext i
      rw [ite_eq_right (Finset.notMem_empty i)]
    rw [e, Finset.sum_empty, add_zero]
  | insert j S hj ih =>
    intro hS P hP hq
    have hjB : j ∈ B := hS (Finset.mem_insert_self j S)
    have hS' : S ⊆ B := fun i hi ↦ hS (Finset.mem_insert_of_mem hi)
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
    have h1 := ih hS' (Function.update P j (C (s j))) hP0 hq0
    have ehyb : (fun i ↦ if i ∈ S then C (s i) else (Function.update P j (C (s j))) i) =
        fun i ↦ if i ∈ insert j S then C (s i) else P i := by
      funext i
      by_cases hij : i = j
      · rw [hij, ite_eq_right hj, Function.update_self,
          ite_eq_left (Finset.mem_insert_self j S)]
      · rw [Function.update_of_ne hij]
        by_cases hiS : i ∈ S
        · rw [ite_eq_left hiS, ite_eq_left (Finset.mem_insert_of_mem hiS)]
        · rw [ite_eq_right hiS, ite_eq_right (fun h ↦ (Finset.mem_insert.mp h).elim hij hiS)]
    rw [ehyb] at h1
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

/-! ## Section 5. A link at a spin from one half, alone at a site -/

/-- The Haar mean of the character of a spin from one half, at a translate. -/
theorem integral_sP_translate (j : ℕ) (Z : SU2Group) :
    ∫ x, (sP (j + 1)).eval (χ (x * Z)) ∂μH = 0 := by
  have e : (fun x : SU2Group ↦ (sP (j + 1)).eval (χ (x * Z))) =
      fun x ↦ spinChar (j + 1) (x * Z) := by
    funext x
    exact eval_sP (j + 1) (x * Z)
  rw [e, integral_mul_right_eq_self (fun y : SU2Group ↦ spinChar (j + 1) y) Z]
  have h := integral_spinChar_mul_of_ne (m := j + 1) (n := 0) (Nat.succ_ne_zero j)
  have e3 : (fun g : SU2Group ↦ spinChar (j + 1) g * spinChar 0 g) =
      fun g ↦ spinChar (j + 1) g := by
    funext g
    rw [spinChar_zero, mul_one]
  rw [e3] at h
  exact h

/-- **A link at a spin from one half, alone at a site.** -/
theorem PP_eq_zero_of_alone {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {c : Site3D M} {g : ι} (hg : g ∈ atF src dst B c) (j : ℕ)
    (hPg : P g = sP (j + 1))
    (hc : ∀ i ∈ (atF src dst B c).erase g, ∃ k : ℝ, P i = C k) :
    PP P src dst W B = 0 := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦ polyF P src dst W B τ :=
    continuous_polyF P src dst W B
  have h0 : PP P src dst W B =
      ∫ τ, ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH ∂(siteHaar3D SU2Group M) :=
    integral_site c c0
  have hin : ∀ τ : Site3D M → SU2Group,
      ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH = 0 := by
    intro τ
    obtain ⟨Z, hZ⟩ : ∃ Z : ι → SU2Group, ∀ x : SU2Group,
        polyF P src dst W B (Function.update τ c x) =
          polyProd (atF src dst B c) Z P x *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i)) :=
      ⟨_, fun x ↦ polyF_update P src dst W hne c τ x⟩
    have e1 : ∀ x : SU2Group, polyProd (atF src dst B c) Z P x =
        (sP (j + 1)).eval (χ (x * Z g)) *
          ∏ i ∈ (atF src dst B c).erase g, (P i).eval 0 := by
      intro x
      have h := polyProd_update_mem hg Z P (P g) x
      rw [Function.update_eq_self] at h
      have ec : polyProd ((atF src dst B c).erase g) Z P x =
          ∏ i ∈ (atF src dst B c).erase g, (P i).eval 0 := by
        unfold polyProd
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        obtain ⟨k, hk⟩ := hc i hi
        rw [hk, eval_C, eval_C]
      rw [h, hPg, ec]
    have e2 : (fun x : SU2Group ↦ polyF P src dst W B (Function.update τ c x)) =
        fun x ↦ (sP (j + 1)).eval (χ (x * Z g)) *
          ((∏ i ∈ (atF src dst B c).erase g, (P i).eval 0) *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i))) := by
      funext x
      rw [hZ x, e1 x, mul_assoc]
    rw [e2, integral_mul_const, integral_sP_translate j (Z g), zero_mul]
  have e3 : (fun τ : Site3D M → SU2Group ↦
      ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH) = fun _ ↦ (0 : ℝ) := funext hin
  rw [h0, e3, integral_zero]

/-- A bond along an index at a spin from one, with the other indices at its far site
constant. -/
theorem TP_along_eq_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) (j : ℕ) (hHg : H g = sP (j + 2))
    (hc : ∀ i ∈ (atF src dst B (dst g)).erase g, ∃ k : ℝ, H i = C k) :
    TP H src dst W B (src g) (dst g) (W g) = 0 := by
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hXs : X * sP (j + 2) = sP (j + 3) + sP (j + 1) := X_mul_sP_succ (j + 1)
  have hc' : ∀ Q : ℝ[X], ∀ i ∈ (atF src dst B (dst g)).erase g,
      ∃ k : ℝ, (Function.update H g Q) i = C k := by
    intro Q i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact hc i hi
  have z1 : PP (Function.update H g (sP (j + 3))) src dst W B = 0 :=
    PP_eq_zero_of_alone _ src dst W hne hgat (j + 2) (Function.update_self g _ H) (hc' _)
  have z2 : PP (Function.update H g (sP (j + 1))) src dst W B = 0 :=
    PP_eq_zero_of_alone _ src dst W hne hgat j (Function.update_self g _ H) (hc' _)
  rw [TP_along_eq H src dst W hg, hHg, hXs, PP_update_add H src dst W hg, z1, z2, add_zero]

/-- A bond along an index that carries `X`, with the other indices at its far site constant:
the integral with `1` at the index. -/
theorem TP_along_X_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) (hHg : H g = X)
    (hc : ∀ i ∈ (atF src dst B (dst g)).erase g, ∃ k : ℝ, H i = C k) :
    TP H src dst W B (src g) (dst g) (W g) = PP (Function.update H g 1) src dst W B := by
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hXX : (X : ℝ[X]) * X = sP 2 + 1 := by
    have h : X * sP 1 = sP 2 + sP 0 := X_mul_sP_succ 0
    rw [sP_one, sP_zero] at h
    exact h
  have hc' : ∀ i ∈ (atF src dst B (dst g)).erase g,
      ∃ k : ℝ, (Function.update H g (sP 2)) i = C k := by
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact hc i hi
  have z1 : PP (Function.update H g (sP 2)) src dst W B = 0 :=
    PP_eq_zero_of_alone _ src dst W hne hgat 1 (Function.update_self g _ H) hc'
  rw [TP_along_eq H src dst W hg, hHg, hXX, PP_update_add H src dst W hg, z1, zero_add]

/-! ## Section 6. The start at the spin one -/

/-- **The start at the spin one.** -/
theorem spin_one_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hPg : P g = sP 2) (s σ : ι → ℝ) (Q : ι → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ (atF src dst B (dst g)).erase g, 0 ≤ σ i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hd : ∀ i ∈ (atF src dst B (dst g)).erase g, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    5 * PP P src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        stepTerm (Function.update P g X) src dst W B (src g) (dst g) (W g) σ Q i := by
  have hsd : src g ≠ dst g := hne g hg
  have hca : dst g ≠ src g := fun h ↦ hsd h.symm
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hP1 : ∀ i ∈ B, SNN ((Function.update P g X) i) := snn_update hP g SNN.X_mem
  have hNB : ∀ i ∈ (atF src dst B (dst g)).erase g, i ∈ B := fun i hi ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  have hXX : (X : ℝ[X]) * X = sP 2 + 1 := by
    have h : X * sP 1 = sP 2 + sP 0 := X_mul_sP_succ 0
    rw [sP_one, sP_zero] at h
    exact h
  have ΛA : PP (Function.update P g (sP 2)) src dst W B = PP P src dst W B := by
    rw [← hPg, Function.update_eq_self]
  -- the bond along `g` with `X` at `g`
  have hTP1 : TP (Function.update P g X) src dst W B (src g) (dst g) (W g) =
      PP P src dst W B + PP (Function.update P g 1) src dst W B := by
    rw [← PP_update_X_mul P src dst W hg X, hXX, PP_update_add P src dst W hg, ΛA]
  -- the rule at the far site of `g`
  have hopen := TP_open (Function.update P g X) src dst W hne hca (W g)
  have hI : TP (Function.update (Function.update P g X) g
      (X * derivative ((Function.update P g X) g))) src dst W B (src g) (dst g) (W g) =
      TP (Function.update P g X) src dst W B (src g) (dst g) (W g) := by
    rw [Function.update_self, derivative_X, mul_one, Function.update_idem]
  have hR : TP (Function.update (Function.update P g X) g
      (derivative ((Function.update P g X) g))) src dst W B (src g)
      (othF src dst (dst g) g) (W g * holF src W (dst g) g) =
      2 * PP (Function.update P g 1) src dst W B := by
    rw [Function.update_self, derivative_X, Function.update_idem, othF_far src dst hsd,
      holF_far src W hsd, mul_inv_cancel, TP_self_one]
  have hS1 : ∑ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g X) i
        (X * derivative ((Function.update P g X) i))) src dst W B (src g) (dst g) (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g X) i (X * derivative (P i))) src dst W B
          (src g) (dst g) (W g) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hS2 : ∑ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g X) i
        (derivative ((Function.update P g X) i))) src dst W B (src g)
        (othF src dst (dst g) i) (W g * holF src W (dst g) i) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g X) i (derivative (P i))) src dst W B (src g)
          (othF src dst (dst g) i) (W g * holF src W (dst g) i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat, hI, hR, hS1, hS2]
    at hopen
  -- the left sum from below
  have hL1 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g X) i (P i - C (s i))) src dst W B
          (src g) (dst g) (W g) +
        σ i * TP (Function.update (Function.update P g X) i 1) src dst W B (src g) (dst g)
          (W g) ≤
      TP (Function.update (Function.update P g X) i (X * derivative (P i))) src dst W B
        (src g) (dst g) (W g) := by
    intro i hi
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have h := TP_X_derivative_ge (Function.update P g X) src dst W hP1 (src g) (dst g) (W g)
      s σ (hNB i hi) (by
        rw [Function.update_of_ne hig]
        exact hρ i hi)
    rw [Function.update_of_ne hig] at h
    exact h
  have hA1 := Finset.sum_le_sum hL1
  rw [Finset.sum_add_distrib] at hA1
  have hparts := TP_le_const_add_sum_parts src dst W (src g) (dst g) (W g) s hs
    ((atF src dst B (dst g)).erase g) hNB (Function.update P g X) hP1
    (fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      exact hq i hi)
  have hparts2 : ∑ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g X) i
        ((Function.update P g X) i - C (s i))) src dst W B (src g) (dst g) (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g X) i (P i - C (s i))) src dst W B
          (src g) (dst g) (W g) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hparts2] at hparts
  -- the term with the constants: at most the integral with `1` at `g`
  have hHg : (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g X) i) g = X := by
    change (if g ∈ (atF src dst B (dst g)).erase g then C (s g)
      else (Function.update P g X) g) = X
    rw [ite_eq_right (Finset.notMem_erase g _), Function.update_self]
  have hHc : ∀ i ∈ (atF src dst B (dst g)).erase g, ∃ k : ℝ,
      (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
        else (Function.update P g X) i) i = C k := by
    intro i hi
    refine ⟨s i, ?_⟩
    change (if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g X) i) = C (s i)
    rw [ite_eq_left hi]
  have hconst := TP_along_X_eq (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
    else (Function.update P g X) i) src dst W hne hg hHg hHc
  have hle : PP (Function.update (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g X) i) g 1) src dst W B ≤
      PP (Function.update P g 1) src dst W B := by
    refine PP_mono_fam src dst W ?_ (snn_update hP g SNN.one_mem) ?_
    · intro i hi
      by_cases hig : i = g
      · rw [hig, Function.update_self]
        exact SNN.one_mem
      · rw [Function.update_of_ne hig]
        by_cases hiN : i ∈ (atF src dst B (dst g)).erase g
        · rw [ite_eq_left hiN]
          exact SNN.const_mem (hs i)
        · rw [ite_eq_right hiN, Function.update_of_ne hig]
          exact hP i hi
    · intro i hi
      by_cases hig : i = g
      · rw [hig, Function.update_self, Function.update_self, sub_self]
        exact SNN.zero
      · rw [Function.update_of_ne hig, Function.update_of_ne hig]
        by_cases hiN : i ∈ (atF src dst B (dst g)).erase g
        · rw [ite_eq_left hiN]
          exact hq i hiN
        · rw [ite_eq_right hiN, Function.update_of_ne hig, sub_self]
          exact SNN.zero
  -- the right sum from above
  have hB1 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      2 * TP (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
          (src g) (othF src dst (dst g) i) (W g * holF src W (dst g) i) ≤
        σ i * TP (Function.update (Function.update P g X) i 1) src dst W B (src g) (dst g)
            (W g) +
          stepTerm (Function.update P g X) src dst W B (src g) (dst g) (W g) σ Q i := by
    intro i hi
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have h := two_mul_TP_derivative_le (Function.update P g X) src dst W hne hP1 (src g)
      (dst g) (W g) σ Q (Finset.mem_of_mem_erase hi) (hσ i hi) (by
        rw [Function.update_of_ne hig]
        exact hd i hi)
    rw [Function.update_of_ne hig] at h
    exact h
  have hB2 := Finset.sum_le_sum hB1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hB2
  rw [hconst] at hparts
  rw [hTP1] at hopen hparts
  linarith

/-! ## Section 7. The start at a spin from three halves -/

/-- **The start at a spin from three halves.** -/
theorem spin_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) (k : ℕ)
    (hPg : P g = sP (k + 3)) (s σ : ι → ℝ) (Q : ι → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ (atF src dst B (dst g)).erase g, 0 ≤ σ i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hd : ∀ i ∈ (atF src dst B (dst g)).erase g, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    ((k : ℝ) + 6) * PP P src dst W B ≤
      (k : ℝ) * PP (Function.update P g (sP (k + 1))) src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g,
          stepTerm (Function.update P g (sP (k + 2))) src dst W B (src g) (dst g) (W g) σ Q
            i := by
  have hsd : src g ≠ dst g := hne g hg
  have hca : dst g ≠ src g := fun h ↦ hsd h.symm
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hP1 : ∀ i ∈ B, SNN ((Function.update P g (sP (k + 2))) i) :=
    snn_update hP g (SNN.sP_mem (k + 2))
  have hNB : ∀ i ∈ (atF src dst B (dst g)).erase g, i ∈ B := fun i hi ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  -- the polynomials
  have hXs : X * sP (k + 2) = sP (k + 3) + sP (k + 1) := X_mul_sP_succ (k + 1)
  have hXd2 : X * dS (k + 2) = C ((k : ℝ) + 2) * sP (k + 2) + (dS (k + 1) + dS (k + 1)) := by
    have h := X_mul_dS_succ (k + 1)
    have e : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [e, two_mul] at h
    exact h
  have hXd1 : X * dS (k + 1) = C ((k : ℝ) + 1) * sP (k + 1) + (dS k + dS k) := by
    have h := X_mul_dS_succ k
    rw [two_mul] at h
    exact h
  have hd2 : dS (k + 2) = C ((k : ℝ) + 2) * sP (k + 1) + dS k := dS_add_two k
  have ΛA : PP (Function.update P g (sP (k + 3))) src dst W B = PP P src dst W B := by
    rw [← hPg, Function.update_eq_self]
  -- the bond along `g` with the spin lowered by one half at `g`
  have hTP1 : TP (Function.update P g (sP (k + 2))) src dst W B (src g) (dst g) (W g) =
      PP P src dst W B + PP (Function.update P g (sP (k + 1))) src dst W B := by
    rw [← PP_update_X_mul P src dst W hg (sP (k + 2)), hXs, PP_update_add P src dst W hg, ΛA]
  have hTd1 : TP (Function.update P g (dS (k + 1))) src dst W B (src g) (dst g) (W g) =
      ((k : ℝ) + 1) * PP (Function.update P g (sP (k + 1))) src dst W B +
        2 * PP (Function.update P g (dS k)) src dst W B := by
    rw [← PP_update_X_mul P src dst W hg (dS (k + 1)), hXd1, PP_update_add P src dst W hg,
      PP_update_smul P src dst W hg, PP_update_add P src dst W hg]
    ring
  have hLg : TP (Function.update P g (X * dS (k + 2))) src dst W B (src g) (dst g) (W g) =
      ((k : ℝ) + 2) * TP (Function.update P g (sP (k + 2))) src dst W B (src g) (dst g)
          (W g) +
        2 * (((k : ℝ) + 1) * PP (Function.update P g (sP (k + 1))) src dst W B +
          2 * PP (Function.update P g (dS k)) src dst W B) := by
    rw [hXd2, TP_update_add P src dst W hg, TP_update_smul P src dst W hg,
      TP_update_add P src dst W hg, hTd1]
    ring
  have hRg : TP (Function.update P g (dS (k + 2))) src dst W B (src g) (src g) 1 =
      2 * (((k : ℝ) + 2) * PP (Function.update P g (sP (k + 1))) src dst W B +
        PP (Function.update P g (dS k)) src dst W B) := by
    rw [TP_self_one, hd2, PP_update_add P src dst W hg, PP_update_smul P src dst W hg]
  -- the rule at the far site of `g`
  have hopen := TP_open (Function.update P g (sP (k + 2))) src dst W hne hca (W g)
  have hI : TP (Function.update (Function.update P g (sP (k + 2))) g
      (X * derivative ((Function.update P g (sP (k + 2))) g))) src dst W B (src g) (dst g)
      (W g) = TP (Function.update P g (X * dS (k + 2))) src dst W B (src g) (dst g) (W g) := by
    rw [Function.update_self, derivative_sP, Function.update_idem]
  have hR : TP (Function.update (Function.update P g (sP (k + 2))) g
      (derivative ((Function.update P g (sP (k + 2))) g))) src dst W B (src g)
      (othF src dst (dst g) g) (W g * holF src W (dst g) g) =
      TP (Function.update P g (dS (k + 2))) src dst W B (src g) (src g) 1 := by
    rw [Function.update_self, derivative_sP, Function.update_idem, othF_far src dst hsd,
      holF_far src W hsd, mul_inv_cancel]
  have hS1 : ∑ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g (sP (k + 2))) i
        (X * derivative ((Function.update P g (sP (k + 2))) i))) src dst W B (src g) (dst g)
        (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g (sP (k + 2))) i (X * derivative (P i)))
          src dst W B (src g) (dst g) (W g) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hS2 : ∑ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g (sP (k + 2))) i
        (derivative ((Function.update P g (sP (k + 2))) i))) src dst W B (src g)
        (othF src dst (dst g) i) (W g * holF src W (dst g) i) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g (sP (k + 2))) i (derivative (P i)))
          src dst W B (src g) (othF src dst (dst g) i) (W g * holF src W (dst g) i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat, hI, hR, hS1, hS2,
    hLg, hRg] at hopen
  -- the left sum from below
  have hL1 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g (sP (k + 2))) i (P i - C (s i))) src dst W B
          (src g) (dst g) (W g) +
        σ i * TP (Function.update (Function.update P g (sP (k + 2))) i 1) src dst W B (src g)
          (dst g) (W g) ≤
      TP (Function.update (Function.update P g (sP (k + 2))) i (X * derivative (P i)))
        src dst W B (src g) (dst g) (W g) := by
    intro i hi
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have h := TP_X_derivative_ge (Function.update P g (sP (k + 2))) src dst W hP1 (src g)
      (dst g) (W g) s σ (hNB i hi) (by
        rw [Function.update_of_ne hig]
        exact hρ i hi)
    rw [Function.update_of_ne hig] at h
    exact h
  have hA1 := Finset.sum_le_sum hL1
  rw [Finset.sum_add_distrib] at hA1
  have hparts := TP_le_const_add_sum_parts src dst W (src g) (dst g) (W g) s hs
    ((atF src dst B (dst g)).erase g) hNB (Function.update P g (sP (k + 2))) hP1
    (fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      exact hq i hi)
  have hparts2 : ∑ i ∈ (atF src dst B (dst g)).erase g,
      TP (Function.update (Function.update P g (sP (k + 2))) i
        ((Function.update P g (sP (k + 2))) i - C (s i))) src dst W B (src g) (dst g) (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g (sP (k + 2))) i (P i - C (s i))) src dst W B
          (src g) (dst g) (W g) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hparts2] at hparts
  -- the term with the constants is zero
  have hHg : (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g (sP (k + 2))) i) g = sP (k + 2) := by
    change (if g ∈ (atF src dst B (dst g)).erase g then C (s g)
      else (Function.update P g (sP (k + 2))) g) = sP (k + 2)
    rw [ite_eq_right (Finset.notMem_erase g _), Function.update_self]
  have hHc : ∀ i ∈ (atF src dst B (dst g)).erase g, ∃ k' : ℝ,
      (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
        else (Function.update P g (sP (k + 2))) i) i = C k' := by
    intro i hi
    refine ⟨s i, ?_⟩
    change (if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g (sP (k + 2))) i) = C (s i)
    rw [ite_eq_left hi]
  have hzero := TP_along_eq_zero (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
    else (Function.update P g (sP (k + 2))) i) src dst W hne hg k hHg hHc
  -- the right sum from above
  have hB1 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      2 * TP (Function.update (Function.update P g (sP (k + 2))) i (derivative (P i)))
          src dst W B (src g) (othF src dst (dst g) i) (W g * holF src W (dst g) i) ≤
        σ i * TP (Function.update (Function.update P g (sP (k + 2))) i 1) src dst W B (src g)
            (dst g) (W g) +
          stepTerm (Function.update P g (sP (k + 2))) src dst W B (src g) (dst g) (W g) σ Q
            i := by
    intro i hi
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have h := two_mul_TP_derivative_le (Function.update P g (sP (k + 2))) src dst W hne hP1
      (src g) (dst g) (W g) σ Q (Finset.mem_of_mem_erase hi) (hσ i hi) (by
        rw [Function.update_of_ne hig]
        exact hd i hi)
    rw [Function.update_of_ne hig] at h
    exact h
  have hB2 := Finset.sum_le_sum hB1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hB2
  rw [hzero, zero_add] at hparts
  rw [hTP1] at hopen hparts
  nlinarith [hopen, hparts, hA1, hB2]

end

end Aperanton.StartOfTheLinesOfALink4D
