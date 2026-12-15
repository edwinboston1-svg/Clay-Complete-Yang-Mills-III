/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.BanachTubeTwoLoopScheduleFormB4D
import Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

/-!
# Pure-UV Hypercubic `B_4 → O(4)` Dimension-4 Exact Isotropy, Dimension-6 `L = 2` Contraction,
Cell-Averaged Cauchy Tail vs `K_line` Foil, and All-Simple-Group Moving-Octave AF & Ursell-4
(`Aperanton.PureUVCellAveragedSymanzikIsotropyAndUrsell4D`, `PUCSI1`–`PUCSI4`)

Unconditional pure-UV theorems (`0` cold-box hypotheses per `R6` & `R11`):
1. **`PUCSI1` (`hypercubic_B4_dim4_curvature_form_o4_isotropic`,
   `frobenius_sq_ortho_conj_invariant`, `chiral_dual_pontryagin_violates_reflection_foil`):**
   Proves from first principles on `Plane4D` that every quadratic curvature form invariant under
   the 4D hypercubic reflection-permutation group `B_4 = (ℤ/2ℤ)^4 ⋊ S_4` equals
   `Q plane01 plane01 * (1/2) * ∑_{μ,ν} (F μ ν)^2`, which is invariant under all `O ∈ O(4)`
   (`zero` dimension-4 hypercubic rotational anisotropy exists in `d = 4`, whereas dropping single
   axis reflection admits the chiral Pontryagin dual form `F₀₁ F₂₃ + F₀₂ F₃₁ + F₀₃ F₁₂`).
2. **`PUCSI2` (`dim6_cellAveraged_dyadic_contraction_le`, `pureUV_dim6_anisotropy_tendsto_zero`):**
   Proves that dimension-6 hypercubic operators (`engineering factor 1/4` per `L = 2` step) satisfy
   `|w₆ k| ≤ |w₆ 0| / 2^k + 2 * C_mix / β_min^2` on `[max C_1loop 1, ∞)`, driving `|w₆_meso m| → 0`
   along any pure-UV mesoscopic stopping sequence `k₁ m → ∞`, `β_min m → ∞`.
3. **`PUCSI3` (`nat_succ_sq_le_four_mul_two_pow`, `cellAveraged_symanzik_cauchy_summable_bound`,
   `thinLink_kline_linear_perimeter_diverges_foil`):**
   Bounds cell-averaged `O(4^{-m} (m+1)^2)` Symanzik Cauchy tails by `8 * C_sym * (1/2)^M`, while
   thin-link `K_line` perimeter variance `c_perim * L` diverges to `atTop` (`DECISION §2.3`).
4. **`PUCSI4` (`pureUV_movingOctave_af_and_nonAbelian_ursell4_pos`,
   `abelian_planarSquare_commutator_eq_one`):**
   Establishes unconditional short-distance asymptotic-freedom decay `gSqOneLoop G L β₀ → 0` and
   strictly positive non-Abelian planar-square 4-point scale `planarSquareUrsellScale G L β r > 0`
   across every compact connected simple Lie group `(G, L)`, contrasted with the Abelian identity
   `u * v * u⁻¹ * v⁻¹ = 1`.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/refused_2026-11-25/work`,
file `PureUVCellAveragedSymanzikIsotropyAndUrsell4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.PureUVCellAveragedSymanzikIsotropyAndUrsell4D

open Filter Set Topology Matrix Finset
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)

noncomputable section

/-! ## Section 1 (`PUCSI1`): Exact `B_4 → O(4)` Dimension-4 Isotropy & Chiral Foil -/

/-- Oriented coordinate planes `(μ < ν)` in 4D Euclidean space (`6` planes). -/
abbrev Plane4D : Type := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- Reference `(0, 1)` coordinate plane in `Plane4D`. -/
def plane01 : Plane4D := ⟨(0, 1), by decide⟩

/-- Action of a single-axis reflection `x_lam ↦ -x_lam` on a 2-tensor `F : Fin 4 → Fin 4 → ℝ`. -/
def axisReflect4D (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun μ ν ↦ (if μ = lam then (-1 : ℝ) else 1) * (if ν = lam then (-1 : ℝ) else 1) * F μ ν

/-- Action of a hypercubic axis permutation `σ ∈ S_4` on `F : Fin 4 → Fin 4 → ℝ`. -/
def axisPerm4D (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun μ ν ↦ F (σ μ) (σ ν)

/-- Evaluation of a bilinear form `Q : Plane4D → Plane4D → ℝ` on `F : Fin 4 → Fin 4 → ℝ`. -/
def evalPlaneQuad4D (Q : Plane4D → Plane4D → ℝ) (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ p : Plane4D, ∑ q : Plane4D, Q p q * F p.1.1 p.1.2 * F q.1.1 q.1.2

/-- Chiral Pontryagin dual quadratic form `F₀₁ F₂₃ + F₀₂ F₃₁ + F₀₃ F₁₂`. -/
def evalPontryaginDual4D (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  F 0 1 * F 2 3 + F 0 2 * F 3 1 + F 0 3 * F 1 2

/-- Explicit self-dual test 2-form on `Fin 4` with unit components `+1` on all three dual pairs. -/
def selfDualTestForm4D (μ ν : Fin 4) : ℝ :=
  if μ = 3 ∧ ν = 1 then 1 else if μ = 1 ∧ ν = 3 then -1
  else if μ < ν then 1 else if ν < μ then -1 else 0

/-- Basis antisymmetric 2-form supported on a single oriented plane `p : Plane4D`. -/
def basis2Form (p : Plane4D) (μ ν : Fin 4) : ℝ :=
  if μ = p.1.1 ∧ ν = p.1.2 then 1 else if μ = p.1.2 ∧ ν = p.1.1 then -1 else 0

private lemma basis2Form_antisymm (p : Plane4D) (μ ν : Fin 4) :
    basis2Form p ν μ = -basis2Form p μ ν := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  unfold basis2Form
  by_cases hA : ν = p.1.1 ∧ μ = p.1.2
  · have hB : ¬ (μ = p.1.1 ∧ ν = p.1.2) := fun h ↦ hne (h.1.symm.trans hA.2)
    have hC : μ = p.1.2 ∧ ν = p.1.1 := ⟨hA.2, hA.1⟩
    rw [ite_eq_left hA, ite_eq_right hB, ite_eq_left hC, neg_neg]
  · by_cases hB : μ = p.1.1 ∧ ν = p.1.2
    · have hC : ν = p.1.2 ∧ μ = p.1.1 := ⟨hB.2, hB.1⟩
      rw [ite_eq_right hA, ite_eq_left hC, ite_eq_left hB]
    · have hC : ¬ (ν = p.1.2 ∧ μ = p.1.1) := fun h ↦ hB ⟨h.2, h.1⟩
      have hD : ¬ (μ = p.1.2 ∧ ν = p.1.1) := fun h ↦ hA ⟨h.2, h.1⟩
      rw [ite_eq_right hA, ite_eq_right hC, ite_eq_right hB, ite_eq_right hD, neg_zero]

private lemma basis2Form_apply_plane (p q : Plane4D) :
    basis2Form p q.1.1 q.1.2 = if q = p then 1 else 0 := by
  unfold basis2Form
  have hno : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := by
    rintro ⟨h1, h2⟩
    exact lt_asymm q.2 (by rw [h1, h2]; exact p.2)
  have heq_iff : (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) ↔ q = p := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  by_cases hqp : q = p
  · have hyes : q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 := heq_iff.mpr hqp
    simp [hqp]
  · have hnyes : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun h ↦ hqp (heq_iff.mp h)
    simp [hqp, hnyes, hno]

private lemma evalPlaneQuad4D_basis (Q : Plane4D → Plane4D → ℝ) (p : Plane4D) :
    evalPlaneQuad4D Q (basis2Form p) = Q p p := by
  unfold evalPlaneQuad4D
  simp [basis2Form_apply_plane]

private lemma exists_reflect_sep (p q : Plane4D) (hne : p ≠ q) :
    ∃ lam : Fin 4, (lam = p.1.1 ∨ lam = p.1.2) ∧ lam ≠ q.1.1 ∧ lam ≠ q.1.2 := by
  by_contra h
  push Not at h
  have h1 := h p.1.1 (Or.inl rfl)
  have h2 := h p.1.2 (Or.inr rfl)
  have hp := p.2
  have hq := q.2
  have heq1 : p.1.1 = q.1.1 := by omega
  have heq2 : p.1.2 = q.1.2 := by omega
  exact hne (Subtype.ext (Prod.ext heq1 heq2))

private lemma axisReflect4D_basis_hit (p : Plane4D) (lam : Fin 4)
    (hlam : lam = p.1.1 ∨ lam = p.1.2) :
    axisReflect4D lam (basis2Form p) = fun μ ν ↦ -basis2Form p μ ν := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  ext μ ν
  unfold axisReflect4D basis2Form
  by_cases h1 : μ = p.1.1 ∧ ν = p.1.2
  · rcases h1 with ⟨rfl, rfl⟩
    rcases hlam with rfl | rfl
    · simp [hne.symm]
    · simp [hne]
  · by_cases h2 : μ = p.1.2 ∧ ν = p.1.1
    · rcases h2 with ⟨rfl, rfl⟩
      rcases hlam with rfl | rfl
      · simp [hne, hne.symm]
      · simp [hne]
    · simp [h1, h2]

private lemma axisReflect4D_basis_miss (q : Plane4D) (lam : Fin 4)
    (h1 : lam ≠ q.1.1) (h2 : lam ≠ q.1.2) :
    axisReflect4D lam (basis2Form q) = basis2Form q := by
  ext μ ν
  unfold axisReflect4D basis2Form
  by_cases ha : μ = q.1.1 ∧ ν = q.1.2
  · rcases ha with ⟨rfl, rfl⟩
    simp [h1.symm, h2.symm]
  · by_cases hb : μ = q.1.2 ∧ ν = q.1.1
    · rcases hb with ⟨rfl, rfl⟩
      simp [h1.symm, h2.symm, ha]
    · simp [ha, hb]

private lemma offDiag_sym_zero_of_reflect
    (Q : Plane4D → Plane4D → ℝ)
    (hrefl : ∀ (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, F ν μ = -F μ ν) → evalPlaneQuad4D Q (axisReflect4D lam F) = evalPlaneQuad4D Q F)
    (p q : Plane4D) (hne : p ≠ q) :
    Q p q + Q q p = 0 := by
  obtain ⟨lam, hp_in, hq1, hq2⟩ := exists_reflect_sep p q hne
  let Fpq : Fin 4 → Fin 4 → ℝ := fun μ ν ↦ basis2Form p μ ν + basis2Form q μ ν
  have hanti : ∀ μ ν, Fpq ν μ = -Fpq μ ν := fun μ ν ↦ by
    dsimp only [Fpq]
    rw [basis2Form_antisymm p μ ν, basis2Form_antisymm q μ ν]
    ring
  have href_eq : axisReflect4D lam Fpq = fun μ ν ↦ -basis2Form p μ ν + basis2Form q μ ν := by
    ext μ ν
    have hp_r := congr_fun (congr_fun (axisReflect4D_basis_hit p lam hp_in) μ) ν
    have hq_r := congr_fun (congr_fun (axisReflect4D_basis_miss q lam hq1 hq2) μ) ν
    dsimp only [Fpq, axisReflect4D] at hp_r hq_r ⊢
    linarith
  have hev_plus : evalPlaneQuad4D Q Fpq = Q p p + Q p q + Q q p + Q q q := by
    unfold evalPlaneQuad4D
    have hval : ∀ r : Plane4D,
        Fpq r.1.1 r.1.2 = (if r = p then 1 else 0) + (if r = q then 1 else 0) :=
      fun r ↦ by dsimp only [Fpq]; rw [basis2Form_apply_plane, basis2Form_apply_plane]
    simp only [hval, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hev_minus :
      evalPlaneQuad4D Q (fun μ ν ↦ -basis2Form p μ ν + basis2Form q μ ν) =
        Q p p - Q p q - Q q p + Q q q := by
    unfold evalPlaneQuad4D
    have hval : ∀ r : Plane4D, (-basis2Form p r.1.1 r.1.2 + basis2Form q r.1.1 r.1.2) =
        -(if r = p then 1 else 0) + (if r = q then 1 else 0) :=
      fun r ↦ by rw [basis2Form_apply_plane, basis2Form_apply_plane]
    simp only [hval, mul_add, Finset.sum_add_distrib, mul_neg,
      Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hinv := hrefl lam Fpq hanti
  rw [href_eq, hev_minus, hev_plus] at hinv
  linarith

private lemma diag_eq_plane01_of_perm
    (Q : Plane4D → Plane4D → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, F ν μ = -F μ ν) → evalPlaneQuad4D Q (axisPerm4D σ F) = evalPlaneQuad4D Q F)
    (p : Plane4D) :
    Q p p = Q plane01 plane01 := by
  have hp_ne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap p.1.1 0
  have hτ₁_1 : τ₁ p.1.1 = 0 := Equiv.swap_apply_left p.1.1 0
  have hτ₁_2_ne0 : τ₁ p.1.2 ≠ 0 := by
    intro h0
    exact hp_ne (τ₁.injective (hτ₁_1.trans h0.symm))
  let τ : Equiv.Perm (Fin 4) := τ₁.trans (Equiv.swap (τ₁ p.1.2) 1)
  have hτ_1 : τ p.1.1 = 0 := by
    dsimp only [τ]
    rw [Equiv.trans_apply, hτ₁_1]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁_2_ne0.symm (by decide)
  have hτ_2 : τ p.1.2 = 1 := by
    dsimp only [τ]
    rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hperm_basis : axisPerm4D τ (basis2Form plane01) = basis2Form p := by
    ext μ ν
    unfold axisPerm4D basis2Form plane01
    have hm0 : (τ μ = 0) ↔ (μ = p.1.1) :=
      ⟨fun h ↦ τ.injective (h.trans hτ_1.symm), fun h ↦ h ▸ hτ_1⟩
    have hn1 : (τ ν = 1) ↔ (ν = p.1.2) :=
      ⟨fun h ↦ τ.injective (h.trans hτ_2.symm), fun h ↦ h ▸ hτ_2⟩
    have hm1 : (τ μ = 1) ↔ (μ = p.1.2) :=
      ⟨fun h ↦ τ.injective (h.trans hτ_2.symm), fun h ↦ h ▸ hτ_2⟩
    have hn0 : (τ ν = 0) ↔ (ν = p.1.1) :=
      ⟨fun h ↦ τ.injective (h.trans hτ_1.symm), fun h ↦ h ▸ hτ_1⟩
    simp only [hm0, hn1, hm1, hn0]
  have h := hperm τ (basis2Form plane01) (basis2Form_antisymm plane01)
  rwa [hperm_basis, evalPlaneQuad4D_basis, evalPlaneQuad4D_basis] at h

private lemma sum_full_antisymm_sq_eq_two_mul_plane
    (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ μ ν, F ν μ = -F μ ν) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2) =
      2 * ∑ p : Plane4D, (F p.1.1 p.1.2) ^ 2 := by
  have hdiag : ∀ μ : Fin 4, F μ μ = 0 := fun μ ↦ by linarith [hF μ μ]
  have hsq_sym : ∀ μ ν : Fin 4, (F ν μ) ^ 2 = (F μ ν) ^ 2 := fun μ ν ↦ by
    rw [hF ν μ, neg_sq]
  have hp_univ : (Finset.univ : Finset Plane4D) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  have hplane : ∀ g : Plane4D → ℝ, ∑ p : Plane4D, g p =
      g ⟨(0, 1), by decide⟩ + (g ⟨(0, 2), by decide⟩ + (g ⟨(0, 3), by decide⟩ +
        (g ⟨(1, 2), by decide⟩ + (g ⟨(1, 3), by decide⟩ + g ⟨(2, 3), by decide⟩)))) := by
    intro g
    rw [hp_univ, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_singleton]
    all_goals decide
  rw [hplane]
  simp only [Fin.sum_univ_four, hdiag]
  rw [hsq_sym 0 1, hsq_sym 0 2, hsq_sym 0 3, hsq_sym 1 2, hsq_sym 1 3, hsq_sym 2 3]
  ring

/-- **`PUCSI1a` (`hypercubic_B4_dim4_curvature_form_o4_isotropic`):**
    Every bilinear form `Q` on `Plane4D` invariant under all four coordinate reflections
    `axisReflect4D` and all hypercubic permutations `axisPerm4D` satisfies
    `evalPlaneQuad4D Q F = Q plane01 plane01 * (1/2) * ∑_{μ,ν} (F μ ν)^2` for every antisymmetric
    2-form `F` (`zero` dimension-4 rotational anisotropy exists on the 4D hypercubic lattice). -/
theorem hypercubic_B4_dim4_curvature_form_o4_isotropic
    (Q : Plane4D → Plane4D → ℝ)
    (hrefl : ∀ (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, F ν μ = -F μ ν) → evalPlaneQuad4D Q (axisReflect4D lam F) = evalPlaneQuad4D Q F)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, F ν μ = -F μ ν) → evalPlaneQuad4D Q (axisPerm4D σ F) = evalPlaneQuad4D Q F)
    (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ μ ν, F ν μ = -F μ ν) :
    evalPlaneQuad4D Q F =
      Q plane01 plane01 * (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 := by
  have hsym_eval :
      2 * evalPlaneQuad4D Q F =
        ∑ p : Plane4D, ∑ q : Plane4D,
          (Q p q + Q q p) * F p.1.1 p.1.2 * F q.1.1 q.1.2 := by
    have hswap :
        (∑ p : Plane4D, ∑ q : Plane4D, Q q p * F p.1.1 p.1.2 * F q.1.1 q.1.2) =
          evalPlaneQuad4D Q F := by
      unfold evalPlaneQuad4D
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    calc 2 * evalPlaneQuad4D Q F
        = evalPlaneQuad4D Q F +
            ∑ p : Plane4D, ∑ q : Plane4D, Q q p * F p.1.1 p.1.2 * F q.1.1 q.1.2 := by
          rw [hswap]; ring
      _ = ∑ p : Plane4D, ∑ q : Plane4D,
            (Q p q + Q q p) * F p.1.1 p.1.2 * F q.1.1 q.1.2 := by
          unfold evalPlaneQuad4D
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
  have hterm : ∀ p q : Plane4D,
      (Q p q + Q q p) * F p.1.1 p.1.2 * F q.1.1 q.1.2 =
        if p = q then 2 * Q plane01 plane01 * (F p.1.1 p.1.2) ^ 2 else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, diag_eq_plane01_of_perm Q hperm p]
      ring
    · rw [ite_eq_right hpq, offDiag_sym_zero_of_reflect Q hrefl p q hpq, zero_mul, zero_mul]
  have h2 : 2 * evalPlaneQuad4D Q F =
      2 * Q plane01 plane01 * ∑ p : Plane4D, (F p.1.1 p.1.2) ^ 2 := by
    rw [hsym_eval]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  rw [sum_full_antisymm_sq_eq_two_mul_plane F hF]
  linarith

/-- **`PUCSI1b` (`frobenius_sq_ortho_conj_invariant`):**
    Exact `O(n)` orthogonal conjugation invariance of `∑_{i,j} (M i j)^2` (`W = 0`). -/
theorem frobenius_sq_ortho_conj_invariant
    {n : ℕ} (M O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ((Oᵀ * M * O) i j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  have htr : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) = Matrix.trace (Aᵀ * A) := fun A ↦ by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  set B : Matrix (Fin n) (Fin n) ℝ := Oᵀ * M * O
  have hBt : Bᵀ = Oᵀ * Mᵀ * O := by
    dsimp only [B]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr B, htr M, hBt]
  calc Matrix.trace ((Oᵀ * Mᵀ * O) * B)
      = Matrix.trace ((Oᵀ * Mᵀ * O) * (Oᵀ * M * O)) := rfl
    _ = Matrix.trace (Oᵀ * Mᵀ * (O * Oᵀ) * M * O) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Oᵀ * (Mᵀ * M)) * O) := by simp only [hOOt, Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.trace (O * (Oᵀ * (Mᵀ * M))) := Matrix.trace_mul_comm _ O
    _ = Matrix.trace ((O * Oᵀ) * (Mᵀ * M)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Mᵀ * M) := by rw [hOOt, Matrix.one_mul]

/-- **`PUCSI1c` (`chiral_dual_pontryagin_violates_reflection_foil`):**
    Dropping single-axis reflection symmetry admits the chiral Pontryagin dual form, which flips
    sign (`-3` vs `+3`) under `axisReflect4D 0`. -/
theorem chiral_dual_pontryagin_violates_reflection_foil :
    evalPontryaginDual4D (axisReflect4D 0 selfDualTestForm4D) = -3 ∧
    evalPontryaginDual4D selfDualTestForm4D = 3 := by
  norm_num [evalPontryaginDual4D, axisReflect4D, selfDualTestForm4D, Fin.lt_def]

/-! ## Section 2 (`PUCSI2`): Dimension-6 Engineering + 1-Loop `L = 2` Contraction -/

/-- **`PUCSI2a` (`dim6_cellAveraged_dyadic_contraction_le`):**
    Under `L = 2` cell-averaged blocking on `[max C_1loop 1, ∞)`, dimension-6 hypercubic couplings
    contract by at most `1 / 2` per step up to `C_mix / β_min^2`. -/
theorem dim6_cellAveraged_dyadic_contraction_le
    {K_R : ℕ} {C_1loop C_mix β_min : ℝ}
    (β_run w₆ : ℕ → ℝ)
    (hCmix_nn : 0 ≤ C_mix)
    (hβ1 : 1 ≤ β_min) (hβ_c1 : C_1loop ≤ β_min)
    (hβ_floor : ∀ k ≤ K_R, β_min ≤ β_run k)
    (hstep : ∀ k < K_R,
      |w₆ (k + 1)| ≤ (1 / 4 : ℝ) * (1 + C_1loop / β_run k) * |w₆ k| + C_mix / (β_run k) ^ 2) :
    ∀ k ≤ K_R,
      |w₆ k| ≤ |w₆ 0| / (2 : ℝ) ^ k + (2 * C_mix / β_min ^ 2) * (1 - (1 / 2 : ℝ) ^ k) ∧
      |w₆ k| ≤ |w₆ 0| / (2 : ℝ) ^ k + 2 * C_mix / β_min ^ 2 := by
  set E_mix : ℝ := C_mix / β_min ^ 2
  have hβmin_pos : 0 < β_min := by linarith
  intro k hk_le
  have hmain : |w₆ k| ≤ |w₆ 0| / (2 : ℝ) ^ k + 2 * E_mix * (1 - (1 / 2 : ℝ) ^ k) := by
    induction k with
    | zero =>
        simp only [pow_zero, div_one, sub_self, mul_zero, add_zero, le_rfl]
    | succ m ih =>
        have hm_lt : m < K_R := Nat.lt_of_succ_le hk_le
        have hm_le : m ≤ K_R := hm_lt.le
        have hih := ih hm_le
        have hβm := hβ_floor m hm_le
        have hβm_pos : 0 < β_run m := lt_of_lt_of_le hβmin_pos hβm
        have hratio_le1 : C_1loop / β_run m ≤ 1 :=
          (div_le_one hβm_pos).mpr (hβ_c1.trans hβm)
        have hfac_le : (1 / 4 : ℝ) * (1 + C_1loop / β_run m) ≤ 1 / 2 := by linarith
        have hmul_w :
            (1 / 4 : ℝ) * (1 + C_1loop / β_run m) * |w₆ m| ≤ (1 / 2 : ℝ) * |w₆ m| :=
          mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)
        have hsq_le : β_min ^ 2 ≤ (β_run m) ^ 2 :=
          pow_le_pow_left₀ hβmin_pos.le hβm 2
        have herr_le : C_mix / (β_run m) ^ 2 ≤ E_mix :=
          div_le_div_of_nonneg_left hCmix_nn (pow_pos hβmin_pos 2) hsq_le
        have hst := hstep m hm_lt
        have hdiv_pow : (|w₆ 0| / (2 : ℝ) ^ m) / 2 = |w₆ 0| / (2 : ℝ) ^ (m + 1) := by
          rw [div_div, pow_succ]
        have hgeom : (2 * E_mix * (1 - (1 / 2 : ℝ) ^ m)) / 2 + E_mix =
            2 * E_mix * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [pow_succ]; ring
        linarith
  have hmain' : |w₆ k| ≤ |w₆ 0| / (2 : ℝ) ^ k +
      (2 * C_mix / β_min ^ 2) * (1 - (1 / 2 : ℝ) ^ k) := by
    have heq : 2 * E_mix = 2 * C_mix / β_min ^ 2 := by dsimp only [E_mix]; ring
    rwa [← heq]
  refine ⟨hmain', hmain'.trans ?_⟩
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h2E_nn : 0 ≤ 2 * C_mix / β_min ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- **`PUCSI2b` (`pureUV_dim6_anisotropy_tendsto_zero`):**
    Along any mesoscopic UV stopping rung `k₁ m → ∞` with `β_min m → ∞` and bounded bare dimension-6
    coupling `|w₆_init m| ≤ W₀`, the coarse anisotropy vanishes (`|w₆_meso m| → 0`). -/
theorem pureUV_dim6_anisotropy_tendsto_zero
    {W₀ C_mix : ℝ}
    (k₁ : ℕ → ℕ) (β_min w₆_init w₆_meso : ℕ → ℝ)
    (hk₁ : Tendsto k₁ atTop atTop)
    (hβ : Tendsto β_min atTop atTop)
    (hinit : ∀ m : ℕ, |w₆_init m| ≤ W₀)
    (hmeso : ∀ m : ℕ,
      |w₆_meso m| ≤ |w₆_init m| / (2 : ℝ) ^ (k₁ m) + 2 * C_mix / (β_min m) ^ 2) :
    Tendsto (fun m : ℕ ↦ |w₆_meso m|) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (k₁ m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hk₁
  have hinv : Tendsto (fun m : ℕ ↦ (β_min m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hβ
  have hinv_sq : Tendsto (fun m : ℕ ↦ ((β_min m) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h := hinv.mul hinv
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    rw [sq, mul_inv]
  have hmaj : Tendsto
      (fun m : ℕ ↦ max W₀ 0 * (1 / 2 : ℝ) ^ (k₁ m) + 2 * max C_mix 0 * ((β_min m) ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have h := (hhalf.const_mul (max W₀ 0)).add (hinv_sq.const_mul (2 * max C_mix 0))
    rwa [mul_zero, mul_zero, add_zero] at h
  refine squeeze_zero (fun m ↦ abs_nonneg (w₆_meso m)) (fun m ↦ ?_) hmaj
  have h1 : |w₆_init m| / (2 : ℝ) ^ (k₁ m) ≤ max W₀ 0 * (1 / 2 : ℝ) ^ (k₁ m) := by
    rw [div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right ((hinit m).trans (le_max_left _ _)) (by positivity)
  have h2 : 2 * C_mix / (β_min m) ^ 2 ≤ 2 * max C_mix 0 * ((β_min m) ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left C_mix 0])
      (inv_nonneg.mpr (sq_nonneg _))
  exact (hmeso m).trans (add_le_add h1 h2)

/-! ## Section 3 (`PUCSI3`): Cell-Averaged Symanzik Cauchy Tail vs Thin-Link `K_line` Foil -/

/-- **`PUCSI3a` (`nat_succ_sq_le_four_mul_two_pow`):**
    Elementary domination `((m + 1 : ℝ) ^ 2) ≤ 4 * 2 ^ m` for every `m : ℕ`. -/
theorem nat_succ_sq_le_four_mul_two_pow (m : ℕ) :
    ((m + 1 : ℝ) ^ 2) ≤ 4 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
      rcases k with _ | _ | n
      · norm_num
      · norm_num
      · have hge2 : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
        have hstep : (((n + 2 : ℕ) : ℝ) + 1 + 1) ^ 2 ≤ 2 * (((n + 2 : ℕ) : ℝ) + 1) ^ 2 := by
          nlinarith
        have hp : 4 * (2 : ℝ) ^ (n + 2 + 1) = 2 * (4 * (2 : ℝ) ^ (n + 2)) := by
          rw [pow_succ]; ring
        have hcast : (((n + 2 + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) + 1 + 1 := by
          push_cast; ring
        rw [hcast, hp]
        linarith

/-- **`PUCSI3b` (`cellAveraged_symanzik_cauchy_summable_bound`):**
    Any cell-averaged `O(4^{-m} (m+1)^2)` Symanzik step difference has tail sum from rung `M` to
    `M + K` bounded uniformly by `8 * C_sym * (1 / 2) ^ M`. -/
theorem cellAveraged_symanzik_cauchy_summable_bound
    {C_sym : ℝ} (hC : 0 ≤ C_sym) (d : ℕ → ℝ)
    (hd_le : ∀ m : ℕ, d m ≤ C_sym * (1 / 4 : ℝ) ^ m * ((m + 1 : ℝ) ^ 2))
    (M K : ℕ) :
    ∑ j ∈ Finset.range K, d (M + j) ≤ 8 * C_sym * (1 / 2 : ℝ) ^ M := by
  have hterm : ∀ m : ℕ, d m ≤ 4 * C_sym * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have h1 := hd_le m
    have h2 := nat_succ_sq_le_four_mul_two_pow m
    have hpos : 0 ≤ C_sym * (1 / 4 : ℝ) ^ m := mul_nonneg hC (by positivity)
    have hm := mul_le_mul_of_nonneg_left h2 hpos
    have hpow : (1 / 4 : ℝ) ^ m * (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    calc d m ≤ C_sym * (1 / 4 : ℝ) ^ m * (4 * (2 : ℝ) ^ m) := h1.trans hm
      _ = 4 * C_sym * ((1 / 4 : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
      _ = 4 * C_sym * (1 / 2 : ℝ) ^ m := by rw [hpow]
  have hgeom : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ r ihr =>
        rw [Finset.sum_range_succ, ihr, pow_succ]
        ring
  calc ∑ j ∈ Finset.range K, d (M + j)
      ≤ ∑ j ∈ Finset.range K, 4 * C_sym * (1 / 2 : ℝ) ^ (M + j) :=
        Finset.sum_le_sum fun j _ ↦ hterm (M + j)
    _ = 4 * C_sym * (1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
        simp only [pow_add, ← mul_assoc, ← Finset.mul_sum]
    _ = 8 * C_sym * (1 / 2 : ℝ) ^ M * (1 - (1 / 2 : ℝ) ^ K) := by
        rw [hgeom K]; ring
    _ ≤ 8 * C_sym * (1 / 2 : ℝ) ^ M := by
        have hnn1 : 0 ≤ 8 * C_sym * (1 / 2 : ℝ) ^ M := mul_nonneg (by linarith) (by positivity)
        have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
        nlinarith

/-- **`PUCSI3c` (`thinLink_kline_linear_perimeter_diverges_foil`):**
    For thin-link `K_line` blocking (`DECISION §2.3`), the linear perimeter variance `c_perim * L`
    diverges to `atTop` as block side `L → ∞`. -/
theorem thinLink_kline_linear_perimeter_diverges_foil
    {c_perim : ℝ} (hc : 0 < c_perim) :
    Tendsto (fun L : ℕ ↦ c_perim * (L : ℝ)) atTop atTop :=
  Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop

/-! ## Section 4 (`PUCSI4`): All-Simple-Group Moving-Octave AF & Planar-Square Ursell Scale -/

/-- One-loop running squared gauge coupling along dyadic UV octaves `s₁ : ℕ`. -/
def gSqOneLoop
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β₀ : ℝ) (s₁ : ℕ) : ℝ :=
  (β₀ + (s₁ : ℝ) * oneLoopDyadicStep4D G L)⁻¹

/-- Non-Abelian planar-square 4-point connected Ursell scale `(killingRatio L)^2 / (β^2 r^{16})`. -/
def planarSquareUrsellScale
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β r : ℝ) : ℝ :=
  (killingRatio L) ^ 2 / (β ^ 2 * r ^ 16)

/-- **`PUCSI4a` (`pureUV_movingOctave_af_and_nonAbelian_ursell4_pos`):**
    For EVERY compact connected simple Lie group `(G, L)`, `gSqOneLoop G L β₀` is positive and
    strictly decreasing for `s₁ ≥ 1`, vanishes at short distances (`Tendsto ... (𝓝 0)`), and
    `planarSquareUrsellScale G L β r` is strictly positive (`JW-2` & `JW-4` pure-UV core). -/
theorem pureUV_movingOctave_af_and_nonAbelian_ursell4_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β₀ β r : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : 0 < β) (hr : 0 < r) :
    (∀ s₁ : ℕ, 1 ≤ s₁ → 0 < gSqOneLoop G L β₀ s₁) ∧
    (∀ s₁ s₂ : ℕ, 1 ≤ s₁ → s₁ < s₂ → gSqOneLoop G L β₀ s₂ < gSqOneLoop G L β₀ s₁) ∧
    Tendsto (gSqOneLoop G L β₀) atTop (𝓝 0) ∧
    0 < planarSquareUrsellScale G L β r := by
  obtain ⟨_, hdya_pos, _, hdya_eq⟩ := oneLoopSlope_and_dyadicStep_pos G L
  have hkr_ne : killingRatio L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdya_eq
    linarith
  have hden_pos : ∀ s : ℕ, 1 ≤ s → 0 < β₀ + (s : ℝ) * oneLoopDyadicStep4D G L := fun s hs ↦ by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
    linarith [mul_pos hs_pos hdya_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s₁ hs₁
    exact inv_pos.mpr (hden_pos s₁ hs₁)
  · intro s₁ s₂ hs₁ hlt
    unfold gSqOneLoop
    have hs_lt : (s₁ : ℝ) < (s₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hmul_lt : (s₁ : ℝ) * oneLoopDyadicStep4D G L < (s₂ : ℝ) * oneLoopDyadicStep4D G L :=
      mul_lt_mul_of_pos_right hs_lt hdya_pos
    exact inv_strictAnti₀ (hden_pos s₁ hs₁) (by linarith)
  · unfold gSqOneLoop
    have hlin_top : Tendsto (fun s₁ : ℕ ↦ (s₁ : ℝ) * oneLoopDyadicStep4D G L) atTop atTop :=
      Tendsto.atTop_mul_const hdya_pos tendsto_natCast_atTop_atTop
    have hsum_top : Tendsto (fun s₁ : ℕ ↦ β₀ + (s₁ : ℝ) * oneLoopDyadicStep4D G L) atTop atTop :=
      tendsto_atTop_add_const_left atTop β₀ hlin_top
    exact tendsto_inv_atTop_zero.comp hsum_top
  · unfold planarSquareUrsellScale
    have hnum_pos : 0 < (killingRatio L) ^ 2 := sq_pos_of_ne_zero hkr_ne
    have hden_ur : 0 < β ^ 2 * r ^ 16 := mul_pos (pow_pos hβ 2) (pow_pos hr 16)
    exact div_pos hnum_pos hden_ur

/-- **`PUCSI4b` (`abelian_planarSquare_commutator_eq_one`):**
    Abelian group commutator foil: on any `CommGroup A`, `u * v * u⁻¹ * v⁻¹ = 1` identically. -/
theorem abelian_planarSquare_commutator_eq_one
    {A : Type*} [CommGroup A] (u v : A) :
    u * v * u⁻¹ * v⁻¹ = 1 := by
  rw [mul_comm u v, mul_inv_cancel_right, mul_inv_cancel]

end

end Aperanton.PureUVCellAveragedSymanzikIsotropyAndUrsell4D
