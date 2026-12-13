/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

/-!
# Exact 4D `C_4 × D_4` vs `B_4` Dimension-4 Field-Strength Weyl Classification, `1 - (7 / 11)`
Anomalous-Dimension Contraction, and Fine-Volume-Free Source-Carrying RG Scaling
(`Aperanton.UVSourceCarryingRGAndWeylO4Weld4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 21,
rows `USCW1`–`USCW4` (staked strictly prior to placing this file in `LEAN/`, commit `db0299c14a`).

`W = 0` on classical `O(4)` / hyperoctahedral (`B_4`) 2-form representation theory, discrete
Grönwall / harmonic-series anomalous-dimension products, and multiscale dyadic scaling. Zero
`sorry`, zero custom `axiom`, zero `native_decide`.

## What this file holds

* **`USCW1` (`actOrthogMat4D`, `isoCurvQuad4D`, `weylSplitQuad4D`, `weylSkewQuad4D`,
  `isoCurvQuad4D_o4_invariant`, `rot01_preserves_weyl_vs_perm_kills_weyl`):**
  Proves for all `4 × 4` matrices `F : Matrix (Fin 4) (Fin 4) ℝ` and all `Q ∈ O(4)` that
  `actOrthogMat4D Q F := Q.1 * F * Q.1ᵀ` preserves antisymmetry (`Fᵀ = -F`) and leaves
  `isoCurvQuad4D F := (1 / 2) * ∑ μ, ∑ ν, (F μ ν) ^ 2` strictly invariant (`O(4)`-isotropic).
  On antisymmetric 2-forms, proves that every `(0, 1)`-plane rotation `rot01Orthogonal c s hcs`
  preserves BOTH traceless dimension-4 Weyl invariants `weylSplitQuad4D` and `weylSkewQuad4D`
  (`C_4 × D_4` obstacle), whereas the four `SignedPerm4.ofPerm` matchings `1`, `swap 1 2`,
  `swap 1 3`, and `swap 0 2 * swap 1 3` annihilate both (`weylSkewQuad4D(F^{σ_du}) =
  -weylSkewQuad4D(F)` and `∑_{j=0}^2 weylSplitQuad4D(F^{σ_j}) = 0`), forcing every
  `SignedPerm4.ofPerm`-invariant combination `c_iso * isoCurvQuad4D + c_sp * weylSplitQuad4D +
  c_sk * weylSkewQuad4D` to satisfy `c_sp = 0` and `c_sk = 0` (`Proposition E2-UV-RED`).
* **`USCW2` (`weylStepFactor`, `weyl_anomalous_dim_contraction_le_rpow`,
  `weyl_seven_elevenths_contraction_tendsto_zero`):**
  Proves for every anomalous-dimension ratio `0 < α`, shift `1 ≤ s_shift`, and initial octave `s₀`
  with `α ≤ s₀ + s_shift` that for all `s₀ ≤ m`,
  `0 ≤ ∏ s ∈ Finset.Ico s₀ m, weylStepFactor α s_shift s ≤
    (((s₀ + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ)) ^ α`,
  and specializes at the 1-loop 4D Yang–Mills Weyl ratio `α = 7 / 11` (`Lemma SIGMA-CHI`) to prove
  `∏ s ∈ Finset.range m, (1 - (7 / 11) / (s + 1)) ≤ (1 / (m + 1)) ^ (7 / 11) → 0` as `m → ∞`.
* **`USCW3` (`dyadic_curvSq_step_cancels_canonicalCubeScale`,
  `goodEvent_subexp_moment_and_radius_suppression`):**
  Proves that across `r = m - s` dyadic steps (`s ≤ m`), `((1 / 16 : ℝ) ^ (m - s))` multiplied by
  `canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m` equals
  `c_R⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4` identically (zero `m` or `16^m` fine-volume
  factor), and proves the good-event `L^k` moment split together with exponential decay
  `(16 : ℝ) ^ (k * m) * exp(-κ * R_cut * m) → 0` whenever `4 * k * Real.log 2 < κ * R_cut`.
* **`USCW4` (`rot01_alone_admits_weyl_and_fixed_threshold_16m_diverges_foils`):**
  Two-sided falsifiers certifying:
  1. On `F₀ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]`, `weylSplitQuad4D F₀ = 1 ≠ 0`
     and `weylSkewQuad4D F₀ = 1 ≠ 0` are preserved by `rot01Orthogonal (3 / 5) (4 / 5) _`, so
     single-plane rotation invariance without `SignedPerm4` cannot kill dim-4 Weyl anisotropy;
  2. Whenever `0 < κ < 4 * Real.log 2` (`SU(2)` fixed-threshold global union regime),
     `(16 : ℝ) ^ m * exp(-κ * m) → +∞` as `m → ∞`, whereas for `4 * Real.log 2 < κ * R_cut`,
     `(16 : ℝ) ^ m * exp(-κ * R_cut * m) → 0`.

## What this file does not prove

* `USCW1` and `USCW2` prove continuum/algebraic 2-form representation classification and discrete
  1-loop anomalous-dimension product decay; they do not by themselves compute the curved lattice
  2-loop effective action remainder on `linkHaar4D`.
* `USCW3` proves exact `(1 / 16)^{m - s}` scale cancellation and good-event moment assembly given a
  small-field moment bound and large-field probability bound; those curved multiscale bounds are
  explicit hypotheses.
* `(UNB)`, unconditional `hoffB`, unconditional `hrot`, unconditional `hv_floor`, unconditional
  `hUrsell4_lb`, and the four-dimensional continuum Yang-Mills mass gap are not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.LatticeGroup4D
open SignedPerm4

noncomputable section

/-!
## Section 1 (`USCW1`): `O(4)` Invariance vs `C_4 × D_4` Weyl Preservation vs `SignedPerm4`
Elimination at Dimension 4 (`Proposition E2-UV-RED`)
-/

section Dim4WeylClassification

/-- Tensorial `O(4)` action `Q · F := Q * F * Qᵀ` on `4 × 4` real 2-forms. -/
def actOrthogMat4D (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Q.1 * F * Q.1ᵀ

/-- Isotropic dimension-4 quadratic curvature invariant `(1 / 2) * ∑_{μ, ν} (F μ ν)^2`
    (`= ∑_{μ < ν} (F μ ν)^2` when `Fᵀ = -F`). -/
def isoCurvQuad4D (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2

/-- First traceless Weyl-anisotropic dimension-4 quadratic invariant separating `{01, 23}` from the
    four mixed planes `{02, 03, 12, 13}`. -/
def weylSplitQuad4D (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (F 0 1) ^ 2 + (F 2 3) ^ 2 -
    (1 / 2 : ℝ) * ((F 0 2) ^ 2 + (F 0 3) ^ 2 + (F 1 2) ^ 2 + (F 1 3) ^ 2)

/-- Second traceless Weyl-anisotropic dimension-4 quadratic invariant `(F 0 1)^2 - (F 2 3)^2`. -/
def weylSkewQuad4D (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (F 0 1) ^ 2 - (F 2 3) ^ 2

/-- **USCW1a (`isoCurvQuad4D_o4_invariant`):**
    For every `Q : Matrix.orthogonalGroup (Fin 4) ℝ` and `F : Matrix (Fin 4) (Fin 4) ℝ`:
    1. `Fᵀ = -F → (actOrthogMat4D Q F)ᵀ = -actOrthogMat4D Q F`;
    2. `isoCurvQuad4D (actOrthogMat4D Q F) = isoCurvQuad4D F`. -/
theorem isoCurvQuad4D_o4_invariant (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fᵀ = -F → (actOrthogMat4D Q F)ᵀ = -actOrthogMat4D Q F) ∧
    isoCurvQuad4D (actOrthogMat4D Q F) = isoCurvQuad4D F := by
  have hQ_ortho : Q.1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := Q.2
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ_ortho
  refine ⟨fun hskew ↦ ?_, ?_⟩
  · unfold actOrthogMat4D
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hskew]
    simp [Matrix.mul_assoc]
  · have htr_eq : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν) ^ 2) = Matrix.trace (Mᵀ * M) := by
      intro M
      unfold Matrix.trace Matrix.diag
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun μ _ ↦ sq (M μ ν)
    unfold isoCurvQuad4D actOrthogMat4D
    rw [htr_eq, htr_eq]
    congr 1
    have hmul : (Q.1 * F * Q.1ᵀ)ᵀ * (Q.1 * F * Q.1ᵀ) = Q.1 * (Fᵀ * F) * Q.1ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Q.1 * (Fᵀ * Q.1ᵀ) * (Q.1 * F * Q.1ᵀ)
          = Q.1 * Fᵀ * (Q.1ᵀ * Q.1) * F * Q.1ᵀ := by simp only [Matrix.mul_assoc]
        _ = Q.1 * (Fᵀ * F) * Q.1ᵀ := by
            rw [hQ_ortho, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm (Q.1 * (Fᵀ * F)) Q.1ᵀ, ← Matrix.mul_assoc,
      hQ_ortho, Matrix.one_mul]

private lemma perm_toOrthogonal_entry (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)).1 i j =
      if j = σ i then 1 else 0 := by
  change SignedPerm4.toMatrix (SignedPerm4.ofPerm σ) i j = _
  unfold SignedPerm4.toMatrix SignedPerm4.ofPerm
  simp only [Matrix.of_apply, Bool.false_eq_true, ↓reduceIte]
  by_cases h : σ i = j
  · subst h; simp
  · have hj : j ≠ σ i := Ne.symm h
    simp [h, hj]

private lemma actOrthogMat4D_ofPerm_apply (σ : Equiv.Perm (Fin 4))
    (F : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    actOrthogMat4D (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) F μ ν =
      F (σ μ) (σ ν) := by
  unfold actOrthogMat4D
  simp only [Matrix.mul_apply, Matrix.transpose_apply, perm_toOrthogonal_entry]
  simp

/-- **USCW1b (`rot01_preserves_weyl_vs_perm_kills_weyl`, `Proposition E2-UV-RED`):**
    Exact 4D contrast between `(0, 1)`-plane rotations `rot01Orthogonal c s hcs` and `SignedPerm4`
    axis permutations on antisymmetric 2-forms (`Fᵀ = -F`):
    1. Every `rot01Orthogonal c s hcs` (`c^2 + s^2 = 1`) preserves BOTH `weylSplitQuad4D` and
       `weylSkewQuad4D` identically;
    2. Under `SignedPerm4.ofPerm`:
       - `σ_du := Equiv.swap 0 2 * Equiv.swap 1 3` negates `weylSkewQuad4D`;
       - summing over `1`, `Equiv.swap 1 2`, `Equiv.swap 1 3` annihilates `weylSplitQuad4D`;
    3. Any linear combination `Φ F = c_iso * isoCurvQuad4D F + c_sp * weylSplitQuad4D F +
       c_sk * weylSkewQuad4D F` invariant under `SignedPerm4.ofPerm` on antisymmetric `F` satisfies
       `c_sp = 0` and `c_sk = 0` (forcing pure `O(4)`-isotropic `c_iso * isoCurvQuad4D`)! -/
theorem rot01_preserves_weyl_vs_perm_kills_weyl :
    (∀ {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {F : Matrix (Fin 4) (Fin 4) ℝ},
      Fᵀ = -F →
      weylSplitQuad4D (actOrthogMat4D (rot01Orthogonal c s hcs) F) = weylSplitQuad4D F ∧
      weylSkewQuad4D (actOrthogMat4D (rot01Orthogonal c s hcs) F) = weylSkewQuad4D F) ∧
    (∀ {F : Matrix (Fin 4) (Fin 4) ℝ}, Fᵀ = -F →
      let σ_du : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
      let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
      let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
      weylSkewQuad4D (actOrthogMat4D (toOrthogonal (ofPerm σ_du)) F) = -weylSkewQuad4D F ∧
      weylSplitQuad4D F +
        weylSplitQuad4D (actOrthogMat4D (toOrthogonal (ofPerm σ₁)) F) +
        weylSplitQuad4D (actOrthogMat4D (toOrthogonal (ofPerm σ₂)) F) = 0) ∧
    (∀ (c_iso c_sp c_sk : ℝ),
      (∀ (σ : Equiv.Perm (Fin 4)) (F : Matrix (Fin 4) (Fin 4) ℝ), Fᵀ = -F →
        let F' := actOrthogMat4D (toOrthogonal (ofPerm σ)) F
        c_iso * isoCurvQuad4D F' + c_sp * weylSplitQuad4D F' + c_sk * weylSkewQuad4D F' =
          c_iso * isoCurvQuad4D F + c_sp * weylSplitQuad4D F + c_sk * weylSkewQuad4D F) →
      c_sp = 0 ∧ c_sk = 0) := by
  have hskew_entry : ∀ {F : Matrix (Fin 4) (Fin 4) ℝ}, Fᵀ = -F →
      ∀ i j : Fin 4, F j i = -F i j := fun hF i j ↦ by
    have h := congrFun (congrFun hF i) j
    simpa [Matrix.transpose_apply] using h
  refine ⟨?_, ?_, ?_⟩
  · intro c s hcs F hF
    have h00 : F 0 0 = 0 := by linarith [hskew_entry hF 0 0]
    have h11 : F 1 1 = 0 := by linarith [hskew_entry hF 1 1]
    have h10 : F 1 0 = -F 0 1 := hskew_entry hF 0 1
    set F' := actOrthogMat4D (rot01Orthogonal c s hcs) F
    have e01 : F' 0 1 = (c ^ 2 + s ^ 2) * F 0 1 := by
      dsimp [F']; unfold actOrthogMat4D rot01Orthogonal rot01Matrix
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, h00, h11, h10]
      ring
    have e23 : F' 2 3 = F 2 3 := by
      dsimp [F']; unfold actOrthogMat4D rot01Orthogonal rot01Matrix
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    have e02 : F' 0 2 = c * F 0 2 - s * F 1 2 := by
      dsimp [F']; unfold actOrthogMat4D rot01Orthogonal rot01Matrix
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      ring
    have e12 : F' 1 2 = s * F 0 2 + c * F 1 2 := by
      dsimp [F']; unfold actOrthogMat4D rot01Orthogonal rot01Matrix
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    have e03 : F' 0 3 = c * F 0 3 - s * F 1 3 := by
      dsimp [F']; unfold actOrthogMat4D rot01Orthogonal rot01Matrix
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      ring
    have e13 : F' 1 3 = s * F 0 3 + c * F 1 3 := by
      dsimp [F']; unfold actOrthogMat4D rot01Orthogonal rot01Matrix
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    rw [hcs, one_mul] at e01
    refine ⟨?_, ?_⟩
    · unfold weylSplitQuad4D
      rw [e01, e23, e02, e12, e03, e13]
      have h2_sum : (c * F 0 2 - s * F 1 2) ^ 2 + (s * F 0 2 + c * F 1 2) ^ 2 =
          (c ^ 2 + s ^ 2) * ((F 0 2) ^ 2 + (F 1 2) ^ 2) := by ring
      have h3_sum : (c * F 0 3 - s * F 1 3) ^ 2 + (s * F 0 3 + c * F 1 3) ^ 2 =
          (c ^ 2 + s ^ 2) * ((F 0 3) ^ 2 + (F 1 3) ^ 2) := by ring
      rw [hcs, one_mul] at h2_sum h3_sum
      linarith
    · unfold weylSkewQuad4D
      rw [e01, e23]
  · intro F hF σ_du σ₁ σ₂
    have h21 : (F 2 1) ^ 2 = (F 1 2) ^ 2 := by rw [hskew_entry hF 1 2]; ring
    have h31 : (F 3 1) ^ 2 = (F 1 3) ^ 2 := by rw [hskew_entry hF 1 3]; ring
    have h32 : (F 3 2) ^ 2 = (F 2 3) ^ 2 := by rw [hskew_entry hF 2 3]; ring
    refine ⟨?_, ?_⟩
    · unfold weylSkewQuad4D
      simp only [actOrthogMat4D_ofPerm_apply]
      have s0 : σ_du 0 = 2 := by decide
      have s1 : σ_du 1 = 3 := by decide
      have s2 : σ_du 2 = 0 := by decide
      have s3 : σ_du 3 = 1 := by decide
      rw [s0, s1, s2, s3]
      ring
    · unfold weylSplitQuad4D
      simp only [actOrthogMat4D_ofPerm_apply]
      have a0 : σ₁ 0 = 0 := by decide
      have a1 : σ₁ 1 = 2 := by decide
      have a2 : σ₁ 2 = 1 := by decide
      have a3 : σ₁ 3 = 3 := by decide
      have b0 : σ₂ 0 = 0 := by decide
      have b1 : σ₂ 1 = 3 := by decide
      have b2 : σ₂ 2 = 2 := by decide
      have b3 : σ₂ 3 = 1 := by decide
      rw [a0, a1, a2, a3, b0, b1, b2, b3, h21, h31, h32]
      ring
  · intro c_iso c_sp c_sk hinv
    let F01 : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0;
        -1, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0]
    have hF01_skew : F01ᵀ = -F01 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F01]
    -- 1. Evaluate `σ_du` invariance on `F01`: `weylSplit` and `isoCurv` are preserved on `F01`!
    let σ_du : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hdu := hinv σ_du F01 hF01_skew
    dsimp only at hdu
    rw [(isoCurvQuad4D_o4_invariant (toOrthogonal (ofPerm σ_du)) F01).2] at hdu
    have hsp_du : weylSplitQuad4D (actOrthogMat4D (toOrthogonal (ofPerm σ_du)) F01) =
        weylSplitQuad4D F01 := by
      unfold weylSplitQuad4D
      simp only [actOrthogMat4D_ofPerm_apply]
      have s0 : σ_du 0 = 2 := by decide
      have s1 : σ_du 1 = 3 := by decide
      have s2 : σ_du 2 = 0 := by decide
      have s3 : σ_du 3 = 1 := by decide
      rw [s0, s1, s2, s3]
      simp [F01]
    have hsk_val : weylSkewQuad4D F01 = 1 := by
      unfold weylSkewQuad4D; simp [F01]
    have hsk_du : weylSkewQuad4D (actOrthogMat4D (toOrthogonal (ofPerm σ_du)) F01) = -1 := by
      unfold weylSkewQuad4D
      simp only [actOrthogMat4D_ofPerm_apply]
      have s0 : σ_du 0 = 2 := by decide
      have s1 : σ_du 1 = 3 := by decide
      have s2 : σ_du 2 = 0 := by decide
      have s3 : σ_du 3 = 1 := by decide
      rw [s0, s1, s2, s3]
      simp [F01]
    rw [hsp_du, hsk_du, hsk_val] at hdu
    have hc_sk : c_sk = 0 := by linarith
    -- 2. Evaluate `swap 1 2` invariance on `F01` (`c_sk = 0`):
    have h12 := hinv (Equiv.swap 1 2) F01 hF01_skew
    dsimp only at h12
    rw [(isoCurvQuad4D_o4_invariant (toOrthogonal (ofPerm (Equiv.swap 1 2))) F01).2, hc_sk,
      zero_mul, zero_mul, add_zero, add_zero] at h12
    have hsp_01 : weylSplitQuad4D F01 = 1 := by
      unfold weylSplitQuad4D; simp [F01]
    have hsp_12 : weylSplitQuad4D (actOrthogMat4D (toOrthogonal (ofPerm (Equiv.swap 1 2))) F01) =
        -(1 / 2 : ℝ) := by
      unfold weylSplitQuad4D
      simp only [actOrthogMat4D_ofPerm_apply]
      have a0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
      have a1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
      have a2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
      have a3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
      rw [a0, a1, a2, a3]
      simp [F01]
    rw [hsp_12, hsp_01] at h12
    exact ⟨by linarith, hc_sk⟩

end Dim4WeylClassification


/-!
## Section 2 (`USCW2`): `1 - (7 / 11)` 1-Loop Weyl Anomalous-Dimension Contraction
(`Lemma SIGMA-CHI`)
-/

section WeylAnomalousDimContraction

/-- One-step discrete anomalous-dimension contraction factor `1 - α / (s + s_shift)`. -/
def weylStepFactor (α : ℝ) (s_shift s : ℕ) : ℝ :=
  1 - α / ((s + s_shift : ℕ) : ℝ)

/-- **USCW2a (`weyl_anomalous_dim_contraction_le_rpow`):**
    For every `0 < α`, `1 ≤ s_shift`, and `s₀ ≤ m` with `α ≤ s₀ + s_shift`:
    `0 ≤ ∏ s ∈ Finset.Ico s₀ m, weylStepFactor α s_shift s ≤
      (((s₀ + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ)) ^ α`. -/
theorem weyl_anomalous_dim_contraction_le_rpow
    {α : ℝ} (hα : 0 < α) {s_shift s₀ m : ℕ} (hsh : 1 ≤ s_shift)
    (hα_le : α ≤ ((s₀ + s_shift : ℕ) : ℝ)) (hsm : s₀ ≤ m) :
    0 ≤ (∏ s ∈ Finset.Ico s₀ m, weylStepFactor α s_shift s) ∧
    (∏ s ∈ Finset.Ico s₀ m, weylStepFactor α s_shift s) ≤
      Real.rpow (((s₀ + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ)) α := by
  have hstep_nn : ∀ s ∈ Finset.Ico s₀ m, 0 ≤ weylStepFactor α s_shift s := by
    intro s hs
    have hs_ge : s₀ ≤ s := (Finset.mem_Ico.mp hs).1
    have hden_pos : (0 : ℝ) < ((s + s_shift : ℕ) : ℝ) := by
      have : 0 < s + s_shift := by omega
      exact_mod_cast this
    have hle_den : α ≤ ((s + s_shift : ℕ) : ℝ) := by
      refine hα_le.trans ?_
      exact_mod_cast Nat.add_le_add_right hs_ge s_shift
    unfold weylStepFactor
    have hdiv_le : α / ((s + s_shift : ℕ) : ℝ) ≤ 1 := (div_le_one hden_pos).mpr hle_den
    linarith
  have hprod_nn : 0 ≤ ∏ s ∈ Finset.Ico s₀ m, weylStepFactor α s_shift s :=
    Finset.prod_nonneg hstep_nn
  refine ⟨hprod_nn, ?_⟩
  have hstep_exp : ∀ s ∈ Finset.Ico s₀ m,
      weylStepFactor α s_shift s ≤ Real.exp (-α / ((s + s_shift : ℕ) : ℝ)) := by
    intro s _
    have h := Real.add_one_le_exp (-(α / ((s + s_shift : ℕ) : ℝ)))
    unfold weylStepFactor
    rw [neg_div]
    linarith
  have hprod_exp : ∀ n : ℕ, s₀ ≤ n → n ≤ m →
      (∏ s ∈ Finset.Ico s₀ n, weylStepFactor α s_shift s) ≤
        Real.exp (∑ s ∈ Finset.Ico s₀ n, (-α / ((s + s_shift : ℕ) : ℝ))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; simp
    | succ k hk ih =>
      intro hkm
      have hkm' : k ≤ m := Nat.le_of_succ_le hkm
      have hk_mem : k ∈ Finset.Ico s₀ m := Finset.mem_Ico.mpr ⟨hk, hkm⟩
      rw [Finset.prod_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, Real.exp_add]
      exact mul_le_mul (ih hkm') (hstep_exp k hk_mem) (hstep_nn k hk_mem) (Real.exp_pos _).le
  -- Harmonic sum lower bound via `log(k + 1) - log(k) ≤ 1 / k`:
  have hlog_step : ∀ k : ℕ, 1 ≤ k →
      Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_le_iff_le_exp (div_pos hk1_pos hk_pos)]
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
      push_cast; field_simp [hk_pos.ne']
    rw [hdiv]
    have hex := Real.add_one_le_exp (1 / (k : ℝ))
    linarith
  have htel : ∀ n : ℕ, s₀ ≤ n →
      Real.log (((n + s_shift : ℕ) : ℝ)) - Real.log (((s₀ + s_shift : ℕ) : ℝ)) ≤
        ∑ s ∈ Finset.Ico s₀ n, (1 / ((s + s_shift : ℕ) : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have h1 := hlog_step (k + s_shift) (by omega)
      have hcast : k + s_shift + 1 = k + 1 + s_shift := by omega
      rw [hcast] at h1
      linarith
  have hsum_neg : (∑ s ∈ Finset.Ico s₀ m, (-α / ((s + s_shift : ℕ) : ℝ))) ≤
      -α * (Real.log (((m + s_shift : ℕ) : ℝ)) - Real.log (((s₀ + s_shift : ℕ) : ℝ))) := by
    have hrew : (∑ s ∈ Finset.Ico s₀ m, (-α / ((s + s_shift : ℕ) : ℝ))) =
        (-α) * ∑ s ∈ Finset.Ico s₀ m, (1 / ((s + s_shift : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hrew]
    nlinarith [htel m hsm]
  have hs0_pos : (0 : ℝ) < ((s₀ + s_shift : ℕ) : ℝ) := by
    have : 0 < s₀ + s_shift := by omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < ((m + s_shift : ℕ) : ℝ) := by
    have : 0 < m + s_shift := by omega
    exact_mod_cast this
  have hrpow_eq : Real.exp (-α * (Real.log (((m + s_shift : ℕ) : ℝ)) -
        Real.log (((s₀ + s_shift : ℕ) : ℝ)))) =
      Real.rpow (((s₀ + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ)) α := by
    change _ = (((s₀ + s_shift : ℕ) : ℝ) / ((m + s_shift : ℕ) : ℝ)) ^ α
    rw [Real.rpow_def_of_pos (div_pos hs0_pos hm_pos),
      Real.log_div hs0_pos.ne' hm_pos.ne']
    congr 1
    ring
  exact (hprod_exp m hsm le_rfl).trans ((Real.exp_le_exp.mpr hsum_neg).trans_eq hrpow_eq)

/-- **USCW2b (`weyl_seven_elevenths_contraction_tendsto_zero`, `Lemma SIGMA-CHI`):**
    At the 1-loop 4D pure Yang–Mills Weyl anomalous-dimension ratio `α = 7 / 11`:
    1. For every `m : ℕ`, `0 ≤ ∏ s ∈ Finset.range m, (1 - (7 / 11 : ℝ) / (s + 1)) ≤
       (1 / (m + 1)) ^ (7 / 11)`;
    2. `Tendsto (fun m : ℕ ↦ ∏ s ∈ Finset.range m, (1 - (7 / 11 : ℝ) / (s + 1))) atTop (𝓝 0)`. -/
theorem weyl_seven_elevenths_contraction_tendsto_zero :
    (∀ m : ℕ,
      0 ≤ (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s) ∧
      (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s) ≤
        Real.rpow (1 / ((m + 1 : ℕ) : ℝ)) (7 / 11 : ℝ)) ∧
    Tendsto (fun m : ℕ ↦ ∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s)
      atTop (𝓝 0) := by
  have hbnd : ∀ m : ℕ,
      0 ≤ (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s) ∧
      (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s) ≤
        Real.rpow (1 / ((m + 1 : ℕ) : ℝ)) (7 / 11 : ℝ) := by
    intro m
    rw [← Nat.Ico_zero_eq_range]
    have h := weyl_anomalous_dim_contraction_le_rpow (α := 7 / 11) (by norm_num)
      (s_shift := 1) (s₀ := 0) (m := m) le_rfl (by norm_num) (Nat.zero_le m)
    simpa using h
  refine ⟨hbnd, ?_⟩
  have hinv_zero : Tendsto (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_div]
    refine tendsto_inv_atTop_zero.comp ?_
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hrpow_cont : ContinuousAt (fun x : ℝ ↦ Real.rpow x (7 / 11 : ℝ)) 0 :=
    Real.continuousAt_rpow_const 0 (7 / 11 : ℝ) (Or.inr (by norm_num))
  have hrpow_zero : Tendsto (fun m : ℕ ↦ Real.rpow (1 / ((m + 1 : ℕ) : ℝ)) (7 / 11 : ℝ))
      atTop (𝓝 0) := by
    have h := hrpow_cont.tendsto.comp hinv_zero
    change Tendsto _ atTop (𝓝 ((0 : ℝ) ^ (7 / 11 : ℝ))) at h
    rwa [Real.zero_rpow (by norm_num : (7 / 11 : ℝ) ≠ 0)] at h
  exact squeeze_zero (fun m ↦ (hbnd m).1) (fun m ↦ (hbnd m).2) hrpow_zero

end WeylAnomalousDimContraction


/-!
## Section 3 (`USCW3`): Fine-Volume-Free `(1 / 16)^{m - s}` Scale Cancellation and Nested-Radius
Large-Field Moment Suppression
-/

section SourceCarryingScaleCancellation

/-- **USCW3a (`dyadic_curvSq_step_cancels_canonicalCubeScale`):**
    Exact `r = m - s` dyadic step cancellation (`s ≤ m`):
    `canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m *
      (C_sad * (1 / 16 : ℝ) ^ (m - s) * M_s ^ 2)
    = c_R⁻¹ * C_sad * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4 * M_s ^ 2`
    with **zero `m` or `16^m` fine-volume factor**! -/
theorem dyadic_curvSq_step_cancels_canonicalCubeScale
    {c_R ℓ_conf : ℝ} (_hcR : 0 < c_R) (_hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) (C_sad M_s : ℝ) {s m : ℕ} (hsm : s ≤ m) :
    canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m *
        (C_sad * ((1 / 16 : ℝ)) ^ (m - s) * M_s ^ 2) =
      c_R⁻¹ * C_sad * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4 * M_s ^ 2 := by
  unfold canonicalCubeScale twoLoopSpacing dyadicConfBase
  push_cast
  have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - s) * (2 : ℝ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsm]
  have h16_pow : ((2 : ℝ) ^ (m - s)) ^ 4 * (1 / 16 : ℝ) ^ (m - s) = 1 := by
    have h4 : ((2 : ℝ) ^ (m - s)) ^ 4 = (16 : ℝ) ^ (m - s) := by
      rw [← pow_mul, mul_comm (m - s) 4, pow_mul]
      norm_num
    rw [h4, ← mul_pow]
    norm_num
  rw [hpow_split, inv_div, inv_div,
    div_pow ((2 : ℝ) ^ (m - s) * (2 : ℝ) ^ s * (M₁ : ℝ)) ℓ_conf 4,
    div_pow ((2 : ℝ) ^ s * (M₁ : ℝ)) ℓ_conf 4]
  have h4_mul : ((2 : ℝ) ^ (m - s) * (2 : ℝ) ^ s * (M₁ : ℝ)) ^ 4 =
      (((2 : ℝ) ^ (m - s)) ^ 4) * ((2 : ℝ) ^ s * (M₁ : ℝ)) ^ 4 := by ring
  rw [h4_mul]
  calc c_R⁻¹ * ((((2 : ℝ) ^ (m - s)) ^ 4 * ((2 : ℝ) ^ s * (M₁ : ℝ)) ^ 4) / ℓ_conf ^ 4) *
        (C_sad * (1 / 16 : ℝ) ^ (m - s) * M_s ^ 2)
      = (((2 : ℝ) ^ (m - s)) ^ 4 * (1 / 16 : ℝ) ^ (m - s)) *
          (c_R⁻¹ * C_sad * (((2 : ℝ) ^ s * (M₁ : ℝ)) ^ 4 / ℓ_conf ^ 4) * M_s ^ 2) := by ring
    _ = 1 * (c_R⁻¹ * C_sad * (((2 : ℝ) ^ s * (M₁ : ℝ)) ^ 4 / ℓ_conf ^ 4) * M_s ^ 2) := by
          rw [h16_pow]
    _ = c_R⁻¹ * C_sad * (((2 : ℝ) ^ s * (M₁ : ℝ)) ^ 4 / ℓ_conf ^ 4) * M_s ^ 2 := one_mul _

/-- **USCW3b (`goodEvent_subexp_moment_and_radius_suppression`):**
    1. On any finite/probability measure space `(Ω, μ)`, if `G_good` is measurable, `|X ω| ≤ B_max`
       everywhere, and `|X ω| ≤ Y ω` on `G_good` with `∫_{G_good} |Y|^k ∂μ ≤ C_Y ^ k * k!`, then
       `∫ ω, |X ω| ^ k ∂μ ≤ C_Y ^ k * k! + B_max ^ k * μ.real (G_goodᶜ)` (for continuous/integrable
       `|X|^k`);
    2. Whenever `4 * (k : ℝ) * Real.log 2 < κ * R_cut`,
       `Tendsto (fun m : ℕ ↦ ((16 : ℝ)) ^ (k * m) * Real.exp (-κ * R_cut * (m : ℝ)))
         atTop (𝓝 0)`! -/
theorem goodEvent_subexp_moment_and_radius_suppression :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      {G_good : Set Ω} (_hG : MeasurableSet G_good)
      {X Y : Ω → ℝ} {B_max C_Y : ℝ} {k : ℕ}
      (_hB_nn : 0 ≤ B_max)
      (_hX_int : Integrable (fun ω ↦ |X ω| ^ k) μ)
      (_hY_int : Integrable (G_good.indicator fun ω ↦ |Y ω| ^ k) μ)
      (_hX_glob : ∀ ω : Ω, |X ω| ≤ B_max)
      (_hX_good : ∀ ω ∈ G_good, |X ω| ≤ |Y ω|)
      (_hY_mom : (∫ ω, G_good.indicator (fun z ↦ |Y z| ^ k) ω ∂μ) ≤
        C_Y ^ k * (k.factorial : ℝ)),
      (∫ ω, |X ω| ^ k ∂μ) ≤ C_Y ^ k * (k.factorial : ℝ) + B_max ^ k * μ.real G_goodᶜ) ∧
    (∀ {κ R_cut : ℝ} {k : ℕ},
      4 * (k : ℝ) * Real.log 2 < κ * R_cut →
      Tendsto (fun m : ℕ ↦ ((16 : ℝ)) ^ (k * m) * Real.exp (-κ * R_cut * (m : ℝ)))
        atTop (𝓝 0)) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ _ G_good hG X Y B_max C_Y k hB_nn hX_int hY_int hX_glob hX_good hY_mom
    have hsplit_pt : ∀ ω : Ω,
        |X ω| ^ k ≤ G_good.indicator (fun z ↦ |Y z| ^ k) ω +
          G_goodᶜ.indicator (fun _ ↦ B_max ^ k) ω := by
      intro ω
      by_cases hω : ω ∈ G_good
      · have hnot : ω ∉ G_goodᶜ := fun hc ↦ hc hω
        rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hnot, add_zero]
        exact pow_le_pow_left₀ (abs_nonneg _) (hX_good ω hω) k
      · have hmem_c : ω ∈ G_goodᶜ := hω
        rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hmem_c, zero_add]
        exact pow_le_pow_left₀ (abs_nonneg _) (hX_glob ω) k
    have hc_int : Integrable (G_goodᶜ.indicator fun _ : Ω ↦ B_max ^ k) μ :=
      (integrable_const (B_max ^ k)).indicator hG.compl
    have hsum_int : Integrable (fun ω : Ω ↦ G_good.indicator (fun z ↦ |Y z| ^ k) ω +
        G_goodᶜ.indicator (fun _ ↦ B_max ^ k) ω) μ := hY_int.add hc_int
    have hmono := integral_mono hX_int hsum_int hsplit_pt
    rw [integral_add hY_int hc_int, integral_indicator_const _ hG.compl] at hmono
    rw [smul_eq_mul, mul_comm (μ.real G_goodᶜ)] at hmono
    linarith
  · intro κ R_cut k hgap
    set δ_rate : ℝ := κ * R_cut - 4 * (k : ℝ) * Real.log 2
    have hδ_pos : 0 < δ_rate := by dsimp [δ_rate]; linarith
    have heq : (fun m : ℕ ↦ ((16 : ℝ)) ^ (k * m) * Real.exp (-κ * R_cut * (m : ℝ))) =
        fun m : ℕ ↦ Real.exp (-δ_rate * (m : ℝ)) := by
      funext m
      have h16 : ((16 : ℝ)) ^ (k * m) = Real.exp (4 * (k : ℝ) * Real.log 2 * (m : ℝ)) := by
        have h16_eq : (16 : ℝ) = Real.exp (4 * Real.log 2) := by
          have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [h24, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
          norm_num
        rw [h16_eq, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h16, ← Real.exp_add]
      congr 1
      dsimp [δ_rate]
      ring
    rw [heq]
    have htop : Tendsto (fun m : ℕ ↦ δ_rate * (m : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hδ_pos tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun m : ℕ ↦ -(δ_rate * (m : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp htop
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(δ_rate * (m : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    exact hexp0.congr fun m ↦ by rw [neg_mul]

end SourceCarryingScaleCancellation


/-!
## Section 4 (`USCW4`): Two-Sided Controls (`rot01` Weyl Survival & `c₁ δ < 4 ln 2` Global-Union
Blowup)
-/

section WeylAndGlobalUnionFoils

/-- **USCW4 (`rot01_alone_admits_weyl_and_fixed_threshold_16m_diverges_foils`):**
    Two-sided controls certifying:
    1. On `F₀ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]`, `F₀ᵀ = -F₀`,
       `weylSplitQuad4D F₀ = 1 ≠ 0`, `weylSkewQuad4D F₀ = 1 ≠ 0`, and BOTH remain equal to `1`
       under `rot01Orthogonal (3 / 5) (4 / 5) _`;
    2. Whenever `κ < 4 * Real.log 2` (global union over `16^m` fine cells at fixed single-plaquette
       threshold), `Tendsto (fun m : ℕ ↦ (16 : ℝ) ^ m * Real.exp (-κ * (m : ℝ))) atTop atTop`! -/
theorem rot01_alone_admits_weyl_and_fixed_threshold_16m_diverges_foils :
    (let F₀ : Matrix (Fin 4) (Fin 4) ℝ :=
        !![0, 1, 0, 0;
          -1, 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 0]
      let R345 := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
      F₀ᵀ = -F₀ ∧
      weylSplitQuad4D F₀ = 1 ∧
      weylSkewQuad4D F₀ = 1 ∧
      weylSplitQuad4D (actOrthogMat4D R345 F₀) = 1 ∧
      weylSkewQuad4D (actOrthogMat4D R345 F₀) = 1) ∧
    (∀ {κ : ℝ}, κ < 4 * Real.log 2 →
      Tendsto (fun m : ℕ ↦ ((16 : ℝ)) ^ m * Real.exp (-κ * (m : ℝ))) atTop atTop) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set F₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0;
        -1, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0]
    have hskew : F₀ᵀ = -F₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F₀]
    have hsp : weylSplitQuad4D F₀ = 1 := by unfold weylSplitQuad4D; simp [F₀]
    have hsk : weylSkewQuad4D F₀ = 1 := by unfold weylSkewQuad4D; simp [F₀]
    have hpres := rot01_preserves_weyl_vs_perm_kills_weyl.1
      (by norm_num : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1) hskew
    exact ⟨hskew, hsp, hsk, hpres.1.trans hsp, hpres.2.trans hsk⟩
  · intro κ hκ
    set η : ℝ := 4 * Real.log 2 - κ
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have heq : (fun m : ℕ ↦ ((16 : ℝ)) ^ m * Real.exp (-κ * (m : ℝ))) =
        fun m : ℕ ↦ Real.exp (η * (m : ℝ)) := by
      funext m
      have h16 : ((16 : ℝ)) ^ m = Real.exp (4 * Real.log 2 * (m : ℝ)) := by
        have h16_eq : (16 : ℝ) = Real.exp (4 * Real.log 2) := by
          have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [h24, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
          norm_num
        rw [h16_eq, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [h16, ← Real.exp_add]
      congr 1
      dsimp [η]
      ring
    rw [heq]
    exact Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop hη_pos tendsto_natCast_atTop_atTop)

end WeylAndGlobalUnionFoils

end

end Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
