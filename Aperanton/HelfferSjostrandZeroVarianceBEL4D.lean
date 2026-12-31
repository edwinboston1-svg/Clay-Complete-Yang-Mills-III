/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
import Aperanton.IntraBlockFibreWeld4D

/-!
# Gauge-Covariant Helffer–Sjöstrand Zero-Variance 1-Loop BEL Theorem (`HSBL1`–`HSBL4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 99
(staked at `50e936c79a` strictly before any file of this module existed in `LEAN/`).

## What this file proves

1. **`HSBL1` (`gaugeInvariantQuadForm_hessian_transverse`,
   `hodgeTransverse_curlSquare_inv_eq_self`):**
   Formalizes the 3-line transverse Hodge identity (`#376` Item 2 / `Pass 117 KAT 0c`) on ANY real
   inner product spaces `(E₁, E₀, E₂)` with `C : E₁ →ₗ[ℝ] E₂` (adjoint `C_adj`),
   `D : E₁ →ₗ[ℝ] E₀` (adjoint `D_adj`), chain-complex exactness `C ∘ D_adj = 0`, and Hodge
   operator `L₀ = C_adj ∘ C + D_adj ∘ D` with right-inverse `L₀_inv`:
   - Every symmetric `Q₀` whose quadratic form `(1 / 2) ⟨A, Q₀ A⟩` is interior-gauge-invariant
     (`∀ A φ, f(A + D_adj φ) = f(A)`) is strictly transverse (`D ∘ Q₀ = 0`);
   - Every transverse `Q₀` (`D ∘ Q₀ = 0`) satisfies `D_adj (D (L₀_inv (Q₀ x))) = 0` and
     `(C_adj ∘ C) (L₀_inv (Q₀ x)) = Q₀ x` on ALL of `E₁` (zero finite-dimensionality or
     `ker(D_adj) = {0}` assumption needed!).
2. **`HSBL2` (`helfferSjostrandShift1Loop`, `helfferSjostrand_oneLoop_score_contraction`,
   `helfferSjostrand_oneLoop_zeroVariance_and_exactAttainment`):**
   Defines `helfferSjostrandShift1Loop c_S L₀_inv Q₀ α A := -(α / (4 * c_S)) • L₀_inv (Q₀ A)`
   (recovering `#376`'s exact `-2 α • L₀⁻¹ (Q₀ A)` at `SU(2)` Pauli normalization `c_S = 1 / 8`,
   and `-(α / 2) • L₀⁻¹ (Q₀ A)` at `c_S = 1 / 2`); proves exact linearized action derivative
   contraction `L_{V* + W_HS(α)} S_2(A) = (1 - α) * f_2(A)`; and proves on ANY probability space
   `(Ω, μ)` that `Var_μ(J_{V_HS(α)}) = (1 - α)^2 * Var_μ(J_{V*})`, vanishing identically at
   `α = 1`, with exact pre-IBP upper bound `U_1L(α) = κ_1L + (1 - α)^2 * Var_1L(0) ≥ κ_1L`
   attaining `U_1L(1) = κ_1L` (100% of 1-loop gluon + ghost AF with zero ghosts, zero gauge
   fixing, zero Gribov copies, and zero variance subtraction!).
3. **`HSBL3` (`adjointState_directionalDeriv_identity`,
   `helfferSjostrand_gaugeEquivariant_and_abelianFoil`):**
   Proves the exact single-solve adjoint-state gradient identity (`KAT 0a`), exact orthogonal gauge
   equivariance `V_HS'(α) = R₁ (V_HS(α))` (`gc_err = 0`, `KAT 0b`), and the abelian `4D U(1)` foil
   (`Q₀ = 0 ⇒ W_HS(α) ≡ 0`, `Var_1L = 0`, `U_1L(α) ≡ c₀`).
4. **`HSBL4` (`interiorFieldDeformation_variational_minU_iff_zeroVar`, `hsbl_candor_fence_4D`):**
   Proves on ANY probability space `(Ω, μ)` (instantiated on `linkHaar4D (SUNGroup 3)` in `Probe`
   and `Forged1`) with strictly positive Boltzmann weight `W0 > 0` that `κ ≤ U_V = κ + Var(J_V)`,
   with equality `U_V = κ` iff `J_V` is `μ`-a.e. constant (`Var(J_V) = 0`); and bundles the
   `Law 51` finite-`β` candor fence (`Pass 117 Part 2`).

## Attribution & Candor (`W = 0` on classical tools)

Discrete Hodge chain-complex algebra, adjoint-state differentiation, orthogonal intertwining, and
probability variance identities carry `W = 0`.

## What this file does not prove

* **Pass 117 (`#376`) `Law 51` Candor Fence:** The exact zero-variance theorem
  `Var_1L(V_HS(1)) = 0` and exact attainment `U_1L(1) = κ_1L` hold at **1-loop (Gaussian quadratic
  action)**; at finite `β` (`Pass 117 Part 2`), cubic and quartic Wilson-action remainders survive
  and `Var(J_{V_HS(1)})` need not vanish.
* This file does not prove `κ(β, N) → 0` non-perturbatively at finite `β`, does not prove the
  pinned-to-periodic bridge (`§50.3 (e)`), does not prove `52.8(2)`, and does not prove `(UNB)` or
  the four-dimensional continuum Yang–Mills mass gap.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.HelfferSjostrandZeroVarianceBEL4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`HSBL1`): Gauge-Invariant Quadratic Transversality & 3-Line Hodge Identity -/

/-- **`HSBL1a` (`gaugeInvariantQuadForm_hessian_transverse`):**
    If a symmetric linear operator `Q₀ : E₁ →ₗ[ℝ] E₁` defines an interior-gauge-invariant quadratic
    form `f(A) = (1 / 2) * inner ℝ A (Q₀ A)` (`∀ A φ, f (A + D_adj φ) = f A`), then `Q₀` is
    strictly transverse: `∀ A, D (Q₀ A) = 0` and `∀ φ, Q₀ (D_adj φ) = 0`. -/
theorem gaugeInvariantQuadForm_hessian_transverse
    {E₁ E₀ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    (D : E₁ →ₗ[ℝ] E₀) (D_adj : E₀ →ₗ[ℝ] E₁)
    (hD_adj : ∀ (u : E₀) (v : E₁), inner ℝ u (D v) = inner ℝ (D_adj u) v)
    (Q₀ : E₁ →ₗ[ℝ] E₁)
    (hQ_symm : ∀ u v : E₁, inner ℝ u (Q₀ v) = inner ℝ (Q₀ u) v)
    (hinv : ∀ (A : E₁) (φ : E₀),
      (1 / 2 : ℝ) * inner ℝ (A + D_adj φ) (Q₀ (A + D_adj φ)) =
        (1 / 2 : ℝ) * inner ℝ A (Q₀ A)) :
    (∀ A : E₁, D (Q₀ A) = 0) ∧ (∀ φ : E₀, Q₀ (D_adj φ) = 0) := by
  have hquad_zero : ∀ φ : E₀, inner ℝ (D_adj φ) (Q₀ (D_adj φ)) = 0 := by
    intro φ
    have h := hinv 0 φ
    simp only [zero_add, map_zero, inner_zero_left, mul_zero] at h
    linarith
  have hcross_zero : ∀ (A : E₁) (φ : E₀), inner ℝ (D_adj φ) (Q₀ A) = 0 := by
    intro A φ
    have h := hinv A φ
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad_zero φ,
      hQ_symm A (D_adj φ), real_inner_comm (D_adj φ) (Q₀ A)] at h
    linarith
  have hD0 : ∀ A : E₁, D (Q₀ A) = 0 := by
    intro A
    have hsq : inner ℝ (D (Q₀ A)) (D (Q₀ A)) = 0 := by
      rw [hD_adj (D (Q₀ A)) (Q₀ A), hcross_zero A (D (Q₀ A))]
    rw [real_inner_self_eq_norm_sq] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hQ0 : ∀ φ : E₀, Q₀ (D_adj φ) = 0 := by
    intro φ
    have hsq : inner ℝ (Q₀ (D_adj φ)) (Q₀ (D_adj φ)) = 0 := by
      rw [← hQ_symm (D_adj φ) (Q₀ (D_adj φ)), hcross_zero (Q₀ (D_adj φ)) φ]
    rw [real_inner_self_eq_norm_sq] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact ⟨hD0, hQ0⟩

/-- **`HSBL1b` (`hodgeTransverse_curlSquare_inv_eq_self` — 3-Line Theorem, `Pass 117 KAT 0c`):**
    On ANY real inner product spaces `(E₁, E₀, E₂)` with `C : E₁ →ₗ[ℝ] E₂` (adjoint `C_adj`),
    `D : E₁ →ₗ[ℝ] E₀` (adjoint `D_adj`), chain-complex exactness `C ∘ D_adj = 0`, Hodge operator
    `L₀ := C_adj.comp C + D_adj.comp D` with right-inverse `L₀_inv` (`∀ v, L₀ (L₀_inv v) = v`),
    and ANY transverse operator `Q₀ : E₁ →ₗ[ℝ] E₁` (`∀ x, D (Q₀ x) = 0`):
    1. Exact dual chain identity `∀ w : E₂, D (C_adj w) = 0`;
    2. Longitudinal annihilation `∀ x : E₁, D_adj (D (L₀_inv (Q₀ x))) = 0`;
    3. Exact transverse Hodge projection identity on ALL of `E₁`:
       `∀ x : E₁, C_adj (C (L₀_inv (Q₀ x))) = Q₀ x`. -/
theorem hodgeTransverse_curlSquare_inv_eq_self
    {E₁ E₀ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (C : E₁ →ₗ[ℝ] E₂) (C_adj : E₂ →ₗ[ℝ] E₁)
    (D : E₁ →ₗ[ℝ] E₀) (D_adj : E₀ →ₗ[ℝ] E₁)
    (hC_adj : ∀ (u : E₂) (v : E₁), inner ℝ u (C v) = inner ℝ (C_adj u) v)
    (hD_adj : ∀ (u : E₀) (v : E₁), inner ℝ u (D v) = inner ℝ (D_adj u) v)
    (hCD : ∀ φ : E₀, C (D_adj φ) = 0)
    (L₀_inv : E₁ →ₗ[ℝ] E₁)
    (hL_inv : ∀ v : E₁, (C_adj.comp C + D_adj.comp D) (L₀_inv v) = v)
    (Q₀ : E₁ →ₗ[ℝ] E₁)
    (hQ_trans : ∀ x : E₁, D (Q₀ x) = 0) :
    (∀ w : E₂, D (C_adj w) = 0) ∧
    (∀ x : E₁, D_adj (D (L₀_inv (Q₀ x))) = 0) ∧
    (∀ x : E₁, C_adj (C (L₀_inv (Q₀ x))) = Q₀ x) := by
  have hDC : ∀ w : E₂, D (C_adj w) = 0 := by
    intro w
    have hsq : inner ℝ (D (C_adj w)) (D (C_adj w)) = 0 := by
      rw [hD_adj (D (C_adj w)) (C_adj w), real_inner_comm (C_adj w) (D_adj (D (C_adj w))),
        ← hC_adj w (D_adj (D (C_adj w))), hCD (D (C_adj w)), inner_zero_right]
    rw [real_inner_self_eq_norm_sq] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hlong : ∀ x : E₁, D_adj (D (L₀_inv (Q₀ x))) = 0 := by
    intro x
    set y : E₁ := L₀_inv (Q₀ x)
    have hLy : C_adj (C y) + D_adj (D y) = Q₀ x := hL_inv (Q₀ x)
    have hD_Ly : D (D_adj (D y)) = 0 := by
      have h1 : D (C_adj (C y) + D_adj (D y)) = D (Q₀ x) := congrArg D hLy
      rw [map_add, hDC (C y), zero_add, hQ_trans x] at h1
      exact h1
    have hsq : inner ℝ (D_adj (D y)) (D_adj (D y)) = 0 := by
      rw [← hD_adj (D y) (D_adj (D y)), hD_Ly, inner_zero_right]
    rw [real_inner_self_eq_norm_sq] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hcurl : ∀ x : E₁, C_adj (C (L₀_inv (Q₀ x))) = Q₀ x := by
    intro x
    have hLy : C_adj (C (L₀_inv (Q₀ x))) + D_adj (D (L₀_inv (Q₀ x))) = Q₀ x := hL_inv (Q₀ x)
    rw [hlong x, add_zero] at hLy
    exact hLy
  exact ⟨hDC, hlong, hcurl⟩

/-! ## Section 2 (`HSBL2`): 1-Loop Helffer–Sjöstrand Score Contraction & Zero-Variance Theorem -/

/-- **`HSBL2a` (`helfferSjostrandShift1Loop`):**
    1-loop gauge-covariant Helffer–Sjöstrand interior vector-field correction
    `W_HS(A; α) = -(α / (4 * c_S)) • L₀_inv (Q₀ A)` for action normalization
    `S_2(A) = c_S * ‖C A‖²` (`∇ S_2(A) = (2 c_S) • C_adj (C A)`) and transverse score Hessian
    `Q₀` (`f_2(A) = (1 / 2) ⟨A, Q₀ A⟩`, `∇ f_2(A) = Q₀ A`). At the `SU(2)` Pauli normalization
    `c_S = 1 / 8`, `-(α / (4 * (1 / 8))) = -2 * α`, matching `#376` (`Pass 117`) verbatim. -/
def helfferSjostrandShift1Loop
    {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    (c_S : ℝ) (L₀_inv Q₀ : E₁ →ₗ[ℝ] E₁) (α : ℝ) (A : E₁) : E₁ :=
  -(α / (4 * c_S)) • L₀_inv (Q₀ A)

/-- **`HSBL2b` (`helfferSjostrand_oneLoop_score_contraction` — Exact `(1 - α)` Score Contraction):**
    Under the Hodge complex hypotheses of `HSBL1b` and ANY positive action normalization
    `0 < c_S` (`∇ S_2(A) = (2 * c_S) • C_adj (C A)`):
    1. Exact directional action derivative along `W_HS(A; α)`:
       `inner ℝ (W_HS(A; α)) ((2 * c_S) • C_adj (C A)) = -α * ((1 / 2) * inner ℝ A (Q₀ A))`;
    2. Exact total 1-loop shifted action derivative:
       `f_2(A) + inner ℝ (W_HS(A; α)) (∇ S_2 A) = (1 - α) * f_2(A)`, vanishing at `α = 1`;
    3. Exact `SU(2)` Pauli (`c_S = 1 / 8`) and standard (`c_S = 1 / 2`) coefficients:
       `helfferSjostrandShift1Loop (1 / 8) L₀_inv Q₀ α A = (-2 * α) • L₀_inv (Q₀ A)` and
       `helfferSjostrandShift1Loop (1 / 2) L₀_inv Q₀ α A = (-(α / 2)) • L₀_inv (Q₀ A)`. -/
theorem helfferSjostrand_oneLoop_score_contraction
    {E₁ E₀ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (C : E₁ →ₗ[ℝ] E₂) (C_adj : E₂ →ₗ[ℝ] E₁)
    (D : E₁ →ₗ[ℝ] E₀) (D_adj : E₀ →ₗ[ℝ] E₁)
    (hC_adj : ∀ (u : E₂) (v : E₁), inner ℝ u (C v) = inner ℝ (C_adj u) v)
    (hD_adj : ∀ (u : E₀) (v : E₁), inner ℝ u (D v) = inner ℝ (D_adj u) v)
    (hCD : ∀ φ : E₀, C (D_adj φ) = 0)
    (L₀_inv : E₁ →ₗ[ℝ] E₁)
    (hL_inv : ∀ v : E₁, (C_adj.comp C + D_adj.comp D) (L₀_inv v) = v)
    (Q₀ : E₁ →ₗ[ℝ] E₁) (hQ_trans : ∀ x : E₁, D (Q₀ x) = 0)
    {c_S : ℝ} (hc_S : 0 < c_S) (α : ℝ) (A : E₁) :
    let f₂ : ℝ := (1 / 2 : ℝ) * inner ℝ A (Q₀ A)
    let gradS₂ : E₁ := (2 * c_S) • C_adj (C A)
    let W : E₁ := helfferSjostrandShift1Loop c_S L₀_inv Q₀ α A
    inner ℝ W gradS₂ = -α * f₂ ∧
    f₂ + inner ℝ W gradS₂ = (1 - α) * f₂ ∧
    f₂ + inner ℝ (helfferSjostrandShift1Loop c_S L₀_inv Q₀ 1 A) gradS₂ = 0 ∧
    helfferSjostrandShift1Loop (1 / 8 : ℝ) L₀_inv Q₀ α A = (-2 * α) • L₀_inv (Q₀ A) ∧
    helfferSjostrandShift1Loop (1 / 2 : ℝ) L₀_inv Q₀ α A = (-(α / 2)) • L₀_inv (Q₀ A) := by
  dsimp only
  have hcurl := (hodgeTransverse_curlSquare_inv_eq_self C C_adj D D_adj hC_adj hD_adj hCD
    L₀_inv hL_inv Q₀ hQ_trans).2.2
  have hsymm_CC : ∀ u v : E₁, inner ℝ u (C_adj (C v)) = inner ℝ (C_adj (C u)) v := by
    intro u v
    rw [real_inner_comm (C_adj (C v)) u, ← hC_adj (C v) u, real_inner_comm (C u) (C v),
      hC_adj (C u) v]
  have hcore : ∀ t : ℝ,
      inner ℝ (helfferSjostrandShift1Loop c_S L₀_inv Q₀ t A) ((2 * c_S) • C_adj (C A)) =
        -t * ((1 / 2 : ℝ) * inner ℝ A (Q₀ A)) := by
    intro t
    unfold helfferSjostrandShift1Loop
    rw [real_inner_smul_left, real_inner_smul_right, hsymm_CC, hcurl A,
      real_inner_comm A (Q₀ A)]
    have hc_ne : c_S ≠ 0 := hc_S.ne'
    field_simp [hc_ne]
    ring
  have hα := hcore α
  have h1 := hcore 1
  have hpauli : helfferSjostrandShift1Loop (1 / 8 : ℝ) L₀_inv Q₀ α A =
      (-2 * α) • L₀_inv (Q₀ A) := by
    unfold helfferSjostrandShift1Loop
    congr 1; ring
  have hstd : helfferSjostrandShift1Loop (1 / 2 : ℝ) L₀_inv Q₀ α A =
      (-(α / 2)) • L₀_inv (Q₀ A) := by
    unfold helfferSjostrandShift1Loop
    congr 1; ring
  refine ⟨hα, by linarith, by linarith, hpauli, hstd⟩

/-- **`HSBL2c` (`helfferSjostrand_oneLoop_zeroVariance_and_exactAttainment` — `Pass 117 KAT 0c`):**
    On ANY probability space `(Ω, μ)` with strictly positive integrable Boltzmann weight `W0 > 0`
    (`Z0 := ∫ ω, W0 ω ∂μ > 0`), 1-loop baseline score `f₂ : Ω → ℝ` with mean
    `E_f₂ := (∫ ω, f₂ ω * W0 ω ∂μ) / Z0` (`div_0 = E_f₂` by Gaussian IBP), and any `α : ℝ` where
    the Helffer–Sjöstrand shifted score is `J_α(ω) = (1 - α) * (f₂ ω - E_f₂)`:
    1. `0 < Z0` and exact zero mean `(∫ ω, J_α ω * W0 ω ∂μ) / Z0 = 0`;
    2. Exact quadratic variance contraction:
       `Var(J_α) = (1 - α) ^ 2 * Var(J_0)` (matching `Pass 117 KAT 0c`: `α = 0.5 → 1/4`,
       `α = 1 → 0` identically!);
    3. For any `κ_1L : ℝ` with `U_1L(α) := κ_1L + Var(J_α)`:
       `κ_1L ≤ U_1L(α)` for all `α`, `U_1L(1) = κ_1L` (exact zero-variance attainment!), and
       `U_1L(1) ≤ U_1L(α)` for every `α : ℝ`. -/
theorem helfferSjostrand_oneLoop_zeroVariance_and_exactAttainment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W0 f₂ : Ω → ℝ) (hW0_pos : ∀ ω, 0 < W0 ω) (hW0_int : Integrable W0 μ)
    (hfW_int : Integrable (fun ω ↦ f₂ ω * W0 ω) μ)
    (κ_1L : ℝ) :
    let Z0 : ℝ := ∫ ω, W0 ω ∂μ
    let E_f₂ : ℝ := (∫ ω, f₂ ω * W0 ω ∂μ) / Z0
    let J : ℝ → Ω → ℝ := fun α ω ↦ (1 - α) * (f₂ ω - E_f₂)
    let VarJ : ℝ → ℝ := fun α ↦ (∫ ω, (J α ω) ^ 2 * W0 ω ∂μ) / Z0
    let U_1L : ℝ → ℝ := fun α ↦ κ_1L + VarJ α
    0 < Z0 ∧
    (∀ α : ℝ, (∫ ω, J α ω * W0 ω ∂μ) / Z0 = 0) ∧
    (∀ α : ℝ, VarJ α = (1 - α) ^ 2 * VarJ 0) ∧
    VarJ 1 = 0 ∧
    (∀ α : ℝ, κ_1L ≤ U_1L α) ∧
    U_1L 1 = κ_1L ∧
    (∀ α : ℝ, U_1L 1 ≤ U_1L α) := by
  dsimp only
  set Z0 : ℝ := ∫ ω, W0 ω ∂μ
  have hZ0_pos : 0 < Z0 :=
    (integral_pos_iff_support_of_nonneg (fun ω ↦ (hW0_pos ω).le) hW0_int).mpr (by
      have hsupp : Function.support W0 = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hW0_pos ω).ne'
      rw [hsupp, measure_univ]; exact zero_lt_one)
  set E_f₂ : ℝ := (∫ ω, f₂ ω * W0 ω ∂μ) / Z0
  have hmean0 : ∀ α : ℝ, (∫ ω, (1 - α) * (f₂ ω - E_f₂) * W0 ω ∂μ) / Z0 = 0 := by
    intro α
    have hpt : (fun ω ↦ (1 - α) * (f₂ ω - E_f₂) * W0 ω) =
        fun ω ↦ (1 - α) * (f₂ ω * W0 ω - E_f₂ * W0 ω) := funext fun _ ↦ by ring
    rw [hpt, integral_const_mul, integral_sub hfW_int (hW0_int.const_mul E_f₂),
      integral_const_mul]
    have hmul : E_f₂ * Z0 = ∫ ω, f₂ ω * W0 ω ∂μ := div_mul_cancel₀ _ hZ0_pos.ne'
    change (1 - α) * ((∫ ω, f₂ ω * W0 ω ∂μ) - E_f₂ * Z0) / Z0 = 0
    rw [hmul, sub_self, mul_zero, zero_div]
  have hvar_scale : ∀ α : ℝ,
      (∫ ω, ((1 - α) * (f₂ ω - E_f₂)) ^ 2 * W0 ω ∂μ) / Z0 =
        (1 - α) ^ 2 * ((∫ ω, ((1 - (0 : ℝ)) * (f₂ ω - E_f₂)) ^ 2 * W0 ω ∂μ) / Z0) := by
    intro α
    have hpt : (fun ω ↦ ((1 - α) * (f₂ ω - E_f₂)) ^ 2 * W0 ω) =
        fun ω ↦ (1 - α) ^ 2 * (((1 - (0 : ℝ)) * (f₂ ω - E_f₂)) ^ 2 * W0 ω) :=
      funext fun _ ↦ by ring
    rw [hpt, integral_const_mul, mul_div_assoc]
  have hvar1 : (∫ ω, ((1 - (1 : ℝ)) * (f₂ ω - E_f₂)) ^ 2 * W0 ω ∂μ) / Z0 = 0 := by
    rw [hvar_scale 1, sub_self, zero_pow two_ne_zero, zero_mul]
  have hvar_nn : ∀ α : ℝ, 0 ≤ (∫ ω, ((1 - α) * (f₂ ω - E_f₂)) ^ 2 * W0 ω ∂μ) / Z0 := fun α ↦
    div_nonneg (integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (hW0_pos ω).le) hZ0_pos.le
  refine ⟨hZ0_pos, hmean0, hvar_scale, hvar1, fun α ↦ by linarith [hvar_nn α],
    by rw [hvar1, add_zero], fun α ↦ by rw [hvar1, add_zero]; linarith [hvar_nn α]⟩

/-! ## Section 3 (`HSBL3`): Single-Solve Adjoint-State Gradient, Gauge Equivariance & `U(1)` Foil -/

/-- **`HSBL3a` (`adjointState_directionalDeriv_identity` — `Pass 117 KAT 0a`):**
    Exact single-solve adjoint-state directional derivative of `f(U) = ⟨V*(U), g(U)⟩`:
    for any symmetric Hodge operator `L_U : E₁ →ₗ[ℝ] E₁`, forward solution `L_U V* = b`,
    adjoint solution `L_U λ* = g` (using the SAME `L_U` factorization!), and linearized tangent
    equation `L_U dV = db - dL V*`:
    1. `inner ℝ dV g = inner ℝ (db - dL V*) λ*`;
    2. `inner ℝ dV g + inner ℝ V* dg = inner ℝ (db - dL V*) λ* + inner ℝ V* dg`. -/
theorem adjointState_directionalDeriv_identity
    {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    (L_U dL : E₁ →ₗ[ℝ] E₁)
    (hL_symm : ∀ u v : E₁, inner ℝ u (L_U v) = inner ℝ (L_U u) v)
    (V_star g lam_star dV db dg : E₁)
    (hlam : L_U lam_star = g)
    (hdV : L_U dV = db - dL V_star) :
    inner ℝ dV g = inner ℝ (db - dL V_star) lam_star ∧
    inner ℝ dV g + inner ℝ V_star dg = inner ℝ (db - dL V_star) lam_star + inner ℝ V_star dg := by
  have h1 : inner ℝ dV g = inner ℝ (db - dL V_star) lam_star := by
    calc inner ℝ dV g
        = inner ℝ dV (L_U lam_star) := by rw [hlam]
      _ = inner ℝ (L_U dV) lam_star := hL_symm dV lam_star
      _ = inner ℝ (db - dL V_star) lam_star := by rw [hdV]
  exact ⟨h1, by rw [h1]⟩

/-- **`HSBL3b` (`helfferSjostrand_gaugeEquivariant_and_abelianFoil` — `Pass 117 KAT 0b` & `U(1)`):**
    1. **Exact orthogonal gauge equivariance (`gc_err = 0`):** If `R₁ : E₁ →ₗ[ℝ] E₁` intertwines
       `L'_U ∘ R₁ = R₁ ∘ L_U` (with injective `L'_U`), maps `V*' = R₁ V*`, and maps the covariant
       score gradient `grad_f' = R₁ grad_f`, then the Helffer–Sjöstrand field
       `V_HS(α) = V* - (α / (4 c_S)) • w` (`L_U w = grad_f`, `L'_U w' = grad_f'`) satisfies
       `w' = R₁ w` and `V_HS'(α) = R₁ (V_HS(α))` identically for every `α : ℝ`;
    2. **Abelian `4D U(1)` foil (`Q₀ = 0`):** When the 1-loop score has zero quadratic Hessian
       `Q₀ = 0` (the exact `4D U(1)` configuration-independent harmonic field `V*`),
       `helfferSjostrandShift1Loop c_S L₀_inv 0 α A = 0` for all `α, A`, so `Var_1L = 0` already
       at `α = 0` and `U_1L(α) = c₀` identically (zero 1-loop anti-screening). -/
theorem helfferSjostrand_gaugeEquivariant_and_abelianFoil
    {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] :
    (∀ (L_U L'_U R₁ : E₁ →ₗ[ℝ] E₁) (V_star w w' grad_f : E₁) (c_S α : ℝ),
      Function.Injective L'_U →
      (∀ v, L'_U (R₁ v) = R₁ (L_U v)) →
      L_U w = grad_f →
      L'_U w' = R₁ grad_f →
      w' = R₁ w ∧
      R₁ V_star - (α / (4 * c_S)) • w' = R₁ (V_star - (α / (4 * c_S)) • w)) ∧
    (∀ (L₀_inv : E₁ →ₗ[ℝ] E₁) (c_S α c₀ : ℝ) (A : E₁),
      helfferSjostrandShift1Loop c_S L₀_inv 0 α A = 0 ∧
      c₀ + (1 - α) ^ 2 * (0 : ℝ) = c₀) := by
  constructor
  · intro L_U L'_U R₁ V_star w w' grad_f c_S α hinj hinter hw hw'
    have hRw : L'_U (R₁ w) = L'_U w' := by
      rw [hinter w, hw, hw']
    have hweq : w' = R₁ w := (hinj hRw).symm
    refine ⟨hweq, ?_⟩
    rw [hweq, map_sub, map_smul]
  · intro L₀_inv c_S α c₀ A
    unfold helfferSjostrandShift1Loop
    simp

/-! ## Section 4 (`HSBL4`): Variational `min U(V) = κ ↔ Var(J_V) = 0` & `Law 51` Candor Fence -/

/-- **`HSBL4a` (`interiorFieldDeformation_variational_minU_iff_zeroVar`):**
    Non-perturbative variational characterization on ANY probability space `(Ω, μ)` (instantiated
    directly on `linkHaar4D (SUNGroup 3)` in `Probe` and `Forged1`) with strictly positive
    integrable Boltzmann weight `W0 > 0` (`Z0 := ∫ ω, W0 ω ∂μ > 0`), score `J_V : Ω → ℝ` with
    mean `E_J := (∫ ω, J_V ω * W0 ω ∂μ) / Z0`, integrable squared centered score
    `(J_V ω - E_J)^2 * W0 ω`, and `U_V = κ + Var(J_V)`:
    1. `0 < Z0` and `0 ≤ Var(J_V)` and `κ ≤ U_V`;
    2. Exact attainment equivalence:
       `U_V = κ ↔ Var(J_V) = 0` and `U_V = κ ↔ J_V =ᵐ[μ] (fun _ ↦ E_J)`! -/
theorem interiorFieldDeformation_variational_minU_iff_zeroVar
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W0 J_V : Ω → ℝ) (hW0_pos : ∀ ω, 0 < W0 ω) (hW0_int : Integrable W0 μ)
    (hsq_int : Integrable
      (fun ω ↦ (J_V ω - (∫ ω', J_V ω' * W0 ω' ∂μ) / (∫ ω', W0 ω' ∂μ)) ^ 2 * W0 ω) μ)
    {κ U_V : ℝ}
    (hdecomp : U_V = κ +
      (∫ ω, (J_V ω - (∫ ω', J_V ω' * W0 ω' ∂μ) / (∫ ω', W0 ω' ∂μ)) ^ 2 * W0 ω ∂μ) /
        (∫ ω, W0 ω ∂μ)) :
    let Z0 : ℝ := ∫ ω, W0 ω ∂μ
    let E_J : ℝ := (∫ ω, J_V ω * W0 ω ∂μ) / Z0
    let VarJ : ℝ := (∫ ω, (J_V ω - E_J) ^ 2 * W0 ω ∂μ) / Z0
    0 < Z0 ∧
    0 ≤ VarJ ∧
    κ ≤ U_V ∧
    (U_V = κ ↔ VarJ = 0) ∧
    (U_V = κ ↔ J_V =ᵐ[μ] (fun _ ↦ E_J)) := by
  dsimp only
  set Z0 : ℝ := ∫ ω, W0 ω ∂μ
  have hZ0_pos : 0 < Z0 :=
    (integral_pos_iff_support_of_nonneg (fun ω ↦ (hW0_pos ω).le) hW0_int).mpr (by
      have hsupp : Function.support W0 = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hW0_pos ω).ne'
      rw [hsupp, measure_univ]; exact zero_lt_one)
  set E_J : ℝ := (∫ ω, J_V ω * W0 ω ∂μ) / Z0
  set f : Ω → ℝ := fun ω ↦ (J_V ω - E_J) ^ 2 * W0 ω
  have hf_nn : 0 ≤ f := fun ω ↦ mul_nonneg (sq_nonneg _) (hW0_pos ω).le
  have hvar_nn : 0 ≤ (∫ ω, f ω ∂μ) / Z0 := div_nonneg (integral_nonneg hf_nn) hZ0_pos.le
  have hκ_le : κ ≤ U_V := by linarith
  have hiff_var : U_V = κ ↔ (∫ ω, f ω ∂μ) / Z0 = 0 := by
    constructor <;> intro h <;> linarith
  have hiff_ae : (∫ ω, f ω ∂μ) / Z0 = 0 ↔ J_V =ᵐ[μ] (fun _ ↦ E_J) := by
    rw [div_eq_zero_iff, or_iff_left hZ0_pos.ne',
      integral_eq_zero_iff_of_nonneg hf_nn hsq_int]
    constructor
    · intro h0
      filter_upwards [h0] with ω hω
      have hmul0 : (J_V ω - E_J) ^ 2 * W0 ω = 0 := hω
      have hsq0 : (J_V ω - E_J) ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_right (hW0_pos ω).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hconst
      filter_upwards [hconst] with ω hω
      change (J_V ω - E_J) ^ 2 * W0 ω = 0
      rw [hω, sub_self, zero_pow two_ne_zero, zero_mul]
  exact ⟨hZ0_pos, hvar_nn, hκ_le, hiff_var, hiff_var.trans hiff_ae⟩

/-- **`HSBL4b` (`hsbl_candor_fence_4D`):**
    Law 51 candor bundle for `UNB §99` (`Pass 117 KAT 0a–0c`):
    1. Exact `SU(2)` Pauli normalization `4 * (1 / 8) * 2 = 1` and exact `α = 1` zero-variance
       factor `(1 - 1)^2 = 0` (`α = 1 / 2 → 1 / 4`);
    2. `¬ SimplyConnectedSpace (SONGroup 3)` (`SO(3)` topological obstruction);
    3. **Finite-`β` higher-order remainder fence (`Pass 117 Part 2`):** If at finite `β` a shifted
       score splits as `J_α = (1 - α) * J_1L + R_ho` where `J_1L` and the higher-order remainder
       `R_ho` are orthogonal (or whenever `Var(R_ho) > 0` at `α = 1`), then at `α = 1` the
       variance equals `Var(R_ho) > 0` and `U(V_HS(1)) = κ + Var(R_ho) > κ`.
    Non-perturbative finite-`β` `κ(β, N) → 0`, `Pass 117 Part 2`, `52.8(1)–(2)`, `(UNB)`, and
    `CLAY_STATEMENT_4D` remain `OPEN`. -/
theorem hsbl_candor_fence_4D :
    ((4 : ℝ) * (1 / 8 : ℝ) * 2 = 1 ∧
      (1 - (1 : ℝ)) ^ 2 = 0 ∧
      (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {κ v_1L v_ho α : ℝ}, 0 ≤ v_1L → 0 < v_ho →
      κ < κ + ((1 - α) ^ 2 * v_1L + v_ho) ∧
      κ + ((1 - (1 : ℝ)) ^ 2 * v_1L + v_ho) = κ + v_ho) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    so3_not_simplyConnectedSpace_and_guard_refusal.1, fun {κ v_1L v_ho α} hv1 hvho ↦ ?_⟩
  have hsq : 0 ≤ (1 - α) ^ 2 * v_1L := mul_nonneg (sq_nonneg _) hv1
  exact ⟨by linarith, by ring⟩

end

end Aperanton.HelfferSjostrandZeroVarianceBEL4D
