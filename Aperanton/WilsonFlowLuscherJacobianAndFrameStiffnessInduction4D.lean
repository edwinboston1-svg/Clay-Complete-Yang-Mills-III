/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
import Aperanton.IntraBlockFibreWeld4D

/-!
# Wilson-Flow Lüscher Jacobian & Frame Stiffness Induction (`WFSI1`–`WFSI4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 108
(staked at `9ba496ed36` strictly before any file of this module existed in `LEAN/`).

## What this file proves (Steps `4.1`–`4.2` of the Wilson-Flow Stiffness Induction, `#430`/`#437`)

1. **`WFSI1` (`pinnedPlaqWeight4D`, `pinnedWeightedWilsonDeficit4D`, `suNCasimirCF`,
   `pinnedLuscherJacobian_cancel_and_flowMonotone`):**
   Formalizes the exact finite-volume pinned interior-link plaquette multiplicity `w(p) ∈ {0..4}`,
   the weighted Wilson deficit `S~_wt(E_int, U) = ∑_p (w(p) / 4) * (1 - u_p(U))`, and the `SU(N)`
   fundamental Casimir `C_F(N) = (N² - 1) / (2 N)` (`4 C_F(2) = 3` on `SU(2)`, `4 C_F(3) = 16 / 3`
   on `SU(3)`). Proves via 1D Fundamental Theorem of Calculus the exact pinned Lüscher Jacobian
   factorization `exp(∫_0^τ Δ_int S(U_σ) dσ) = exp(τ C_F ∑ w(p)) * exp(-4 C_F ∫_0^τ S~_wt dσ)`,
   exact cancellation of the constant prefactor in every twist ratio `Z(θ) / Z(0)`, Wilson-flow
   action monotonicity `S(U_τ) ≤ S(U_0)`, and two-sided Jacobian exponent bounds
   `0 ≤ 4 C_F ∫_0^τ S~_wt ≤ 4 C_F τ S(U_0)`.
2. **`WFSI2` (`su2AdjointRotMatrix`, `su2AdjointDiff_exactNormSq_and_opNorm`,
   `flowedTransport_pathDependence_surfaceBound`):**
   Constructs the exact `3 × 3` Rodrigues adjoint rotation matrix `Ad_q ∈ SO(3)` of any unit
   quaternion `q = (a, v) ∈ S³`. Proves orthogonal isometry `‖Ad_q x‖² = ‖x‖²`, the exact
   squared-norm identity `‖(Ad_q - I_3) x‖² = 4 * ((1 - a²) * ‖x‖² - ⟨v, x⟩²)`, uniform operator
   norm `‖(Ad_q - I_3) x‖ ≤ 2 * √(1 - a²) * ‖x‖` with explicit sharp attainment (`∃ x ≠ 0`), and
   the telescoping `K`-plaquette surface path-dependence bound
   `‖((∏ Ad_{P_k}) - I_3) x‖ ≤ (∑_k 2 √(1 - u_k²)) ‖x‖ ≤ (2 √(2 K) √(∑_k (1 - u_k))) ‖x‖`.
3. **`WFSI3` (`cramerRao_stiffness_upper_and_flowedPullbackIBP`,
   `su2LinkRotationCommutator_and_abelianFoil`):**
   Proves on ANY probability space `(Ω, μ)` (instantiated on `linkHaar4D (SUNGroup 3)` in `Probe`
   and `Forged1`) the exact Cramér–Rao stiffness upper bound `(E3)`
   `κ ≤ U_bare - dO² / Var_μ(O)`, exact Lüscher constant cancellation in pushed-forward expectations
   `E_{c_τ W_τ}[O] = E_{W_τ}[O]`, and flowed-frame pullback Haar IBP `Cov_{μ_eff}(O, J_eff) =
   ∫ (L_V O) ∂μ_eff`. Proves the concrete `2 × 2` skew-Hermitian Pauli link-rotation commutator
   `[f • e_1, g • e_2] = (f * g) • e_3` (`frobNorm e_3 = 1 / √2 > 0`) contrasted with the `d = 1`
   (`4D U(1)`) zero-commutator foil `[X, Y] = 0`.
4. **`WFSI4` (`shellLoopSum_dimensionalCriticality_and_wfsiCandor`):**
   Proves the exact `3D/4D/5D` criticality separation of the 1-form loop-shell Riemann sum
   `S(d, N) = ∑_{m=1}^N (m / N)^{d - 5} * (1 / N)`: `N ≤ S(3, N)` (3D super-renormalizable),
   `S(4, N) = ∑_{m=1}^N m⁻¹ ≥ log(N + 1)` (4D logarithmic criticality), and `S(5, N) = 1` for all
   `N ≥ 1` (5D UV-dominated, zero IR growth), together with the `SO(3)` guard and `Law 51` candor.

## Attribution & Candor (`W = 0` on classical tools)

1D FTC, Rodrigues `SO(3)` quaternion algebra, Cauchy–Schwarz / Cramér–Rao inequalities, harmonic
series logarithmic lower bounds, and `2 × 2` Pauli commutators carry `W = 0`.

## What this file does not prove

* This file does **not** prove Steps `4.3`–`4.5` of the Wilson-Flow Stiffness Induction
  (non-perturbative intermediate-`β` decay of `E[S~(U_τ)]`, thick-ring cell Hessian and
  frame-derivative cancellation, or a non-perturbative variance lower bound driving `κ(β, N) → 0`
  across `N ~ ξ(β)`).
* **Reading Log `§62.62 (3)(a)–(c)` (`3eff60072b`) Candor Fence:** A stiffness bound on a pinned
  box is NOT `UnboundedCold (swapDefect4D …)`: BOTH `52.8(2)` (the flux-free neutral half) AND
  `52.8(3)` / `52.5` (the pinned-wall to periodic twist-ratio bridge) stand between `50.3` and the
  periodic swap defect; the per-octave stiffness drop IS the crossover itself and is NOT supplied
  here (bare-data softness is empty on rough fields `(H4)`, the single-layer wall Hessian `(H1)`
  does not reach deeper slices without the `(H2)` ladder leak `m_d`, and frame coherence over side
  `R` requires flowed plaquette density `O(1 / (β τ²))` at `τ ~ R²`, open at intermediate `β`).
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`WFSI1`): Exact Finite-Volume Pinned Lüscher Jacobian & Flow Monotonicity -/

/-- **`WFSI1a` (`pinnedPlaqWeight4D`):**
    Exact interior-link multiplicity `w(p) ∈ {0, 1, 2, 3, 4}` of a plaquette `p : Plaquette4D N`
    with respect to the dynamical interior link set `E_int : Finset (Link4D N)` (`w(p) = 4` on
    bulk plaquettes, `0` on boundary plaquettes, `1..3` on boundary-touching plaquettes). -/
def pinnedPlaqWeight4D
    {N : Fin 4 → ℕ} [DecidableEq (Link4D N)]
    (E_int : Finset (Link4D N)) (p : Plaquette4D N) : ℕ :=
  (if (p.1, p.2.1.1) ∈ E_int then 1 else 0) +
  (if (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ E_int then 1 else 0) +
  (if (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ E_int then 1 else 0) +
  (if (p.1, p.2.1.2) ∈ E_int then 1 else 0)

/-- **`WFSI1b` (`pinnedWeightedWilsonDeficit4D`):**
    Pinned weighted Wilson deficit
    `S~_wt(E_int, U) = ∑_p (w(p) / 4) * (1 - (1 / d) * Re Tr ρ(U_p))`
    entering the exact finite-volume Lüscher Jacobian `exp(-4 C_F ∫_0^τ S~_wt(U_σ) dσ)`. -/
def pinnedWeightedWilsonDeficit4D
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [DecidableEq (Link4D N)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (E_int : Finset (Link4D N)) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N,
    ((pinnedPlaqWeight4D E_int p : ℝ) / 4) *
      (1 - (1 / (d : ℝ)) * (Matrix.trace (F.rep.ρ (plaquetteHolonomy4D U p))).re)

/-- **`WFSI1c` (`suNCasimirCF`):**
    Fundamental quadratic Casimir `C_F(N) = (N² - 1) / (2 N)` for `SU(N)` (`4 C_F(2) = 3`,
    `4 C_F(3) = 16 / 3`). -/
def suNCasimirCF (N : ℕ) : ℝ :=
  (((N : ℝ) ^ 2) - 1) / (2 * (N : ℝ))

/-- **`WFSI1d` (`pinnedLuscherJacobian_cancel_and_flowMonotone`):**
    Exact finite-volume pinned Lüscher Jacobian factorization, constant cancellation, and
    Wilson-flow monotonicity (`Step 4.1`):
    1. Exact Casimir values `4 * C_F(2) = 3`, `4 * C_F(3) = 16 / 3`, and `w(p) ≤ 4`;
    2. Exact 1D-FTC factorization
       `exp(∫_0^τ (C_F * W_tot - 4 * C_F * S~_wt(σ)) dσ) =
         exp(τ * C_F * W_tot) * exp(-4 * C_F * ∫_0^τ S~_wt(σ) dσ)`,
       where the `U`-independent constant `exp(τ * C_F * W_tot) > 0` cancels identically in any
       twist ratio `Z(θ) / Z(0)`;
    3. Exact Wilson-flow action monotonicity: if `HasDerivAt S (-g σ) σ` on `uIcc 0 τ` (`0 ≤ τ`)
       with nonnegative dissipation `0 ≤ g σ`, then `S τ = S 0 - ∫_0^τ g ≤ S 0`, and if
       `0 ≤ S~_wt σ ≤ S σ` on `Icc 0 τ` and `0 ≤ C_F`, then
       `0 ≤ 4 * C_F * ∫_0^τ S~_wt ≤ 4 * C_F * τ * S 0`. -/
theorem pinnedLuscherJacobian_cancel_and_flowMonotone
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [DecidableEq (Link4D N)]
    (E_int : Finset (Link4D N))
    {C_F τ : ℝ} (hCF_nn : 0 ≤ C_F) (hτ_nn : 0 ≤ τ)
    (S g S_wt : ℝ → ℝ)
    (hS_deriv : ∀ σ ∈ Set.uIcc 0 τ, HasDerivAt S (-g σ) σ)
    (hg_int : IntervalIntegrable g volume 0 τ)
    (hg_nn : ∀ σ ∈ Set.Icc 0 τ, 0 ≤ g σ)
    (hSwt_int : IntervalIntegrable S_wt volume 0 τ)
    (hSwt_nn : ∀ σ ∈ Set.Icc 0 τ, 0 ≤ S_wt σ)
    (hSwt_le : ∀ σ ∈ Set.Icc 0 τ, S_wt σ ≤ S σ)
    (Z_num Z_den : ℝ) :
    let W_tot : ℝ := ∑ p : Plaquette4D N, (pinnedPlaqWeight4D E_int p : ℝ)
    let c_const : ℝ := Real.exp (τ * C_F * W_tot)
    (4 * suNCasimirCF 2 = 3 ∧ 4 * suNCasimirCF 3 = 16 / 3 ∧
      ∀ p : Plaquette4D N, pinnedPlaqWeight4D E_int p ≤ 4) ∧
    (0 < c_const ∧
      Real.exp (∫ σ in (0 : ℝ)..τ, (C_F * W_tot - 4 * C_F * S_wt σ)) =
        c_const * Real.exp (-(4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ)) ∧
      (c_const * Z_num) / (c_const * Z_den) = Z_num / Z_den) ∧
    (S τ = S 0 - ∫ σ in (0 : ℝ)..τ, g σ ∧ S τ ≤ S 0 ∧
      0 ≤ 4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ ∧
      4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ ≤ 4 * C_F * τ * S 0) := by
  dsimp only
  set W_tot : ℝ := ∑ p : Plaquette4D N, (pinnedPlaqWeight4D E_int p : ℝ)
  set c_const : ℝ := Real.exp (τ * C_F * W_tot)
  have hCF2 : 4 * suNCasimirCF 2 = 3 := by norm_num [suNCasimirCF]
  have hCF3 : 4 * suNCasimirCF 3 = 16 / 3 := by norm_num [suNCasimirCF]
  have hw_le : ∀ p : Plaquette4D N, pinnedPlaqWeight4D E_int p ≤ 4 := by
    intro p
    unfold pinnedPlaqWeight4D
    split_ifs <;> omega
  have hc_pos : 0 < c_const := Real.exp_pos _
  have hjac_eq : Real.exp (∫ σ in (0 : ℝ)..τ, (C_F * W_tot - 4 * C_F * S_wt σ)) =
      c_const * Real.exp (-(4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ)) := by
    have hint : (∫ σ in (0 : ℝ)..τ, (C_F * W_tot - 4 * C_F * S_wt σ)) =
        τ * C_F * W_tot + -(4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hSwt_int.const_mul (4 * C_F)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
        smul_eq_mul]
      ring
    rw [hint, Real.exp_add]
  have hcancel : (c_const * Z_num) / (c_const * Z_den) = Z_num / Z_den :=
    mul_div_mul_left Z_num Z_den hc_pos.ne'
  -- Wilson-flow action monotonicity on every sub-interval [0, s] ⊆ [0, τ]
  have hS_mono : ∀ s ∈ Set.Icc 0 τ, S s = S 0 - ∫ σ in (0 : ℝ)..s, g σ ∧ S s ≤ S 0 := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 τ := by
      rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hτ_nn]
      exact Set.Icc_subset_Icc_right hs.2
    have hg_sub : IntervalIntegrable g volume 0 s := hg_int.mono_set hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun σ hσ ↦ hS_deriv σ (hsub hσ)) hg_sub.neg
    rw [intervalIntegral.integral_neg] at hftc
    have hS_eq : S s = S 0 - ∫ σ in (0 : ℝ)..s, g σ := by linarith
    have hg_int_nn : 0 ≤ ∫ σ in (0 : ℝ)..s, g σ :=
      intervalIntegral.integral_nonneg hs.1 fun σ hσ ↦ hg_nn σ ⟨hσ.1, hσ.2.trans hs.2⟩
    exact ⟨hS_eq, by linarith⟩
  have hS_tau := hS_mono τ ⟨hτ_nn, le_rfl⟩
  have hSwt_int_nn : 0 ≤ ∫ σ in (0 : ℝ)..τ, S_wt σ :=
    intervalIntegral.integral_nonneg hτ_nn hSwt_nn
  have hSwt_int_le : (∫ σ in (0 : ℝ)..τ, S_wt σ) ≤ τ * S 0 := by
    have hmono := intervalIntegral.integral_mono_on hτ_nn hSwt_int intervalIntegrable_const
      fun σ hσ ↦ (hSwt_le σ hσ).trans (hS_mono σ hσ).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hlo : 0 ≤ 4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ := by positivity
  have hhi : 4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ ≤ 4 * C_F * τ * S 0 := by
    calc 4 * C_F * ∫ σ in (0 : ℝ)..τ, S_wt σ
        ≤ 4 * C_F * (τ * S 0) := mul_le_mul_of_nonneg_left hSwt_int_le (by positivity)
      _ = 4 * C_F * τ * S 0 := by ring
  exact ⟨⟨hCF2, hCF3, hw_le⟩, ⟨hc_pos, hjac_eq, hcancel⟩, ⟨hS_tau.1, hS_tau.2, hlo, hhi⟩⟩


/-! ## Section 2 (`WFSI2`): Exact `SU(2)` Adjoint Norm `‖Ad_q - I_3‖_op = 2 √(1 - u_q²)`
    & Flowed Parallel-Transport Path-Dependence Surface Bound -/

/-- **`WFSI2a` (`su2AdjointRotMatrix`):**
    Exact `3 × 3` Rodrigues adjoint rotation matrix `Ad_q ∈ SO(3)` of a quaternion
    `q = (a, v)` (`a : ℝ`, `v : Fin 3 → ℝ`) acting on `ℝ³ ≅ su(2)`:
    `(Ad_q x) = (a² - ‖v‖²) x + 2 ⟨v, x⟩ v + 2 a (v × x)`. -/
def su2AdjointRotMatrix (a : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![a ^ 2 + v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2, 2 * (v 0 * v 1 - a * v 2), 2 * (v 0 * v 2 + a * v 1)],
    ![2 * (v 0 * v 1 + a * v 2), a ^ 2 - v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2, 2 * (v 1 * v 2 - a * v 0)],
    ![2 * (v 0 * v 2 - a * v 1), 2 * (v 1 * v 2 + a * v 0), a ^ 2 - v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2]]

private lemma r3_norm_sq_add_le_wfsi (x y : Fin 3 → ℝ) :
    Real.sqrt ((x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2 + (x 2 + y 2) ^ 2) ≤
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
  have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  have hy : 0 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  have hcs : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have hdot_le : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 ≤
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq_rhs : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
      Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
        2 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) *
          Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) := by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    ring
  rw [← Real.sqrt_sq (by positivity :
      0 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2))]
  apply Real.sqrt_le_sqrt
  rw [hsq_rhs]
  linarith

/-- **`WFSI2b` (`su2AdjointDiff_exactNormSq_and_opNorm`):**
    Exact `SU(2)` adjoint operator-norm identity (`Step 4.2`): for every unit quaternion
    `q = (a, v)` (`a² + v₀² + v₁² + v₂² = 1`, `u_q = a = ½ Re Tr q`):
    1. Orthogonal isometry `‖Ad_q x‖² = ‖x‖²` for all `x : Fin 3 → ℝ`;
    2. Exact squared-norm identity
       `‖(Ad_q - I_3) x‖² = 4 * ((1 - a²) * ‖x‖² - (v₀ x₀ + v₁ x₁ + v₂ x₂)²)` for all `x`;
    3. Sharp upper bounds `‖(Ad_q - I_3) x‖ ≤ 2 * √(1 - a²) * ‖x‖ ≤ 2 * √(2 * (1 - a)) * ‖x‖`;
    4. Exact attainment: `∃ x : Fin 3 → ℝ, 0 < ‖x‖ ∧ ‖(Ad_q - I_3) x‖ = 2 * √(1 - a²) * ‖x‖`. -/
theorem su2AdjointDiff_exactNormSq_and_opNorm
    (a : ℝ) (v : Fin 3 → ℝ)
    (hunit : a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 1) :
    let A := su2AdjointRotMatrix a v
    (∀ x : Fin 3 → ℝ,
      (A *ᵥ x) 0 ^ 2 + (A *ᵥ x) 1 ^ 2 + (A *ᵥ x) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
    (∀ x : Fin 3 → ℝ,
      ((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2 =
        4 * ((1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
          (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2)) ∧
    (∀ x : Fin 3 → ℝ,
      Real.sqrt (((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2) ≤
        2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
      2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤
        2 * Real.sqrt (2 * (1 - a)) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ∧
    (∃ x : Fin 3 → ℝ,
      0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
      Real.sqrt (((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2) =
        2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
  dsimp only
  set A := su2AdjointRotMatrix a v
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 - a ^ 2 := by linarith
  have h1ma2_nn : 0 ≤ 1 - a ^ 2 := by
    have : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
    linarith
  have ha_le1 : a ≤ 1 := by nlinarith
  have ha_ge_m1 : -1 ≤ a := by nlinarith
  have hisom : ∀ x : Fin 3 → ℝ,
      (A *ᵥ x) 0 ^ 2 + (A *ᵥ x) 1 ^ 2 + (A *ᵥ x) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    have hpoly : (A *ᵥ x) 0 ^ 2 + (A *ᵥ x) 1 ^ 2 + (A *ᵥ x) 2 ^ 2 =
        (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp [A, su2AdjointRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hpoly, hunit, one_pow, one_mul]
  have hdiff_sq : ∀ x : Fin 3 → ℝ,
      ((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2 =
        4 * ((1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
          (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2) := by
    intro x
    have h1 : ((A - 1) *ᵥ x) 0 = (A *ᵥ x) 0 - x 0 := by
      simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    have h2 : ((A - 1) *ᵥ x) 1 = (A *ᵥ x) 1 - x 1 := by
      simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    have h3 : ((A - 1) *ᵥ x) 2 = (A *ᵥ x) 2 - x 2 := by
      simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1, h2, h3]
    have hpoly :
        (((a ^ 2 + v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) * x 0 +
            2 * (v 0 * v 1 - a * v 2) * x 1 + 2 * (v 0 * v 2 + a * v 1) * x 2) -
            (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) * x 0) ^ 2 +
        ((2 * (v 0 * v 1 + a * v 2) * x 0 +
            (a ^ 2 - v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) * x 1 + 2 * (v 1 * v 2 - a * v 0) * x 2) -
            (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) * x 1) ^ 2 +
        ((2 * (v 0 * v 2 - a * v 1) * x 0 + 2 * (v 1 * v 2 + a * v 0) * x 1 +
            (a ^ 2 - v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2) * x 2) -
            (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) * x 2) ^ 2 =
        4 * (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) *
          ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
            (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2) := by ring
    have heval : (A *ᵥ x) 0 - x 0 =
        ((a ^ 2 + v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) * x 0 +
          2 * (v 0 * v 1 - a * v 2) * x 1 + 2 * (v 0 * v 2 + a * v 1) * x 2) -
          (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) * x 0 := by
      rw [hunit, one_mul]
      simp [A, su2AdjointRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have heval1 : (A *ᵥ x) 1 - x 1 =
        (2 * (v 0 * v 1 + a * v 2) * x 0 +
          (a ^ 2 - v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) * x 1 + 2 * (v 1 * v 2 - a * v 0) * x 2) -
          (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) * x 1 := by
      rw [hunit, one_mul]
      simp [A, su2AdjointRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have heval2 : (A *ᵥ x) 2 - x 2 =
        (2 * (v 0 * v 2 - a * v 1) * x 0 + 2 * (v 1 * v 2 + a * v 0) * x 1 +
          (a ^ 2 - v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2) * x 2) -
          (a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) * x 2 := by
      rw [hunit, one_mul]
      simp [A, su2AdjointRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heval, heval1, heval2, hpoly, hunit, hv_sq]
    ring
  have hupper : ∀ x : Fin 3 → ℝ,
      Real.sqrt (((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2) ≤
        2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
      2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤
        2 * Real.sqrt (2 * (1 - a)) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    intro x
    have hle1 : Real.sqrt (((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2) ≤
        2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      rw [hdiff_sq x]
      have hsq : 4 * ((1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
            (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2) ≤
          4 * ((1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
        nlinarith [sq_nonneg (v 0 * x 0 + v 1 * x 1 + v 2 * x 2)]
      calc Real.sqrt (4 * ((1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
              (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2))
          ≤ Real.sqrt (4 * ((1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 4 * (Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul h1ma2_nn]
        _ = 2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
            have hs4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            rw [hs4]; ring
    have hle2 : 2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤
        2 * Real.sqrt (2 * (1 - a)) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      have h12 : 1 - a ^ 2 ≤ 2 * (1 - a) := by nlinarith
      have hrt : Real.sqrt (1 - a ^ 2) ≤ Real.sqrt (2 * (1 - a)) := Real.sqrt_le_sqrt h12
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrt (by norm_num)) (Real.sqrt_nonneg _)
    exact ⟨hle1, hle2⟩
  have hattain : ∃ x : Fin 3 → ℝ,
      0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
      Real.sqrt (((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2) =
        2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    have hbuild : ∀ (x : Fin 3 → ℝ), 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 →
        v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 →
        0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
        Real.sqrt (((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 + ((A - 1) *ᵥ x) 2 ^ 2) =
          2 * Real.sqrt (1 - a ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      intro x hx_pos hperp
      refine ⟨Real.sqrt_pos.mpr hx_pos, ?_⟩
      rw [hdiff_sq x, hperp, zero_pow two_ne_zero, sub_zero,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul h1ma2_nn]
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hs4]; ring
    by_cases h01 : v 0 = 0 ∧ v 1 = 0
    · refine ⟨![1, 0, 0], hbuild ![1, 0, 0] (by norm_num) ?_⟩
      simp [h01.1]
    · let x₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then -v 1 else if i = 1 then v 0 else 0
      refine ⟨x₀, hbuild x₀ ?_ ?_⟩
      · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra hc
          push Not at hc
          exact h01 hc
        have hx0 : x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2 = v 1 ^ 2 + v 0 ^ 2 := by
          simp [x₀]
        rw [hx0]
        rcases hne with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
      · simp [x₀]
        ring
  exact ⟨hisom, hdiff_sq, hupper, hattain⟩

private lemma list_prod_adjoint_isom_and_tele_wfsi :
    ∀ (L : List (ℝ × (Fin 3 → ℝ))),
      (∀ q ∈ L, q.1 ^ 2 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) = 1) →
      let M := (L.map (fun q ↦ su2AdjointRotMatrix q.1 q.2)).prod
      (∀ x : Fin 3 → ℝ,
        (M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2 + (M *ᵥ x) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
      (∀ x : Fin 3 → ℝ,
        Real.sqrt (((M - 1) *ᵥ x) 0 ^ 2 + ((M - 1) *ᵥ x) 1 ^ 2 + ((M - 1) *ᵥ x) 2 ^ 2) ≤
          (L.map (fun q ↦ 2 * Real.sqrt (1 - q.1 ^ 2))).sum *
            Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))
  | [], _ => by
      dsimp only
      refine ⟨fun x ↦ by simp, fun x ↦ by simp⟩
  | q :: tl, hmem => by
      dsimp only
      have hq : q.1 ^ 2 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) = 1 :=
        hmem q (List.mem_cons_self ..)
      have htl : ∀ r ∈ tl, r.1 ^ 2 + (r.2 0 ^ 2 + r.2 1 ^ 2 + r.2 2 ^ 2) = 1 :=
        fun r hr ↦ hmem r (List.mem_cons_of_mem q hr)
      have hQ := su2AdjointDiff_exactNormSq_and_opNorm q.1 q.2 hq
      have hIH := list_prod_adjoint_isom_and_tele_wfsi tl htl
      set A := su2AdjointRotMatrix q.1 q.2
      set B := (tl.map (fun r ↦ su2AdjointRotMatrix r.1 r.2)).prod
      have hisom : ∀ x : Fin 3 → ℝ,
          ((A * B) *ᵥ x) 0 ^ 2 + ((A * B) *ᵥ x) 1 ^ 2 + ((A * B) *ᵥ x) 2 ^ 2 =
            x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        intro x
        rw [← Matrix.mulVec_mulVec, hQ.1 (B *ᵥ x), hIH.1 x]
      have htele : ∀ x : Fin 3 → ℝ,
          Real.sqrt ((((A * B) - 1) *ᵥ x) 0 ^ 2 + (((A * B) - 1) *ᵥ x) 1 ^ 2 +
              (((A * B) - 1) *ᵥ x) 2 ^ 2) ≤
            (2 * Real.sqrt (1 - q.1 ^ 2) +
              (tl.map (fun r ↦ 2 * Real.sqrt (1 - r.1 ^ 2))).sum) *
              Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        intro x
        have hdecomp : ((A * B) - 1) *ᵥ x = A *ᵥ ((B - 1) *ᵥ x) + (A - 1) *ᵥ x := by
          simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
            ← Matrix.mulVec_mulVec]
          abel
        have htri :
            Real.sqrt ((((A * B) - 1) *ᵥ x) 0 ^ 2 + (((A * B) - 1) *ᵥ x) 1 ^ 2 +
                (((A * B) - 1) *ᵥ x) 2 ^ 2) ≤
              Real.sqrt ((A *ᵥ ((B - 1) *ᵥ x)) 0 ^ 2 + (A *ᵥ ((B - 1) *ᵥ x)) 1 ^ 2 +
                (A *ᵥ ((B - 1) *ᵥ x)) 2 ^ 2) +
              Real.sqrt (((A - 1) *ᵥ x) 0 ^ 2 + ((A - 1) *ᵥ x) 1 ^ 2 +
                ((A - 1) *ᵥ x) 2 ^ 2) := by
          rw [hdecomp]
          exact r3_norm_sq_add_le_wfsi (A *ᵥ ((B - 1) *ᵥ x)) ((A - 1) *ᵥ x)
        rw [hQ.1 ((B - 1) *ᵥ x)] at htri
        have h1 := (hQ.2.2.1 x).1
        have h2 := hIH.2 x
        linarith
      exact ⟨hisom, htele⟩

private lemma list_sum_ofFn_wfsi :
    ∀ {K : ℕ} (f : Fin K → ℝ), (List.ofFn f).sum = ∑ k : Fin K, f k
  | 0, _ => by simp
  | K + 1, f => by
      rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, list_sum_ofFn_wfsi]

/-- **`WFSI2c` (`flowedTransport_pathDependence_surfaceBound`):**
    Telescoping `K`-plaquette spanning-surface path-dependence bound for flowed parallel transport
    (`Step 4.2`): for ANY `K` unit-quaternion plaquette holonomies `P : Fin K → ℝ × (Fin 3 → ℝ)`
    with `M = (List.ofFn (fun k ↦ su2AdjointRotMatrix (P k).1 (P k).2)).prod`:
    `‖(M - I_3) x‖ ≤ (∑_k 2 √(1 - u_k²)) * ‖x‖ ≤ (2 * √(2 * K) * √(∑_k (1 - u_k))) * ‖x‖`.
    For a spanning surface of area `K ~ R²` with flowed deficit `1 - u_k ~ c / (β τ²)`, this gives
    scale-invariant `O(R² / (τ √β))` frame coherence at flow time `τ ~ R²`. -/
theorem flowedTransport_pathDependence_surfaceBound
    {K : ℕ} (P : Fin K → ℝ × (Fin 3 → ℝ))
    (hunit : ∀ k : Fin K, (P k).1 ^ 2 + ((P k).2 0 ^ 2 + (P k).2 1 ^ 2 + (P k).2 2 ^ 2) = 1)
    (x : Fin 3 → ℝ) :
    let M := (List.ofFn (fun k : Fin K ↦ su2AdjointRotMatrix (P k).1 (P k).2)).prod
    Real.sqrt (((M - 1) *ᵥ x) 0 ^ 2 + ((M - 1) *ᵥ x) 1 ^ 2 + ((M - 1) *ᵥ x) 2 ^ 2) ≤
      (∑ k : Fin K, 2 * Real.sqrt (1 - (P k).1 ^ 2)) *
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧
    (∑ k : Fin K, 2 * Real.sqrt (1 - (P k).1 ^ 2)) *
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤
      (2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt (∑ k : Fin K, (1 - (P k).1))) *
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  dsimp only
  have hL := list_prod_adjoint_isom_and_tele_wfsi (List.ofFn P) (by
    intro q hq
    rw [List.mem_ofFn] at hq
    rcases hq with ⟨k, rfl⟩
    exact hunit k)
  have hmap_prod :
      ((List.ofFn P).map (fun q ↦ su2AdjointRotMatrix q.1 q.2)).prod =
        (List.ofFn (fun k : Fin K ↦ su2AdjointRotMatrix (P k).1 (P k).2)).prod := by
    rw [List.map_ofFn]; rfl
  have hmap_sum :
      ((List.ofFn P).map (fun q ↦ 2 * Real.sqrt (1 - q.1 ^ 2))).sum =
        ∑ k : Fin K, 2 * Real.sqrt (1 - (P k).1 ^ 2) := by
    rw [List.map_ofFn, list_sum_ofFn_wfsi]; rfl
  have h1 := hL.2 x
  rw [hmap_prod, hmap_sum] at h1
  -- Cauchy-Schwarz across the K plaquettes
  have hdef_nn : ∀ k : Fin K, 0 ≤ 1 - (P k).1 := by
    intro k
    have hk := hunit k
    have : 0 ≤ (P k).2 0 ^ 2 + (P k).2 1 ^ 2 + (P k).2 2 ^ 2 := by positivity
    nlinarith
  have hsum_le :
      (∑ k : Fin K, 2 * Real.sqrt (1 - (P k).1 ^ 2)) ≤
        2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt (∑ k : Fin K, (1 - (P k).1)) := by
    have hstep1 : (∑ k : Fin K, 2 * Real.sqrt (1 - (P k).1 ^ 2)) ≤
        2 * Real.sqrt 2 * ∑ k : Fin K, Real.sqrt (1 - (P k).1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := hunit k
      have h12 : 1 - (P k).1 ^ 2 ≤ 2 * (1 - (P k).1) := by
        have : 0 ≤ (P k).2 0 ^ 2 + (P k).2 1 ^ 2 + (P k).2 2 ^ 2 := by positivity
        nlinarith
      calc 2 * Real.sqrt (1 - (P k).1 ^ 2)
          ≤ 2 * Real.sqrt (2 * (1 - (P k).1)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h12) (by norm_num)
        _ = 2 * Real.sqrt 2 * Real.sqrt (1 - (P k).1) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hcs_sq : (∑ k : Fin K, Real.sqrt (1 - (P k).1)) ^ 2 ≤
        (K : ℝ) * ∑ k : Fin K, (1 - (P k).1) := by
      have h := sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin K))) (f := fun k ↦ Real.sqrt (1 - (P k).1))
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have hsq_eq : (∑ k : Fin K, Real.sqrt (1 - (P k).1) ^ 2) = ∑ k : Fin K, (1 - (P k).1) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hdef_nn k)
      rwa [hsq_eq] at h
    have hcs : (∑ k : Fin K, Real.sqrt (1 - (P k).1)) ≤
        Real.sqrt (K : ℝ) * Real.sqrt (∑ k : Fin K, (1 - (P k).1)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg K)]
      exact Real.le_sqrt_of_sq_le hcs_sq
    calc (∑ k : Fin K, 2 * Real.sqrt (1 - (P k).1 ^ 2))
        ≤ 2 * Real.sqrt 2 * ∑ k : Fin K, Real.sqrt (1 - (P k).1) := hstep1
      _ ≤ 2 * Real.sqrt 2 * (Real.sqrt (K : ℝ) * Real.sqrt (∑ k : Fin K, (1 - (P k).1))) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt (∑ k : Fin K, (1 - (P k).1)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  exact ⟨h1, mul_le_mul_of_nonneg_right hsum_le (Real.sqrt_nonneg _)⟩


/-! ## Section 3 (`WFSI3`): Cramér–Rao Stiffness Inequality, Flowed-Frame Pullback IBP,
    & Concrete `SU(2)` vs `4D U(1)` Link-Rotation Commutator -/

/-- **`WFSI3a` (`cramerRao_stiffness_upper_and_flowedPullbackIBP`):**
    Exact Cramér–Rao stiffness upper bound `(E3)` and flowed-frame pullback IBP on ANY probability
    measure `μ` (instantiated directly on `linkHaar4D (SUNGroup 3)` in `Probe` and `Forged1`):
    1. **Cramér–Rao stiffness upper bound:** whenever `κ = U_bare - Var_μ(J_0)`,
       `dO = -Cov_μ(O, J_0)`, and `0 < Var_μ(O)`, we have `κ ≤ U_bare - dO² / Var_μ(O)`;
    2. **Exact Lüscher constant cancellation in pushed-forward expectations:** for any positive
       constant `0 < c_τ` and positive partition denominator `Z_τ ≠ 0`,
       `(∫ ω, O ω * (c_τ * W_τ ω) ∂μ) / (∫ ω, c_τ * W_τ ω ∂μ) =
         (∫ ω, O ω * W_τ ω ∂μ) / (∫ ω, W_τ ω ∂μ)`;
    3. **Flowed-frame pullback Haar IBP:** whenever `∫ J_eff ∂μ = 0` and
       `∫ O * J_eff ∂μ = ∫ L_V O ∂μ`, we have `Cov_μ(O, J_eff) = ∫ L_V O ∂μ`. -/
theorem cramerRao_stiffness_upper_and_flowedPullbackIBP
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (O J_0 J_eff L_V_O W_τ : Ω → ℝ)
    (hO_int : Integrable O μ) (hJ0_int : Integrable J_0 μ)
    (hO2_int : Integrable (fun ω ↦ (O ω) ^ 2) μ)
    (hJ02_int : Integrable (fun ω ↦ (J_0 ω) ^ 2) μ)
    (hOJ0_int : Integrable (fun ω ↦ O ω * J_0 ω) μ)
    (hJeff_int : Integrable J_eff μ)
    (hOJeff_int : Integrable (fun ω ↦ O ω * J_eff ω) μ)
    (hJeff_zero : ∫ ω, J_eff ω ∂μ = 0)
    (hIBP : ∫ ω, O ω * J_eff ω ∂μ = ∫ ω, L_V_O ω ∂μ)
    (U_bare κ dO : ℝ)
    (hBEL : κ = U_bare - ∫ ω, (J_0 ω - ∫ ω', J_0 ω' ∂μ) ^ 2 ∂μ)
    (hdO : dO = -(∫ ω, (O ω - ∫ ω', O ω' ∂μ) * (J_0 ω - ∫ ω', J_0 ω' ∂μ) ∂μ))
    (hVarO_pos : 0 < ∫ ω, (O ω - ∫ ω', O ω' ∂μ) ^ 2 ∂μ)
    {c_τ : ℝ} (hc_pos : 0 < c_τ) :
    let m_O := ∫ ω, O ω ∂μ
    let Var_O := ∫ ω, (O ω - m_O) ^ 2 ∂μ
    (κ ≤ U_bare - dO ^ 2 / Var_O ∧ U_bare - dO ^ 2 / Var_O ≤ U_bare) ∧
    ((∫ ω, O ω * (c_τ * W_τ ω) ∂μ) / (∫ ω, c_τ * W_τ ω ∂μ) =
      (∫ ω, O ω * W_τ ω ∂μ) / (∫ ω, W_τ ω ∂μ)) ∧
    (∫ ω, (O ω - m_O) * J_eff ω ∂μ = ∫ ω, L_V_O ω ∂μ) := by
  dsimp only
  set m_O := ∫ ω, O ω ∂μ
  set m_J := ∫ ω, J_0 ω ∂μ
  set Var_O := ∫ ω, (O ω - m_O) ^ 2 ∂μ
  set Var_J := ∫ ω, (J_0 ω - m_J) ^ 2 ∂μ
  set Cov_OJ := ∫ ω, (O ω - m_O) * (J_0 ω - m_J) ∂μ
  have hO_cent_int : Integrable (fun ω ↦ (O ω - m_O) ^ 2) μ := by
    have h : (fun ω ↦ (O ω - m_O) ^ 2) = fun ω ↦ (O ω) ^ 2 - (2 * m_O) * O ω + m_O ^ 2 := by
      ext ω; ring
    rw [h]
    exact (hO2_int.sub (hO_int.const_mul (2 * m_O))).add (integrable_const _)
  have hJ_cent_int : Integrable (fun ω ↦ (J_0 ω - m_J) ^ 2) μ := by
    have h : (fun ω ↦ (J_0 ω - m_J) ^ 2) = fun ω ↦ (J_0 ω) ^ 2 - (2 * m_J) * J_0 ω + m_J ^ 2 := by
      ext ω; ring
    rw [h]
    exact (hJ02_int.sub (hJ0_int.const_mul (2 * m_J))).add (integrable_const _)
  have hcross_int : Integrable (fun ω ↦ (O ω - m_O) * (J_0 ω - m_J)) μ := by
    have h : (fun ω ↦ (O ω - m_O) * (J_0 ω - m_J)) =
        fun ω ↦ O ω * J_0 ω - m_J * O ω - m_O * J_0 ω + m_O * m_J := by ext ω; ring
    rw [h]
    exact ((hOJ0_int.sub (hO_int.const_mul m_J)).sub (hJ0_int.const_mul m_O)).add
      (integrable_const _)
  -- Cauchy-Schwarz: Cov_OJ^2 ≤ Var_O * Var_J via E[(t(O - m_O) - (J_0 - m_J))^2] ≥ 0
  have hcs : Cov_OJ ^ 2 ≤ Var_O * Var_J := by
    set t := Cov_OJ / Var_O
    have hquad_nn : 0 ≤ ∫ ω, (t * (O ω - m_O) - (J_0 ω - m_J)) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (t * (O ω - m_O) - (J_0 ω - m_J)) ^ 2) =
        fun ω ↦ t ^ 2 * (O ω - m_O) ^ 2 - (2 * t) * ((O ω - m_O) * (J_0 ω - m_J)) +
          (J_0 ω - m_J) ^ 2 := by ext ω; ring
    have hi_q1 : Integrable
        (fun ω ↦ t ^ 2 * (O ω - m_O) ^ 2 - (2 * t) * ((O ω - m_O) * (J_0 ω - m_J))) μ :=
      (hO_cent_int.const_mul (t ^ 2)).sub (hcross_int.const_mul (2 * t))
    rw [hexp, integral_add hi_q1 hJ_cent_int,
      integral_sub (hO_cent_int.const_mul (t ^ 2)) (hcross_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hquad_nn
    have hfac : Var_O * (t ^ 2 * Var_O - 2 * t * Cov_OJ + Var_J) =
        Var_O * Var_J - Cov_OJ ^ 2 := by
      dsimp only [t]
      field_simp [hVarO_pos.ne']
      ring
    have hmul_nn : 0 ≤ Var_O * (t ^ 2 * Var_O - 2 * t * Cov_OJ + Var_J) :=
      mul_nonneg hVarO_pos.le hquad_nn
    linarith
  have hdO_sq : dO ^ 2 = Cov_OJ ^ 2 := by rw [hdO, neg_sq]
  have hdiv_le : dO ^ 2 / Var_O ≤ Var_J := by
    rw [hdO_sq, div_le_iff₀ hVarO_pos, mul_comm]
    exact hcs
  have hcr : κ ≤ U_bare - dO ^ 2 / Var_O := by linarith [hBEL, hdiv_le]
  have hle_bare : U_bare - dO ^ 2 / Var_O ≤ U_bare := by
    have hnn : 0 ≤ dO ^ 2 / Var_O := div_nonneg (sq_nonneg _) hVarO_pos.le
    linarith
  -- Luscher constant cancellation in pushed-forward expectation
  have hcancel : (∫ ω, O ω * (c_τ * W_τ ω) ∂μ) / (∫ ω, c_τ * W_τ ω ∂μ) =
      (∫ ω, O ω * W_τ ω ∂μ) / (∫ ω, W_τ ω ∂μ) := by
    have hnum : (fun ω ↦ O ω * (c_τ * W_τ ω)) = fun ω ↦ c_τ * (O ω * W_τ ω) := by ext ω; ring
    rw [hnum, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc_pos.ne']
  -- Flowed-frame pullback IBP
  have hibp_cov : ∫ ω, (O ω - m_O) * J_eff ω ∂μ = ∫ ω, L_V_O ω ∂μ := by
    have hfun : (fun ω ↦ (O ω - m_O) * J_eff ω) = fun ω ↦ O ω * J_eff ω - m_O * J_eff ω := by
      ext ω; ring
    rw [hfun, integral_sub hOJeff_int (hJeff_int.const_mul m_O), integral_const_mul, hJeff_zero,
      mul_zero, sub_zero, hIBP]
  exact ⟨⟨hcr, hle_bare⟩, hcancel, hibp_cov⟩

/-- **`WFSI3b` (`su2LinkRotationCommutator_and_abelianFoil`):**
    Concrete `SU(2)` vs `4D U(1)` link-rotation commutator separation (`F3`):
    1. On `SU(2)` (`2 × 2` skew-Hermitian traceless Pauli generators `e_a = -(i / 2) σ_a`),
       the pointwise link-rotation commutator satisfies
       `((f : ℂ) • e_1) * ((g : ℂ) • e_2) - ((g : ℂ) • e_2) * ((f : ℂ) • e_1) = ((f * g : ℂ) • e_3)`
       with `e_aᴴ = -e_a`, `Matrix.trace e_a = 0`, and `frobNorm e_3 = 1 / √2 > 0`;
    2. On `4D U(1)` (`d = 1`), every commutator vanishes identically (`X * Y - Y * X = 0`),
       yielding zero rotation-induction variance gain. -/
theorem su2LinkRotationCommutator_and_abelianFoil :
    (∃ e₁ e₂ e₃ : Matrix (Fin 2) (Fin 2) ℂ,
      e₁ᴴ = -e₁ ∧ e₂ᴴ = -e₂ ∧ e₃ᴴ = -e₃ ∧
      Matrix.trace e₁ = 0 ∧ Matrix.trace e₂ = 0 ∧ Matrix.trace e₃ = 0 ∧
      0 < frobNorm e₃ ∧ frobNorm e₃ ^ 2 = 1 / 2 ∧
      ∀ (f g : ℝ),
        ((f : ℂ) • e₁) * ((g : ℂ) • e₂) - ((g : ℂ) • e₂) * ((f : ℂ) • e₁) =
          (((f * g : ℝ) : ℂ) • e₃)) ∧
    (∀ X Y : Matrix (Fin 1) (Fin 1) ℂ, X * Y - Y * X = 0) := by
  let e₁ : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -(Complex.I / 2)], ![-(Complex.I / 2), 0]]
  let e₂ : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -(1 / 2 : ℂ)], ![(1 / 2 : ℂ), 0]]
  let e₃ : Matrix (Fin 2) (Fin 2) ℂ := ![![-(Complex.I / 2), 0], ![0, Complex.I / 2]]
  have fin2_cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have he1_sk : e₁ᴴ = -e₁ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₁]
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₁]; ring
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₁]; ring
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₁]
  have he2_sk : e₂ᴴ = -e₂ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      { rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₂] }
  have he3_sk : e₃ᴴ = -e₃ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₃]; ring
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₃]
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₃]
    · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]; simp [e₃]; ring
  have he1_tr : Matrix.trace e₁ = 0 := by
    simp [e₁, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have he2_tr : Matrix.trace e₂ = 0 := by
    simp [e₂, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have he3_tr : Matrix.trace e₃ = 0 := by
    simp [e₃, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have he3_inner : frobInner e₃ e₃ = 1 / 2 := by
    rw [frobInner_apply_sum]
    simp [e₃, Fin.sum_univ_two]
    norm_num
  have he3_pos : 0 < frobNorm e₃ := by
    unfold frobNorm
    rw [he3_inner]
    exact Real.sqrt_pos.mpr (by norm_num)
  have he3_sq : frobNorm e₃ ^ 2 = 1 / 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, he3_inner]
  have hcomm : ∀ (f g : ℝ),
      ((f : ℂ) • e₁) * ((g : ℂ) • e₂) - ((g : ℂ) • e₂) * ((f : ℂ) • e₁) =
        (((f * g : ℝ) : ℂ) • e₃) := by
    intro f g
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp [e₁, e₂, e₃]; ring
    · simp [e₁, e₂, e₃]
    · simp [e₁, e₂, e₃]
    · simp [e₁, e₂, e₃]; ring
  have hab : ∀ X Y : Matrix (Fin 1) (Fin 1) ℂ, X * Y - Y * X = 0 := by
    intro X Y
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    ring
  exact ⟨⟨e₁, e₂, e₃, he1_sk, he2_sk, he3_sk, he1_tr, he2_tr, he3_tr, he3_pos, he3_sq, hcomm⟩, hab⟩


/-! ## Section 4 (`WFSI4`): Exact `3D/4D/5D` Shell-Loop Criticality Separation & `Law 51` Candor -/

private lemma log_succ_le_harmonic_wfsi :
    ∀ N : ℕ, Real.log ((N : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 N, ((m : ℝ)⁻¹)
  | 0 => by simp
  | N + 1 => by
      have ih := log_succ_le_harmonic_wfsi N
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hstep : Real.log (((N : ℝ) + 2) / ((N : ℝ) + 1)) ≤ ((N : ℝ) + 1)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hN2_pos hN1_pos)
        have hsub : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = ((N : ℝ) + 1)⁻¹ := by
          field_simp [hN1_pos.ne']
          ring
        linarith
      rw [Real.log_div hN2_pos.ne' hN1_pos.ne'] at hstep
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc, not_and, not_le]
        intro _; omega
      rw [hIcc, Finset.sum_insert hnotmem]
      push_cast
      have hN11 : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
      rw [hN11]
      linarith

/-- **`WFSI4` (`shellLoopSum_dimensionalCriticality_and_wfsiCandor`):**
    Exact `3D / 4D / 5D` criticality separation of the 1-form loop-shell Riemann sum
    `S(d, N) = ∑_{m=1}^N ((m : ℝ) / N)^(d - 5) * (1 / N)` (`N ≥ 1`) entering the Wilson-flow
    pointwise link-rotation induction (`#430` Item 3):
    1. **`d = 3` (super-renormalizable):** `(N : ℝ) ≤ S(3, N)` (power-growing IR divergence);
    2. **`d = 4` (logarithmically critical):** `S(4, N) = ∑_{m=1}^N (m : ℝ)⁻¹` and
       `Real.log ((N : ℝ) + 1) ≤ S(4, N)`;
    3. **`d = 5` (UV-dominated, deconfinement):** `S(5, N) = 1` identically for every `N ≥ 1`
       (zero IR growth);
    4. Explicit `¬ SimplyConnectedSpace (SONGroup 3)` guard and `Law 51` / `§62.62 (3)(a)–(c)`
       candor fence: Steps `4.3`–`4.5` (per-octave drop = crossover itself; `(H2)` ladder leak
       `m_d`), `52.8(2)`, `52.8(3)` (`52.5`), `(UNB)`, and `CLAY_STATEMENT_4D` remain `OPEN`. -/
theorem shellLoopSum_dimensionalCriticality_and_wfsiCandor (N : ℕ) (hN : 1 ≤ N) :
    let S : ℕ → ℝ := fun d ↦
      ∑ m ∈ Finset.Icc 1 N, (((m : ℝ) / (N : ℝ)) ^ ((d : ℤ) - 5)) * (1 / (N : ℝ))
    ((N : ℝ) ≤ S 3) ∧
    (S 4 = ∑ m ∈ Finset.Icc 1 N, ((m : ℝ)⁻¹) ∧ Real.log ((N : ℝ) + 1) ≤ S 4) ∧
    (S 5 = 1) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  dsimp only
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS3 : (N : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N,
      (((m : ℝ) / (N : ℝ)) ^ ((3 : ℤ) - 5)) * (1 / (N : ℝ)) := by
    have hmem1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    have hterm_nn : ∀ m ∈ Finset.Icc 1 N,
        0 ≤ (((m : ℝ) / (N : ℝ)) ^ ((3 : ℤ) - 5)) * (1 / (N : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_nonneg (zpow_nonneg (div_nonneg hm_pos.le hNr_pos.le) _) (by positivity)
    have hsingle := Finset.single_le_sum hterm_nn hmem1
    have h1eq : ((((1 : ℕ) : ℝ) / (N : ℝ)) ^ ((3 : ℤ) - 5)) * (1 / (N : ℝ)) = (N : ℝ) := by
      have hexp : ((3 : ℤ) - 5) = -2 := by norm_num
      rw [Nat.cast_one, hexp, _root_.zpow_neg, zpow_two, one_div, _root_.mul_inv_rev,
        _root_.inv_inv, mul_assoc, mul_inv_cancel₀ hNr_pos.ne', mul_one]
    linarith
  have hS4_eq : (∑ m ∈ Finset.Icc 1 N,
      (((m : ℝ) / (N : ℝ)) ^ ((4 : ℤ) - 5)) * (1 / (N : ℝ))) =
      ∑ m ∈ Finset.Icc 1 N, ((m : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hexp : ((4 : ℤ) - 5) = -1 := by norm_num
    rw [hexp, _root_.zpow_neg_one]
    field_simp [hm_pos.ne', hNr_pos.ne']
  have hS4_log : Real.log ((N : ℝ) + 1) ≤
      ∑ m ∈ Finset.Icc 1 N, (((m : ℝ) / (N : ℝ)) ^ ((4 : ℤ) - 5)) * (1 / (N : ℝ)) := by
    rw [hS4_eq]
    exact log_succ_le_harmonic_wfsi N
  have hS5 : (∑ m ∈ Finset.Icc 1 N,
      (((m : ℝ) / (N : ℝ)) ^ ((5 : ℤ) - 5)) * (1 / (N : ℝ))) = 1 := by
    have hexp : ((5 : ℤ) - 5) = 0 := by norm_num
    simp_rw [hexp, zpow_zero, one_mul]
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : N + 1 - 1 = N := by omega
    rw [hcard]
    field_simp [hNr_pos.ne']
  exact ⟨hS3, ⟨hS4_eq, hS4_log⟩, hS5, so3_not_simplyConnectedSpace_and_guard_refusal.1⟩

end

end Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D
