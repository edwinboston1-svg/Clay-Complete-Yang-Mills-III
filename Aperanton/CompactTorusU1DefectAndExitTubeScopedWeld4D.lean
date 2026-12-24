/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
import Aperanton.IntraBlockFibreWeld4D

/-!
# Compact-Torus `4D U(1)` Zero-Mode OS Defect & Exit-Tube Corridor-Scoped Weld (`CTEW1`–`CTEW4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 84
(staked at `98f8a4eda5` strictly before any file of this module existed in `LEAN/`).

## What this file proves

1. **`CTEW1` (`periodicRingGaussianKernel`, `periodicRingGaussianKernel_closedForm`,
   `u1ZeroModePartition1D`, `u1ZeroMode_os_defect_exact_4D`):**
   Answers `Reading Log §62.42 (2)` & Dispatch `#313 (1A)` / Pass 92F (`#315 (2)`): defines the
   recursive `T`-step `1D` periodic Gaussian ring convolution integral and proves by induction via
   Mathlib's `integral_gaussian` its exact closed form
   `(sqrt (2 π / β)) ^ (T - 1) / sqrt T * exp (-(β / (2 T)) * (y - x) ^ 2)`. Combining the compact
   spatial-holonomy factor `sqrt L` and Haar normalization `(2 π) ^ (-(T - 1))` proves the exact
   `3`-direction compact-torus `4D U(1)` zero-mode OS kernel defect
   `log ((Z_zero(T)^3)^2 / Z_zero(2 T)^3) = (3 / 2) * log (4 * π * β * L / T)`.
2. **`CTEW2` (`u1LatticePhotonDispersion3D`, `u1OscillatorDefect1Mode`,
   `u1OscillatorDefect1Mode_eq_logCoth_pos`, `u1CompactTorusOSDefect4D`,
   `u1CompactTorusOSDefect4D_decomposition_and_unbounded`):**
   Proves the exact `1`-mode periodic oscillator identity `= log (cosh (ω T / 2) / sinh (ω T / 2))`
   and strict positivity for `T ≥ 1, ω > 0`; defines the full weak-coupling Gaussian compact-torus
   `4D U(1)` OS defect `u1CompactTorusOSDefect4D T L β` with exact lattice dispersion
   `ω(p) = 2 * log (s + sqrt (s^2 + 1))` (`sinh (ω(p) / 2) = s`); proves the exact
   nonnegative oscillator + `(3 / 2) * log (4 * π * β * L / T)` decomposition, the exact `β`-slope
   difference `(3 / 2) * log (β₂ / β₁)`, strict exceedance of the cold bar `1 / 80` on `T × (2 T)^3`
   for all `β ≥ 1 / (4 * π)`, and unbounded logarithmic divergence as `β → ∞`.
3. **`CTEW3` (`generalRangeExit_first_crossing_in_corridor`,
   `exitTube_scoped_unboundedCold_of_firstCrossing`):**
   Compiles and kernel-verifies `Reading Log §62.41 (2)` & `§62.42 (2b)` and Dispatch
   `#305` / `#313 (1B)` / `#315 (1)` without editing frozen
   `EvenParityJacobianAndFirstCrossingWeld4D.lean` and without hardcoding any `β_A ≤ 0` cone
   (refuted for covariant smeared `Q_Bal` by Pass 97): preserves any corridor predicate `InCorridor`
   along `hstep_tube` from bare-Wilson (`Φ_loc = 0, c_rect = 0, sharpnesses = []`) to first
   crossing `T_m`, and proves `UnboundedCold` for `swapDefect4D` and `cubicDefect` from a
   Poincaré hypothesis `hwin_poinc_corridor` scoped ONLY to reachable exit-tube records `T`
   satisfying `InGeneralRangeCoupledExitTube ... T ∧ InCorridor M₀ T`.
4. **`CTEW4` (`singleSiteAdjointPatch4D`, `bcStar_in_ball_and_corridor_strictly_weaker_4D`,
   `ctew_candor_fence_4D`):**
   Constructs the centered 6-plaquette single-site adjoint patch `singleSiteAdjointPatch4D`
   on `PatchLinkIdx r₀ → G` (`2 ≤ r₀`), proving `Continuous`, `IsPatchGaugeInvariant`, and tight
   sup-norm `≤ 4 * |β_A|` attained at `P ≡ 1` (hence `18 / 5 = 3.6` at `#9 BC*` `β_A = 9 / 10`,
   placing `#9 BC*` inside the full `B_Φ`-ball whenever `18 / 5 ≤ B_Φ`, i.e., `9 / 40 ≤ B_site` for
   `B_Φ = 16 * B_site`); proves `EPFC4`'s full-ball `hwin_poinc` strictly implies `CTEW3`'s
   corridor-scoped `hwin_poinc_corridor` while corridors omitting `#9 BC*` avoid that full-ball
   obstruction without hardcoding any `β_A ≤ 0` cone; and records the Law 51 candor fence.

## Attribution & Candor (`W = 0` on classical tools)

1D Gaussian path-integral convolution, periodic harmonic oscillator determinant ratios, and
hypothesis scoping carry `W = 0`.

## What this file does not prove

* `CTEW1`–`CTEW2` prove properties of the closed-form Gaussian ring / periodic oscillator functions
  (`periodicRingGaussianKernel`, `u1ZeroModePartition1D`, `u1CompactTorusOSDefect4D`). Linking
  `swapDefect4D` of the compact circle `U(1)` carrier to this Gaussian formula (bounding `O(1 / β)`
  cosine/monopole corrections) is not proved here. Moreover, per `Reading Log §62.44 (2)`, the
  `U(1)` by-halves split does not carry to `SU(2)`: in `SU(2)` the flux channel is bounded by
  `2 log 8`, so `(3 / 2) log β + log log β` lives inside the neutral half (`52.8(2)`).
* Scoping `hwin_poinc_corridor` to reachable exit-tube records `T` removes the `#9 BC*` full-ball
  falsification of `EPFC4` without hardcoding any `β_A ≤ 0` cone (and Dispatch `#320` notes that
  even `a = ∞` `4D SU(2)` at `β = 2.25` has `B_site = 0.349 > 0.225`, confirming corridor scoping
  is mandatory; `c_rect < 0` has 2-slice rather than 1-slice OS RP), but proving both `hstep_tube`
  and the corridor Poincaré lower bound `γ₀ > 0` across the crossover window (`52.8(2)`) remain
  open.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`CTEW1`): Exact 1D Gaussian Ring Convolution & `4D U(1)` Zero-Mode OS Defect -/

/-- Recursive `T`-step `1D` periodic Gaussian ring convolution kernel at inverse coupling `β`:
    for `T = 1`, `K_1(x, y) = exp(-(β / 2) * (y - x)^2)`, and for `T = n + 2`,
    `K_{n+2}(x, y) = ∫_ℝ K_{n+1}(x, z) * exp(-(β / 2) * (y - z)^2) dz`. -/
def periodicRingGaussianKernel (β : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, x, y => Real.exp (-(β / 2) * (y - x) ^ 2)
  | n + 2, x, y =>
      ∫ z : ℝ, periodicRingGaussianKernel β (n + 1) x z * Real.exp (-(β / 2) * (y - z) ^ 2)

private lemma gaussian_step_algebra_ctew {β m : ℝ} (hm : 0 < m) (x y z : ℝ) :
    -(β / (2 * m)) * (z - x) ^ 2 + -(β / 2) * (y - z) ^ 2 =
      -(β * (m + 1) / (2 * m)) * (z - (x + m * y) / (m + 1)) ^ 2 +
        -(β / (2 * (m + 1))) * (y - x) ^ 2 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hm1_ne : m + 1 ≠ 0 := by linarith
  field_simp [hm_ne, hm1_ne]
  ring

/-- **`CTEW1a` (`periodicRingGaussianKernel_closedForm`):**
    Exact `T`-step Gaussian convolution identity proved by induction via Mathlib's
    `integral_gaussian`: for every `T ≥ 1`, `β > 0`, and `x, y : ℝ`,
    `K_T(x, y) = (sqrt (2 π / β))^(T - 1) / sqrt T * exp(-(β / (2 T)) * (y - x)^2)`. -/
theorem periodicRingGaussianKernel_closedForm
    {β : ℝ} (hβ : 0 < β) :
    ∀ {T : ℕ}, 1 ≤ T → ∀ x y : ℝ,
      periodicRingGaussianKernel β T x y =
        (Real.sqrt (2 * Real.pi / β)) ^ (T - 1) / Real.sqrt (T : ℝ) *
          Real.exp (-(β / (2 * (T : ℝ))) * (y - x) ^ 2)
  | 0, hT, _, _ => by omega
  | 1, _, x, y => by
      simp [periodicRingGaussianKernel]
  | n + 2, _, x, y => by
      let m : ℕ := n + 1
      have hm_ge1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) := by linarith
      have hcast : ((n + 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by
        dsimp [m]
        push_cast
        ring
      have hih : ∀ z : ℝ, periodicRingGaussianKernel β m x z =
          (Real.sqrt (2 * Real.pi / β)) ^ (m - 1) / Real.sqrt (m : ℝ) *
            Real.exp (-(β / (2 * (m : ℝ))) * (z - x) ^ 2) :=
        fun z ↦ periodicRingGaussianKernel_closedForm hβ hm_ge1 x z
      let C_m : ℝ := (Real.sqrt (2 * Real.pi / β)) ^ (m - 1) / Real.sqrt (m : ℝ)
      let E_xy : ℝ := Real.exp (-(β / (2 * ((m : ℝ) + 1))) * (y - x) ^ 2)
      let a : ℝ := β * ((m : ℝ) + 1) / (2 * (m : ℝ))
      let z0 : ℝ := (x + (m : ℝ) * y) / ((m : ℝ) + 1)
      have hint_eq :
          periodicRingGaussianKernel β (n + 2) x y =
            ∫ z : ℝ, (C_m * E_xy) * Real.exp (-a * (z - z0) ^ 2) := by
        change (∫ z : ℝ, periodicRingGaussianKernel β m x z *
          Real.exp (-(β / 2) * (y - z) ^ 2)) = _
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        change periodicRingGaussianKernel β m x z * Real.exp (-(β / 2) * (y - z) ^ 2) =
          (C_m * E_xy) * Real.exp (-a * (z - z0) ^ 2)
        rw [hih z]
        dsimp only [C_m, E_xy, a, z0]
        rw [mul_assoc, ← Real.exp_add, gaussian_step_algebra_ctew hm_pos x y z, Real.exp_add]
        ring
      rw [hint_eq, integral_const_mul,
        integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) z0,
        integral_gaussian a]
      have hsqrt_a :
          Real.sqrt (Real.pi / a) =
            Real.sqrt (2 * Real.pi / β) * Real.sqrt (m : ℝ) / Real.sqrt ((m : ℝ) + 1) := by
        have harg : Real.pi / a = (2 * Real.pi / β) * ((m : ℝ) / ((m : ℝ) + 1)) := by
          dsimp [a]
          have hβ_ne : β ≠ 0 := hβ.ne'
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          have hm1_ne : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
          field_simp [hβ_ne, hm_ne, hm1_ne]
        rw [harg, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi / β),
          Real.sqrt_div hm_pos.le ((m : ℝ) + 1)]
        ring
      rw [hsqrt_a, hcast]
      have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hpow : (Real.sqrt (2 * Real.pi / β)) ^ (m - 1) * Real.sqrt (2 * Real.pi / β) =
          (Real.sqrt (2 * Real.pi / β)) ^ (n + 1) := by
        have hm1 : m - 1 = n := by omega
        rw [hm1, pow_succ]
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub]
      dsimp only [C_m, E_xy]
      calc ((Real.sqrt (2 * Real.pi / β)) ^ (m - 1) / Real.sqrt (m : ℝ) *
              Real.exp (-(β / (2 * ((m : ℝ) + 1))) * (y - x) ^ 2)) *
              (Real.sqrt (2 * Real.pi / β) * Real.sqrt (m : ℝ) / Real.sqrt ((m : ℝ) + 1))
          = ((Real.sqrt (2 * Real.pi / β)) ^ (m - 1) * Real.sqrt (2 * Real.pi / β)) *
              (Real.sqrt (m : ℝ) / Real.sqrt (m : ℝ)) / Real.sqrt ((m : ℝ) + 1) *
              Real.exp (-(β / (2 * ((m : ℝ) + 1))) * (y - x) ^ 2) := by ring
        _ = (Real.sqrt (2 * Real.pi / β)) ^ (n + 1) / Real.sqrt ((m : ℝ) + 1) *
              Real.exp (-(β / (2 * ((m : ℝ) + 1))) * (y - x) ^ 2) := by
            rw [hpow, div_self hsm_ne, mul_one]

/-- Single-direction compact-torus `4D U(1)` spatial-holonomy zero-mode partition factor on
    `T × L^3` at inverse coupling `β`: compact spatial-holonomy volume `sqrt L` times Haar
    normalization `(2 π) ^ (-(T - 1))` times the closed periodic ring integral `K_T(0, 0)`. -/
def u1ZeroModePartition1D (T L : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (L : ℝ) * ((2 * Real.pi) ^ (T - 1))⁻¹ * periodicRingGaussianKernel β T 0 0

private lemma u1ZeroModePartition1D_closed_ctew
    {T L : ℕ} (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    u1ZeroModePartition1D T L β =
      Real.sqrt ((L : ℝ) / (T : ℝ)) / (Real.sqrt (2 * Real.pi * β)) ^ (T - 1) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbase : Real.sqrt (2 * Real.pi / β) / (2 * Real.pi) =
      1 / Real.sqrt (2 * Real.pi * β) := by
    have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hs2 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    rw [Real.sqrt_div hpi_pos.le β, Real.sqrt_mul hpi_pos.le β]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt hpi_pos.le
    calc Real.sqrt (2 * Real.pi) / Real.sqrt β / (2 * Real.pi)
        = Real.sqrt (2 * Real.pi) / Real.sqrt β /
            (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by rw [hsq]
      _ = 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt β) := by field_simp [hs1, hs2]
  unfold u1ZeroModePartition1D
  rw [periodicRingGaussianKernel_closedForm hβ hT 0 0]
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]
  have hdiv_pow :
      ((2 * Real.pi) ^ (T - 1))⁻¹ * (Real.sqrt (2 * Real.pi / β)) ^ (T - 1) =
        ((Real.sqrt (2 * Real.pi * β)) ^ (T - 1))⁻¹ := by
    rw [mul_comm, ← div_eq_mul_inv, ← div_pow, hbase, one_div, inv_pow]
  rw [Real.sqrt_div (Nat.cast_nonneg L) (T : ℝ)]
  calc Real.sqrt (L : ℝ) * ((2 * Real.pi) ^ (T - 1))⁻¹ *
          ((Real.sqrt (2 * Real.pi / β)) ^ (T - 1) / Real.sqrt (T : ℝ))
      = (Real.sqrt (L : ℝ) / Real.sqrt (T : ℝ)) *
          (((2 * Real.pi) ^ (T - 1))⁻¹ * (Real.sqrt (2 * Real.pi / β)) ^ (T - 1)) := by ring
    _ = Real.sqrt (L : ℝ) / Real.sqrt (T : ℝ) / (Real.sqrt (2 * Real.pi * β)) ^ (T - 1) := by
        rw [hdiv_pow]
        exact (div_eq_mul_inv _ _).symm

/-- **`CTEW1b` (`u1ZeroMode_os_defect_exact_4D`):**
    Exact compact-torus `4D U(1)` `3`-direction spatial-holonomy zero-mode OS kernel defect on
    `T × L^3` vs `(2 T) × L^3`:
    `log ((Z_zero(T)^3)^2 / Z_zero(2 T)^3) = (3 / 2) * log (4 * π * β * L / T)`. -/
theorem u1ZeroMode_os_defect_exact_4D
    {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L) {β : ℝ} (hβ : 0 < β) :
    0 < u1ZeroModePartition1D T L β ∧
    0 < u1ZeroModePartition1D (2 * T) L β ∧
    u1ZeroModePartition1D T L β =
      Real.sqrt ((L : ℝ) / (T : ℝ)) / (Real.sqrt (2 * Real.pi * β)) ^ (T - 1) ∧
    Real.log (((u1ZeroModePartition1D T L β) ^ 3) ^ 2 /
      (u1ZeroModePartition1D (2 * T) L β) ^ 3) =
      (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) := by
  have h2T : 1 ≤ 2 * T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h2T_cast : ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) := by push_cast; ring
  have hZ1 := u1ZeroModePartition1D_closed_ctew hT hβ (L := L)
  have hZ2 := u1ZeroModePartition1D_closed_ctew h2T hβ (L := L)
  have hZ1_pos : 0 < u1ZeroModePartition1D T L β := by
    rw [hZ1]
    exact div_pos (Real.sqrt_pos.mpr (div_pos hL_pos hT_pos))
      (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)
  have hZ2_pos : 0 < u1ZeroModePartition1D (2 * T) L β := by
    rw [hZ2]
    have h2T_pos : (0 : ℝ) < ((2 * T : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * T)
    exact div_pos (Real.sqrt_pos.mpr (div_pos hL_pos h2T_pos))
      (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)
  refine ⟨hZ1_pos, hZ2_pos, hZ1, ?_⟩
  let A : ℝ := Real.sqrt (2 * Real.pi * β)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA_sq : A ^ 2 = 2 * Real.pi * β := Real.sq_sqrt (by positivity)
  have hexp_eq : 2 * T - 1 = 2 * (T - 1) + 1 := by omega
  have hratio_1d :
      (u1ZeroModePartition1D T L β) ^ 2 / u1ZeroModePartition1D (2 * T) L β =
        Real.sqrt (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) := by
    rw [hZ1, hZ2, h2T_cast]
    change (Real.sqrt ((L : ℝ) / (T : ℝ)) / A ^ (T - 1)) ^ 2 /
        (Real.sqrt ((L : ℝ) / (2 * (T : ℝ))) / A ^ (2 * T - 1)) = _
    rw [div_pow, Real.sq_sqrt (div_nonneg hL_pos.le hT_pos.le), ← pow_mul, mul_comm (T - 1) 2,
      hexp_eq, pow_succ]
    have hpow_ne : A ^ (2 * (T - 1)) ≠ 0 := (pow_pos hA_pos _).ne'
    have hsq_lt : Real.sqrt ((L : ℝ) / (2 * (T : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hLHS_pos : 0 ≤ ((L : ℝ) / (T : ℝ) / A ^ (2 * (T - 1))) /
        (Real.sqrt ((L : ℝ) / (2 * (T : ℝ))) / (A ^ (2 * (T - 1)) * A)) := by positivity
    have hsq_eq : (((L : ℝ) / (T : ℝ) / A ^ (2 * (T - 1))) /
        (Real.sqrt ((L : ℝ) / (2 * (T : ℝ))) / (A ^ (2 * (T - 1)) * A))) ^ 2 =
        4 * Real.pi * β * (L : ℝ) / (T : ℝ) := by
      have hsimp : ((L : ℝ) / (T : ℝ) / A ^ (2 * (T - 1))) /
          (Real.sqrt ((L : ℝ) / (2 * (T : ℝ))) / (A ^ (2 * (T - 1)) * A)) =
          ((L : ℝ) / (T : ℝ)) * A / Real.sqrt ((L : ℝ) / (2 * (T : ℝ))) := by
        field_simp [hpow_ne, hsq_lt, hT_pos.ne']
      rw [hsimp, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (L : ℝ) / (2 * (T : ℝ))),
        hA_sq]
      field_simp [hT_pos.ne', hL_pos.ne']
      ring
    rw [← Real.sqrt_sq hLHS_pos, hsq_eq]
  have h3d :
      ((u1ZeroModePartition1D T L β) ^ 3) ^ 2 / (u1ZeroModePartition1D (2 * T) L β) ^ 3 =
        ((u1ZeroModePartition1D T L β) ^ 2 / u1ZeroModePartition1D (2 * T) L β) ^ 3 := by
    rw [div_pow, ← pow_mul, ← pow_mul]
  rw [h3d, hratio_1d, Real.log_pow, Real.log_sqrt (by positivity)]
  push_cast
  ring

/-! ## Section 2 (`CTEW2`): Exact 1-Mode Oscillator Identity & Full `4D U(1)` Torus OS Defect -/

/-- Exact `3D` spatial lattice photon dispersion on a periodic cube of side `L`:
    `ω(p) = 2 * arsinh (sqrt (∑_j sin²(π p_j / L))) = 2 * log (s + sqrt (s^2 + 1))`. -/
def u1LatticePhotonDispersion3D (L : ℕ) (p : Fin 3 → Fin L) : ℝ :=
  let s := Real.sqrt (∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2)
  2 * Real.log (s + Real.sqrt (s ^ 2 + 1))

private lemma sinh_half_u1LatticePhotonDispersion3D_ctew (L : ℕ) (p : Fin 3 → Fin L) :
    Real.sinh (u1LatticePhotonDispersion3D L p / 2) =
      Real.sqrt (∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2) := by
  set s := Real.sqrt (∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hrad_pos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < s + Real.sqrt (s ^ 2 + 1) := by linarith
  have hdiff_mul :
      (s + Real.sqrt (s ^ 2 + 1)) * (Real.sqrt (s ^ 2 + 1) - s) = 1 := by
    have hsq : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
    nlinarith
  have hinv : (s + Real.sqrt (s ^ 2 + 1))⁻¹ = Real.sqrt (s ^ 2 + 1) - s :=
    mul_left_cancel₀ hsum_pos.ne' (by rw [mul_inv_cancel₀ hsum_pos.ne', hdiff_mul])
  have hhalf : u1LatticePhotonDispersion3D L p / 2 = Real.log (s + Real.sqrt (s ^ 2 + 1)) := by
    unfold u1LatticePhotonDispersion3D
    dsimp only
    ring
  rw [hhalf, Real.sinh_eq, Real.exp_neg, Real.exp_log hsum_pos, hinv]
  ring

private lemma u1LatticePhotonDispersion3D_pos_of_ne_zero_ctew
    {L : ℕ} {p : Fin 3 → Fin L} (hp : ∃ j : Fin 3, (p j).val ≠ 0) :
    0 < u1LatticePhotonDispersion3D L p := by
  rcases hp with ⟨j₀, hj₀⟩
  have hj_lt : (p j₀).val < L := (p j₀).isLt
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hj_pos : (0 : ℝ) < ((p j₀).val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj₀)
  have harg_pos : 0 < Real.pi * ((p j₀).val : ℝ) / (L : ℝ) := by positivity
  have harg_lt : Real.pi * ((p j₀).val : ℝ) / (L : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hL_pos]
    have hlt_cast : ((p j₀).val : ℝ) < (L : ℝ) := by exact_mod_cast hj_lt
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * ((p j₀).val : ℝ) / (L : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hsum_pos : 0 < ∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2 := by
    have hle : Real.sin (Real.pi * ((p j₀ : ℕ) : ℝ) / (L : ℝ)) ^ 2 ≤
        ∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin 3 ↦ Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    have hsq_pos : 0 < Real.sin (Real.pi * ((p j₀ : ℕ) : ℝ) / (L : ℝ)) ^ 2 := sq_pos_of_pos hsin_pos
    linarith
  set s := Real.sqrt (∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
  have hgt1 : 1 < s + Real.sqrt (s ^ 2 + 1) := by
    have hge1 : 1 ≤ Real.sqrt (s ^ 2 + 1) := by
      have h1 : Real.sqrt 1 ≤ Real.sqrt (s ^ 2 + 1) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
      rwa [Real.sqrt_one] at h1
    linarith
  unfold u1LatticePhotonDispersion3D
  dsimp only
  exact mul_pos two_pos (Real.log_pos hgt1)

/-- Single-mode periodic harmonic oscillator OS kernel defect at temporal extent `T` and energy `ω`:
    `2 * log (1 / (2 * sinh (ω T / 2))) - log (1 / (2 * sinh (ω T)))`. -/
def u1OscillatorDefect1Mode (T : ℕ) (ω : ℝ) : ℝ :=
  2 * Real.log (1 / (2 * Real.sinh (ω * (T : ℝ) / 2))) -
    Real.log (1 / (2 * Real.sinh (ω * (T : ℝ))))

private lemma sinh_two_mul_ctew (u : ℝ) :
    Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, two_mul, Real.exp_add,
    neg_add, Real.exp_add]
  ring

private lemma sinh_lt_cosh_ctew (u : ℝ) : Real.sinh u < Real.cosh u := by
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

private lemma sinh_pos_of_pos_ctew {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- **`CTEW2a` (`u1OscillatorDefect1Mode_eq_logCoth_pos`):**
    Exact `1`-mode periodic harmonic oscillator OS defect identity and strict positivity:
    for all `T ≥ 1` and `ω > 0`,
    `u1OscillatorDefect1Mode T ω = log (cosh (ω T / 2) / sinh (ω T / 2)) > 0`. -/
theorem u1OscillatorDefect1Mode_eq_logCoth_pos
    {T : ℕ} (hT : 1 ≤ T) {ω : ℝ} (hω : 0 < ω) :
    u1OscillatorDefect1Mode T ω =
      Real.log (Real.cosh (ω * (T : ℝ) / 2) / Real.sinh (ω * (T : ℝ) / 2)) ∧
    0 < u1OscillatorDefect1Mode T ω := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let u : ℝ := ω * (T : ℝ) / 2
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h2u : ω * (T : ℝ) = 2 * u := by dsimp [u]; ring
  have hsh_pos : 0 < Real.sinh u := sinh_pos_of_pos_ctew hu_pos
  have hch_pos : 0 < Real.cosh u := lt_trans hsh_pos (sinh_lt_cosh_ctew u)
  have h2sh_pos : 0 < 2 * Real.sinh u := by positivity
  have h2sh2_pos : 0 < 2 * Real.sinh (2 * u) := by
    rw [sinh_two_mul_ctew]
    positivity
  have heq : u1OscillatorDefect1Mode T ω = Real.log (Real.cosh u / Real.sinh u) := by
    unfold u1OscillatorDefect1Mode
    rw [h2u]
    have hhalf : 2 * u / 2 = u := by ring
    rw [hhalf]
    have hpow : (2 : ℝ) * Real.log (1 / (2 * Real.sinh u)) =
        Real.log ((1 / (2 * Real.sinh u)) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [hpow, ← Real.log_div (pow_pos (one_div_pos.mpr h2sh_pos) 2).ne'
      (one_div_pos.mpr h2sh2_pos).ne']
    congr 1
    rw [sinh_two_mul_ctew]
    field_simp [hsh_pos.ne', hch_pos.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Real.log_pos ((one_lt_div hsh_pos).mpr (sinh_lt_cosh_ctew u))

/-- Full weak-coupling Gaussian compact-torus `4D U(1)` OS kernel defect on `T × L^3` vs
    `(2 T) × L^3`: `2` transverse photon polarizations summed over nonzero spatial momenta `p ≠ 0`
    plus the exact `3`-direction spatial-holonomy zero-mode defect. -/
def u1CompactTorusOSDefect4D (T L : ℕ) (β : ℝ) : ℝ :=
  2 * (∑ p ∈ (Finset.univ : Finset (Fin 3 → Fin L)).filter (fun p ↦ ∃ j : Fin 3, (p j).val ≠ 0),
      u1OscillatorDefect1Mode T (u1LatticePhotonDispersion3D L p)) +
    Real.log (((u1ZeroModePartition1D T L β) ^ 3) ^ 2 /
      (u1ZeroModePartition1D (2 * T) L β) ^ 3)

private lemma half_le_log_two_ctew : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.log ((2 : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_inv] at h1
  linarith

/-- **`CTEW2b` (`u1CompactTorusOSDefect4D_decomposition_and_unbounded`):**
    Complete compact-torus `4D U(1)` weak-coupling Gaussian OS defect law on `T × L^3`
    (`Reading Log §62.42 (2)` & Pass 92F `#315 (2)`):
    1. Exact lattice dispersion `sinh (ω(p) / 2) = sqrt (∑_j sin²(π p_j / L))`;
    2. Exact decomposition into `2 ∑_{p ≠ 0} log coth(ω(p) T / 2) ≥ 0` plus
       `(3 / 2) * log (4 * π * β * L / T)`;
    3. Exact `β`-slope difference `(3 / 2) * log (β₂ / β₁)` independent of the oscillator sum;
    4. Strict exceedance of the cold bar `1 / 80` on the kernel's box `T × (2 T)^3` for all
       `β ≥ 1 / (4 * π)`;
    5. Unbounded logarithmic divergence `∀ M, ∃ β > 0, M ≤ u1CompactTorusOSDefect4D T (2 * T) β`. -/
theorem u1CompactTorusOSDefect4D_decomposition_and_unbounded
    {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L) :
    (∀ p : Fin 3 → Fin L,
      Real.sinh (u1LatticePhotonDispersion3D L p / 2) =
        Real.sqrt (∑ j : Fin 3, Real.sin (Real.pi * ((p j : ℕ) : ℝ) / (L : ℝ)) ^ 2)) ∧
    (∀ {β : ℝ}, 0 < β →
      u1CompactTorusOSDefect4D T L β =
        2 * (∑ p ∈ (Finset.univ : Finset (Fin 3 → Fin L)).filter
              (fun p ↦ ∃ j : Fin 3, (p j).val ≠ 0),
            Real.log (Real.cosh (u1LatticePhotonDispersion3D L p * (T : ℝ) / 2) /
              Real.sinh (u1LatticePhotonDispersion3D L p * (T : ℝ) / 2))) +
          (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) ∧
      (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) ≤
        u1CompactTorusOSDefect4D T L β) ∧
    (∀ {β₁ β₂ : ℝ}, 0 < β₁ → 0 < β₂ →
      u1CompactTorusOSDefect4D T L β₂ - u1CompactTorusOSDefect4D T L β₁ =
        (3 / 2 : ℝ) * Real.log (β₂ / β₁)) ∧
    (∀ {β : ℝ}, 1 / (4 * Real.pi) ≤ β →
      1 / 80 < u1CompactTorusOSDefect4D T (2 * T) β) ∧
    (∀ M : ℝ, ∃ β : ℝ, 0 < β ∧ M ≤ u1CompactTorusOSDefect4D T (2 * T) β) := by
  have hdisp := sinh_half_u1LatticePhotonDispersion3D_ctew L
  have hosc_pos_gen : ∀ (L' : ℕ),
      0 ≤ 2 * (∑ p ∈ (Finset.univ : Finset (Fin 3 → Fin L')).filter
          (fun p ↦ ∃ j : Fin 3, (p j).val ≠ 0),
        u1OscillatorDefect1Mode T (u1LatticePhotonDispersion3D L' p)) := fun L' ↦ by
    refine mul_nonneg two_pos.le (Finset.sum_nonneg fun p hp ↦ ?_)
    have hω := u1LatticePhotonDispersion3D_pos_of_ne_zero_ctew (Finset.mem_filter.mp hp).2
    exact (u1OscillatorDefect1Mode_eq_logCoth_pos hT hω).2.le
  have hdecomp : ∀ {β : ℝ}, 0 < β →
      u1CompactTorusOSDefect4D T L β =
        2 * (∑ p ∈ (Finset.univ : Finset (Fin 3 → Fin L)).filter
              (fun p ↦ ∃ j : Fin 3, (p j).val ≠ 0),
            Real.log (Real.cosh (u1LatticePhotonDispersion3D L p * (T : ℝ) / 2) /
              Real.sinh (u1LatticePhotonDispersion3D L p * (T : ℝ) / 2))) +
          (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) ∧
      (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) ≤
        u1CompactTorusOSDefect4D T L β := by
    intro β hβ
    have hz := (u1ZeroMode_os_defect_exact_4D hT hL hβ).2.2.2
    have hsum_eq :
        (∑ p ∈ (Finset.univ : Finset (Fin 3 → Fin L)).filter
            (fun p ↦ ∃ j : Fin 3, (p j).val ≠ 0),
          u1OscillatorDefect1Mode T (u1LatticePhotonDispersion3D L p)) =
        ∑ p ∈ (Finset.univ : Finset (Fin 3 → Fin L)).filter
            (fun p ↦ ∃ j : Fin 3, (p j).val ≠ 0),
          Real.log (Real.cosh (u1LatticePhotonDispersion3D L p * (T : ℝ) / 2) /
            Real.sinh (u1LatticePhotonDispersion3D L p * (T : ℝ) / 2)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hω := u1LatticePhotonDispersion3D_pos_of_ne_zero_ctew (Finset.mem_filter.mp hp).2
      exact (u1OscillatorDefect1Mode_eq_logCoth_pos hT hω).1
    have hosc_nn := hosc_pos_gen L
    refine ⟨?_, ?_⟩
    · unfold u1CompactTorusOSDefect4D
      rw [hsum_eq, hz]
    · unfold u1CompactTorusOSDefect4D
      rw [hz]
      linarith
  have hslope : ∀ {β₁ β₂ : ℝ}, 0 < β₁ → 0 < β₂ →
      u1CompactTorusOSDefect4D T L β₂ - u1CompactTorusOSDefect4D T L β₁ =
        (3 / 2 : ℝ) * Real.log (β₂ / β₁) := by
    intro β₁ β₂ hβ₁ hβ₂
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hz1 := (u1ZeroMode_os_defect_exact_4D hT hL hβ₁).2.2.2
    have hz2 := (u1ZeroMode_os_defect_exact_4D hT hL hβ₂).2.2.2
    unfold u1CompactTorusOSDefect4D
    rw [hz1, hz2]
    have hdiff :
        Real.log (4 * Real.pi * β₂ * (L : ℝ) / (T : ℝ)) -
          Real.log (4 * Real.pi * β₁ * (L : ℝ) / (T : ℝ)) = Real.log (β₂ / β₁) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp [hT_pos.ne', hL_pos.ne', Real.pi_pos.ne', hβ₁.ne']
    linarith
  have h2T : 1 ≤ 2 * T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hbox_lb : ∀ {β : ℝ}, 0 < β →
      (3 / 2 : ℝ) * Real.log (8 * Real.pi * β) ≤ u1CompactTorusOSDefect4D T (2 * T) β := by
    intro β hβ
    have hz := (u1ZeroMode_os_defect_exact_4D hT h2T hβ).2.2.2
    have harg : 4 * Real.pi * β * ((2 * T : ℕ) : ℝ) / (T : ℝ) = 8 * Real.pi * β := by
      push_cast
      field_simp [hT_pos.ne']
      ring
    unfold u1CompactTorusOSDefect4D
    rw [hz, harg]
    linarith [hosc_pos_gen (2 * T)]
  have hbar : ∀ {β : ℝ}, 1 / (4 * Real.pi) ≤ β →
      1 / 80 < u1CompactTorusOSDefect4D T (2 * T) β := by
    intro β hβ_ge
    have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_ge
    have h8pi_ge : (2 : ℝ) ≤ 8 * Real.pi * β := by
      have hm := mul_le_mul_of_nonneg_left hβ_ge (by positivity : (0 : ℝ) ≤ 8 * Real.pi)
      have hconst : 8 * Real.pi * (1 / (4 * Real.pi)) = 2 := by
        field_simp [Real.pi_pos.ne']
        ring
      linarith
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (8 * Real.pi * β) :=
      half_le_log_two_ctew.trans (Real.log_le_log two_pos h8pi_ge)
    linarith [hbox_lb hβ_pos]
  have hunb : ∀ M : ℝ, ∃ β : ℝ, 0 < β ∧ M ≤ u1CompactTorusOSDefect4D T (2 * T) β := by
    intro M
    let β : ℝ := Real.exp (max M 0) / (8 * Real.pi)
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have h8pi : 8 * Real.pi * β = Real.exp (max M 0) := by
      dsimp [β]
      field_simp [Real.pi_pos.ne']
    refine ⟨β, hβ_pos, ?_⟩
    have hlb := hbox_lb hβ_pos
    rw [h8pi, Real.log_exp] at hlb
    have hm1 : M ≤ max M 0 := le_max_left M 0
    have hm2 : (0 : ℝ) ≤ max M 0 := le_max_right M 0
    linarith
  exact ⟨hdisp, hdecomp, hslope, hbar, hunb⟩

/-! ## Section 3 (`CTEW3`): Corridor-Scoped First Crossing & Exit-Tube `UnboundedCold` Weld -/

private lemma bareWilson_exitRecord_zeroPatch_ctew
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hr₀ : 2 ≤ r₀)
    {B_Φ β_lo β_hi C_rect β_bare : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hβ_nn : 0 ≤ β_bare) (hβ_lo : β_lo ≤ β_bare) (hβ_hi : β_bare ≤ β_hi) :
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T.β_bare = β_bare ∧
      T.sharpnesses = [] ∧
      T.β_eff = β_bare ∧
      T.c_rect = 0 ∧
      T.Φ_loc = (fun _ ↦ 0) ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_lo β_hi C_rect T := by
  have hpatch_zero : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      localPatchAction4D (N := N) (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U = 0 := fun U ↦ by
    unfold localPatchAction4D
    simp
  have hboltz_zero : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      dressedBoltzmann4D F.wilsonPlaq β_bare 0
        (fun U' ↦ localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U' + 0) U =
        wilsonBoltzmann4D F.wilsonPlaq β_bare U := fun U ↦ by
    unfold dressedBoltzmann4D symanzikPolymerTilt
    dsimp only
    rw [hpatch_zero U]
    simp
  let T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀ :=
    { sideTheory := GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare
      β_eff := β_bare
      c_rect := 0
      Φ_loc := fun _ ↦ 0
      hΦ_cont := continuous_const
      hΦ_gi := fun _ _ ↦ rfl
      β_bare := β_bare
      hβ_bare := hβ_nn
      sharpnesses := []
      hsharp_pos := fun _ hm ↦ False.elim (List.not_mem_nil hm)
      hpush := rfl
      z_half := 1
      hz_half_pos := one_pos
      R_wrap_h := fun _ ↦ 0
      R_wrap_f := fun _ ↦ 0
      E_lf_h := fun _ ↦ 0
      E_lf_f := fun _ ↦ 0
      hR_h_cont := continuous_const
      hR_f_cont := continuous_const
      hE_h_cont := continuous_const
      hE_f_cont := continuous_const
      hdensity_half := fun U ↦ by
        rw [one_mul, add_zero, hboltz_zero U]
        rfl
      hdensity_full := fun V ↦ by
        rw [one_pow, one_mul, add_zero, hboltz_zero V]
        rfl }
  have hpart_nn : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)],
      0 ≤ dressedPartition4D G F.wilsonPlaq β_bare 0 N
        (fun U' ↦ localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U' + 0) := by
    intro N _
    unfold dressedPartition4D
    exact integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨T, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact
    { hr₀ := hr₀
      hBΦ_nn := hBΦ
      hβ_lo := hβ_lo
      hβ_hi := hβ_hi
      hrect_bd := by dsimp only [T]; simpa using hC_rect
      hΦ_bd := fun _ ↦ by dsimp only [T]; simpa using hBΦ
      hRw_h_bd := fun _ ↦ by norm_num
      hRw_f_bd := fun _ ↦ by norm_num
      hElf_h_l1 := by
        dsimp [T]
        simp only [abs_zero, integral_zero, one_mul]
        exact mul_nonneg (by norm_num) hpart_nn
      hElf_f_l1 := by
        dsimp [T]
        simp only [abs_zero, integral_zero, one_pow, one_mul]
        exact mul_nonneg (by norm_num) hpart_nn }

/-- **`CTEW3a` (`generalRangeExit_first_crossing_in_corridor`):**
    Corridor-preserving discrete first crossing into `[β_floor, β_target]` without editing frozen
    `EvenParityJacobianAndFirstCrossingWeld4D.lean` and without hardcoding any `β_A ≤ 0` cone
    (honoring `Reading Log §62.41 (2)`, `§62.42 (2b)`, and Pass 97 `#315 (1)`): for any corridor
    predicate `InCorridor` holding on the bare-Wilson initial record (`Φ_loc = 0, c_rect = 0,
    sharpnesses = []`) and preserved by `hstep_tube`, the first-crossing exit record `T_m` lands
    inside `InGeneralRangeCoupledExitTube ... β_floor β_target C_rect T_m ∧ InCorridor T_m`. -/
theorem generalRangeExit_first_crossing_in_corridor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target β_bare c_lo c_hi : ℝ}
    (InCorridor : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀ → Prop)
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hhot : β_target < β_bare)
    (hinit : ∀ T₀ : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T₀.β_bare = β_bare → T₀.sharpnesses = [] → T₀.β_eff = β_bare →
      T₀.c_rect = 0 → T₀.Φ_loc = (fun _ ↦ 0) →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T₀ →
      InCorridor T₀)
    (hstep_tube : ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      T.β_bare = β_bare →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T →
      InCorridor T →
      β_target < T.β_eff →
      ∃ T' : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
        T'.β_bare = β_bare ∧
        T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
        InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T' ∧
        InCorridor T' ∧
        c_lo ≤ T.β_eff - T'.β_eff ∧
        T.β_eff - T'.β_eff ≤ c_hi) :
    ∃ (m : ℕ) (T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
      T_m.β_bare = β_bare ∧
      T_m.sharpnesses.length = m ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T_m ∧
      InCorridor T_m := by
  have hβ_nn : 0 ≤ β_bare := by linarith
  have hfl_le_bare : β_floor ≤ β_bare := by linarith
  let P : ℕ → ℝ → Prop := fun k β ↦
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T.β_bare = β_bare ∧
      T.sharpnesses.length = k ∧
      T.β_eff = β ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T ∧
      InCorridor T
  obtain ⟨T₀, hT₀_bare, hT₀_nil, hT₀_eff, hT₀_rect, hT₀_phi, hT₀_tube⟩ :=
    bareWilson_exitRecord_zeroPatch_ctew G F r₀ M₀ hr₀ hBΦ hC_rect hβ_nn hfl_le_bare le_rfl
  have hT₀_corr : InCorridor T₀ :=
    hinit T₀ hT₀_bare hT₀_nil hT₀_eff hT₀_rect hT₀_phi hT₀_tube
  have hP0 : P 0 β_bare := ⟨T₀, hT₀_bare, by simp [hT₀_nil], hT₀_eff, hT₀_tube, hT₀_corr⟩
  have hP_step : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' ∧ β - β' ≤ c_hi := by
    rintro k β ⟨T, hTb, hTlen, rfl, hTtube, hTcorr⟩ hgt
    obtain ⟨T', hT'b, hT'len, hT'tube, hT'corr, hlo, hhi⟩ :=
      hstep_tube T hTb hTtube hTcorr hgt
    exact ⟨T'.β_eff, ⟨T', hT'b, by rw [hT'len, hTlen], rfl, hT'tube, hT'corr⟩, hlo, hhi⟩
  obtain ⟨m, hm_le, β_m, ⟨T_m, hTmb, hTmlen, hTmeff, hTmtube, hTmcorr⟩, hge_fl, hle_t⟩ :=
    (first_crossing_from_top_into_window P hc_lo hcle hwin hhot hP0 hP_step).1
  refine ⟨m, T_m, hm_le, hTmb, hTmlen, ?_, hTmcorr⟩
  exact
    { hr₀ := hTmtube.hr₀
      hBΦ_nn := hTmtube.hBΦ_nn
      hβ_lo := hTmeff.symm ▸ hge_fl
      hβ_hi := hTmeff.symm ▸ hle_t
      hrect_bd := hTmtube.hrect_bd
      hΦ_bd := hTmtube.hΦ_bd
      hRw_h_bd := hTmtube.hRw_h_bd
      hRw_f_bd := hTmtube.hRw_f_bd
      hElf_h_l1 := hTmtube.hElf_h_l1
      hElf_f_l1 := hTmtube.hElf_f_l1 }

/-- **`CTEW3b` (`exitTube_scoped_unboundedCold_of_firstCrossing`):**
    Kernel-verified resolution of `Reading Log §62.41 (2)` & `§62.42 (2b)` and `#315 (1)`:
    replaces `EPFC4b`'s full-ball `hwin_poinc` (`∀ Φ, |Φ| ≤ B_Φ`, which captures `#9 BC*` when
    `18 / 5 ≤ B_Φ`) by `hwin_poinc_corridor`, quantified **strictly over actual reachable exit-tube
    records `T`** satisfying `InGeneralRangeCoupledExitTube ... T ∧ InCorridor M₀ T` (with zero
    hardcoded `β_A ≤ 0` cone), and still yields `UnboundedCold` for both `swapDefect4D` and
    `cubicDefect` on `[SimplyConnectedSpace G_sc]` + `F_sc : FaithfulGaugeCarrier G_sc d_sc`. -/
theorem exitTube_scoped_unboundedCold_of_firstCrossing
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (InCorridor : ∀ (M₀ : ℕ) [NeZero M₀],
      GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀ → Prop)
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hinit : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T₀ : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        T₀.β_bare = β_bare → T₀.sharpnesses = [] → T₀.β_eff = β_bare →
        T₀.c_rect = 0 → T₀.Φ_loc = (fun _ ↦ 0) →
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T₀ →
        InCorridor M₀ T₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T →
        InCorridor M₀ T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T' ∧
          InCorridor M₀ T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc_corridor : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_target C_rect T →
        InCorridor M₀ T →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  T.β_eff T.c_rect T.Φ_loc τ u) f)) :
    (∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hsc : ∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1) :=
    fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1)
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have htarget_nn : 0 ≤ β_target := by linarith
  obtain ⟨M_min, h8r_min, h3r_min, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ htarget_nn hC_rect hγ₀
  have hevery_hot : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120 := by
    intro β_bare hhot N_min
    let M₀ : ℕ := max M_min (N_min + 1)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (Nat.succ_pos N_min) (le_max_right _ _)
    have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
    have hM_ge_min : M_min ≤ M₀ := le_max_left _ _
    have h3r_M₀ : 3 * r₀ + 1 ≤ M₀ := h3r_min.trans hM_ge_min
    have h8r_M₀ : 8 * r₀ ≤ M₀ := h8r_min.trans hM_ge_min
    obtain ⟨m, T_m, _, hTm_bare, hTm_len, hTm_tube, hTm_corr⟩ :=
      generalRangeExit_first_crossing_in_corridor G_sc F_sc r₀ M₀ hr₀ (InCorridor M₀)
        hBΦ hC_rect hfloor_nn hc_lo hcle hwin hhot
        (hinit M₀ h3r_M₀ hhot) (hstep_tube M₀ h3r_M₀ hhot)
    have hβeff_abs : |T_m.β_eff| ≤ β_target :=
      abs_le.mpr ⟨by linarith [hTm_tube.hβ_lo], hTm_tube.hβ_hi⟩
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM_ge_min hβeff_abs hTm_tube.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc_corridor M₀ h8r_M₀ T_m hTm_tube hTm_corr
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ T_m hTm_tube hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    let N : ℕ := 2 ^ m * M₀
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge_M₀ : M₀ ≤ N := by
      dsimp [N]
      calc M₀ = 1 * M₀ := (one_mul M₀).symm
        _ ≤ 2 ^ m * M₀ := Nat.mul_le_mul_right M₀ h2m_pos
    have hN_ge_Nmin : N_min ≤ N :=
      (Nat.le_succ N_min).trans ((le_max_right M_min (N_min + 1)).trans hN_ge_M₀)
    have hN_pos : 0 < N := lt_of_lt_of_le hM₀_pos hN_ge_M₀
    have hβ_nn : 0 ≤ β_bare := by linarith
    have : NeZero (2 ^ T_m.sharpnesses.length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * M₀),
        hTm_bare, hTm_len]
    have hswap_le : swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 := htd_eq ▸ htd_cold
    have hcub_le := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      hβ_nn hN_pos hswap_le).1
    exact ⟨N, hN_ge_Nmin, hN_pos, hswap_le, hcub_le⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro β_min
    let β_bare : ℝ := max β_min (β_target + 1)
    have hhot : β_target < β_bare := lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
    obtain ⟨N, _, hN_pos, hswap, _⟩ := hevery_hot hhot 1
    exact ⟨β_bare, le_max_left _ _, N, hN_pos, hswap⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hsc, hnot_so3, hevery_hot, hunb_swap, hunb_cub⟩

/-! ## Section 4 (`CTEW4`): `#9 BC*` Single-Site Adjoint Patch Obstruction & Candor Fence -/

private def patchBasePlaq_ctew {G : Type*} [Group G] (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    (P : PatchLinkIdx r₀ → G) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : G :=
  let z0 : Fin 4 → Fin (r₀ + 1) := fun _ ↦ ⟨0, by omega⟩
  let μ := pq.1.1
  let ν := pq.1.2
  let eμ : Fin 4 → Fin (r₀ + 1) := Function.update z0 μ ⟨1, by omega⟩
  let eν : Fin 4 → Fin (r₀ + 1) := Function.update z0 ν ⟨1, by omega⟩
  P (z0, μ) * P (eμ, ν) * (P (eν, μ))⁻¹ * (P (z0, ν))⁻¹

/-- Centered 6-plaquette single-site adjoint patch potential on `PatchLinkIdx r₀ → G` (`2 ≤ r₀`):
    sums `β_A * ((4 * (F.wilsonPlaq U_p / d)^2 - 2) / 3)` over the 6 oriented base-site plaquettes
    `(μ < ν)` inside the patch `[0, r₀]^4`. Matches `Reading Log §62.41 (2)`'s centered adjoint
    term `β_A * ((4 c^2 - 1) / 3 - 1 / 3)` with sharp sup-norm `4 * |β_A|` (`18 / 5 = 3.6` at
    `#9 BC*` `β_A = 9 / 10`). -/
def singleSiteAdjointPatch4D
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (β_A : ℝ) (P : PatchLinkIdx r₀ → G) : ℝ :=
  ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
    β_A * ((4 * (F.wilsonPlaq (patchBasePlaq_ctew r₀ hr₀ P pq) / (d : ℝ)) ^ 2 - 2) / 3)

private lemma card_plaqPairs4D_ctew :
    Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by
  decide

private lemma wilsonPlaq_conj_ctew
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h x : G) :
    F.wilsonPlaq (h * x * h⁻¹) = F.wilsonPlaq x := by
  change (Matrix.trace (F.rep.ρ (h * x * h⁻¹))).re = (Matrix.trace (F.rep.ρ x)).re
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_comm (F.rep.ρ h * F.rep.ρ x) (F.rep.ρ h⁻¹),
    ← Matrix.mul_assoc, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one, Matrix.one_mul]

private lemma wilsonPlaq_one_ctew
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) :
    F.wilsonPlaq 1 = (d : ℝ) := by
  change (Matrix.trace (F.rep.ρ 1)).re = (d : ℝ)
  rw [F.rep.ρ_one, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]

private lemma singleSiteAdjointPatch4D_cont_ctew
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (β_A : ℝ) :
    Continuous (singleSiteAdjointPatch4D F r₀ hr₀ β_A) := by
  unfold singleSiteAdjointPatch4D
  refine continuous_finsetSum _ fun pq _ ↦ ?_
  have hup : Continuous (fun P : PatchLinkIdx r₀ → G ↦ patchBasePlaq_ctew r₀ hr₀ P pq) := by
    unfold patchBasePlaq_ctew
    dsimp only
    have h1 : ∀ i : PatchLinkIdx r₀, Continuous (fun P : PatchLinkIdx r₀ → G ↦ P i) :=
      fun i ↦ continuous_apply i
    exact (((h1 _).mul (h1 _)).mul (h1 _).inv).mul (h1 _).inv
  exact continuous_const.mul
    ((((continuous_const.mul (((F.continuous_wilsonPlaq.comp hup).div_const _).pow 2)).sub
      continuous_const).div_const _))

private lemma patchBasePlaq_gaugeTransform_ctew
    {G : Type*} [Group G] (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    (g : (Fin 4 → Fin (r₀ + 2)) → G) (P : PatchLinkIdx r₀ → G)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    patchBasePlaq_ctew r₀ hr₀ (patchGaugeTransform g P) pq =
      g (fun _ ↦ ⟨0, by omega⟩) * patchBasePlaq_ctew r₀ hr₀ P pq *
        (g (fun _ ↦ ⟨0, by omega⟩))⁻¹ := by
  unfold patchBasePlaq_ctew
  dsimp only
  set μ := pq.1.1
  set ν := pq.1.2
  have hμν : μ ≠ ν := ne_of_lt pq.2
  let z0 : Fin 4 → Fin (r₀ + 1) := fun _ ↦ ⟨0, by omega⟩
  let eμ : Fin 4 → Fin (r₀ + 1) := Function.update z0 μ ⟨1, by omega⟩
  let eν : Fin 4 → Fin (r₀ + 1) := Function.update z0 ν ⟨1, by omega⟩
  let v0 : Fin 4 → Fin (r₀ + 2) := fun _ ↦ ⟨0, by omega⟩
  let vμ : Fin 4 → Fin (r₀ + 2) := Function.update v0 μ ⟨1, by omega⟩
  let vν : Fin 4 → Fin (r₀ + 2) := Function.update v0 ν ⟨1, by omega⟩
  let vμν : Fin 4 → Fin (r₀ + 2) := Function.update vμ ν ⟨1, by omega⟩
  have h1 : patchGaugeTransform g P (z0, μ) = g v0 * P (z0, μ) * (g vμ)⁻¹ := rfl
  have h4 : patchGaugeTransform g P (z0, ν) = g v0 * P (z0, ν) * (g vν)⁻¹ := rfl
  have hbase_μ : (fun ρ : Fin 4 ↦ (⟨(eμ ρ).val, by omega⟩ : Fin (r₀ + 2))) = vμ := by
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ; simp only [eμ, vμ, Function.update_self]
    · simp only [eμ, vμ, Function.update_of_ne hρ, z0, v0]
  have htip_μν : Function.update vμ ν ⟨(eμ ν).val + 1, by omega⟩ = vμν := by
    have hval : (eμ ν).val = 0 := by
      simp only [eμ, Function.update_of_ne hμν.symm, z0]
    funext ρ
    by_cases hρ : ρ = ν
    · subst hρ; simp only [Function.update_self, vμν, hval]
    · simp only [Function.update_of_ne hρ, vμν]
  have h2 : patchGaugeTransform g P (eμ, ν) = g vμ * P (eμ, ν) * (g vμν)⁻¹ := by
    unfold patchGaugeTransform
    dsimp only
    rw [hbase_μ, htip_μν]
  have hbase_ν : (fun ρ : Fin 4 ↦ (⟨(eν ρ).val, by omega⟩ : Fin (r₀ + 2))) = vν := by
    funext ρ
    by_cases hρ : ρ = ν
    · subst hρ; simp only [eν, vν, Function.update_self]
    · simp only [eν, vν, Function.update_of_ne hρ, z0, v0]
  have htip_νμ : Function.update vν μ ⟨(eν μ).val + 1, by omega⟩ = vμν := by
    have hval : (eν μ).val = 0 := by
      simp only [eν, Function.update_of_ne hμν, z0]
    funext ρ
    by_cases h1ρ : ρ = μ
    · subst h1ρ
      simp only [Function.update_self, vμν, Function.update_of_ne hμν, vμ, hval]
    · by_cases h2ρ : ρ = ν
      · subst h2ρ
        simp only [Function.update_of_ne h1ρ, vν, Function.update_self, vμν]
      · simp only [Function.update_of_ne h1ρ, vν, Function.update_of_ne h2ρ, vμν, vμ]
  have h3 : patchGaugeTransform g P (eν, μ) = g vν * P (eν, μ) * (g vμν)⁻¹ := by
    unfold patchGaugeTransform
    dsimp only
    rw [hbase_ν, htip_νμ]
  change patchGaugeTransform g P (z0, μ) * patchGaugeTransform g P (eμ, ν) *
      (patchGaugeTransform g P (eν, μ))⁻¹ * (patchGaugeTransform g P (z0, ν))⁻¹ =
    g v0 * (P (z0, μ) * P (eμ, ν) * (P (eν, μ))⁻¹ * (P (z0, ν))⁻¹) * (g v0)⁻¹
  rw [h1, h2, h3, h4]
  group

private lemma singleSiteAdjointPatch4D_gi_ctew
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (β_A : ℝ) :
    IsPatchGaugeInvariant (singleSiteAdjointPatch4D F r₀ hr₀ β_A) := by
  intro g P
  unfold singleSiteAdjointPatch4D
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [patchBasePlaq_gaugeTransform_ctew r₀ hr₀ g P pq, wilsonPlaq_conj_ctew]

private lemma singleSiteAdjointPatch4D_abs_le_ctew
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (β_A : ℝ) (P : PatchLinkIdx r₀ → G) :
    |singleSiteAdjointPatch4D F r₀ hr₀ β_A P| ≤ 4 * |β_A| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by linarith [F.two_le_dim] : 0 < d)
  unfold singleSiteAdjointPatch4D
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ pq ∈ (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      |β_A * ((4 * (F.wilsonPlaq (patchBasePlaq_ctew r₀ hr₀ P pq) / (d : ℝ)) ^ 2 - 2) / 3)| ≤
        |β_A| * (2 / 3) := by
    intro pq _
    set up := patchBasePlaq_ctew r₀ hr₀ P pq
    have hw : |F.wilsonPlaq up| ≤ (d : ℝ) := abs_charPlaq_le_dim G F.rep up
    have hc_le : |F.wilsonPlaq up / (d : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
      exact hw
    have hc_sq_le : (F.wilsonPlaq up / (d : ℝ)) ^ 2 ≤ 1 := by
      have h1 : |F.wilsonPlaq up / (d : ℝ)| ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hc_le 2
      simpa [sq_abs] using h1
    have hc_sq_nn : 0 ≤ (F.wilsonPlaq up / (d : ℝ)) ^ 2 := sq_nonneg _
    have hfac : |(4 * (F.wilsonPlaq up / (d : ℝ)) ^ 2 - 2) / 3| ≤ 2 / 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hfac (abs_nonneg β_A)
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |β_A * ((4 * (F.wilsonPlaq (patchBasePlaq_ctew r₀ hr₀ P pq) /
            (d : ℝ)) ^ 2 - 2) / 3)|)
      ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, |β_A| * (2 / 3) :=
        Finset.sum_le_sum hterm
    _ = (Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } : ℝ) * (|β_A| * (2 / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 4 * |β_A| := by
        rw [card_plaqPairs4D_ctew]
        push_cast
        ring

private lemma singleSiteAdjointPatch4D_one_ctew
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (β_A : ℝ) :
    singleSiteAdjointPatch4D F r₀ hr₀ β_A (fun _ ↦ 1) = 4 * β_A := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by linarith [F.two_le_dim] : 0 < d)
  unfold singleSiteAdjointPatch4D
  have hbase1 : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      patchBasePlaq_ctew r₀ hr₀ (fun _ ↦ (1 : G)) pq = 1 := fun _ ↦ by
    unfold patchBasePlaq_ctew
    group
  have hterm : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      β_A * ((4 * (F.wilsonPlaq (patchBasePlaq_ctew r₀ hr₀ (fun _ ↦ 1) pq) /
        (d : ℝ)) ^ 2 - 2) / 3) = β_A * (2 / 3) := fun pq ↦ by
    rw [hbase1 pq, wilsonPlaq_one_ctew F, div_self hd_pos.ne']
    ring
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          β_A * ((4 * (F.wilsonPlaq (patchBasePlaq_ctew r₀ hr₀ (fun _ ↦ 1) pq) /
            (d : ℝ)) ^ 2 - 2) / 3))
      = ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, β_A * (2 / 3) :=
        Finset.sum_congr rfl fun pq _ ↦ hterm pq
    _ = (Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } : ℝ) * (β_A * (2 / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 4 * β_A := by
        rw [card_plaqPairs4D_ctew]
        push_cast
        ring

/-- **`CTEW4a` (`bcStar_in_ball_and_corridor_strictly_weaker_4D`):**
    Certifies `Reading Log §62.41 (2)` & `§62.42 (2b)` and `#315 (1)` in the kernel:
    1. For every `β_A : ℝ`, `singleSiteAdjointPatch4D F r₀ hr₀ β_A` is `Continuous`,
       `IsPatchGaugeInvariant`, bounded by `4 * |β_A|`, and attains `4 * β_A` at `P ≡ 1`;
    2. At `#9 BC*` `β_A = 9 / 10`, its sharp sup-norm is `18 / 5 = 3.6`, placing it inside the
       full `B_Φ`-ball whenever `18 / 5 ≤ B_Φ` (equivalently `9 / 40 = 0.225 ≤ B_site` for
       `B_Φ = 16 * B_site`), and `singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) ≠ (fun _ ↦ 0)`;
    3. `EPFC4b`'s full-ball `hwin_poinc` implies `CTEW3b`'s corridor-scoped `hwin_poinc_corridor`
       for EVERY corridor `InCorridor`, while the `#9 BC*`-omitting corridor
       `fun _ T ↦ T.Φ_loc ≠ singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)` (with zero hardcoded
       `β_A ≤ 0` cone!) contains the bare-Wilson initial record (`Φ_loc = 0`) and excludes
       `#9 BC*`. -/
theorem bcStar_in_ball_and_corridor_strictly_weaker_4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target γ₀ : ℝ} :
    (∀ β_A : ℝ,
      Continuous (singleSiteAdjointPatch4D F r₀ hr₀ β_A) ∧
      IsPatchGaugeInvariant (singleSiteAdjointPatch4D F r₀ hr₀ β_A) ∧
      (∀ P : PatchLinkIdx r₀ → G, |singleSiteAdjointPatch4D F r₀ hr₀ β_A P| ≤ 4 * |β_A|) ∧
      singleSiteAdjointPatch4D F r₀ hr₀ β_A (fun _ ↦ 1) = 4 * β_A) ∧
    ((∀ P : PatchLinkIdx r₀ → G, |singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) P| ≤ 18 / 5) ∧
      (∀ B_site : ℝ, 9 / 40 ≤ B_site →
        ∀ P : PatchLinkIdx r₀ → G,
          |singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) P| ≤ 16 * B_site) ∧
      singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) ≠ (fun _ ↦ 0)) ∧
    (∀ (InCorridor : ∀ (M₀ : ℕ) [NeZero M₀],
        GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀ → Prop),
      (∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
        ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
        ∀ {Φ : (PatchLinkIdx r₀ → G) → ℝ}, Continuous Φ → IsPatchGaugeInvariant Φ →
          (∀ p, |Φ p| ≤ B_Φ) →
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f)) →
      (∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
        ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
          InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T →
          InCorridor M₀ T →
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f))) := by
  have hall : ∀ β_A : ℝ,
      Continuous (singleSiteAdjointPatch4D F r₀ hr₀ β_A) ∧
      IsPatchGaugeInvariant (singleSiteAdjointPatch4D F r₀ hr₀ β_A) ∧
      (∀ P : PatchLinkIdx r₀ → G, |singleSiteAdjointPatch4D F r₀ hr₀ β_A P| ≤ 4 * |β_A|) ∧
      singleSiteAdjointPatch4D F r₀ hr₀ β_A (fun _ ↦ 1) = 4 * β_A := fun β_A ↦
    ⟨singleSiteAdjointPatch4D_cont_ctew F r₀ hr₀ β_A,
      singleSiteAdjointPatch4D_gi_ctew F r₀ hr₀ β_A,
      singleSiteAdjointPatch4D_abs_le_ctew F r₀ hr₀ β_A,
      singleSiteAdjointPatch4D_one_ctew F r₀ hr₀ β_A⟩
  have hbc_bd : ∀ P : PatchLinkIdx r₀ → G,
      |singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) P| ≤ 18 / 5 := fun P ↦ by
    have h1 := singleSiteAdjointPatch4D_abs_le_ctew F r₀ hr₀ (9 / 10) P
    have hnum : (4 : ℝ) * |(9 / 10 : ℝ)| = 18 / 5 := by norm_num
    linarith
  have hbc_site : ∀ B_site : ℝ, 9 / 40 ≤ B_site →
      ∀ P : PatchLinkIdx r₀ → G,
        |singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) P| ≤ 16 * B_site := fun B_site hBs P ↦ by
    have h1 := hbc_bd P
    linarith
  have hbc_ne0 : singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) ≠ (fun _ ↦ 0) := by
    intro h
    have h1 := congrFun h (fun _ ↦ 1)
    rw [singleSiteAdjointPatch4D_one_ctew F r₀ hr₀ (9 / 10)] at h1
    norm_num at h1
  have himp : ∀ (InCorridor : ∀ (M₀ : ℕ) [NeZero M₀],
      GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀ → Prop),
      (∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
        ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
        ∀ {Φ : (PatchLinkIdx r₀ → G) → ℝ}, Continuous Φ → IsPatchGaugeInvariant Φ →
          (∀ p, |Φ p| ≤ B_Φ) →
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    β_eff c_rect Φ τ u) f)) →
      (∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
        ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
          InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T →
          InCorridor M₀ T →
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
              Measure.Obs f Kf → IsGaugeInvariantObs f →
              γ₀ * gibbsVar (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f ≤
                heatBathDirichlet (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                    T.β_eff T.c_rect T.Φ_loc τ u) f)) :=
    fun _ hfull M₀ _ h8r T htube _ ↦
      hfull M₀ h8r htube.hβ_lo htube.hβ_hi htube.hrect_bd T.hΦ_cont T.hΦ_gi htube.hΦ_bd
  exact ⟨hall, ⟨hbc_bd, hbc_site, hbc_ne0⟩, himp⟩

/-- **`CTEW4b` (`ctew_candor_fence_4D`):**
    Law 51 & `#315` candor bundle combining:
    1. Compact-torus `4D U(1)` Gaussian OS defect exceeds `1 / 80` for all `β ≥ 1 / (4 π)` and
       diverges logarithmically as `β → ∞`;
    2. `¬ SimplyConnectedSpace (SONGroup 3)` refuses periodic `SO(3)` at `CTEW3`'s door;
    3. On every `FaithfulGaugeCarrier G d` (`r₀ ≥ 2`), the `#9 BC*` single-site adjoint patch
       (`β_A = 9 / 10`) is continuous, `IsPatchGaugeInvariant`, bounded by `18 / 5 = 3.6`, attains
       `18 / 5` at `P ≡ 1`, and is nonzero (leaving `(UNB)`, `52.8(2)`, and `CLAY_STATEMENT_4D`
       open). -/
theorem ctew_candor_fence_4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {T : ℕ} (hT : 1 ≤ T) :
    (∀ {β : ℝ}, 1 / (4 * Real.pi) ≤ β → 1 / 80 < u1CompactTorusOSDefect4D T (2 * T) β) ∧
    (∀ M : ℝ, ∃ β : ℝ, 0 < β ∧ M ≤ u1CompactTorusOSDefect4D T (2 * T) β) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    Continuous (singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)) ∧
    IsPatchGaugeInvariant (singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10)) ∧
    (∀ P : PatchLinkIdx r₀ → G, |singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) P| ≤ 18 / 5) ∧
    singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) (fun _ ↦ 1) = 18 / 5 ∧
    singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) ≠ (fun _ ↦ 0) := by
  have hu1 := u1CompactTorusOSDefect4D_decomposition_and_unbounded hT (L := 2 * T) (by omega)
  have hbc_bd : ∀ P : PatchLinkIdx r₀ → G,
      |singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) P| ≤ 18 / 5 := fun P ↦ by
    have h1 := singleSiteAdjointPatch4D_abs_le_ctew F r₀ hr₀ (9 / 10) P
    have hnum : (4 : ℝ) * |(9 / 10 : ℝ)| = 18 / 5 := by norm_num
    linarith
  have hbc_one : singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) (fun _ ↦ 1) = 18 / 5 := by
    rw [singleSiteAdjointPatch4D_one_ctew F r₀ hr₀ (9 / 10)]
    norm_num
  have hbc_ne0 : singleSiteAdjointPatch4D F r₀ hr₀ (9 / 10) ≠ (fun _ ↦ 0) := by
    intro h
    have h1 := congrFun h (fun _ ↦ 1)
    rw [hbc_one] at h1
    norm_num at h1
  exact ⟨hu1.2.2.2.1, hu1.2.2.2.2, so3_not_simplyConnectedSpace_and_guard_refusal.1,
    singleSiteAdjointPatch4D_cont_ctew F r₀ hr₀ (9 / 10),
    singleSiteAdjointPatch4D_gi_ctew F r₀ hr₀ (9 / 10),
    hbc_bd, hbc_one, hbc_ne0⟩

end

end Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D
