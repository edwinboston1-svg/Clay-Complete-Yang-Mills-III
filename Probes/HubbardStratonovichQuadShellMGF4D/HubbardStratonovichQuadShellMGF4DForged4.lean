/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HubbardStratonovichQuadShellMGF4D

/-!
# Forged Control 4: `R ≥ 1` Dropped (`0 ≤ R`) in `coldPair_mgf_of_quadratic_harmonic_response`

Countermodel: at `R = 0`, `((0 : ℝ)⁻¹) ^ 4 = 0`, so `∑_j (L j) ^ 2 ≤ 0` contradicts `0 < L 0` for
`m ≥ 1` (`R ^ 4 * (R⁻¹) ^ 4 = 1` fails at `R = 0`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.HubbardStratonovichQuadShellMGF4DForged4

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.HubbardStratonovichQuadShellMGF4D

theorem forged4_zero_radius {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d) (ε₀ : ℝ)
    {C_ann₀ c_0 c_off C_harm : ℝ}
    (hC₀ : 0 < C_ann₀) (hc₀ : 0 < c_0) (hCh : 0 ≤ C_harm)
    {M R : ℕ} [instNZ : NeZero M] (hR_bad : 0 ≤ R)
    {β : ℝ} (hβ_lo : max 1 (16 * (F.c_R * C_ann₀)⁻¹ * C_harm / (3 * c_0)) ≤ β)
    (hG_meas : MeasurableSet (spanningCutSetGoodEvent4D F ε₀ M R))
    {Z : Fin 1 → (Link4D (cube4 M) → SU2Group) → ℝ} (hZ_cont : ∀ j : Fin 1, Continuous (Z j))
    {L : Fin 1 → ℝ} (hL_pos : ∀ j : Fin 1, 0 < L j)
    (hL_harm : ∑ j : Fin 1, (L j) ^ 2 ≤ C_harm * ((R : ℝ)⁻¹) ^ 4)
    (hZ_subg : ∀ (j : Fin 1) (s : ℝ),
      ymExpect4D SU2Group F.wilsonPlaq β (cube4 M)
        ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
          (fun U ↦ Real.exp (s * Z j U))) ≤
        Real.exp ((L j) ^ 2 * s ^ 2 / (c_0 * β)))
    (hdom : ∀ U ∈ spanningCutSetGoodEvent4D F ε₀ M R,
      |annulusCondCentred SU2Group F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U| ≤
        c_off * ((R : ℝ)⁻¹) ^ 4 + ∑ j : Fin 1, (Z j U) ^ 2) :
    ymExpect4D SU2Group F.wilsonPlaq β (cube4 M)
      ((spanningCutSetGoodEvent4D F ε₀ M R).indicator
        (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred SU2Group F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
      2 * Real.exp ((F.c_R * C_ann₀)⁻¹ * c_off) :=
  coldPair_mgf_of_quadratic_harmonic_response F ε₀ hC₀ hc₀ hCh hR_bad hβ_lo hG_meas one_pos
    hZ_cont hL_pos hL_harm hZ_subg hdom

end Aperanton.HubbardStratonovichQuadShellMGF4DForged4
