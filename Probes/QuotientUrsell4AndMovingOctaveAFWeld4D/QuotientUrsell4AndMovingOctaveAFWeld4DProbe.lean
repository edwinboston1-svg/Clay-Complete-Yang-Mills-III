/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

/- Positive probe for `Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D` (`QUAF1`–`QUAF4`). -/

example :
    @ursellCumulant4_diff_tendsto_zero_of_schwinger_diff_24 =
      @ursellCumulant4_diff_tendsto_zero_of_schwinger_diff_24 ∧
    @quotient_hUrsell4_lb_of_faithfulCover_and_siteDiff24 =
      @quotient_hUrsell4_lb_of_faithfulCover_and_siteDiff24 ∧
    @moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz =
      @moving_octave_hLat_af_sc_of_iterCoarse_and_hasenfratz ∧
    @exists_moving_octave_spacing_and_log_sandwich =
      @exists_moving_octave_spacing_and_log_sandwich ∧
    @quaf_zero_hyp_hasenfratz_ursell4_and_octave_controls =
      @quaf_zero_hyp_hasenfratz_ursell4_and_octave_controls :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Concrete `QUAF4` `SU(2) -> SO(3)` scaling and moving-octave witness:
example :
    (((2 : ℝ) * 4 ^ 2 / (3 * 1 ^ 2)) ^ 4 = 1048576 / 81 ∧
      (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3) ∧
    (∃ s₁ : ℕ, 5 ≤ s₁ ∧
      twoLoopSpacing 1 1 s₁ ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ 3 ∧
      Real.log (1 / (1 / 4 : ℝ)) + 3 * Real.log 2 ≤ (s₁ : ℝ) * Real.log 2 ∧
      (s₁ : ℝ) * Real.log 2 ≤ Real.log (1 / (1 / 4 : ℝ)) + (3 + 1) * Real.log 2) :=
  quaf_zero_hyp_hasenfratz_ursell4_and_octave_controls

-- Concrete `QUAF3` dyadic octave sandwich at `ℓ_conf = 2, M₁ = 2, q_uv = 4, r = 1 / 2`:
example :
    ∃ s₁ : ℕ, 6 ≤ s₁ ∧
      twoLoopSpacing 2 2 s₁ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ 4 ∧
      Real.log (2 / (1 / 2 : ℝ)) + ((4 : ℕ) : ℝ) * Real.log 2 ≤ (s₁ : ℝ) * Real.log 2 ∧
      (s₁ : ℝ) * Real.log 2 ≤ Real.log (2 / (1 / 2 : ℝ)) + (((4 : ℕ) : ℝ) + 1) * Real.log 2 :=
  exists_moving_octave_spacing_and_log_sandwich
    (ℓ_conf := 2) (by norm_num) 2 4 (r := 1 / 2) (by norm_num) (by norm_num)
