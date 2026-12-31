/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

set_option autoImplicit false

open Aperanton Aperanton.Peristrophe Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

/- Positive probe for `MandatoryCoverTwoPointAndPyramidTransfer4D` (`MCTP1`–`MCTP5`). -/

example :
    @iterCoarseSiteCorr_twoPoint_eq_jointTraj_pyrCondExpect =
      @iterCoarseSiteCorr_twoPoint_eq_jointTraj_pyrCondExpect ∧
    @abs_pair_diff_le_L4_good_and_bad = @abs_pair_diff_le_L4_good_and_bad ∧
    @jointTrajExpect_pair_L4_goodEvent_le = @jointTrajExpect_pair_L4_goodEvent_le ∧
    @coupledCoarseDensity_twoPoint_transfer_le = @coupledCoarseDensity_twoPoint_transfer_le ∧
    @fixed_octave_twoLoop_linear_cancel_and_g_floor =
      @fixed_octave_twoLoop_linear_cancel_and_g_floor ∧
    @canonicalCubeScale_dyadic_step_eq = @canonicalCubeScale_dyadic_step_eq ∧
    @continuum_vs_lattice_selfDual_hofstadter_zeeman_instability =
      @continuum_vs_lattice_selfDual_hofstadter_zeeman_instability ∧
    @iterCoarseSiteCorr_mandatoryCover_twoPoint_transfer_le =
      @iterCoarseSiteCorr_mandatoryCover_twoPoint_transfer_le :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Concrete `MCTP3b` 16^(m - s₁) scale check & `MCTP4` Hofstadter-Zeeman instability check:
example :
    canonicalCubeScale 4 (twoLoopSpacing 1 1) 5 * (16 : ℝ)⁻¹ ^ (5 - 2) =
      canonicalCubeScale 4 (twoLoopSpacing 1 1) 2 ∧
    4 * (1 - Real.cos (Real.pi / 4)) - 2 * Real.sin (Real.pi / 2) = 2 - 2 * Real.sqrt 2 ∧
    4 * (1 - Real.cos (Real.pi / 4)) - 2 * Real.sin (Real.pi / 2) < 0 :=
  ⟨(canonicalCubeScale_dyadic_step_eq 4 one_pos 1 (by decide : 2 ≤ 5)).2,
    continuum_vs_lattice_selfDual_hofstadter_zeeman_instability.2.2⟩
