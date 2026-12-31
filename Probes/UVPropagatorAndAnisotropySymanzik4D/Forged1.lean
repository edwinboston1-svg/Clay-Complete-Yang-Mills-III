/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPropagatorAndAnisotropySymanzik4D

/-!
# Forged Probe 1: Zero Integral Mass Packet Refusal (`LEAN_RC=1`)
-/

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D

-- Forged1: Evaluates `TimePositiveSchwartz4D` on `0 : SchwartzMap Spacetime4 ℂ`, omitting positive
-- integral mass `0 < (∫ v, f v).re` (must fail typecheck with `LEAN_RC=1`).
noncomputable def forged1_zero_packet_as_timePositive : TimePositiveSchwartz4D where
  R := 1
  t₀ := 1
  hR := one_pos
  ht₀ := one_pos
  f := (0 : SchwartzMap Spacetime4 ℂ)
  hf_bdd := fun _ h ↦ (h rfl).elim
  hf_pos := fun _ h ↦ (h rfl).elim
  hf_im := fun _ ↦ rfl
  hf_re_nonneg := fun _ ↦ le_rfl
  hf_int_pos := one_pos
