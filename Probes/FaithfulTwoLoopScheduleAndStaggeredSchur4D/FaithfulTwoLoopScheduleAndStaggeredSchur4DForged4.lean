/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

-- Forged4: hands `theoryDefect <= 1` where `ColdAt` (`theoryDefect <= 1 / 80`) is required.
example (M : ℕ) [NeZero M] (𝒜 : Set (SideTheory (Spin4kGroup 2)))
    (hunb : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      wilsonTheory (Spin4kGroup 2)
        (spin4kDiracFaithfulCarrier 2 le_rfl).continuous_wilsonPlaq β ∈ 𝒜)
    (hcold_bad : ∀ T ∈ 𝒜, theoryDefect (Spin4kGroup 2) T M ≤ 1) : False :=
  faithful_not_coldAt_of_unbounded_wilsonTheory_mem (M := M)
    (spin4kDiracFaithfulCarrier 2 le_rfl) hunb hcold_bad
