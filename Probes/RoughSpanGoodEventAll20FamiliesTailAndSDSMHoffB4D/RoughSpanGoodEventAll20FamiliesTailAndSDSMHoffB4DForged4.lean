/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

/-!
# Forged Control 4: Pigeonhole Exponent `96 = 24 * 4` Bent to `95` in `RSGT3a` (`§9BJ.3`)

Countermodel: `96 = 24 * 4` is the exact cardinality of `CubeFace4D × (Fin 2 × Fin 2)`; weakening
`u ^ 96` (`u = (200 * exp kappaBanachUV)⁻¹ < 1`) to the strictly larger bound `u ^ 95` breaks
`(u ^ 96) ^ (R / 96 + 1) ≤ u ^ R` at `R = 95`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

theorem forged_ninety_five_pigeonhole_exponent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (k_pigeon : ℕ) (_hk : k_pigeon ≤ 95) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n R : ℕ} [NeZero M], M = 2 * n → 1 ≤ R →
      ∀ (z : Site4D (cube4 M)) {β δ₀ : ℝ}, 1 ≤ β →
        C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
          Real.exp (-(β * (δ₀ * (d : ℝ)))) ≤
            ((200 * Real.exp kappaBanachUV)⁻¹) ^ k_pigeon →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_rate, hC_pos, hbound⟩ := cubeSpanGoodEvent4D_compl_expect_le_evenBox F
  refine ⟨C_rate, hC_pos, fun {M n R} _ hM hR1 z {β δ₀} hβ hthresh_bent ↦ ?_⟩
  exact hbound hM hR1 z hβ hthresh_bent

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged4
