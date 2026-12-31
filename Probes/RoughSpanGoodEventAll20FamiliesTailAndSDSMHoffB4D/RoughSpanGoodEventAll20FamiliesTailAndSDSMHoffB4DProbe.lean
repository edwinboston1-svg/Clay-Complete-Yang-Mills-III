/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

/-!
# Positive Probe for `Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D`

Instantiates `RSGT1d`, `RSGT3a`, `RSGT3c` (unconditional `ymExpect4D` stopping-domain tail along
`β_sc m = m`, the unbent twin of `Forged1`), and `RSGT4` on `SU2Group` and `SUNGroup 3`.

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DProbe

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

/-- `RSGT1d` + `RSGT4`: Concrete `SU(2)` inclusion, zero-threshold foil, and `SUNGroup 3` rate. -/
theorem probe_su2_su3_roughSpan_tail :
    (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq (1 / 48) 16 0 2)ᶜ ⊆
      (cubeSpanGoodEvent4D su2FaithfulCarrierRSGT.wilsonPlaq (1 / 48) 16 0 2)ᶜ ∧
    cubeSpanGoodEvent4D su2FaithfulCarrierRSGT.wilsonPlaq 0 16 0 2 = ∅ ∧
    ∃ C_rate : ℝ, 0 < C_rate := by
  have hsub := roughSpanGoodEvent_compl_subset_cubeSpanGoodEvent4D_compl
    su2FaithfulCarrierRSGT.wilsonPlaq (1 / 48) (M := 16) (R := 2) (by decide) 0
  have hfoil := (su2_zeroThreshold_foil_and_weakCoupling_tail.1
    (M := 16) (R := 2) (by decide) (by decide) le_rfl 1).1
  obtain ⟨C_rate, hC_pos, _⟩ :=
    cubeSpanGoodEvent4D_compl_expect_le_evenBox (sunFaithfulGaugeCarrier 3 (by decide))
  exact ⟨hsub, hfoil, C_rate, hC_pos⟩

/-- `RSGT3c` (`§9BJ.3`): Unconditional `ymExpect4D` tail bound on `SU(2)` and `SU(3)` along `m`. -/
theorem probe_rsgt3c_su2_and_su3_measure_tail :
    (∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R → 4 * R + 4 ≤ M →
      ∀ z : Site4D (cube4 M),
        ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (m : ℝ) (cube4 M)
            ((roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq (1 / 48) M z R)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R → 4 * R + 4 ≤ M →
      ∀ z : Site4D (cube4 M),
        ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (m : ℝ) (cube4 M)
            ((roughSpanGoodEvent (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
              (1 / 48) M z R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ)))) :=
  ⟨roughSpanGoodEvent_hlf_span_of_tendsto_atTop su2FaithfulCarrierRSGT
    (by norm_num) tendsto_natCast_atTop_atTop,
   roughSpanGoodEvent_hlf_span_of_tendsto_atTop (sunFaithfulGaugeCarrier 3 (by decide))
    (by norm_num) tendsto_natCast_atTop_atTop⟩

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DProbe
