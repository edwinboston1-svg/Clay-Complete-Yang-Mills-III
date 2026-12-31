/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

/-!
# Forged Control 3: Sublinear Ratio `n_seq / N_seq → 0` Bent to `→ 1` in `SLTA2b`

Countermodel: when `n_seq = N_seq` (`ratio = 1`), `exactAxis0Defect β N ≤ log (3 / 2) ≈ 0.405`
allows `swapDefect4D β N = 0.4 > 1 / 80 = 0.0125`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.UnboundedCold
open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

theorem forged_unit_ratio_eventuallyCold
    (R : ContUnitaryRep SU2Group 2)
    {β_seq : ℕ → ℝ} (hβ_nn : ∀ m : ℕ, 0 ≤ β_seq m) (hβ_top : Tendsto β_seq atTop atTop)
    (N_seq n_seq : ℕ → ℕ) [∀ m : ℕ, NeZero (N_seq m)] [∀ m : ℕ, NeZero (n_seq m)]
    (hrat_bent : Tendsto (fun m : ℕ ↦ (n_seq m : ℝ) / (N_seq m : ℝ)) atTop (𝓝 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsub_ev : ∀ᶠ m : ℕ in atTop,
      exactAxis0Defect SU2Group R (β_seq m) (n_seq m) (cubeSlice4D (N_seq m)) ≤
        Real.log (2 - δ)) :
    (∀ᶠ m : ℕ in atTop,
      swapDefect4D SU2Group (charPlaq SU2Group R) (β_seq m) (N_seq m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group R)) :=
  @eventuallyCold_and_unboundedCold_of_sublinear_subLogTwo SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β_seq hβ_nn hβ_top N_seq n_seq inferInstance inferInstance
    hrat_bent δ hδ0 hδ1 hsub_ev

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged3
