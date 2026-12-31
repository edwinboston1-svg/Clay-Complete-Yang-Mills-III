/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

/-!
# Forged Control 4 (`IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged4`)

Relaxes `0 < ℓ_conf` to `0 ≤ ℓ_conf` in
`anomalyAndOPEKernelAtLatticeLimit_imp_shellWardOPEKernel`. Must fail to compile (`LEAN_RC=1`,
`errors=1`, `warnings=0`, `mvars=0`); refuted by `p5d_forged4_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged4

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

theorem forged_anomalyKernel_with_zero_length
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ_nn : 0 ≤ ℓ_conf)
    (hanom : Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf :=
  anomalyAndOPEKernelAtLatticeLimit_imp_shellWardOPEKernel
    (G := G) (d_sc := d_sc) (ℓ_conf := ℓ_conf) L F_sc hℓ_nn hanom

end Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged4
