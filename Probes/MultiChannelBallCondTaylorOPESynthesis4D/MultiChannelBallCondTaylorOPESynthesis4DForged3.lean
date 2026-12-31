/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

/-! # Forged control 3 of `MultiChannelBallCondTaylorOPESynthesis4D`: `0 < z_norm` is weakened to
`0 ≤ z_norm`; the application must be refused at `hz`. -/

set_option autoImplicit false

namespace Aperanton.MultiChannelBallCondTaylorOPESynthesis4DForged3

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

theorem forged_z_nonneg
    {ℓ_conf γ_lf z_norm : ℝ} (hℓ : 0 < ℓ_conf) (hγ : 0 < γ_lf) (hz : 0 ≤ z_norm)
    (M₁ : ℕ) [NeZero M₁] (D_pow : ℕ) :
    Tendsto
      (fun m : ℕ ↦ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ D_pow *
        Real.exp (-(γ_lf * (mcboPairBallRadius z_norm (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))
      atTop (𝓝 0)
    :=
  pow_inv_twoLoopSpacing_mul_exp_pairBallRadius_tendsto_zero hℓ hγ hz M₁ D_pow

end Aperanton.MultiChannelBallCondTaylorOPESynthesis4DForged3
