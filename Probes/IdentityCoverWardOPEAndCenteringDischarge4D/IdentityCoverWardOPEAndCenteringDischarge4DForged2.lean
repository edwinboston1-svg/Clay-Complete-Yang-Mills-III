/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-!
# Forged Control 2 (`WC2c` scaling-exponent bend): `p_uv (.scalar0pp) = 3` instead of `= 4`

Bends `hp4 : p_uv (embedTag4D .scalar0pp) = 4` in
`idc_scalar0pp_unconditional_annulus_mgf_coupling_radii` to `= 3`.
Countermodel: at `p_uv (.scalar0pp) = 3`, `idcRawField` multiplies `rescaledCubeField` (`~ a_m⁻⁴`)
by `a_m³`, leaving an uncompensated `a_m⁻¹ = (M₁ * 2^m) / ℓ_conf → +∞` factor inside `Real.exp`,
diverging past `12` at fixed `R = 1` as `m → ∞`.
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged2

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

noncomputable section

theorem forged_scalar_puv_three
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf c_weib0 : ℝ},
        0 < ℓ_conf → 0 < c_weib0 →
        ∀ (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
          (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ),
          p_uv (embedTag4D .scalar0pp) = 3 →
          ∀ (m R : ℕ), 1 ≤ R →
            let M_m := twoLoopTorusSide M₁ K m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            have : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
            1 ≤ β_m →
            4 * A_G * (1 + Real.log β_m) * (R : ℝ) ^ 4 ≤
              killingRatio L * c_weib0 * (L.repDim : ℝ) * β_m →
            ymExpect4D G L.carrier.wilsonPlaq β_m (cube4 M_m)
              (fun U ↦ Real.exp ((c_weib0⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G L.carrier.wilsonPlaq β_m M_m R
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
                    (embedTag4D .scalar0pp) m) 0 U|)) ≤ 12 := by
  obtain ⟨A_G, hAG, hC⟩ := idc_scalar0pp_unconditional_annulus_mgf_coupling_radii L
  refine ⟨A_G, hAG, ?_⟩
  intro d_F F_faith ℓ_conf c_weib0 hℓ hc_w M₁ hM₁ β_cross δβ K base p_uv hp3
  have : NeZero M₁ := hM₁
  exact hC (d_F := d_F) F_faith (ℓ_conf := ℓ_conf) (c_weib0 := c_weib0)
    hℓ hc_w M₁ β_cross δβ K base p_uv hp3

end

end Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DForged2
