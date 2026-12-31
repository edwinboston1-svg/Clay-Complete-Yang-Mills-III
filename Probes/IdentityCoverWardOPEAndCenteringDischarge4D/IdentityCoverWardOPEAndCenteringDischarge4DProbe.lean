/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-!
# Positive Probe for `Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D` (`K1`–`K5`)

Exercises all five theorem families (`WC1`–`WC5`):
* `K1`: Riemann-symmetrized & loop-centered tower laws (`#1`, `#4`, `#5`, `curvQuad` observable
  antisymmetry) + compact sup-norm (`#10`, `#12`) + unconditional `.scalar0pp` `hB_sub` (`WC1`).
* `K2`: `p_uv`-generalized origin-to-`n`-point joint Weibull MGF + unconditional `≤ 12` scalar
  coupling-radius MGF (`WC2`).
* `K3`: Local-prefactor Schwinger–Dyson identity + unconditional `m_ord = 0` `hward_G = 0` (`WC3`).
* `K4`: Exterior-factor thick-annulus identity + `0`-spectator Wilson OPE without `hM_spec` (`WC4`).
* `K5`: Full `IC-C4` crown route from `Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp` (`WC5`).

## What this file does not prove
`(UNB)`, `hoffB`, `hseq`, `hmgf`, cold boxes, and the four-dimensional continuum Yang–Mills mass
gap are not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DProbe

open Filter Set Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

noncomputable section

/-- `K1`: `WC1` unconditional centering, Riemann symmetries, sup-norm, and `.scalar0pp` `hB_sub`. -/
theorem k1_riemLoopCentered_and_scalar_subExp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf c : ℝ} (hℓ : 0 < ℓ_conf) (hc : 0 < c)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base
    let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j))
    (∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_rl α m 0) =
        0) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      P_rl.Z_curvQuad j i k l m = P_rl.Z_curvQuad i j k l m ∧
      P_rl.Z_curvQuad i j l k m = P_rl.Z_curvQuad i j k l m ∧
      P_rl.Z_curvQuad k l i j m = P_rl.Z_curvQuad i j k l m) ∧
    (∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K P_rl p_uv (embedTag4D .scalar0pp) m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  intro _ P_rl φ_0pp
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) base φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
      (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m)) x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
      (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m)) x).2)
  exact ⟨fun α m ↦ hrl.2.2.2.2.2.1 α m 0, hrl.2.2.2.1,
    idcRawField_scalar0pp_subExp_unconditional L F_faith hℓ M₁ β_cross δβ K P_rl p_uv hc⟩

/-- `K2`: `WC2c` unconditional `≤ 12` scalar annulus MGF at coupling-controlled radii. -/
theorem k2_scalar0pp_annulus_mgf_coupling_radii
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf c_weib0 : ℝ},
        0 < ℓ_conf → 0 < c_weib0 →
        ∀ (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
          (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ),
          p_uv (embedTag4D .scalar0pp) = 4 →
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
                    (embedTag4D .scalar0pp) m) 0 U|)) ≤ 12 :=
  idc_scalar0pp_unconditional_annulus_mgf_coupling_radii L

/-- `K3`: `WC3a` + `WC3c` local-prefactor Schwinger–Dyson & unconditional `m_ord = 0` `hward_G`. -/
theorem k3_localPrefactor_sd_and_m0_ward_zero
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (P_ctr : CurvatureRenormTower4D)
    (ξ₀ : Fin 1 → FullChannelIdx4D) (i₀ : Fin 1) (ν_dir : Fin 4)
    (G_s : OffDiagSchwartzSubmodule 1) (m : ℕ) :
    have : ∀ r : ℕ, NeZero (twoLoopTorusSide M₁ K r) := fun r ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K r).ne'⟩
    let φ_0pp := fun r : ℕ ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
      (twoLoopBetaSchedule G L β_cross δβ r) (cube4 (twoLoopTorusSide M₁ K r))
    latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 1
      (Function.update
        (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
          P_ctr (ξ₀ j) m) i₀
        (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp
          P_ctr (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1 = 0 :=
  (idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K hK_top P_ctr).1
    ξ₀ i₀ ν_dir G_s m

/-- `K4`: `WC4a` exterior-factor thick-annulus identity on `ymExpect4D`. -/
theorem k4_ext_mul_centred_prod_eq_annulus
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc k : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (σ : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 3 ≤ torusInfDist M (σ i) (σ j))
    (H_ext : (Link4D (cube4 M) → G) → ℝ) (hH_cont : Continuous H_ext)
    (hH_ext : ∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * R) (σ i) e → U₁ e = U₂ e) →
      H_ext U₁ = H_ext U₂)
    (ψ : Fin k → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ (i : Fin k) (z : Site4D (cube4 M)), Continuous (ψ i z))
    (hψ_loc : ∀ (i : Fin k) (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ i z U₁ = ψ i z U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ H_ext U * ∏ i : Fin k, centred s β (cube4 M) (ψ i) (σ i) U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ H_ext U * ∏ i : Fin k, annulusCondCentred G s β M R (ψ i) (σ i) U) :=
  ymExpect4D_ext_mul_centred_prod_eq_annulusCondCentred_prod G hs β hR hr_le σ hsep
    H_ext hH_cont hH_ext ψ hψ_cont hψ_loc

/-- `K5`: `WC5e` crown route from the 39-conjunct Wall-3B.1 reduced bundle. -/
theorem k5_route_from_wardOPEReduced
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_wo : Layer3BIdentityCoverWardOPEReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_wardOPEReduced L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_wo

end

end Aperanton.IdentityCoverWardOPEAndCenteringDischarge4DProbe
