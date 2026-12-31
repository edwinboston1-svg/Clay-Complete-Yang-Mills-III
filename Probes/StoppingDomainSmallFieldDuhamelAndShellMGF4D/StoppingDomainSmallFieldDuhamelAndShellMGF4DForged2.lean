/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D

/-!
# Forged Control 2 for `Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D`

Drops the integrated Boltzmann MGF bound `hext_mgf` on `Φ_ext` in
`hmgf_shell_of_stoppingDom_bdryDipole_and_coldWallShift` (`§9BK.4`), replacing the exponential
weight `Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (3750 * C_lin)) * Φ_ext m R W)` with `1`. Falsified
because without `hext_mgf`, setting `Φ_ext m R W = 10 * β_sc m * R ^ 8` (`C_lin = 1`) makes
`hbdry_dip` hold vacuously even when `hmgf_shell` fails.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D

namespace Aperanton.Probes.StoppingDomainSmallFieldDuhamelAndShellMGF4D

/-- **Forged2 (`§9BK.4`):** claims `hmgf_shell` without the exponential Boltzmann MGF bound on
    `Φ_ext m R W` under `ymExpect4D`. Must be rejected by the kernel. -/
theorem forged2_missing_exterior_mode_mgf
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hC_cw : 0 ≤ C_cw) (hM_ext : 1 ≤ M_ext)
    (huv_pos : 0 < δ_uv) (hR₀ : 1 ≤ R₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_nn : ∀ (m R : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      0 ≤ Φ_ext m R W)
    (hΦ_ext_one : ∀ (m R : ℕ), Φ_ext m R 1 = 0)
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hbdry_dip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domBdryPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1 W t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun u_in ↦
            F_sc.wilsonPlaq (plaquetteHolonomy4D
              (patchDomLinks (twoLoopTorusSide M₁ K m)
                (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in W) p) -
            F_sc.wilsonPlaq (plaquetteHolonomy4D
              (patchDomLinks (twoLoopTorusSide M₁ K m)
                (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in 1) p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hext_trivial : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun _ ↦ (1 : ℝ))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤
        max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) :=
  @hmgf_shell_of_stoppingDom_bdryDipole_and_coldWallShift G_sc
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    d_sc F_sc ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv R₀
    hℓ hC_mgf hC_dip hC_lin hC_cw hM_ext huv_pos hR₀
    M₁ inferInstance K hK_top β_sc hβ_top
    Φ_ext hΦ_ext_meas hΦ_ext_nn hΦ_ext_one hΦ_ext_bdd hbdry_dip hext_trivial hcw_shift

end Aperanton.Probes.StoppingDomainSmallFieldDuhamelAndShellMGF4D
