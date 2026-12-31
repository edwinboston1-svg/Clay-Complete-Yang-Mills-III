import Aperanton.RoughStoppingDomainStrongMarkov4D

-- Supplementary control 6 of `Aperanton.RoughStoppingDomainStrongMarkov4D`, written 2026-12-01.
-- It is the control that Sections 44 and 45 of the covariant page staked as `Forged3`: the rate
-- of the tail `hlf_span` of `SDSM3` weakened from `0 < γ_lf` to `0 ≤ γ_lf` (at `γ_lf = 0` the
-- tail hypothesis asks no decay in the radius). Its unbent twin is the theorem
-- `sdsm_probe_hoffB_from_shell_mgf_and_tail` of the probe file, which differs from the theorem
-- below in this one hypothesis and compiles. Must be rejected at `hγ_lf_weak`.

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D

namespace Aperanton.Probes.RoughStoppingDomainStrongMarkov4D

/-- **Forged6:** the linear-`k!` form of `hoffB` claimed with a rate `γ_lf` that is only known
    to be nonnegative (the theorem asks `0 < γ_lf`). Must be rejected. -/
theorem forged6_hoffB_from_tail_rate_nonneg
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf M_mgf C_lf γ_lf δ₀ δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hM_mgf : 1 ≤ M_mgf)
    (hC_lf : 0 ≤ C_lf) (hγ_lf_weak : 0 ≤ γ_lf) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    (hmgf_shell : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let M_m := twoLoopTorusSide M₁ K m
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤ M_mgf)
    (hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(γ_lf * (R : ℝ)))) :
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          (2 * M_mgf * ((24 : ℝ) ^ 4 * C_mgf) * (1 + δ_uv ^ (-7 : ℤ))) ^ k *
            (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  (faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail F_sc hℓ hC_mgf hM_mgf hC_lf hγ_lf_weak
    huv_pos huv_le1 hK_top β_sc hmgf_shell hlf_span).2.1

end Aperanton.Probes.RoughStoppingDomainStrongMarkov4D
