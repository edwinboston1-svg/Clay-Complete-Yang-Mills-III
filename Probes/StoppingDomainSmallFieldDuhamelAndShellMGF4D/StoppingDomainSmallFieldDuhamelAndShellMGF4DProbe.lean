/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D

/-!
# Probe for `Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D`

Exercises `SDSD1`–`SDSD4` (`card_domBdryPlaqs_le_of_subset_ball`,
`domAction_diff_eq_ext_add_bdry`, `duhamelDomExpect_endpoints_and_ftc`,
`domCondExpect_sub_coldWall_le_sum_bdryCov`, `abs_stopCondCentred_le_two`,
`hmgf_shell_of_stoppingDom_bdryDipole_and_coldWallShift`,
`hoffB_of_stoppingDom_bdryDipole_and_coldWallShift`,
`all20_stoppingDom_clamp_and_coldWall_zero`, `stoppingExtSmoothEnergy4D`, and
`su2_stoppingDomain_coldWall_zero_clamp_and_bdryCard`), binding `ymExpect4D`.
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
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D

namespace Aperanton.Probes.StoppingDomainSmallFieldDuhamelAndShellMGF4D

/-- Section 1 (`SDSD1`): `O(R ^ 4)` boundary plaquette cardinality and action decomposition. -/
theorem sdsd_probe_bdry_and_action {G : Type*} [Group G] (s : G → ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (D : Finset (Site4D (cube4 M))) (houter : ∀ v ∈ D, torusInfDist M 0 v < 2 * R)
    (W₁ W₂ : Link4D (cube4 M) → G)
    (u_in : Subtype (domIntLinkPred M D) → G) :
    (domBdryPlaqs M D).card ≤ 3750 * R ^ 4 ∧
    (∑ p : Plaquette4D (cube4 M), s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p)) -
      (∑ p : Plaquette4D (cube4 M), s (plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p)) =
    domExtActionDiff4D s M D W₁ W₂ +
      ∑ p ∈ domBdryPlaqs M D,
        (s (plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p) -
          s (plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p)) :=
  ⟨((card_domBdryPlaqs_le_of_subset_ball.{0} hR hM D).1 houter).2.2,
    domAction_diff_eq_ext_add_bdry s M D W₁ W₂ u_in⟩

/-- Section 2 (`SDSD2`): boundary Duhamel endpoints and cold-wall covariance bound. -/
theorem sdsd_probe_duhamel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in W) = Φ (patchDomLinks M D u_in 1)) :
    duhamelDomExpect G s β M D 1 W 0 Φ = domCondExpect G s β M D Φ 1 ∧
    duhamelDomExpect G s β M D 1 W 1 Φ = domCondExpect G s β M D Φ W ∧
    |domCondExpect G s β M D Φ W - domCondExpect G s β M D Φ 1| ≤
      β * ∑ p ∈ domBdryPlaqs M D,
        sSup ((fun t : ℝ ↦ |duhamelDomCov G s β M D 1 W t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p) -
            s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))|) '' Set.Icc 0 1) :=
  ⟨(duhamelDomExpect_endpoints_and_ftc hs β D 1 W hΦ).1,
    (duhamelDomExpect_endpoints_and_ftc hs β D 1 W hΦ).2.1 hΦ_int,
    domCondExpect_sub_coldWall_le_sum_bdryCov hs hβ D hΦ W hΦ_int⟩

/-- Section 3 (`SDSD3`, `§9BK`): `W`-dependent exterior-mode `hmgf_shell` and `hoffB` weld. -/
theorem sdsd_probe_hoffB_weld
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext C_lf γ_lf δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hC_cw : 0 ≤ C_cw) (hM_ext : 1 ≤ M_ext)
    (hC_lf : 0 ≤ C_lf) (hγ_lf : 0 < γ_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hR₀ : 1 ≤ R₀)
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
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (3750 * C_lin)) * Φ_ext m R W))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4))
    (hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(γ_lf * (R : ℝ)))) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  obtain ⟨C₀_F, _, h1, hlin, _⟩ := hoffB_of_stoppingDom_bdryDipole_and_coldWallShift
    F_sc hℓ hC_mgf hC_dip hC_lin hC_cw hM_ext hC_lf hγ_lf huv_pos huv_le1 hR₀
    hK_top hβ_top Φ_ext hΦ_ext_meas hΦ_ext_nn hΦ_ext_one hΦ_ext_bdd
    hbdry_dip hext_mgf hcw_shift hlf_span
  exact ⟨C₀_F, h1, hlin⟩

/-- Section 4 (`SDSD4`): concrete unconditional `SU(2)` / `SU(3)` `ymExpect4D` and `U_unif`
    verification (`§9BK`). -/
theorem sdsd_probe_concrete_su2_su3_and_unif (β θ : ℝ) (hθ : 0 ≤ θ) :
    ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 16)
      (Set.indicator
        (roughSpanGoodEvent (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq (1 / 2) 16 0 1)
        (fun U ↦ Real.exp (θ *
          |stopCondCentred (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            β (1 / 2) 16 0 1
            (plaqCubeCellField (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq) U|))) ≤
      Real.exp (2 * θ) ∧
    (domBdryPlaqs (2 * 8)
      (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (1 / 2) (2 * 8) 0 2
        (1 : Link4D (cube4 (2 * 8)) → SU2Group))).card ≤ 39366 ∧
    stoppingExtSmoothEnergy4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (1 / 2) (2 * 8) 2 1 = 0 := by
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hunif := su2_stoppingDomain_coldWall_zero_clamp_and_bdryCard.2.2.2.2
    (m := 8) (R := 2) (by decide) (by decide)
    (δ₀ := 1 / 2) (θ₀ := Real.pi / 2)
    (by norm_num) (by norm_num)
    (div_pos Real.pi_pos zero_lt_two) (by linarith [Real.pi_pos])
    (by linarith) (by linarith [Real.pi_pos])
  exact ⟨su2_stoppingDomain_coldWall_zero_clamp_and_bdryCard.2.2.1 3 16 (by decide) (by decide)
      β (1 / 2) θ hθ,
    (su2_stoppingDomain_coldWall_zero_clamp_and_bdryCard.2.2.2.1 (m := 8) rfl
      (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 2)).2.1,
    hunif.2.1⟩

end Aperanton.Probes.StoppingDomainSmallFieldDuhamelAndShellMGF4D
