import Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

set_option autoImplicit false

namespace Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4DProbe2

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
open Aperanton.RegionConditionalExpectation4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control hands the equality at the one configuration `W`
-- where the row asks it at every pair of outside configurations).
theorem unbent_forged1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ (u_in : Subtype (domIntLinkPred M D) → G)
      (W₁ W₂ : Link4D (cube4 M) → G),
      Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₂)) :
    domSeamCondExpect G s β M D 1 Φ W = domCondExpect G s β M D Φ W ∧
    fullSeamInterpExpect G s β M D 1 Φ = ymExpect4D G s β (cube4 M) Φ ∧
    domSeamCondExpect G s β M D 0 Φ W = fullSeamInterpExpect G s β M D 0 Φ ∧
    domSeamCondExpect G s β M D 0 Φ W - fullSeamInterpExpect G s β M D 0 Φ = 0 ∧
    domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ =
      (∫ t in (0 : ℝ)..1, (β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))))) ∧
    (0 < β →
      |domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ| ≤
        β * ∑ p ∈ domSeamPlaqs M D,
          sSup ((fun t : ℝ ↦
            |domSeamCov G s β M D W t Φ
                (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
              |fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))|) ''
            Set.Icc 0 1)) :=
  @freeSeam_zero_decoupling_and_exact_ftc_diff G
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs β M inferInstance D Φ hΦ W hΦ_int

-- The unbent copy of `Forged2` (the control asks the power `R ^ 6` for `R ^ 8` in the first
-- covariance bound) and of `Forged3` (the control asks the weight 1 for the exponential
-- weight): `FSSD2a` kept whole for every group.
theorem unbent_forged2_3
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin M_ext δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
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
    (hseam_dom : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |domSeamCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) W t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun u_in ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D
            (patchDomLinks (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in W) p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hseam_full : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |fullSeamCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun U ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D U p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (7500 * C_lin)) * Φ_ext m R W))) ≤ M_ext) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤
        max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) :=
  @hmgf_shell_of_freeSeam_bdryCov_and_extMGF G_sc
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    d_sc F_sc ℓ_conf C_mgf C_dip C_lin M_ext δ₀ δ_uv R₀
    hℓ hC_mgf hC_dip hC_lin hM_ext huv_pos hR₀
    M₁ inferInstance K hK_top β_sc hβ_top
    Φ_ext hΦ_ext_meas hΦ_ext_nn hΦ_ext_one hΦ_ext_bdd hseam_dom hseam_full hext_mgf

-- The unbent copy of `Forged4` (the control asks `48 * c_tilt ≤ β` for
-- `48 * c_tilt * R ^ 4 ≤ β`).
theorem unbent_forged4
    {m R : ℕ} [NeZero (2 * m)] (hm2 : 2 ≤ m)
    {β c_tilt : ℝ} (hβ : 0 < β) (hc_nn : 0 ≤ c_tilt)
    (hθβ : 48 * c_tilt * (R : ℝ) ^ 4 ≤ β) :
    ymExpect4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq
        β (cube4 (2 * m))
        (fun W ↦ Real.exp (c_tilt *
          eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R W)) ≤ Real.exp 50 :=
  sun_eightFaceExtFlux_mgf_couplingRadii_and_schf_tail.{0}.1
    (m := m) (R := R) (β := β) (c_tilt := c_tilt) hm2 hβ hc_nn hθβ

-- The unbent copy of `Forged5` and of `Forged6`: `FSSD2b`, the row of the module that ends at
-- the two bounds of `hoffB`, kept whole at the kernel's SU(2) (`SU2Group`) for every faithful
-- carrier.
theorem unbent_forged5_6
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    {ℓ_conf C_mgf C_dip C_lin M_ext C_lf γ_lf δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hC_lf : 0 ≤ C_lf) (hγ_lf : 0 < γ_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hR₀ : 1 ≤ R₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_nn : ∀ (m R : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group),
      0 ≤ Φ_ext m R W)
    (hΦ_ext_one : ∀ (m R : ℕ), Φ_ext m R 1 = 0)
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group, Φ_ext m R W ≤ B_ext)
    (hseam_dom : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |domSeamCov SU2Group F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) W t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun u_in ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D
            (patchDomLinks (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in W) p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hseam_full : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |fullSeamCov SU2Group F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun U ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D U p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (7500 * C_lin)) * Φ_ext m R W))) ≤ M_ext)
    (hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(γ_lf * (R : ℝ)))) :
    ∃ C₀_F : ℝ,
      C₀_F = 2 * max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) *
        ((24 : ℝ) ^ 4 * C_mgf) * (1 + δ_uv ^ (-7 : ℤ)) ∧
      1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
  hoffB_of_freeSeam_bdryCov_and_extMGF F_sc
    hℓ hC_mgf hC_dip hC_lin hM_ext hC_lf hγ_lf huv_pos huv_le1 hR₀ hK_top hβ_top
    Φ_ext hΦ_ext_meas hΦ_ext_nn hΦ_ext_one hΦ_ext_bdd hseam_dom hseam_full hext_mgf hlf_span

#print axioms unbent_forged1
#print axioms unbent_forged2_3
#print axioms unbent_forged4
#print axioms unbent_forged5_6

end Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4DProbe2
