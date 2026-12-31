import Aperanton.RoughStoppingDomainStrongMarkov4D

-- Probe of `Aperanton.RoughStoppingDomainStrongMarkov4D`, written 2026-11-30.
-- Each theorem below restates a public statement of the module with every hypothesis in view
-- and closes it by the module's own theorem.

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

/-- Section 1: the good event and the event `roughStopDom = D` are measurable. -/
theorem sdsm_probe_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (z : Site4D (cube4 M))
    (D : Finset (Site4D (cube4 M))) :
    MeasurableSet (roughSpanGoodEvent s δ₀ M z R) ∧
      MeasurableSet {U : Link4D (cube4 M) → G | roughStopDom s δ₀ M z R U = D} :=
  ⟨(roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.1,
    (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.2.1 D⟩

/-- Section 2: the tower law of Wilson's measure over the interior links of any finite site set,
    with no hypothesis on the measure. -/
theorem sdsm_probe_tower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M)))
    {g f : (Link4D (cube4 M) → G) → ℝ}
    (hg_meas : Measurable g) {Mg : ℝ} (hg_bdd : ∀ U, |g U| ≤ Mg) (hf_cont : Continuous f)
    (hg_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ domIntLinkPred M D e → U₁ e = U₂ e) → g U₁ = g U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ g U * f U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ g U * domCondExpect G s β M D f U) :=
  ymExpect4D_domCondExpect_tower hs β D hg_meas hg_bdd hf_cont hg_ext

/-- Section 2: the factorization at the random stopping domains, with no hypothesis on the
    measure. -/
theorem sdsm_probe_factorization
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (x : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 4 ≤ torusInfDist M (x i) (x j))
    (f : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_loc : ∀ i U₁ U₂,
      (∀ e : Link4D (cube4 M), torusInfDist M (x i) e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) →
      f i U₁ = f i U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R).indicator
          (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R).indicator
          (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, domCondExpect G s β M (roughStopDom s δ₀ M (x i) R U) (f i) U) :=
  ymExpect4D_kPoint_stoppingDom_factorization hs β δ₀ hR hM x hsep f hf_cont hf_loc

/-- Section 2: from the exponential moment at the stopping shell (`hmgf_shell`), the `k`-th
    moment and the `k`-point function on the good event. -/
theorem sdsm_probe_moment_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (hk : 1 ≤ k)
    (x : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 4 ≤ torusInfDist M (x i) (x j))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (z v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (z + v) (shiftConfig v U) = ψ z U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) →
      ψ z U₁ = ψ z U₂)
    {B_raw θ M_mgf : ℝ} (hB_nn : 0 ≤ B_raw) (hψ_bdd : ∀ U, |ψ 0 U| ≤ B_raw) (hθ : 0 < θ)
    (hmgf_shell : ymExpect4D G s β (cube4 M)
      (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
        (fun U ↦ Real.exp (θ * |stopCondCentred G s β δ₀ M 0 R ψ U|))) ≤ M_mgf) :
    ymExpect4D G s β (cube4 M)
        (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
          (fun U ↦ |stopCondCentred G s β δ₀ M 0 R ψ U| ^ k)) ≤
        M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k ∧
      |ymExpect4D G s β (cube4 M)
          (fun U ↦ (⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R).indicator
            (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, centred s β (cube4 M) ψ (x i) U)| ≤
        M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k :=
  ymExpect4D_kPoint_stoppingDom_le_of_shell_subexp_mgf hs β δ₀ hR hM hk x hsep ψ hψ_cont
    hψ_shift hψ_loc hB_nn hψ_bdd hθ hmgf_shell

/-- Section 3: the linear-`k!` form of `hoffB` on the rescaled cube field, FROM the two
    hypotheses `hmgf_shell` and `hlf_span` along the schedule. -/
theorem sdsm_probe_hoffB_from_shell_mgf_and_tail
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf M_mgf C_lf γ_lf δ₀ δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hM_mgf : 1 ≤ M_mgf)
    (hC_lf : 0 ≤ C_lf) (hγ_lf : 0 < γ_lf) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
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
  (faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail F_sc hℓ hC_mgf hM_mgf hC_lf hγ_lf
    huv_pos huv_le1 hK_top β_sc hmgf_shell hlf_span).2.1

/-- Section 4: on the even torus the SU(2) vacuum lies in the good event, and the flux
    configuration with every plaquette at the centre element does not. -/
theorem sdsm_probe_su2_vacuum_and_flux
    {m R q : ℕ} [NeZero (2 * m)] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ 2 * m)
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    {δ₀ : ℝ} (hδ0_pos : 0 < δ₀) (hδ0_le2 : δ₀ ≤ 2)
    (hsmall_mag : (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6 < δ₀) :
    (1 : Link4D (cube4 (2 * m)) → SU2Group) ∈
        roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 R ∧
      ∃ U_bad : Link4D (cube4 (2 * m)) → SU2Group,
        U_bad ∉ roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀
          (2 * m) 0 R := by
  obtain ⟨⟨hvac, _, _⟩, _, _, U_bad, _, hbad, _⟩ :=
    su2_stoppingDomain_vacuum_constField_and_roughRay_foils hR hM hq1 hqm hδ0_pos
      hδ0_le2 hsmall_mag
  exact ⟨hvac, U_bad, hbad⟩

end Aperanton.Probes.RoughStoppingDomainStrongMarkov4D
