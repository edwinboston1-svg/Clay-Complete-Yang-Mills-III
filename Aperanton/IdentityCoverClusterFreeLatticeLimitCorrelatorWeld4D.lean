import Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D
import Aperanton.IdentityCoverClusterDischarge4D
import Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

/-!
# The identity cover's Layer-3B bundles at one lattice limit of any schedule give the Clay-complete
  target on the correlators (`Aperanton.IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D`)

Staked before any library text of this file in section 13.21 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`ICL1` to `ICL4`. 2026-12-03.

## What this file proves

The library discharges the raw Layer-3B data of a lattice limit (the mixed limits, the tensor
system, the Ward clause, the excitation and spectral clauses, the operator-product data) from
bundles of statements on the lattice at the identity cover of a simply connected group. Its
consumers of those bundles take the three hypotheses on the two-loop schedule and conclude the
target with the lattice-typed clause on asymptotic freedom. Here the same bundles are consumed at
one lattice limit of a schedule whose couplings are only positive and divergent, for the target
on the correlators.

- `ICL1` (`reduced_of_clusterFree_of_nonneg`): the library's `IC-C3` with the non-negativity of
  the cover couplings as its hypothesis on the schedule: under one cold box at every dyadic side
  and `m ≤ K m`, the cluster-free bundle `Layer3BIdentityCoverClusterFreeHyp` gives the reduced
  bundle at the rate `log (20/17) / ℓ_conf`.
- `ICL2` (`clusterFree_of_cloverAndEvenJet`): the seven reductions of the library's kernel line
  composed at one lattice limit: the bundle `Layer3BIdentityCoverCloverAndEvenJetKernelHyp` gives
  the cluster-free bundle (through the anomaly-and-product kernel, the shell Ward kernel, the
  minimal Ward kernel, the polynomial tower, the minimal core and the Ward-product bundle).
- `ICL3` (`clayCompleteCorrelator_of_identityCover_clusterFree_at_latticeLimit`): at one lattice
  limit of a simply connected group whose carrier `F_sc` has the plaquette function and the
  Killing ratio of the carrier of record, with the laws, the Euclidean fields, the gap
  `log (20/17) / ℓ_conf`, a non-zero fourth cumulant, the leading and the two-loop matching of
  the site two-point functions and one cold box at every dyadic side, the cluster-free bundle
  gives `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`: `ICL1`, the library's `IB5` (the
  cover bundle at the identity cover), then `PCW4`.
- `ICL4` (`clayCompleteCorrelator_of_identityCover_cloverAndEvenJet_at_latticeLimit`): `ICL3`
  with the kernel bundle of `ICL2` in the place of the cluster-free bundle.

## The hypotheses its rows take

`ICL3` and `ICL4` take the lattice limit `S` with `hlaws`, `ho4`, `hreal`, `hconv`, `hEuc`,
`hgap`, `hUrs`, the matchings `hLat_af` and `hLat_af2` (at a scale `Λ_YM > 0` and a model
`mdl₂`), the cold boxes `hcold` on `swapDefect4D`, `hK_top`, `hKm`, the positivity `hβ_pos` and
the divergence `hβ_top` of the couplings, and one bundle (`hcf` or `hce`).

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D

/-! ## Section 1 (`ICL1`, `ICL2`). The cluster-free bundle: to the reduced bundle; from the kernel
    bundle -/

noncomputable section Cluster

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

/-- **`ICL1`.** The library's `IC-C3` with `0 ≤ β_sc m` as its hypothesis on the schedule. -/
theorem reduced_of_clusterFree_of_nonneg
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hβ0 : ∀ m : ℕ, 0 ≤ β_sc m)
    (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (hcf : Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal (Real.log (20 / 17) / ℓ_conf) := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩ := hcf
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hM₁r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₁
  have hθ : ∀ α, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h | h <;> rw [h] <;> norm_num
  have hP := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    idcPartnerField_laws L F_sc F_faith hℓ M₁ β_cross δβ β_sc K base_renorm p_uv θ_sign hθ
      B_raw hψ_bdd α m
  have hBnd0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      0 ≤ 2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m := fun α m ↦ by
    have h1 := (ha_pos m).le
    have h2 := hB_nn α m
    positivity
  have hBndsub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
    intro α c hc0
    have h1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁) 2 (p_uv α)
      (half_pos hc0)
    have h2 := hB_sub α (half_pos hc0)
    filter_upwards [h1, h2] with m hm1 hm2
    have hsplit : Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) =
        Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) *
          Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    calc 2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m
        = 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α) * B_raw α m := by ring
      _ ≤ Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) *
            Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) :=
          mul_le_mul hm1 hm2 (hB_nn α m) (Real.exp_pos _).le
  have hr_zero : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0) := by
    have h := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).add ha_zero
    rw [add_zero] at h
    refine h.congr fun m ↦ ?_
    push_cast
    ring
  have hmesh := fun (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ) ↦
    mc_meshContraction_twoLoop F_sc.rep hℓ M₁ K hK_top hKm β_sc hβ0 hcold
      (idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv θ_sign)
      (fun α m σ ↦ (hP α m).1 σ) (fun α m σ γ U ↦ (hP α m).2.1 σ γ U) θ_sign hθ
      (fun α m σ U ↦ (hP α m).2.2.1 σ U) (fun α m j σ U ↦ (hP α m).2.2.2.1 j σ U)
      (fun m ↦ m + 1) hr_zero (fun α m σ U V h ↦ (hP α m).2.2.2.2.1 σ U V h)
      (fun α m ↦ 2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m)
      hBnd0 hBndsub (fun α m σ U ↦ (hP α m).2.2.2.2.2 σ U) x n
  refine ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    Real.log (20 / 17) / ℓ_conf, ℓ_conf / (M₁ : ℝ), fun _ ↦ 0,
    fun m ↦ latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G F_sc.rep) (β_sc m)
      (twoLoopSpacing ℓ_conf M₁ m)
      (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv
        θ_sign α m),
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    ?hΔpos, le_rfl, ?hδpos, ?hdiff, ?hgap,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩
  case hΔpos => exact div_pos (Real.log_pos (by norm_num)) hℓ
  case hδpos => exact div_pos hℓ hM₁r
  case hdiff => exact fun n αs F_s ↦ hrefl_sc_asymp n αs F_s
  case hgap =>
    intro x n
    obtain ⟨e, he, hev⟩ := hmesh x n
    have he' : Tendsto (fun m : ℕ ↦ |e m|) atTop (𝓝 0) := by
      have h := he.abs
      rw [abs_zero] at h
      exact h
    refine ⟨fun m ↦ max
        (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G F_sc.rep) (β_sc m)
            (twoLoopSpacing ℓ_conf M₁ m)
            (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm
              p_uv θ_sign α m)) θ_sign x x -
          (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G F_sc.rep) (β_sc m)
            (twoLoopSpacing ℓ_conf M₁ m)
            (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm
              p_uv θ_sign α m)) θ_sign x
            (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) 0,
      fun m ↦ |e m|, he', Filter.Eventually.of_forall fun m ↦ ?_, ?_⟩
    · exact (le_of_eq (max_comm _ _)).trans (le_add_of_nonneg_right (abs_nonneg (e m)))
    · filter_upwards [hev] with m hm
      exact hm.trans (add_le_add le_rfl (le_abs_self (e m)))

/-- **`ICL2`.** The seven reductions of the kernel line at one lattice limit: the clover and
    even-jet kernel bundle gives the cluster-free bundle. -/
theorem clusterFree_of_cloverAndEvenJet
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hce : Layer3BIdentityCoverCloverAndEvenJetKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ
      β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  have h1 := anomalyAndOPEKernel_of_cloverAndEvenJet F_sc L F_faith hℓ M₁ β_cross δβ β_sc K hK_top
    ν₀ hC₀ S hlaws ho4 hreal hce
  have h2 := shellWardOPEKernel_of_anomalyAndOPEKernel F_sc L F_faith hℓ M₁ β_cross δβ β_sc K hK_top
    ν₀ hC₀ S hlaws ho4 hreal h1
  have h3 := minimalWardKernel_of_shellWardOPEKernel F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
    hC₀ S hlaws ho4 hreal h2
  have h4 := polyTowerReduced_of_minimalWardKernel F_sc L F_faith hℓ M₁ β_cross δβ β_sc K ν₀ hC₀ S
    hlaws ho4 hreal h3
  have h5 := minimalCore_of_polyTowerReduced F_sc L F_faith hℓ M₁ β_cross δβ β_sc K ν₀ hC₀ S hlaws
    ho4 hreal h4
  have h6 := wardOPEReduced_of_minimalCore F_sc L F_faith hℓ M₁ β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4
    hreal h5
  exact clusterFree_of_wardOPEReduced F_sc L F_faith hℓ M₁ β_cross δβ β_sc K hK_top ν₀ hC₀ S hlaws
    ho4 hreal h6

end Cluster

/-! ## Section 2 (`ICL3`, `ICL4`). The welds at one lattice limit -/

noncomputable section Limit

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D

/-- **`ICL3`.** At one lattice limit of a simply connected group, the cluster-free bundle of the
    identity cover and one cold box at every dyadic side give the Clay-complete target on the
    correlators: `ICL1` gives the reduced bundle, the library's `IB5` gives the cover bundle at
    the identity cover, and `PCW4` concludes. -/
theorem clayCompleteCorrelator_of_identityCover_clusterFree_at_latticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hconv : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k)) (cube4 (twoLoopTorusSide M₁ K (ν k))))
          n F_s.1)
        atTop (𝓝 (S n F_s)))
    (hEuc : EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8)
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L (fun k ↦ twoLoopTorusSide M₁ K (ν k))
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K (ν k))))
      (fun k ↦ twoLoopSpacing ℓ_conf M₁ (ν k))
      (fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν k))
      (fun k ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
        (twoLoopBetaSchedule G L β_cross δβ (ν k))
        (cube4 (twoLoopTorusSide M₁ K (ν k))))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (hcf : Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ
      (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hc1 : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80 := by
    rw [hplaq]
    exact hcold
  have hred := reduced_of_clusterFree_of_nonneg L
    F_sc hℓ F_faith β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal
    (fun m ↦ (hβ_pos m).le) hK_top hKm hcold_sc hcf
  have hmgf := layer3B_bundle_of_identityCover_reduced L F_sc hplaq hcR hℓ F_faith β_cross δβ
    (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal _
    (fun m ↦ by rw [hc1, one_mul, add_zero]) hred
  obtain ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf_mc, r_UV_mc, L_weib, p_uv, c_amp, c_weib,
    B_raw, ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign, Δ_full, δ_mesh, K_mesh,
    S_seq_full, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf_mc, hr_uv_mc,
    hc_weib, hB_nn, hB_sub,
    hψ_cont, hψ_shift, hψ_bdd, hψ_loc, hweib_joint, hδ_Z,
    hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    hΔ_full_pos, hΔ_full_le, hδ_mesh, hS_seq_diff, hgapE_full,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ := hmgf
  exact clayCompleteCorrelator_of_subExpMGF_cover_uv_ward_and_ope
    (iFinKerG := (monoidHom_id_ker_finite G).fintype) F_sc (MonoidHom.id G) L F_faith hℓ hβ_pos
    hβ_top K hK_top hν hC₀ S hlaws hconv ho4 hEuc hgap hUrs hc_AF hLat_af hΛ_pos mdl₂ hmdl₂_cont
    hmdl₂_eq hLat_af2
   base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm hMix_symm (twoLoopBetaSchedule G L β_cross δβ)
    r_max_sc hr_sc_zero hγ_lf hM_mgf_mc hr_uv_mc L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub
    ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc hweib_joint hδ_Z L_box q_ord C_mon φ_tamed hbridge1_loc
    hbridge2 θ_sign hθ_tag hθ_dichot hdiff_refl hrefl_sc_asymp hΔ_full_pos hΔ_full_le hδ_mesh K_mesh
    S_seq_full hS_seq_diff hgapE_full SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim
    hBasis_scalar secPseudo idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress
    hBasis_stress secCurv equivCurv hBasis_curv toBasis hToBasis_basis hToBasis_theta
    hToBasis_lat_eq D_so4 hD_one hD_mul hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta
    M_cso4 hM_holo_rot01 hM_scalar hM_pseudo hM_stress hM_curv hM_embedSO4 hrot_sc_mc hward_G hR_0mp
    ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos hrefl_0mp hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos
    hrefl_st q_norm hSpec_witnesses r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower
    ampBound hWilsonC_power_log_bound C_ope hsite_ope_sc

/-- **`ICL4`.** `ICL3` with the clover and even-jet kernel bundle: `ICL2`, then `ICL3`. -/
theorem clayCompleteCorrelator_of_identityCover_cloverAndEvenJet_at_latticeLimit
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hconv : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k)) (cube4 (twoLoopTorusSide M₁ K (ν k))))
          n F_s.1)
        atTop (𝓝 (S n F_s)))
    (hEuc : EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8)
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L (fun k ↦ twoLoopTorusSide M₁ K (ν k))
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K (ν k))))
      (fun k ↦ twoLoopSpacing ℓ_conf M₁ (ν k))
      (fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν k))
      (fun k ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
        (twoLoopBetaSchedule G L β_cross δβ (ν k))
        (cube4 (twoLoopTorusSide M₁ K (ν k))))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (hce : Layer3BIdentityCoverCloverAndEvenJetKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ
      (twoLoopBetaSchedule G L β_cross δβ) K ν hC₀ S hlaws ho4 hreal) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
 clayCompleteCorrelator_of_identityCover_clusterFree_at_latticeLimit L F_sc hplaq hcR F_faith hℓ
    hβ_pos hβ_top K hK_top hKm hcold hν hC₀ S hlaws ho4 hreal hconv hEuc hgap hUrs hc_AF hLat_af
    hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2
    (clusterFree_of_cloverAndEvenJet F_sc L
      F_faith hℓ M₁ β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K hK_top ν hC₀ S hlaws ho4 hreal
      hce)

end Limit

end Aperanton.IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D
