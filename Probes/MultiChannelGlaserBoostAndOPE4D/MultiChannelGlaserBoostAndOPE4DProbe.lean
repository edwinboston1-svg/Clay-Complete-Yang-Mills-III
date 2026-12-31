/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D

/-!
# Known answers `K1`–`K6` for `Aperanton.MultiChannelGlaserBoostAndOPE4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 18.3:

1. `K1` (`k1_wick_reflection_phase_and_jet_intertwine`): concrete verification of
   `tagThetaSign4D`, `star_fullWickPhase4D_mul_theta_eq`, `jetSecDim`, `jetBasisEmbed`, and
   `tensorWickMat_embedSO4Real_intertwine` at rank `r = 2` on `mcRot01SO4 (Real.pi / 6)`.
2. `K2` (`k2_su2_gramSchmidt_normal_ordering_and_cellRefl0_exact`): concrete verification on
   `SU2Group`, `cube4 4` (`β = 2`) of `gramSchmidtNormalOrderedPlaq_orthog_and_mean_zero`,
   `reflSymObs_cellRefl0_exact` (`θ = -1`), and `ymExpect4D_latSymDivStress_torus_and_shiftInv`.
3. `K3` (`k3_su2_curvQuad_mean_symmetries_and_power_sequences`): concrete verification on
   `SU2Group`, `cube4 4` (`β = 2`) of `fieldMean_latticeCurvQuadRaw_symmetries` and
   `proper_and_nontrivial_power_sequences` (`k = 3`, engineering dimension `4 * 3 = 12`).
4. `K4` (`k4_truncation_and_diagonal_touch_foils_and_af_pins`): concrete refutations via
   `bounded_dim_truncation_refutes_dim_filtration_foil` (`D₀ = 3`) and
   `diagonal_touch_refutes_delta_lt_r`, together with re-exported `cAFCube` rational pins
   `cAFCube 2 4 3 = 9 / 7744` and `cAFCube 3 1 3 = 16 / 121` on `SU2Group` and `SONGroup 3`.
5. `K5` (`k5_glaser_tube_posdef_lorentz_locality_and_ward`): concrete verification of
   `mcSystemBoundaryDist_borchersPosDef`, `mcLorentzAlg_laws`,
   `exists_mcSystemGNS_isometry_to_OSHilbertC`, `mc_boundaryDist_locality`, and
   `wightman_stress_div_zero_of_euclid_ward`.
6. `K6` (`k6_su2_jw3_trio_and_jw4_ope_bridge`): concrete verification on `SU2Group` of all three
   `JW-3` results (`requardt_banach_steinhaus_canonical_obstruction`,
   `borchers_canonical_plateau_momentum_gen`, and `buildConservedStressTensorClause4D_reehSchlieder`
   evaluating `.hTimeCutoff_int_one` and `.hSpatialCutoff_plateau` at `x = 0`).

Controls `Forged1`–`Forged4` bend one hypothesis each (`Even (N_lat m)` on the `SU(2)` lattice
measure, `star (w α) * θ_sign α = w α`, `< 0` spacelike support, and `c_trace_anom ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGlaserBoostAndOPE4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D

/-- **K1:** Concrete Wick–reflection duality across `scalar0pp`, `pseudoscalar0mp`, `stress2pp 0 1`,
    and `curvQuad 0 1 0 2`, plus `JetSectorIdx` dimensions and
    `tensorWickMat_embedSO4Real_intertwine` at rank `r = 2` on `mcRot01SO4 (Real.pi / 6)`. -/
theorem k1_wick_reflection_phase_and_jet_intertwine (j i : Fin (4 ^ 2)) :
    let θ_full := fullThetaSign4D (fun _ ↦ 1)
    let w_full := fullWickPhase4D (canonicalWickPhaseInr θ_full)
    tagThetaSign4D .scalar0pp = 1 ∧
    tagThetaSign4D .pseudoscalar0mp = -1 ∧
    tagThetaSign4D (.stress2pp 0 1) = -1 ∧
    tagThetaSign4D (.curvQuad 0 1 0 2) = 1 ∧
    star (w_full (embedTag4D .pseudoscalar0mp)) * (-1 : ℂ) =
      w_full (embedTag4D .pseudoscalar0mp) ∧
    jetSecDim .curv = 256 ∧
    jetSecDim (.higher 0 3) = 64 ∧
    mcRot01SO4 (Real.pi / 6) = so4Rot01 (Real.pi / 6) ∧
    tensorWickMat 2 (embedSO4Real (mcRot01SO4 (Real.pi / 6))) j i *
        (if ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 2).symm j)) = -1
          then -Complex.I else (1 : ℂ)) =
      (if ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 2).symm i)) = -1
        then -Complex.I else (1 : ℂ)) *
        (tensorSO4MatGauged 2 (mcRot01SO4 (Real.pi / 6)) j i : ℂ) := by
  intro θ_full w_full
  have hθ_tag : ∀ t : CurvatureChannelTag4D, θ_full (embedTag4D t) = tagThetaSign4D t := by
    intro t; cases t <;> rfl
  have hθ_dichot : ∀ α : FullChannelIdx4D, θ_full α = 1 ∨ θ_full α = -1 := by
    rintro (t | _)
    · have hsq := tagThetaSign4D_sq_one t
      have htag : θ_full (Sum.inl t) = tagThetaSign4D t := hθ_tag t
      rw [htag]
      exact mul_self_eq_one_iff.mp hsq
    · exact Or.inl rfl
  have hps := (star_fullWickPhase4D_mul_theta_eq hθ_tag hθ_dichot (embedTag4D .pseudoscalar0mp)).1
  have hθ_ps : (θ_full (embedTag4D .pseudoscalar0mp) : ℂ) = -1 := by
    norm_num [θ_full, fullThetaSign4D, canonicalTagThetaSign4D, embedTag4D]
  rw [hθ_ps] at hps
  exact ⟨by norm_num [tagThetaSign4D],
    by norm_num [tagThetaSign4D],
    by norm_num [tagThetaSign4D],
    by norm_num [tagThetaSign4D],
    hps,
    rfl,
    by decide,
    mcRot01SO4_eq_so4Rot01 (Real.pi / 6),
    tensorWickMat_embedSO4Real_intertwine 2 (mcRot01SO4 (Real.pi / 6)) j i⟩

/-- **K2:** Concrete `SU(2)` Wilson lattice Gram–Schmidt normal ordering, `cellRefl0` reflection
    partner exactness (`θ = -1`), and finite-torus stress divergence expectation vanishing on
    `cube4 4`. -/
theorem k2_su2_gramSchmidt_normal_ordering_and_cellRefl0_exact
    (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU2Group) (ν : Fin 4) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    (∃ (mix : List (ℝ × DisplacedPlaqMonomial4D)) (c₀ : ℝ),
      ymExpect4D SU2Group C2.wilsonPlaq 2 (cube4 4)
        (fun V ↦ displacedPlaqCombo C2.wilsonPlaq (properPlaqPowerWord 2) mix x V - c₀) = 0 ∧
      ymExpect4D SU2Group C2.wilsonPlaq 2 (cube4 4)
        (fun V ↦ (displacedPlaqCombo C2.wilsonPlaq (properPlaqPowerWord 2) mix x V - c₀) *
          displacedPlaqMonomial C2.wilsonPlaq (properPlaqPowerWord 1) x V) = 0) ∧
    reflSymObs (-1) (plaqCubeCellField C2.wilsonPlaq) (cellRefl0 x) U =
      (-1 : ℝ) * reflSymObs (-1) (plaqCubeCellField C2.wilsonPlaq) x (reflLinkConfig0 U) ∧
    (∑ y : Site4D (cube4 4), latSymDivStress C2.wilsonPlaq ν y U) = 0 ∧
    ymExpect4D SU2Group C2.wilsonPlaq 2 (cube4 4)
      (fun V ↦ latSymDivStress C2.wilsonPlaq ν x V * 1) = 0 := by
  intro C2
  obtain ⟨mix, c₀, _, hmean, horth⟩ :=
    gramSchmidtNormalOrderedPlaq_orthog_and_mean_zero C2 2 4 (properPlaqPowerWord 2)
  have hsub : (properPlaqPowerWord 1).Sublist (properPlaqPowerWord 2) := by
    decide
  have hlt : (properPlaqPowerWord 1).length < (properPlaqPowerWord 2).length := by
    decide
  have hrefl := (reflSymObs_cellRefl0_exact (G := SU2Group) (N := cube4 4)
    (θ := -1) (by norm_num) (r := 1)
    (fun y V₁ V₂ hnear ↦ plaqCubeCellField_local C2.wilsonPlaq y V₁ V₂ hnear)
    (fun y ↦ continuous_plaqCubeCellField C2.continuous_wilsonPlaq y)).1 x U
  have hdiv := ymExpect4D_latSymDivStress_torus_and_shiftInv C2 2 4 ν x
    (O := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  exact ⟨⟨mix, c₀, hmean x, horth (properPlaqPowerWord 1) hsub hlt x⟩, hrefl, hdiv.1 U, hdiv.2⟩

/-- **K3:** Concrete `SU(2)` centered `curvQuadCenteredSub` symmetries and zero mean on `cube4 4`,
    plus dimension `4 * 3 = 12` of `properPlaqPowerWord 3` and `nontrivialLoopPowerPoly 3`. -/
theorem k3_su2_curvQuad_mean_symmetries_and_power_sequences :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    let C2 := L2.carrier
    let Z1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ _ ↦ 1
    curvQuadCenteredSub C2 2 4 Z1 1 0 2 3 = -curvQuadCenteredSub C2 2 4 Z1 0 1 2 3 ∧
    curvQuadCenteredSub C2 2 4 Z1 2 3 0 1 = curvQuadCenteredSub C2 2 4 Z1 0 1 2 3 ∧
    IsProperPlaqWord4D (properPlaqPowerWord 3) ∧
    IsNontrivialClosedLoopPoly4D C2.rep (nontrivialLoopPowerPoly 3) ∧
    fullChanDim4D (embedPoly4D (properPlaqPowerWord 3)) = 12 ∧
    fullChanDim4D (embedLoopPoly4D (nontrivialLoopPowerPoly 3)) = 12 := by
  intro L2 C2 Z1
  have hsym := fieldMean_latticeCurvQuadRaw_symmetries C2 2 4 Z1
    (fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) 0 1 2 3
  have hpow := proper_and_nontrivial_power_sequences L2 (k := 3) (by decide)
  exact ⟨hsym.1, hsym.2.2.1, hpow.1, hpow.2.1, hpow.2.2.1, hpow.2.2.2⟩

/-- **K4:** Concrete refutations of `bounded_dim_truncation_refutes_dim_filtration_foil` at `D₀ = 3`
    and `diagonal_touch_refutes_delta_lt_r`, plus `cAFCube` pins `9 / 7744` (`SU(2)`) and
    `16 / 121` (`SO(3)`). -/
theorem k4_truncation_and_diagonal_touch_foils_and_af_pins
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι_3 : (Fin 3 → ℂ) →ₗ[ℂ] (SchwartzMap Spacetime4 ℂ →L[ℂ] H))
    (ch_poly : DisplacedPlaqMonomial4D → (SchwartzMap Spacetime4 ℂ →L[ℂ] H))
    (hfac : ∀ w : DisplacedPlaqMonomial4D, ∃ c : Fin 3 → ℂ, ch_poly w = ι_3 c) :
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCube 3 1 3 = 16 / 121 ∧
    (¬ ∃ w : Fin 4 → DisplacedPlaqMonomial4D,
        LinearIndependent ℂ (fun i : Fin 4 ↦ ch_poly (w i))) ∧
    ¬ (∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → δ < r →
        ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |((m : ℝ) + 1) - twoPointRadialAF (9 / 7744) (euclidNorm4 (x 0 - x 1))| ≤ 1) := by
  have haf := cAFCube_and_twoPointRadialAF_laws
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    (N_g := 3) (by decide) (c_AF := 9 / 7744) (by norm_num)
  have htrunc := bounded_dim_truncation_refutes_dim_filtration_foil
    (H := H) 3 (V := Fin 3) (by simp) ι_3 ch_poly hfac
  have hdiag := diagonal_touch_refutes_delta_lt_r
    (twoPointRadialAF (9 / 7744)) (fun m _ ↦ (m : ℝ) + 1)
    (fun _ _ ↦ tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨haf.2.2.2.1, haf.2.2.2.2.1, htrunc, hdiag⟩

/-- **K5:** Concrete instantiation of `mcSystemBoundaryDist_borchersPosDef`, `mcLorentzAlg_laws`,
    `exists_mcSystemGNS_isometry_to_OSHilbertC`, `mc_boundaryDist_locality`, and
    `wightman_stress_div_zero_of_euclid_ward`. -/
theorem k5_glaser_tube_posdef_lorentz_locality_and_ward
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (αs₂ : Fin 2 → FullChannelIdx4D) (F₂ : SchwartzMap (SpacetimeN 2) ℂ)
    (hsp : ∀ x : SpacetimeN 2, F₂ x ≠ 0 → minkowskiSq4 (x 0 - x ⟨1, by decide⟩) < 0)
    (f₁ : SchwartzMap Spacetime4 ℂ) (ν : Fin 4) :
    let T_sys := mcSystemTubeKernel sys hTimeRefl
    let hHolo := mcSystemTubeKernel_differentiableOn sys hTimeRefl
    let hPoly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl
    let W_sys := boundaryDistOfTubeMixed T_sys hHolo hPoly
    let hpos := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    MCBorchersPosDef W_sys ∧
    mcLorentzAlg sys 1 = LinearMap.id ∧
    (∃ J_os : mcSeparableHilbert W_sys hpos →ₗᵢ[ℂ] OSHilbertC (mcOSData sys.hmc_os),
      J_os (mcGNSVacuum W_sys hpos) = osVacuumC (mcOSData sys.hmc_os)) ∧
    W_sys 2 (αs₂ ∘ Equiv.swap (0 : Fin 2) ⟨1, by decide⟩)
        (schwartzPermN 2 (Equiv.swap (0 : Fin 2) ⟨1, by decide⟩) F₂) =
      W_sys 2 αs₂ F₂ ∧
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
      W_sys (0 + (0 + 1))
        (Fin.append (fun k : Fin 0 ↦ Fin.elim0 (Fin.rev k))
          (Fin.cons (embedTag4D (.stress2pp μ ν)) Fin.elim0))
        (schwartzStarRevProd 0 1 vacTest0
          (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f₁) vacTest0))) = 0 := by
  intro T_sys hHolo hPoly W_sys hpos
  have hBridge := mcSystemTubeKernel_bridge sys hTimeRefl
  have hL := mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, _⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl (mcLorentzAlg sys) hL.1 hL.2.2.2.2.1
  have hloc := mc_boundaryDist_locality sys hHolo hPoly hBridge 2 αs₂ 0 (by decide) F₂ hsp
  have hward := wightman_stress_div_zero_of_euclid_ward
    (canonicalWickPhaseInr θ_sign) S_mix T_sys hHolo hPoly hBridge hEuclid_ward
    0 0 Fin.elim0 Fin.elim0 ν vacTest0 f₁ vacTest0
  exact ⟨hpos, hL.1, ⟨J_os, hJ_vac⟩, hloc, hward⟩

/-- **K6:** Concrete verification on `SU2Group` of all three `JW-3` results
    (`requardt_banach_steinhaus_canonical_obstruction`, `borchers_canonical_plateau_momentum_gen`,
    and `buildConservedStressTensorClause4D_reehSchlieder`). -/
theorem k6_su2_jw3_trio_and_jw4_ope_bridge
    (core : GroundedYangMills4DCore SU2Group su2IsCompactConnectedSimpleLieGroup)
    (jw1 : MultiChannelCurvatureFieldSystem4D SU2Group su2IsCompactConnectedSimpleLieGroup core)
    (cp10 : ForwardTubeHolomorphyClause4D SU2Group su2IsCompactConnectedSimpleLieGroup core jw1)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0)
    (hW_symm : ∀ (n : ℕ) (ξ : Fin n → jw1.ChannelIdx) (i₀ : Fin n) (a b : Fin 4),
      jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp a b))) =
        jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp b a))))
    (hW_div : ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      (ν : Fin 4) (F : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
      (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        jw1.wightman_mixed (r + (s + 1))
          (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
            (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
          (schwartzStarRevProd r (s + 1) F
            (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0)
    (hQuantum_trace_anomaly : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        ((1 : ℝ) : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f)
    (hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0)
    (hLocal_noether :
      ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν : Fin 4),
        let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)
          atTop (𝓝 ⟪φ_g, P_borchers jw1 ν ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)) :
    let clause := buildConservedStressTensorClause4D_reehSchlieder jw1 cp10
      hSchw1_zero hW_symm hW_div (c_trace_anom := 1) one_ne_zero
      hQuantum_trace_anomaly hStress00_nonzero hLocal_noether
    ((∃ ν : Fin 4, ¬ ∃ C : ℝ, ∀ R_idx : ℕ,
        ‖jw1.channelState (jw1.embedTag (.stress2pp 0 ν))
          (canonicalSpatialCutoffSeq R_idx)‖ ≤ C) →
      IsEmpty (StressWardContinuumInput4D su2IsCompactConnectedSimpleLieGroup core jw1)) ∧
    (∃ q_val : ℂ,
      Tendsto (fun R_idx : ℕ ↦
        stressMatrixElem jw1 jw1.Ω_full jw1.Ω_full 0 0 (canonicalSpatialCutoffSeq R_idx))
        atTop (𝓝 q_val)) ∧
    (∫ t : ℝ, clause.timeCutoff t) = 1 ∧
    clause.spatialCutoffSeq 0 0 = (clause.timeCutoff 0 : ℂ) := by
  intro clause
  have hreq := (requardt_banach_steinhaus_canonical_obstruction jw1).2
  have hkrs := (borchers_canonical_plateau_momentum_gen jw1 hSchw1_zero
    clause.hStress_conserved_state hQuantum_trace_anomaly).1
    (vacuum_mem_S_cpt jw1) (vacuum_mem_S_cpt jw1) 0
  have hplat := clause.hSpatialCutoff_plateau 0 0 (by simp)
  exact ⟨hreq, hkrs, clause.hTimeCutoff_int_one, hplat⟩

end Aperanton.MultiChannelGlaserBoostAndOPE4DProbe
