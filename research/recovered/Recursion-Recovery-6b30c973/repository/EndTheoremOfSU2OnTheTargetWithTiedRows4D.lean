/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D
import Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D
import Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D

/-! # THE END THEOREM OF SU(2) ON THE TARGET WITH TIED ROWS

The target with tied rows (`ClayYangMillsForGroupWithTiedRows4D`) asks of a system of the target of
root 391 that the rows of its words and of its loop monomials keep their own terms. The end theorem
of SU(2) at root 2908 gives a system of the target of root 391; here the same hypotheses give a
system with tied rows.

1. THE TRANSFER (`rowsTied_of_rowsOfTheTower`): a system whose lists are the lists of a tower along
   a sequence of levels has tied rows if the rows of the tower keep their own terms.
2. THE TOWER IN SIGHT (`reducedTowerBoundsOfTower_of_statements_at_ranks`,
   `reducedTowerBoundsOfTower_of_furtherMixing`): the reductions of roots 2769 and 2908 with their
   tower in the conclusion.
3. THE END THEOREM (`su2_tiedRows_of_cold_schedule_with_furtherMixing`): from the hypotheses of root
   2908 and the conditions `KeepsOwnTerms` on the free lists and the factors alone,
   `GroundedYangMills4D`, the target with tied rows and the faithful target with tied rows of SU(2).
4. THE SAME AT THE ROWS OF THE CENTRED WORDS (`su2_tiedRows_of_cold_schedule_with_centredRows`): at
   the lists `centredRows`, with which the row of a word reads the product of the deviations of its
   plaquettes from any bounded numbers, the conditions on the lists hold, and a lower bound of the
   factors of the loop monomials is what is asked beside the hypotheses of root 2908.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D

noncomputable section

section Transfer

open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D
open Aperanton.RowsTiedToTheirOwnTerms4D

/-! ## Section 1. The rows of the tower are the rows of the system -/

/-- The clause passes from the lists of a tower to the lists of a system that are lists of the tower
along a sequence of levels, on the same tori. -/
theorem rowsKeepOwnTerm_along {ι : Type*} {G : Type*}
    (F : ∀ N : Fin 4 → ℕ, ι → Site4D N × (Link4D N → G) → ℝ) {N N' : ℕ → ℕ}
    {mix mix' : ι → ℕ → List (ℝ × ι)} (ν : ℕ → ℕ) (hN : ∀ k : ℕ, N k = N' (ν k))
    (hmix : ∀ (p : ι) (k : ℕ), mix p k = mix' p (ν k))
    (h : RowsKeepOwnTerm (fun m ↦ F (cube4 (N' m))) mix') :
    RowsKeepOwnTerm (fun m ↦ F (cube4 (N m))) mix := by
  obtain rfl : N = fun k ↦ N' (ν k) := funext hN
  obtain rfl : mix = fun p k ↦ mix' p (ν k) := funext fun p ↦ funext (hmix p)
  exact h.comp ν

/-- **A SYSTEM WITH THE ROWS OF A TOWER THAT KEEP THEIR OWN TERMS HAS TIED ROWS.** -/
theorem rowsTied_of_rowsOfTheTower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G} {Q : ClayCompleteYangMills4D G L}
    {T : CurvatureRenormTower4D} {N ν : ℕ → ℕ} (h : RowsOfTheTower Q T N ν)
    (hw : RowsKeepOwnTerm (fun m ↦ wordFn L.carrier.wilsonPlaq (cube4 (N m))) T.polyMix)
    (hl : RowsKeepOwnTerm (fun m ↦ loopFn L.carrier.rep (cube4 (N m))) T.loopPolyMix) :
    RowsTied Q.jw1_local_poly where
  words := rowsKeepOwnTerm_along (fun N ↦ wordFn L.carrier.wilsonPlaq N) ν h.side h.words hw
  loops := rowsKeepOwnTerm_along (fun N ↦ loopFn L.carrier.rep N) ν h.side h.loops hl

end Transfer

section Statements

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ShortDistanceVarianceFloor4D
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
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.ScalarLoopRows4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D (ReducedTowerBoundsOfTower)

/-! ## Section 2. The bounds along the schedule at a tower in sight -/

/-- **THE BOUNDS ALONG THE SCHEDULE AT ONE TOWER IN SIGHT, AT SECTORS OF ANY RANKS.** The theorem
`reducedTowerBounds_of_statements_at_ranks` of root 2769 with its tower in the conclusion: the
centred tower over the base tower `b`, whose lists are the lists of `b`. The proof is the proof
there. -/
theorem reducedTowerBoundsOfTower_of_statements_at_ranks
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv)
    (hrefl : ReflectionAsymptoticsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hrot : RotationConjunctAtRanksHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
      higherRank higherEquiv)
    (hward : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K b)
    (hf0 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedTag4D .pseudoscalar0mp)))
    (hf1 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedTag4D (.stress2pp 0 1))))
    (hf2 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
            (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U))
    {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (hlim : EveryLimitConjunctsAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K b
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K b p_uv) :
    ReducedTowerBoundsOfTower L F_sc ℓ_conf M₁ β_cross δβ β_sc K F_faith
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) := by
  intro C₀ hC₀ S hlaws ho4 hreal ν₀
    _ _ _ _ _ hmatch_β _ hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hrat1 : killingCouplingRatio F_sc L = 1 := by
    unfold killingCouplingRatio
    rw [hcR]
    exact div_self (killingRatio_pos L).ne'
  have hβ_eq : β_sc = twoLoopBetaSchedule G L β_cross δβ := by
    funext m
    have hm := hmatch_β m
    rw [hrat1, one_mul, add_zero] at hm
    exact hm.symm
  subst hβ_eq
  have hc_AF : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := by
    unfold cAFCube
    have hkL : 0 < killingRatio L := killingRatio_pos L
    have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
    have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
    positivity
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, h6, h7, h8, h9, h13⟩ := hb
  have h43 := hlim hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h44, h45, h46⟩ := hexp hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨R_0mp, t_0mp, v_0mp, f_0mp, h40⟩ := hf0
  obtain ⟨R_st, t_st, v_st, f_st, h41⟩ := hf1
  obtain ⟨R_w, t_w, v_w, f_w, h42⟩ := hf2
  obtain ⟨h1, h2, h3, h4, h5, h10, h11, h12⟩ :=
    freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b hZ_tr hpoly p_uv
  obtain ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv higherRank higherEquiv
  refine ⟨z_tr, γ_lf, M_mgf, r_UV,
    L_weib, p_uv, c_p_uv, c_weib,
    freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv,
    kroneckerThetaSign higherEquiv.toEmbedding,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank,
    kroneckerBasisEmbed higherEquiv.toEmbedding,
    .scalar, idxZero1, .pseudo, idxZero1, .stress, equivStress16, .curv, equivCurv256,
    kroneckerBijectiveToBasis higherEquiv,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hpl, h14, h15, hrefl,
    h17, h18, h19, h20, h21, h22, h23, h24,
    fun m α x U ↦ h25 L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j))) _ m α x U,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    hrot, hward, h40, h41, h42, h43, h44, h45, ?_⟩
  intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt j1 j2 j3 j4 j5 j6 j7
  obtain ⟨ε_ope, hε0, hev⟩ :=
    h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt j1 j2 j3 j4 j5 j6 j7
  refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
  have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a' b') z) =
      (if a' = .scalar0pp ∧ b' = .scalar0pp then
        (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
      else offScalarIdentityC a' b' z) := by
    by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
  rw [hcid]
  exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7

end Statements

section Reduction

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (riemSymCurvZ riemSymCurvMix)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.MultiChannelLatticeUVAndCover4D (cellRefl0SymPartner)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.SubExpMGFFourLayerMasterWeld4D (mcJointWeibull_shell_and_e0prime_of_annulus_mgf)
open Aperanton.OffDiagSchwingerCompactness4D (offDiagShell4D)
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D
  (hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth)
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ShortDistanceVarianceFloor4D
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
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.CurvatureRowsWithFurtherMixing4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D (ReducedTowerBoundsOfTower)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
  {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

/-- **THE BOUNDS ALONG THE SCHEDULE ON THE TOWER OF SCALAR LOOP ROWS IN SIGHT**, with free further
mixing of its curvature rows. The theorem `reducedTowerBounds_of_furtherMixing` of root 2908 with
its tower in the conclusion. The proof is the proof there. -/
theorem reducedTowerBoundsOfTower_of_furtherMixing [SimplyConnectedSpace G]
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {z_tr₀ : ℝ} (hz_ne : z_tr₀ ≠ 0) (β_sc : ℕ → ℝ) (hK_top : Tendsto K atTop atTop)
    (β_G z_diag z_off z_tr : ℕ → ℝ) (R : RowData) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |β_G m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M₁) d_F)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw F_faith.rep (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (p_uv : FullChannelIdx4D → ℕ) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (T : CurvatureRenormTower4D)
    (hT : T = withFurtherMixing
      (fourKindRowsOn (scalarRowsTower (twoLoopSpacing ℓ_conf M₁) β_G z_diag z_off z_tr R
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos hzo_pos)
        hℓ M₁ ζs ζp ζT ζW hW) X)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv)
    (hcurv : ReflectionAtCurvatureChannelsHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hrot : RotationConjunctAtRanksHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
      higherRank higherEquiv)
    (hward : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K T)
    (hf0 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D .pseudoscalar0mp)))
    (hf1 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
        (embedTag4D (.stress2pp 0 1))))
    (hf2 : ReflectedPairFloorHyp L F_sc ℓ_conf M₁ β_cross δβ K
      (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L F_sc F_faith ℓ_conf M₁ β_cross δβ K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U))
    (hlim : EveryLimitConjunctsAtSignsHyp L F_faith ℓ_conf M₁ β_cross δβ K T
      (kroneckerThetaSign higherEquiv.toEmbedding))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K T p_uv) :
    ReducedTowerBoundsOfTower L F_sc ℓ_conf M₁ β_cross δβ β_sc K F_faith
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  have hA1 : ∀ m : ℕ, 1 ≤ twoLoopSpacing ℓ_conf M₁ 0 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ :=
    fun m ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (ha m), one_mul]
      exact twoLoopSpacing_le_first hℓ M₁ m
  obtain ⟨hp0, -, -, hword⟩ := tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L
    F_faith hℓ M₁ K β_G z_diag z_off z_tr R.polySub hβ_pos hzd_pos hzo_pos hZ_tr hβ_poly
    hzd_poly hzo_poly hR.polySub_le
  have hpT := polyBounded_scalarRows (β_G := β_G) (z_diag := z_diag) (z_off := z_off)
    (z_tr := z_tr) (ha_pos := ha) (hβ_pos := hβ_pos) (hzd_pos := hzd_pos) (hzo_pos := hzo_pos)
    hp0 hR (ha 0).le hA1
  have hZT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) := by
    rw [hT]
    exact hZ_tr
  have hP : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) T := by
    rw [hT]
    exact polyBounded_withFurtherMixing ha (twoLoopSpacing_le_first hℓ M₁)
      (polyBounded_fourKindRowsOn hℓ M₁ hpT ζs ζp ζT ζW hW hgrow) hX
  have hrows : RowsReflectionLaw L.carrier F_faith.rep M₁ K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    rw [hT]
    intro s
    rcases s with w | p | p
    · refine ⟨0, Eventually.of_forall fun m x U ↦ ?_⟩
      have h1 : kroneckerThetaSign higherEquiv.toEmbedding (Sum.inr (Sum.inl w)) = 1 := hsw w
      rw [h1, one_mul, idxSite_zero', add_zero]
      exact hword w m x U
    · refine ⟨0, Eventually.of_forall fun m x U ↦ ?_⟩
      have h1 : kroneckerThetaSign higherEquiv.toEmbedding (Sum.inr (Sum.inr (Sum.inl p))) = 1 :=
        hsl p
      rw [h1, one_mul, idxSite_zero', add_zero]
      exact closedLoopPolyCombo_scalar_cellRefl0 L.carrier.rep R.loopSub p m x U
    · obtain ⟨v, hv⟩ := haux p
      exact ⟨v, Eventually.of_forall fun m x U ↦ hv m _ x U⟩
  obtain ⟨hθt, hθ, -⟩ := kroneckerSectorPackage_laws higherRank higherEquiv.toEmbedding
  intro C₀ hC₀
  exact reducedTowerBoundsOfTower_of_statements_at_ranks L F_sc hcR hℓ hz_ne M₁ β_cross δβ β_sc K
    F_faith T p_uv higherRank higherEquiv hZT hP hb
    (reflectionAsymptotics_of_curvature_channels L F_faith hℓ M₁ β_cross δβ K F_sc hplaq hK_top T
      hZT hP p_uv hθt hθ hrows hb hcurv)
    hrot hward hf0 hf1 hf2 hpl hlim hexp hC₀

end Reduction

section EndTheorem

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (riemSymCurvZ riemSymCurvMix)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.MultiChannelLatticeUVAndCover4D (cellRefl0SymPartner)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.SubExpMGFFourLayerMasterWeld4D (mcJointWeibull_shell_and_e0prime_of_annulus_mgf)
open Aperanton.OffDiagSchwingerCompactness4D (offDiagShell4D)
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D
  (hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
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
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (figEightHead emCovDerivHead canonicalReflWiredPUV)

open Aperanton.TunedTowerWithLoopSubtractions4D (su2LoopSubTower su2LoopSubTower_classLaws)

open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.FamiliesOfRows4D
open Aperanton.QuotientCoverAndUVEquiv4D
  (continuous_displacedPlaqCombo continuous_closedLoopPolyCombo)
open Aperanton.IndependentScalarStates4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)
open Aperanton.CurvatureRowsWithFurtherMixing4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D (complete_with_rows_of_cold_schedule)
open Aperanton.RowsTiedToTheirOwnTerms4D
  (RowsTied FaithfulRowsTied ClayYangMillsForGroupWithTiedRows4D faithfulRowsTied_of_rowsTied)
open Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D
  (KeepsOwnTerms tower_words_kept tower_loops_kept centredRows centredRows_polyBounded
    keepsOwnTerms_centredRows)

/-! ## Section 3. The end theorem of SU(2) on the target with tied rows -/

/-- **THE END THEOREM OF SU(2) ON THE TARGET WITH TIED ROWS.** The hypotheses are those of
`su2_complete_of_cold_schedule_with_furtherMixing` (root 2908) and the conditions `KeepsOwnTerms` on
the free lists and the factors of the rows; these hold for subtractions of either sign with other
numbers of plaquettes (`keepsOwnTerms_of_subtractions`), the rows of the centred words among them
(`keepsOwnTerms_centredRows`).
THERE ARE COEFFICIENTS `cw`, `cl`, EACH ZERO OR ONE AT EVERY RUNG, such that on the tower `T` whose
lists hold the steps of the powers of the lattice Laplacian at these coefficients, the joint excess
variance of the raw fields of `T`, the reflection asymptotics at the tuples with a curvature
channel, the rotation conjunct, the Ward conjunct, the charge relation and the conjuncts of the
expansion give `GroundedYangMills4D` of SU(2), a system of the target of SU(2) whose rows of words
and of loop monomials are tied to their own terms, and a system over the faithful carrier whose
rows are tied as well, the rows of the loop monomials of the faithful carrier among them. -/
theorem su2_tiedRows_of_cold_schedule_with_furtherMixing
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (R : RowData)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
      su2IsCompactConnectedSimpleLieGroup.repDim)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hRk : KeepsOwnTerms R ℓ_conf M K)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
      (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T : CurvatureRenormTower4D,
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) p_uv c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv)
          r_UV γ_lf C_v D →
        ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
          (kroneckerThetaSign higherEquiv.toEmbedding) →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign (higherEquiv).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        ClayYangMillsForGroupWithTiedRows4D SU2Group L₂ ∧
        ∃ QF : ClayCompleteFaithfulYangMills4D SU2Group F₂, FaithfulRowsTied QF := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have h2A₀ : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
      L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
      (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp h2A₀
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  obtain ⟨cw, cl, hcw, hcl, hst⟩ :=
    su2_states_of_furtherMixing hℓ hcs K h2A' z_diag z_off z_tr R hzd_pos hzo_pos
  refine ⟨cw, cl, hcw, hcl, ?_⟩
  intro T hT c_weib hcweib r_UV γ_lf C_v D hr hγ hCv hD hjoint hcurv hrot hward hcharge hexp
  obtain ⟨hwords, hloops, hfam⟩ := hst T ζs ζp ζT ζW hW X hT p_uv
  have hlim : EveryLimitConjunctsAtSignsHyp L₂ F₂ ℓ_conf M b e K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    intro C₀ hC₀
    exact everyLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding) hwords hloops hfam hcharge hC₀
  obtain ⟨B0, B1, k0, k1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base_offDiag L₂ F₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M b e ζs ζp ζT ζW z_off K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hz_lo hzo_lo (fun _ ↦ rfl) (fun _ ↦ rfl)
    p_uv hp0 hp1 (by norm_num) (by norm_num) c0 c1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨Bw, kw, hkw, hfw⟩ := su2_curvDiff_floor_at_carrier_of_carry L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e)
    ζW hW (by norm_num) c2
  obtain ⟨hqw, hflw⟩ := fourKindTower_curvDiff_floor_at_exponents F₂ L₂ F₂ rfl hℓ hkw M b e
    (twoLoopBetaSchedule SU2Group L₂ b e) K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    ζs ζp ζT ζW hW (kroneckerThetaSign nonTagBijectiveEmbed)
    kroneckerThetaSign_nonTag_curvQuad_0123 Bw hfw p_uv
  have hg0 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D .pseudoscalar0mp)) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      not_isCurvatureChannel_pseudoscalar m
    rw [hT, h3]
    exact ⟨B0.R, B0.t₀, _, B0.f, B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  have hg1 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.stress2pp 0 1))) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      (not_isCurvatureChannel_stress 0 1) m
    rw [hT, h3]
    exact ⟨B1.R, B1.t₀, _, B1.f, B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  have hg2 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U) := by
    have h3 := fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 1) (k := 2) (l := 3) (by unfold FourDifferent; decide) m
    have h4 := fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 2) (k := 3) (l := 1) (by unfold FourDifferent; decide) m
    rw [hT]
    simp only [h3, h4]
    exact ⟨Bw.R, Bw.t₀, _, Bw.f, Bw.hR, Bw.ht₀, hqw, Bw.hf_bdd, Bw.hf_pos, hflw⟩
  obtain ⟨hG, Q, ν, -, hrows, -⟩ := complete_with_rows_of_cold_schedule L₂
    su2_carrier_faithful hℓ hcs K hK h2A₀ F₂
    (reducedTowerBoundsOfTower_of_furtherMixing L₂ F₂ hℓ M b e K F₂ rfl rfl hz_ne _ hKtop
      (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hzo_pos hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly
      (polyBounded_withLap hℓ M hR hlow hcw hcl) ζs ζp ζT ζW hW hgrow X hX higherRank higherEquiv
      hsw hsl haux p_uv hpl T hT
      (annulusBound_of_jointExcessVariance L₂ F₂ F₂ hℓ M b e hKtop T p_uv
        hcweib hr hγ hCv hD hjoint)
      hcurv hrot hward hg0 hg1 hg2 hlim hexp)
  have hQ : RowsTied Q.jw1_local_poly := by
    refine rowsTied_of_rowsOfTheTower hrows ?_ ?_
    · rw [hT]
      exact tower_words_kept hℓ hRk hcw
    · rw [hT]
      exact tower_loops_kept hℓ hRk hcl
  exact ⟨hG, ⟨Q, hQ⟩, clayComplete_to_faithful L₂ su2_carrier_faithful Q,
    faithfulRowsTied_of_rowsTied L₂ su2_carrier_faithful Q hQ⟩

/-- **THE END THEOREM OF SU(2) ON THE TARGET WITH TIED ROWS AT THE ROWS OF THE CENTRED WORDS.** The
lists of the words and of their loop monomials are those of the products of the deviations of the
plaquettes from numbers `mu m it` with one bound, their mean values for instance
(`centredRows`), and no condition on a list is left. Beside the hypotheses of root 2908, read at
these lists, the theorem asks that the factor of a loop monomial is at least a constant times the
power of the spacing that the steps of the Laplacian in its row need. -/
theorem su2_tiedRows_of_cold_schedule_with_centredRows
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (R : RowData)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
      su2IsCompactConnectedSimpleLieGroup.repDim)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ} (hB : 1 ≤ B) (hmu : ∀ m it, |mu m it| ≤ B)
    (hf : ∀ p : ClosedLoopPoly4D, ∃ C : ℝ, ∀ m : ℕ, twoLoopSpacing ℓ_conf M m ^
      (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) ≤ C * R.loopFactor p m)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
      (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T : CurvatureRenormTower4D,
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          ((centredRows R mu).withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
        ∀ {r_UV γ_lf C_v D : ℝ}, 0 < r_UV → 0 < γ_lf → 0 ≤ C_v → 0 ≤ D →
        JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) p_uv c_weib
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv)
          r_UV γ_lf C_v D →
        ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
          (kroneckerThetaSign higherEquiv.toEmbedding) →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign (higherEquiv).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        ClayYangMillsForGroupWithTiedRows4D SU2Group L₂ ∧
        ∃ QF : ClayCompleteFaithfulYangMills4D SU2Group F₂, FaithfulRowsTied QF :=
  su2_tiedRows_of_cold_schedule_with_furtherMixing hℓ hz_ne hcs K hK h2A z_diag z_off z_tr hzd_pos
    hzo_pos hz_lo hzo_lo hZ_tr hzd_poly hzo_poly (centredRows R mu)
    (centredRows_polyBounded hR hB hmu) hlow (keepsOwnTerms_centredRows hB hmu K hf) higherRank
    higherEquiv hsw hsl haux ζs ζp ζT ζW hW hgrow X hX0 hX p_uv hp0 hp1 hpl h0 h1 h2

end EndTheorem

end

end Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D
