import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DProbe3

open Filter Set Topology MeasureTheory Finset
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
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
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
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

noncomputable section

-- Third positive text (written 2026-12-02). The first clause of `#13` of the module's bundle
-- bounds, at EVERY exterior configuration `W`, the conditional expectation over the ball of
-- `exp (Y)` on an event. The two statements below make its first consequence a kernel fact:
-- Markov's inequality exterior by exterior. They prove nothing about Wilson's measure beyond
-- that; they are the first step of the reading of the clause in the folder's entry.

/-- Markov's inequality for the conditional expectation over a ball, at one exterior
    configuration: if every configuration of `S` lies in `E` and has `y ≤ Y`, the conditional
    probability of `S` is at most `exp (-y)` times the conditional expectation of `exp (Y)`
    on `E`. No hypothesis on the measure. -/
theorem ballCondExpect_indicator_le_exp_neg_mul_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ)
    (S E : Set (Link4D (cube4 M) → G)) (hS : MeasurableSet S) (hE : MeasurableSet E)
    (Y : (Link4D (cube4 M) → G) → ℝ) (hY : Continuous Y) (y : ℝ)
    (hSE : ∀ U ∈ S, U ∈ E ∧ y ≤ Y U)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r 0 (S.indicator fun _ ↦ (1 : ℝ)) W ≤
      Real.exp (-y) * ballCondExpect G s β M r 0 (E.indicator fun U ↦ Real.exp (Y U)) W := by
  let μ_in := ballLinkHaar G M r 0
  have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
  have hZ_pos := ballCondPartition_pos G hs β M r 0 W
  have hp_cont : Continuous (fun u_in : Subtype (ballLinkPred M r 0) → G ↦
      patchBallLinks M r 0 u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M r 0 e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r 0))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hbw_cont : Continuous (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hp_cont
  obtain ⟨U_max, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hbw_cont.continuousOn
  obtain ⟨U_im, _, hIm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Real.continuous_exp.comp hY).continuousOn
  have hint_ev : Integrable (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
        S.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M r 0 u_in W)) μ_in := by
    refine Integrable.of_bound
      ((hbw_cont.measurable.mul
        ((measurable_const.indicator hS).comp hp_cont.measurable)).aestronglyMeasurable)
      (wilsonBoltzmann4D s β (patchBallLinks M r 0 U_max W))
      (Eventually.of_forall fun u_in ↦ ?_)
    let U_p := patchBallLinks M r 0 u_in W
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U_p := (Real.exp_pos _).le
    have hi_nn : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) U_p :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U_p
    have hi_le1 : S.indicator (fun _ ↦ (1 : ℝ)) U_p ≤ 1 := by
      by_cases hU : U_p ∈ S
      · simp [hU]
      · simp [hU]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
    exact (mul_le_mul_of_nonneg_left hi_le1 hw_nn).trans
      (by simpa using hBW (Set.mem_univ u_in))
  have hint_mgf : Integrable (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
        (Real.exp (-y) * E.indicator (fun U ↦ Real.exp (Y U))
          (patchBallLinks M r 0 u_in W))) μ_in := by
    refine Integrable.of_bound
      ((hbw_cont.measurable.mul (measurable_const.mul
        (((Real.continuous_exp.comp hY).measurable.indicator hE).comp
          hp_cont.measurable))).aestronglyMeasurable)
      (wilsonBoltzmann4D s β (patchBallLinks M r 0 U_max W) *
        (Real.exp (-y) * Real.exp (Y U_im)))
      (Eventually.of_forall fun u_in ↦ ?_)
    let U_p := patchBallLinks M r 0 u_in W
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U_p := (Real.exp_pos _).le
    have hi_nn : 0 ≤ Real.exp (-y) * E.indicator (fun U ↦ Real.exp (Y U)) U_p :=
      mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U_p)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
    have hw_le : wilsonBoltzmann4D s β U_p ≤
        wilsonBoltzmann4D s β (patchBallLinks M r 0 U_max W) := by
      simpa using hBW (Set.mem_univ u_in)
    have hind_le : E.indicator (fun U ↦ Real.exp (Y U)) U_p ≤ Real.exp (Y U_im) := by
      by_cases hU : U_p ∈ E
      · rw [Set.indicator_of_mem hU]; simpa using hIm (Set.mem_univ U_p)
      · rw [Set.indicator_of_notMem hU]; exact (Real.exp_pos _).le
    exact mul_le_mul hw_le (mul_le_mul_of_nonneg_left hind_le (Real.exp_pos _).le) hi_nn
      (Real.exp_pos _).le
  unfold ballCondExpect
  have hmono := MeasureTheory.integral_mono hint_ev hint_mgf fun u_in ↦ by
    let U_p := patchBallLinks M r 0 u_in W
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases hU : U_p ∈ S
    · have hmem := hSE U_p hU
      rw [Set.indicator_of_mem hU, Set.indicator_of_mem hmem.1, ← Real.exp_add]
      exact Real.one_le_exp (by linarith [hmem.2])
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg (Real.exp_pos _).le
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U_p)
  have hpull : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
        (Real.exp (-y) * E.indicator (fun U ↦ Real.exp (Y U))
          (patchBallLinks M r 0 u_in W)) ∂μ_in) /
        ballCondPartition G s β M r 0 W =
      Real.exp (-y) * ((∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
          E.indicator (fun U ↦ Real.exp (Y U)) (patchBallLinks M r 0 u_in W) ∂μ_in) /
        ballCondPartition G s β M r 0 W) := by
    have hfn : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
          (Real.exp (-y) * E.indicator (fun U ↦ Real.exp (Y U))
            (patchBallLinks M r 0 u_in W))) =
        fun u_in ↦ Real.exp (-y) * (wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
          E.indicator (fun U ↦ Real.exp (Y U)) (patchBallLinks M r 0 u_in W)) :=
      funext fun _ ↦ by ring
    rw [hfn, integral_const_mul, mul_div_assoc]
  exact (div_le_div_of_nonneg_right hmono hZ_pos.le).trans_eq hpull

/-- The first clause of `#13` at one level, at the kernel's SU(2), with the module's own
    variable `intrinsicCollarWeibullVar`: if the conditional expectation of `exp (Y)` on the
    event `E` is at most `max 1 M_mgf` at EVERY exterior configuration, then at every
    exterior configuration the part of `E` on which `y ≤ Y` has conditional probability at
    most `max 1 M_mgf * exp (-y)`. -/
theorem collar_event_above_a_level_is_small_at_every_exterior
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ) (hψ : Continuous (ψ 0))
    (c_col : ℝ) (p_uv L_w : ℕ) (M_mgf y : ℝ)
    (E : Set (Link4D (cube4 M) → SU2Group)) (hE : MeasurableSet E)
    (hmgf : ∀ W : Link4D (cube4 M) → SU2Group,
      ballCondExpect SU2Group s β M (2 * R + 1) 0
        (E.indicator fun U ↦ Real.exp
          (intrinsicCollarWeibullVar SU2Group s β M R ψ c_col p_uv L_w U)) W ≤
        max 1 M_mgf) :
    ∀ W : Link4D (cube4 M) → SU2Group,
      ballCondExpect SU2Group s β M (2 * R + 1) 0
        ((E ∩ {U | y ≤ intrinsicCollarWeibullVar SU2Group s β M R ψ c_col p_uv L_w U}).indicator
          fun _ ↦ (1 : ℝ)) W ≤
        max 1 M_mgf * Real.exp (-y) := fun W ↦ by
  have hY := (intrinsicCollarWeibullVar_laws SU2Group hs β M R ψ hψ c_col p_uv L_w).2.1
  have h := ballCondExpect_indicator_le_exp_neg_mul_mgf SU2Group hs β (2 * R + 1)
    (E ∩ {U | y ≤ intrinsicCollarWeibullVar SU2Group s β M R ψ c_col p_uv L_w U}) E
    (hE.inter (measurableSet_le measurable_const hY.measurable)) hE
    (intrinsicCollarWeibullVar SU2Group s β M R ψ c_col p_uv L_w) hY y
    (fun U hU ↦ ⟨hU.1, hU.2⟩) W
  have h2 := mul_le_mul_of_nonneg_left (hmgf W) (Real.exp_pos (-y)).le
  linarith [mul_comm (Real.exp (-y)) (max 1 M_mgf)]

#print axioms ballCondExpect_indicator_le_exp_neg_mul_mgf
#print axioms collar_event_above_a_level_is_small_at_every_exterior

end

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DProbe3
