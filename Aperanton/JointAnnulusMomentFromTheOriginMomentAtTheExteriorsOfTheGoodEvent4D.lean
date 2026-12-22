/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
import Aperanton.NestedBallTowerForBoundedMeasurableWilsonInsertions4D
import Aperanton.RestrictedWilsonTowerAtEveryExterior4D

/-!
# The joint annulus moment from the origin moment at the exteriors of the good event

`idc_weibull_origin_and_joint_of_intrinsic_collar_mgf` of
`IdentityCoverFullLayer3BWeldAndWeibullGram4D` gives the joint moment clause of the annulus
means of `n` separated channels from one inequality at the origin: the conditional mean, given
the links outside the ball of radius `2 R + 1`, of the stretched exponential of the annulus
mean on a local event `G_loc`, at most `M_mgf` at EVERY exterior configuration.

Here the inequality is asked at fewer configurations.  Let `ρ R ≤ 2 R + 1` and let `T_loc` be
a set of configurations that contains `G_loc` and does not depend on the links of the ball of
radius `ρ R`.  If the conditional mean given the links outside the ball of radius `ρ R` is at
most `M_mgf` at the configurations of `T_loc`, the inequality of the library holds at every
exterior, and with it the joint clause (`joint_moment_of_origin_moment_at_good_exteriors`).

The reason is `ball_le_of_bound_at_the_exteriors_of_the_event`.  A function supported in an
event `A ⊆ T` has conditional mean `0` at every exterior of the smaller ball outside `T`,
because the indicator of `T` leaves the conditional mean of the smaller ball as a factor
(`ball_pull`).  So that conditional mean is at most `C` everywhere, and the conditional mean
of the larger ball is an average of it (`measurable_nested`).
-/

set_option autoImplicit false

namespace Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D

open Filter Set Topology MeasureTheory Matrix Finset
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
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.NormalizedSparseWilsonAnnulus4D
open Aperanton.NestedBallTowerForBoundedMeasurableWilsonInsertions4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

noncomputable section

section OneBox

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

/-- The conditional mean of a nonnegative function given the links outside a ball is
    nonnegative. -/
theorem ball_nonneg (hs : Continuous s) (β : ℝ) (r : ℕ) (z : Site4D (cube4 M))
    {f : Ω → ℝ} (hf : ∀ U, 0 ≤ f U) (U : Ω) :
    0 ≤ ballCondExpect G s β M r z f U := by
  unfold ballCondExpect
  exact div_nonneg
    (integral_nonneg fun u ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (hf _))
    (ballCondPartition_pos G hs β M r z U).le

/-- Let `A ⊆ T`, with `T` not depending on the links of the ball of radius `r`, and let
    `r ≤ R`.  If the conditional mean of `A.indicator E` given the links outside the ball of
    radius `r` is at most `C` at the configurations of `T`, then the conditional mean given the
    links outside the ball of radius `R` is at most `C` at every configuration. -/
theorem ball_le_of_bound_at_the_exteriors_of_the_event (hs : Continuous s) (β : ℝ)
    {r R : ℕ} (hr : r ≤ R) {A T : Set Ω} (hA : MeasurableSet A) (hAT : A ⊆ T)
    (hT : ∀ (U : Ω) (u : Subtype (ballLinkPred M r 0) → G),
      patchBallLinks M r 0 u U ∈ T ↔ U ∈ T)
    {E : Ω → ℝ} (hE : Continuous E) (hE0 : ∀ U, 0 ≤ E U) {C : ℝ} (hC : 0 ≤ C)
    (hgood : ∀ U ∈ T, ballCondExpect G s β M r 0 (A.indicator E) U ≤ C) (W : Ω) :
    ballCondExpect G s β M R 0 (A.indicator E) W ≤ C := by
  obtain ⟨B, hB⟩ :=
    (isCompact_univ (X := Ω)).exists_bound_of_continuousOn hE.continuousOn
  have hΦm : Measurable (A.indicator E) := hE.measurable.indicator hA
  have hΦb : ∀ U, |A.indicator E U| ≤ B := fun U ↦ by
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU, ← Real.norm_eq_abs]
      exact hB U (Set.mem_univ U)
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact (norm_nonneg _).trans (hB U (Set.mem_univ U))
  have hΦ0 : ∀ U, 0 ≤ A.indicator E U := fun U ↦ Set.indicator_nonneg (fun V _ ↦ hE0 V) U
  let h : Ω → ℝ := T.indicator fun _ ↦ (1 : ℝ)
  have hmul : (fun U ↦ A.indicator E U * h U) = A.indicator E := by
    funext U
    by_cases hU : U ∈ A
    · change A.indicator E U * T.indicator (fun _ ↦ (1 : ℝ)) U = _
      rw [Set.indicator_of_mem (hAT hU), mul_one]
    · rw [Set.indicator_of_notMem hU, zero_mul]
  have hext : ∀ (U : Ω) (u : Subtype (ballLinkPred M r 0) → G),
      h (patchBallLinks M r 0 u U) = h U := fun U u ↦ by
    change T.indicator (fun _ ↦ (1 : ℝ)) _ = T.indicator (fun _ ↦ (1 : ℝ)) _
    by_cases hU : U ∈ T
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hT U u).mpr hU)]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem fun hc ↦ hU ((hT U u).mp hc)]
  have hpull : ∀ U, ballCondExpect G s β M r 0 (A.indicator E) U =
      ballCondExpect G s β M r 0 (A.indicator E) U * h U := fun U ↦ by
    have hp := ball_pull s β r (A.indicator E) h hext U
    rw [hmul] at hp
    exact hp
  have hbound : ∀ U, |ballCondExpect G s β M r 0 (A.indicator E) U| ≤ C := fun U ↦ by
    by_cases hU : U ∈ T
    · rw [abs_of_nonneg (ball_nonneg hs β r 0 hΦ0 U)]
      exact hgood U hU
    · rw [hpull U]
      change |_ * T.indicator (fun _ ↦ (1 : ℝ)) U| ≤ C
      rw [Set.indicator_of_notMem hU, mul_zero, abs_zero]
      exact hC
  rw [← measurable_nested hs β hr hΦm hΦb W]
  exact (le_abs_self _).trans (ball_bound hs β R 0 hbound W)

end OneBox

local instance torusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- The joint moment clause of `idc_weibull_origin_and_joint_of_intrinsic_collar_mgf` with its
    origin inequality asked only at the configurations of `T_loc`, a set that contains the
    good event and does not depend on the links of the ball of radius `ρ R ≤ 2 R + 1`, and for
    the conditional mean given the links outside that ball. -/
theorem joint_moment_of_origin_moment_at_good_exteriors
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (hL_pos : ∀ α, 1 ≤ L_weib α)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ) (hc_pos : ∀ α, 0 < c_weib α)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hG_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R))
    (ρ : ℕ → ℕ) (hρ : ∀ R : ℕ, ρ R ≤ 2 * R + 1)
    (T_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hGT : ∀ α m R, G_loc α m R ⊆ T_loc α m R)
    (hT_ext : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)
      (u : Subtype (ballLinkPred (twoLoopTorusSide M₁ K m) (ρ R) 0) → G),
      patchBallLinks (twoLoopTorusSide M₁ K m) (ρ R) 0 u U ∈ T_loc α m R ↔ U ∈ T_loc α m R)
    (horigin_good :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
      ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          (∀ W ∈ T_loc α m R_m,
            ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (ρ R_m) 0
              ((G_loc α m R_m).indicator (fun U ↦
                Real.exp (((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                  |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|) ^
                  (1 / (L_weib α : ℝ))))) W ≤ M_mgf) ∧
          ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv
    let Y_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      fun α m R ↦ intrinsicAnnulusWeibullVar F_sc.wilsonPlaq (β_sc m)
        (twoLoopTorusSide M₁ K m) m R (p_uv α) (L_weib α) (c_weib α) (ψ_sc α m)
    (∀ α m R, Continuous (Y_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      Y_loc α m R U₁ = Y_loc α m R U₂) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
            (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 M_m)) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  refine idc_weibull_origin_and_joint_of_intrinsic_collar_mgf (γ_lf := γ_lf) (r_UV := r_UV)
    F_sc L F_faith hℓ hM_mgf M₁ β_cross δβ β_sc K base L_weib p_uv hL_pos c_weib C_lf_1 hc_pos
    G_loc hG_meas hG_loc ?_
  intro _ ψ_sc α δ hδ hδ_uv
  filter_upwards [horigin_good α hδ hδ_uv] with m hm
  refine ⟨fun W ↦ ?_, hm.2⟩
  have hs : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hraw := idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m
  have hL_nn : (0 : ℝ) ≤ 1 / (L_weib α : ℝ) := by positivity
  exact ball_le_of_bound_at_the_exteriors_of_the_event hs (β_sc m) (hρ _)
    (hG_meas α m _) (hGT α m _) (hT_ext α m _)
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_annulusCondCentred G hs (β_sc m) hraw.1 0).abs).rpow_const
        fun _ ↦ Or.inr hL_nn))
    (fun _ ↦ (Real.exp_pos _).le) (zero_le_one.trans hM_mgf) hm.1 W

end
end Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D
