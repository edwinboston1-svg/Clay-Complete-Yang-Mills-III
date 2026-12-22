/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D

/-!
# The joint annulus moment from conditional moments up to an explicit cutoff

`joint_moment_of_finite_conditional_orders` asks, at every exterior of the sparse event, one
natural `n` with two properties: half of the stretched annulus variable is at most `n`
everywhere, and the moments of the orders `2 ^ k ≤ n` of that variable are bounded.

The first property holds with an explicit `n`.  The centred annulus mean is at most twice the
supremum of the field at the origin (`abs_annulus_le`, from
`annulusCondCentred_abs_le_two_mul_supNorm`), so the stretched variable is at most twice
`orderCutoff` (`stretched_le_cutoff`).  With that cutoff the joint moment clause on the
diagonal tori takes the moment bounds alone (`joint_moment_of_conditional_orders_up_to_cutoff`).
-/

set_option autoImplicit false

namespace Aperanton.JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D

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
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D
open Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D

noncomputable section

/-- The cutoff of the orders: the ceiling of half a bound of the stretched annulus variable,
    where `b` bounds the field at the origin. -/
def orderCutoff (B c : ℝ) (p L R : ℕ) (b : ℝ) : ℕ :=
  ⌈1 / expRate B * (c⁻¹ * (R : ℝ) ^ p * (2 * b)) ^ (1 / (L : ℝ))⌉₊

/-- If `0 ≤ a ≤ 2 b`, the stretched variable built on `a` is at most twice the cutoff. -/
theorem stretched_le_cutoff {B c : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (p L R : ℕ) {b a : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ 2 * b) :
    2 / expRate B * (c⁻¹ * (R : ℝ) ^ p * a) ^ (1 / (L : ℝ)) ≤
      2 * (orderCutoff B c p L R b : ℝ) := by
  have hr : 0 < expRate B := rate_pos hB
  have hcR : 0 ≤ c⁻¹ * (R : ℝ) ^ p :=
    mul_nonneg (inv_nonneg.mpr hc.le) (pow_nonneg (Nat.cast_nonneg R) p)
  have hexp : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  have hmono : (c⁻¹ * (R : ℝ) ^ p * a) ^ (1 / (L : ℝ)) ≤
      (c⁻¹ * (R : ℝ) ^ p * (2 * b)) ^ (1 / (L : ℝ)) :=
    Real.rpow_le_rpow (mul_nonneg hcR ha0) (mul_le_mul_of_nonneg_left hab hcR) hexp
  have hceil : 1 / expRate B * (c⁻¹ * (R : ℝ) ^ p * (2 * b)) ^ (1 / (L : ℝ)) ≤
      (orderCutoff B c p L R b : ℝ) := Nat.le_ceil _
  calc 2 / expRate B * (c⁻¹ * (R : ℝ) ^ p * a) ^ (1 / (L : ℝ))
      ≤ 2 / expRate B * (c⁻¹ * (R : ℝ) ^ p * (2 * b)) ^ (1 / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono (div_nonneg zero_le_two hr.le)
    _ = 2 * (1 / expRate B * (c⁻¹ * (R : ℝ) ^ p * (2 * b)) ^ (1 / (L : ℝ))) := by ring
    _ ≤ 2 * (orderCutoff B c p L R b : ℝ) := mul_le_mul_of_nonneg_left hceil zero_le_two

/-- The centred annulus mean at the origin is at most twice the supremum of the field at the
    origin, at every radius. -/
theorem abs_annulus_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (R : ℕ)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ : Continuous (ψ 0))
    (U : Link4D (cube4 M) → G) :
    |annulusCondCentred G s β M R ψ 0 U| ≤ 2 * siteZeroSupNorm ψ := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0
    have hnn : 0 ≤ siteZeroSupNorm ψ :=
      (abs_nonneg _).trans ((siteZeroSupNorm_laws ψ hψ).2.1 U)
    have hz : annulusCondCentred G s β M 0 ψ 0 U = 0 := by
      simp [annulusCondCentred]
    rw [hz, abs_zero]
    exact mul_nonneg zero_le_two hnn
  · exact annulusCondCentred_abs_le_two_mul_supNorm hs β hpos ψ hψ U

local instance torusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- The joint moment clause on the diagonal tori, with the sparse event at the origin as the
    good event and the constant `1 + √2`, from the conditional moments of the orders
    `2 ^ k ≤ orderCutoff` of the stretched annulus variable on the sparse event, at every
    configuration of `T_loc`. -/
theorem joint_moment_of_conditional_orders_up_to_cutoff
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf r_UV : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (base : CurvatureRenormTower4D)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (hL_pos : ∀ α, 1 ≤ L_weib α)
    (c_weib : FullChannelIdx4D → ℝ) (hc_pos : ∀ α, 0 < c_weib α)
    {ε : ℝ} (hε : 0 < ε) (τ : ℕ → ℝ) (hτ : ∀ R : ℕ, γ_lf * R ≤ τ R)
    (hfloor : ∀ m : ℕ, SparseWilsonCubeCorrelators4D.slope F_sc * m ≤ β_sc m)
    (ρ : ℕ → ℕ) (hρ : ∀ R : ℕ, ρ R ≤ 2 * R + 1)
    (T_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)) → G))
    (hGT : ∀ α m R, sparseGood F_sc ε τ M₁ m R ⊆ T_loc α m R)
    (hT_ext : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)) → G)
      (u : Subtype (ballLinkPred (twoLoopTorusSide M₁ (fun n ↦ n) m) (ρ R) 0) → G),
      patchBallLinks (twoLoopTorusSide M₁ (fun n ↦ n) m) (ρ R) 0 u U ∈ T_loc α m R ↔
        U ∈ T_loc α m R)
    {B : ℝ} (hB : 1 ≤ B)
    (horders_cutoff :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ (fun n ↦ n) m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) (fun n ↦ n) m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv
      ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ (fun n ↦ n) m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          ∀ W ∈ T_loc α m R_m,
            Orders (ballLinkHaar G M_m (ρ R_m) 0)
              (ballDensity F_sc.wilsonPlaq (β_sc m) (ρ R_m) (sparseGood F_sc ε τ M₁ m R_m) W)
              (fun u ↦ 2 / expRate B * ((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0
                  (patchBallLinks M_m (ρ R_m) 0 u W)|) ^ (1 / (L_weib α : ℝ)))
              (orderCutoff B (c_weib α) (p_uv α) (L_weib α) R_m
                (siteZeroSupNorm (ψ_sc α m))) B) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ (fun n ↦ n) m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) (fun n ↦ n) m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv
    let Y_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
        (Link4D (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)) → G) → ℝ :=
      fun α m R ↦ intrinsicAnnulusWeibullVar F_sc.wilsonPlaq (β_sc m)
        (twoLoopTorusSide M₁ (fun n ↦ n) m) m R (p_uv α) (L_weib α) (c_weib α) (ψ_sc α m)
    (∀ α m R, Continuous (Y_loc α m R)) ∧
    (∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)) → G),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ (fun n ↦ n) m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      Y_loc α m R U₁ = Y_loc α m R U₂) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ (fun n ↦ n) m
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
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ (1 + Real.sqrt 2) ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) := by
  refine joint_moment_of_finite_conditional_orders (γ_lf := γ_lf) (r_UV := r_UV)
    F_sc L F_faith hℓ M₁ β_cross δβ β_sc base L_weib p_uv hL_pos c_weib hc_pos
    hε τ hτ hfloor ρ hρ T_loc hGT hT_ext hB ?_
  intro _ ψ_sc α δ hδ hδ_uv
  filter_upwards [horders_cutoff α hδ hδ_uv] with m hm
  dsimp only
  intro W hW
  have hs : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hraw := idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv α m
  exact ⟨_, fun U ↦ stretched_le_cutoff hB (hc_pos α) _ _ _ (abs_nonneg _)
    (abs_annulus_le hs (β_sc m) _ _ (hraw.1 0) U), hm W hW⟩

end
end Aperanton.JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D
