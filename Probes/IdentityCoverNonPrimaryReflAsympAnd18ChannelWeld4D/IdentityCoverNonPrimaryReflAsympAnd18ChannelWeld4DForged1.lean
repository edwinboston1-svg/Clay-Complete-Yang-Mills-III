/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

/-!
# Forged Control 1 for `Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D`

Tests that `hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell` (`ICNR3a`) rejects a bent
`IsReflWiredRenormPackage4D` in which the electric-magnetic `emCovDerivHead` scaling exponent
drops `+ 1` (`p_uv (embedLoopPoly4D (emCovDerivHead j k l)) = p_uv (.curvQuad 0 1 2 3)` instead of
`p_uv (.curvQuad 0 1 2 3) + 1`), alongside the compiled `SU(2)` countermodel proving
`icnrCurvQuadCovDerivRem = -8 ≠ 0`.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DForged1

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
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

noncomputable section

local instance icnrForged1TorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (k : ℕ) :
    NeZero (twoLoopTorusSide M₁ K k) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩

/-- Compiled countermodel: on `SUNGroup 2` (`cube4 2`), there exists an explicit gauge
    configuration `U_w` where `latticeCurvQuadRaw ... 0 1 2 3 0 U_w = 8 ≠ 0`, and if a spatial
    plaquette holonomy at `shiftSite4D 0 0` is trivial then `icnrCurvQuadCovDerivRem = -8 ≠ 0`. -/
theorem countermodel_em_covDerivRem_eq_neg_eight :
    ∃ U_s : Link4D (cube4 2) → SU2Group,
      icnrCurvQuadCovDerivRem su2FundRep 1 2 3 0 U_s = -8 := by
  let v : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  let dI : SU2Group :=
    ⟨⟨Matrix.diagonal v, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [v]⟩,
      by change (Matrix.diagonal v).det = 1
         rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [v]⟩
  let U_s : Link4D (cube4 2) → SU2Group := fun e ↦
    if e = (0, 0) ∨ e = (0, 2) then dI else 1
  refine ⟨U_s, ?_⟩
  have hsh_ne : ∀ μ : Fin 4, shiftSite4D (0 : Site4D (cube4 2)) μ ≠ 0 := by
    intro μ heq
    rw [shiftSite4D_eq_add_single] at heq
    have hc := congrFun heq μ
    simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, zero_add] at hc
    change (1 : ZMod 2) = 0 at hc
    exact one_ne_zero hc
  have hsh_2 : ∀ ν : Fin 4, ν ≠ 0 →
      shiftSite4D (shiftSite4D (0 : Site4D (cube4 2)) 0) ν ≠ 0 := by
    intro ν hν heq
    rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single] at heq
    have hc := congrFun heq 0
    simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hν.symm, add_zero, zero_add] at hc
    change (1 : ZMod 2) = 0 at hc
    exact one_ne_zero hc
  have hsp1 : orientedPlaqHolonomy4D U_s (shiftSite4D 0 0) 2 3 = 1 := by
    unfold orientedPlaqHolonomy4D
    have e1 : U_s (shiftSite4D 0 0, 2) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 0)
    have e2 : U_s (shiftSite4D (shiftSite4D 0 0) 2, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;>
        exact absurd (congrArg Prod.fst h) (hsh_2 2 (fun h0 ↦ by cases h0))
    have e3 : U_s (shiftSite4D (shiftSite4D 0 0) 3, 2) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;>
        exact absurd (congrArg Prod.fst h) (hsh_2 3 (fun h0 ↦ by cases h0))
    have e4 : U_s (shiftSite4D 0 0, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 0)
    rw [e1, e2, e3, e4]; group
  have hsp2 : orientedPlaqHolonomy4D U_s (shiftSite4D 0 0) 3 2 = 1 := by
    rw [orientedPlaqHolonomy4D_swap_inv, hsp1, inv_one]
  have hpt0 : icnrCurvQuadParTrans su2FundRep 1 2 3 0 U_s = 0 := by
    unfold icnrCurvQuadParTrans icnrParTransSpatialPlaq
    rw [hsp1, hsp2, mul_one, mul_inv_cancel, sub_self, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, neg_zero]
  have h01 : orientedPlaqHolonomy4D U_s 0 0 1 = dI := by
    unfold orientedPlaqHolonomy4D
    have a1 : U_s (0, 0) = dI := by dsimp only [U_s]; simp
    have a2 : U_s (shiftSite4D 0 0, 1) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 0)
    have a3 : U_s (shiftSite4D 0 1, 0) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 1)
    have a4 : U_s (0, 1) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> cases Prod.mk.inj h |>.2
    rw [a1, a2, a3, a4]; group
  have h23 : orientedPlaqHolonomy4D U_s 0 2 3 = dI := by
    unfold orientedPlaqHolonomy4D
    have a1 : U_s (0, 2) = dI := by dsimp only [U_s]; simp
    have a2 : U_s (shiftSite4D 0 2, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 2)
    have a3 : U_s (shiftSite4D 0 3, 2) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> exact absurd (congrArg Prod.fst h) (hsh_ne 3)
    have a4 : U_s (0, 3) = 1 := by
      dsimp only [U_s]; refine ite_eq_right_iff.mpr ?_
      rintro (h | h) <;> cases Prod.mk.inj h |>.2
    rw [a1, a2, a3, a4]; group
  have h10 : orientedPlaqHolonomy4D U_s 0 1 0 = dI⁻¹ := by
    rw [orientedPlaqHolonomy4D_swap_inv, h01]
  have h32 : orientedPlaqHolonomy4D U_s 0 3 2 = dI⁻¹ := by
    rw [orientedPlaqHolonomy4D_swap_inv, h23]
  have hraw8 : latticeCurvQuadRaw su2FundRep 0 1 2 3 0 U_s = 8 := by
    unfold latticeCurvQuadRaw
    rw [h01, h10, h23, h32, su2FundRep.ρ_inv]
    change -(((Matrix.diagonal v - (Matrix.diagonal v)ᴴ) *
        (Matrix.diagonal v - (Matrix.diagonal v)ᴴ)).trace).re = 8
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two]
    have hv0 : v 0 - star v 0 = 2 * Complex.I := by
      simp only [Pi.star_apply, v, Matrix.cons_val_zero, Complex.star_def, Complex.conj_I]
      ring
    have hv10 : v 1 = -Complex.I := rfl
    have hv1 : v 1 - star v 1 = -2 * Complex.I := by
      rw [Pi.star_apply, hv10, star_neg, Complex.star_def, Complex.conj_I]
      ring
    rw [hv0, hv1]
    have hsq : (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I) =
        (-8 : ℂ) := by
      calc (2 * Complex.I) * (2 * Complex.I) + (-2 * Complex.I) * (-2 * Complex.I)
          = 8 * Complex.I ^ 2 := by ring
        _ = -8 := by rw [Complex.I_sq]; ring
    rw [hsq]
    norm_num
  unfold icnrCurvQuadCovDerivRem
  rw [hpt0, hraw8]
  norm_num

/-- Deliberately forged invocation: drops `+ 1` from `hp_em` inside `IsReflWiredRenormPackage4D`
    (`hp_em_bent`). Must be rejected by the Lean kernel with `mvars=0`. -/
theorem forged1_em_loop_missing_plus_one_refused
    {ℓ_conf z_tr γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    (base_renorm : CurvatureRenormTower4D)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su3IsCompactConnectedSimpleLieGroup.repDim 3
      (twoLoopSpacing ℓ_conf M₁) base_renorm)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (hL_pos : ∀ α : FullChannelIdx4D, 1 ≤ L_weib α)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (hc_pos : ∀ α : FullChannelIdx4D, 0 < c_weib α)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hG_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R))
    (hintr_mgf : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group,
          ballCondExpect SU3Group
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator (fun U ↦
              Real.exp (((c_weib α)⁻¹ *
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ) ^ (p_uv α) *
                |annulusCondCentred SU3Group
                  (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField su3IsCompactConnectedSimpleLieGroup
                    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D
                      su3IsCompactConnectedSimpleLieGroup.carrier
                      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep
                      (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup
                        β_cross δβ)
                      base_renorm) p_uv α m) 0 U|) ^
                (1 / (L_weib α : ℝ))))) W ≤ M_mgf) ∧
        ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
            fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α *
            Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))
    (higherEmbed : (Σ h : PEmpty, Fin (4 ^ PEmpty.elim h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hp_curv_eq : ∀ a b c d' : Fin 4,
      p_uv (embedTag4D (.curvQuad a b c d')) = p_uv (embedTag4D (.curvQuad 0 1 2 3)))
    (hcurv_bare_bdd : ∃ B_curv : ℝ, 0 ≤ B_curv ∧ ∀ (a b c d' : Fin 4) (m : ℕ),
      twoLoopSpacing ℓ_conf M₁ m ^ p_uv (embedTag4D (.curvQuad 0 1 2 3)) *
        (|base_renorm.Z_curvQuad a b c d' m| +
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            |base_renorm.curvQuadMix a b c d' m i j k l|) ≤ B_curv)
    (hmix_parity : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l) →
        base_renorm.curvQuadMix i j k l m a b c d' = 0)
    (hfig8_mix : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
      ∀ m : ℕ, base_renorm.loopPolyMix (figEightHead a b c d') m = figEightMix a b c d')
    (hp_fig8 : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
      p_uv (embedLoopPoly4D (figEightHead a b c d')) = p_uv (embedTag4D (.curvQuad 0 1 2 3)))
    (hfig8_bare_lo : ∃ c_fig8 : ℝ, 0 < c_fig8 ∧
      ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 → ∀ m : ℕ,
        c_fig8 ≤ twoLoopSpacing ℓ_conf M₁ m ^
          p_uv (embedLoopPoly4D (figEightHead a b c d')) *
          base_renorm.Z_loopPoly (figEightHead a b c d') m)
    (hem_mix : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
      ∀ m : ℕ, base_renorm.loopPolyMix (emCovDerivHead j k l) m = emCovDerivMix j k l)
    (hp_em_bent : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
      p_uv (embedLoopPoly4D (emCovDerivHead j k l)) =
        p_uv (embedTag4D (.curvQuad 0 1 2 3)))
    (hem_bare_lo : ∃ c_em : ℝ, 0 < c_em ∧
      ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 → ∀ m : ℕ,
        c_em ≤ twoLoopSpacing ℓ_conf M₁ m ^
          p_uv (embedLoopPoly4D (emCovDerivHead j k l)) *
          base_renorm.Z_loopPoly (emCovDerivHead j k l) m)
    (hinr_shift_refl :
      ∃ v_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → Fin 4 →
        ℤ,
        ∀ s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D,
          ∀ᶠ m : ℕ in atTop,
            ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
              (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group),
              kroneckerThetaSign higherEmbed (Sum.inr s) *
                  icnrInrCombo su3IsCompactConnectedSimpleLieGroup.carrier
                    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep base_renorm s m
                    (cellRefl0 x) (reflLinkConfig0 U) =
                icnrInrCombo su3IsCompactConnectedSimpleLieGroup.carrier
                  (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep base_renorm s m
                  (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_inr s)) U)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
        (fun i ↦ cellRefl0SymPartner (kroneckerThetaSign higherEmbed (αs i))
          (centredShiftScale (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i))) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (idcRawField su3IsCompactConnectedSimpleLieGroup
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D
                su3IsCompactConnectedSimpleLieGroup.carrier
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep
                (twoLoopTorusSide M₁ K)
                (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup β_cross δβ)
                base_renorm) p_uv (αs i) m))) F_s.1 -
      latticeMixedSchwinger (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
        (fun i ↦ centredShiftScale (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
          (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i))) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (idcRawField su3IsCompactConnectedSimpleLieGroup
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ β_cross δβ K
            (riemLoopCenteredRenormTower4D
              su3IsCompactConnectedSimpleLieGroup.carrier
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep
              (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup β_cross δβ)
              base_renorm) p_uv (αs i) m)) F_s.1)
      atTop (𝓝 0) :=
  hrefl_sc_asymp_of_reflWiredPackage_and_weibull_shell
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) rfl hℓ hγ_lf hM_mgf hr_uv M₁ β_cross δβ
    β_sc K hK_top base_renorm hZ_tr_lim hpoly L_weib p_uv hL_pos c_weib C_lf_1 hc_pos
    G_loc hG_meas hG_loc hintr_mgf higherEmbed
    { hp_curv_eq := hp_curv_eq
      hcurv_bare_bdd := hcurv_bare_bdd
      hmix_parity := hmix_parity
      hfig8_mix := hfig8_mix
      hp_fig8 := hp_fig8
      hfig8_bare_lo := hfig8_bare_lo
      hem_mix := hem_mix
      hp_em := hp_em_bent
      hem_bare_lo := hem_bare_lo
      hinr_shift_refl := hinr_shift_refl }
    n αs F_s

end

end Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DForged1
