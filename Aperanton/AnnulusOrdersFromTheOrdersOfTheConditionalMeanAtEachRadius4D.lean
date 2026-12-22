/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D

/-!
# The orders of the annulus mean from the orders of the conditional mean at each radius

The centred annulus mean at the radius `R` is the average, over the `R` radii `R + j` with
`j < R`, of the conditional mean of the field given the links outside the ball of that radius,
minus the mean of the field.  A moment of an average is at most the average of the moments
(`orders_of_average`, by the power mean inequality), so the moment bounds asked of the annulus
mean follow from the same bounds asked of the conditional mean at each radius
(`annulus_orders_of_orders_at_each_radius`).

For a channel with the power `L = 1`, which is the case of the one-plaquette field, the joint
moment clause on the diagonal tori then takes the moments of the conditional means at the
radii of the annulus; the other channels keep the form of
`joint_moment_of_conditional_orders_up_to_cutoff` (`joint_moment_of_orders_at_each_radius`).
-/

set_option autoImplicit false

namespace Aperanton.AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D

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
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D
open Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D
open Aperanton.JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D

noncomputable section

/-- The moment bounds pass from the terms of an average to a variable below the average. -/
theorem orders_of_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}
    {n : ℕ} {B : ℝ} (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) {R : ℕ} (hR : 0 < R)
    {X : Ω → ℝ} {Xj : Fin R → Ω → ℝ} (hXm : ∀ j, Measurable (Xj j))
    (hx : ∀ j x, 0 ≤ Xj j x) (hb : ∀ j x, Xj j x ≤ 2 * n) (hX0 : ∀ x, 0 ≤ X x)
    (hle : ∀ x, X x ≤ ∑ j : Fin R, 1 / (R : ℝ) * Xj j x)
    (ho : ∀ j, Orders μ w (Xj j) n B) : Orders μ w X n B := by
  intro p hp2 hpn
  have hRr : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hsum1 : ∑ _j : Fin R, 1 / (R : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hint : ∀ j : Fin R, Integrable (fun x ↦ 1 / (R : ℝ) * (w x * Xj j x ^ p)) μ :=
    fun j ↦ (power_integrable hw (hXm j) (hx j) (hb j) p).const_mul _
  have hpt : ∀ x, w x * X x ^ p ≤ ∑ j : Fin R, 1 / (R : ℝ) * (w x * Xj j x ^ p) := fun x ↦ by
    have h1 : X x ^ p ≤ (∑ j : Fin R, 1 / (R : ℝ) * Xj j x) ^ p :=
      pow_le_pow_left₀ (hX0 x) (hle x) p
    have h2 : (∑ j : Fin R, 1 / (R : ℝ) * Xj j x) ^ p ≤
        ∑ j : Fin R, 1 / (R : ℝ) * Xj j x ^ p :=
      Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ 1 / (R : ℝ))
        (fun j ↦ Xj j x) (fun _ _ ↦ by positivity) hsum1 (fun j _ ↦ hx j x) p
    calc w x * X x ^ p ≤ w x * ∑ j : Fin R, 1 / (R : ℝ) * Xj j x ^ p :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (hp x)
      _ = ∑ j : Fin R, 1 / (R : ℝ) * (w x * Xj j x ^ p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc (∫ x, w x * X x ^ p ∂μ)
      ≤ ∫ x, ∑ j : Fin R, 1 / (R : ℝ) * (w x * Xj j x ^ p) ∂μ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun x ↦ mul_nonneg (hp x) (pow_nonneg (hX0 x) p))
          (integrable_finsetSum _ fun j _ ↦ hint j) (Eventually.of_forall hpt)
    _ = ∑ j : Fin R, 1 / (R : ℝ) * ∫ x, w x * Xj j x ^ p ∂μ := by
        rw [integral_finsetSum _ fun j _ ↦ hint j]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ ∑ _j : Fin R, 1 / (R : ℝ) * (B * p) ^ p :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (ho j p hp2 hpn) (by positivity)
    _ = (B * p) ^ p := by rw [← Finset.sum_mul, hsum1, one_mul]

section OneBox

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

/-- The moment bounds of the scaled annulus mean, at the exterior `W` on the event `S`, from
    the same bounds for the scaled conditional mean at each radius of the annulus. -/
theorem annulus_orders_of_orders_at_each_radius (hs : Continuous s) (β : ℝ) (r R : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) (W : Ω)
    (ψ : Site4D (cube4 M) → Ω → ℝ) (hψ : Continuous (ψ 0)) {a : ℝ} (ha : 0 ≤ a) {n : ℕ}
    {B : ℝ} (hB : 0 ≤ B) (hn : a * (2 * siteZeroSupNorm ψ) ≤ 2 * n)
    (ho : ∀ j : Fin R, Orders (ballLinkHaar G M r 0) (ballDensity s β r S W)
      (fun u ↦ a * |ballCondExpect G s β M (R + j.1) 0 (ψ 0) (patchBallLinks M r 0 u W) -
        fieldMean s β (cube4 M) ψ|) n B) :
    Orders (ballLinkHaar G M r 0) (ballDensity s β r S W)
      (fun u ↦ a * |annulusCondCentred G s β M R ψ 0 (patchBallLinks M r 0 u W)|) n B := by
  have hsup := siteZeroSupNorm_laws ψ hψ
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0
    intro p hp2 hpn
    have hp1 : p ≠ 0 := by
      obtain ⟨k, rfl⟩ := hp2
      exact (pow_pos (by norm_num : 0 < 2) k).ne'
    have hz : ∀ u : Subtype (ballLinkPred M r 0) → G,
        ballDensity s β r S W u *
          (a * |annulusCondCentred G s β M 0 ψ 0 (patchBallLinks M r 0 u W)|) ^ p = 0 :=
      fun u ↦ by
        have h : annulusCondCentred G s β M 0 ψ 0 (patchBallLinks M r 0 u W) = 0 := by
          simp [annulusCondCentred]
        rw [h, abs_zero, mul_zero, zero_pow hp1, mul_zero]
    simp only [hz, integral_zero]
    exact pow_nonneg (mul_nonneg hB (Nat.cast_nonneg p)) p
  · have hRr : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hpos
    have hd : ∀ (j : Fin R) (U : Ω),
        |ballCondExpect G s β M (R + j.1) 0 (ψ 0) U - fieldMean s β (cube4 M) ψ| ≤
          2 * siteZeroSupNorm ψ := fun j U ↦ by
      have h1 := abs_ballCondExpect_le G hs β M (R + j.1) 0 hψ hsup.2.1 U
      have h2 : |fieldMean s β (cube4 M) ψ| ≤ siteZeroSupNorm ψ :=
        Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β (cube4 M) hψ hsup.2.1
      exact (abs_sub _ _).trans (by linarith)
    refine orders_of_average (ballDensity_integrable hs β r hS W)
      (ballDensity_nonneg hs β r S W) hpos
      (Xj := fun j u ↦ a * |ballCondExpect G s β M (R + j.1) 0 (ψ 0)
        (patchBallLinks M r 0 u W) - fieldMean s β (cube4 M) ψ|)
      (fun j ↦ (((measurable_ball hs β (R + j.1) 0 hψ.measurable).comp
        (patch_continuous r W).measurable).sub_const _).abs.const_mul a)
      (fun j u ↦ mul_nonneg ha (abs_nonneg _))
      (fun j u ↦ (mul_le_mul_of_nonneg_left (hd j _) ha).trans hn)
      (fun u ↦ mul_nonneg ha (abs_nonneg _)) (fun u ↦ ?_) ho
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hRr), ← mul_assoc, mul_comm a, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.abs_sum_le_sum_abs _ _) ha) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]

end OneBox

local instance torusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- The joint moment clause on the diagonal tori from conditional moments up to the explicit
    cutoff, asked of the conditional mean at each radius of the annulus for a channel with the
    power `L = 1`, and of the annulus mean for any channel. -/
theorem joint_moment_of_orders_at_each_radius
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
    (horders_radius :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ (fun n ↦ n) m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) (fun n ↦ n) m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv
      ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ (fun n ↦ n) m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          ∀ W ∈ T_loc α m R_m,
            (L_weib α = 1 ∧ ∀ j : Fin R_m,
              Orders (ballLinkHaar G M_m (ρ R_m) 0)
                (ballDensity F_sc.wilsonPlaq (β_sc m) (ρ R_m) (sparseGood F_sc ε τ M₁ m R_m) W)
                (fun u ↦ 2 / expRate B * ((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                  |ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (R_m + j.1) 0 (ψ_sc α m 0)
                      (patchBallLinks M_m (ρ R_m) 0 u W) -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (ψ_sc α m)|))
                (orderCutoff B (c_weib α) (p_uv α) (L_weib α) R_m
                  (siteZeroSupNorm (ψ_sc α m))) B) ∨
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
  refine joint_moment_of_conditional_orders_up_to_cutoff (γ_lf := γ_lf) (r_UV := r_UV)
    F_sc L F_faith hℓ M₁ β_cross δβ β_sc base L_weib p_uv hL_pos c_weib hc_pos
    hε τ hτ hfloor ρ hρ T_loc hGT hT_ext hB ?_
  intro _ ψ_sc α δ hδ hδ_uv
  filter_upwards [horders_radius α hδ hδ_uv] with m hm
  dsimp only
  intro W hW
  rcases hm W hW with ⟨hL1, hrad⟩ | hann
  · have hs : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
    have hraw := idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv α m
    have hr : 0 < expRate B := rate_pos hB
    have hpow : ∀ y : ℝ, y ^ (1 / ((L_weib α : ℕ) : ℝ)) = y := fun y ↦ by
      rw [hL1, Nat.cast_one, div_one, Real.rpow_one]
    have hcR : 0 ≤ (c_weib α)⁻¹ *
        ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℕ) : ℝ) ^ (p_uv α) :=
      mul_nonneg (inv_nonneg.mpr (hc_pos α).le) (pow_nonneg (Nat.cast_nonneg _) _)
    have ha : 0 ≤ 2 / expRate B * ((c_weib α)⁻¹ *
        ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℕ) : ℝ) ^ (p_uv α)) :=
      mul_nonneg (div_nonneg zero_le_two hr.le) hcR
    have hcut := stretched_le_cutoff (B := B) hB (hc_pos α) (p_uv α) (L_weib α)
      (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
      (b := siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base
        p_uv α m))
      (mul_nonneg zero_le_two (siteZeroSupNorm_laws _ (hraw.1 0)).1) le_rfl
    rw [hpow] at hcut
    have key := annulus_orders_of_orders_at_each_radius hs (β_sc m) (ρ _) _
      (measurableSet_sparseAt F_sc ε _ _ _) W _ (hraw.1 0) ha (zero_le_one.trans hB)
      (by rw [mul_assoc]; exact hcut)
      (fun j ↦ by
        have h := hrad j
        simp only [← mul_assoc] at h ⊢
        exact h)
    simp only [hpow]
    simp only [← mul_assoc] at key ⊢
    exact key
  · exact hann

end
end Aperanton.AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D
