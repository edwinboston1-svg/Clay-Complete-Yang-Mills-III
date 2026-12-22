/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D
import Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D

/-!
# The joint annulus moment from finitely many conditional moments on the sparse event

`joint_moment_on_the_sparse_event_at_the_origin` gives the joint moment clause on the diagonal
tori from one inequality: the conditional mean, given the links outside a ball, of the
stretched exponential of the annulus mean on the sparse event, at most `M_mgf` at the
exteriors that the event allows.

Here that inequality is replaced by finitely many moment bounds.  At a fixed exterior `W` the
conditional mean of a function supported in an event `S` is an integral over the links of the
ball against the density `ballDensity s β r S W`, which is nonnegative, integrable and of mass
at most one (`ball_indicator_eq_integral`, `ballDensity_integrable`,
`ballDensity_mass_le_one`).  `dyadic_exponential_half` of
`DyadicMomentsToExponentialTailsAndIntegrals4D` reads an exponential moment from the moments of
the orders `2 ^ k ≤ n` of a variable bounded by `2 n`; on the conditional law it gives
`ball_exp_le_of_orders`.

With the variable `2 / expRate B * Y ^ (1 / L)`, where `Y` is `c⁻¹ R ^ p` times the absolute
annulus mean, the exponential is the stretched exponential of the clause, for every channel
and every power `L ≥ 1`, and the bound is `1 + √2`
(`joint_moment_of_finite_conditional_orders`).
-/

set_option autoImplicit false

namespace Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D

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
open Aperanton.NormalizedSparseWilsonAnnulus4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D
open Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D

noncomputable section

/-- The rate of `dyadic_exponential_half` at the constant `B`. -/
abbrev expRate (B : ℝ) : ℝ := DyadicMomentsToExponentialTailsAndIntegrals4D.rate B

section OneBox

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

/-- The density, on the links of the ball of radius `r`, of the conditional law given the
    exterior `W`, cut to the event `S`. -/
def ballDensity (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (W : Ω)
    (u : Subtype (ballLinkPred M r 0) → G) : ℝ :=
  wilsonBoltzmann4D s β (patchBallLinks M r 0 u W) *
    S.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M r 0 u W) / ballCondPartition G s β M r 0 W

omit [T2Space G] [SecondCountableTopology G] in
/-- The conditional mean of a function cut to `S` is its integral against `ballDensity`. -/
theorem ball_indicator_eq_integral (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ)
    (W : Ω) :
    ballCondExpect G s β M r 0 (S.indicator f) W =
      ∫ u, ballDensity s β r S W u * f (patchBallLinks M r 0 u W) ∂ballLinkHaar G M r 0 := by
  unfold ballCondExpect ballDensity
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases h : patchBallLinks M r 0 u W ∈ S
  · simp only [Set.indicator_of_mem h]
    ring
  · simp only [Set.indicator_of_notMem h]
    ring

theorem ballDensity_nonneg (hs : Continuous s) (β : ℝ) (r : ℕ) (S : Set Ω) (W : Ω)
    (u : Subtype (ballLinkPred M r 0) → G) : 0 ≤ ballDensity s β r S W u :=
  div_nonneg (mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (ballCondPartition_pos G hs β M r 0 W).le

theorem ballDensity_integrable (hs : Continuous s) (β : ℝ) (r : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) (W : Ω) :
    Integrable (ballDensity s β r S W) (ballLinkHaar G M r 0) := by
  have : IsProbabilityMeasure (ballLinkHaar G M r 0) := by unfold ballLinkHaar; infer_instance
  have hP : Continuous fun u ↦ patchBallLinks M r 0 u W := patch_continuous r W
  have hi : Integrable (fun u ↦ wilsonBoltzmann4D s β (patchBallLinks M r 0 u W))
      (ballLinkHaar G M r 0) :=
    ((continuous_wilsonBoltzmann4D G hs β).comp hP).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ((hi.indicator (hS.preimage hP.measurable)).div_const
    (ballCondPartition G s β M r 0 W)).congr (Eventually.of_forall fun u ↦ ?_)
  unfold ballDensity
  dsimp only
  by_cases h : patchBallLinks M r 0 u W ∈ S
  · rw [Set.indicator_of_mem (show u ∈ (fun u ↦ patchBallLinks M r 0 u W) ⁻¹' S from h),
      Set.indicator_of_mem h, mul_one]
  · rw [Set.indicator_of_notMem (show u ∉ (fun u ↦ patchBallLinks M r 0 u W) ⁻¹' S from h),
      Set.indicator_of_notMem h, mul_zero]

theorem ballDensity_mass_le_one (hs : Continuous s) (β : ℝ) (r : ℕ) (S : Set Ω) (W : Ω) :
    (∫ u, ballDensity s β r S W u ∂ballLinkHaar G M r 0) ≤ 1 := by
  have h1 := ball_indicator_eq_integral s β r S (fun _ ↦ (1 : ℝ)) W
  simp only [mul_one] at h1
  rw [← h1]
  refine (le_abs_self _).trans (ball_bound hs β r 0 (fun U ↦ ?_) W)
  by_cases h : U ∈ S
  · rw [Set.indicator_of_mem h, abs_one]
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact zero_le_one

/-- An exponential moment of the conditional law at the exterior `W`, on the event `S`, from
    the moments of the orders `2 ^ k ≤ n` of a variable bounded by `2 n`. -/
theorem ball_exp_le_of_orders (hs : Continuous s) (β : ℝ) (r : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) {X : Ω → ℝ} (hX : Measurable X) (hx : ∀ U, 0 ≤ X U) {n : ℕ}
    (hb : ∀ U, X U ≤ 2 * n) {B : ℝ} (hB : 1 ≤ B) (W : Ω)
    (ho : Orders (ballLinkHaar G M r 0) (ballDensity s β r S W)
      (fun u ↦ X (patchBallLinks M r 0 u W)) n B)
    {c : ℝ} (hc : 0 < c) (hl : c ≤ expRate B / 2) :
    ballCondExpect G s β M r 0 (S.indicator fun U ↦ Real.exp (c * X U)) W ≤
      1 + Real.sqrt 2 := by
  have : IsProbabilityMeasure (ballLinkHaar G M r 0) := by unfold ballLinkHaar; infer_instance
  rw [ball_indicator_eq_integral]
  exact dyadic_exponential_half (ballDensity_integrable hs β r hS W)
    (ballDensity_nonneg hs β r S W) (ballDensity_mass_le_one hs β r S W)
    (hX.comp (patch_continuous r W).measurable) (fun u ↦ hx _) (fun u ↦ hb _) hB ho hc hl

/-- The same with the exponent `Z` itself in the exponential: the moments asked are those of
    `2 / expRate B * Z`, and the bound is `1 + √2`. -/
theorem ball_exp_le_of_scaled_orders (hs : Continuous s) (β : ℝ) (r : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) {Z : Ω → ℝ} (hZ : Measurable Z) (hz : ∀ U, 0 ≤ Z U) {n : ℕ}
    {B : ℝ} (hb : ∀ U, 2 / expRate B * Z U ≤ 2 * n) (hB : 1 ≤ B) (W : Ω)
    (ho : Orders (ballLinkHaar G M r 0) (ballDensity s β r S W)
      (fun u ↦ 2 / expRate B * Z (patchBallLinks M r 0 u W)) n B) :
    ballCondExpect G s β M r 0 (S.indicator fun U ↦ Real.exp (Z U)) W ≤ 1 + Real.sqrt 2 := by
  have hr : 0 < expRate B := rate_pos hB
  have hone : expRate B / 2 * (2 / expRate B) = 1 := by
    field_simp
  have hfun : (fun U : Ω ↦ Real.exp (Z U)) =
      fun U ↦ Real.exp (expRate B / 2 * (2 / expRate B * Z U)) := by
    funext U
    rw [← mul_assoc, hone, one_mul]
  rw [hfun]
  exact ball_exp_le_of_orders hs β r hS (hZ.const_mul _)
    (fun U ↦ mul_nonneg (div_nonneg zero_le_two hr.le) (hz U)) hb hB W ho (half_pos hr) le_rfl

end OneBox

local instance torusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- The joint moment clause on the diagonal tori, with the sparse event at the origin as the
    good event and the constant `1 + √2`, from finitely many conditional moments: at every
    configuration `W` of `T_loc`, the moments of the orders `2 ^ k ≤ n` of the stretched
    annulus variable under the conditional law on the sparse event, for one `n` that bounds
    half the variable. -/
theorem joint_moment_of_finite_conditional_orders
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
    (horders_sparse :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ (fun n ↦ n) m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) (fun n ↦ n) m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv
      ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ (fun n ↦ n) m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          ∀ W ∈ T_loc α m R_m, ∃ n : ℕ,
            (∀ U : Link4D (cube4 M_m) → G,
              2 / expRate B * ((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|) ^
                  (1 / (L_weib α : ℝ)) ≤ 2 * n) ∧
            Orders (ballLinkHaar G M_m (ρ R_m) 0)
              (ballDensity F_sc.wilsonPlaq (β_sc m) (ρ R_m) (sparseGood F_sc ε τ M₁ m R_m) W)
              (fun u ↦ 2 / expRate B * ((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0
                  (patchBallLinks M_m (ρ R_m) 0 u W)|) ^ (1 / (L_weib α : ℝ))) n B) :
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
  have hM : (1 : ℝ) ≤ 1 + Real.sqrt 2 := le_add_of_nonneg_right (Real.sqrt_nonneg 2)
  refine joint_moment_on_the_sparse_event_at_the_origin (γ_lf := γ_lf) (r_UV := r_UV)
    F_sc L F_faith hℓ hM M₁ β_cross δβ β_sc base L_weib p_uv hL_pos c_weib hc_pos
    hε τ hτ hfloor ρ hρ T_loc hGT hT_ext ?_
  intro _ ψ_sc α δ hδ hδ_uv
  filter_upwards [horders_sparse α hδ hδ_uv] with m hm
  dsimp only
  intro W hW
  obtain ⟨n, hbnd, hord⟩ := hm W hW
  have hs : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hraw := idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv α m
  have hL_nn : (0 : ℝ) ≤ 1 / (L_weib α : ℝ) := by positivity
  exact ball_exp_le_of_scaled_orders hs (β_sc m) (ρ _) (measurableSet_sparseAt F_sc ε _ _ _)
    ((continuous_const.mul
      (continuous_annulusCondCentred G hs (β_sc m) hraw.1 0).abs).rpow_const
        fun _ ↦ Or.inr hL_nn).measurable
    (fun U ↦ Real.rpow_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (hc_pos α).le) (pow_nonneg (Nat.cast_nonneg _) _))
      (abs_nonneg _)) _)
    hbnd hB W hord

end
end Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D
