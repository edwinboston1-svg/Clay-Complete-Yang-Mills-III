/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D
import Aperanton.SparseWilsonCubeCorrelators4D

/-!
# The bad probability of the sparse event at the origin, for the joint annulus moment

The joint moment clause of the annulus means asks a good event at the origin, local to the
ball of radius `2 R + 1`, whose complement has probability at most a constant times
`exp (-γ R)`.  Here that event is named and its probability bound is proved.

`sparseAt F ε r k z` is the event that fewer than `k` plaquettes based within the distance
`r` of the site `z` have deficit at least `ε`.  It contains `sparse F ε r k N` of
`SparseWilson4D`, which asks the same of every site, so its complement weighs at most
`escape F ε β r k N` (`escape_at_le`).  It is measurable (`measurableSet_sparseAt`), and at
`r = 2 R` about the origin of a cube it depends only on the links of the ball of radius
`2 R + 1` (`sparseAt_local`).

On the diagonal tori and at couplings `β_sc m ≥ slope F_sc * m`, `weighted_escape` of
`SparseWilsonCubeCorrelators4D` gives, with the cap `ballCap F_sc ε 0 (τ R) m (2 R)` and
`γ R ≤ τ R`, the bound `(2 M₁) ^ 4 * exp (-γ R)` for the complement of the event
(`sparseGood`).  With `joint_moment_of_origin_moment_at_good_exteriors` the joint moment
clause then follows from one inequality: the conditional mean of the stretched exponential of
the annulus mean on the sparse event, at the exteriors that the event allows
(`joint_moment_on_the_sparse_event_at_the_origin`).
-/

set_option autoImplicit false

namespace Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D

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
open Aperanton.SparseWilson hiding slope
open Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D

noncomputable section

section Event

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

/-- Fewer than `k` plaquettes based within the distance `r` of `z` have deficit at least
    `ε`. -/
def sparseAt (ε : ℝ) (r k : ℕ) (z : Site4D N) : Set (Link4D N → G) :=
  {U | ((localPlaqs r z).filter (fun p ↦ ε ≤ (d : ℝ) -
    F.wilsonPlaq (plaquetteHolonomy4D U p))).card < k}

theorem sparse_subset_sparseAt (ε : ℝ) (r k : ℕ) (z : Site4D N) :
    sparse F ε r k N ⊆ sparseAt F ε r k z :=
  fun U hU ↦ (sparse_iff F ε r k U).mp hU z

omit [∀ μ, NeZero (N μ)] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_holonomy (p : Plaquette4D N) :
    Continuous fun U : Link4D N → G ↦ plaquetteHolonomy4D U p := by
  have h (e : Link4D N) : Continuous fun U : Link4D N → G ↦ U e := continuous_apply e
  unfold plaquetteHolonomy4D
  dsimp only
  exact (((h _).mul (h _)).mul (h _).inv).mul (h _).inv

omit [CompactSpace G] [T2Space G] in
theorem measurableSet_sparseAt (ε : ℝ) (r k : ℕ) (z : Site4D N) :
    MeasurableSet (sparseAt F ε r k z) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hrough : ∀ p : Plaquette4D N, MeasurableSet
      {U : Link4D N → G | ε ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} := fun p ↦
    (isClosed_le continuous_const
      (continuous_const.sub (hs.comp (continuous_holonomy p)))).measurableSet
  have hcount : Measurable fun U : Link4D N → G ↦
      ((localPlaqs r z).filter (fun p ↦ ε ≤ (d : ℝ) -
        F.wilsonPlaq (plaquetteHolonomy4D U p))).card := by
    have hsum : (fun U : Link4D N → G ↦
        ((localPlaqs r z).filter (fun p ↦ ε ≤ (d : ℝ) -
          F.wilsonPlaq (plaquetteHolonomy4D U p))).card) =
        fun U ↦ ∑ p ∈ localPlaqs r z,
          if ε ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) then 1 else 0 := by
      funext U
      exact Finset.card_filter _ _
    rw [hsum]
    exact Finset.measurable_sum _ fun p _ ↦
      Measurable.ite (hrough p) measurable_const measurable_const
  exact measurableSet_lt hcount measurable_const

/-- The complement of the event at one site weighs at most the complement of the event at
    every site. -/
theorem escape_at_le (ε β : ℝ) (r k : ℕ) (z : Site4D N) :
    ymExpect4D G F.wilsonPlaq β N ((sparseAt F ε r k z)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      escape F ε β r k N := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hsub : (sparseAt F ε r k z)ᶜ ⊆ (sparse F ε r k N)ᶜ :=
    Set.compl_subset_compl.mpr (sparse_subset_sparseAt F ε r k z)
  have hw : Integrable (wilsonBoltzmann4D F.wilsonPlaq β) (linkHaar4D G N) :=
    (continuous_wilsonBoltzmann4D G hs β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : ∀ S : Set (Link4D N → G), MeasurableSet S →
      Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
        S.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G N) := fun S hS ↦ by
    refine (hw.indicator hS).congr (Eventually.of_forall fun U ↦ ?_)
    by_cases h : U ∈ S <;> simp [h]
  unfold escape ymExpect4D
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β N).le
  exact integral_mono (hint _ (measurableSet_sparseAt F ε r k z).compl)
    (hint _ (sparse_meas F ε r k).compl) fun U ↦
      mul_le_mul_of_nonneg_left
        (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) U)
        (wilsonBoltzmann4D_pos _ _ _).le

end Event

section Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d) {M : ℕ} [NeZero M]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- At the radius `2 R` about the origin of a cube the event depends only on the links of the
    ball of radius `2 R + 1`. -/
theorem sparseAt_local (ε : ℝ) (R k : ℕ) (U₁ U₂ : Link4D (cube4 M) → G)
    (hU : ∀ e, ballLinkPred M (2 * R + 1) 0 e → U₁ e = U₂ e) :
    U₁ ∈ sparseAt F ε (2 * R) k (0 : Site4D (cube4 M)) ↔
      U₂ ∈ sparseAt F ε (2 * R) k (0 : Site4D (cube4 M)) := by
  have hhol : ∀ p ∈ localPlaqs (2 * R) (0 : Site4D (cube4 M)),
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
    intro p hp
    have hp1 : torusInfDist M 0 p.1 ≤ 2 * R :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    refine (plaq_holonomy_local_in_ballLinkPred (G := G) (le_refl 1) p).2 U₁ U₂
      fun e he ↦ hU e ?_
    change torusInfDist M 0 e.1 ≤ 2 * R + 1
    exact (torusInfDist_triangle 0 p.1 e.1).trans (Nat.add_le_add hp1 he)
  have hfilt : (localPlaqs (2 * R) (0 : Site4D (cube4 M))).filter (fun p ↦ ε ≤ (d : ℝ) -
        F.wilsonPlaq (plaquetteHolonomy4D U₁ p)) =
      (localPlaqs (2 * R) (0 : Site4D (cube4 M))).filter (fun p ↦ ε ≤ (d : ℝ) -
        F.wilsonPlaq (plaquetteHolonomy4D U₂ p)) :=
    Finset.filter_congr fun p hp ↦ by rw [hhol p hp]
  change ((localPlaqs (2 * R) (0 : Site4D (cube4 M))).filter (fun p ↦ ε ≤ (d : ℝ) -
      F.wilsonPlaq (plaquetteHolonomy4D U₁ p))).card < k ↔
    ((localPlaqs (2 * R) (0 : Site4D (cube4 M))).filter (fun p ↦ ε ≤ (d : ℝ) -
      F.wilsonPlaq (plaquetteHolonomy4D U₂ p))).card < k
  rw [hfilt]

end Cube

local instance torusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- The good event of the joint annulus moment on the diagonal tori: the sparse event at the
    origin at the radius `2 R`, with the cap that `weighted_escape` reads at the weight
    `τ R`. -/
def sparseGood {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ε : ℝ) (τ : ℕ → ℝ) (M₁ : ℕ) [NeZero M₁] (m R : ℕ) :
    Set (Link4D (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)) → G) :=
  sparseAt F ε (2 * R) (ballCap F ε 0 (τ R) m (2 * R))
    (0 : Site4D (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)))

/-- The complement of the good event weighs at most `(2 M₁) ^ 4 * exp (-γ R)`, eventually in
    the level `m`, at every coupling above the floor of the schedule and every radius. -/
theorem sparseGood_bad_probability {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (M₁ : ℕ) [NeZero M₁] {ε : ℝ} (hε : 0 < ε) {γ : ℝ} (τ : ℕ → ℝ)
    (hτ : ∀ R : ℕ, γ * R ≤ τ R) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, SparseWilsonCubeCorrelators4D.slope F * m ≤ β →
      ∀ R : ℕ,
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m))
          ((sparseGood F ε τ M₁ m R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (2 * (M₁ : ℝ)) ^ 4 * Real.exp (-(γ * (R : ℝ))) := by
  filter_upwards [weighted_escape F M₁ hε 0] with m hw
  intro β hβ R
  have hx := hw β hβ (2 * R) (τ R)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at hx
  have hmono := escape_at_le F ε β (2 * R) (ballCap F ε 0 (τ R) m (2 * R))
    (0 : Site4D (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)))
  have he : escape F ε β (2 * R) (ballCap F ε 0 (τ R) m (2 * R))
      (cube4 (twoLoopTorusSide M₁ (fun n ↦ n) m)) ≤
      (2 * (M₁ : ℝ)) ^ 4 * Real.exp (-(τ R)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
      mul_comm _ (Real.exp (τ R))]
    exact hx
  exact hmono.trans (he.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (hτ R))) (by positivity)))

/-- The joint moment clause on the diagonal tori with the sparse event at the origin as the
    good event: its bad probability is `sparseGood_bad_probability`, and the one inequality
    asked is the conditional mean on that event at the configurations of `T_loc`. -/
theorem joint_moment_on_the_sparse_event_at_the_origin
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf)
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
    (horigin_sparse :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ (fun n ↦ n) m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) (fun n ↦ n) m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ (fun n ↦ n) base p_uv
      ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ (fun n ↦ n) m
          let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
          (∀ W ∈ T_loc α m R_m,
            ballCondExpect G F_sc.wilsonPlaq (β_sc m) M_m (ρ R_m) 0
              ((sparseGood F_sc ε τ M₁ m R_m).indicator (fun U ↦
                Real.exp (((c_weib α)⁻¹ * (R_m : ℝ) ^ (p_uv α) *
                  |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U|) ^
                  (1 / (L_weib α : ℝ))))) W ≤ M_mgf)) :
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
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) := by
  refine joint_moment_of_origin_moment_at_good_exteriors (γ_lf := γ_lf) (r_UV := r_UV)
    F_sc L F_faith hℓ hM_mgf M₁ β_cross δβ β_sc (fun n ↦ n) base L_weib p_uv hL_pos c_weib
    (fun _ ↦ (2 * (M₁ : ℝ)) ^ 4) hc_pos
    (fun _ m R ↦ sparseGood F_sc ε τ M₁ m R)
    (fun _ m R ↦ measurableSet_sparseAt F_sc ε _ _ _)
    (fun _ m R U₁ U₂ hU ↦ sparseAt_local F_sc ε R _ U₁ U₂ hU)
    ρ hρ T_loc hGT hT_ext ?_
  intro _ ψ_sc α δ hδ hδ_uv
  filter_upwards [horigin_sparse α hδ hδ_uv, sparseGood_bad_probability F_sc M₁ hε τ hτ]
    with m hm hbad
  exact ⟨hm, hbad (β_sc m) (hfloor m) _⟩

end
end Aperanton.BadProbabilityOfTheSparseEventAtTheOriginForTheJointAnnulusMoment4D
