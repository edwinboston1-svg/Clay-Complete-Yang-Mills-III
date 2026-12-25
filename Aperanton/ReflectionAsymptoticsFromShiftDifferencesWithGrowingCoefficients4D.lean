/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

/-!
# The reflection asymptotics from shift differences, with coefficients that may grow

Namespace `Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The mixed lattice Schwinger functions `latticeMixedSchwinger` of a family of channel fields on
the tori of a sequence of lattices with spacings `a_lat m → 0`, the reflected partner
`cellRefl0SymPartner` of a field, and the bound `M_shell` of the site correlators on the
off-diagonal shells: the objects of the theorem
`hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp` of root 758.

## What it proves

* `hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth`: let `g : ℕ → ℝ` with `1 ≤ g m`
  and `g m ^ k * a_lat m → 0` for every `k`. IF the reflection defect of every channel,
  `cellRefl0SymPartner (θ_sign α) (φ α m) - φ α m`, is eventually a finite sum of terms
  `c_sh r m * (φ (γ_sh r) m (x + v_sh r) - φ (γ_sh r) m x)` with `|c_sh r m| ≤ B_sh r * g m`
  and of terms `c_dm r m * φ (γ_dm r) m x` with `|c_dm r m| ≤ B_dm r * (g m * a_lat m)`, and
  the site correlators of the channel fields are bounded on the off-diagonal shells, THEN for
  every tuple of channels and every off-diagonal test function the Schwinger function of the
  reflected partners less that of the fields tends to `0`.

The theorem of root 758 is the case `g = 1` with the second family of coefficients tending to
`0` at no rate. Its proof bounds the Schwinger function of a shift difference by a constant
times `a_lat m` (the first derivative of the test function); the bound was used there only as a
limit. Here it is used as a rate: a product of at most `n` coefficients is at most a constant
times `g m ^ n`, and `g m ^ n * a_lat m → 0`.

## The constants at the values their hypotheses force

For `g m` a power of the coupling `β_m` of a two-loop schedule and `a_lat m` its spacing, `β_m`
grows like the logarithm of `1 / a_lat m`, so `g m ^ k * a_lat m → 0` for every `k`: the
hypothesis on `g` holds for every power of the coupling. A coefficient that grew like a
negative power of the spacing would not satisfy it.

## The controls

With `g = 1` the hypotheses are those of root 758 with a rate on the second family. The
hypothesis `g m ^ k * a_lat m → 0` cannot be dropped: with one channel, the shift difference of
a field with a non-zero derivative and the coefficient `1 / a_lat m`, the defect is a
derivative of the field, whose Schwinger function has a limit that is not zero.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems, in a retyped form: the class law of root 846 bounds the curvature
multipliers of a tower by the bare figure-eight loop multiplier (root 1220), and at that scale
the stress part and the fourth part of a curvature channel tend to zero along the schedule (the
one-loop numbers of root 1284), against the first member of conjunct 43. A class law that lets
the curvature rows carry a factor growing like a power of the coupling needs conjunct 16 (the
reflection asymptotics) with coefficients that grow; this is that step. It concludes no clause
of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D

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

private lemma schwartz_lip_grow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SchwartzMap E ℂ) (z h : E) :
    ‖F (z + h) - F z‖ ≤ SchwartzMap.seminorm ℂ 0 1 F * ‖h‖ := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ F (z + t • h))
        (fderiv ℝ (⇑F) (z + t • h) h) (Set.Icc 0 1) t := by
    intro t _
    have hf := ((F.smooth'.differentiable (by simp)) (z + t • h)).hasFDerivAt
    have hp : HasDerivAt (fun s : ℝ ↦ z + s • h) h t := by
      have hs0 := ((hasDerivAt_id t).smul_const h).const_add z
      rwa [one_smul] at hs0
    exact (hf.comp_hasDerivAt t hp).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (⇑F) (z + t • h) h‖ ≤ SchwartzMap.seminorm ℂ 0 1 F * ‖h‖ := by
    intro t _
    have hle := SchwartzMap.le_seminorm ℂ 0 1 F (z + t • h)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg h))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one]
    using hmv

private lemma cellIdx_add_intVec_grow {a : ℝ} (ha : 0 < a) (n : ℕ) (x : SpacetimeN n)
    (w : Fin n → Fin 4 → ℤ) :
    cellIdx a n (x + a • (fun i μ ↦ (w i μ : ℝ))) =
      fun i μ ↦ cellIdx a n x i μ + w i μ := by
  funext i μ
  change ⌊(x i μ + a * (w i μ : ℝ)) / a⌋ = ⌊x i μ / a⌋ + w i μ
  rw [add_div, mul_div_cancel_left₀ _ ha.ne', Int.floor_add_intCast]

private lemma euclidNorm4_le_two_norm_grow (u : Spacetime4) :
    euclidNorm4 u ≤ 2 * ‖u‖ := by
  unfold euclidNorm4
  have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : |u 2| ≤ ‖u‖ := norm_le_pi_norm u 2
  have h3 : |u 3| ≤ ‖u‖ := norm_le_pi_norm u 3
  have hsq : euclidNormSq4 u ≤ (2 * ‖u‖) ^ 2 := by
    rw [euclidNormSq4_eq]
    have s0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : (u 2) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have s3 : (u 3) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma ballN_subset_closedBall_grow {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ballN n R ⊆ Metric.closedBall (0 : SpacetimeN n) R := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun μ ↦ ?_
  have hi : euclidNormSq4 (x i) ≤ R ^ 2 := hx i
  have hμ : (x i μ) ^ 2 ≤ euclidNormSq4 (x i) := by
    rw [euclidNormSq4_eq]
    fin_cases μ
    · change (x i 0) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 1), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 1) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 2) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 3)]
    · change (x i 3) ^ 2 ≤ _
      nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 2)]
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hμ.trans hi) hR)

private lemma euclidNorm4_neg_grow (p : Spacetime4) :
    euclidNorm4 (-p) = euclidNorm4 p := by
  unfold euclidNorm4
  congr 1
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  simp

private lemma euclidNorm4_add_le_grow (p q : Spacetime4) :
    euclidNorm4 (p + q) ≤ euclidNorm4 p + euclidNorm4 q := by
  unfold euclidNorm4
  have a0 : 0 ≤ euclidNormSq4 p := by rw [euclidNormSq4_eq]; positivity
  have b0 : 0 ≤ euclidNormSq4 q := by rw [euclidNormSq4_eq]; positivity
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤
      euclidNormSq4 p * euclidNormSq4 q := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0),
      sq_nonneg (p 0 * q 3 - p 3 * q 0), sq_nonneg (p 1 * q 2 - p 2 * q 1),
      sq_nonneg (p 1 * q 3 - p 3 * q 1), sq_nonneg (p 2 * q 3 - p 3 * q 2)]
  have hpq : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 ≤
      Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q) := by
    have hrt : (Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q)) ^ 2 =
        euclidNormSq4 p * euclidNormSq4 q := by
      rw [mul_pow, Real.sq_sqrt a0, Real.sq_sqrt b0]
    exact (abs_le_of_sq_le_sq' (hrt ▸ hcs) (by positivity)).2
  have hexp : (Real.sqrt (euclidNormSq4 p) + Real.sqrt (euclidNormSq4 q)) ^ 2 =
      euclidNormSq4 p + euclidNormSq4 q +
        2 * (Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q)) := by
    nlinarith [Real.sq_sqrt a0, Real.sq_sqrt b0]
  have hsum : euclidNormSq4 (p + q) = euclidNormSq4 p + euclidNormSq4 q +
      2 * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.add_apply]; ring
  linarith

private lemma supp_shifted_in_shell_ball_grow
    {n : ℕ} {F : OffDiagSchwartzSubmodule n} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hsep : ∀ x : SpacetimeN n, F.1 x ≠ 0 →
      (∀ i : Fin n, euclidNormSq4 (x i) ≤ R ^ 2) ∧
      ∀ i j : Fin n, i ≠ j → δ ^ 2 ≤ euclidNormSq4 (x i - x j))
    {a : ℝ} (ha : 0 ≤ a) {u : SpacetimeN n}
    (ha_u_δ : a * (2 * ‖u‖) ≤ δ / 4) (ha_u_R : a * (2 * ‖u‖) ≤ R)
    {z : SpacetimeN n} (hne : F.1 (z - a • u) ≠ 0) :
    z ∈ offDiagShell4D n (δ / 2) ∧ z ∈ ballN n (2 * R) := by
  have hsp := hsep (z - a • u) hne
  have hdu : ∀ i : Fin n, euclidNorm4 ((a • u) i) ≤ a * (2 * ‖u‖) := fun i ↦ by
    have hni : ‖(a • u) i‖ ≤ a * ‖u‖ := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) ha
    linarith [euclidNorm4_le_two_norm_grow ((a • u) i)]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hge_sep : δ ≤ euclidNorm4 ((z - a • u) i - (z - a • u) j) :=
      (Real.le_sqrt hδ.le (by rw [euclidNormSq4_eq]; positivity)).mpr (hsp.2 i j hij)
    have hdec : (z - a • u) i - (z - a • u) j =
        (z i - z j) + (-((a • u) i) + (a • u) j) := by
      ext μ; simp [sub_eq_add_neg]; ring
    have htri : euclidNorm4 ((z - a • u) i - (z - a • u) j) ≤
        euclidNorm4 (z i - z j) +
          (euclidNorm4 ((a • u) i) + euclidNorm4 ((a • u) j)) := by
      rw [hdec]
      have t1 := euclidNorm4_add_le_grow (z i - z j) (-((a • u) i) + (a • u) j)
      have t2 := (euclidNorm4_add_le_grow (-((a • u) i)) ((a • u) j)).trans_eq
        (by rw [euclidNorm4_neg_grow])
      linarith
    have hge2 : δ / 2 ≤ euclidNorm4 (z i - z j) := by
      linarith [hge_sep, htri, hdu i, hdu j, ha_u_δ]
    have hnn : 0 ≤ euclidNormSq4 (z i - z j) := by rw [euclidNormSq4_eq]; positivity
    have hsq := pow_le_pow_left₀ (by positivity) hge2 2
    unfold euclidNorm4 at hsq
    rwa [Real.sq_sqrt hnn] at hsq
  · have hle_r : euclidNorm4 ((z - a • u) i) ≤ R :=
      Real.sqrt_le_iff.mpr ⟨hR.le, hsp.1 i⟩
    have htri : euclidNorm4 (z i) ≤
        euclidNorm4 ((z - a • u) i) + euclidNorm4 ((a • u) i) := by
      have hpq : z i = (z - a • u) i + (a • u) i := by ext μ; simp
      rw [hpq]
      exact euclidNorm4_add_le_grow _ _
    have hle2 : euclidNorm4 (z i) ≤ 2 * R := by linarith [htri, hle_r, hdu i, ha_u_R]
    have hnn : 0 ≤ euclidNormSq4 (z i) := by rw [euclidNormSq4_eq]; positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle2 2
    rwa [Real.sq_sqrt hnn] at hsq

private lemma integrable_schwartz_mul_mixedSiteCorr_grow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (n : ℕ)
    (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (g : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun x : SpacetimeN n ↦
      g x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume := by
  have hml : AEStronglyMeasurable (fun x : SpacetimeN n ↦
      ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp
      (measurable_latticeMixedSiteCorr s β N a n φs)).aestronglyMeasurable
  exact (g.integrable.bdd_mul (c := latticeMixedSiteCorrBound s β N n φs) hml
    (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le s β N a n φs x)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma shifted_mixedSchwinger_eq_integral_grow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a) (n : ℕ)
    (φs : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (ws : Fin n → Fin 4 → ℤ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β (cube4 M) a n
        (fun i x U ↦ φs i (x + idxSite (cube4 M) (ws i)) U) F =
      ∫ z : SpacetimeN n,
        F (z - a • (fun i μ ↦ (ws i μ : ℝ))) *
          ((latticeMixedSiteCorr s β (cube4 M) a n φs z : ℝ) : ℂ) := by
  let wVec : SpacetimeN n := fun i μ ↦ (ws i μ : ℝ)
  have hcorr : ∀ y : SpacetimeN n,
      latticeMixedSiteCorr s β (cube4 M) a n
        (fun i x U ↦ φs i (x + idxSite (cube4 M) (ws i)) U) y =
      latticeMixedSiteCorr s β (cube4 M) a n φs (y + a • wVec) := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    congr 1; funext U
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [cellIdx_add_intVec_grow ha n y ws]
    have hidx : idxSite (cube4 M) (fun μ ↦ cellIdx a n y i μ + ws i μ) =
        idxSite (cube4 M) (cellIdx a n y i) + idxSite (cube4 M) (ws i) := by
      funext μ; simp [idxSite]
    dsimp only
    rw [hidx]
  rw [latticeMixedSchwinger_apply_siteCorr]
  have hpt : (fun y : SpacetimeN n ↦
      F y * ((latticeMixedSiteCorr s β (cube4 M) a n
        (fun i x U ↦ φs i (x + idxSite (cube4 M) (ws i)) U) y : ℝ) : ℂ)) =
      fun y ↦ F y * ((latticeMixedSiteCorr s β (cube4 M) a n φs (y + a • wVec) : ℝ) : ℂ)
        :=
    funext fun y ↦ by rw [hcorr y]
  rw [hpt]
  have hcov := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun z : SpacetimeN n ↦ F (z - a • wVec) *
      ((latticeMixedSiteCorr s β (cube4 M) a n φs z : ℝ) : ℂ)) (a • wVec)
  rw [← hcov]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [add_sub_cancel_right])

private lemma schwinger_shifted_diff_tendsto_zero_grow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (s : G → ℝ)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (n : ℕ) (βs : Fin n → FullChannelIdx4D)
    (ws₁ ws₂ : Fin n → Fin 4 → ℤ)
    (c : ℕ → ℝ) (hc_rate : Tendsto (fun m : ℕ ↦ |c m| * a_lat m) atTop (𝓝 0))
    (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      (c m : ℂ) *
        (latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (βs i) m (x + idxSite (cube4 (N_lat m)) (ws₁ i)) U) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (βs i) m (x + idxSite (cube4 (N_lat m)) (ws₂ i)) U) F_s.1))
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hδ, hR, hsep⟩ := F_s.2
  let u₁ : SpacetimeN n := fun i μ ↦ (ws₁ i μ : ℝ)
  let u₂ : SpacetimeN n := fun i μ ↦ (ws₂ i μ : ℝ)
  let L_lip : ℝ := SchwartzMap.seminorm ℂ 0 1 F_s.1
  let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
  have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
  have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
  let V_ball : ℝ := (volume K_ball).toReal
  let M_b : ℝ := max 0 (M_shell n βs (δ / 2))
  let U_max : ℝ := max ‖u₁‖ ‖u₂‖
  have hmaj_zero : Tendsto (fun m : ℕ ↦
      (M_b * V_ball * L_lip * ‖u₂ - u₁‖) * (|c m| * a_lat m)) atTop (𝓝 0) := by
    simpa using hc_rate.const_mul (M_b * V_ball * L_lip * ‖u₂ - u₁‖)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_zero)
  have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m * (2 * U_max + 1) ≤ min (δ / 4) R := by
    have hlim : Tendsto (fun m : ℕ ↦ a_lat m * (2 * U_max + 1)) atTop (𝓝 0) := by
      simpa using ha_zero.mul_const (2 * U_max + 1)
    exact hlim.eventually (Iic_mem_nhds (lt_min (by positivity) hR))
  have hev_ir : ∀ᶠ m : ℕ in atTop, 8 * R ≤ (N_lat m : ℝ) * a_lat m :=
    (tendsto_atTop.mp hIR) (8 * R)
  filter_upwards [hev_a, hev_ir, hM_shell n βs (half_pos hδ)] with m hm_a hm_ir hm_sh
  have ha_m_pos : 0 < a_lat m := ha_pos m
  have hu1_le : ‖u₁‖ ≤ U_max := le_max_left _ _
  have hu2_le : ‖u₂‖ ≤ U_max := le_max_right _ _
  have ha_u1_δ : a_lat m * (2 * ‖u₁‖) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_left _ _))
  have ha_u1_R : a_lat m * (2 * ‖u₁‖) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_right _ _))
  have ha_u2_δ : a_lat m * (2 * ‖u₂‖) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_left _ _))
  have ha_u2_R : a_lat m * (2 * ‖u₂‖) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_right _ _))
  rw [shifted_mixedSchwinger_eq_integral_grow s (β_lat m) (N_lat m) ha_m_pos n
      (fun i ↦ φ (βs i) m) ws₁ F_s.1,
    shifted_mixedSchwinger_eq_integral_grow s (β_lat m) (N_lat m) ha_m_pos n
      (fun i ↦ φ (βs i) m) ws₂ F_s.1]
  have hi1 := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ φ (βs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • u₁) F_s.1)
  have hi2 := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ φ (βs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • u₂) F_s.1)
  simp only [SchwartzMap.compSubConstCLM_apply] at hi1 hi2
  rw [← integral_sub hi1 hi2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  let g_diff : SchwartzMap (SpacetimeN n) ℂ :=
    SchwartzMap.compSubConstCLM ℂ (a_lat m • u₁) F_s.1 -
      SchwartzMap.compSubConstCLM ℂ (a_lat m • u₂) F_s.1
  have hint_g : Integrable (fun z : SpacetimeN n ↦
      ‖F_s.1 (z - a_lat m • u₁) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ) -
        F_s.1 (z - a_lat m • u₂) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖) volume := by
    have hi := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (βs i) m) g_diff
    refine hi.norm.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g_diff]
    simp [sub_mul]
  have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦
      (M_b * L_lip * ‖u₂ - u₁‖) * a_lat m) volume :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have hint_le : ‖∫ z : SpacetimeN n,
        F_s.1 (z - a_lat m • u₁) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ) -
        F_s.1 (z - a_lat m • u₂) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖ ≤
      (M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m := by
    calc ‖∫ z : SpacetimeN n, _‖
        ≤ ∫ z : SpacetimeN n, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : SpacetimeN n,
            K_ball.indicator (fun _ ↦ (M_b * L_lip * ‖u₂ - u₁‖) * a_lat m) z := by
          refine integral_mono hint_g hint_ind fun z ↦ ?_
          rw [← sub_mul]
          by_cases hz0 : F_s.1 (z - a_lat m • u₁) - F_s.1 (z - a_lat m • u₂) = 0
          · rw [hz0, zero_mul, norm_zero]
            by_cases hzK : z ∈ K_ball
            · rw [Set.indicator_of_mem hzK]
              have hL0 : 0 ≤ L_lip := apply_nonneg _ _
              have hM0 : 0 ≤ M_b := le_max_left 0 _
              positivity
            · rw [Set.indicator_of_notMem hzK]
          · have hor : F_s.1 (z - a_lat m • u₁) ≠ 0 ∨ F_s.1 (z - a_lat m • u₂) ≠ 0
            := by
              by_contra hboth; push Not at hboth
              exact hz0 (by rw [hboth.1, hboth.2, sub_self])
            have hz_sb : z ∈ offDiagShell4D n (δ / 2) ∧ z ∈ ballN n (2 * R) := by
              rcases hor with h1 | h2
              · exact supp_shifted_in_shell_ball_grow hδ hR hsep ha_m_pos.le
                  ha_u1_δ ha_u1_R h1
              · exact supp_shifted_in_shell_ball_grow hδ hR hsep ha_m_pos.le
                  ha_u2_δ ha_u2_R h2
            have hzK : z ∈ K_ball := ballN_subset_closedBall_grow (by positivity) hz_sb.2
            rw [Set.indicator_of_mem hzK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hz_ir : z ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
              (hz_sb.2 i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hcorr_le : |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (βs i) m) z| ≤ M_b :=
              (hm_sh z hz_sb.1 hz_ir).trans (le_max_right 0 _)
            have hstep : z - a_lat m • u₁ = (z - a_lat m • u₂) + a_lat m • (u₂ - u₁)
              := by
              rw [smul_sub]; abel
            have hlip := schwartz_lip_grow F_s.1 (z - a_lat m • u₂) (a_lat m • (u₂ - u₁))
            rw [← hstep, norm_smul, Real.norm_of_nonneg ha_m_pos.le] at hlip
            have hL0 : 0 ≤ L_lip := apply_nonneg _ _
            calc ‖F_s.1 (z - a_lat m • u₁) - F_s.1 (z - a_lat m • u₂)‖ *
                  |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                    (fun i ↦ φ (βs i) m) z|
                ≤ (L_lip * (a_lat m * ‖u₂ - u₁‖)) * M_b :=
                  mul_le_mul hlip hcorr_le (abs_nonneg _) (by positivity)
              _ = (M_b * L_lip * ‖u₂ - u₁‖) * a_lat m := by ring
      _ = (M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]; ring
  calc |c m| * ‖∫ z : SpacetimeN n, _‖
      ≤ |c m| * ((M_b * V_ball * L_lip * ‖u₂ - u₁‖) * a_lat m) :=
        mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
    _ = (M_b * V_ball * L_lip * ‖u₂ - u₁‖) * (|c m| * a_lat m) := by ring


private lemma schwinger_shifted_damped_tendsto_zero_grow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (s : G → ℝ)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (n : ℕ) (βs : Fin n → FullChannelIdx4D)
    (ws : Fin n → Fin 4 → ℤ)
    (c : ℕ → ℝ) (hc_zero : Tendsto c atTop (𝓝 0))
    (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      (c m : ℂ) *
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i x U ↦ φ (βs i) m (x + idxSite (cube4 (N_lat m)) (ws i)) U) F_s.1)
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hδ, hR, hsep⟩ := F_s.2
  let u : SpacetimeN n := fun i μ ↦ (ws i μ : ℝ)
  let S₀ : ℝ := SchwartzMap.seminorm ℂ 0 0 F_s.1
  let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
  have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
  have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
  let V_ball : ℝ := (volume K_ball).toReal
  let M_b : ℝ := max 0 (M_shell n βs (δ / 2))
  have hmaj_zero : Tendsto (fun m : ℕ ↦ |c m| * (M_b * V_ball * S₀)) atTop (𝓝 0) := by
    simpa using hc_zero.abs.mul_const (M_b * V_ball * S₀)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_zero)
  have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m * (2 * ‖u‖ + 1) ≤ min (δ / 4) R := by
    have hlim : Tendsto (fun m : ℕ ↦ a_lat m * (2 * ‖u‖ + 1)) atTop (𝓝 0) := by
      simpa using ha_zero.mul_const (2 * ‖u‖ + 1)
    exact hlim.eventually (Iic_mem_nhds (lt_min (by positivity) hR))
  have hev_ir : ∀ᶠ m : ℕ in atTop, 8 * R ≤ (N_lat m : ℝ) * a_lat m :=
    (tendsto_atTop.mp hIR) (8 * R)
  filter_upwards [hev_a, hev_ir, hM_shell n βs (half_pos hδ)] with m hm_a hm_ir hm_sh
  have ha_m_pos : 0 < a_lat m := ha_pos m
  have ha_u_δ : a_lat m * (2 * ‖u‖) ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_left _ _))
  have ha_u_R : a_lat m * (2 * ‖u‖) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith) ha_m_pos.le).trans (hm_a.trans (min_le_right _ _))
  rw [shifted_mixedSchwinger_eq_integral_grow s (β_lat m) (N_lat m) ha_m_pos n
    (fun i ↦ φ (βs i) m) ws F_s.1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hint_g : Integrable (fun z : SpacetimeN n ↦
      ‖F_s.1 (z - a_lat m • u) *
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖) volume := by
    have hi := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
      (a_lat m) n (fun i ↦ φ (βs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • u) F_s.1)
    exact hi.norm.congr (Eventually.of_forall fun _ ↦ rfl)
  have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦ M_b * S₀) volume :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have hint_le : ‖∫ z : SpacetimeN n,
        F_s.1 (z - a_lat m • u) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (βs i) m) z : ℝ) : ℂ)‖ ≤ M_b * V_ball * S₀ := by
    calc ‖∫ z : SpacetimeN n, _‖
        ≤ ∫ z : SpacetimeN n, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : SpacetimeN n, K_ball.indicator (fun _ ↦ M_b * S₀) z := by
          refine integral_mono hint_g hint_ind fun z ↦ ?_
          by_cases hz0 : F_s.1 (z - a_lat m • u) = 0
          · rw [hz0, zero_mul, norm_zero]
            by_cases hzK : z ∈ K_ball
            · rw [Set.indicator_of_mem hzK]
              have hS0 : 0 ≤ S₀ := apply_nonneg _ _
              have hM0 : 0 ≤ M_b := le_max_left 0 _
              positivity
            · rw [Set.indicator_of_notMem hzK]
          · have hz_sb := supp_shifted_in_shell_ball_grow hδ hR hsep ha_m_pos.le
              ha_u_δ ha_u_R hz0
            have hzK : z ∈ K_ball := ballN_subset_closedBall_grow (by positivity) hz_sb.2
            rw [Set.indicator_of_mem hzK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hz_ir : z ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
              (hz_sb.2 i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hcorr_le : |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (βs i) m) z| ≤ M_b :=
              (hm_sh z hz_sb.1 hz_ir).trans (le_max_right 0 _)
            have hsup : ‖F_s.1 (z - a_lat m • u)‖ ≤ S₀ := by
              have hle := SchwartzMap.le_seminorm ℂ 0 0 F_s.1 (z - a_lat m • u)
              rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hle
            have hS0 : 0 ≤ S₀ := apply_nonneg _ _
            calc ‖F_s.1 (z - a_lat m • u)‖ *
                  |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                    (fun i ↦ φ (βs i) m) z|
                ≤ S₀ * M_b := mul_le_mul hsup hcorr_le (abs_nonneg _) hS0
              _ = M_b * S₀ := mul_comm _ _
      _ = M_b * V_ball * S₀ := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]; ring
  exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)

/-- **The reflection asymptotics from shift differences and damped channels, with coefficients
that may grow.** If the reflection defect of every channel is eventually a finite sum of
differences of channel fields under fixed lattice shifts, with coefficients at most `B · g m`,
and of channel fields with coefficients at most `B · g m · a_lat m`, where `1 ≤ g m` and
`g m ^ k * a_lat m → 0` for every `k`, then at every tuple of channels and every off-diagonal
test function the Schwinger functions of the reflected partners less those of the fields tend
to `0`. With `g = 1` this is `hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp` of
root 758. -/
theorem hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : G → ℝ} (hs : Continuous s)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ α m x))
    (θ_sign : FullChannelIdx4D → ℝ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (g : ℕ → ℝ) (hg_one : ∀ m : ℕ, 1 ≤ g m)
    (hg_rate : ∀ k : ℕ, Tendsto (fun m : ℕ ↦ g m ^ k * a_lat m) atTop (𝓝 0))
    (hdecomp : ∀ α : FullChannelIdx4D,
      ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
        (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
        (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (B_dm : Fin k_dm → ℝ)
        (γ_dm : Fin k_dm → FullChannelIdx4D),
        (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r * g m) ∧
        (∀ r : Fin k_dm, ∀ᶠ m : ℕ in atTop, |c_dm r m| ≤ B_dm r * (g m * a_lat m)) ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
            cellRefl0SymPartner (θ_sign α) (φ α m) x U - φ α m x U =
              (∑ r : Fin k_sh,
                c_sh r m * (φ (γ_sh r) m (x + idxSite (cube4 (N_lat m)) (v_sh r)) U -
                  φ (γ_sh r) m x U)) +
              (∑ r : Fin k_dm, c_dm r m * φ (γ_dm r) m x U))
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) F_s.1)
      atTop (𝓝 0) := by
  choose k_sh c_sh B_sh γ_sh v_sh k_dm c_dm B_dm γ_dm hB_sh hB_dm heq_dec
    using fun i : Fin n ↦ hdecomp (αs i)
  let TermIdx (i : Fin n) : Type := Option (Fin (k_sh i) ⊕ Fin (k_dm i))
  let c₀ : ∀ i : Fin n, TermIdx i := fun _ ↦ none
  let termChan (i : Fin n) : TermIdx i → Bool → FullChannelIdx4D
    | none, _ => αs i
    | some (Sum.inl r), _ => γ_sh i r
    | some (Sum.inr r), _ => γ_dm i r
  let termShift (i : Fin n) : TermIdx i → Bool → Fin 4 → ℤ
    | none, _ => 0
    | some (Sum.inl r), true => v_sh i r
    | some (Sum.inl _), false => 0
    | some (Sum.inr _), _ => 0
  let termCoeff (i : Fin n) : TermIdx i → Bool → ℕ → ℝ
    | none, _, _ => 1 / 2
    | some (Sum.inl r), true, m => c_sh i r m
    | some (Sum.inl r), false, m => -c_sh i r m
    | some (Sum.inr r), _, m => (1 / 2) * c_dm i r m
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ lt_of_lt_of_le one_pos (hg_one m)
  have ha_le_one : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 :=
    ha_zero.eventually (Iic_mem_nhds one_pos)
  have hterm_bdd : ∀ (i : Fin n) (t : TermIdx i) (b : Bool),
      ∃ B_t : ℝ, 0 ≤ B_t ∧ ∀ᶠ m : ℕ in atTop, |termCoeff i t b m| ≤ B_t * g m := by
    intro i t b
    rcases t with _ | (r | r)
    · refine ⟨1 / 2, by norm_num, Eventually.of_forall fun m ↦ ?_⟩
      have h1 : |termCoeff i none b m| = 1 / 2 := by norm_num [termCoeff]
      rw [h1]
      linarith [hg_one m]
    · refine ⟨max 0 (B_sh i r), le_max_left _ _, (hB_sh i r).mono fun m hm ↦ ?_⟩
      have hle : B_sh i r * g m ≤ max 0 (B_sh i r) * g m :=
        mul_le_mul_of_nonneg_right (le_max_right 0 _) (hg_pos m).le
      cases b <;> simp only [termCoeff, abs_neg] <;> exact hm.trans hle
    · refine ⟨max 0 (B_dm i r), le_max_left _ _, ?_⟩
      filter_upwards [hB_dm i r, ha_le_one] with m hm ha1
      have h0 : 0 ≤ max 0 (B_dm i r) := le_max_left _ _
      have h3 : 0 ≤ g m * a_lat m := mul_nonneg (hg_pos m).le (ha_pos m).le
      have h2 : g m * a_lat m ≤ g m := by
        have h := mul_le_mul_of_nonneg_left ha1 (hg_pos m).le
        rwa [mul_one] at h
      have h1 : B_dm i r * (g m * a_lat m) ≤ max 0 (B_dm i r) * g m :=
        (mul_le_mul_of_nonneg_right (le_max_right 0 _) h3).trans
          (mul_le_mul_of_nonneg_left h2 h0)
      have h4 : |termCoeff i (some (Sum.inr r)) b m| = 1 / 2 * |c_dm i r m| := by
        simp only [termCoeff, abs_mul]
        norm_num
      rw [h4]
      have h5 : 0 ≤ |c_dm i r m| := abs_nonneg _
      linarith [hm.trans h1]
  have hprod_bdd : ∀ (S : Finset (Fin n)) (c : ∀ i : Fin n, TermIdx i) (b : Fin n → Bool),
      ∃ B_S : ℝ, 0 ≤ B_S ∧
        ∀ᶠ m : ℕ in atTop, |∏ j ∈ S, termCoeff j (c j) (b j) m| ≤ B_S * g m ^ S.card := by
    intro S c b
    induction S using Finset.cons_induction with
    | empty =>
        exact ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩
    | cons j S hj ih =>
        obtain ⟨B₁, hB₁0, h1⟩ := hterm_bdd j (c j) (b j)
        obtain ⟨B₂, hB₂0, h2⟩ := ih
        refine ⟨B₁ * B₂, mul_nonneg hB₁0 hB₂0, ?_⟩
        filter_upwards [h1, h2] with m hm1 hm2
        rw [Finset.prod_cons, abs_mul, Finset.card_cons, pow_succ]
        have h3 : 0 ≤ B₁ * g m := mul_nonneg hB₁0 (hg_pos m).le
        calc |termCoeff j (c j) (b j) m| * |∏ i ∈ S, termCoeff i (c i) (b i) m|
            ≤ (B₁ * g m) * (B₂ * g m ^ S.card) := mul_le_mul hm1 hm2 (abs_nonneg _) h3
          _ = B₁ * B₂ * (g m ^ S.card * g m) := by ring
  let termObs (i : Fin n) (t : TermIdx i) (m : ℕ)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G) : ℝ :=
    termCoeff i t true m *
        φ (termChan i t true) m (x + idxSite (cube4 (N_lat m)) (termShift i t true)) U +
      termCoeff i t false m *
        φ (termChan i t false) m (x + idxSite (cube4 (N_lat m)) (termShift i t false)) U
  have hterm_cont : ∀ (i : Fin n) (t : TermIdx i) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (termObs i t m x) := fun i t m x ↦
    (continuous_const.mul (hφ_cont _ m _)).add (continuous_const.mul (hφ_cont _ m _))
  have hbranch_zero : ∀ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) F_s.1)
        atTop (𝓝 0) := by
    intro c hc
    have hc_ne : c ≠ c₀ := Finset.ne_of_mem_erase hc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
    dsimp only [c₀] at hi₀
    let SpecB : Type := {b : Fin n → Bool // b i₀ = false}
    have hspec_exp : ∀ m : ℕ,
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) F_s.1 =
        ∑ sb : SpecB,
          latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
              i₀ (termObs i₀ (c i₀) m)) F_s.1 := by
      intro m
      have hcorr_sum : ∀ y : SpacetimeN n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ termObs i (c i) m) y =
          ∑ sb : SpecB,
            latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (Function.update
                (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
                i₀ (termObs i₀ (c i₀) m)) y := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        let σ := fun i : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)
        have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ i : Fin n, termObs i (c i) m (σ i) U) =
            fun U ↦ ∑ sb : SpecB, ∏ i : Fin n,
              Function.update
                (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (c i₀) m) i (σ i) U := by
          funext U
          let g_all : Fin n → Bool → ℝ := fun i b ↦
            if i = i₀ then (if b then 0 else termObs i₀ (c i₀) m (σ i₀) U)
            else termCoeff i (c i) b m *
              φ (termChan i (c i) b) m
                (σ i + idxSite (cube4 (N_lat m)) (termShift i (c i) b)) U
          have h1 : (∏ i : Fin n, termObs i (c i) m (σ i) U) =
              ∏ i : Fin n, ∑ b : Bool, g_all i b := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_bool]
            by_cases hi : i = i₀
            · subst hi; simp [g_all]
            · simp [g_all, hi, termObs]
          rw [h1, Fintype.prod_sum]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun b : Fin n → Bool ↦ b i₀ = false)]
          have htrue0 : (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ ¬ b i₀ =
            false),
              ∏ i : Fin n, g_all i (b i)) = 0 := by
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            have hbt : b i₀ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hb).2
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            simp [g_all, hbt]
          rw [htrue0, add_zero]
          have hbij : (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ b i₀ = false),
              ∏ i : Fin n, g_all i (b i)) =
              ∑ sb : SpecB, ∏ i : Fin n, g_all i (sb.1 i) := by
            refine Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_filter.mp hb).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun sb _ ↦ ⟨sb.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sb.2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]
          refine Finset.sum_congr rfl fun sb _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hi : i = i₀
          · subst hi; simp [g_all, sb.2]
          · simp [g_all, hi]
        rw [hpt, Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ _]
        intro sb _
        refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
        by_cases hi : i = i₀
        · rw [hi, Function.update_self]; exact hterm_cont i₀ (c i₀) m _
        · rw [Function.update_of_ne hi]
          exact continuous_const.mul (hφ_cont _ m _)
      rw [latticeMixedSchwinger_apply_siteCorr]
      have hpt_int : (fun x : SpacetimeN n ↦
          F_s.1 x * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ termObs i (c i) m) x : ℝ) : ℂ)) =
          fun x ↦ ∑ sb : SpecB, F_s.1 x *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (Function.update
                (fun j z W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (z + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (c i₀) m)) x : ℝ) : ℂ) :=
        funext fun x ↦ by rw [hcorr_sum x]; push_cast; rw [Finset.mul_sum]
      rw [hpt_int, integral_finsetSum Finset.univ fun sb _ ↦
        integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m)) (a_lat m) n _
          F_s.1]
      exact Finset.sum_congr rfl fun sb _ ↦ (latticeMixedSchwinger_apply_siteCorr _ _ _ _ _ _
        _).symm
    simp_rw [hspec_exp]
    suffices hsb_zero : ∀ sb ∈ (Finset.univ : Finset SpecB),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
              i₀ (termObs i₀ (c i₀) m)) F_s.1)
          atTop (𝓝 0) by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset SpecB) hsb_zero
    intro sb _
    obtain ⟨B_sp, _, hB_sp⟩ := hprod_bdd (Finset.univ.erase i₀) c sb.1
    let c_spec : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.univ.erase i₀, termCoeff j (c j) (sb.1
      j) m
    rcases hci : c i₀ with _ | (r | r)
    · exact absurd hci hi₀
    · let βs_sb : Fin n → FullChannelIdx4D :=
        Function.update (fun j ↦ termChan j (c j) (sb.1 j)) i₀ (γ_sh i₀ r)
      let ws₁ : Fin n → Fin 4 → ℤ :=
        Function.update (fun j ↦ termShift j (c j) (sb.1 j)) i₀ (v_sh i₀ r)
      let ws₂ : Fin n → Fin 4 → ℤ :=
        Function.update (fun j ↦ termShift j (c j) (sb.1 j)) i₀ 0
      let c_tot : ℕ → ℝ := fun m ↦ c_spec m * c_sh i₀ r m
      have hc_tot_rate : Tendsto (fun m : ℕ ↦ |c_tot m| * a_lat m) atTop (𝓝 0) := by
        have hmaj := (hg_rate ((Finset.univ.erase i₀).card + 1)).const_mul
          (B_sp * max 0 (B_sh i₀ r))
        rw [mul_zero] at hmaj
        refine squeeze_zero' (Eventually.of_forall fun m ↦
          mul_nonneg (abs_nonneg _) (ha_pos m).le) ?_ hmaj
        filter_upwards [hB_sp, hB_sh i₀ r] with m hm1 hm2
        dsimp only [c_tot, c_spec]
        rw [abs_mul]
        have h2 : |c_sh i₀ r m| ≤ max 0 (B_sh i₀ r) * g m :=
          hm2.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) (hg_pos m).le)
        have h3 : 0 ≤ B_sp * g m ^ (Finset.univ.erase i₀).card :=
          (abs_nonneg _).trans hm1
        have h5 := mul_le_mul_of_nonneg_right (mul_le_mul hm1 h2 (abs_nonneg _) h3)
          (ha_pos m).le
        refine h5.trans (le_of_eq ?_)
        rw [pow_succ]
        ring
      have hlim := schwinger_shifted_diff_tendsto_zero_grow N_lat a_lat β_lat ha_pos ha_zero hIR
        s φ M_shell hM_shell n βs_sb ws₁ ws₂ c_tot hc_tot_rate F_s
      refine hlim.congr fun m ↦ ?_
      have hcorr_eq : ∀ y : SpacetimeN n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
              i₀ (termObs i₀ (c i₀) m)) y =
          c_tot m * (latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₁ j)) U) y -
            latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₂ j)) U) y) := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        let σ := fun j : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y j)
        have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ j : Fin n, Function.update
              (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
              i₀ (termObs i₀ (c i₀) m) j (σ j) U) =
            fun U ↦ c_tot m *
                (∏ j : Fin n, φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U) -
              c_tot m *
                (∏ j : Fin n, φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U)
                  := by
          funext U
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            Function.update_self, hci]
          have her1 : (∏ j ∈ Finset.univ.erase i₀,
              Function.update
                (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (some (Sum.inl r)) m) j (σ j) U) =
              c_spec m * ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U := by
            have hcongr : (∏ j ∈ Finset.univ.erase i₀,
                Function.update
                  (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                    φ (termChan j (c j) (sb.1 j)) m
                      (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                  i₀ (termObs i₀ (some (Sum.inl r)) m) j (σ j) U) =
                ∏ j ∈ Finset.univ.erase i₀, (termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U) :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hcongr, Finset.prod_mul_distrib]
          have her_w1 : (∏ j ∈ Finset.univ.erase i₀,
              φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U) =
              ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U :=
            Finset.prod_congr rfl fun j hj ↦ by
              dsimp only [βs_sb, ws₁]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have her_w2 : (∏ j ∈ Finset.univ.erase i₀,
              φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U) =
              ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U :=
            Finset.prod_congr rfl fun j hj ↦ by
              dsimp only [βs_sb, ws₂]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [her1,
            ← Finset.mul_prod_erase Finset.univ
              (fun j ↦ φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U)
              (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun j ↦ φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U)
              (Finset.mem_univ i₀),
            her_w1, her_w2]
          dsimp only [termObs, termCoeff, termChan, termShift, βs_sb, ws₁, ws₂, c_tot]
          rw [Function.update_self, Function.update_self, Function.update_self]
          ring
        have h1_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            c_tot m * ∏ j : Fin n, φ (βs_sb j) m
              (σ j + idxSite (cube4 (N_lat m)) (ws₁ j)) U) :=
          continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦ hφ_cont _ m _)
        have h2_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            c_tot m * ∏ j : Fin n, φ (βs_sb j) m
              (σ j + idxSite (cube4 (N_lat m)) (ws₂ j)) U) :=
          continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦ hφ_cont _ m _)
        rw [hpt,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs (β_lat m) (cube4 (N_lat m))
            h1_c h2_c,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ← mul_sub]
      have hi1 := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
        (a_lat m) n (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₁ j)) U)
          F_s.1
      have hi2 := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
        (a_lat m) n (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₂ j)) U)
          F_s.1
      rw [hci] at hcorr_eq
      rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
        latticeMixedSchwinger_apply_siteCorr, ← integral_sub hi1 hi2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hcorr_eq y]
      push_cast; ring
    · let βs_sb : Fin n → FullChannelIdx4D :=
        Function.update (fun j ↦ termChan j (c j) (sb.1 j)) i₀ (γ_dm i₀ r)
      let ws₀ : Fin n → Fin 4 → ℤ :=
        Function.update (fun j ↦ termShift j (c j) (sb.1 j)) i₀ 0
      let c_tot : ℕ → ℝ := fun m ↦ c_spec m * c_dm i₀ r m
      have hc_tot_zero : Tendsto c_tot atTop (𝓝 0) := by
        have hmaj := (hg_rate ((Finset.univ.erase i₀).card + 1)).const_mul
          (B_sp * max 0 (B_dm i₀ r))
        rw [mul_zero] at hmaj
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
        filter_upwards [hB_sp, hB_dm i₀ r] with m hm1 hm2
        dsimp only [c_tot, c_spec]
        rw [Real.norm_eq_abs, abs_mul]
        have h0 : 0 ≤ g m * a_lat m := mul_nonneg (hg_pos m).le (ha_pos m).le
        have h2 : |c_dm i₀ r m| ≤ max 0 (B_dm i₀ r) * (g m * a_lat m) :=
          hm2.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) h0)
        have h3 : 0 ≤ B_sp * g m ^ (Finset.univ.erase i₀).card :=
          (abs_nonneg _).trans hm1
        refine (mul_le_mul hm1 h2 (abs_nonneg _) h3).trans (le_of_eq ?_)
        rw [pow_succ]
        ring
      have hlim := schwinger_shifted_damped_tendsto_zero_grow N_lat a_lat β_lat ha_pos ha_zero
        hIR s φ M_shell hM_shell n βs_sb ws₀ c_tot hc_tot_zero F_s
      refine hlim.congr fun m ↦ ?_
      have hcorr_eq : ∀ y : SpacetimeN n,
          latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (Function.update
              (fun j x U ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U)
              i₀ (termObs i₀ (c i₀) m)) y =
          c_tot m * latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun j x U ↦ φ (βs_sb j) m (x + idxSite (cube4 (N_lat m)) (ws₀ j)) U) y := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        let σ := fun j : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y j)
        have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
            ∏ j : Fin n, Function.update
              (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                φ (termChan j (c j) (sb.1 j)) m
                  (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
              i₀ (termObs i₀ (c i₀) m) j (σ j) U) =
            fun U ↦ c_tot m *
              ∏ j : Fin n, φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₀ j)) U := by
          funext U
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            Function.update_self, hci]
          have her1 : (∏ j ∈ Finset.univ.erase i₀,
              Function.update
                (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                i₀ (termObs i₀ (some (Sum.inr r)) m) j (σ j) U) =
              c_spec m * ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U := by
            have hcongr : (∏ j ∈ Finset.univ.erase i₀,
                Function.update
                  (fun j x W ↦ termCoeff j (c j) (sb.1 j) m *
                    φ (termChan j (c j) (sb.1 j)) m
                      (x + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) W)
                  i₀ (termObs i₀ (some (Sum.inr r)) m) j (σ j) U) =
                ∏ j ∈ Finset.univ.erase i₀, (termCoeff j (c j) (sb.1 j) m *
                  φ (termChan j (c j) (sb.1 j)) m
                    (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U) :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hcongr, Finset.prod_mul_distrib]
          have her_w0 : (∏ j ∈ Finset.univ.erase i₀,
              φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₀ j)) U) =
              ∏ j ∈ Finset.univ.erase i₀,
                φ (termChan j (c j) (sb.1 j)) m
                  (σ j + idxSite (cube4 (N_lat m)) (termShift j (c j) (sb.1 j))) U :=
            Finset.prod_congr rfl fun j hj ↦ by
              dsimp only [βs_sb, ws₀]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [her1,
            ← Finset.mul_prod_erase Finset.univ
              (fun j ↦ φ (βs_sb j) m (σ j + idxSite (cube4 (N_lat m)) (ws₀ j)) U)
              (Finset.mem_univ i₀),
            her_w0]
          dsimp only [termObs, termCoeff, termChan, termShift, βs_sb, ws₀, c_tot]
          rw [Function.update_self, Function.update_self]
          ring
        rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
      rw [hci] at hcorr_eq
      rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hcorr_eq y]
      push_cast; ring
  have hsum_zero : Tendsto (fun m : ℕ ↦
      ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) F_s.1)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum ((Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀) hbranch_zero
  refine hsum_zero.congr' ?_
  filter_upwards [Filter.eventually_all.mpr heq_dec] with m hm_dec
  have hidx0 : idxSite (cube4 (N_lat m)) 0 = 0 := funext fun _ ↦ by simp [idxSite]
  have hslot_eq : ∀ (i : Fin n) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m) x U =
        ∑ t : TermIdx i, termObs i t m x U := by
    intro i x U
    have hd := hm_dec i x U
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hnone : termObs i none m x U = φ (αs i) m x U := by
      dsimp only [termObs, termCoeff, termChan, termShift]
      rw [hidx0, add_zero]
      ring
    have hinl : ∀ r : Fin (k_sh i),
        termObs i (some (Sum.inl r)) m x U =
          c_sh i r m * (φ (γ_sh i r) m (x + idxSite (cube4 (N_lat m)) (v_sh i r)) U -
            φ (γ_sh i r) m x U) := fun r ↦ by
      dsimp only [termObs, termCoeff, termChan, termShift]
      rw [hidx0, add_zero]
      ring
    have hinr : ∀ r : Fin (k_dm i),
        termObs i (some (Sum.inr r)) m x U =
          c_dm i r m * φ (γ_dm i r) m x U := fun r ↦ by
      dsimp only [termObs, termCoeff, termChan, termShift]
      rw [hidx0, add_zero]
      ring
    simp_rw [hnone, hinl, hinr]
    linarith
  have hc0_eq : (fun i : Fin n ↦ termObs i (c₀ i) m) = fun i ↦ φ (αs i) m := by
    funext i x U
    dsimp only [c₀, termObs, termCoeff, termChan, termShift]
    rw [hidx0, add_zero]
    ring
  have hcorr_diff : ∀ y : SpacetimeN n,
      latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y -
        latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y =
      ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
        latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) y := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let σ := fun i : Fin n ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)
    have hpt : (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin n, cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m) (σ i) U) =
        fun U ↦ (∏ i : Fin n, φ (αs i) m (σ i) U) +
          ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
            ∏ i : Fin n, termObs i (c i) m (σ i) U := by
      funext U
      simp_rw [hslot_eq _ _ U]
      rw [Fintype.prod_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ congrFun (congrFun (congrFun hc0_eq i) (σ i)) U
    have h1_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin n, φ (αs i) m (σ i) U) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (αs i) m _
    have h2_c : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
          ∏ i : Fin n, termObs i (c i) m (σ i) U) :=
      continuous_finsetSum _ fun c _ ↦
        continuous_finsetProd Finset.univ fun i _ ↦ hterm_cont i (c i) m _
    rw [hpt,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs (β_lat m) (cube4 (N_lat m)) h1_c h2_c,
      add_sub_cancel_left,
      Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) _ _
        (fun c _ ↦ continuous_finsetProd Finset.univ fun i _ ↦ hterm_cont i (c i) m _)]
  have hi_part := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1
  have hi_orig := integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m))
    (a_lat m) n (fun i ↦ φ (αs i) m) F_s.1
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
    ← integral_sub hi_part hi_orig]
  have hpt_int : (fun y : SpacetimeN n ↦
      F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y : ℝ) : ℂ) -
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y : ℝ) : ℂ)) =
      fun y ↦ ∑ c ∈ (Finset.univ : Finset (∀ i : Fin n, TermIdx i)).erase c₀,
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ termObs i (c i) m) y : ℝ) : ℂ) :=
    funext fun y ↦ by
      rw [← mul_sub, ← Complex.ofReal_sub, hcorr_diff y]
      push_cast; rw [Finset.mul_sum]
  rw [hpt_int, integral_finsetSum _ fun c _ ↦
    integrable_schwartz_mul_mixedSiteCorr_grow s (β_lat m) (cube4 (N_lat m)) (a_lat m) n _ F_s.1]
  exact (Finset.sum_congr rfl fun c _ ↦
    (latticeMixedSchwinger_apply_siteCorr _ _ _ _ _ _ _).symm).symm

end

end Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D
