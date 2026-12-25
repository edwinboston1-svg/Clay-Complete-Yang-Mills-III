/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RowsOfTheTowerWithFourKindsAtTheTwoTagsOfTheDifferenceOfCurvatureComponents4D
import Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D

/-!
# The third floor of the tower with four kinds from the pair of the difference field, and its state

Namespace `Aperanton.ThirdFloorOfTheFourKindTower4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The tower with four-kind curvature rows `withFourKindRows` (root 2553), the centred tower
`freeBaseRenorm4D` with its raw fields `idcRawField`, the reflected two-point functions
`latticeMixedSchwinger` at the reflected pair `reflPairOffDiag` of a time-positive test
function, the lattice field `ivfsWeylCurvDiff` (the difference of two raw curvature
components), and the first member of conjunct 43 of the tower statement in the form of root
693 (`identityCover_weyl_excited_of_reflPair_diff_pos`).

## What it proves

* `fourKindTower_curvDiff_floor_on_ymExpect4D`: for the tower with the four-kind rows on ANY
  tower `T`, along a two-loop schedule and at any couplings `β_sc` of the measure: IF at all
  large rungs, at every pair of the support of the reflected pair of a time-positive test
  function, `c_w ≤ ζW_m² a_m⁻⁸` times minus the mean of the product of the difference field at
  the cells of the two points, THEN the reflected two-point function of the difference of the
  centred curvature channels `(0, 1, 2, 3)` and `(0, 2, 3, 1)` has the floor `c_w (∫ f)²` at
  all large rungs, for every sign function that is `-1` at the tag `(0, 1, 2, 3)`.
* `fourKindTower_weyl_excited_of_curvDiff_pair`: under the same hypothesis at the couplings
  of the schedule, at every lattice limit of the mixed Schwinger functions of the centred
  tower there is a curvature channel whose state is orthogonal to the vacuum and outside the
  span of the scalar, the pseudoscalar and the sixteen stress states: the first member of
  conjunct 43 of the tower statement, for the tower with four kinds.

## Why

Root 946 types the floor of the difference field for the canonical tower with the factor
`a_m⁻⁸` alone; at that scale the pair of the difference field tends to zero along the schedule
(argued; `proofplan_1219/hb/tower_1224/CLAUSES.md`, section 14). Here the floor carries the
factor `ζW_m²` of the fourth kind, by the row identity of root 2554: the difference of the two
channels is `a⁻⁴ ζW` times the difference field less a constant, and the constant drops out of
the centred fields.

## The controls

The hypothesis is the pair of the bare lattice field with one explicit factor; with `ζW = 1`
and `T` the canonical tower it is the hypothesis `hfull_lo 2` of root 946 with `c_w = 2 c`.
The sign of the tag `(0, 1, 2, 3)` is `-1` (one time index), and the hypothesis asks MINUS the
mean of the product: the pair of the difference field is negative on the axis `0` (root 2542).

## The field it works towards

The tower statement at the class with growth (the argument `hfb` of the end theorems,
retyped): the first member of its conjunct 43, FROM the pair of the difference field with the
factor of the fourth kind. That pair at the rungs of the schedule is a hypothesis here; its
floor from the law of root 2542 and a carry is not in this module. It concludes no clause of
the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.ThirdFloorOfTheFourKindTower4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open scoped InnerProductSpace
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.RowsOfTheFourKindTowerAtTheDifferenceTags4D

noncomputable section

local instance fkTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-! ## Section 1: the reflected pair of a scaled field as an integral of its pair -/

/-- The reflected two-point function of a field `S ψ` at a test function with real values is
the integral of `S²` times the pair of `ψ` at the cells of the two points (the lemma of root
946, copied: it is private there). -/
private lemma neg_latticeMixedSchwinger_scaled_two_re_eq_and_integrable_fk
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (a S : ℝ)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (F : SchwartzMap (SpacetimeN 2) ℂ)
    (hF_im : ∀ x : SpacetimeN 2, (F x).im = 0) :
    (-1 : ℝ) * (latticeMixedSchwinger s β (cube4 M) a 2
        ![fun y W ↦ S * ψ y W, fun y W ↦ S * ψ y W] F).re =
      (∫ x : SpacetimeN 2,
        (S ^ 2 * (-ymExpect4D G s β (cube4 M)
          (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
            ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U))) * (F x).re) ∧
    Integrable (fun x : SpacetimeN 2 ↦
      (S ^ 2 * (-ymExpect4D G s β (cube4 M)
        (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
          ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U))) * (F x).re) volume := by
  let φs : Fin 2 → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ :=
    ![fun y W ↦ S * ψ y W, fun y W ↦ S * ψ y W]
  have hcorr : ∀ x : SpacetimeN 2,
      -(latticeMixedSiteCorr s β (cube4 M) a 2 φs x) =
      S ^ 2 * (-ymExpect4D G s β (cube4 M)
        (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
          ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U)) := fun x ↦ by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have hφ0 : φs 0 = fun y W ↦ S * ψ y W := rfl
    have hφ1 : φs 1 = fun y W ↦ S * ψ y W := rfl
    have hfn : (fun U ↦ ∏ i : Fin 2, φs i (idxSite (cube4 M) (cellIdx a 2 x i)) U) =
        fun U ↦ S ^ 2 *
          (ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
            ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U) := funext fun _ ↦ by
      rw [Fin.prod_univ_two, hφ0, hφ1]; ring
    rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    ring
  refine ⟨?_, ?_⟩
  · change (-1 : ℝ) * (latticeMixedSchwinger s β (cube4 M) a 2 φs F).re = _
    rw [latticeMixedSchwinger_apply_siteCorr]
    have hfn : (fun x : SpacetimeN 2 ↦
          F x * ((latticeMixedSiteCorr s β (cube4 M) a 2 φs x : ℝ) : ℂ)) =
        fun x : SpacetimeN 2 ↦
          (((latticeMixedSiteCorr s β (cube4 M) a 2 φs x * (F x).re : ℝ)) : ℂ) := by
      funext x
      apply Complex.ext
      · simp [mul_comm]
      · simp [hF_im x]
    rw [hfn, integral_complex_ofReal, Complex.ofReal_re, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hneg_eq : (-1 : ℝ) * (latticeMixedSiteCorr s β (cube4 M) a 2 φs x * (F x).re) =
        (-(latticeMixedSiteCorr s β (cube4 M) a 2 φs x)) * (F x).re := by ring
    rw [hneg_eq, hcorr x]
  · have hFre : Integrable (fun x : SpacetimeN 2 ↦ (F x).re) volume :=
      Complex.reCLM.integrable_comp (F.integrable (μ := volume))
    have hmaj : Integrable (fun x : SpacetimeN 2 ↦
        latticeMixedSiteCorrBound s β (cube4 M) 2 φs * ‖(F x).re‖) volume :=
      hFre.norm.const_mul (latticeMixedSiteCorrBound s β (cube4 M) 2 φs)
    have hint0 : Integrable (fun x : SpacetimeN 2 ↦
        (-(latticeMixedSiteCorr s β (cube4 M) a 2 φs x)) * (F x).re) volume := by
      refine hmaj.mono'
        ((measurable_latticeMixedSiteCorr s β (cube4 M) a 2 φs).neg.aestronglyMeasurable.mul
          hFre.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, ← Real.norm_eq_abs ((F x).re)]
      exact mul_le_mul_of_nonneg_right
        (abs_latticeMixedSiteCorr_le s β (cube4 M) a 2 φs x) (norm_nonneg _)
    exact hint0.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [hcorr x])

/-- If `p = a⁴ F₁`, `q = a⁴ F₂` and `F₁ - F₂ = a⁻⁴ z X` with `a ≠ 0`, then `p - q = z X`. -/
private lemma fk_scale_cancel {a z p q F₁ F₂ X : ℝ} (ha : a ≠ 0)
    (h1 : p = a ^ 4 * F₁) (h2 : q = a ^ 4 * F₂) (h3 : F₁ - F₂ = a⁻¹ ^ 4 * z * X) :
    p - q = z * X := by
  have hc : a ^ 4 * a⁻¹ ^ 4 = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 ha)]
  linear_combination h1 - h2 + a ^ 4 * h3 + (z * X) * hc

/-! ## Section 2: the third floor for the tower with four-kind rows -/

/-- The curvature channel `(i, j, k, l)` of the centred tower with four-kind rows on `T`, on
the tori and couplings of a two-loop schedule. -/
private def fkObs {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (T : CurvatureRenormTower4D) (ζs ζp ζT ζW : ℕ → ℝ)
    (hW : ∀ m : ℕ, 0 < ζW m) (i j k l : Fin 4) (m : ℕ)
    (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) : ℝ :=
  latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ)
      (withFourKindRows T (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW))
    (Sum.inl (.curvQuad i j k l)) m y W

/-- **THE THIRD FLOOR FOR THE TOWER WITH FOUR-KIND ROWS, FROM THE PAIR OF THE DIFFERENCE
FIELD.** For the tower with the four-kind rows on any tower `T`, on a two-loop schedule: if at
all large rungs, at every pair of the support of the reflected pair of a time-positive test
function, `c_w ≤ ζW_m² a_m⁻⁸` times minus the mean of the product of the difference field
`ivfsWeylCurvDiff` at the cells of the two points, then the reflected two-point function of
the difference of the centred curvature channels `(0, 1, 2, 3)` and `(0, 2, 3, 1)` has the
floor `c_w (∫ f)²` at all large rungs, for every sign function that is `-1` at the tag
`(0, 1, 2, 3)`. -/
theorem fourKindTower_curvDiff_floor_on_ymExpect4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf c_w : ℝ} (hℓ : 0 < ℓ_conf) (hc_w : 0 < c_w)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ : θ_sign (embedTag4D (.curvQuad 0 1 2 3)) = -1)
    (B_w : TimePositiveSchwartz4D)
    (hw_pt : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B_w.R B_w.hR B_w.t₀ B_w.ht₀ B_w.f B_w.hf_bdd B_w.hf_pos).1 x ≠ 0 →
      c_w ≤
        (ζW m) ^ 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U))) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let b_fk := withFourKindRows T a_lat ζs ζp ζT ζW
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW
    let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_fk
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
    0 < c_w * ((∫ v : Spacetime4, B_w.f v).re) ^ 2 ∧
    (∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := a_lat m
      let φ₁ := centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
      let φ₂ := centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
      let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
        fun x U ↦ φ₁ x U - φ₂ x U
      c_w * ((∫ v : Spacetime4, B_w.f v).re) ^ 2 ≤
        θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
            ![φ_diff, φ_diff]
            (reflPairOffDiag B_w.R B_w.hR B_w.t₀ B_w.ht₀ B_w.f
              B_w.hf_bdd B_w.hf_pos).1).re) := by
  intro a_lat b_fk base_rl ψ_sc
  have ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  obtain ⟨hbare, _⟩ := canonicalReflWired_threeFloor_obs_and_zero_mean F_sc L F_faith
    hplaq hℓ M₁ β_cross δβ β_sc K
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) b_fk
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat j) (twoLoopBetaSchedule G L β_cross δβ j)
      (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  refine ⟨mul_pos hc_w (sq_pos_of_pos B_w.hf_int_pos), ?_⟩
  set P := (reflPairOffDiag B_w.R B_w.hR B_w.t₀ B_w.ht₀ B_w.f B_w.hf_bdd B_w.hf_pos).1
  have hP_nn : ∀ x : SpacetimeN 2, 0 ≤ (P x).re := fun x ↦ by
    dsimp only [P]; rw [reflPair_apply]
    have h0 : (B_w.f (timeReflEquiv4 (x 0))).im = 0 := B_w.hf_im _
    have h1 : (B_w.f (x 1)).im = 0 := B_w.hf_im _
    have hc0 : (starRingEnd ℂ) (B_w.f (timeReflEquiv4 (x 0))) =
        B_w.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
    rw [hc0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
    exact mul_nonneg (B_w.hf_re_nonneg _) (B_w.hf_re_nonneg _)
  have hP_im : ∀ x : SpacetimeN 2, (P x).im = 0 := fun x ↦ by
    dsimp only [P]; rw [reflPair_apply]
    have h0 : (B_w.f (timeReflEquiv4 (x 0))).im = 0 := B_w.hf_im _
    have h1 : (B_w.f (x 1)).im = 0 := B_w.hf_im _
    have hc0 : (starRingEnd ℂ) (B_w.f (timeReflEquiv4 (x 0))) =
        B_w.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
    rw [hc0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
  have hP_int : (∫ x : SpacetimeN 2, (P x).re) =
      ((∫ v : Spacetime4, B_w.f v).re) ^ 2 := by
    have h1 := integral_reflPair B_w.R B_w.hR B_w.t₀ B_w.ht₀ B_w.f
      B_w.hf_bdd B_w.hf_pos
    have hre := congrArg Complex.re h1
    have hre_comm := (Complex.reCLM.integral_comp_comm (P.integrable (μ := volume))).symm
    change (∫ x : SpacetimeN 2, P x).re = ∫ x : SpacetimeN 2, (P x).re at hre_comm
    rw [← hre_comm, hre]
    have hfim : (∫ v : Spacetime4, B_w.f v).im = 0 := by
      have hc := (Complex.imCLM.integral_comp_comm (B_w.f.integrable (μ := volume))).symm
      change (∫ v : Spacetime4, B_w.f v).im = ∫ v : Spacetime4, (B_w.f v).im at hc
      rw [hc]; simp [B_w.hf_im]
    have hfc : (starRingEnd ℂ) (∫ v : Spacetime4, B_w.f v) =
        ∫ v : Spacetime4, B_w.f v := Complex.conj_eq_iff_im.mpr hfim
    rw [hfc, Complex.mul_re, hfim, mul_zero, sub_zero, sq]
  filter_upwards [Filter.eventually_ge_atTop
      (idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 1 2 3))),
    Filter.eventually_ge_atTop
      (idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 2 3 1))), hw_pt]
    with m hsw1 hsw2 hm_pt
  intro M_m a_m φ₁ φ₂ φ_diff
  have ha_ne : a_m ≠ 0 := (ha_pos m).ne'
  have hraw : ∀ (i j k l : Fin 4),
      idcSwitchLevel base_rl (embedTag4D (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 M_m)) (W : Link4D (cube4 M_m) → G),
        ψ_sc (embedTag4D (.curvQuad i j k l)) m y W =
          a_m ^ 4 * fkObs L F_faith hℓ M₁ β_cross δβ K T ζs ζp ζT ζW hW i j k l m y W := by
    intro i j k l hsw y W
    dsimp only [ψ_sc, base_rl, freeBaseRenorm4D]
    unfold idcRawField
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw h, hrl.1]
    rfl
  have hobs : ∀ (y : Site4D (cube4 M_m)) (W : Link4D (cube4 M_m) → G),
      fkObs L F_faith hℓ M₁ β_cross δβ K T ζs ζp ζT ζW hW 0 1 2 3 m y W -
        fkObs L F_faith hℓ M₁ β_cross δβ K T ζs ζp ζT ζW hW 0 2 3 1 m y W =
      a_m⁻¹ ^ 4 * ζW m *
        (centredCurvArray L.carrier (twoLoopBetaSchedule G L β_cross δβ m) y W 0 1 2 3 -
          centredCurvArray L.carrier (twoLoopBetaSchedule G L β_cross δβ m) y W 0 2 3 1) :=
    fun y W ↦ curvQuad_channel_diff_withFourKindRows L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
      T (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW m y W
  obtain ⟨c₀, hΔ⟩ : ∃ c₀ : ℝ, ∀ (y : Site4D (cube4 M_m)) (W : Link4D (cube4 M_m) → G),
      ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m y W -
        ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m y W =
        ζW m * (ivfsWeylCurvDiff L.carrier.rep y W - c₀) := by
    refine ⟨fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 M_m) (latticeCurvQuadRaw L.carrier.rep 0 1 2 3) -
      fieldMean L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 M_m) (latticeCurvQuadRaw L.carrier.rep 0 2 3 1), fun y W ↦ ?_⟩
    have h := fk_scale_cancel ha_ne (hraw 0 1 2 3 hsw1 y W) (hraw 0 2 3 1 hsw2 y W)
      (hobs y W)
    unfold centredCurvArray at h
    unfold ivfsWeylCurvDiff
    linear_combination h
  have hcont : ∀ i j k l : Fin 4,
      Continuous (ψ_sc (embedTag4D (.curvQuad i j k l)) m (0 : Site4D (cube4 M_m))) :=
    fun i j k l ↦ (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
      canonicalReflWiredPUV (embedTag4D (.curvQuad i j k l)) m).1 0
  have hD0 : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
      (ivfsWeylCurvDiff L.carrier.rep (0 : Site4D (cube4 M_m))) = 0 := by
    have h := (hbare M_m (β_sc m) 2).2.2.2.1
    rw [hplaq]
    exact h
  have hDcont : Continuous (ivfsWeylCurvDiff L.carrier.rep (0 : Site4D (cube4 M_m))) :=
    (hbare M_m (β_sc m) 2).1 0
  have hmean : fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m) -
      fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m) = ζW m * (0 - c₀) := by
    unfold fieldMean
    rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G F_sc.continuous_wilsonPlaq
      (β_sc m) (cube4 M_m) (hcont 0 1 2 3) (hcont 0 2 3 1)]
    have hfun : (fun U : Link4D (cube4 M_m) → G ↦
          ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m 0 U -
            ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m 0 U) =
        fun U ↦ ζW m * (ivfsWeylCurvDiff L.carrier.rep (0 : Site4D (cube4 M_m)) U - c₀) :=
      funext fun U ↦ hΔ 0 U
    rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G F_sc.continuous_wilsonPlaq
        (β_sc m) (cube4 M_m) hDcont continuous_const, hD0,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G F_sc.continuous_wilsonPlaq
        (β_sc m) (cube4 M_m) c₀]
  have hφ : φ_diff = fun y W ↦ (ζW m * a_m⁻¹ ^ 4) * ivfsWeylCurvDiff L.carrier.rep y W := by
    funext y W
    dsimp only [φ_diff, φ₁, φ₂]
    have hp : ∀ i j k l : Fin 4, canonicalReflWiredPUV (embedTag4D (.curvQuad i j k l)) = 4 :=
      fun _ _ _ _ ↦ rfl
    rw [hp, hp, one_mul]
    change a_m⁻¹ ^ 4 * (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m y W -
        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)) -
      a_m⁻¹ ^ 4 * (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m y W -
        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)) = _
    have hΔy := hΔ y W
    linear_combination (a_m⁻¹ ^ 4) * hΔy - (a_m⁻¹ ^ 4) * hmean
  rw [hθ, hφ]
  set S_m : ℝ := ζW m * a_m⁻¹ ^ 4
  obtain ⟨hsw_eq, hi_hi⟩ := neg_latticeMixedSchwinger_scaled_two_re_eq_and_integrable_fk
    F_sc.wilsonPlaq (β_sc m) (M := M_m) a_m S_m
    (ivfsWeylCurvDiff L.carrier.rep) P hP_im
  rw [hsw_eq, ← hP_int, ← integral_const_mul]
  have hi_lo : Integrable (fun x : SpacetimeN 2 ↦ c_w * (P x).re) volume :=
    (Complex.reCLM.integrable_comp (P.integrable (μ := volume))).const_mul c_w
  refine integral_mono hi_lo hi_hi fun x ↦ ?_
  by_cases hx : P x = 0
  · simp [hx]
  · refine mul_le_mul_of_nonneg_right ?_ (hP_nn x)
    have hpt := hm_pt x hx
    have hS : S_m ^ 2 = (ζW m) ^ 2 * a_m⁻¹ ^ 8 := by
      dsimp only [S_m]
      ring
    rw [hS]
    exact hpt

/-! ## Section 3: the first member of conjunct 43 for the tower with four-kind rows -/

/-- **A CURVATURE STATE OUTSIDE THE SPAN OF THE SCALAR, THE PSEUDOSCALAR AND THE STRESS STATES,
FOR THE TOWER WITH FOUR-KIND ROWS, FROM THE PAIR OF THE DIFFERENCE FIELD.** Along a two-loop
schedule, for the tower with the four-kind rows on any tower `T`: if at all large rungs, at
every pair of the support of the reflected pair of a time-positive test function,
`c_w ≤ ζW_m² a_m⁻⁸` times minus the mean of the product of the difference field at the cells
of the two points, then at every lattice limit of the mixed Schwinger functions of the centred
tower there is a curvature channel whose state is orthogonal to the vacuum and outside the
span of the states of the scalar, the pseudoscalar and the sixteen stress channels: the first
member of conjunct 43 of the tower statement. -/
theorem fourKindTower_weyl_excited_of_curvDiff_pair
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf c_w : ℝ} (hℓ : 0 < ℓ_conf) (hc_w : 0 < c_w) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K ν₀ : ℕ → ℕ) (hν₀ : StrictMono ν₀)
    (T : CurvatureRenormTower4D) (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (B_w : TimePositiveSchwartz4D)
    (hw_pt : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B_w.R B_w.hR B_w.t₀ B_w.ht₀ B_w.f B_w.hf_bdd B_w.hf_pos).1 x ≠ 0 →
      c_w ≤
        (ζW m) ^ 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (μ : ℕ → ℕ) (hμ : StrictMono μ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ)
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (withFourKindRows T (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW)))
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix)
    (sys : MCTensorSO4System S S_mix (kroneckerThetaSign nonTagBijectiveEmbed))
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, kroneckerThetaSign nonTagBijectiveEmbed (αs i) : ℝ) : ℂ) *
          S_mix n αs F_s) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
      ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
        ch (embedTag4D (.curvQuad i j k l)) f ≠
          c₀ • ch (embedTag4D .scalar0pp) f +
            c₁ • ch (embedTag4D .pseudoscalar0mp) f +
            ∑ μ' : Fin 4, ∑ ν' : Fin 4,
              c₂ μ' ν' • ch (embedTag4D (.stress2pp μ' ν')) f := by
  have hθ : kroneckerThetaSign nonTagBijectiveEmbed (embedTag4D (.curvQuad 0 1 2 3)) = -1 := by
    change tagThetaSign4D (.curvQuad 0 1 2 3) = -1
    unfold tagThetaSign4D
    have h1 : ¬((1 : Fin 4) = 0) := by decide
    have h2 : ¬((2 : Fin 4) = 0) := by decide
    have h3 : ¬((3 : Fin 4) = 0) := by decide
    simp only [h1, h2, h3, ↓reduceIte]
    norm_num
  have hfloor := fourKindTower_curvDiff_floor_on_ymExpect4D F_sc L F_faith hplaq hℓ hc_w M₁
    β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K T ζs ζp ζT ζW hW
    (kroneckerThetaSign nonTagBijectiveEmbed) hθ B_w hw_pt
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
    (withFourKindRows T (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW)
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  exact identityCover_weyl_excited_of_reflPair_diff_pos L F_sc F_faith hplaq hℓ M₁
    β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K ν₀ hν₀ (fun _ ↦ rfl)
    (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
      (withFourKindRows T (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW))
    canonicalReflWiredPUV hrl.2.2.2.1 hrl.2.2.2.2.1
    (kroneckerThetaSign nonTagBijectiveEmbed) B_w.hR B_w.ht₀ hfloor.1 B_w.f
    B_w.hf_bdd B_w.hf_pos hfloor.2 S μ hμ S_mix hLat_mix sys hTimeRefl

end

end Aperanton.ThirdFloorOfTheFourKindTower4D
