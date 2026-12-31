import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
import Aperanton.PlaquetteFourthCumulant4D
import Aperanton.HaarVarPositive4D

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DProbe3

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.ActionVarianceFloor4D (haarVar haarVar_nonneg integrable_probHaar
  integral_sub_haarMean)
open Aperanton.HaarVarPositive4D (haarVar_eq_zero_iff)
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
  (hasenfratz_quotientSchedule_of_faithfulFormB)

-- A third positive text (written 2026-12-02). It reads one clause of the bundle
-- `CollarDuhamelLayer3AHyp` of the library module against library theorems: the clause that
-- the variance of the single-plaquette quartic defect, scaled by the inverse fourth power of
-- the spacing, tends to zero along the two-loop schedule.
--
-- What is proved here, each step from library theorems and with no hypothesis on the measure:
--   S1  the Haar integral of a squared deviation from any real is at least the Haar variance;
--   S2  the single-plaquette defect is continuous;
--   S3  for a cover with a kernel element other than the identity the defect at unit scale is
--       not constant, so its Haar variance is positive;
--   S4  the variance at the spacing `a` is `(a⁻¹ ^ 4) ^ 2` times the variance at unit scale;
--   S5  THE FLOOR: `(a⁻¹ ^ 4) ^ 2 * haarVar ≤ exp (12 * d_sc * |β|) * plaqQuarticDefectVar`,
--       at every coupling, every side larger than one and every spacing (from the library's
--       comparison of the law of one plaquette with Haar measure);
--   S6  arithmetic: a floor `exp (-(κ * |β_m|))` with `κ * |β_m|` at most linear in `m` with a
--       slope below `8 * log 2` beats the eighth power of the dyadic spacing;
--   S7  the two-loop schedule, times a ratio and plus a shift, is at most linear in `m`;
--   S8  for a cover with a kernel element other than the identity and a slope condition, the
--       scaled variance of the bundle's clause tends to `+∞` on every two-loop schedule (no
--       cold box is used); the slope condition holds at SU(2) → SO(3), from `π > 3`;
--   S9  hence at SU(2) → SO(3) the two hypotheses `hcol_hyp` and `hcold_sc` of the library row
--       `hlayer3A_transfer_of_collarDuhamel` cannot both hold: they give `False`;
--   S10 and so do the two hypotheses `hcold_sc` and `hcol_3A` of the library's Clay rows
--       `spanningCutSet_fourLayer_clayComplete4D_of_collarDuhamel` and
--       `centralCover_clusterFree_clayComplete4D_of_collarDuhamel` at that cover (through the
--       library's `hasenfratz_quotientSchedule_of_faithfulFormB`).
--
-- What it does not prove: nothing of (UNB), `hoffB`, a cold box or the continuum gap. S9 and
-- S10 are statements about one hypothesis bundle at one cover; they refute no cold box.

noncomputable section

/-- **S1.** For a continuous function on a compact group and any real `m`, the Haar integral of
    the squared deviation from `m` is at least the Haar variance. -/
theorem haarVar_le_integral_sq_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {q : G → ℝ} (hq : Continuous q) (m : ℝ) :
    haarVar q ≤ ∫ g : G, (q g - m) ^ 2 ∂(probHaar G) := by
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℝ, μ₀ = ∫ h : G, q h ∂(probHaar G) := ⟨_, rfl⟩
  have hc1 : Continuous fun g : G ↦ (q g - μ₀) ^ 2 := (hq.sub continuous_const).pow 2
  have hc2 : Continuous fun g : G ↦ q g - μ₀ := hq.sub continuous_const
  have h0 : ∫ g : G, (q g - μ₀) ∂(probHaar G) = 0 := by
    rw [hμ₀]
    exact integral_sub_haarMean hq
  have hvar : haarVar q = ∫ g : G, (q g - μ₀) ^ 2 ∂(probHaar G) := by
    rw [hμ₀]
    rfl
  have hpt : (fun g : G ↦ (q g - m) ^ 2) =
      fun g ↦ ((q g - μ₀) ^ 2 + (2 * (μ₀ - m)) * (q g - μ₀)) + (μ₀ - m) ^ 2 := by
    funext g
    ring
  have hi1 : Integrable (fun g : G ↦ (q g - μ₀) ^ 2) (probHaar G) := integrable_probHaar hc1
  have hi2 : Integrable (fun g : G ↦ (2 * (μ₀ - m)) * (q g - μ₀)) (probHaar G) :=
    (integrable_probHaar hc2).const_mul _
  have hi12 : Integrable (fun g : G ↦ (q g - μ₀) ^ 2 + (2 * (μ₀ - m)) * (q g - μ₀))
      (probHaar G) := hi1.add hi2
  rw [hvar, hpt, integral_add hi12 (integrable_const _), integral_add hi1 hi2,
    integral_const_mul, h0, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **S2.** The single-plaquette quartic defect is continuous at every spacing. -/
theorem continuous_singlePlaqQuarticDefect
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (a : ℝ) :
    Continuous (singlePlaqQuarticDefect F_sc L π_G a) := by
  have hsF : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  have hsL : Continuous fun u : G_sc ↦ L.carrier.wilsonPlaq (π_G u) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have h : Continuous fun u : G_sc ↦
      -(a⁻¹ ^ 4) *
        ((killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)) -
          killingAmplitudeRatio F_sc L *
            ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ)))) :=
    continuous_const.mul
      ((continuous_const.mul (continuous_const.sub (hsL.div_const _))).sub
        (continuous_const.mul
          (continuous_const.mul (continuous_const.sub (hsF.div_const _)))))
  exact h

/-- **S3.** With a kernel element other than the identity the defect at unit scale is not
    constant: its Haar variance is positive. -/
theorem haarVar_singlePlaqQuarticDefect_pos_of_ker
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hker : ∃ z : π_G.ker, z ≠ 1) :
    0 < haarVar (singlePlaqQuarticDefect F_sc L π_G 1) := by
  obtain ⟨z, hz⟩ := hker
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hs1 : F_sc.wilsonPlaq 1 = (d_sc : ℝ) := hlaws.2.2.2.2.1
  have hsb : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1
  have hpeak : ∀ g : G_sc, F_sc.wilsonPlaq g = (d_sc : ℝ) ↔ g = 1 := hlaws.2.2.2.2.2.2.2
  have hzne : (z : G_sc) ≠ 1 := fun h ↦ hz (Subtype.ext h)
  have hπz : π_G (z : G_sc) = 1 := MonoidHom.mem_ker.mp z.2
  have hsz_lt : F_sc.wilsonPlaq (z : G_sc) < (d_sc : ℝ) :=
    lt_of_le_of_ne ((le_abs_self _).trans (hsb _)) fun h ↦ hzne ((hpeak _).mp h)
  have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have hamp : 0 < killingAmplitudeRatio F_sc L :=
    (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  have hdd : (d_sc : ℝ) / (d_sc : ℝ) = 1 := div_self hd_pos.ne'
  have hval : singlePlaqQuarticDefect F_sc L π_G 1 (z : G_sc) -
      singlePlaqQuarticDefect F_sc L π_G 1 1 =
      killingAmplitudeRatio F_sc L *
        ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq (z : G_sc) / (d_sc : ℝ))) := by
    unfold singlePlaqQuarticDefect
    rw [hπz, map_one π_G, hs1, hdd]
    ring
  have hpos : 0 < singlePlaqQuarticDefect F_sc L π_G 1 (z : G_sc) -
      singlePlaqQuarticDefect F_sc L π_G 1 1 := by
    rw [hval]
    have h1 : 0 < 1 - F_sc.wilsonPlaq (z : G_sc) / (d_sc : ℝ) := by
      rw [sub_pos, div_lt_one hd_pos]
      exact hsz_lt
    exact mul_pos hamp (mul_pos (inv_pos.mpr F_sc.hc_R_pos) h1)
  have hq := continuous_singlePlaqQuarticDefect F_sc L π_G hπG_cont 1
  by_contra hnot
  have h0 : haarVar (singlePlaqQuarticDefect F_sc L π_G 1) = 0 :=
    le_antisymm (not_lt.mp hnot) (haarVar_nonneg _)
  have hall := (haarVar_eq_zero_iff hq).mp h0
  have h_z := hall (z : G_sc)
  have h_1 := hall 1
  linarith

/-- **S4.** The variance of the defect at the spacing `a` is `(a⁻¹ ^ 4) ^ 2` times the variance
    at unit scale. -/
theorem plaqQuarticDefectVar_scale
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (β : ℝ) (M : ℕ) [NeZero M] (a : ℝ) :
    plaqQuarticDefectVar F_sc L π_G β M a =
      (a⁻¹ ^ 4) ^ 2 * plaqQuarticDefectVar F_sc L π_G β M 1 := by
  have hpt : ∀ u : G_sc, singlePlaqQuarticDefect F_sc L π_G a u =
      a⁻¹ ^ 4 * singlePlaqQuarticDefect F_sc L π_G 1 u := fun u ↦ by
    unfold singlePlaqQuarticDefect
    ring
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
      (fun V ↦ singlePlaqQuarticDefect F_sc L π_G 1
        (plaquetteHolonomy4D V (originPlaq4D M))) := ⟨_, rfl⟩
  have hfn : (fun V : Link4D (cube4 M) → G_sc ↦
        singlePlaqQuarticDefect F_sc L π_G a (plaquetteHolonomy4D V (originPlaq4D M))) =
      fun V ↦ a⁻¹ ^ 4 *
        singlePlaqQuarticDefect F_sc L π_G 1 (plaquetteHolonomy4D V (originPlaq4D M)) :=
    funext fun V ↦ hpt _
  have hmean : ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
      (fun V ↦ singlePlaqQuarticDefect F_sc L π_G a
        (plaquetteHolonomy4D V (originPlaq4D M))) = a⁻¹ ^ 4 * E₁ := by
    rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, hE₁]
  have h1 : plaqQuarticDefectVar F_sc L π_G β M 1 =
      ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
        (fun U ↦ (singlePlaqQuarticDefect F_sc L π_G 1
          (plaquetteHolonomy4D U (originPlaq4D M)) - E₁) ^ 2) := by
    rw [hE₁]
    rfl
  have ha : plaqQuarticDefectVar F_sc L π_G β M a =
      ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
        (fun U ↦ (a⁻¹ ^ 4) ^ 2 * (singlePlaqQuarticDefect F_sc L π_G 1
          (plaquetteHolonomy4D U (originPlaq4D M)) - E₁) ^ 2) := by
    unfold plaqQuarticDefectVar
    rw [hmean]
    congr 1
    funext U
    rw [hpt]
    ring
  rw [ha, h1, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]

/-- **S5 (the floor).** At every coupling, every side larger than one and every spacing, the
    scaled Haar variance of the unit-scale defect is at most `exp (12 * d_sc * |β|)` times the
    variance of the defect under Wilson's measure. -/
theorem haar_floor_le_plaqQuarticDefectVar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (β : ℝ) {M : ℕ} [NeZero M] (hM : 1 < M) (a : ℝ) :
    (a⁻¹ ^ 4) ^ 2 * haarVar (singlePlaqQuarticDefect F_sc L π_G 1) ≤
      Real.exp (12 * (d_sc : ℝ) * |β|) * plaqQuarticDefectVar F_sc L π_G β M a := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsb : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1
  have hq := continuous_singlePlaqQuarticDefect F_sc L π_G hπG_cont 1
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
      (fun V ↦ singlePlaqQuarticDefect F_sc L π_G 1
        (plaquetteHolonomy4D V (originPlaq4D M))) := ⟨_, rfl⟩
  have h1 : plaqQuarticDefectVar F_sc L π_G β M 1 =
      ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
        (fun U ↦ (singlePlaqQuarticDefect F_sc L π_G 1
          (plaquetteHolonomy4D U (originPlaq4D M)) - E₁) ^ 2) := by
    rw [hE₁]
    rfl
  have hf : Continuous fun g : G_sc ↦ (singlePlaqQuarticDefect F_sc L π_G 1 g - E₁) ^ 2 :=
    (hq.sub continuous_const).pow 2
  have hp : 1 < cube4 M (originPlaq4D M).2.1.2 := hM
  have hb := (Aperanton.PlaquetteFourthCumulant4D.ymExpect4D_plaquette_bounds hsF hsb β
    (originPlaq4D M) hp hf (fun g ↦ sq_nonneg _)).2
  have hA := haarVar_le_integral_sq_sub hq E₁
  have hfloor : haarVar (singlePlaqQuarticDefect F_sc L π_G 1) ≤
      Real.exp (12 * (d_sc : ℝ) * |β|) * plaqQuarticDefectVar F_sc L π_G β M 1 := by
    rw [h1]
    exact hA.trans hb
  rw [plaqQuarticDefectVar_scale F_sc L π_G β M a]
  calc (a⁻¹ ^ 4) ^ 2 * haarVar (singlePlaqQuarticDefect F_sc L π_G 1)
      ≤ (a⁻¹ ^ 4) ^ 2 *
          (Real.exp (12 * (d_sc : ℝ) * |β|) * plaqQuarticDefectVar F_sc L π_G β M 1) :=
        mul_le_mul_of_nonneg_left hfloor (sq_nonneg _)
    _ = Real.exp (12 * (d_sc : ℝ) * |β|) *
          ((a⁻¹ ^ 4) ^ 2 * plaqQuarticDefectVar F_sc L π_G β M 1) := by ring

/-- **S6 (arithmetic).** If `κ * |βs m|` is eventually at most `C₀ + θ * m` with
    `θ < 8 * log 2`, then `(a_m⁻¹ ^ 4) ^ 2 * V₀ * exp (-(κ * |βs m|))` tends to `+∞` along the
    dyadic spacing `a_m = ℓ / (2 ^ m * M₁)`. -/
theorem scaled_exp_floor_tendsto_atTop
    {ℓ V₀ κ C₀ θ : ℝ} (hℓ : 0 < ℓ) (hV₀ : 0 < V₀) (hθ : θ < 8 * Real.log 2)
    {M₁ : ℕ} (hM₁ : 0 < M₁) {βs : ℕ → ℝ}
    (hlin : ∀ᶠ m : ℕ in atTop, κ * |βs m| ≤ C₀ + θ * (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ ((twoLoopSpacing ℓ M₁ m)⁻¹ ^ 4) ^ 2 * V₀ *
      Real.exp (-(κ * |βs m|))) atTop atTop := by
  have hexpθ : Real.exp θ < (2 : ℝ) ^ 8 := by
    have h2 : Real.exp (8 * Real.log 2) = (2 : ℝ) ^ 8 := by
      have h := Real.exp_nat_mul (Real.log 2) 8
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
      exact_mod_cast h
    rw [← h2]
    exact Real.exp_lt_exp.mpr hθ
  have hρ : 1 < (2 : ℝ) ^ 8 * Real.exp (-θ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos θ)]
    exact hexpθ
  have hM₁r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hK : 0 < ((M₁ : ℝ) / ℓ) ^ 8 * V₀ * Real.exp (-C₀) :=
    mul_pos (mul_pos (pow_pos (div_pos hM₁r hℓ) 8) hV₀) (Real.exp_pos _)
  have hgeo : Tendsto (fun m : ℕ ↦ ((M₁ : ℝ) / ℓ) ^ 8 * V₀ * Real.exp (-C₀) *
      ((2 : ℝ) ^ 8 * Real.exp (-θ)) ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hK
  refine tendsto_atTop_mono' atTop ?_ hgeo
  filter_upwards [hlin] with m hm
  have hsp : ((twoLoopSpacing ℓ M₁ m)⁻¹ ^ 4) ^ 2 =
      ((M₁ : ℝ) / ℓ) ^ 8 * ((2 : ℝ) ^ m) ^ 8 := by
    unfold twoLoopSpacing dyadicConfBase
    push_cast
    rw [inv_div]
    ring
  have hexp_le : Real.exp (-C₀) * Real.exp (-θ) ^ m ≤ Real.exp (-(κ * |βs m|)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h3 : (m : ℝ) * -θ = -(θ * (m : ℝ)) := by ring
    rw [h3]
    linarith
  have hρm : ((2 : ℝ) ^ 8 * Real.exp (-θ)) ^ m =
      ((2 : ℝ) ^ m) ^ 8 * Real.exp (-θ) ^ m := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 8 m]
  have hnn : 0 ≤ ((M₁ : ℝ) / ℓ) ^ 8 * ((2 : ℝ) ^ m) ^ 8 * V₀ :=
    mul_nonneg (mul_nonneg (pow_nonneg (div_pos hM₁r hℓ).le 8)
      (pow_nonneg (pow_nonneg (by norm_num) m) 8)) hV₀.le
  change ((M₁ : ℝ) / ℓ) ^ 8 * V₀ * Real.exp (-C₀) * ((2 : ℝ) ^ 8 * Real.exp (-θ)) ^ m ≤
    ((twoLoopSpacing ℓ M₁ m)⁻¹ ^ 4) ^ 2 * V₀ * Real.exp (-(κ * |βs m|))
  rw [hsp, hρm]
  calc ((M₁ : ℝ) / ℓ) ^ 8 * V₀ * Real.exp (-C₀) * (((2 : ℝ) ^ m) ^ 8 * Real.exp (-θ) ^ m)
      = ((M₁ : ℝ) / ℓ) ^ 8 * ((2 : ℝ) ^ m) ^ 8 * V₀ *
          (Real.exp (-C₀) * Real.exp (-θ) ^ m) := by ring
    _ ≤ ((M₁ : ℝ) / ℓ) ^ 8 * ((2 : ℝ) ^ m) ^ 8 * V₀ * Real.exp (-(κ * |βs m|)) :=
        mul_le_mul_of_nonneg_left hexp_le hnn

/-- A bound of the two-loop formula in absolute value: the logarithm is at most its argument. -/
theorem twoLoop_formula_abs_le
    {c₁ β_cross d : ℝ} (hc₁ : 0 < c₁) (hβc : 2 * c₁ ≤ β_cross) (hd : |d| < 1) (m : ℕ) :
    |β_cross + (m : ℝ) * (c₁ * Real.log 2) +
        c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + d| ≤
      (172 / 121 : ℝ) * (β_cross + (m : ℝ) * (c₁ * Real.log 2)) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβpos : 0 ≤ β_cross := by linarith
  have hx2 : 2 ≤ β_cross / c₁ + (m : ℝ) * Real.log 2 := by
    have hdiv : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hmn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
    linarith
  have hlog_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
    Real.log_nonneg (by linarith)
  have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
      β_cross / c₁ + (m : ℝ) * Real.log 2 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : c₁ * (β_cross / c₁) = β_cross := by
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ β_cross hc₁.ne'
  have hcx : c₁ * (β_cross / c₁ + (m : ℝ) * Real.log 2) =
      β_cross + (m : ℝ) * (c₁ * Real.log 2) := by
    rw [mul_add, h1]
    ring
  have hmterm : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) :=
    mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hc₁.le hlog2.le)
  have h51 : c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
      (51 / 121 : ℝ) * (β_cross + (m : ℝ) * (c₁ * Real.log 2)) := by
    have h := mul_le_mul_of_nonneg_left hlog_le
      (mul_nonneg hc₁.le (by norm_num : (0 : ℝ) ≤ 51 / 121))
    calc c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2)
        ≤ c₁ * (51 / 121 : ℝ) * (β_cross / c₁ + (m : ℝ) * Real.log 2) := h
      _ = (51 / 121 : ℝ) * (c₁ * (β_cross / c₁ + (m : ℝ) * Real.log 2)) := by ring
      _ = (51 / 121 : ℝ) * (β_cross + (m : ℝ) * (c₁ * Real.log 2)) := by rw [hcx]
  have h51nn : 0 ≤ c₁ * (51 / 121 : ℝ) *
      Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
    mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hlog_nn
  have hd' := abs_lt.mp hd
  rw [abs_le]
  constructor <;> linarith [hd'.1, hd'.2]

/-- `κ * |r * S + Δ| ≤ κ * (r * B + |Δ|)` when `|S| ≤ B`, `0 ≤ κ` and `0 ≤ r`. -/
theorem abs_scaled_shift_le {κ r S Δ B : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hS : |S| ≤ B) :
    κ * |r * S + Δ| ≤ κ * (r * B + |Δ|) := by
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have hS' := abs_le.mp hS
  have h1 := mul_le_mul_of_nonneg_left hS'.2 hr
  have h2 := mul_le_mul_of_nonneg_left hS'.1 hr
  have h3 := le_abs_self Δ
  have h4 := neg_abs_le Δ
  rw [abs_le]
  constructor <;> linarith

/-- **S7.** The two-loop schedule, times a nonnegative ratio and plus a shift, is eventually at
    most linear in the level, in absolute value. -/
theorem twoLoop_scaled_coupling_abs_le_linear
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_zero : Tendsto δβ atTop (𝓝 0))
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (Δ : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      κ * |r * twoLoopBetaSchedule G L β_cross δβ m + Δ| ≤
        κ * (r * ((172 / 121 : ℝ) * β_cross + 1) + |Δ|) +
          (κ * r * (172 / 121 : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2)) * (m : ℝ) := by
  have hc₁ : 0 < oneLoopBetaSlope4D G L := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hδ1 : ∀ᶠ m : ℕ in atTop, |δβ m| < 1 := by
    have h := hδ_zero.abs
    rw [abs_zero] at h
    exact (tendsto_order.1 h).2 1 one_pos
  filter_upwards [hδ1] with m hm
  have hS : |twoLoopBetaSchedule G L β_cross δβ m| ≤
      (172 / 121 : ℝ) * (β_cross + (m : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2)) + 1 :=
    twoLoop_formula_abs_le hc₁ hβc hm m
  calc κ * |r * twoLoopBetaSchedule G L β_cross δβ m + Δ|
      ≤ κ * (r * ((172 / 121 : ℝ) *
          (β_cross + (m : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2)) + 1) + |Δ|) :=
        abs_scaled_shift_le hκ hr hS
    _ = κ * (r * ((172 / 121 : ℝ) * β_cross + 1) + |Δ|) +
          (κ * r * (172 / 121 : ℝ) * (oneLoopBetaSlope4D G L * Real.log 2)) * (m : ℝ) := by
        ring

/-- **S8 (general).** For a cover with a kernel element other than the identity, a nonnegative
    ratio `r`, a shift `Δ` and the slope condition
    `12 * d_sc * r * (172 / 121) * (c₁ * log 2) < 8 * log 2`: on the two-loop schedule
    `r * β_m + Δ` the variance of the single-plaquette quartic defect, scaled by the inverse
    fourth power of the dyadic spacing, tends to `+∞`. No cold box and no hypothesis on the
    measure is used. -/
theorem plaqQuarticDefectVar_tendsto_atTop_of_slope
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hker : ∃ z : π_G.ker, z ≠ 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_zero : Tendsto δβ atTop (𝓝 0)) (K : ℕ → ℕ)
    {r : ℝ} (hr : 0 ≤ r) (Δ : ℝ)
    (hslope : 12 * (d_sc : ℝ) * r * (172 / 121 : ℝ) *
      (oneLoopBetaSlope4D G L * Real.log 2) < 8 * Real.log 2) :
    Tendsto (fun m : ℕ ↦
      plaqQuarticDefectVar F_sc L π_G (r * twoLoopBetaSchedule G L β_cross δβ m + Δ)
        (twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m)) atTop atTop := by
  have hV₀ := haarVar_singlePlaqQuarticDefect_pos_of_ker F_sc L π_G hπG_cont hker
  have hκ : (0 : ℝ) ≤ 12 * (d_sc : ℝ) := by positivity
  have hlin := twoLoop_scaled_coupling_abs_le_linear G L hβc hδ_zero hκ hr Δ
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hmain := scaled_exp_floor_tendsto_atTop hℓ hV₀ hslope hM₁
    (βs := fun m : ℕ ↦ r * twoLoopBetaSchedule G L β_cross δβ m + Δ) hlin
  refine tendsto_atTop_mono (fun m ↦ ?_) hmain
  have hx : 0 < 2 ^ K m * dyadicConfBase M₁ m :=
    Nat.mul_pos (Nat.two_pow_pos _) (dyadicConfBase_pos hM₁ m)
  have hM : 1 < twoLoopTorusSide M₁ K m := by
    change 1 < 2 * (2 ^ K m * dyadicConfBase M₁ m)
    omega
  have hfl := haar_floor_le_plaqQuarticDefectVar F_sc L π_G hπG_cont
    (r * twoLoopBetaSchedule G L β_cross δβ m + Δ) hM (twoLoopSpacing ℓ_conf M₁ m)
  have hexp_pos :=
    Real.exp_pos (12 * (d_sc : ℝ) * |r * twoLoopBetaSchedule G L β_cross δβ m + Δ|)
  calc ((twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4) ^ 2 *
        haarVar (singlePlaqQuarticDefect F_sc L π_G 1) *
        Real.exp (-(12 * (d_sc : ℝ) * |r * twoLoopBetaSchedule G L β_cross δβ m + Δ|))
      = ((twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4) ^ 2 *
          haarVar (singlePlaqQuarticDefect F_sc L π_G 1) /
          Real.exp (12 * (d_sc : ℝ) * |r * twoLoopBetaSchedule G L β_cross δβ m + Δ|) := by
        rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ plaqQuarticDefectVar F_sc L π_G (r * twoLoopBetaSchedule G L β_cross δβ m + Δ)
          (twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m) := by
        rw [div_le_iff₀ hexp_pos]
        exact hfl.trans (le_of_eq (mul_comm _ _))

/-- The arithmetic of the slope at SU(2) → SO(3): with `c ≤ 11 / 216` and the ratio `4` the
    coefficient is below `8`. -/
theorem slope_numerics {c r logTwo : ℝ} (hc : c ≤ 11 / 216) (hr : r = 4) (hlog : 0 < logTwo) :
    12 * ((2 : ℕ) : ℝ) * r * (172 / 121 : ℝ) * (c * logTwo) < 8 * logTwo := by
  subst hr
  have h : 12 * ((2 : ℕ) : ℝ) * 4 * (172 / 121 : ℝ) * c < 8 := by
    push_cast
    linarith
  calc 12 * ((2 : ℕ) : ℝ) * 4 * (172 / 121 : ℝ) * (c * logTwo)
      = (12 * ((2 : ℕ) : ℝ) * 4 * (172 / 121 : ℝ) * c) * logTwo := by ring
    _ < 8 * logTwo := mul_lt_mul_of_pos_right h hlog

/-- **S8 (SU(2) → SO(3)).** On every schedule of the bundle's own form, the variance of the
    single-plaquette quartic defect scaled by the inverse fourth power of the spacing tends to
    `+∞`. No cold box and no hypothesis on the measure is used. -/
theorem su2_so3_plaqQuarticDefectVar_tendsto_atTop
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}
    (hβc : 2 * oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_zero : Tendsto δβ atTop (𝓝 0)) (K : ℕ → ℕ) :
    Tendsto (fun m : ℕ ↦
      plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group
        (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup *
          twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ m +
          hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
            sun2ToSO3Carrier_continuous_surjective_finiteKer.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2)
        (twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m)) atTop atTop := by
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  let _ : Fintype sun2ToSO3Group.ker := sun2ToSO3GroupKerFin.fintype
  have hker : ∃ z : sun2ToSO3Group.ker, z ≠ 1 :=
    (nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0}
      so3_not_simplyConnectedSpace_and_guard_refusal.1 sun2ToSO3Group hpG.1 hpG.2.1).1
  have hvals := so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3
  have hratio : killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 4 := by
    unfold killingCouplingRatio
    rw [hvals.2.1, hvals.1]
    norm_num
  have hc₁val : oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup =
      11 / (24 * Real.pi ^ 2) := by
    rw [(oneLoopSlope_and_dyadicStep_pos (SONGroup 3)
      so3IsCompactConnectedSimpleLieGroup).2.2.1, hvals.1, mul_one]
  have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hc₁le : oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤
      11 / 216 := by
    rw [hc₁val]
    have h1 : 1 / (24 * Real.pi ^ 2) ≤ 1 / (216 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 11)
    calc (11 : ℝ) / (24 * Real.pi ^ 2) = 11 * (1 / (24 * Real.pi ^ 2)) := by ring
      _ ≤ 11 * (1 / (216 : ℝ)) := h2
      _ = 11 / 216 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_nn : 0 ≤ killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup := by
    rw [hratio]
    norm_num
  exact plaqQuarticDefectVar_tendsto_atTop_of_slope (sunFaithfulGaugeCarrier 2 le_rfl)
    so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group hpG.1 hker hℓ hβc hδ_zero K hr_nn
    (hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2)
    (slope_numerics hc₁le hratio hlog2)

/-- **S9.** At SU(2) → SO(3) the two hypotheses `hcol_hyp` and `hcold_sc` of the library row
    `hlayer3A_transfer_of_collarDuhamel` cannot both hold. -/
theorem su2_so3_collarDuhamel_hyp_and_cold_boxes_give_false
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hcol_hyp : CollarDuhamelLayer3AHyp (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group sun2ToSO3Carrier
      sun2ToSO3Group_continuous_surjective_compat.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3GroupKerFin sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}
    (hβc : 2 * oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ β_cross)
    {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ,
      -oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup *
          twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ m +
          hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
            sun2ToSO3Carrier_continuous_surjective_finiteKer.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    False := by
  obtain ⟨ε₀, hall⟩ := hcol_hyp
  obtain ⟨-, hvar0, -, -⟩ := hall (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold_sc
  exact not_tendsto_nhds_of_tendsto_atTop
    (su2_so3_plaqQuarticDefectVar_tendsto_atTop hℓ hβc hδ_zero K) 0 hvar0

/-- **S10.** At SU(2) → SO(3) the two hypotheses `hcold_sc` (the cold boxes on the faithful
    two-loop schedule) and `hcol_3A` of the library's Clay rows
    `spanningCutSet_fourLayer_clayComplete4D_of_collarDuhamel` and
    `centralCover_clusterFree_clayComplete4D_of_collarDuhamel` cannot both hold: by the
    library's `hasenfratz_quotientSchedule_of_faithfulFormB` the cold boxes give cold boxes on
    a schedule of the bundle's own form, and S9 applies. -/
theorem su2_so3_clay_row_cold_boxes_and_collarDuhamel_hyp_give_false
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ,
      -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hcol_3A : CollarDuhamelLayer3AHyp (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group sun2ToSO3Carrier
      sun2ToSO3Group_continuous_surjective_compat.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3GroupKerFin sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ℓ_conf) :
    False := by
  obtain ⟨m₁, β_sc₁, δβ_sc₁, β_cross, δβ_G, hM₁_pos, _, _, _, hcold₁, hβc, hδG_lo,
    hδG_zero, _, hβ_match⟩ :=
    hasenfratz_quotientSchedule_of_faithfulFormB (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup ℓ_conf hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc
      (hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
        sun2ToSO3Carrier_continuous_surjective_finiteKer.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2)
  have : NeZero (dyadicConfBase M₀ m₁) := ⟨hM₁_pos.ne'⟩
  refine su2_so3_collarDuhamel_hyp_and_cold_boxes_give_false hℓ hcol_3A
    (M₁ := dyadicConfBase M₀ m₁) hβc hδG_lo hδG_zero (fun m ↦ m) tendsto_id fun m ↦ ?_
  rw [hβ_match m]
  exact hcold₁ m

end

#print axioms haar_floor_le_plaqQuarticDefectVar
#print axioms plaqQuarticDefectVar_tendsto_atTop_of_slope
#print axioms su2_so3_plaqQuarticDefectVar_tendsto_atTop
#print axioms su2_so3_collarDuhamel_hyp_and_cold_boxes_give_false
#print axioms su2_so3_clay_row_cold_boxes_and_collarDuhamel_hyp_give_false

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DProbe3
