/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-! # Positive Probe for `Aperanton.CoupledSchurExitAndDressedHeatBath4D` (`K1`–`K4`) -/

set_option autoImplicit false

namespace Aperanton.CoupledSchurExitAndDressedHeatBath4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-- `K1`: `not_coldAt_schurUVTargetBall` on `SU3Group` (`SUNGroup 3`) + `stapledBlockKer`
    `L¹` Markov contraction (`CSXD1`). -/
theorem probe_K1
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a : ℝ) {E : (Link4D Nf → SU3Group) → ℝ} (hE : Continuous E)
    (M₀ : ℕ) [NeZero M₀] :
    ¬ GradedBridgeReduction4D.ColdAt SU3Group
        (SchurUVTargetBall SU3Group su3IsCompactConnectedSimpleLieGroup
          (betaUVFloor SU3Group su3IsCompactConnectedSimpleLieGroup) M₀) M₀ ∧
    (∫ V : Link4D Nc → SU3Group,
      |∫ U : Link4D Nf → SU3Group,
        stapledBlockKer SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          a U V * E U ∂(linkHaar4D SU3Group Nf)|
      ∂(linkHaar4D SU3Group Nc)) ≤
      ∫ U : Link4D Nf → SU3Group, |E U| ∂(linkHaar4D SU3Group Nf) :=
  ⟨not_coldAt_schurUVTargetBall SU3Group su3IsCompactConnectedSimpleLieGroup le_rfl M₀,
   (stapledBlockKer_l1_pushforward_le SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq a hE).2.2⟩

/-- `K2`: `r₀ = 2` subset coercion into `SchurUVTargetBall`, `≤ 1 / 160` dressed-defect
    closeness, and two-sided bare-Wilson admission vs hot-Wilson exclusion on
    `CoupledL1FaithfulTargetBall` (instantiated on `Spin4kGroup 2` with
    `spin4kDiracFaithfulCarrier` at patch radius `r₀ = 417`, `CSXD2`). -/
theorem probe_K2 (M₀ : ℕ) [NeZero M₀]
    (T : CoupledL1SchurTheory (Spin4kGroup 2) 417 M₀)
    (htube : InCoupledL1SchurTube (Spin4kGroup 2)
      (spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)) 417
      (betaUVFloor (Spin4kGroup 2)
        (spin4kIsCompactConnectedSimpleLieGroup 2 (by decide))) T) :
    let L4 := spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)
    let F4 := spin4kDiracFaithfulCarrier 2 (by decide)
    let β₀ := betaUVFloor (Spin4kGroup 2) L4
    CoupledL1SchurUVTargetBall (Spin4kGroup 2) L4 2 β₀ M₀ ⊆
      SchurUVTargetBall (Spin4kGroup 2) L4 β₀ M₀ ∧
    |GradedBridgeReduction4D.theoryDefect (Spin4kGroup 2) T.sideTheory M₀ -
      dressedSwapDefect4D (Spin4kGroup 2) T.s_plaq T.β_eff T.c_rect M₀
        (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160 ∧
    GradedBridgeReduction4D.wilsonTheory (Spin4kGroup 2) F4.continuous_wilsonPlaq β₀ ∈
      CoupledL1FaithfulTargetBall (Spin4kGroup 2) L4 F4 417 β₀ M₀ ∧
    (∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      GradedBridgeReduction4D.wilsonTheory (Spin4kGroup 2) F4.continuous_wilsonPlaq β ∉
        CoupledL1FaithfulTargetBall (Spin4kGroup 2) L4 F4 417 β₀ M₀) := by
  let L4 := spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)
  let F4 := spin4kDiracFaithfulCarrier 2 (by decide)
  let β₀ := betaUVFloor (Spin4kGroup 2) L4
  exact ⟨coupledL1SchurUVTargetBall_two_subset_schurUVTargetBall (Spin4kGroup 2) L4 β₀ M₀,
    (coupledL1Tube_defect_close_to_dressed (Spin4kGroup 2) L4 417 le_rfl M₀).1 T htube,
    bareWilson_mem_coupledL1FaithfulTargetBall (Spin4kGroup 2) L4 F4 417 M₀ le_rfl le_rfl,
    exists_hot_wilsonTheory_notMem_coupledL1FaithfulTargetBall
      (Spin4kGroup 2) L4 F4 417 le_rfl M₀⟩

/-- `K3`: `dressedCutMid_lazyHeatBath_cold_of_gap`,
    `coupledL1Ball_cold_of_dressedCutMid_heatBath_gap`, and
    `faithfulFormB_of_coupledL1Exit_heatBath_gap` (`CSXD3`). -/
theorem probe_K3
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ m : ℕ, (as m).length = m)
    (T_exit : ℕ → CoupledL1SchurTheory G r₀ M₀)
    (hT_side : ∀ m : ℕ, (T_exit m).sideTheory =
      GradedBridgeReduction4D.blockAlong G (continuous_charPlaq G F.rep) (as m)
        (GradedBridgeReduction4D.wilsonTheory G (continuous_charPlaq G F.rep)
          (faithfulTwoLoopBetaSchedule F β_cross δβ m)))
    (hT_splaq : ∀ m : ℕ, (T_exit m).s_plaq = F.wilsonPlaq)
    (hT_tube : ∀ m : ℕ, InCoupledL1SchurTube G L r₀ β_target (T_exit m))
    (γ_exit : ℕ → ℝ) (hγ_nn : ∀ m : ℕ, 0 ≤ γ_exit m)
    (hlen_exit : ∀ m : ℕ,
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + 4 * cKpUV G L) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + 4 * cKpUV G L) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        γ_exit m)
    (hpoinc_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ_exit m * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f)
    (hpoinc_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ_exit m * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f) :
    GradedBridgeReduction4D.theoryDefect G (T_exit 0).sideTheory M₀ ≤ 1 / 80 ∧
    cubicDefect G F.rep (faithfulTwoLoopBetaSchedule F β_cross δβ 0)
      (8 * dyadicConfBase M₀ 0) ≤ 1 / 120 ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  have hs0 : ∀ h x : G, (T_exit 0).s_plaq (h * x * h⁻¹) = (T_exit 0).s_plaq x := by
    rw [hT_splaq 0]; exact fun h x ↦ charPlaq_conj G F.rep h x
  have hb0 : ∀ g : G, |(T_exit 0).s_plaq g| ≤ (d : ℝ) := by
    rw [hT_splaq 0]; exact fun g ↦ abs_charPlaq_le_dim G F.rep g
  obtain ⟨_, hfl_pos, _⟩ := betaUVFloor_ge_four_and_pos G L
  have hexp_fl : Real.exp (-(cLfUV * betaUVFloor G L)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr; unfold cLfUV; linarith
  have hΦb0 : ∀ p, |(T_exit 0).Φ_loc p| ≤ 4 * cKpUV G L := fun p ↦
    ((hT_tube 0).hΦ_bd p).trans (by
      obtain ⟨_, _, hc_pos⟩ := betaUVFloor_ge_four_and_pos G L; nlinarith)
  have hdef0 := coupledL1Ball_cold_of_dressedCutMid_heatBath_gap G L hr₀ hβt (T_exit 0)
    (hT_tube 0) hs0 hb0 hΦb0 (hγ_nn 0) (hlen_exit 0) (hgap_exit 0)
    (hpoinc_half 0) (hpoinc_full 0)
  have hfb := faithfulFormB_of_coupledL1Exit_heatBath_gap G L F hr₀ hβt hβc hδ_lo hδ_zero
    as has_len T_exit hT_side hT_splaq hT_tube γ_exit hγ_nn hlen_exit hgap_exit
    hpoinc_half hpoinc_full
  exact ⟨hdef0, (hfb.2.2.1 0).2, hfb.2.2.2⟩

/-- `K4`: `SU(2)` quaternion closure vs `SU(3)` `-3 / 2` trace bound and `ℤ_3`-frustrated
    double-maximum 6-staple sum (`CSXD4`). -/
theorem probe_K4 {ι : Type*} [Fintype ι] (c : ι → ℝ) (U : ι → SUNGroup 2)
    (W₃ : SU3Group) :
    (∃ (r : ℝ) (V₀ : SUNGroup 2), 0 ≤ r ∧
      (∑ i : ι, (c i : ℂ) • ((U i).1.1)) =
        (r : ℂ) • (V₀.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (-3 / 2 : ℝ) ≤ ((W₃.1.1 : Matrix (Fin 3) (Fin 3) ℂ).trace).re ∧
    ∃ (z₁ z₂ : SU3Group), z₁ ≠ z₂ ∧
      let M₃ : Matrix (Fin 3) (Fin 3) ℂ := (3 : ℂ) • z₁.1.1 + (3 : ℂ) • z₂.1.1
      (∀ (r : ℝ) (V₀ : SU3Group), 0 ≤ r → M₃ ≠ (r : ℂ) • V₀.1.1) ∧
      (∀ W : SU3Group, ((W.1.1 * M₃ᴴ).trace).re ≤ 9 / 2) ∧
      ((z₁.1.1 * M₃ᴴ).trace).re = 9 / 2 ∧
      ((z₂.1.1 * M₃ᴴ).trace).re = 9 / 2 := by
  obtain ⟨r, V₀, hr, hM, _, _⟩ := su2_realLinearSpan_eq_nonneg_smul_su2 c U
  obtain ⟨z₁, z₂, hne, _, _, _, hno_smul, _, hmax, hz1, hz2⟩ :=
    su3_centerFrustrated_staple_doubleWell
  exact ⟨⟨r, V₀, hr, hM⟩, su3_trace_re_ge_neg_three_halves W₃,
    ⟨z₁, z₂, hne, hno_smul, hmax, hz1, hz2⟩⟩

end Aperanton.CoupledSchurExitAndDressedHeatBath4DProbe
