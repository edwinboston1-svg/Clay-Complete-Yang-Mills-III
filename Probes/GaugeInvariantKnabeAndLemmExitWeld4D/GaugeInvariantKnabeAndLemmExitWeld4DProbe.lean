/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

/-!
# Probe of `GaugeInvariantKnabeAndLemmExitWeld4D`

Instantiates `GIKL1`–`GIKL5` concretely on `SU2Group`, `SUNGroup 3`, and `SUNGroup 4`:
- `P1`: `GIKL1` global-to-patch restriction and concrete `SU2Group` unanchored interior-link
  contrast control (`su2HalfTrace` at `su2NegOne ≠ 1`).
- `P2`: `GIKL2` `Measure.condExp` and `unifHeatBathStep^[k]` preservation of `IsGaugeInvariantObs`
  on `SU2Group`.
- `P3`: `GIKL3` gauge-invariant Knabe–Lemm bridge on `SU2Group`.
- `P4`: `GIKL4` 4D `O(m_patch⁻¹)` parameter closure (`m_patch = M₀ / 2 - 1`, `r_exit < m_patch`)
  and `mandatoryCover_shooting_and_lemmKnabe_formB` on `SUNGroup 4` (`SU(4) ≅ Spin(6)`).
- `P5`: `GIKL5` `bareWilson_oneStep_and_tower_to_lemmKnabe_formB` on `SUNGroup 3` reducing
  `Layer1UnbContract.formB_faithful` to `IsInteriorPatchGaugeInvariant` patch Poincaré at fixed
  `H_exit`.
-/

set_option autoImplicit false

namespace Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

private instance instNeZeroBoxHalfP (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullP (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- `P1`: `GIKL1` restriction of global `IsGaugeInvariantObs` vs concrete `SU2Group` interior-link
    contrast control (`su2HalfTrace su2NegOne = -1 ≠ 1 = su2HalfTrace 1`). -/
theorem probe_P1_su2_interior_patch_gauge_invariance_and_contrast
    (N : Fin 4 → ℕ) [∀ ρ, NeZero (N ρ)] {m : ℕ} (hm : 2 ≤ m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    (x₀ : Site4D N) {f : (Link4D N → SU2Group) → ℝ} (hf : IsGaugeInvariantObs f)
    (ω : Link4D N → SU2Group) :
    IsInteriorPatchGaugeInvariant m x₀ (fun τ ↦ f (patchUpdate ω τ)) ∧
    ¬ IsInteriorPatchGaugeInvariant m x₀
        (fun τ : dressedCubePatch4D m x₀ → SU2Group ↦
          su2HalfTrace (τ ⟨(interiorWitnessSite4D x₀, 0),
            (isInteriorPatchSite4D_witness hm x₀ 0).1⟩)) := by
  refine ⟨isInteriorPatchGaugeInvariant_patchUpdate_of_global m x₀ hf ω, ?_⟩
  apply interior_link_obs_not_interiorPatchGaugeInvariant hm hmN x₀ (g₀ := su2NegOne)
  have h1 : su2HalfTrace 1 = 1 := by simp [su2HalfTrace]
  have hm1 : su2HalfTrace su2NegOne = -1 := by simp [su2HalfTrace, su2NegOne, su2OfPair]
  rw [hm1, h1]
  norm_num

/-- `P2`: `GIKL2` single-link `Measure.condExp` and `unifHeatBathStep^[k]` gauge-invariance
    preservation on `SU2Group`. -/
theorem probe_P2_su2_condExp_and_iter_gauge_invariance
    (N : Fin 4 → ℕ) [∀ ρ, NeZero (N ρ)] (L r₀ : ℕ) (β c_rect τ u : ℝ)
    {Φ : (PatchLinkIdx r₀ → SU2Group) → ℝ} (hΦ_gi : IsPatchGaugeInvariant Φ)
    (e : Link4D N) {f : (Link4D N → SU2Group) → ℝ} (hf_gi : IsGaugeInvariantObs f) (k : ℕ) :
    let W := dressedCutMidBoltzmann4D (N := N) L su2GaugeCarrier.wilsonPlaq β c_rect Φ τ u
    IsGaugeInvariantObs (Measure.condExp (probHaar SU2Group) W e f) ∧
    IsGaugeInvariantObs
      ((unifHeatBathStep (probHaar SU2Group) W)^[k]
        (fun U ↦ f U - Measure.gibbs (probHaar SU2Group) W f)) := by
  intro W
  have hs_conj : ∀ h x : SU2Group,
      su2GaugeCarrier.wilsonPlaq (h * x * h⁻¹) = su2GaugeCarrier.wilsonPlaq x :=
    fun h x ↦ charPlaq_conj SU2Group su2GaugeCarrier.rep h x
  have hW_gi := isGaugeInvariantObs_dressedCutMidBoltzmann4D (N := N) L hs_conj β c_rect hΦ_gi τ u
  exact ⟨isGaugeInvariantObs_condExp_dressedCutMid L hs_conj β c_rect hΦ_gi τ u e hf_gi,
    ((isGaugeInvariantObs_heatBathStep_iter hW_gi hf_gi).2.2.2 k).1⟩

/-- `P3`: `GIKL3` repaired gauge-invariant Knabe–Lemm bridge at `SU2Group`. -/
theorem probe_P3_su2_gaugeInv_knabe_bridge
    (N : Fin 4 → ℕ) [∀ ρ, NeZero (N ρ)]
    {L r₀ m : ℕ} (hr₀ : 2 ≤ r₀) (hrm : r₀ < m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (hΦ_gi : IsPatchGaugeInvariant Φ) {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {Γ_m : ℝ}
    (hpatch_gi : ∀ (x₀ : Site4D N) (ω : Link4D N → SU2Group)
      {g : (dressedCubePatch4D m x₀ → SU2Group) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m x₀ g →
      Γ_m * gibbsVar (probHaar SU2Group)
          (fun σ : dressedCubePatch4D m x₀ → SU2Group ↦
            dressedCutMidBoltzmann4D (N := N) L su2GaugeCarrier.wilsonPlaq β c_rect Φ τ u
              (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar SU2Group)
          (fun σ : dressedCubePatch4D m x₀ → SU2Group ↦
            dressedCutMidBoltzmann4D (N := N) L su2GaugeCarrier.wilsonPlaq β c_rect Φ τ u
              (patchUpdate ω σ)) g)
    (hγ₀_pos : 0 < Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ))
    {f : (Link4D N → SU2Group) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (hf_gi : IsGaugeInvariantObs f) :
    (Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ)) *
      gibbsVar (probHaar SU2Group)
        (dressedCutMidBoltzmann4D (N := N) L su2GaugeCarrier.wilsonPlaq β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar SU2Group)
        (dressedCutMidBoltzmann4D (N := N) L su2GaugeCarrier.wilsonPlaq β c_rect Φ τ u) f := by
  have hs_conj : ∀ h x : SU2Group,
      su2GaugeCarrier.wilsonPlaq (h * x * h⁻¹) = su2GaugeCarrier.wilsonPlaq x :=
    fun h x ↦ charPlaq_conj SU2Group su2GaugeCarrier.rep h x
  have hb : ∀ g : SU2Group, |su2GaugeCarrier.wilsonPlaq g| ≤ (2 : ℝ) := fun g ↦ by
    have hdim := abs_charPlaq_le_dim SU2Group su2GaugeCarrier.rep g
    change |charPlaq SU2Group su2GaugeCarrier.rep g| ≤ (2 : ℝ)
    norm_num at hdim
    exact hdim
  exact knabe_gaugeInv_dressedCutMid_poincare_of_interiorGaugeInv_patch_gap hr₀ hrm hmN
    su2GaugeCarrier.continuous_wilsonPlaq hs_conj hb β c_rect hΦ hΦ_gi hΦb τ u
    hpatch_gi hγ₀_pos hf hf_gi

/-- `P4`: `GIKL4` 4D `O(m_patch⁻¹)` parameter closure at `sharpNonTreeCTRate aBlockUV / 2` and
    trajectory-scoped `mandatoryCover_shooting_and_lemmKnabe_formB` on `SUNGroup 4`. -/
theorem probe_P4_lemmKnabe_logExit_and_su4_weld (h4 : 2 ≤ 4) :
    (∃ (r_exit m_patch M₀ : ℕ),
      8 ≤ M₀ ∧
      sharpSiteReblockRadius ≤ r_exit ∧
      3 * r_exit + 1 ≤ M₀ ∧
      m_patch = M₀ / 2 - 1 ∧
      r_exit < m_patch ∧
      m_patch + 1 ≤ M₀ ∧
      4 * (r_exit : ℝ) * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < (1 / 10 : ℝ)) ∧
    (∀ {r₀ m_patch M₀ : ℕ} [NeZero M₀] (_hr₀ : 2 ≤ r₀) (_hrm : r₀ < m_patch) (_hmM : m_patch ≤ M₀)
      {β_hi C_rect B_Φ Γ_gap : ℝ} (_hBΦ : 0 ≤ B_Φ)
      (_hLK : 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap)
      (_hlen : ∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * ((4 : ℕ) : ℝ) * |β_eff| + 12 * ((4 : ℕ) : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * ((4 : ℕ) : ℝ) * |β_eff| + 12 * ((4 : ℕ) : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
          Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
      {β_sc₀ : ℝ} (_hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 4 h4) ≤ β_sc₀)
      {δβ_sc : ℕ → ℝ}
      (_hδ_lo : ∀ n : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 4 h4) ≤ δβ_sc n)
      (_hδ_zero : Tendsto δβ_sc atTop (𝓝 0))
      (as : ℕ → List ℝ) (_has_len : ∀ n : ℕ, (as n).length = n)
      (T_exit : ℕ → CoupledL1SchurTheory (SUNGroup 4) r₀ M₀)
      (_hT_side : ∀ n : ℕ, (T_exit n).sideTheory =
        GradedBridgeReduction4D.blockAlong (SUNGroup 4)
          (continuous_charPlaq (SUNGroup 4) (sunFaithfulGaugeCarrier 4 h4).rep) (as n)
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 4)
            (continuous_charPlaq (SUNGroup 4) (sunFaithfulGaugeCarrier 4 h4).rep)
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 4 h4) β_sc₀ δβ_sc n)))
      (_hT_splaq : ∀ n : ℕ, (T_exit n).s_plaq = (sunFaithfulGaugeCarrier 4 h4).wilsonPlaq)
      (_hT_tube : ∀ n : ℕ,
        MandatoryCoverWrappingExitTube (SUNGroup 4) r₀ β_hi C_rect B_Φ (T_exit n))
      (_hp_h : ∀ (n : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → SUNGroup 4)
          {g : (dressedCubePatch4D m_patch x₀ → SUNGroup 4) → ℝ} {Kg : ℝ},
          Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
          Γ_gap * gibbsVar (probHaar (SUNGroup 4))
              (fun σ : dressedCubePatch4D m_patch x₀ → SUNGroup 4 ↦
                dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (T_exit n).s_plaq (T_exit n).β_eff (T_exit n).c_rect (T_exit n).Φ_loc τ u
                  (patchUpdate ω σ)) g ≤
            heatBathDirichlet (probHaar (SUNGroup 4))
              (fun σ : dressedCubePatch4D m_patch x₀ → SUNGroup 4 ↦
                dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (T_exit n).s_plaq (T_exit n).β_eff (T_exit n).c_rect (T_exit n).Φ_loc τ u
                  (patchUpdate ω σ)) g)
      (_hp_f : ∀ (n : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → SUNGroup 4)
          {g : (dressedCubePatch4D m_patch x₀ → SUNGroup 4) → ℝ} {Kg : ℝ},
          Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
          Γ_gap * gibbsVar (probHaar (SUNGroup 4))
              (fun σ : dressedCubePatch4D m_patch x₀ → SUNGroup 4 ↦
                dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (T_exit n).s_plaq (T_exit n).β_eff (T_exit n).c_rect (T_exit n).Φ_loc τ u
                  (patchUpdate ω σ)) g ≤
            heatBathDirichlet (probHaar (SUNGroup 4))
              (fun σ : dressedCubePatch4D m_patch x₀ → SUNGroup 4 ↦
                dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (T_exit n).s_plaq (T_exit n).β_eff (T_exit n).c_rect (T_exit n).Φ_loc τ u
                  (patchUpdate ω σ)) g)
      (n : ℕ),
      swapDefect4D (SUNGroup 4) (sunFaithfulGaugeCarrier 4 h4).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 4 h4) β_sc₀ δβ_sc n)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ n) ≤ 1 / 80 ∧
      cubicDefect (SUNGroup 4) (sunFaithfulGaugeCarrier 4 h4).rep
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 4 h4) β_sc₀ δβ_sc n)
        (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ n) ≤ 1 / 120) := by
  have hκ0 : 0 < sharpNonTreeCTRate aBlockUV / 2 := by
    have h := sharpNonTreeCTRate_aBlockUV_ge.1
    linarith
  obtain ⟨r_exit, m_patch, M₀, h8, hr, h3r, hm_eq, hrm, hmM, _, _, _, hLK, _⟩ :=
    exists_logExitRadius_and_side_for_lemmKnabe hκ0 zero_lt_one zero_le_one zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (0 : ℝ) ≤ 10) zero_le_one zero_le_one 8
  refine ⟨⟨r_exit, m_patch, M₀, h8, hr, h3r, hm_eq, hrm, hmM, hLK⟩, ?_⟩
  intro r₀ mp M0 _ hr₀ hrm0 hmM0 β_hi C_rect B_Φ Γ_gap hBΦ hLK0 hlen β_sc₀ hβ_sc₀ δβ_sc
    hδ_lo hδ_zero as has_len T_exit hT_side hT_splaq hT_tube hp_h hp_f n
  exact mandatoryCover_shooting_and_lemmKnabe_formB (SUNGroup 4)
    (sunFaithfulGaugeCarrier 4 h4) hr₀ hrm0 hmM0 hBΦ hLK0 hlen hβ_sc₀ hδ_lo hδ_zero
    as has_len T_exit hT_side hT_splaq hT_tube hp_h hp_f n

/-- `P5`: `GIKL5` `bareWilson_oneStep_and_tower_to_lemmKnabe_formB` instantiated on `SUNGroup 3`. -/
theorem probe_P5_su3_shooting_to_lemmKnabe_formB
    (h3 : 2 ≤ 3) {r₀ m_patch M₀ p : ℕ} [NeZero M₀]
    (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch) (hmM : m_patch ≤ M₀)
    {C_rem β_min C_rect B_Φ Γ_gap : ℝ} (hBΦ : 0 ≤ B_Φ)
    (g_step : ℕ → ℝ → ℝ)
    (hg_cont : ∀ s : ℕ, ContinuousOn (g_step s) (Set.Ici β_min))
    (hg_step : ∀ (s : ℕ) {β : ℝ}, β_min ≤ β →
      |g_step s β - (β - faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ^ 2 *
            Real.log 2) / β)| ≤
        max C_rem 0 * (1 + |Real.log β|) ^ p / β ^ 2)
    (hLK : 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap) :
    ∃ β_shoot_floor : ℝ,
      max β_min (4 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3)) ≤ β_shoot_floor := by
  obtain ⟨β_shoot_floor, hfl, _⟩ :=
    bareWilson_oneStep_and_tower_to_lemmKnabe_formB (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 h3) hr₀ hrm hmM (C_rect := C_rect) hBΦ g_step hg_cont hg_step hLK
  exact ⟨β_shoot_floor, hfl⟩

end Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D
