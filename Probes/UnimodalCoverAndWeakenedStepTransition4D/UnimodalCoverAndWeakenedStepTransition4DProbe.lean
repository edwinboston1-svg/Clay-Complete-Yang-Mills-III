/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UnimodalCoverAndWeakenedStepTransition4D

/-!
# Positive Probe for `Aperanton.UnimodalCoverAndWeakenedStepTransition4D`

Exercises `K1`–`K4` across `UMST1`–`UMST4` on `SUNGroup 2`, `SUNGroup 3`, `SUNGroup 4`,
`SUNGroup 5`, `SONGroup 3`, `Circle`, and `Spin4kGroup 2` with standard foundations only and zero
linter warnings under `LINTSET=1`.
-/

set_option autoImplicit false

namespace Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.BalabanMultiscaleDescent4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D

noncomputable section

private instance instNeZeroBoxHalfUMSTProbe (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullUMSTProbe (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- `K1` (`UMST1`): Complete `(UM*)` Morse classification across `SU(2)`, `SU(3)`, `SU(4)`,
    `SU(5)`, `SO(3)`, and `U(1)` (`Circle`). -/
theorem probe_K1_unimodal_morse_classification :
    UnimodalOnCover (MonoidHom.id (SUNGroup 2))
      (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq ∧
    UnimodalOnCover (MonoidHom.id (SUNGroup 3))
      (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq ∧
    UnimodalOnCover (MonoidHom.id (SUNGroup 4))
      (sunFaithfulGaugeCarrier 4 (by decide)).wilsonPlaq ∧
    ¬ IsLocalMax (sunFaithfulGaugeCarrier 4 (by decide)).wilsonPlaq
        (sunScalarElem Complex.I (by norm_num) Complex.norm_I) ∧
    ¬ UnimodalOnCover (MonoidHom.id (SUNGroup 5))
        (sunFaithfulGaugeCarrier 5 (by decide)).wilsonPlaq ∧
    (∀ s : SONGroup 3 → ℝ, (∀ g, s g ≤ s 1) → ¬ UnimodalOnCover su2ToSO3 s) ∧
    (∀ s : Circle → ℝ, (∀ z, s z ≤ s 1) → ¬ UnimodalOnCover circleUnivCoverHom s) ∧
    (∀ θ ∈ Set.Icc (Real.pi / 4) Real.pi, 1 / Real.sqrt 2 ≤ max (-Real.cos θ) (Real.sin θ)) :=
  ⟨sun2_and_sun3_wilsonPlaq_unimodalOnCover.1,
   sun2_and_sun3_wilsonPlaq_unimodalOnCover.2.1,
   su4_centerI_cubic_saddle_not_localMax.2.2.2.2,
   su4_centerI_cubic_saddle_not_localMax.2.2.2.1,
   (sun_ge5_three_distinct_strict_localMax 5 (by decide)).2.2.2.2.2.2.2,
   so3_and_u1_cover_not_unimodalOnCover.{0, 0}.2.1,
   fun s hs ↦ (so3_and_u1_cover_not_unimodalOnCover.{0, 0}.2.2 s hs).2,
   two_channel_cartan_zeeman_handoff_ge_inv_sqrt_two.2.2.2.2⟩

/-- `K2` (`UMST2`): `(UM*)` exterior Peierls cell bound on `SUNGroup 3` and `L^∞`-free measurable
    `G_good` Cauchy–Schwarz + `cosh` parity split. -/
theorem probe_K2_unimodal_peierls_and_goodEvent_split
    {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius (faithfulRange (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)))
      (isClosed_faithfulRange (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → ℝ} (hD_int2 : Integrable (fun ω ↦ (D ω) ^ 2) μ)
    (hD_meas : AEStronglyMeasurable D μ)
    (G_good : Set Ω) (hG : MeasurableSet G_good)
    {ε_good M_2 p_bad : ℝ} (hε : 0 ≤ ε_good) (hM : 0 ≤ M_2) (hp : 0 ≤ p_bad)
    (hgood : ∀ ω ∈ G_good, |D ω| ≤ ε_good)
    (hL2 : (∫ ω, (D ω) ^ 2 ∂μ) ≤ M_2 ^ 2)
    (hprob : μ.real (G_goodᶜ) ≤ p_bad) :
    (∀ g : SUNGroup 3,
      faithfulOnto (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) g ∉
        expBall (faithfulRange (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)))
          (isClosed_faithfulRange (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))) r →
      ¬ IsLocalMax (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq g) ∧
    (∫ ω, |D ω| ∂μ) ≤ ε_good + M_2 * Real.sqrt p_bad :=
  ⟨(unimodal_faithful_exterior_peierls_and_cell_prob_le (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) sun2_and_sun3_wilsonPlaq_unimodalOnCover.2.1
      hr0 hr).1,
   measurable_goodEvent_L8_and_cosh_parity_split.{0, 0}.1 μ hD_int2 hD_meas G_good hG hε hM hp
      hgood hL2 hprob⟩

/-- `K3` (`UMST3`): Weakened-interface record base + hot-Wilson exclusion on `Spin4kGroup 2`
    (`S_+ ⊕ S_-`), `2081` unified channel contraction, and `ΖΕΥΓΛΗ` hybrid Gronwall `→ 0`. -/
theorem probe_K3_weakenedRecord_spin8_and_hybrid_gronwall
    (M₀ : ℕ) [NeZero M₀] :
    let F8 := spin4kDiracFaithfulCarrier 2 le_rfl
    WeakenedStepRecordAt (Spin4kGroup 2) F8 sharpSiteReblockRadius 1 1 (1 / 2560) (1 / 5120) M₀
      (GradedBridgeReduction4D.wilsonTheory (Spin4kGroup 2) F8.continuous_wilsonPlaq 4) 4 ∧
    (∃ β_hot : ℝ, ∀ β_bare : ℝ, β_hot < β_bare → 0 ≤ β_bare →
      ¬ ∃ β : ℝ, ExitWindowAt 2 10 β ∧
        WeakenedStepRecordAt (Spin4kGroup 2) F8 sharpSiteReblockRadius 1 1 (1 / 2560) (1 / 5120) M₀
          (GradedBridgeReduction4D.wilsonTheory (Spin4kGroup 2) F8.continuous_wilsonPlaq β_bare)
          β) ∧
    Tendsto
      (fun m : ℕ ↦
        Real.exp 1 *
          ((10 : ℝ) / (2 + (1 : ℝ) * (m : ℝ) * Real.log 2)) ^
            ((1 / 2 : ℝ) / ((1 : ℝ) * (1 + (1 : ℝ) / 2))) * 1)
      atTop (nhds 0) ∧
    (∀ m : ℕ, 1 ≤ m →
      (1 / Real.sqrt 4) * (m : ℝ) ^ (((4 : ℝ) - ((4 : ℕ) : ℝ)) / 2) = 1 / Real.sqrt 4) := by
  intro F8
  have hrec := weakenedStepRecord_base_and_tube_projection (Spin4kGroup 2) F8
    (by decide : 2 ≤ sharpSiteReblockRadius)
    (B_Φ := 1) (C_rect := 1) (η_rw := 1 / 2560) (η_l1 := 1 / 5120)
    (β_floor := 2) (β_target := 10)
    zero_le_one zero_le_one (by norm_num) (by norm_num) M₀
  have hgron := hybrid_additive_logAnisotropy_gronwall_bound
    (γ_aniso := 1 / 2) (c_hi := 1) (β_floor := 2)
    (by norm_num) one_pos two_pos (by norm_num)
  have hgrib := gribov_horizon_to_typical_amplitude_dim_dichotomy (by norm_num : (0 : ℝ) < 4)
  exact ⟨hrec.1 (by norm_num), hrec.2.2 le_rfl le_rfl,
    hgron.2.2 two_pos (by norm_num) one_pos, hgrib.2.1⟩

/-- `K4` (`UMST4`): Continuity-free discrete first crossing + `(UM*)` `SUNGroup 3` `UnboundedCold`
    weld. -/
theorem probe_K4_firstCrossing_and_su3_weld
    {M₀ : ℕ} [NeZero M₀]
    {r_chart B_Φ C_rect c₁ β_floor β_target B_start γ₀ : ℝ}
    (hr_pos : 0 < r_chart)
    (hr_chart : r_chart ≤ haarChartRadius
      (faithfulRange (sunFaithfulGaugeCarrier 3 (by decide)))
      (isClosed_faithfulRange (sunFaithfulGaugeCarrier 3 (by decide))))
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hc₁ : 0 < c₁)
    (hwin : (3 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_target - β_floor)
    (hβ_fl : 0 ≤ β_floor) (hγ₀ : 0 ≤ γ₀)
    (hlen : 500 * (sharpSiteReblockRadius : ℝ) * (4 * ((sharpSiteReblockRadius + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (sharpSiteReblockRadius : ℝ) * (6 * (3 : ℝ) * β_target + 12 * (3 : ℝ) * C_rect + B_Φ) *
          (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap : 1000 * (sharpSiteReblockRadius : ℝ) * (4 * ((sharpSiteReblockRadius + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (sharpSiteReblockRadius : ℝ) * (6 * (3 : ℝ) * β_target + 12 * (3 : ℝ) * C_rect + B_Φ) *
          (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀)
    (htraj : ∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ (S_seq : ℕ → GradedBridgeReduction4D.SideTheory (SUNGroup 3)) (β_seq a_seq : ℕ → ℝ),
        S_seq 0 = GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq β_bare ∧
        β_seq 0 = β_bare ∧
        (∀ k : ℕ, β_target < β_seq k →
          0 < a_seq k ∧
          S_seq (k + 1) = GradedBridgeReduction4D.blockTheory (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq (a_seq k) (S_seq k) ∧
          (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_seq k - β_seq (k + 1) ∧
          β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * c₁ * Real.log 2) ∧
        (∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
          WeakenedStepRecordAt (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
            sharpSiteReblockRadius B_Φ C_rect (1 / 2560) (1 / 5120) M₀ (S_seq k) (β_seq k)))
    (hpoinc : ∀ (β c_r : ℝ) (Φ : (PatchLinkIdx sharpSiteReblockRadius → SUNGroup 3) → ℝ),
      ExitWindowAt β_floor β_target β → |c_r| ≤ C_rect →
      Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
          Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ₀ * gibbsVar (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β c_r Φ τ u) f ≤
            heatBathDirichlet (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β c_r Φ τ u) f) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
          Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ₀ * gibbsVar (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β c_r Φ τ u) f ≤
            heatBathDirichlet (probHaar (SUNGroup 3))
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β c_r Φ τ u) f)) :
    UnboundedCold (swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).rep) := by
  have hw := unimodal_weakenedInterface_unboundedCold_weld (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (by decide)) sun2_and_sun3_wilsonPlaq_unimodalOnCover.2.1
    (r₀ := sharpSiteReblockRadius) (M₀ := M₀) (by decide) hr_pos hr_chart hBΦ hCr hc₁ hwin hβ_fl
    hγ₀ hlen hgap htraj hpoinc
  exact ⟨hw.2.2.1, hw.2.2.2.1⟩

end

end Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D
