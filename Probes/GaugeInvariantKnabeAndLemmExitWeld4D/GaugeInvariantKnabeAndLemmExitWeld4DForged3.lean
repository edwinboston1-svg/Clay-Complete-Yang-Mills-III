/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

/-!
# Forged Control 3 for `GaugeInvariantKnabeAndLemmExitWeld4D`

Attempts to instantiate `mandatoryCover_shooting_and_lemmKnabe_formB` on center-blind `SONGroup 3`
(`π₁(SO(3)) = ℤ/2ℤ`).
Real countermodel: on `SO(3)`, `'t Hooft` `w_2 ≠ 0` twisted flat bundles (`KHIC3`) and `Z_2`
monopole condensation (Halliday–Schwimmer bulk transition) violate `[SimplyConnectedSpace G_sc]`.
Expected: `LEAN_RC=1`, single `SimplyConnectedSpace (SONGroup 3)` synthesis error, zero `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

private instance instNeZeroBoxHalfF3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullF3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

theorem forged3_so3_not_simply_connected
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (SONGroup 3) d_sc)
    {r₀ m_patch M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch) (hmM : m_patch ≤ M₀)
    {β_hi C_rect B_Φ Γ_gap : ℝ} (hBΦ : 0 ≤ B_Φ)
    (hLK : 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap)
    (hlen_M₀ : ∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d_sc : ℝ) * |β_eff| + 12 * (d_sc : ℝ) * |c_rect| + B_Φ) *
            (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        Γ_gap - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ k : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc k)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ k : ℕ, (as k).length = k)
    (T_exit : ℕ → CoupledL1SchurTheory (SONGroup 3) r₀ M₀)
    (hT_side : ∀ k : ℕ, (T_exit k).sideTheory =
      GradedBridgeReduction4D.blockAlong (SONGroup 3)
        (continuous_charPlaq (SONGroup 3) F_sc.rep) (as k)
        (GradedBridgeReduction4D.wilsonTheory (SONGroup 3)
          (continuous_charPlaq (SONGroup 3) F_sc.rep)
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)))
    (hT_splaq : ∀ k : ℕ, (T_exit k).s_plaq = F_sc.wilsonPlaq)
    (hT_tube : ∀ k : ℕ, MandatoryCoverWrappingExitTube (SONGroup 3) r₀ β_hi C_rect B_Φ (T_exit k))
    (hp_h : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → SONGroup 3)
        {g : (dressedCubePatch4D m_patch x₀ → SONGroup 3) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
        Γ_gap * gibbsVar (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g)
    (hp_f : ∀ (k : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → SONGroup 3)
        {g : (dressedCubePatch4D m_patch x₀ → SONGroup 3) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m_patch x₀ g →
        Γ_gap * gibbsVar (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                (T_exit k).s_plaq (T_exit k).β_eff (T_exit k).c_rect (T_exit k).Φ_loc τ u
                (patchUpdate ω σ)) g) :
    ∀ k : ℕ,
      swapDefect4D (SONGroup 3) F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)
        (TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 80 ∧
      cubicDefect (SONGroup 3) F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc k)
        (8 * TwoLoopRescaledSchedule4D.dyadicConfBase M₀ k) ≤ 1 / 120 :=
  mandatoryCover_shooting_and_lemmKnabe_formB (SONGroup 3)
    (d_sc := d_sc) F_sc (r₀ := r₀) (m_patch := m_patch) (M₀ := M₀) hr₀ hrm hmM
    (β_hi := β_hi) (C_rect := C_rect) (B_Φ := B_Φ) (Γ_gap := Γ_gap)
    hBΦ hLK hlen_M₀ (β_sc₀ := β_sc₀) hβ_sc₀ (δβ_sc := δβ_sc) hδ_sc_lo hδ_sc_zero
    as has_len T_exit hT_side hT_splaq hT_tube hp_h hp_f

end Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D
