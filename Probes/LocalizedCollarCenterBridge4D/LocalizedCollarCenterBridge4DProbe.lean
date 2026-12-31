/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalizedCollarCenterBridge4D

set_option autoImplicit false

namespace Aperanton.Probes.LocalizedCollarCenterBridge4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.LocalizedCollarCenterBridge4D

theorem k1_su2_linkHaar_singlePlaq_anchor_step_probe
    {H Δ : (Link4D (cube4 2) → SU2Group) → ℝ}
    (hH_m : AEStronglyMeasurable H (linkHaar4D SU2Group (cube4 2)))
    (hΔ_m : AEStronglyMeasurable Δ (linkHaar4D SU2Group (cube4 2)))
    {B_H B_Δ : ℝ} (hH_b : ∀ U, |H U| ≤ B_H) (hΔ_b : ∀ U, |Δ U| ≤ B_Δ)
    (Z_G : ℝ) {O : Fin 2 → (Link4D (cube4 2) → SU2Group) → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) (linkHaar4D SU2Group (cube4 2)))
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ U, |O i U| ≤ B_O) :
    let μ := linkHaar4D SU2Group (cube4 2)
    let H' : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦ H U + Δ U
    let Φ₀ := discreteGibbsCentered μ H Z_G (O 0)
    let Φ₁ := discreteGibbsCentered μ H Z_G (O 1)
    let Φ₀' := discreteGibbsCentered μ H' Z_G (O 0)
    let Φ₁' := discreteGibbsCentered μ H' Z_G (O 1)
    let E_Δ : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦ Real.exp (Δ U)
    let m_Δ : ℝ := discreteGibbsExpect μ H E_Δ
    discreteGibbsExpect μ H' (fun U ↦ Φ₀' U * Φ₁' U) -
        discreteGibbsExpect μ H (fun U ↦ Φ₀ U * Φ₁ U) =
      discreteGibbsCov μ H Φ₁ (fun U ↦ Φ₀ U * (E_Δ U - m_Δ)) / m_Δ -
        (discreteGibbsCov μ H Φ₀ (fun U ↦ E_Δ U - 1) *
          discreteGibbsCov μ H Φ₁ (fun U ↦ E_Δ U - 1)) / m_Δ ^ 2 :=
  (discrete_singlePlaq_twoPoint_anchor_step (linkHaar4D SU2Group (cube4 2))
    hH_m hΔ_m hH_b hΔ_b Z_G hO_m hO_b).2

theorem k2_plaqByPlaq_telescope_probe
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base : Ω → ℝ} (hA_m : AEStronglyMeasurable A_base μ)
    {B_A : ℝ} (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (Δ : ℕ → Ω → ℝ) (B_Δ : ℕ → ℝ)
    (hΔ_m : ∀ r : ℕ, AEStronglyMeasurable (Δ r) μ)
    (hΔ_b : ∀ (r : ℕ) (ω : Ω), |Δ r ω| ≤ B_Δ r)
    (Z_G : ℝ) {O : Fin 2 → Ω → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ ω, |O i ω| ≤ B_O) (K : ℕ) :
    let H_K := localizedStepAction A_base Δ K
    let H_0 := localizedStepAction A_base Δ 0
    discreteGibbsExpect μ H_K
        (fun ω ↦ discreteGibbsCentered μ H_K Z_G (O 0) ω *
          discreteGibbsCentered μ H_K Z_G (O 1) ω) -
      discreteGibbsExpect μ H_0
        (fun ω ↦ discreteGibbsCentered μ H_0 Z_G (O 0) ω *
          discreteGibbsCentered μ H_0 Z_G (O 1) ω) =
      ∑ r ∈ Finset.range K, localizedSinglePlaqStepTerm μ A_base Δ Z_G O r :=
  localized_plaqByPlaq_twoPoint_telescope_eq_sum μ hA_m hA_b Δ B_Δ hΔ_m hΔ_b Z_G hO_m hO_b K

theorem k3_centerCochain_cancel_probe
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    {s : G_sc → ℝ} (hs_cont : Continuous s) (β : ℝ)
    {M L : ℕ} [NeZero M] (z₀ : Site4D (cube4 M))
    {Φ_G : (Link4D (cube4 M) → G) → ℝ} (hΦG_cont : Continuous Φ_G)
    {F_ext : (Link4D (cube4 M) → G_sc) → ℝ} (hF_cont : Continuous F_ext)
    (hF_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        F_ext U₁ = F_ext U₂)
    {G_collar : Set (Link4D (cube4 M) → G_sc)} (hG_meas : MeasurableSet G_collar)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        (U₁ ∈ G_collar ↔ U₂ ∈ G_collar))
    {B_good M_sup C_span κ R : ℝ} (hB_nn : 0 ≤ B_good) (hM_nn : 0 ≤ M_sup)
    (hcond_good : ∀ W ∈ G_collar,
      |relBoxCondExpect G_sc s β M L z₀ (fun U ↦ Φ_G (fun e ↦ π_G (U e))) W| ≤ B_good)
    (hsup_le : ∀ U : Link4D (cube4 M) → G_sc,
      |F_ext U * Φ_G (fun e ↦ π_G (U e))| ≤ M_sup)
    (hspan_tail :
      ymExpect4D G_sc s β (cube4 M) (G_collarᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        C_span * Real.exp (-(κ * R)))
    (η : Link4D (cube4 M) → π_G.ker) (U : Link4D (cube4 M) → G_sc) :
    Φ_G (fun e ↦ π_G ((η e).1 * U e)) = Φ_G (fun e ↦ π_G (U e)) :=
  (local_centerCochain_relBox_collar_cancel_and_goodEvent_le π_G hπG_cont hs_cont β z₀
    hΦG_cont hF_cont hF_ext hG_meas hG_ext hB_nn hM_nn hcond_good hsup_le hspan_tail).1 η U

end Aperanton.Probes.LocalizedCollarCenterBridge4DProbe
