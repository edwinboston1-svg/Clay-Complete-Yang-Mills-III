/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalizedCollarCenterBridge4D

set_option autoImplicit false

namespace Aperanton.Probes.LocalizedCollarCenterBridge4DForged3

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.LocalizedCollarCenterBridge4D

/-- Adversarial Forged3: bends `0 ≤ B_good` to `True` in
    `local_centerCochain_relBox_collar_cancel_and_goodEvent_le` (1 error, `0 ?m.`). -/
theorem forged3_centerCochain_bent_nonneg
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
    {B_good M_sup C_span κ R : ℝ} (hB_bad : True) (hM_nn : 0 ≤ M_sup)
    (hcond_good : ∀ W ∈ G_collar,
      |relBoxCondExpect G_sc s β M L z₀ (fun U ↦ Φ_G (fun e ↦ π_G (U e))) W| ≤ B_good)
    (hsup_le : ∀ U : Link4D (cube4 M) → G_sc,
      |F_ext U * Φ_G (fun e ↦ π_G (U e))| ≤ M_sup)
    (hspan_tail :
      ymExpect4D G_sc s β (cube4 M) (G_collarᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        C_span * Real.exp (-(κ * R))) :
    let Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦ Φ_G (fun e ↦ π_G (U e))
    |ymExpect4D G_sc s β (cube4 M) (fun U ↦ F_ext U * Φ_sc U)| ≤
      B_good * ymExpect4D G_sc s β (cube4 M) (fun U ↦ |F_ext U|) +
        M_sup * (C_span * Real.exp (-(κ * R))) :=
  (local_centerCochain_relBox_collar_cancel_and_goodEvent_le π_G hπG_cont hs_cont β z₀
    hΦG_cont hF_cont hF_ext hG_meas hG_ext (B_good := B_good) hB_bad hM_nn hcond_good hsup_le
    hspan_tail).2

end Aperanton.Probes.LocalizedCollarCenterBridge4DForged3
