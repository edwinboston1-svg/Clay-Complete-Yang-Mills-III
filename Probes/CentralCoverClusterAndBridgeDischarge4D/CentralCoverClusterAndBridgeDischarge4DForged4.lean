/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralCoverClusterAndBridgeDischarge4D

/-!
# Forged Control 4: Local `gaugeTransform4D γ U` Weakened to Constant `fun _ ↦ g₀`

Weakens `hψ_gauge` in `covPartnerField_laws` (`CC1`) from arbitrary site-dependent gauge
transformations `γ : Site4D (cube4 N_m) → G_sc` to constant global conjugations `fun _ ↦ g₀`.
Refuted by the compiled `SUNGroup 2` open-link countermodel in
`k3_compiled_countermodels_for_all_four_controls.2.2.2`.
Must fail with `errors=1` (application type mismatch at `hψ_gauge`).
-/

set_option autoImplicit false

namespace Aperanton.CentralCoverClusterAndBridgeDischarge4DForged4

open Aperanton Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D

noncomputable section

theorem forged_constant_gauge_in_place_of_local_gauge
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (c_amp : FullChannelIdx4D → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ) (hθ : ∀ α, θ_sign α * θ_sign α = 1)
    (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (ψ_sc α m z))
    (hψ_gauge : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (g₀ : G_sc)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m z (gaugeTransform4D (fun _ ↦ g₀) U) = ψ_sc α m z U)
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (α : FullChannelIdx4D) (m : ℕ) :
    ∀ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      Continuous (covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ) :=
  (covPartnerField_laws F_sc hℓ M₁ K β_sc r_max_sc c_amp p_uv θ_sign hθ B_raw ψ_sc
    hψ_cont hψ_gauge hψ_shift hψ_bdd hψ_loc α m).1

end

end Aperanton.CentralCoverClusterAndBridgeDischarge4DForged4
