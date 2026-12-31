/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

/-! # Forged control 4 of `MultiChannelBallCondTaylorOPESynthesis4D`: the pair separation is
allowed up to the whole spectator distance in place of its half; the application must be refused
at `hz_spec`. -/

set_option autoImplicit false

namespace Aperanton.MultiChannelBallCondTaylorOPESynthesis4DForged4

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D

theorem forged_z_spec_whole
    {M r_loc n : ℕ} [NeZero M]
    {a δ_spec ρ : ℝ} {x₀ z : Spacetime4}
    (ha : 0 < a) (hδ_pos : 0 < δ_spec) (hz_pos : 0 < euclidNorm4 z)
    (hz_spec : euclidNorm4 z ≤ δ_spec)
    (hρ_pos : 0 < ρ) (h4ρ : 4 * ρ ≤ euclidNorm4 z)
    (ha_small : (16 * (r_loc + 4 : ℕ) : ℝ) * a ≤ euclidNorm4 z)
    (hbox : 8 * euclidNorm4 z ≤ (M : ℝ) * a)
    {x : SpacetimeN (n + 2)}
    (hx_bl : x ∈ ballN (n + 2) ((M : ℝ) * a / 4))
    (hx0 : euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (hx_spec : ∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) :
    let r_pair := mcboPairBallRadius (euclidNorm4 z) a
    let σ₀ := idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a⌋)
    let σ_L := idxSite (cube4 M) (cellIdx a (n + 2) x 0)
    let σ_R := idxSite (cube4 M) (cellIdx a (n + 2) x 1)
    let σ_C := idxSite (cube4 M)
      (cellIdx a (n + 1) (Fin.cons (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ)) 0)
    let σ_S : Fin n → Site4D (cube4 M) :=
      fun j ↦ idxSite (cube4 M) (cellIdx a (n + 2) x j.succ.succ)
    (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc σ_L e.1 → ballLinkPred M r_pair σ₀ e) ∧
    (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc σ_R e.1 → ballLinkPred M r_pair σ₀ e) ∧
    (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc σ_C e.1 → ballLinkPred M r_pair σ₀ e) ∧
    (∀ (j : Fin n) (e : Link4D (cube4 M)),
      SiteNear4D (cube4 M) r_loc (σ_S j) e.1 → ¬ ballLinkPred M r_pair σ₀ e)
    :=
  mcbo_pairBall_torus_separation ha hδ_pos hz_pos hz_spec hρ_pos h4ρ ha_small hbox hx_bl hx0 hx1
    hx_spec

end Aperanton.MultiChannelBallCondTaylorOPESynthesis4DForged4
