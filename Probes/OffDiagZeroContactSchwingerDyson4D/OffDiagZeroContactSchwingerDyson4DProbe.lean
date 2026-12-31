/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OffDiagZeroContactSchwingerDyson4D

/-! # Probe of `OffDiagZeroContactSchwingerDyson4D`: its four theorems restated, each proved by
one application -/

set_option autoImplicit false

namespace Aperanton.OffDiagZeroContactSchwingerDyson4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.CentreFluxEater4D
open Aperanton.Psychrotes
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.ClayMillenniumSpec4D (OffDiagSchwartzSubmodule)
open Aperanton.ClayCompleteJaffeWittenTarget4D (latticeMixedSchwinger latticeMixedSiteCorr)
open Aperanton.ClayCompleteJaffeWittenTarget4D (latticeMixedSiteCorrSites)
open Aperanton.OffDiagZeroContactSchwingerDyson4D

theorem probe_ymExpect4D_linkDisjoint_schwingerDyson_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_inv : ∀ (g : G) (U : Link4D N → G), F (linkMul e₀ g U) = F U) :
    (∀ g : G,
      ymExpect4D G s β N
        (fun U ↦ F U * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1)) = 0) ∧
    (∀ (γ : ℝ → G), γ 0 = 1 →
      ∀ (ds_p : Plaquette4D N → (Link4D N → G) → ℝ),
      (∀ p ∈ linkStaplePlaquettes N e₀, Continuous (ds_p p)) →
      ∀ {δ Ks : ℝ}, 0 < δ →
      (∀ (U : Link4D N → G) (p : Plaquette4D N), p ∈ linkStaplePlaquettes N e₀ →
        ∀ t ∈ Metric.ball 0 δ,
        ∃ dst : ℝ,
          HasDerivAt (fun τ ↦ s (plaquetteHolonomy4D (linkMul e₀ (γ τ) U) p)) dst t ∧
          |dst| ≤ Ks ∧ (t = 0 → dst = ds_p p U)) →
      ymExpect4D G s β N
        (fun U ↦ F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) = 0)
    :=
  ymExpect4D_linkDisjoint_schwingerDyson_zero hs β e₀ hF hF_inv

theorem probe_finsetProd_linkMul_inv_and_schwingerDyson_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N)
    {ι : Type*} (I : Finset ι) (Φ : ι → (Link4D N → G) → ℝ)
    (hΦ_cont : ∀ i ∈ I, Continuous (Φ i))
    (hΦ_inv : ∀ i ∈ I, ∀ (g : G) (U : Link4D N → G), Φ i (linkMul e₀ g U) = Φ i U) :
    (∀ (g : G) (U : Link4D N → G),
      (∏ i ∈ I, Φ i (linkMul e₀ g U)) = ∏ i ∈ I, Φ i U) ∧
    (∀ g : G,
      ymExpect4D G s β N
        (fun U ↦ (∏ i ∈ I, Φ i U) *
          (Real.exp (linkMulDeltaAction s β e₀ g U) - 1)) = 0) ∧
    (∀ (γ : ℝ → G), γ 0 = 1 →
      ∀ (ds_p : Plaquette4D N → (Link4D N → G) → ℝ),
      (∀ p ∈ linkStaplePlaquettes N e₀, Continuous (ds_p p)) →
      ∀ {δ Ks : ℝ}, 0 < δ →
      (∀ (U : Link4D N → G) (p : Plaquette4D N), p ∈ linkStaplePlaquettes N e₀ →
        ∀ t ∈ Metric.ball 0 δ,
        ∃ dst : ℝ,
          HasDerivAt (fun τ ↦ s (plaquetteHolonomy4D (linkMul e₀ (γ τ) U) p)) dst t ∧
          |dst| ≤ Ks ∧ (t = 0 → dst = ds_p p U)) →
      ymExpect4D G s β N
        (fun U ↦ (∏ i ∈ I, Φ i U) *
          (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) = 0)
    :=
  finsetProd_linkMul_inv_and_schwingerDyson_zero hs β e₀ I Φ hΦ_cont hΦ_inv

theorem probe_offDiag_latticeMixedSchwinger_eq_anomDiff_and_tendsto_iff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G : ℕ → ℝ)
    (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_lat k : ℝ) * a_lat k) atTop atTop)
    {m_ord : ℕ} (i₀ : Fin (m_ord + 1))
    (base_φ : ∀ k : ℕ, Fin (m_ord + 1) →
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hbase_cont : ∀ (k : ℕ) (j : Fin (m_ord + 1)) (x : Site4D (cube4 (N_lat k))),
      Continuous (base_φ k j x))
    (D_ward E_sd : ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hD_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (D_ward k x))
    (hE_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (E_sd k x))
    {R_loc : ℝ} (hR_loc : 0 ≤ R_loc)
    (hzero_offDiag : ∀ {δ : ℝ}, 0 < δ → ∀ k : ℕ, R_loc * a_lat k < δ →
      ∀ y ∈ offDiagShell4D (m_ord + 1) δ,
        y ∈ ballN (m_ord + 1) ((N_lat k : ℝ) * a_lat k / 4) →
        latticeMixedSiteCorr s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
          (Function.update (base_φ k) i₀ (E_sd k)) y = 0)
    (G_s : OffDiagSchwartzSubmodule (m_ord + 1)) :
    (∀ᶠ k : ℕ in atTop,
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (D_ward k)) G_s.1 =
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (fun x U ↦ D_ward k x U - E_sd k x U)) G_s.1) ∧
    (Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
          (Function.update (base_φ k) i₀ (D_ward k)) G_s.1)
        atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
          (Function.update (base_φ k) i₀ (fun x U ↦ D_ward k x U - E_sd k x U)) G_s.1)
        atTop (𝓝 0))
    :=
  offDiag_latticeMixedSchwinger_eq_anomDiff_and_tendsto_iff hs N_lat a_lat β_G ha_pos ha_zero hIR
    i₀ base_φ hbase_cont D_ward E_sd hD_cont hE_cont hR_loc hzero_offDiag G_s

theorem probe_su2_offDiag_plaq_zero_vs_onDiag_shift_pos
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    let s := su2GaugeCarrier.wilsonPlaq
    let e₀ : Link4D (cube4 L) := (0, 0)
    let p_mag : Plaquette4D (cube4 L) := (0, ⟨(1, 2), by decide⟩)
    (∀ (β : ℝ) (g : SU2Group),
      ymExpect4D SU2Group s β (cube4 L)
        (fun U ↦ s (plaquetteHolonomy4D U p_mag) *
          (Real.exp (linkMulDeltaAction s β e₀ g U) - 1)) = 0) ∧
    (∀ {β : ℝ}, β ≠ 0 →
      0 < ymExpect4D SU2Group s β (cube4 L)
        (fun U ↦ (1 - Real.exp (-linkMulDeltaAction s β e₀ su2NegOne U)) *
          (Real.exp (linkMulDeltaAction s β e₀ su2NegOne U) - 1)))
    :=
  su2_offDiag_plaq_zero_vs_onDiag_shift_pos hL

end Aperanton.OffDiagZeroContactSchwingerDyson4DProbe
