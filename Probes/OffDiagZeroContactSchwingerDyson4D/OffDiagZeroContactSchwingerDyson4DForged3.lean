/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OffDiagZeroContactSchwingerDyson4D

/-! # Forged control 3 of `OffDiagZeroContactSchwingerDyson4D`: the vanishing of the lattice mixed
site correlation off the diagonal is weakened to an inequality (a hypothesis on the lattice
measure); the application must be refused at `hzero_offDiag`. -/

set_option autoImplicit false

namespace Aperanton.OffDiagZeroContactSchwingerDyson4DForged3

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

theorem forged_zero_to_nonpos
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
          (Function.update (base_φ k) i₀ (E_sd k)) y ≤ 0)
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

end Aperanton.OffDiagZeroContactSchwingerDyson4DForged3
