/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OffDiagZeroContactSchwingerDyson4D

/-! # Forged control 1 of `OffDiagZeroContactSchwingerDyson4D`: the spectator is asked to be
unchanged by the identity alone (a hypothesis on the observable of the lattice expectation); the
application must be refused at `hF_inv`. -/

set_option autoImplicit false

namespace Aperanton.OffDiagZeroContactSchwingerDyson4DForged1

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

theorem forged_spectator_identity_only
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_inv : ∀ (U : Link4D N → G), F (linkMul e₀ 1 U) = F U) :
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

end Aperanton.OffDiagZeroContactSchwingerDyson4DForged1
