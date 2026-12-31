/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelContinuumDischarges4D

/-!
# Control `Forged1` for `Aperanton.MultiChannelContinuumDischarges4D`

The probe's `K7` with one bent piece: the lattice mixed Schwinger functions (expectations under
the lattice measure) are supplied as converging to ANOTHER family `S_other`, where
`quantum_trace_anomaly_of_renorm` asks for their convergence to the family `S_mix` that the bridge
hypothesis `hBridge` is about. Lean must refuse the argument `hLat_bad` with a type mismatch.

A first form of this control (2026-11-22 02:17 EST) bent the coupling of the lattice measure
(`β_lat m + 1`); Lean answered with a heartbeat timeout in `isDefEq`, which refuses nothing, and
that form was replaced by this one.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelContinuumDischarges4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D

theorem forged1_trace_anomaly_from_a_lattice_limit_to_another_family
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_0pp_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (P : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ m : ℕ, P.c_trace_sub m = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto P.Z_trace_mix atTop (𝓝 z_tr))
    (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (S_mix S_other : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_bad : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1)
        atTop (𝓝 (S_other n αs F)))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly))
    (f : SchwartzMap Spacetime4 ℂ) :
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
          (embedTag4D (.stress2pp μ μ)) f) =
      ((-z_tr : ℝ) : ℂ) •
        mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
          (embedTag4D .scalar0pp) f := by
  obtain ⟨_, htrace⟩ := quantum_trace_anomaly_of_renorm C R_aux N_lat a_lat β_lat φ_0pp
    hφ_0pp_cont P hc_sub_zero hz_tr_ne hZ_tr_lim wickPhase_inr S_mix hLat_bad tubeFn_mixed
    hHolo hPoly hBridge hpos_W
  exact htrace f

end Aperanton.MultiChannelContinuumDischarges4DForged1
