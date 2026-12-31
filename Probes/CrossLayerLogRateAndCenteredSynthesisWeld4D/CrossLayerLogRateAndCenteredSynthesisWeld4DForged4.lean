/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

/-!
# Forged Control 4: Pointwise `curvQuad` Riemann Antisymmetry Bent to Symmetry
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.LorentzForwardTube4D Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

example
    (P : CurvatureRenormTower4D)
    (hCurv_bad : ∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 4))
      (U : Link4D (cube4 4) → SU2Group),
      latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep (fun _ ↦ 4)
          (fun _ _ _ ↦ 0) P (embedTag4D (.curvQuad j i k l)) m x U =
        latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep (fun _ ↦ 4)
          (fun _ _ _ ↦ 0) P (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep (fun _ ↦ 4)
          (fun _ _ _ ↦ 0) P (embedTag4D (.curvQuad i j l k)) m x U =
        -latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep (fun _ ↦ 4)
          (fun _ _ _ ↦ 0) P (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep (fun _ ↦ 4)
          (fun _ _ _ ↦ 0) P (embedTag4D (.curvQuad k l i j)) m x U =
        latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep (fun _ ↦ 4)
          (fun _ _ _ ↦ 0) P (embedTag4D (.curvQuad i j k l)) m x U)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 (cube4 4)
          1 n (fun r ↦ latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep
            (fun _ ↦ 4) (fun _ _ _ ↦ 0) P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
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
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
    ∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad j i k l)) = -ch (embedTag4D (.curvQuad i j k l)) :=
  (curvQuad_channelState_symmetries_of_pointwise_lattice
    su2IsCompactConnectedSimpleLieGroup.carrier su2FundRep (fun _ ↦ 4) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ _ _ ↦ 0) P hCurv_bad wickPhase_inr S_mix hLat_mix tubeFn_mixed hHolo hPoly hBridge
    hpos_W).1
