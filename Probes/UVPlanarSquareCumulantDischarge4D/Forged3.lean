/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantDischarge4D

/-!
# Forged3: a Wick Family That Is Not Centred Claimed to Have a Zero Fourth Cumulant (`LEAN_RC=1`)

`wick_gff_foil_ursellCumulant4_eq_zero` concludes `ursellCumulant4 S_gff T = 0` for a family with
the Wick factorisation AND a vanishing one-point function (`hS1 : S_gff 1 F = 0`). This file hands
it a one-point function equal to `1` and claims the conclusion (must fail with a type mismatch at
`hS1_bad`).

The first form of this file claimed `∀ T₀, ursellCumulant4 W.schwinger T₀ = 0` from the field
`hUrsell4_ne_zero` of `GroundedYangMills4D`: a claim about a structure of another module, which no
theorem of this module entered. Rewritten 2026-11-21 so that the control is on this module.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D

theorem forged3_uncentred_wick_family_zero_cumulant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_car : FaithfulGaugeCarrier G d_F)
    (S_gff : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS1_bad : ∀ F : OffDiagSchwartzSubmodule 1, S_gff 1 F = 1)
    (hWick : ∀ T : SeparatedTestQuadruple4D,
      S_gff 4 (T.subProd (Function.Embedding.refl (Fin 4))) =
        S_gff 2 (T.subProd (quadEmb2 0 1 (by decide))) *
          S_gff 2 (T.subProd (quadEmb2 2 3 (by decide))) +
        S_gff 2 (T.subProd (quadEmb2 0 2 (by decide))) *
          S_gff 2 (T.subProd (quadEmb2 1 3 (by decide))) +
        S_gff 2 (T.subProd (quadEmb2 0 3 (by decide))) *
          S_gff 2 (T.subProd (quadEmb2 1 2 (by decide))))
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 S_gff T = 0 :=
  (wick_gff_foil_ursellCumulant4_eq_zero L F_car S_gff hS1_bad hWick
    N_lat a_lat β_lat Z_lat m).1
