/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MasterMinimalCoreContinuumGap4D

/-!
# Forged Control 1: `UnboundedCold` Bent to Single-Coupling Coldness on `SUNGroup 2` `swapDefect4D`
-/

set_option autoImplicit false

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh Aperanton.CubeMeshContraction4D
open Aperanton.MasterMinimalCoreContinuumGap4D

example
    (hU_bad : ∃ N : ℕ, 0 < N ∧
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq 0 N ≤ 1 / 80)
    (hWalls : ∀ (nb k N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, 0 < nb m) →
      Tendsto k atTop atTop →
      (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * nb m)) →
      (∀ m : ℕ, a_lat m = (1 : ℝ) / (nb m : ℝ)) →
      (∀ m : ℕ, 0 < β_lat m) →
      Tendsto β_lat atTop atTop →
      (∀ m : ℕ, swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
        (β_lat m) (nb m) ≤ 1 / 80) →
      (∀ m : ℕ, 0 < latVar
        (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
        (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq)
        3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos) →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (n : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
            |siteCorr (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
              (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (selfNorm (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (plaqCubeCellField
                  (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq)
                3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos) n y| ≤
              C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) ∧
        (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                  (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField
                    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq)
                  3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos) n
                (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger
                (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                  (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField
                    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq)
                  3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos) n F_s.1)
            atTop (𝓝 0)) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (cubeFam (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier
              N_lat a_lat β_lat 3 (by norm_num) 1 one_pos
              witnessF witnessF_bdd witnessF_pos m) T₀‖)) :
    Nonempty (GroundedYangMills4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))) :=
  groundedYangMills4D_of_unboundedCold_selfNorm_minimal (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) one_pos hU_bad hWalls
