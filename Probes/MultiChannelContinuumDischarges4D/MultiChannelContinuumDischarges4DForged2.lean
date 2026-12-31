/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelContinuumDischarges4D

/-!
# Control `Forged2` for `Aperanton.MultiChannelContinuumDischarges4D`

The probe's `K1` with one bent piece: the reflection factor of the pseudoscalar observable on
`su2GaugeCarrier` is claimed to be `1` where `hypercubeTag_cellRefl0_exact` gives `-1`.
Lean must refuse the term `hps` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelContinuumDischarges4DForged2

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.MultiChannelContinuumDischarges4D

theorem forged2_pseudoscalar_reflection_factor_one
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (Z_lat β_lat : ℕ → ℝ) (P : CurvatureRenormTower4D) (m : ℕ)
    (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → SU2Group) :
    latticeChannelObs4D su2GaugeCarrier su2GaugeCarrier.rep N_lat
        (fun j : ℕ ↦ rescaledCubeField su2GaugeCarrier (Z_lat j) (β_lat j) (cube4 (N_lat j))) P
        (embedTag4D .pseudoscalar0mp) m (cellRefl0 x) U =
      (1 : ℝ) * latticeChannelObs4D su2GaugeCarrier su2GaugeCarrier.rep N_lat
        (fun j : ℕ ↦ rescaledCubeField su2GaugeCarrier (Z_lat j) (β_lat j) (cube4 (N_lat j))) P
        (embedTag4D .pseudoscalar0mp) m x (reflLinkConfig0 U) := by
  obtain ⟨_, hps, _⟩ := hypercubeTag_cellRefl0_exact su2GaugeCarrier su2GaugeCarrier.rep
    N_lat Z_lat β_lat P m x U
  exact hps

end Aperanton.MultiChannelContinuumDischarges4DForged2
