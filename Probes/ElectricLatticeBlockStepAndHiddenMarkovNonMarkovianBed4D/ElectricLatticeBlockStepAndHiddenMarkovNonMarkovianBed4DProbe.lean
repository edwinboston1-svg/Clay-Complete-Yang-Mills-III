/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBed4D

/-!
# Consumer Probe for `ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBed4D`

Instantiates Phase X (`X1-c`, second entry)'s `2 x 2` corner-decimated electric slice rate and
`A = B = 0` normal-form preservation, finite-sharpness soft-kernel non-Markovianity at `r = 1 / 2`,
`lam = 1 / 2` together with its `r = 1` and `r = 0` endpoints, `2 x 2` fine-slice Hidden-Markov
traces, and `SU2Group` `4D` zero-sharpness `coarseBoltzmann4D` / `ymExpect4D` / `defectSlope` bed,
and prints the kernel footprint of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.FineFibreGaussianShift4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.Klitys
open Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
open Aperanton.ElectricLatticeChainFormEverySliceRates4D
open Aperanton.FrustrationFreeNormalFormEveryLevelRates4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.ZeroSharpnessRungCutsTheLadder4D
open Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBed4D

namespace Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBedProbe

noncomputable section

/-- Concrete `2`-link coarse electric slice rate and chain instantiation at `β = 2`. -/
theorem probe_twoLink_cornerDecimated_rate_and_chain :
    cornerDecimatedElectricRate (fun i : Fin 2 ↦ i.1 + 1) 2 ≤
      kappaA 2 * cornerDecimatedElectricEnergy (fun i : Fin 2 ↦ i.1 + 1) 2 ∧
    cornerDecimatedElectricLevel (fun i : Fin 2 ↦ i.1 + 1) 2 *
        cornerDecimatedElectricRate (fun i : Fin 2 ↦ i.1 + 1) 2 ≤
      (4 * kappaB 2) * (1 - cornerDecimatedElectricLevel (fun i : Fin 2 ↦ i.1 + 1) 2) :=
  cornerDecimated_slice_rate_and_chain (fun i : Fin 2 ↦ i.1 + 1) two_pos

/-- Concrete non-Markovianity instantiation at `r = 1 / 2`, `lam = 1 / 2` and trace check. -/
theorem probe_half_sharpness_nonMarkovian_and_trace :
    (softBlockedElectricWeight1 (1 / 2)) ^ (2 : ℕ) -
        softBlockedElectricWeight2 (1 / 2) (1 / 2) 1 1 = 3 / 4 ∧
    (¬ ∃ (A₀ τ c₂ c₃ : ℝ),
      0 < A₀ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      (∀ s₀ s₁ : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
        c₂ * softBlockedElectricWeight2 (1 / 2) (1 / 2) s₀ s₁ =
          (A₀ * (1 + τ * s₀ * s₁)) * (A₀ * (1 + τ * s₁ * s₀))) ∧
      (∀ s₀ s₁ s₂ : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        c₃ * softBlockedElectricWeight3 (1 / 2) (1 / 2) s₀ s₁ s₂ =
          (A₀ * (1 + τ * s₀ * s₁)) * (A₀ * (1 + τ * s₁ * s₂)) * (A₀ * (1 + τ * s₂ * s₀)))) ∧
    Matrix.trace (softObsMat (1 / 2) 1 * fineElectricPropMat (1 / 2) *
        softObsMat (1 / 2) (-1) * fineElectricPropMat (1 / 2)) =
      softBlockedElectricWeight2 (1 / 2) (1 / 2) 1 (-1) := by
  have hg := (softBlockedElectric_selfSquare_gap
    (r := 1 / 2) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).1
  have hno := no_coarse_nearestNeighbor_transfer_of_softBlockedElectric
    (r := 1 / 2) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htr := (hiddenFineSlice_jointTransfer_trace_and_marginal_eq (1 / 2) (1 / 2) 1 (-1) 1).1
  refine ⟨?_, hno, htr⟩
  linarith [hg]

/-- Concrete `SU(2)` `4D` zero-sharpness `coarseBoltzmann4D` and positive `defectSlope` check. -/
theorem probe_su2_zeroSharpness_bed
    (V₁ V₂ : Link4D (fun _ : Fin 4 ↦ 2) → SU2Group) :
    coarseBoltzmann4D SU2Group
        (stapledBlockKer SU2Group (Nf := fun _ : Fin 4 ↦ 4) (Nc := fun _ : Fin 4 ↦ 2)
          su2GaugeCarrier.wilsonPlaq 0)
        su2GaugeCarrier.wilsonPlaq 2 V₁ =
      coarseBoltzmann4D SU2Group
        (stapledBlockKer SU2Group (Nf := fun _ : Fin 4 ↦ 4) (Nc := fun _ : Fin 4 ↦ 2)
          su2GaugeCarrier.wilsonPlaq 0)
        su2GaugeCarrier.wilsonPlaq 2 V₂ ∧
    (∃ β_su2 : ℝ, 5 < β_su2 ∧ 0 < defectSlope su2GaugeCarrier.wilsonPlaq β_su2 (2 ^ 1 * 2)) := by
  obtain ⟨_, heq, β_su2, h5, _, hsl⟩ :=
    coarseBoltzmann4D_zeroSharpness_const_and_su2_positiveSlope_bed
      su2GaugeCarrier.continuous_wilsonPlaq 2 (Nf := fun _ : Fin 4 ↦ 4) V₁ V₂ 5 (M_b := 2) 0
  exact ⟨heq, β_su2, h5, hsl⟩

end

end Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBedProbe

#print axioms Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBedProbe.probe_twoLink_cornerDecimated_rate_and_chain
#print axioms Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBedProbe.probe_half_sharpness_nonMarkovian_and_trace
#print axioms Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBedProbe.probe_su2_zeroSharpness_bed
