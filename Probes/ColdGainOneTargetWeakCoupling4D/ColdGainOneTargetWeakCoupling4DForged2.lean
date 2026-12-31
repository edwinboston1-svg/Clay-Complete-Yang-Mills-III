import Aperanton.ColdGainOneTargetWeakCoupling4D

/-! Control 2 of `ColdGainOneTargetWeakCoupling4D`:
CG7 without the condition that the coupling map is onto: the theorem is applied to every
argument but that one. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.BalabanDefectDescent4D
open Aperanton.ColdGainOneTargetWeakCoupling4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryRGContract C β_UV) {β₁ δ : ℝ} (hβ₁ : β_UV ≤ β₁) (hδ : 0 < δ)
    (herr : ∀ b : ℝ, β₁ ≤ b → S.C_step * Real.exp (-S.κ * b) ≤ 3 / 1600) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ :=
  coldGain_of_singleStep13_of_onto S hβ₁ hδ herr
