import Aperanton.ColdGainOneTargetWeakCoupling4D

/-! Known answers of `ColdGainOneTargetWeakCoupling4D`:
CG1 for the defect that is zero everywhere (every coupling is cold, so (UNB) holds by hand);
the chain `InterfaceIRung3` to `ColdGain` to (UNB); CG8 in both directions. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.BalabanDefectDescent4D
open Aperanton.ColdGainOneTargetWeakCoupling4D

/-- CG1 for the zero defect, threshold `0`, step `1`. -/
example : UnboundedCold (fun (_ : ℝ) (_ : ℕ) ↦ (0 : ℝ)) :=
  unboundedCold_of_coldGain (δ := 1) one_pos
    (fun b _ _ ↦ ⟨b + 1, le_rfl, 1, one_pos, by norm_num⟩)
    (le_refl (0 : ℝ)) ⟨1, one_pos, by norm_num⟩

/-- The chain: the library's forward contract gives the gain, which gives (UNB). -/
example {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {β_UV δ : ℝ} (hδ : 0 < δ)
    (R3 : InterfaceIRung3 A β_UV)
    (hgain : ∀ b : ℝ, β_UV ≤ b → b + δ ≤ R3.step b)
    (he : ∀ b : ℝ, β_UV ≤ b → R3.ε b ≤ 3 / 1600)
    {b₀ : ℝ} (hb₀ : β_UV ≤ b₀) (hc : ColdCoupling A b₀) : UnboundedCold A :=
  unboundedCold_of_coldGain hδ (coldGain_of_rung3 IC R3 hgain he) hb₀ hc

/-- CG8, from (UNB). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (h : UnboundedCold (swapDefect4D G C.wilsonPlaq)) :
    ColdGain (swapDefect4D G C.wilsonPlaq) 0 1 :=
  (carrier_unboundedCold_iff_coldGain_from_zero G C one_pos).mp h

/-- CG8, to (UNB). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (h : ColdGain (swapDefect4D G C.wilsonPlaq) 0 1) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  (carrier_unboundedCold_iff_coldGain_from_zero G C one_pos).mpr h
