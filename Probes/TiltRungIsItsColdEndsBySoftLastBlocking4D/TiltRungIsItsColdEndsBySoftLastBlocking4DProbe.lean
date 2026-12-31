import Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
import Aperanton.PerfectDecimation

/-! Known answers of `TiltRungIsItsColdEndsBySoftLastBlocking4D` (the plan of record, candidate
C3, "STAKE OF ACT d"): RS5 at `b = b'`; for SU(2), a rung between ANY two couplings of the proved
window, up or down; the gain of root 805's TR2 from cold steps, through RS6. -/

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Known answer: a rung from a coupling to itself exists exactly when the coupling is cold. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b : ℝ} (hb : 0 ≤ b) :
    TiltRung G C b b ↔ ColdCoupling (swapDefect4D G C.wilsonPlaq) b := by
  rw [tiltRung_iff_cold_ends G C hb hb]
  exact and_self_iff

/-- Known answer, SU(2): between ANY two couplings of the proved window `[0, 241/2000]` there
    is a rung, up or down. The rung carries no direction and no step of its own. -/
example {b b' : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 241 / 2000) (hb' : 0 ≤ b')
    (hb'1 : b' ≤ 241 / 2000) : TiltRung SU2Group su2GaugeCarrier b b' := by
  obtain ⟨N₁, hN₁⟩ := su2_cold_window_le_241
  have hpos : 0 < max N₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  exact (tiltRung_iff_cold_ends SU2Group su2GaugeCarrier hb hb').mpr
    ⟨⟨max N₁ 1, hpos, hN₁ _ (le_max_left _ _) b hb hb1⟩,
      ⟨max N₁ 1, hpos, hN₁ _ (le_max_left _ _) b' hb' hb'1⟩⟩

/-- Known answer: the gain of root 805's TR2, read from cold steps alone through RS6. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hδ : 0 ≤ δ)
    (h : ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) (b + δ)) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ :=
  coldGain_of_tiltRungs G C hβ₁ hδ ((tiltRungs_iff_cold_steps G C hβ₁ hδ).mpr h)

end
