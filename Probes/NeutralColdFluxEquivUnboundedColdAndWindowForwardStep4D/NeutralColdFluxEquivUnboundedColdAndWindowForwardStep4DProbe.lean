/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

/-!
# Positive probe (`K1`–`K4`) for
  `Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D`

- `K1`: `G2` at `SU2Group` with `su2SignTwists`.
- `K2`: known answer: `G1` at `SU2Group` IS its text, word for word (one side, the bars `1 / 160`
  and `1 / 325`).
- `K3`: `G5` at `SU2Group` used in both directions, and `G3`.
- `K4`: `G6` and `G7` at the gauge carrier `su2GaugeCarrier`.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

noncomputable section

/-- `K1`: the one-side form gives `(UNB)` at `SU2Group`. -/
theorem probe_k1_g2_su2 (hpt : NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  unboundedCold_of_neutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists hpt

/-- `K2`: `G1` unfolds to its text. -/
theorem probe_k2_g1_is_its_text :
    NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists ↔
      ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L),
        B ≤ β ∧ 0 ≤ β ∧
        (letI := hL
         SectorCold (secH SU2Group su2FundRep β L su2SignTwists.τ)
           (secF SU2Group su2FundRep β L su2SignTwists.τ) 0 (1 / 160)) ∧
        (letI := hL
         fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2SignTwists.τ ≤
           1 / 325) :=
  Iff.rfl

/-- `K3`: at `SU2Group`, `(UNB)` gives `hseq`, `hseq` gives `(UNB)`, and `hseq` gives `G1`. -/
theorem probe_k3_su2_equivalence :
    (UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) →
      NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists) ∧
    (NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists →
      UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep))) ∧
    (NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists →
      NeutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists) :=
  ⟨su2_unboundedCold_iff_neutralColdFluxSeqHyp.mp,
    su2_unboundedCold_iff_neutralColdFluxSeqHyp.mpr,
    neutralColdFluxPointHyp_of_seqHyp SU2Group su2FundRep su2SignTwists⟩

/-- `K4`: the forward step and the barrier form at `su2GaugeCarrier`. -/
theorem probe_k4_window_step_su2
    (hstep : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, β ≤ B →
      (∃ N : ℕ, 0 < N ∧ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N ≤ 1 / 80) →
      ∃ N' : ℕ, 0 < N' ∧
        swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β + δ) N' ≤ 1 / 80)
    (βc : ℝ) :
    UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) ∧
    ∃ β' : ℝ, βc ≤ β' ∧ ∃ N : ℕ, 0 < N ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β' N ≤ 1 / 80 := by
  have hU := unboundedCold_of_window_forward_step SU2Group su2GaugeCarrier hstep
  exact ⟨hU, hU βc⟩

end

end Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DProbe
