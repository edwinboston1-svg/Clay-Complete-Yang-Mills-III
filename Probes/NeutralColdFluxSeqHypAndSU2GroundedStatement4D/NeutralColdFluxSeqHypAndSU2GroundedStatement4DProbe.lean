/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D`

- `K1`: `N2` at `SU2Group` with `su2SignTwists`.
- `K2`: known answer: `N1` at `SU2Group` IS the hypothesis `hseq` of `PTFB1b`, word for word
  (the bar `1 / 160`, the half box, the limit `0`).
- `K3`: known answer: `N3` IS the Layer-2A bundle along `dyadicLastColdSchedule` for every
  divergent `K`.
- `K4`: `N5` restated and applied.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

noncomputable section

/-- `K1`: `N2` at `SU2Group`. -/
theorem probe_k1_n2_su2 (hseq : NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  unboundedCold_of_neutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists hseq

/-- `K2`: `N1` unfolds to `hseq`. -/
theorem probe_k2_n1_is_hseq :
    NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists ↔
      ∀ B : ℝ, ∃ (β : ℝ) (L_seq : ℕ → ℕ) (hL_nz : ∀ k : ℕ, NeZero (L_seq k)),
        B ≤ β ∧ 0 ≤ β ∧
        (∀ k : ℕ,
          letI := hL_nz k
          SectorCold (secH SU2Group su2FundRep β (L_seq k) su2SignTwists.τ)
            (secF SU2Group su2FundRep β (L_seq k) su2SignTwists.τ) 0 (1 / 160)) ∧
        Tendsto (fun k : ℕ ↦
          letI := hL_nz k
          fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L_seq k))
            su2SignTwists.τ) atTop (𝓝 0) :=
  Iff.rfl

/-- `K3`: `N3` unfolds to the bundle along the last-cold schedule. -/
theorem probe_k3_n3_is_bundle {ℓ_conf : ℝ} {M₀ : ℕ} [NeZero M₀] :
    Layer2AAlongLastColdHyp su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful
        ℓ_conf M₀ ↔
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful)
          ℓ_conf M₀ K
          (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup M₀) :=
  Iff.rfl

/-- `K4`: `N5` restated and applied. -/
theorem probe_k4_n5 {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hseq : NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists)
    (hlayer2A : Layer2AAlongLastColdHyp su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful ℓ_conf M₀) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :=
  su2_grounded_of_fluxSeq_and_layer2A hℓ hseq hlayer2A

end

end Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DProbe
