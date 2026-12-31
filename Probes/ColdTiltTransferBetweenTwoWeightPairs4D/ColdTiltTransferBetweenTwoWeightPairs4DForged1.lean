import Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

/-! Control 1 of `ColdTiltTransferBetweenTwoWeightPairs4D`:
CT4 with `≤` in the place of the strict gap under the bar. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ}
    {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    {ε bar : ℝ} (hε : 0 ≤ ε) (hgap : logPairDefect G Sh Sf + ε ≤ bar)
    (hbnd : ∀ t ∈ Set.Ico (0 : ℝ) 1, tiltPairDefect G Sh Rh Sf Rf t ≤ bar →
      tiltPairSlope G Sh Rh Sf Rf t ≤ ε) :
    logPairDefect G (fun V ↦ Sh V + Rh V) (fun V ↦ Sf V + Rf V) ≤
      logPairDefect G Sh Sf + ε :=
  logPairDefect_le_of_tiltSlope_at_cold G hSh hRh hSf hRf hε hgap hbnd
