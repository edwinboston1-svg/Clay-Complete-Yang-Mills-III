import Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

/-! Control 2 of `ColdTiltTransferBetweenTwoWeightPairs4D`:
CT5 with no positivity of the second pair: the two positivity proofs of `Q` are left out.
Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] (P Q : BoxPair G L)
    (hPh : ∀ U, 0 < P.half U) (hPf : ∀ V, 0 < P.full V)
    {ε bar : ℝ} (hε : 0 ≤ ε) (hgap : pairDefect G P + ε < bar)
    (hbnd : PairTiltBoundAtCold G P Q ε bar) :
    pairDefect G Q ≤ pairDefect G P + ε :=
  pairDefect_le_of_pairTiltBoundAtCold G P Q hPh hPf hε hgap hbnd
