import Aperanton.ThreeQuarterEntropyAndVirialSlack4D

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung Aperanton.HalfTimeEntropyAllCouplings4D
open Aperanton.ThreeQuarterEntropyAndVirialSlack4D

noncomputable section

-- Forged1 (anti-island coupling forgery on `swapDefect4D`):
-- Supplies coldness at `β'` while evaluating `gram_entropy_threeQuarter_eventually_le` at `β`.
theorem forged1_threeQuarter_wrong_beta
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) [NeZero m]
    (hA_forged : swapDefect4D G (charPlaq G R) β' (4 * m) ≤ 1 / 75) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ [DecidableEq (SliceMode (slice4 (2 * m)) d K)]
      (i₀ : SliceMode (slice4 (2 * m)) d K),
      (∀ i, gramEig G (slice4 (2 * m)) R β K i ≤ gramEig G (slice4 (2 * m)) R β K i₀) →
      2 * ∑ i ∈ Finset.univ.erase i₀,
          gramRatio G (slice4 (2 * m)) R β K i₀ i ^ (4 * m) *
            Real.log (1 / gramRatio G (slice4 (2 * m)) R β K i₀ i ^ (4 * m)) ≤
        560 / 69 * (polyAxis0Defect G R β K (4 * m) (slice4 (2 * m)) *
          (Real.log (1 / polyAxis0Defect G R β K (4 * m) (slice4 (2 * m))) +
            (exactAxis0Defect G R β (3 * m) (slice4 (2 * m)) + ε) + Real.log 2)) :=
  gram_entropy_threeQuarter_eventually_le G R hβ m hA_forged hε

end
