import Aperanton.SparseWilsonGrid4D

/-!
# A forged claim on SparseWilsonGrid4D

THE CLAIM: the cold schedule on a rescaled base follows from the minima of the costs of the
rungs tending to ONE.  The module asks that they tend to zero: a minimum near one admits rungs
at which every node within the unit offset has a score above the bar 1/60.

STAKED BEFORE THE RUN: one error, a type mismatch at the argument hlim (the limit 1 where the
limit 0 is asked).
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SignedWilsonIntervals4D Aperanton.SparseWilsonGrid4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
  (M : ℕ) [NeZero M]

example {b ε q : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b) (hε : 0 < ε) (hq : 0 < q)
    (hlim : Tendsto (minimumCost F M b ε q) atTop (𝓝 1)) :
    ∃ (j : ℕ) (e : ℕ → ℝ), ColdSchedule F (dyadicConfBase (16 * M) j)
      (b + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) e :=
  schedule_of_minimum F M hb hε hq hlim

end
