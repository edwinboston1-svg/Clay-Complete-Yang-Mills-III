import Aperanton.SignedWilsonIntervals4D

/-!
# A forged claim on SignedWilsonIntervals4D

THE CLAIM: a nonnegative integral of the balance on an interval gives a setting of the interval
at which the box is cold, that is, reads at most 1/80.  The module proves the bar 1/45: the
balance is 46 Z_full - 45 Z_half^2, and its sign bounds the reading by log (46/45).

STAKED BEFORE THE RUN: one error, a type mismatch at the term select_interval F N hl hlu hs
(the bar 1/45 of the module where the bar 1/80 is claimed).
-/

set_option autoImplicit false

open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SignedWilsonIntervals4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)

example (N : ℕ) [NeZero N] {r l u : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hs : 0 ≤ ∫ t in l..u, balance F N r t) :
    ∃ t ∈ Icc l u, swapDefect4D G F.wilsonPlaq t N ≤ 1 / 80 :=
  select_interval F N hl hlu hs

end
