import Aperanton.StapledLinkKernelUniformSupBound4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledLinkKernelUniformSupBound4D

/- FORGED CONTROL. A false claim that must be rejected: the link kernel is at most 1/2 at every
   fine field and every coarse link value (it integrates to one over the value; the probe
   proves that some value has a kernel above 1/2). -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤ 1 / 2 :=
  stapledLinkKer_le_poly_const G R hd a U ℓ v
