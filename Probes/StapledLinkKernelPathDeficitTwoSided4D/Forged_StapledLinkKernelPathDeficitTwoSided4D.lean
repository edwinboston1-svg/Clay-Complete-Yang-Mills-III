import Aperanton.StapledLinkKernelPathDeficitTwoSided4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D

/- FORGED CONTROL. A false claim that must be rejected: the link kernel is at least 2 at every
   fine field and every coarse link value (it integrates to one over the value; the probe
   proves that some value has a kernel below 2). -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} {a : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    (2 : ℝ) ≤ stapledLinkKer G (charPlaq G R) a U ℓ v :=
  exp_neg_mul_deficit_le_stapledLinkKer G R ha U ℓ v
