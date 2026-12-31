import Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D

/- FORGED CONTROL. A false claim that must be rejected: the second difference of the free
   energies of three potentials claimed to be at most `0`, the fibre mean of the second
   difference of the potentials left out. For the potentials `Φ + 1`, `Φ + 1`, `Φ` the second
   difference is `2`. By the module's law it is at most the fibre mean of the second difference
   of the potentials along the moves. The statement that holds is taken from the module's law
   first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Tp Tm : (Link4D N → G) → (Link4D N → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (linkHaar4D G N) (linkHaar4D G N))
    (hTm : MeasurePreserving Tm (linkHaar4D G N) (linkHaar4D G N))
    {Φp Φm Φ : (Link4D N → G) → ℝ} (hΦp : Continuous Φp) (hΦm : Continuous Φm)
    (hΦ : Continuous Φ) :
    haarFreeEnergy Φp + haarFreeEnergy Φm - 2 * haarFreeEnergy Φ ≤ 0 := by
  have htrue := haarFreeEnergy_secondDifference_le_of_lift hTpc hTmc hTp hTm hΦp hΦm hΦ
  exact htrue
