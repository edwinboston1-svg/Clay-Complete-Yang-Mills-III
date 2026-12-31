import Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D

/- FORGED CONTROL. A false claim that must be rejected: the misalignment of the stapled paths
   of a coarse link claimed to be at most 0 at every fine field and every link value. It is
   the mean over the 192 stapled paths of `d − Re tr (hol⁻¹ v)`, which is above 0 as soon as
   one path is not aligned with the link value (argued at the definition
   `stapledLinkDeficit`). By the module's law it is at least 0. The statement that holds is
   taken from the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc) (v : carrierRange L) :
    stapledLinkDeficit L U ℓ₀ v ≤ 0 := by
  have htrue := stapledLinkDeficit_nonneg L U ℓ₀ v
  exact htrue
