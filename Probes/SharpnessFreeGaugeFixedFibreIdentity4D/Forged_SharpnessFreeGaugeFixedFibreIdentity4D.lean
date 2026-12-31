import Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D
open Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D

/- FORGED CONTROL. It must fail on its claim: the average of the normalised gauge-fixing weight
   is claimed to be `2`; the theorem gives `1`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    (hν : ∀ (h : Site4D N → G) (φ : (Site4D N → G) → ℝ),
      ∫ g, φ (h * g) ∂ν = ∫ g, φ g ∂ν)
    {ρ₀ : (Link4D N → G) → ℝ} (hρ : Continuous ρ₀) (hpos : ∀ U, 0 < ρ₀ U)
    (U : Link4D N → G) :
    gaugeAveraged G ν (fun U' ↦ ρ₀ U' / gaugeAveraged G ν ρ₀ U') U = 2 :=
  gaugeAveraged_div_self_eq_one G ν hν hρ hpos U
