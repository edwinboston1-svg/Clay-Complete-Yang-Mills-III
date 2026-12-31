import Aperanton.TouchSplitPocketWeightByRemovalInequality4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D

/- FORGED CONTROL. A false claim that must be rejected: the density of the block step is the
   factor of the region times the factor of the rest WITH NO CONSTANT (the module proves the
   product with the constant `exp (β d |touch|)`; both factors are positive, so the claim asks
   `exp (β d |touch|) = 1`, which fails at every `β ≠ 0`, `d ≥ 1` and region that a plaquette
   touches; the probe shows `e ≠ 1`). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stapledBlockKer G (charPlaq G R) a U Vc * wilsonBoltzmann4D (charPlaq G R) β U =
      touchFactor G R hNf a β Λ Vc U * restFactor G R hNf a β Λ Vc U :=
  blockStepDensity_eq_touch_mul_rest G R hNf a β Λ Vc U
