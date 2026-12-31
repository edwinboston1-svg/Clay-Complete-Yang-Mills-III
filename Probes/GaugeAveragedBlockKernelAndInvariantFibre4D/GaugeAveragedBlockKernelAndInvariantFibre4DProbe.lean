import Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

/-- The degenerate instance: a constant kernel factor is its own average. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    (U : Link4D N → G) :
    gaugeAveraged G ν (fun _ ↦ (7 : ℝ)) U = 7 :=
  gaugeAveraged_const G ν 7 U

/-- The fibre density with the Haar-averaged kernel is invariant under every gauge change. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (V : Link4D Nc → G) (h : Site4D Nf → G) (U : Link4D Nf → G) :
    gaugeAveraged G (siteHaar4D G Nf)
          (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V)
          (gaugeTransform4D h U) *
        wilsonBoltzmann4D s β (gaugeTransform4D h U) =
      gaugeAveraged G (siteHaar4D G Nf)
          (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
        wilsonBoltzmann4D s β U :=
  (condFluctExpect_eq_haarAveraged_kernel_and_fibre_gauge_inv G hs hs_conj a β V).2 h U
