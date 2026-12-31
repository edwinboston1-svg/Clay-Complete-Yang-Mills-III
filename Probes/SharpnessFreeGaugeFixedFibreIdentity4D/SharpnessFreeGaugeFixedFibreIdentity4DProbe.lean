import Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D
open Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D

/-- The known answer: with the same kernel in both roles the density is the fibre of the
    definition (kernel times Wilson's weight). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) (U : Link4D Nf → G) :
    (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V /
        gaugeAveraged G (siteHaar4D G Nf)
          (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U) *
      (gaugeAveraged G (siteHaar4D G Nf)
          (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V) U *
        wilsonBoltzmann4D s β U) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U :=
  gaugeFixed_density_same_sharpness G (siteHaar4D G Nf)
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V)
    (fun U' ↦ stapledBlockKer_pos G hs a U' V) (fun U' ↦ wilsonBoltzmann4D s β U') U
