import Aperanton.PyramidFinestSliceIntegratedWeight4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D

/- PROBE (the known answer). The one-rung partition integral over NO links is the kernel times
   Wilson's weight at the configuration. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (a β : ℝ)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetPartition G s a β (fun _ : Link4D Nf ↦ False) Vc U =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vc * wilsonBoltzmann4D s β U := by
  have hp : ∀ u : Subtype (fun _ : Link4D Nf ↦ False) → G,
      patchLinks (fun _ ↦ False) u U = U := fun u ↦ by
    funext e
    exact patchLinks_of_neg _ u U not_false
  unfold stepSetPartition
  simp_rw [hp]
  rw [integral_const, probReal_univ, one_smul]

#print axioms trajCondPartition_finestLevel_eq
#print axioms pyrCondExpect_eq_lower_mean_of_slice_mean
