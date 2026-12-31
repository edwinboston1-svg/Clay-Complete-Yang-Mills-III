import Aperanton.OneRungFourPointRatioEnlargement4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungFourPointRatioEnlargement4D

/- PROBE (the known answer at the empty set). The one-rung integral over NO links is the
   kernel times Wilson's weight times the function, at the configuration. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (h : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun _ ↦ False) h Vc U =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vc * wilsonBoltzmann4D s β U * h U := by
  have hp : ∀ u : Subtype (fun _ : Link4D Nf ↦ False) → G,
      patchLinks (fun _ ↦ False) u U = U :=
    fun u ↦ funext fun e ↦ patchLinks_of_neg (fun _ ↦ False) u U (fun hF ↦ hF)
  unfold stepSetIntegral
  simp only [hp]
  rw [integral_const, probReal_univ, one_smul]

#print axioms stepSetIntegral_fourPoint_union
#print axioms stepSetCondExpect_two_sided_of_fourPoint
