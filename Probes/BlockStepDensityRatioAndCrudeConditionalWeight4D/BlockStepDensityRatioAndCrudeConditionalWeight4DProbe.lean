import Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

open MeasureTheory Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

/- PROBE 1 (the claim of the control is false). The product of small balls has positive Haar
   mass, so its mass is not at most 0. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {ι : Type*} [Fintype ι] (c : ι → G) :
    0 < ((Measure.pi fun _ : ι ↦ probHaar G)
      {u : ι → G | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * u i) < ε}).toReal :=
  lt_of_lt_of_le (pow_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hM) _)) _)
    (pi_ball_mass_ge G R hM hMε c)

/- PROBE 2 (the degenerate instance of the density ratio). With equal fine fields and empty
   sets of links and plaquettes the factor of the bound is 1: the bound is an equality. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {a : ℝ} (ha : 0 ≤ a) (β : ℝ) (U : Link4D Nf → G) (V v₀ : Link4D Nc → G) :
    stapledBlockKer G (charPlaq G R) a U V * wilsonBoltzmann4D (charPlaq G R) β U ≤
      stapledBlockKer G (charPlaq G R) a U V * wilsonBoltzmann4D (charPlaq G R) β U := by
  have h := blockStepDensity_le_of_two_fields G R hd ha β U U V ∅ ∅
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) v₀
  simpa using h

/- PROBE 3 (the event that never occurs). The conditional weight of the empty event is at most
   `0 * (M ^ (2 d²)) ^ |S|`: the hypothesis of the density ratio holds with `θ = 0`. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) (c : Subtype S → G) :
    Aperanton.FinestSliceConditionalMeanIsOneRungMean4D.stepSetCondExpect G
        (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        ((∅ : Set (Link4D Nf → G)).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      0 * ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S) :=
  stepSetCondExpect_indicator_le_of_ball G R a β S hM hMε MeasurableSet.empty le_rfl Vc U c
    (fun _ _ hu _ ↦ absurd hu (Set.notMem_empty _))

#print axioms blockStepDensity_le_of_two_fields
#print axioms stepSetCondExpect_indicator_le_of_ball
