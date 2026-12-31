import Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D

open MeasureTheory Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D

/- PROBE 1 (the claim of the control is false). The one-rung conditional weight of the sure
   event is 1, on every region, so it is not at most 0. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β (regNonTreeLinkSet hNf Λ)
        ((Set.univ : Set (Link4D Nf → G)).indicator fun _ ↦ (1 : ℝ)) Vc U = 1 := by
  have h1 : (Set.univ : Set (Link4D Nf → G)).indicator (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ (1 : ℝ) := Set.indicator_univ _
  rw [h1]
  exact stepSetCondExpect_const G (continuous_charPlaq G R) a β _ 1 Vc U

/- PROBE 2 (the degenerate instance: the hypotheses can be met). At the empty region no coarse
   link is active and no plaquette is in the 1-collar, so both costs are 0: the hypotheses of
   `RDR2` hold for the sure event with `Gain = Cost = 0`, and the theorem returns its bound. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : Subtype (regNonTreeLinkSet hNf (∅ : Finset (Site4D Nc))) → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β
        (regNonTreeLinkSet hNf (∅ : Finset (Site4D Nc)))
        ((Set.univ : Set (Link4D Nf → G)).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc (∅ : Finset (Site4D Nc))).card * Real.exp (0 - 0) *
        (((1 : ℕ) : ℝ) ^ (d * (d * 2))) ^
          Fintype.card (Subtype (regNonTreeLinkSet hNf (∅ : Finset (Site4D Nc)))) := by
  have hT : regActiveCoarseLinks Nc (∅ : Finset (Site4D Nc)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun ℓ hℓ ↦ by
      rcases (Finset.mem_filter.mp hℓ).2 with h | h
      · exact Finset.notMem_empty _ h
      · exact Finset.notMem_empty _ h
  have hP : regCollarPlaquettes hNf (∅ : Finset (Site4D Nc)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun p hp ↦ by
      obtain ⟨z₀, hz₀, _⟩ := (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).2)).2
      exact Finset.notMem_empty _ hz₀
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  refine regional_stepSetCondExpect_indicator_le G R hd hNf ha β ∅ Nat.one_pos
    (ε := 5 * (d : ℝ) ^ 2) (by push_cast; nlinarith) MeasurableSet.univ Vc U c
    (fun u _ ↦ ⟨fun _ ↦ 1, ?_⟩) (fun u' _ ↦ ?_)
  · rw [hP, hT]
    simp
  · rw [hP, hT]
    simp

#print axioms regional_blockStepDensity_le
#print axioms regional_stepSetCondExpect_indicator_le
