import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

open MeasureTheory Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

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

/- PROBE 2 (the degenerate instance: the hypotheses can be met). With the empty set of cells
   the sure event meets the hypothesis of `RPP4` (no cell is asked to be bad), the gain is 0,
   and the theorem returns its bound at every region, every reference patch, `θ = τ = 1`. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ : Finset (Site4D Nc))
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : Subtype (regNonTreeLinkSet hNf Λ) → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β (regNonTreeLinkSet hNf Λ)
        ((Set.univ : Set (Link4D Nf → G)).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + 1) *
              regionalCost R hNf a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) c U) +
            (1 + 1) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) -
          (((∅ : Finset (Site4D Nc)).card : ℕ) : ℝ) *
            min (β * 0) (a * ((0 : ℝ) / 2 - 128 * 0))) *
        ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) :=
  regional_badCellSet_stepSetCondExpect_le G R hd hNf ha hβ Λ ∅ (Finset.empty_subset Λ)
    le_rfl (by norm_num) hM hMε one_pos (by norm_num) MeasurableSet.univ Vc U
    (fun _ _ z hz ↦ absurd hz (Finset.notMem_empty z)) c

/- PROBE 3. The deficit of a pair of equal elements is 0, and the weighted triangle inequality
   at `θ = τ = 1` is the triangle inequality with the factor 2. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) (g : G) :
    pairDeficit R g g = 0 := pairDeficit_self R g

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (g h k : G) :
    pairDeficit R g k ≤ (1 + 1) * pairDeficit R g h + (1 + 1) * pairDeficit R h k :=
  pairDeficit_triangle_weighted R one_pos (by norm_num) g h k

/- PROBE 4 (the gain at one cell). A fine field with one plaquette of deficit at least `δ_f` in
   the cell `z` pays at least `min (β δ_f) (a (δ_w / 2 - 128 δ_f))` on the whole lattice. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β δ_f δ_w : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w) (z : Site4D Nc)
    (U : Link4D Nf → G) (V : Link4D Nc → G)
    (hz : ∃ q ∈ cellPlaqFinset (Nf := Nf) z,
      δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) :
    ∃ v₀ : Link4D Nc → G,
      ((({z} : Finset (Site4D Nc)).card : ℕ) : ℝ) *
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
        β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D Nf)),
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
          a * ∑ ℓ ∈ (Finset.univ : Finset (Link4D Nc)),
            (stapledPathDeficit R U ℓ (V ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) :=
  badCellSet_gain_le G R hNf ha hβ hδf hgap {z} Finset.univ Finset.univ
    (fun _ _ ↦ Finset.subset_univ _) (fun _ _ _ ↦ Finset.mem_univ _) U V
    (fun z' hz' ↦ by
      rw [Finset.mem_singleton.mp hz']
      exact Or.inl hz)
