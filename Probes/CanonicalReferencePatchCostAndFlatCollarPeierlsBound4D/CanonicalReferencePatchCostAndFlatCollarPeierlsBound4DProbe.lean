import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

/- Two facts on the unit configuration, used by the probes: its plaquettes have the deficit 0,
   and its corner paths are at the deficit 0 from the unit. -/
theorem probe_plaqDeficit_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p) ≤ 0 := by
  have h : plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
    unfold plaquetteHolonomy4D
    simp
  rw [h, charPlaq_one_dim R]
  exact (sub_self _).le

theorem probe_wireDeficit_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (x : Site4D Nf) (μ : Fin 4) :
    (d : ℝ) - charPlaq G R
      ((longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) x μ)⁻¹ * 1) ≤ 0 := by
  have h : (longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) x μ)⁻¹ * 1 = 1 := by
    unfold longTwoStep
    simp
  rw [h, charPlaq_one_dim R]
  exact (sub_self _).le

/- PROBE 1 (the claim of the control is false). With the empty set of cells the event of `CRP5`
   is the sure event, and its one-rung conditional weight is 1 on every region, so it is not at
   most 0. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β δ_f δ_w : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Λ)
        ((⋂ z ∈ (∅ : Finset (Site4D Nc)), {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U =
      1 := by
  have h0 : (⋂ z ∈ (∅ : Finset (Site4D Nc)), {U' : Link4D Nf → G |
      (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) = Set.univ := by
    simp
  rw [h0]
  have h1 : (Set.univ : Set (Link4D Nf → G)).indicator (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ (1 : ℝ) := Set.indicator_univ _
  rw [h1]
  exact stepSetCondExpect_const G L.carrier.continuous_wilsonPlaq a β _ 1 Vc U

/- PROBE 2 (the hypotheses of `CRP4` can be met). At the unit coarse field and the unit fine
   configuration every non-tree link is flat with `δ_f = δ_w = 0`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : NonTreeLink4D Nc Nf) :
    pairDeficit R (canonicalCoarseBg hNf (fun _ : Link4D Nc ↦ (1 : G)) w)
      (treeGaugeFixedNonTree hNf (fun _ : Link4D Nf ↦ (1 : G)) w) ≤ 284 * 0 + 4 * 0 :=
  treeGauge_nonTree_near_canonical_of_cell R hNf (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    (fun _ : Link4D Nc ↦ (1 : G)) (fun _ : Link4D Nf ↦ (1 : G)) w
    (fun q _ ↦ probe_plaqDeficit_one R q)
    (fun μ ↦ probe_wireDeficit_one R _ μ)

/- PROBE 3 (the hypotheses of `CRP3` can be met on every region). At the unit coarse field and
   the unit fine configuration the coarse plaquettes have the deficit 0 and the collar is
   0-flat, and the theorem returns the cost bound with `T = 0`, `ε = 0`, `θ = τ = 1`. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ : Finset (Site4D Nc)) :
    regionalCost L.carrier.rep hNf a β Λ (fun _ : Link4D Nc ↦ (1 : G))
        (patchLinks (regNonTreeLinkSet hNf Λ)
          (canonicalRefPatch G hNf Λ (fun _ : Link4D Nc ↦ (1 : G))
            (fun _ : Link4D Nf ↦ (1 : G)))
          (fun _ : Link4D Nf ↦ (1 : G))) ≤
      (1 + 1) * (β * ((regCollarPlaquettes hNf Λ).card : ℝ) * 0) +
        (1 + 1) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * 0) := by
  have hflat : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ → fineBlock4D hNf w.1.1 ∉ Λ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf (fun _ : Link4D Nc ↦ (1 : G)) w)
        (treeGaugeFixedNonTree hNf (fun _ : Link4D Nf ↦ (1 : G)) w) ≤ 0 := fun w _ _ ↦ by
    have h := treeGauge_nonTree_near_canonical_of_cell L.carrier.rep hNf
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (fun _ : Link4D Nc ↦ (1 : G))
      (fun _ : Link4D Nf ↦ (1 : G)) w
      (fun q _ ↦ probe_plaqDeficit_one L.carrier.rep q)
      (fun μ ↦ probe_wireDeficit_one L.carrier.rep _ μ)
    linarith
  exact regionalCost_canonicalRefPatch_le L hNf ha hβ one_pos (by norm_num)
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) Λ (fun _ : Link4D Nc ↦ (1 : G))
    (fun _ : Link4D Nf ↦ (1 : G))
    (fun p _ ↦ probe_plaqDeficit_one L.carrier.rep (fineBlock4D hNf p.1, p.2)) hflat

/- PROBE 4. The canonical fine field of a coarse field has the mean path deficit 0 at every
   coarse link, at the value of the coarse field; the cost of a region does not change under
   the tree gauge of the configuration. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) (ℓ : Link4D Nc) :
    stapledPathDeficit L.carrier.rep (canonicalFineField hNf V) ℓ (V ℓ) = 0 :=
  canonicalFineField_stapledPathDeficit_eq_zero L hNf V ℓ

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    regionalCost R hNf a β Λ Vc (gaugeTransform4D (intraBlockTreeGauge hNf U) U) =
      regionalCost R hNf a β Λ Vc U :=
  regionalCost_gaugeTransform R hNf a β Λ Vc (coarseGaugeOf_intraBlockTreeGauge hNf U) U
