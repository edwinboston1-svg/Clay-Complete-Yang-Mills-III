import Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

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
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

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

/- PROBE 1 (the claim of the control is false). With no group at all (the index type `Fin 0`)
   the event of `JBC2` is the sure event, and its one-rung conditional weight is 1 on every
   region, so it is not at most 0. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β δ_f δ_w : ℝ) (Θ : Finset (Site4D Nc))
    (Γ : Fin 0 → Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ)
        ((⋂ i : Fin 0, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U =
      1 := by
  have h0 : (⋂ i : Fin 0, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
      (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) = Set.univ :=
    Set.iInter_of_empty _
  rw [h0]
  have h1 : (Set.univ : Set (Link4D Nf → G)).indicator (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ (1 : ℝ) := Set.indicator_univ _
  rw [h1]
  exact stepSetCondExpect_const G L.carrier.continuous_wilsonPlaq a β _ 1 Vc U

/- PROBE 2 (the hypotheses of `JBC2` can be met on every region and every family). At the unit
   coarse field and the unit fine configuration the coarse plaquettes have the deficit 0 and
   every collar is 0-flat, and the theorem returns its bound with `T = 0`, `ε' = 0`,
   `θ = τ = 1`. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) {k : ℕ} (Γ : Fin k → Finset (Site4D Nc)) (hΓ : ∀ i, Γ i ⊆ Θ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ)
        ((⋂ i : Fin k, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
            ((fun _ : Link4D Nc ↦ (1 : G)), U') ∈
              cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ))
        (fun _ : Link4D Nc ↦ (1 : G)) (fun _ : Link4D Nf ↦ (1 : G)) ≤
      (∏ i : Fin k, ((Γ i).card : ℝ)) *
        flatCollarPeierlsBound L.repDim a β 1 1 ε 0 0
          (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) (Fintype.card (Fin k)) := by
  have hflat : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ → fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf (fun _ : Link4D Nc ↦ (1 : G)) w)
        (treeGaugeFixedNonTree hNf (fun _ : Link4D Nf ↦ (1 : G)) w) ≤ 0 := fun w _ _ ↦ by
    have h := treeGauge_nonTree_near_canonical_of_cell L.carrier.rep hNf
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (fun _ : Link4D Nc ↦ (1 : G))
      (fun _ : Link4D Nf ↦ (1 : G)) w
      (fun q _ ↦ probe_plaqDeficit_one L.carrier.rep q)
      (fun μ ↦ probe_wireDeficit_one L.carrier.rep _ μ)
    linarith
  exact simple_jointBadCells_stepSetCondExpect_le L hNf ha hβ Θ Γ hΓ hdisj hδf hgap hM hMε
    one_pos (by norm_num) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    (fun _ : Link4D Nc ↦ (1 : G)) (fun _ : Link4D Nf ↦ (1 : G))
    (fun p _ ↦ probe_plaqDeficit_one L.carrier.rep (fineBlock4D hNf p.1, p.2)) hflat

/- PROBE 3. The bound for one cell is the bound for no cell times `e^(-m)`; the canonical fine
   field of a coarse field is 0-flat at every non-tree link. -/
example (d : ℕ) (a β θ τ ε ε' T m : ℝ) (M nA nP nL : ℕ) :
    flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 1 =
      flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 *
        Real.exp (-(((1 : ℕ) : ℝ) * m)) :=
  flatCollarPeierlsBound_eq_mul_exp d a β θ τ ε ε' T m M nA nP nL 1

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) (w : NonTreeLink4D Nc Nf) :
    pairDeficit R (canonicalCoarseBg hNf V w)
      (treeGaugeFixedNonTree hNf (canonicalFineField hNf V) w) = 0 :=
  pairDeficit_canonicalCoarseBg_treeGauge_canonicalFineField R hNf V w
