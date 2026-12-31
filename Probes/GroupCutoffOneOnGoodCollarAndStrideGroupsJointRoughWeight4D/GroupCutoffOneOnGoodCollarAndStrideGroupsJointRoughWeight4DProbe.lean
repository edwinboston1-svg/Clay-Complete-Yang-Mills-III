import Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

/- Facts on the unit configuration, used by the probes: its plaquettes have the deficit 0, its
   corner paths are at the deficit 0 from the unit, and no cell is bad at positive
   thresholds. -/
theorem probe_plaqDeficit_one' {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p) ≤ 0 := by
  have h : plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
    unfold plaquetteHolonomy4D
    simp
  rw [h, charPlaq_one_dim R]
  exact (sub_self _).le

theorem probe_wireDeficit_one' {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (x : Site4D Nf) (μ : Fin 4) :
    (d : ℝ) - charPlaq G R
      ((longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) x μ)⁻¹ * 1) ≤ 0 := by
  have h : (longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) x μ)⁻¹ * 1 = 1 := by
    unfold longTwoStep
    simp
  rw [h, charPlaq_one_dim R]
  exact (sub_self _).le

theorem probe_unit_not_bad {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ_f δ_w : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (z : Site4D Nc) :
    ((fun _ : Link4D Nc ↦ (1 : G)), (fun _ : Link4D Nf ↦ (1 : G))) ∉
      cellBadStepEvent L hNf δ_f δ_w z := by
  intro hbad
  rcases hbad with ⟨q, _, hle⟩ | ⟨μ, hle⟩
  · have h := probe_plaqDeficit_one' L.carrier.rep (N := Nf) q
    have hle' : δ_f ≤ (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D (fun _ : Link4D Nf ↦ (1 : G)) q) := hle
    linarith
  · have h := probe_wireDeficit_one' L.carrier.rep (dblSite4D (Nf := Nf) z) μ
    have hle' : δ_w ≤ (L.repDim : ℝ) - charPlaq G L.carrier.rep
        ((longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) (dblSite4D (Nf := Nf) z) μ)⁻¹ * 1) :=
      hle
    linarith

/- PROBE 1 (the claim of the control is false). At the unit coarse field and the unit fine
   configuration no cell is bad, so under the threshold conditions of `GCB1` the ball group's
   cutoff is 1 there: it is not 0. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align) :
    cleanBallGroupCutoff4D L hNf z₀ n (fun _ : Link4D Nc ↦ (1 : G)) r_sf r_plaq r_align
        (fun _ : Link4D Nf ↦ (1 : G)) = 1 ∧
      cleanBallGroupCutoff4D L hNf z₀ n (fun _ : Link4D Nc ↦ (1 : G)) r_sf r_plaq r_align
        (fun _ : Link4D Nf ↦ (1 : G)) ≠ 0 := by
  have h := cleanBallGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n hδf hδw hdel hrsf hrplaq
    hralign (fun _ : Link4D Nc ↦ (1 : G)) (fun _ : Link4D Nf ↦ (1 : G))
    (fun w _ ↦ probe_unit_not_bad L hNf hδf hδw w)
  refine ⟨h, ?_⟩
  rw [h]
  exact one_ne_zero

/- PROBE 2. The same for the ring group of every index. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n q : ℕ)
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align) :
    strideAnnulusGroupCutoff4D L hNf z₀ n q (fun _ : Link4D Nc ↦ (1 : G)) r_sf r_plaq r_align
      (fun _ : Link4D Nf ↦ (1 : G)) = 1 :=
  strideAnnulusGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n q hδf hδw hdel hrsf hrplaq
    hralign (fun _ : Link4D Nc ↦ (1 : G)) (fun _ : Link4D Nf ↦ (1 : G))
    (fun w _ ↦ probe_unit_not_bad L hNf hδf hδw w)

/- PROBE 3. The number `p` by its definition; the stride group of index 0 is the ball. -/
example (d : ℕ) (g a β θ τ ε ε' T δ_f δ_w : ℝ) (M nA nP nL : ℕ) :
    roughGroupWeight d g a β θ τ ε ε' T δ_f δ_w M nA nP nL =
      g * flatCollarPeierlsBound d a β θ τ ε ε' T
          (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M nA nP nL 0 *
        Real.exp (-(min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))) := rfl

example {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) :
    strideShellGroup4D z₀ n 0 = concentricBlockAnnulus4D z₀ 0 (n + 1) :=
  strideShellGroup4D_zero z₀ n

/- PROBE 4 (the degenerate instance of `GCB4`). For the empty range the product of the rough
   functions is the constant 1, the hypotheses on the family are void, and the theorem returns
   the bound `p^0`. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) (χ : ℕ → (Link4D Nf → G) → ℝ) (Γ : ℕ → Finset (Site4D Nc))
    (lo : ℕ) {δ_f δ_w g : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) (roughRangeProd χ lo lo)
        (fun _ : Link4D Nc ↦ (1 : G)) (fun _ : Link4D Nf ↦ (1 : G)) ≤
      roughGroupWeight L.repDim g a β 1 1 ε 0 0 δ_f δ_w M (regActiveCoarseLinks Nc Θ).card
        (regCollarPlaquettes hNf Θ).card
        (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) ^ (lo - lo) := by
  have hflat : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ → fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf (fun _ : Link4D Nc ↦ (1 : G)) w)
        (treeGaugeFixedNonTree hNf (fun _ : Link4D Nf ↦ (1 : G)) w) ≤ 0 := fun w _ _ ↦ by
    have h := treeGauge_nonTree_near_canonical_of_cell L.carrier.rep hNf
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (fun _ : Link4D Nc ↦ (1 : G))
      (fun _ : Link4D Nf ↦ (1 : G)) w
      (fun q _ ↦ probe_plaqDeficit_one' L.carrier.rep q)
      (fun μ ↦ probe_wireDeficit_one' L.carrier.rep _ μ)
    linarith
  exact cutoffFamily_roughRangeProd_stepSetCondExpect_le_pow L hNf ha hβ Θ
    (fun _ : Link4D Nc ↦ (1 : G)) χ Γ lo lo (le_refl lo) hδf hgap
    (fun i h1 h2 ↦ absurd h2 (not_lt.mpr h1)) (fun i h1 h2 ↦ absurd h2 (not_lt.mpr h1))
    (fun i h1 h2 ↦ absurd h2 (not_lt.mpr h1)) (fun i h1 h2 ↦ absurd h2 (not_lt.mpr h1))
    (fun i j h1 h2 ↦ absurd h2 (not_lt.mpr h1)) (fun i h1 h2 ↦ absurd h2 (not_lt.mpr h1))
    hM hMε one_pos (by norm_num) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    (fun _ : Link4D Nf ↦ (1 : G))
    (fun p _ ↦ probe_plaqDeficit_one' L.carrier.rep (fineBlock4D hNf p.1, p.2)) hflat
