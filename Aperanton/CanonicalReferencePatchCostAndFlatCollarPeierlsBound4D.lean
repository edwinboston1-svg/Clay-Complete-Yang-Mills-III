/-
  Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
  The cost of the canonical reference patch of a region (the canonical background of the coarse
  field, written in the fine configuration's own tree gauge) when the 2-collar of the region is
  flat, the flatness of a cell that is not bad, and the Peierls bound of a set of bad cells
  whose region has a flat 2-collar.
-/
import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

/-!
# The canonical reference patch of a region and the Peierls bound at a flat collar

WHAT IT BINDS. The density `stapledBlockKer * wilsonBoltzmann4D` of one block step at a fixed
coarse field, through the one-rung conditional mean `stepSetCondExpect` over the non-tree fine
links of a region of blocks (roots 894, 898) and root 923's Peierls bound at a reference patch;
the cost `regionalCost` of a region (root 923): the plaquette deficits of the region's 1-collar
and the mean path deficits `stapledPathDeficit` of its active coarse links (root 918); the tree
gauge `intraBlockTreeGauge`, the tree-gauge values `treeGaugeFixedNonTree` and root 898's change
of variables `regTreeGaugeInEquiv`; the canonical background `canonicalCoarseBg` of a coarse
field; root 852's bad cell event `cellBadStepEvent`.

WHAT THE MODULE PROVES.

* (`CRP0`) `regCollarBlocks_mono`, `mem_regCollarBlocks_of_shift`,
  `regActive_endpoints_mem_collar`: the collars of a region increase with the radius, a
  neighbour of a block of the `r`-collar is in the `(r + 1)`-collar, both ends of an active
  coarse link are in the 1-collar.
* (`CRP1`) `regionalCost_gaugeTransform`: the cost of a region is unchanged by every gauge
  function that is 1 at the block origins (`charPlaq_plaquetteHolonomy4D_gaugeTransform`,
  `stapledPathDeficit_gaugeTransform`). `regionalCost_congr_collar`: the cost of a region reads
  only the fine links based in the 2-collar of the region
  (`plaquetteHolonomy4D_congr_collar`, `stapledPathDeficit_congr_collar`).
* (`CRP2`) `canonicalFineField`: the canonical background of a coarse field on the non-tree
  links and the unit on the tree links. `canonicalFineField_plaquetteDeficit_le`: its deficit at
  a fine plaquette is at most `T` when the coarse plaquette of the same plane based at the
  block of the fine plaquette has a deficit at most `T`, `0 ≤ T`.
  `canonicalFineField_stapledPathDeficit_eq_zero`: its mean path deficit at every coarse link,
  at the value of the coarse field, is 0. `regionalCost_canonicalFineField_le`: its cost on a
  region is at most `β |P| T`.
* (`CRP3`) `canonicalRefPatch`: the reference patch of a region, the canonical background of
  the coarse field carried back from the tree gauge of the fine configuration.
  `gaugeTransform4D_patchLinks_canonicalRefPatch`: the patched configuration in its tree gauge
  is the canonical background on the region's non-tree links and the tree-gauge values of the
  fine configuration on the other non-tree links. `regionalCost_canonicalRefPatch_le`, THE COST
  OF THE REFERENCE PATCH: if the coarse plaquettes at the blocks of the region's 1-collar have a
  deficit at most `T` and the tree-gauge values of the fine configuration at the non-tree links
  based in the 2-collar and outside the region are within the pair deficit `ε` of the canonical
  background, then for `θ > 0`, `θ τ = 1` the cost of the patched configuration is at most
  `(1 + θ) β |P| T + (1 + τ) (16 β |P| + 112 a |A|) ε`.
* (`CRP4`) `treeGauge_nonTree_near_canonical_of_cell`, A CELL THAT IS NOT BAD IS FLAT: if the 96
  plaquettes of the cell of a non-tree link have a deficit at most `δ_f` and the four outgoing
  coarse links of the cell are within `δ_w` of their corner paths, the tree-gauge value of the
  link is within the pair deficit `284 δ_f + 4 δ_w` of the canonical background
  (`intraBlockTreeGauge_blockSite4D_eq`; the library's bound 14 `δ_f` of an inner link of a
  block in the tree gauge; root 923's cell-local corner lemma). `flatCollar_of_goodCells`: the
  same for every non-tree link of the 2-collar outside the region when no cell there is in
  `cellBadStepEvent`.
* (`CRP5`) `simple_badCellSet_stepSetCondExpect_le_of_flatCollar`, THE PEIERLS BOUND AT A FLAT
  COLLAR: for a compact connected simple Lie group, a region `Λ`, a set `B ⊆ Λ` of cells, a
  coarse field whose plaquettes at the blocks of the 1-collar have a deficit at most `T`, and a
  fine configuration that is `ε'`-flat on the 2-collar outside the region, the one-rung
  conditional weight that every cell of `B` is bad at `(δ_f, δ_w)` is at most
  `C_K^|A| exp((1 + θ) ((1 + θ) β |P| T + (1 + τ) K ε') + (1 + τ) K ε - |B| m)
  (M^(2 d^2))^|non-tree links|`, `K = 16 β |P| + 112 a |A|`,
  `m = min (β δ_f) (a (δ_w / 2 - 128 δ_f))`.
  `simple_badCellSet_stepSetCondExpect_le_of_goodCollar`: the same with
  `ε' = 284 δ_f' + 4 δ_w'` when no cell of the 2-collar outside the region is bad at
  `(δ_f', δ_w')`. `treeGaugeFixedNonTree_patchLinks_of_notMem`: the tree-gauge values at the
  non-tree links outside a region do not read the region's non-tree links, so the flatness of
  the collar is the same at every patch of the region.

THE DOMAIN OF THE THEOREMS. (`CRP0`), (`CRP1`): every group with a topology, every continuous
unitary representation, every pair of lattices `Nf = 2 Nc`, every region, real `a`, `β`.
(`CRP2`), (`CRP3`), (`CRP5`): every compact connected simple Lie group with its matrix carrier,
every doubled 4D torus `Nf = 2 Nc`, every region, coarse field and fine configuration,
`a ≥ 0`, `β ≥ 0`, `θ > 0`, `θ τ = 1`, `ε ≥ 0`, `T ≥ 0`. (`CRP4`): every topological group,
every continuous unitary representation, `δ_f ≥ 0`, `δ_w ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

noncomputable section

/-! ## Section 0 (`CRP0`). Collars of a region -/

/-- The collars of a region increase with the radius. -/
theorem regCollarBlocks_mono {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) {r s : ℕ} (hrs : r ≤ s) :
    regCollarBlocks Nc r Λ ⊆ regCollarBlocks Nc s Λ := fun z hz ↦ by
  obtain ⟨_, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, z₀, hz₀, hdist.trans hrs⟩

/-- A neighbour of a block of the `r`-collar is in the `s`-collar for `r + 1 ≤ s`. -/
theorem mem_regCollarBlocks_of_shift {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) {r s : ℕ} (hrs : r + 1 ≤ s) {z : Site4D Nc}
    (hz : z ∈ regCollarBlocks Nc r Λ) (ρ : Fin 4) :
    shiftSite4D z ρ ∈ regCollarBlocks Nc s Λ := by
  obtain ⟨_, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, ?_⟩
  have htr := siteInfDist_triangle (shiftSite4D z ρ) z z₀
  have h1 : siteInfDist (shiftSite4D z ρ) z ≤ 1 := by
    rw [siteInfDist_symm]
    exact siteInfDist_shiftSite4D_le_one z ρ
  omega

/-- Both ends of an active coarse link of a region are in the 1-collar of the region. -/
theorem regActive_endpoints_mem_collar {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) {ℓ : Link4D Nc} (hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ) :
    ℓ.1 ∈ regCollarBlocks Nc 1 Λ ∧ shiftSite4D ℓ.1 ℓ.2 ∈ regCollarBlocks Nc 1 Λ := by
  rcases (Finset.mem_filter.mp hℓ).2 with h | h
  · refine ⟨subset_regCollarBlocks 1 Λ h,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.1, h, ?_⟩⟩
    rw [siteInfDist_symm]
    exact siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
  · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, shiftSite4D ℓ.1 ℓ.2, h,
      siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2⟩, subset_regCollarBlocks 1 Λ h⟩

/-! ## Section 1 (`CRP1`). The cost of a region: gauge turns inside the blocks, and locality -/

/-- The plaquette function of a plaquette holonomy is unchanged by a gauge function. -/
theorem charPlaq_plaquetteHolonomy4D_gaugeTransform {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (g : Site4D N → G) (U : Link4D N → G)
    (p : Plaquette4D N) :
    charPlaq G R (plaquetteHolonomy4D (gaugeTransform4D g U) p) =
      charPlaq G R (plaquetteHolonomy4D U p) := by
  rw [plaquetteHolonomy4D_gaugeTransform g U p]
  exact charPlaq_conj G R (g p.1) (plaquetteHolonomy4D U p)

/-- The mean path deficit of a coarse link is unchanged by a gauge function that is 1 at the
    block origins. -/
theorem stapledPathDeficit_gaugeTransform {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {g : Site4D Nf → G}
    (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledPathDeficit R (gaugeTransform4D g U) ℓ v = stapledPathDeficit R U ℓ v := by
  have h1 : coarseGaugeOf (Nc := Nc) g ℓ.1 = 1 := congrFun hg ℓ.1
  have h2 : coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2) = 1 :=
    congrFun hg (shiftSite4D ℓ.1 ℓ.2)
  have hpath : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy (gaugeTransform4D g U) ℓ η σ = stapledPathHolonomy U ℓ η σ :=
    fun η σ ↦ by
      rw [stapledPathHolonomy_gaugeTransform hNf g U ℓ η σ, h1, h2, one_mul, inv_one, mul_one]
  unfold stapledPathDeficit
  simp only [hpath]

/-- **`CRP1` (`regionalCost_gaugeTransform`).** The cost of a region is unchanged by a gauge
    function that is 1 at the block origins. -/
theorem regionalCost_gaugeTransform {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {g : Site4D Nf → G} (hg : coarseGaugeOf (Nc := Nc) g = 1)
    (U : Link4D Nf → G) :
    regionalCost R hNf a β Λ Vc (gaugeTransform4D g U) = regionalCost R hNf a β Λ Vc U := by
  have h1 : ∑ p ∈ regCollarPlaquettes hNf Λ,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D (gaugeTransform4D g U) p)) =
      ∑ p ∈ regCollarPlaquettes hNf Λ,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [charPlaq_plaquetteHolonomy4D_gaugeTransform R g U p]
  have h2 : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        stapledPathDeficit R (gaugeTransform4D g U) ℓ (Vc ℓ) =
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U ℓ (Vc ℓ) :=
    Finset.sum_congr rfl fun ℓ _ ↦ stapledPathDeficit_gaugeTransform R hNf hg U ℓ (Vc ℓ)
  unfold regionalCost
  rw [h1, h2]

/-- Two fine fields that agree on the links based in the 2-collar of a region have the same
    holonomy at every plaquette based in the 1-collar. -/
theorem plaquetteHolonomy4D_congr_collar {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → U₁ e = U₂ e)
    {p : Plaquette4D Nf} (hp : p ∈ regCollarPlaquettes hNf Λ) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  have hp1 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ := (Finset.mem_filter.mp hp).2
  have hx : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 2 Λ :=
    regCollarBlocks_mono Λ (by norm_num) hp1
  have hshift : ∀ ρ : Fin 4,
      fineBlock4D hNf (shiftSite4D p.1 ρ) ∈ regCollarBlocks Nc 2 Λ := fun ρ ↦ by
    rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 ρ with he | he
    · rw [he]
      exact hx
    · rw [he]
      exact mem_regCollarBlocks_of_shift Λ (by norm_num) hp1 ρ
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hU (p.1, p.2.1.1) hx, hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) (hshift _),
    hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) (hshift _), hU (p.1, p.2.1.2) hx]

/-- Two fine fields that agree on the links based in the 2-collar of a region have the same mean
    path deficit at every active coarse link. -/
theorem stapledPathDeficit_congr_collar {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → U₁ e = U₂ e)
    {ℓ : Link4D Nc} (hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ) (v : G) :
    stapledPathDeficit R U₁ ℓ v = stapledPathDeficit R U₂ ℓ v := by
  obtain ⟨h1, h2⟩ := regActive_endpoints_mem_collar Λ hℓ
  have hpair : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      U₁ e = U₂ e := fun e he ↦ by
    rcases he with he | he
    · refine hU e ?_
      rw [he]
      exact regCollarBlocks_mono Λ (by norm_num) h1
    · refine hU e ?_
      rw [he]
      exact regCollarBlocks_mono Λ (by norm_num) h2
  have hsum : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq G R ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * v) =
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq G R ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * v) :=
    Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ by
      rw [stapledPathHolonomy_congr_pair hNf ℓ hpair hη σ]
  unfold stapledPathDeficit
  rw [hsum]

/-- **`CRP1` (`regionalCost_congr_collar`).** The cost of a region reads only the fine links
    based in the 2-collar of the region. -/
theorem regionalCost_congr_collar {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → U₁ e = U₂ e) :
    regionalCost R hNf a β Λ Vc U₁ = regionalCost R hNf a β Λ Vc U₂ := by
  have h1 : ∑ p ∈ regCollarPlaquettes hNf Λ,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p)) =
      ∑ p ∈ regCollarPlaquettes hNf Λ,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [plaquetteHolonomy4D_congr_collar hNf Λ hU hp]
  have h2 : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₁ ℓ (Vc ℓ) =
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₂ ℓ (Vc ℓ) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ stapledPathDeficit_congr_collar R hNf Λ hU hℓ (Vc ℓ)
  unfold regionalCost
  rw [h1, h2]

/-- The fine field that is `U₁` on the links based in the 2-collar of a region and `U₂` on the
    other links. -/
def collarGlue {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (U₁ U₂ : Link4D Nf → G) : Link4D Nf → G :=
  fun e ↦ if fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ then U₁ e else U₂ e

/-- The glued field on a link based in the 2-collar. -/
theorem collarGlue_of_mem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (U₁ U₂ : Link4D Nf → G) {e : Link4D Nf}
    (he : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ) :
    collarGlue hNf Λ U₁ U₂ e = U₁ e := by
  unfold collarGlue
  simp only [he, ↓reduceIte]

/-- The glued field on a link based outside the 2-collar. -/
theorem collarGlue_of_notMem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (U₁ U₂ : Link4D Nf → G) {e : Link4D Nf}
    (he : fineBlock4D hNf e.1 ∉ regCollarBlocks Nc 2 Λ) :
    collarGlue hNf Λ U₁ U₂ e = U₂ e := by
  unfold collarGlue
  simp only [he, ↓reduceIte]

/-! ## Section 2 (`CRP2`). The canonical fine field of a coarse field and its cost -/

/-- A field that is 1 on the tree links, at a non-tree link. -/
theorem extendTreeOne_nonTree {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G) (w : NonTreeLink4D Nc Nf) :
    extendTreeOne W w.1 = W w := by
  unfold extendTreeOne
  rw [dite_eq_left w.2]

/-- A field that is 1 on the tree links, at a tree link. -/
theorem extendTreeOne_tree {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G) {e : Link4D Nf}
    (he : ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) : extendTreeOne W e = 1 := by
  unfold extendTreeOne
  rw [dite_eq_right he]

/-- The canonical fine field of a coarse field: the canonical background on the non-tree links
    and the unit on the tree links. -/
def canonicalFineField {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) : Link4D Nf → G :=
  extendTreeOne (canonicalCoarseBg hNf V)

/-- The plaquette function of the group is the matrix plaquette function of the carrier. -/
theorem charPlaq_eq_matrixPlaq_carrierOnto {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) (g : G) :
    charPlaq G L.carrier.rep g = matrixPlaq L (carrierOnto L g) := rfl

/-- The carrier image of the canonical fine field is the library's carrier-valued background. -/
theorem carrierOnto_canonicalFineField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    (fun e : Link4D Nf ↦ carrierOnto L (canonicalFineField hNf V e)) =
      nonTreeBgToGroupField L (canonicalCoarseBg hNf V) := by
  funext e
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : canonicalFineField hNf V e = canonicalCoarseBg hNf V ⟨e, he⟩ :=
      extendTreeOne_nonTree (canonicalCoarseBg hNf V) ⟨e, he⟩
    have h2 : nonTreeBgToGroupField L (canonicalCoarseBg hNf V) e =
        carrierOnto L (canonicalCoarseBg hNf V ⟨e, he⟩) :=
      extendTreeOne_nonTree (fun w ↦ carrierOnto L (canonicalCoarseBg hNf V w)) ⟨e, he⟩
    rw [h1, h2]
  · have h1 : canonicalFineField hNf V e = 1 :=
      extendTreeOne_tree (canonicalCoarseBg hNf V) he
    have h2 : nonTreeBgToGroupField L (canonicalCoarseBg hNf V) e = 1 :=
      extendTreeOne_tree (fun w ↦ carrierOnto L (canonicalCoarseBg hNf V w)) he
    rw [h1, h2, map_one]

/-- The carrier projection commutes with the stapled path holonomies. -/
theorem stapledPathHolonomy_carrierOnto {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (fun e ↦ carrierOnto L (U e)) ℓ η σ =
      carrierOnto L (stapledPathHolonomy U ℓ η σ) := by
  let U_H : Link4D Nf → carrierRange L := fun e ↦ carrierOnto L (U e)
  have hcs_hom : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepHol U_H y ν b = carrierOnto L (condStepHol U y ν b) := fun y ν b ↦ by
    cases b
    · simp [condStepHol]
    · rfl
  have hfwd_hom : ∀ (z : Site4D Nf) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)),
      fwdTransPath U_H z η' σ' = carrierOnto L (fwdTransPath U z η' σ') := fun z η' σ' ↦ by
    unfold fwdTransPath
    simp only [hcs_hom, map_mul]
  change stapledPathHolonomy U_H ℓ η σ = carrierOnto L (stapledPathHolonomy U ℓ η σ)
  unfold stapledPathHolonomy longTwoStep
  simp only [hfwd_hom, U_H, map_mul, map_inv]

/-- **`CRP2` (`canonicalFineField_plaquetteDeficit_le`).** The deficit of the canonical fine
    field at a fine plaquette is at most `T` when the coarse plaquette of the same plane based
    at the block of the fine plaquette has a deficit at most `T`, `0 ≤ T`. -/
theorem canonicalFineField_plaquetteDeficit_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) (p : Plaquette4D Nf)
    {T : ℝ} (hT : 0 ≤ T)
    (hV : (L.repDim : ℝ) - charPlaq G L.carrier.rep
      (plaquetteHolonomy4D V (fineBlock4D hNf p.1, p.2)) ≤ T) :
    (L.repDim : ℝ) - charPlaq G L.carrier.rep
      (plaquetteHolonomy4D (canonicalFineField hNf V) p) ≤ T := by
  have hcases : plaquetteHolonomy4D (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) p =
      if ((blockSiteEquiv hNf).symm p.1).2 p.2.1.1 = true ∧
          ((blockSiteEquiv hNf).symm p.1).2 p.2.1.2 = true then
        carrierOnto L (plaquetteHolonomy4D V (((blockSiteEquiv hNf).symm p.1).1, p.2))
      else 1 := canonicalCoarseBg_plaquetteHolonomy4D_cases L hNf V p
  rw [charPlaq_eq_matrixPlaq_carrierOnto L, ← plaquetteHolonomy4D_carrierOnto L,
    carrierOnto_canonicalFineField L hNf V, hcases]
  split_ifs with hc
  · rw [← charPlaq_eq_matrixPlaq_carrierOnto L]
    exact hV
  · have h1 : matrixPlaq L (1 : carrierRange L) = (L.repDim : ℝ) :=
      charPlaq_one_dim (carrierRangeRep L)
    rw [h1, sub_self]
    exact hT

/-- **`CRP2` (`canonicalFineField_stapledPathDeficit_eq_zero`).** The mean path deficit of the
    canonical fine field at a coarse link, at the value of the coarse field, is 0. -/
theorem canonicalFineField_stapledPathDeficit_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) (ℓ : Link4D Nc) :
    stapledPathDeficit L.carrier.rep (canonicalFineField hNf V) ℓ (V ℓ) = 0 := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      charPlaq G L.carrier.rep
        ((stapledPathHolonomy (canonicalFineField hNf V) ℓ η σ)⁻¹ * V ℓ) =
        (L.repDim : ℝ) := fun η hη σ ↦ by
    have hpath : stapledPathHolonomy (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) ℓ η σ =
        carrierOnto L (V ℓ) := (canonicalCoarseBg_stapledPathHolonomy_eq L hNf V ℓ hη σ).1
    rw [charPlaq_eq_matrixPlaq_carrierOnto L, map_mul, map_inv,
      ← stapledPathHolonomy_carrierOnto L (canonicalFineField hNf V) ℓ η σ,
      carrierOnto_canonicalFineField L hNf V, hpath, inv_mul_cancel]
    exact charPlaq_one_dim (carrierRangeRep L)
  have hsum : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq G L.carrier.rep
          ((stapledPathHolonomy (canonicalFineField hNf V) ℓ η σ)⁻¹ * V ℓ) =
      ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (L.repDim : ℝ) :=
    Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hterm η hη σ
  have hR : ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (L.repDim : ℝ) =
      192 * (L.repDim : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
      nsmul_eq_mul]
    push_cast
    ring
  unfold stapledPathDeficit
  rw [hsum, hR]
  ring

/-- **`CRP2` (`regionalCost_canonicalFineField_le`).** The cost of the canonical fine field on a
    region is at most `β |P| T` when the coarse plaquettes at the blocks of the region's
    1-collar have a deficit at most `T`. -/
theorem regionalCost_canonicalFineField_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) {T : ℝ} (hT : 0 ≤ T)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nc → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Λ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D V (fineBlock4D hNf p.1, p.2)) ≤ T) :
    regionalCost L.carrier.rep hNf a β Λ V (canonicalFineField hNf V) ≤
      β * ((regCollarPlaquettes hNf Λ).card : ℝ) * T := by
  have h1 : ∑ p ∈ regCollarPlaquettes hNf Λ,
        ((L.repDim : ℝ) - charPlaq G L.carrier.rep
          (plaquetteHolonomy4D (canonicalFineField hNf V) p)) ≤
      ∑ _p ∈ regCollarPlaquettes hNf Λ, T :=
    Finset.sum_le_sum fun p hp ↦
      canonicalFineField_plaquetteDeficit_le L hNf V p hT (hV p hp)
  have h2 : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledPathDeficit L.carrier.rep (canonicalFineField hNf V) ℓ (V ℓ) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ canonicalFineField_stapledPathDeficit_eq_zero L hNf V ℓ
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  unfold regionalCost
  rw [h2, mul_zero, add_zero]
  linarith

/-! ## Section 3 (`CRP3`). The reference patch of a region and its cost -/

/-- The patch of non-tree values at a non-tree link based in the region. -/
theorem patchNonTree_apply_mem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {w : NonTreeLink4D Nc Nf} (h : fineBlock4D hNf w.1.1 ∈ Λ) :
    patchNonTree hNf Λ W_in W_out w = W_in ⟨w, h⟩ := by
  unfold patchNonTree
  simp only [h, ↓reduceDIte]

/-- The patch of non-tree values at a non-tree link based outside the region. -/
theorem patchNonTree_apply_notMem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {w : NonTreeLink4D Nc Nf} (h : fineBlock4D hNf w.1.1 ∉ Λ) :
    patchNonTree hNf Λ W_in W_out w = W_out ⟨w, h⟩ := by
  unfold patchNonTree
  simp only [h, ↓reduceDIte]

/-- The tree-gauge non-tree values of the reference configuration of a region: the canonical
    background of the coarse field at the links based in the region, the tree-gauge values of
    the fine configuration at the other links. -/
def refTreeGaugeValues {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nc → G) (U : Link4D Nf → G) : NonTreeLink4D Nc Nf → G :=
  patchNonTree hNf Λ (fun x ↦ canonicalCoarseBg hNf V x.1) (regOutProj hNf Λ U)

/-- The reference values at a non-tree link based in the region. -/
theorem refTreeGaugeValues_of_mem {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nc → G) (U : Link4D Nf → G) {w : NonTreeLink4D Nc Nf}
    (h : fineBlock4D hNf w.1.1 ∈ Λ) :
    refTreeGaugeValues hNf Λ V U w = canonicalCoarseBg hNf V w := by
  unfold refTreeGaugeValues
  exact patchNonTree_apply_mem hNf Λ _ _ h

/-- The reference values at a non-tree link based outside the region. -/
theorem refTreeGaugeValues_of_notMem {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nc → G) (U : Link4D Nf → G) {w : NonTreeLink4D Nc Nf}
    (h : fineBlock4D hNf w.1.1 ∉ Λ) :
    refTreeGaugeValues hNf Λ V U w = treeGaugeFixedNonTree hNf U w := by
  unfold refTreeGaugeValues
  exact patchNonTree_apply_notMem hNf Λ _ _ h

/-- The reference patch of a region at a coarse field and a fine configuration: the canonical
    background of the coarse field carried back from the tree gauge of the configuration. -/
def canonicalRefPatch (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nc → G) (U : Link4D Nf → G) : Subtype (regNonTreeLinkSet hNf Λ) → G :=
  (regTreeGaugeInEquiv G hNf Λ (intraBlockTreeGauge hNf U)).symm
    (fun x ↦ canonicalCoarseBg hNf V x.1)

/-- **`CRP3` (`gaugeTransform4D_patchLinks_canonicalRefPatch`).** The configuration patched with
    the reference patch, in its tree gauge, is the canonical background on the region's non-tree
    links and the tree-gauge values of the fine configuration on the other non-tree links. -/
theorem gaugeTransform4D_patchLinks_canonicalRefPatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nc → G) (U : Link4D Nf → G) :
    gaugeTransform4D
        (intraBlockTreeGauge hNf
          (patchLinks (regNonTreeLinkSet hNf Λ) (canonicalRefPatch G hNf Λ V U) U))
        (patchLinks (regNonTreeLinkSet hNf Λ) (canonicalRefPatch G hNf Λ V U) U) =
      extendTreeOne (refTreeGaugeValues hNf Λ V U) := by
  rw [(treeGaugeFixedNonTree_props G hNf).2.2.2,
    (treeGaugeFixedNonTree_patchLinks_regNonTree G hNf Λ (canonicalRefPatch G hNf Λ V U) U).2]
  unfold canonicalRefPatch refTreeGaugeValues
  rw [MeasurableEquiv.apply_symm_apply]

/-- The canonical fine field and the reference configuration glued to it outside the 2-collar
    differ at every link by a pair deficit at most `ε`, when the 2-collar outside the region is
    `ε`-flat. -/
theorem pairDeficit_canonicalFineField_collarGlue_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ε : ℝ} (hε : 0 ≤ ε) (Λ : Finset (Site4D Nc))
    (V : Link4D Nc → G) (U : Link4D Nf → G)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      fineBlock4D hNf w.1.1 ∉ Λ →
      pairDeficit R (canonicalCoarseBg hNf V w) (treeGaugeFixedNonTree hNf U w) ≤ ε)
    (e : Link4D Nf) :
    pairDeficit R (canonicalFineField hNf V e)
      (collarGlue hNf Λ (extendTreeOne (refTreeGaugeValues hNf Λ V U))
        (canonicalFineField hNf V) e) ≤ ε := by
  by_cases hc : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ
  · rw [collarGlue_of_mem hNf Λ _ _ hc]
    by_cases ht : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have h1 : canonicalFineField hNf V e = canonicalCoarseBg hNf V ⟨e, ht⟩ :=
        extendTreeOne_nonTree (canonicalCoarseBg hNf V) ⟨e, ht⟩
      have h2 : extendTreeOne (refTreeGaugeValues hNf Λ V U) e =
          refTreeGaugeValues hNf Λ V U ⟨e, ht⟩ :=
        extendTreeOne_nonTree (refTreeGaugeValues hNf Λ V U) ⟨e, ht⟩
      rw [h1, h2]
      by_cases hΛ : fineBlock4D hNf e.1 ∈ Λ
      · have h3 : refTreeGaugeValues hNf Λ V U ⟨e, ht⟩ = canonicalCoarseBg hNf V ⟨e, ht⟩ :=
          refTreeGaugeValues_of_mem hNf Λ V U (w := ⟨e, ht⟩) hΛ
        rw [h3, pairDeficit_self]
        exact hε
      · have h3 : refTreeGaugeValues hNf Λ V U ⟨e, ht⟩ =
            treeGaugeFixedNonTree hNf U ⟨e, ht⟩ :=
          refTreeGaugeValues_of_notMem hNf Λ V U (w := ⟨e, ht⟩) hΛ
        rw [h3]
        exact hflat ⟨e, ht⟩ hc hΛ
    · have h1 : canonicalFineField hNf V e = 1 :=
        extendTreeOne_tree (canonicalCoarseBg hNf V) ht
      have h2 : extendTreeOne (refTreeGaugeValues hNf Λ V U) e = 1 :=
        extendTreeOne_tree (refTreeGaugeValues hNf Λ V U) ht
      rw [h1, h2, pairDeficit_self]
      exact hε
  · rw [collarGlue_of_notMem hNf Λ _ _ hc, pairDeficit_self]
    exact hε

/-- **`CRP3` (`regionalCost_canonicalRefPatch_le`).** THE COST OF THE REFERENCE PATCH: if the
    coarse plaquettes at the blocks of the region's 1-collar have a deficit at most `T` and the
    2-collar outside the region is `ε`-flat, the cost of the configuration patched with the
    reference patch is at most `(1 + θ) β |P| T + (1 + τ) (16 β |P| + 112 a |A|) ε`. -/
theorem regionalCost_canonicalRefPatch_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Λ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D V (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      fineBlock4D hNf w.1.1 ∉ Λ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf V w) (treeGaugeFixedNonTree hNf U w) ≤
        ε) :
    regionalCost L.carrier.rep hNf a β Λ V
        (patchLinks (regNonTreeLinkSet hNf Λ) (canonicalRefPatch G hNf Λ V U) U) ≤
      (1 + θ) * (β * ((regCollarPlaquettes hNf Λ).card : ℝ) * T) +
        (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := by
  have hgX : coarseGaugeOf (Nc := Nc) (intraBlockTreeGauge hNf
      (patchLinks (regNonTreeLinkSet hNf Λ) (canonicalRefPatch G hNf Λ V U) U)) = 1 :=
    coarseGaugeOf_intraBlockTreeGauge hNf _
  have hcost1 : regionalCost L.carrier.rep hNf a β Λ V
        (patchLinks (regNonTreeLinkSet hNf Λ) (canonicalRefPatch G hNf Λ V U) U) =
      regionalCost L.carrier.rep hNf a β Λ V
        (extendTreeOne (refTreeGaugeValues hNf Λ V U)) := by
    rw [← gaugeTransform4D_patchLinks_canonicalRefPatch G hNf Λ V U]
    exact (regionalCost_gaugeTransform L.carrier.rep hNf a β Λ V hgX _).symm
  have hcost2 : regionalCost L.carrier.rep hNf a β Λ V
        (extendTreeOne (refTreeGaugeValues hNf Λ V U)) =
      regionalCost L.carrier.rep hNf a β Λ V
        (collarGlue hNf Λ (extendTreeOne (refTreeGaugeValues hNf Λ V U))
          (canonicalFineField hNf V)) :=
    regionalCost_congr_collar L.carrier.rep hNf a β Λ V fun e he ↦
      (collarGlue_of_mem hNf Λ _ _ he).symm
  have hlink := pairDeficit_canonicalFineField_collarGlue_le L.carrier.rep hNf hε Λ V U hflat
  have hcost3 := regionalCost_le_of_linkwise L.carrier.rep hNf ha hβ hθ hθτ hε Λ V hlink
  have hcost4 := regionalCost_canonicalFineField_le L hNf a hβ hT Λ V hV
  have h1θ : (0 : ℝ) ≤ 1 + θ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcost4 h1θ
  rw [hcost1, hcost2]
  linarith

/-! ## Section 4 (`CRP4`). A cell that is not bad is flat -/

private lemma shiftSite4D_blockSite4D_false_crp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma shift2_dblSite4D_crp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, dblSite4D, h]

private lemma shiftSite4D_blockSite4D_true_crp {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ρ : Fin 4} (hξ : ξ ρ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ρ =
      blockSite4D (Nf := Nf) (shiftSite4D z ρ) (Function.update ξ ρ false) := by
  have h1 := shiftSite4D_blockSite4D_false_crp (Nf := Nf) z
    (ξ := Function.update ξ ρ false) (ν := ρ) (Function.update_self ρ false ξ)
  have hupd : Function.update (Function.update ξ ρ false) ρ true = ξ := by
    funext α
    by_cases hα : α = ρ
    · subst hα; simp [hξ]
    · simp [hα]
  rw [hupd] at h1
  rw [← h1]
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add,
    shift2_dblSite4D_crp hNf z ρ]

/-- The tree gauge at a site of a block is the tree path from the block origin. -/
theorem intraBlockTreeGauge_blockSite4D_eq {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (x : Site4D Nc) (η : Fin 4 → Bool) :
    intraBlockTreeGauge hNf U (blockSite4D x η) = fwdTransPath U (dblSite4D x) η 1 := by
  unfold intraBlockTreeGauge
  have hs : (blockSiteEquiv hNf).symm (blockSite4D x η) = (x, η) :=
    (blockSiteEquiv hNf).left_inv (x, η)
  rw [hs]

/-- **`CRP4` (`treeGauge_nonTree_near_canonical_of_cell`).** A CELL THAT IS NOT BAD IS FLAT: if
    the 96 plaquettes of the cell of a non-tree link have a deficit at most `δ_f` and the four
    outgoing coarse links of the cell are within `δ_w` of their corner paths, the tree-gauge
    value of the link is within the pair deficit `284 δ_f + 4 δ_w` of the canonical background
    of the coarse field. -/
theorem treeGauge_nonTree_near_canonical_of_cell {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hδw : 0 ≤ δ_w)
    (V : Link4D Nc → G) (U : Link4D Nf → G) (w : NonTreeLink4D Nc Nf)
    (hplaq : ∀ q ∈ cellPlaqFinset (Nf := Nf) (fineBlock4D hNf w.1.1),
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    (hwire : ∀ μ : Fin 4, (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (fineBlock4D hNf w.1.1)) μ)⁻¹ *
        V (fineBlock4D hNf w.1.1, μ)) ≤ δ_w) :
    pairDeficit R (canonicalCoarseBg hNf V w) (treeGaugeFixedNonTree hNf U w) ≤
      284 * δ_f + 4 * δ_w := by
  let z : Site4D Nc := fineBlock4D hNf w.1.1
  let ξ : Fin 4 → Bool := ((blockSiteEquiv hNf).symm w.1.1).2
  let μ : Fin 4 := w.1.2
  have hw_eq : w.1 = (blockSite4D (Nf := Nf) z ξ, μ) :=
    Prod.ext ((blockSiteEquiv hNf).apply_symm_apply w.1.1).symm rfl
  have hrec : gaugeTransform4D (intraBlockTreeGauge hNf U) U =
      extendTreeOne (treeGaugeFixedNonTree hNf U) :=
    (treeGaugeFixedNonTree_props G hNf).2.2.2 U
  have hWU : treeGaugeFixedNonTree hNf U w =
      gaugeTransform4D (intraBlockTreeGauge hNf U) U (blockSite4D (Nf := Nf) z ξ, μ) :=
    congrArg (gaugeTransform4D (intraBlockTreeGauge hNf U) U) hw_eq
  have hplaq_tr : ∀ (ζ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D
        (extendTreeOne (treeGaugeFixedNonTree hNf U)) (blockSite4D (Nf := Nf) z ζ, pq)) ≤
        δ_f := fun ζ pq ↦ by
    rw [← hrec, charPlaq_plaquetteHolonomy4D_gaugeTransform R]
    exact hplaq _ (Finset.mem_image.mpr ⟨(ζ, pq), Finset.mem_univ _, rfl⟩)
  have hintra : ∀ (ζ : Fin 4 → Bool) (ρ : Fin 4), ζ ρ = false →
      (d : ℝ) - charPlaq G R
        (gaugeTransform4D (intraBlockTreeGauge hNf U) U (blockSite4D (Nf := Nf) z ζ, ρ)) ≤
        14 * δ_f := fun ζ ρ hζ ↦ by
    rw [hrec]
    exact (intraBlock_nonTree_eq_plaq_prod_and_deficit_le R
      (treeGaugeFixedNonTree hNf U) z hζ).2 hδf hplaq_tr
  have hbg : canonicalCoarseBg hNf V w = bif ξ μ then V (z, μ) else 1 := rfl
  rw [hbg, hWU]
  cases hξ : ξ μ
  · simp only [Bool.cond_false]
    rw [pairDeficit_one_left]
    have h14 := hintra ξ μ hξ
    linarith
  · simp only [Bool.cond_true]
    let η : Fin 4 → Bool := Function.update ξ μ false
    have hημ : η μ = false := Function.update_self μ false ξ
    have hη_mem : η ∈ faceOffsets4D μ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ η, hημ⟩
    have hupd_ξ : Function.update η μ true = ξ := by
      funext α
      by_cases hα : α = μ
      · subst hα; simp [hξ]
      · simp [η, hα]
    have h_false : shiftSite4D (blockSite4D (Nf := Nf) z η) μ =
        blockSite4D (Nf := Nf) z ξ := by
      rw [shiftSite4D_blockSite4D_false_crp z hημ, hupd_ξ]
    have h_true : shiftSite4D (blockSite4D (Nf := Nf) z ξ) μ =
        blockSite4D (Nf := Nf) (shiftSite4D z μ) η :=
      shiftSite4D_blockSite4D_true_crp hNf z hξ
    have hg1 := intraBlockTreeGauge_blockSite4D_eq hNf U z η
    have hg2 := intraBlockTreeGauge_blockSite4D_eq hNf U (shiftSite4D z μ) η
    have hident :
        gaugeTransform4D (intraBlockTreeGauge hNf U) U (blockSite4D (Nf := Nf) z ξ, μ) =
          (gaugeTransform4D (intraBlockTreeGauge hNf U) U
            (blockSite4D (Nf := Nf) z η, μ))⁻¹ * stapledPathHolonomy U (z, μ) η 1 := by
      unfold gaugeTransform4D stapledPathHolonomy longTwoStep
      dsimp only
      rw [h_false, h_true, ← hg1, ← hg2]
      group
    rw [hident]
    have hA : (d : ℝ) - charPlaq G R
        (gaugeTransform4D (intraBlockTreeGauge hNf U) U (blockSite4D (Nf := Nf) z η, μ)) ≤
        14 * δ_f := hintra η μ hημ
    have hcorner : (d : ℝ) - charPlaq G R
        ((stapledPathHolonomy U (z, μ) η 1)⁻¹ * longTwoStep U (dblSite4D z) μ) ≤ 64 * δ_f :=
      stapledPathHolonomy_cellLocal_corner_deficit_le R hNf hδf (z, μ) hplaq hη_mem 1
    have hwz : (d : ℝ) - charPlaq G R
        ((longTwoStep U (dblSite4D z) μ)⁻¹ * V (z, μ)) ≤ δ_w := hwire μ
    have hmm := pairDeficit_mul_mul_le R (1 : G) (V (z, μ))
      (gaugeTransform4D (intraBlockTreeGauge hNf U) U (blockSite4D (Nf := Nf) z η, μ))⁻¹
      (stapledPathHolonomy U (z, μ) η 1)
    rw [one_mul] at hmm
    have h1 : pairDeficit R (1 : G)
        (gaugeTransform4D (intraBlockTreeGauge hNf U) U (blockSite4D (Nf := Nf) z η, μ))⁻¹ ≤
        14 * δ_f := by
      rw [pairDeficit_one_left, charPlaq_inv G R]
      exact hA
    have htri := pairDeficit_triangle R (V (z, μ)) (longTwoStep U (dblSite4D z) μ)
      (stapledPathHolonomy U (z, μ) η 1)
    have h2 : pairDeficit R (V (z, μ)) (longTwoStep U (dblSite4D z) μ) ≤ δ_w := by
      rw [pairDeficit_comm]
      exact hwz
    have h3 : pairDeficit R (longTwoStep U (dblSite4D z) μ)
        (stapledPathHolonomy U (z, μ) η 1) ≤ 64 * δ_f := by
      rw [pairDeficit_comm]
      exact hcorner
    linarith

/-- **`CRP4` (`flatCollar_of_goodCells`).** If no cell of the 2-collar outside a region is bad at
    `(δ_f, δ_w)`, the 2-collar outside the region is `(284 δ_f + 4 δ_w)`-flat. -/
theorem flatCollar_of_goodCells {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hδw : 0 ≤ δ_w)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nc → G) (U : Link4D Nf → G)
    (hgood : ∀ y ∈ regCollarBlocks Nc 2 Λ, y ∉ Λ →
      (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w y)
    (w : NonTreeLink4D Nc Nf) (hc : fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ)
    (hΛ : fineBlock4D hNf w.1.1 ∉ Λ) :
    pairDeficit L.carrier.rep (canonicalCoarseBg hNf V w) (treeGaugeFixedNonTree hNf U w) ≤
      284 * δ_f + 4 * δ_w := by
  have hnb := hgood _ hc hΛ
  have hplaq : ∀ q ∈ cellPlaqFinset (Nf := Nf) (fineBlock4D hNf w.1.1),
      (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U q) ≤ δ_f :=
    fun q hq ↦ by
      by_contra hcon
      exact hnb (Or.inl ⟨q, hq, (not_le.mp hcon).le⟩)
  have hwire : ∀ μ : Fin 4, (L.repDim : ℝ) - charPlaq G L.carrier.rep
      ((longTwoStep U (dblSite4D (fineBlock4D hNf w.1.1)) μ)⁻¹ *
        V (fineBlock4D hNf w.1.1, μ)) ≤ δ_w := fun μ ↦ by
    by_contra hcon
    exact hnb (Or.inr ⟨μ, (not_le.mp hcon).le⟩)
  exact treeGauge_nonTree_near_canonical_of_cell L.carrier.rep hNf hδf hδw V U w hplaq hwire

/-! ## Section 5 (`CRP5`). The Peierls bound of a set of bad cells at a flat collar -/

/-- **`CRP5` (`treeGaugeFixedNonTree_patchLinks_of_notMem`).** The tree-gauge value at a non-tree
    link based outside a region does not read the region's non-tree links. -/
theorem treeGaugeFixedNonTree_patchLinks_of_notMem (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (u : Subtype (regNonTreeLinkSet hNf Λ) → G) (U : Link4D Nf → G)
    {w : NonTreeLink4D Nc Nf} (hw : fineBlock4D hNf w.1.1 ∉ Λ) :
    treeGaugeFixedNonTree hNf (patchLinks (regNonTreeLinkSet hNf Λ) u U) w =
      treeGaugeFixedNonTree hNf U w := by
  rw [(treeGaugeFixedNonTree_patchLinks_regNonTree G hNf Λ u U).2]
  exact patchNonTree_apply_notMem hNf Λ _ _ hw

/-- **`CRP5` (`simple_badCellSet_stepSetCondExpect_le_of_flatCollar`).** THE PEIERLS BOUND AT A
    FLAT COLLAR: for a region `Λ`, a set `B ⊆ Λ` of cells, a coarse field whose plaquettes at
    the blocks of the 1-collar have a deficit at most `T` and a fine configuration that is
    `ε'`-flat on the 2-collar outside the region, the one-rung conditional weight that every
    cell of `B` is bad at `(δ_f, δ_w)` is at most the polynomial constants times the exponential
    of the cost of the reference patch minus the gain of the bad cells. -/
theorem simple_badCellSet_stepSetCondExpect_le_of_flatCollar {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Λ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      fineBlock4D hNf w.1.1 ∉ Λ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Λ)
        ((⋂ z ∈ B, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + θ) *
              ((1 + θ) * (β * ((regCollarPlaquettes hNf Λ).card : ℝ) * T) +
                (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
                  112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε')) +
            (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) -
          (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^
          Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) := by
  have hcost := regionalCost_canonicalRefPatch_le L hNf ha hβ hθ hθτ hε' hT Λ Vc U hV hflat
  have h1θ : (0 : ℝ) ≤ 1 + θ := by linarith
  have h1a : (0 : ℝ) ≤ 1 + a := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcost h1θ
  have hC : (0 : ℝ) ≤
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^
        (regActiveCoarseLinks Nc Λ).card := by positivity
  have hK : (0 : ℝ) ≤ ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^
      Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) := by positivity
  refine (simple_badCellSet_stepSetCondExpect_le L hNf ha hβ Λ B hB hδf hgap hM hMε hθ hθτ
    Vc U (canonicalRefPatch G hNf Λ Vc U)).trans ?_
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC) hK
  linarith

/-- **`CRP5` (`simple_badCellSet_stepSetCondExpect_le_of_goodCollar`).** The Peierls bound at a
    flat collar when no cell of the 2-collar outside the region is bad at `(δ_f', δ_w')`: the
    flatness is `284 δ_f' + 4 δ_w'`. -/
theorem simple_badCellSet_stepSetCondExpect_le_of_goodCollar {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {δ_f' δ_w' T : ℝ} (hδf' : 0 ≤ δ_f') (hδw' : 0 ≤ δ_w') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Λ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hgood : ∀ y ∈ regCollarBlocks Nc 2 Λ, y ∉ Λ →
      (Vc, U) ∉ cellBadStepEvent L hNf δ_f' δ_w' y) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Λ)
        ((⋂ z ∈ B, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + θ) *
              ((1 + θ) * (β * ((regCollarPlaquettes hNf Λ).card : ℝ) * T) +
                (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
                  112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) *
                    (284 * δ_f' + 4 * δ_w'))) +
            (1 + τ) * ((16 * β * ((regCollarPlaquettes hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) -
          (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^
          Fintype.card (Subtype (regNonTreeLinkSet hNf Λ)) :=
  simple_badCellSet_stepSetCondExpect_le_of_flatCollar L hNf ha hβ Λ B hB hδf hgap hM hMε
    hθ hθτ (by linarith) hT Vc U hV
    (flatCollar_of_goodCells L hNf hδf' hδw' Λ Vc U hgood)

end

end Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
