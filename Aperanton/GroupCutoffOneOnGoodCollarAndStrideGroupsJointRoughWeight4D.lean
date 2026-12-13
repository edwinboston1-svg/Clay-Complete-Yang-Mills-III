/-
  Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
  The cutoff of the ball group and of a stride ring group is 1 at every fine configuration at
  which no cell of the group's 3-collar is bad; the joint rough weights of the ball group and
  the stride groups at a fixed datum with a flat 2-ring.
-/
import Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
import Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
import Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

/-!
# The groups' cutoffs on good collars, and the joint rough weights of the stride groups

WHAT IT BINDS. The two cutoffs of the one-rung nested contraction, `cleanBallGroupCutoff4D` of
the ball group and `strideAnnulusGroupCutoff4D` of the ring group of index `q` (root 921): each
is the indicator of the chart event of the group around the canonical background of the coarse
field, times the indicators of collar events on a 2-block buffer (root 913), read at the
tree-gauge values of the fine configuration. Root 852's bad cell event `cellBadStepEvent` and
its cover theorem; and, through root 926, the density `stapledBlockKer * wilsonBoltzmann4D` of
one block step at a fixed coarse field in the one-rung conditional mean `stepSetCondExpect`
over the non-tree fine links of a region.

WHAT THE MODULE PROVES.

* (`GCB0`) `nonTreeBgToGroupField_congr_link`, `plaquetteHolonomy4D_congr_links`,
  `fineBlock4D_shift_mem_regCollarBlocks`, `collarConditions_congr`: the two collar conditions
  (plaquettes within `2 r_plaq` of the unit, stapled paths within `2 r_align` of the coarse
  value), asked of the plaquettes and the coarse links that satisfy two predicates, pass from
  a non-tree field to every non-tree field that agrees with it at the links they read.
* (`GCB1`) `regBufferCleanLift4D_eq_one_of_exteriorCollar`: for every region, if the
  tree-gauge values of the fine configuration outside the region are in root 852's exterior
  collar set, the buffer cutoff of root 913 is 1.
  `cleanBallGroupCutoff4D_eq_one_of_goodCells`: THE BALL GROUP'S CUTOFF IS 1 at every pair of
  a coarse field and a fine configuration with no bad cell at `(δ_f, δ_w)` in the 3-collar of
  the ball, under the threshold conditions of root 852's cover theorem.
* (`GCB2`) `annulusCollarLifts_eq_one_of_exteriorCollar`: for a ring of any inner radius and
  width, the same for the inner and the outer collar cutoffs.
  `strideAnnulusGroupCutoff4D_eq_one_of_goodCells`: THE RING GROUP'S CUTOFF IS 1 when no cell
  of the 3-collar of the ring is bad.
* (`GCB3`) `cleanBallGroupCutoff4D_measurable_and_range`,
  `strideAnnulusGroupCutoff4D_measurable_and_range`: both cutoffs are measurable with values
  in `[0, 1]`.
* (`GCB4`) `roughGroupWeight`, the number `p = g · (the Peierls bound for no cell) · e^(-m)`,
  `m = min(β δ_f, a (δ_w / 2 - 128 δ_f))`.
  `cutoffFamily_roughRangeProd_stepSetCondExpect_le_pow`: for a family of cutoffs `χ i` with
  values in `[0, 1]`, each equal to 1 where no cell of a set `Γ i` is bad, the sets pairwise
  disjoint inside a region `Θ` and of at most `g` cells, at a coarse field whose plaquettes at
  the 1-collar of `Θ` have a deficit at most `T` and a fine configuration that is `ε'`-flat on
  the 2-collar outside `Θ`: the one-rung conditional mean of `∏_{lo ≤ i < hi} (1 - χ i)` is at
  most `p^(hi - lo)`.
  `cutoffFamily_centreAndRange_stepSetCondExpect_le_pow`: with one more cutoff `χ₀` and its
  set `Γ₀`, the mean of `(1 - χ₀) ∏_{i < k} (1 - χ i)` is at most `p^(k + 1)`.
* (`GCB5`) `strideShellGroup4D_zero`: the stride group of index 0 is the ball.
  `strideGroups_roughRangeProd_stepSetCondExpect_le_pow` and
  `ballAndStrideGroups_jointRough_stepSetCondExpect_le_pow`: (`GCB4`) for root 921's cutoffs,
  the sets being the 3-collars of the stride groups of an injective sequence of indices: THE
  JOINT ROUGH WEIGHTS that root 922's closed forms ask, at every fixed datum with a flat
  2-ring.

THE DOMAIN OF THE THEOREMS. (`GCB0`) every compact connected simple Lie group with its matrix
carrier, every pair of lattices `Nf = 2 Nc`, every pair of predicates. (`GCB1`), (`GCB2`) the
same, every region, every ring; the statements with good cells for `0 < δ_f`, `0 < δ_w`,
`√(6112 δ_f + 8 δ_w)` below the radius of the logarithm, `2 √(…) ≤ r_sf`, `7 √(…) ≤ 2 r_plaq`,
`5 √(…) ≤ r_align`. (`GCB3`) `0 < r_sf`, `√m r_sf` below the radius of the Haar chart.
(`GCB4`), (`GCB5`) the conditions of root 926: `a ≥ 0`, `β ≥ 0`, `0 ≤ δ_f`, `256 δ_f ≤ δ_w`,
`θ > 0`, `θ τ = 1`, `ε' ≥ 0`, `T ≥ 0`, `M ≥ 1`, `4 d² < ε M²`; in (`GCB5`) with those of
(`GCB1`) to (`GCB3`).
-/

set_option autoImplicit false

namespace Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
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
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

noncomputable section

/-! ## Section 0 (`GCB0`). The collar conditions read only the links of their plaquettes and
paths -/

/-- Two non-tree fields that agree at a link have carrier fields that agree at it. -/
theorem nonTreeBgToGroupField_congr_link
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Φ₁ Φ₂ : NonTreeLink4D Nc Nf → G} {e : Link4D Nf}
    (h : ∀ hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf), Φ₁ ⟨e, hnt⟩ = Φ₂ ⟨e, hnt⟩) :
    nonTreeBgToGroupField L Φ₁ e = nonTreeBgToGroupField L Φ₂ e := by
  unfold nonTreeBgToGroupField
  by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : extendTreeOne (fun w ↦ carrierOnto L (Φ₁ w)) e = carrierOnto L (Φ₁ ⟨e, hnt⟩) :=
      extendTreeOne_nonTree (fun w ↦ carrierOnto L (Φ₁ w)) ⟨e, hnt⟩
    have h2 : extendTreeOne (fun w ↦ carrierOnto L (Φ₂ w)) e = carrierOnto L (Φ₂ ⟨e, hnt⟩) :=
      extendTreeOne_nonTree (fun w ↦ carrierOnto L (Φ₂ w)) ⟨e, hnt⟩
    rw [h1, h2, h hnt]
  · rw [extendTreeOne_tree _ hnt, extendTreeOne_tree _ hnt]

/-- Two fields that agree at the four links of a plaquette have the same holonomy there. -/
theorem plaquetteHolonomy4D_congr_links {H : Type*} [Group H] {N : Fin 4 → ℕ}
    {U₁ U₂ : Link4D N → H} (p : Plaquette4D N)
    (h1 : U₁ (p.1, p.2.1.1) = U₂ (p.1, p.2.1.1))
    (h2 : U₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = U₂ (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (h3 : U₁ (shiftSite4D p.1 p.2.1.2, p.2.1.1) = U₂ (shiftSite4D p.1 p.2.1.2, p.2.1.1))
    (h4 : U₁ (p.1, p.2.1.2) = U₂ (p.1, p.2.1.2)) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  unfold plaquetteHolonomy4D
  dsimp only
  rw [h1, h2, h3, h4]

/-- The block of a neighbour of a site whose block is in the `r`-collar is in the `s`-collar,
    `r + 1 ≤ s`. -/
theorem fineBlock4D_shift_mem_regCollarBlocks
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r s : ℕ} (hrs : r + 1 ≤ s)
    {x : Site4D Nf} (hx : fineBlock4D hNf x ∈ regCollarBlocks Nc r Λ) (α : Fin 4) :
    fineBlock4D hNf (shiftSite4D x α) ∈ regCollarBlocks Nc s Λ := by
  rcases fineBlock4D_shiftSite4D_eq_or_shift hNf x α with heq | heq
  · rw [heq]
    exact regCollarBlocks_mono Λ (by omega) hx
  · rw [heq]
    exact mem_regCollarBlocks_of_shift Λ hrs hx α

/-- **`GCB0` (`collarConditions_congr`).** The two collar conditions, asked of the plaquettes
    and the coarse links that satisfy two predicates, pass from a non-tree field to every
    non-tree field whose carrier field agrees with it at the links they read. -/
theorem collarConditions_congr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Φ₁ Φ₂ : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G) {r_plaq r_align : ℝ}
    (P_pl : Plaquette4D Nf → Prop) (P_lk : Link4D Nc → Prop)
    (hpl : ∀ p : Plaquette4D Nf, P_pl p → ∀ e : Link4D Nf,
      (e.1 = p.1 ∨ e.1 = shiftSite4D p.1 p.2.1.1 ∨ e.1 = shiftSite4D p.1 p.2.1.2) →
      nonTreeBgToGroupField L Φ₁ e = nonTreeBgToGroupField L Φ₂ e)
    (hlk : ∀ ℓ : Link4D Nc, P_lk ℓ → ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      nonTreeBgToGroupField L Φ₁ e = nonTreeBgToGroupField L Φ₂ e)
    (h1 : (∀ p : Plaquette4D Nf, P_pl p →
        frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L Φ₁) p).1.1 - 1) ≤
          2 * r_plaq) ∧
      (∀ ℓ : Link4D Nc, P_lk ℓ → ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L Φ₁) ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align)) :
    (∀ p : Plaquette4D Nf, P_pl p →
        frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L Φ₂) p).1.1 - 1) ≤
          2 * r_plaq) ∧
      (∀ ℓ : Link4D Nc, P_lk ℓ → ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L Φ₂) ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) := by
  refine ⟨fun p hp ↦ ?_, fun ℓ hℓ η hη σ ↦ ?_⟩
  · have hp_eq : plaquetteHolonomy4D (nonTreeBgToGroupField L Φ₂) p =
        plaquetteHolonomy4D (nonTreeBgToGroupField L Φ₁) p :=
      plaquetteHolonomy4D_congr_links p
        (hpl p hp (p.1, p.2.1.1) (Or.inl rfl)).symm
        (hpl p hp (shiftSite4D p.1 p.2.1.1, p.2.1.2) (Or.inr (Or.inl rfl))).symm
        (hpl p hp (shiftSite4D p.1 p.2.1.2, p.2.1.1) (Or.inr (Or.inr rfl))).symm
        (hpl p hp (p.1, p.2.1.2) (Or.inl rfl)).symm
    rw [hp_eq]
    exact h1.1 p hp
  · have hs_eq : stapledPathHolonomy (nonTreeBgToGroupField L Φ₂) ℓ η σ =
        stapledPathHolonomy (nonTreeBgToGroupField L Φ₁) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e he ↦ (hlk ℓ hℓ e he).symm) hη σ
    rw [hs_eq]
    exact h1.2 ℓ hℓ η hη σ

/-! ## Section 1 (`GCB1`). The ball group -/

/-- **`GCB1` (`regBufferCleanLift4D_eq_one_of_exteriorCollar`).** If the tree-gauge values of
    the fine configuration outside a region are in the exterior collar set of the region, the
    buffer cutoff of the region is 1. -/
theorem regBufferCleanLift4D_eq_one_of_exteriorCollar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {r_plaq r_align : ℝ} (U : Link4D Nf → G)
    (hext : (fun v : NonTreeOut4D Nc Nf hNf Λ ↦ treeGaugeFixedNonTree hNf U v.1) ∈
      regExteriorCollarSet L hNf Λ r_plaq r_align Vc) :
    regBufferCleanLift4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U =
      1 := by
  let W_bg : NonTreeIn4D Nc Nf hNf Λ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  let W_U : NonTreeOut4D Nc Nf hNf Λ → G := fun v ↦ treeGaugeFixedNonTree hNf U v.1
  let b : NonTreeIn4D Nc Nf hNf (regTwoBlockBuffer4D Nc Λ) → G :=
    fun u ↦ treeGaugeFixedNonTree hNf U u.1
  have hfield : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_U) e =
        nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg
          (regGlueOut hNf Λ (regTwoBlockBuffer4D Nc Λ) b (fun _ ↦ 1))) e := fun e he2 ↦ by
    refine nonTreeBgToGroupField_congr_link L fun hnt ↦ ?_
    by_cases hΛ : fineBlock4D hNf e.1 ∈ Λ
    · rw [patchNonTree_of_mem hNf Λ W_bg _ hΛ, patchNonTree_of_mem hNf Λ W_bg _ hΛ]
    · have hbuf : fineBlock4D hNf e.1 ∈ regTwoBlockBuffer4D Nc Λ :=
        Finset.mem_sdiff.mpr ⟨he2, hΛ⟩
      rw [patchNonTree_of_notMem hNf Λ W_bg _ hΛ, patchNonTree_of_notMem hNf Λ W_bg _ hΛ]
      exact (regGlueOut_of_mem hNf Λ (regTwoBlockBuffer4D Nc Λ) b (fun _ ↦ 1)
        ⟨⟨e, hnt⟩, hΛ⟩ hbuf).symm
  have hmem : b ∈ regBufferCleanEvent4D L hNf Λ W_bg Vc r_plaq r_align :=
    collarConditions_congr L hNf (patchNonTree hNf Λ W_bg W_U)
      (patchNonTree hNf Λ W_bg (regGlueOut hNf Λ (regTwoBlockBuffer4D Nc Λ) b (fun _ ↦ 1))) Vc
      (fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ)
      (fun ℓ ↦ ℓ ∈ regActiveCoarseLinks Nc Λ)
      (fun p hp e he ↦ hfield e (by
        rcases he with h | h | h
        · rw [h]
          exact regCollarBlocks_mono Λ (by omega) hp
        · rw [h]
          exact fineBlock4D_shift_mem_regCollarBlocks hNf Λ (by omega) hp _
        · rw [h]
          exact fineBlock4D_shift_mem_regCollarBlocks hNf Λ (by omega) hp _))
      (fun ℓ hℓ e he ↦ hfield e (by
        obtain ⟨hl1, hl2⟩ := regActive_endpoints_mem_collar Λ hℓ
        rcases he with h | h
        · rw [h]
          exact regCollarBlocks_mono Λ (by omega) hl1
        · rw [h]
          exact regCollarBlocks_mono Λ (by omega) hl2))
      hext
  exact Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))

/-- **`GCB1` (`cleanBallGroupCutoff4D_eq_one_of_goodCells`).** THE BALL GROUP'S CUTOFF IS 1 at
    every pair of a coarse field and a fine configuration with no bad cell in the 3-collar of
    the ball. -/
theorem cleanBallGroupCutoff4D_eq_one_of_goodCells
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hgood : ∀ w ∈ regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)),
      (Vc, U) ∉ cellBadStepEvent L hNf δ_f δ_w w) :
    cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U = 1 := by
  have hcov := (polymerBufferComplement_satisfies_collar_hyp L hNf).2
    (concentricBlockAnnulus4D z₀ 0 (n + 1)) hδf hδw hdel hrsf hrplaq hralign hgood
  have h1 : (regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
      (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ)) U = 1 :=
    Set.indicator_of_mem hcov.1 (fun _ ↦ (1 : ℝ))
  have h2 := regBufferCleanLift4D_eq_one_of_exteriorCollar L hNf
    (concentricBlockAnnulus4D z₀ 0 (n + 1)) Vc U hcov.2
  have hval : cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U =
      (regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
        regBufferCleanLift4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U := rfl
  rw [hval, h1, h2, mul_one]

/-! ## Section 2 (`GCB2`). The ring groups -/

/-- **`GCB2` (`annulusCollarLifts_eq_one_of_exteriorCollar`).** If the tree-gauge values of the
    fine configuration outside a ring are in the exterior collar set of the ring, the inner
    and the outer collar cutoffs of the ring are 1. -/
theorem annulusCollarLifts_eq_one_of_exteriorCollar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (Vc : Link4D Nc → G) {r_plaq r_align : ℝ} (U : Link4D Nf → G)
    (hext : (fun v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) ↦
        treeGaugeFixedNonTree hNf U v.1) ∈
      regExteriorCollarSet L hNf (concentricBlockAnnulus4D z₀ r_in m) r_plaq r_align Vc) :
    annulusInnerCollarLift4D L hNf z₀ r_in m (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc
        r_plaq r_align U = 1 ∧
      annulusOuterCollarLift4D L hNf z₀ r_in m (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc
        r_plaq r_align U = 1 := by
  let Γ := concentricBlockAnnulus4D z₀ r_in m
  let Λ_i := annulusHoleBlocks4D z₀ r_in
  let Γ_bo := annulusOuterTwoBuffer4D z₀ r_in m
  let W_bg : NonTreeIn4D Nc Nf hNf Γ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  let W_U : NonTreeOut4D Nc Nf hNf Γ → G := fun v ↦ treeGaugeFixedNonTree hNf U v.1
  let W_i : NonTreeIn4D Nc Nf hNf Λ_i → G := fun u ↦ treeGaugeFixedNonTree hNf U u.1
  let b_out : NonTreeIn4D Nc Nf hNf Γ_bo → G := fun u ↦ treeGaugeFixedNonTree hNf U u.1
  have hfield_in : ∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_in →
      nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W_U) e =
        nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg
          (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1))) e := fun e hd ↦ by
    refine nonTreeBgToGroupField_congr_link L fun hnt ↦ ?_
    by_cases hΓ : fineBlock4D hNf e.1 ∈ Γ
    · rw [patchNonTree_of_mem hNf Γ W_bg _ hΓ, patchNonTree_of_mem hNf Γ W_bg _ hΓ]
    · have hlt : siteInfDist z₀ (fineBlock4D hNf e.1) < r_in := by
        by_contra hge
        exact hΓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
      have hi : fineBlock4D hNf e.1 ∈ Λ_i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [patchNonTree_of_notMem hNf Γ W_bg _ hΓ, patchNonTree_of_notMem hNf Γ W_bg _ hΓ]
      exact (regGlueOut_of_mem hNf Γ Λ_i W_i (fun _ ↦ 1) ⟨⟨e, hnt⟩, hΓ⟩ hi).symm
  have hfield_out : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Γ →
      r_in ≤ siteInfDist z₀ (fineBlock4D hNf e.1) →
      nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W_U) e =
        nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg
          (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
            (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1)))) e := fun e he2 hd ↦ by
    refine nonTreeBgToGroupField_congr_link L fun hnt ↦ ?_
    by_cases hΓ : fineBlock4D hNf e.1 ∈ Γ
    · rw [patchNonTree_of_mem hNf Γ W_bg _ hΓ, patchNonTree_of_mem hNf Γ W_bg _ hΓ]
    · have hgt : r_in + m < siteInfDist z₀ (fineBlock4D hNf e.1) := by
        by_contra hle
        exact hΓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, by omega⟩)
      have hnot_i : fineBlock4D hNf e.1 ∉ Λ_i := fun hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2
        omega
      have hnot_u : fineBlock4D hNf e.1 ∉ Γ ∪ Λ_i :=
        fun hu ↦ (Finset.mem_union.mp hu).elim hΓ hnot_i
      have hbo : fineBlock4D hNf e.1 ∈ Γ_bo :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he2, hΓ⟩, hgt⟩
      rw [patchNonTree_of_notMem hNf Γ W_bg _ hΓ, patchNonTree_of_notMem hNf Γ W_bg _ hΓ,
        regGlueOut_of_notMem hNf Γ Λ_i (fun _ ↦ 1) _ ⟨⟨e, hnt⟩, hΓ⟩ hnot_i]
      exact (regGlueOut_of_mem hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1)
        ⟨⟨e, hnt⟩, hnot_u⟩ hbo).symm
  have hin : W_i ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg Vc r_plaq r_align :=
    collarConditions_congr L hNf (patchNonTree hNf Γ W_bg W_U)
      (patchNonTree hNf Γ W_bg (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1))) Vc
      (fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ ∧
        plaquetteMinShellDist hNf z₀ p < r_in)
      (fun ℓ ↦ ℓ ∈ regActiveCoarseLinks Nc Γ ∧ coarseLinkMinShellDist z₀ ℓ < r_in)
      (fun p hp e he ↦ hfield_in e (by
        have hmx := (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2
        have hlt := hp.2
        unfold plaquetteMaxShellDist at hmx
        rcases he with h | h | h <;> rw [h] <;> omega))
      (fun ℓ hℓ e he ↦ hfield_in e (by
        have hmx := (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2
        have hlt := hℓ.2
        unfold coarseLinkMaxShellDist at hmx
        rcases he with h | h <;> rw [h] <;> omega))
      ⟨fun p hp ↦ hext.1 p hp.1, fun ℓ hℓ ↦ hext.2 ℓ hℓ.1⟩
  have hout : b_out ∈ annulusOuterCollarEvent4D L hNf z₀ r_in m W_bg Vc r_plaq r_align :=
    collarConditions_congr L hNf (patchNonTree hNf Γ W_bg W_U)
      (patchNonTree hNf Γ W_bg (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
        (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1)))) Vc
      (fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ ∧
        r_in ≤ plaquetteMinShellDist hNf z₀ p)
      (fun ℓ ↦ ℓ ∈ regActiveCoarseLinks Nc Γ ∧ r_in ≤ coarseLinkMinShellDist z₀ ℓ)
      (fun p hp e he ↦ by
        have hge := hp.2
        unfold plaquetteMinShellDist at hge
        rcases he with h | h | h
        · exact hfield_out e (by rw [h]; exact regCollarBlocks_mono Γ (by omega) hp.1)
            (by rw [h]; omega)
        · exact hfield_out e
            (by rw [h]; exact fineBlock4D_shift_mem_regCollarBlocks hNf Γ (by omega) hp.1 _)
            (by rw [h]; omega)
        · exact hfield_out e
            (by rw [h]; exact fineBlock4D_shift_mem_regCollarBlocks hNf Γ (by omega) hp.1 _)
            (by rw [h]; omega))
      (fun ℓ hℓ e he ↦ by
        have hge := hℓ.2
        unfold coarseLinkMinShellDist at hge
        obtain ⟨hl1, hl2⟩ := regActive_endpoints_mem_collar Γ hℓ.1
        rcases he with h | h
        · exact hfield_out e (by rw [h]; exact regCollarBlocks_mono Γ (by omega) hl1)
            (by rw [h]; omega)
        · exact hfield_out e (by rw [h]; exact regCollarBlocks_mono Γ (by omega) hl2)
            (by rw [h]; omega))
      ⟨fun p hp ↦ hext.1 p hp.1, fun ℓ hℓ ↦ hext.2 ℓ hℓ.1⟩
  exact ⟨Set.indicator_of_mem hin (fun _ ↦ (1 : ℝ)),
    Set.indicator_of_mem hout (fun _ ↦ (1 : ℝ))⟩

/-- **`GCB2` (`strideAnnulusGroupCutoff4D_eq_one_of_goodCells`).** THE RING GROUP'S CUTOFF IS 1
    at every pair of a coarse field and a fine configuration with no bad cell in the 3-collar
    of the ring. -/
theorem strideAnnulusGroupCutoff4D_eq_one_of_goodCells
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n q : ℕ)
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hgood : ∀ w ∈ regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1)),
      (Vc, U) ∉ cellBadStepEvent L hNf δ_f δ_w w) :
    strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U = 1 := by
  have hcov := (polymerBufferComplement_satisfies_collar_hyp L hNf).2
    (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1)) hδf hδw hdel hrsf hrplaq hralign
    hgood
  have h1 : (regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
      (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ)) U = 1 :=
    Set.indicator_of_mem hcov.1 (fun _ ↦ (1 : ℝ))
  obtain ⟨h2, h3⟩ := annulusCollarLifts_eq_one_of_exteriorCollar L hNf z₀ (q * (n + 9))
    (n + 1) Vc U hcov.2
  have hval : strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U =
      (regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
        annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U *
        annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U := rfl
  rw [hval, h1, h2, h3, mul_one, mul_one]

/-! ## Section 3 (`GCB3`). The cutoffs are measurable with values in `[0, 1]` -/

/-- **`GCB3` (`cleanBallGroupCutoff4D_measurable_and_range`).** The ball group's cutoff is
    measurable with values in `[0, 1]`. -/
theorem cleanBallGroupCutoff4D_measurable_and_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) (Vc : Link4D Nc → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (r_plaq r_align : ℝ) :
    Measurable (cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align) ∧
      ∀ U : Link4D Nf → G,
        0 ≤ cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U ∧
          cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U ≤ 1 := by
  let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
  let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  have hE_m : MeasurableSet (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf B₀ 0 0 W_bg hr_pos
      hr_lt).1
  obtain ⟨hκh_m, hκh_b, hκ_nn, -⟩ :=
    regBufferCleanCutoff4D_props L hNf B₀ W_bg Vc r_plaq r_align
  refine ⟨(measurable_const.indicator hE_m).mul hκh_m, fun U ↦ ?_⟩
  have hval : cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U =
      (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
        regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U := rfl
  have h1 := indicator_one_mem_Icc (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf) U
  have h2_nn : 0 ≤ regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U := hκ_nn _
  have h2_le : regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U ≤ 1 :=
    (le_abs_self _).trans (hκh_b U)
  rw [hval]
  exact ⟨mul_nonneg h1.1 h2_nn, (mul_le_of_le_one_right h1.1 h2_le).trans h1.2⟩

/-- **`GCB3` (`strideAnnulusGroupCutoff4D_measurable_and_range`).** A ring group's cutoff is
    measurable with values in `[0, 1]`. -/
theorem strideAnnulusGroupCutoff4D_measurable_and_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n q : ℕ) (Vc : Link4D Nc → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (r_plaq r_align : ℝ) :
    Measurable (strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align) ∧
      ∀ U : Link4D Nf → G,
        0 ≤ strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U ∧
          strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U ≤ 1 := by
  let Γ := concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1)
  let W_bg : NonTreeIn4D Nc Nf hNf Γ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  have hE_m : MeasurableSet (regNonTreeChartEvent4D L hNf Γ W_bg r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ 0 0 W_bg hr_pos
      hr_lt).1
  obtain ⟨hin_m, hout_m, hin_b, hout_b, hin_nn, hout_nn, -⟩ :=
    annulusInnerOuterCollarCutoff4D_props L hNf z₀ (q * (n + 9)) (n + 1) W_bg Vc r_plaq
      r_align
  refine ⟨((measurable_const.indicator hE_m).mul hin_m).mul hout_m, fun U ↦ ?_⟩
  have hval : strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U =
      (regNonTreeChartEvent4D L hNf Γ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
        annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1) W_bg Vc r_plaq r_align U *
        annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1) W_bg Vc r_plaq r_align U :=
    rfl
  have h1 := indicator_one_mem_Icc (regNonTreeChartEvent4D L hNf Γ W_bg r_sf) U
  have h2_nn : 0 ≤ annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1) W_bg Vc r_plaq
      r_align U := hin_nn _
  have h2_le : annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1) W_bg Vc r_plaq
      r_align U ≤ 1 := (le_abs_self _).trans (hin_b U)
  have h3_nn : 0 ≤ annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1) W_bg Vc r_plaq
      r_align U := hout_nn _
  have h3_le : annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1) W_bg Vc r_plaq
      r_align U ≤ 1 := (le_abs_self _).trans (hout_b U)
  have h12_nn := mul_nonneg h1.1 h2_nn
  have h12_le := (mul_le_of_le_one_right h1.1 h2_le).trans h1.2
  rw [hval]
  exact ⟨mul_nonneg h12_nn h3_nn, (mul_le_of_le_one_right h12_nn h3_le).trans h12_le⟩

/-! ## Section 4 (`GCB4`). The joint rough weights of a family of cutoffs -/

/-- **`GCB4` (`roughGroupWeight`).** The number `p` of the joint rough weights: `g` times the
    Peierls bound for no cell of a region with the numbers `nA`, `nP`, `nL`, times `e^(-m)`,
    `m = min(β δ_f, a (δ_w / 2 - 128 δ_f))`. -/
def roughGroupWeight (d : ℕ) (g a β θ τ ε ε' T δ_f δ_w : ℝ) (M nA nP nL : ℕ) : ℝ :=
  g * flatCollarPeierlsBound d a β θ τ ε ε' T (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
      nA nP nL 0 *
    Real.exp (-(min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))))

/-- **`GCB4` (`cutoffFamily_roughRangeProd_stepSetCondExpect_le_pow`).** For a family of
    cutoffs with values in `[0, 1]`, each equal to 1 where no cell of its set is bad, the sets
    pairwise disjoint inside the region and of at most `g` cells, at a fixed datum with small
    coarse plaquettes on the 1-collar and a flat 2-ring: the one-rung conditional mean of the
    product of the rough functions over a range is at most `p^(hi - lo)`. -/
theorem cutoffFamily_roughRangeProd_stepSetCondExpect_le_pow {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) (Vc : Link4D Nc → G)
    (χ : ℕ → (Link4D Nf → G) → ℝ) (Γ : ℕ → Finset (Site4D Nc)) (lo hi : ℕ) (hlohi : lo ≤ hi)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    (hχ_m : ∀ i, lo ≤ i → i < hi → Measurable (χ i))
    (hχ_r : ∀ i, lo ≤ i → i < hi → ∀ U' : Link4D Nf → G, 0 ≤ χ i U' ∧ χ i U' ≤ 1)
    (hχ_one : ∀ i, lo ≤ i → i < hi → ∀ U' : Link4D Nf → G,
      (∀ z ∈ Γ i, (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w z) → χ i U' = 1)
    (hΓ : ∀ i, lo ≤ i → i < hi → Γ i ⊆ Θ)
    (hdisj : ∀ i j, lo ≤ i → i < hi → lo ≤ j → j < hi → i ≠ j → Disjoint (Γ i) (Γ j))
    {g : ℝ} (hg : ∀ i, lo ≤ i → i < hi → ((Γ i).card : ℝ) ≤ g)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) (roughRangeProd χ lo hi) Vc U ≤
      roughGroupWeight L.repDim g a β θ τ ε ε' T δ_f δ_w M (regActiveCoarseLinks Nc Θ).card
        (regCollarPlaquettes hNf Θ).card
        (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) ^ (hi - lo) := by
  rcases Nat.eq_or_lt_of_le hlohi with heq | hlt
  · subst heq
    have h1 : roughRangeProd χ lo lo = fun _ ↦ (1 : ℝ) := by
      funext U'
      unfold roughRangeProd
      rw [Finset.Ico_self, Finset.prod_empty]
    have h2 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) (roughRangeProd χ lo lo) Vc U = 1 := by
      rw [h1]
      exact stepSetCondExpect_const G L.carrier.continuous_wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) 1 Vc U
    have h3 : ∀ x : ℝ, x ^ (lo - lo) = 1 := fun x ↦ by rw [Nat.sub_self, pow_zero]
    exact h2.le.trans (h3 _).ge
  · have hprod : roughRangeProd χ lo hi =
        fun U' ↦ ∏ i : ↥(Finset.Ico lo hi), (1 - χ i.1 U') := by
      funext U'
      unfold roughRangeProd
      exact (Finset.prod_coe_sort (Finset.Ico lo hi) (fun i ↦ 1 - χ i U')).symm
    have hcard : Fintype.card ↥(Finset.Ico lo hi) = hi - lo := by
      rw [Fintype.card_coe, Nat.card_Ico]
    have hmem : ∀ i : ↥(Finset.Ico lo hi), lo ≤ i.1 ∧ i.1 < hi :=
      fun i ↦ Finset.mem_Ico.mp i.2
    have hmain := simple_jointRough_stepSetCondExpect_prod_le_pow L hNf ha hβ Θ
      (fun i : ↥(Finset.Ico lo hi) ↦ Γ i.1)
      (fun i ↦ hΓ i.1 (hmem i).1 (hmem i).2)
      (fun i j hij ↦ hdisj i.1 j.1 (hmem i).1 (hmem i).2 (hmem j).1 (hmem j).2
        (fun h ↦ hij (Subtype.ext h)))
      (fun i ↦ hg i.1 (hmem i).1 (hmem i).2)
      (by rw [hcard]; omega) hδf hgap hM hMε hθ hθτ hε' hT Vc U hV hflat
      (fun i U' ↦ 1 - χ i.1 U')
      (fun i ↦ measurable_const.sub (hχ_m i.1 (hmem i).1 (hmem i).2))
      (fun i U' ↦ by linarith [(hχ_r i.1 (hmem i).1 (hmem i).2 U').2])
      (fun i U' ↦ by linarith [(hχ_r i.1 (hmem i).1 (hmem i).2 U').1])
      (fun i U' hgood ↦ by
        rw [hχ_one i.1 (hmem i).1 (hmem i).2 U' hgood]
        exact sub_self 1)
    rw [hcard] at hmain
    rw [hprod]
    exact hmain

/-- **`GCB4` (`cutoffFamily_centreAndRange_stepSetCondExpect_le_pow`).** With one more cutoff
    `χ₀` and its set `Γ₀`, disjoint from the others: the one-rung conditional mean of
    `(1 - χ₀) ∏_{i < k} (1 - χ i)` is at most `p^(k + 1)`. -/
theorem cutoffFamily_centreAndRange_stepSetCondExpect_le_pow {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) (Vc : Link4D Nc → G)
    (χ₀ : (Link4D Nf → G) → ℝ) (Γ₀ : Finset (Site4D Nc))
    (χ : ℕ → (Link4D Nf → G) → ℝ) (Γ : ℕ → Finset (Site4D Nc)) (k : ℕ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    (hχ₀_m : Measurable χ₀) (hχ₀_r : ∀ U' : Link4D Nf → G, 0 ≤ χ₀ U' ∧ χ₀ U' ≤ 1)
    (hχ₀_one : ∀ U' : Link4D Nf → G,
      (∀ z ∈ Γ₀, (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w z) → χ₀ U' = 1)
    (hχ_m : ∀ i, i < k → Measurable (χ i))
    (hχ_r : ∀ i, i < k → ∀ U' : Link4D Nf → G, 0 ≤ χ i U' ∧ χ i U' ≤ 1)
    (hχ_one : ∀ i, i < k → ∀ U' : Link4D Nf → G,
      (∀ z ∈ Γ i, (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w z) → χ i U' = 1)
    (hΓ₀ : Γ₀ ⊆ Θ) (hΓ : ∀ i, i < k → Γ i ⊆ Θ)
    (hdisj₀ : ∀ i, i < k → Disjoint Γ₀ (Γ i))
    (hdisj : ∀ i j, i < k → j < k → i ≠ j → Disjoint (Γ i) (Γ j))
    {g : ℝ} (hg₀ : (Γ₀.card : ℝ) ≤ g) (hg : ∀ i, i < k → ((Γ i).card : ℝ) ≤ g)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) (fun U' ↦ (1 - χ₀ U') * roughRangeProd χ 0 k U') Vc U ≤
      roughGroupWeight L.repDim g a β θ τ ε ε' T δ_f δ_w M (regActiveCoarseLinks Nc Θ).card
        (regCollarPlaquettes hNf Θ).card
        (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) ^ (k + 1) := by
  have hmem : ∀ i : ↥(Finset.Ico 0 k), i.1 < k := fun i ↦ (Finset.mem_Ico.mp i.2).2
  have hfun : (fun U' : Link4D Nf → G ↦ (1 - χ₀ U') * roughRangeProd χ 0 k U') =
      fun U' ↦ ∏ o : Option ↥(Finset.Ico 0 k),
        (match o with
          | none => 1 - χ₀ U'
          | some i => 1 - χ i.1 U') := by
    funext U'
    have h1 : (∏ o : Option ↥(Finset.Ico 0 k),
        (match o with
          | none => 1 - χ₀ U'
          | some i => 1 - χ i.1 U')) =
        (1 - χ₀ U') * ∏ i : ↥(Finset.Ico 0 k), (1 - χ i.1 U') :=
      Fintype.prod_option _
    have h2 : roughRangeProd χ 0 k U' = ∏ i : ↥(Finset.Ico 0 k), (1 - χ i.1 U') :=
      (Finset.prod_coe_sort (Finset.Ico 0 k) (fun i ↦ 1 - χ i U')).symm
    exact (congrArg (fun t ↦ (1 - χ₀ U') * t) h2).trans h1.symm
  have hcard : Fintype.card (Option ↥(Finset.Ico 0 k)) = k + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, Nat.card_Ico, Nat.sub_zero]
  have hmain := simple_jointRough_stepSetCondExpect_prod_le_pow L hNf ha hβ Θ
    (fun o : Option ↥(Finset.Ico 0 k) ↦
      match o with
      | none => Γ₀
      | some i => Γ i.1)
    (fun o ↦ by
      cases o with
      | none => exact hΓ₀
      | some i => exact hΓ i.1 (hmem i))
    (fun o o' hne ↦ by
      cases o with
      | none =>
        cases o' with
        | none => exact absurd rfl hne
        | some j => exact hdisj₀ j.1 (hmem j)
      | some i =>
        cases o' with
        | none => exact (hdisj₀ i.1 (hmem i)).symm
        | some j =>
          exact hdisj i.1 j.1 (hmem i) (hmem j)
            (fun h ↦ hne (congrArg some (Subtype.ext h))))
    (fun o ↦ by
      cases o with
      | none => exact hg₀
      | some i => exact hg i.1 (hmem i))
    (by rw [hcard]; omega) hδf hgap hM hMε hθ hθτ hε' hT Vc U hV hflat
    (fun o U' ↦
      match o with
      | none => 1 - χ₀ U'
      | some i => 1 - χ i.1 U')
    (fun o ↦ by
      cases o with
      | none => exact measurable_const.sub hχ₀_m
      | some i => exact measurable_const.sub (hχ_m i.1 (hmem i)))
    (fun o U' ↦ by
      cases o with
      | none => exact sub_nonneg.mpr (hχ₀_r U').2
      | some i => exact sub_nonneg.mpr (hχ_r i.1 (hmem i) U').2)
    (fun o U' ↦ by
      cases o with
      | none => exact sub_le_self 1 (hχ₀_r U').1
      | some i => exact sub_le_self 1 (hχ_r i.1 (hmem i) U').1)
    (fun o U' hgood ↦ by
      cases o with
      | none => exact sub_eq_zero.mpr (hχ₀_one U' hgood).symm
      | some i => exact sub_eq_zero.mpr (hχ_one i.1 (hmem i) U' hgood).symm)
  rw [hcard] at hmain
  rw [hfun]
  exact hmain

/-! ## Section 5 (`GCB5`). The ball group and the stride groups of the lattice -/

/-- **`GCB5` (`strideShellGroup4D_zero`).** The stride group of index 0 is the ball. -/
theorem strideShellGroup4D_zero {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) :
    strideShellGroup4D z₀ n 0 = concentricBlockAnnulus4D z₀ 0 (n + 1) := by
  unfold strideShellGroup4D
  rw [Nat.zero_mul]

/-- **`GCB5` (`strideGroups_roughRangeProd_stepSetCondExpect_le_pow`).** THE JOINT ROUGH WEIGHT
    OF A RANGE OF STRIDE GROUPS: at a fixed datum with small coarse plaquettes on the 1-collar
    of the region and a flat 2-ring, the one-rung conditional mean of the product of the rough
    functions of the stride groups `idx i`, `lo ≤ i < hi`, is at most `p^(hi - lo)`. -/
theorem strideGroups_roughRangeProd_stepSetCondExpect_le_pow {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
    (hidx : Function.Injective idx) (lo hi : ℕ) (hlohi : lo ≤ hi)
    (hsub : ∀ i, lo ≤ i → i < hi →
      regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i)) ⊆ Θ)
    {g : ℝ} (hg : ∀ i, lo ≤ i → i < hi →
      ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ)
        (roughRangeProd
          (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align)
          lo hi) Vc U ≤
      roughGroupWeight L.repDim g a β θ τ ε ε' T δ_f δ_w M (regActiveCoarseLinks Nc Θ).card
        (regCollarPlaquettes hNf Θ).card
        (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) ^ (hi - lo) :=
  cutoffFamily_roughRangeProd_stepSetCondExpect_le_pow L hNf ha hβ Θ Vc
    (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align)
    (fun i ↦ regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))) lo hi hlohi
    hδf.le hgap
    (fun i _ _ ↦ (strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n (idx i) Vc
      hr_pos hr_lt r_plaq r_align).1)
    (fun i _ _ ↦ (strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n (idx i) Vc
      hr_pos hr_lt r_plaq r_align).2)
    (fun i _ _ U' hgood ↦ strideAnnulusGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n (idx i)
      hδf hδw hdel hrsf hrplaq hralign Vc U' hgood)
    hsub
    (fun _ _ _ _ _ _ hij ↦ pairwiseDisjoint_regCollar3_strideShellGroup4D z₀ n
      (fun h ↦ hij (hidx h)))
    hg hM hMε hθ hθτ hε' hT U hV hflat

/-- **`GCB5` (`ballAndStrideGroups_jointRough_stepSetCondExpect_le_pow`).** THE JOINT ROUGH
    WEIGHT OF THE BALL GROUP AND THE FIRST `k` STRIDE GROUPS: at such a datum the one-rung
    conditional mean of `(1 - χ₀) ∏_{i < k} (1 - χ i)` is at most `p^(k + 1)`. -/
theorem ballAndStrideGroups_jointRough_stepSetCondExpect_le_pow {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
    (hidx : Function.Injective idx) (k : ℕ) (hidx0 : ∀ i, i < k → idx i ≠ 0)
    (hsub₀ : regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)) ⊆ Θ)
    (hsub : ∀ i, i < k → regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i)) ⊆ Θ)
    {g : ℝ}
    (hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g)
    (hg : ∀ i, i < k →
      ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ)
        (fun U' ↦ (1 - cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U') *
          roughRangeProd
            (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align)
            0 k U') Vc U ≤
      roughGroupWeight L.repDim g a β θ τ ε ε' T δ_f δ_w M (regActiveCoarseLinks Nc Θ).card
        (regCollarPlaquettes hNf Θ).card
        (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) ^ (k + 1) :=
  cutoffFamily_centreAndRange_stepSetCondExpect_le_pow L hNf ha hβ Θ Vc
    (cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align)
    (regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)))
    (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align)
    (fun i ↦ regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))) k
    hδf.le hgap
    (cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ n Vc hr_pos hr_lt r_plaq
      r_align).1
    (cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ n Vc hr_pos hr_lt r_plaq
      r_align).2
    (fun U' hgood ↦ cleanBallGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n hδf hδw hdel hrsf
      hrplaq hralign Vc U' hgood)
    (fun i _ ↦ (strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n (idx i) Vc
      hr_pos hr_lt r_plaq r_align).1)
    (fun i _ ↦ (strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n (idx i) Vc
      hr_pos hr_lt r_plaq r_align).2)
    (fun i _ U' hgood ↦ strideAnnulusGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n (idx i)
      hδf hδw hdel hrsf hrplaq hralign Vc U' hgood)
    hsub₀ hsub
    (fun i hi ↦ by
      have h := pairwiseDisjoint_regCollar3_strideShellGroup4D z₀ n (k₁ := 0)
        (k₂ := idx i) (hidx0 i hi).symm
      rw [strideShellGroup4D_zero] at h
      exact h)
    (fun _ _ _ _ hij ↦ pairwiseDisjoint_regCollar3_strideShellGroup4D z₀ n
      (fun h ↦ hij (hidx h)))
    hg₀ hg hM hMε hθ hθτ hε' hT U hV hflat

end

end Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
