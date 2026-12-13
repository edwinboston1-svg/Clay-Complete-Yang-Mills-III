/-
  Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
  The gluing cost of the REFERENCE filling of a pocket's hole is at most (1 + θ) times the
  reference's own cost plus a constant times the sum, over the links read by the pocket's
  terms, of the pair deficits between the reference and the field; so part (c) of the rung
  theorem follows FROM the mean of that sum under the weight of the rest.
-/
import Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D

/-!
# The mean of the least gluing cost from the mean link distance to a reference

## What it binds

Root 944's cost of a pocket region `touchCost` (the plaquette deficits of the plaquettes that
touch the region at `β` and the mean path deficits of its active coarse links at `a`) and its
`gluingCost`, the library's `pairDeficit` of two group elements, root 949's factor of the rest
`restDensity`, root 950's named statement `PocketMeanLeastGluingCostHyp`, and the one-rung
conditional weight `stepSetCondExpect` of the connected bad pockets.

## What the module proves

* `MLD1` (`readByRegion`, `plaquetteHolonomy4D_congr_fourLinks`,
  `stapledPathDeficit_congr_ends`, `touchCost_congr_on_reads`, `touchCost_nonneg`). THE LINKS
  THAT THE COST OF A REGION READS: a fine link is read by the region `Λ` when it is one of the
  four links of a plaquette that touches `Λ` or has both ends in the two blocks of a coarse
  link that is active for `Λ`; two fields that agree on the links read by `Λ` have the same
  cost; the cost is nonnegative for `a, β ≥ 0`.
* `MLD2` (`touchCost_le_of_linkwise_on_reads`, `holeRestriction`,
  `gluingCost_le_of_reference`). THE COST NEAR A REFERENCE, ASKED ON THE LINKS READ ONLY: if
  the pair deficit between `U₂` and `U₁` is at most `ε` at every link read by `Λ`, then
  `touchCost U₁ ≤ (1 + θ) touchCost U₂ + (1 + τ) (16 β |touch| + 112 a |active|) ε`; and for a
  reference field `W`, the filling of the hole by `W` has gluing cost at most
  `(1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) ε` at every `y` whose
  patched field is within `ε` of `W` on the links read by `Λ`.
* `MLD3` (`linkDistance`, `linkDistance_nonneg`, `continuous_linkDistance`,
  `gluingCost_le_of_linkDistance`). THE LINK DISTANCE: for a finite set `N` of fine links,
  `linkDistance` is the sum over `N` of the pair deficits between the reference `W` and the
  field made of `W` on the hole, `y` on the rest of `S` and `U` outside `S`; it is continuous
  and nonnegative, and for `N` that holds the links read by `Λ` the reference filling has
  gluing cost at most
  `(1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) linkDistance`.
* `MLD4` (`meanLeastGluingCost_of_meanLinkDistance`, `PocketMeanLinkDistanceHyp`,
  `pocketMeanLeastGluingCostHyp_of_meanLinkDistance`,
  `stepSetCondExpect_exists_connectedBadPocket_le_of_meanLinkDistance`). THE MEAN FORM FROM THE
  MEAN LINK DISTANCE: FROM `∫ restDensity * linkDistance ≤ η ∫ restDensity`, the bound
  `w₀ = (1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) linkDistance` has every
  property that root 950's mean form asks, with the mean
  `(1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) η`. The named statement
  `PocketMeanLinkDistanceHyp` asks, for every `K`-connected pocket `P` that meets the seed, a
  reference field `W`, a finite set `N` of links that holds the links read by `P`, and
  `η ≥ 0`, `γ > 0` with `∫ restDensity * linkDistance ≤ η ∫ restDensity` and
  `2 ((1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) η + γ) ≤ C₁ |P|`; it gives
  root 950's `PocketMeanLeastGluingCostHyp`, and FROM it, with `(2 K + 1)^8 (2 q₀) ≤ 1/2`:
  the one-rung conditional weight that some `K`-connected pocket of at least `k ≥ 1` bad cells
  meets the seed is at most `2 |seed| ((2 K + 1)^8 (2 q₀))^k`.

## How it meets the other roots

Root 950 leaves part (c) of the rung theorem with the mean of a bound of the least gluing
cost. Here that bound is the cost of ONE filling, the reference field restricted to the hole,
and its mean is the mean of a sum of pair deficits of single links: for each link read by the
pocket's terms, the mean under the weight of the rest of the pair deficit between the
reference and the link. The comparison uses root 944's `touchCost_le_of_linkwise` (whose
hypothesis is on every link) through the congruence of `MLD1`. The filling is one fixed
configuration: for a set `S` in which the gauge inside the blocks next to the pocket is not
fixed, the mean pair deficit of a link next to the pocket is not small (the proof line's
16.43), and the statement is for a set `S` and a reference in one gauge.

## Its strength

`MLD4`'s last theorem takes `PocketMeanLinkDistanceHyp` as a hypothesis, and
`meanLeastGluingCost_of_meanLinkDistance` takes the mean of the link distance: no statement of
the module derives them. `MLD1`, `MLD2`, `MLD3` have no hypothesis beyond the ones they name.

## The domain of the theorems

`MLD1`: every group with a continuous unitary representation, every doubled 4D torus, every
region of blocks; `a, β ≥ 0` for the sign. `MLD2`, `MLD3`: `a, β ≥ 0`, `θ > 0`, `θ τ = 1`,
`ε ≥ 0`, every decidable set `S`, every reference field, every finite set of links. `MLD4`:
every compact second countable Hausdorff group for the first statement; every compact
connected simple Lie group with its matrix carrier, `0 ≤ δ_f`, `256 δ_f ≤ δ_w`, `M ≥ 1`,
`4 d² < ε M²`, every `K`, every seed set, `k ≥ 1` for the last.
-/

set_option autoImplicit false

namespace Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D

noncomputable section

/-! ## Section 1 (`MLD1`). The links that the cost of a region reads -/

/-- A fine link is read by the terms that touch the region `Λ`: it is one of the four links of
    a plaquette that touches `Λ`, or it has both ends in the two blocks of a coarse link that
    is active for `Λ`. -/
def readByRegion {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (e : Link4D Nf) : Prop :=
  (∃ p ∈ plaqTouchesRegion hNf Λ,
      e = (p.1, p.2.1.1) ∨ e = (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
      e = (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ e = (p.1, p.2.1.2)) ∨
  (∃ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) ∧
      (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
        fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2))

/-- **`MLD1` (`plaquetteHolonomy4D_congr_fourLinks`).** Two fields that agree on the four links
    of a plaquette have the same holonomy at it. -/
theorem plaquetteHolonomy4D_congr_fourLinks {G : Type*} [Group G] {N : Fin 4 → ℕ}
    {U₁ U₂ : Link4D N → G} (p : Plaquette4D N)
    (h1 : U₁ (p.1, p.2.1.1) = U₂ (p.1, p.2.1.1))
    (h2 : U₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = U₂ (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (h3 : U₁ (shiftSite4D p.1 p.2.1.2, p.2.1.1) = U₂ (shiftSite4D p.1 p.2.1.2, p.2.1.1))
    (h4 : U₁ (p.1, p.2.1.2) = U₂ (p.1, p.2.1.2)) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  unfold plaquetteHolonomy4D
  simp only [h1, h2, h3, h4]

/-- **`MLD1` (`stapledPathDeficit_congr_ends`).** Two fields that agree on the fine links with
    both ends in the two blocks of a coarse link have the same mean path deficit at it. -/
theorem stapledPathDeficit_congr_ends {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {U₁ U₂ : Link4D Nf → G} (ℓ : Link4D Nc)
    (hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
        fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2) →
      U₁ e = U₂ e) (v : G) :
    stapledPathDeficit R U₁ ℓ v = stapledPathDeficit R U₂ ℓ v := by
  have hsum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      charPlaq G R ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * v)) =
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq G R ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * v) :=
    Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ by
      rw [stapledPathHolonomy_congr_ends hNf ℓ hU hη σ]
  unfold stapledPathDeficit
  rw [hsum]

/-- **`MLD1` (`touchCost_congr_on_reads`).** Two fields that agree on the links read by `Λ` have
    the same cost of `Λ`. -/
theorem touchCost_congr_on_reads {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, readByRegion hNf Λ e → U₁ e = U₂ e) :
    touchCost R hNf a β Λ Vc U₁ = touchCost R hNf a β Λ Vc U₂ := by
  have hP : ∀ p ∈ plaqTouchesRegion hNf Λ,
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := fun p hp ↦
    plaquetteHolonomy4D_congr_fourLinks p
      (hU _ (Or.inl ⟨p, hp, Or.inl rfl⟩))
      (hU _ (Or.inl ⟨p, hp, Or.inr (Or.inl rfl)⟩))
      (hU _ (Or.inl ⟨p, hp, Or.inr (Or.inr (Or.inl rfl))⟩))
      (hU _ (Or.inl ⟨p, hp, Or.inr (Or.inr (Or.inr rfl))⟩))
  have hA : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledPathDeficit R U₁ ℓ (Vc ℓ) = stapledPathDeficit R U₂ ℓ (Vc ℓ) := fun ℓ hℓ ↦
    stapledPathDeficit_congr_ends R hNf ℓ
      (fun e he he' ↦ hU e (Or.inr ⟨ℓ, hℓ, he, he'⟩)) (Vc ℓ)
  have hS1 : (∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p))) =
      ∑ p ∈ plaqTouchesRegion hNf Λ,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [hP p hp]
  have hS2 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₁ ℓ (Vc ℓ)) =
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₂ ℓ (Vc ℓ) :=
    Finset.sum_congr rfl hA
  unfold touchCost
  rw [hS1, hS2]

/-- **`MLD1` (`touchCost_nonneg`).** The cost of a region is nonnegative for `a, β ≥ 0`. -/
theorem touchCost_nonneg (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 ≤ touchCost R hNf a β Λ Vc U := by
  unfold touchCost
  refine add_nonneg (mul_nonneg hβ (Finset.sum_nonneg fun p _ ↦ ?_))
    (mul_nonneg ha (Finset.sum_nonneg fun ℓ _ ↦ stapledPathDeficit_nonneg G R U ℓ (Vc ℓ)))
  have h := (abs_le.mp (abs_charPlaq_le_dim G R (plaquetteHolonomy4D U p))).2
  linarith

/-! ## Section 2 (`MLD2`). The cost near a reference, asked on the links read only -/

/-- **`MLD2` (`touchCost_le_of_linkwise_on_reads`).** The cost of `Λ` at a field whose pair
    deficit from a reference field is at most `ε` at every link READ BY `Λ`. -/
theorem touchCost_le_of_linkwise_on_reads {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, readByRegion hNf Λ e → pairDeficit R (U₂ e) (U₁ e) ≤ ε) :
    touchCost R hNf a β Λ Vc U₁ ≤
      (1 + θ) * touchCost R hNf a β Λ Vc U₂ +
        (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := by
  classical
  -- the field `U₁` on the links that are read and `U₂` on the others
  obtain ⟨Um, hUm⟩ : ∃ Um : Link4D Nf → G,
      ∀ e, Um e = if readByRegion hNf Λ e then U₁ e else U₂ e :=
    ⟨fun e ↦ if readByRegion hNf Λ e then U₁ e else U₂ e, fun _ ↦ rfl⟩
  have hmod : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (Um e) ≤ ε := fun e ↦ by
    rw [hUm e]
    by_cases he : readByRegion hNf Λ e
    · simp only [he, ↓reduceIte]
      exact hU e he
    · simp only [he, ↓reduceIte]
      rw [pairDeficit_self]
      exact hε
  have hcongr : touchCost R hNf a β Λ Vc Um = touchCost R hNf a β Λ Vc U₁ :=
    touchCost_congr_on_reads R hNf a β Λ Vc fun e he ↦ by
      rw [hUm e]
      simp only [he, ↓reduceIte]
  rw [← hcongr]
  exact touchCost_le_of_linkwise R hNf ha hβ hθ hθτ hε Λ Vc hmod

/-- The restriction of a fine field to the hole of the touch split. -/
def holeRestriction {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop)
    (W : Link4D Nf → G) : {e : Subtype S // touchHole hNf Λ S e} → G :=
  fun i ↦ W i.1.1

/-- **`MLD2` (`gluingCost_le_of_reference`).** THE COST OF THE REFERENCE FILLING: if the field
    made of the reference `W` on the hole, `y` on the rest of `S` and `U` outside `S` has pair
    deficit at most `ε` from `W` at every link read by `Λ`, the gluing cost of the filling by
    `W` is at most `(1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) ε`. -/
theorem gluingCost_le_of_reference {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U W : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G)
    (hW : ∀ e : Link4D Nf, readByRegion hNf Λ e →
      pairDeficit R (W e) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e) ≤ ε) :
    gluingCost R hNf a β Λ S Vc U (holeRestriction hNf Λ S W) y ≤
      (1 + θ) * touchCost R hNf a β Λ Vc W +
        (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := by
  unfold gluingCost
  exact touchCost_le_of_linkwise_on_reads R hNf ha hβ hθ hθτ hε Λ Vc hW

/-! ## Section 3 (`MLD3`). The link distance to a reference -/

/-- The sum over a finite set `N` of fine links of the pair deficits between a reference field
    `W` and the field made of `W` on the hole, the values `y` on the rest of `S`, and `U`
    outside `S`. -/
def linkDistance {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) (N : Finset (Link4D Nf))
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) : ℝ :=
  ∑ e ∈ N, pairDeficit R (W e) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e)

/-- **`MLD3` (`linkDistance_nonneg`).** The link distance is nonnegative. -/
theorem linkDistance_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) (N : Finset (Link4D Nf))
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    0 ≤ linkDistance R hNf Λ S U W N y := by
  unfold linkDistance
  exact Finset.sum_nonneg fun e _ ↦ pairDeficit_nonneg R _ _

/-- **`MLD3` (`continuous_linkDistance`).** The link distance is continuous in the values of the
    rest. -/
theorem continuous_linkDistance (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) (N : Finset (Link4D Nf)) :
    Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      linkDistance R hNf Λ S U W N y := by
  unfold linkDistance
  refine continuous_finsetSum _ fun e _ ↦ ?_
  unfold pairDeficit
  exact continuous_const.sub ((continuous_charPlaq G R).comp (continuous_const.mul
    ((continuous_apply e).comp ((continuous_touchPatch hNf Λ S U).comp
      (continuous_const.prodMk continuous_id)))))

/-- **`MLD3` (`gluingCost_le_of_linkDistance`).** For a finite set `N` of links that holds the
    links read by `Λ`, the gluing cost of the reference filling is at most
    `(1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) linkDistance`. -/
theorem gluingCost_le_of_linkDistance {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U W : Link4D Nf → G) (N : Finset (Link4D Nf))
    (hN : ∀ e : Link4D Nf, readByRegion hNf Λ e → e ∈ N)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    gluingCost R hNf a β Λ S Vc U (holeRestriction hNf Λ S W) y ≤
      (1 + θ) * touchCost R hNf a β Λ Vc W +
        (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) *
            linkDistance R hNf Λ S U W N y) := by
  refine gluingCost_le_of_reference R hNf ha hβ hθ hθτ
    (linkDistance_nonneg R hNf Λ S U W N y) Λ S Vc U W y fun e he ↦ ?_
  unfold linkDistance
  exact Finset.single_le_sum
    (f := fun e ↦ pairDeficit R (W e)
      (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e))
    (fun e _ ↦ pairDeficit_nonneg R _ _) (hN e he)

/-! ## Section 4 (`MLD4`). The mean form from the mean link distance -/

/-- **`MLD4` (`meanLeastGluingCost_of_meanLinkDistance`).** THE MEAN OF THE LEAST GLUING COST
    FROM THE MEAN LINK DISTANCE: from `∫ restDensity * linkDistance ≤ η ∫ restDensity` for a
    reference `W` and a finite set `N` of links that holds the links read by `Λ`, the bound
    `w₀ = (1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) linkDistance` is
    measurable, nonnegative and bounded, every value of the rest has a filling of gluing cost
    at most `w₀`, and the mean of `w₀` under the weight of the rest is at most
    `(1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) η`. -/
theorem meanLeastGluingCost_of_meanLinkDistance (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U W : Link4D Nf → G) (N : Finset (Link4D Nf))
    (hN : ∀ e : Link4D Nf, readByRegion hNf Λ e → e ∈ N) {η : ℝ}
    (hmean : ∫ y, restDensity G R hNf a β Λ S Vc U y * linkDistance R hNf Λ S U W N y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      η * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    ∃ (w₀ : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ) (Bw₀ : ℝ),
      Measurable w₀ ∧ (∀ y, 0 ≤ w₀ y) ∧ (∀ y, w₀ y ≤ Bw₀) ∧
      (∀ y, ∃ x₀ : {e : Subtype S // touchHole hNf Λ S e} → G,
        gluingCost R hNf a β Λ S Vc U x₀ y ≤ w₀ y) ∧
      ∫ y, restDensity G R hNf a β Λ S Vc U y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ((1 + θ) * touchCost R hNf a β Λ Vc W +
        (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * η)) *
        ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have hτ1 : (0 : ℝ) ≤ 1 + τ := by linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (1 + θ) * touchCost R hNf a β Λ Vc W := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
      112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ) := ⟨_, rfl⟩
  rw [← hc₁, ← hκ]
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    positivity
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    exact mul_nonneg (by linarith) (touchCost_nonneg G R hNf ha hβ Λ Vc W)
  have hdc := continuous_linkDistance G R hNf Λ S U W N
  have hρc := continuous_restDensity G R hNf a β Λ S Vc U
  have hwc : Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      c₁ + (1 + τ) * (κ * linkDistance R hNf Λ S U W N y) :=
    continuous_const.add (continuous_const.mul (continuous_const.mul hdc))
  obtain ⟨Bw, hBw⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  refine ⟨fun y ↦ c₁ + (1 + τ) * (κ * linkDistance R hNf Λ S U W N y), Bw, hwc.measurable,
    fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, ?_⟩
  · exact add_nonneg hc₁0
      (mul_nonneg hτ1 (mul_nonneg hκ0 (linkDistance_nonneg R hNf Λ S U W N y)))
  · exact (Real.le_norm_self _).trans (hBw y (Set.mem_univ y))
  · refine ⟨holeRestriction hNf Λ S W, ?_⟩
    have h := gluingCost_le_of_linkDistance R hNf ha hβ hθ hθτ Λ S Vc U W N hN y
    rw [← hc₁, ← hκ] at h
    exact h
  · -- the mean of the bound
    obtain ⟨Bρ, hBρ⟩ := isCompact_univ.exists_bound_of_continuousOn hρc.continuousOn
    have hρ_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y)
        (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
      Integrable.of_bound hρc.measurable.aestronglyMeasurable Bρ
        (Filter.Eventually.of_forall fun y ↦ hBρ y (Set.mem_univ y))
    have hρdc : Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y * linkDistance R hNf Λ S U W N y := hρc.mul hdc
    obtain ⟨Bρd, hBρd⟩ := isCompact_univ.exists_bound_of_continuousOn hρdc.continuousOn
    have hρd_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y * linkDistance R hNf Λ S U W N y)
        (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
      Integrable.of_bound hρdc.measurable.aestronglyMeasurable Bρd
        (Filter.Eventually.of_forall fun y ↦ hBρd y (Set.mem_univ y))
    have hfun : (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y *
          (c₁ + (1 + τ) * (κ * linkDistance R hNf Λ S U W N y))) =
        fun y ↦ c₁ * restDensity G R hNf a β Λ S Vc U y +
          (1 + τ) * κ * (restDensity G R hNf a β Λ S Vc U y *
            linkDistance R hNf Λ S U W N y) := by
      funext y
      ring
    have hI : ∫ y, restDensity G R hNf a β Λ S Vc U y *
          (c₁ + (1 + τ) * (κ * linkDistance R hNf Λ S U W N y))
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) =
        c₁ * ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) +
        (1 + τ) * κ * ∫ y, restDensity G R hNf a β Λ S Vc U y *
            linkDistance R hNf Λ S U W N y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
      rw [hfun, integral_add (hρ_int.const_mul c₁) (hρd_int.const_mul ((1 + τ) * κ)),
        integral_const_mul, integral_const_mul]
    refine (le_of_eq hI).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hmean (mul_nonneg hτ1 hκ0)
    have e : (c₁ + (1 + τ) * (κ * η)) * ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) =
        c₁ * ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) +
        (1 + τ) * κ * (η * ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) := by
      ring
    rw [e]
    linarith

/-- THE NAMED STATEMENT IN LINK FORM: for every `K`-connected pocket `P` that meets the seed
    there are a reference field `W`, a finite set `N` of fine links that holds the links read
    by `P`, and numbers `η ≥ 0`, `γ > 0`, such that the integral of the weight of the rest times
    the link distance to `W` over `N` is at most `η` times the integral of the weight of the
    rest, and `2 ((1 + θ) touchCost W + (1 + τ) (16 β |touch| + 112 a |active|) η + γ)` is at
    most `C₁ |P|`. -/
def PocketMeanLinkDistanceHyp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β θ τ : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (C₁ : ℝ) : Prop :=
  ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
    ∃ (W : Link4D Nf → G) (N : Finset (Link4D Nf)) (η γ : ℝ),
      (∀ e : Link4D Nf, readByRegion hNf P e → e ∈ N) ∧ 0 ≤ η ∧ 0 < γ ∧
      2 * ((1 + θ) * touchCost L.carrier.rep hNf a β P Vc W +
          (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
            112 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) + γ) ≤
        C₁ * (P.card : ℝ) ∧
      ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y *
          linkDistance L.carrier.rep hNf P S U W N y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
      η * ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G)

/-- **`MLD4` (`pocketMeanLeastGluingCostHyp_of_meanLinkDistance`).** The link form gives root
    950's mean form. -/
theorem pocketMeanLeastGluingCostHyp_of_meanLinkDistance {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {C₁ : ℝ}
    (h : PocketMeanLinkDistanceHyp L hNf a β θ τ S Vc U K Ω_seed C₁) :
    PocketMeanLeastGluingCostHyp L hNf a β S Vc U K Ω_seed C₁ := by
  unfold PocketMeanLeastGluingCostHyp
  intro P hPc hPm
  obtain ⟨W, N, η, γ, hN, hη, hγ, hC, hmean⟩ := h P hPc hPm
  obtain ⟨w₀, Bw₀, hw₀_m, hw₀_nn, hw₀_b, hfill, hint⟩ :=
    meanLeastGluingCost_of_meanLinkDistance G L.carrier.rep hNf ha hβ hθ hθτ P S Vc U W N hN
      hmean
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have htc : 0 ≤ touchCost L.carrier.rep hNf a β P Vc W :=
    touchCost_nonneg G L.carrier.rep hNf ha hβ P Vc W
  have hκ0 : (0 : ℝ) ≤ 16 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      112 * a * ((regActiveCoarseLinks Nc P).card : ℝ) := by positivity
  have hc0 : 0 ≤ (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W +
      (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
        112 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) :=
    add_nonneg (mul_nonneg (by linarith) htc)
      (mul_nonneg (by linarith) (mul_nonneg hκ0 hη))
  have hI0 : 0 ≤ ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) :=
    integral_nonneg fun y ↦ (restDensity_pos G L.carrier.rep hNf a β P S Vc U y).le
  refine ⟨w₀, Bw₀, (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W +
      (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
        112 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) + γ,
    hw₀_m, hw₀_nn, hw₀_b, by linarith, hfill, hC, ?_⟩
  refine hint.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) hI0

/-- **`MLD4` (`stepSetCondExpect_exists_connectedBadPocket_le_of_meanLinkDistance`).** PART (c)
    OF THE RUNG THEOREM FROM THE MEAN LINK DISTANCE TO A REFERENCE: from
    `PocketMeanLinkDistanceHyp` with the constant `C₁`, and `(2 K + 1)^8 (2 q₀) ≤ 1 / 2`, the
    one-rung conditional weight that some `K`-connected pocket of at least `k ≥ 1` bad cells
    meets the seed is at most `2 |seed| ((2 K + 1)^8 (2 q₀))^k`. -/
theorem stepSetCondExpect_exists_connectedBadPocket_le_of_meanLinkDistance {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {C₁ : ℝ}
    (hLD : PocketMeanLinkDistanceHyp L hNf a β θ τ S Vc U K Ω_seed C₁)
    (hq_half : (((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 *
      ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)) ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ((existsConnectedBadPocketSection
          (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
          K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      2 * (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
          Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
            min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128))) ^ k :=
  stepSetCondExpect_exists_connectedBadPocket_le_of_meanLeastGluingCost L hNf ha hβ hδf hgap
    hM hMε hθ hθτ S Vc U K Ω_seed
    (pocketMeanLeastGluingCostHyp_of_meanLinkDistance L hNf ha hβ hθ hθτ S Vc U K Ω_seed hLD)
    hq_half hk

end

end Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
