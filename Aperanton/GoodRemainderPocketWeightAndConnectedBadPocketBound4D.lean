/-
  Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
  The pocket weight at the touch split from a good set of the rest that carries a share of the
  rest's weight and on which the hole has a filling of bounded gluing cost; the counts of a
  pocket region; and the one-rung conditional weight of the connected bad pockets FROM one
  named statement on the mean of that bound on the good set.
-/
import Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
import Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D

/-!
# The pocket weight from a good remainder, and the connected bad pockets

## What it binds

The one-rung conditional mean `stepSetCondExpect` of the density `stapledBlockKer *
wilsonBoltzmann4D` of one block step over a decidable set `S` of fine links at a fixed coarse
field and outside, the library's bad cell event `cellBadStepEvent` at that coarse field, root
944's touch split (`plaqTouchesRegion`, `touchHole`, `touchPatch`, `touchFactor`, `restFactor`,
`touchCost`, `gluingCost`), root 939's Jensen step, and root 948's sum over the closed pockets.

## What the module proves

* `GRP1` (`card_fineSites_of_region_le`, `card_regActiveCoarseLinks_le`,
  `card_plaqTouchesRegion_le`, `card_linksTouchingRegion_le`, `card_touchHole_le`). THE COUNTS
  OF A REGION OF BLOCKS `Λ`: at most `16 |Λ|` fine sites, `8 |Λ|` active coarse links,
  `384 |Λ|` plaquettes that touch it, `128 |Λ|` fine links that touch it, and at most
  `128 |Λ|` links in the hole of the touch split, for every set `S`.
* `GRP2` (`pocketConstant_le_pow`). THE CONSTANT OF THE POCKET WEIGHT AS A POWER: with the
  counts above and a mean gluing cost `c̄ ≤ C₁ n`, the constant
  `C_K^n_act exp ((1 + τ) (16 β n_touch + 112 a n_act) ε + (1 + θ) c̄ - n m) (M^(2 d²))^n_hole`
  is at most `q₀ ^ n`,
  `q₀ = C_K^8 exp ((1 + τ) (16 β 384 + 112 a 8) ε + (1 + θ) C₁ - m) (M^(2 d²))^128`.
* `GRP3` (`removal_inequality_prod_goodRest`, `removal_inequality_linkSet_goodRest`). THE
  REMOVAL INEQUALITY WITH A GOOD REMAINDER: on a product of two probability spaces, for the
  density `φ(x, y) ψ(y)` and a measurable `Gd ⊆ Y` with `α ∫ ψ ≤ ∫_Gd ψ`: if `φ ≤ e^(-m)` on
  the event `E`, `κ e^(-(b + w(y))) ≤ ∫ φ(x, y) dx` for `y ∈ Gd`, and `∫_Gd ψ w ≤ c ∫_Gd ψ`,
  then `α κ ∫ 1_E φ ψ ≤ e^(-m + b + c) ∫ φ ψ`; and the same for the product Haar measure of a
  set of links split by a decidable predicate.
* `GRP4` (`restDensity`, `restFactor_touchPatch_eq_restDensity`,
  `touchFactor_holeIntegral_ge`, `touchSplit_goodRemainder_stepSetIntegral_le`,
  `touchSplit_goodRemainder_stepSetCondExpect_le`). THE POCKET WEIGHT FROM A GOOD REMAINDER:
  the integral of the pocket's factor over the hole is at least
  `(M^(2 d²))^(-|hole|) exp (-(1 + τ) (16 β |touch| + 112 a |active|) ε - (1 + θ) cost)` for
  the gluing cost of ANY ONE filling of the hole; and for a region `Λ` of blocks, cells
  `B ⊆ Λ`, a measurable event `A` on which every cell of `B` is bad, a decidable set `S` of
  fine links, a measurable set `Gd` of values of the rest and a bounded measurable `w₀` on the
  values of the rest: FROM `α ∫ restDensity ≤ ∫_Gd restDensity`, a filling of the hole of
  gluing cost at most `w₀ y` for every `y ∈ Gd`, and
  `∫_Gd restDensity * w₀ ≤ c̄ ∫_Gd restDensity`: the one-rung conditional weight of `A` is at
  most
  `α⁻¹ C_K^|active| exp ((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) c̄ - |B| m)
    (M^(2 d²))^|hole|`, `m = min (β δ_f) (a (δ_w / 2 - 128 δ_f))`.
* `GRP5` (`PocketGoodRemainderMeanGluingCostHyp`,
  `stepSetCondExpect_exists_connectedBadPocket_le_of_goodRemainder`). THE CONNECTED BAD POCKETS
  FROM THE GOOD REMAINDER: `PocketGoodRemainderMeanGluingCostHyp` says that for every
  `K`-connected pocket `P` that meets the seed there are a measurable good set `Gd` of values
  of the rest with `α ∫ restDensity ≤ ∫_Gd restDensity`, a bounded measurable `w₀` such that
  for every `y ∈ Gd` the hole of `P` has a filling of gluing cost at most `w₀ y`, and
  `c̄ ≤ C₁ |P|` with `∫_Gd restDensity * w₀ ≤ c̄ ∫_Gd restDensity`. FROM it, with `0 < α ≤ 1`
  and `(2 K + 1)^8 q₀ / α ≤ 1 / 2`: the one-rung conditional weight that some `K`-connected
  pocket of at least `k ≥ 1` bad cells meets the seed is at most
  `2 |seed| ((2 K + 1)^8 q₀ / α)^k`, at the given coarse field and configuration outside `S`.

## How it meets the other roots

It is part (c) of the rung theorem (the proof line's 16.36 to 16.43) as one theorem with ONE
hypothesis about Wilson's weight. Root 944 takes one fixed filling of the hole and the mean of
its gluing cost under the whole weight of the rest (times a factor that is `1` on the event);
here the filling may be a different one for each value `y` of the rest (no measurable choice is
asked: the hole is integrated for each `y` alone), the mean is asked on a good set `Gd` of the
rest, and `Gd` is not asked to contain the event: it is asked to carry the share `α` of the
rest's weight. The named statement holds no event and no threshold of the bad cells: it reads
the factor of the rest (`restDensity`), the gluing cost of a filling, and the two numbers `α`,
`C₁`. The constant `q₀` holds no size of the slice; with `ε` of the order `1 / β` and `M` of
the order `β^(1/2)` it is a power of `β` times `e^((1 + θ) C₁ - m)`.

## Its strength

`GRP5`'s theorem takes `PocketGoodRemainderMeanGluingCostHyp` as a hypothesis, and `GRP4`'s two
last theorems take the share `α`, the fillings and the mean of `w₀` on `Gd` as hypotheses: no
statement of the module derives them. `GRP1`, `GRP2`, `GRP3` and `touchFactor_holeIntegral_ge`
have no hypothesis beyond the ones they name.

## The domain of the theorems

`GRP1`: every doubled 4D torus `Nf = 2 Nc`, every region of blocks, every decidable set `S`.
`GRP2`: `d ≥ 1`, `a, β, ε, θ, τ ≥ 0`, `M ≥ 1`. `GRP3`: every pair of probability spaces,
bounded measurable integrands; every compact group with its Haar measure for the link form.
`GRP4`: every compact second countable Hausdorff group, every continuous unitary representation
of dimension `d ≥ 1`, `a ≥ 0`, `β ≥ 0`, `0 ≤ δ_f`, `256 δ_f ≤ δ_w`, `θ > 0`, `θ τ = 1`,
`M ≥ 1`, `4 d² < ε M²` (and `α > 0` for the conditional weight), every decidable set `S`, every
coarse field and configuration outside `S`. `GRP5`: every compact connected simple Lie group
with its matrix carrier, the same ranges, `0 < α ≤ 1`, every `K`, every seed set, `k ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D

noncomputable section

/-! ## Section 1 (`GRP1`). The counts of a region of blocks -/

private lemma shiftSite4D_injective_grp {N : Fin 4 → ℕ} (μ : Fin 4) :
    Function.Injective (fun x : Site4D N ↦ shiftSite4D x μ) := by
  intro x₁ x₂ h
  dsimp only at h
  have hsingle : ∀ x : Site4D N, shiftSite4D x μ = x + Pi.single μ 1 := fun x ↦ by
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ; simp [shiftSite4D]
    · unfold shiftSite4D
      rw [Function.update_of_ne hρ, Pi.add_apply, Pi.single_eq_of_ne hρ, add_zero]
  rw [hsingle, hsingle] at h
  exact add_right_cancel h

/-- **`GRP1` (`card_fineSites_of_region_le`).** A region of blocks holds at most `16` fine sites
    for each block. -/
theorem card_fineSites_of_region_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ).card ≤ 16 * Λ.card := by
  classical
  have hmaps : ∀ y ∈ Finset.univ.filter (fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ),
      (blockSiteEquiv hNf).symm y ∈ Λ ×ˢ (Finset.univ : Finset (Fin 4 → Bool)) := fun y hy ↦
    Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hy).2, Finset.mem_univ _⟩
  have h := Finset.card_le_card_of_injOn (fun y : Site4D Nf ↦ (blockSiteEquiv hNf).symm y)
    hmaps (fun _ _ _ _ h ↦ (blockSiteEquiv hNf).symm.injective h)
  have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  rw [Finset.card_product, Finset.card_univ, h16] at h
  omega

/-- **`GRP1` (`card_regActiveCoarseLinks_le`).** A region of blocks has at most `8` active
    coarse links for each block. -/
theorem card_regActiveCoarseLinks_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) : (regActiveCoarseLinks Nc Λ).card ≤ 8 * Λ.card := by
  classical
  have hsub : regActiveCoarseLinks Nc Λ ⊆
      (Finset.univ.filter fun ℓ : Link4D Nc ↦ ℓ.1 ∈ Λ) ∪
        (Finset.univ.filter fun ℓ : Link4D Nc ↦ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) := by
    intro ℓ hℓ
    rcases (Finset.mem_filter.mp hℓ).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩)
  have h1 : (Finset.univ.filter fun ℓ : Link4D Nc ↦ ℓ.1 ∈ Λ).card ≤ 4 * Λ.card := by
    have hmaps : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ ℓ.1 ∈ Λ),
        ℓ ∈ Λ ×ˢ (Finset.univ : Finset (Fin 4)) := fun ℓ hℓ ↦
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hℓ).2, Finset.mem_univ _⟩
    have h := Finset.card_le_card_of_injOn (fun ℓ : Link4D Nc ↦ ℓ) hmaps
      (fun _ _ _ _ h ↦ h)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    omega
  have h2 : (Finset.univ.filter fun ℓ : Link4D Nc ↦ shiftSite4D ℓ.1 ℓ.2 ∈ Λ).card ≤
      4 * Λ.card := by
    have hmaps : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ shiftSite4D ℓ.1 ℓ.2 ∈ Λ),
        ((shiftSite4D ℓ.1 ℓ.2, ℓ.2) : Site4D Nc × Fin 4) ∈
          Λ ×ˢ (Finset.univ : Finset (Fin 4)) := fun ℓ hℓ ↦
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hℓ).2, Finset.mem_univ _⟩
    have hinj : Set.InjOn (fun ℓ : Link4D Nc ↦ ((shiftSite4D ℓ.1 ℓ.2, ℓ.2) : Site4D Nc × Fin 4))
        (↑(Finset.univ.filter fun ℓ : Link4D Nc ↦ shiftSite4D ℓ.1 ℓ.2 ∈ Λ)) := by
      intro ℓ _ ℓ' _ h
      have h' : ((shiftSite4D ℓ.1 ℓ.2, ℓ.2) : Site4D Nc × Fin 4) =
          (shiftSite4D ℓ'.1 ℓ'.2, ℓ'.2) := h
      have hb : ℓ.2 = ℓ'.2 := (Prod.mk.inj h').2
      have ha : shiftSite4D ℓ.1 ℓ.2 = shiftSite4D ℓ'.1 ℓ'.2 := (Prod.mk.inj h').1
      rw [← hb] at ha
      exact Prod.ext (shiftSite4D_injective_grp ℓ.2 ha) hb
    have h := Finset.card_le_card_of_injOn
      (fun ℓ : Link4D Nc ↦ ((shiftSite4D ℓ.1 ℓ.2, ℓ.2) : Site4D Nc × Fin 4)) hmaps hinj
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    omega
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **`GRP1` (`card_plaqTouchesRegion_le`).** At most `384` plaquettes touch a region of blocks
    for each block. -/
theorem card_plaqTouchesRegion_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    (plaqTouchesRegion hNf Λ).card ≤ 384 * Λ.card := by
  classical
  -- the plaquettes with one given corner in the region
  have hcorner : ∀ cor : Plaquette4D Nf → Site4D Nf,
      (∀ p p' : Plaquette4D Nf, cor p = cor p' → p.2 = p'.2 → p = p') →
      (Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf (cor p) ∈ Λ).card ≤
        96 * Λ.card := by
    intro cor hcor
    have hmaps : ∀ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        fineBlock4D hNf (cor p) ∈ Λ),
        ((cor p, p.2) : Site4D Nf × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) ∈
          (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ) ×ˢ
            (Finset.univ : Finset {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩
    have hinj : Set.InjOn (fun p : Plaquette4D Nf ↦
        ((cor p, p.2) : Site4D Nf × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}))
        (↑(Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf (cor p) ∈ Λ)) := by
      intro p _ p' _ h
      have h' : ((cor p, p.2) : Site4D Nf × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) =
          (cor p', p'.2) := h
      exact hcor p p' (Prod.mk.inj h').1 (Prod.mk.inj h').2
    have h := Finset.card_le_card_of_injOn (fun p : Plaquette4D Nf ↦
      ((cor p, p.2) : Site4D Nf × {pq : Fin 4 × Fin 4 // pq.1 < pq.2})) hmaps hinj
    rw [Finset.card_product, Finset.card_univ, card_orientedPlanes4D] at h
    have h16 := card_fineSites_of_region_le hNf Λ
    omega
  have hc0 := hcorner (fun p ↦ p.1) (fun p p' h0 h2 ↦ Prod.ext h0 h2)
  have hc1 := hcorner (fun p ↦ shiftSite4D p.1 p.2.1.1) (fun p p' h1 h2 ↦ by
    have h1' : shiftSite4D p.1 p.2.1.1 = shiftSite4D p'.1 p'.2.1.1 := h1
    rw [← h2] at h1'
    exact Prod.ext (shiftSite4D_injective_grp p.2.1.1 h1') h2)
  have hc2 := hcorner (fun p ↦ shiftSite4D p.1 p.2.1.2) (fun p p' h1 h2 ↦ by
    have h1' : shiftSite4D p.1 p.2.1.2 = shiftSite4D p'.1 p'.2.1.2 := h1
    rw [← h2] at h1'
    exact Prod.ext (shiftSite4D_injective_grp p.2.1.2 h1') h2)
  have hc3 := hcorner (fun p ↦ shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2)
    (fun p p' h1 h2 ↦ by
      have h1' : shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2 =
          shiftSite4D (shiftSite4D p'.1 p'.2.1.1) p'.2.1.2 := h1
      rw [← h2] at h1'
      exact Prod.ext (shiftSite4D_injective_grp p.2.1.1
        (shiftSite4D_injective_grp p.2.1.2 h1')) h2)
  have hsub : plaqTouchesRegion hNf Λ ⊆
      ((Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ) ∪
        (Finset.univ.filter fun p : Plaquette4D Nf ↦
          fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ)) ∪
      ((Finset.univ.filter fun p : Plaquette4D Nf ↦
          fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ) ∪
        (Finset.univ.filter fun p : Plaquette4D Nf ↦
          fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ)) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ) ∪
      (Finset.univ.filter fun p : Plaquette4D Nf ↦
        fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ))
    ((Finset.univ.filter fun p : Plaquette4D Nf ↦
        fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ) ∪
      (Finset.univ.filter fun p : Plaquette4D Nf ↦
        fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ))
  have h3 := Finset.card_union_le
    (Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ Λ)
    (Finset.univ.filter fun p : Plaquette4D Nf ↦
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ)
  have h4 := Finset.card_union_le
    (Finset.univ.filter fun p : Plaquette4D Nf ↦
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ)
    (Finset.univ.filter fun p : Plaquette4D Nf ↦
      fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ)
  omega

/-- **`GRP1` (`card_linksTouchingRegion_le`).** At most `128` fine links touch a region of
    blocks for each block. -/
theorem card_linksTouchingRegion_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    (Finset.univ.filter fun e : Link4D Nf ↦ linkTouchesRegion hNf Λ e).card ≤
      128 * Λ.card := by
  classical
  have h16 := card_fineSites_of_region_le hNf Λ
  have hsub : (Finset.univ.filter fun e : Link4D Nf ↦ linkTouchesRegion hNf Λ e) ⊆
      (Finset.univ.filter fun e : Link4D Nf ↦ fineBlock4D hNf e.1 ∈ Λ) ∪
        (Finset.univ.filter fun e : Link4D Nf ↦
          fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
  have h1 : (Finset.univ.filter fun e : Link4D Nf ↦ fineBlock4D hNf e.1 ∈ Λ).card ≤
      64 * Λ.card := by
    have hmaps : ∀ e ∈ Finset.univ.filter (fun e : Link4D Nf ↦ fineBlock4D hNf e.1 ∈ Λ),
        e ∈ (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ) ×ˢ
          (Finset.univ : Finset (Fin 4)) := fun e he ↦
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _⟩
    have h := Finset.card_le_card_of_injOn (fun e : Link4D Nf ↦ e) hmaps
      (fun _ _ _ _ h ↦ h)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    omega
  have h2 : (Finset.univ.filter fun e : Link4D Nf ↦
      fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ).card ≤ 64 * Λ.card := by
    have hmaps : ∀ e ∈ Finset.univ.filter (fun e : Link4D Nf ↦
        fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ),
        ((shiftSite4D e.1 e.2, e.2) : Site4D Nf × Fin 4) ∈
          (Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ) ×ˢ
            (Finset.univ : Finset (Fin 4)) := fun e he ↦
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _⟩
    have hinj : Set.InjOn (fun e : Link4D Nf ↦ ((shiftSite4D e.1 e.2, e.2) : Site4D Nf × Fin 4))
        (↑(Finset.univ.filter fun e : Link4D Nf ↦
          fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ)) := by
      intro e _ e' _ h
      have h' : ((shiftSite4D e.1 e.2, e.2) : Site4D Nf × Fin 4) =
          (shiftSite4D e'.1 e'.2, e'.2) := h
      have hb : e.2 = e'.2 := (Prod.mk.inj h').2
      have ha : shiftSite4D e.1 e.2 = shiftSite4D e'.1 e'.2 := (Prod.mk.inj h').1
      rw [← hb] at ha
      exact Prod.ext (shiftSite4D_injective_grp e.2 ha) hb
    have h := Finset.card_le_card_of_injOn
      (fun e : Link4D Nf ↦ ((shiftSite4D e.1 e.2, e.2) : Site4D Nf × Fin 4)) hmaps hinj
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    omega
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **`GRP1` (`card_touchHole_le`).** The hole of the touch split of a region of blocks has at
    most `128` links for each block, for every set `S` of fine links. -/
theorem card_touchHole_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] :
    Fintype.card {e : Subtype S // touchHole hNf Λ S e} ≤ 128 * Λ.card := by
  classical
  have h := Fintype.card_le_of_injective
    (fun e : {e : Subtype S // touchHole hNf Λ S e} ↦
      (⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩ :
        {e : Link4D Nf // e ∈ Finset.univ.filter fun e : Link4D Nf ↦
          linkTouchesRegion hNf Λ e}))
    (fun e e' h ↦ by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h'))
  rw [Fintype.card_coe] at h
  exact h.trans (card_linksTouchingRegion_le hNf Λ)

/-! ## Section 2 (`GRP2`). The constant of the pocket weight as a power -/

/-- **`GRP2` (`pocketConstant_le_pow`).** THE CONSTANT OF THE POCKET WEIGHT AS A POWER OF THE
    NUMBER OF CELLS: with at most `8 n` active coarse links, `384 n` plaquettes and `128 n`
    links of the hole, and a mean gluing cost at most `C₁ n`, the constant is at most
    `q₀ ^ n`. -/
theorem pocketConstant_le_pow {d : ℕ} (hd : 1 ≤ d) {a β ε θ τ cbar C₁ mgain : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) {M : ℕ} (hM : 0 < M)
    {n nact ntouch nhole : ℕ} (hact : nact ≤ 8 * n) (htouch : ntouch ≤ 384 * n)
    (hhole : nhole ≤ 128 * n) (hcbar : cbar ≤ C₁ * (n : ℝ)) :
    (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ nact *
        Real.exp ((1 + τ) * ((16 * β * (ntouch : ℝ) + 112 * a * (nact : ℝ)) * ε) +
          (1 + θ) * cbar - (n : ℝ) * mgain) *
        ((M : ℝ) ^ (d * (d * 2))) ^ nhole ≤
      ((Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ - mgain) *
        ((M : ℝ) ^ (d * (d * 2))) ^ 128) ^ n := by
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  obtain ⟨MD, hMD⟩ : ∃ MD : ℝ, MD = (M : ℝ) ^ (d * (d * 2)) := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ =
      (1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ - mgain := ⟨_, rfl⟩
  rw [← hCK, ← hMD, ← hE₀]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 3 * (1 + a) := by
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    nlinarith
  have hCK1 : 1 ≤ CK := by
    rw [hCK]
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hp : (1 : ℝ) ≤ (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := one_le_pow₀ hbase
    nlinarith
  have hMD1 : 1 ≤ MD := by
    rw [hMD]
    exact one_le_pow₀ (by exact_mod_cast hM)
  have h1 : CK ^ nact ≤ (CK ^ 8) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hCK1 hact
  have h3 : MD ^ nhole ≤ (MD ^ 128) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hMD1 hhole
  have hT : (ntouch : ℝ) ≤ 384 * (n : ℝ) := by exact_mod_cast htouch
  have hA : (nact : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast hact
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum : (16 * β * (ntouch : ℝ) + 112 * a * (nact : ℝ)) * ε ≤
      (16 * β * (384 * (n : ℝ)) + 112 * a * (8 * (n : ℝ))) * ε :=
    mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hT (by positivity))
      (mul_le_mul_of_nonneg_left hA (by positivity))) hε
  have hexpo : (1 + τ) * ((16 * β * (ntouch : ℝ) + 112 * a * (nact : ℝ)) * ε) +
      (1 + θ) * cbar - (n : ℝ) * mgain ≤ (n : ℝ) * E₀ := by
    have hs1 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 1 + τ)
    have hs2 := mul_le_mul_of_nonneg_left hcbar (by linarith : (0 : ℝ) ≤ 1 + θ)
    have heq : (n : ℝ) * E₀ = (1 + τ) * ((16 * β * (384 * (n : ℝ)) +
        112 * a * (8 * (n : ℝ))) * ε) + (1 + θ) * (C₁ * (n : ℝ)) - (n : ℝ) * mgain := by
      rw [hE₀]
      ring
    rw [heq]
    linarith
  have h2 : Real.exp ((1 + τ) * ((16 * β * (ntouch : ℝ) + 112 * a * (nact : ℝ)) * ε) +
      (1 + θ) * cbar - (n : ℝ) * mgain) ≤ Real.exp E₀ ^ n := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hexpo
  have hCK0 : 0 ≤ CK := le_trans zero_le_one hCK1
  have hMD0 : 0 ≤ MD := le_trans zero_le_one hMD1
  calc CK ^ nact * Real.exp ((1 + τ) * ((16 * β * (ntouch : ℝ) + 112 * a * (nact : ℝ)) * ε) +
          (1 + θ) * cbar - (n : ℝ) * mgain) * MD ^ nhole
      ≤ (CK ^ 8) ^ n * Real.exp E₀ ^ n * (MD ^ 128) ^ n :=
        mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (pow_nonneg hCK0 8) n))
          h3 (pow_nonneg hMD0 nhole)
          (mul_nonneg (pow_nonneg (pow_nonneg hCK0 8) n) (pow_nonneg (Real.exp_pos _).le n))
    _ = (CK ^ 8 * Real.exp E₀ * MD ^ 128) ^ n := by rw [mul_pow, mul_pow]

/-! ## Section 3 (`GRP3`). The removal inequality with a good remainder -/

/-- **`GRP3` (`removal_inequality_prod_goodRest`).** THE REMOVAL INEQUALITY WITH A GOOD
    REMAINDER. On a product of two probability spaces, for the density `φ(x, y) ψ(y)`: if
    `φ ≤ e^(-m)` on the event `E`, the good set `Gd` carries the share `α` of the weight `ψ`,
    the integral of `φ(·, y)` over the first factor is at least `κ e^(-(b + w(y)))` for `y` in
    `Gd`, and the mean of `w` under `ψ` on `Gd` is at most `c`, then
    `α κ ∫ 1_E φ ψ ≤ e^(-m + b + c) ∫ φ ψ`. -/
theorem removal_inequality_prod_goodRest {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X × Y → ℝ} {ψ w : Y → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ y, |w y| ≤ Bw)
    {E : Set (X × Y)} (hE : MeasurableSet E) {m : ℝ} (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {Gd : Set Y} (hGd : MeasurableSet Gd) {α : ℝ} (hα_nn : 0 ≤ α)
    (hα_mass : α * ∫ y, ψ y ∂ν ≤ ∫ y, Gd.indicator ψ y ∂ν)
    {κ b : ℝ} (hκ : 0 ≤ κ)
    (hfill : ∀ y ∈ Gd, κ * Real.exp (-(b + w y)) ≤ ∫ x, φ ((x, y) : X × Y) ∂μ)
    {c : ℝ} (hcost : ∫ y, Gd.indicator ψ y * w y ∂ν ≤ c * ∫ y, Gd.indicator ψ y ∂ν) :
    α * κ * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) ≤
      Real.exp (-m + b + c) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) := by
  have hψ_le : ∀ y, |ψ y| ≤ |Bψ| := fun y ↦ by
    rw [abs_of_nonneg (hψ_nn y)]; exact (hψ_b y).trans (le_abs_self _)
  have hφ_le : ∀ z, |φ z| ≤ |Bφ| := fun z ↦ by
    rw [abs_of_nonneg (hφ_nn z)]; exact (hφ_b z).trans (le_abs_self _)
  have hw_le : ∀ y, |w y| ≤ |Bw| := fun y ↦ (hw_b y).trans (le_abs_self _)
  have hψZ_int : Integrable ψ ν :=
    Integrable.of_bound hψ_m.aestronglyMeasurable |Bψ|
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hψ_le y)
  have hψ2_int : Integrable (fun z : X × Y ↦ ψ z.2) (μ.prod ν) :=
    Integrable.of_bound (hψ_m.comp measurable_snd).aestronglyMeasurable |Bψ|
      (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hψ_le z.2)
  have hF_m : Measurable (fun z : X × Y ↦ φ z * ψ z.2) := hφ_m.mul (hψ_m.comp measurable_snd)
  have hF_int : Integrable (fun z : X × Y ↦ φ z * ψ z.2) (μ.prod ν) :=
    Integrable.of_bound hF_m.aestronglyMeasurable (|Bφ| * |Bψ|)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hφ_le z) (hψ_le z.2) (abs_nonneg _) (abs_nonneg _))
  -- the weight of the rest on the good set
  have hψG_m : Measurable (Gd.indicator ψ) := hψ_m.indicator hGd
  have hψG_nn : ∀ y, 0 ≤ Gd.indicator ψ y := fun y ↦
    Set.indicator_nonneg (fun y' _ ↦ hψ_nn y') y
  have hψG_le : ∀ y, |Gd.indicator ψ y| ≤ |Bψ| := fun y ↦ by
    by_cases hy : y ∈ Gd
    · rw [Set.indicator_of_mem hy]; exact hψ_le y
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact abs_nonneg _
  have hψG_int : Integrable (Gd.indicator ψ) ν := hψZ_int.indicator hGd
  -- the event: its weight is at most the gain times the integral of the rest
  have hA : ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) ≤
      Real.exp (-m) * ∫ y, ψ y ∂ν := by
    have hle : ∀ z : X × Y,
        E.indicator (fun z ↦ φ z * ψ z.2) z ≤ Real.exp (-m) * ψ z.2 := by
      intro z
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        exact mul_le_mul_of_nonneg_right (hgain z hz) (hψ_nn z.2)
      · rw [Set.indicator_of_notMem hz]
        exact mul_nonneg (Real.exp_pos _).le (hψ_nn z.2)
    have hmono := integral_mono (hF_int.indicator hE) (hψ2_int.const_mul (Real.exp (-m))) hle
    have hval : ∫ z : X × Y, Real.exp (-m) * ψ z.2 ∂(μ.prod ν) =
        Real.exp (-m) * ∫ y, ψ y ∂ν := by
      rw [integral_const_mul, MeasureTheory.integral_prod _ hψ2_int]
      simp only [integral_const, probReal_univ, one_smul]
    rw [hval] at hmono
    exact hmono
  -- the whole integral: at least the integral over the hole on the good set
  have hB : κ * (Real.exp (-(b + c)) * ∫ y, Gd.indicator ψ y ∂ν) ≤
      ∫ z, φ z * ψ z.2 ∂(μ.prod ν) := by
    rw [MeasureTheory.integral_prod_symm _ hF_int]
    have hρw : Integrable (fun y ↦ Gd.indicator ψ y * w y) ν :=
      Integrable.of_bound (hψG_m.mul hw_m).aestronglyMeasurable (|Bψ| * |Bw|)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hψG_le y) (hw_le y) (abs_nonneg _) (abs_nonneg _))
    have hρe : Integrable (fun y ↦ Gd.indicator ψ y * Real.exp (-(w y))) ν :=
      Integrable.of_bound
        (hψG_m.mul (Real.measurable_exp.comp hw_m.neg)).aestronglyMeasurable
        (|Bψ| * Real.exp |Bw|)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul (hψG_le y) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (abs_nonneg _)
          exact (neg_le_abs _).trans (hw_le y))
    have hJ := exp_neg_mul_integral_le_integral_mul_exp_neg ν hψG_nn hψG_int hρw hρe hcost
    have hpt : ∀ y, κ * Real.exp (-b) * (Gd.indicator ψ y * Real.exp (-(w y))) ≤
        ∫ x, φ ((x, y) : X × Y) * ψ y ∂μ := by
      intro y
      have hsplit : ∫ x, φ ((x, y) : X × Y) * ψ y ∂μ =
          ψ y * ∫ x, φ ((x, y) : X × Y) ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
      have hint_nn : 0 ≤ ∫ x, φ ((x, y) : X × Y) ∂μ := integral_nonneg fun x ↦ hφ_nn _
      rw [hsplit]
      by_cases hy : y ∈ Gd
      · rw [Set.indicator_of_mem hy]
        have h1 := mul_le_mul_of_nonneg_left (hfill y hy) (hψ_nn y)
        have he : κ * Real.exp (-b) * (ψ y * Real.exp (-(w y))) =
            ψ y * (κ * Real.exp (-(b + w y))) := by
          rw [neg_add, Real.exp_add]; ring
        rw [he]
        exact h1
      · rw [Set.indicator_of_notMem hy, zero_mul, mul_zero]
        exact mul_nonneg (hψ_nn y) hint_nn
    have hmono := integral_mono (hρe.const_mul (κ * Real.exp (-b)))
      hF_int.integral_prod_right hpt
    rw [integral_const_mul] at hmono
    calc κ * (Real.exp (-(b + c)) * ∫ y, Gd.indicator ψ y ∂ν)
        = κ * Real.exp (-b) * (Real.exp (-c) * ∫ y, Gd.indicator ψ y ∂ν) := by
          rw [neg_add, Real.exp_add]; ring
      _ ≤ κ * Real.exp (-b) * ∫ y, Gd.indicator ψ y * Real.exp (-(w y)) ∂ν :=
          mul_le_mul_of_nonneg_left hJ (mul_nonneg hκ (Real.exp_pos _).le)
      _ ≤ ∫ y, ∫ x, φ ((x, y) : X × Y) * ψ y ∂μ ∂ν := hmono
  have h1 : Real.exp (-m + b + c) * Real.exp (-(b + c)) = Real.exp (-m) := by
    rw [← Real.exp_add]; congr 1; ring
  calc α * κ * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν)
      ≤ α * κ * (Real.exp (-m) * ∫ y, ψ y ∂ν) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg hα_nn hκ)
    _ = κ * (Real.exp (-m) * (α * ∫ y, ψ y ∂ν)) := by ring
    _ ≤ κ * (Real.exp (-m) * ∫ y, Gd.indicator ψ y ∂ν) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hα_mass (Real.exp_pos _).le) hκ
    _ = Real.exp (-m + b + c) *
          (κ * (Real.exp (-(b + c)) * ∫ y, Gd.indicator ψ y ∂ν)) := by
        rw [← h1]; ring
    _ ≤ Real.exp (-m + b + c) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le

/-- **`GRP3` (`removal_inequality_linkSet_goodRest`).** The removal inequality with a good
    remainder for the product Haar measure of a decidable set `S` of links of a 4D lattice
    split by a decidable predicate `P` (the hole is the links of `S` that satisfy `P`), with
    the two integrands given as functions of the values on the whole set. -/
theorem removal_inequality_linkSet_goodRest (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (S : Link4D Nf → Prop) [DecidablePred S]
    (P : Subtype S → Prop) [DecidablePred P]
    {φ : ({e // P e} → G) × ({e // ¬ P e} → G) → ℝ} {ψ w : ({e // ¬ P e} → G) → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ y, |w y| ≤ Bw)
    {E : Set (({e // P e} → G) × ({e // ¬ P e} → G))} (hE : MeasurableSet E) {m : ℝ}
    (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {Gd : Set ({e // ¬ P e} → G)} (hGd : MeasurableSet Gd)
    {α : ℝ} (hα_nn : 0 ≤ α)
    (hα_mass : α * ∫ y, ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)) ≤
      ∫ y, Gd.indicator ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)))
    {κ b : ℝ} (hκ : 0 ≤ κ)
    (hfill : ∀ y ∈ Gd, κ * Real.exp (-(b + w y)) ≤
      ∫ x, φ ((x, y) : ({e // P e} → G) × ({e // ¬ P e} → G))
        ∂(Measure.pi (fun _ : {e // P e} ↦ probHaar G)))
    {c : ℝ}
    (hcost : ∫ y, Gd.indicator ψ y * w y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)) ≤
      c * ∫ y, Gd.indicator ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)))
    {F₁ F₂ : (Subtype S → G) → ℝ}
    (hF₁ : ∀ u, F₁ u = E.indicator (fun z ↦ φ z * ψ z.2)
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u))
    (hF₂ : ∀ u, F₂ u = φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u) *
      ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).2) :
    α * κ * ∫ u, F₁ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) ≤
      Real.exp (-m + b + c) *
        ∫ u, F₂ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P)
      (Measure.pi (fun _ : Subtype S ↦ probHaar G))
      ((Measure.pi (fun _ : {e // P e} ↦ probHaar G)).prod
        (Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Subtype S ↦ probHaar G) P
  have e1 : ∫ u, F₁ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) =
      ∫ u, E.indicator (fun z ↦ φ z * ψ z.2)
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u)
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) :=
    integral_congr_ae (Filter.Eventually.of_forall hF₁)
  have e2 : ∫ u, F₂ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) =
      ∫ u, φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u) *
        ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).2
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) :=
    integral_congr_ae (Filter.Eventually.of_forall hF₂)
  rw [e1, e2, hmp.integral_comp' (fun z ↦ E.indicator (fun z ↦ φ z * ψ z.2) z),
    hmp.integral_comp' (fun z ↦ φ z * ψ z.2)]
  exact removal_inequality_prod_goodRest _ _ hφ_m hψ_m hw_m hφ_nn hψ_nn hφ_b hψ_b hw_b
    hE hgain hGd hα_nn hα_mass hκ hfill hcost

/-! ## Section 4 (`GRP4`). The pocket weight from a good remainder -/

/-- The factor of the rest at the values `y` of the rest of `S` (the hole is filled with the
    identity; the factor does not read the hole). -/
def restDensity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) : ℝ :=
  restFactor G R hNf a β Λ Vc
    (touchPatch hNf Λ S U
      ((fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ (1 : G)), y))

/-- **`GRP4` (`restFactor_touchPatch_eq_restDensity`).** The factor of the rest at a patched
    field does not read the filling of the hole: it is `restDensity` at the values of the
    rest. -/
theorem restFactor_touchPatch_eq_restDensity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (x : {e : Subtype S // touchHole hNf Λ S e} → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y)) =
      restDensity G R hNf a β Λ S Vc U y := by
  unfold restDensity
  exact restFactor_congr_off_touch G R hNf a β Λ Vc fun e he ↦
    touchPatch_congr_off_touch hNf Λ S U x
      (fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ (1 : G)) y he

/-- **`GRP4` (`touchFactor_holeIntegral_ge`).** THE INTEGRAL OVER THE HOLE AT ONE FILLING. For
    the values `y` of the rest and ANY filling `x₀` of the hole, the integral of the factor of
    the region over the hole is at least the Haar mass of the `ε`-ball of `x₀` (at least
    `(M^(2 d²))^(-|hole|)`) times
    `exp (-((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) gluingCost x₀ y))`. -/
theorem touchFactor_holeIntegral_ge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ : Finset (Site4D Nc))
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (x₀ : {e : Subtype S // touchHole hNf Λ S e} → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    (((M : ℝ) ^ (d * (d * 2)))⁻¹) ^ Fintype.card {e : Subtype S // touchHole hNf Λ S e} *
        Real.exp (-((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
            112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
          (1 + θ) * gluingCost R hNf a β Λ S Vc U x₀ y)) ≤
      ∫ x, touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y))
        ∂(Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G) := by
  have hε : 0 ≤ ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := (not_le.mp hneg).le
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ =
      (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
        112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := ⟨_, rfl⟩
  rw [← hb₀]
  -- the integrand is continuous on a compact space
  have hφc : Continuous fun x : {e : Subtype S // touchHole hNf Λ S e} → G ↦
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y)) :=
    (continuous_touchFactor G R hNf a β Λ Vc).comp
      ((continuous_touchPatch hNf Λ S U).comp (continuous_id.prodMk continuous_const))
  obtain ⟨Bφ, hBφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
  have hφ_int : Integrable (fun x : {e : Subtype S // touchHole hNf Λ S e} → G ↦
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y)))
      (Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G) :=
    Integrable.of_bound hφc.measurable.aestronglyMeasurable Bφ
      (Filter.Eventually.of_forall fun x ↦ hBφ x (Set.mem_univ x))
  -- the ball of the filling
  have hN_m : MeasurableSet {x : {e : Subtype S // touchHole hNf Λ S e} → G |
      ∀ i, (d : ℝ) - charPlaq G R ((x₀ i)⁻¹ * x i) < ε} := by
    have hiInter : {x : {e : Subtype S // touchHole hNf Λ S e} → G |
        ∀ i, (d : ℝ) - charPlaq G R ((x₀ i)⁻¹ * x i) < ε} =
        ⋂ i, {x : {e : Subtype S // touchHole hNf Λ S e} → G |
          (d : ℝ) - charPlaq G R ((x₀ i)⁻¹ * x i) < ε} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hiInter]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_const.sub ((continuous_charPlaq G R).comp
        (continuous_const.mul (continuous_apply i))).measurable) measurable_const
  -- on the ball the factor of the region is at least the exponential of the cost
  have hfill : ∀ x ∈ {x : {e : Subtype S // touchHole hNf Λ S e} → G |
      ∀ i, (d : ℝ) - charPlaq G R ((x₀ i)⁻¹ * x i) < ε},
      Real.exp (-(b₀ + (1 + θ) * gluingCost R hNf a β Λ S Vc U x₀ y)) ≤
        touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y)) := fun x hx ↦ by
    have hlink : ∀ e : Link4D Nf, pairDeficit R (touchPatch hNf Λ S U (x₀, y) e)
        (touchPatch hNf Λ S U (x, y) e) ≤ ε := fun e ↦ by
      by_cases ht : linkTouchesRegion hNf Λ e
      · by_cases hS : S e
        · have h1 : touchPatch hNf Λ S U (x₀, y) e = x₀ ⟨⟨e, hS⟩, ht⟩ := by
            unfold touchPatch
            rw [patchLinks_of_pos S _ U hS,
              glueSplit_of_pos (touchHole hNf Λ S) (x₀, y) (i := ⟨e, hS⟩) ht]
          have h2 : touchPatch hNf Λ S U (x, y) e = x ⟨⟨e, hS⟩, ht⟩ := by
            unfold touchPatch
            rw [patchLinks_of_pos S _ U hS,
              glueSplit_of_pos (touchHole hNf Λ S) (x, y) (i := ⟨e, hS⟩) ht]
          rw [h1, h2]
          exact (hx ⟨⟨e, hS⟩, ht⟩).le
        · have h1 : touchPatch hNf Λ S U (x₀, y) e = U e := by
            unfold touchPatch
            rw [patchLinks_of_neg S _ U hS]
          have h2 : touchPatch hNf Λ S U (x, y) e = U e := by
            unfold touchPatch
            rw [patchLinks_of_neg S _ U hS]
          rw [h1, h2, pairDeficit_self]
          exact hε
      · rw [touchPatch_congr_off_touch hNf Λ S U x₀ x y ht, pairDeficit_self]
        exact hε
    have hcostle := touchCost_le_of_linkwise R hNf ha hβ hθ hθτ hε Λ Vc hlink
    rw [← hb₀] at hcostle
    refine le_trans (Real.exp_le_exp.mpr ?_)
      (exp_neg_touchCost_le_touchFactor G R hNf ha β Λ Vc (touchPatch hNf Λ S U (x, y)))
    unfold gluingCost
    linarith
  have hpt : ∀ x : {e : Subtype S // touchHole hNf Λ S e} → G,
      ({x : {e : Subtype S // touchHole hNf Λ S e} → G |
        ∀ i, (d : ℝ) - charPlaq G R ((x₀ i)⁻¹ * x i) < ε}).indicator
        (fun _ ↦ Real.exp (-(b₀ + (1 + θ) * gluingCost R hNf a β Λ S Vc U x₀ y))) x ≤
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y)) := fun x ↦ by
    by_cases hx : x ∈ {x : {e : Subtype S // touchHole hNf Λ S e} → G |
        ∀ i, (d : ℝ) - charPlaq G R ((x₀ i)⁻¹ * x i) < ε}
    · rw [Set.indicator_of_mem hx]
      exact hfill x hx
    · rw [Set.indicator_of_notMem hx]
      exact (touchFactor_pos G R hNf a β Λ Vc _).le
  have hmono := integral_mono ((integrable_const _).indicator hN_m) hφ_int hpt
  rw [integral_indicator_const _ hN_m, smul_eq_mul] at hmono
  have hmass := pi_ball_mass_ge G R hM hMε x₀
  exact le_trans (mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le) hmono

set_option maxHeartbeats 800000 in
-- The proof threads the measurability, the bounds and the two integrands of the link form.
/-- **`GRP4` (`touchSplit_goodRemainder_stepSetIntegral_le`).** THE POCKET WEIGHT FROM A GOOD
    REMAINDER, IN INTEGRAL FORM. For a region `Λ` of blocks, cells `B ⊆ Λ`, a measurable event
    `A` on which every cell of `B` is bad, a set `S` of fine links, a measurable set `Gd` of
    values of the rest and a bounded measurable `w₀`: from `α ∫ restDensity ≤ ∫_Gd restDensity`,
    a filling of the hole of gluing cost at most `w₀ y` for every `y ∈ Gd`, and
    `∫_Gd restDensity * w₀ ≤ c̄ ∫_Gd restDensity`,
    `α (M^(2 d²))^(-|hole|) ∫ ρ 1_A ≤
      C_K^|active| exp ((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) c̄ - |B| m) ∫ ρ`. -/
theorem touchSplit_goodRemainder_stepSetIntegral_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    {Gd : Set ({e : Subtype S // ¬ touchHole hNf Λ S e} → G)} (hGd : MeasurableSet Gd)
    {α : ℝ} (hα : 0 ≤ α)
    (hα_mass : α * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G))
    {w₀ : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ} (hw₀_m : Measurable w₀)
    {Bw₀ : ℝ} (hw₀_b : ∀ y, |w₀ y| ≤ Bw₀)
    (hfillEx : ∀ y ∈ Gd, ∃ x₀ : {e : Subtype S // touchHole hNf Λ S e} → G,
      gluingCost R hNf a β Λ S Vc U x₀ y ≤ w₀ y)
    {cbar : ℝ}
    (hcost :
      ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    α * (((M : ℝ) ^ (d * (d * 2)))⁻¹) ^
          Fintype.card {e : Subtype S // touchHole hNf Λ S e} *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
          (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
          (fun _ ↦ (1 : ℝ)) Vc U := by
  -- the constants
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  have hCKpos : 0 < CK := by
    rw [hCK]
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
    have h1a : (0 : ℝ) < 1 + a := by linarith
    exact mul_pos (Real.exp_pos 1)
      (pow_pos (mul_pos (mul_pos (by norm_num) (pow_pos hd0 3)) h1a) _)
  obtain ⟨mg, hmg⟩ : ∃ mg : ℝ, mg =
      (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m =
      mg - Real.log (CK ^ (regActiveCoarseLinks Nc Λ).card) := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ =
      (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
        112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (((M : ℝ) ^ (d * (d * 2)))⁻¹) ^
      Fintype.card {e : Subtype S // touchHole hNf Λ S e} := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by
    rw [hκdef]
    exact pow_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg M) _)) _
  have hθ1 : (0 : ℝ) ≤ 1 + θ := by linarith
  have hexpm : Real.exp (-m) = CK ^ (regActiveCoarseLinks Nc Λ).card * Real.exp (-mg) := by
    rw [hm, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (pow_pos hCKpos _)]
  obtain ⟨Kβ, hKβ⟩ : ∃ Kβ : ℝ, Kβ =
      Real.exp (β * ((d : ℝ) * ((plaqTouchesRegion hNf Λ).card : ℝ))) := ⟨_, rfl⟩
  have hKβpos : 0 < Kβ := by
    rw [hKβ]
    exact Real.exp_pos _
  have hcancel : ∀ x : ℝ, Kβ⁻¹ * (Kβ * x * 1) = x := fun x ↦ by
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hKβpos.ne', one_mul]
  -- continuity, measurability, bounds
  have hφc : Continuous fun z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) ↦
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z) :=
    (continuous_touchFactor G R hNf a β Λ Vc).comp (continuous_touchPatch hNf Λ S U)
  have hrfc : Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restDensity G R hNf a β Λ S Vc U y := by
    unfold restDensity
    exact (continuous_restFactor G R hNf a β Λ Vc).comp
      ((continuous_touchPatch hNf Λ S U).comp (continuous_const.prodMk continuous_id))
  have hw_m : Measurable fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      (1 + θ) * w₀ y := measurable_const.mul hw₀_m
  obtain ⟨Bφ, hBφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨Bψ, hBψ⟩ := isCompact_univ.exists_bound_of_continuousOn hrfc.continuousOn
  have hψ_nn : ∀ y, 0 ≤ restDensity G R hNf a β Λ S Vc U y := fun y ↦ by
    unfold restDensity
    exact (restFactor_pos G R hNf a β Λ Vc _).le
  have hψ_b : ∀ y, restDensity G R hNf a β Λ S Vc U y ≤ Bψ := fun y ↦
    (Real.le_norm_self _).trans (hBψ y (Set.mem_univ y))
  have hw_b : ∀ y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G,
      |(1 + θ) * w₀ y| ≤ (1 + θ) * Bw₀ := fun y ↦ by
    rw [abs_mul, abs_of_nonneg hθ1]
    exact mul_le_mul_of_nonneg_left (hw₀_b y) hθ1
  -- the event
  have hE_m : MeasurableSet {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) | touchPatch hNf Λ S U z ∈ A} :=
    (continuous_touchPatch hNf Λ S U).measurable hA
  -- the gain on the event
  have hgain : ∀ z ∈ {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) | touchPatch hNf Λ S U z ∈ A},
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z) ≤ Real.exp (-m) := fun z hz ↦ by
    rw [hexpm, hCK, hmg]
    exact touchFactor_le_of_badCells G R hd hNf ha hβ Λ B hB hδf hgap Vc _ (hAbad _ hz)
  -- the integral over the hole at a filling of cost at most `w₀ y`
  have hfill : ∀ y ∈ Gd, κ * Real.exp (-(b₀ + (1 + θ) * w₀ y)) ≤
      ∫ x, touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y))
        ∂(Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G) :=
    fun y hy ↦ by
      obtain ⟨x₀, hx₀⟩ := hfillEx y hy
      have h := touchFactor_holeIntegral_ge G R hNf ha hβ Λ hM hMε hθ hθτ S Vc U x₀ y
      rw [← hb₀, ← hκdef] at h
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hκ) h
      have h1 := mul_le_mul_of_nonneg_left hx₀ hθ1
      linarith
  -- the mean cost
  have hcostN :
      ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y * ((1 + θ) * w₀ y)
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      (1 + θ) * cbar * ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
    have hfun : (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        Gd.indicator (restDensity G R hNf a β Λ S Vc U) y * ((1 + θ) * w₀ y)) =
        fun y ↦ (1 + θ) * (Gd.indicator (restDensity G R hNf a β Λ S Vc U) y * w₀ y) := by
      funext y
      ring
    rw [hfun, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcost hθ1
  -- the patched field at the split of a function on `S`
  have hW : ∀ u : Subtype S → G, touchPatch hNf Λ S U
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) (touchHole hNf Λ S) u) =
      patchLinks S u U := fun u ↦ by
    unfold touchPatch
    rw [glueSplit_piEquivPiSubtypeProd]
  have hψu : ∀ u : Subtype S → G, restDensity G R hNf a β Λ S Vc U
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
        (touchHole hNf Λ S) u).2 =
      restFactor G R hNf a β Λ Vc (patchLinks S u U) := fun u ↦ by
    rw [← hW u]
    exact (restFactor_touchPatch_eq_restDensity G R hNf a β Λ S Vc U
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
        (touchHole hNf Λ S) u).1
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
        (touchHole hNf Λ S) u).2).symm
  have hρ : ∀ u : Subtype S → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) =
        Kβ * (touchFactor G R hNf a β Λ Vc (patchLinks S u U) *
          restFactor G R hNf a β Λ Vc (patchLinks S u U)) := fun u ↦ by
    rw [hKβ]
    exact blockStepDensity_eq_touch_mul_rest G R hNf a β Λ Vc (patchLinks S u U)
  -- the two integrands
  have hF₁ : ∀ u : Subtype S → G,
      Kβ⁻¹ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
          A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)) =
      ({z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
          ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) |
          touchPatch hNf Λ S U z ∈ A}).indicator
        (fun z ↦ touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z) *
          restDensity G R hNf a β Λ S Vc U z.2)
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
          (touchHole hNf Λ S) u) := fun u ↦ by
    rw [hρ u]
    by_cases hu : patchLinks S u U ∈ A
    · have hz : MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
          (touchHole hNf Λ S) u ∈
          {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
            ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) |
            touchPatch hNf Λ S U z ∈ A} := by
        change touchPatch hNf Λ S U (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : Subtype S ↦ G) (touchHole hNf Λ S) u) ∈ A
        rw [hW u]
        exact hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hz, hW u, hψu u, hcancel]
    · have hz : MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
          (touchHole hNf Λ S) u ∉
          {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
            ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) |
            touchPatch hNf Λ S U z ∈ A} := by
        change ¬ touchPatch hNf Λ S U (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : Subtype S ↦ G) (touchHole hNf Λ S) u) ∈ A
        rw [hW u]
        exact hu
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hz, mul_zero, mul_zero]
  have hF₂ : ∀ u : Subtype S → G,
      Kβ⁻¹ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) * 1) =
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
            (touchHole hNf Λ S) u)) *
        restDensity G R hNf a β Λ S Vc U
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
            (touchHole hNf Λ S) u).2 := fun u ↦ by
    rw [hρ u, hW u, hψu u, hcancel]
  -- the removal inequality with the good remainder
  have hmain := removal_inequality_linkSet_goodRest G S (touchHole hNf Λ S)
    (φ := fun z ↦ touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z))
    (ψ := restDensity G R hNf a β Λ S Vc U)
    (w := fun y ↦ (1 + θ) * w₀ y)
    hφc.measurable hrfc.measurable hw_m
    (fun z ↦ (touchFactor_pos G R hNf a β Λ Vc _).le) hψ_nn
    (Bφ := Bφ) (Bψ := Bψ) (Bw := (1 + θ) * Bw₀)
    (fun z ↦ (Real.le_norm_self _).trans (hBφ z (Set.mem_univ z))) hψ_b hw_b
    hE_m (m := m) hgain hGd hα hα_mass (κ := κ) (b := b₀) hκ hfill (c := (1 + θ) * cbar)
    hcostN hF₁ hF₂
  rw [integral_const_mul, integral_const_mul] at hmain
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : ℝ, I₁ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S (A.indicator fun _ ↦ (1 : ℝ)) Vc U := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂ : ℝ, I₂ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S (fun _ ↦ (1 : ℝ)) Vc U := ⟨_, rfl⟩
  have hmain' : α * κ * (Kβ⁻¹ * I₁) ≤
      Real.exp (-m + b₀ + (1 + θ) * cbar) * (Kβ⁻¹ * I₂) := by
    rw [hI₁, hI₂]
    exact hmain
  have hexp : Real.exp (-m + b₀ + (1 + θ) * cbar) =
      CK ^ (regActiveCoarseLinks Nc Λ).card * Real.exp (b₀ + (1 + θ) * cbar - mg) := by
    have h1 : -m + b₀ + (1 + θ) * cbar = -m + (b₀ + (1 + θ) * cbar) := by ring
    rw [h1, Real.exp_add, hexpm, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← hCK, ← hb₀, ← hmg, ← hκdef, ← hI₁, ← hI₂, ← hexp]
  have hscale := mul_le_mul_of_nonneg_left hmain' hKβpos.le
  have hL : Kβ * (α * κ * (Kβ⁻¹ * I₁)) = α * κ * I₁ := by
    field_simp
  have hR : Kβ * (Real.exp (-m + b₀ + (1 + θ) * cbar) * (Kβ⁻¹ * I₂)) =
      Real.exp (-m + b₀ + (1 + θ) * cbar) * I₂ := by
    field_simp
  rw [hL, hR] at hscale
  exact hscale

/-- **`GRP4` (`touchSplit_goodRemainder_stepSetCondExpect_le`).** THE POCKET WEIGHT FROM A GOOD
    REMAINDER. For a region `Λ` of blocks, cells `B ⊆ Λ`, a measurable event `A` on which every
    cell of `B` is bad, a set `S` of fine links, a measurable set `Gd` of values of the rest
    that carries the share `α > 0` of the weight of the rest, and a bounded measurable `w₀`
    such that for every `y ∈ Gd` the hole has a filling of gluing cost at most `w₀ y`: from
    `∫_Gd restDensity * w₀ ≤ c̄ ∫_Gd restDensity`, the one-rung conditional weight of `A` is at
    most
    `α⁻¹ C_K^|active| exp ((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) c̄ - |B| m)
      (M^(2 d²))^|hole|`. -/
theorem touchSplit_goodRemainder_stepSetCondExpect_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    {Gd : Set ({e : Subtype S // ¬ touchHole hNf Λ S e} → G)} (hGd : MeasurableSet Gd)
    {α : ℝ} (hα : 0 < α)
    (hα_mass : α * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G))
    {w₀ : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ} (hw₀_m : Measurable w₀)
    {Bw₀ : ℝ} (hw₀_b : ∀ y, |w₀ y| ≤ Bw₀)
    (hfillEx : ∀ y ∈ Gd, ∃ x₀ : {e : Subtype S // touchHole hNf Λ S e} → G,
      gluingCost R hNf a β Λ S Vc U x₀ y ≤ w₀ y)
    {cbar : ℝ}
    (hcost :
      ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, Gd.indicator (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      α⁻¹ * ((Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (d * (d * 2))) ^
          Fintype.card {e : Subtype S // touchHole hNf Λ S e}) := by
  have hmain := touchSplit_goodRemainder_stepSetIntegral_le G R hd hNf ha hβ Λ B hB hδf hgap
    hM hMε hθ hθτ S hA Vc U hAbad hGd hα.le hα_mass hw₀_m hw₀_b hfillEx hcost
  rw [← stepSetPartition_eq_stepSetIntegral] at hmain
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) (continuous_charPlaq G R) a β S Vc U
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℝ, Kx =
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z =
      stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U := ⟨_, rfl⟩
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : ℝ, I₁ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S (A.indicator fun _ ↦ (1 : ℝ)) Vc U := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((M : ℝ) ^ (d * (d * 2))) ^
      Fintype.card {e : Subtype S // touchHole hNf Λ S e} := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQ]
    exact pow_pos (pow_pos (Nat.cast_pos.mpr hM) _) _
  have hκQ : (((M : ℝ) ^ (d * (d * 2)))⁻¹) ^
      Fintype.card {e : Subtype S // touchHole hNf Λ S e} = Q⁻¹ := by
    rw [hQ, inv_pow]
  rw [hκQ, ← hKx, ← hI₁, ← hZdef] at hmain
  rw [stepSetCondExpect_eq_div, ← hKx, ← hQ, ← hI₁, ← hZdef]
  rw [← hZdef] at hZ
  rw [div_le_iff₀ hZ]
  have hα0 : α ≠ 0 := hα.ne'
  have hQ0 : Q ≠ 0 := hQpos.ne'
  have h2 : I₁ = α⁻¹ * Q * (α * Q⁻¹ * I₁) := by
    field_simp
  rw [h2]
  calc α⁻¹ * Q * (α * Q⁻¹ * I₁) ≤ α⁻¹ * Q * (Kx * Z) :=
        mul_le_mul_of_nonneg_left hmain (mul_nonneg (inv_nonneg.mpr hα.le) hQpos.le)
    _ = α⁻¹ * (Kx * Q) * Z := by ring

/-! ## Section 5 (`GRP5`). The connected bad pockets from the good remainder -/

/-- THE NAMED STATEMENT ON THE POCKETS OF A SEED SET: for every `K`-connected pocket `P` that
    meets the seed there are a measurable set `Gd` of values of the rest that carries the share
    `α` of the weight of the rest, a bounded measurable `w₀` on the values of the rest such
    that for every `y` of `Gd` the hole of `P` has a filling of gluing cost at most `w₀ y`, and
    a number `c̄ ≤ C₁ |P|`, such that the integral over `Gd` of the weight of the rest times
    `w₀` is at most `c̄` times the integral over `Gd` of the weight of the rest. -/
def PocketGoodRemainderMeanGluingCostHyp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (α C₁ : ℝ) : Prop :=
  ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
    ∃ (Gd : Set ({e : Subtype S // ¬ touchHole hNf P S e} → G))
      (w₀ : ({e : Subtype S // ¬ touchHole hNf P S e} → G) → ℝ) (Bw₀ cbar : ℝ),
      MeasurableSet Gd ∧ Measurable w₀ ∧ (∀ y, |w₀ y| ≤ Bw₀) ∧
      (∀ y ∈ Gd, ∃ x₀ : {e : Subtype S // touchHole hNf P S e} → G,
        gluingCost L.carrier.rep hNf a β P S Vc U x₀ y ≤ w₀ y) ∧
      α * ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
        ∫ y, Gd.indicator (restDensity G L.carrier.rep hNf a β P S Vc U) y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ∧
      cbar ≤ C₁ * (P.card : ℝ) ∧
      ∫ y, Gd.indicator (restDensity G L.carrier.rep hNf a β P S Vc U) y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
      cbar * ∫ y, Gd.indicator (restDensity G L.carrier.rep hNf a β P S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G)

/-- **`GRP5` (`stepSetCondExpect_exists_connectedBadPocket_le_of_goodRemainder`).** PART (c) OF
    THE RUNG THEOREM FROM THE GOOD REMAINDER: from `PocketGoodRemainderMeanGluingCostHyp` with
    the share `0 < α ≤ 1` and the constant `C₁`, and `(2 K + 1)^8 q₀ / α ≤ 1 / 2`, the one-rung
    conditional weight that some `K`-connected pocket of at least `k ≥ 1` bad cells meets the
    seed is at most `2 |seed| ((2 K + 1)^8 q₀ / α)^k`. -/
theorem stepSetCondExpect_exists_connectedBadPocket_le_of_goodRemainder {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {α C₁ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hGR : PocketGoodRemainderMeanGluingCostHyp L hNf a β S Vc U K Ω_seed α C₁)
    (hq_half : (((2 * K + 1) ^ 8 : ℕ) : ℝ) * (α⁻¹ *
      ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)) ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ((existsConnectedBadPocketSection
          (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
          K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      2 * (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (α⁻¹ *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
          Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
            min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128))) ^ k := by
  have hd : 1 ≤ L.repDim := le_trans (by norm_num) L.hrepDim
  have hε : 0 ≤ ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := (not_le.mp hneg).le
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 2 := by positivity
    linarith
  have hτ : 0 ≤ τ := by
    by_contra hneg
    have h1 : θ * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (not_le.mp hneg).le
    linarith
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ =
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128 := ⟨_, rfl⟩
  rw [← hq₀] at hq_half ⊢
  have hq0 : 0 ≤ q₀ := by
    rw [hq₀]
    positivity
  have hinv0 : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  have hinv1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
  refine stepSetCondExpect_exists_connectedBadPocket_le G
    (continuous_charPlaq G L.carrier.rep) a β S Vc U
    (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
    (fun z ↦ measurableSet_badCellSection L hNf δ_f δ_w Vc z) K Ω_seed
    (mul_nonneg hinv0 hq0) hq_half (fun P hPc hPm ↦ ?_) hk
  obtain ⟨Gd, w₀, Bw₀, cbar, hGd, hw₀_m, hw₀_b, hfillEx, hmass, hcbar, hcost⟩ :=
    hGR P hPc hPm
  have hA_m := measurableSet_closedBadPocketEvent
    (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
    (fun z ↦ measurableSet_badCellSection L hNf δ_f δ_w Vc z) K P
  have hpocket := touchSplit_goodRemainder_stepSetCondExpect_le G L.carrier.rep hd hNf
    ha hβ P P (Finset.Subset.refl P) hδf hgap hM hMε hθ hθτ S hA_m Vc U
    (fun U' hU' z hz ↦ hU'.1 z hz) hGd hα hmass hw₀_m hw₀_b hfillEx hcost
  refine hpocket.trans ?_
  have hcard1 : 1 ≤ P.card :=
    Finset.card_pos.mpr (hPm.mono Finset.inter_subset_left)
  have hinvpow : α⁻¹ ≤ α⁻¹ ^ P.card := by
    have h := pow_le_pow_right₀ hinv1 hcard1
    rwa [pow_one] at h
  have hstep : ∀ X : ℝ, X ≤ q₀ ^ P.card → α⁻¹ * X ≤ (α⁻¹ * q₀) ^ P.card := fun X hX ↦ by
    calc α⁻¹ * X ≤ α⁻¹ * q₀ ^ P.card := mul_le_mul_of_nonneg_left hX hinv0
      _ ≤ α⁻¹ ^ P.card * q₀ ^ P.card :=
          mul_le_mul_of_nonneg_right hinvpow (pow_nonneg hq0 _)
      _ = (α⁻¹ * q₀) ^ P.card := (mul_pow _ _ _).symm
  refine hstep _ ?_
  rw [hq₀]
  exact pocketConstant_le_pow hd ha hβ hε hθ.le hτ hM
    (card_regActiveCoarseLinks_le Nc P) (card_plaqTouchesRegion_le hNf P)
    (card_touchHole_le hNf P S) hcbar

end

end Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
