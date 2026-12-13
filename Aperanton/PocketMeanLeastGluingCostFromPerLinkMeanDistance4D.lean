/-
  Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
  The gluing cost of the REFERENCE filling of a pocket's hole is at most (1 + θ) times the
  reference's own cost plus, for each term that touches the pocket, a constant times the pair
  deficits between the reference and the field at the links THAT TERM reads; so part (c) of the
  rung theorem follows FROM one bound on the mean of the pair deficit of each single link read
  by the pocket, the same bound for every size of pocket.
-/
import Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D

/-!
# The mean of the least gluing cost from the mean distance of each single link to a reference

## What it binds

Root 944's cost of a pocket region `touchCost` (the plaquette deficits of the plaquettes that
touch the region at `β` and the mean path deficits of its active coarse links at `a`) and its
`gluingCost`, the library's `pairDeficit` of two group elements, root 949's factor of the rest
`restDensity`, root 950's named statement `PocketMeanLeastGluingCostHyp`, root 951's links read
by a region `readByRegion` and its reference filling `holeRestriction`, and the one-rung
conditional weight `stepSetCondExpect` of the connected bad pockets.

## What the module proves

* `PLM1` (`plaqFourLinks`, `coarseLinkReads`, `plaquetteDeficit_le_of_fourLinkSum`,
  `stapledPathDeficit_le_of_readSum`, `touchCost_le_of_termwise`,
  `readByRegion_of_mem_plaqFourLinks`, `readByRegion_of_mem_coarseLinkReads`). EACH TERM IS
  PAID BY THE LINKS IT READS: the deficit of a plaquette at `U₁` is at most `(1 + θ)` times its
  deficit at `U₂` plus `(1 + τ) 16` times the sum of the pair deficits of `U₂` and `U₁` at its
  four links; the mean path deficit of a coarse link at `U₁` is at most `(1 + θ)` times the one
  at `U₂` plus `(1 + τ) 112` times the sum of the pair deficits at the fine links with both ends
  in its two blocks; so `touchCost U₁ ≤ (1 + θ) touchCost U₂ + (1 + τ) (16 β Σ_p Σ_{e ∈ p} +
  112 a Σ_ℓ Σ_{e read by ℓ})` of the pair deficits, with no factor of the number of terms.
* `PLM2` (`refLinkDeficit`, `termDistance`, their signs and continuity,
  `gluingCost_le_of_termDistance`). THE TERM DISTANCE TO A REFERENCE: for a reference field
  `W`, `refLinkDeficit e y` is the pair deficit at the link `e` between `W` and the field made
  of `W` on the hole, `y` on the rest of `S` and `U` outside `S`; `termDistance` is the sum
  `16 β Σ_p Σ_{e ∈ p} + 112 a Σ_ℓ Σ_{e read by ℓ}` of it; the reference filling has gluing cost
  at most `(1 + θ) touchCost W + (1 + τ) termDistance`.
* `PLM3` (`card_plaqFourLinks_le`, `card_coarseLinkReads_le`). THE COUNTS: a plaquette has at
  most `4` links and a coarse link reads at most `128` fine links.
* `PLM4` (`integral_mul_finsetSum_le_card`, `integral_mul_doubleSum_le`,
  `integrable_of_continuous_pi`, `integral_restDensity_mul_termDistance_le`,
  `meanLeastGluingCost_of_perLinkMeanDistance`). THE MEAN OF THE TERM DISTANCE FROM ONE BOUND
  FOR EACH LINK: FROM `∫ restDensity * refLinkDeficit e ≤ η ∫ restDensity` at every link `e`
  read by the region, the integral of `restDensity * termDistance` is at most
  `(64 β |touch| + 14336 a |active|) η ∫ restDensity`, and the bound
  `w₀ = (1 + θ) touchCost W + (1 + τ) termDistance` has every property that root 950's mean
  form asks.
* `PLM5` (`PocketPerLinkMeanDistanceHyp`,
  `pocketMeanLeastGluingCostHyp_of_perLinkMeanDistance`,
  `stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance`). THE NAMED STATEMENT
  IN PER-LINK FORM asks, for every `K`-connected pocket `P` that meets the seed, a reference
  field `W` with `touchCost W ≤ t₀ |P|` and with
  `∫ restDensity * pairDeficit (W e) (the patched field at e) ≤ η ∫ restDensity` at every link
  `e` read by `P`. FROM it, with `η ≥ 0`, `γ > 0` and
  `2 ((1 + θ) t₀ + (1 + τ) (24576 β + 114688 a) η + γ) ≤ C₁`: root 950's
  `PocketMeanLeastGluingCostHyp` at `C₁`; and with `(2 K + 1)^8 (2 q₀) ≤ 1/2`: the one-rung
  conditional weight that some `K`-connected pocket of at least `k ≥ 1` bad cells meets the
  seed is at most `2 |seed| ((2 K + 1)^8 (2 q₀))^k`.

## How it meets the other roots

Root 951 bounds the cost of the reference filling by the number of terms times the sum over
ALL the links read by the pocket: a bound of the order of the square of the size of the pocket
times one link's deficit. Here each term is paid by its own links, so the mean cost is at most
a constant times the size of the pocket times ONE bound `η` of the mean pair deficit of a
single link, and the named statement asks the same `η` and the same `t₀` at every size of
pocket. The constants `24576 = 64 * 384` and `114688 = 14336 * 8` are the counts of root 949
(`384` plaquettes and `8` active coarse links for each cell) times `16 * 4` and `112 * 128`.
With `θ = τ = 1` the condition on `C₁` reads `4 t₀ + 4 (24576 β + 114688 a) η + 2 γ ≤ C₁`, and
root 949's constant `q₀` carries the factor `e^(2 C₁ - m)` with the gain
`m = min (β δ_f, a (δ_w / 2 - 128 δ_f))` of a bad cell: a reference cost `t₀` for each cell and
a mean `(β + a) η` for each link that are small fractions of `m` are enough.

## Its strength

`PLM5`'s two theorems take `PocketPerLinkMeanDistanceHyp` as a hypothesis, and `PLM4`'s last
two take the bound of the mean at each link read: no statement of the module derives them.
`PLM1`, `PLM2`, `PLM3` and the two integral lemmas of `PLM4` have no hypothesis beyond the ones
they name.

## The domain of the theorems

`PLM1`, `PLM2`: every group with a continuous unitary representation, every doubled 4D torus,
every region of blocks, `θ > 0`, `θ τ = 1`, `a, β ≥ 0`, every decidable set `S`, every
reference field. `PLM3`: every doubled 4D torus. `PLM4`: measures on any measurable space for
the two integral lemmas; every compact second countable Hausdorff group for the rest, `η ≥ 0`.
`PLM5`: every compact connected simple Lie group with its matrix carrier, `0 ≤ δ_f`,
`256 δ_f ≤ δ_w`, `M ≥ 1`, `4 d² < ε M²`, every `K`, every seed set, `k ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D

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
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D

noncomputable section

/-! ## Section 1 (`PLM1`). Each term is paid by the links it reads -/

/-- The four links of a plaquette, as a finite set. -/
def plaqFourLinks {N : Fin 4 → ℕ} (p : Plaquette4D N) : Finset (Link4D N) :=
  {(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2), (shiftSite4D p.1 p.2.1.2, p.2.1.1),
    (p.1, p.2.1.2)}

/-- The fine links with both ends in the two blocks of a coarse link. -/
def coarseLinkReads {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc) : Finset (Link4D Nf) :=
  Finset.univ.filter fun e ↦
    (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) ∧
    (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
      fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2)

/-- **`PLM1` (`plaquetteDeficit_le_of_fourLinkSum`).** The deficit of a plaquette at `U₁` is at
    most `(1 + θ)` times its deficit at `U₂` plus `(1 + τ) 16` times the sum of the pair
    deficits of `U₂` and `U₁` at its four links. -/
theorem plaquetteDeficit_le_of_fourLinkSum {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {N : Fin 4 → ℕ} (U₁ U₂ : Link4D N → G) (p : Plaquette4D N) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p) ≤
      (1 + θ) * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
        (1 + τ) * (16 * ∑ e ∈ plaqFourLinks p, pairDeficit R (U₂ e) (U₁ e)) := by
  classical
  -- the field `U₁` on the four links of the plaquette and `U₂` on the others
  obtain ⟨Um, hUm⟩ : ∃ Um : Link4D N → G,
      ∀ e, Um e = if e ∈ plaqFourLinks p then U₁ e else U₂ e :=
    ⟨fun e ↦ if e ∈ plaqFourLinks p then U₁ e else U₂ e, fun _ ↦ rfl⟩
  have hsum_nn : 0 ≤ ∑ e ∈ plaqFourLinks p, pairDeficit R (U₂ e) (U₁ e) :=
    Finset.sum_nonneg fun e _ ↦ pairDeficit_nonneg R _ _
  have hmod : ∀ e : Link4D N, pairDeficit R (U₂ e) (Um e) ≤
      ∑ e ∈ plaqFourLinks p, pairDeficit R (U₂ e) (U₁ e) := fun e ↦ by
    rw [hUm e]
    by_cases he : e ∈ plaqFourLinks p
    · simp only [he, ↓reduceIte]
      exact Finset.single_le_sum (f := fun e ↦ pairDeficit R (U₂ e) (U₁ e))
        (fun e _ ↦ pairDeficit_nonneg R _ _) he
    · simp only [he, ↓reduceIte]
      rw [pairDeficit_self]
      exact hsum_nn
  have hon : ∀ e : Link4D N, e ∈ plaqFourLinks p → Um e = U₁ e := fun e he ↦ by
    rw [hUm e]
    simp only [he, ↓reduceIte]
  have h1 : (p.1, p.2.1.1) ∈ plaqFourLinks p := by
    unfold plaqFourLinks
    exact Finset.mem_insert_self _ _
  have h2 : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ plaqFourLinks p := by
    unfold plaqFourLinks
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h3 : (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ plaqFourLinks p := by
    unfold plaqFourLinks
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h4 : (p.1, p.2.1.2) ∈ plaqFourLinks p := by
    unfold plaqFourLinks
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hcongr : plaquetteHolonomy4D Um p = plaquetteHolonomy4D U₁ p :=
    plaquetteHolonomy4D_congr_fourLinks p (hon _ h1) (hon _ h2) (hon _ h3) (hon _ h4)
  rw [← hcongr]
  exact plaquetteDeficit_le_of_linkwise R hθ hθτ hmod p

/-- **`PLM1` (`stapledPathDeficit_le_of_readSum`).** The mean path deficit of a coarse link at
    `U₁` is at most `(1 + θ)` times the one at `U₂` plus `(1 + τ) 112` times the sum of the pair
    deficits of `U₂` and `U₁` at the fine links with both ends in its two blocks. -/
theorem stapledPathDeficit_le_of_readSum {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (U₁ U₂ : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledPathDeficit R U₁ ℓ v ≤
      (1 + θ) * stapledPathDeficit R U₂ ℓ v +
        (1 + τ) * (112 * ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
  classical
  -- the field `U₁` on the links read by the coarse link and `U₂` on the others
  obtain ⟨Um, hUm⟩ : ∃ Um : Link4D Nf → G,
      ∀ e, Um e = if e ∈ coarseLinkReads hNf ℓ then U₁ e else U₂ e :=
    ⟨fun e ↦ if e ∈ coarseLinkReads hNf ℓ then U₁ e else U₂ e, fun _ ↦ rfl⟩
  have hsum_nn : 0 ≤ ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R (U₂ e) (U₁ e) :=
    Finset.sum_nonneg fun e _ ↦ pairDeficit_nonneg R _ _
  have hmod : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (Um e) ≤
      ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R (U₂ e) (U₁ e) := fun e ↦ by
    rw [hUm e]
    by_cases he : e ∈ coarseLinkReads hNf ℓ
    · simp only [he, ↓reduceIte]
      exact Finset.single_le_sum (f := fun e ↦ pairDeficit R (U₂ e) (U₁ e))
        (fun e _ ↦ pairDeficit_nonneg R _ _) he
    · simp only [he, ↓reduceIte]
      rw [pairDeficit_self]
      exact hsum_nn
  have hcongr : stapledPathDeficit R Um ℓ v = stapledPathDeficit R U₁ ℓ v :=
    stapledPathDeficit_congr_ends R hNf ℓ (fun e he he' ↦ by
      have hmem : e ∈ coarseLinkReads hNf ℓ := by
        unfold coarseLinkReads
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, he'⟩
      rw [hUm e]
      simp only [hmem, ↓reduceIte]) v
  rw [← hcongr]
  exact stapledPathDeficit_le_of_linkwise R hθ hθτ hsum_nn hmod ℓ v

/-- **`PLM1` (`touchCost_le_of_termwise`).** THE COST NEAR A REFERENCE, EACH TERM PAID BY ITS OWN
    LINKS: `touchCost U₁ ≤ (1 + θ) touchCost U₂ + (1 + τ) (16 β Σ_p Σ_{e ∈ p} + 112 a Σ_ℓ
    Σ_{e read by ℓ})` of the pair deficits of `U₂` and `U₁`. -/
theorem touchCost_le_of_termwise {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U₁ U₂ : Link4D Nf → G) :
    touchCost R hNf a β Λ Vc U₁ ≤
      (1 + θ) * touchCost R hNf a β Λ Vc U₂ +
        (1 + τ) * (16 * β * ∑ p ∈ plaqTouchesRegion hNf Λ,
            ∑ e ∈ plaqFourLinks p, pairDeficit R (U₂ e) (U₁ e) +
          112 * a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
  have hP : (∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p))) ≤
      (1 + θ) * ∑ p ∈ plaqTouchesRegion hNf Λ,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
        (1 + τ) * (16 * ∑ p ∈ plaqTouchesRegion hNf Λ,
          ∑ e ∈ plaqFourLinks p, pairDeficit R (U₂ e) (U₁ e)) := by
    calc (∑ p ∈ plaqTouchesRegion hNf Λ,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p)))
        ≤ ∑ p ∈ plaqTouchesRegion hNf Λ,
            ((1 + θ) * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
              (1 + τ) * (16 * ∑ e ∈ plaqFourLinks p, pairDeficit R (U₂ e) (U₁ e))) :=
          Finset.sum_le_sum fun p _ ↦ plaquetteDeficit_le_of_fourLinkSum R hθ hθτ U₁ U₂ p
      _ = (1 + θ) * ∑ p ∈ plaqTouchesRegion hNf Λ,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) +
          (1 + τ) * (16 * ∑ p ∈ plaqTouchesRegion hNf Λ,
            ∑ e ∈ plaqFourLinks p, pairDeficit R (U₂ e) (U₁ e)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₁ ℓ (Vc ℓ)) ≤
      (1 + θ) * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₂ ℓ (Vc ℓ) +
        (1 + τ) * (112 * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
    calc (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₁ ℓ (Vc ℓ))
        ≤ ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            ((1 + θ) * stapledPathDeficit R U₂ ℓ (Vc ℓ) +
              (1 + τ) * (112 * ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R (U₂ e) (U₁ e))) :=
          Finset.sum_le_sum fun ℓ _ ↦
            stapledPathDeficit_le_of_readSum R hNf hθ hθτ U₁ U₂ ℓ (Vc ℓ)
      _ = (1 + θ) * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U₂ ℓ (Vc ℓ) +
          (1 + τ) * (112 * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R (U₂ e) (U₁ e)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold touchCost
  have h1 := mul_le_mul_of_nonneg_left hP hβ
  have h2 := mul_le_mul_of_nonneg_left hA ha
  linarith

/-- **`PLM1` (`readByRegion_of_mem_plaqFourLinks`).** A link of a plaquette that touches `Λ` is
    read by `Λ`. -/
theorem readByRegion_of_mem_plaqFourLinks {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {p : Plaquette4D Nf} (hp : p ∈ plaqTouchesRegion hNf Λ) {e : Link4D Nf}
    (he : e ∈ plaqFourLinks p) : readByRegion hNf Λ e := by
  unfold plaqFourLinks at he
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
  exact Or.inl ⟨p, hp, he⟩

/-- **`PLM1` (`readByRegion_of_mem_coarseLinkReads`).** A link read by a coarse link that is
    active for `Λ` is read by `Λ`. -/
theorem readByRegion_of_mem_coarseLinkReads {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {ℓ : Link4D Nc} (hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ) {e : Link4D Nf}
    (he : e ∈ coarseLinkReads hNf ℓ) : readByRegion hNf Λ e := by
  unfold coarseLinkReads at he
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
  exact Or.inr ⟨ℓ, hℓ, h1, h2⟩

/-! ## Section 2 (`PLM2`). The term distance to a reference -/

/-- The pair deficit, at the link `e`, between a reference field `W` and the field made of `W`
    on the hole, the values `y` on the rest of `S`, and `U` outside `S`. -/
def refLinkDeficit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) (e : Link4D Nf)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) : ℝ :=
  pairDeficit R (W e) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e)

/-- **`PLM2` (`refLinkDeficit_nonneg`).** The deficit of a link from the reference is
    nonnegative. -/
theorem refLinkDeficit_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) (e : Link4D Nf)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    0 ≤ refLinkDeficit R hNf Λ S U W e y := by
  unfold refLinkDeficit
  exact pairDeficit_nonneg R _ _

/-- **`PLM2` (`continuous_refLinkDeficit`).** The deficit of a link from the reference is
    continuous in the values of the rest. -/
theorem continuous_refLinkDeficit (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) (e : Link4D Nf) :
    Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      refLinkDeficit R hNf Λ S U W e y := by
  unfold refLinkDeficit pairDeficit
  exact continuous_const.sub ((continuous_charPlaq G R).comp (continuous_const.mul
    ((continuous_apply e).comp ((continuous_touchPatch hNf Λ S U).comp
      (continuous_const.prodMk continuous_id)))))

/-- The term distance to a reference field `W`: `16 β` times the sum, over the plaquettes that
    touch `Λ` and their four links, of the deficits of the links from `W`, plus `112 a` times
    the sum, over the active coarse links and the fine links they read, of the same. -/
def termDistance {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) : ℝ :=
  16 * β * ∑ p ∈ plaqTouchesRegion hNf Λ,
      ∑ e ∈ plaqFourLinks p, refLinkDeficit R hNf Λ S U W e y +
    112 * a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∑ e ∈ coarseLinkReads hNf ℓ, refLinkDeficit R hNf Λ S U W e y

/-- **`PLM2` (`termDistance_nonneg`).** The term distance is nonnegative for `a, β ≥ 0`. -/
theorem termDistance_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    0 ≤ termDistance R hNf a β Λ S U W y := by
  unfold termDistance
  have h1 : 0 ≤ ∑ p ∈ plaqTouchesRegion hNf Λ,
      ∑ e ∈ plaqFourLinks p, refLinkDeficit R hNf Λ S U W e y :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun e _ ↦
      refLinkDeficit_nonneg R hNf Λ S U W e y
  have h2 : 0 ≤ ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∑ e ∈ coarseLinkReads hNf ℓ, refLinkDeficit R hNf Λ S U W e y :=
    Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun e _ ↦
      refLinkDeficit_nonneg R hNf Λ S U W e y
  exact add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2)

/-- **`PLM2` (`continuous_termDistance`).** The term distance is continuous in the values of the
    rest. -/
theorem continuous_termDistance (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) :
    Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      termDistance R hNf a β Λ S U W y := by
  unfold termDistance
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_finsetSum _ fun e _ ↦ continuous_refLinkDeficit G R hNf Λ S U W e)).add
    (continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦
      continuous_finsetSum _ fun e _ ↦ continuous_refLinkDeficit G R hNf Λ S U W e))

/-- **`PLM2` (`gluingCost_le_of_termDistance`).** THE COST OF THE REFERENCE FILLING, EACH TERM
    PAID BY ITS OWN LINKS: the gluing cost of the filling of the hole by the reference `W` is at
    most `(1 + θ) touchCost W + (1 + τ) termDistance`, at every value `y` of the rest. -/
theorem gluingCost_le_of_termDistance {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U W : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    gluingCost R hNf a β Λ S Vc U (holeRestriction hNf Λ S W) y ≤
      (1 + θ) * touchCost R hNf a β Λ Vc W + (1 + τ) * termDistance R hNf a β Λ S U W y := by
  unfold gluingCost termDistance refLinkDeficit
  exact touchCost_le_of_termwise R hNf ha hβ hθ hθτ Λ Vc
    (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y)) W

/-! ## Section 3 (`PLM3`). The counts of the links that one term reads -/

/-- **`PLM3` (`card_plaqFourLinks_le`).** A plaquette has at most four links. -/
theorem card_plaqFourLinks_le {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    (plaqFourLinks p).card ≤ 4 := by
  unfold plaqFourLinks
  exact Finset.card_le_four

/-- **`PLM3` (`card_coarseLinkReads_le`).** A coarse link reads at most `128` fine links: the
    links that start at one of the `32` fine sites of its two blocks. -/
theorem card_coarseLinkReads_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc) :
    (coarseLinkReads hNf ℓ).card ≤ 128 := by
  have hsites := card_fineSites_of_region_le hNf
    ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc))
  have hsub : coarseLinkReads hNf ℓ ⊆
      (Finset.univ.filter fun y : Site4D Nf ↦
        fineBlock4D hNf y ∈ ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc))) ×ˢ
        (Finset.univ : Finset (Fin 4)) := fun e he ↦ by
    unfold coarseLinkReads at he
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp he
    refine Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact h1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_fin] at hcard
  calc (coarseLinkReads hNf ℓ).card
      ≤ (Finset.univ.filter fun y : Site4D Nf ↦
          fineBlock4D hNf y ∈ ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc))).card * 4 :=
        hcard
    _ ≤ (16 * ({ℓ.1, shiftSite4D ℓ.1 ℓ.2} : Finset (Site4D Nc)).card) * 4 :=
        Nat.mul_le_mul_right 4 hsites
    _ ≤ (16 * 2) * 4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 16 Finset.card_le_two)
    _ = 128 := by norm_num

/-! ## Section 4 (`PLM4`). The mean of the term distance from one bound for each link -/

/-- **`PLM4` (`integral_mul_finsetSum_le_card`).** The weighted integral of a finite sum of
    functions, each of weighted integral at most `c`, is at most the number of terms times
    `c`. -/
theorem integral_mul_finsetSum_le_card {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (s : Finset ι) {f : ι → α → ℝ} {c : ℝ}
    (hint : ∀ i ∈ s, Integrable (fun y ↦ ρ y * f i y) μ)
    (hle : ∀ i ∈ s, ∫ y, ρ y * f i y ∂μ ≤ c) :
    ∫ y, ρ y * ∑ i ∈ s, f i y ∂μ ≤ (s.card : ℝ) * c := by
  have h1 : (fun y ↦ ρ y * ∑ i ∈ s, f i y) = fun y ↦ ∑ i ∈ s, ρ y * f i y := by
    funext y
    rw [Finset.mul_sum]
  have h2 : ∫ y, ∑ i ∈ s, ρ y * f i y ∂μ = ∑ i ∈ s, ∫ y, ρ y * f i y ∂μ :=
    integral_finsetSum s hint
  rw [h1, h2]
  calc ∑ i ∈ s, ∫ y, ρ y * f i y ∂μ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum hle
    _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **`PLM4` (`integral_mul_doubleSum_le`).** The weighted integral of a double finite sum: with
    at most `m` inner terms for each outer term and each function of weighted integral at most
    `c ≥ 0`, it is at most the number of outer terms times `m c`. -/
theorem integral_mul_doubleSum_le {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (s : Finset ι) (t : ι → Finset κ) {f : κ → α → ℝ} {c m : ℝ} (hc : 0 ≤ c)
    (hint : ∀ k : κ, Integrable (fun y ↦ ρ y * f k y) μ)
    (hm : ∀ i ∈ s, ((t i).card : ℝ) ≤ m)
    (hle : ∀ i ∈ s, ∀ k ∈ t i, ∫ y, ρ y * f k y ∂μ ≤ c) :
    ∫ y, ρ y * ∑ i ∈ s, ∑ k ∈ t i, f k y ∂μ ≤ (s.card : ℝ) * (m * c) := by
  refine integral_mul_finsetSum_le_card s (f := fun i y ↦ ∑ k ∈ t i, f k y) (fun i _ ↦ ?_)
    (fun i hi ↦ ?_)
  · have h1 : (fun y ↦ ρ y * ∑ k ∈ t i, f k y) = fun y ↦ ∑ k ∈ t i, ρ y * f k y := by
      funext y
      rw [Finset.mul_sum]
    have h0 : Integrable (fun y ↦ ∑ k ∈ t i, ρ y * f k y) μ :=
      integrable_finsetSum (t i) fun k _ ↦ hint k
    rw [← h1] at h0
    exact h0
  · have h2 := integral_mul_finsetSum_le_card (μ := μ) (ρ := ρ) (t i) (f := f) (c := c)
      (fun k _ ↦ hint k) (hle i hi)
    exact h2.trans (mul_le_mul_of_nonneg_right (hm i hi) hc)

/-- **`PLM4` (`integrable_of_continuous_pi`).** A continuous function of the values of a finite
    set of links is integrable for the product Haar measure. -/
theorem integrable_of_continuous_pi (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {ι : Type*} [Fintype ι] {f : (ι → G) → ℝ}
    (hf : Continuous f) : Integrable f (Measure.pi fun _ : ι ↦ probHaar G) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y ↦ hB y (Set.mem_univ y))

/-- **`PLM4` (`integral_restDensity_mul_termDistance_le`).** THE MEAN OF THE TERM DISTANCE FROM
    ONE BOUND FOR EACH LINK: from `∫ restDensity * refLinkDeficit e ≤ η ∫ restDensity` at every
    link `e` read by `Λ`, the integral of `restDensity * termDistance` is at most
    `(64 β |touch| + 14336 a |active|) η ∫ restDensity`. -/
theorem integral_restDensity_mul_termDistance_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U W : Link4D Nf → G) {η : ℝ} (hη : 0 ≤ η)
    (hlink : ∀ e : Link4D Nf, readByRegion hNf Λ e →
      ∫ y, restDensity G R hNf a β Λ S Vc U y * refLinkDeficit R hNf Λ S U W e y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
        η * ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    ∫ y, restDensity G R hNf a β Λ S Vc U y * termDistance R hNf a β Λ S U W y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ((64 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          14336 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * η) *
        ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  have hρc := continuous_restDensity G R hNf a β Λ S Vc U
  have hrc : ∀ e : Link4D Nf,
      Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        refLinkDeficit R hNf Λ S U W e y := fun e ↦
    continuous_refLinkDeficit G R hNf Λ S U W e
  have hI0 : 0 ≤ ∫ y, restDensity G R hNf a β Λ S Vc U y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
    integral_nonneg fun y ↦ (restDensity_pos G R hNf a β Λ S Vc U y).le
  -- the integral of the weight of the rest, named
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ y, restDensity G R hNf a β Λ S Vc U y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := ⟨_, rfl⟩
  rw [← hI] at hI0 hlink ⊢
  have hc0 : 0 ≤ η * I := mul_nonneg hη hI0
  have hint : ∀ e : Link4D Nf,
      Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y * refLinkDeficit R hNf Λ S U W e y)
      (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := fun e ↦
    integrable_of_continuous_pi G (hρc.mul (hrc e))
  have hP : ∫ y, restDensity G R hNf a β Λ S Vc U y *
        ∑ p ∈ plaqTouchesRegion hNf Λ, ∑ e ∈ plaqFourLinks p,
          refLinkDeficit R hNf Λ S U W e y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ((plaqTouchesRegion hNf Λ).card : ℝ) * (4 * (η * I)) :=
    integral_mul_doubleSum_le (plaqTouchesRegion hNf Λ) plaqFourLinks
      (f := fun e y ↦ refLinkDeficit R hNf Λ S U W e y) hc0 hint
      (fun p _ ↦ by exact_mod_cast card_plaqFourLinks_le p)
      (fun p hp e he ↦ hlink e (readByRegion_of_mem_plaqFourLinks hNf Λ hp he))
  have hQ : ∫ y, restDensity G R hNf a β Λ S Vc U y *
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ coarseLinkReads hNf ℓ,
          refLinkDeficit R hNf Λ S U W e y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ((regActiveCoarseLinks Nc Λ).card : ℝ) * (128 * (η * I)) :=
    integral_mul_doubleSum_le (regActiveCoarseLinks Nc Λ) (coarseLinkReads hNf)
      (f := fun e y ↦ refLinkDeficit R hNf Λ S U W e y) hc0 hint
      (fun ℓ _ ↦ by exact_mod_cast card_coarseLinkReads_le hNf ℓ)
      (fun ℓ hℓ e he ↦ hlink e (readByRegion_of_mem_coarseLinkReads hNf Λ hℓ he))
  have hPc : Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restDensity G R hNf a β Λ S Vc U y *
        ∑ p ∈ plaqTouchesRegion hNf Λ, ∑ e ∈ plaqFourLinks p,
          refLinkDeficit R hNf Λ S U W e y :=
    hρc.mul (continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun e _ ↦ hrc e)
  have hQc : Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restDensity G R hNf a β Λ S Vc U y *
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ coarseLinkReads hNf ℓ,
          refLinkDeficit R hNf Λ S U W e y :=
    hρc.mul (continuous_finsetSum _ fun ℓ _ ↦ continuous_finsetSum _ fun e _ ↦ hrc e)
  have hfun : (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restDensity G R hNf a β Λ S Vc U y * termDistance R hNf a β Λ S U W y) =
      fun y ↦ 16 * β * (restDensity G R hNf a β Λ S Vc U y *
          ∑ p ∈ plaqTouchesRegion hNf Λ, ∑ e ∈ plaqFourLinks p,
            refLinkDeficit R hNf Λ S U W e y) +
        112 * a * (restDensity G R hNf a β Λ S Vc U y *
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ coarseLinkReads hNf ℓ,
            refLinkDeficit R hNf Λ S U W e y) := by
    funext y
    unfold termDistance
    ring
  rw [hfun, integral_add ((integrable_of_continuous_pi G hPc).const_mul (16 * β))
    ((integrable_of_continuous_pi G hQc).const_mul (112 * a)),
    integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 16 * β)
  have h2 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 112 * a)
  linarith

/-- **`PLM4` (`meanLeastGluingCost_of_perLinkMeanDistance`).** THE MEAN OF THE LEAST GLUING COST
    FROM ONE BOUND FOR EACH LINK: from `∫ restDensity * refLinkDeficit e ≤ η ∫ restDensity` at
    every link `e` read by `Λ`, the bound `w₀ = (1 + θ) touchCost W + (1 + τ) termDistance` is
    measurable, nonnegative and bounded, every value of the rest has a filling of gluing cost
    at most `w₀`, and the mean of `w₀` under the weight of the rest is at most
    `(1 + θ) touchCost W + (1 + τ) (64 β |touch| + 14336 a |active|) η`. -/
theorem meanLeastGluingCost_of_perLinkMeanDistance (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U W : Link4D Nf → G) {η : ℝ} (hη : 0 ≤ η)
    (hlink : ∀ e : Link4D Nf, readByRegion hNf Λ e →
      ∫ y, restDensity G R hNf a β Λ S Vc U y * refLinkDeficit R hNf Λ S U W e y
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
        (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          14336 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * η)) *
        ∫ y, restDensity G R hNf a β Λ S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have hτ1 : (0 : ℝ) ≤ 1 + τ := by linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (1 + θ) * touchCost R hNf a β Λ Vc W := ⟨_, rfl⟩
  rw [← hc₁]
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    exact mul_nonneg (by linarith) (touchCost_nonneg G R hNf ha hβ Λ Vc W)
  have htc := continuous_termDistance G R hNf a β Λ S U W
  have hρc := continuous_restDensity G R hNf a β Λ S Vc U
  have hwc : Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      c₁ + (1 + τ) * termDistance R hNf a β Λ S U W y :=
    continuous_const.add (continuous_const.mul htc)
  obtain ⟨Bw, hBw⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  refine ⟨fun y ↦ c₁ + (1 + τ) * termDistance R hNf a β Λ S U W y, Bw, hwc.measurable,
    fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, ?_⟩
  · exact add_nonneg hc₁0 (mul_nonneg hτ1 (termDistance_nonneg R hNf ha hβ Λ S U W y))
  · exact (Real.le_norm_self _).trans (hBw y (Set.mem_univ y))
  · refine ⟨holeRestriction hNf Λ S W, ?_⟩
    have h := gluingCost_le_of_termDistance R hNf ha hβ hθ hθτ Λ S Vc U W y
    rw [← hc₁] at h
    exact h
  · -- the mean of the bound
    have hρ_int := integrable_of_continuous_pi G hρc
    have hρt_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y * termDistance R hNf a β Λ S U W y)
        (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
      integrable_of_continuous_pi G (hρc.mul htc)
    have hfun : (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y *
          (c₁ + (1 + τ) * termDistance R hNf a β Λ S U W y)) =
        fun y ↦ c₁ * restDensity G R hNf a β Λ S Vc U y +
          (1 + τ) * (restDensity G R hNf a β Λ S Vc U y *
            termDistance R hNf a β Λ S U W y) := by
      funext y
      ring
    have hmean := integral_restDensity_mul_termDistance_le G R hNf ha hβ Λ S Vc U W hη hlink
    rw [hfun, integral_add (hρ_int.const_mul c₁) (hρt_int.const_mul (1 + τ)),
      integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hmean hτ1
    linarith

/-! ## Section 5 (`PLM5`). The named statement in per-link form, and part (c) from it -/

/-- THE NAMED STATEMENT IN PER-LINK FORM: for every `K`-connected pocket `P` that meets the seed
    there is a reference field `W` whose own cost of `P` is at most `t₀ |P|` and such that, at
    every fine link `e` read by `P`, the integral of the weight of the rest times the pair
    deficit at `e` between `W` and the field made of `W` on the hole, the values of the rest of
    `S`, and `U` outside `S`, is at most `η` times the integral of the weight of the rest. -/
def PocketPerLinkMeanDistanceHyp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (t₀ η : ℝ) : Prop :=
  ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
    ∃ W : Link4D Nf → G,
      touchCost L.carrier.rep hNf a β P Vc W ≤ t₀ * (P.card : ℝ) ∧
      ∀ e : Link4D Nf, readByRegion hNf P e →
        ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y *
            pairDeficit L.carrier.rep (W e)
              (touchPatch hNf P S U (holeRestriction hNf P S W, y) e)
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
        η * ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
          ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G)

/-- **`PLM5` (`pocketMeanLeastGluingCostHyp_of_perLinkMeanDistance`).** The per-link form gives
    root 950's mean form at every `C₁` with
    `2 ((1 + θ) t₀ + (1 + τ) (24576 β + 114688 a) η + γ) ≤ C₁`, `γ > 0`. -/
theorem pocketMeanLeastGluingCostHyp_of_perLinkMeanDistance {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {t₀ η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC : 2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    (h : PocketPerLinkMeanDistanceHyp L hNf a β S Vc U K Ω_seed t₀ η) :
    PocketMeanLeastGluingCostHyp L hNf a β S Vc U K Ω_seed C₁ := by
  unfold PocketMeanLeastGluingCostHyp
  intro P hPc hPm
  obtain ⟨W, htc, hlink⟩ := h P hPc hPm
  obtain ⟨w₀, Bw₀, hw₀_m, hw₀_nn, hw₀_b, hfill, hint⟩ :=
    meanLeastGluingCost_of_perLinkMeanDistance G L.carrier.rep hNf ha hβ hθ hθτ P S Vc U W hη
      hlink
  have hτ : 0 < τ := tau_pos_of_mul_eq_one hθ hθτ
  have htc0 : 0 ≤ touchCost L.carrier.rep hNf a β P Vc W :=
    touchCost_nonneg G L.carrier.rep hNf ha hβ P Vc W
  have hn : 1 ≤ P.card := Finset.card_pos.mpr (hPm.mono Finset.inter_subset_left)
  have hn1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hn
  have hT : ((plaqTouchesRegion hNf P).card : ℝ) ≤ 384 * (P.card : ℝ) := by
    exact_mod_cast card_plaqTouchesRegion_le hNf P
  have hA : ((regActiveCoarseLinks Nc P).card : ℝ) ≤ 8 * (P.card : ℝ) := by
    exact_mod_cast card_regActiveCoarseLinks_le Nc P
  have hκ0 : (0 : ℝ) ≤ 64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ) := by positivity
  have hκ : (64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η ≤
      ((24576 * β + 114688 * a) * η) * (P.card : ℝ) := by
    have h1 : 64 * β * ((plaqTouchesRegion hNf P).card : ℝ) ≤
        64 * β * (384 * (P.card : ℝ)) := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : 14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ) ≤
        14336 * a * (8 * (P.card : ℝ)) := mul_le_mul_of_nonneg_left hA (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hη
    linarith
  have hI0 : 0 ≤ ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) :=
    integral_nonneg fun y ↦ (restDensity_pos G L.carrier.rep hNf a β P S Vc U y).le
  have h0 : 0 ≤ (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W :=
    mul_nonneg (by linarith) htc0
  have h00 : 0 ≤ (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
      14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) :=
    mul_nonneg (by linarith) (mul_nonneg hκ0 hη)
  refine ⟨w₀, Bw₀, (1 + θ) * touchCost L.carrier.rep hNf a β P Vc W +
      (1 + τ) * ((64 * β * ((plaqTouchesRegion hNf P).card : ℝ) +
        14336 * a * ((regActiveCoarseLinks Nc P).card : ℝ)) * η) + γ,
    hw₀_m, hw₀_nn, hw₀_b, by linarith, hfill, ?_, ?_⟩
  · -- twice the mean bound is at most `C₁ |P|`
    have h4 := mul_le_mul_of_nonneg_left htc (by linarith : (0 : ℝ) ≤ 1 + θ)
    have h5 : γ ≤ γ * (P.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hn1 hγ.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ (P.card : ℝ))
    have h7 := mul_le_mul_of_nonneg_left hκ (by linarith : (0 : ℝ) ≤ 1 + τ)
    linarith
  · refine hint.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hI0

/-- **`PLM5` (`stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance`).** PART
    (c) OF THE RUNG THEOREM FROM ONE BOUND FOR EACH LINK: from `PocketPerLinkMeanDistanceHyp`
    with the constants `t₀`, `η`, a margin `γ > 0` with
    `2 ((1 + θ) t₀ + (1 + τ) (24576 β + 114688 a) η + γ) ≤ C₁`, and
    `(2 K + 1)^8 (2 q₀) ≤ 1 / 2`, the one-rung conditional weight that some `K`-connected pocket
    of at least `k ≥ 1` bad cells meets the seed is at most `2 |seed| ((2 K + 1)^8 (2 q₀))^k`. -/
theorem stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {t₀ η γ C₁ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hC : 2 * ((1 + θ) * t₀ + (1 + τ) * ((24576 * β + 114688 * a) * η) + γ) ≤ C₁)
    (hPL : PocketPerLinkMeanDistanceHyp L hNf a β S Vc U K Ω_seed t₀ η)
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
    (pocketMeanLeastGluingCostHyp_of_perLinkMeanDistance L hNf ha hβ hθ hθτ S Vc U K Ω_seed
      hη hγ hC hPL)
    hq_half hk

end

end Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
