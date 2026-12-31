/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HealingAtEveryOutsideFromACleaningOnABallWhoseRadiusTheFieldChooses4D
import Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
import Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
import Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
import Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D

/-!
# Healing of a block step at every outside from the cleaning bound of its fine weight

Namespace `Aperanton.HealingOfAStepFromTheCleaningBound4D`.

## What it proves

`CleanedWeightLe R W κ c K ρ b B` is THE CLEANING BOUND of a weight `W` on the links based at a
set `B` of sites: when `Y` agrees with `U` off these links and is within the deficit `ε` of the
unit on them, `W U ≤ exp (b #B - κ (c P - K (E + ε #B))) W Y`, `P` the sum of the deficits of the
plaquettes of `U` inside `B`, `E` the sum of the deficits of the links of `U` outside `B` with
the weights `ρ ^ distance`. The gain is linear in the energy inside, of rough and of smooth
places alike.

1. `wilson_cleanedWeightLe`: WILSON'S WEIGHT HAS THE CLEANING BOUND ON EVERY SET OF SITES at its
   own coupling, with `c = 1`, `K = 768 / ρ²`, `b = 0`, for every `0 < ρ ≤ 1`.
2. `linkDeficit_le_cellEnergy`: in the tree gauge every fine link of a cell has a deficit from
   the unit at most `11176` times the energy of the cell plus twice the size of the coarse field
   there; the energy of a cell is the sum of its plaquette deficits and of the deficits of its
   four outgoing coarse links from the corner paths.
3. `stapledBlockKer_le_of_region`: the ratio of the kernel of a step at two fine fields that
   agree off a region and two coarse fields that agree off its active links.
4. `stapledBlockKer_mul_weight_le_of_cleaned`: THE CLEANING OF A STEP ON A BALL OF BLOCKS, FOR
   ANY FINE WEIGHT WITH THE CLEANING BOUND, at any pair of coarse fields that agree off the ball:
   the density at the field against the density at its cleaned copy gains `κ a₀ / 2` times the
   energies of the cells of the ball and loses `κ` times a constant times the energies of the
   cells outside with the weights `ρ ^ distance`, and the size of the coarse fields.
5. `exists_healing_of_cleanedWeight`: HEALING OF A STEP AT EVERY OUTSIDE FOR EVERY FINE WEIGHT
   WITH THE CLEANING BOUND. The depth `k₀`, the exponent `n₀`, the constant `C₀` and the size
   `τ₀` read the group, `c`, `K`, `ρ`, `a₀`, `e₀`, and neither the sharpness `κ`, nor the torus,
   nor the weight. With the coarse field near the unit about the cell `z₀` and a set `S` of links
   that holds the non-tree links of the blocks within the distance `k₀`, the mean over the links
   of `S`, at EVERY value of the other links in the tree gauge, of the event that the cell `z₀`
   has the energy `e₀` is at most `k₀ (C₀ C_K e^b) ^ n₀ exp (- κ a₀ e₀ / 8)`.
6. `exists_healing_wilson`: 5 for Wilson's weight at the coupling `β`, with the ratio
   `a₀ ≤ 1 / 1024` of the sharpness of the kernel to the coupling.

## The row

`oneRung_connectedBadPocket_le` (root 1006) has healing at every outside for Wilson's weight with
the ratio of the sharpnesses at most `1 / (10^17 d²)`, by deleting the links of a connected
pocket, which reads the action as a sum of local nonnegative terms. Root 2761 has healing at
every outside from a pointwise cleaning inequality for the density of the step, as a hypothesis
at every radius. This module proves that inequality for the step from one condition on the fine
weight alone, `CleanedWeightLe`, and proves the condition for Wilson's weight. The condition is
a statement about one weight and names no step, so the weight of a level can carry it.

## The constants at the values the hypotheses force

At `a₀ = 1 / 1024` and `c = 1`, `K = 768 / ρ²`: the loss is `715264 Λ₁` with
`Λ₁ = 1792 a₀ / ρ² + K / ρ` a number of `ρ` alone, AGAINST the gain `a₀ / 2`; the depth `k₀` is
of the order of the logarithm of the volume of the ball times `Λ₁ / a₀`, a number. The prefactor
`(C₀ C_K e^b) ^ n₀` is a power of `1 + a₀ κ` with a fixed exponent when `b` is at most a multiple
of `log κ`, AGAINST `exp (κ a₀ e₀ / 8)`: at a fixed energy `e₀` the bound is below every power of
`1 / κ` for `κ` large; at `e₀` of the size `C log κ / κ`, `C` large, `k₀` grows with `log κ`.

## The controls

With `e₀` above `200 d` the event is empty and the bound is a positive number. With the coarse
field far from the unit at `z₀` the hypothesis on its size fails: the energy of the cell is then
measured from another reference. With `a₀ = 0` the kernel is constant and the gain is zero; the
hypothesis `0 < a₀` excludes it. The set `S` may hold more links than the ball: the links of `S`
off the ball are integrated with the weight itself and carry no loss.

## The field it works towards

The class of the weight of a level (`LevelBounds`, root 2727) and its return through a step: the
share of the rough places of the fine field in an annulus at every value of the field inside and
outside of it. The class carries the periodic arrangements of the cube field through the levels
(`PeriodicArrangementBound`, root 2728), the first of the three statements of the second premise
of the end theorem `complete_of_cold_schedule_and_arrangements_base`.

## Domain of the theorems

1: every group with a unitary representation of characters, every torus. 2, 4, 5, 6: every compact
connected simple Lie group with its carrier, every torus whose fine sides are twice the coarse
ones. 3: every compact second countable group with a representation of dimension at least 1.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D (carrier_ball_mass_ge charPlaq_one_dim)
open Aperanton.KoteckyPreissSymanzikDress4D (cellPlaqFinset card_cellPlaqFinset_le_96)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_self siteInfDist_symm
  siteInfDist_triangle siteInfDist_shiftSite4D_le_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D
  fineBlock4D_blockSite4D regActiveCoarseLinks cellBadStepEvent)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D (concentricBlockBall4D)
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
  (fineBlock4D_shiftSite4D_siteInfDist_le_one)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
  (card_ball_siteInfDist_le)
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D (card_regActiveCoarseLinks_le)
open Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
  (sum_plaq_four_links_eq)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D (stapledPathDeficit
  exp_neg_mul_deficit_le_stapledLinkKer stapledLinkKer_le_poly_mul_exp_deficit
  half_deficit_sub_le_stapledPathDeficit)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D (pairDeficit pairDeficit_nonneg
  pairDeficit_self pairDeficit_triangle pairDeficit_one_left stapledPathDeficit_corner_le
  fineBlock4D_of_mem_cellPlaqFinset)
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D (stapledLinkKer_congr_off_region)
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D (plaquetteHolonomy4D_congr_fourLinks)
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D (plaqFourLinks coarseLinkReads
  plaquetteDeficit_le_of_fourLinkSum stapledPathDeficit_le_of_readSum)
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
  (intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.CleaningOnABallTheFieldChooses4D (exists_collar_depth
  stepSetCondExpectW_forall_rough_le)

namespace Aperanton.HealingOfAStepFromTheCleaningBound4D

noncomputable section

/-! ## Section 1. The distance to a set of sites; the cleaning bound of a weight -/

section Definitions

variable {N : Fin 4 → ℕ}

/-- The sup distance of a site to a finite set of sites (zero for the empty set). -/
def siteDistTo (B : Finset (Site4D N)) (x : Site4D N) : ℕ :=
  sInf {n : ℕ | ∃ y ∈ B, siteInfDist y x = n}

theorem siteDistTo_le {B : Finset (Site4D N)} {y : Site4D N} (hy : y ∈ B) (x : Site4D N) :
    siteDistTo B x ≤ siteInfDist y x :=
  Nat.sInf_le ⟨y, hy, rfl⟩

theorem exists_siteDistTo_eq {B : Finset (Site4D N)} (hB : B.Nonempty) (x : Site4D N) :
    ∃ y ∈ B, siteDistTo B x = siteInfDist y x := by
  obtain ⟨y₀, hy₀⟩ := hB
  obtain ⟨y, hy, h⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ y ∈ B, siteInfDist y x = n})
    ⟨_, y₀, hy₀, rfl⟩
  exact ⟨y, hy, h.symm⟩

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- The deficit of a plaquette of a field. -/
def plaqDef (R : ContUnitaryRep G d) (U : Link4D N → G) (p : Plaquette4D N) : ℝ :=
  (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)

theorem plaqDef_nonneg (R : ContUnitaryRep G d) (U : Link4D N → G) (p : Plaquette4D N) :
    0 ≤ plaqDef R U p := by
  unfold plaqDef
  rw [← pairDeficit_one_left R]
  exact pairDeficit_nonneg R _ _

/-- THE CLEANING BOUND of a weight on the links based at a set `B` of sites: `Y` agrees with `U`
    off these links and is within the deficit `ε` of the unit on them. The weight at `U` is then
    at most the weight at `Y` times the exponential of `b #B`, minus `κ c` times the deficits of
    the plaquettes of `U` inside `B`, plus `κ K` times the deficits of the links of `U` outside
    with the weights `ρ ^ distance` and times `ε #B`. -/
def CleanedWeightLe (R : ContUnitaryRep G d) [∀ μ, NeZero (N μ)] (W : (Link4D N → G) → ℝ)
    (κ c K ρ b : ℝ) (B : Finset (Site4D N)) : Prop :=
  ∀ (ε : ℝ) (U Y : Link4D N → G), 0 ≤ ε → (∀ e : Link4D N, e.1 ∉ B → Y e = U e) →
    (∀ e : Link4D N, e.1 ∈ B → pairDeficit R 1 (Y e) ≤ ε) →
    W U ≤ Real.exp (b * B.card - κ * (c * ∑ p with (∀ e ∈ plaqFourLinks p, e.1 ∈ B),
        plaqDef R U p - K * (∑ e : Link4D N with e.1 ∉ B,
          ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e) + ε * B.card))) * W Y

end Definitions

/-! ## Section 2. Wilson's weight has the cleaning bound on every set of sites -/

section Wilson

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

private lemma sum_insert_le_add {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (a : ι) (s : Finset ι) : ∑ i ∈ insert a s, f i ≤ f a + ∑ i ∈ s, f i := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    linarith [hf a]
  · rw [Finset.sum_insert h]

omit [∀ μ, NeZero (N μ)] in
/-- A sum over the links of a plaquette is at most the sum over its four places. -/
theorem sum_plaqFourLinks_le (f : Link4D N → ℝ) (hf : ∀ e, 0 ≤ f e) (p : Plaquette4D N) :
    ∑ e ∈ plaqFourLinks p, f e ≤ f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2) := by
  unfold plaqFourLinks
  have h1 := sum_insert_le_add f hf (p.1, p.2.1.1)
    {(shiftSite4D p.1 p.2.1.1, p.2.1.2), (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)}
  have h2 := sum_insert_le_add f hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    {(shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)}
  have h3 := sum_insert_le_add f hf (shiftSite4D p.1 p.2.1.2, p.2.1.1) {(p.1, p.2.1.2)}
  rw [Finset.sum_singleton] at h3
  linarith

omit [∀ μ, NeZero (N μ)] in
theorem mem_plaqFourLinks {p : Plaquette4D N} {e : Link4D N} :
    e ∈ plaqFourLinks p ↔ e = (p.1, p.2.1.1) ∨ e = (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
      e = (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ e = (p.1, p.2.1.2) := by
  unfold plaqFourLinks
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem siteInfDist_of_mem_plaqFourLinks (p : Plaquette4D N) {e : Link4D N}
    (he : e ∈ plaqFourLinks p) : siteInfDist p.1 e.1 ≤ 1 := by
  rcases mem_plaqFourLinks.mp he with h | h | h | h
  · rw [h]
    exact (le_of_eq (siteInfDist_self p.1)).trans zero_le_one
  · rw [h]
    exact siteInfDist_shiftSite4D_le_one p.1 _
  · rw [h]
    exact siteInfDist_shiftSite4D_le_one p.1 _
  · rw [h]
    exact (le_of_eq (siteInfDist_self p.1)).trans zero_le_one

/-- **(1) `wilson_cleanedWeightLe`.** WILSON'S WEIGHT HAS THE CLEANING BOUND ON EVERY SET OF
    SITES, at its own coupling, with the constants `c = 1`, `K = 768 / ρ²`, `b = 0`, for every
    `0 < ρ ≤ 1`. -/
theorem wilson_cleanedWeightLe (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (B : Finset (Site4D N)) :
    CleanedWeightLe R (wilsonBoltzmann4D (charPlaq G R) β) β 1 (768 / ρ ^ 2) ρ 0 B := by
  classical
  intro ε U Y hε hYU hYε
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  obtain ⟨g, hg⟩ : ∃ g : Link4D N → ℝ, g = fun e ↦ if e.1 ∈ B then ε else
      ρ ^ siteDistTo B e.1 / ρ ^ 2 * pairDeficit R 1 (U e) := ⟨_, rfl⟩
  have hgin : ∀ e : Link4D N, e.1 ∈ B → g e = ε := fun e he ↦ by
    rw [hg]
    exact ite_eq_left he
  have hgout : ∀ e : Link4D N, e.1 ∉ B →
      g e = ρ ^ siteDistTo B e.1 / ρ ^ 2 * pairDeficit R 1 (U e) := fun e he ↦ by
    rw [hg]
    exact ite_eq_right he
  have hg0 : ∀ e, 0 ≤ g e := fun e ↦ by
    by_cases he : e.1 ∈ B
    · rw [hgin e he]
      exact hε
    · rw [hgout e he]
      exact mul_nonneg (div_nonneg (pow_nonneg hρ0.le _) hρ2.le) (pairDeficit_nonneg R _ _)
  have hone : ∀ q : Plaquette4D N, plaqDef R (fun _ ↦ (1 : G)) q = 0 := fun q ↦ by
    unfold plaqDef plaquetteHolonomy4D
    simp only [mul_one, inv_one]
    rw [charPlaq_one_dim R, sub_self]
  -- one plaquette
  have hplaq : ∀ p : Plaquette4D N, plaqDef R Y p - plaqDef R U p ≤
      32 * (g (p.1, p.2.1.1) + g (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        g (shiftSite4D p.1 p.2.1.2, p.2.1.1) + g (p.1, p.2.1.2)) -
      (if ∀ e ∈ plaqFourLinks p, e.1 ∈ B then plaqDef R U p else 0) := by
    intro p
    have hU0 := plaqDef_nonneg R U p
    have hg4 : 0 ≤ g (p.1, p.2.1.1) + g (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        g (shiftSite4D p.1 p.2.1.2, p.2.1.1) + g (p.1, p.2.1.2) := by
      linarith [hg0 (p.1, p.2.1.1), hg0 (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        hg0 (shiftSite4D p.1 p.2.1.2, p.2.1.1), hg0 (p.1, p.2.1.2)]
    by_cases ht : ∃ e₀ ∈ plaqFourLinks p, e₀.1 ∈ B
    · obtain ⟨e₀, he₀, hB₀⟩ := ht
      have hle : ∀ e ∈ plaqFourLinks p, pairDeficit R 1 (Y e) ≤ g e := by
        intro e he
        by_cases heB : e.1 ∈ B
        · rw [hgin e heB]
          exact hYε e heB
        · rw [hgout e heB, hYU e heB]
          have h1 := siteInfDist_of_mem_plaqFourLinks p he₀
          have h2 := siteInfDist_of_mem_plaqFourLinks p he
          have h3 := siteInfDist_triangle e₀.1 p.1 e.1
          rw [siteInfDist_symm e₀.1 p.1] at h3
          have h4 := siteDistTo_le hB₀ e.1
          have h5 : siteDistTo B e.1 ≤ 2 := by omega
          have h6 : ρ ^ 2 ≤ ρ ^ siteDistTo B e.1 := pow_le_pow_of_le_one hρ0.le hρ1 h5
          have h7 : 1 ≤ ρ ^ siteDistTo B e.1 / ρ ^ 2 := by
            rw [le_div_iff₀ hρ2, one_mul]
            exact h6
          exact le_mul_of_one_le_left (pairDeficit_nonneg R _ _) h7
      have h8 : plaqDef R Y p ≤ (1 + 1) * plaqDef R (fun _ ↦ (1 : G)) p +
          (1 + 1) * (16 * ∑ e ∈ plaqFourLinks p, pairDeficit R 1 (Y e)) :=
        plaquetteDeficit_le_of_fourLinkSum R one_pos (one_mul 1) Y (fun _ ↦ (1 : G)) p
      have h9 := (Finset.sum_le_sum hle).trans (sum_plaqFourLinks_le g hg0 p)
      rw [hone p] at h8
      by_cases hin : ∀ e ∈ plaqFourLinks p, e.1 ∈ B
      · rw [ite_eq_left hin]
        linarith
      · rw [ite_eq_right hin]
        linarith
    · have hno : ∀ e ∈ plaqFourLinks p, e.1 ∉ B := fun e he hB ↦ ht ⟨e, he, hB⟩
      have m1 : (p.1, p.2.1.1) ∈ plaqFourLinks p := mem_plaqFourLinks.mpr (Or.inl rfl)
      have m2 : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ plaqFourLinks p :=
        mem_plaqFourLinks.mpr (Or.inr (Or.inl rfl))
      have m3 : (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ plaqFourLinks p :=
        mem_plaqFourLinks.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have m4 : (p.1, p.2.1.2) ∈ plaqFourLinks p :=
        mem_plaqFourLinks.mpr (Or.inr (Or.inr (Or.inr rfl)))
      have heq : plaquetteHolonomy4D Y p = plaquetteHolonomy4D U p :=
        plaquetteHolonomy4D_congr_fourLinks p (hYU _ (hno _ m1)) (hYU _ (hno _ m2))
          (hYU _ (hno _ m3)) (hYU _ (hno _ m4))
      have hin : ¬ ∀ e ∈ plaqFourLinks p, e.1 ∈ B := fun h ↦ hno _ m1 (h _ m1)
      rw [ite_eq_right hin]
      unfold plaqDef
      rw [heq]
      linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (Plaquette4D N))) ↦ hplaq p
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_plaq_four_links_eq g, ← Finset.sum_filter] at hsum
  -- the sum of the bounds of the links
  have hcard : ((Finset.univ.filter fun e : Link4D N ↦ e.1 ∈ B).card : ℝ) = B.card * 4 := by
    have h1 : (Finset.univ.filter fun e : Link4D N ↦ e.1 ∈ B) =
        B ×ˢ (Finset.univ : Finset (Fin 4)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hgs : ∑ e, g e = B.card * 4 * ε + 1 / ρ ^ 2 *
      ∑ e : Link4D N with e.1 ∉ B, ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Link4D N ↦ e.1 ∈ B)]
    congr 1
    · rw [Finset.sum_congr rfl fun e he ↦ hgin e (Finset.mem_filter.mp he).2,
        Finset.sum_const, nsmul_eq_mul, hcard]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [hgout e (Finset.mem_filter.mp he).2]
      ring
  have hS0 : 0 ≤ ∑ e : Link4D N with e.1 ∉ B, ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e) :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (pow_nonneg hρ0.le _) (pairDeficit_nonneg R _ _)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S =
      ∑ e : Link4D N with e.1 ∉ B, ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ p with (∀ e ∈ plaqFourLinks p, e.1 ∈ B), plaqDef R U p :=
    ⟨_, rfl⟩
  rw [hgs, ← hS, ← hP] at hsum
  rw [← hS] at hS0
  have hinv : 1 ≤ 1 / ρ ^ 2 := by
    rw [le_div_iff₀ hρ2, one_mul]
    exact pow_le_one₀ hρ0.le hρ1
  have hB0 : (0 : ℝ) ≤ B.card * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hkey : ∑ p, plaqDef R Y p - ∑ p, plaqDef R U p ≤
      -(1 * P - 768 / ρ ^ 2 * (S + ε * B.card)) := by
    have h1 : (768 : ℝ) / ρ ^ 2 * (S + ε * B.card) =
        768 * (1 / ρ ^ 2 * S) + 768 * (1 / ρ ^ 2 * (B.card * ε)) := by ring
    have h2 : (B.card : ℝ) * ε ≤ 1 / ρ ^ 2 * (B.card * ε) := le_mul_of_one_le_left hB0 hinv
    have h3 : 0 ≤ 1 / ρ ^ 2 * S := mul_nonneg (by positivity) hS0
    rw [h1]
    linarith
  have hs : ∑ p : Plaquette4D N, charPlaq G R (plaquetteHolonomy4D U p) -
      ∑ p : Plaquette4D N, charPlaq G R (plaquetteHolonomy4D Y p) =
      ∑ p, plaqDef R Y p - ∑ p, plaqDef R U p := by
    unfold plaqDef
    simp only [Finset.sum_sub_distrib]
    ring
  rw [← hS, ← hP]
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h4 := mul_le_mul_of_nonneg_left (hs.trans_le hkey) hβ
  linarith

end Wilson

/-! ## Section 3. The energy of a cell of a block step; the links of a field in the tree gauge -/

section Cells

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- THE ENERGY OF A CELL of a block step: the deficits of the plaquettes of the fine field based
    in the cell and the deficits of the four outgoing coarse links from the corner paths. -/
def cellEnergy (R : ContUnitaryRep G d) (Vc : Link4D Nc → G) (z : Site4D Nc)
    (U : Link4D Nf → G) : ℝ :=
  ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q +
    ∑ μ : Fin 4, pairDeficit R (longTwoStep U (dblSite4D z) μ) (Vc (z, μ))

/-- The deficits of the four outgoing coarse links of a cell from the unit. -/
def coarseSize (R : ContUnitaryRep G d) (Vc : Link4D Nc → G) (z : Site4D Nc) : ℝ :=
  ∑ μ : Fin 4, pairDeficit R 1 (Vc (z, μ))

theorem cellEnergy_nonneg (R : ContUnitaryRep G d) (Vc : Link4D Nc → G) (z : Site4D Nc)
    (U : Link4D Nf → G) : 0 ≤ cellEnergy R Vc z U :=
  add_nonneg (Finset.sum_nonneg fun q _ ↦ plaqDef_nonneg R U q)
    (Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg R _ _)

omit [∀ μ, NeZero (Nc μ)] in
theorem coarseSize_nonneg (R : ContUnitaryRep G d) (Vc : Link4D Nc → G) (z : Site4D Nc) :
    0 ≤ coarseSize R Vc z :=
  Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg R _ _

end Cells

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (Nf μ)] in
/-- The energy of a cell is at most `200 d`. -/
theorem cellEnergy_le {d : ℕ} (R : ContUnitaryRep G d) (Vc : Link4D Nc → G) (z : Site4D Nc)
    (U : Link4D Nf → G) : cellEnergy R Vc z U ≤ 200 * d := by
  have hpd : ∀ g h : G, pairDeficit R g h ≤ 2 * d := fun g h ↦ by
    have h1 := (abs_le.mp (abs_charPlaq_le_dim G R (g⁻¹ * h))).1
    unfold pairDeficit
    linarith
  have h1 : ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q ≤ 96 * (2 * d) := by
    calc ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q
        ≤ ∑ _q ∈ cellPlaqFinset (Nf := Nf) z, (2 * d : ℝ) :=
          Finset.sum_le_sum fun q _ ↦ by
            unfold plaqDef
            rw [← pairDeficit_one_left R]
            exact hpd _ _
      _ = ((cellPlaqFinset (Nf := Nf) z).card : ℝ) * (2 * d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 96 * (2 * d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_cellPlaqFinset_le_96 (Nf := Nf) z
  have h2 : ∑ μ : Fin 4, pairDeficit R (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)) ≤
      4 * (2 * d) := by
    refine (Finset.sum_le_sum fun μ _ ↦ hpd _ _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  unfold cellEnergy
  linarith

omit [T2Space G] [CompactSpace G] in
theorem measurable_cellEnergy {d : ℕ} (R : ContUnitaryRep G d) (Vc : Link4D Nc → G)
    (z : Site4D Nc) : Measurable (cellEnergy (Nf := Nf) R Vc z) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have h1 : ∀ q : Plaquette4D Nf, Continuous fun U : Link4D Nf → G ↦ plaqDef R U q := fun q ↦ by
    unfold plaqDef
    exact continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G q))
  have h2 : ∀ μ : Fin 4, Continuous fun U : Link4D Nf → G ↦
      pairDeficit R (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)) := fun μ ↦ by
    have h4 : Continuous fun U : Link4D Nf → G ↦
        (longTwoStep U (dblSite4D z) μ)⁻¹ * Vc (z, μ) := by
      unfold longTwoStep
      fun_prop
    unfold pairDeficit
    exact continuous_const.sub (hs.comp h4)
  have h3 : Continuous (cellEnergy (Nf := Nf) R Vc z) := by
    unfold cellEnergy
    exact (continuous_finsetSum _ fun q _ ↦ h1 q).add (continuous_finsetSum _ fun μ _ ↦ h2 μ)
  exact h3.measurable

/-- **(2) `linkDeficit_le_cellEnergy`.** THE LINKS OF A FIELD IN THE TREE GAUGE: every link based
    in a cell has a deficit from the unit at most `11176` times the energy of the cell plus twice
    the size of the coarse field at the cell. -/
theorem linkDeficit_le_cellEnergy (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Vc : Link4D Nc → G} {U : Link4D Nf → G}
    (hU : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1) (e : Link4D Nf) :
    pairDeficit L.carrier.rep 1 (U e) ≤
      11176 * cellEnergy L.carrier.rep Vc (fineBlock4D hNf e.1) U +
        2 * coarseSize L.carrier.rep Vc (fineBlock4D hNf e.1) := by
  obtain ⟨z, hz⟩ : ∃ z : Site4D Nc, z = fineBlock4D hNf e.1 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Fin 4 → Bool, blockSite4D (Nf := Nf) z η = e.1 :=
    ⟨((blockSiteEquiv hNf).symm e.1).2, by
      rw [hz]
      exact (blockSiteEquiv hNf).apply_symm_apply e.1⟩
  rw [← hz]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef L.carrier.rep U q :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ μ : Fin 4,
      pairDeficit L.carrier.rep (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Finset.sum_nonneg fun q _ ↦ plaqDef_nonneg _ U q
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg _ _ _
  have hE : cellEnergy L.carrier.rep Vc z U = P + Q := by
    rw [hP, hQ]
    rfl
  have hS0 := coarseSize_nonneg L.carrier.rep Vc z
  rw [hE]
  refine le_of_forall_pos_le_add fun t ht ↦ ?_
  have ht' : 0 < t / 11184 := by positivity
  have hgood : (Vc, U) ∉ cellBadStepEvent L hNf (P + t / 11184) (Q + t / 11184) z := by
    rintro (⟨q, hq, h⟩ | ⟨μ, h⟩)
    · have h1 : plaqDef L.carrier.rep U q ≤ P := by
        rw [hP]
        exact Finset.single_le_sum (f := fun q ↦ plaqDef L.carrier.rep U q)
          (fun q _ ↦ plaqDef_nonneg _ U q) hq
      have h2 : P + t / 11184 ≤ plaqDef L.carrier.rep U q := h
      linarith
    · have h1 : pairDeficit L.carrier.rep (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)) ≤ Q := by
        rw [hQ]
        exact Finset.single_le_sum
          (f := fun μ ↦ pairDeficit L.carrier.rep (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)))
          (fun _ _ ↦ pairDeficit_nonneg _ _ _) (Finset.mem_univ μ)
      have h2 : Q + t / 11184 ≤
          pairDeficit L.carrier.rep (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)) := h
      linarith
  obtain ⟨hin, hout⟩ := intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent L hNf
    (add_nonneg hP0 ht'.le) hU hgood
  have he : e = (blockSite4D (Nf := Nf) z η, e.2) := Prod.ext hη.symm rfl
  cases hb : η e.2 with
  | false =>
    have h1 := hin η e.2 hb
    rw [← he] at h1
    linarith
  | true =>
    have h1 := hout η e.2 hb
    rw [← he] at h1
    have h2 := pairDeficit_triangle L.carrier.rep 1 (Vc (z, e.2)) (U e)
    have h3 : pairDeficit L.carrier.rep 1 (Vc (z, e.2)) ≤ coarseSize L.carrier.rep Vc z :=
      Finset.single_le_sum (f := fun μ ↦ pairDeficit L.carrier.rep 1 (Vc (z, μ)))
        (fun _ _ ↦ pairDeficit_nonneg _ _ _) (Finset.mem_univ e.2)
    linarith

/-! ## Section 4. The kernel of a step at two fine fields and two coarse fields -/

/-- **(3) `stapledBlockKer_le_of_region`.** Two fine fields that agree off the blocks of `Λ` and
    two coarse fields that agree off its active links: the ratio of the kernels, with a lower
    bound `x ℓ` of the gain of every active link. -/
theorem stapledBlockKer_le_of_region {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (Λ : Finset (Site4D Nc))
    {U Y : Link4D Nf → G} (hUY : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → U e = Y e)
    {V₁ V₂ : Link4D Nc → G} (hV : ∀ ℓ ∉ regActiveCoarseLinks Nc Λ, V₁ ℓ = V₂ ℓ)
    (x : Link4D Nc → ℝ) (hx : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∃ v₀ : G,
      x ℓ ≤ stapledPathDeficit R U ℓ (V₁ ℓ) - stapledPathDeficit R U ℓ v₀) :
    stapledBlockKer G (charPlaq G R) a U V₁ ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp (a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (stapledPathDeficit R Y ℓ (V₂ ℓ) - x ℓ)) *
        stapledBlockKer G (charPlaq G R) a Y V₂ := by
  classical
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  have hCK0 : 0 ≤ CK := by rw [hCK]; positivity
  rw [← hCK]
  obtain ⟨r, hr⟩ : ∃ r : Link4D Nc → ℝ, r = fun ℓ ↦ if ℓ ∈ regActiveCoarseLinks Nc Λ then
      CK * Real.exp (a * (stapledPathDeficit R Y ℓ (V₂ ℓ) - x ℓ)) else 1 := ⟨_, rfl⟩
  have hlink : ∀ ℓ : Link4D Nc, stapledLinkKer G (charPlaq G R) a U ℓ (V₁ ℓ) ≤
      r ℓ * stapledLinkKer G (charPlaq G R) a Y ℓ (V₂ ℓ) := fun ℓ ↦ by
    by_cases hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ
    · obtain ⟨v₀, hv₀⟩ := hx ℓ hℓ
      have hup := stapledLinkKer_le_poly_mul_exp_deficit G R hd a U ℓ (V₁ ℓ) v₀
      rw [abs_of_nonneg ha, ← hCK] at hup
      have hlo := exp_neg_mul_deficit_le_stapledLinkKer G R ha Y ℓ (V₂ ℓ)
      have h1 : 1 ≤ Real.exp (a * stapledPathDeficit R Y ℓ (V₂ ℓ)) *
          stapledLinkKer G (charPlaq G R) a Y ℓ (V₂ ℓ) :=
        calc (1 : ℝ) = Real.exp (a * stapledPathDeficit R Y ℓ (V₂ ℓ)) *
              Real.exp (-a * stapledPathDeficit R Y ℓ (V₂ ℓ)) := by
              rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
      have hrℓ : r ℓ = CK * Real.exp (a * (stapledPathDeficit R Y ℓ (V₂ ℓ) - x ℓ)) := by
        rw [hr]
        exact ite_eq_left hℓ
      have h2 : Real.exp (-a * (stapledPathDeficit R U ℓ (V₁ ℓ) - stapledPathDeficit R U ℓ v₀)) ≤
          Real.exp (-(a * x ℓ)) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hv₀ ha
        linarith
      calc stapledLinkKer G (charPlaq G R) a U ℓ (V₁ ℓ) ≤ CK * Real.exp (-(a * x ℓ)) :=
            hup.trans (mul_le_mul_of_nonneg_left h2 hCK0)
        _ = CK * Real.exp (-(a * x ℓ)) * 1 := (mul_one _).symm
        _ ≤ CK * Real.exp (-(a * x ℓ)) * (Real.exp (a * stapledPathDeficit R Y ℓ (V₂ ℓ)) *
              stapledLinkKer G (charPlaq G R) a Y ℓ (V₂ ℓ)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hCK0 (Real.exp_pos _).le)
        _ = r ℓ * stapledLinkKer G (charPlaq G R) a Y ℓ (V₂ ℓ) := by
            have h3 : Real.exp (a * (stapledPathDeficit R Y ℓ (V₂ ℓ) - x ℓ)) =
                Real.exp (-(a * x ℓ)) * Real.exp (a * stapledPathDeficit R Y ℓ (V₂ ℓ)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [hrℓ, h3]
            ring
    · have hrℓ : r ℓ = 1 := by
        rw [hr]
        exact ite_eq_right hℓ
      rw [hrℓ, one_mul, hV ℓ hℓ]
      exact le_of_eq (stapledLinkKer_congr_off_region G hNf (charPlaq G R) a Λ hUY hℓ (V₂ ℓ))
  have hprod : ∏ ℓ : Link4D Nc, r ℓ = CK ^ (regActiveCoarseLinks Nc Λ).card *
      Real.exp (a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (stapledPathDeficit R Y ℓ (V₂ ℓ) - x ℓ)) := by
    rw [hr, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.mul_sum, Real.exp_sum]
  rw [← hprod]
  unfold stapledBlockKer
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun ℓ _ ↦ (stapledLinkKer_pos G hs a U ℓ (V₁ ℓ)).le)
    fun ℓ _ ↦ hlink ℓ

/-! ## Section 5. Counting by the blocks -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The sum over the fine links of a function of their block. -/
theorem sum_links_comp_fineBlock (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (F : Site4D Nc → ℝ) :
    ∑ e : Link4D Nf, F (fineBlock4D hNf e.1) = 64 * ∑ z, F z := by
  have h1 : ∑ y : Site4D Nf, F (fineBlock4D hNf y) = 16 * ∑ z, F z := by
    rw [← Equiv.sum_comp (blockSiteEquiv (Nc := Nc) (Nf := Nf) hNf)
      (fun y ↦ F (fineBlock4D hNf y)), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h2 : ∀ ξ : Fin 4 → Bool, F (fineBlock4D hNf (blockSiteEquiv hNf (z, ξ))) = F z :=
      fun ξ ↦ congrArg F (fineBlock4D_blockSite4D hNf z ξ)
    rw [Finset.sum_congr rfl fun ξ _ ↦ h2 ξ, Finset.sum_const, nsmul_eq_mul]
    congr 1
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, h1]
  push_cast
  ring

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The active coarse links of a region read a fine link at most eight times. -/
theorem sum_active_reads_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (f : Link4D Nf → ℝ) (hf : ∀ e, 0 ≤ f e) (T : Finset (Link4D Nf))
    (hT : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ e ∈ coarseLinkReads hNf ℓ, e ∈ T) :
    ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ coarseLinkReads hNf ℓ, f e ≤ 8 * ∑ e ∈ T, f e := by
  classical
  calc ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ coarseLinkReads hNf ℓ, f e
      = ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, ∑ e ∈ T,
          (if e ∈ coarseLinkReads hNf ℓ then f e else 0) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr fun e he ↦ hT ℓ hℓ e he]
    _ = ∑ e ∈ T, ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (if e ∈ coarseLinkReads hNf ℓ then f e else 0) := Finset.sum_comm
    _ ≤ ∑ e ∈ T, 8 * f e := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hf e)
        have h1 : ((regActiveCoarseLinks Nc Λ).filter fun ℓ ↦ e ∈ coarseLinkReads hNf ℓ) ⊆
            regActiveCoarseLinks Nc {fineBlock4D hNf e.1} := by
          intro ℓ hℓ
          have h2 := (Finset.mem_filter.mp hℓ).2
          unfold coarseLinkReads at h2
          obtain ⟨-, h3, -⟩ := Finset.mem_filter.mp h2
          unfold regActiveCoarseLinks
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases h3 with h | h
          · exact Or.inl (Finset.mem_singleton.mpr h.symm)
          · exact Or.inr (Finset.mem_singleton.mpr h.symm)
        have h4 := (Finset.card_le_card h1).trans
          (card_regActiveCoarseLinks_le Nc {fineBlock4D hNf e.1})
        rw [Finset.card_singleton] at h4
        exact_mod_cast h4
    _ = 8 * ∑ e ∈ T, f e := (Finset.mul_sum _ _ _).symm

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The plaquettes based in the cells of a finite set are disjoint. -/
theorem sum_cells_eq_sum_biUnion (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (F : Plaquette4D Nf → ℝ) :
    ∑ z ∈ Λ, ∑ q ∈ cellPlaqFinset (Nf := Nf) z, F q =
      ∑ q ∈ Λ.biUnion (fun z ↦ cellPlaqFinset (Nf := Nf) z), F q := by
  refine (Finset.sum_biUnion ?_).symm
  intro z _ z' _ hne
  exact Finset.disjoint_left.mpr fun q hq hq' ↦ hne
    ((fineBlock4D_of_mem_cellPlaqFinset hNf hq).symm.trans
      (fineBlock4D_of_mem_cellPlaqFinset hNf hq'))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The mean path deficit of a coarse value at a field, from the deficits of the links read. -/
theorem stapledPathDeficit_le_unit {d : ℕ} (R : ContUnitaryRep G d)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledPathDeficit R Y ℓ v ≤ 2 * pairDeficit R 1 v +
      224 * ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R 1 (Y e) := by
  have h1 := stapledPathDeficit_le_of_readSum R hNf one_pos (one_mul 1) Y (fun _ ↦ (1 : G)) ℓ v
  have h2 : stapledPathDeficit R (fun _ : Link4D Nf ↦ (1 : G)) ℓ v = pairDeficit R 1 v := by
    unfold stapledPathDeficit pairDeficit
    have h3 : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        stapledPathHolonomy (fun _ : Link4D Nf ↦ (1 : G)) ℓ η σ = 1 := fun η σ ↦
      stapledPathHolonomy_one ℓ η σ
    have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    simp only [h3, Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
      nsmul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  linarith

/-! ## Section 6. The cleaning of a step on a ball of blocks -/

/-- The fine sites in the blocks of a finite set. -/
def blockSites (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Finset (Site4D Nf) :=
  Finset.univ.filter fun y : Site4D Nf ↦ fineBlock4D hNf y ∈ Λ

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem mem_blockSites {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {y : Site4D Nf} : y ∈ blockSites hNf Λ ↔ fineBlock4D hNf y ∈ Λ := by
  unfold blockSites
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ y, h⟩⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem card_blockSites (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    (blockSites (Nf := Nf) hNf Λ).card = 16 * Λ.card := by
  have hbool : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hmap : Finset.map (blockSiteEquiv hNf).toEmbedding
      (Λ ×ˢ (Finset.univ : Finset (Fin 4 → Bool))) = blockSites (Nf := Nf) hNf Λ := by
    ext y
    rw [Finset.mem_map, mem_blockSites]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : fineBlock4D hNf (blockSiteEquiv hNf p) = p.1 := fineBlock4D_blockSite4D hNf p.1 p.2
      rw [Equiv.toEmbedding_apply, h1]
      exact (Finset.mem_product.mp hp).1
    · intro hy
      exact ⟨(blockSiteEquiv hNf).symm y, Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩,
        (blockSiteEquiv hNf).apply_symm_apply y⟩
  rw [← hmap, Finset.card_map, Finset.card_product, Finset.card_univ, hbool, mul_comm]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (Nf μ)] in
theorem mem_ball {z₀ z : Site4D Nc} {n : ℕ} :
    z ∈ concentricBlockBall4D z₀ n ↔ siteInfDist z₀ z ≤ n := by
  unfold concentricBlockBall4D
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ z, h⟩⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The fine distance from a ball of blocks is at least the coarse one. -/
theorem le_siteDistTo_blockSites (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    {x : Site4D Nf} (hx : n < siteInfDist z₀ (fineBlock4D hNf x)) :
    siteInfDist z₀ (fineBlock4D hNf x) - n ≤
      siteDistTo (blockSites hNf (concentricBlockBall4D z₀ n)) x := by
  have hne : (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ n)).Nonempty :=
    ⟨blockSite4D z₀ (fun _ ↦ false), mem_blockSites.mpr (by
      rw [fineBlock4D_blockSite4D]
      exact mem_ball.mpr (by rw [siteInfDist_self]; exact Nat.zero_le _))⟩
  obtain ⟨y, hy, h⟩ := exists_siteDistTo_eq hne x
  have h1 := mem_ball.mp (mem_blockSites.mp hy)
  have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf y x
  have h3 := siteInfDist_triangle z₀ (fineBlock4D hNf y) (fineBlock4D hNf x)
  rw [h]
  omega

/-- **(4) `stapledBlockKer_mul_weight_le_of_cleaned`.** THE CLEANING OF A STEP ON A BALL OF
    BLOCKS, FOR ANY FINE WEIGHT WITH THE CLEANING BOUND. `U` is in the tree gauge, `Y` agrees with
    `U` off the non-tree links of the blocks within the distance `n + 1` of `z₀` and is within
    the deficit `ε` of the unit there; the coarse fields `V₁`, `V₂` agree off the active links of
    these blocks. The density of the step at `(U, V₁)` is at most the density at `(Y, V₂)` times
    the exponential of: minus `κ a₀ / 2` times the energies of the cells within the distance `n`,
    plus `κ` times a constant times the energies of the cells outside with the weights
    `ρ ^ distance`, and the terms of the size of the coarse fields, of `ε` and of `b`. -/
theorem stapledBlockKer_mul_weight_le_of_cleaned (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {κ c K ρ b a₀ : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha₀ : 0 ≤ a₀) (hac : 1024 * a₀ ≤ c)
    {W : (Link4D Nf → G) → ℝ} (hWpos : ∀ U, 0 < W U) (z₀ : Site4D Nc) (n : ℕ)
    (hWB : CleanedWeightLe L.carrier.rep W κ c K ρ b
      (blockSites hNf (concentricBlockBall4D z₀ (n + 1)))) {ε : ℝ} (hε : 0 ≤ ε)
    {U Y : Link4D Nf → G} (hU : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1)
    (hYU : ∀ e, ¬ regNonTreeLinkSet hNf (concentricBlockBall4D z₀ (n + 1)) e → Y e = U e)
    (hYε : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ (n + 1)) e →
      pairDeficit L.carrier.rep 1 (Y e) ≤ ε)
    {V₁ V₂ : Link4D Nc → G}
    (hV : ∀ ℓ ∉ regActiveCoarseLinks Nc (concentricBlockBall4D z₀ (n + 1)), V₁ ℓ = V₂ ℓ) :
    stapledBlockKer G L.carrier.wilsonPlaq (a₀ * κ) U V₁ * W U ≤
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * κ)) ^ (L.repDim * (L.repDim * 2))) ^
          (regActiveCoarseLinks Nc (concentricBlockBall4D z₀ (n + 1))).card *
        Real.exp (b * (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (n + 1))).card +
          κ * (1792 * a₀ / ρ ^ 2 + K / ρ) *
            (128 * ∑ z, ρ ^ (siteInfDist z₀ z - n) * coarseSize L.carrier.rep V₁ z +
              ∑ z, ρ ^ (siteInfDist z₀ z - n) * coarseSize L.carrier.rep V₂ z +
              4 * (ε * (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (n + 1))).card)) -
          κ * (a₀ / 2 * ∑ z with siteInfDist z₀ z ≤ n, cellEnergy L.carrier.rep V₁ z U -
            715264 * (1792 * a₀ / ρ ^ 2 + K / ρ) * ∑ z with n < siteInfDist z₀ z,
              ρ ^ (siteInfDist z₀ z - n) * cellEnergy L.carrier.rep V₁ z U)) *
        (stapledBlockKer G L.carrier.wilsonPlaq (a₀ * κ) Y V₂ * W Y) := by
  classical
  have hd : 1 ≤ L.repDim := le_trans (by norm_num) L.hrepDim
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  have ha : 0 ≤ a₀ * κ := mul_nonneg ha₀ hκ
  obtain ⟨R, hR⟩ : ∃ R : ContUnitaryRep G L.repDim, R = L.carrier.rep := ⟨_, rfl⟩
  have hsR : L.carrier.wilsonPlaq = charPlaq G R := by rw [hR]; rfl
  rw [hsR]
  rw [← hR] at hWB hYε ⊢
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (Site4D Nc), Λ = concentricBlockBall4D z₀ (n + 1) := ⟨_, rfl⟩
  rw [← hΛ] at hWB hYU hYε hV ⊢
  have hmemΛ : ∀ z, z ∈ Λ ↔ siteInfDist z₀ z ≤ n + 1 := fun z ↦ by rw [hΛ]; exact mem_ball
  obtain ⟨A, hA⟩ : ∃ A : Finset (Link4D Nc), A = regActiveCoarseLinks Nc Λ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Site4D Nf), B = blockSites hNf Λ := ⟨_, rfl⟩
  rw [← hB] at hWB ⊢
  have hmemB : ∀ y : Site4D Nf, y ∈ B ↔ fineBlock4D hNf y ∈ Λ := fun y ↦ by
    rw [hB]
    exact mem_blockSites
  have hcB : (B.card : ℝ) = 16 * Λ.card := by
    rw [hB, card_blockSites]
    push_cast
    ring
  have hadj : ∀ (z : Site4D Nc) (μ : Fin 4), siteInfDist z (shiftSite4D z μ) ≤ 1 := fun z μ ↦
    siteInfDist_shiftSite4D_le_one z μ
  -- the sizes of the links of `U` by the blocks
  obtain ⟨h, hh⟩ : ∃ h : Site4D Nc → ℝ, h = fun z ↦
      11176 * cellEnergy R V₁ z U + 2 * coarseSize R V₁ z := ⟨_, rfl⟩
  have hh0 : ∀ z, 0 ≤ h z := fun z ↦ by
    rw [hh]
    exact add_nonneg (mul_nonneg (by norm_num) (cellEnergy_nonneg R V₁ z U))
      (mul_nonneg (by norm_num) (coarseSize_nonneg R V₁ z))
  have hlk : ∀ e : Link4D Nf, pairDeficit R 1 (U e) ≤ h (fineBlock4D hNf e.1) := fun e ↦ by
    rw [hh, hR]
    exact linkDeficit_le_cellEnergy L hNf hU e
  have hYin : ∀ e : Link4D Nf, e.1 ∈ B → pairDeficit R 1 (Y e) ≤ ε := fun e he ↦ by
    by_cases ht : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [hYU e fun hc ↦ hc.1 ht, hU e ht, pairDeficit_self]
      exact hε
    · exact hYε e ⟨ht, (hmemB e.1).mp he⟩
  have hYout : ∀ e : Link4D Nf, e.1 ∉ B → Y e = U e := fun e he ↦
    hYU e fun hc ↦ he ((hmemB e.1).mpr hc.2)
  -- the weighted sum outside
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ z, (if n + 1 < siteInfDist z₀ z then
      ρ ^ (siteInfDist z₀ z - n) * h z else 0) := ⟨_, rfl⟩
  have hH0 : ∀ z, 0 ≤ (if n + 1 < siteInfDist z₀ z then
      ρ ^ (siteInfDist z₀ z - n) * h z else 0) := fun z ↦ by
    by_cases hz : n + 1 < siteInfDist z₀ z
    · rw [ite_eq_left hz]
      exact mul_nonneg (pow_nonneg hρ0.le _) (hh0 z)
    · rw [ite_eq_right hz]
  -- the bound of the weight
  have hWle := hWB ε U Y hε hYout hYin
  -- the bound of the kernel
  obtain ⟨x, hx⟩ : ∃ x : Link4D Nc → ℝ, x = fun ℓ ↦ if siteInfDist z₀ ℓ.1 ≤ n then
      pairDeficit R (longTwoStep U (dblSite4D ℓ.1) ℓ.2) (V₁ ℓ) / 2 -
        128 * ∑ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1, plaqDef R U q else 0 := ⟨_, rfl⟩
  have hxA : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∃ v₀ : G,
      x ℓ ≤ stapledPathDeficit R U ℓ (V₁ ℓ) - stapledPathDeficit R U ℓ v₀ := fun ℓ _ ↦ by
    by_cases hz : siteInfDist z₀ ℓ.1 ≤ n
    · refine ⟨longTwoStep U (dblSite4D ℓ.1) ℓ.2, ?_⟩
      have e1 : x ℓ = pairDeficit R (longTwoStep U (dblSite4D ℓ.1) ℓ.2) (V₁ ℓ) / 2 -
          128 * ∑ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1, plaqDef R U q := by
        rw [hx]
        exact ite_eq_left hz
      have hP0 : 0 ≤ ∑ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1, plaqDef R U q :=
        Finset.sum_nonneg fun q _ ↦ plaqDef_nonneg R U q
      have h1 : pairDeficit R (longTwoStep U (dblSite4D ℓ.1) ℓ.2) (V₁ ℓ) / 2 -
          stapledPathDeficit R U ℓ (longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤
          stapledPathDeficit R U ℓ (V₁ ℓ) :=
        half_deficit_sub_le_stapledPathDeficit G R U ℓ (V₁ ℓ) _
      have h2 := stapledPathDeficit_corner_le R hNf hP0 ℓ fun q hq ↦
        Finset.single_le_sum (f := fun q ↦ plaqDef R U q) (fun q _ ↦ plaqDef_nonneg R U q) hq
      rw [e1]
      linarith
    · refine ⟨V₁ ℓ, ?_⟩
      rw [sub_self, hx]
      exact (ite_eq_right hz).le
  have hKer := stapledBlockKer_le_of_region R hd hNf ha Λ
    (fun e he ↦ (hYout e fun hc ↦ he ((hmemB e.1).mp hc)).symm) hV x hxA
  rw [← hA] at hKer hV ⊢
  -- the sum of the gains
  have hxsum : ∑ ℓ ∈ A, x ℓ = ∑ z with siteInfDist z₀ z ≤ n,
      (1 / 2 * ∑ μ : Fin 4, pairDeficit R (longTwoStep U (dblSite4D z) μ) (V₁ (z, μ)) -
        512 * ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q) := by
    have h1 : ∑ ℓ ∈ A, x ℓ = ∑ ℓ, x ℓ := by
      refine Finset.sum_subset (Finset.subset_univ A) fun ℓ _ hℓ ↦ ?_
      rw [hx]
      refine ite_eq_right fun hz ↦ hℓ ?_
      rw [hA]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl ((hmemΛ ℓ.1).mpr (by omega))⟩
    rw [h1, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hx]
    dsimp only
    by_cases hz : siteInfDist z₀ z ≤ n
    · simp only [hz, ite_true]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div]
      push_cast
      ring
    · simp only [hz, ite_false, Finset.sum_const_zero]
  -- the links read by the active links
  obtain ⟨T, hT⟩ : ∃ T : Finset (Link4D Nf), T = Finset.univ.filter fun e ↦
      siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 2 := ⟨_, rfl⟩
  have hAball : ∀ ℓ ∈ A, siteInfDist z₀ ℓ.1 ≤ n + 2 ∧
      siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) ≤ n + 2 := fun ℓ hℓ ↦ by
    rw [hA] at hℓ
    have h1 := hadj ℓ.1 ℓ.2
    have h2 := siteInfDist_triangle z₀ ℓ.1 (shiftSite4D ℓ.1 ℓ.2)
    have h3 := siteInfDist_triangle z₀ (shiftSite4D ℓ.1 ℓ.2) ℓ.1
    rw [siteInfDist_symm (shiftSite4D ℓ.1 ℓ.2) ℓ.1] at h3
    rcases (Finset.mem_filter.mp hℓ).2 with h4 | h4
    · have h5 := (hmemΛ _).mp h4
      omega
    · have h5 := (hmemΛ _).mp h4
      omega
  have hreads : ∑ ℓ ∈ A, ∑ e ∈ coarseLinkReads hNf ℓ, pairDeficit R 1 (Y e) ≤
      8 * ∑ e ∈ T, pairDeficit R 1 (Y e) := by
    rw [hA]
    refine sum_active_reads_le hNf Λ (fun e ↦ pairDeficit R 1 (Y e))
      (fun e ↦ pairDeficit_nonneg R _ _) T fun ℓ hℓ e he ↦ ?_
    rw [← hA] at hℓ
    have h1 := hAball ℓ hℓ
    unfold coarseLinkReads at he
    obtain ⟨-, h2, -⟩ := Finset.mem_filter.mp he
    rw [hT]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
    rcases h2 with h3 | h3
    · rw [h3]
      exact h1.1
    · rw [h3]
      exact h1.2
  have hcardΛ : ∑ z, (if siteInfDist z₀ z ≤ n + 1 then ε else 0) = Λ.card * ε := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hΛ]
    rfl
  have hTsum : ∑ e ∈ T, pairDeficit R 1 (Y e) ≤ 4 * (ε * B.card) + 64 * (1 / ρ ^ 2 * H) := by
    obtain ⟨F, hF⟩ : ∃ F : Site4D Nc → ℝ, F = fun z ↦
        (if siteInfDist z₀ z ≤ n + 1 then ε else 0) + 1 / ρ ^ 2 *
          (if n + 1 < siteInfDist z₀ z then ρ ^ (siteInfDist z₀ z - n) * h z else 0) := ⟨_, rfl⟩
    have h1 : ∀ e ∈ T, pairDeficit R 1 (Y e) ≤ F (fineBlock4D hNf e.1) := by
      intro e he
      rw [hT] at he
      have h2 := (Finset.mem_filter.mp he).2
      rw [hF]
      dsimp only
      by_cases h3 : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 1
      · rw [ite_eq_left h3, ite_eq_right (not_lt.mpr h3), mul_zero, add_zero]
        exact hYin e ((hmemB e.1).mpr ((hmemΛ _).mpr h3))
      · rw [ite_eq_right h3, ite_eq_left (not_le.mp h3), zero_add]
        have h4 : siteInfDist z₀ (fineBlock4D hNf e.1) - n = 2 := by omega
        rw [h4, hYout e fun hc ↦ h3 ((hmemΛ _).mp ((hmemB e.1).mp hc))]
        have h5 : 1 / ρ ^ 2 * (ρ ^ 2 * h (fineBlock4D hNf e.1)) = h (fineBlock4D hNf e.1) := by
          field_simp
        rw [h5]
        exact hlk e
    have h6 : ∀ z, 0 ≤ F z := by
      intro z
      rw [hF]
      refine add_nonneg ?_ (mul_nonneg (by positivity) (hH0 z))
      by_cases hz : siteInfDist z₀ z ≤ n + 1
      · rw [ite_eq_left hz]
        exact hε
      · rw [ite_eq_right hz]
    calc ∑ e ∈ T, pairDeficit R 1 (Y e) ≤ ∑ e ∈ T, F (fineBlock4D hNf e.1) :=
          Finset.sum_le_sum h1
      _ ≤ ∑ e : Link4D Nf, F (fineBlock4D hNf e.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            fun e _ _ ↦ h6 (fineBlock4D hNf e.1)
      _ = 64 * ∑ z, F z := sum_links_comp_fineBlock hNf F
      _ = 4 * (ε * B.card) + 64 * (1 / ρ ^ 2 * H) := by
          rw [hF, Finset.sum_add_distrib, ← Finset.mul_sum, hcardΛ, ← hH, hcB]
          ring
  have hSsum : ∑ e : Link4D Nf with e.1 ∉ B, ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e) ≤
      64 * (1 / ρ * H) := by
    obtain ⟨F, hF⟩ : ∃ F : Site4D Nc → ℝ, F = fun z ↦ 1 / ρ * (if n + 1 < siteInfDist z₀ z then
        ρ ^ (siteInfDist z₀ z - n) * h z else 0) := ⟨_, rfl⟩
    have h0 : ∀ z, 0 ≤ F z := fun z ↦ by
      rw [hF]
      exact mul_nonneg (by positivity) (hH0 z)
    have h1 : ∀ e ∈ Finset.univ.filter (fun e : Link4D Nf ↦ e.1 ∉ B),
        ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e) ≤ F (fineBlock4D hNf e.1) := by
      intro e he
      have h2 := (Finset.mem_filter.mp he).2
      have h3 : n + 1 < siteInfDist z₀ (fineBlock4D hNf e.1) := by
        by_contra hc
        exact h2 ((hmemB e.1).mpr ((hmemΛ _).mpr (not_lt.mp hc)))
      rw [hF]
      dsimp only
      rw [ite_eq_left h3]
      have h4 := le_siteDistTo_blockSites hNf z₀ (n + 1) h3
      rw [← hΛ, ← hB] at h4
      have h5 : ρ ^ siteDistTo B e.1 ≤
          ρ ^ (siteInfDist z₀ (fineBlock4D hNf e.1) - (n + 1)) :=
        pow_le_pow_of_le_one hρ0.le hρ1 h4
      have h6 : siteInfDist z₀ (fineBlock4D hNf e.1) - n =
          siteInfDist z₀ (fineBlock4D hNf e.1) - (n + 1) + 1 := by omega
      have h7 : 1 / ρ * (ρ ^ (siteInfDist z₀ (fineBlock4D hNf e.1) - n) *
          h (fineBlock4D hNf e.1)) =
          ρ ^ (siteInfDist z₀ (fineBlock4D hNf e.1) - (n + 1)) * h (fineBlock4D hNf e.1) := by
        rw [h6, pow_succ]
        field_simp
      rw [h7]
      exact mul_le_mul h5 (hlk e) (pairDeficit_nonneg R _ _) (pow_nonneg hρ0.le _)
    calc ∑ e : Link4D Nf with e.1 ∉ B, ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e)
        ≤ ∑ e : Link4D Nf with e.1 ∉ B, F (fineBlock4D hNf e.1) := Finset.sum_le_sum h1
      _ ≤ ∑ e : Link4D Nf, F (fineBlock4D hNf e.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun e _ _ ↦ h0 (fineBlock4D hNf e.1)
      _ = 64 * ∑ z, F z := sum_links_comp_fineBlock hNf F
      _ = 64 * (1 / ρ * H) := by rw [hF, ← Finset.mul_sum, ← hH]
  -- the coarse values at the active links
  obtain ⟨V1s, hV1s⟩ : ∃ s : ℝ, s = ∑ z, ρ ^ (siteInfDist z₀ z - n) * coarseSize R V₁ z :=
    ⟨_, rfl⟩
  obtain ⟨V2s, hV2s⟩ : ∃ s : ℝ, s = ∑ z, ρ ^ (siteInfDist z₀ z - n) * coarseSize R V₂ z :=
    ⟨_, rfl⟩
  have hV2 : ∑ ℓ ∈ A, pairDeficit R 1 (V₂ ℓ) ≤ 1 / ρ ^ 2 * V2s := by
    have h1 : ∀ ℓ ∈ A, pairDeficit R 1 (V₂ ℓ) ≤
        1 / ρ ^ 2 * (ρ ^ (siteInfDist z₀ ℓ.1 - n) * pairDeficit R 1 (V₂ ℓ)) := by
      intro ℓ hℓ
      have h2 := (hAball ℓ hℓ).1
      have h3 : ρ ^ 2 ≤ ρ ^ (siteInfDist z₀ ℓ.1 - n) :=
        pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 (pairDeficit_nonneg R 1 (V₂ ℓ))
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1 / ρ ^ 2)
      refine le_trans (le_of_eq ?_) h5
      field_simp
    calc ∑ ℓ ∈ A, pairDeficit R 1 (V₂ ℓ) ≤ ∑ ℓ ∈ A, _ := Finset.sum_le_sum h1
      _ ≤ ∑ ℓ : Link4D Nc, 1 / ρ ^ 2 *
            (ρ ^ (siteInfDist z₀ ℓ.1 - n) * pairDeficit R 1 (V₂ ℓ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun ℓ _ _ ↦
            mul_nonneg (by positivity)
              (mul_nonneg (pow_nonneg hρ0.le _) (pairDeficit_nonneg R _ _))
      _ = 1 / ρ ^ 2 * V2s := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type, hV2s]
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          unfold coarseSize
          rw [Finset.mul_sum]
  have hΔ : ∑ ℓ ∈ A, stapledPathDeficit R Y ℓ (V₂ ℓ) ≤ 2 * (1 / ρ ^ 2 * V2s) +
      1792 * (4 * (ε * B.card) + 64 * (1 / ρ ^ 2 * H)) := by
    have h1 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ A) ↦ stapledPathDeficit_le_unit R hNf Y ℓ (V₂ ℓ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith
  -- the weighted sum outside in the energies
  obtain ⟨Eo, hEo⟩ : ∃ s : ℝ, s = ∑ z with n < siteInfDist z₀ z,
      ρ ^ (siteInfDist z₀ z - n) * cellEnergy R V₁ z U := ⟨_, rfl⟩
  have hHle : H ≤ 11176 * Eo + 2 * V1s := by
    rw [hH, hEo, hV1s, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have h1 : 0 ≤ ρ ^ (siteInfDist z₀ z - n) := pow_nonneg hρ0.le _
    have h2 := mul_nonneg h1 (coarseSize_nonneg R V₁ z)
    have h3 := mul_nonneg h1 (cellEnergy_nonneg R V₁ z U)
    by_cases hz : n + 1 < siteInfDist z₀ z
    · rw [ite_eq_left hz, ite_eq_left (by omega : n < siteInfDist z₀ z), hh]
      dsimp only
      linarith
    · rw [ite_eq_right hz]
      by_cases hz' : n < siteInfDist z₀ z
      · rw [ite_eq_left hz']
        linarith
      · rw [ite_eq_right hz']
        linarith
  -- the plaquettes inside
  have hPin : ∑ z with siteInfDist z₀ z ≤ n, ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q ≤
      ∑ p with (∀ e ∈ plaqFourLinks p, e.1 ∈ B), plaqDef R U p := by
    rw [sum_cells_eq_sum_biUnion hNf]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_)
      fun q _ _ ↦ plaqDef_nonneg R U q
    obtain ⟨z, hz, hqz⟩ := Finset.mem_biUnion.mp hq
    have h1 := (Finset.mem_filter.mp hz).2
    have h2 := fineBlock4D_of_mem_cellPlaqFinset hNf hqz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun e he ↦ (hmemB e.1).mpr
      ((hmemΛ _).mpr ?_)⟩
    have h3 : siteInfDist (fineBlock4D hNf q.1) (fineBlock4D hNf e.1) ≤ 1 := by
      rcases mem_plaqFourLinks.mp he with h4 | h4 | h4 | h4
      · rw [h4, siteInfDist_self]
        exact Nat.zero_le 1
      · rw [h4]
        exact (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf q.1 _).2
      · rw [h4]
        exact (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf q.1 _).2
      · rw [h4, siteInfDist_self]
        exact Nat.zero_le 1
    rw [h2] at h3
    have h5 := siteInfDist_triangle z₀ z (fineBlock4D hNf e.1)
    omega
  -- the numbers
  obtain ⟨Ps, hPs⟩ : ∃ s : ℝ, s = ∑ z with siteInfDist z₀ z ≤ n,
      ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q := ⟨_, rfl⟩
  obtain ⟨Qs, hQs⟩ : ∃ s : ℝ, s = ∑ z with siteInfDist z₀ z ≤ n,
      ∑ μ : Fin 4, pairDeficit R (longTwoStep U (dblSite4D z) μ) (V₁ (z, μ)) := ⟨_, rfl⟩
  have hPs0 : 0 ≤ Ps := by
    rw [hPs]
    exact Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun q _ ↦ plaqDef_nonneg R U q
  have hEin : ∑ z with siteInfDist z₀ z ≤ n, cellEnergy R V₁ z U = Ps + Qs := by
    rw [hPs, hQs, ← Finset.sum_add_distrib]
    rfl
  have hxs : ∑ ℓ ∈ A, x ℓ = 1 / 2 * Qs - 512 * Ps := by
    rw [hxsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPs, hQs]
  obtain ⟨Pi, hPi⟩ : ∃ s : ℝ, s = ∑ p with (∀ e ∈ plaqFourLinks p, e.1 ∈ B), plaqDef R U p :=
    ⟨_, rfl⟩
  obtain ⟨Ss, hSs⟩ : ∃ s : ℝ, s = ∑ e : Link4D Nf with e.1 ∉ B,
      ρ ^ siteDistTo B e.1 * pairDeficit R 1 (U e) := ⟨_, rfl⟩
  obtain ⟨Δs, hΔs⟩ : ∃ s : ℝ, s = ∑ ℓ ∈ A, stapledPathDeficit R Y ℓ (V₂ ℓ) := ⟨_, rfl⟩
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ s : ℝ, s = 1792 * a₀ / ρ ^ 2 + K / ρ := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ s : ℝ, s = ε * B.card := ⟨_, rfl⟩
  have heB0 : 0 ≤ eB := by
    rw [heB]
    exact mul_nonneg hε (Nat.cast_nonneg _)
  have hV2s0 : 0 ≤ V2s := by
    rw [hV2s]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (pow_nonneg hρ0.le _) (coarseSize_nonneg R V₂ z)
  have hHnn : 0 ≤ H := by
    rw [hH]
    exact Finset.sum_nonneg fun z _ ↦ hH0 z
  rw [← hPs, ← hPi] at hPin
  rw [← hSs] at hSsum
  rw [← hΔs, ← heB] at hΔ
  rw [← hPi, ← hSs, ← heB] at hWle
  rw [Finset.sum_sub_distrib, hxs, ← hΔs] at hKer
  rw [hEin, ← hV1s, ← hV2s, ← hEo, ← hΛ₁, ← heB]
  have hinv2 : 1 ≤ 1 / ρ ^ 2 := by
    rw [le_div_iff₀ hρ2, one_mul]
    exact pow_le_one₀ hρ0.le hρ1
  have hinv1 : 1 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ0, one_mul]
    exact hρ1
  have hΛa : 1792 * a₀ * (1 / ρ ^ 2) + K * (1 / ρ) = Λ₁ := by
    rw [hΛ₁]
    ring
  have hkey : a₀ * (Δs - (1 / 2 * Qs - 512 * Ps)) - c * Pi + K * (Ss + eB) ≤
      Λ₁ * (128 * V1s + V2s + 4 * eB) - (a₀ / 2 * (Ps + Qs) - 715264 * Λ₁ * Eo) := by
    have k1 := mul_le_mul_of_nonneg_left hΔ ha₀
    have k2 := mul_le_mul_of_nonneg_left hSsum hK
    have hc0 : 0 ≤ c := le_trans (by positivity) hac
    have k3 := mul_le_mul_of_nonneg_left hPin hc0
    have k4 := mul_le_mul_of_nonneg_right hac hPs0
    have hΛ0 : 0 ≤ Λ₁ := by
      rw [← hΛa]
      positivity
    have k5 := mul_le_mul_of_nonneg_left hHle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hΛ0)
    have k6 : 64 * Λ₁ * H = 1792 * a₀ * (64 * (1 / ρ ^ 2 * H)) + K * (64 * (1 / ρ * H)) := by
      rw [← hΛa]
      ring
    have k7 : 2 * a₀ * (1 / ρ ^ 2 * V2s) ≤ Λ₁ * V2s := by
      have h1 : 0 ≤ a₀ * (1 / ρ ^ 2 * V2s) := by positivity
      have h2 : 0 ≤ K * (1 / ρ) * V2s := by positivity
      rw [← hΛa]
      linarith
    have k8 : (7168 * a₀ + K) * eB ≤ 4 * Λ₁ * eB := by
      refine mul_le_mul_of_nonneg_right ?_ heB0
      have h1 := mul_le_mul_of_nonneg_left hinv2 ha₀
      have h2 := mul_le_mul_of_nonneg_left hinv1 hK
      rw [← hΛa]
      linarith
    have k9 : 0 ≤ a₀ * Ps := mul_nonneg ha₀ hPs0
    linarith
  have hexp : a₀ * κ * (Δs - (1 / 2 * Qs - 512 * Ps)) +
      (b * B.card - κ * (c * Pi - K * (Ss + eB))) ≤
      b * B.card + κ * Λ₁ * (128 * V1s + V2s + 4 * eB) -
        κ * (a₀ / 2 * (Ps + Qs) - 715264 * Λ₁ * Eo) := by
    have := mul_le_mul_of_nonneg_left hkey hκ
    linarith
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * κ)) ^ (L.repDim * (L.repDim * 2))) ^
        A.card := ⟨_, rfl⟩
  have hCK0 : 0 ≤ CK := by rw [hCK]; positivity
  rw [← hCK] at hKer ⊢
  have hkY : 0 < stapledBlockKer G (charPlaq G R) (a₀ * κ) Y V₂ :=
    stapledBlockKer_pos G (continuous_charPlaq G R) _ Y V₂
  calc stapledBlockKer G (charPlaq G R) (a₀ * κ) U V₁ * W U
      ≤ (CK * Real.exp (a₀ * κ * (Δs - (1 / 2 * Qs - 512 * Ps))) *
          stapledBlockKer G (charPlaq G R) (a₀ * κ) Y V₂) *
        (Real.exp (b * B.card - κ * (c * Pi - K * (Ss + eB))) * W Y) :=
        mul_le_mul hKer hWle (hWpos U).le
          (mul_nonneg (mul_nonneg hCK0 (Real.exp_pos _).le) hkY.le)
    _ = CK * Real.exp (a₀ * κ * (Δs - (1 / 2 * Qs - 512 * Ps)) +
          (b * B.card - κ * (c * Pi - K * (Ss + eB)))) *
        (stapledBlockKer G (charPlaq G R) (a₀ * κ) Y V₂ * W Y) := by
        rw [Real.exp_add]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCK0)
        (mul_pos hkY (hWpos Y)).le

/-! ## Section 7. Healing at every outside -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (Nc μ)]
  [∀ μ, NeZero (Nf μ)] in
theorem eq_of_siteInfDist_eq_zero {x y : Site4D Nc} (h : siteInfDist x y = 0) : x = y := by
  funext μ
  have h1 : RescaledOffDiagShellBound4D.torusCoordDist (Nc μ) (x μ) (y μ) ≤ siteInfDist x y :=
    Finset.le_sup (f := fun ν : Fin 4 ↦
      RescaledOffDiagShellBound4D.torusCoordDist (Nc ν) (x ν) (y ν)) (Finset.mem_univ μ)
  rw [h] at h1
  unfold RescaledOffDiagShellBound4D.torusCoordDist at h1
  rcases Nat.min_eq_zero_iff.mp (Nat.le_zero.mp h1) with h2 | h2
  · exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h2)
  · exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h2)).symm

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A region has at most 64 non-tree links for each block. -/
theorem card_nonTree_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    (Finset.univ.filter fun e : Link4D Nf ↦ regNonTreeLinkSet hNf Λ e).card ≤ 64 * Λ.card := by
  have h1 : (Finset.univ.filter fun e : Link4D Nf ↦ regNonTreeLinkSet hNf Λ e) ⊆
      blockSites hNf Λ ×ˢ (Finset.univ : Finset (Fin 4)) := fun e he ↦
    Finset.mem_product.mpr
      ⟨mem_blockSites.mpr (Finset.mem_filter.mp he).2.2, Finset.mem_univ _⟩
  refine (Finset.card_le_card h1).trans (le_of_eq ?_)
  rw [Finset.card_product, card_blockSites, Finset.card_univ, Fintype.card_fin]
  ring

/-- **(5) `exists_healing_of_cleanedWeight`.** HEALING OF A STEP AT EVERY OUTSIDE FOR EVERY FINE
    WEIGHT WITH THE CLEANING BOUND. The numbers `k₀`, `n₀`, `C₀`, `τ₀` read the group, the
    constants `c`, `K`, `ρ` of the cleaning bound, the ratio `a₀ ≤ c / 1024` of the sharpness of
    the kernel to the sharpness `κ` of the weight and the energy `e₀`, and neither `κ`, nor the
    torus, nor the weight. If the weight has the cleaning bound on the balls of blocks of the
    radii at most `k₀` about `z₀`, the coarse field is near the unit about `z₀` in the sum with
    the weights `ρ ^ distance`, and the set `S` holds the non-tree links of the blocks within the
    distance `k₀`, then the mean over the links of `S`, at EVERY value of the other links in the
    tree gauge, of the event that the cell `z₀` has the energy `e₀` is at most
    `k₀ (C₀ C_K e^b) ^ n₀ exp (- κ a₀ e₀ / 8)`, `C_K` a power of `1 + a₀ κ`. -/
theorem exists_healing_of_cleanedWeight (L : IsCompactConnectedSimpleLieGroup G)
    {c K ρ a₀ e₀ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha₀ : 0 < a₀)
    (hac : 1024 * a₀ ≤ c) (he₀ : 0 < e₀) :
    ∃ (k₀ n₀ : ℕ) (C₀ τ₀ : ℝ), 1 ≤ C₀ ∧ 0 < τ₀ ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {κ b : ℝ}, 0 ≤ κ → 0 ≤ b →
        ∀ {W : (Link4D Nf → G) → ℝ}, Continuous W → (∀ U, 0 < W U) → ∀ z₀ : Site4D Nc,
        (∀ k ≤ k₀, CleanedWeightLe L.carrier.rep W κ c K ρ b
          (blockSites hNf (concentricBlockBall4D z₀ k))) →
        ∀ (S : Link4D Nf → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ k₀) e → S e) →
        (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), ¬ S t) →
        ∀ Vc : Link4D Nc → G,
        ∑ z, ρ ^ (siteInfDist z₀ z - k₀) * coarseSize L.carrier.rep Vc z ≤ τ₀ →
        ∀ U : Link4D Nf → G, (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1) →
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a₀ * κ) W S
            ({U' : Link4D Nf → G | e₀ ≤ cellEnergy L.carrier.rep Vc z₀ U'}.indicator
              fun _ ↦ (1 : ℝ)) Vc U ≤
          k₀ * (C₀ * (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * κ)) ^
            (L.repDim * (L.repDim * 2))) * Real.exp b) ^ n₀ * Real.exp (-(κ * a₀ * e₀ / 8)) := by
  classical
  have hd : 1 ≤ L.repDim := le_trans (by norm_num) L.hrepDim
  have hd1 : (1 : ℝ) ≤ L.repDim := by exact_mod_cast hd
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ s : ℝ, s = 1792 * a₀ / ρ ^ 2 + K / ρ := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ₁ := by
    rw [hΛ₁]
    have h1 : 0 < 1792 * a₀ / ρ ^ 2 := by positivity
    have h2 : 0 ≤ K / ρ := div_nonneg hK hρ0.le
    linarith
  have hK₁ : 0 < 715264 * Λ₁ := by positivity
  have hc₁ : 0 < a₀ / 2 := by positivity
  have hg : 0 < (1 / ρ - 1) * (a₀ / 2 / (2 * (715264 * Λ₁)) /
      (1 + a₀ / 2 / (2 * (715264 * Λ₁)))) := by
    refine mul_pos ?_ (by positivity)
    rw [sub_pos, lt_div_iff₀ hρ0, one_mul]
    exact hρ1
  obtain ⟨k₀, hk₀⟩ := exists_collar_depth hρ0 hρ1 hg
    (by positivity : (0 : ℝ) ≤ 200 * L.repDim) he₀ 1
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = 64 * (2 * k₀ + 1) ^ 4 := ⟨_, rfl⟩
  have hn₀1 : 1 ≤ n₀ := by
    rw [hn₀]
    have : 1 ≤ (2 * k₀ + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hn₀r : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀1
  obtain ⟨ε₀, hε₀⟩ : ∃ s : ℝ, s = a₀ * e₀ / (64 * Λ₁ * n₀) := ⟨_, rfl⟩
  have hε0 : 0 < ε₀ := by
    rw [hε₀]
    positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 * (L.repDim : ℝ) ^ 2 / ε₀)
  have hM₀0 : 0 < M₀ := by
    have h1 : (0 : ℝ) < M₀ := lt_of_le_of_lt (by positivity) hM₀
    exact_mod_cast h1
  have hM₀1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀0
  have hMε : 4 * (L.repDim : ℝ) ^ 2 < ε₀ * (M₀ : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hε0] at hM₀
    have h1 : (M₀ : ℝ) ≤ (M₀ : ℝ) ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (by positivity) hM₀1
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    linarith
  obtain ⟨C₀, hC₀⟩ : ∃ s : ℝ, s = (M₀ : ℝ) ^ (L.repDim * (L.repDim * 2)) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C₀ := by
    rw [hC₀]
    exact one_le_pow₀ hM₀1
  obtain ⟨τ₀, hτ₀⟩ : ∃ s : ℝ, s = a₀ * e₀ / (16 * 129 * Λ₁) := ⟨_, rfl⟩
  have hτ0 : 0 < τ₀ := by
    rw [hτ₀]
    positivity
  refine ⟨k₀, n₀, C₀, τ₀, hC1, hτ0, ?_⟩
  intro Nc Nf _ _ hNf κ b hκ hb W hW hWpos z₀ hWB S _ hSball hStree Vc hVc U hU
  have ha : 0 ≤ a₀ * κ := mul_nonneg ha₀.le hκ
  have hs : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * κ)) ^ (L.repDim * (L.repDim * 2)) :=
    ⟨_, rfl⟩
  have hCK1 : 1 ≤ CK := by
    rw [hCK]
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * κ) := by
      have h3 : (1 : ℝ) ≤ (L.repDim : ℝ) ^ 3 := one_le_pow₀ hd1
      nlinarith
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ h2)
  have hCK0 : 0 < CK := lt_of_lt_of_le one_pos hCK1
  rw [← hCK]
  -- the counts of a ball
  have hball : ∀ k < k₀, (concentricBlockBall4D z₀ (k + 1)).card ≤ (2 * k₀ + 1) ^ 4 :=
    fun k hk ↦ (card_ball_siteInfDist_le z₀ (k + 1)).trans
      (Nat.pow_le_pow_left (by omega) 4)
  -- the numbers of a radius
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ → ℝ, b' = fun k ↦
      (regActiveCoarseLinks Nc (concentricBlockBall4D z₀ (k + 1))).card * Real.log CK +
        (b * (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))).card +
          κ * Λ₁ * (129 * τ₀ +
            4 * (ε₀ * (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))).card))) :=
    ⟨_, rfl⟩
  have hset : {U' : Link4D Nf → G | e₀ ≤ cellEnergy L.carrier.rep Vc z₀ U'} =
      {U' : Link4D Nf → G | ∀ z, siteInfDist z₀ z = 0 →
        e₀ ≤ cellEnergy L.carrier.rep Vc z U'} := by
    ext U'
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h z hz
      rw [← eq_of_siteInfDist_eq_zero hz]
      exact h
    · exact fun h ↦ h z₀ (siteInfDist_self z₀)
  have hcore : (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z = 0).card = 1 := by
    have h1 : (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z = 0) = {z₀} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h ↦ (eq_of_siteInfDist_eq_zero h.2).symm
      · intro h
        rw [h]
        exact ⟨Finset.mem_univ _, siteInfDist_self z₀⟩
    rw [h1, Finset.card_singleton]
  have hE0 := fun (z : Site4D Nc) (U' : Link4D Nf → G) ↦ cellEnergy_nonneg L.carrier.rep Vc z U'
  have hEM := fun (z : Site4D Nc) (U' : Link4D Nf → G) ↦ cellEnergy_le L.carrier.rep Vc z U'
  have hmain := stepSetCondExpectW_forall_rough_le (G := G) (Nf := Nf) (Nc := Nc) hs (a₀ * κ) hW
    hWpos S (fun z : Site4D Nc ↦ siteInfDist z₀ z)
    (fun z U' ↦ cellEnergy L.carrier.rep Vc z U') (fun z ↦ measurable_cellEnergy L.carrier.rep Vc z)
    hE0 (e₀ := e₀) hκ hc₁ hK₁ hρ0 hρ1 b' k₀
    (fun k ↦ Finset.univ.filter fun e : Link4D Nf ↦
      regNonTreeLinkSet hNf (concentricBlockBall4D z₀ (k + 1)) e)
    (fun k hk ℓ hℓ ↦ hSball ℓ ⟨(Finset.mem_filter.mp hℓ).2.1, mem_ball.mpr
      ((mem_ball.mp (Finset.mem_filter.mp hℓ).2.2).trans (by omega))⟩)
    (N := fun _ ↦ {g : G | (L.repDim : ℝ) - charPlaq G L.carrier.rep g < ε₀})
    (fun _ ↦ measurableSet_lt (measurable_const.sub hs.measurable) measurable_const)
    (m := C₀⁻¹) (inv_pos.mpr (lt_of_lt_of_le one_pos hC1))
    (fun _ ↦ by
      rw [hC₀]
      exact carrier_ball_mass_ge L.carrier.rep hM₀0 hMε) Vc U ?_ ?_
  · rw [hset]
    refine hmain.trans ?_
    rw [hcore]
    have hterm : ∀ k ∈ Finset.range k₀, Real.exp (b' k - κ * (a₀ / 2 / 2 * (e₀ * ((1 : ℕ) : ℝ)))) /
        C₀⁻¹ ^ (Finset.univ.filter fun e : Link4D Nf ↦
          regNonTreeLinkSet hNf (concentricBlockBall4D z₀ (k + 1)) e).card ≤
        (C₀ * CK * Real.exp b) ^ n₀ * Real.exp (-(κ * a₀ * e₀ / 8)) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have h1 := hball k hk'
      have hcA : (regActiveCoarseLinks Nc (concentricBlockBall4D z₀ (k + 1))).card ≤ n₀ := by
        have h2 := card_regActiveCoarseLinks_le Nc (concentricBlockBall4D z₀ (k + 1))
        omega
      have hcB : (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))).card ≤ n₀ := by
        rw [card_blockSites]
        omega
      have hcR : (Finset.univ.filter fun e : Link4D Nf ↦
          regNonTreeLinkSet hNf (concentricBlockBall4D z₀ (k + 1)) e).card ≤ n₀ := by
        have h2 := card_nonTree_le (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))
        omega
      have hcBr : ((blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))).card : ℝ) ≤
          n₀ := by exact_mod_cast hcB
      have hcAr : ((regActiveCoarseLinks Nc (concentricBlockBall4D z₀ (k + 1))).card : ℝ) ≤
          n₀ := by exact_mod_cast hcA
      have h3 : κ * Λ₁ * (129 * τ₀ + 4 * (ε₀ *
          (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))).card)) ≤
          κ * a₀ * e₀ / 8 := by
        have h4 : Λ₁ * (129 * τ₀) = a₀ * e₀ / 16 := by
          rw [hτ₀]
          field_simp
        have h5 : Λ₁ * (4 * (ε₀ * n₀)) = a₀ * e₀ / 16 := by
          rw [hε₀]
          field_simp
          ring
        have h6 : Λ₁ * (4 * (ε₀ *
            (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))).card)) ≤
            Λ₁ * (4 * (ε₀ * n₀)) := by gcongr
        have h7 : Λ₁ * (129 * τ₀ + 4 * (ε₀ *
            (blockSites (Nf := Nf) hNf (concentricBlockBall4D z₀ (k + 1))).card)) ≤
            a₀ * e₀ / 8 := by
          rw [mul_add, h4]
          linarith
        have h8 := mul_le_mul_of_nonneg_left h7 hκ
        linarith
      have h9 : b' k - κ * (a₀ / 2 / 2 * (e₀ * ((1 : ℕ) : ℝ))) ≤
          n₀ * Real.log CK + n₀ * b + -(κ * a₀ * e₀ / 8) := by
        rw [hb']
        dsimp only
        have h10 := mul_le_mul_of_nonneg_right hcAr (Real.log_nonneg hCK1)
        have h11 := mul_le_mul_of_nonneg_left hcBr hb
        push_cast
        linarith
      have h12 : Real.exp (n₀ * Real.log CK + n₀ * b + -(κ * a₀ * e₀ / 8)) =
          CK ^ n₀ * Real.exp b ^ n₀ * Real.exp (-(κ * a₀ * e₀ / 8)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hCK0]
      rw [inv_pow, div_inv_eq_mul]
      calc Real.exp (b' k - κ * (a₀ / 2 / 2 * (e₀ * ((1 : ℕ) : ℝ)))) *
            C₀ ^ (Finset.univ.filter fun e : Link4D Nf ↦
              regNonTreeLinkSet hNf (concentricBlockBall4D z₀ (k + 1)) e).card
          ≤ (CK ^ n₀ * Real.exp b ^ n₀ * Real.exp (-(κ * a₀ * e₀ / 8))) * C₀ ^ n₀ :=
            mul_le_mul ((Real.exp_le_exp.mpr h9).trans (le_of_eq h12))
              (pow_le_pow_right₀ hC1 hcR) (pow_nonneg (zero_le_one.trans hC1) _)
              (mul_nonneg (mul_nonneg (pow_nonneg hCK0.le _)
                (pow_nonneg (Real.exp_pos _).le _)) (Real.exp_pos _).le)
        _ = (C₀ * CK * Real.exp b) ^ n₀ * Real.exp (-(κ * a₀ * e₀ / 8)) := by
            rw [mul_pow, mul_pow]
            ring
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro U' _
    rw [hcore]
    refine hk₀ (fun z : Site4D Nc ↦ siteInfDist z₀ z)
      (fun z ↦ cellEnergy L.carrier.rep Vc z U') 1 one_pos (fun z ↦ hE0 z U') (fun z ↦ hEM z U')
      fun k ↦ ?_
    rw [one_mul, mul_one]
    exact card_ball_siteInfDist_le z₀ k
  · intro U' hU' _ k hk Y hY hYN
    have hUtree : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U' t = 1 := fun t ht ↦ by
      rw [hU' t (hStree t ht)]
      exact hU t ht
    have h1 := stapledBlockKer_mul_weight_le_of_cleaned L hNf hκ hK hρ0 hρ1.le ha₀.le hac hWpos
      z₀ k (hWB (k + 1) hk) hε0.le hUtree
      (fun e he ↦ hY e fun hc ↦ he (Finset.mem_filter.mp hc).2)
      (fun e he ↦ by
        rw [pairDeficit_one_left]
        exact (hYN e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)).le)
      (V₁ := Vc) (V₂ := Vc) fun _ _ ↦ rfl
    refine h1.trans (mul_le_mul_of_nonneg_right ?_
      (mul_pos (stapledBlockKer_pos G hs _ Y Vc) (hWpos Y)).le)
    rw [← hCK, ← hΛ₁]
    have hV : ∑ z, ρ ^ (siteInfDist z₀ z - k) * coarseSize L.carrier.rep Vc z ≤ τ₀ := by
      refine le_trans (Finset.sum_le_sum fun z _ ↦ ?_) hVc
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)) (coarseSize_nonneg _ _ _)
    have h2 : CK ^ (regActiveCoarseLinks Nc (concentricBlockBall4D z₀ (k + 1))).card =
        Real.exp ((regActiveCoarseLinks Nc (concentricBlockBall4D z₀ (k + 1))).card *
          Real.log CK) := by
      rw [Real.exp_nat_mul, Real.exp_log hCK0]
    rw [h2, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hb']
    dsimp only
    have h3 := mul_le_mul_of_nonneg_left hV (mul_nonneg hκ hΛ0.le)
    linarith

/-- **(6) `exists_healing_wilson`.** Statement 5 for Wilson's weight at the coupling `β`: the
    kernel has the sharpness `a₀ β` with `a₀ ≤ 1 / 1024`; the weight has the cleaning bound on
    every set by 1. -/
theorem exists_healing_wilson (L : IsCompactConnectedSimpleLieGroup G) {a₀ e₀ : ℝ}
    (ha₀ : 0 < a₀) (hac : 1024 * a₀ ≤ 1) (he₀ : 0 < e₀) :
    ∃ (k₀ n₀ : ℕ) (C₀ τ₀ : ℝ), 1 ≤ C₀ ∧ 0 < τ₀ ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β : ℝ}, 0 ≤ β → ∀ (z₀ : Site4D Nc)
        (S : Link4D Nf → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ k₀) e → S e) →
        (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), ¬ S t) →
        ∀ Vc : Link4D Nc → G,
        ∑ z, (1 / 2 : ℝ) ^ (siteInfDist z₀ z - k₀) * coarseSize L.carrier.rep Vc z ≤ τ₀ →
        ∀ U : Link4D Nf → G, (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1) →
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a₀ * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S
            ({U' : Link4D Nf → G | e₀ ≤ cellEnergy L.carrier.rep Vc z₀ U'}.indicator
              fun _ ↦ (1 : ℝ)) Vc U ≤
          k₀ * (C₀ * (Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) ^
            (L.repDim * (L.repDim * 2)))) ^ n₀ * Real.exp (-(β * a₀ * e₀ / 8)) := by
  obtain ⟨k₀, n₀, C₀, τ₀, hC, hτ, h⟩ := exists_healing_of_cleanedWeight L
    (K := 768 / (1 / 2 : ℝ) ^ 2) (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) ha₀ hac
    he₀
  refine ⟨k₀, n₀, C₀, τ₀, hC, hτ, ?_⟩
  intro Nc Nf _ _ hNf β hβ z₀ S _ hS hSt Vc hV U hU
  have hs : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
  have h1 := h hNf hβ le_rfl (continuous_wilsonBoltzmann4D G hs β)
    (fun U' ↦ wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β U') z₀
    (fun k _ ↦ wilson_cleanedWeightLe L.carrier.rep hβ (by norm_num) (by norm_num) _) S hS hSt Vc
    hV U hU
  rw [Real.exp_zero, mul_one] at h1
  exact h1

end Step

end

end Aperanton.HealingOfAStepFromTheCleaningBound4D
