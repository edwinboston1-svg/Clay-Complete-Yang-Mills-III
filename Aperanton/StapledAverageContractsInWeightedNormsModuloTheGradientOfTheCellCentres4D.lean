/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CentredReadingContractsInWeightedNormsWithAWeightOfTheCoarseSites4D

/-!
# The stapled average contracts in weighted norms modulo the gradient of the cell centres

Namespace `Aperanton.WeightedContractionOfTheStapledAverage4D`.

The stapled average of a block step, less the stapled average of the gradient of the cell
centres of the field, is the centred reading of the field at every coarse link. The centred
reading contracts in weighted norms. So the stapled average contracts modulo gradients in
weighted norms, with one gradient for every weight.

## The statements

1. `exists_grad_stapAvg_sub_eq_centredReadR`: for a real field `ρ` of the links of the lattice
   with doubled sides there is a function `φ` of its sites with, at every coarse link `(y, μ)`,

       (stapAvg ρ - stapAvg (latticeGrad4D φ)) (y, μ) = centredReadR ρ y μ.

2. `exists_grad_wNormSq_stapAvg_sub_le_dbl`: the function `φ` of statement 1 satisfies, for
   every weight `ω` of the coarse sites with positive values and `ω (y - e_μ) ≤ Λ ω y`:

       wNormSq ω (stapAvg ρ - stapAvg (latticeGrad4D φ))
         ≤ (43/144 + (25/144) Λ) Σ_z ω z blockLinkSq ρ z.

3. `exists_grad_wNormSq_stapAvg_sub_le`: the same for every pair of lattices, one the double of
   the other, with the weight `ω'` of the fine sites that reads `ω` at the block of the site:

       wNormSq ω (stapAvg ρ - stapAvg (latticeGrad4D φ)) ≤ (43/144 + (25/144) Λ) wNormSq ω' ρ.

## From which hypotheses

A lattice and the lattice with doubled sides; a real fine field; in 2 and 3 a weight with
positive values and the bound of its steps back along every direction. The function `φ` is
chosen from the field alone, before the weight.

## The constants at the values the hypotheses force

At `Λ = 1` the constant is `17/36`, the constant of `stapContracts_real` of root 2482. At
`Λ = exp (γ 2^(-k))` with `γ ≤ 1/7` it is below `1/2` at every level `k`.

## The controls

At the weight one, statement 3 is `StapContracts ℝ Nc Nf (17/36)` of root 2482. For a fine
gradient `ρ = latticeGrad4D ψ` the left side of statement 1 is the coarse gradient of the
means of `ψ` over the blocks. For the function that is constant on the blocks with the value
`g` at a block, `ρ` is `g (y + e_μ) - g y` on the eight fine links that leave the block of `y`
in the direction `μ` and zero on the other links, and statement 3 at the weight one reads
`|grad g|² ≤ (17/36) · 8 · |grad g|²`.

## The row

Root 2306 holds that the stapled reading less the reading of the gradient of the cell centres
is the centred reading (`stapledReadingField_sub_centreGradient`); root 2482 holds that the
stapled reading is the stapled average of root 485 (`stapledReading_eq_linStapledAvg`) and the
passage to real fields; root 1545 holds that the real part of the centred reading of a matrix
field is the centred reading of the real parts (`centredReading_re`); root 2653 holds the
weighted squared norm of a fine field as a sum over the blocks (`sum_weight_blockLinkSq_eq`).
Here they are joined to the weighted contraction of the centred reading.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): this is the first of the three inputs of the induction of root 2477 in weighted
norms, which bounds the weighted curls of the potentials of the levels between the coarsest
and the finest. It is read by the step of the expansion and of the stiffness of the class of a
level, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise
of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`exists_grad_stapAvg_sub_eq_centredReadR`; `sum_block_links_eq_blockLinkSq`;
`exists_grad_wNormSq_stapAvg_sub_le_dbl`; `exists_grad_wNormSq_stapAvg_sub_le`.
-/

set_option autoImplicit false

namespace Aperanton.WeightedContractionOfTheStapledAverage4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
open Aperanton.ExactLawOfThePullInWeightedNorms4D
open Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D
open Aperanton.WeightedContractionOfTheCentredReading4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)

/-- **THE STAPLED AVERAGE LESS THE STAPLED AVERAGE OF THE GRADIENT OF THE CELL CENTRES IS THE
    CENTRED READING,** at every coarse link, for real fields. -/
theorem exists_grad_stapAvg_sub_eq_centredReadR {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (2 * N μ)] (ρ : Link4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∃ φ : Site4D (fun μ ↦ 2 * N μ) → ℝ, ∀ (y : Site4D N) (μ : Fin 4),
      (stapAvg (Nc := N) ρ - stapAvg (Nc := N) (latticeGrad4D φ)) (y, μ) =
        centredReadR ρ y μ := by
  obtain ⟨g, hg⟩ : ∃ g : Torus4D N → Matrix (Fin 1) (Fin 1) ℂ,
      g = fun y : Torus4D N ↦ cellLin (oneByOneField ρ) y := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site4D (fun μ ↦ 2 * N μ) → ℝ,
      ∀ x, φ x = -((cornerLift g x) 0 0).re := ⟨_, fun _ ↦ rfl⟩
  refine ⟨φ, fun y μ ↦ ?_⟩
  have e1 : (fun e : Link4D (fun μ ↦ 2 * N μ) ↦ reEntry (oneByOneField ρ e)) = ρ :=
    funext fun e ↦ reEntry_oneByOneField ρ e
  have e2 : (fun e : Link4D (fun μ ↦ 2 * N μ) ↦ reEntry (siteGrad (cornerLift g) e)) =
      latticeGrad4D φ := by
    funext e
    change ((cornerLift g e.1 - cornerLift g (stepTorus e.1 e.2)) 0 0).re =
      φ (shiftSite4D e.1 e.2) - φ e.1
    rw [hφ, hφ, stepTorus_eq_shiftSite4D, Matrix.sub_apply, Complex.sub_re]
    ring
  have h1 : (stapAvg (Nc := N) ρ - stapAvg (Nc := N) (latticeGrad4D φ)) (y, μ) =
      reEntry (stapledReading (oneByOneField ρ) y μ -
        stapledReading (siteGrad (cornerLift g)) y μ) := by
    change linStapledAvg (Nf := fun μ ↦ 2 * N μ) (Nc := N) ρ (y, μ) -
        linStapledAvg (Nf := fun μ ↦ 2 * N μ) (Nc := N) (latticeGrad4D φ) (y, μ) =
      reEntry (stapledReading (oneByOneField ρ) y μ -
        stapledReading (siteGrad (cornerLift g)) y μ)
    rw [stapledReading_eq_linStapledAvg (oneByOneField ρ) y μ,
      stapledReading_eq_linStapledAvg (siteGrad (cornerLift g)) y μ, map_sub,
      ← linStapledAvg_map_lin reEntry, ← linStapledAvg_map_lin reEntry, e1, e2]
  have h2 : stapledReading (oneByOneField ρ) y μ -
      stapledReading (siteGrad (cornerLift g)) y μ =
        centredReading (oneByOneField ρ) y μ := by
    rw [hg]
    exact congrFun (stapledReadingField_sub_centreGradient (oneByOneField ρ)) (y, μ)
  have h3 : (fun e : LinkTorus4D (fun μ ↦ 2 * N μ) ↦ ((oneByOneField ρ e) 0 0).re) = ρ := by
    funext e
    exact reEntry_oneByOneField ρ e
  rw [h1, h2]
  change (centredReading (oneByOneField ρ) y μ 0 0).re = centredReadR ρ y μ
  rw [centredReading_re, h3]

/-- The sum of the squares of a fine field over the 64 links of a block, in the letters of the
    block bijection of root 1516, is `blockLinkSq`. -/
theorem sum_block_links_eq_blockLinkSq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ρ : Link4D (fun μ ↦ 2 * N μ) → ℝ) (z : Site4D N) :
    ∑ p : Cube 4 × Fin 4,
        ρ (Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N) (z, p.1),
          p.2) ^ 2 =
      blockLinkSq (Nc := N) ρ z := by
  have e := Fintype.sum_prod_type' (fun (ξ : Cube 4) (ν : Fin 4) ↦
    ρ (Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N) (z, ξ), ν) ^ 2)
  refine e.trans ?_
  unfold blockLinkSq
  exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
    rw [blockSiteEquiv_eq_blockSite4D]

/-- **THE STAPLED AVERAGE CONTRACTS IN WEIGHTED NORMS MODULO A GRADIENT,** on a lattice and the
    lattice with doubled sides: one function `φ` for every weight `ω` of the coarse sites with
    positive values and `ω (y - e_μ) ≤ Λ ω y`. -/
theorem exists_grad_wNormSq_stapAvg_sub_le_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (2 * N μ)] (ρ : Link4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∃ φ : Site4D (fun μ ↦ 2 * N μ) → ℝ, ∀ (ω : Site4D N → ℝ) (Λ : ℝ), (∀ y, 0 < ω y) →
      (∀ (y : Site4D N) (μ : Fin 4), ω ((stepEquiv μ).symm y) ≤ Λ * ω y) →
      wNormSq ω (stapAvg (Nc := N) ρ - stapAvg (Nc := N) (latticeGrad4D φ)) ≤
        (43 / 144 + 25 / 144 * Λ) * ∑ z : Site4D N, ω z * blockLinkSq ρ z := by
  obtain ⟨φ, hφ⟩ := exists_grad_stapAvg_sub_eq_centredReadR ρ
  refine ⟨φ, fun ω Λ hω hΛ ↦ ?_⟩
  have hL : wNormSq ω (stapAvg (Nc := N) ρ - stapAvg (Nc := N) (latticeGrad4D φ)) =
      ∑ y : Torus4D N, ω y * ∑ μ : Fin 4, centredReadR ρ y μ ^ 2 := by
    unfold wNormSq
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [hφ y μ]
  have hmain := sum_weight_centredReadR_sq_le ω hω hΛ ρ
  rw [hL]
  refine hmain.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ by rw [sum_block_links_eq_blockLinkSq ρ z]

/-- **THE STAPLED AVERAGE CONTRACTS IN WEIGHTED NORMS MODULO A GRADIENT,** for every pair of
    lattices, one the double of the other: one function `φ` of the fine sites for every weight
    `ω` of the coarse sites with positive values and `ω (y - e_μ) ≤ Λ ω y`, the fine field in
    the weight that reads `ω` at the block of the site. -/
theorem exists_grad_wNormSq_stapAvg_sub_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ρ : Link4D Nf → ℝ) :
    ∃ φ : Site4D Nf → ℝ, ∀ (ω : Site4D Nc → ℝ) (ω' : Site4D Nf → ℝ) (Λ : ℝ),
      (∀ y, 0 < ω y) →
      (∀ (y : Site4D Nc) (μ : Fin 4), ω ((stepEquiv μ).symm y) ≤ Λ * ω y) →
      (∀ x : Site4D Nf, ω' x = ω (fineBlock4D hNf x)) →
      wNormSq ω (stapAvg (Nc := Nc) ρ - stapAvg (Nc := Nc) (latticeGrad4D φ)) ≤
        (43 / 144 + 25 / 144 * Λ) * wNormSq ω' ρ := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  obtain ⟨φ, hφ⟩ := exists_grad_wNormSq_stapAvg_sub_le_dbl ρ
  refine ⟨φ, fun ω ω' Λ hω hΛ hω' ↦ ?_⟩
  rw [sum_weight_blockLinkSq_eq hNf ω ω' hω' ρ]
  exact hφ ω Λ hω hΛ

end

end Aperanton.WeightedContractionOfTheStapledAverage4D
