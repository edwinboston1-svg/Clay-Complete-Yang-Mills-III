/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChainFromTheTopCurrentAndTheNormsOfThePotentials4D

/-!
# The term of the curl at the faces and the finest level of the local energy identity of a
chain at a second weight

Namespace `Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D`.

The identity of root 2644 carries weights that are constant on the blocks of the coarsest
lattice. Its last term, `curlFaceTerm (w J) (u J)`, reads the finest potential on the faces of
those blocks. The pairing identity of root 2644, `wPair w h u = wCurlSq w u + curlFaceTerm w u`,
holds at every weight of the finest sites. Here the finest level is read at a second weight `ω`
with small steps, and the three terms that this produces are bounded.

## The statements

1. `wPair_sub_sq_le`: for weights `w`, `ω` with `|w x - ω x| ≤ κ ω x` at every site,
   `(wPair w h Y - wPair ω h Y)² ≤ κ² wNormSq ω h wNormSq ω Y`; with a free parameter `s > 0`,
   `|wPair w h Y - wPair ω h Y| ≤ s wNormSq ω h + κ² (4 s)⁻¹ wNormSq ω Y` (`abs_wPair_sub_le`).
2. `sum_plaq_shift_fst`, `sum_plaq_shift_snd`: the sum over the plaquettes of a function of the
   site at the end of one direction of the plaquette is six times the sum over the sites.
3. `curlFaceTerm_sq_le`: for a weight `ω` with no negative value whose steps along every link
   are at most `κ` times its value at both ends of the link,
   `curlFaceTerm ω u² ≤ 24 κ² wCurlSq ω u wNormSq ω u`; with a free parameter `t > 0`,
   `|curlFaceTerm ω u| ≤ t wCurlSq ω u + 6 κ² t⁻¹ wNormSq ω u` (`abs_curlFaceTerm_le`).
4. `chain_identity_at_second_weight`: along a chain and for ANY weight `ω` of the finest sites,

       Σ_{i < J} (aSeq i)⁻¹ wNormSq (w i) (h i) + wCurlSq ω (u J)
         = wPair (w 0) (h 0) (u 0) - Σ_{i < J} faceTerm (w i) (h i) (u (i + 1))
             - curlFaceTerm ω (u J) - (wPair (w J) (h J) (u J) - wPair ω (h J) (u J)).

5. `chain_energy_le_at_second_weight`: the left side of 4 is at most
   `wPair (w 0) (h 0) (u 0)` plus the absolute values of the face terms of the levels, of
   `curlFaceTerm ω (u J)` and of `wPair (w J) (h J) (u J) - wPair ω (h J) (u J)`.

## From which hypotheses

Real fields and real weights. Statement 1: the bound of `w - ω` by `κ ω` (the parameter form
also `ω ≥ 0`). Statement 3: `0 ≤ κ`, `ω ≥ 0` and the two bounds of the steps of `ω`. Statements
4 and 5: the relations of a chain in the family form of root 2499, as in root 2644; `ω` is any
weight.

## The constants at the values the hypotheses force

At the finest level `J` of a chain take `ω x = exp (γ 2^(-J) δ x)` with a function `δ` of the
finest sites that changes by at most one along a link: both bounds of the steps hold with
`κ = exp (γ 2^(-J)) - 1`, at most `2 γ 2^(-J)` for `γ ≤ 1`, so
`6 κ² t⁻¹ wNormSq ω (u J) ≤ 24 γ² t⁻¹ (4^(-J) wNormSq ω (u J))`: the factor `4^(-J)` of the
scale-free norm of the finest potential is supplied by the steps of the weight.

## The controls

At `ω = w J` the last term of statement 4 is zero and the identity is
`chain_local_energy_identity` of root 2644. At a constant weight `κ = 0` holds in statement 3
and `curlFaceTerm` is zero (`curlFaceTerm_const` of root 2644). At `w = ω` statement 1 reads
`0 ≤ 0`.

## The row

Root 2644 holds the telescope of a chain down to the pairing at the finest level
(`chain_weighted_telescope`) and the pairing identity at every weight
(`wPair_eq_wCurlSq_add`). The set 1224ls holds the bound of a sum of products with a signed
coefficient (`sq_sum_mul_mul_le`) and the face terms of the levels. Here the finest level is
read at a second weight and its terms are bounded by the weighted curls and the weighted norms
of the finest current and potential.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): with the face terms of the levels (the set 1224ls) every term on the right of the
energy of a chain at a weight `exp (γ d)` is bounded by the weighted current of the coarsest
level, the weighted curls of the finest potential and the scale-free norms of the potentials.
It is read by the step of the expansion and of the stiffness of the class of a level, for the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`abs_le_add_of_sq_le_four_mul`; `wNormSq_eq_sum_links`; `wPair_sub_sq_le`; `abs_wPair_sub_le`;
`sum_plaq_shift_fst`; `sum_plaq_shift_snd`; `wCurlSq_nonneg`; `curlFace_part_sq_le`;
`curlFaceTerm_sq_le`; `abs_curlFaceTerm_le`; `chain_identity_at_second_weight`;
`chain_energy_le_at_second_weight`.
-/

set_option autoImplicit false

namespace Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D
open Aperanton.ExactLawOfThePullInWeightedNorms4D
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
open Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)

/-! ## Section 1. Two elementary forms -/

/-- From `x² ≤ 4 P Q` with `P, Q ≥ 0`: `|x| ≤ P + Q`. -/
theorem abs_le_add_of_sq_le_four_mul {x P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : x ^ 2 ≤ 4 * P * Q) : |x| ≤ P + Q := by
  have hle : x ^ 2 ≤ (P + Q) ^ 2 := by nlinarith [sq_nonneg (P - Q)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hle (add_nonneg hP hQ))

/-- The weighted squared norm as a sum over the links. -/
theorem wNormSq_eq_sum_links {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ)
    (g : Link4D M → ℝ) : wNormSq ω g = ∑ ℓ : Link4D M, ω ℓ.1 * g ℓ ^ 2 := by
  have s : ∑ ℓ : Link4D M, ω ℓ.1 * g ℓ ^ 2 =
      ∑ x : Site4D M, ∑ μ : Fin 4, ω x * g (x, μ) ^ 2 :=
    Fintype.sum_prod_type (fun ℓ : Link4D M ↦ ω ℓ.1 * g ℓ ^ 2)
  rw [s]
  unfold wNormSq
  exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _

/-! ## Section 2. The pairing with a weight at two weights -/

/-- **THE PAIRING AT TWO WEIGHTS.** For weights `w`, `ω` of the sites with
    `|w x - ω x| ≤ κ ω x` at every site:

      `(wPair w h Y - wPair ω h Y)² ≤ κ² wNormSq ω h wNormSq ω Y`. -/
theorem wPair_sub_sq_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w ω : Site4D M → ℝ) {κ : ℝ}
    (hκ : ∀ x : Site4D M, |w x - ω x| ≤ κ * ω x) (h Y : Link4D M → ℝ) :
    (wPair w h Y - wPair ω h Y) ^ 2 ≤ κ ^ 2 * (wNormSq ω h * wNormSq ω Y) := by
  have e : wPair w h Y - wPair ω h Y =
      ∑ ℓ : Link4D M, (w ℓ.1 - ω ℓ.1) * (h ℓ * Y ℓ) := by
    unfold wPair
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hcs := sq_sum_mul_mul_le (fun ℓ : Link4D M ↦ w ℓ.1 - ω ℓ.1) h Y
  have b : ∀ g : Link4D M → ℝ,
      ∑ ℓ : Link4D M, |w ℓ.1 - ω ℓ.1| * g ℓ ^ 2 ≤ κ * wNormSq ω g := by
    intro g
    rw [wNormSq_eq_sum_links, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hκ ℓ.1) (sq_nonneg _)
  have n : ∀ g : Link4D M → ℝ, 0 ≤ ∑ ℓ : Link4D M, |w ℓ.1 - ω ℓ.1| * g ℓ ^ 2 := fun g ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  rw [e]
  calc (∑ ℓ : Link4D M, (w ℓ.1 - ω ℓ.1) * (h ℓ * Y ℓ)) ^ 2
      ≤ (∑ ℓ : Link4D M, |w ℓ.1 - ω ℓ.1| * h ℓ ^ 2) *
          ∑ ℓ : Link4D M, |w ℓ.1 - ω ℓ.1| * Y ℓ ^ 2 := hcs
    _ ≤ κ * wNormSq ω h * (κ * wNormSq ω Y) := mul_le_mul (b h) (b Y) (n Y) ((n h).trans (b h))
    _ = κ ^ 2 * (wNormSq ω h * wNormSq ω Y) := by ring

/-- The pairing at two weights, with a free parameter: for every `s > 0`,
    `|wPair w h Y - wPair ω h Y| ≤ s wNormSq ω h + κ² (4 s)⁻¹ wNormSq ω Y`. -/
theorem abs_wPair_sub_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w ω : Site4D M → ℝ) {κ : ℝ}
    (hω : ∀ x : Site4D M, 0 ≤ ω x) (hκ : ∀ x : Site4D M, |w x - ω x| ≤ κ * ω x)
    (h Y : Link4D M → ℝ) {s : ℝ} (hs : 0 < s) :
    |wPair w h Y - wPair ω h Y| ≤ s * wNormSq ω h + κ ^ 2 * (4 * s)⁻¹ * wNormSq ω Y := by
  have hsq := wPair_sub_sq_le w ω hκ h Y
  have hA := wNormSq_nonneg ω hω h
  have hB := wNormSq_nonneg ω hω Y
  have hi : 0 < (4 * s)⁻¹ := inv_pos.mpr (by linarith)
  have hsi : 4 * s * (4 * s)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  refine abs_le_add_of_sq_le_four_mul (mul_nonneg hs.le hA)
    (mul_nonneg (mul_nonneg (sq_nonneg κ) hi.le) hB) (hsq.trans (le_of_eq ?_))
  linear_combination (-(κ ^ 2 * (wNormSq ω h * wNormSq ω Y))) * hsi

/-! ## Section 3. Sums over the plaquettes of a function of a far site -/

/-- The sum over the plaquettes of a function of the site at the end of the first direction is
    six times the sum over the sites. -/
theorem sum_plaq_shift_fst {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (F : Site4D M → ℝ) :
    ∑ P : Plaquette4D M, F (shiftSite4D P.1 P.2.1.1) = 6 * ∑ z : Site4D M, F z := by
  have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
  have s1 : ∑ P : Plaquette4D M, F (shiftSite4D P.1 P.2.1.1) =
      ∑ x : Site4D M, ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        F (shiftSite4D x pq.1.1) :=
    Fintype.sum_prod_type (fun P : Plaquette4D M ↦ F (shiftSite4D P.1 P.2.1.1))
  have hpq : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      ∑ x : Site4D M, F (shiftSite4D x pq.1.1) = ∑ z : Site4D M, F z := fun pq ↦
    Equiv.sum_comp (stepEquiv pq.1.1) F
  rw [s1, Finset.sum_comm, Finset.sum_congr rfl fun pq _ ↦ hpq pq, Finset.sum_const,
    Finset.card_univ, h6, nsmul_eq_mul]
  norm_num

/-- The sum over the plaquettes of a function of the site at the end of the second direction
    is six times the sum over the sites. -/
theorem sum_plaq_shift_snd {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (F : Site4D M → ℝ) :
    ∑ P : Plaquette4D M, F (shiftSite4D P.1 P.2.1.2) = 6 * ∑ z : Site4D M, F z := by
  have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
  have s1 : ∑ P : Plaquette4D M, F (shiftSite4D P.1 P.2.1.2) =
      ∑ x : Site4D M, ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        F (shiftSite4D x pq.1.2) :=
    Fintype.sum_prod_type (fun P : Plaquette4D M ↦ F (shiftSite4D P.1 P.2.1.2))
  have hpq : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      ∑ x : Site4D M, F (shiftSite4D x pq.1.2) = ∑ z : Site4D M, F z := fun pq ↦
    Equiv.sum_comp (stepEquiv pq.1.2) F
  rw [s1, Finset.sum_comm, Finset.sum_congr rfl fun pq _ ↦ hpq pq, Finset.sum_const,
    Finset.card_univ, h6, nsmul_eq_mul]
  norm_num

/-! ## Section 4. The term of the curl at the faces, at a weight with small steps -/

theorem wCurlSq_nonneg {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ)
    (hω : ∀ x : Site4D M, 0 ≤ ω x) (u : Link4D M → ℝ) : 0 ≤ wCurlSq ω u :=
  Finset.sum_nonneg fun P _ ↦ mul_nonneg (hω P.1) (sq_nonneg _)

/-- One of the two parts of the term of the curl at the faces: the steps of the weight along
    the direction `dir P` of every plaquette, times the curl, times the far link of the other
    direction. -/
theorem curlFace_part_sq_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hω : ∀ x : Site4D M, 0 ≤ ω x)
    (hbase : ∀ (x : Site4D M) (μ : Fin 4), |ω (stepEquiv μ x) - ω x| ≤ κ * ω x)
    (hend : ∀ (x : Site4D M) (μ : Fin 4), |ω (stepEquiv μ x) - ω x| ≤ κ * ω (stepEquiv μ x))
    (u : Link4D M → ℝ) (dir oth : Plaquette4D M → Fin 4)
    (hsum : ∀ F : Site4D M → ℝ,
      ∑ P : Plaquette4D M, F (shiftSite4D P.1 (dir P)) = 6 * ∑ z : Site4D M, F z) :
    (∑ P : Plaquette4D M, (ω (shiftSite4D P.1 (dir P)) - ω P.1) *
        (linPlaqCurl u P * u (shiftSite4D P.1 (dir P), oth P))) ^ 2 ≤
      6 * κ ^ 2 * (wCurlSq ω u * wNormSq ω u) := by
  have hcs := sq_sum_mul_mul_le
    (fun P : Plaquette4D M ↦ ω (shiftSite4D P.1 (dir P)) - ω P.1)
    (fun P : Plaquette4D M ↦ linPlaqCurl u P)
    (fun P : Plaquette4D M ↦ u (shiftSite4D P.1 (dir P), oth P))
  have b1 : ∑ P : Plaquette4D M,
      |ω (shiftSite4D P.1 (dir P)) - ω P.1| * linPlaqCurl u P ^ 2 ≤ κ * wCurlSq ω u := by
    unfold wCurlSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbase P.1 (dir P)) (sq_nonneg _)
  have hterm : ∀ P : Plaquette4D M, |ω (shiftSite4D P.1 (dir P)) - ω P.1| *
      u (shiftSite4D P.1 (dir P), oth P) ^ 2 ≤
      κ * (ω (shiftSite4D P.1 (dir P)) *
        ∑ ν : Fin 4, u (shiftSite4D P.1 (dir P), ν) ^ 2) := by
    intro P
    have h1 : |ω (shiftSite4D P.1 (dir P)) - ω P.1| ≤ κ * ω (shiftSite4D P.1 (dir P)) :=
      hend P.1 (dir P)
    have h2 : u (shiftSite4D P.1 (dir P), oth P) ^ 2 ≤
        ∑ ν : Fin 4, u (shiftSite4D P.1 (dir P), ν) ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 4 ↦ u (shiftSite4D P.1 (dir P), ν) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (oth P))
    calc |ω (shiftSite4D P.1 (dir P)) - ω P.1| * u (shiftSite4D P.1 (dir P), oth P) ^ 2
        ≤ κ * ω (shiftSite4D P.1 (dir P)) * u (shiftSite4D P.1 (dir P), oth P) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ κ * ω (shiftSite4D P.1 (dir P)) *
            ∑ ν : Fin 4, u (shiftSite4D P.1 (dir P), ν) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ (hω _))
      _ = κ * (ω (shiftSite4D P.1 (dir P)) *
            ∑ ν : Fin 4, u (shiftSite4D P.1 (dir P), ν) ^ 2) := by ring
  have hs := hsum (fun z : Site4D M ↦ ω z * ∑ ν : Fin 4, u (z, ν) ^ 2)
  have b2 : ∑ P : Plaquette4D M, |ω (shiftSite4D P.1 (dir P)) - ω P.1| *
      u (shiftSite4D P.1 (dir P), oth P) ^ 2 ≤ κ * (6 * wNormSq ω u) :=
    calc ∑ P : Plaquette4D M, |ω (shiftSite4D P.1 (dir P)) - ω P.1| *
          u (shiftSite4D P.1 (dir P), oth P) ^ 2
        ≤ ∑ P : Plaquette4D M, κ * (ω (shiftSite4D P.1 (dir P)) *
            ∑ ν : Fin 4, u (shiftSite4D P.1 (dir P), ν) ^ 2) :=
          Finset.sum_le_sum fun P _ ↦ hterm P
      _ = κ * ∑ P : Plaquette4D M, ω (shiftSite4D P.1 (dir P)) *
            ∑ ν : Fin 4, u (shiftSite4D P.1 (dir P), ν) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = κ * (6 * wNormSq ω u) := congrArg (fun t : ℝ ↦ κ * t) hs
  have n1 : 0 ≤ ∑ P : Plaquette4D M,
      |ω (shiftSite4D P.1 (dir P)) - ω P.1| * linPlaqCurl u P ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have n2 : 0 ≤ ∑ P : Plaquette4D M, |ω (shiftSite4D P.1 (dir P)) - ω P.1| *
      u (shiftSite4D P.1 (dir P), oth P) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  calc (∑ P : Plaquette4D M, (ω (shiftSite4D P.1 (dir P)) - ω P.1) *
        (linPlaqCurl u P * u (shiftSite4D P.1 (dir P), oth P))) ^ 2
      ≤ (∑ P : Plaquette4D M,
            |ω (shiftSite4D P.1 (dir P)) - ω P.1| * linPlaqCurl u P ^ 2) *
          ∑ P : Plaquette4D M, |ω (shiftSite4D P.1 (dir P)) - ω P.1| *
            u (shiftSite4D P.1 (dir P), oth P) ^ 2 := hcs
    _ ≤ κ * wCurlSq ω u * (κ * (6 * wNormSq ω u)) := mul_le_mul b1 b2 n2 (n1.trans b1)
    _ = 6 * κ ^ 2 * (wCurlSq ω u * wNormSq ω u) := by ring

/-- **THE TERM OF THE CURL AT THE FACES AT A WEIGHT WITH SMALL STEPS.** For a weight `ω` with no
    negative value whose steps along every link are at most `κ` times its value at both ends
    of the link:

      `curlFaceTerm ω u² ≤ 24 κ² wCurlSq ω u wNormSq ω u`. -/
theorem curlFaceTerm_sq_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hω : ∀ x : Site4D M, 0 ≤ ω x)
    (hbase : ∀ (x : Site4D M) (μ : Fin 4), |ω (stepEquiv μ x) - ω x| ≤ κ * ω x)
    (hend : ∀ (x : Site4D M) (μ : Fin 4), |ω (stepEquiv μ x) - ω x| ≤ κ * ω (stepEquiv μ x))
    (u : Link4D M → ℝ) :
    curlFaceTerm ω u ^ 2 ≤ 24 * κ ^ 2 * (wCurlSq ω u * wNormSq ω u) := by
  have e : curlFaceTerm ω u =
      (∑ P : Plaquette4D M, (ω (shiftSite4D P.1 P.2.1.1) - ω P.1) *
        (linPlaqCurl u P * u (shiftSite4D P.1 P.2.1.1, P.2.1.2))) -
      ∑ P : Plaquette4D M, (ω (shiftSite4D P.1 P.2.1.2) - ω P.1) *
        (linPlaqCurl u P * u (shiftSite4D P.1 P.2.1.2, P.2.1.1)) := by
    unfold curlFaceTerm curlFace
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ ↦ by ring
  have ha := curlFace_part_sq_le ω hκ hω hbase hend u (fun P ↦ P.2.1.1) (fun P ↦ P.2.1.2)
    sum_plaq_shift_fst
  have hb := curlFace_part_sq_le ω hκ hω hbase hend u (fun P ↦ P.2.1.2) (fun P ↦ P.2.1.1)
    sum_plaq_shift_snd
  have key : ∀ a b c : ℝ, a ^ 2 ≤ c → b ^ 2 ≤ c → (a - b) ^ 2 ≤ 4 * c := by
    intro a b c h1 h2
    nlinarith [sq_nonneg (a + b)]
  rw [e]
  calc ((∑ P : Plaquette4D M, (ω (shiftSite4D P.1 P.2.1.1) - ω P.1) *
          (linPlaqCurl u P * u (shiftSite4D P.1 P.2.1.1, P.2.1.2))) -
        ∑ P : Plaquette4D M, (ω (shiftSite4D P.1 P.2.1.2) - ω P.1) *
          (linPlaqCurl u P * u (shiftSite4D P.1 P.2.1.2, P.2.1.1))) ^ 2
      ≤ 4 * (6 * κ ^ 2 * (wCurlSq ω u * wNormSq ω u)) := key _ _ _ ha hb
    _ = 24 * κ ^ 2 * (wCurlSq ω u * wNormSq ω u) := by ring

/-- The term of the curl at the faces, with a free parameter: for every `t > 0`,
    `|curlFaceTerm ω u| ≤ t wCurlSq ω u + 6 κ² t⁻¹ wNormSq ω u`. -/
theorem abs_curlFaceTerm_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hω : ∀ x : Site4D M, 0 ≤ ω x)
    (hbase : ∀ (x : Site4D M) (μ : Fin 4), |ω (stepEquiv μ x) - ω x| ≤ κ * ω x)
    (hend : ∀ (x : Site4D M) (μ : Fin 4), |ω (stepEquiv μ x) - ω x| ≤ κ * ω (stepEquiv μ x))
    (u : Link4D M → ℝ) {t : ℝ} (ht : 0 < t) :
    |curlFaceTerm ω u| ≤ t * wCurlSq ω u + 6 * κ ^ 2 * t⁻¹ * wNormSq ω u := by
  have hsq := curlFaceTerm_sq_le ω hκ hω hbase hend u
  have hC := wCurlSq_nonneg ω hω u
  have hN := wNormSq_nonneg ω hω u
  have hti : 0 < t⁻¹ := inv_pos.mpr ht
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  refine abs_le_add_of_sq_le_four_mul (mul_nonneg ht.le hC)
    (mul_nonneg (mul_nonneg (by positivity) hti.le) hN) (hsq.trans (le_of_eq ?_))
  linear_combination (-(24 * κ ^ 2 * (wCurlSq ω u * wNormSq ω u))) * htt

/-! ## Section 5. The local energy identity with a second weight at the finest level -/

/-- **THE LOCAL ENERGY IDENTITY OF A CHAIN WITH A SECOND WEIGHT AT THE FINEST LEVEL.** Along a
    chain as in root 2644 and for ANY weight `ω` of the sites of the finest lattice:

      `Σ_{i < J} (aSeq i)⁻¹ wNormSq (w i) (h i) + wCurlSq ω (u J)
          = wPair (w 0) (h 0) (u 0) - Σ_{i < J} faceTerm (w i) (h i) (u (i + 1))
              - curlFaceTerm ω (u J) - (wPair (w J) (h J) (u J) - wPair ω (h J) (u J))`. -/
theorem chain_identity_at_second_weight (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (aSeq : ℕ → ℝ) (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    (hcur : ∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y)
    (ω : Site4D (scaleBox4D J Nc) → ℝ) :
    ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * wNormSq (w i) (h i) + wCurlSq ω (u J) =
      wPair (w 0) (h 0) (u 0) - ∑ i ∈ Finset.range J, faceTerm (w i) (h i) (u (i + 1)) -
        curlFaceTerm ω (u J) - (wPair (w J) (h J) (u J) - wPair ω (h J) (u J)) := by
  have t := chain_weighted_telescope Nc J aSeq h u w hpull hu hw J le_rfl
  have c := wPair_eq_wCurlSq_add hcur ω
  linear_combination t - c

/-- **THE ENERGY OF A CHAIN FROM ABOVE BY THE PAIRING AT THE COARSEST LEVEL AND THE THREE TERMS
    AT THE FACES.** Under the hypotheses of `chain_identity_at_second_weight`:

      `Σ_{i < J} (aSeq i)⁻¹ wNormSq (w i) (h i) + wCurlSq ω (u J)
          ≤ wPair (w 0) (h 0) (u 0) + Σ_{i < J} |faceTerm (w i) (h i) (u (i + 1))|
              + |curlFaceTerm ω (u J)| + |wPair (w J) (h J) (u J) - wPair ω (h J) (u J)|`. -/
theorem chain_energy_le_at_second_weight (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (aSeq : ℕ → ℝ) (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    (hcur : ∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y)
    (ω : Site4D (scaleBox4D J Nc) → ℝ) :
    ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * wNormSq (w i) (h i) + wCurlSq ω (u J) ≤
      wPair (w 0) (h 0) (u 0) + ∑ i ∈ Finset.range J, |faceTerm (w i) (h i) (u (i + 1))| +
        |curlFaceTerm ω (u J)| + |wPair (w J) (h J) (u J) - wPair ω (h J) (u J)| := by
  rw [chain_identity_at_second_weight Nc J aSeq h u w hpull hu hw hcur ω]
  have h1 : -(∑ i ∈ Finset.range J, faceTerm (w i) (h i) (u (i + 1))) ≤
      ∑ i ∈ Finset.range J, |faceTerm (w i) (h i) (u (i + 1))| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ neg_le_abs _
  have h2 := neg_le_abs (curlFaceTerm ω (u J))
  have h3 := neg_le_abs (wPair (w J) (h J) (u J) - wPair ω (h J) (u J))
  linarith

end

end Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D
