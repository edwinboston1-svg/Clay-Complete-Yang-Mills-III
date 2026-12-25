/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
import Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
import Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
import Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
/-!
# The stapled average of the block step is the stapled reading, and it contracts on Euclidean fields

Namespace
`Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linStapledAvg`, `linStapledPath`, `linFwdTrans`, `linCondStep`, `linLongTwoStep` of root 485;
`blockSite4D`, `condStepSite`, `faceOffsets4D` of root 469; `stapledReading`, `transportTerm`,
`pathCorner` of root 1516 with `blockSiteEquiv`, `stepTorus`, `frobNormSqC`, `linkL2NormSq` of
root 1347; `cornerN`, `cornerN_succ`, `sum_cube_split`, `siteGrad` of root 1544; the
contraction `linkL2NormSq_stapledReadingField_sub_le` of root 2306; `linStapledAvg_map_lin`
of root 2437; `stapAvg`, `StapContracts`, `seqStap` and the three statements of root 2477 that
take the contraction; `splitThrough` of root 2284; `linkNormSq` of root 2417.

## What it proves

1. `blockSiteEquiv_eq_blockSite4D`, `stepTorus_eq_shiftSite4D`: the block sites and the steps
   of the two sets of letters are the same. `condStepSite_blockSite4D_cornerN`,
   `linFwdTrans_dbl_eq`: the site of a stapled path after `k` steps is the block site of the
   corner `cornerN η σ k`, and the transport of the path is the sum over its four steps of the
   links at those sites.
2. `transportTerm_eq_linCondStep_sub`, `stapledReading_eq_linStapledAvg`: THE STAPLED READING
   OF ROOT 1516 IS THE STAPLED AVERAGE OF ROOT 485: for a matrix field `X` of the links of the
   lattice with doubled sides, `stapledReading X y μ = linStapledAvg X (y, μ)`.
3. `stapContracts_real_dbl`, `stapContracts_real`: THE CONTRACTION OF THE STAPLED AVERAGE
   MODULO GRADIENTS ON REAL LINK FIELDS with the constant `17/36`, for every pair of lattices,
   one the double of the other: `StapContracts ℝ Nc Nf (17/36)`.
4. `coordLin`, `stapContracts_euclidean`: the contraction passes from real fields to fields
   with values in a Euclidean space, with the same constant.
5. `seqStap_curl_le_euclidean`: THE HYPOTHESIS `hU` OF ROOT 2284 FOR THE STAPLED READINGS AT
   EVERY LEVEL, with no hypothesis on the reading:
   `curl (seqStap Ns j z) ≤ 505586 · curl (z)` for `j ≤ K`.
6. `splitThrough_step_seqStap_euclidean`: THE LADDER STEP AT EVERY LEVEL `j < K`:
   `splitThrough (seqStap Ns (j + 1)) curl |·|² c (a / (1 + (17/36) γ)) Y
      ≤ splitThrough (seqStap Ns j) curl |·|² c (a / γ) Z + a |Y - stapAvg Z|²`.
7. `norm_le_splitThrough_seqStap_add_kernel_euclidean`: THE MODULUS AT EVERY LEVEL `j ≤ K`:
   from the inequality of the chart `|Z|² ≤ Kp · curl (Z) + Kw · K' Z`:
   `|Z|² ≤ max (2 Kp · 505586 / c) (48 Kp / κ)
            · splitThrough (seqStap Ns j) curl |·|² c κ Z + Kw · K' Z`.

## The row

The library holds the stapled average of a block step in two sets of letters: `linStapledAvg`
of root 485 on `Link4D`, with values in any real module (the letters of roots 2417 to 2477),
and `stapledReading` of root 1516 on the torus with doubled sides, with values in complex
matrices (the letters of roots 1544, 1545, 1559, 2306). Root 2306 holds the contraction
`17/36` of the stapled reading modulo gradients; root 2477 holds the two hypotheses of the
ladder of root 2284 for the stapled readings at every level FROM that contraction in the
first set of letters. Here the two readings are identified term by term (the corner of a path
after `k` steps, the transport terms, the sixteen direct links as eight two-step wires in 24
orders), the contraction is carried to real fields through one by one matrices and to
Euclidean fields through the coordinates, and the statements of root 2477 stand with no
hypothesis on the reading, for the fields the charts of roots 2417 and 2445 use
(`EuclideanSpace ℝ (Fin n)`).

## The constants at the values the hypotheses force

`b2 = 17/36`: the compliance factor is at most `max (γ₀, 36/19)` at every level
(`stepCompliance_le` of root 2284). `KU = 505586`: the modulus of statement 7 is
`min (c / 505586, κ / 24) / (2 Kp)`. The desk reading for the curl of ONE stapled average
against the fine curl is 1.000000 (`proofplan_1219/vf/curlnorm.out`; double precision, no
part of a proof).

## The controls

At the desk. Statement 2 at a field `X` constant on the links of one direction `μ` and zero
on the others: both sides are twice the constant (sixteen links at the weight `1/8`; eight
wires of two links in 24 orders at the weight `1/192`) and the transport terms are zero.
Statement 3 at a gradient `ρ = grad φ`: the left side is zero at the function `φ`. Statement
4 at a space of one coordinate is statement 3.

## The field it works towards

The lower half of part (d1) of the rung theorem at every rung below the top with constants
free of the number of the rungs, in the readings of the kernel of the block step: the two
hypotheses `hK2` and `hU` of the ladder of root 2284, whose consumers are
`step_coercivity_of_splitThrough` and `norm_le_splitThrough_add_kernel` (root 2284) and
`midpointCoercive_boxMarginal_of_splitThrough_step` (root 2331), the input `hcoer` of the
step of root 851. The statements it is on the way to: `hrung` and `hmom` of
`annulus_moment_of_rung_contractions_and_level_differences` (root 2455) at the levels below
the top, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.BalabanBlockPropagatorCoercivity4D
  (Torus4D LinkTorus4D Cube stepTorus frobNormSqC linkL2NormSq)
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
  (pathCorner transportTerm stapledTransport stapledReading)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
  (siteGrad cornerN cornerN_zero cornerN_succ sum_cube_split)
open Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
  (stapledReadingField cornerLift linkL2NormSq_stapledReadingField_sub_le)
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
  (linStapledAvg_map_lin)
open private shiftSite4D_blockSite4D_of_false from Aperanton.OneLoopBackgroundDetShift4D

/-! ## Section 1. The sites of the two sets of letters -/

/-- The forward step of the torus is the shift of the lattice model. -/
theorem stepTorus_eq_shiftSite4D {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (x : Site4D M)
    (α : Fin 4) : stepTorus x α = shiftSite4D x α := rfl

/-- The block site of the stapled reading is the block site of the stapled paths. -/
theorem blockSiteEquiv_eq_blockSite4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (y : Site4D N)
    (c : Fin 4 → Bool) :
    Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N) (y, c) =
      blockSite4D (Nf := fun μ ↦ 2 * N μ) y c := by
  funext ρ
  simp only [Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv,
    Aperanton.BalabanBlockPropagatorCoercivity4D.blockCoord1D, Equiv.coe_fn_mk, blockSite4D,
    dblSite4D, fineOffset, boolStep, Pi.add_apply]
  rcases Bool.eq_false_or_eq_true (c ρ) with h | h <;> simp [h]

/-- THE CORNERS OF A PATH: the conditional step `k` of a path carries the block site of the
    corner before the step to the block site of the corner after it. -/
theorem condStepSite_blockSite4D_cornerN {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (y : Site4D N)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    condStepSite (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ k.val)) (σ k)
        (η (σ k)) =
      blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ (k.val + 1)) := by
  rw [cornerN_succ]
  by_cases hη : η (σ k) = true
  · have hc : cornerN η σ k.val (σ k) = false := by simp [cornerN]
    rw [ite_eq_left hη, hη]
    exact shiftSite4D_blockSite4D_of_false y hc
  · have hη' : η (σ k) = false := by simpa using hη
    rw [ite_eq_right hη, hη']
    rfl

/-- The transport of a path from the corner of a block is the sum over its four steps of the
    links at the block sites of its corners. -/
theorem linFwdTrans_dbl_eq {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (A : Link4D (fun μ ↦ 2 * N μ) → E) (y : Site4D N) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans A (dblSite4D (Nf := fun μ ↦ 2 * N μ) y) η σ =
      ∑ k : Fin 4, linCondStep A
        (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ k.val)) (σ k) (η (σ k)) := by
  have h0 : dblSite4D (Nf := fun μ ↦ 2 * N μ) y =
      blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 0) := by
    rw [cornerN_zero]
    funext ρ
    simp [blockSite4D]
  have h1 : condStepSite (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 0)) (σ 0)
      (η (σ 0)) = blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 1) :=
    condStepSite_blockSite4D_cornerN y η σ 0
  have h2 : condStepSite (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 1)) (σ 1)
      (η (σ 1)) = blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 2) :=
    condStepSite_blockSite4D_cornerN y η σ 1
  have h3 : condStepSite (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 2)) (σ 2)
      (η (σ 2)) = blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 3) :=
    condStepSite_blockSite4D_cornerN y η σ 2
  rw [Fin.sum_univ_four]
  change linFwdTrans A (dblSite4D (Nf := fun μ ↦ 2 * N μ) y) η σ =
    linCondStep A (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 0)) (σ 0) (η (σ 0)) +
      linCondStep A (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 1)) (σ 1) (η (σ 1)) +
      linCondStep A (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 2)) (σ 2) (η (σ 2)) +
      linCondStep A (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ 3)) (σ 3) (η (σ 3))
  unfold linFwdTrans
  dsimp only
  rw [h0, h1, h2, h3]

/-! ## Section 2. The two stapled averages are one map -/

/-- One term of the transport of the stapled reading is the difference of the two conditional
    steps of the stapled path at the corner of the step. -/
theorem transportTerm_eq_linCondStep_sub {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (y : Site4D N) (μ : Fin 4)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    transportTerm X y μ η σ k =
      linCondStep X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (cornerN η σ k.val)) (σ k)
          (η (σ k)) -
        linCondStep X
          (blockSite4D (Nf := fun μ ↦ 2 * N μ) (shiftSite4D y μ) (cornerN η σ k.val)) (σ k)
          (η (σ k)) := by
  unfold transportTerm linCondStep
  rw [show pathCorner η σ k = cornerN η σ k.val from rfl,
    blockSiteEquiv_eq_blockSite4D y (cornerN η σ k.val),
    blockSiteEquiv_eq_blockSite4D (stepTorus y μ) (cornerN η σ k.val),
    stepTorus_eq_shiftSite4D]
  cases η (σ k) <;> simp

/-- **THE STAPLED READING OF ROOT 1516 IS THE STAPLED AVERAGE OF ROOT 485.** For a matrix field
    `X` of the links of the lattice with doubled sides, a coarse site `y` and a direction `μ`:
    `stapledReading X y μ = linStapledAvg X (y, μ)`. -/
theorem stapledReading_eq_linStapledAvg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (y : Site4D N) (μ : Fin 4) :
    stapledReading X y μ = linStapledAvg (Nf := fun μ ↦ 2 * N μ) (Nc := N) X (y, μ) := by
  have hc : ∀ (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ), ((r : ℝ) : ℂ) • M = r • M := by
    intro r M
    ext i j
    simp [Matrix.smul_apply]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hpath : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      linStapledPath (Nf := fun μ ↦ 2 * N μ) (Nc := N) X (y, μ) η σ =
        (∑ k : Fin 4, transportTerm X y μ η σ k) +
          (X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y η, μ) +
            X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (Function.update η μ true), μ)) := by
    intro η hη σ
    have hημ : η μ = false := (Finset.mem_filter.mp hη).2
    have hlong : linLongTwoStep X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y η) μ =
        X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y η, μ) +
          X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (Function.update η μ true), μ) := by
      unfold linLongTwoStep
      rw [shiftSite4D_blockSite4D_of_false y hημ]
    change linFwdTrans X (dblSite4D (Nf := fun μ ↦ 2 * N μ) y) η σ +
        linLongTwoStep X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y η) μ -
        linFwdTrans X (dblSite4D (Nf := fun μ ↦ 2 * N μ) (shiftSite4D y μ)) η σ = _
    rw [linFwdTrans_dbl_eq X y η σ, linFwdTrans_dbl_eq X (shiftSite4D y μ) η σ, hlong,
      Finset.sum_congr rfl (fun k _ ↦ transportTerm_eq_linCondStep_sub X y μ η σ k),
      Finset.sum_sub_distrib]
    abel
  have hface : ∀ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        linStapledPath (Nf := fun μ ↦ 2 * N μ) (Nc := N) X (y, μ) η σ =
      (∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm X y μ η σ k) +
        (24 : ℝ) • (X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y η, μ) +
          X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (Function.update η μ true), μ)) := by
    intro η hη
    rw [Finset.sum_congr rfl (fun σ _ ↦ hpath η hη σ), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, hcard_perm, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  have hcube : ∑ η ∈ faceOffsets4D μ,
        (X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y η, μ) +
          X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y (Function.update η μ true), μ)) =
      ∑ ε : Cube 4, X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y ε, μ) :=
    (sum_cube_split μ (fun ε : Cube 4 ↦ X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y ε, μ))).symm
  have hR : linStapledAvg (Nf := fun μ ↦ 2 * N μ) (Nc := N) X (y, μ) =
      (1 / 192 : ℝ) • ((∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
          transportTerm X y μ η σ k) +
        (24 : ℝ) • ∑ ε : Cube 4, X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y ε, μ)) := by
    change (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      linStapledPath (Nf := fun μ ↦ 2 * N μ) (Nc := N) X (y, μ) η σ = _
    rw [Finset.sum_congr rfl hface, Finset.sum_add_distrib, ← Finset.smul_sum, hcube]
  have hL : stapledReading X y μ =
      (1 / 8 : ℝ) • (∑ ε : Cube 4, X (blockSite4D (Nf := fun μ ↦ 2 * N μ) y ε, μ)) +
        (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
          transportTerm X y μ η σ k := by
    unfold stapledReading stapledTransport
    rw [hc, hc]
    simp only [blockSiteEquiv_eq_blockSite4D]
    rfl
  have e : (1 / 192 : ℝ) * 24 = 1 / 8 := by norm_num
  rw [hL, hR, smul_add, smul_smul, e, add_comm]

/-! ## Section 3. The contraction on real link fields -/

/-- The real part of the entry of a one by one complex matrix, as a real linear map. -/
def reEntry : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℝ] ℝ where
  toFun M := (M 0 0).re
  map_add' A B := by simp
  map_smul' r A := by simp

/-- The one by one matrix field of a real link field. -/
def oneByOneField {M : Fin 4 → ℕ} (ρ : Link4D M → ℝ) :
    Link4D M → Matrix (Fin 1) (Fin 1) ℂ :=
  fun e ↦ Matrix.of fun _ _ ↦ ((ρ e : ℝ) : ℂ)

theorem reEntry_oneByOneField {M : Fin 4 → ℕ} (ρ : Link4D M → ℝ) (e : Link4D M) :
    reEntry (oneByOneField ρ e) = ρ e := by
  change ((oneByOneField ρ e) 0 0).re = ρ e
  simp [oneByOneField]

theorem frobNormSqC_oneByOneField {M : Fin 4 → ℕ} (ρ : Link4D M → ℝ) (e : Link4D M) :
    frobNormSqC (oneByOneField ρ e) = ρ e ^ 2 := by
  simp [frobNormSqC, oneByOneField]

theorem sq_reEntry_le_frobNormSqC (M : Matrix (Fin 1) (Fin 1) ℂ) :
    reEntry M ^ 2 ≤ frobNormSqC M := by
  have h : frobNormSqC M = (M 0 0).re ^ 2 + (M 0 0).im ^ 2 := by
    simp [frobNormSqC]
  rw [h]
  change (M 0 0).re ^ 2 ≤ _
  nlinarith [sq_nonneg (M 0 0).im]

/-- **THE CONTRACTION OF THE STAPLED AVERAGE MODULO GRADIENTS ON REAL LINK FIELDS,** on a
    lattice and the lattice with doubled sides: `StapContracts` with the constant `17/36`. -/
theorem stapContracts_real_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] :
    StapContracts ℝ N (fun μ ↦ 2 * N μ) (17 / 36) := by
  intro ρ
  obtain ⟨g, hg⟩ : ∃ g : Torus4D N → Matrix (Fin 1) (Fin 1) ℂ,
      linkL2NormSq (stapledReadingField (oneByOneField ρ) -
          stapledReadingField (siteGrad (cornerLift g))) ≤
        17 / 36 * linkL2NormSq (oneByOneField ρ) :=
    ⟨_, linkL2NormSq_stapledReadingField_sub_le (oneByOneField ρ)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site4D (fun μ ↦ 2 * N μ) → ℝ,
      ∀ x, φ x = -((cornerLift g x) 0 0).re := ⟨_, fun _ ↦ rfl⟩
  refine ⟨φ, ?_⟩
  have e1 : (fun e : Link4D (fun μ ↦ 2 * N μ) ↦ reEntry (oneByOneField ρ e)) = ρ :=
    funext fun e ↦ reEntry_oneByOneField ρ e
  have e2 : (fun e : Link4D (fun μ ↦ 2 * N μ) ↦ reEntry (siteGrad (cornerLift g) e)) =
      latticeGrad4D φ := by
    funext e
    change ((cornerLift g e.1 - cornerLift g (stepTorus e.1 e.2)) 0 0).re =
      φ (shiftSite4D e.1 e.2) - φ e.1
    rw [hφ, hφ, stepTorus_eq_shiftSite4D, Matrix.sub_apply, Complex.sub_re]
    ring
  have hD : ∀ ℓ : Link4D N,
      (stapAvg (Nc := N) ρ - stapAvg (Nc := N) (latticeGrad4D φ)) ℓ =
        reEntry ((stapledReadingField (oneByOneField ρ) -
          stapledReadingField (siteGrad (cornerLift g))) ℓ) := by
    intro ℓ
    obtain ⟨y, μ⟩ := ℓ
    change linStapledAvg (Nf := fun μ ↦ 2 * N μ) (Nc := N) ρ (y, μ) -
        linStapledAvg (Nf := fun μ ↦ 2 * N μ) (Nc := N) (latticeGrad4D φ) (y, μ) =
      reEntry (stapledReading (oneByOneField ρ) y μ -
        stapledReading (siteGrad (cornerLift g)) y μ)
    rw [stapledReading_eq_linStapledAvg (oneByOneField ρ) y μ,
      stapledReading_eq_linStapledAvg (siteGrad (cornerLift g)) y μ, map_sub,
      ← linStapledAvg_map_lin reEntry, ← linStapledAvg_map_lin reEntry, e1, e2]
  calc linkNormSq (stapAvg (Nc := N) ρ - stapAvg (Nc := N) (latticeGrad4D φ))
      = ∑ ℓ : Link4D N, reEntry ((stapledReadingField (oneByOneField ρ) -
          stapledReadingField (siteGrad (cornerLift g))) ℓ) ^ 2 := by
        unfold linkNormSq
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [hD ℓ, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ ℓ : Link4D N, frobNormSqC ((stapledReadingField (oneByOneField ρ) -
          stapledReadingField (siteGrad (cornerLift g))) ℓ) :=
        Finset.sum_le_sum fun ℓ _ ↦ sq_reEntry_le_frobNormSqC _
    _ = linkL2NormSq (stapledReadingField (oneByOneField ρ) -
          stapledReadingField (siteGrad (cornerLift g))) := rfl
    _ ≤ 17 / 36 * linkL2NormSq (oneByOneField ρ) := hg
    _ = 17 / 36 * linkNormSq ρ := by
        unfold linkL2NormSq linkNormSq
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [frobNormSqC_oneByOneField, Real.norm_eq_abs, sq_abs]

/-- **THE CONTRACTION ON REAL LINK FIELDS FOR EVERY PAIR OF LATTICES, ONE THE DOUBLE OF THE
    OTHER:** `StapContracts ℝ Nc Nf (17/36)`. -/
theorem stapContracts_real {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) : StapContracts ℝ Nc Nf (17 / 36) := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact stapContracts_real_dbl

/-! ## Section 4. The contraction on fields with values in a Euclidean space -/

/-- The coordinate of a point of a Euclidean space, as a real linear map. -/
def coordLin {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **THE CONTRACTION PASSES FROM REAL FIELDS TO FIELDS WITH VALUES IN A EUCLIDEAN SPACE,** with
    the same constant: the stapled average acts on each coordinate. -/
theorem stapContracts_euclidean {ι : Type*} [Fintype ι] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {b : ℝ} (h : StapContracts ℝ Nc Nf b) :
    StapContracts (EuclideanSpace ℝ ι) Nc Nf b := by
  intro ρ
  choose φ hφ using fun i : ι ↦ h (fun e ↦ ρ e i)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Site4D Nf → EuclideanSpace ℝ ι, ∀ x i, Φ x i = φ i x :=
    ⟨fun x ↦ WithLp.toLp 2 (fun i ↦ φ i x), fun _ _ ↦ rfl⟩
  refine ⟨Φ, ?_⟩
  have hcoord : ∀ (i : ι) (ℓ : Link4D Nc),
      (stapAvg (Nc := Nc) ρ - stapAvg (Nc := Nc) (latticeGrad4D Φ)) ℓ i =
        (stapAvg (Nc := Nc) (fun e ↦ ρ e i) - stapAvg (Nc := Nc) (latticeGrad4D (φ i))) ℓ := by
    intro i ℓ
    have e1 : (fun e : Link4D Nf ↦ coordLin i (ρ e)) = fun e ↦ ρ e i := rfl
    have e2 : (fun e : Link4D Nf ↦ coordLin i (latticeGrad4D Φ e)) = latticeGrad4D (φ i) := by
      funext e
      change (Φ (shiftSite4D e.1 e.2) - Φ e.1) i = φ i (shiftSite4D e.1 e.2) - φ i e.1
      rw [PiLp.sub_apply, hΦ, hΦ]
    change coordLin i (linStapledAvg (Nc := Nc) ρ ℓ -
      linStapledAvg (Nc := Nc) (latticeGrad4D Φ) ℓ) = _
    rw [map_sub, ← linStapledAvg_map_lin (coordLin i), ← linStapledAvg_map_lin (coordLin i),
      e1, e2]
    rfl
  have hnorm : ∀ ℓ : Link4D Nc,
      ‖(stapAvg (Nc := Nc) ρ - stapAvg (Nc := Nc) (latticeGrad4D Φ)) ℓ‖ ^ 2 =
        ∑ i : ι, ‖(stapAvg (Nc := Nc) (fun e ↦ ρ e i) -
          stapAvg (Nc := Nc) (latticeGrad4D (φ i))) ℓ‖ ^ 2 := by
    intro ℓ
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoord i ℓ, Real.norm_eq_abs, sq_abs]
  calc linkNormSq (stapAvg (Nc := Nc) ρ - stapAvg (Nc := Nc) (latticeGrad4D Φ))
      = ∑ i : ι, linkNormSq (stapAvg (Nc := Nc) (fun e ↦ ρ e i) -
          stapAvg (Nc := Nc) (latticeGrad4D (φ i))) := by
        unfold linkNormSq
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ℓ _ ↦ hnorm ℓ
    _ ≤ ∑ i : ι, b * linkNormSq (fun e ↦ ρ e i) := Finset.sum_le_sum fun i _ ↦ hφ i
    _ = b * linkNormSq ρ := by
        rw [← Finset.mul_sum]
        congr 1
        unfold linkNormSq
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]

/-! ## Section 5. The ladder in the readings of the kernel, with no hypothesis on the reading -/

/-- **THE HYPOTHESIS `hU` OF THE MODULUS OF ROOT 2284 FOR THE STAPLED READINGS AT EVERY LEVEL,**
    for fields with values in a Euclidean space: the curl form of the stapled reading of a
    finest field at any level `j ≤ K` is at most `505586` times its curl form. -/
theorem seqStap_curl_le_euclidean {ι : Type*} [Fintype ι] (Ns : ℕ → Fin 4 → ℕ)
    [∀ j μ, NeZero (Ns j μ)] {K : ℕ} (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ)
    {j : ℕ} (hj : j ≤ K) (z : Link4D (Ns 0) → EuclideanSpace ℝ ι) :
    coarseCurlForm (seqStap Ns j z) ≤ 505586 * coarseCurlForm z :=
  seqStap_curl_le_of_contraction Ns hNs
    (fun j hj ↦ stapContracts_euclidean (stapContracts_real (hNs j hj))) hj z

/-- **THE LADDER STEP AT EVERY LEVEL FOR THE STAPLED READINGS,** for fields with values in a
    Euclidean space: the compliance factor `γ` of the remainder becomes `1 + (17/36) γ`. -/
theorem splitThrough_step_seqStap_euclidean {ι : Type*} [Fintype ι] (Ns : ℕ → Fin 4 → ℕ)
    [∀ j μ, NeZero (Ns j μ)] {K : ℕ} (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ)
    {j : ℕ} (hj : j < K) {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ)
    (Z : Link4D (Ns j) → EuclideanSpace ℝ ι) (Y : Link4D (Ns (j + 1)) → EuclideanSpace ℝ ι) :
    splitThrough (seqStap Ns (j + 1)) coarseCurlForm linkNormSq c
        (a / (1 + γ * (17 / 36))) Y ≤
      splitThrough (seqStap Ns j) coarseCurlForm linkNormSq c (a / γ) Z +
        a * linkNormSq (Y - stapAvg (Nc := Ns (j + 1)) Z) :=
  splitThrough_step_seqStap Ns hNs hj (by norm_num)
    (stapContracts_euclidean (stapContracts_real (hNs j hj))) hc ha hγ Z Y

/-- **THE MODULUS AT EVERY LEVEL FOR THE STAPLED READINGS, WITH NO NUMBER OF LEVELS IN IT,** for
    fields with values in a Euclidean space: from the inequality of the chart
    `|Z|² ≤ Kp · curl (Z) + Kw · K' Z` at a field `Z` of the level `j ≤ K`:

        |Z|² ≤ max (2 Kp · 505586 / c) (48 Kp / κ)
                 · splitThrough (seqStap Ns j) curl |·|² c κ Z + Kw · K' Z. -/
theorem norm_le_splitThrough_seqStap_add_kernel_euclidean {ι : Type*} [Fintype ι]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {j : ℕ} (hj : j ≤ K)
    {K' : (Link4D (Ns j) → EuclideanSpace ℝ ι) → ℝ} {Kp Kw c κ : ℝ} (hKp : 0 ≤ Kp)
    (hc : 0 < c) (hκ : 0 < κ) {Z : Link4D (Ns j) → EuclideanSpace ℝ ι}
    (hchart : linkNormSq Z ≤ Kp * coarseCurlForm Z + Kw * K' Z) :
    linkNormSq Z ≤ max (2 * Kp * 505586 / c) (2 * Kp * 24 / κ) *
        splitThrough (seqStap Ns j) coarseCurlForm linkNormSq c κ Z + Kw * K' Z := by
  have h := norm_le_splitThrough_seqStap_add_kernel Ns hNs (b := 17 / 36) (θ := 1 / 2)
    (Mc := 10533) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj ↦ stapContracts_euclidean (stapContracts_real (hNs j hj))) hj hKp hc hκ hchart
  have e : (2 + 48 * (10533 : ℝ)) = 505586 := by norm_num
  rw [e] at h
  exact h

end

end Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
