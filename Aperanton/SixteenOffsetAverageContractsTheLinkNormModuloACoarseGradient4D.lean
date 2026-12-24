/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
import Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
import Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
import Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
/-!
# The average over all sixteen offsets contracts the link norm modulo a coarse gradient

Namespace `Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`allOffsetsAvg`, `shiftedDecimation`, `coarseCurlForm` and the two bounds of root 2466 (the
average of the stapled paths of a coarse link over all sixteen offsets of its block, in the
order of the axes); `linStapledPath`, `linFwdTrans` of root 485; `latticeGrad4D` of root 864;
`fineBlock4D` of root 852; `splitThrough`, `splitThrough_step` of root 2284; `fineCurlForm`,
`linkNormSq` of root 2417; `stapReading` of root 2445.

## What it proves

1. `allOffsetsAvg_eq_avgDecimation_sub_grad`:
   `allOffsetsAvg A = avgDecimation A - latticeGrad4D (avgConnector A)`: the average of the
   decimations at the sixteen offsets less the coarse gradient of the averaged connectors.
2. `sum_avgDecimation_sq_le`: `Σ_ℓ |avgDecimation A ℓ|² ≤ (1/4) Σ_e |A e|²`;
   `sum_allOffsetsAvg_add_grad_sq_le`: the same for `allOffsetsAvg A` with the gradient
   added back.
3. `linStapledPath_latticeGrad`: every stapled path of the coarse link `(x, μ)` reads a fine
   gradient `grad φ` as `φ (2 (x + e_μ)) - φ (2 x)`; `allOffsetsAvg_latticeGrad`: the average
   of a fine gradient is the coarse gradient of the restriction to the corners of the blocks.
4. `exists_grad_allOffsetsAvg_sub_sq_le`: for every fine field `ρ` there is `φ` with
   `Σ_ℓ |allOffsetsAvg ρ ℓ - allOffsetsAvg (grad φ) ℓ|² ≤ (1/4) Σ_e |ρ e|²`.
   `hK2_allOffsetsAvg`: THE HYPOTHESIS `hK2` of `splitThrough_step` (root 2284) on three
   lattices, each the double of the next, for the sixteen-offset readings, with `b2 = 1/4`.
5. `splitThrough_step_allOffsetsAvg`: the step of root 2284 on the three lattices:
   `splitThrough (avg ∘ avg) curl |·|² c (a / (1 + γ / 4)) Y
      ≤ splitThrough avg curl |·|² c (a / γ) Z + a |Y - avg Z|²`.
6. `avgReading`; `splitThrough_stap_ge_avgReading`: for `0 ≤ κ`, `0 < t`, `1024 κ / t ≤ c`:
   `splitThrough avgReading fineCurlForm linkNormSq (c - 1024 κ / t) (κ / (1 + t)) Y
      ≤ splitThrough stapReading fineCurlForm linkNormSq c κ Y`;
   `splitThrough_avgReading_ge_coarse`: for `0 ≤ c`, `0 ≤ κ`:
   `splitThrough id coarseCurlForm linkNormSq c κ Y
      ≤ splitThrough avgReading fineCurlForm linkNormSq c κ Y`.

## The row

Root 2284 carries the split form of the effective weight through a step of the ladder from
two hypotheses on the block average: the contraction `hK2` of the remainders modulo the
directions the finest form does not see, with `b2 < 1`, and the bound `hU` of the curl form
of the iterated block average by the finest curl form. Root 2306 holds `hK2` for the stapled
reading of root 1516 (matrix fields on `Torus4D`) with `b2 = 17/36`. Here `hK2` is held for
the average over all sixteen offsets, in the letters of roots 485 and 2445 (`linStapledPath`
on `Link4D`, values in a real inner product space), with `b2 = 1/4`: by statement 1 the
connectors of the sixteen paths are a coarse gradient, which is the reading of the gradient
of a function constant on the blocks (statement 3), and what is left is the average of the
sixteen decimations, in which each fine link of a direction is read twice with the weight
`1/16` (statement 2). Statement 6 passes from the split form through the stapled reading of
root 2445 to the split form through the sixteen-offset reading.

## The constants at the values the hypotheses force

`b2 = 1/4`: the compliance factors `γ (k + 1) = 1 + γ k / 4` of root 2284 are at most
`max (γ₀, 4/3)` (`stepCompliance_le`); from `γ₀ = 1`: `1.25`, `1.3125`, `1.328`, with the
limit `4/3`. The `1/4` is attained on a field constant in space (the controls); the desk
reading in double precision is `0.250000` (`proofplan_1219/vf/qnorm3.out`, rows (c) and (d);
no part of a proof). For the stapled average the same reading is `17/36` (`qnorm2.out`;
root 2306), and `53/12` with no gradient taken out (`qnorm.out`).

## The controls

At the desk. `A (y, μ) = a_μ` at every site: `avgConnector A` is constant in the coarse
site, `avgDecimation A (x, μ) = 2 a_μ`, and statement 2 is an equality (a coarse lattice of
`n` sites: `4 n Σ_μ |a_μ|²` on both sides). `A` a fine gradient: statement 3. `κ = 0` in
statement 6: both sides are zero.

## The field it works towards

The lower half of part (d1) of the rung theorem at the rungs below the top with constants
free of the number of the rungs: the hypothesis `hK2` of `splitThrough_step` (root 2284),
whose consumers are `step_coercivity_of_splitThrough` (root 2284) and
`midpointCoercive_boxMarginal_of_splitThrough_step` (root 2331), the input `hcoer` of the
step of root 851. The statements it is on the way to: `hrung` and `hmom` of
`annulus_moment_of_rung_contractions_and_level_differences` (root 2455) at the levels below
the top, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open private shift2_blockSite4D_cbh
  from Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open private condStepSite_four_from_dbl from Aperanton.OneLoopBackgroundDetShift4D
open private linPlaqCurl_add_grad_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-! ## Section 1. The average over all sixteen offsets is a decimation less a coarse gradient -/

/-- The average over the sixteen offsets of the transverse paths from the corner of the block
    of a coarse site, in the order of the axes: a function of the coarse sites. -/
def avgConnector {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) (x : Site4D Nc) : E :=
  (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, linFwdTrans A (dblSite4D x) η 1

/-- The average over the sixteen offsets of the decimations of a fine field. -/
def avgDecimation {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) (ℓ : Link4D Nc) : E :=
  (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, shiftedDecimation (Nc := Nc) η A ℓ

/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS IS A DECIMATION LESS A COARSE GRADIENT.** The
    connectors of the sixteen paths of a coarse link are the two values, at the ends of the
    link, of one function of the coarse sites. -/
theorem allOffsetsAvg_eq_avgDecimation_sub_grad {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → E) (ℓ : Link4D Nc) :
    allOffsetsAvg (Nc := Nc) A ℓ =
      avgDecimation (Nc := Nc) A ℓ - latticeGrad4D (avgConnector (Nc := Nc) A) ℓ := by
  have e : ∀ η : Fin 4 → Bool, linStapledPath A ℓ η 1 =
      linFwdTrans A (dblSite4D ℓ.1) η 1 + shiftedDecimation (Nc := Nc) η A ℓ -
        linFwdTrans A (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η 1 := fun η ↦ rfl
  unfold allOffsetsAvg avgDecimation latticeGrad4D avgConnector
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
  abel

/-! ## Section 2. The average of the decimations contracts the link norm by one quarter -/

theorem norm_sq_shiftedDecimation_le {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} (η : Fin 4 → Bool) (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) :
    ‖shiftedDecimation (Nc := Nc) η A (x, μ)‖ ^ 2 ≤
      2 * (‖A (blockSite4D x η, μ)‖ ^ 2 + ‖A (blockSite4D x η + unitSite μ, μ)‖ ^ 2) := by
  have e : shiftedDecimation (Nc := Nc) η A (x, μ) =
      A (blockSite4D x η, μ) + A (blockSite4D x η + unitSite μ, μ) :=
    linLongTwoStep_eq_addTwoStep A (blockSite4D x η) μ
  rw [e]
  have h := norm_add_le (A (blockSite4D x η, μ)) (A (blockSite4D x η + unitSite μ, μ))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [h2, sq_nonneg (‖A (blockSite4D x η, μ)‖ -
    ‖A (blockSite4D x η + unitSite μ, μ)‖)]

/-- **THE AVERAGE OF THE DECIMATIONS CONTRACTS THE LINK NORM BY ONE QUARTER.** Each fine link
    of a direction is read by two of the decimations of the sixteen offsets, once as the first
    and once as the second of the two links. -/
theorem sum_avgDecimation_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ ℓ : Link4D Nc, ‖avgDecimation (Nc := Nc) A ℓ‖ ^ 2) ≤
      (1 / 4 : ℝ) * ∑ e : Link4D Nf, ‖A e‖ ^ 2 := by
  have hμ : ∀ μ : Fin 4,
      (∑ x : Site4D Nc, ‖avgDecimation (Nc := Nc) A (x, μ)‖ ^ 2) ≤
        (1 / 4 : ℝ) * ∑ y : Site4D Nf, ‖A (y, μ)‖ ^ 2 := by
    intro μ
    have hpt : ∀ x : Site4D Nc, ‖avgDecimation (Nc := Nc) A (x, μ)‖ ^ 2 ≤
        (1 / 8 : ℝ) * ((∑ η : Fin 4 → Bool, ‖A (blockSite4D x η, μ)‖ ^ 2) +
          ∑ η : Fin 4 → Bool, ‖A (blockSite4D x η + unitSite μ, μ)‖ ^ 2) := by
      intro x
      have hJ := norm_sq_avg16_le
        (fun η : Fin 4 → Bool ↦ shiftedDecimation (Nc := Nc) η A (x, μ))
      have hs := Finset.sum_le_sum fun (η : Fin 4 → Bool)
        (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦
          norm_sq_shiftedDecimation_le η A x μ
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
      have e : avgDecimation (Nc := Nc) A (x, μ) =
          (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, shiftedDecimation (Nc := Nc) η A (x, μ) := rfl
      rw [e]
      linarith [hJ, hs]
    have k1 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, ‖A (blockSite4D x η, μ)‖ ^ 2) =
        ∑ y : Site4D Nf, ‖A (y, μ)‖ ^ 2 := by
      have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖A (y, μ)‖ ^ 2) 0
      simpa only [add_zero] using h
    have k2 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
        ‖A (blockSite4D x η + unitSite μ, μ)‖ ^ 2) = ∑ y : Site4D Nf, ‖A (y, μ)‖ ^ 2 :=
      sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖A (y, μ)‖ ^ 2) (unitSite μ)
    have hsum := Finset.sum_le_sum fun (x : Site4D Nc)
      (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, k1, k2] at hsum
    linarith [hsum]
  have eL : (∑ ℓ : Link4D Nc, ‖avgDecimation (Nc := Nc) A ℓ‖ ^ 2) =
      ∑ μ : Fin 4, ∑ x : Site4D Nc, ‖avgDecimation (Nc := Nc) A (x, μ)‖ ^ 2 :=
    Fintype.sum_prod_type_right (fun ℓ : Link4D Nc ↦ ‖avgDecimation (Nc := Nc) A ℓ‖ ^ 2)
  have eR : (∑ e : Link4D Nf, ‖A e‖ ^ 2) = ∑ μ : Fin 4, ∑ y : Site4D Nf, ‖A (y, μ)‖ ^ 2 :=
    Fintype.sum_prod_type_right (fun e : Link4D Nf ↦ ‖A e‖ ^ 2)
  rw [eL, eR, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ hμ μ

/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS CONTRACTS THE LINK NORM MODULO A COARSE GRADIENT.**
    With the coarse gradient of the averaged connectors added back, the sum over the coarse
    links of the squared norms is at most one quarter of the sum over the fine links. -/
theorem sum_allOffsetsAvg_add_grad_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ ℓ : Link4D Nc, ‖allOffsetsAvg (Nc := Nc) A ℓ +
        latticeGrad4D (avgConnector (Nc := Nc) A) ℓ‖ ^ 2) ≤
      (1 / 4 : ℝ) * ∑ e : Link4D Nf, ‖A e‖ ^ 2 := by
  have e : ∀ ℓ : Link4D Nc, allOffsetsAvg (Nc := Nc) A ℓ +
      latticeGrad4D (avgConnector (Nc := Nc) A) ℓ = avgDecimation (Nc := Nc) A ℓ := by
    intro ℓ
    rw [allOffsetsAvg_eq_avgDecimation_sub_grad]
    exact sub_add_cancel _ _
  simp only [e]
  exact sum_avgDecimation_sq_le hNf A

/-! ## Section 3. The readings of a gradient -/

theorem linCondStep_latticeGrad {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (φ : Site4D N → E) (y : Site4D N) (ν : Fin 4) (b : Bool) :
    linCondStep (latticeGrad4D φ) y ν b = φ (condStepSite y ν b) - φ y := by
  cases b
  · change (0 : E) = φ y - φ y
    rw [sub_self]
  · rfl

theorem linFwdTrans_latticeGrad {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (φ : Site4D N → E) (z : Site4D N) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (latticeGrad4D φ) z η σ =
      φ (condStepSite (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1)
        (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3))) - φ z := by
  unfold linFwdTrans
  dsimp only
  rw [linCondStep_latticeGrad, linCondStep_latticeGrad, linCondStep_latticeGrad,
    linCondStep_latticeGrad]
  abel

/-- Every stapled path of a coarse link reads a fine gradient as the difference of its
    function at the corners of the two blocks of the link. -/
theorem linStapledPath_latticeGrad {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (φ : Site4D Nf → E)
    (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linStapledPath (latticeGrad4D φ) (x, μ) η σ =
      φ (dblSite4D (shiftSite4D x μ)) - φ (dblSite4D x) := by
  have e : linStapledPath (latticeGrad4D φ) (x, μ) η σ =
      linFwdTrans (latticeGrad4D φ) (dblSite4D x) η σ +
        linLongTwoStep (latticeGrad4D φ) (blockSite4D x η) μ -
        linFwdTrans (latticeGrad4D φ) (dblSite4D (shiftSite4D x μ)) η σ := rfl
  have h2 : linLongTwoStep (latticeGrad4D φ) (blockSite4D (Nf := Nf) x η) μ =
      φ (blockSite4D (Nf := Nf) (shiftSite4D x μ) η) - φ (blockSite4D (Nf := Nf) x η) := by
    rw [← shift2_blockSite4D_cbh hNf x μ η]
    unfold linLongTwoStep latticeGrad4D
    dsimp only
    abel
  rw [e, linFwdTrans_latticeGrad, linFwdTrans_latticeGrad, condStepSite_four_from_dbl,
    condStepSite_four_from_dbl, h2]
  abel

/-- The average over all sixteen offsets of a fine gradient is the coarse gradient of the
    restriction of its function to the corners of the blocks. -/
theorem allOffsetsAvg_latticeGrad {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nf → E) (ℓ : Link4D Nc) :
    allOffsetsAvg (Nc := Nc) (latticeGrad4D φ) ℓ =
      latticeGrad4D (fun x : Site4D Nc ↦ φ (dblSite4D x)) ℓ := by
  obtain ⟨x, μ⟩ := ℓ
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have h : ∀ η : Fin 4 → Bool, linStapledPath (latticeGrad4D φ) (x, μ) η 1 =
      latticeGrad4D (fun x : Site4D Nc ↦ φ (dblSite4D x)) (x, μ) :=
    fun η ↦ linStapledPath_latticeGrad hNf φ x μ η 1
  unfold allOffsetsAvg
  simp only [h, Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul]
  norm_num

/-! ## Section 4. The contraction of a remainder modulo the reading of a gradient -/

/-- **THE CONTRACTION OF A REMAINDER MODULO THE READING OF A GRADIENT.** For every fine link
    field `ρ` there is a function `φ` of the fine sites with

        Σ_ℓ |allOffsetsAvg ρ ℓ - allOffsetsAvg (grad φ) ℓ|² ≤ (1/4) Σ_e |ρ e|². -/
theorem exists_grad_allOffsetsAvg_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ρ : Link4D Nf → E) :
    ∃ φ : Site4D Nf → E,
      (∑ ℓ : Link4D Nc, ‖allOffsetsAvg (Nc := Nc) ρ ℓ -
          allOffsetsAvg (Nc := Nc) (latticeGrad4D φ) ℓ‖ ^ 2) ≤
        (1 / 4 : ℝ) * ∑ e : Link4D Nf, ‖ρ e‖ ^ 2 := by
  refine ⟨fun y ↦ -avgConnector (Nc := Nc) ρ (fineBlock4D hNf y), ?_⟩
  have hg : ∀ ℓ : Link4D Nc, allOffsetsAvg (Nc := Nc)
      (latticeGrad4D (fun y : Site4D Nf ↦ -avgConnector (Nc := Nc) ρ (fineBlock4D hNf y))) ℓ =
      -latticeGrad4D (avgConnector (Nc := Nc) ρ) ℓ := by
    intro ℓ
    rw [allOffsetsAvg_latticeGrad hNf]
    unfold latticeGrad4D
    simp only [fineBlock4D_dblSite4D]
    abel
  simp only [hg, sub_neg_eq_add]
  exact sum_allOffsetsAvg_add_grad_sq_le hNf ρ

theorem coarseCurlForm_add_latticeGrad {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (A : Link4D N → E) (φ : Site4D N → E) :
    coarseCurlForm (A + latticeGrad4D φ) = coarseCurlForm A := by
  unfold coarseCurlForm
  rw [linPlaqCurl_add_grad_msfc]

/-- **THE HYPOTHESIS `hK2` OF THE LADDER STEP OF ROOT 2284 FOR THE SIXTEEN-OFFSET READINGS,
    WITH THE CONTRACTION ONE QUARTER.** Three lattices, each the double of the next. For
    every link field `ρ` of the middle lattice there is a link field `w` of the finest
    lattice whose addition changes no curl, with

        |allOffsetsAvg ρ - allOffsetsAvg (allOffsetsAvg w)|² ≤ (1/4) |ρ|². -/
theorem hK2_allOffsetsAvg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N0 N1 N2 : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (N1 μ)] [∀ μ, NeZero (N2 μ)]
    (h01 : ∀ μ : Fin 4, N0 μ = 2 * N1 μ) (h12 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ)
    (ρ : Link4D N1 → E) :
    ∃ w : Link4D N0 → E, (∀ z : Link4D N0 → E, coarseCurlForm (z + w) = coarseCurlForm z) ∧
      linkNormSq (allOffsetsAvg (Nc := N2) ρ -
          allOffsetsAvg (Nc := N2) (allOffsetsAvg (Nc := N1) w)) ≤
        1 / 4 * linkNormSq ρ := by
  obtain ⟨φ, hφ⟩ := exists_grad_allOffsetsAvg_sub_sq_le h12 ρ
  have hT : allOffsetsAvg (Nc := N1)
      (latticeGrad4D (fun y : Site4D N0 ↦ φ (fineBlock4D h01 y))) = latticeGrad4D φ := by
    funext ℓ
    rw [allOffsetsAvg_latticeGrad h01]
    unfold latticeGrad4D
    simp only [fineBlock4D_dblSite4D]
  refine ⟨latticeGrad4D (fun y : Site4D N0 ↦ φ (fineBlock4D h01 y)),
    fun z ↦ coarseCurlForm_add_latticeGrad z _, ?_⟩
  rw [hT]
  exact hφ

/-! ## Section 5. The ladder step for the sixteen-offset readings -/

theorem allOffsetsAvg_add {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A₁ A₂ : Link4D Nf → E) (ℓ : Link4D Nc) :
    allOffsetsAvg (Nc := Nc) (A₁ + A₂) ℓ =
      allOffsetsAvg (Nc := Nc) A₁ ℓ + allOffsetsAvg (Nc := Nc) A₂ ℓ := by
  have hc : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (A₁ + A₂) y ν b = linCondStep A₁ y ν b + linCondStep A₂ y ν b :=
    fun y ν b ↦ by cases b <;> simp [linCondStep]
  have hf : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (A₁ + A₂) y η σ = linFwdTrans A₁ y η σ + linFwdTrans A₂ y η σ :=
    fun y η σ ↦ by unfold linFwdTrans; simp only [hc]; abel
  have hl : ∀ (y : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (A₁ + A₂) y μ = linLongTwoStep A₁ y μ + linLongTwoStep A₂ y μ :=
    fun _ _ ↦ by unfold linLongTwoStep; dsimp; abel
  have hp : ∀ η : Fin 4 → Bool,
      linStapledPath (A₁ + A₂) ℓ η 1 = linStapledPath A₁ ℓ η 1 + linStapledPath A₂ ℓ η 1 :=
    fun η ↦ by unfold linStapledPath; simp only [hf, hl]; abel
  unfold allOffsetsAvg
  simp only [hp, Finset.sum_add_distrib, smul_add]

theorem allOffsetsAvg_add_fun {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} (A₁ A₂ : Link4D Nf → E) :
    allOffsetsAvg (Nc := Nc) (A₁ + A₂) =
      allOffsetsAvg (Nc := Nc) A₁ + allOffsetsAvg (Nc := Nc) A₂ :=
  funext fun ℓ ↦ allOffsetsAvg_add A₁ A₂ ℓ

theorem linkNormSq_add_le_par {E : Type*} [NormedAddCommGroup E] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (u v : Link4D Nc → E) (θ : ℝ) (hθ : 0 < θ) :
    linkNormSq (u + v) ≤ (1 + θ) * linkNormSq u + (1 + 1 / θ) * linkNormSq v := by
  have h := mul_linkNormSq_add_le hθ.le u v
  have hθ1 : 1 / θ * θ = 1 := one_div_mul_cancel hθ.ne'
  have e : θ * ((1 + θ) * linkNormSq u + (1 + 1 / θ) * linkNormSq v) =
      θ * (1 + θ) * linkNormSq u + (1 + θ) * linkNormSq v := by
    linear_combination linkNormSq v * hθ1
  rw [← e] at h
  exact le_of_mul_le_mul_left h hθ

/-- **THE LADDER STEP FOR THE SIXTEEN-OFFSET READINGS: THE CONTRACTION IS ONE QUARTER.**
    Three lattices, each the double of the next, the readings the averages over all sixteen
    offsets. For `0 ≤ c`, `0 ≤ a`, `0 < γ`, every link field `Z` of the middle lattice and `Y`
    of the coarsest one:

        splitThrough (avg ∘ avg) curl |·|² c (a / (1 + γ / 4)) Y
          ≤ splitThrough avg curl |·|² c (a / γ) Z + a |Y - avg Z|². -/
theorem splitThrough_step_allOffsetsAvg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N0 N1 N2 : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)]
    [∀ μ, NeZero (N1 μ)] [∀ μ, NeZero (N2 μ)]
    (h01 : ∀ μ : Fin 4, N0 μ = 2 * N1 μ) (h12 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ)
    {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ)
    (Z : Link4D N1 → E) (Y : Link4D N2 → E) :
    splitThrough
        (fun z : Link4D N0 → E ↦ allOffsetsAvg (Nc := N2) (allOffsetsAvg (Nc := N1) z))
        coarseCurlForm linkNormSq c (a / (1 + γ * (1 / 4))) Y ≤
      splitThrough (fun z : Link4D N0 → E ↦ allOffsetsAvg (Nc := N1) z) coarseCurlForm
          linkNormSq c (a / γ) Z +
        a * linkNormSq (Y - allOffsetsAvg (Nc := N2) Z) :=
  splitThrough_step (fun z : Link4D N0 → E ↦ allOffsetsAvg (Nc := N1) z)
    (fun u : Link4D N1 → E ↦ allOffsetsAvg (Nc := N2) u)
    (C := coarseCurlForm) (Nf := linkNormSq) (Nc := linkNormSq) (b2 := 1 / 4)
    (fun z w ↦ allOffsetsAvg_add_fun z w) (fun u v ↦ allOffsetsAvg_add_fun u v)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun u v θ hθ ↦ linkNormSq_add_le_par u v θ hθ) (by norm_num)
    (fun ρ ↦ hK2_allOffsetsAvg h01 h12 ρ) hc ha hγ Z Y

/-! ## Section 6. From the stapled reading to the sixteen-offset reading -/

/-- The sixteen-offset reading of a fine field off the trees: at a coarse link the average over
    all sixteen offsets of its extension by zero to the tree links. -/
def avgReading {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X : NonTreeLink4D Nc Nf → E) : Link4D Nc → E :=
  fun ℓ ↦ allOffsetsAvg (extendTreeZero X) ℓ

/-- **THE SPLIT FORM THROUGH THE STAPLED AVERAGE FROM BELOW BY THE SPLIT FORM THROUGH THE
    AVERAGE OVER ALL SIXTEEN OFFSETS,** with the same form of the fine curl. -/
theorem splitThrough_stap_ge_avgReading {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {c κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (hc : 1024 * κ / t ≤ c) (Y : Link4D Nc → E) :
    splitThrough (avgReading (E := E) (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
        (c - 1024 * κ / t) (κ / (1 + t)) Y ≤
      splitThrough (stapReading (E := E) (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
        c κ Y := by
  have h1t : 0 < 1 + t := by linarith
  refine le_splitThrough _ _ _ _ _ fun X ρ hXρ ↦ ?_
  have hsplit : avgReading X + (Y - avgReading X) = Y := add_sub_cancel _ _
  have h0 := splitThrough_le (avgReading (E := E) (Nc := Nc) (Nf := Nf))
    (C := fineCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr hc) (div_nonneg hκ h1t.le) hsplit
  have hB : linkNormSq (stapReading X - avgReading X) ≤ 1024 * fineCurlForm X :=
    sum_linStapledAvg_sub_allOffsetsAvg_sq_le hNf (extendTreeZero X)
  have hY : Y - avgReading X = ρ + (stapReading X - avgReading X) := by
    rw [← hXρ]
    abel
  have hQ := mul_linkNormSq_add_le ht.le ρ (stapReading X - avgReading X)
  rw [← hY] at hQ
  exact le_trans h0 (parallel_arith hκ ht hc (le_refl (fineCurlForm X)) hB hQ)

/-- **THE SPLIT FORM THROUGH THE AVERAGE OVER ALL SIXTEEN OFFSETS FROM BELOW BY THE COARSE
    PARALLEL FORM,** with the same two coefficients. -/
theorem splitThrough_avgReading_ge_coarse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (Y : Link4D Nc → E) :
    splitThrough (fun Z : Link4D Nc → E ↦ Z) coarseCurlForm linkNormSq c κ Y ≤
      splitThrough (avgReading (E := E) (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
        c κ Y := by
  refine le_splitThrough _ _ _ _ _ fun X ρ hXρ ↦ ?_
  have h0 := splitThrough_le (fun Z : Link4D Nc → E ↦ Z)
    (C := coarseCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hc hκ hXρ
  have hA : coarseCurlForm (avgReading X) ≤ fineCurlForm X :=
    sum_linPlaqCurl_allOffsetsAvg_sq_le hNf (extendTreeZero X)
  have h1 := mul_le_mul_of_nonneg_left hA hc
  linarith [h0, h1]

end

end Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
