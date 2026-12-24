/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
import Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
import Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
/-!
# The split form through the stapled average from below by the coarse parallel form

Namespace `Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linStapledPath`, `linStapledAvg`, `linPlaqCurl` of root 485 (the stapled paths of a coarse
link, their average over the eight offsets across the link and the 24 orders of the axes,
the curl of a plaquette); the split form `splitThrough` of root 2284; `fineCurlForm` and
`linkNormSq` of root 2417; `stapReading` of root 2445; `unitSite` of root 1068; the bound of
the stapled average against the two fine links at the corner of a block, of root 864
(constant 256).

## What it proves

1. `sum_four_linPlaqCurl_eq`: the sum of the curls of the four squares of a two by two sheet
   is the sum of the links of its boundary.
2. `shiftedDecimation`, `allOffsetsAvg`; `linPlaqCurl_linStapledPath_eq`: for ONE offset `η`
   and ONE order `σ`, the coarse curl of the field of the stapled paths
   `ℓ ↦ linStapledPath A ℓ η σ` is the coarse curl of the decimation at the offset: the
   connectors of the paths are a coarse gradient. `linPlaqCurl_shiftedDecimation_eq`: that
   coarse curl is the sum of the four fine curls of the sheet at the site of the offset.
3. `sum_linPlaqCurl_allOffsetsAvg_sq_le`: THE CONSTANT ONE. For the average
   `allOffsetsAvg A` of the stapled paths over ALL sixteen offsets of the block, in the order
   of the axes: `Σ_P |curl (allOffsetsAvg A) P|² ≤ Σ_p |curl A p|²`.
4. `norm_ribbonTerm_le`, `linStapledPath_one_sub_corner_eq`: for EVERY offset (the bit of
   the direction of the link included) the stapled path less the two fine links at the
   corner of the block is four steps of a ribbon, each at most two oriented curls, zero when
   the step is not taken and when it runs along the link.
5. `sum_allOffsetsAvg_sub_corner_sq_le` (constant 256) and
   `sum_linStapledAvg_sub_allOffsetsAvg_sq_le`:
   `Σ_ℓ |linStapledAvg A ℓ - allOffsetsAvg A ℓ|² ≤ 1024 Σ_p |curl A p|²`.
6. `coarseCurlForm`; `splitThrough_stap_ge_coarse_parallel`: for `0 ≤ κ`, `0 < t`,
   `1024 κ / t ≤ c` and every coarse field `Y`:
   `splitThrough id coarseCurlForm linkNormSq (c - 1024 κ / t) (κ / (1 + t)) Y
      ≤ splitThrough stapReading fineCurlForm linkNormSq c κ Y`.

## The row

Root 2445 bounds the second difference of the regional free energy at the triples of a chart
from below by the split form through the stapled average: the infimum over the fine fields
`X` off the trees of `c Σ_p |curl X p|² + κ Σ_ℓ |Y ℓ - linStapledAvg X ℓ|²`. Statement 6
bounds that infimum from below by a form of the COARSE lattice alone, the infimum over the
coarse fields `Z` of `c' Σ_P |curl Z P|² + κ' Σ_ℓ |Y ℓ - Z ℓ|²` with `c' = c - 1024 κ / t`,
`κ' = κ / (1 + t)`: the coefficient of the curl form passes from the fine lattice to the
coarse one less an additive term, and no factor multiplies it. The library holds the passage
in the form `Σ_P |curl Y P|² ≤ 18444 Σ_p |curl X p|² + 72 Σ_ℓ |linStapledAvg X ℓ - Y ℓ|²`
(`retained_curl`, root 1686; root 872 with `min (1 / 18444) (a_0 / 72)`): the form of the
block step from below by `min (c / 18444) (κ / 72)` times the coarse curl form of `Y`.

The stapled average reads the eight offsets across the link, and its coarse curl is no sum
of fine curls. The average over all sixteen offsets with one order is: by statement 2 its
curl is the average over the offsets of sums of four fine curls, each fine plaquette of a
plane is met once at each offset, and Jensen's inequality with the count gives the constant
one. The difference of the two averages is paid by the fine curls (statement 5).

## The constants at the values the hypotheses force

At `t = 1` statement 6 has the coefficients `c - 1024 κ` and `κ / 2` under `1024 κ ≤ c`. In
the setting of roots 2445 and 2450 (`c = (β / 2) (1 - θ) σ - 364 Ef`,
`κ = 4 kS a ε · σ - 128 Ef`, `kS a ε = (a - 5/2) / 8 · (1 - 4 ε²)`, `σ < 1`, `0 ≤ Ef`) at
`a = 4`: `κ < 3/4`, the loss `1024 κ` is below 768, and the hypothesis holds from
`(β / 2) (1 - θ) σ ≥ 768 + 364 Ef` on. The constant 1024 is `2 · 256 + 2 · 256`, each 256
by a count with the triangle inequality. Desk readings in double precision
(`proofplan_1219/vf/curlnorm4.out`, `curlnorm3.out`; no part of a proof; the largest value
over the 2401 momenta of a grid and 1500 random momenta): in the place of 1024 the reading
is 0.434, the constant of statement 3 reads 1.000000 (at small momenta), and for the average
over the sixteen offsets and the 24 orders the reading in the place of 1024 is 0.0616.

## The controls

At the desk. `A` a fine gradient, `A (y, μ) = φ (y + e_μ) - φ y`: every stapled path of the
coarse link `(x, μ)` is `φ (2 x + 2 e_μ) - φ (2 x)`, `allOffsetsAvg A` is the coarse gradient
of `x ↦ φ (2 x)`, and both sides of statement 3 are zero. `A (y, μ) = a_μ` at every site:
every curl is zero, `allOffsetsAvg A (x, μ) = linStapledAvg A (x, μ) = 2 a_μ`, and statement
5 reads `0 ≤ 0`. `κ = 0`: both sides of statement 6 are zero.

## The field it works towards

The lower half of part (d1) of the rung theorem (the plan of the seven statements, section
3; Tasks A4, A5) at the first rung: the second difference of the effective weight of the
coarse field from below by the curl form of the coarse lattice with the coefficient of the
fine one less an additive loss. Its consumer in the kernel: the hypothesis
`c ≤ splitThrough stapReading fineCurlForm linkNormSq ...` of
`regFreeSecondDiff_ge_of_stapThrough_at_chart_triple` (root 2445). The statements it is on
the way to: the contractions at the rungs `hrung` and the moments of the level differences
`hmom` of `annulus_moment_of_rung_contractions_and_level_differences` (root 2455) at the
levels below the top, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371),
the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (norm_sub_sq_le_two_mul)
open private shift2_dblSite4D_eq_cbh shift2_blockSite4D_cbh
  from Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
open private linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl
  from Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open private condStepSite_four_from_dbl blockSite4D_zero_eq_dbl
  from Aperanton.OneLoopBackgroundDetShift4D

/-! ## Section 1. Sites as sums -/

/-- The vector of a conditional step: the unit site of the axis if the step is taken, zero if
    it is not. -/
def condStepVec {N : Fin 4 → ℕ} (ν : Fin 4) (b : Bool) : Site4D N :=
  bif b then unitSite ν else 0

/-- A conditional step of a site is the sum with the vector of the step. -/
theorem condStepSite_eq_add {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) (b : Bool) :
    condStepSite y ν b = y + condStepVec ν b := by
  cases b
  · change y = y + 0
    exact (add_zero y).symm
  · change shiftSite4D y ν = y + unitSite ν
    exact shiftSite4D_eq_add_unitSite y ν

/-- A conditional step commutes with two steps of a direction. -/
theorem condStepSite_shift2 {N : Fin 4 → ℕ} (y : Site4D N) (μ ν : Fin 4) (b : Bool) :
    condStepSite (shiftSite4D (shiftSite4D y μ) μ) ν b =
      shiftSite4D (shiftSite4D (condStepSite y ν b) μ) μ := by
  simp only [condStepSite_eq_add, shiftSite4D_eq_add_unitSite]
  abel

/-- The site of the path of the offset `η`, in the order of the axes, after its first step. -/
def ordSite1 {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) : Site4D N :=
  condStepSite z 0 (η 0)

/-- The site of the path of the offset `η`, in the order of the axes, after its second step. -/
def ordSite2 {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) : Site4D N :=
  condStepSite (ordSite1 z η) 1 (η 1)

/-- The site of the path of the offset `η`, in the order of the axes, after its third step. -/
def ordSite3 {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) : Site4D N :=
  condStepSite (ordSite2 z η) 2 (η 2)

theorem ordSite1_eq_add {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) :
    ordSite1 z η = z + condStepVec 0 (η 0) :=
  condStepSite_eq_add z 0 (η 0)

theorem ordSite2_eq_add {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) :
    ordSite2 z η = z + (condStepVec 0 (η 0) + condStepVec 1 (η 1)) := by
  unfold ordSite2
  rw [condStepSite_eq_add, ordSite1_eq_add, add_assoc]

theorem ordSite3_eq_add {N : Fin 4 → ℕ} (z : Site4D N) (η : Fin 4 → Bool) :
    ordSite3 z η =
      z + (condStepVec 0 (η 0) + condStepVec 1 (η 1) + condStepVec 2 (η 2)) := by
  unfold ordSite3
  rw [condStepSite_eq_add, ordSite2_eq_add, add_assoc]

theorem ordSite1_shift2 {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool) :
    ordSite1 (shiftSite4D (shiftSite4D y μ) μ) η =
      shiftSite4D (shiftSite4D (ordSite1 y η) μ) μ :=
  condStepSite_shift2 y μ 0 (η 0)

theorem ordSite2_shift2 {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool) :
    ordSite2 (shiftSite4D (shiftSite4D y μ) μ) η =
      shiftSite4D (shiftSite4D (ordSite2 y η) μ) μ := by
  unfold ordSite2
  rw [ordSite1_shift2]
  exact condStepSite_shift2 _ μ 1 (η 1)

theorem ordSite3_shift2 {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool) :
    ordSite3 (shiftSite4D (shiftSite4D y μ) μ) η =
      shiftSite4D (shiftSite4D (ordSite3 y η) μ) μ := by
  unfold ordSite3
  rw [ordSite2_shift2]
  exact condStepSite_shift2 _ μ 2 (η 2)

/-- The fourth step of the path of an offset from the corner of a block ends at the site of
    the offset. -/
theorem ordSite3_step_eq_blockSite {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) (η : Fin 4 → Bool) :
    condStepSite (ordSite3 (dblSite4D (Nf := Nf) x) η) 3 (η 3) = blockSite4D (Nf := Nf) x η :=
  condStepSite_four_from_dbl x η 1

/-! ## Section 2. The two links of a direction and the curl in the letters of sums -/

/-- The two links of a direction that leave a site one after the other, the second site
    written as a sum. -/
def addTwoStep {E : Type*} [Add E] {N : Fin 4 → ℕ} (A : Link4D N → E) (y : Site4D N)
    (μ : Fin 4) : E :=
  A (y, μ) + A (y + unitSite μ, μ)

theorem linLongTwoStep_eq_addTwoStep {E : Type*} [Add E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) (μ : Fin 4) :
    linLongTwoStep A y μ = addTwoStep A y μ := by
  unfold linLongTwoStep addTwoStep
  rw [shiftSite4D_eq_add_unitSite]

/-- The curl of a plaquette with its sites written as sums. -/
theorem linPlaqCurl_eq_add {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (y : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl A (y, pq) =
      A (y, pq.1.1) + A (y + unitSite pq.1.1, pq.1.2) - A (y + unitSite pq.1.2, pq.1.1) -
        A (y, pq.1.2) := by
  unfold linPlaqCurl
  dsimp only
  rw [shiftSite4D_eq_add_unitSite, shiftSite4D_eq_add_unitSite]

/-- **THE FOUR SQUARES OF A SHEET.** The sum of the curls of the four squares of a two by two
    sheet is the sum of the links of its boundary: the two links of each of its four sides. -/
theorem sum_four_linPlaqCurl_eq {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (F : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl A (F, pq) + linPlaqCurl A (F + unitSite pq.1.1, pq) +
        linPlaqCurl A (F + unitSite pq.1.2, pq) +
        linPlaqCurl A (F + unitSite pq.1.1 + unitSite pq.1.2, pq) =
      addTwoStep A F pq.1.1 + addTwoStep A (F + unitSite pq.1.1 + unitSite pq.1.1) pq.1.2 -
        addTwoStep A (F + unitSite pq.1.2 + unitSite pq.1.2) pq.1.1 -
        addTwoStep A F pq.1.2 := by
  rw [linPlaqCurl_eq_add, linPlaqCurl_eq_add, linPlaqCurl_eq_add, linPlaqCurl_eq_add]
  unfold addTwoStep
  have e1 : F + unitSite pq.1.2 + unitSite pq.1.1 = F + unitSite pq.1.1 + unitSite pq.1.2 :=
    add_right_comm _ _ _
  have e2 : F + unitSite pq.1.1 + unitSite pq.1.2 + unitSite pq.1.1 =
      F + unitSite pq.1.1 + unitSite pq.1.1 + unitSite pq.1.2 := add_right_comm _ _ _
  have e3 : F + unitSite pq.1.1 + unitSite pq.1.2 + unitSite pq.1.2 =
      F + unitSite pq.1.2 + unitSite pq.1.2 + unitSite pq.1.1 := by abel
  rw [e1, e2, e3]
  abel

/-! ## Section 3. The average over all sixteen offsets and its curl -/

/-- The decimation at the offset `η`: the coarse link `(x, μ)` reads the two fine links of the
    direction `μ` that leave the site of the offset `η` in the block of `x`. -/
def shiftedDecimation {E : Type*} [Add E] {Nc Nf : Fin 4 → ℕ} (η : Fin 4 → Bool)
    (A : Link4D Nf → E) : Link4D Nc → E :=
  fun ℓ ↦ linLongTwoStep A (blockSite4D ℓ.1 η) ℓ.2

/-- The average of the stapled paths of a coarse link over ALL sixteen offsets of its block,
    in the order of the axes. -/
def allOffsetsAvg {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) (ℓ : Link4D Nc) : E :=
  (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, linStapledPath A ℓ η 1

/-- The coarse curl of the decimation at an offset is the sum of the four fine curls of the
    sheet at the site of the offset. -/
theorem linPlaqCurl_shiftedDecimation_eq {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (η : Fin 4 → Bool)
    (A : Link4D Nf → E) (x : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq) =
      linPlaqCurl A (blockSite4D x η, pq) +
        linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq) +
        linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq) +
        linPlaqCurl A (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2, pq) := by
  have h1 : blockSite4D (Nf := Nf) (shiftSite4D x pq.1.1) η =
      blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.1 := by
    rw [← shift2_blockSite4D_cbh hNf x pq.1.1 η, shiftSite4D_eq_add_unitSite,
      shiftSite4D_eq_add_unitSite]
  have h2 : blockSite4D (Nf := Nf) (shiftSite4D x pq.1.2) η =
      blockSite4D x η + unitSite pq.1.2 + unitSite pq.1.2 := by
    rw [← shift2_blockSite4D_cbh hNf x pq.1.2 η, shiftSite4D_eq_add_unitSite,
      shiftSite4D_eq_add_unitSite]
  refine Eq.trans ?_ (sum_four_linPlaqCurl_eq A (blockSite4D x η) pq).symm
  unfold linPlaqCurl shiftedDecimation
  dsimp only
  rw [linLongTwoStep_eq_addTwoStep, linLongTwoStep_eq_addTwoStep,
    linLongTwoStep_eq_addTwoStep, linLongTwoStep_eq_addTwoStep, h1, h2]

/-- The connectors of the stapled paths of one offset and one order are a coarse gradient:
    the coarse curl of the field of those paths is the coarse curl of the decimation at the
    offset. -/
theorem linPlaqCurl_linStapledPath_eq {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (P : Plaquette4D Nc) :
    linPlaqCurl (fun ℓ : Link4D Nc ↦ linStapledPath A ℓ η σ) P =
      linPlaqCurl (shiftedDecimation (Nc := Nc) η A) P := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := P
  have hne : μ ≠ ν := ne_of_lt hlt
  unfold linPlaqCurl linStapledPath shiftedDecimation
  dsimp only
  rw [shiftSite4D_comm x hne]
  abel

/-- The square of the norm of a sum of four vectors. -/
theorem norm_add_four_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [h2, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- The square of the norm of an average over the sixteen offsets is at most the average of
    the squares of the norms. -/
theorem norm_sq_avg16_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : (Fin 4 → Bool) → E) :
    ‖(1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, v η‖ ^ 2 ≤
      (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, ‖v η‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have h1 : ‖(1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, v η‖ ≤
      (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, ‖v η‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
    (f := fun η ↦ ‖v η‖)
  rw [Finset.card_univ, hc16, Nat.cast_ofNat] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (1 / 16) ^ 2)
  calc ‖(1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, v η‖ ^ 2
      ≤ ((1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, ‖v η‖) ^ 2 := h3
    _ = (1 / 16 : ℝ) ^ 2 * (∑ η : Fin 4 → Bool, ‖v η‖) ^ 2 := by ring
    _ ≤ (1 / 16 : ℝ) ^ 2 * (16 * ∑ η : Fin 4 → Bool, ‖v η‖ ^ 2) := h5
    _ = (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, ‖v η‖ ^ 2 := by ring

/-- The sum of a function of the fine sites over the sites of all blocks, each moved by one
    vector, is its sum over the fine sites. -/
theorem sum_blockSite_add {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Site4D Nf → ℝ) (w : Site4D Nf) :
    (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, g (blockSite4D x η + w)) = ∑ y : Site4D Nf, g y :=
  calc (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, g (blockSite4D x η + w))
      = ∑ p : Site4D Nc × (Fin 4 → Bool), g (blockSite4D (Nf := Nf) p.1 p.2 + w) :=
        (Fintype.sum_prod_type' (fun (x : Site4D Nc) (η : Fin 4 → Bool) ↦
          g (blockSite4D (Nf := Nf) x η + w))).symm
    _ = ∑ y : Site4D Nf, g (y + w) :=
        Equiv.sum_comp (blockSiteEquiv hNf) (fun y : Site4D Nf ↦ g (y + w))
    _ = ∑ y : Site4D Nf, g y := Equiv.sum_comp (Equiv.addRight w) g

/-- The curl of the average over all sixteen offsets is the average of the curls of the
    decimations at the sixteen offsets. -/
theorem linPlaqCurl_allOffsetsAvg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → E) (P : Plaquette4D Nc) :
    linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P =
      (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool,
        linPlaqCurl (shiftedDecimation (Nc := Nc) η A) P := by
  have h : linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P =
      (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool,
        linPlaqCurl (fun ℓ : Link4D Nc ↦ linStapledPath A ℓ η 1) P := by
    unfold linPlaqCurl allOffsetsAvg
    dsimp only
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub,
      smul_sub, smul_add]
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun η _ ↦ linPlaqCurl_linStapledPath_eq A η 1 P

/-- The coarse curl of the decimation at an offset, squared, against the four fine curls of
    the sheet. -/
theorem norm_sq_linPlaqCurl_shiftedDecimation_le {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (η : Fin 4 → Bool) (A : Link4D Nf → E) (x : Site4D Nc)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ‖linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq)‖ ^ 2 ≤
      4 * (‖linPlaqCurl A (blockSite4D x η, pq)‖ ^ 2 +
        ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq)‖ ^ 2 +
        ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq)‖ ^ 2 +
        ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2) := by
  rw [linPlaqCurl_shiftedDecimation_eq hNf]
  exact norm_add_four_sq_le _ _ _ _

/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS DOES NOT INCREASE THE SUM OF THE SQUARED CURLS.**
    The sum over the coarse plaquettes of the squared curls of the average of a fine field
    over all sixteen offsets is at most the sum over the fine plaquettes of its squared
    curls: the constant is one. -/
theorem sum_linPlaqCurl_allOffsetsAvg_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ P : Plaquette4D Nc, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P‖ ^ 2) ≤
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have hpq : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ x : Site4D Nc, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2) ≤
        ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2 := by
    intro pq
    have hpt : ∀ x : Site4D Nc,
        ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 ≤
          (1 / 4 : ℝ) *
            ((∑ η : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D x η, pq)‖ ^ 2) +
              (∑ η : Fin 4 → Bool,
                ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq)‖ ^ 2) +
              (∑ η : Fin 4 → Bool,
                ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq)‖ ^ 2) +
              (∑ η : Fin 4 → Bool,
                ‖linPlaqCurl A
                  (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2)) := by
      intro x
      rw [linPlaqCurl_allOffsetsAvg_eq]
      have hJ := norm_sq_avg16_le
        (fun η : Fin 4 → Bool ↦ linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq))
      have hs := Finset.sum_le_sum fun (η : Fin 4 → Bool)
        (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦
          norm_sq_linPlaqCurl_shiftedDecimation_le hNf η A x pq
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib] at hs
      linarith [hJ, hs]
    have k1 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
        ‖linPlaqCurl A (blockSite4D x η, pq)‖ ^ 2) =
        ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2 := by
      have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2) 0
      simpa only [add_zero] using h
    have k2 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
        ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq)‖ ^ 2) =
        ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2 :=
      sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2)
        (unitSite pq.1.1)
    have k3 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
        ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq)‖ ^ 2) =
        ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2 :=
      sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2)
        (unitSite pq.1.2)
    have k4 : (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
        ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.1 + unitSite pq.1.2, pq)‖ ^ 2) =
        ∑ y : Site4D Nf, ‖linPlaqCurl A (y, pq)‖ ^ 2 := by
      have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2)
        (unitSite pq.1.1 + unitSite pq.1.2)
      simpa only [← add_assoc] using h
    have hsum := Finset.sum_le_sum fun (x : Site4D Nc)
      (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, k1, k2, k3, k4] at hsum
    linarith [hsum]
  calc (∑ P : Plaquette4D Nc, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P‖ ^ 2)
      = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ x : Site4D Nc,
          ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 :=
        Fintype.sum_prod_type_right
          (fun P : Plaquette4D Nc ↦ ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P‖ ^ 2)
    _ ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D Nf,
          ‖linPlaqCurl A (y, pq)‖ ^ 2 := Finset.sum_le_sum fun pq _ ↦ hpq pq
    _ = ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 :=
        (Fintype.sum_prod_type_right (fun p : Plaquette4D Nf ↦ ‖linPlaqCurl A p‖ ^ 2)).symm

/-! ## Section 4. The paths of all sixteen offsets against the two links at the corner -/

/-- One conditional step of the ribbon between the path of an offset and the two links of the
    direction `μ` at a site. -/
def ribbonTerm {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (y : Site4D N) (μ ν : Fin 4) (b : Bool) : E :=
  linCondStep A y ν b + linLongTwoStep A (condStepSite y ν b) μ -
    linCondStep A (shiftSite4D (shiftSite4D y μ) μ) ν b - linLongTwoStep A y μ

/-- The squared norms of the two oriented curls of one step of the ribbon. -/
def ribbonSq {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (y : Site4D N) (μ ν : Fin 4) : ℝ :=
  ‖linOrientedCurl A y μ ν‖ ^ 2 + ‖linOrientedCurl A (shiftSite4D y μ) μ ν‖ ^ 2

/-- **ONE STEP OF THE RIBBON.** For every axis `ν` and every bit of the offset, the step of
    the ribbon is at most the two oriented curls of the plane `(μ, ν)` at the site and at its
    neighbour in the direction `μ`; it is zero when the step is not taken and when `ν = μ`. -/
theorem norm_ribbonTerm_le {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) (μ ν : Fin 4) (b : Bool) :
    ‖ribbonTerm A y μ ν b‖ ≤
      ‖linOrientedCurl A y μ ν‖ + ‖linOrientedCurl A (shiftSite4D y μ) μ ν‖ := by
  have hdiag : ∀ m : Fin 4, ribbonTerm A y m m true = 0 := by
    intro m
    unfold ribbonTerm
    dsimp only [linCondStep, condStepSite, Bool.cond_true, linLongTwoStep]
    abel
  cases b
  · have h : ribbonTerm A y μ ν false = 0 := by
      unfold ribbonTerm
      dsimp only [linCondStep, condStepSite, Bool.cond_false]
      abel
    rw [h, norm_zero]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · by_cases hν : ν = μ
    · rw [hν, hdiag μ, norm_zero]
      exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hne : μ ≠ ν := fun h ↦ hν h.symm
      have h : ribbonTerm A y μ ν true =
          -(linOrientedCurl A y μ ν + linOrientedCurl A (shiftSite4D y μ) μ ν) := by
        unfold ribbonTerm
        dsimp only [linCondStep, condStepSite, Bool.cond_true, linLongTwoStep,
          linOrientedCurl]
        rw [shiftSite4D_comm y hne.symm]
        abel
      rw [h, norm_neg]
      exact norm_add_le _ _

theorem norm_sq_ribbonTerm_le {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (y : Site4D N) (μ ν : Fin 4) (b : Bool) :
    ‖ribbonTerm A y μ ν b‖ ^ 2 ≤ 2 * ribbonSq A y μ ν := by
  have h := norm_ribbonTerm_le A y μ ν b
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold ribbonSq
  nlinarith [h2, sq_nonneg (‖linOrientedCurl A y μ ν‖ -
    ‖linOrientedCurl A (shiftSite4D y μ) μ ν‖)]

/-- The transverse path of an offset in the order of the axes, by its four steps. -/
theorem linFwdTrans_one {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A : Link4D N → E)
    (z : Site4D N) (η : Fin 4 → Bool) :
    linFwdTrans A z η 1 =
      linCondStep A z 0 (η 0) + linCondStep A (ordSite1 z η) 1 (η 1) +
        linCondStep A (ordSite2 z η) 2 (η 2) + linCondStep A (ordSite3 z η) 3 (η 3) :=
  rfl

/-- **THE PATH OF ANY OFFSET LESS THE TWO LINKS AT THE CORNER IS FOUR STEPS OF THE RIBBON.**
    For EVERY offset `η` of the block (the bit of the direction of the link included), the
    stapled path of the coarse link `(x, μ)` in the order of the axes, less the two fine links
    of the direction `μ` at the corner of the block, is the sum of the four steps of the
    ribbon along the path. -/
theorem linStapledPath_one_sub_corner_eq {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E)
    (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) :
    linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      ribbonTerm A (dblSite4D x) μ 0 (η 0) +
        ribbonTerm A (ordSite1 (dblSite4D x) η) μ 1 (η 1) +
        ribbonTerm A (ordSite2 (dblSite4D x) η) μ 2 (η 2) +
        ribbonTerm A (ordSite3 (dblSite4D x) η) μ 3 (η 3) := by
  have hz : dblSite4D (Nf := Nf) (shiftSite4D x μ) =
      shiftSite4D (shiftSite4D (dblSite4D x) μ) μ := (shift2_dblSite4D_eq_cbh hNf x μ).symm
  have e : linStapledPath A (x, μ) η 1 =
      linFwdTrans A (dblSite4D x) η 1 + linLongTwoStep A (blockSite4D x η) μ -
        linFwdTrans A (dblSite4D (shiftSite4D x μ)) η 1 := rfl
  rw [e, hz, linFwdTrans_one, linFwdTrans_one, ordSite1_shift2, ordSite2_shift2,
    ordSite3_shift2, ← ordSite3_step_eq_blockSite x η]
  unfold ribbonTerm ordSite3 ordSite2 ordSite1
  abel

theorem norm_sq_linStapledPath_one_sub_corner_le {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) :
    ‖linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 ≤
      8 * (ribbonSq A (dblSite4D x) μ 0 + ribbonSq A (ordSite1 (dblSite4D x) η) μ 1 +
        ribbonSq A (ordSite2 (dblSite4D x) η) μ 2 +
        ribbonSq A (ordSite3 (dblSite4D x) η) μ 3) := by
  rw [linStapledPath_one_sub_corner_eq hNf]
  have h4 := norm_add_four_sq_le (ribbonTerm A (dblSite4D x) μ 0 (η 0))
    (ribbonTerm A (ordSite1 (dblSite4D x) η) μ 1 (η 1))
    (ribbonTerm A (ordSite2 (dblSite4D x) η) μ 2 (η 2))
    (ribbonTerm A (ordSite3 (dblSite4D x) η) μ 3 (η 3))
  have k0 := norm_sq_ribbonTerm_le A (dblSite4D x) μ 0 (η 0)
  have k1 := norm_sq_ribbonTerm_le A (ordSite1 (dblSite4D x) η) μ 1 (η 1)
  have k2 := norm_sq_ribbonTerm_le A (ordSite2 (dblSite4D x) η) μ 2 (η 2)
  have k3 := norm_sq_ribbonTerm_le A (ordSite3 (dblSite4D x) η) μ 3 (η 3)
  linarith [h4, k0, k1, k2, k3]

/-- The sum over the coarse sites of a non-negative function of the fine sites at the corners
    of the blocks, each moved by one vector, is at most its sum over the fine sites. -/
theorem sum_dblSite_add_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Site4D Nf → ℝ) (hg : ∀ y, 0 ≤ g y)
    (w : Site4D Nf) :
    (∑ x : Site4D Nc, g (dblSite4D x + w)) ≤ ∑ y : Site4D Nf, g y := by
  have h1 : ∀ x : Site4D Nc,
      g (dblSite4D x + w) ≤ ∑ η : Fin 4 → Bool, g (blockSite4D x η + w) := by
    intro x
    rw [← blockSite4D_zero_eq_dbl (Nf := Nf) x]
    exact Finset.single_le_sum (f := fun η : Fin 4 → Bool ↦ g (blockSite4D x η + w))
      (fun η _ ↦ hg _) (Finset.mem_univ _)
  calc (∑ x : Site4D Nc, g (dblSite4D x + w))
      ≤ ∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, g (blockSite4D x η + w) :=
        Finset.sum_le_sum fun x _ ↦ h1 x
    _ = ∑ y : Site4D Nf, g y := sum_blockSite_add hNf g w

/-- The sum over the sites of the squared oriented curls of one ordered pair of axes is at
    most the sum over the plaquettes of the squared curls. -/
theorem sum_site_linOrientedCurl_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (A : Link4D N → E) (μ ν : Fin 4) :
    (∑ y : Site4D N, ‖linOrientedCurl A y μ ν‖ ^ 2) ≤
      ∑ p : Plaquette4D N, ‖linPlaqCurl A p‖ ^ 2 := by
  have hpl : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ y : Site4D N, ‖linPlaqCurl A (y, pq)‖ ^ 2) ≤
        ∑ p : Plaquette4D N, ‖linPlaqCurl A p‖ ^ 2 := by
    intro pq
    rw [Fintype.sum_prod_type_right (fun p : Plaquette4D N ↦ ‖linPlaqCurl A p‖ ^ 2)]
    exact Finset.single_le_sum
      (f := fun q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
        ∑ y : Site4D N, ‖linPlaqCurl A (y, q)‖ ^ 2)
      (fun q _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _) (Finset.mem_univ pq)
  rcases lt_trichotomy μ ν with h | h | h
  · have e : ∀ y : Site4D N,
        linOrientedCurl A y μ ν = linPlaqCurl A (y, ⟨(μ, ν), h⟩) := fun y ↦ rfl
    simp only [e]
    exact hpl ⟨(μ, ν), h⟩
  · have h0 : ∀ y : Site4D N, linOrientedCurl A y μ ν = 0 := by
      intro y
      rw [h]
      unfold linOrientedCurl
      abel
    have hz : (∑ y : Site4D N, ‖linOrientedCurl A y μ ν‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        rw [h0 y, norm_zero]
        norm_num
    rw [hz]
    exact Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  · have e : ∀ y : Site4D N,
        linOrientedCurl A y μ ν = -linPlaqCurl A (y, ⟨(ν, μ), h⟩) := by
      intro y
      unfold linOrientedCurl linPlaqCurl
      dsimp only
      abel
    simp only [e, norm_neg]
    exact hpl ⟨(ν, μ), h⟩

/-- The sum over the coarse sites of the cost of one step of the ribbon at the corners of the
    blocks, each moved by one vector, is at most twice the sum of the squared curls. -/
theorem sum_ribbonSq_dbl_add_le {E : Type*} [SeminormedAddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) (μ ν : Fin 4) (w : Site4D Nf) :
    (∑ x : Site4D Nc, ribbonSq A (dblSite4D x + w) μ ν) ≤
      2 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have h1 := sum_dblSite_add_le (Nc := Nc) hNf
    (fun y : Site4D Nf ↦ ‖linOrientedCurl A y μ ν‖ ^ 2) (fun y ↦ sq_nonneg _) w
  have h2 := sum_dblSite_add_le (Nc := Nc) hNf
    (fun y : Site4D Nf ↦ ‖linOrientedCurl A y μ ν‖ ^ 2) (fun y ↦ sq_nonneg _)
    (w + unitSite μ)
  have h3 := sum_site_linOrientedCurl_sq_le A μ ν
  have e : ∀ x : Site4D Nc, ribbonSq A (dblSite4D x + w) μ ν =
      ‖linOrientedCurl A (dblSite4D x + w) μ ν‖ ^ 2 +
        ‖linOrientedCurl A (dblSite4D x + (w + unitSite μ)) μ ν‖ ^ 2 := by
    intro x
    unfold ribbonSq
    rw [shiftSite4D_eq_add_unitSite, add_assoc]
  simp only [e, Finset.sum_add_distrib]
  linarith [h1, h2, h3]

/-- The average over all sixteen offsets, less the two links at the corner, squared, against
    the average of the squares over the offsets. -/
theorem norm_sq_allOffsetsAvg_sub_corner_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) :
    ‖allOffsetsAvg (Nc := Nc) A (x, μ) - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 ≤
      (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool,
        ‖linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hconst : (1 / 16 : ℝ) • (∑ _η : Fin 4 → Bool,
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) =
      linLongTwoStep A (dblSite4D (Nf := Nf) x) μ := by
    simp only [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul]
    norm_num
  have hdiff : allOffsetsAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ =
      (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool,
        (linStapledPath A (x, μ) η 1 - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ) := by
    rw [Finset.sum_sub_distrib, smul_sub, hconst]
    rfl
  rw [hdiff]
  exact norm_sq_avg16_le _

/-- The average over all sixteen offsets against the two links at the corner, over the coarse
    links of one direction. -/
theorem sum_site_allOffsetsAvg_sub_corner_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) (μ : Fin 4) :
    (∑ x : Site4D Nc, ‖allOffsetsAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2) ≤
      64 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hη : ∀ η : Fin 4 → Bool,
      (∑ x : Site4D Nc, ‖linStapledPath A (x, μ) η 1 -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2) ≤
        64 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
    intro η
    have h0 := sum_ribbonSq_dbl_add_le (Nc := Nc) hNf A μ 0 0
    have h1 := sum_ribbonSq_dbl_add_le (Nc := Nc) hNf A μ 1 (condStepVec 0 (η 0))
    have h2 := sum_ribbonSq_dbl_add_le (Nc := Nc) hNf A μ 2
      (condStepVec 0 (η 0) + condStepVec 1 (η 1))
    have h3 := sum_ribbonSq_dbl_add_le (Nc := Nc) hNf A μ 3
      (condStepVec 0 (η 0) + condStepVec 1 (η 1) + condStepVec 2 (η 2))
    simp only [add_zero] at h0
    have hs := Finset.sum_le_sum fun (x : Site4D Nc)
      (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦
        norm_sq_linStapledPath_one_sub_corner_le hNf A x μ η
    simp only [ordSite1_eq_add, ordSite2_eq_add, ordSite3_eq_add] at hs
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at hs
    linarith [hs, h0, h1, h2, h3]
  calc (∑ x : Site4D Nc, ‖allOffsetsAvg (Nc := Nc) A (x, μ) -
          linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2)
      ≤ ∑ x : Site4D Nc, (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool,
          ‖linStapledPath A (x, μ) η 1 -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ norm_sq_allOffsetsAvg_sub_corner_le A x μ
    _ = (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, ∑ x : Site4D Nc,
          ‖linStapledPath A (x, μ) η 1 -
            linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 16 : ℝ) * ∑ _η : Fin 4 → Bool,
          (64 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ ↦ hη η) (by norm_num)
    _ = 64 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul, Nat.cast_ofNat]
        ring

/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS AGAINST THE TWO LINKS AT THE CORNERS.** -/
theorem sum_allOffsetsAvg_sub_corner_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ ℓ : Link4D Nc, ‖allOffsetsAvg (Nc := Nc) A ℓ -
        linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) ≤
      256 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have e : (∑ ℓ : Link4D Nc, ‖allOffsetsAvg (Nc := Nc) A ℓ -
        linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) =
      ∑ μ : Fin 4, ∑ x : Site4D Nc, ‖allOffsetsAvg (Nc := Nc) A (x, μ) -
        linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ^ 2 :=
    Fintype.sum_prod_type_right (fun ℓ : Link4D Nc ↦ ‖allOffsetsAvg (Nc := Nc) A ℓ -
      linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2)
  rw [e]
  have h := Finset.sum_le_sum fun (μ : Fin 4) (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦
    sum_site_allOffsetsAvg_sub_corner_sq_le (Nc := Nc) hNf A μ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linarith [h]

/-- **THE STAPLED AVERAGE AGAINST THE AVERAGE OVER ALL SIXTEEN OFFSETS.** The sum over the
    coarse links of the squared differences of the stapled average of a fine field and of its
    average over all sixteen offsets is at most 1024 times the sum of its squared curls. -/
theorem sum_linStapledAvg_sub_allOffsetsAvg_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) A ℓ - allOffsetsAvg (Nc := Nc) A ℓ‖ ^ 2) ≤
      1024 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have h1 := linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl (Nc := Nc) hNf A
  have h2 := sum_allOffsetsAvg_sub_corner_sq_le (Nc := Nc) hNf A
  have hs := Finset.sum_le_sum fun (ℓ : Link4D Nc)
    (_ : ℓ ∈ (Finset.univ : Finset (Link4D Nc))) ↦
      norm_sub_sq_le_two_mul (linStapledAvg (Nc := Nc) A ℓ) (allOffsetsAvg (Nc := Nc) A ℓ)
        (linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  linarith [hs, h1, h2]

/-! ## Section 5. The split form through the stapled average and the coarse parallel form -/

/-- The sum over the plaquettes of the coarse lattice of the squared curls of a coarse link
    field. -/
def coarseCurlForm {E : Type*} [NormedAddCommGroup E] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Z : Link4D Nc → E) : ℝ :=
  ∑ P : Plaquette4D Nc, ‖linPlaqCurl Z P‖ ^ 2

theorem mul_norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] {t : ℝ} (ht : 0 ≤ t)
    (a b : E) : t * ‖a + b‖ ^ 2 ≤ t * (1 + t) * ‖a‖ ^ 2 + (1 + t) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 := mul_le_mul_of_nonneg_left h1 ht
  nlinarith [h2, sq_nonneg (t * ‖a‖ - ‖b‖)]

theorem mul_linkNormSq_add_le {E : Type*} [NormedAddCommGroup E] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {t : ℝ} (ht : 0 ≤ t) (U V : Link4D Nc → E) :
    t * linkNormSq (U + V) ≤ t * (1 + t) * linkNormSq U + (1 + t) * linkNormSq V := by
  unfold linkNormSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ℓ _ ↦ mul_norm_add_sq_le ht (U ℓ) (V ℓ)

/-- The arithmetic of the comparison of the two split forms. -/
theorem parallel_arith {c κ t Cc Cf Nr Ne Ny : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (hc : 1024 * κ / t ≤ c) (hA : Cc ≤ Cf) (hB : Ne ≤ 1024 * Cf)
    (hQ : t * Ny ≤ t * (1 + t) * Nr + (1 + t) * Ne) :
    (c - 1024 * κ / t) * Cc + κ / (1 + t) * Ny ≤ c * Cf + κ * Nr := by
  have h1t : 0 < 1 + t := by linarith
  have ha0 : 0 ≤ κ / (1 + t) := div_nonneg hκ h1t.le
  have hb0 : 0 ≤ κ / t := div_nonneg hκ ht.le
  have hc0 : 0 ≤ c - 1024 * κ / t := sub_nonneg.mpr hc
  have ha : κ / (1 + t) * (1 + t) = κ := div_mul_cancel₀ κ (ne_of_gt h1t)
  have hb : κ / t * t = κ := div_mul_cancel₀ κ (ne_of_gt ht)
  have h3a := mul_le_mul_of_nonneg_left hQ ha0
  have e1 : κ / (1 + t) * (t * (1 + t) * Nr + (1 + t) * Ne) =
      t * (κ * Nr + κ / t * Ne) := by
    linear_combination (t * Nr + Ne) * ha - Ne * hb
  have h3 : t * (κ / (1 + t) * Ny) ≤ t * (κ * Nr + κ / t * Ne) := by
    linarith [h3a, e1]
  have h4 := le_of_mul_le_mul_left h3 ht
  have h5 := mul_le_mul_of_nonneg_left hB hb0
  have h6 := mul_le_mul_of_nonneg_left hA hc0
  have hcb : 1024 * κ / t = 1024 * (κ / t) := mul_div_assoc 1024 κ t
  rw [hcb] at h6 ⊢
  linarith [h4, h5, h6]

/-- **THE SPLIT FORM THROUGH THE STAPLED AVERAGE FROM BELOW BY THE COARSE PARALLEL FORM.**
    For `0 ≤ κ`, `0 < t` and `1024 κ / t ≤ c`, at every coarse field `Y`:

        splitThrough id coarseCurlForm linkNormSq (c - 1024 κ / t) (κ / (1 + t)) Y
          ≤ splitThrough stapReading fineCurlForm linkNormSq c κ Y :

    the infimum over the fine fields `X` off the trees of
    `c Σ_p |curl X p|² + κ Σ_ℓ |Y ℓ - linStapledAvg X ℓ|²` is at least the infimum over the
    coarse fields `Z` of `(c - 1024 κ / t) Σ_P |curl Z P|² + (κ / (1 + t)) Σ_ℓ |Y ℓ - Z ℓ|²`.
    The coefficient of the curl form of the fine lattice passes to the curl form of the
    coarse lattice less `1024 κ / t`: no factor multiplies it. -/
theorem splitThrough_stap_ge_coarse_parallel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {c κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (hc : 1024 * κ / t ≤ c) (Y : Link4D Nc → E) :
    splitThrough (fun Z : Link4D Nc → E ↦ Z) coarseCurlForm linkNormSq
        (c - 1024 * κ / t) (κ / (1 + t)) Y ≤
      splitThrough (stapReading (E := E) (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
        c κ Y := by
  have h1t : 0 < 1 + t := by linarith
  refine le_splitThrough _ _ _ _ _ fun X ρ hXρ ↦ ?_
  have hsplit : allOffsetsAvg (Nc := Nc) (extendTreeZero X) +
      (Y - allOffsetsAvg (Nc := Nc) (extendTreeZero X)) = Y := add_sub_cancel _ _
  have h0 := splitThrough_le (fun Z : Link4D Nc → E ↦ Z)
    (C := coarseCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr hc) (div_nonneg hκ h1t.le) hsplit
  have hA : coarseCurlForm (allOffsetsAvg (Nc := Nc) (extendTreeZero X)) ≤ fineCurlForm X :=
    sum_linPlaqCurl_allOffsetsAvg_sq_le hNf (extendTreeZero X)
  have hB : linkNormSq (stapReading X - allOffsetsAvg (Nc := Nc) (extendTreeZero X)) ≤
      1024 * fineCurlForm X :=
    sum_linStapledAvg_sub_allOffsetsAvg_sq_le hNf (extendTreeZero X)
  have hY : Y - allOffsetsAvg (Nc := Nc) (extendTreeZero X) =
      ρ + (stapReading X - allOffsetsAvg (Nc := Nc) (extendTreeZero X)) := by
    rw [← hXρ]
    abel
  have hQ := mul_linkNormSq_add_le ht.le ρ
    (stapReading X - allOffsetsAvg (Nc := Nc) (extendTreeZero X))
  rw [← hY] at hQ
  exact le_trans h0 (parallel_arith hκ ht hc hA hB hQ)

end

end Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
