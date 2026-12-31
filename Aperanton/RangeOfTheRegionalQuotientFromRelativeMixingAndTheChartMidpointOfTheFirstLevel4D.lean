/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MidpointOfTheChartPotentialOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevel4D
import Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
import Aperanton.MixedDifferenceOfTheWeightOfAStepFromAnOscillationOfAMeanOverASetOfLinks4D
/-!
# The range of the regional quotient from relative mixing, and the chart midpoint of the
first level

Namespace
`Aperanton.RangeOfTheRegionalQuotientFromRelativeMixingAndTheChartMidpointOfTheFirstLevel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`Relative`, `likelihood`, `likelihood_pos`, `likelihood_continuous` and `likelihood_reads` of
root 1704; `setKernelRatio` and `exists_range_of_oscillation` of root 2604;
`setKernelRatio_range_of_kernel_range` of root 2609; `setKernelRatio_wilson_regNonTree_eq` of
root 2613; `stapledBlockKer_regChart_triple_bounds` and
`stepChartPot_firstBlockWeight_midpoint_of_good_outsides` of root 2617; `stepSetCondExpect`
of root 894 with `stepSetCondExpect_sub` and `stepSetCondExpect_const`;
`stepSetCondExpectW_wilson` of root 2591; `ReadsTreeGaugeOn`; `concentricBlockBall4D`.

## What it proves

1. `setKernelRatio_wilson_eq_stepSetCondExpect_likelihood`: at Wilson's weight the quotient
   of a set from `V` to `V'` is the mean over the set, given the coarse field `V` and the
   fine links off the set, of `likelihood s a V V'`, the quotient of the kernel at the two
   coarse fields.
2. `abs_setKernelRatio_sub_le_of_relative`: THE OSCILLATION UNDER RELATIVE MIXING. For a
   coarse field `V0` with `Relative L a β hNf z I R J V0`, a set `S` that holds the non-tree
   links of the ball of the radius `R` about `z`, a coarse field `Vp` equal to `V0` at the
   links beyond the distance `I + 2` of `z`, and the kernel at `Vp` between `exp (-K₁)` and
   `exp K₁` times the kernel at `V0`: the quotient of the set at any two outsides differs by
   at most `8 (1/2)^J (exp K₁ - exp (-K₁))`.
3. `exists_range_setKernelRatio_of_relative`: THE RANGE. With
   `osc = 8 (1/2)^J (exp K₁ - exp (-K₁))`, `0 ≤ K₁` and `2 osc exp K₁ ≤ 1`: there is `α > 0`
   with the quotient of the set between `α` and `exp (4 osc exp K₁) α` at every outside.
4. `stepChartPot_firstBlockWeight_midpoint_of_relative`: THE CHART POTENTIAL OF THE SECOND STEP
   AT THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL. `P` is `stepChartPot` of a region `Λ2` of the
   second block lattice at the fine weight
   `stepStapledWeight (carrierRange L) (matrixPlaq L) (a β) (wilsonBoltzmann4D (matrixPlaq L) β)`.
   If the midpoint field `V10` of a chart triple has the relative form about `z`, the region
   `Λ1` of the first block lattice holds the ball of the radius `R` about `z`, the field at
   `y` equals the midpoint field at the links beyond the distance `I + 2` of `z`, and at
   every fine field with `χ = 0` the conclusion of `firstBlockLevel_chart_midpoint` of root
   2429 holds at the outside with the modulus `κ`, then with `w = 4 osc exp K₁`:
   `P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
   p (exp x cosh (x + w / 2 + 2 K₁) - 1)`, `x = max (K + K₁² / 2 + sd) 0`.

## The row

Root 2617 takes the range `[α, exp w α]` of the regional quotient over the outsides as a
hypothesis. Root 1704 holds the relative form of the mean over a set of a nonnegative function
that reads the tree gauge on a ball, at a coarse field with small plaquette deficits at
selected collars (`relative_selection`), and that the quotient of the kernel reads the tree
gauge on the ball where the two coarse fields differ (`likelihood_reads`). Statement 2 applies
the relative form to the quotient of the kernel LESS ITS FLOOR `exp (-K₁)`, a nonnegative
function at most `exp K₁ - exp (-K₁)`: the oscillation of the quotient of the set is then
proportional to the first-order size `K₁` of the displacement, and so is `w`. Statement 4 puts
that range into root 2617: the midpoint inequality of the chart potential at the whole weight
of the first block level holds with the loss `w² / 8`, of the second order in the
displacement and with the factor `4^(-J)`, and the term of the outsides with `χ = 1`.

## The constants at the values the hypotheses force

For small `K₁`: `osc` is about `16 (1/2)^J K₁`, `w` about `64 (1/2)^J K₁`, and `w² / 8`
about `512 · 4^(-J) K₁²`. With `n` first-block links in the blocks of the region of the
second lattice and `S = Σ (y - y')²`: `K₁² ≤ (a β)² ‖1‖² n S`, so `w² / 8` is at most about
`512 · 4^(-J) (a β)² ‖1‖² n S`: below `(κ / 16) S` once `8192 · 4^(-J) (a β)² ‖1‖² n ≤ κ`,
that is `J` at least `log₄ (8192 (a β)² ‖1‖² n / κ)`. The condition `2 osc exp K₁ ≤ 1` holds
once `32 (1/2)^J K₁ exp (2 K₁) ≤ 1`.

## The controls

`Vp = V0`: `K₁ = 0` is admitted, the quotient is one at every outside, and statement 2 reads
`0 ≤ 0`. `J = 0` (no selected collar): `osc = 8 (exp K₁ - exp (-K₁))` is weaker than the
range `exp K₁ - exp (-K₁)` that the bounds of the kernel alone give: the statement gains
from `J = 4` on. In statement 4 with `y = y'`: `K₁ = 0`, `w = 0`, and it reads `P y ≤ P y`.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem): at the level below the top it is `MidConvexOn` (root 868) of
the function `P` of statement 4 on the chart box of a clean region; the hypotheses of
statement 4 are the relative form of root 1704, the regional statement of root 2429 at the
outsides with `χ = 0`, and the mean `p` of `χ`. For the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`setKernelRatio_wilson_eq_stepSetCondExpect_likelihood`;
`abs_setKernelRatio_sub_le_of_relative`; `exists_range_setKernelRatio_of_relative`;
`stepChartPot_firstBlockWeight_midpoint_of_relative`.

## The domain of the statements

Statement 1: every compact second countable Hausdorff group with its Haar probability, every
continuous plaquette function, every set of fine links. Statements 2 to 4: every compact
connected simple Lie group in the frame of the library, lattices with `Nf = 2 Nc` (statement
4: `Nf = 2 N1`, `N1 = 2 N2`), every centre `z` and radii `I`, `R`, every `J`.
-/

set_option autoImplicit false

namespace Aperanton.RangeOfTheRegionalQuotientFromRelativeMixingAndTheChartMidpointOfTheFirstLevel4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet regOutProj
  regTreeGaugePartition)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect)
open Aperanton.OneRungNestedSetsClassTower4D (stepSetCondExpect_const)
open Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D
  (stepSetCondExpect_sub)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D (concentricBlockBall4D)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_wilson stepChartPot)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (Relative likelihood
  likelihood_pos likelihood_continuous likelihood_reads)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.MixedDifferenceOfTheWeightOfAStepFromAnOscillationOfAMeanOverASetOfLinks4D
  (setKernelRatio_range_of_kernel_range)
open Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D
open Aperanton.MidpointOfTheChartPotentialOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevel4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (regChartHalfDiff)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)

/-! ## Section 1. The quotient of a set at Wilson's weight is a mean of the likelihood -/

/-- **AT WILSON'S WEIGHT THE QUOTIENT OF A SET IS THE MEAN OVER THE SET OF THE QUOTIENT OF THE
    KERNEL** at the two coarse fields (`likelihood` of root 1704), given the coarse field and
    the fine links off the set. -/
theorem setKernelRatio_wilson_eq_stepSetCondExpect_likelihood (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (V V' : Link4D Nc → G) (U : Link4D Nf → G) :
    setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) S V V' U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (likelihood s a V V') V U := by
  unfold setKernelRatio
  exact stepSetCondExpectW_wilson G hs a β S (likelihood s a V V') V U

/-! ## Section 2. The oscillation and the range of the quotient of a set under relative mixing -/

/-- **THE OSCILLATION OF THE QUOTIENT OF A SET UNDER RELATIVE MIXING.** A coarse field `V0` with
    the relative form `Relative L a β hNf z I R J V0` of root 1704, a set `S` that holds the
    non-tree links of the ball of the radius `R` about `z`, a coarse field `Vp` that agrees
    with `V0` at the links beyond the distance `I + 2` of `z`, and the kernel at `Vp` between
    `exp (-K₁)` and `exp K₁` times the kernel at `V0` at every fine field: the values of the
    quotient of the set from `V0` to `Vp` at any two outsides differ by at most
    `8 (1/2)^J (exp K₁ - exp (-K₁))`. -/
theorem abs_setKernelRatio_sub_le_of_relative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {I R J : ℕ} {a β K₁ : ℝ}
    {V0 Vp : Link4D Nc → G} (hrel : Relative L a β hNf z I R J V0)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hloc : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hk : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (U U₀ : Link4D Nf → G) :
    |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀| ≤
      8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁)) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hlc := likelihood_continuous (Nf := Nf) hs (a * β) V0 Vp
  have hpos : ∀ W : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) W V0 :=
    fun W ↦ stapledBlockKer_pos G hs (a * β) W V0
  have hl1 : ∀ W : Link4D Nf → G,
      Real.exp (-K₁) ≤ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W := fun W ↦ by
    unfold likelihood
    rw [le_div_iff₀ (hpos W)]
    exact (hk W).1
  have hl2 : ∀ W : Link4D Nf → G,
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W ≤ Real.exp K₁ := fun W ↦ by
    unfold likelihood
    rw [div_le_iff₀ (hpos W)]
    exact (hk W).2
  have hb₁ : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W| ≤ Real.exp K₁ := fun W ↦ by
    rw [abs_of_pos (likelihood_pos hs (a * β) V0 Vp W)]
    exact hl2 W
  have hb₂ : ∀ _ : Link4D Nf → G, |Real.exp (-K₁)| ≤ Real.exp (-K₁) := fun _ ↦
    (abs_of_pos (Real.exp_pos _)).le
  have hFm : Measurable (fun W : Link4D Nf → G ↦
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W - Real.exp (-K₁)) :=
    hlc.measurable.sub measurable_const
  have hF0 : ∀ W : Link4D Nf → G,
      0 ≤ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W - Real.exp (-K₁) := fun W ↦
    sub_nonneg.mpr (hl1 W)
  have hFb : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W - Real.exp (-K₁)| ≤ Real.exp K₁ :=
    fun W ↦ by
      rw [abs_of_nonneg (hF0 W)]
      linarith only [hl2 W, Real.exp_pos (-K₁)]
  have hFr : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (I + 3))
      (fun W : Link4D Nf → G ↦
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W - Real.exp (-K₁)) := by
    intro U₁ U₂ hag
    have h := likelihood_reads hNf hs (a * β) hloc U₁ U₂ hag
    change likelihood L.carrier.wilsonPlaq (a * β) V0 Vp U₁ - Real.exp (-K₁) =
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp U₂ - Real.exp (-K₁)
    rw [h]
  have key := hrel S S hS (fun _ h ↦ h)
    (fun W : Link4D Nf → G ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W - Real.exp (-K₁))
    hFm hFb hF0 hFr U U₀
  have hsub : ∀ W : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) β S
          (fun W' ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W' - Real.exp (-K₁)) V0 W =
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp W - Real.exp (-K₁) := fun W ↦ by
    have h1 := stepSetCondExpect_sub G hs (a * β) β S
      (h₁ := likelihood L.carrier.wilsonPlaq (a * β) V0 Vp)
      (h₂ := fun _ ↦ Real.exp (-K₁)) hlc.measurable measurable_const hb₁ hb₂ V0 W
    have h2 := stepSetCondExpect_const G hs (a * β) β S (Real.exp (-K₁)) V0 W
    have h3 := setKernelRatio_wilson_eq_stepSetCondExpect_likelihood G hs (a * β) β S V0 Vp W
    rw [h2] at h1
    rw [h3]
    exact h1
  rw [hsub U, hsub U₀] at key
  have hr0 := (setKernelRatio_range_of_kernel_range G hs (a * β)
    (continuous_wilsonBoltzmann4D G (N := Nf) hs β)
    (fun W ↦ wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β W) S V0 Vp hk U₀).2
  have hd0 : (0 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ J := by positivity
  have e : setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U - Real.exp (-K₁) -
        (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ - Real.exp (-K₁)) =
      setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ := by ring
  rw [e] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith only [hr0]) hd0)

/-- **THE RANGE OF THE QUOTIENT OF A SET UNDER RELATIVE MIXING.** Under the hypotheses of the
    oscillation, with `osc = 8 (1/2)^J (exp K₁ - exp (-K₁))`, `0 ≤ K₁` and
    `2 osc exp K₁ ≤ 1`: there is `α > 0` such that at every outside the quotient of the set
    from `V0` to `Vp` lies between `α` and `exp (4 osc exp K₁) α`. -/
theorem exists_range_setKernelRatio_of_relative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {I R J : ℕ} {a β K₁ : ℝ}
    {V0 Vp : Link4D Nc → G} (hrel : Relative L a β hNf z I R J V0)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hloc : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hk : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hK₁ : 0 ≤ K₁)
    (hsmall : 2 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁ ≤ 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ U : Link4D Nf → G,
      α ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U ∧
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U ≤
          Real.exp (4 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) *
            Real.exp K₁) * α := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hosc0 : 0 ≤ 8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁)) :=
    mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hK₁])))
  exact exists_range_of_oscillation
    (r := fun U : Link4D Nf → G ↦ setKernelRatio G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a * β) (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U)
    hosc0
    (fun U ↦ (setKernelRatio_range_of_kernel_range G hs (a * β)
      (continuous_wilsonBoltzmann4D G (N := Nf) hs β)
      (fun W ↦ wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β W) S V0 Vp hk U).1)
    (fun U U' ↦ abs_setKernelRatio_sub_le_of_relative L hNf hrel S hS hloc hk U U')
    hsmall

/-! ## Section 3. The chart potential of the second step at the whole weight of the first
block level, under relative mixing -/

set_option maxHeartbeats 1600000 in
-- The statement holds the chart potential of the second step at three points and the
-- partition integrals of a region of the first step at three coarse fields.
/-- **THE MIDPOINT INEQUALITY OF THE CHART POTENTIAL OF THE SECOND STEP AT THE WHOLE WEIGHT OF
    THE FIRST BLOCK LEVEL, UNDER RELATIVE MIXING.** The statement of root 2617 with the range
    of the regional quotient supplied: the midpoint field `V10` has the relative form
    `Relative L a β hNf z I R J V10` of root 1704, the region `Λ1` holds the ball of the radius
    `R` about `z`, and `V1p` agrees with `V10` at the links beyond the distance `I + 2` of
    `z`. With `osc = 8 (1/2)^J (exp K₁ - exp (-K₁))`, `2 osc exp K₁ ≤ 1` and
    `w = 4 osc exp K₁`: if at every fine field with `χ = 0` the midpoint inequality holds for
    the free energy of `Λ1` at its outside plus `D2` with the modulus `κ`, then
    `P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
    p (exp x cosh (x + w / 2 + 2 K₁) - 1)`, `x = max (K + K₁² / 2 + sd) 0`. -/
theorem stepChartPot_firstBlockWeight_midpoint_of_relative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)] [∀ μ, NeZero (Nf μ)]
    (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * N1 μ)
    (Λ1 : Finset (Site4D N1)) (Λ2 : Finset (Site4D N2))
    {a a2 β r2 κ p K₁ K sd : ℝ} (hr2 : 0 ≤ r2)
    (hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ 1 / 4)
    (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
    (V1p V1m V10 : Link4D N1 → G) (V2 : Link4D N2 → G)
    (y y' : Fin (regBlockFibreDim L hN1 Λ2) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r2) r2) (hy' : ∀ j, y' j ∈ Set.Icc (-r2) r2)
    (hV1p : ∀ ℓ : Link4D N1,
      carrierOnto L (V1p ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y ℓ)
    (hV1m : ∀ ℓ : Link4D N1,
      carrierOnto L (V1m ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y' ℓ)
    (hV10 : ∀ ℓ : Link4D N1, carrierOnto L (V10 ℓ) =
      regChartField L hN1 Λ2 W1_bg_Λ W1_out (fun j ↦ (y j + y' j) / 2) ℓ)
    (hK₁ : 2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ K₁)
    (hK : 3 / 2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (∑ j, (y j - y' j) ^ 2) ≤ K)
    (hsd : sd = regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
          (fun j ↦ (y j + y' j) / 2) -
        (regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
          regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 +
        κ / 8 * ∑ j, (y j - y' j) ^ 2)
    {z : Site4D N1} {I R J : ℕ} (hrel : Relative L a β hNf z I R J V10)
    (hΛ1 : ∀ x : Site4D N1, x ∈ concentricBlockBall4D z R → x ∈ Λ1)
    (hloc : ∀ e : Link4D N1, I + 2 < siteInfDist z e.1 → V1p e = V10 e)
    (hsmall : 2 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁ ≤ 1)
    {χ : (Link4D Nf → G) → ℝ} (hχm : Measurable χ) (hχ01 : ∀ U, χ U = 0 ∨ χ U = 1)
    (hex : ∃ U, χ U = 0) (hp : 0 ≤ p)
    (hχp : weightCondFluctExpect G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq (a * β)
      (wilsonBoltzmann4D L.carrier.wilsonPlaq β) χ V10 ≤ p)
    (hgood : ∀ U : Link4D Nf → G, χ U = 0 →
      -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq (a * β) β V10
            (regOutProj hNf Λ1 U)) +
          regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
            (fun j ↦ (y j + y' j) / 2) ≤
        (-Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq (a * β) β V1p
              (regOutProj hNf Λ1 U)) +
            -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq (a * β) β V1m
              (regOutProj hNf Λ1 U)) +
            regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
            regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 -
          κ / 8 * ∑ j, (y j - y' j) ^ 2) :
    stepChartPot L hN1 Λ2 a2
        (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) (a * β)
          (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2
        (fun j ↦ (y j + y' j) / 2) ≤
      (stepChartPot L hN1 Λ2 a2
          (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) (a * β)
            (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y +
        stepChartPot L hN1 Λ2 a2
          (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) (a * β)
            (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y') / 2 -
        κ / 8 * ∑ j, (y j - y' j) ^ 2 +
        (4 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁) ^ 2 / 8 +
        p * (Real.exp (max (K + K₁ ^ 2 / 2 + sd) 0) *
          Real.cosh (max (K + K₁ ^ 2 / 2 + sd) 0 +
            (4 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁) / 2 +
            2 * K₁) - 1) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hker := fun U' : Link4D Nf → G ↦ stapledBlockKer_regChart_triple_bounds L hN1 Λ2 hr2
    hr4 W1_bg_Λ W1_out V1p V1m V10 y y' hy hy' hV1p hV1m hV10 hK₁ hK U'
  have hK₁0 : 0 ≤ K₁ :=
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (a * β))) (frobNorm_nonneg _))
      (Finset.sum_nonneg fun ℓ _ ↦ frobNorm_nonneg _)).trans hK₁
  have hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e →
      regNonTreeLinkSet hNf Λ1 e := fun e he ↦ ⟨he.1, hΛ1 _ he.2⟩
  obtain ⟨α, hα, hrange⟩ := exists_range_setKernelRatio_of_relative L hNf hrel
    (regNonTreeLinkSet hNf Λ1) hS hloc (fun U' ↦ ⟨(hker U').1, (hker U').2.1⟩) hK₁0 hsmall
  have hw : 0 ≤ 4 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁ :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hK₁0])))))
      (Real.exp_pos _).le
  refine stepChartPot_firstBlockWeight_midpoint_of_good_outsides L hN1 hNf Λ1 Λ2 hr2 hr4
    W1_bg_Λ W1_out V1p V1m V10 V2 y y' hy hy' hV1p hV1m hV10 hK₁ hK hsd hχm hχ01 hex hα hw
    hp hχp fun U h ↦ ?_
  have hr := hrange U
  rw [setKernelRatio_wilson_regNonTree_eq G hNf Λ1 hs hs_conj (a * β) β V10 V1p U] at hr
  exact ⟨hr.1, hr.2, hgood U h⟩

end

end Aperanton.RangeOfTheRegionalQuotientFromRelativeMixingAndTheChartMidpointOfTheFirstLevel4D
