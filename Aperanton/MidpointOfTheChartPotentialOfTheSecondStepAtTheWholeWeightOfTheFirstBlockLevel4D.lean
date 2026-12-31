/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D
import Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
/-!
# The midpoint inequality of the chart potential of the second step at the whole weight of
the first block level

Namespace
`Aperanton.MidpointOfTheChartPotentialOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The passage `neg_log_stepStapledWeight_secondDifference_ge_of_set_means` and
`setKernelRatio_bounds_of_kernel_bounds` of root 2604; `setKernelRatio_wilson_regNonTree_eq`
and `setKernelRatio_wilson_regNonTree_mul_eq` of root 2613; `regTreeGaugePartition`,
`regOutProj`, `regNonTreeLinkSet` of root 898; `regFreeSecondDiff` of root 2253; the three
fields of a chart triple `regChart_three_fields_chart` of root 2377 with `regChartHalfDiff`
of root 2358 and `regChartField` of root 2113; `kernel_sums_of_chart_triple` of root 2403;
`stapledBlockKer_triple_bounds` of root 2417; `stepChartPot` and `stepChartPot_eq` of root
2591; `stepStapledWeight_carrierOnto_eq` of root 845; `regStapledChartNegLogDensity` of
root 852.

## What it proves

Three lattices `Nf = 2 N1`, `N1 = 2 N2`. `Z V` is the weight of the first block level at a
first-block field `V` (the Haar integral over the fine lattice of the stapled kernel at the
sharpness `a1` times Wilson's weight at `β`); `Z_Λ V W_out` is the partition integral of a
region `Λ1` of the first block lattice at an outside.

1. `neg_log_firstBlockWeight_secondDifference_ge_of_good_outsides_max`: THE SECOND DIFFERENCE
   OF THE WHOLE WEIGHT FOR EVERY NUMBER `sd`. With the bounds `K₁`, `K` of the kernel, a
   measurable `χ` with the values `0` and `1`, zero at one field at least, with the mean
   under one step at `V0` at most `p`: if at the fields with `χ = 0` the quotient
   `Z_Λ Vp / Z_Λ V0` at the outside lies in `[α, exp w α]` and the second difference of the
   free energy of the region is at least `2 sd`, then with `x = max (K + K₁² / 2 + sd) 0`:
   `-log Z Vp - log Z Vm + 2 log Z V0 ≥ 2 sd - w² / 4 - 2 p (exp x cosh (x + w / 2 + 2 K₁) - 1)`.
2. `stapledBlockKer_regChart_triple_bounds`: THE KERNEL AT A CHART TRIPLE OF A REGION. For
   three first-block fields whose carrier values are the fields of the chart of a region
   `Λ2` of the second block lattice at `y`, `y'` and at the midpoint (the box of the radius
   `r2`, `2 √m r2 ≤ 1/4`), `K₁` at least `2 |a1| ‖1‖` times the sum of the norms of the half
   difference of the chart fields and `K` at least `(3/2) |a1| ‖1‖ Σ (y - y')²`: at every
   fine field the kernel at `y` lies between `exp (-K₁)` and `exp K₁` times the kernel at
   the midpoint, and the product of the kernels at `y`, `y'` is at most `exp (2 K)` times the
   square of the kernel at the midpoint.
3. `stepChartPot_firstBlockWeight_midpoint_of_good_outsides`: THE CHART POTENTIAL OF THE
   SECOND STEP AT THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL. `P` is `stepChartPot` of `Λ2` at
   the sharpness `a2` and the fine weight
   `stepStapledWeight (carrierRange L) (matrixPlaq L) a1 (wilsonBoltzmann4D (matrixPlaq L) β)`;
   `D2` is the chart potential of `Λ2` at the coupling zero. If at every fine field with
   `χ = 0` the quotient `Z_Λ V1p / Z_Λ V10` at the outside lies in `[α, exp w α]` and

       `-log Z_Λ V10 + D2 ((y + y') / 2) ≤
         (-log Z_Λ V1p - log Z_Λ V1m + D2 y + D2 y') / 2 - (κ / 8) Σ (y - y')²`

   (the conclusion of `firstBlockLevel_chart_midpoint` of root 2429 at that outside), then

       `P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
         p (exp x cosh (x + w / 2 + 2 K₁) - 1)`,

   `x = max (K + K₁² / 2 + sd) 0`, `sd = D2 ((y + y') / 2) - (D2 y + D2 y') / 2 +
   (κ / 8) Σ (y - y')²`.

## The row

Root 2429 holds the midpoint inequality of the chart potential of the first block level with
the fine level integrated in a region at ONE reference outside. Root 2613 passes from the
free energies of a region at the outsides to the whole weight of the first block level.
Statement 3 joins them in the letters of root 2591: the function whose midpoint convexity on
the chart box (`MidConvexOn`, root 868) the statements of roots 2528, 2536 and 2599 take as
their first hypothesis at the level below the top. The inequality of root 2429 is asked at
the outsides with `χ = 0` alone; the other outsides enter through the bounds of the kernel at
the chart triple (statement 2) and their weight `p`.

## The constants at the values the hypotheses force

With `n` first-block links in the blocks of `Λ2` and `S = Σ (y - y')²`:
`K = (3/2) |a1| ‖1‖ S` and `K₁ ≤ |a1| ‖1‖ sqrt (n S)`. The relative form of root 1704
(`Relative`: the mean over a set of a nonnegative function that reads the tree gauge on a
ball moves between two outsides by at most `d = 8 (1/2)^J` times its value) at the quotient
of the kernel less `exp (-K₁)`, a nonnegative function at most `exp K₁ - exp (-K₁)` that
reads the tree gauge on a ball (`likelihood_reads`, root 1704), gives an oscillation of the
quotient of the set of at most `d (exp K₁ - exp (-K₁))`: `w` is of the order `2 d K₁`, and
`w² / 8` of the order `d² a1² ‖1‖² n S / 2`, small against `(κ / 8) S` once
`256 · 4^(-J) a1² ‖1‖² n` is small against `κ`. The last term is of the order
`p (6 x + 32 (K₁ + w / 4)²)` for small arguments (`exp_mul_cosh_sub_one_le` of root 2429):
small against `(κ / 8) S` once `p a1² ‖1‖² n` is small against `κ`; the mean of one less
the cutoff of a stride group at every outside is at most the number of the cells of its
collar times `exp (-c_gain β / 4)` (`annular_cost`, root 1696).

## The controls

`y = y'`: the three fields agree, `K₁ = 0` and `K = 0` are admitted, every quotient is one
(`α = 1`, `w = 0`), `sd = 0`, `x = 0`, and statement 3 reads `P y ≤ P y`. `χ = 0` at every
field (`p = 0`): the loss is `w² / 8` alone. In statement 1 with `sd ≥ 0` the number `x` is
`K + K₁² / 2 + sd`, the exponent of root 2613.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem): at the level below the top it is `MidConvexOn` of the
function `P` of statement 3 on the chart box of a clean region. For the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`neg_log_firstBlockWeight_secondDifference_ge_of_good_outsides_max`;
`stapledBlockKer_regChart_triple_bounds`;
`stepChartPot_firstBlockWeight_midpoint_of_good_outsides`.

## The domain of the statements

Statement 1: every compact second countable Hausdorff group with its Haar probability, every
continuous plaquette function invariant under conjugation, every pair of lattices with
`Nf = 2 Nc`, every region. Statements 2 and 3: every compact connected simple Lie group in
the frame of the library, three lattices with `Nf = 2 N1` and `N1 = 2 N2`, every region of
each, every sharpness and coupling.
-/

set_option autoImplicit false

namespace Aperanton.MidpointOfTheChartPotentialOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevel4D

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
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
  (regFreeSecondDiff)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (regChartHalfDiff)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (regChart_three_fields_chart)
open Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D
  (kernel_sums_of_chart_triple)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (stapledBlockKer_triple_bounds)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepChartPot stepChartPot_eq)

/-! ## Section 1. The second difference of the whole weight for every number `sd` -/

/-- **THE SECOND DIFFERENCE OF MINUS THE LOGARITHM OF THE WEIGHT OF THE FIRST BLOCK LEVEL FROM
    THE GOOD OUTSIDES, FOR EVERY NUMBER `sd`.** Wilson's weight, a region, three coarse fields
    with the bounds `K₁`, `K` of the kernel, a measurable `χ` with the values `0` and `1`,
    zero at one field at least, whose mean under one step at `V0` is at most `p`. If at every
    field where `χ = 0` the quotient of the partition integrals of the region lies in
    `[α, exp w α]` and the second difference of the free energy of the region is at least
    `2 sd`, then with `x = max (K + K₁² / 2 + sd) 0` the second difference of minus the
    logarithm of the weight of the first block level is at least
    `2 sd - w² / 4 - 2 p (exp x cosh (x + w / 2 + 2 K₁) - 1)`. -/
theorem neg_log_firstBlockWeight_secondDifference_ge_of_good_outsides_max (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vp Vm V0 : Link4D Nc → G)
    {χ : (Link4D Nf → G) → ℝ} (hχm : Measurable χ) (hχ01 : ∀ U, χ U = 0 ∨ χ U = 1)
    (hex : ∃ U, χ U = 0)
    {α w sd K K₁ p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hK₁ : 0 ≤ K₁) (hp : 0 ≤ p)
    (hχp : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) χ V0 ≤ p)
    (hker : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ≤
          Real.exp (2 * K) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ^ 2)
    (hgood : ∀ U : Link4D Nf → G, χ U = 0 →
      α ≤ regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) ∧
        regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) ≤ Real.exp w * α ∧
        2 * sd ≤ regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U)) :
    2 * sd - w ^ 2 / 4 -
        2 * p * (Real.exp (max (K + K₁ ^ 2 / 2 + sd) 0) *
          Real.cosh (max (K + K₁ ^ 2 / 2 + sd) 0 + w / 2 + 2 * K₁) - 1) ≤
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vp) +
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vm) -
        2 * -Real.log
          (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) := by
  have hW := continuous_wilsonBoltzmann4D G (N := Nf) hs β
  have hWpos : ∀ U : Link4D Nf → G, 0 < wilsonBoltzmann4D s β U := fun U ↦
    wilsonBoltzmann4D_pos s β U
  have hb := fun U : Link4D Nf → G ↦ setKernelRatio_bounds_of_kernel_bounds G hs a hW hWpos
    (regNonTreeLinkSet hNf Λ) V0 Vp Vm hker U
  obtain ⟨U₀, hU₀⟩ := hex
  obtain ⟨g1, g2, -⟩ := hgood U₀ hU₀
  have hb0 := hb U₀
  rw [setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U₀] at hb0
  have hαK : α ≤ Real.exp K₁ := g1.trans hb0.2.1
  have hKα : Real.exp (-K₁) ≤ Real.exp w * α := hb0.1.trans g2
  have hχb : ∀ U : Link4D Nf → G, |χ U| ≤ 1 := fun U ↦ by
    rcases hχ01 U with h | h
    · rw [h, abs_zero]
      exact zero_le_one
    · rw [h, abs_one]
  have hprod : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
            (regNonTreeLinkSet hNf Λ) V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
            (regNonTreeLinkSet hNf Λ) V0 Vm U ≤
        Real.exp (2 * (K + K₁ ^ 2 / 2)) := fun U ↦ by
    obtain ⟨-, -, b3⟩ := hb U
    have hc := Real.cosh_le_exp_half_sq K₁
    have hc0 : 0 ≤ Real.cosh K₁ := (Real.cosh_pos K₁).le
    have hc2 : Real.cosh K₁ ^ 2 ≤ Real.exp (K₁ ^ 2) := by
      have h2 := pow_le_pow_left₀ hc0 hc 2
      have e3 : Real.exp (K₁ ^ 2 / 2) ^ 2 = Real.exp (K₁ ^ 2) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [e3] at h2
      exact h2
    have e4 : Real.exp (2 * (K + K₁ ^ 2 / 2)) = Real.exp (2 * K) * Real.exp (K₁ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e4]
    exact b3.trans (mul_le_mul_of_nonneg_left hc2 (Real.exp_pos _).le)
  obtain ⟨sd', hsd'⟩ : ∃ t : ℝ, t = max sd (-(K + K₁ ^ 2 / 2)) := ⟨_, rfl⟩
  have hsd1 : sd ≤ sd' := by
    rw [hsd']
    exact le_max_left _ _
  have hsd2 : -(K + K₁ ^ 2 / 2) ≤ sd' := by
    rw [hsd']
    exact le_max_right _ _
  have hsK' : -sd' ≤ K + K₁ ^ 2 / 2 := by linarith only [hsd2]
  have hk : 0 ≤ 2 * K₁ := by linarith only [hK₁]
  have key : 2 * sd' - w ^ 2 / 4 -
        2 * p * (Real.exp (K + K₁ ^ 2 / 2 + sd') *
          Real.cosh (K + K₁ ^ 2 / 2 + sd' + w / 2 + 2 * K₁) - 1) ≤
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vp) +
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vm) -
        2 * -Real.log
          (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) := by
    refine neg_log_stepStapledWeight_secondDifference_ge_of_set_means G hs a hW hWpos
      (regNonTreeLinkSet hNf Λ) Vp Vm V0 hχm hχb hα hw hk hsK' hp hχp fun U ↦ ?_
    rcases hχ01 U with h | h
    · obtain ⟨g1', g2', g3'⟩ := hgood U h
      refine Or.inl ⟨h, ?_, ?_, ?_⟩
      · rw [setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U]
        exact g1'
      · rw [setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U]
        exact g2'
      · rcases le_total sd (-(K + K₁ ^ 2 / 2)) with hcs | hcs
        · have hle : sd' ≤ -(K + K₁ ^ 2 / 2) := by
            rw [hsd']
            exact max_le hcs (le_refl _)
          exact (hprod U).trans (Real.exp_le_exp.mpr (by linarith only [hle]))
        · have he : sd' = sd := by
            rw [hsd']
            exact max_eq_left hcs
          rw [setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj a β Vp Vm V0 U]
          exact Real.exp_le_exp.mpr (by linarith only [g3', he])
    · obtain ⟨b1, b2, -⟩ := hb U
      refine Or.inr ⟨h.symm.le, ?_, ?_, hprod U⟩
      · have e : Real.exp (-(2 * K₁)) * Real.exp K₁ = Real.exp (-K₁) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h1 := mul_le_mul_of_nonneg_left hαK (Real.exp_pos (-(2 * K₁))).le
        rw [e] at h1
        exact h1.trans b1
      · have e : Real.exp (w + 2 * K₁) * α = Real.exp (2 * K₁) * (Real.exp w * α) := by
          rw [Real.exp_add]
          ring
        have e2 : Real.exp (2 * K₁) * Real.exp (-K₁) = Real.exp K₁ := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h1 := mul_le_mul_of_nonneg_left hKα (Real.exp_pos (2 * K₁)).le
        rw [e2] at h1
        rw [e]
        exact b2.trans h1
  have hx : K + K₁ ^ 2 / 2 + sd' = max (K + K₁ ^ 2 / 2 + sd) 0 := by
    rcases le_total sd (-(K + K₁ ^ 2 / 2)) with hcs | hcs
    · rw [hsd', max_eq_right hcs, max_eq_right (by linarith only [hcs])]
      ring
    · rw [hsd', max_eq_left hcs, max_eq_left (by linarith only [hcs])]
  rw [hx] at key
  linarith only [key, hsd1]

/-! ## Section 2. The kernel at the three fields of a chart triple of a region -/

/-- **THE BLOCK KERNEL AT THE THREE FIELDS OF A CHART TRIPLE OF A REGION.** Three coarse fields
    of the first step whose carrier values are the fields of the chart of a region `Λ2` of the
    second block lattice at `y`, `y'` and at their midpoint, the points in the box of the
    radius `r2` with `2 √m r2 ≤ 1/4`: for `K₁` at least `2 |a1| ‖1‖` times the sum of the
    norms of the half difference of the chart fields and `K` at least `(3/2) |a1| ‖1‖` times
    the squared distance of the points, at every fine field the kernel at `y` lies between
    `exp (-K₁)` and `exp K₁` times the kernel at the midpoint, and the product of the kernels
    at `y` and `y'` is at most `exp (2 K)` times the square of the kernel at the midpoint. -/
theorem stapledBlockKer_regChart_triple_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)]
    (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (Λ2 : Finset (Site4D N2))
    {a1 r2 K₁ K : ℝ} (hr2 : 0 ≤ r2)
    (hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ 1 / 4)
    (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
    (V1p V1m V10 : Link4D N1 → G)
    (y y' : Fin (regBlockFibreDim L hN1 Λ2) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r2) r2) (hy' : ∀ j, y' j ∈ Set.Icc (-r2) r2)
    (hV1p : ∀ ℓ : Link4D N1,
      carrierOnto L (V1p ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y ℓ)
    (hV1m : ∀ ℓ : Link4D N1,
      carrierOnto L (V1m ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y' ℓ)
    (hV10 : ∀ ℓ : Link4D N1, carrierOnto L (V10 ℓ) =
      regChartField L hN1 Λ2 W1_bg_Λ W1_out (fun j ↦ (y j + y' j) / 2) ℓ)
    (hK₁ : 2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ K₁)
    (hK : 3 / 2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (∑ j, (y j - y' j) ^ 2) ≤ K)
    (U : Link4D Nf → G) :
    Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V10 ≤
        stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V1p ∧
      stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V1p ≤
        Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V10 ∧
      stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V1p *
          stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V1m ≤
        Real.exp (2 * K) *
          stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V10 ^ 2 := by
  obtain ⟨M1, hM1_norm, -, hY_val, hY'_val, hY0_val, -, hH1_pars⟩ :=
    regChart_three_fields_chart L hN1 Λ2 hr2 W1_bg_Λ W1_out y y' hy hy'
  have hMH : ∀ ℓ : Link4D N1,
      frobNorm (M1 ℓ) + frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ≤ 1 / 4 :=
    fun ℓ ↦ (hM1_norm ℓ).trans hr4
  obtain ⟨hs1, hs2, hs3⟩ := kernel_sums_of_chart_triple L a1 V1p V1m V10
    (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) M1
    (regChartHalfDiff L hN1 Λ2 y y') hMH
    (fun ℓ ↦ by
      rw [hV1p ℓ]
      exact (hY_val ℓ).1)
    (fun ℓ ↦ by
      rw [hV1m ℓ]
      exact (hY'_val ℓ).1)
    (fun ℓ ↦ by
      rw [hV10 ℓ]
      exact (hY0_val ℓ).1)
  rw [hH1_pars] at hs2 hs3
  have hA : 8 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2) ≤
      2 * K - 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2) := by linarith only [hK]
  have h := stapledBlockKer_triple_bounds L.carrier.rep a1 U V10 V1p V1m (hs1.trans hK₁) hs2
    (hs3.trans hA)
  have e : 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2) +
      (2 * K - 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2)) = 2 * K := by ring
  rw [e] at h
  exact h

/-! ## Section 3. The chart potential of the second step at the whole weight of the first
block level -/

/-- Wilson's weight of a field with values in the group is Wilson's weight, for the plaquette
    function of the matrix range, of its image in the matrix range. -/
private lemma wilsonBoltzmann4D_matrixPlaq_carrierOnto
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (β₀ : ℝ) (U : Link4D Nf → G) :
    wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ U =
      wilsonBoltzmann4D (matrixPlaq L) β₀ (fun e ↦ carrierOnto L (U e)) := by
  unfold wilsonBoltzmann4D wilsonAction4D
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold plaquetteHolonomy4D
  dsimp only
  have h : carrierOnto L (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹) =
      carrierOnto L (U (p.1, p.2.1.1)) * carrierOnto L (U (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
        (carrierOnto L (U (shiftSite4D p.1 p.2.1.2, p.2.1.1)))⁻¹ *
        (carrierOnto L (U (p.1, p.2.1.2)))⁻¹ := by
    simp only [map_mul, map_inv]
  rw [← h]
  rfl

set_option maxHeartbeats 1600000 in
-- The statement holds the chart potential of the second step at three points and the
-- partition integrals of a region of the first step at three coarse fields.
/-- **THE MIDPOINT INEQUALITY OF THE CHART POTENTIAL OF THE SECOND STEP AT THE WHOLE WEIGHT OF
    THE FIRST BLOCK LEVEL.** For three lattices `Nf = 2 N1`, `N1 = 2 N2`, a region `Λ2` of the
    second block lattice with a chart, and a region `Λ1` of the first block lattice: let `P`
    be the chart potential `stepChartPot` of `Λ2` at the sharpness `a2` and the fine weight
    `stepStapledWeight (carrierRange L) (matrixPlaq L) a1 (wilsonBoltzmann4D (matrixPlaq L) β)`,
    the whole weight of the first block level, and `D2` the same potential at the coupling
    zero with no fine weight. For two points `y`, `y'` of the box of the radius `r2`, three
    first-block fields whose carrier values are the chart fields at `y`, `y'` and at the
    midpoint, and a measurable `χ` with the values `0` and `1`, zero at one fine field at
    least, with the mean under one step at the midpoint field at most `p`: if at every fine
    field with `χ = 0` the quotient of the partition integrals of `Λ1` at its outside lies in
    `[α, exp w α]` and the midpoint inequality holds there for the free energy of `Λ1` plus
    `D2` with the modulus `κ`, then
    `P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
    p (exp x cosh (x + w / 2 + 2 K₁) - 1)`, `x = max (K + K₁² / 2 + sd) 0`, with `K₁`, `K`
    the bounds of the kernel at the chart triple and
    `sd = D2 ((y + y') / 2) - (D2 y + D2 y') / 2 + (κ / 8) Σ (y - y')²`. -/
theorem stepChartPot_firstBlockWeight_midpoint_of_good_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)] [∀ μ, NeZero (Nf μ)]
    (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * N1 μ)
    (Λ1 : Finset (Site4D N1)) (Λ2 : Finset (Site4D N2))
    {a1 a2 β r2 κ α w p K₁ K sd : ℝ} (hr2 : 0 ≤ r2)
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
    (hK₁ : 2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ K₁)
    (hK : 3 / 2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (∑ j, (y j - y' j) ^ 2) ≤ K)
    (hsd : sd = regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
          (fun j ↦ (y j + y' j) / 2) -
        (regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
          regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 +
        κ / 8 * ∑ j, (y j - y' j) ^ 2)
    {χ : (Link4D Nf → G) → ℝ} (hχm : Measurable χ) (hχ01 : ∀ U, χ U = 0 ∨ χ U = 1)
    (hex : ∃ U, χ U = 0) (hα : 0 < α) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (hχp : weightCondFluctExpect G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1
      (wilsonBoltzmann4D L.carrier.wilsonPlaq β) χ V10 ≤ p)
    (hgood : ∀ U : Link4D Nf → G, χ U = 0 →
      α ≤ regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1p (regOutProj hNf Λ1 U) /
          regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V10
            (regOutProj hNf Λ1 U) ∧
        regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1p (regOutProj hNf Λ1 U) /
            regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V10
              (regOutProj hNf Λ1 U) ≤ Real.exp w * α ∧
        -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V10
              (regOutProj hNf Λ1 U)) +
            regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
              (fun j ↦ (y j + y' j) / 2) ≤
          (-Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1p
                (regOutProj hNf Λ1 U)) +
              -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1m
                (regOutProj hNf Λ1 U)) +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 -
            κ / 8 * ∑ j, (y j - y' j) ^ 2) :
    stepChartPot L hN1 Λ2 a2
        (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
          (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2
        (fun j ↦ (y j + y' j) / 2) ≤
      (stepChartPot L hN1 Λ2 a2
          (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
            (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y +
        stepChartPot L hN1 Λ2 a2
          (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
            (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y') / 2 -
        κ / 8 * ∑ j, (y j - y' j) ^ 2 + w ^ 2 / 8 +
        p * (Real.exp (max (K + K₁ ^ 2 / 2 + sd) 0) *
          Real.cosh (max (K + K₁ ^ 2 / 2 + sd) 0 + w / 2 + 2 * K₁) - 1) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hker := fun U' : Link4D Nf → G ↦ stapledBlockKer_regChart_triple_bounds L hN1 Λ2 hr2
    hr4 W1_bg_Λ W1_out V1p V1m V10 y y' hy hy' hV1p hV1m hV10 hK₁ hK U'
  have hK₁0 : 0 ≤ K₁ :=
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg a1)) (frobNorm_nonneg _))
      (Finset.sum_nonneg fun ℓ _ ↦ frobNorm_nonneg _)).trans hK₁
  have hgood' : ∀ U : Link4D Nf → G, χ U = 0 →
      α ≤ regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1p (regOutProj hNf Λ1 U) /
          regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V10
            (regOutProj hNf Λ1 U) ∧
        regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1p (regOutProj hNf Λ1 U) /
            regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V10
              (regOutProj hNf Λ1 U) ≤ Real.exp w * α ∧
        2 * sd ≤ regFreeSecondDiff G hNf Λ1 L.carrier.wilsonPlaq a1 β V1m V10 V1p
          (regOutProj hNf Λ1 U) := fun U h ↦ by
    obtain ⟨g1, g2, g3⟩ := hgood U h
    refine ⟨g1, g2, ?_⟩
    unfold regFreeSecondDiff
    linarith only [g3, hsd]
  have key := neg_log_firstBlockWeight_secondDifference_ge_of_good_outsides_max G hNf Λ1 hs
    hs_conj a1 β V1p V1m V10 hχm hχ01 hex hα hw hK₁0 hp hχp hker hgood'
  have hwb : wilsonBoltzmann4D L.carrier.wilsonPlaq β =
      fun U : Link4D Nf → G ↦
        wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U e)) :=
    funext (wilsonBoltzmann4D_matrixPlaq_carrierOnto L β)
  have hZ : ∀ V : Link4D N1 → G,
      stepStapledWeight G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V =
        stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
          (wilsonBoltzmann4D (matrixPlaq L) β) (fun ℓ ↦ carrierOnto L (V ℓ)) := fun V ↦ by
    rw [hwb]
    exact stepStapledWeight_carrierOnto_eq L a1
      (continuous_wilsonBoltzmann4D (carrierRange L) (continuous_matrixPlaq L) β) V
  have ep : stepStapledWeight G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V1p =
      stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
        (wilsonBoltzmann4D (matrixPlaq L) β)
        (blockFibreGroupField L N2 N1
          (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out))
          (embedRegChartVec L hN1 Λ2 y)) := by
    rw [hZ V1p]
    exact congrArg _ (funext hV1p)
  have em : stepStapledWeight G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V1m =
      stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
        (wilsonBoltzmann4D (matrixPlaq L) β)
        (blockFibreGroupField L N2 N1
          (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out))
          (embedRegChartVec L hN1 Λ2 y')) := by
    rw [hZ V1m]
    exact congrArg _ (funext hV1m)
  have e0 : stepStapledWeight G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V10 =
      stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
        (wilsonBoltzmann4D (matrixPlaq L) β)
        (blockFibreGroupField L N2 N1
          (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out))
          (embedRegChartVec L hN1 Λ2 (fun j ↦ (y j + y' j) / 2))) := by
    rw [hZ V10]
    exact congrArg _ (funext hV10)
  rw [ep, em, e0] at key
  have h1 := stepChartPot_eq L hN1 Λ2 a2
    (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
      (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y
  have h2 := stepChartPot_eq L hN1 Λ2 a2
    (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
      (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y'
  have h3 := stepChartPot_eq L hN1 Λ2 a2
    (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) a1
      (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 (fun j ↦ (y j + y' j) / 2)
  linarith only [key, h1, h2, h3, hsd]

end

end Aperanton.MidpointOfTheChartPotentialOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevel4D
