/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
import Aperanton.OneRungFourPointRatioEnlargement4D
import Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
/-!
# The regional chart potential and the mean over a set of links of a step at any fine weight

Namespace `Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`effStapledChartNegLogDensity`, `effStapledChartNegLogDensity_wilson_eq` of root 845 (the
chart potential of one step at any positive fine weight, on the whole lattice);
`regStapledChartNegLogDensity`, `NonTreeIn4D`, `NonTreeOut4D`, `patchNonTree`,
`embedRegChartVec`, `regBlockFibreDim`, `regCollarBlocks`, `regActiveCoarseLinks`,
`fineBlock4D` of root 852; `nonTreeBgToGroupField` of root 842; `blockFibreGroupField` of
root 841; `stepSetCondExpect` of root 894; `stepSetIntegral`, `stepSetPartition`,
`stepSetPartition_pos`, `stepSetCondExpect_eq_div` of root 902; `stapledPathHolonomy`,
`faceOffsets4D` of root 469; `wilsonBoltzmann4D`, `plaquetteHolonomy4D` of the lattice model;
`carrierRange`, `carrierOnto`, `matrixPlaq`, `frobNorm` of the matrix reduction.

## What it defines and proves

1. `wOnGroup L W`: a weight of the fields with values in the carrier read on the fields with
   values in the group (the function `fun U ↦ W (fun e ↦ carrierOnto L (U e))` that the chart
   statement of root 845 writes out).
2. `stepSetCondExpectW G s a Wf S F Vc U`: THE MEAN OVER THE LINKS OF A SET `S` AT A FINE
   WEIGHT `Wf`, given the coarse field and the fine links off the set, as the quotient of
   `stepSetCondExpect` at the coupling zero of `Wf F` by that of `Wf`; no integral is
   declared. `stepSetCondExpectW_eq_div`: it is the quotient of the two one-rung integrals of
   root 902 at the coupling zero. `stepSetCondExpectW_wilson`: at Wilson's weight it is
   `stepSetCondExpect` at the coupling of the weight.
3. `stepChartPot L hNf Λ a W W_bg W_out V x`: THE REGIONAL CHART POTENTIAL OF A STEP AT A FINE
   WEIGHT `W`: root 845's `effStapledChartNegLogDensity` at the background patched from the
   region and its outside and at the chart vector of the region embedded in the chart of the
   lattice. `stepChartPot_eq`: it is `regStapledChartNegLogDensity` at the coupling zero less
   the logarithm of `W` at the chart field, the form roots 2528, 2536 and 2586 write out.
   `stepChartPot_wilson`: at `W = wilsonBoltzmann4D (matrixPlaq L) β` it is
   `regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x`.
4. `CollarClean L hNf Λ W_bg W_out Vc r_plaq r_align`: the two collar hypotheses of the
   annulus theorem of root 897 as one predicate; `collarClean_mono`.

## The row

Root 845 holds the weight of every level of a ladder (`towerLevelWeight`), the mean of one
block step at any fine weight (`weightCondFluctExpect`), the chart potential of one step at
any positive fine weight on the whole lattice and the exact chart form of that mean; its head
names the midpoint convexity of that chart potential at the weights of the levels below the
top as the ingredient it takes. Root 852 holds the regional chart potential at Wilson's
weight; roots 2528, 2536 and 2586 hold the chart form of a regional conditional mean and the
quotients of chart means at two exteriors for any positive fine weight, with the potential
written out. This module names the regional potential THROUGH root 845's function, so that
the statements on the weight of a level and the regional statements are said of one object;
the mean over a set of links at a fine weight is defined by two means on file. The first text
of this set (2026-12-25 09:30) wrote the potential out a second time; it was not entered.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3): the midpoint
convexity of `stepChartPot` at `W = towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc
r (k + 1)` on the chart box of a region with a clean collar, for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D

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

open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect)
open Aperanton.PyramidFinestSliceIntegratedWeight4D (stepSetPartition)
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral stepSetPartition_pos
  stepSetCondExpect_eq_div)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (effStapledChartNegLogDensity effStapledChartNegLogDensity_wilson_eq)

/-! ## Section 1. A weight read on the group, and the mean over a set of links at any fine weight -/

/-- A weight of the fields with values in the carrier, read on the fields with values in the
    group through `carrierOnto`. -/
def wOnGroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (W : (Link4D N → carrierRange L) → ℝ) : (Link4D N → G) → ℝ :=
  fun U ↦ W (fun ℓ ↦ carrierOnto L (U ℓ))

/-- THE MEAN OVER THE LINKS OF A SET AT A GENERAL FINE WEIGHT `Wf`, given the coarse field and
    the fine links off the set: the quotient of two means of root 894 at the coupling zero (the
    kernel alone), of `Wf F` and of `Wf`. No integral is declared. -/
def stepSetCondExpectW (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (Wf : (Link4D Nf → G) → ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ Wf U' * F U') Vc U /
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a 0 S Wf Vc U

/-- It is the quotient of the two one-rung integrals of root 902 at the coupling zero. -/
theorem stepSetCondExpectW_eq_div (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (Wf : (Link4D Nf → G) → ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a Wf S F Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ Wf U' * F U') Vc U /
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S Wf Vc U := by
  have hZ : stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S Vc U ≠ 0 :=
    (stepSetPartition_pos G hs a 0 S Vc U).ne'
  unfold stepSetCondExpectW
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div, div_div_div_cancel_right₀ hZ]

/-- At Wilson's weight it is the mean of root 894 at the coupling of the weight. -/
theorem stepSetCondExpectW_wilson (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) S F Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U := by
  have h0 : ∀ U' : Link4D Nf → G, wilsonBoltzmann4D s 0 U' = 1 := fun U' ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [zero_mul, Real.exp_zero]
  rw [stepSetCondExpectW_eq_div G hs]
  unfold stepSetCondExpect stepSetIntegral
  simp only [h0, mul_one, ← mul_assoc]

/-! ## Section 2. The regional chart potential of a step at any fine weight -/

/-- **THE REGIONAL CHART POTENTIAL OF A STEP AT A FINE WEIGHT `W`:** the chart potential of
    one step at a general fine weight of root 845 (`effStapledChartNegLogDensity`), at the
    background patched from the region and its outside and at the chart vector of the region
    embedded in the chart of the lattice. It is a name of that function on a region, not a
    second object. -/
def stepChartPot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a : ℝ) (W : (Link4D Nf → carrierRange L) → ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  effStapledChartNegLogDensity L Nc Nf a W (patchNonTree hNf Λ W_bg_Λ W_out) V
    (embedRegChartVec L hNf Λ x_Λ)

/-- **THE FORM THE REGIONAL STATEMENTS WRITE OUT:** the regional chart potential of the step
    at the coupling zero (the kernel and the Jacobian of the chart) less the logarithm of the
    fine weight at the chart field. -/
theorem stepChartPot_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a : ℝ) (W : (Link4D Nf → carrierRange L) → ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    stepChartPot L hNf Λ a W W_bg_Λ W_out V x_Λ =
      regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out V x_Λ -
        Real.log (W (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ))) := by
  unfold stepChartPot effStapledChartNegLogDensity regStapledChartNegLogDensity
  ring

/-- **AT WILSON'S WEIGHT THE REGIONAL CHART POTENTIAL OF A STEP IS
    `regStapledChartNegLogDensity`.** -/
theorem stepChartPot_wilson {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    stepChartPot L hNf Λ a (wilsonBoltzmann4D (matrixPlaq L) β) W_bg_Λ W_out V x_Λ =
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ := by
  unfold stepChartPot regStapledChartNegLogDensity
  exact effStapledChartNegLogDensity_wilson_eq L Nc Nf a β _ V _

/-! ## Section 3. The clean collar of a region -/

/-- THE COLLAR OF A REGION IS CLEAN: the background is within `2 r_plaq` of the unit on every
    plaquette of the collar of the region, and the coarse field is within `2 r_align` of every
    stapled path of the background on the active coarse links of the region (the two collar
    hypotheses of `concentricBlockAnnulus_boxProbExpect_fading_and_ratio`). -/
def CollarClean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ) : Prop :=
  (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤
        2 * r_plaq) ∧
    (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align)

/-- A clean collar stays clean at larger radii. -/
theorem collarClean_mono {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {W_bg : NonTreeIn4D Nc Nf hNf Λ → G} {W_out : NonTreeOut4D Nc Nf hNf Λ → G}
    {Vc : Link4D Nc → G} {r_plaq r_align r_plaq' r_align' : ℝ}
    (h : CollarClean L hNf Λ W_bg W_out Vc r_plaq r_align) (hp : r_plaq ≤ r_plaq')
    (ha : r_align ≤ r_align') : CollarClean L hNf Λ W_bg W_out Vc r_plaq' r_align' :=
  ⟨fun p hpc ↦ (h.1 p hpc).trans (by linarith),
    fun ℓ hℓ η hη σ ↦ (h.2 ℓ hℓ η hη σ).trans (by linarith)⟩

end

end Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
