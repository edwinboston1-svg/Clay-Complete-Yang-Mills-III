/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
import Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
/-!
# The weight of the first block level from the regional free energies at the outsides

Namespace
`Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`setKernelRatio`, `setKernelRatio_eq`, `stepSetIntegral_zero_wilson_eq`,
`setKernelRatio_bounds_of_kernel_bounds` and the passage
`neg_log_stepStapledWeight_secondDifference_ge_of_set_means` of root 2604;
`regNonTreeLinkSet`, `regOutProj`, `regTreeGaugePartition` and
`stepSetPartition_regNonTree_eq_treeGauge` of root 898; `regFreeSecondDiff` and
`regTreeGaugePartition_pos` of root 2253; `su2FibreStiffness` of root 2236;
`stepStapledWeight` of root 491; `weightCondFluctExpect` of root 845; `stapledBlockKer` of
root 469; Wilson's weight `wilsonBoltzmann4D`.

## What it proves

`Z V = stepStapledWeight G s a (wilsonBoltzmann4D s β) V` is the weight of the first block
level at the coarse field `V`: the Haar integral over the whole fine lattice of the stapled
kernel at `V` times Wilson's weight. `Λ` is a region of the coarse lattice and
`Z_Λ V W_out = regTreeGaugePartition G hNf Λ s a β V W_out` the partition integral of the
region in the tree gauge at the outside `W_out`.

1. `setKernelRatio_wilson_regNonTree_eq`: at Wilson's weight the quotient of the set of the
   non-tree links of the region, from `V` to `V'`, at a fine field `U`, is
   `Z_Λ V' / Z_Λ V` at the outside `regOutProj hNf Λ U` of `U`.
2. `setKernelRatio_wilson_regNonTree_mul_eq`: the product of the two quotients from `V0` to
   `Vp` and from `V0` to `Vm` is `exp (-regFreeSecondDiff)` at the outside of `U`: the
   exponential of minus the second difference of the free energy of the region.
3. `neg_log_firstBlockWeight_secondDifference_ge_of_regFreeSecondDiff`: THE WEIGHT OF THE FIRST
   BLOCK LEVEL FROM THE REGIONAL FREE ENERGIES. For a bounded measurable `χ` whose mean under
   one step at `V0` is at most `p`: if at every fine field either `χ = 0`, the quotient
   `Z_Λ Vp / Z_Λ V0` at its outside lies in `[α, exp w α]` and the second difference of the
   free energy of the region there is at least `2 sd`, or `χ ≥ 1`, the quotient lies in
   `[exp (-k) α, exp (w + k) α]` and the second difference is at least `-2 K`, then
   `-log Z Vp - log Z Vm + 2 log Z V0 ≥
   2 sd - w² / 4 - 2 p (exp (K + sd) cosh (K + sd + w / 2 + k) - 1)`.
4. `neg_log_firstBlockWeight_secondDifference_ge_of_good_outsides`: THE SAME WITH THE OTHER
   OUTSIDES TAKEN BY THE KERNEL. For a measurable `χ` with the values `0` and `1`, zero at one
   field at least, with the mean at most `p`, and coarse fields with
   `exp (-K₁) ker (·, V0) ≤ ker (·, Vp) ≤ exp K₁ ker (·, V0)` and
   `ker (·, Vp) ker (·, Vm) ≤ exp (2 K) ker (·, V0)²` at every fine field: if at the fields
   with `χ = 0` the quotient lies in `[α, exp w α]` and the second difference of the free
   energy of the region is at least `2 sd`, then with `K' = K + K₁² / 2`:
   `-log Z Vp - log Z Vm + 2 log Z V0 ≥
   2 sd - w² / 4 - 2 p (exp (K' + sd) cosh (K' + sd + w / 2 + 2 K₁) - 1)`.
5. `su2FibreStiffness_eq_regFreeSecondDiff`: for SU(2) the stiffness of the fibre integral at
   the dial `κ` of root 2236 is `regFreeSecondDiff` at the coupling `κ` and the sharpness
   `a_ker κ` over the coarse fields `Vc (-t)`, `Vc 0`, `Vc t`.

## The row

Root 2604 passes from the quotients of a set of fine links at the outsides to the logarithm
of the whole weight of a step, at every fine weight. Root 898 identifies the partition of the
set of the non-tree links of a region at Wilson's weight with the partition integral of the
region in the tree gauge. Roots 2392, 2417 and 2429 bound the second difference of the free
energy of a region from below at one outside by the joint midpoint inequality, and roots 2236
and 2240 give it for SU(2) along a curve of exact frames as the coupling times the classical
stiffness plus terms that hold no coupling. Statements 3 and 4 join them: the second
difference of minus the logarithm of the WHOLE weight of the first block level is at least
the least second difference of the regional free energy over the good outsides, less the
square of the range of the quotient over four and a term proportional to the weight of the
other outsides.

## The constants at the values the hypotheses force

For a right move of the coarse field by `t X` root 2392 gives
`K₁ = |a| ‖1‖ Σ ‖ρ (w ℓ) - 1‖`, of the order `a t Σ |X ℓ|`, and `K` of the order
`a t² Σ |X ℓ|²`; `sd` is of the order `κ t² Σ |X ℓ|²`. For small arguments the last term is
about `2 p (K' + sd + (K' + sd + w / 2 + 2 K₁)² / 2)`: it is a small share of `2 sd` once
`p` is small against one and `p K₁²` is small against `sd`, that is `p a² n` small against
`κ` for `n` moving links; the weight of the outsides with a pocket in a ball of the radius
`m` is at most `(2 (m + 1) + 9)^4 exp (-c_gain β / 4)` (root 1197). The range `w` is
`4 osc exp K₁` for an oscillation `osc` of the quotient over the good outsides
(`exists_range_of_oscillation` of root 2604); a pin over `J` selected annuli (root 1696)
gives `osc` of the order `K₁ (1/2)^J`, so `w² / 4` is small against `sd` once
`a² n 4^(-J)` is small against `κ`: `J` of the order `log κ`.

## The controls

`Vp = Vm = V0`: every quotient is one (`α = 1`, `w = 0`), every second difference is zero
(`sd = 0`, `K = 0`, `K₁ = 0`), and statements 3 and 4 read `0 ≤ 0`. `χ = 0` at every field
(`p = 0`): the bound is `2 sd - w² / 4`, the least second difference of the free energy of
the region over the outsides less the square of the range of the quotient over four.
Statement 2 at `Vp = Vm = V0`: both sides are one.

## The field it works towards

The chart modulus of the weight of the first block level with its whole weight (the
ingredient (iii-a) of root 845 at the level below the top; parts (d1), (d2) of the rung
theorem): `stepChartPot` (root 2591) of the second step at the fine weight `Z`. Statement 5
puts the stiffness of roots 2236 and 2240 in the place of `2 sd` at the outsides where a
curve of exact frames stands (root 2256); the form of J block steps from below by the curl
form (root 2608) bounds the classical stiffness. For the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`setKernelRatio_wilson_regNonTree_eq`; `setKernelRatio_wilson_regNonTree_mul_eq`;
`neg_log_firstBlockWeight_secondDifference_ge_of_regFreeSecondDiff`;
`neg_log_firstBlockWeight_secondDifference_ge_of_good_outsides`;
`su2FibreStiffness_eq_regFreeSecondDiff`.

## The domain of the statements

Statements 1 to 4: every compact second countable Hausdorff group with its Haar probability,
every continuous plaquette function invariant under conjugation, every sharpness and
coupling, every pair of lattices with `Nf = 2 Nc`, every region. Statement 5: SU(2).
-/

set_option autoImplicit false

namespace Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D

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

open Aperanton.PyramidFinestSliceIntegratedWeight4D (stepSetPartition)
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet regOutProj
  regTreeGaugePartition stepSetPartition_regNonTree_eq_treeGauge)
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
  (regFreeSecondDiff regTreeGaugePartition_pos)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
  (su2FibreFreeEnergy su2FibreStiffness)

/-! ## Section 1. The quotient of the set of the non-tree links of a region at Wilson's weight -/

/-- **THE QUOTIENT OF THE SET OF THE NON-TREE LINKS OF A REGION AT WILSON'S WEIGHT IS THE QUOTIENT
    OF THE PARTITION INTEGRALS OF THE REGION** in the tree gauge, at the outside of the fine
    field. -/
theorem setKernelRatio_wilson_regNonTree_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (V V' : Link4D Nc → G) (U : Link4D Nf → G) :
    setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
        (regNonTreeLinkSet hNf Λ) V V' U =
      regTreeGaugePartition G hNf Λ s a β V' (regOutProj hNf Λ U) /
        regTreeGaugePartition G hNf Λ s a β V (regOutProj hNf Λ U) := by
  rw [setKernelRatio_eq G hs a (wilsonBoltzmann4D s β) (regNonTreeLinkSet hNf Λ) V V' U,
    stepSetIntegral_zero_wilson_eq G s a β (regNonTreeLinkSet hNf Λ) V' U,
    stepSetIntegral_zero_wilson_eq G s a β (regNonTreeLinkSet hNf Λ) V U,
    stepSetPartition_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β V' U,
    stepSetPartition_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β V U]

/-- **THE PRODUCT OF THE TWO QUOTIENTS OF THE SET IS THE EXPONENTIAL OF MINUS THE SECOND DIFFERENCE
    OF THE FREE ENERGY OF THE REGION** at the outside of the fine field. -/
theorem setKernelRatio_wilson_regNonTree_mul_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vp Vm V0 : Link4D Nc → G) (U : Link4D Nf → G) :
    setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vp U *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vm U =
      Real.exp (-regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U)) := by
  have hp := regTreeGaugePartition_pos G hNf Λ hs a β Vp (regOutProj hNf Λ U)
  have hm := regTreeGaugePartition_pos G hNf Λ hs a β Vm (regOutProj hNf Λ U)
  have h0 := regTreeGaugePartition_pos G hNf Λ hs a β V0 (regOutProj hNf Λ U)
  rw [setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U,
    setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vm U]
  unfold regFreeSecondDiff
  obtain ⟨Zp, hZp⟩ : ∃ z : ℝ,
      z = regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ z : ℝ,
      z = regTreeGaugePartition G hNf Λ s a β Vm (regOutProj hNf Λ U) := ⟨_, rfl⟩
  obtain ⟨Z0, hZ0⟩ : ∃ z : ℝ,
      z = regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) := ⟨_, rfl⟩
  rw [← hZp] at hp ⊢
  rw [← hZm] at hm ⊢
  rw [← hZ0] at h0 ⊢
  have e : -(-Real.log Zp + -Real.log Zm - 2 * -Real.log Z0) =
      Real.log Zp + Real.log Zm - (Real.log Z0 + Real.log Z0) := by ring
  rw [e, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hp, Real.exp_log hm,
    Real.exp_log h0, div_mul_div_comm]

/-! ## Section 2. The weight of the first block level from the regional free energies -/

/-- **THE SECOND DIFFERENCE OF MINUS THE LOGARITHM OF THE WEIGHT OF THE FIRST BLOCK LEVEL FROM THE
    SECOND DIFFERENCES OF THE FREE ENERGIES OF A REGION AT THE OUTSIDES.** Wilson's weight at the
    coupling `β`, a region `Λ`, three coarse fields `Vp`, `Vm`, `V0`, and a bounded measurable
    `χ` whose mean under one step at `V0` is at most `p`. If at every fine field either
    `χ = 0`, the quotient of the partition integrals of the region at `Vp` and `V0` at the
    outside of the field lies in `[α, exp w α]` and the second difference of the free energy
    of the region there is at least `2 sd`, or `χ ≥ 1`, the quotient lies in
    `[exp (-k) α, exp (w + k) α]` and the second difference is at least `-2 K`, then the second
    difference of minus the logarithm of `stepStapledWeight G s a (wilsonBoltzmann4D s β)` is
    at least `2 sd - w² / 4 - 2 p (exp (K + sd) cosh (K + sd + w / 2 + k) - 1)`. -/
theorem neg_log_firstBlockWeight_secondDifference_ge_of_regFreeSecondDiff (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vp Vm V0 : Link4D Nc → G)
    {χ : (Link4D Nf → G) → ℝ} (hχm : Measurable χ) {Bχ : ℝ} (hχb : ∀ U, |χ U| ≤ Bχ)
    {α w k sd K p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hk : 0 ≤ k) (hsK : -sd ≤ K) (hp : 0 ≤ p)
    (hχp : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) χ V0 ≤ p)
    (hcase : ∀ U : Link4D Nf → G,
      (χ U = 0 ∧
        α ≤ regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) ∧
        regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) ≤ Real.exp w * α ∧
        2 * sd ≤ regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U)) ∨
      (1 ≤ χ U ∧
        Real.exp (-k) * α ≤ regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) ∧
        regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) ≤
            Real.exp (w + k) * α ∧
        -(2 * K) ≤ regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U))) :
    2 * sd - w ^ 2 / 4 -
        2 * p * (Real.exp (K + sd) * Real.cosh (K + sd + w / 2 + k) - 1) ≤
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vp) +
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vm) -
        2 * -Real.log
          (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) := by
  refine neg_log_stepStapledWeight_secondDifference_ge_of_set_means G hs a
    (continuous_wilsonBoltzmann4D G (N := Nf) hs β) (fun U ↦ wilsonBoltzmann4D_pos s β U)
    (regNonTreeLinkSet hNf Λ) Vp Vm V0 hχm hχb hα hw hk hsK hp hχp fun U ↦ ?_
  rw [setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj a β Vp Vm V0 U,
    setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U]
  rcases hcase U with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact Or.inl ⟨h0, h1, h2, Real.exp_le_exp.mpr (by linarith)⟩
  · exact Or.inr ⟨h0, h1, h2, Real.exp_le_exp.mpr (by linarith)⟩

/-- **THE SAME WITH THE OUTSIDES THAT ARE NOT GOOD TAKEN BY THE BOUNDS OF THE KERNEL.** Wilson's
    weight, a region, three coarse fields with, at every fine field,
    `exp (-K₁) ker (·, V0) ≤ ker (·, Vp) ≤ exp K₁ ker (·, V0)` and
    `ker (·, Vp) ker (·, Vm) ≤ exp (2 K) ker (·, V0)²`; a measurable `χ` with the values `0`
    and `1`, zero at one field at least, whose mean under one step at `V0` is at most `p`. If
    at every field where `χ = 0` the quotient of the partition integrals of the region lies in
    `[α, exp w α]` and the second difference of the free energy of the region is at least
    `2 sd`, then the second difference of minus the logarithm of the weight of the first block
    level is at least
    `2 sd - w² / 4 - 2 p (exp (K + K₁² / 2 + sd) cosh (K + K₁² / 2 + sd + w / 2 + 2 K₁) - 1)`. -/
theorem neg_log_firstBlockWeight_secondDifference_ge_of_good_outsides (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vp Vm V0 : Link4D Nc → G)
    {χ : (Link4D Nf → G) → ℝ} (hχm : Measurable χ) (hχ01 : ∀ U, χ U = 0 ∨ χ U = 1)
    (hex : ∃ U, χ U = 0)
    {α w sd K K₁ p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hK₁ : 0 ≤ K₁) (hsK : -sd ≤ K)
    (hp : 0 ≤ p)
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
        2 * p * (Real.exp (K + K₁ ^ 2 / 2 + sd) *
          Real.cosh (K + K₁ ^ 2 / 2 + sd + w / 2 + 2 * K₁) - 1) ≤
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
  have hsK' : -sd ≤ K + K₁ ^ 2 / 2 := by
    have h := sq_nonneg K₁
    linarith
  have hk : 0 ≤ 2 * K₁ := by linarith
  refine neg_log_stepStapledWeight_secondDifference_ge_of_set_means G hs a hW hWpos
    (regNonTreeLinkSet hNf Λ) Vp Vm V0 hχm hχb hα hw hk hsK' hp hχp fun U ↦ ?_
  rcases hχ01 U with h | h
  · obtain ⟨g1', g2', g3'⟩ := hgood U h
    refine Or.inl ⟨h, ?_, ?_, ?_⟩
    · rw [setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U]
      exact g1'
    · rw [setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U]
      exact g2'
    · rw [setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj a β Vp Vm V0 U]
      exact Real.exp_le_exp.mpr (by linarith)
  · obtain ⟨b1, b2, b3⟩ := hb U
    refine Or.inr ⟨h.symm.le, ?_, ?_, ?_⟩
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
    · have hc := Real.cosh_le_exp_half_sq K₁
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

/-! ## Section 3. SU(2): the stiffness of the fibre integral is the second difference of the
free energy of the region -/

/-- The stiffness of the fibre integral of SU(2) at the dial `κ` (root 2236) is the second
    difference of the free energy of the region at the coupling `κ` and the sharpness
    `a_ker κ`, over the coarse fields `Vc (-t)`, `Vc 0`, `Vc t`. -/
theorem su2FibreStiffness_eq_regFreeSecondDiff {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker κ t : ℝ) (Vc : ℝ → Link4D Nc → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) :
    su2FibreStiffness hNf Λ a_ker κ t Vc W_out =
      regFreeSecondDiff SU2Group hNf Λ su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (a_ker * κ) κ (Vc (-t)) (Vc 0) (Vc t) W_out := rfl

end

end Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D
