/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
/-!
# The joint potential of a chain of block steps, and every level of a ladder as one free energy

Namespace `Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`paramFree`, `unitOn`, `bddMeas_param` (root 2694): the free energy of a potential with a parameter
and the matrices of a configuration with a set of links at the unit; `jointPotential`, `stepFree`,
`stepStapledWeight_eq_exp_neg_stepFree`, `stepFree_treeLinks`, `matrixHom` (root 2741): the joint
potential of one block step, its free energy, and the gauge of the trees; `towerLevelWeight` and
`towerLevelWeight_step` (the module MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D):
the weights of the levels of a ladder; `rightDers`, `hasDerivAt_rightMove` (root 2684).

## What it proves

1. `paramFree_comp`: A FREE ENERGY OF A FREE ENERGY IS ONE FREE ENERGY: for continuous `A` and `B`,
   the free energy over the links `J₁` of `A` plus the free energy over the links `J₂` of `B` is
   the free energy over the links `J₁ ⊕ J₂` of `A + B`, with any subsets of links at the unit.
2. `ChainIdx N k m`: the links of the `m` levels below the level `k`; `chainPotential`: the sum of
   the kernels between consecutive levels plus the potential of the finest level at the finest
   field; `contDiff_chainPotential`. `chainFree_eq_paramFree`: THE FREE ENERGY OF `m` BLOCK STEPS,
   TAKEN ONE AFTER THE OTHER, IS THE FREE ENERGY OF THE JOINT POTENTIAL, at every coarse matrix
   field, with any links at the unit at every level.
3. `level_eq_chain`: EVERY LEVEL OF A LADDER: if the weight of every level `j ≤ r` is
   `exp (-F j)` at the fields of the group, then `F k` is the free energy of the joint potential
   of the chain of the `m` levels below it with `F (k + m)` at the finest field, THE LINKS OF THE
   TREES OF THE BLOCKS AT THE UNIT AT EVERY LEVEL.
4. `rightDers_congr_group`: two smooth functions of matrix fields that agree at the fields of the
   group have the same iterated derivatives along directions of its Lie algebra there: so the
   derivatives of `F k` at a field of the group are those of the free energy of the chain.

## The row

Root 2741 holds one step: the weight of a level as the exponential of minus a smooth free energy
over the links of the next one. Root 2759 reads the derivatives of a free energy at a nearly
critical point of its potential, over any finite set of links. This module puts `m` levels into one
such free energy, so root 2759 and the critical points of a model of the second derivative are
read on all the `m` levels at once.

## The constants at the values the hypotheses force

The statements are identities: they carry no constant.

## The controls

`m = 0`: the chain has no link, its potential is `F k` itself and both sides are `F k`. `m = 1`: the
joint potential is `jointPotential` of root 2741 and the statement is `stepFree_treeLinks`. With a
potential that is a constant `c` and the sharpnesses zero the free energy of every chain is `c`.

## The field it works towards

The step of the class of a level taken over `m` levels at once (the plan page of the wall,
sections 24.76, 24.80 and 24.81), for the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727), for the first
clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`unitOn_disjSum`; `paramFree_comp`; `ChainIdx`; `chainIdxFintype`; `chainIdxDecidableEq`;
`lastField`; `chainFrozen`; `chainKernel`; `chainPotential`; `chainFree`; `contDiff_lastField`;
`contDiff_chainInit`; `contDiff_chainKernel`; `contDiff_chainPotential`; `jointPotential_eq_add`;
`chainFree_eq_paramFree`; `stepFree_congr`; `chainFree_congr`; `level_eq_chain`;
`rightDers_congr_group`.

## The domain of the statements

Section 1: every compact group with a second countable topology, every normed ring of matrices,
every topological space of parameters. Section 2: every sequence of lattices, every sequence of
sharpnesses, every smooth potential. Section 3: every compact connected simple Lie group with its
carrier, the lattices `scaleBox4D j Nc`, every depth `r`, every `k + m ≤ r`.
-/

set_option autoImplicit false

namespace Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D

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
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

noncomputable section


open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDers_cons contDiff_rightDers hasDerivAt_rightMove)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (potInt_pos)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (paramFree bddMeas_param unitOn continuous_unitOn)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom phi_conj jointPotential contDiff_jointPotential stepFree contDiff_stepFree
    stepStapledWeight_eq_exp_neg_stepFree stepFree_treeLinks matrixHom unitaryHom_matrixHom)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)

/-! ## Section 1. A free energy of a free energy -/

section Compose

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {E : Type*} [TopologicalSpace E] {M : Type*} [NormedRing M]
  {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype J₁] [Fintype J₂] in
/-- The matrices of a configuration on two sets of links, with a frozen subset of each. -/
theorem unitOn_disjSum (S₁ : Finset J₁) (S₂ : Finset J₂) (ρ : G →* M) (U : J₁ ⊕ J₂ → G) :
    (fun i ↦ unitOn (S₁.disjSum S₂) ρ U (Sum.inl i)) = unitOn S₁ ρ (fun i ↦ U (Sum.inl i)) ∧
      (fun j ↦ unitOn (S₁.disjSum S₂) ρ U (Sum.inr j)) =
        unitOn S₂ ρ fun j ↦ U (Sum.inr j) := by
  constructor
  · funext i
    unfold unitOn
    simp only [Finset.inl_mem_disjSum]
  · funext j
    unfold unitOn
    simp only [Finset.inr_mem_disjSum]

omit [T2Space G] in
/-- **A FREE ENERGY OF A FREE ENERGY IS ONE FREE ENERGY**: the integral over the first set of links
    of the exponential of `-A` times the integral over the second set of the exponential of `-B` is
    the integral over both sets of the exponential of `-(A + B)`. -/
theorem paramFree_comp {ρ : G →* M} (hρ : Continuous ρ) (S₁ : Finset J₁) (S₂ : Finset J₂)
    {A : E × (J₁ → M) → ℝ} (hA : Continuous A) {B : (E × (J₁ → M)) × (J₂ → M) → ℝ}
    (hB : Continuous B) (v : E) :
    paramFree (Measure.pi fun _ : J₁ ↦ probHaar G) (unitOn S₁ ρ)
        (fun z ↦ A z + paramFree (Measure.pi fun _ : J₂ ↦ probHaar G) (unitOn S₂ ρ) B z) v =
      paramFree (Measure.pi fun _ : J₁ ⊕ J₂ ↦ probHaar G) (unitOn (S₁.disjSum S₂) ρ)
        (fun z ↦ A (z.1, fun i ↦ z.2 (Sum.inl i)) +
          B ((z.1, fun i ↦ z.2 (Sum.inl i)), fun j ↦ z.2 (Sum.inr j))) v := by
  have hι₁ := continuous_unitOn S₁ hρ
  have hι₂ := continuous_unitOn S₂ hρ
  obtain ⟨f, hfd⟩ : ∃ f : (J₁ → G) × (J₂ → G) → ℝ, f = fun p ↦
      Real.exp (-(A (v, unitOn S₁ ρ p.1) + B ((v, unitOn S₁ ρ p.1), unitOn S₂ ρ p.2))) :=
    ⟨_, rfl⟩
  have hf : Continuous f := by
    rw [hfd]
    have h1 : Continuous fun p : (J₁ → G) × (J₂ → G) ↦ (v, unitOn S₁ ρ p.1) :=
      continuous_const.prodMk (hι₁.comp continuous_fst)
    exact Real.continuous_exp.comp ((hA.comp h1).add
      (hB.comp (h1.prodMk (hι₂.comp continuous_snd)))).neg
  have hint : Integrable f ((Measure.pi fun _ : J₁ ↦ probHaar G).prod
      (Measure.pi fun _ : J₂ ↦ probHaar G)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 := (measurePreserving_sumPiEquivProdPi
    (fun _ : J₁ ⊕ J₂ ↦ probHaar G)).integral_comp' (g := f)
  rw [integral_prod f hint] at h1
  have h2 : ∀ U : J₁ → G, ∫ W : J₂ → G, f (U, W) ∂(Measure.pi fun _ : J₂ ↦ probHaar G) =
      Real.exp (-(A (v, unitOn S₁ ρ U) + paramFree (Measure.pi fun _ : J₂ ↦ probHaar G)
        (unitOn S₂ ρ) B (v, unitOn S₁ ρ U))) := fun U ↦ by
    have hpos := potInt_pos (Measure.pi fun _ : J₂ ↦ probHaar G)
      (bddMeas_param hι₂ hB (v, unitOn S₁ ρ U))
    have e1 : ∀ W : J₂ → G, f (U, W) = Real.exp (-A (v, unitOn S₁ ρ U)) *
        Real.exp (-B ((v, unitOn S₁ ρ U), unitOn S₂ ρ W)) := fun W ↦ by
      have h0 : f (U, W) = Real.exp (-(A (v, unitOn S₁ ρ U) +
          B ((v, unitOn S₁ ρ U), unitOn S₂ ρ W))) := congrFun hfd (U, W)
      rw [h0, neg_add, Real.exp_add]
    have e2 : paramFree (Measure.pi fun _ : J₂ ↦ probHaar G) (unitOn S₂ ρ) B
        (v, unitOn S₁ ρ U) = -Real.log (∫ W : J₂ → G,
          Real.exp (-B ((v, unitOn S₁ ρ U), unitOn S₂ ρ W))
            ∂(Measure.pi fun _ : J₂ ↦ probHaar G)) := rfl
    simp only [e1]
    rw [integral_const_mul, e2, neg_add, neg_neg, Real.exp_add, Real.exp_log hpos]
  simp only [h2] at h1
  change -Real.log (∫ U : J₁ → G, Real.exp (-(A (v, unitOn S₁ ρ U) +
    paramFree (Measure.pi fun _ : J₂ ↦ probHaar G) (unitOn S₂ ρ) B (v, unitOn S₁ ρ U)))
      ∂(Measure.pi fun _ : J₁ ↦ probHaar G)) = -Real.log (∫ U : J₁ ⊕ J₂ → G, _ ∂_)
  rw [← h1]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  obtain ⟨e1, e2⟩ := unitOn_disjSum S₁ S₂ ρ U
  change f ((fun i ↦ U (Sum.inl i)), fun j ↦ U (Sum.inr j)) =
    Real.exp (-(A (v, fun i ↦ unitOn (S₁.disjSum S₂) ρ U (Sum.inl i)) +
      B ((v, fun i ↦ unitOn (S₁.disjSum S₂) ρ U (Sum.inl i)),
        fun j ↦ unitOn (S₁.disjSum S₂) ρ U (Sum.inr j))))
  rw [e1, e2, hfd]

end Compose

/-! ## Section 2. A chain of block steps -/

section Chain

variable (N : ℕ → Fin 4 → ℕ)

/-- **The free links of a chain of `m` block steps below the lattice of the level `k`**: the links
    of the levels `k + 1, …, k + m`, the finest level last. -/
def ChainIdx (k : ℕ) : ℕ → Type
  | 0 => Empty
  | m + 1 => ChainIdx k m ⊕ Link4D (N (k + m + 1))

variable [∀ k μ, NeZero (N k μ)]

instance chainIdxFintype (k : ℕ) : (m : ℕ) → Fintype (ChainIdx N k m)
  | 0 => inferInstanceAs (Fintype Empty)
  | m + 1 =>
    letI := chainIdxFintype k m
    inferInstanceAs (Fintype (ChainIdx N k m ⊕ Link4D (N (k + m + 1))))

omit [∀ k μ, NeZero (N k μ)] in
instance chainIdxDecidableEq (k : ℕ) : (m : ℕ) → DecidableEq (ChainIdx N k m)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | m + 1 =>
    letI := chainIdxDecidableEq k m
    inferInstanceAs (DecidableEq (ChainIdx N k m ⊕ Link4D (N (k + m + 1))))

variable {M : Type} [NormedRing M]

/-- The field of the finest level of a chain. -/
def lastField (k : ℕ) : (m : ℕ) → (Link4D (N k) → M) × (ChainIdx N k m → M) →
    Link4D (N (k + m)) → M
  | 0 => fun z ↦ z.1
  | _ + 1 => fun z e ↦ z.2 (Sum.inr e)

/-- The links held at the unit at every level of a chain. -/
def chainFrozen (S : (j : ℕ) → Finset (Link4D (N j))) (k : ℕ) : (m : ℕ) → Finset (ChainIdx N k m)
  | 0 => ∅
  | m + 1 => (chainFrozen S k m).disjSum (S (k + m + 1))

variable [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **The sum of the kernels of a chain**, a function of the coarse field and of the fields of all
    the levels between. -/
def chainKernel (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (k : ℕ) :
    (m : ℕ) → (Link4D (N k) → M) × (ChainIdx N k m → M) → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 => fun z ↦ chainKernel a φ ρ k m (z.1, fun i ↦ z.2 (Sum.inl i)) +
      jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1)) (a (k + m)) φ ρ (fun _ ↦ 0)
        (lastField N k m (z.1, fun i ↦ z.2 (Sum.inl i)), fun e ↦ z.2 (Sum.inr e))

/-- **THE JOINT POTENTIAL OF A CHAIN**: the potential of the finest level at the finest field, plus
    the kernels between. -/
def chainPotential (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (k m : ℕ)
    (F : (Link4D (N (k + m)) → M) → ℝ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) : ℝ :=
  chainKernel N a φ ρ k m z + F (lastField N k m z)

/-- The free energy after `m` block steps, one step after the other from the finest level up. -/
def chainFree (S : (j : ℕ) → Finset (Link4D (N j))) (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (k : ℕ) : (m : ℕ) → ((Link4D (N (k + m)) → M) → ℝ) → (Link4D (N k) → M) → ℝ
  | 0 => fun F ↦ F
  | m + 1 => fun F ↦ chainFree S a φ ρ k m
      (stepFree (Nc := N (k + m)) (Nf := N (k + m + 1)) (S (k + m + 1)) (a (k + m)) φ ρ F)

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
theorem contDiff_lastField (k m : ℕ) : ContDiff ℝ ∞ (lastField (M := M) N k m) := by
  cases m with
  | zero => exact contDiff_fst
  | succ m =>
    have h : ∀ e : Link4D (N (k + m + 1)), ContDiff ℝ ∞
        fun z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M) ↦ z.2 (Sum.inr e) := fun e ↦
      contDiff_pi.mp (contDiff_snd (E := Link4D (N k) → M) (F := ChainIdx N k (m + 1) → M))
        (Sum.inr e)
    exact contDiff_pi.mpr h

omit [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
/-- The coarse field with the fields of all the levels but the finest. -/
theorem contDiff_chainInit (k m : ℕ) :
    ContDiff ℝ ∞ fun z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M) ↦
      ((z.1, fun i ↦ z.2 (Sum.inl i)) : (Link4D (N k) → M) × (ChainIdx N k m → M)) := by
  have h : ∀ i : ChainIdx N k m, ContDiff ℝ ∞
      fun z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M) ↦ z.2 (Sum.inl i) := fun i ↦
    contDiff_pi.mp (contDiff_snd (E := Link4D (N k) → M) (F := ChainIdx N k (m + 1) → M))
      (Sum.inl i)
  exact contDiff_fst.prodMk (contDiff_pi.mpr h)

omit [T2Space G] [SecondCountableTopology G] in
theorem contDiff_chainKernel (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ)
    (k m : ℕ) : ContDiff ℝ ∞ (chainKernel N a φ ρ k m) := by
  induction m with
  | zero => exact contDiff_const
  | succ m ih =>
    have h1 := contDiff_chainInit (M := M) N k m
    have h2 : ContDiff ℝ ∞ fun z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M) ↦
        fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e) := contDiff_lastField N k (m + 1)
    have h3 := contDiff_jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1)) hρ (a (k + m)) φ
      (F := fun _ ↦ 0) contDiff_const
    exact (ih.comp h1).add (h3.comp (((contDiff_lastField N k m).comp h1).prodMk h2))

omit [T2Space G] [SecondCountableTopology G] in
theorem contDiff_chainPotential (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ)
    (k m : ℕ) {F : (Link4D (N (k + m)) → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (chainPotential N a φ ρ k m F) :=
  (contDiff_chainKernel N a φ hρ k m).add (hF.comp (contDiff_lastField N k m))

omit [∀ k μ, NeZero (N k μ)] [T2Space G] [SecondCountableTopology G] [StarModule ℝ M]
  [NormedStarGroup M] [FiniteDimensional ℝ M] in
/-- The fine potential enters the joint potential of a step as a summand. -/
theorem jointPotential_eq_add {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) :
    jointPotential a φ ρ F z = jointPotential a φ ρ (fun _ ↦ 0) z + F z.2 := by
  unfold jointPotential
  ring

omit [T2Space G] in
/-- **THE FREE ENERGY OF A CHAIN OF BLOCK STEPS IS THE FREE ENERGY OF ITS JOINT POTENTIAL**, at
    every coarse matrix field, with any links held at the unit at every level. -/
theorem chainFree_eq_paramFree (S : (j : ℕ) → Finset (Link4D (N j))) (a : ℕ → ℝ)
    (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ) (k m : ℕ) :
    ∀ {F : (Link4D (N (k + m)) → M) → ℝ}, ContDiff ℝ ∞ F → ∀ V : Link4D (N k) → M,
      chainFree N S a φ ρ k m F V =
        paramFree (Measure.pi fun _ : ChainIdx N k m ↦ probHaar G)
          (unitOn (chainFrozen N S k m) ρ) (chainPotential N a φ ρ k m F) V := by
  induction m with
  | zero =>
    intro F _ V
    change F V = -Real.log (∫ _ : ChainIdx N k 0 → G, Real.exp (-(0 + F V))
      ∂(Measure.pi fun _ : ChainIdx N k 0 ↦ probHaar G))
    rw [integral_const, probReal_univ, one_smul, Real.log_exp, zero_add, neg_neg]
  | succ m ih =>
    intro F hF V
    have h1 := ih (contDiff_stepFree (Nc := N (k + m)) (Nf := N (k + m + 1)) (S (k + m + 1)) hρ
      (a (k + m)) φ hF) V
    have hB : Continuous fun q : ((Link4D (N k) → M) × (ChainIdx N k m → M)) ×
        (Link4D (N (k + m + 1)) → M) ↦ jointPotential (Nc := N (k + m)) (Nf := N (k + m + 1))
          (a (k + m)) φ ρ F (lastField N k m q.1, q.2) :=
      (contDiff_jointPotential hρ (a (k + m)) φ hF).continuous.comp
        (((contDiff_lastField N k m).continuous.comp continuous_fst).prodMk continuous_snd)
    have h2 := paramFree_comp hρ (chainFrozen N S k m) (S (k + m + 1))
      (contDiff_chainKernel N a φ hρ k m).continuous hB V
    refine (h1.trans (Eq.trans ?_ h2)).trans ?_
    · rfl
    · refine congrArg (fun P ↦ paramFree
        (Measure.pi fun _ : ChainIdx N k m ⊕ Link4D (N (k + m + 1)) ↦ probHaar G)
        (unitOn ((chainFrozen N S k m).disjSum (S (k + m + 1))) ρ) P V) (funext fun z ↦ ?_)
      rw [jointPotential_eq_add]
      exact (add_assoc _ _ _).symm

end Chain

/-! ## Section 3. The levels of a ladder -/

section Ladder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

/-- The free energy of a step reads the fine potential at the fields of the group alone. -/
theorem stepFree_congr {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (S : Finset (Link4D Nf)) (a : ℝ)
    (φ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →L[ℝ] ℝ)
    {F F' : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (h : ∀ U : Link4D Nf → carrierRange L, F (carrierMatField L U) = F' (carrierMatField L U))
    (V : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    stepFree S a φ (matrixHom L) F V = stepFree S a φ (matrixHom L) F' V := by
  have hu : ∀ U : Link4D Nf → carrierRange L, unitOn S (matrixHom L) U =
      carrierMatField L fun e ↦ if e ∈ S then 1 else U e := fun U ↦ by
    funext e
    unfold unitOn carrierMatField
    by_cases he : e ∈ S
    · simp only [he, ↓reduceIte]
      rfl
    · simp only [he, ↓reduceIte]
      rfl
  change -Real.log (∫ U : Link4D Nf → carrierRange L, Real.exp (-jointPotential a φ (matrixHom L) F
      (V, unitOn S (matrixHom L) U)) ∂_) =
    -Real.log (∫ U : Link4D Nf → carrierRange L, Real.exp (-jointPotential a φ (matrixHom L) F'
      (V, unitOn S (matrixHom L) U)) ∂_)
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  have k : ∀ F, jointPotential a φ (matrixHom L) F (V, unitOn S (matrixHom L) U) =
      jointPotential a φ (matrixHom L) (fun _ ↦ 0) (V, unitOn S (matrixHom L) U) +
        F (unitOn S (matrixHom L) U) := fun F ↦ jointPotential_eq_add a φ (matrixHom L) F _
  have hh : F (unitOn S (matrixHom L) U) = F' (unitOn S (matrixHom L) U) :=
    (congrArg F (hu U)).trans ((h _).trans (congrArg F' (hu U)).symm)
  exact congrArg (fun x ↦ Real.exp (-x)) ((k F).trans ((congrArg (fun x ↦ jointPotential a φ
    (matrixHom L) (fun _ ↦ 0) (V, unitOn S (matrixHom L) U) + x) hh).trans (k F').symm))

/-- The free energy of a chain reads the finest potential at the fields of the group alone. -/
theorem chainFree_congr (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]
    (S : (j : ℕ) → Finset (Link4D (N j))) (a : ℕ → ℝ)
    (φ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →L[ℝ] ℝ) (k m : ℕ) :
    ∀ {F F' : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ},
      (∀ U : Link4D (N (k + m)) → carrierRange L,
        F (carrierMatField L U) = F' (carrierMatField L U)) →
      ∀ V : Link4D (N k) → carrierRange L,
        chainFree N S a φ (matrixHom L) k m F (carrierMatField L V) =
          chainFree N S a φ (matrixHom L) k m F' (carrierMatField L V) := by
  induction m with
  | zero => exact fun h V ↦ h V
  | succ m ih =>
    intro F F' h V
    exact ih (fun U ↦ stepFree_congr L (S (k + m + 1)) (a (k + m)) φ h (carrierMatField L U)) V

/-- **EVERY LEVEL OF A LADDER AS ONE FREE ENERGY OVER THE `m` LEVELS BELOW IT.** Let the weight
    of the level `j` be the exponential of minus the smooth function `F j` of the matrix field, at
    every level up to `r`. Then at every field of the group the function of the level `k` is the
    free energy of the joint potential of the chain of the `m` levels below it, with the function of
    the level `k + m` at the finest field and the links of the trees of the blocks at the unit at
    every level. -/
theorem level_eq_chain (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (j : ℕ) → (Link4D (scaleBox4D j Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hF : ∀ j ≤ r, ContDiff ℝ ∞ (F j))
    (hW : ∀ j ≤ r, ∀ V, towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r j V =
      Real.exp (-F j (carrierMatField L V))) (k m : ℕ) (hkm : k + m ≤ r)
    (V : Link4D (scaleBox4D k Nc) → carrierRange L) :
    F k (carrierMatField L V) =
      paramFree (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦
          probHaar (carrierRange L))
        (unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc)
          (fun j ↦ match j with
            | 0 => ∅
            | j + 1 => treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)) k m)
          (matrixHom L))
        (chainPotential (fun j ↦ scaleBox4D j Nc) aSeq (reTraceCLM L.repDim) (matrixHom L) k m
          (F (k + m))) (carrierMatField L V) := by
  have hφ : ∀ x y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      reTraceCLM L.repDim (x * y) = reTraceCLM L.repDim (y * x) := fun x y ↦ by
    rw [reTraceCLM_apply, reTraceCLM_apply, Matrix.trace_mul_comm]
  have hcont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hconj := phi_conj hφ (matrixHom L)
  rw [← chainFree_eq_paramFree (fun j ↦ scaleBox4D j Nc) _ aSeq (reTraceCLM L.repDim)
    (unitaryHom_matrixHom L).cont k m (hF (k + m) hkm)]
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : k + m < r := hkm
    rw [ih hlt.le]
    refine chainFree_congr L (fun j ↦ scaleBox4D j Nc) _ aSeq (reTraceCLM L.repDim) k m
      (fun U ↦ ?_) V
    have hWi := (towerLevelWeight_props (carrierRange L) hcont hconj aSeq β₀ Nc r
      (k + m + 1)).2.2
    have h1 := stepFree_treeLinks (Nc := scaleBox4D (k + m) Nc) (Nf := scaleBox4D (k + m + 1) Nc)
      (fun _ ↦ rfl) (unitaryHom_matrixHom L) (aSeq (k + m)) hφ (hF (k + m + 1) hkm)
      (hW (k + m + 1) hkm) hWi U
    have h2 := stepStapledWeight_eq_exp_neg_stepFree (Nc := scaleBox4D (k + m) Nc)
      (unitaryHom_matrixHom L) (aSeq (k + m)) (reTraceCLM L.repDim) (hF (k + m + 1) hkm)
      (hW (k + m + 1) hkm) U
    have h3 := hW (k + m) hlt.le U
    rw [towerLevelWeight_step _ _ _ _ _ hlt] at h3
    have h4 := neg_injective (Real.exp_injective (h3.symm.trans h2))
    exact h4.trans h1.symm

/-- **The derivatives at a field of the group along directions of its Lie algebra read a function at
    the fields of the group alone.** -/
theorem rightDers_congr_group {J : Type*} [Fintype J]
    {F F' : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ContDiff ℝ ∞ F')
    (h : ∀ U : J → carrierRange L, F (fun j ↦ (U j).1.1) = F' fun j ↦ (U j).1.1)
    (l : List (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (hl : ∀ X ∈ l, ∀ j, X j ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    ∀ U : J → carrierRange L, rightDers l F (fun j ↦ (U j).1.1) =
      rightDers l F' fun j ↦ (U j).1.1 := by
  induction l with
  | nil => exact h
  | cons X l ih =>
    intro U
    have ih' := ih fun Y hY ↦ hl Y (List.mem_cons_of_mem X hY)
    have hX := hl X List.mem_cons_self
    have h1 := hasDerivAt_rightMove (contDiff_rightDers hF l) (fun j ↦ (U j).1.1) X 0
    have h2 := hasDerivAt_rightMove (contDiff_rightDers hF' l) (fun j ↦ (U j).1.1) X 0
    have hg : ∀ (t : ℝ) (j : J), ∃ g : carrierRange L, g.1.1 = NormedSpace.exp (t • X j) :=
      fun t j ↦ ⟨⟨expUnitary (t • X j) (Submodule.smul_mem _ t (hX j)).1,
        lieTangent_exp_one_mem (Submodule.smul_mem _ t (hX j))⟩, rfl⟩
    choose g hg using hg
    have hm : ∀ t : ℝ, (fun j ↦ (U j).1.1) * NormedSpace.exp (t • X) =
        fun j ↦ (U j * g t j).1.1 := fun t ↦ by
      let _ : NormedAlgebra ℚ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
        NormedAlgebra.restrictScalars ℚ ℝ _
      funext j
      have h3 : NormedSpace.exp (t • X) j = NormedSpace.exp ((t • X) j) :=
        Pi.coe_exp (t • X) j
      change (U j).1.1 * NormedSpace.exp (t • X) j = (U j).1.1 * (g t j).1.1
      rw [h3, hg t j]
      rfl
    have h4 : (fun t : ℝ ↦ rightDers l F ((fun j ↦ (U j).1.1) * NormedSpace.exp (t • X))) =
        fun t : ℝ ↦ rightDers l F' ((fun j ↦ (U j).1.1) * NormedSpace.exp (t • X)) :=
      funext fun t ↦ by rw [hm t, ih' fun j ↦ U j * g t j]
    have h5 := h2.unique (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (congrFun h4 t).symm))
    rw [zero_smul, NormedSpace.exp_zero, mul_one] at h5
    exact h5.symm

end Ladder

end

end Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
