/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
import Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D

/-!
# A ladder of block averages has the laws of a ladder, and its symmetries with any symmetric costs

Namespace
`Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D`.

## What it binds

`StepKernel`, `facStepWeight`, `LadderSteps`, `plainSteps`, `LadderLaws`, `ladWeight` (root 2840):
the kernel of a step, the weight of a step with a cost, the steps of a ladder, its laws and the
weights of its levels; `stapledMean`, `linkLog`, `stepPot` (root 2792), `flipMean`, `symMean`,
`mixMean`, `LinkMove`, `CarriesMove`, `climbPot`, `mixPot`, `signedMove` (root 2799): the averages
of matrix fields, the logarithm of the density of a coarse link, the potential after a step, the
moves of the links and the potentials of the levels; `wilsonBoltzmann4D`; `carrierRange su2Lie`,
the group SU(2).

## What it proves

1. THE KERNEL OF ANY BLOCK AVERAGE (`avgFactor`): one factor for each coarse link, the density of
   its value against the average at the link. `AverageLaws`: the average is continuous at the fields
   of the group, it turns with the gauge changes read at the corners of the blocks, and it reads a
   set of blocks of its coarse link. AN AVERAGE WITH THE LAWS GIVES THE KERNEL OF A STEP
   (`AverageLaws.stepKernel`), its kernel keeps its value when both fields are turned by moves that
   the average carries (`kerOf_avgFactor_turn`), and THE WEIGHT OF ITS STEP IS THE EXPONENTIAL OF
   MINUS THE POTENTIAL AFTER THE STEP (`AverageLaws.kerStepWeight_eq_exp`).
2. THE LADDER OF BLOCK AVERAGES has the laws of a ladder, with the costs one
   (`ladderLaws_average`) and with any continuous positive gauge invariant costs
   (`ladderLaws_average_cost`); with the costs one THE WEIGHT OF EVERY LEVEL IS THE EXPONENTIAL OF
   MINUS THE POTENTIAL OF THE LEVEL (`ladWeight_average`). MOVES THAT THE AVERAGES CARRY AND THE
   COSTS DO NOT SEE LEAVE THE WEIGHT OF EVERY LEVEL ALONE (`ladWeight_invariant`).
3. THE AVERAGES OF ROOT 2799 HAVE THE LAWS: a reflected average reads the blocks at the distance at
   most one from the site of the coarse link (`flipMean_congr`, `nearReads`), so the stapled
   average, the mean over the sixteen reflections and every average between them have the laws
   (`averageLaws_stapledMean`, `averageLaws_symMean`, `averageLaws_mixMean`), and their ladders are
   ladders in the sense of root 2840 (`ladderLaws_mix`, `ladderLaws_mix_cost`) with the weights
   `exp (- mixPot)` (`ladWeight_mix`), unchanged by the shifts (`ladWeight_mix_shift`).
4. THE 384 SIGNED PERMUTATIONS OF THE AXES leave every level of the ladder of the means over the
   reflections alone over a box with equal sides (`ladWeight_sym_signed`), and so they do WITH ANY
   COSTS THAT THEY LEAVE ALONE (`ladWeight_sym_cost_signed`).
5. FOR SU(2) at its real trace: `su2_ladderLaws_mix`, `su2_ladWeight_mix`,
   `su2_ladWeight_sym_signed`.

## The proof

The density of a coarse link against an average is the exponential of a pairing less the logarithm
of its integral, a link action; the pairing keeps its value when the average and the value are
turned together. The weight of a step is an integral over the fine field, whose logarithm is minus
the potential after the step by definition. A move of the links keeps the Haar measure, so a move
that the average carries is a change of the variable of the integral, in the weight and in the mass
of the cost. For the reads: a reflection takes the block of a fine link to the reflected block or to
one less in every coordinate, and the two ends of a reflected coarse link are its site or the next
one.

## The row

Root 2799 has the potentials of the ladder of the means over the reflections and their symmetries.
Here their exponentials are the weights of a ladder in the sense of root 2840, so the means, the
blocks, the covariances and the mixing of the steps of that root are those of this ladder, and a
cost of the rough plaquettes at every step keeps all its symmetries.

## The controls

At the share one the averages are the stapled ones; with the costs one the weights are the
exponentials of the potentials of root 2799. The forged claim states that a reflected average reads
the block of its coarse link alone; the stapled average, its case without a reflection, reads two
blocks.

## The field it works towards

The class of a level and its moments along the ladder of the means over the reflections, with a cost
of the rough plaquettes at every step, for the statement on annulus orders
`CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp` (roots 2460, 2489, 2565), the second
premise of the end theorem of SU(2) (root 2769), which names no rule of averaging.

## The names it supplies

`avgFactor`; `AverageLaws`; `AverageLaws.linkAction`; `AverageLaws.avgFactor_eq`;
`AverageLaws.stepKernel`; `kerOf_avgFactor_turn`; `AverageLaws.kerStepWeight_eq_exp`;
`avgFactors`; `ladderLaws_average`; `ladderLaws_average_cost`; `ladWeight_average`;
`ladWeight_invariant`; `dblCoord`; `dblCoord_add`; `dblCoord_one`; `dblCoord_neg`;
`dblCoord_sub_one`; `fineBlock4D_flipLink`; `flipSite_ends`; `torusCoordDist_le_one`; `nearReads`;
`mem_nearReads`; `fineBlock4D_flipLink_mem`; `stapledMean_congr`; `flipMean_group`;
`flipMean_congr`; `continuous_stapledMean_group`; `averageLaws_stapledMean`;
`averageLaws_symMean`; `averageLaws_mixMean`; `mixFactors`; `mixReads`; `ladderLaws_mix`;
`ladWeight_mix`; `ladWeight_mix_shift`; `ladWeight_sym_signed`; `ladderLaws_mix_cost`;
`ladWeight_sym_cost_signed`; `su2MixFactors`; `su2_ladderLaws_mix`; `su2_ladWeight_mix`;
`su2_ladWeight_sym_signed`.

## The domain of the statements

Every compact group with a second countable Hausdorff topology, every continuous homomorphism to a
normed algebra with a star that takes the inverse to the star, every real function with the property
of a trace that does not change under the star, every coupling, every sharpness sequence, every
share, the lattices `scaleBox4D j Nc` over every box (over a cube for the signed permutations),
every family of continuous positive gauge invariant costs; and SU(2).
-/

set_option autoImplicit false

namespace Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix.Norms.Frobenius ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.LatticeGroup4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
  (stapledPathHolonomy_congr_pair)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D (potFree)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (paramFree)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (wilsonFieldPotential wilsonFieldPotential_group)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
open Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D

noncomputable section

/-! ## Section 1. The kernel of a step with any block average of matrix fields -/

section Average

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {G : Type*} [Group G]

/-- **THE LINK FACTORS OF A BLOCK AVERAGE** `b` of matrix fields, read at the fields of the group
    through `ρ`: the density of the value of a coarse link against the average at that link. -/
def avgFactor [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (b : (Link4D Nf → M) → Link4D Nc → M) : Link4D Nc → (Link4D Nf → G) → G → ℝ :=
  fun ℓ U v ↦ Real.exp (linkLog φ ρ (b (fun e ↦ ρ (U e)) ℓ, ρ v))

/-- **THE LAWS OF A BLOCK AVERAGE AT THE FIELDS OF THE GROUP**: it is continuous, it turns with the
    gauge changes read at the corners of the blocks, and at the coarse link `ℓ` it reads the fine
    links based in the blocks `Rd ℓ`. -/
structure AverageLaws [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ρ : G →* M)
    (b : (Link4D Nf → M) → Link4D Nc → M) (Rd : Link4D Nc → Finset (Site4D Nc)) : Prop where
  cont : ∀ ℓ : Link4D Nc, Continuous fun U : Link4D Nf → G ↦ b (fun e ↦ ρ (U e)) ℓ
  gauge : ∀ γ : Site4D Nf → G, CarriesMove ρ b (gaugeMove γ) (gaugeMove (coarseGaugeOf γ))
  congr : ∀ (ℓ : Link4D Nc) (U U' : Link4D Nf → G),
    (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Rd ℓ → U e = U' e) →
      b (fun e ↦ ρ (U e)) ℓ = b (fun e ↦ ρ (U' e)) ℓ

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {φ : M →L[ℝ] ℝ} {ρ : G →* M}
  {b : (Link4D Nf → M) → Link4D Nc → M} {Rd : Link4D Nc → Finset (Site4D Nc)}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
/-- The pairing of a block average with the value of the coarse link is a link action. -/
theorem AverageLaws.linkAction [NormedStarGroup M] (h : AverageLaws hNf ρ b Rd)
    (hρ : Continuous ρ) :
    LinkAction hNf (fun (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G) ↦
      lpair φ (b (fun e ↦ ρ (U e)) ℓ) (ρ v)) Rd where
  cont ℓ := φ.continuous.comp
    (((h.cont ℓ).comp continuous_fst).star.mul (hρ.comp continuous_snd))
  gauge ℓ g hg U v := by
    have h1 := congrFun (h.gauge g U) ℓ
    have h2 : (gaugeMove (coarseGaugeOf (Nc := Nc) g)).turn ρ (b fun e ↦ ρ (U e)) ℓ =
        b (fun e ↦ ρ (U e)) ℓ := by
      rw [hg]
      change ρ 1 * b (fun e ↦ ρ (U e)) ℓ * ρ (1 : G)⁻¹ = _
      rw [inv_one, map_one, one_mul, mul_one]
    exact congrArg (fun x : M ↦ lpair φ x (ρ v)) (h1.trans h2)
  congr ℓ U U' hU v := congrArg (fun x : M ↦ lpair φ x (ρ v)) (h.congr ℓ U U' hU)

omit [T2Space G] [SecondCountableTopology G] in
/-- The link factors of a block average are those of its link action. -/
theorem AverageLaws.avgFactor_eq [NormedStarGroup M] (h : AverageLaws hNf ρ b Rd)
    (hρ : Continuous ρ) :
    avgFactor φ ρ b = actFactor G fun (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G) ↦
      lpair φ (b (fun e ↦ ρ (U e)) ℓ) (ρ v) := by
  funext ℓ U v
  have hpos : 0 < linkMass φ ρ (b (fun e ↦ ρ (U e)) ℓ) :=
    (h.linkAction (φ := φ) hρ).actNorm_pos G ℓ U
  unfold avgFactor linkLog
  dsimp only
  rw [Real.exp_sub, Real.exp_log hpos]
  rfl

/-- **THE KERNEL OF A BLOCK AVERAGE WITH THE LAWS IS THE KERNEL OF A STEP**, for a function `φ`
    with the property of a trace and a homomorphism `ρ` that takes the inverse to the star. -/
theorem AverageLaws.stepKernel [NormedStarGroup M] (h : AverageLaws hNf ρ b Rd)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x) (hu : UnitaryHom ρ) :
    StepKernel G hNf (avgFactor φ ρ b) Rd := by
  rw [h.avgFactor_eq hu.cont]
  refine stepKernel_of_linkAction G (h.linkAction hu.cont) fun g ℓ U v ↦ ?_
  have h1 := congrFun (h.gauge g U) ℓ
  have h2 : ρ (coarseGaugeOf (Nc := Nc) g ℓ.1 * v *
      (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹) =
      ρ (coarseGaugeOf (Nc := Nc) g ℓ.1) * ρ v *
        ρ (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹ := by rw [map_mul, map_mul]
  have h3 := lpair_turn hφ hs hu.inv (coarseGaugeOf (Nc := Nc) g ℓ.1)
    (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹ false (b (fun e ↦ ρ (U e)) ℓ) (ρ v)
  rw [h2]
  exact (congrArg (fun x : M ↦ lpair φ x (ρ (coarseGaugeOf (Nc := Nc) g ℓ.1) * ρ v *
    ρ (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹)) h1).trans h3

omit [T2Space G] [SecondCountableTopology G] [∀ μ, NeZero (Nf μ)] in
/-- **THE KERNEL OF A BLOCK AVERAGE KEEPS ITS VALUE** when the two fields are turned by moves that
    the average carries one to the other. -/
theorem kerOf_avgFactor_turn (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {m : LinkMove (Link4D Nf) G} {m' : LinkMove (Link4D Nc) G}
    (h : CarriesMove ρ b m m') (U : Link4D Nf → G) (V : Link4D Nc → G) :
    kerOf (avgFactor φ ρ b) (m.act U) (m'.act V) = kerOf (avgFactor φ ρ b) U V := by
  unfold kerOf avgFactor
  rw [← Real.exp_sum, ← Real.exp_sum, h U, sum_linkLog_turn hφ hs hρ]

/-! ## Section 2. The weight of the step is the exponential of minus the potential after it -/

/-- **THE WEIGHT OF A STEP WITH A BLOCK AVERAGE IS THE EXPONENTIAL OF MINUS THE POTENTIAL AFTER THE
    STEP** (root 2792), when the fine weight is the exponential of minus the potential `F`. -/
theorem AverageLaws.kerStepWeight_eq_exp [NormedStarGroup M] (h : AverageLaws hNf ρ b Rd)
    (hρ : Continuous ρ) {W : (Link4D Nf → G) → ℝ} (hWc : Continuous W)
    {F : (Link4D Nf → M) → ℝ} (hW : ∀ U, W U = Real.exp (-F fun e ↦ ρ (U e)))
    (V : Link4D Nc → G) :
    kerStepWeight G (avgFactor φ ρ b) W V = Real.exp (-stepPot φ ρ b F fun ℓ ↦ ρ (V ℓ)) := by
  have hpt : ∀ U : Link4D Nf → G, kerOf (avgFactor φ ρ b) U V * W U =
      Real.exp (-(F (fun e ↦ ρ (U e)) -
        ∑ ℓ, linkLog φ ρ (b (fun e ↦ ρ (U e)) ℓ, ρ (V ℓ)))) := fun U ↦ by
    unfold kerOf avgFactor
    rw [hW U, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    ring
  have hWpos : ∀ U, 0 < W U := fun U ↦ by
    rw [hW U]
    exact Real.exp_pos _
  have hker : LinkKernel hNf (avgFactor φ ρ b) Rd := by
    rw [h.avgFactor_eq hρ]
    exact (h.linkAction hρ).linkKernel G
  have hpos := hker.kerStepWeight_pos G hWc hWpos V
  have he : kerStepWeight G (avgFactor φ ρ b) W V =
      ∫ U : Link4D Nf → G, Real.exp (-(F (fun e ↦ ρ (U e)) -
        ∑ ℓ, linkLog φ ρ (b (fun e ↦ ρ (U e)) ℓ, ρ (V ℓ))))
          ∂(Measure.pi fun _ : Link4D Nf ↦ probHaar G) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  unfold stepPot paramFree potFree
  rw [neg_neg]
  dsimp only
  rw [← he, Real.exp_log hpos]

end Average

/-! ## Section 3. The ladder of block averages -/

section LadderOfAverages

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- The link factors of a ladder of block averages, one average for each step. -/
def avgFactors (φ : M →L[ℝ] ℝ) (ρ : G →* M) (Nc : Fin 4 → ℕ)
    (b : ∀ k, (Link4D (scaleBox4D (k + 1) Nc) → M) → Link4D (scaleBox4D k Nc) → M) :
    LadderFactors G Nc := fun k ↦ avgFactor φ ρ (b k)

/-- **A LADDER OF BLOCK AVERAGES WITH THE LAWS HAS THE LAWS OF A LADDER.** -/
theorem ladderLaws_average {b : ∀ k, (Link4D (scaleBox4D (k + 1) Nc) → M) →
      Link4D (scaleBox4D k Nc) → M} {Rd : LadderReads Nc}
    (h : ∀ k, AverageLaws (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) (fun _ ↦ rfl) ρ
      (b k) (Rd k))
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x) (hu : UnitaryHom ρ) :
    LadderLaws G Nc (plainSteps (avgFactors φ ρ Nc b)) Rd :=
  ladderLaws_plain G Nc fun k ↦ (h k).stepKernel hφ hs hu

/-- **THE SAME WITH A COST AT EVERY STEP**: any continuous positive gauge invariant functions of the
    fields of the levels. -/
theorem ladderLaws_average_cost {b : ∀ k, (Link4D (scaleBox4D (k + 1) Nc) → M) →
      Link4D (scaleBox4D k Nc) → M} {Rd : LadderReads Nc}
    (h : ∀ k, AverageLaws (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) (fun _ ↦ rfl) ρ
      (b k) (Rd k))
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x) (hu : UnitaryHom ρ)
    {E : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ} (hEc : ∀ j, Continuous (E j))
    (hE0 : ∀ j V, 0 < E j V) (hEg : ∀ j γ V, E j (gaugeTransform4D γ V) = E j V) :
    LadderLaws G Nc ⟨avgFactors φ ρ Nc b, E⟩ Rd where
  step k := (h k).stepKernel hφ hs hu
  cost_cont := hEc
  cost_pos := hE0
  cost_gauge := hEg

/-- **THE WEIGHT OF EVERY LEVEL OF A LADDER OF BLOCK AVERAGES IS THE EXPONENTIAL OF MINUS THE
    POTENTIAL OF THE LEVEL** (root 2799): `n` steps below the finest level, at every field of the
    group. -/
theorem ladWeight_average {b : ∀ k, (Link4D (scaleBox4D (k + 1) Nc) → M) →
      Link4D (scaleBox4D k Nc) → M} {Rd : LadderReads Nc}
    (h : ∀ k, AverageLaws (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) (fun _ ↦ rfl) ρ
      (b k) (Rd k))
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x) (hu : UnitaryHom ρ)
    (β : ℝ) (r : ℕ) : ∀ n k : ℕ, k + n = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      ladWeight G (fun g ↦ φ (ρ g)) β Nc (plainSteps (avgFactors φ ρ Nc b)) r k V =
        Real.exp (-climbPot (J := fun k ↦ Link4D (scaleBox4D k Nc)) φ ρ b
          (fun _ ↦ wilsonFieldPotential β φ) n k fun ℓ ↦ ρ (V ℓ)) := by
  have hsc : Continuous fun g : G ↦ φ (ρ g) := φ.continuous.comp hu.cont
  intro n
  induction n with
  | zero =>
    intro k hk V
    obtain rfl : k = r := by omega
    rw [ladWeight_top]
    change Real.exp _ = Real.exp (-wilsonFieldPotential β φ fun ℓ ↦ ρ (V ℓ))
    rw [wilsonFieldPotential_group β φ ρ hu.inv V, neg_neg]
  | succ n ih =>
    intro k hk V
    have hlt : k < r := by omega
    rw [ladWeight_plain_step G _ β Nc (ladderLaws_average h hφ hs hu) hlt]
    exact (h k).kerStepWeight_eq_exp hu.cont
      (ladWeight_props G hsc β Nc (ladderLaws_average h hφ hs hu) r (k + 1)).1
      (ih (k + 1) (by omega)) V

omit [NormedStarGroup M] [T2Space G] [SecondCountableTopology G] in
/-- **MOVES THAT THE AVERAGES CARRY AND THE COSTS DO NOT SEE LEAVE EVERY LEVEL ALONE.** `Q k` is a
    set of moves of the fields of the level `k`: the average of the step carries to every one of
    them a move of the set of the level above, the cost of the level is unchanged by them, and the
    moves of the finest level leave Wilson's weight alone. -/
theorem ladWeight_invariant {b : ∀ k, (Link4D (scaleBox4D (k + 1) Nc) → M) →
      Link4D (scaleBox4D k Nc) → M}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {E : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (Q : ∀ k, LinkMove (Link4D (scaleBox4D k Nc)) G → Prop)
    (hQ : ∀ k m', Q k m' → ∃ m, Q (k + 1) m ∧ CarriesMove ρ (b k) m m')
    (hEQ : ∀ k m, Q k m → ∀ V, E k (m.act V) = E k V) {s : G → ℝ} {β : ℝ} {r : ℕ}
    (hw : ∀ m, Q r m → ∀ U : Link4D (scaleBox4D r Nc) → G,
      wilsonBoltzmann4D s β (m.act U) = wilsonBoltzmann4D s β U) :
    ∀ n k : ℕ, k + n = r → ∀ m, Q k m → ∀ V : Link4D (scaleBox4D k Nc) → G,
      ladWeight G s β Nc ⟨avgFactors φ ρ Nc b, E⟩ r k (m.act V) =
        ladWeight G s β Nc ⟨avgFactors φ ρ Nc b, E⟩ r k V := by
  intro n
  induction n with
  | zero =>
    intro k hk m hm V
    obtain rfl : k = r := by omega
    rw [ladWeight_top]
    exact hw m hm V
  | succ n ih =>
    intro k hk m' hm' V
    obtain ⟨m, hm, hc⟩ := hQ k m' hm'
    rw [ladWeight_step G s β Nc _ (by omega : k < r), ← LinkMove.actEquiv_apply]
    refine facStepWeight_move (A := m.actEquiv) (B := m'.actEquiv) m.measurePreserving_act
      m'.measurePreserving_act (fun U V' ↦ ?_) (fun V' ↦ ?_) (fun U ↦ ?_) V
    · rw [LinkMove.actEquiv_apply, LinkMove.actEquiv_apply]
      exact kerOf_avgFactor_turn hφ hs hρ hc U V'
    · rw [LinkMove.actEquiv_apply]
      exact hEQ k m' hm' V'
    · rw [LinkMove.actEquiv_apply]
      exact ih (k + 1) (by omega) m hm U

end LadderOfAverages

/-! ## Section 4. The blocks that a reflected average reads -/

section Blocks

/-- Twice a coordinate of a coarse site, as a coordinate of a fine site. -/
def dblCoord {n m : ℕ} (a : ZMod n) : ZMod m := ((2 * ZMod.val a : ℕ) : ZMod m)

theorem dblCoord_add {n m : ℕ} [NeZero n] (h : m = 2 * n) (a b : ZMod n) :
    (dblCoord (a + b) : ZMod m) = dblCoord a + dblCoord b := by
  subst h
  unfold dblCoord
  rw [ZMod.val_add, ← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

theorem dblCoord_one {n m : ℕ} [NeZero n] (h : m = 2 * n) :
    (dblCoord (1 : ZMod n) : ZMod m) = 2 := by
  subst h
  have h2 : (2 : ZMod (2 * n)) = ((2 * 1 : ℕ) : ZMod (2 * n)) := by norm_num
  unfold dblCoord
  rw [h2, ZMod.val_one_eq_one_mod, ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

theorem dblCoord_neg {n m : ℕ} [NeZero n] (h : m = 2 * n) (a : ZMod n) :
    (dblCoord (-a) : ZMod m) = -dblCoord a := by
  have h0 : (dblCoord (0 : ZMod n) : ZMod m) = 0 := by
    unfold dblCoord
    rw [ZMod.val_zero, mul_zero, Nat.cast_zero]
  have h1 := dblCoord_add h (-a) a
  rw [neg_add_cancel, h0] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

theorem dblCoord_sub_one {n m : ℕ} [NeZero n] (h : m = 2 * n) (a : ZMod n) :
    (dblCoord (a - 1) : ZMod m) = dblCoord a - 2 := by
  have h1 := dblCoord_add h (a - 1) 1
  rw [sub_add_cancel, dblCoord_one h] at h1
  rw [h1, add_sub_cancel_right]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **THE BLOCK OF A REFLECTED LINK**: in every coordinate it is the reflected block or one less. -/
theorem fineBlock4D_flipLink (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Fin 4 → Bool)
    (e : Link4D Nf) (i : Fin 4) :
    fineBlock4D hNf (flipLink f e).1 i = flipSite f (fineBlock4D hNf e.1) i ∨
      fineBlock4D hNf (flipLink f e).1 i = flipSite f (fineBlock4D hNf e.1) i - 1 := by
  obtain ⟨⟨z, ξ⟩, hy⟩ := (blockSiteEquiv hNf).surjective e.1
  have hy' : blockSite4D (Nf := Nf) z ξ = e.1 := hy
  have hz : fineBlock4D hNf e.1 = z := by rw [← hy', fineBlock4D_blockSite4D]
  have hcoord : ∀ j : Fin 4, ∃ (c : ZMod (Nc j)) (b : Bool),
      (flipLink f e).1 j = dblCoord c + (boolStep b : ZMod (Nf j)) ∧
        (c = flipSite f z j ∨ c = flipSite f z j - 1) := by
    intro j
    have hyj : e.1 j = dblCoord (z j) + (boolStep (ξ j) : ZMod (Nf j)) := by
      rw [← hy']
      rfl
    have hb1 : ((boolStep true : ℕ) : ZMod (Nf j)) = 1 := Nat.cast_one
    have hb0 : ((boolStep false : ℕ) : ZMod (Nf j)) = 0 := Nat.cast_zero
    cases hfj : f j with
    | false =>
      have hσ : flipSite f z j = z j := by
        unfold flipSite
        rw [hfj]
        rfl
      have hv : (flipLink f e).1 j = e.1 j := by
        unfold flipLink
        dsimp only
        have h1 : flipSite f e.1 j = e.1 j := by
          unfold flipSite
          rw [hfj]
          rfl
        cases hν : f e.2 with
        | false => exact h1
        | true =>
          have hne : j ≠ e.2 := fun h ↦ by
            rw [h, hν] at hfj
            exact absurd hfj (by decide)
          exact (Function.update_of_ne hne _ _).trans h1
      exact ⟨z j, ξ j, hv.trans hyj, Or.inl hσ.symm⟩
    | true =>
      have hσ : flipSite f z j = -z j := by
        unfold flipSite
        rw [hfj]
        rfl
      have h1 : flipSite f e.1 j = -e.1 j := by
        unfold flipSite
        rw [hfj]
        rfl
      by_cases hj : j = e.2
      · have hν : f e.2 = true := by rw [← hj, hfj]
        have hv : (flipLink f e).1 j = -e.1 j - 1 := by
          unfold flipLink
          dsimp only
          rw [hν]
          change Function.update (flipSite f e.1) e.2 (flipSite f e.1 e.2 - 1) j = _
          rw [← hj, Function.update_self, h1]
        cases hξ : ξ j with
        | false =>
          refine ⟨-z j - 1, true, ?_, Or.inr (by rw [hσ])⟩
          rw [hv, hyj, hξ, hb0, hb1, dblCoord_sub_one (hNf j), dblCoord_neg (hNf j)]
          ring
        | true =>
          refine ⟨-z j - 1, false, ?_, Or.inr (by rw [hσ])⟩
          rw [hv, hyj, hξ, hb0, hb1, dblCoord_sub_one (hNf j), dblCoord_neg (hNf j)]
          ring
      · have hv : (flipLink f e).1 j = -e.1 j := by
          unfold flipLink
          dsimp only
          cases f e.2 with
          | false => exact h1
          | true => exact (Function.update_of_ne hj _ _).trans h1
        cases hξ : ξ j with
        | false =>
          refine ⟨-z j, false, ?_, Or.inl hσ.symm⟩
          rw [hv, hyj, hξ, hb0, dblCoord_neg (hNf j)]
          ring
        | true =>
          refine ⟨-z j - 1, true, ?_, Or.inr (by rw [hσ])⟩
          rw [hv, hyj, hξ, hb1, dblCoord_sub_one (hNf j), dblCoord_neg (hNf j)]
          ring
  choose c b h1 h2 using hcoord
  have hb : (flipLink f e).1 = blockSite4D (Nf := Nf) c b := funext h1
  rw [hb, fineBlock4D_blockSite4D, hz]
  exact h2 i

omit [∀ μ, NeZero (Nc μ)] in
/-- The two ends of a reflected coarse link, reflected back, are the site of the link or the next
    one. -/
theorem flipSite_ends (f : Fin 4 → Bool) (ℓ : Link4D Nc) {z : Site4D Nc}
    (hz : z = (flipLink f ℓ).1 ∨ z = shiftSite4D (flipLink f ℓ).1 (flipLink f ℓ).2) (i : Fin 4) :
    flipSite f z i = ℓ.1 i ∨ flipSite f z i = ℓ.1 i + 1 := by
  have h2 : (flipLink f ℓ).2 = ℓ.2 := rfl
  rw [h2] at hz
  cases hν : f ℓ.2 with
  | false =>
    have h1 : (flipLink f ℓ).1 = flipSite f ℓ.1 := by
      unfold flipLink
      rw [hν]
      rfl
    rw [h1] at hz
    rcases hz with rfl | rfl
    · rw [flipSite_flipSite]
      exact Or.inl rfl
    · rw [flipSite_shift, hν, flipSite_flipSite]
      by_cases hi : i = ℓ.2
      · refine Or.inr ?_
        change Function.update ℓ.1 ℓ.2 (ℓ.1 ℓ.2 + 1) i = _
        rw [hi, Function.update_self]
      · exact Or.inl (Function.update_of_ne hi _ _)
  | true =>
    have h1 : (flipLink f ℓ).1 = backSite (flipSite f ℓ.1) ℓ.2 := by
      unfold flipLink
      rw [hν]
      rfl
    have h3 : flipSite f (shiftSite4D ℓ.1 ℓ.2) = backSite (flipSite f ℓ.1) ℓ.2 := by
      rw [flipSite_shift, hν]
      rfl
    rw [h1, ← h3] at hz
    rcases hz with rfl | rfl
    · rw [flipSite_flipSite]
      by_cases hi : i = ℓ.2
      · refine Or.inr ?_
        change Function.update ℓ.1 ℓ.2 (ℓ.1 ℓ.2 + 1) i = _
        rw [hi, Function.update_self]
      · exact Or.inl (Function.update_of_ne hi _ _)
    · rw [flipSite_shift, hν, flipSite_flipSite]
      refine Or.inl ?_
      change Function.update (shiftSite4D ℓ.1 ℓ.2) ℓ.2 (shiftSite4D ℓ.1 ℓ.2 ℓ.2 - 1) i = _
      unfold shiftSite4D
      by_cases hi : i = ℓ.2
      · rw [hi, Function.update_self, Function.update_self, add_sub_cancel_right]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-- Two residues that differ by at most one step are at the distance at most one. -/
theorem torusCoordDist_le_one {n : ℕ} {u v : ZMod n} (h : u = v ∨ u = v + 1 ∨ u = v - 1) :
    torusCoordDist n u v ≤ 1 := by
  have h1 : (1 : ZMod n).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le 1 n
  unfold torusCoordDist
  rcases h with h | h | h
  · refine min_le_of_left_le ?_
    rw [h, sub_self, ZMod.val_zero]
    exact Nat.zero_le 1
  · refine min_le_of_left_le ?_
    rw [h, add_sub_cancel_left]
    exact h1
  · refine min_le_of_right_le ?_
    rw [h, sub_sub_cancel]
    exact h1

/-- **THE BLOCKS ROUND A COARSE LINK**: those at the distance at most one from its site. -/
def nearReads (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (ℓ : Link4D Nc) : Finset (Site4D Nc) :=
  Finset.univ.filter fun c ↦ siteInfDist c ℓ.1 ≤ 1

/-- A site that differs from the site of a link by at most one step in every coordinate is among
    the blocks round the link. -/
theorem mem_nearReads {ℓ : Link4D Nc} {c : Site4D Nc}
    (h : ∀ i, c i = ℓ.1 i ∨ c i = ℓ.1 i + 1 ∨ c i = ℓ.1 i - 1) : c ∈ nearReads Nc ℓ :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sup_le fun i _ ↦ torusCoordDist_le_one (h i)⟩

/-- **THE FINE LINKS THAT A REFLECTED STAPLED AVERAGE READS** are based in the blocks round the
    coarse link. -/
theorem fineBlock4D_flipLink_mem (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Fin 4 → Bool)
    (ℓ : Link4D Nc) (e : Link4D Nf)
    (he : fineBlock4D hNf e.1 = (flipLink f ℓ).1 ∨
      fineBlock4D hNf e.1 = shiftSite4D (flipLink f ℓ).1 (flipLink f ℓ).2) :
    fineBlock4D hNf (flipLink f e).1 ∈ nearReads Nc ℓ := by
  refine mem_nearReads fun i ↦ ?_
  have h1 := flipSite_ends f ℓ he i
  rcases fineBlock4D_flipLink hNf f e i with h2 | h2 <;> rcases h1 with h1 | h1
  · exact Or.inl (h2.trans h1)
  · exact Or.inr (Or.inl (h2.trans h1))
  · refine Or.inr (Or.inr ?_)
    rw [h2, h1]
  · refine Or.inl ?_
    rw [h2, h1, add_sub_cancel_right]

end Blocks

/-! ## Section 5. The laws of the reflected averages, of their mean and of the averages between -/

section Laws

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {ρ : G →* M}

omit [NormedStarGroup M] [StarModule ℝ M] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The stapled average at the fields of the group reads the block of the coarse link and the next
    one. -/
theorem stapledMean_congr (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hρ : ∀ g, ρ g⁻¹ = star (ρ g))
    (a : ℝ) (ℓ : Link4D Nc) {U U' : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, (fineBlock4D hNf e.1 = ℓ.1 ∨
      fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) → U e = U' e) :
    stapledMean (Nc := Nc) a (fun e ↦ ρ (U e)) ℓ = stapledMean a (fun e ↦ ρ (U' e)) ℓ := by
  rw [stapledMean_group hρ, stapledMean_group hρ]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hη : t.1 ∈ faceOffsets4D ℓ.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_pathTerms.mp ht⟩
  rw [stapledPathHolonomy_congr_pair hNf ℓ hU hη t.2]

omit [NormedStarGroup M] [StarModule ℝ M] [TopologicalSpace G] [IsTopologicalGroup G]
    [∀ (μ : Fin 4), NeZero (Nc μ)] [∀ (μ : Fin 4), NeZero (Nf μ)] in
/-- A reflected stapled average at the fields of the group is the stapled average of the reflected
    field at the reflected link, with its star when the reflection turns the link round. -/
theorem flipMean_group (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (f : Fin 4 → Bool) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    flipMean (Nc := Nc) f a (fun e ↦ ρ (U e)) ℓ =
      bif f ℓ.2 then star (stapledMean a (fun e ↦ ρ ((flipMove f).act U e)) (flipLink f ℓ))
        else stapledMean a (fun e ↦ ρ ((flipMove f).act U e)) (flipLink f ℓ) := by
  rw [flipMean_eq_turn ρ, LinkMove.turn_group hρ, turn_flipMove]
  rfl

omit [NormedStarGroup M] [StarModule ℝ M] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **A REFLECTED STAPLED AVERAGE READS THE BLOCKS ROUND THE COARSE LINK.** -/
theorem flipMean_congr (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hρ : ∀ g, ρ g⁻¹ = star (ρ g))
    (f : Fin 4 → Bool) (a : ℝ) (ℓ : Link4D Nc) {U U' : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ nearReads Nc ℓ → U e = U' e) :
    flipMean (Nc := Nc) f a (fun e ↦ ρ (U e)) ℓ = flipMean f a (fun e ↦ ρ (U' e)) ℓ := by
  have h1 : stapledMean (Nc := Nc) a (fun e ↦ ρ ((flipMove f).act U e)) (flipLink f ℓ) =
      stapledMean a (fun e ↦ ρ ((flipMove f).act U' e)) (flipLink f ℓ) := by
    refine stapledMean_congr hNf hρ a (flipLink f ℓ) fun e he ↦ ?_
    have h2 : (flipMove f : LinkMove (Link4D Nf) G).link e = flipLink f e :=
      pullLink_signElem f e
    have h3 := hU (flipLink f e) (fineBlock4D_flipLink_mem hNf f ℓ e he)
    unfold LinkMove.act
    rw [h2, h3]
  rw [flipMean_group hρ, flipMean_group hρ, h1]

omit [StarModule ℝ M] [NormedStarGroup M] [∀ (μ : Fin 4), NeZero (Nc μ)]
    [∀ (μ : Fin 4), NeZero (Nf μ)] in
/-- The stapled average is continuous at the fields of the group. -/
theorem continuous_stapledMean_group (hu : UnitaryHom ρ) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun U : Link4D Nf → G ↦ stapledMean (Nc := Nc) a (fun e ↦ ρ (U e)) ℓ := by
  have hw : ∀ t : (Fin 4 → Bool) × Equiv.Perm (Fin 4),
      Continuous fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ t.1 t.2 := fun t ↦ by
    have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (c : Bool),
        Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν c := fun y ν c ↦ by
      cases c
      · exact continuous_const
      · exact continuous_apply (y, ν)
    have hpath : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := fun z η σ ↦ by
      unfold fwdTransPath
      exact (((hstep _ _ _).mul (hstep _ _ _)).mul (hstep _ _ _)).mul (hstep _ _ _)
    unfold stapledPathHolonomy longTwoStep
    exact ((hpath _ t.1 t.2).mul ((continuous_apply _).mul (continuous_apply _))).mul
      (hpath _ t.1 t.2).inv
  simp only [stapledMean_group hu.inv]
  exact continuous_const.smul (continuous_finsetSum _ fun t _ ↦ hu.cont.comp (hw t))

omit [StarModule ℝ M] [NormedStarGroup M] in
/-- **THE STAPLED AVERAGE HAS THE LAWS OF A BLOCK AVERAGE.** -/
theorem averageLaws_stapledMean (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hu : UnitaryHom ρ)
    (a : ℝ) : AverageLaws hNf ρ (stapledMean (Nf := Nf) (Nc := Nc) a) (nearReads Nc) where
  cont := continuous_stapledMean_group hu a
  gauge := carriesMove_stapledMean_gauge hNf hu.inv a
  congr ℓ U U' hU := by
    have h1 : ∀ i, shiftSite4D ℓ.1 ℓ.2 i = ℓ.1 i ∨ shiftSite4D ℓ.1 ℓ.2 i = ℓ.1 i + 1 ∨
        shiftSite4D ℓ.1 ℓ.2 i = ℓ.1 i - 1 := fun i ↦ by
      unfold shiftSite4D
      by_cases hi : i = ℓ.2
      · refine Or.inr (Or.inl ?_)
        rw [hi, Function.update_self]
      · exact Or.inl (Function.update_of_ne hi _ _)
    refine stapledMean_congr hNf hu.inv a ℓ fun e he ↦ hU e ?_
    rcases he with he | he
    · exact mem_nearReads fun i ↦ Or.inl (congrFun he i)
    · rw [he]
      exact mem_nearReads h1

/-- **THE MEAN OVER THE SIXTEEN REFLECTIONS HAS THE LAWS OF A BLOCK AVERAGE.** -/
theorem averageLaws_symMean (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hu : UnitaryHom ρ) (a : ℝ) :
    AverageLaws hNf ρ (symMean (Nf := Nf) (Nc := Nc) a) (nearReads Nc) where
  cont ℓ := by
    have hact : ∀ f : Fin 4 → Bool, Continuous fun U : Link4D Nf → G ↦ (flipMove f).act U :=
      fun f ↦ continuous_pi fun e ↦ by
        unfold LinkMove.act
        cases (flipMove f : LinkMove (Link4D Nf) G).back e
        · exact (continuous_const.mul (continuous_apply _)).mul continuous_const
        · exact (continuous_const.mul (continuous_apply _).inv).mul continuous_const
    unfold symMean
    refine continuous_finsetSum _ fun f _ ↦ continuous_const.smul ?_
    simp only [flipMean_group hu.inv]
    have h1 := (continuous_stapledMean_group hu a (flipLink f ℓ)).comp (hact f)
    cases f ℓ.2
    · exact h1
    · exact h1.star
  gauge := carriesMove_symMean_gauge hNf hu.inv a
  congr ℓ U U' hU := by
    unfold symMean
    exact Finset.sum_congr rfl fun f _ ↦ congrArg _ (flipMean_congr hNf hu.inv f a ℓ hU)

/-- **EVERY AVERAGE BETWEEN THE TWO HAS THE LAWS OF A BLOCK AVERAGE.** -/
theorem averageLaws_mixMean (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hu : UnitaryHom ρ)
    (a t : ℝ) : AverageLaws hNf ρ (mixMean (Nf := Nf) (Nc := Nc) a t) (nearReads Nc) where
  cont ℓ := by
    have h1 : Continuous fun U : Link4D Nf → G ↦
        (1 - t) • symMean (Nf := Nf) (Nc := Nc) a (fun e ↦ ρ (U e)) ℓ +
          t • stapledMean (Nf := Nf) (Nc := Nc) a (fun e ↦ ρ (U e)) ℓ :=
      (((averageLaws_symMean hNf hu a).cont ℓ).const_smul (1 - t)).add
        (((averageLaws_stapledMean hNf hu a).cont ℓ).const_smul t)
    exact h1
  gauge := carriesMove_mixMean_gauge hNf hu.inv a t
  congr ℓ U U' hU := congrArg₂ (fun x y : M ↦ (1 - t) • x + t • y)
    ((averageLaws_symMean hNf hu a).congr ℓ U U' hU)
    ((averageLaws_stapledMean hNf hu a).congr ℓ U U' hU)

end Laws

/-! ## Section 6. The ladders between the symmetric and the stapled averages, and their moves -/

section Mix

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : M →L[ℝ] ℝ} {ρ : G →* M}

/-- **THE LINK FACTORS OF THE LADDER WITH THE SHARE `t`** of the stapled average and the share
    `1 - t` of the mean over the sixteen reflections, with the sharpness `aSeq k` at the step
    `k`. -/
def mixFactors (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (t : ℝ) (Nc : Fin 4 → ℕ) :
    LadderFactors G Nc := avgFactors φ ρ Nc fun k ↦ mixMean (aSeq k) t

/-- The blocks that the link factors of these ladders read. -/
def mixReads (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : LadderReads Nc :=
  fun k ↦ nearReads (scaleBox4D k Nc)

/-- **EVERY LADDER BETWEEN THE TWO HAS THE LAWS OF A LADDER.** -/
theorem ladderLaws_mix (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hu : UnitaryHom ρ) (aSeq : ℕ → ℝ) (t : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    LadderLaws G Nc (plainSteps (mixFactors φ ρ aSeq t Nc)) (mixReads Nc) :=
  ladderLaws_average (fun k ↦ averageLaws_mixMean (Nc := scaleBox4D k Nc)
    (Nf := scaleBox4D (k + 1) Nc) (fun _ ↦ rfl) hu (aSeq k) t) hφ hs hu

/-- **THE WEIGHT OF THE LEVEL `k` OF THE LADDER WITH THE SHARE `t`** is the exponential of minus
    the potential `mixPot` of the level (root 2799). -/
theorem ladWeight_mix (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hu : UnitaryHom ρ) (aSeq : ℕ → ℝ) (t β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {r n k : ℕ} (hk : k + n = r) (V : Link4D (scaleBox4D k Nc) → G) :
    ladWeight G (fun g ↦ φ (ρ g)) β Nc (plainSteps (mixFactors φ ρ aSeq t Nc)) r k V =
      Real.exp (-mixPot φ ρ aSeq β Nc t n k fun ℓ ↦ ρ (V ℓ)) :=
  ladWeight_average (fun k ↦ averageLaws_mixMean (Nc := scaleBox4D k Nc)
    (Nf := scaleBox4D (k + 1) Nc) (fun _ ↦ rfl) hu (aSeq k) t) hφ hs hu β r n k hk V

/-- **EVERY LEVEL OF EVERY SUCH LADDER IS UNCHANGED BY THE SHIFTS OF ITS BOX.** -/
theorem ladWeight_mix_shift (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hu : UnitaryHom ρ) (aSeq : ℕ → ℝ) (t β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {r k : ℕ} (hk : k ≤ r) (v : Site4D (scaleBox4D k Nc))
    (V : Link4D (scaleBox4D k Nc) → G) :
    ladWeight G (fun g ↦ φ (ρ g)) β Nc (plainSteps (mixFactors φ ρ aSeq t Nc)) r k
        ((shiftMove v).act V) =
      ladWeight G (fun g ↦ φ (ρ g)) β Nc (plainSteps (mixFactors φ ρ aSeq t Nc)) r k V := by
  rw [ladWeight_mix hφ hs hu aSeq t β Nc (Nat.add_sub_cancel' hk),
    ladWeight_mix hφ hs hu aSeq t β Nc (Nat.add_sub_cancel' hk)]
  exact congrArg (fun x : ℝ ↦ Real.exp (-x)) (mixPot_shift hφ hs hu.inv aSeq β Nc t (r - k) k v V)

/-- **EVERY LEVEL OF THE LADDER OF THE MEANS OVER THE REFLECTIONS IS UNCHANGED BY THE 384 SIGNED
    PERMUTATIONS OF THE AXES**, over a box with equal sides. -/
theorem ladWeight_sym_signed (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hu : UnitaryHom ρ) (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] {r k : ℕ} (hk : k ≤ r)
    (g : SignedPerm4)
    (h : ∀ μ, scaleBox4D k (fun _ ↦ L) (g.perm μ) = scaleBox4D k (fun _ ↦ L) μ)
    (V : Link4D (scaleBox4D k fun _ ↦ L) → G) :
    ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L) (plainSteps (mixFactors φ ρ aSeq 0 fun _ ↦ L)) r k
        ((signedMove g h).act V) =
      ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L)
        (plainSteps (mixFactors φ ρ aSeq 0 fun _ ↦ L)) r k V := by
  rw [ladWeight_mix hφ hs hu aSeq 0 β (fun _ ↦ L) (Nat.add_sub_cancel' hk),
    ladWeight_mix hφ hs hu aSeq 0 β (fun _ ↦ L) (Nat.add_sub_cancel' hk)]
  exact congrArg (fun x : ℝ ↦ Real.exp (-x))
    (mixPot_signed hφ hs hu.inv aSeq β L (r - k) k g h V)

/-- **THE LADDER OF THE MEANS OVER THE REFLECTIONS WITH A COST AT EVERY STEP HAS THE LAWS OF A
    LADDER**, for every family of continuous positive gauge invariant costs. -/
theorem ladderLaws_mix_cost (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hu : UnitaryHom ρ) (aSeq : ℕ → ℝ) (t : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {E : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ} (hEc : ∀ j, Continuous (E j))
    (hE0 : ∀ j V, 0 < E j V) (hEg : ∀ j γ V, E j (gaugeTransform4D γ V) = E j V) :
    LadderLaws G Nc ⟨mixFactors φ ρ aSeq t Nc, E⟩ (mixReads Nc) :=
  ladderLaws_average_cost (fun k ↦ averageLaws_mixMean (Nc := scaleBox4D k Nc)
    (Nf := scaleBox4D (k + 1) Nc) (fun _ ↦ rfl) hu (aSeq k) t) hφ hs hu hEc hE0 hEg

omit [NormedStarGroup M] [T2Space G] [SecondCountableTopology G] in
/-- **THE COSTS KEEP THE SYMMETRIES**: with costs unchanged by the 384 signed permutations of the
    axes every level of the ladder of the means over the reflections, over a box with equal sides,
    is unchanged by them. -/
theorem ladWeight_sym_cost_signed (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ)
    [NeZero L] {E : (j : ℕ) → (Link4D (scaleBox4D j fun _ ↦ L) → G) → ℝ}
    (hE : ∀ (j : ℕ) (g : SignedPerm4)
      (h : ∀ μ, scaleBox4D j (fun _ ↦ L) (g.perm μ) = scaleBox4D j (fun _ ↦ L) μ)
      (V : Link4D (scaleBox4D j fun _ ↦ L) → G), E j ((signedMove g h).act V) = E j V)
    {r k : ℕ} (hk : k ≤ r) (g : SignedPerm4)
    (h : ∀ μ, scaleBox4D k (fun _ ↦ L) (g.perm μ) = scaleBox4D k (fun _ ↦ L) μ)
    (V : Link4D (scaleBox4D k fun _ ↦ L) → G) :
    ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L) ⟨mixFactors φ ρ aSeq 0 fun _ ↦ L, E⟩ r k
        ((signedMove g h).act V) =
      ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L) ⟨mixFactors φ ρ aSeq 0 fun _ ↦ L, E⟩ r k V := by
  have hbox : ∀ k, scaleBox4D k (fun _ ↦ L) = fun _ ↦ 2 ^ k * L := fun k ↦
    funext fun μ ↦ scaleBox4D_apply k (fun _ ↦ L) μ
  have hwil : ∀ (g : SignedPerm4)
      (h : ∀ μ, scaleBox4D r (fun _ ↦ L) (g.perm μ) = scaleBox4D r (fun _ ↦ L) μ)
      (U : Link4D (scaleBox4D r fun _ ↦ L) → G),
      wilsonBoltzmann4D (fun g ↦ φ (ρ g)) β ((signedMove g h).act U) =
        wilsonBoltzmann4D (fun g ↦ φ (ρ g)) β U := fun g h U ↦ by
    have h1 := wilson_signed hφ hs hρ β g h U
    rw [wilsonFieldPotential_group β φ ρ hρ, wilsonFieldPotential_group β φ ρ hρ] at h1
    exact congrArg Real.exp (neg_injective h1)
  -- the permutations of the axes
  have hperm : ∀ V, ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L)
      ⟨mixFactors φ ρ aSeq 0 fun _ ↦ L, E⟩ r k ((permMove g.perm h).act V) =
      ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L)
        ⟨mixFactors φ ρ aSeq 0 fun _ ↦ L, E⟩ r k V := by
    refine ladWeight_invariant hφ hs hρ
      (fun k m ↦ ∃ h : ∀ μ, scaleBox4D k (fun _ ↦ L) (g.perm μ) = scaleBox4D k (fun _ ↦ L) μ,
        m = permMove g.perm h) (fun k m' hm ↦ ?_) (fun k m hm V ↦ ?_) (fun m hm U ↦ ?_)
      (r - k) k (Nat.add_sub_cancel' hk) _ ⟨h, rfl⟩
    · obtain ⟨w, rfl⟩ := hm
      have h1 : ∀ μ, scaleBox4D (k + 1) (fun _ ↦ L) (g.perm μ) =
          scaleBox4D (k + 1) (fun _ ↦ L) μ := fun μ ↦ by rw [hbox]
      exact ⟨permMove g.perm h1, ⟨h1, rfl⟩,
        carriesMove_mixMean_perm (hbox (k + 1)) (hbox k) hρ (aSeq k) 0 g.perm h1 w⟩
    · obtain ⟨w, rfl⟩ := hm
      exact hE k (SignedPerm4.ofPerm g.perm) w V
    · obtain ⟨w, rfl⟩ := hm
      exact hwil (SignedPerm4.ofPerm g.perm) w U
  -- the reflections of the axes
  have hflip : ∀ V, ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L)
      ⟨mixFactors φ ρ aSeq 0 fun _ ↦ L, E⟩ r k ((flipMove g.neg).act V) =
      ladWeight G (fun g ↦ φ (ρ g)) β (fun _ ↦ L)
        ⟨mixFactors φ ρ aSeq 0 fun _ ↦ L, E⟩ r k V := by
    refine ladWeight_invariant hφ hs hρ (fun _ m ↦ m = flipMove g.neg) (fun k m' hm ↦ ?_)
      (fun k m hm V ↦ ?_) (fun m hm U ↦ ?_) (r - k) k (Nat.add_sub_cancel' hk) _ rfl
    · subst hm
      refine ⟨flipMove g.neg, rfl, ?_⟩
      rw [mixMean_zero]
      exact carriesMove_symMean_flip hρ (aSeq k) g.neg
    · subst hm
      exact hE k (signElem g.neg) _ V
    · subst hm
      exact hwil (signElem g.neg) _ U
  rw [signedMove_eq, LinkMove.act_comp, hflip, hperm]

end Mix

/-! ## Section 7. The ladders of SU(2) -/

section SU2

/-- The link factors of the ladders of SU(2): at the share zero the kernels of the means over the
    sixteen reflections. -/
def su2MixFactors (aSeq : ℕ → ℝ) (t : ℝ) (Nc : Fin 4 → ℕ) :
    LadderFactors (carrierRange su2Lie) Nc := mixFactors (reTraceCLM 2) su2Hom aSeq t Nc

/-- **THE LADDER OF SU(2) WITH THE MEANS OVER THE REFLECTIONS, AND EVERY LADDER BETWEEN IT AND THE
    TOWER, HAS THE LAWS OF A LADDER.** -/
theorem su2_ladderLaws_mix (aSeq : ℕ → ℝ) (t : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    LadderLaws (carrierRange su2Lie) Nc (plainSteps (su2MixFactors aSeq t Nc)) (mixReads Nc) :=
  ladderLaws_mix su2_trace_comm su2_trace_star unitaryHom_su2 aSeq t Nc

/-- The weight of a level of a ladder of SU(2) is the exponential of minus its potential. -/
theorem su2_ladWeight_mix (aSeq : ℕ → ℝ) (t β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {r n k : ℕ} (hk : k + n = r) (V : Link4D (scaleBox4D k Nc) → carrierRange su2Lie) :
    ladWeight (carrierRange su2Lie) (matrixPlaq su2Lie) β Nc (plainSteps (su2MixFactors aSeq t Nc))
        r k V =
      Real.exp (-mixPot (reTraceCLM 2) su2Hom aSeq β Nc t n k fun ℓ ↦ su2Hom (V ℓ)) :=
  ladWeight_mix su2_trace_comm su2_trace_star unitaryHom_su2 aSeq t β Nc hk V

/-- **EVERY LEVEL OF THE SYMMETRIC LADDER OF SU(2) OVER A CUBE IS UNCHANGED BY THE 384 SIGNED
    PERMUTATIONS OF THE AXES.** -/
theorem su2_ladWeight_sym_signed (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] {r k : ℕ}
    (hk : k ≤ r) (g : SignedPerm4)
    (h : ∀ μ, scaleBox4D k (fun _ ↦ L) (g.perm μ) = scaleBox4D k (fun _ ↦ L) μ)
    (V : Link4D (scaleBox4D k fun _ ↦ L) → carrierRange su2Lie) :
    ladWeight (carrierRange su2Lie) (matrixPlaq su2Lie) β (fun _ ↦ L)
        (plainSteps (su2MixFactors aSeq 0 fun _ ↦ L)) r k ((signedMove g h).act V) =
      ladWeight (carrierRange su2Lie) (matrixPlaq su2Lie) β (fun _ ↦ L)
        (plainSteps (su2MixFactors aSeq 0 fun _ ↦ L)) r k V :=
  ladWeight_sym_signed su2_trace_comm su2_trace_star unitaryHom_su2 aSeq β L hk g h V

end SU2

end

end Aperanton.LadderOfBlockAveragesItsLawsItsPotentialsAndItsSymmetriesWithAnyCosts4D
