/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D

/-!
# The step along a broken path of weights on the fine boxes, with the rates of its legs added

The step along the read tilt asks its bound along ONE straight tilt, from the coarse weight
read on the fine boxes to Wilson's weight of those boxes. Near tilt zero that tilt is the coarse
weight at a colder setting. Here the relative bound is asked along any broken path of weights
on the two fine boxes that joins the same two ends, and the rates of the legs add.

## What is proved

* **A broken path of weights** (`pairDefect`, `LegRate`, `WeightPath`). A leg goes from a pair
  of continuous nonnegative weights `(C_h, C_f)` of positive integrals to the pair
  `(exp X_h · C_h, exp X_f · C_f)`, with continuous energies `X_h, X_f`; its rate is a number
  `κ' ≥ 0` above some `κ` with the shift of the mean along the tilt at most `κ relRate D` at the
  tilts of `[0, 1)` where the comparison `D` along the leg is positive and `1 - exp (-D) ≤ 1/46`.
  A path is a finite chain of legs, and its rate is the sum of the rates of its legs.
* **The rates add** (`one_sub_exp_neg_pairDefect_le_rpow_of_weightPath`). Along a path of the
  rate `κ`, with `0 < w < 1`, `1 - exp (-D_start) ≤ w` and `w ^ exp (-κ) ≤ 1/46`:
  `1 - exp (-D_end) ≤ w ^ exp (-κ)`, the comparisons being those of the two ends of the path.
* **The plane of the two settings** (`mixWeight`, `mixEnergy`, `mixWeight_pos`,
  `exp_mixEnergy_mul_mixWeight`, `mixWeight_zero_right`, `mixWeight_zero_left`,
  `continuous_mixWeight`, `continuous_mixEnergy`, `integral_mixWeight_pos`,
  `weightPath_mix_leg`). The weight `exp (τ S(U) + u S(pathBlockConf U))` on the fine box, with
  the setting `τ` on the fine squares and the setting `u` on the coarse squares read on the fine
  box, is the coarse weight read on the fine box at `τ = 0` and Wilson's weight of the fine box
  at `u = 0`; a segment of the plane `(u, τ)` is a leg.
* **The step and the gap** (`ReadPathStep`, `readPathStep_of_readShiftStep`,
  `readPathStep_of_mix_path`, `swapDefect4D_le_of_readPathStep`,
  `simple_gap_along_lastCold_and_tendsto_of_readPathStep_at_the_stage_sides`). The statement
  `ReadPathStep` at the depth `j`: a path of a rate `κ` with `exp κ ≤ 2 ^ j + 1` from the pair
  of the coarse weights at `b` read on the fine boxes of the side `2N` to the pair of Wilson's
  weights of those boxes at `β`. The statement `ReadShiftStep` gives it, the straight tilt
  being the path of one leg, and so does a path in the plane of the two settings from `(b, 0)`
  to `(0, β)`. With the box of the side `N` at `b` at most `deepBar (j + 1)` it gives the box
  of the side `2N` at `β` at most `1/45`; and for every compact connected simple Lie group,
  asked at the one box of each stage of a schedule, it gives cold boxes at unbounded couplings,
  the mass gap `(13/80) / (M a_UV)` of the time-slice datum along the last cold couplings and
  the divergence of those couplings.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSlab4D (boxHalf4D_two_mul_eq_cons4)
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
open Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
  (relRate le_of_one_sub_exp_neg_le_one_div_46 deepBar_succ_rpow_le)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
open Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D

noncomputable section

/-! ## Part 1. A broken path of weights on two boxes -/

section Path

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nh Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nh μ)] [∀ μ, NeZero (Nf μ)]

/-- The comparison of a pair of weights on two boxes: twice the logarithm of the total of the
    first less the logarithm of the total of the second. -/
def pairDefect (Ch : (Link4D Nh → G) → ℝ) (Cf : (Link4D Nf → G) → ℝ) : ℝ :=
  2 * Real.log (∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh)) -
    Real.log (∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf))

/-- The rate of one leg: `κ'` is above some `κ` such that, at every tilt of `[0, 1)` where the
    comparison `D` of the weights `C_h exp (t X_h)` and `C_f exp (t X_f)` is positive and
    `1 - exp (-D) ≤ 1/46`, the shift of the mean of the energies is at most `κ relRate D`. -/
def LegRate (Ch Xh : (Link4D Nh → G) → ℝ) (Cf Xf : (Link4D Nf → G) → ℝ) (κ' : ℝ) : Prop :=
  ∃ κ : ℝ, κ < κ' ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < envDefect G Ch Xh Cf Xf t →
    1 - Real.exp (-envDefect G Ch Xh Cf Xf t) ≤ 1 / 46 →
    2 * tiltMean G Ch Xh t - tiltMean G Cf Xf t ≤ κ * relRate (envDefect G Ch Xh Cf Xf t)

/-- A broken path of weights from the pair `(P_h, P_f)`, with its rate. A leg goes from a pair
    of continuous nonnegative weights `(C_h, C_f)` of positive integrals to the pair
    `(exp X_h · C_h, exp X_f · C_f)` for continuous energies `X_h, X_f`, and adds its rate
    `κ' ≥ 0` to the rate of the path. -/
inductive WeightPath (Ph : (Link4D Nh → G) → ℝ) (Pf : (Link4D Nf → G) → ℝ) :
    ℝ → ((Link4D Nh → G) → ℝ) → ((Link4D Nf → G) → ℝ) → Prop
  | refl : WeightPath Ph Pf 0 Ph Pf
  | leg {κ κ' : ℝ} {Ch Xh Ch' : (Link4D Nh → G) → ℝ} {Cf Xf Cf' : (Link4D Nf → G) → ℝ} :
      WeightPath Ph Pf κ Ch Cf → Continuous Ch → Continuous Xh → (∀ V, 0 ≤ Ch V) →
      0 < ∫ V : Link4D Nh → G, Ch V ∂(linkHaar4D G Nh) →
      Continuous Cf → Continuous Xf → (∀ V, 0 ≤ Cf V) →
      0 < ∫ V : Link4D Nf → G, Cf V ∂(linkHaar4D G Nf) →
      (∀ V, Real.exp (Xh V) * Ch V = Ch' V) → (∀ V, Real.exp (Xf V) * Cf V = Cf' V) →
      0 ≤ κ' → LegRate G Ch Xh Cf Xf κ' → WeightPath Ph Pf (κ + κ') Ch' Cf'

/-- **Along a broken path of weights the rates of the legs add.** Let a path of the rate `κ`
    go from the pair `(P_h, P_f)` to the pair `(C_h, C_f)`, and let `0 < w < 1`. If
    `1 - exp (-D) ≤ w` for the comparison `D` of the first pair and `w ^ exp (-κ) ≤ 1/46`, then
    `1 - exp (-D') ≤ w ^ exp (-κ)` for the comparison `D'` of the last pair. -/
theorem one_sub_exp_neg_pairDefect_le_rpow_of_weightPath {Ph Ch : (Link4D Nh → G) → ℝ}
    {Pf Cf : (Link4D Nf → G) → ℝ} {κ : ℝ} (hpath : WeightPath G Ph Pf κ Ch Cf) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-pairDefect G Ph Pf) ≤ w)
    (hbud : w ^ Real.exp (-κ) ≤ 1 / 46) :
    1 - Real.exp (-pairDefect G Ch Cf) ≤ w ^ Real.exp (-κ) := by
  revert hbud
  induction hpath with
  | refl =>
    intro _
    rw [neg_zero, Real.exp_zero, Real.rpow_one]
    exact h0
  | @leg κ κ' Ch Xh Ch' Cf Xf Cf' _ hCh hXh hCh0 hZh hCf hXf hCf0 hZf hh hf hκ' hleg ih =>
    intro hbud
    obtain ⟨κ₀, hκlt, hrel⟩ := hleg
    have hexp : Real.exp (-(κ + κ')) ≤ Real.exp (-κ) := Real.exp_le_exp.mpr (by linarith)
    have hmono : w ^ Real.exp (-κ) ≤ w ^ Real.exp (-(κ + κ')) :=
      Real.rpow_le_rpow_of_exponent_ge hw0 hw1.le hexp
    have h1 := ih (le_trans hmono hbud)
    have hw1pos : 0 < w ^ Real.exp (-κ) := Real.rpow_pos_of_pos hw0 _
    have hw1lt : w ^ Real.exp (-κ) < 1 := Real.rpow_lt_one hw0.le hw1 (Real.exp_pos _)
    have hmul : (w ^ Real.exp (-κ)) ^ Real.exp (-κ') = w ^ Real.exp (-(κ + κ')) := by
      rw [← Real.rpow_mul hw0.le, ← Real.exp_add]
      congr 2
      ring
    have h0' : 1 - Real.exp (-envDefect G Ch Xh Cf Xf 0) ≤ w ^ Real.exp (-κ) := by
      rw [envDefect_zero]
      exact h1
    have hū : (w ^ Real.exp (-κ)) ^ Real.exp (-κ') ≤ 1 / 46 := by
      rw [hmul]
      exact hbud
    have key := one_sub_exp_neg_envDefect_le_rpow G hCh hXh hCh0 hZh hCf hXf hCf0 hZf hw1pos
      hw1lt h0' hκlt hκ' hū hrel
    have eh : ∫ V : Link4D Nh → G, Real.exp (Xh V) * Ch V ∂(linkHaar4D G Nh) =
        ∫ V : Link4D Nh → G, Ch' V ∂(linkHaar4D G Nh) :=
      integral_congr_ae (Filter.Eventually.of_forall hh)
    have ef : ∫ V : Link4D Nf → G, Real.exp (Xf V) * Cf V ∂(linkHaar4D G Nf) =
        ∫ V : Link4D Nf → G, Cf' V ∂(linkHaar4D G Nf) :=
      integral_congr_ae (Filter.Eventually.of_forall hf)
    rw [envDefect_one, eh, ef, hmul] at key
    exact key

end Path

/-! ## Part 2. The plane of the two settings -/

section Mix

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- The weight on the fine box with the setting `τ` on the fine squares and the setting `u` on
    the squares of the coarse box read through the path block map. -/
def mixWeight (s : G → ℝ) (u τ : ℝ) (U : Link4D Nf → G) : ℝ :=
  Real.exp (wilsonAction4D s τ U +
    wilsonAction4D s u (pathBlockConf G (Nf := Nf) (Nc := Nc) U))

/-- The energy of a leg of the plane of the two settings: the change `dτ` of the setting of the
    fine squares and the change `du` of the setting of the coarse squares. -/
def mixEnergy (s : G → ℝ) (du dτ : ℝ) (U : Link4D Nf → G) : ℝ :=
  wilsonAction4D s dτ U + wilsonAction4D s du (pathBlockConf G (Nf := Nf) (Nc := Nc) U)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma mixWeight_pos (s : G → ℝ) (u τ : ℝ) (U : Link4D Nf → G) :
    0 < mixWeight G Nc s u τ U :=
  Real.exp_pos _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The exponential of the energy of a leg times the weight at its start is the weight at its
    end. -/
lemma exp_mixEnergy_mul_mixWeight (s : G → ℝ) (u τ du dτ : ℝ) (U : Link4D Nf → G) :
    Real.exp (mixEnergy G Nc s du dτ U) * mixWeight G Nc s u τ U =
      mixWeight G Nc s (u + du) (τ + dτ) U := by
  unfold mixEnergy mixWeight wilsonAction4D
  rw [← Real.exp_add]
  congr 1
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- With the setting `0` on the fine squares the weight is the coarse weight read on the fine
    box. -/
lemma mixWeight_zero_right (s : G → ℝ) (u : ℝ) (U : Link4D Nf → G) :
    mixWeight G Nc s u 0 U = coarseRead G Nc s u U := by
  unfold mixWeight coarseRead wilsonBoltzmann4D wilsonAction4D
  rw [zero_mul, zero_add]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- With the setting `0` on the coarse squares the weight is Wilson's weight of the fine
    box. -/
lemma mixWeight_zero_left (s : G → ℝ) (τ : ℝ) (U : Link4D Nf → G) :
    mixWeight G Nc s 0 τ U = wilsonBoltzmann4D s τ U := by
  unfold mixWeight wilsonBoltzmann4D wilsonAction4D
  rw [zero_mul, add_zero]

lemma continuous_mixEnergy {s : G → ℝ} (hs : Continuous s) (du dτ : ℝ) :
    Continuous (mixEnergy G Nc (Nf := Nf) s du dτ) := by
  have h : Continuous fun U : Link4D Nf → G ↦
      wilsonAction4D s dτ U + wilsonAction4D s du (pathBlockConf G (Nf := Nf) (Nc := Nc) U) :=
    (continuous_wilsonAction4D_eff G hs dτ).add
      ((continuous_wilsonAction4D_eff G hs du).comp (continuous_pathBlockConf G))
  exact h

lemma continuous_mixWeight {s : G → ℝ} (hs : Continuous s) (u τ : ℝ) :
    Continuous (mixWeight G Nc (Nf := Nf) s u τ) := by
  have h : Continuous fun U : Link4D Nf → G ↦ Real.exp
      (wilsonAction4D s τ U + wilsonAction4D s u (pathBlockConf G (Nf := Nf) (Nc := Nc) U)) :=
    Real.continuous_exp.comp ((continuous_wilsonAction4D_eff G hs τ).add
      ((continuous_wilsonAction4D_eff G hs u).comp (continuous_pathBlockConf G)))
  exact h

end Mix

section MixIntegral

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- The total of the weight of the two settings is positive. -/
lemma integral_mixWeight_pos {s : G → ℝ} (hs : Continuous s) (u τ : ℝ) :
    0 < ∫ U : Link4D Nf → G, mixWeight G Nc s u τ U ∂(linkHaar4D G Nf) := by
  have hint : Integrable (fun U : Link4D Nf → G ↦ Real.exp
      (wilsonAction4D s τ U + wilsonAction4D s u (pathBlockConf G (Nf := Nf) (Nc := Nc) U)))
      (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (continuous_mixWeight G Nc hs u τ)
  exact integral_exp_pos hint

end MixIntegral

/-! ## Part 3. The step along a path -/

section Step

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A segment of the plane of the two settings is a leg of a path.** A path that ends at the
    pair of the weights of the settings `(u, τ)` on the two fine boxes of the side `2N` goes on
    to the pair of the settings `(u + du, τ + dτ)`, with the rate of that segment added. -/
theorem weightPath_mix_leg {s : G → ℝ} (hs : Continuous s) (N : ℕ) [NeZero N]
    {Ph : (Link4D (boxHalf4D (2 * N)) → G) → ℝ} {Pf : (Link4D (boxFull4D (2 * N)) → G) → ℝ}
    {κ κ' u τ du dτ : ℝ}
    (hpath : WeightPath G Ph Pf κ
      (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s u τ)
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s u τ))
    (hκ' : 0 ≤ κ')
    (hleg : LegRate G (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s u τ)
      (mixEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s du dτ)
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s u τ)
      (mixEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s du dτ) κ') :
    WeightPath G Ph Pf (κ + κ')
      (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s (u + du) (τ + dτ))
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s (u + du) (τ + dτ)) :=
  WeightPath.leg hpath (continuous_mixWeight G (boxHalf4D N) hs u τ)
    (continuous_mixEnergy G (boxHalf4D N) hs du dτ)
    (fun V ↦ (mixWeight_pos G (boxHalf4D N) s u τ V).le)
    (integral_mixWeight_pos G (boxHalf4D N) hs u τ)
    (continuous_mixWeight G (boxFull4D N) hs u τ)
    (continuous_mixEnergy G (boxFull4D N) hs du dτ)
    (fun V ↦ (mixWeight_pos G (boxFull4D N) s u τ V).le)
    (integral_mixWeight_pos G (boxFull4D N) hs u τ)
    (fun V ↦ exp_mixEnergy_mul_mixWeight G (boxHalf4D N) s u τ du dτ V)
    (fun V ↦ exp_mixEnergy_mul_mixWeight G (boxFull4D N) s u τ du dτ V) hκ' hleg

/-- **The step along a path, as one statement.** A broken path of weights of a rate `κ` with
    `exp κ ≤ 2 ^ j + 1`, from the pair of the coarse weights at `b` read on the two fine boxes
    of the side `2N` to the pair of Wilson's weights of those boxes at `β`. -/
def ReadPathStep (s : G → ℝ) (b β : ℝ) (j N : ℕ) [NeZero N] : Prop :=
  ∃ κ : ℝ, Real.exp κ ≤ 2 ^ j + 1 ∧
    WeightPath G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
      (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b) κ
      (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
      (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ)

/-- The weights and the energies of the two boxes along the read tilt: they are continuous,
    the weights are nonnegative, and their integrals are positive. -/
private lemma read_pair_facts {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ) [NeZero N] :
    Continuous (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b) ∧
      Continuous (readEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b β) ∧
      (∀ U, 0 ≤ coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b U) ∧
      (0 < ∫ U, coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b U
        ∂(linkHaar4D G (boxHalf4D (2 * N)))) ∧
      Continuous (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b) ∧
      Continuous (readEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b β) ∧
      (∀ U, 0 ≤ coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b U) ∧
      (0 < ∫ U, coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b U
        ∂(linkHaar4D G (boxFull4D (2 * N)))) := by
  refine ⟨continuous_coarseRead G (boxHalf4D N) hs b,
    continuous_readEnergy G (boxHalf4D N) hs b β,
    fun U ↦ (coarseRead_pos G (boxHalf4D N) s b U).le, ?_,
    continuous_coarseRead G (boxFull4D N) hs b,
    continuous_readEnergy G (boxFull4D N) hs b β,
    fun U ↦ (coarseRead_pos G (boxFull4D N) s b U).le, ?_⟩
  · rw [integral_coarseRead G (boxHalf4D N) (boxHalf4D_double_eq N) hs b]
    exact wilsonPartition4D_pos G hs b (boxHalf4D N)
  · rw [integral_coarseRead G (boxFull4D N) (boxFull4D_double_eq N) hs b]
    exact wilsonPartition4D_pos G hs b (boxFull4D N)

/-- **The straight tilt is the path of one leg.** The statement `ReadShiftStep` gives the
    statement `ReadPathStep`. -/
theorem readPathStep_of_readShiftStep {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (j N : ℕ)
    [NeZero N] (h : ReadShiftStep G s b β j N) : ReadPathStep G s b β j N := by
  obtain ⟨κ, hκ0, hκJ, hrel⟩ := h
  have hpow : (0 : ℝ) < 2 ^ j + 1 := by positivity
  have hκ'e : Real.exp (Real.log ((2 : ℝ) ^ j + 1)) = 2 ^ j + 1 := Real.exp_log hpow
  have hκlt : κ < Real.log ((2 : ℝ) ^ j + 1) := by
    apply Real.exp_lt_exp.mp
    rw [hκ'e]
    exact hκJ
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := read_pair_facts G hs b β N
  have hleg : LegRate G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
      (readEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b β)
      (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b)
      (readEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b β)
      (Real.log ((2 : ℝ) ^ j + 1)) :=
    ⟨κ, hκlt, fun t ht hpos hsm ↦ hrel t ht hpos hsm⟩
  have hp := WeightPath.leg WeightPath.refl hCh hXh hCh0 hZh hCf hXf hCf0 hZf
    (fun V ↦ exp_readEnergy_mul_coarseRead G (boxHalf4D N) s b β V)
    (fun V ↦ exp_readEnergy_mul_coarseRead G (boxFull4D N) s b β V)
    (le_trans hκ0 hκlt.le) hleg
  rw [zero_add] at hp
  exact ⟨Real.log ((2 : ℝ) ^ j + 1), hκ'e.le, hp⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- **A path in the plane of the two settings is a path of the step.** A path from the pair of
    the settings `(b, 0)` to the pair of the settings `(0, β)`, of a rate `κ` with
    `exp κ ≤ 2 ^ j + 1`, gives the statement `ReadPathStep`. -/
theorem readPathStep_of_mix_path {s : G → ℝ} (b β : ℝ) (j N : ℕ) [NeZero N] {κ : ℝ}
    (hκ : Real.exp κ ≤ 2 ^ j + 1)
    (hpath : WeightPath G (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b 0)
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b 0) κ
      (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s 0 β)
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s 0 β)) :
    ReadPathStep G s b β j N := by
  have e1 : mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b 0 =
      coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b :=
    funext fun U ↦ mixWeight_zero_right G (boxHalf4D N) s b U
  have e2 : mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b 0 =
      coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b :=
    funext fun U ↦ mixWeight_zero_right G (boxFull4D N) s b U
  have e3 : mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s 0 β =
      wilsonBoltzmann4D s β :=
    funext fun U ↦ mixWeight_zero_left G (boxHalf4D N) s β U
  have e4 : mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s 0 β =
      wilsonBoltzmann4D s β :=
    funext fun U ↦ mixWeight_zero_left G (boxFull4D N) s β U
  rw [e1, e2, e3, e4] at hpath
  exact ⟨κ, hκ, hpath⟩

variable {G}

/-- **The step from a path.** For `b, β ≥ 0`: if the box of the side `N` at `b` is at most
    `deepBar (j + 1)` and `ReadPathStep G s b β j N` holds, the box of the side `2N` at `β` is at
    most `1/45`. -/
theorem swapDefect4D_le_of_readPathStep {s : G → ℝ} (hs : Continuous s) {b β : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (j N : ℕ) [NeZero N]
    (hcold : swapDefect4D G s b N ≤ deepBar (j + 1)) (h : ReadPathStep G s b β j N) :
    swapDefect4D G s β (2 * N) ≤ 1 / 45 := by
  obtain ⟨κ, hκJ, hpath⟩ := h
  have hd0 := deepBar_pos (j + 1)
  have hd1 : deepBar (j + 1) < 1 := by
    have := deepBar_le (j + 1)
    linarith
  have hbud : deepBar (j + 1) ^ Real.exp (-κ) ≤ 1 / 46 := deepBar_succ_rpow_le j hκJ
  have e0 : pairDefect G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
      (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b) = swapDefect4D G s b N := by
    unfold pairDefect
    rw [integral_coarseRead G (boxHalf4D N) (boxHalf4D_double_eq N) hs b,
      integral_coarseRead G (boxFull4D N) (boxFull4D_double_eq N) hs b]
    exact (swapDefect4D_eq_logs (G := G) s hb N).symm
  have e1 : pairDefect G (wilsonBoltzmann4D s β : (Link4D (boxHalf4D (2 * N)) → G) → ℝ)
      (wilsonBoltzmann4D s β : (Link4D (boxFull4D (2 * N)) → G) → ℝ) =
      swapDefect4D G s β (2 * N) :=
    (swapDefect4D_eq_logs (G := G) s hβ (2 * N)).symm
  have hc : 1 - Real.exp (-pairDefect G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
      (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b)) ≤ deepBar (j + 1) := by
    rw [e0]
    have := Real.add_one_le_exp (-swapDefect4D G s b N)
    linarith
  have key := one_sub_exp_neg_pairDefect_le_rpow_of_weightPath G hpath hd0 hd1 hc hbud
  rw [e1] at key
  exact le_of_one_sub_exp_neg_le_one_div_46 (le_trans key hbud)

end Step

/-! ## Part 4. The gap -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The half side of the step of the stage `k` at the base side `13728` is positive. -/
private lemma stage_half_side_pos (J : ℕ → ℕ) (k : ℕ) :
    0 < 2 ^ J k * (32 * stageSide J 13728 k) :=
  Nat.mul_pos (pow_pos (by norm_num) _)
    (Nat.mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_stageSide J 13728 k)))

/-- **The three conclusions from a broken path of weights, asked at one box at each stage.**
    Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side, `a_UV > 0` a
    spacing, `b` a schedule of couplings `b k ≥ 0` that starts in `[0, dobrushinColdCeiling d]`
    and is unbounded above, and `J k` any depths. Suppose that at every stage `k`, with
    `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the boxes of the sides `K` and `2K` at `b k`
    read at most `deepBar (J k)` and `deepBar (J k + 1)`, the statement `ReadPathStep` holds from
    `b k` to `b (k + 1)` at the side `2K` and the depth `J k`. Then cold boxes exist at unbounded
    couplings, the datum of the time-slice fields along the last cold couplings of the base has
    the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_readPathStep_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      ReadPathStep G L.carrier.wilsonPlaq (b k) (b (k + 1)) (J k)
        (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_half_side_pos J k
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have hT := hstep k hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  exact swapDefect4D_le_of_readPathStep hs (hbpos k) (hbpos (k + 1)) (J k)
    (2 * (2 ^ J k * (32 * stageSide J 13728 k))) hcold hT

end Simple

end

end Aperanton.StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D
