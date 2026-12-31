/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
/-!
# Rough plaquettes of SU(2) stay rare at every outside after any number of block steps

Namespace `Aperanton.RoughPlaquettesOfSU2StayRareAtEveryOutsideAfterAnyNumberOfBlockSteps4D`.

## What it binds

`su2_rough_chance_le` (root 2927): a rough plaquette of Wilson's law of SU(2) is rare at every
outside of a fixed ball, also under a further factor; `coarseWeight`, `HoldsCorners`,
`su2_rough_coarse_chance_of_fine` (the module
`ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D`): the weight of the coarse
field after one block step with frames drawn at random, and the passage of the rareness through one
step; `frameDensity_le_exp_mul`, `frameKer_gauge` (the module
`ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D`): how little the density of the
step sees of a small ball, and its covariance; `stepSetCondExpectW` at sharpness zero (root 2803).
`weightAfter L β m a j N`, made here, is THE WEIGHT AFTER `j` BLOCK STEPS of side `L` over Wilson's
weight at the coupling `β`: a weight on the torus with sides `N`, the finest torus having the sides
`L ^ j N`; step `i` has the sharpness `m i` of its frames and `a i` of its links.

## What it proves

1. `mean_factor_le`: a positive factor of the weight that moves by at most `exp b` with the free
   links raises the conditional mean of a function between zero and one by at most `exp b`.
2. `holdsCorners_of_ball`: a set that holds the ball of radius two round a plaquette holds all links
   with an end at one of its corners.
3. THE WEIGHTS OF THE LEVELS. `continuous_weightAfter`, `weightAfter_pos`; `integral_weightAfter`:
   the partition function after any number of steps is Wilson's on the finest torus;
   `coarseWeight_gauge`: the weight of the coarse field is invariant under gauge transformations,
   over any fine weight.
4. `RareRoughAt F δ R κ`: under the family `F` of weights, on every torus with sides above `2 R`,
   for every plaquette, every set of free links that holds its ball of radius `R`, EVERY VALUE of
   the other links and every further factor that moves by at most `exp b` over the ball, the chance
   of a defect of at least `δ` is at most `κ exp b`. `rareRoughAt_wilson`: Wilson's weights have it
   with `κ = C exp (-β δ / 4)`. `rareRoughAt_next`: ONE MORE STEP keeps it, with the radius
   `max R 2` and the number
   `C (exp (-a t ^ 2 / 128) + exp (-m (t L) ^ 2 / 2 ^ 22) + κ exp (C (m + a)))`.
5. `su2_rough_rare_after_steps`: ROUGH PLAQUETTES STAY RARE. For every side `L`, every number `J` of
   steps and every `t > 0` there are positive slopes `μ j`, `α j`, a radius `R` and numbers `C`,
   `c > 0` such that at EVERY coupling `β ≥ 0`, with the sharpnesses `μ j β`, `α j β`, the chance of
   a defect of at least `t ^ 2` after `J` steps is at most `C exp (-c β)` on every torus with sides
   above `2 R`, at every outside of the ball of radius `R`. `su2_rough_chance_after_steps_le`: so it
   is below every given `ε > 0` from a coupling `β₀` on, uniformly in the torus, in the plaquette
   and in the outside.

## The proof

The further factor in `RareRoughAt` is what makes the induction run. The density of the next step is
such a factor: for all values of the frames and of the coarse field a change of the fine links of a
ball moves it by at most `exp (C (m + a))`. So the rareness at a level, read with this factor, is
the premise of the passage to the next level. The slopes are chosen from the finest step on, each
small against the exponent of the level below it.

## The row

Root 2927 is the case of zero steps. Here the statement stands for the weights of the levels that
block steps make from Wilson's law, with the number of steps fixed.

## The constants at the values the hypotheses force

`C`, `c`, `R` and the slopes read `L`, `J` and `t`; the torus, the coupling and the outside are free
of them. The threshold of a level is `t / (2 ^ 18 L ^ 2)` at the level below. AGAINST THE QUANTITY
IT STANDS BESIDE: at `J = 1`, `L = 2`, `t = 1` the exponent of Wilson's level is
`(2 ^ (-20)) ^ 2 / 4 = 2 ^ (-42)`, so `c` is below this and `β₀` is above `2 ^ 42`. It is a
statement on large couplings.

## The controls

At `J = 0` item 5 is the statement of root 2927 for the factor one. The forged claim leaves out that
the free links hold the ball: at the empty set the chance is one if the held field has the plaquette
rough.

## The field it works towards

The statement on rough places of the levels (the recursion for (q) of section 11.12 of the page
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`),
here for any fixed number of steps above Wilson's law, for the orders of the annulus means (root
2371) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`quotient_factor_le`; `mean_true_eq`; `mean_factor_le`; `shift_injective`; `single_bounds`;
`corner_under`; `holdsCorners_of_ball`; `finer`; `WeightFamily`; `wilsonFamily`; `nextFamily`;
`weightAfter`; `weightAfter_congr`; `continuous_weightAfter`; `weightAfter_pos`;
`integral_coarseWeight`; `finest`; `finest_eq`; `integral_weightAfter`; `coarseWeight_gauge`;
`ind_le_one`; `RareRoughAt`; `rareRoughAt_mono`; `rareRoughAt_wilson`; `frameDensity_ball_le`;
`rareRoughAt_next`; `su2_rough_rare_after_steps`; `su2_rough_chance_after_steps_le`.

## The domain of the statements

SU(2) with the trace of its fundamental representation; every side `L ≥ 1` of the blocks, every
number `J` of steps, every coupling `β ≥ 0`; every torus of four dimensions with sides above `2 R`.
-/

set_option autoImplicit false

namespace Aperanton.RoughPlaquettesOfSU2StayRareAtEveryOutsideAfterAnyNumberOfBlockSteps4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_neg)
open Aperanton.OneRungFourPointRatioEnlargement4D (continuous_patchLinks_pair)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (stepSetCondExpectW_zero)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_true_eq)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (weightCondFluctExpect)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D (stapledBlockKer_zero)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink InnerOf under
  under_zero under_add_single ballLink_mono card_ballLink_le setMean_le_of_inner)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (su2_rough_chance_le)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The mean over a set of links, and a factor on these links -/

section Means

/-- A positive factor that moves by at most `exp b` moves the mean of a function between zero and
    one, under a positive weight, by at most the factor `exp b`. -/
theorem quotient_factor_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {w k g : Y → ℝ}
    (hw : Continuous w) (hw0 : ∀ y, 0 < w y) (hk : Continuous k) (hk0 : ∀ y, 0 < k y)
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) {b : ℝ}
    (hb : ∀ y y', k y ≤ Real.exp b * k y') :
    (∫ y, w y * k y * g y ∂ν) / ∫ y, w y * k y ∂ν ≤
      Real.exp b * ((∫ y, w y * g y ∂ν) / ∫ y, w y ∂ν) := by
  have hbound : ∀ f : Y → ℝ, Continuous f → ∃ K : ℝ, ∀ y, |f y| ≤ K := by
    intro f hf
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨K, fun y ↦ by
      rw [← Real.norm_eq_abs]
      exact hK y (Set.mem_univ y)⟩
  have hmul : ∀ f : Y → ℝ, Continuous f → Integrable (fun y ↦ f y * g y) ν := by
    intro f hf
    obtain ⟨K, hK⟩ := hbound f hf
    refine integrable_bdd (hf.measurable.mul hg) (B := K) fun y ↦ ?_
    rw [abs_mul, abs_of_nonneg (hg0 y)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg1 y)).trans (hK y)
  have i₁ := hmul (fun y ↦ w y * k y) (hw.mul hk)
  have i₂ := hmul w hw
  have i₃ : Integrable w ν := integrable_cont hw
  have i₄ : Integrable (fun y ↦ w y * k y) ν := integrable_cont (hw.mul hk)
  have z₃ : 0 < ∫ y, w y ∂ν := integral_pos_cont hw hw0
  have z₄ : 0 < ∫ y, w y * k y ∂ν := integral_pos_cont (hw.mul hk) fun y ↦ mul_pos (hw0 y) (hk0 y)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∫ y, w y * k y * g y ∂ν := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ y, w y * g y ∂ν := ⟨_, rfl⟩
  have h1 : ∀ y', X ≤ Real.exp b * k y' * I := by
    intro y'
    rw [hX, hI, ← integral_const_mul]
    refine integral_mono i₁ (i₂.const_mul _) fun y ↦ ?_
    calc w y * k y * g y = w y * g y * k y := by ring
      _ ≤ w y * g y * (Real.exp b * k y') :=
          mul_le_mul_of_nonneg_left (hb y y') (mul_nonneg (hw0 y).le (hg0 y))
      _ = Real.exp b * k y' * (w y * g y) := by ring
  have h2 : X * ∫ y, w y ∂ν ≤ Real.exp b * I * ∫ y, w y * k y ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (i₃.const_mul X) (i₄.const_mul _) fun y ↦ ?_
    calc X * w y ≤ Real.exp b * k y * I * w y := mul_le_mul_of_nonneg_right (h1 y) (hw0 y).le
      _ = Real.exp b * I * (w y * k y) := by ring
  rw [← hX, ← hI, ← mul_div_assoc, div_le_div_iff₀ z₄ z₃]
  exact h2

variable {N Nx : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (Nx μ)]

/-- The mean over all links is the quotient of two integrals over the whole field. -/
theorem mean_true_eq (W F : (Link4D N → SU2Group) → ℝ) (Vx : Link4D Nx → SU2Group)
    (U : Link4D N → SU2Group) :
    stepSetCondExpectW SU2Group (Nf := N) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0 W (fun _ ↦ True) F Vx U =
      (∫ U', W U' * F U' ∂linkHaar4D SU2Group N) / ∫ U', W U' ∂linkHaar4D SU2Group N := by
  rw [stepSetCondExpectW_true_eq SU2Group continuous_const]
  unfold weightCondFluctExpect stepStapledWeight
  simp only [stapledBlockKer_zero, one_mul]

/-- **(1) `mean_factor_le`.** A positive factor that moves by at most `exp b` when the links of a
    set are changed moves the mean over this set, at every outside, of a function between zero and
    one by at most the factor `exp b`. -/
theorem mean_factor_le {W h f : (Link4D N → SU2Group) → ℝ} (hW : Continuous W)
    (hWpos : ∀ U, 0 < W U) (hh : Continuous h) (hpos : ∀ U, 0 < h U) (hfm : Measurable f)
    (hf0 : ∀ U, 0 ≤ f U) (hf1 : ∀ U, f U ≤ 1) (S : Link4D N → Prop) [DecidablePred S] {b : ℝ}
    (hb : ∀ U₁ U₂ : Link4D N → SU2Group, (∀ e, ¬ S e → U₁ e = U₂ e) →
      h U₁ ≤ Real.exp b * h U₂) (Vx : Link4D Nx → SU2Group) (U : Link4D N → SU2Group) :
    stepSetCondExpectW SU2Group (Nf := N) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ W U' * h U') S f Vx U ≤
      Real.exp b * stepSetCondExpectW SU2Group (Nf := N) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
        W S f Vx U := by
  have hpatch : Continuous fun v : Subtype S → SU2Group ↦ patchLinks S v U := by
    have c1 : Continuous fun v : Subtype S → SU2Group ↦ (U, v) :=
      continuous_const.prodMk continuous_id
    have c2 := (continuous_patchLinks_pair SU2Group S).comp c1
    exact c2
  rw [stepSetCondExpectW_zero SU2Group continuous_const,
    stepSetCondExpectW_zero SU2Group continuous_const]
  exact quotient_factor_le (ν := Measure.pi fun _ : Subtype S ↦ probHaar SU2Group)
    (w := fun v ↦ W (patchLinks S v U)) (k := fun v ↦ h (patchLinks S v U))
    (g := fun v ↦ f (patchLinks S v U)) (hW.comp hpatch) (fun v ↦ hWpos _) (hh.comp hpatch)
    (fun v ↦ hpos _) (hfm.comp hpatch.measurable) (fun v ↦ hf0 _) (fun v ↦ hf1 _)
    fun v v' ↦ hb _ _ fun e he ↦ by rw [patchLinks_of_neg S v U he, patchLinks_of_neg S v' U he]

end Means

/-! ## Section 2. The links at the corners of a plaquette lie in a ball -/

section Ball

variable {N : Fin 4 → ℕ}

theorem shift_injective (μ : Fin 4) {x x' : Site4D N} (h : shiftSite4D x μ = shiftSite4D x' μ) :
    x = x' := by
  funext ν
  have h1 := congrFun h ν
  unfold shiftSite4D at h1
  by_cases hν : ν = μ
  · subst hν
    rw [Function.update_self, Function.update_self] at h1
    exact add_right_cancel h1
  · rw [Function.update_of_ne hν, Function.update_of_ne hν] at h1
    exact h1

theorem single_bounds (i ν : Fin 4) :
    0 ≤ (Pi.single i 1 : Fin 4 → ℤ) ν ∧ (Pi.single i 1 : Fin 4 → ℤ) ν ≤ 1 := by
  by_cases h : ν = i
  · rw [h, Pi.single_eq_same]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [Pi.single_eq_of_ne h]
    exact ⟨le_rfl, zero_le_one⟩

/-- Every corner of a plaquette lies under a point of `ℤ⁴` with coordinates zero and one. -/
theorem corner_under (P : Plaquette4D N) (j : Fin 4) :
    ∃ y : Fin 4 → ℤ, (∀ ν, 0 ≤ y ν ∧ y ν ≤ 1) ∧ under P.1 y = cornerOf P j := by
  have h0 : under P.1 0 = cornerOf P 0 := under_zero P.1
  have h1 : under P.1 (0 + Pi.single P.2.1.1 1) = cornerOf P 1 := by
    rw [under_add_single, under_zero]
    rfl
  have h2 : under P.1 (0 + Pi.single P.2.1.1 1 + Pi.single P.2.1.2 1) = cornerOf P 2 := by
    rw [under_add_single, under_add_single, under_zero]
    rfl
  have h3 : under P.1 (0 + Pi.single P.2.1.2 1) = cornerOf P 3 := by
    rw [under_add_single, under_zero]
    rfl
  fin_cases j
  · exact ⟨0, fun ν ↦ ⟨le_rfl, zero_le_one⟩, h0⟩
  · refine ⟨_, fun ν ↦ ?_, h1⟩
    rw [zero_add]
    exact single_bounds _ ν
  · refine ⟨_, fun ν ↦ ?_, h2⟩
    rw [zero_add, Pi.add_apply]
    have hne : P.2.1.1 ≠ P.2.1.2 := (P.2.2).ne
    by_cases h : ν = P.2.1.1
    · rw [h, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [Pi.single_eq_of_ne h, zero_add]
      exact single_bounds _ ν
  · refine ⟨_, fun ν ↦ ?_, h3⟩
    rw [zero_add]
    exact single_bounds _ ν

/-- **(2) `holdsCorners_of_ball`.** A set that holds the ball of radius two round a plaquette holds
    every link with an end at one of its corners. -/
theorem holdsCorners_of_ball (P : Plaquette4D N) {T : Link4D N → Prop} {R : ℕ} (hR : 2 ≤ R)
    (hT : ∀ e, BallLink P.1 R e → T e) : HoldsCorners P T := by
  intro j ℓ h
  obtain ⟨y, hy, hyc⟩ := corner_under P j
  refine hT ℓ (ballLink_mono hR ?_)
  rcases h with h | h
  · refine ⟨y, ⟨?_, ?_, fun ν _ ↦ ⟨?_, ?_⟩⟩, hyc.trans h.symm⟩
    · have h1 := (hy ℓ.2).1
      omega
    · have h1 := (hy ℓ.2).2
      omega
    · have h1 := (hy ν).1
      omega
    · have h1 := (hy ν).2
      omega
  · obtain ⟨z, hz⟩ : ∃ z : Fin 4 → ℤ, z = y - Pi.single ℓ.2 1 := ⟨_, rfl⟩
    have hzb : ∀ ν, -1 ≤ z ν ∧ z ν ≤ 1 := by
      intro ν
      have h1 := hy ν
      have h2 := single_bounds ℓ.2 ν
      have h3 : z ν = y ν - (Pi.single ℓ.2 1 : Fin 4 → ℤ) ν := by
        rw [hz]
        rfl
      constructor <;> omega
    refine ⟨z, ⟨?_, ?_, fun ν _ ↦ ⟨?_, ?_⟩⟩, shift_injective ℓ.2 ?_⟩
    · have h1 := (hzb ℓ.2).1
      omega
    · have h1 := (hzb ℓ.2).2
      omega
    · have h1 := (hzb ν).1
      omega
    · have h1 := (hzb ν).2
      omega
    · rw [← under_add_single, hz, sub_add_cancel, h]
      exact hyc

end Ball

/-! ## Section 3. The weights of all tori after some block steps -/

section Weights

/-- **(3) `finer`.** The sides of the torus one step below. -/
def finer (L : ℕ) (N : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ ↦ L * N μ

instance instNeZeroFiner (L : ℕ) [NeZero L] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (μ : Fin 4) :
    NeZero (finer L N μ) :=
  ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne (N μ))⟩

/-- **(3) `WeightFamily`.** One weight of the SU(2) field for every torus. -/
abbrev WeightFamily : Type :=
  ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → SU2Group) → ℝ

/-- **(3) `wilsonFamily`.** Wilson's weights at the coupling `β`. -/
def wilsonFamily (β : ℝ) : WeightFamily := fun _ _ ↦ wilsonBoltzmann4D χ β

/-- **(3) `nextFamily`.** The weights of the coarse field of one more step of side `L` with random
    frames, at the sharpnesses `m` of the frames and `a` of the links. -/
def nextFamily (L : ℕ) [NeZero L] (m a : ℝ) (F : WeightFamily) : WeightFamily := fun N _ ↦
  coarseWeight (Nf := finer L N) (cubeLinks L) m a L (blockWeight L) (F (finer L N))

/-- **(3) `weightAfter`.** THE WEIGHT AFTER `j` BLOCK STEPS of side `L` with random frames over
    Wilson's weight at the coupling `β`, the step `i` at the sharpnesses `m i` and `a i`. -/
def weightAfter (L : ℕ) [NeZero L] (β : ℝ) (m a : ℕ → ℝ) : ℕ → WeightFamily
  | 0 => wilsonFamily β
  | j + 1 => nextFamily L (m j) (a j) (weightAfter L β m a j)

theorem weightAfter_congr (L : ℕ) [NeZero L] (β : ℝ) {m m' a a' : ℕ → ℝ} (j : ℕ)
    (hm : ∀ i, i < j → m i = m' i) (ha : ∀ i, i < j → a i = a' i) :
    weightAfter L β m a j = weightAfter L β m' a' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change nextFamily L (m j) (a j) (weightAfter L β m a j) =
      nextFamily L (m' j) (a' j) (weightAfter L β m' a' j)
    rw [hm j (Nat.lt_add_one j), ha j (Nat.lt_add_one j),
      ih (fun i hi ↦ hm i (Nat.lt_add_right 1 hi)) fun i hi ↦ ha i (Nat.lt_add_right 1 hi)]

theorem continuous_weightAfter (L : ℕ) [NeZero L] (β : ℝ) (m a : ℕ → ℝ) (j : ℕ) :
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], Continuous (weightAfter L β m a j N) := by
  induction j with
  | zero =>
    intro N _
    exact continuous_wilsonBoltzmann4D SU2Group (continuous_charPlaq SU2Group su2FundRep) β
  | succ j ih =>
    intro N _
    exact continuous_coarseWeight (cubeLinks L) (m j) (a j) L (blockWeight L) (ih (finer L N))

theorem weightAfter_pos (L : ℕ) [NeZero L] (β : ℝ) (m a : ℕ → ℝ) (j : ℕ) :
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (U : Link4D N → SU2Group),
      0 < weightAfter L β m a j N U := by
  induction j with
  | zero =>
    intro N _ U
    exact wilsonBoltzmann4D_pos _ β U
  | succ j ih =>
    intro N _ U
    exact coarseWeight_pos (cubeLinks L) (m j) (a j) L (blockWeight L)
      (continuous_weightAfter L β m a j (finer L N)) (ih (finer L N)) U

/-- **(3) `integral_coarseWeight`.** A STEP KEEPS THE PARTITION FUNCTION: the integral of the weight
    of the coarse field is that of the fine field. -/
theorem integral_coarseWeight {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    {W : (Link4D Nf → SU2Group) → ℝ} (hW : Continuous W) :
    ∫ V, coarseWeight B m a L w W V ∂linkHaar4D SU2Group Nc =
      ∫ U, W U ∂linkHaar4D SU2Group Nf := by
  have h1 := integrable_cont (ν := (linkHaar4D SU2Group Nc).prod (linkHaar4D SU2Group Nf))
    (continuous_mul_frameKer B m a L w hW)
  have h2 := integral_integral_swap (μ := linkHaar4D SU2Group Nc) (ν := linkHaar4D SU2Group Nf)
    (f := fun (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group) ↦
      W U * frameKer χ B m a L w U V) h1
  have h3 : ∀ U : Link4D Nf → SU2Group,
      ∫ V, W U * frameKer χ B m a L w U V ∂linkHaar4D SU2Group Nc = W U := fun U ↦ by
    rw [integral_const_mul, integral_frameKer (continuous_charPlaq SU2Group su2FundRep), mul_one]
  simp only [h3] at h2
  exact h2

/-- **(3) `finest`.** The sides of the torus `j` steps below. -/
def finest (L : ℕ) : ℕ → (Fin 4 → ℕ) → Fin 4 → ℕ
  | 0, N => N
  | j + 1, N => finest L j (finer L N)

theorem finest_eq (L : ℕ) (j : ℕ) (N : Fin 4 → ℕ) (μ : Fin 4) : finest L j N μ = L ^ j * N μ := by
  induction j generalizing N with
  | zero => exact (by rw [pow_zero, one_mul] : N μ = L ^ 0 * N μ)
  | succ j ih =>
    have h1 : finest L j (finer L N) μ = L ^ j * (L * N μ) := ih (finer L N)
    have h2 : L ^ (j + 1) * N μ = L ^ j * (L * N μ) := by rw [pow_succ, mul_assoc]
    exact h1.trans h2.symm

instance instNeZeroFinest (L : ℕ) [NeZero L] (j : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (μ : Fin 4) : NeZero (finest L j N μ) :=
  ⟨by
    rw [finest_eq]
    exact Nat.mul_ne_zero (pow_ne_zero j (NeZero.ne L)) (NeZero.ne (N μ))⟩

/-- **(3) `integral_weightAfter`.** The partition function after any number of steps is Wilson's on
    the finest torus. -/
theorem integral_weightAfter (L : ℕ) [NeZero L] (β : ℝ) (m a : ℕ → ℝ) (j : ℕ) :
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∫ V, weightAfter L β m a j N V ∂linkHaar4D SU2Group N =
        ∫ U, wilsonBoltzmann4D χ β U ∂linkHaar4D SU2Group (finest L j N) := by
  induction j with
  | zero =>
    intro N _
    rfl
  | succ j ih =>
    intro N _
    exact (integral_coarseWeight (cubeLinks L) (m j) (a j) L (blockWeight L)
      (continuous_weightAfter L β m a j (finer L N))).trans (ih (finer L N))

/-- **(3) `coarseWeight_gauge`.** The weight of the coarse field of a step is the same after every
    change of gauge of the coarse field, over any weight of the fine field. -/
theorem coarseWeight_gauge {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (W : (Link4D Nf → SU2Group) → ℝ) (k : Site4D Nc → SU2Group) (V : Link4D Nc → SU2Group) :
    coarseWeight B m a L w W (gaugeTransform4D k V) = coarseWeight B m a L w W V := by
  have h1 : ∀ U : Link4D Nf → SU2Group, gaugeTransform4D (fun _ ↦ 1) U = U := fun U ↦ by
    funext e
    simp only [gaugeTransform4D, one_mul, inv_one, mul_one]
  have h2 : ∀ U : Link4D Nf → SU2Group, frameKer χ B m a L w U (gaugeTransform4D k V) =
      frameKer χ B m a L w U V := fun U ↦ by
    have h3 := frameKer_gauge (continuous_charPlaq SU2Group su2FundRep)
      (charPlaq_conj SU2Group su2FundRep) B m a L w (fun _ ↦ 1) k U V
    rw [h1] at h3
    exact h3
  unfold coarseWeight
  simp only [h2]

end Weights

/-! ## Section 4. Rough plaquettes at every outside, and one more step -/

section Rare

theorem ind_le_one {Y : Type*} (S : Set Y) (y : Y) : S.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    exact zero_le_one

/-- **(4) `RareRoughAt`.** ROUGH PLAQUETTES ARE RARE AT EVERY OUTSIDE under a family `F` of weights,
    at the threshold `δ`, with the radius `R` and the number `κ`: on every torus with sides above
    `2 R`, for every plaquette `p`, every set `T` of links that holds the ball of radius `R` round
    `p`, EVERY VALUE of the links off `T`, and every continuous positive factor `h` that a change of
    the links of the ball moves by at most `exp b`, the mean over the links of `T` under `F` times
    `h` of the event `2 - Re tr U_p ≥ δ` is at most `κ exp b`. -/
def RareRoughAt (F : WeightFamily) (δ : ℝ) (R : ℕ) (κ : ℝ) : Prop :=
  ∀ (N Nx : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (Nx μ)] (p : Plaquette4D N)
    (T : Link4D N → Prop) [DecidablePred T] (h : (Link4D N → SU2Group) → ℝ) (b : ℝ)
    (Vx : Link4D Nx → SU2Group) (U : Link4D N → SU2Group),
    (∀ μ, 2 * R < N μ) → (∀ e, BallLink p.1 R e → T e) → Continuous h → (∀ U', 0 < h U') →
    (∀ U₁ U₂ : Link4D N → SU2Group, (∀ e, ¬ BallLink p.1 R e → U₁ e = U₂ e) →
      h U₁ ≤ Real.exp b * h U₂) →
    stepSetCondExpectW SU2Group (Nf := N) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ F N U' * h U') T
        (fun U' ↦ {g : SU2Group | δ ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ))
          (plaquetteHolonomy4D U' p)) Vx U ≤ κ * Real.exp b

theorem rareRoughAt_mono {F : WeightFamily} {δ κ κ' : ℝ} {R : ℕ} (h : RareRoughAt F δ R κ)
    (hκ : κ ≤ κ') : RareRoughAt F δ R κ' := by
  intro N Nx _ _ p T _ k b Vx U hN hT hc hpos hb
  exact (h N Nx p T k b Vx U hN hT hc hpos hb).trans
    (mul_le_mul_of_nonneg_right hκ (Real.exp_pos b).le)

/-- **(4) `rareRoughAt_wilson`.** Under Wilson's weights at every coupling `β ≥ 0` rough plaquettes
    are rare at every outside, with the number `C exp (-β δ / 4)`. -/
theorem rareRoughAt_wilson {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ β : ℝ, 0 ≤ β →
      RareRoughAt (wilsonFamily β) δ R (C * Real.exp (-(β * (δ / 4)))) := by
  obtain ⟨R, C, hC, hall⟩ := su2_rough_chance_le hδ
  refine ⟨R, C, hC, fun β hβ ↦ ?_⟩
  intro N Nx _ _ p T _ h b Vx U hN hT hc hpos hb
  have h1 := hall N Nx p T h β b Vx U hN hT hc hpos hβ hb
  have h2 : C * Real.exp (b - β * (δ / 4)) =
      C * Real.exp (-(β * (δ / 4))) * Real.exp b := by
    rw [mul_assoc, ← Real.exp_add, neg_add_eq_sub]
  rw [h2] at h1
  exact h1

/-- A change of the links of a ball of the fine torus moves the density of a step by a factor that
    is free of the torus and of the side, at all frames and every coarse field. -/
theorem frameDensity_ball_le {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {L : ℕ} (hL : 0 < L) {m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (x₀ : Site4D Nf) (R : ℕ)
    {U₁ U₂ : Link4D Nf → SU2Group} (hU : ∀ e, ¬ BallLink x₀ R e → U₁ e = U₂ e)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :
    frameDensity χ (cubeLinks L) m a L (blockWeight L) U₁ r V ≤
      Real.exp (8 * 81 * ((2 * (R : ℝ)) ^ 4 * 4) * (m + a)) *
        frameDensity χ (cubeLinks L) m a L (blockWeight L) U₂ r V := by
  classical
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 := frameDensity_le_exp_mul (Nc := Nc) hs abs_su2_le (B := cubeLinks L)
    (card_cubeLinks_le L) hm ha (w := blockWeight L) (blockWeight_nonneg L)
    (fun ν z ↦ (sum_blockWeight L ν z).le) (D := Finset.univ.filter (BallLink x₀ R))
    (U₁ := U₁) (U₂ := U₂)
    (fun e he ↦ hU e fun hB ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hB⟩)) L r V
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (frameDensity_pos hs (cubeLinks L) m a L (blockWeight L) U₂ r V).le)
  have hcard : ((Finset.univ.filter (BallLink x₀ R)).card : ℝ) ≤ (2 * (R : ℝ)) ^ 4 * 4 := by
    exact_mod_cast card_ballLink_le x₀ R
  have h2 : ((L : ℝ) ^ 4)⁻¹ * L ≤ 1 := by
    have h3 : (L : ℝ) ≤ (L : ℝ) ^ 4 := le_self_pow₀ hL1 (by norm_num)
    calc ((L : ℝ) ^ 4)⁻¹ * L ≤ ((L : ℝ) ^ 4)⁻¹ * (L : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h4 : a * ((L : ℝ) ^ 4)⁻¹ * L ≤ a := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right ha h2
  have h5 : 4 * 2 * (m * ((81 : ℕ) : ℝ) + a * ((L : ℝ) ^ 4)⁻¹ * L) ≤ 8 * 81 * (m + a) := by
    push_cast
    linarith
  calc 4 * 2 * (m * ((81 : ℕ) : ℝ) + a * ((L : ℝ) ^ 4)⁻¹ * L) *
        ((Finset.univ.filter (BallLink x₀ R)).card : ℝ) ≤
        8 * 81 * (m + a) * ((2 * (R : ℝ)) ^ 4 * 4) :=
        mul_le_mul h5 hcard (Nat.cast_nonneg _) (by positivity)
    _ = 8 * 81 * ((2 * (R : ℝ)) ^ 4 * 4) * (m + a) := by ring

/-- **(4) `rareRoughAt_next`.** ONE MORE STEP. For every threshold `t`, side `L`, radius `R` and
    `δ` with `13122 L⁴ δ ≤ t² / 2²¹` there is a number `C` such that for every family `F` of
    continuous positive weights under which plaquettes with a defect of at least `δ` are rare at
    every outside with the number `κ`, and all sharpnesses `m, a ≥ 0` of the step: under the
    weights of the coarse field plaquettes with a defect of at least `t²` are rare at every outside
    with the number `C (exp (-a t² / 128) + exp (-m (t L)² / 2²²) + κ exp (C (m + a)))`. -/
theorem rareRoughAt_next {t : ℝ} (ht : 0 < t) (L : ℕ) [NeZero L] {δ : ℝ} (hδ : 0 ≤ δ)
    (hδt : 13122 * (L : ℝ) ^ 4 * δ ≤ t ^ 2 / 2 ^ 21) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : WeightFamily) (m a κ : ℝ), 0 ≤ m → 0 ≤ a → 0 ≤ κ →
      (∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], Continuous (F N)) →
      (∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (U : Link4D N → SU2Group), 0 < F N U) →
      RareRoughAt F δ R κ →
      RareRoughAt (nextFamily L m a F) (t ^ 2) (max R 2)
        (C * (Real.exp (-(a * (t ^ 2 / 128))) + Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) +
          κ * Real.exp (C * (m + a)))) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hs := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨C₀, hC₀, hstep⟩ := su2_rough_coarse_chance_of_fine ht hL
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 * 81 * ((2 * (R : ℝ)) ^ 4 * 4) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  refine ⟨C₀ + D, by linarith, ?_⟩
  intro F m a κ hm ha hκ hFc hFpos hF N Nx _ _ p T _ h b Vx U hN hT hc hpos hb
  classical
  have hR2 : 2 ≤ max R 2 := le_max_right R 2
  have hRR : R ≤ max R 2 := le_max_left R 2
  have hN4 : ∀ μ, 4 ≤ N μ := fun μ ↦ by
    have h1 := hN μ
    omega
  have hfin : ∀ μ, 2 * R < finer L N μ := fun μ ↦ by
    have h1 := hN μ
    have h2 : N μ ≤ L * N μ := Nat.le_mul_of_pos_left (N μ) hL
    change 2 * R < L * N μ
    omega
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = κ * Real.exp (D * (m + a)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact mul_nonneg hκ (Real.exp_pos _).le
  have hfine : ∀ (q : Plaquette4D (finer L N)) (r : Site4D N × Site4D (finer L N) → SU2Group)
      (V' : Link4D N → SU2Group),
      ∫ U, {U : Link4D (finer L N) → SU2Group |
          δ ≤ 2 - χ (plaquetteHolonomy4D U q)}.indicator (fun _ ↦ (1 : ℝ)) U *
            (F (finer L N) U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V')
              ∂linkHaar4D SU2Group (finer L N) ≤
        E * ∫ U, F (finer L N) U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V'
          ∂linkHaar4D SU2Group (finer L N) := by
    intro q r V'
    have hdc := continuous_frameDensity hs (cubeLinks L) m a L (blockWeight L) r V'
    have hdp := fun U' : Link4D (finer L N) → SU2Group ↦
      frameDensity_pos hs (cubeLinks L) m a L (blockWeight L) U' r V'
    have hZ : 0 < ∫ U, F (finer L N) U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V'
        ∂linkHaar4D SU2Group (finer L N) :=
      integral_pos_cont ((hFc (finer L N)).mul hdc) fun U' ↦ mul_pos (hFpos _ U') (hdp U')
    have k1 := hF (finer L N) N q (fun _ ↦ True)
      (fun U' ↦ frameDensity χ (cubeLinks L) m a L (blockWeight L) U' r V') (D * (m + a)) V'
      (fun _ ↦ 1) hfin (fun _ _ ↦ trivial) hdc hdp fun U₁ U₂ hU ↦ by
        rw [hD]
        exact frameDensity_ball_le hL hm ha q.1 R hU r V'
    have k2 := (mean_true_eq (Nx := N)
      (fun U' ↦ F (finer L N) U' * frameDensity χ (cubeLinks L) m a L (blockWeight L) U' r V')
      (fun U' ↦ {g : SU2Group | δ ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ))
        (plaquetteHolonomy4D U' q)) V' fun _ ↦ 1).symm.le.trans k1
    rw [div_le_iff₀ hZ, ← hE] at k2
    have e : ∀ U : Link4D (finer L N) → SU2Group,
        {U : Link4D (finer L N) → SU2Group | δ ≤ 2 - χ (plaquetteHolonomy4D U q)}.indicator
          (fun _ ↦ (1 : ℝ)) U *
            (F (finer L N) U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V') =
          F (finer L N) U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V' *
            {g : SU2Group | δ ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ))
              (plaquetteHolonomy4D U q) := by
      intro U
      rw [mul_comm]
      exact congrArg (fun x ↦ F (finer L N) U *
        frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V' * x) (ind_congr Iff.rfl)
    simp only [e]
    exact k2
  have hWc : Continuous (nextFamily L m a F N) :=
    continuous_coarseWeight (cubeLinks L) m a L (blockWeight L) (hFc (finer L N))
  have hWpos : ∀ V', 0 < nextFamily L m a F N V' :=
    coarseWeight_pos (cubeLinks L) m a L (blockWeight L) (hFc (finer L N)) (hFpos (finer L N))
  obtain ⟨f, hf⟩ : ∃ f : (Link4D N → SU2Group) → ℝ, f = fun V' ↦
      {g : SU2Group | t ^ 2 ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D V' p) :=
    ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    have h1 : MeasurableSet {g : SU2Group | t ^ 2 ≤ 2 - χ g} :=
      (isClosed_le continuous_const (continuous_const.sub hs)).measurableSet
    exact (measurable_const.indicator h1).comp
      (continuous_plaquetteHolonomy4D SU2Group p).measurable
  have hf0 : ∀ V', 0 ≤ f V' := fun V' ↦ by
    rw [hf]
    exact ind_nonneg _ _
  have hf1 : ∀ V', f V' ≤ 1 := fun V' ↦ by
    rw [hf]
    exact ind_le_one _ _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = C₀ * (Real.exp (-(a * (t ^ 2 / 128))) +
      Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) + E) := ⟨_, rfl⟩
  have hinner : ∀ V', stepSetCondExpectW SU2Group (Nf := N) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
      (fun V' ↦ nextFamily L m a F N V' * h V') (BallLink p.1 (max R 2)) f Vx V' ≤
        Real.exp b * Q := by
    intro V'
    have h1 : stepSetCondExpectW SU2Group (Nf := N) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
        (nextFamily L m a F N) (BallLink p.1 (max R 2)) f Vx V' ≤ Q := by
      rw [hQ, hf]
      exact hstep (finer L N) N Nx m a δ E (F (finer L N)) p (BallLink p.1 (max R 2)) Vx V'
        (fun _ ↦ rfl) hN4 hm ha hδ hδt hE0 (hFc (finer L N)) (hFpos (finer L N))
        (holdsCorners_of_ball p hR2 fun e he ↦ he) hfine
    exact (mean_factor_le (Nx := Nx) hWc hWpos hc hpos hfm hf0 hf1 (BallLink p.1 (max R 2)) hb Vx
      V').trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le)
  have hall := setMean_le_of_inner (hWc.mul hc) (fun V' ↦ mul_pos (hWpos V') (hpos V'))
    (BallLink p.1 (max R 2)) T hT hfm (B := 1)
    (fun V' ↦ abs_le.mpr ⟨by linarith [hf0 V'], hf1 V'⟩) Vx hinner U
  rw [hf] at hall
  refine hall.trans ?_
  have h9 : Real.exp b * Q = Q * Real.exp b := mul_comm _ _
  rw [h9]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos b).le
  have h6 : E ≤ κ * Real.exp ((C₀ + D) * (m + a)) := by
    rw [hE]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hκ
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [hQ]
  refine mul_le_mul (by linarith) (by linarith) ?_ (by linarith)
  have h7 := Real.exp_pos (-(a * (t ^ 2 / 128)))
  have h8 := Real.exp_pos (-(m * ((t * L) ^ 2 / 2 ^ 22)))
  linarith

end Rare

/-! ## Section 5. Any number of steps over Wilson's law -/

section Steps

/-- **(5) `su2_rough_rare_after_steps`.** ROUGH PLAQUETTES OF SU(2) STAY RARE AT EVERY OUTSIDE
    AFTER ANY NUMBER OF BLOCK STEPS. For every side `L`, every number `J` of steps and every
    threshold `t > 0` there are positive slopes `μ j`, `α j` of the sharpnesses, a radius `R` and
    positive numbers `C`, `c` such that at EVERY coupling `β ≥ 0`, on every torus with sides above
    `2 R`, at every value of the links off any set that holds the ball of radius `R` round the
    plaquette: under Wilson's weight at `β` carried through `J` steps of side `L` with random
    frames, the step `j` at the sharpnesses `μ j β` and `α j β`, the event `2 - Re tr V(∂p) ≥ t²`
    has a chance of at most `C exp (-c β)`, and of at most `C exp (b - c β)` under a further
    positive factor that moves by at most `exp b` on the ball. -/
theorem su2_rough_rare_after_steps (L : ℕ) [NeZero L] (J : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ (μ α : ℕ → ℝ) (R : ℕ) (C c : ℝ), (∀ j, 0 < μ j) ∧ (∀ j, 0 < α j) ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, 0 ≤ β → RareRoughAt (weightAfter L β (fun j ↦ μ j * β) (fun j ↦ α j * β) J)
        (t ^ 2) R (C * Real.exp (-(c * β))) := by
  induction J generalizing t with
  | zero =>
    obtain ⟨R, C, hC, h⟩ := rareRoughAt_wilson (pow_pos ht 2)
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, R, C, t ^ 2 / 4, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hC,
      by positivity, fun β hβ ↦ ?_⟩
    have h1 := h β hβ
    rw [mul_comm β] at h1
    exact h1
  | succ J ih =>
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t / (2 ^ 18 * (L : ℝ) ^ 2) := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      positivity
    obtain ⟨μ, α, R, C, c, hμ, hα, hC, hc, hall⟩ := ih hs0
    have hst : s * (L : ℝ) ^ 2 = t / 2 ^ 18 := by
      rw [hs, ← div_div, div_mul_cancel₀ _ (pow_pos hL0 2).ne']
    have hδt : 13122 * (L : ℝ) ^ 4 * s ^ 2 ≤ t ^ 2 / 2 ^ 21 := by
      have h1 : 13122 * (L : ℝ) ^ 4 * s ^ 2 = 13122 * (s * (L : ℝ) ^ 2) ^ 2 := by ring
      have h2 : 13122 * (t / 2 ^ 18) ^ 2 = 13122 / 2 ^ 15 * (t ^ 2 / 2 ^ 21) := by ring
      rw [h1, hst, h2]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    obtain ⟨C₁, hC₁, hstep⟩ := rareRoughAt_next ht L (sq_nonneg s) hδt R
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = c / (4 * C₁) := ⟨_, rfl⟩
    have hθ0 : 0 < θ := by
      rw [hθ]
      positivity
    have hθc : C₁ * (4 * θ) = c := by
      have h0 : (4 * C₁ : ℝ) ≠ 0 := (mul_pos (by norm_num) hC₁).ne'
      calc C₁ * (4 * θ) = θ * (4 * C₁) := by ring
        _ = c := by rw [hθ, div_mul_cancel₀ _ h0]
    obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (min (θ * (t ^ 2 / 128))
      (θ * ((t * L) ^ 2 / 2 ^ 22))) (c / 2) := ⟨_, rfl⟩
    have hc0 : 0 < c' := by
      rw [hc']
      exact lt_min (lt_min (by positivity) (by positivity)) (by linarith)
    have k₁ : c' ≤ θ * (t ^ 2 / 128) := by
      rw [hc']
      exact (min_le_left _ _).trans (min_le_left _ _)
    have k₂ : c' ≤ θ * ((t * L) ^ 2 / 2 ^ 22) := by
      rw [hc']
      exact (min_le_left _ _).trans (min_le_right _ _)
    have k₃ : c' ≤ c / 2 := by
      rw [hc']
      exact min_le_right _ _
    refine ⟨Function.update μ J θ, Function.update α J θ, max R 2, C₁ * (2 + C), c', fun j ↦ ?_,
      fun j ↦ ?_, by positivity, hc0, fun β hβ ↦ ?_⟩
    · by_cases hj : j = J
      · rw [hj, Function.update_self]
        exact hθ0
      · rw [Function.update_of_ne hj]
        exact hμ j
    · by_cases hj : j = J
      · rw [hj, Function.update_self]
        exact hθ0
      · rw [Function.update_of_ne hj]
        exact hα j
    · have h1 := hstep (weightAfter L β (fun j ↦ μ j * β) (fun j ↦ α j * β) J) (θ * β) (θ * β)
        (C * Real.exp (-(c * β))) (by positivity) (by positivity) (by positivity)
        (continuous_weightAfter L β _ _ J) (weightAfter_pos L β _ _ J) (hall β hβ)
      have h2 : weightAfter L β (fun j ↦ Function.update μ J θ j * β)
          (fun j ↦ Function.update α J θ j * β) (J + 1) =
            nextFamily L (θ * β) (θ * β)
              (weightAfter L β (fun j ↦ μ j * β) (fun j ↦ α j * β) J) := by
        have h3 : weightAfter L β (fun j ↦ Function.update μ J θ j * β)
            (fun j ↦ Function.update α J θ j * β) J =
              weightAfter L β (fun j ↦ μ j * β) (fun j ↦ α j * β) J :=
          weightAfter_congr L β J
            (fun i hi ↦ congrArg (fun x ↦ x * β) (Function.update_of_ne hi.ne θ μ))
            fun i hi ↦ congrArg (fun x ↦ x * β) (Function.update_of_ne hi.ne θ α)
        change nextFamily L (Function.update μ J θ J * β) (Function.update α J θ J * β)
          (weightAfter L β (fun j ↦ Function.update μ J θ j * β)
            (fun j ↦ Function.update α J θ j * β) J) = _
        rw [h3, Function.update_self, Function.update_self]
      rw [h2]
      refine rareRoughAt_mono h1 ?_
      have m₁ : Real.exp (-(θ * β * (t ^ 2 / 128))) ≤ Real.exp (-(c' * β)) := by
        have h4 := mul_le_mul_of_nonneg_right k₁ hβ
        exact Real.exp_le_exp.mpr (by linarith)
      have m₂ : Real.exp (-(θ * β * ((t * L) ^ 2 / 2 ^ 22))) ≤ Real.exp (-(c' * β)) := by
        have h4 := mul_le_mul_of_nonneg_right k₂ hβ
        exact Real.exp_le_exp.mpr (by linarith)
      have m₃ : C * Real.exp (-(c * β)) * Real.exp (C₁ * (θ * β + θ * β)) ≤
          C * Real.exp (-(c' * β)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        have h4 := mul_le_mul_of_nonneg_right k₃ hβ
        have h5 : C₁ * (θ * β + θ * β) = C₁ * (4 * θ) * β / 2 := by ring
        rw [h5, hθc]
        linarith
      rw [mul_assoc C₁]
      refine mul_le_mul_of_nonneg_left ?_ hC₁.le
      linarith

/-- **(5) `su2_rough_chance_after_steps_le`.** The same as one number: for every `ε > 0` there are
    slopes of the sharpnesses, a radius `R` and a coupling `β₀` such that at every coupling
    `β ≥ β₀`, on every torus with sides above `2 R`, for every plaquette `p`, every set `T` of links
    that holds the ball of radius `R` round `p` and EVERY VALUE of the links off `T`, the chance of
    `2 - Re tr V(∂p) ≥ t²` after `J` steps over Wilson's law is at most `ε`. -/
theorem su2_rough_chance_after_steps_le (L : ℕ) [NeZero L] (J : ℕ) {t ε : ℝ} (ht : 0 < t)
    (hε : 0 < ε) :
    ∃ (μ α : ℕ → ℝ) (R : ℕ) (β₀ : ℝ), (∀ j, 0 < μ j) ∧ (∀ j, 0 < α j) ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (N Nx : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (Nx μ)]
        (p : Plaquette4D N) (T : Link4D N → Prop) [DecidablePred T] (Vx : Link4D Nx → SU2Group)
        (V : Link4D N → SU2Group), (∀ μ, 2 * R < N μ) → (∀ e, BallLink p.1 R e → T e) →
        stepSetCondExpectW SU2Group (Nf := N) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
          (weightAfter L β (fun j ↦ μ j * β) (fun j ↦ α j * β) J N) T
          (fun V' ↦ {g : SU2Group | t ^ 2 ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ))
            (plaquetteHolonomy4D V' p)) Vx V ≤ ε := by
  obtain ⟨μ, α, R, C, c, hμ, hα, hC, hc, hall⟩ := su2_rough_rare_after_steps L J ht
  refine ⟨μ, α, R, C / (c * ε) + 1, hμ, hα, by positivity, ?_⟩
  intro β hβ N Nx _ _ p T _ Vx V hN hT
  have hq : 0 ≤ C / (c * ε) := by positivity
  have hβ0 : 0 ≤ β := by linarith
  have h1 := hall β hβ0 N Nx p T (fun _ ↦ 1) 0 Vx V hN hT continuous_const (fun _ ↦ zero_lt_one)
    fun _ _ _ ↦ by simp only [Real.exp_zero, mul_one, le_refl]
  simp only [mul_one, Real.exp_zero] at h1
  refine h1.trans ?_
  have h2 : C ≤ ε * (c * β) := by
    have h3 : C / (c * ε) * (c * ε) = C := div_mul_cancel₀ _ (mul_pos hc hε).ne'
    have h4 : C / (c * ε) * (c * ε) ≤ β * (c * ε) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos hc hε).le
    linarith
  have h5 : C ≤ ε * Real.exp (c * β) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c * β)]) hε.le)
  calc C * Real.exp (-(c * β)) ≤ ε * Real.exp (c * β) * Real.exp (-(c * β)) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = ε := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end Steps

end

end Aperanton.RoughPlaquettesOfSU2StayRareAtEveryOutsideAfterAnyNumberOfBlockSteps4D
