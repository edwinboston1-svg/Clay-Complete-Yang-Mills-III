/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
import Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
import Aperanton.CarrierSmallBallRate4D
/-!
# The chance of a rough coarse plaquette after one block step with random frames, at every outside

Namespace `Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D`.

## What it binds

`frameKer`, `frameDensity`, `linkLaw`, `cubeLinks`, `blockWeight` (the module
`ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D`): the kernel of one block step
of any side `L` with frames drawn at random; `noise`, `cornerEnergy`, `su2_block_plaquette_le` (the
module `ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D`): healing in one step;
`su2_exists_frames` (the module
`FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D`): frames of any field;
`stepSetCondExpectW` at sharpness zero (root 2803): the conditional mean over a set of free links
under any weight. `coarseWeight B m a L w W V`, made here, is the integral of a fine weight `W`
against the kernel: THE WEIGHT OF THE COARSE FIELD after the step.

## What it proves

1. `excess_le`, `smallBall_ge`: under the density `exp (-m f)` an excess of `f` by `τ` over a level
   has a chance of at most `exp (-m τ / 2) / h`, `h` the probability of the set where `f` is within
   `τ / 2` of the level; the ball of SU(2) of defect at most `ε` has a Haar probability of at least
   `M ^ (-8)` if `16 < ε M ^ 2`.
2. `noise_chance_le`: THE CHANCE OF A LARGE NOISE. At every fine field and all frames the noise of a
   coarse link is at least `τ` with a chance of at most `exp (-a τ) / h`, `h` the probability of the
   ball of defect `τ`.
3. `frame_chance_le`: THE CHANCE OF FRAMES ABOVE THE LEAST ENERGY. If some frames of the cube of a
   corner have an energy of at most `e₀`, the drawn frames have an energy of at least `e₀ + τ` with
   a chance of at most `exp (-m τ / 2) / h ^ (2 |B|)`, at every fine field.
4. `noise_or_energy_of_rough`: a coarse plaquette with a defect of at least `t ^ 2` has a side with
   a noise of at least `t ^ 2 / 128` or a corner whose frames have an energy of at least
   `(t L) ^ 2 / 2 ^ 20`.
5. `su2_rough_coarse_chance_le`: A ROUGH COARSE PLAQUETTE IS RARE AT EVERY OUTSIDE. Let the fine
   weight be any continuous positive function, let the set `T` of the free coarse links hold every
   link with an end at a corner of the plaquette, and let the other coarse links have ANY VALUES.
   The chance of a defect of at least `t ^ 2` is at most
   `4 exp (-a t ^ 2 / 128) / h₁ + 4 exp (-m (t L) ^ 2 / 2 ^ 22) / h₂ ^ (2 n) + ε₃`, where `ε₃` is
   the chance of the fine fields whose cubes ask an energy of more than `(t L) ^ 2 / 2 ^ 21` of all
   frames, under the fine weight times the density of the step, at all values of the frames and of
   the coarse field.
6. `su2_rough_coarse_chance_of_fine`: ONE STEP KEEPS THE RARENESS. If, under the fine weight times
   the density of the step, every fine plaquette has a defect of at least `δ` with a chance of at
   most `ε₀`, at all values of the frames and of the coarse field, and
   `13122 L ^ 4 δ ≤ t ^ 2 / 2 ^ 21`, the chance of item 5 is at most
   `C (exp (-a t ^ 2 / 128) + exp (-m (t L) ^ 2 / 2 ^ 22) + ε₀)` with a number `C` that reads `t`
   and `L` alone.

## The proof

The coarse links of `T`, the fine field and the frames are integrated together. By the healing in
one step a rough plaquette asks a noise at one of its four sides or an energy at one of its four
corners. A side is free, so its noise has the law of item 2 at every value of the rest. The frames
of a corner are read by the links that end there, and all of these are free, so their densities
integrate to one and the frames have the law of item 3 at every fine field. What is left is an event
of the fine field alone.

## The row

Root 2927 gives this for the finest level, Wilson's own weight. Here is the passage from a level to
the next coarser one, over any weight.

## The constants at the values the hypotheses force

`n ≤ 324 L ^ 4` links in a cube, at most `1944 L ^ 4` plaquettes in the four cubes, so `C` is of the
order `exp (c L ^ 4 log (L / t))`. AGAINST THE QUANTITY IT STANDS BESIDE: the two exponents are
multiples of the sharpnesses `a` and `m`, which are free. At fixed `t` and `L` the bound falls
exponentially with them; for `L` a power of the logarithm of the coupling the sharpness `m` has to
pay `L ^ 2 log (L / t) / t ^ 2`, a power of this logarithm.

## The controls

At both sharpnesses zero the coarse field has the law of Haar's measure, and the right side of item
5 is at least eight, above every chance. The forged claim leaves out that `T` holds the links at the
corners: at the empty set the chance is one or zero, as the held field has the plaquette rough or
smooth.

## The field it works towards

The statement on rough places of the step of side `L` with random frames (parts (i) and (ii) of the
recursion of section 11.12 of the page
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`),
which serves the orders of the annulus means (root 2371) in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`integrable_bdd`; `abs_ind_mul_le`; `ind_nonneg`; `integral_mul_of_disjoint`;
`integral_disjoint_le`; `excess_le`; `norm_quat_sub_sq`; `norm_quat_sub_eq`; `charPlaq_sub_le`;
`continuous_quat`; `smallBall`; `smallBall_le_one`; `smallBall_ge`; `smallBall_pos`;
`exists_noise_le`; `norm_stepMean_le`; `continuous_noise`; `noise_chance_le`; `framed_sub_le`;
`cornerEnergy_le_of_near`; `abs_cornerEnergy_le`; `continuous_cornerEnergy`; `frame_mass_ge`;
`frame_chance_le`; `integral_le_of_left`; `integral_le_of_right`; `ind_preimage`;
`integral_three_le`; `integral_patch_prod`; `integral_patch_le`; `linkLaw_congr`; `coarseWeight`;
`continuous_mul_frameKer`; `continuous_coarseWeight`; `coarseWeight_pos`;
`continuous_frameDensity_joint`; `continuous_stepMean`; `frameDensity_eq`; `sideOf`; `cornerOf`;
`HoldsCorners`; `side_mem`; `exists_large_of_le`; `noise_or_energy_of_rough`; `ind_congr`;
`side_chance_le`; `corner_chance_le`; `rough_integral_le`; `su2_rough_coarse_chance_le`;
`integral_cover_le`; `card_innerPlaqs_le`; `cubeBase`; `cubeLinks_subset_innerLinks`;
`card_cubeLinks_le_side`; `exists_frames_of_good`; `cubePlaqs`; `card_cubePlaqs_le`;
`su2_rough_coarse_chance_of_fine`.

## The domain of the statements

SU(2) with the trace of its fundamental representation; every side `L` of the blocks, all
sharpnesses `m, a ≥ 0`, every continuous positive fine weight; tori whose sides are `L` times the
sides of the coarse torus, with at least two blocks a side in item 5 and at least four in item 6.
-/

set_option autoImplicit false

namespace Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D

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
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_pos
  patchLinks_of_neg)
open Aperanton.OneRungFourPointRatioEnlargement4D (continuous_patchLinks_pair)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (stepSetCondExpectW_zero)
open Aperanton.CarrierSmallBallRate4D (carrier_ball_mass_ge)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub
  exists_quat_eq)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
  (norm_sub_mul_mul_le quatHom twoSided_quatHom pt shift_pt innerLinks innerPlaqs su2_exists_frames)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Disjoint sets of coordinates, and the chance of an excess -/

section Tools

theorem integrable_bdd {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem abs_ind_mul_le {Y : Type*} (S : Set Y) (y : Y) {x B : ℝ} (h : |x| ≤ B) :
    |S.indicator (fun _ ↦ (1 : ℝ)) y * x| ≤ B := by
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, one_mul]
    exact h
  · rw [Set.indicator_of_notMem hy, zero_mul, abs_zero]
    exact (abs_nonneg _).trans h

theorem ind_nonneg {Y : Type*} (S : Set Y) (y : Y) : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) y :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y

variable {I G : Type*} [Fintype I] [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

/-- Two functions of disjoint sets of coordinates are independent under a product of
    probabilities: the integral of the product is the product of the integrals. -/
theorem integral_mul_of_disjoint [One G] (p : I → Prop) {F₁ F₂ : (I → G) → ℝ}
    (h₁ : ∀ x x' : I → G, (∀ i, p i → x i = x' i) → F₁ x = F₁ x')
    (h₂ : ∀ x x' : I → G, (∀ i, ¬ p i → x i = x' i) → F₂ x = F₂ x') :
    ∫ x, F₁ x * F₂ x ∂(Measure.pi fun _ : I ↦ μ) =
      (∫ x, F₁ x ∂(Measure.pi fun _ : I ↦ μ)) * ∫ x, F₂ x ∂(Measure.pi fun _ : I ↦ μ) := by
  classical
  have key : ∀ (φ₁ : (Subtype p → G) → ℝ) (φ₂ : ({i // ¬ p i} → G) → ℝ),
      ∫ x : I → G, φ₁ (fun i ↦ x i) * φ₂ (fun i ↦ x i) ∂(Measure.pi fun _ : I ↦ μ) =
        (∫ a, φ₁ a ∂(Measure.pi fun _ : Subtype p ↦ μ)) *
          ∫ b, φ₂ b ∂(Measure.pi fun _ : {i // ¬ p i} ↦ μ) := by
    intro φ₁ φ₂
    have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ μ) p).integral_comp'
      (fun z : (Subtype p → G) × ({i // ¬ p i} → G) ↦ φ₁ z.1 * φ₂ z.2)
    exact h.trans (integral_prod_mul φ₁ φ₂)
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ : (Subtype p → G) → ℝ, ∀ x : I → G, φ (fun i ↦ x i) = F₁ x :=
    ⟨fun a ↦ F₁ fun i ↦ if h : p i then a ⟨i, h⟩ else 1, fun x ↦ h₁ _ _ fun i hi ↦ by
      simp only [hi, ↓reduceDIte]⟩
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ : ({i // ¬ p i} → G) → ℝ, ∀ x : I → G, φ (fun i ↦ x i) = F₂ x :=
    ⟨fun b ↦ F₂ fun i ↦ if h : p i then 1 else b ⟨i, h⟩, fun x ↦ h₂ _ _ fun i hi ↦ by
      simp only [hi, ↓reduceDIte]⟩
  have k := key φ₁ φ₂
  have k₁ := key φ₁ fun _ ↦ 1
  have k₂ := key (fun _ ↦ 1) φ₂
  simp only [hφ₁, hφ₂, mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul] at k k₁ k₂
  rw [k, k₁, k₂]

/-- A bound for a function of one set of coordinates stays under every factor that reads the other
    coordinates alone and is not negative. -/
theorem integral_disjoint_le [One G] (p : I → Prop)
    {K F₁ F₂ : (I → G) → ℝ} (hK : ∀ x x' : I → G, (∀ i, p i → x i = x' i) → K x = K x')
    (h₁ : ∀ x x' : I → G, (∀ i, p i → x i = x' i) → F₁ x = F₁ x')
    (h₂ : ∀ x x' : I → G, (∀ i, ¬ p i → x i = x' i) → F₂ x = F₂ x') (h0 : ∀ x, 0 ≤ F₂ x) {ε : ℝ}
    (h : ∫ x, K x * F₁ x ∂(Measure.pi fun _ : I ↦ μ) ≤
      ε * ∫ x, F₁ x ∂(Measure.pi fun _ : I ↦ μ)) :
    ∫ x, K x * (F₁ x * F₂ x) ∂(Measure.pi fun _ : I ↦ μ) ≤
      ε * ∫ x, F₁ x * F₂ x ∂(Measure.pi fun _ : I ↦ μ) := by
  have e₁ := integral_mul_of_disjoint (μ := μ) p (F₁ := fun x ↦ K x * F₁ x) (F₂ := F₂)
    (fun x x' hx ↦ by simp only [hK x x' hx, h₁ x x' hx]) h₂
  have e₂ := integral_mul_of_disjoint (μ := μ) p h₁ h₂
  simp only [← mul_assoc]
  rw [e₁, e₂, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (integral_nonneg h0)

/-- **(1) `excess_le`.** THE CHANCE OF AN EXCESS. Let the set where `f` is at most `c + τ / 2` have
    a probability of at least `h`. Under the density `exp (-b f)` the part of the integral where `f`
    is at least `c + τ` is at most `exp (-b τ / 2) / h` times the whole. -/
theorem excess_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) {b c τ h : ℝ} (hb : 0 ≤ b)
    (hh : 0 < h) (hmass : h ≤ ν.real {y | f y ≤ c + τ / 2}) :
    ∫ y, {y | c + τ ≤ f y}.indicator (fun _ ↦ (1 : ℝ)) y * Real.exp (-(b * f y)) ∂ν ≤
      Real.exp (-(b * (τ / 2))) / h * ∫ y, Real.exp (-(b * f y)) ∂ν := by
  have hem : Measurable fun y ↦ Real.exp (-(b * f y)) :=
    Real.measurable_exp.comp (measurable_const.mul hf).neg
  have hbd : ∀ y, |Real.exp (-(b * f y))| ≤ Real.exp (b * B) := fun y ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hB y)) hb
    linarith
  have hS : MeasurableSet {y | c + τ ≤ f y} := measurableSet_le measurable_const hf
  have hS' : MeasurableSet {y | f y ≤ c + τ / 2} := measurableSet_le hf measurable_const
  have h1 : ∫ y, {y | c + τ ≤ f y}.indicator (fun _ ↦ (1 : ℝ)) y * Real.exp (-(b * f y)) ∂ν ≤
      Real.exp (-(b * (c + τ))) := by
    have h2 : ∀ y, {y | c + τ ≤ f y}.indicator (fun _ ↦ (1 : ℝ)) y * Real.exp (-(b * f y)) ≤
        Real.exp (-(b * (c + τ))) := by
      intro y
      by_cases hy : y ∈ {y | c + τ ≤ f y}
      · rw [Set.indicator_of_mem hy, one_mul, Real.exp_le_exp]
        have h3 := mul_le_mul_of_nonneg_left (show c + τ ≤ f y from hy) hb
        linarith
      · rw [Set.indicator_of_notMem hy, zero_mul]
        exact (Real.exp_pos _).le
    have h3 := integral_mono (μ := ν)
      (integrable_bdd ((measurable_const.indicator hS).mul hem) fun y ↦ abs_ind_mul_le _ y (hbd y))
      (integrable_const (Real.exp (-(b * (c + τ))))) h2
    rwa [integral_const, probReal_univ, one_smul] at h3
  have h4 : h * Real.exp (-(b * (c + τ / 2))) ≤ ∫ y, Real.exp (-(b * f y)) ∂ν := by
    have h5 : ∀ y, {y | f y ≤ c + τ / 2}.indicator (fun _ ↦ Real.exp (-(b * (c + τ / 2)))) y ≤
        Real.exp (-(b * f y)) := by
      intro y
      by_cases hy : y ∈ {y | f y ≤ c + τ / 2}
      · rw [Set.indicator_of_mem hy, Real.exp_le_exp]
        have h6 := mul_le_mul_of_nonneg_left (show f y ≤ c + τ / 2 from hy) hb
        linarith
      · rw [Set.indicator_of_notMem hy]
        exact (Real.exp_pos _).le
    have h6 := integral_mono (μ := ν)
      ((integrable_const (Real.exp (-(b * (c + τ / 2))))).indicator hS') (integrable_bdd hem hbd) h5
    rw [integral_indicator_const _ hS', smul_eq_mul] at h6
    exact (mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le).trans h6
  have h7 : Real.exp (-(b * (c + τ))) =
      Real.exp (-(b * (τ / 2))) / h * (h * Real.exp (-(b * (c + τ / 2)))) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hh.ne', ← Real.exp_add]
    congr 1
    ring
  rw [h7] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h4 (div_pos (Real.exp_pos _) hh).le)

end Tools

/-! ## Section 2. The chance that a coarse link has a large noise -/

section Quaternions

theorem norm_quat_sub_sq (g v : SU2Group) : ‖quat g - quat v‖ ^ 2 = 2 - χ (g * v⁻¹) := by
  rw [charPlaq_mul_inv, norm_sub_sq_real, norm_quat, norm_quat]
  ring

theorem norm_quat_sub_eq (g v : SU2Group) : ‖quat g - quat v‖ = √(2 - χ (g * v⁻¹)) := by
  rw [← norm_quat_sub_sq, Real.sqrt_sq (norm_nonneg _)]

theorem charPlaq_sub_le (g v : SU2Group) : χ g - χ v ≤ 2 * ‖quat g - quat v‖ := by
  have h : ∀ u : SU2Group, χ u = 2 * inner ℝ (quat u) (quat 1) := fun u ↦ by
    rw [← charPlaq_mul_inv, inv_one, mul_one]
  have h1 := real_inner_le_norm (quat g - quat v) (quat 1)
  rw [norm_quat, mul_one, inner_sub_left] at h1
  rw [h g, h v]
  linarith

theorem continuous_quat : Continuous quat := by
  rw [continuous_iff_continuousAt]
  intro g
  have h1 : Continuous fun v : SU2Group ↦ √(2 - χ (v * g⁻¹)) :=
    Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_id.mul continuous_const)))
  have h3 := h1.tendsto g
  simp only [mul_inv_cancel, charPlaq_one_eq, sub_self, Real.sqrt_zero] at h3
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [norm_quat_sub_eq]
  exact h3

/-- **(2) `smallBall`.** The Haar probability of the elements of SU(2) whose defect
    `2 - Re tr` is at most `ε`. -/
def smallBall (ε : ℝ) : ℝ := (probHaar SU2Group).real {g | 2 - χ g ≤ ε}

theorem smallBall_le_one (ε : ℝ) : smallBall ε ≤ 1 := measureReal_le_one

/-- **(2) `smallBall_ge`.** The probability is at least `M ^ (-8)` as soon as `16 < ε M²`. -/
theorem smallBall_ge {M : ℕ} (hM : 0 < M) {ε : ℝ} (h : 16 < ε * (M : ℝ) ^ 2) :
    ((M : ℝ) ^ 8)⁻¹ ≤ smallBall ε := by
  have h0 : 4 * ((2 : ℕ) : ℝ) ^ 2 < ε * (M : ℝ) ^ 2 := by
    push_cast
    linarith
  have h1 : ((M : ℝ) ^ 8)⁻¹ ≤
      ((probHaar SU2Group) {g : SU2Group | ((2 : ℕ) : ℝ) - χ g < ε}).toReal :=
    carrier_ball_mass_ge su2FundRep hM h0
  refine h1.trans ?_
  rw [← measureReal_def]
  refine measureReal_mono fun g hg ↦ ?_
  have h2 : ((2 : ℕ) : ℝ) - χ g < ε := hg
  push_cast at h2
  exact h2.le

theorem smallBall_pos {ε : ℝ} (hε : 0 < ε) : 0 < smallBall ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / ε)
  have h0 : (0 : ℝ) < M := lt_trans (div_pos (by norm_num) hε) hM
  have h1 : 16 < ε * M := (div_lt_iff₀' hε).mp hM
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.cast_pos.mp h0
  have h3 : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ h2 two_ne_zero
  exact lt_of_lt_of_le (inv_pos.mpr (pow_pos h0 8)) (smallBall_ge (Nat.cast_pos.mp h0)
    (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h3 hε.le)))

/-- Every quaternion of norm at most one has an element of SU(2) such that the noise of a link
    against it is at most half its defect against this element. -/
theorem exists_noise_le {m : ℍ} (hm : ‖m‖ ≤ 1) :
    ∃ g : SU2Group, ∀ v : SU2Group, 2 * noise m (quat v) ≤ 2 - χ (v * g⁻¹) := by
  by_cases h0 : m = 0
  · refine ⟨1, fun v ↦ ?_⟩
    rw [← norm_quat_sub_sq, h0]
    unfold noise
    rw [norm_zero, inner_zero_left, sub_zero, mul_zero]
    exact sq_nonneg _
  · have h1 : ‖‖m‖⁻¹ • m‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    obtain ⟨g, hg⟩ := exists_quat_eq h1
    refine ⟨g, fun v ↦ ?_⟩
    have h2 : m = ‖m‖ • quat g := by
      rw [hg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
    have h3 : inner ℝ m (quat v) = ‖m‖ * inner ℝ (quat v) (quat g) := by
      calc inner ℝ m (quat v) = inner ℝ (‖m‖ • quat g) (quat v) := by rw [← h2]
        _ = ‖m‖ * inner ℝ (quat g) (quat v) := real_inner_smul_left _ _ _
        _ = ‖m‖ * inner ℝ (quat v) (quat g) := by rw [real_inner_comm]
    have h4 : inner ℝ (quat v) (quat g) ≤ 1 := by
      have h5 := real_inner_le_norm (quat v) (quat g)
      rwa [norm_quat, norm_quat, mul_one] at h5
    rw [charPlaq_mul_inv]
    unfold noise
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h4)]

end Quaternions

section Noise

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

theorem norm_stepMean_le {L : ℕ} {w : Link4D Nc → Site4D Nf → ℝ} {ℓ : Link4D Nc}
    (hw : ∀ z, 0 ≤ w ℓ z) (hw1 : ∑ z, w ℓ z = 1) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) : ‖stepMean L w U r ℓ‖ ≤ 1 := by
  unfold stepMean
  refine (norm_sum_le _ _).trans (le_of_eq (Eq.trans ?_ hw1))
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [norm_smul, norm_quat, mul_one, Real.norm_of_nonneg (hw z)]

theorem continuous_noise (M : ℍ) : Continuous fun v : SU2Group ↦ noise M (quat v) := by
  unfold noise
  exact continuous_const.sub (continuous_const.inner continuous_quat)

/-- **(2) `noise_chance_le`.** THE CHANCE OF A LARGE NOISE. At every fine field and every value of
    the frames the law of the coarse link `ℓ` gives the event `noise ≥ τ` a chance of at most
    `exp (-a τ) / h`, `h` any number at most the Haar probability of a defect of `τ`. -/
theorem noise_chance_le {L : ℕ} {w : Link4D Nc → Site4D Nf → ℝ} {ℓ : Link4D Nc}
    (hw : ∀ z, 0 ≤ w ℓ z) (hw1 : ∑ z, w ℓ z = 1) {a τ h : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hτ : h ≤ smallBall τ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    ∫ v, {v : SU2Group | τ ≤ noise (stepMean L w U r ℓ) (quat v)}.indicator (fun _ ↦ (1 : ℝ)) v *
        linkLaw χ a L w U r ℓ v ∂probHaar SU2Group ≤ Real.exp (-(a * τ)) / h := by
  obtain ⟨M, hM⟩ : ∃ M, M = stepMean L w U r ℓ := ⟨_, rfl⟩
  have hM1 : ‖M‖ ≤ 1 := by
    rw [hM]
    exact norm_stepMean_le hw hw1 U r
  rw [← hM]
  have hf : Continuous fun v : SU2Group ↦ 2 * noise M (quat v) :=
    continuous_const.mul (continuous_noise M)
  have hbd : ∀ v : SU2Group, |2 * noise M (quat v)| ≤ 4 := fun v ↦ by
    have h1 := abs_le.mp (abs_real_inner_le_norm M (quat v))
    rw [norm_quat, mul_one] at h1
    have h0 := noise_nonneg (m := M) (norm_quat v)
    rw [abs_of_nonneg (by linarith)]
    unfold noise
    linarith [h1.1]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ u, Real.exp (-(a * (2 * noise M (quat u)))) ∂probHaar SU2Group :=
    ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZ]
    exact integral_exp_pos (integrable_cont
      (Real.continuous_exp.comp (continuous_const.mul hf).neg))
  have hlaw : ∀ v, linkLaw χ a L w U r ℓ v = Real.exp (-(a * (2 * noise M (quat v)))) / Z := by
    intro v
    have h1 : ∀ u, Real.exp (a * linePull χ L w U r ℓ u) =
        Real.exp (a * (2 * ‖M‖)) * Real.exp (-(a * (2 * noise M (quat u)))) := fun u ↦ by
      rw [linePull_eq, ← hM, ← Real.exp_add]
      congr 1
      ring
    unfold linkLaw
    simp only [h1]
    rw [integral_const_mul, ← hZ, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hset : {v : SU2Group | τ ≤ noise M (quat v)} =
      {v : SU2Group | 0 + 2 * τ ≤ 2 * noise M (quat v)} := by
    refine Set.ext fun v ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have h2 : τ ≤ noise M (quat v) := h1
      change 0 + 2 * τ ≤ 2 * noise M (quat v)
      linarith
    · have h2 : 0 + 2 * τ ≤ 2 * noise M (quat v) := h1
      change τ ≤ noise M (quat v)
      linarith
  have hmass : h ≤ (probHaar SU2Group).real
      {v : SU2Group | 2 * noise M (quat v) ≤ 0 + 2 * τ / 2} := by
    obtain ⟨g, hg⟩ := exists_noise_le hM1
    refine hτ.trans ?_
    have h2 : smallBall τ =
        (probHaar SU2Group).real ((fun v ↦ v * g⁻¹) ⁻¹' {u : SU2Group | 2 - χ u ≤ τ}) := by
      unfold smallBall
      rw [measureReal_def, measureReal_def, measure_preimage_mul_right]
    rw [h2]
    refine measureReal_mono fun v hv ↦ ?_
    have h3 : 2 - χ (v * g⁻¹) ≤ τ := hv
    change 2 * noise M (quat v) ≤ 0 + 2 * τ / 2
    linarith [hg v]
  have key := excess_le (ν := probHaar SU2Group) hf.measurable hbd (b := a) (c := 0) (τ := 2 * τ)
    ha hh hmass
  rw [← hset, ← hZ] at key
  simp only [hlaw, ← mul_div_assoc]
  rw [integral_div]
  have h5 : a * (2 * τ / 2) = a * τ := by ring
  rw [h5] at key
  exact (div_le_div_of_nonneg_right key hZ0.le).trans
    (le_of_eq (mul_div_cancel_right₀ _ hZ0.ne'))

end Noise

/-! ## Section 3. The chance that the frames of a corner lie above the least energy -/

section Frames

variable {Nf Nc : Fin 4 → ℕ}

/-- The trace of a link read in frames moves by at most twice the changes of the two frames. -/
theorem framed_sub_le (u a b a' b' : SU2Group) :
    χ (a⁻¹ * u * b) - χ (a'⁻¹ * u * b') ≤ 2 * (‖quat a - quat a'‖ + ‖quat b - quat b'‖) := by
  have k : ∀ x g h y : SU2Group, ‖quat (x * g * y) - quat (x * h * y)‖ ≤ ‖quat g - quat h‖ :=
    fun x g h y ↦ norm_sub_mul_mul_le twoSided_quatHom x y g h
  have k1 := k (a⁻¹ * u) b b' 1
  rw [mul_one, mul_one] at k1
  have k2 := k 1 a⁻¹ a'⁻¹ (u * b')
  rw [one_mul, one_mul, ← mul_assoc, ← mul_assoc] at k2
  have k3 := k a⁻¹ a' a a'⁻¹
  rw [mul_inv_cancel_right, inv_mul_cancel, one_mul, norm_sub_rev (quat a')] at k3
  have k4 := norm_sub_le_norm_sub_add_norm_sub (quat (a⁻¹ * u * b)) (quat (a⁻¹ * u * b'))
    (quat (a'⁻¹ * u * b'))
  have k5 := charPlaq_sub_le (a⁻¹ * u * b) (a'⁻¹ * u * b')
  linarith

/-- The energy of a corner is at most `4 √ε` for each link above its value at the frames `q₀`, when
    all its frames are within a defect `ε` of them. -/
theorem cornerEnergy_le_of_near (B : Site4D Nc → Finset (Link4D Nf)) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y₀ : Site4D Nc) {q₀ : Site4D Nf → SU2Group} {ε : ℝ}
    (h : ∀ e ∈ B y₀, 2 - χ (r (y₀, e.1) * (q₀ e.1)⁻¹) ≤ ε ∧
      2 - χ (r (y₀, shiftSite4D e.1 e.2) * (q₀ (shiftSite4D e.1 e.2))⁻¹) ≤ ε) :
    cornerEnergy B U r y₀ ≤
      ∑ e ∈ B y₀, (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) +
        4 * √ε * (B y₀).card := by
  have h1 : ∀ e ∈ B y₀,
      χ 1 - χ ((r (y₀, e.1))⁻¹ * U e * r (y₀, shiftSite4D e.1 e.2)) ≤
        (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) + 4 * √ε := by
    intro e he
    have h2 := framed_sub_le (U e) (q₀ e.1) (q₀ (shiftSite4D e.1 e.2)) (r (y₀, e.1))
      (r (y₀, shiftSite4D e.1 e.2))
    have h3 : ‖quat (q₀ e.1) - quat (r (y₀, e.1))‖ ≤ √ε := by
      rw [norm_sub_rev, norm_quat_sub_eq]
      exact Real.sqrt_le_sqrt (h e he).1
    have h4 : ‖quat (q₀ (shiftSite4D e.1 e.2)) - quat (r (y₀, shiftSite4D e.1 e.2))‖ ≤ √ε := by
      rw [norm_sub_rev, norm_quat_sub_eq]
      exact Real.sqrt_le_sqrt (h e he).2
    linarith
  unfold cornerEnergy
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm ((B y₀).card : ℝ)]

theorem abs_cornerEnergy_le (B : Site4D Nc → Finset (Link4D Nf)) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    |cornerEnergy B U r y| ≤ 4 * (B y).card := by
  unfold cornerEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ e ∈ B y,
      |χ 1 - χ ((r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2))| ≤ 4 := fun e _ ↦ by
    have h1 := abs_le.mp (abs_su2_le (1 : SU2Group))
    have h2 := abs_le.mp (abs_su2_le ((r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2)))
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The energy of a corner is continuous in the fine field and the frames. -/
theorem continuous_cornerEnergy (B : Site4D Nc → Finset (Link4D Nf)) (y : Site4D Nc) :
    Continuous fun q : (Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group) ↦
      cornerEnergy B q.1 q.2 y := by
  have h1 : ∀ x, Continuous fun q : (Link4D Nf → SU2Group) ×
      (Site4D Nc × Site4D Nf → SU2Group) ↦ q.2 x := fun x ↦
    (continuous_apply x).comp continuous_snd
  have h2 : ∀ e, Continuous fun q : (Link4D Nf → SU2Group) ×
      (Site4D Nc × Site4D Nf → SU2Group) ↦ q.1 e := fun e ↦
    (continuous_apply e).comp continuous_fst
  unfold cornerEnergy
  exact continuous_finsetSum _ fun e _ ↦ continuous_const.sub
    ((continuous_charPlaq SU2Group su2FundRep).comp (((h1 _).inv.mul (h2 e)).mul (h1 _)))

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- The frames of the corner `y₀` that are within a defect `ε` of given ones at the ends of all
    links of a set `E` have a probability of at least `h ^ (2 |E|)`. -/
theorem frame_mass_ge (E : Finset (Link4D Nf)) (y₀ : Site4D Nc) (q₀ : Site4D Nf → SU2Group)
    {ε h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hε : h ≤ smallBall ε) :
    h ^ (2 * E.card) ≤ (frameHaar SU2Group Nf Nc).real
      {r | ∀ e ∈ E, 2 - χ (r (y₀, e.1) * (q₀ e.1)⁻¹) ≤ ε ∧
        2 - χ (r (y₀, shiftSite4D e.1 e.2) * (q₀ (shiftSite4D e.1 e.2))⁻¹) ≤ ε} := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset (Site4D Nc × Site4D Nf), P =
      (E.image fun e ↦ (y₀, e.1)) ∪ E.image fun e ↦ (y₀, shiftSite4D e.1 e.2) := ⟨_, rfl⟩
  have hcard : P.card ≤ 2 * E.card := by
    rw [hP]
    have h1 := Finset.card_union_le (E.image fun e ↦ (y₀, e.1))
      (E.image fun e ↦ (y₀, shiftSite4D e.1 e.2))
    have h2 := Finset.card_image_le (s := E) (f := fun e ↦ (y₀, e.1))
    have h3 := Finset.card_image_le (s := E) (f := fun e ↦ (y₀, shiftSite4D e.1 e.2))
    omega
  obtain ⟨S, hS⟩ : ∃ S : Site4D Nc × Site4D Nf → Set SU2Group, ∀ x, S x =
      if x ∈ P then {v | 2 - χ (v * (q₀ x.2)⁻¹) ≤ ε} else Set.univ := ⟨_, fun _ ↦ rfl⟩
  have hmem : ∀ r ∈ Set.pi Set.univ S, ∀ x ∈ P, 2 - χ (r x * (q₀ x.2)⁻¹) ≤ ε := by
    intro r hr x hx
    have h1 := hr x (Set.mem_univ x)
    rw [hS x] at h1
    simp only [hx, ↓reduceIte] at h1
    exact h1
  have hval : ∀ x, ((probHaar SU2Group) (S x)).toReal = if x ∈ P then smallBall ε else 1 := by
    intro x
    rw [hS x]
    by_cases hx : x ∈ P
    · simp only [hx, ↓reduceIte]
      have h1 := measure_preimage_mul_right (probHaar SU2Group) (q₀ x.2)⁻¹
        {u : SU2Group | 2 - χ u ≤ ε}
      unfold smallBall
      rw [measureReal_def]
      exact congrArg ENNReal.toReal h1
    · simp only [hx, ↓reduceIte, measure_univ, ENNReal.toReal_one]
  have hm : (frameHaar SU2Group Nf Nc).real (Set.pi Set.univ S) = smallBall ε ^ P.card := by
    unfold frameHaar
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [hval]
    rw [Fintype.prod_ite_mem, Finset.prod_const]
  calc h ^ (2 * E.card) ≤ h ^ P.card := pow_le_pow_of_le_one hh hh1 hcard
    _ ≤ smallBall ε ^ P.card := pow_le_pow_left₀ hh hε _
    _ = (frameHaar SU2Group Nf Nc).real (Set.pi Set.univ S) := hm.symm
    _ ≤ _ := by
        refine measureReal_mono ?_
        intro r hr e he
        refine ⟨hmem r hr (y₀, e.1) ?_, hmem r hr (y₀, shiftSite4D e.1 e.2) ?_⟩
        · rw [hP]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
        · rw [hP]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

/-- **(3) `frame_chance_le`.** THE CHANCE OF FRAMES ABOVE THE LEAST ENERGY. If some frames of the
    corner `y₀` have an energy of at most `e₀` over the fine field `U`, then under the density
    `exp (-m E)` the frames with an energy of at least `e₀ + τ` have a chance of at most
    `exp (-m τ / 2) / h ^ (2 n)`, `n` the number of the links of the corner and `h` a number at
    most the Haar probability of a defect `ε` with `4 √ε n ≤ τ / 2`. -/
theorem frame_chance_le (B : Site4D Nc → Finset (Link4D Nf)) (U : Link4D Nf → SU2Group)
    (y₀ : Site4D Nc) {q₀ : Site4D Nf → SU2Group} {m e₀ τ ε h : ℝ} (hm : 0 ≤ m) (hh : 0 < h)
    (hε : h ≤ smallBall ε) (hτ : 4 * √ε * (B y₀).card ≤ τ / 2)
    (hq₀ : ∑ e ∈ B y₀, (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) ≤ e₀) :
    ∫ r, {r | e₀ + τ ≤ cornerEnergy B U r y₀}.indicator (fun _ ↦ (1 : ℝ)) r *
        Real.exp (-(m * cornerEnergy B U r y₀)) ∂frameHaar SU2Group Nf Nc ≤
      Real.exp (-(m * (τ / 2))) / h ^ (2 * (B y₀).card) *
        ∫ r, Real.exp (-(m * cornerEnergy B U r y₀)) ∂frameHaar SU2Group Nf Nc := by
  have hc : Continuous fun r : Site4D Nc × Site4D Nf → SU2Group ↦ cornerEnergy B U r y₀ := by
    have h1 : Continuous fun r : Site4D Nc × Site4D Nf → SU2Group ↦ (U, r) :=
      continuous_const.prodMk continuous_id
    have h2 := (continuous_cornerEnergy B y₀).comp h1
    exact h2
  refine excess_le hc.measurable (fun r ↦ abs_cornerEnergy_le B U r y₀) hm (pow_pos hh _) ?_
  refine (frame_mass_ge (B y₀) y₀ q₀ hh.le (hε.trans (smallBall_le_one ε)) hε).trans
    (measureReal_mono fun r hr ↦ ?_)
  have h1 := cornerEnergy_le_of_near B U r y₀ (q₀ := q₀) (ε := ε) hr
  change cornerEnergy B U r y₀ ≤ e₀ + τ / 2
  linarith

end Frames

/-! ## Section 4. Three independent sets of variables -/

section Three

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem integral_le_of_left {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {Φ Ψ : X × Y → ℝ} (hΦ : Integrable Φ (μ.prod ν)) (hΨ : Integrable Ψ (μ.prod ν)) {ε : ℝ}
    (h : ∀ y, ∫ x, Φ (x, y) ∂μ ≤ ε * ∫ x, Ψ (x, y) ∂μ) :
    ∫ q, Φ q ∂(μ.prod ν) ≤ ε * ∫ q, Ψ q ∂(μ.prod ν) := by
  rw [integral_prod_symm _ hΦ, integral_prod_symm _ hΨ, ← integral_const_mul]
  exact integral_mono hΦ.integral_prod_right (hΨ.integral_prod_right.const_mul ε) h

theorem integral_le_of_right {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {Φ Ψ : X × Y → ℝ} (hΦ : Integrable Φ (μ.prod ν)) (hΨ : Integrable Ψ (μ.prod ν)) {ε : ℝ}
    (h : ∀ x, ∫ y, Φ (x, y) ∂ν ≤ ε * ∫ y, Ψ (x, y) ∂ν) :
    ∫ q, Φ q ∂(μ.prod ν) ≤ ε * ∫ q, Ψ q ∂(μ.prod ν) := by
  rw [integral_prod _ hΦ, integral_prod _ hΨ, ← integral_const_mul]
  exact integral_mono hΦ.integral_prod_left (hΨ.integral_prod_left.const_mul ε) h

theorem ind_preimage {α β : Type*} (f : α → β) (S : Set β) (x : α) :
    (f ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) x = S.indicator (fun _ ↦ (1 : ℝ)) (f x) := by
  by_cases h : f x ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ f ⁻¹' S from h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ f ⁻¹' S from h)]

/-- **(4) `integral_three_le`.** AN EVENT OF ONE VARIABLE UNDER A JOINT DENSITY OF THREE. Let
    `J ≥ 0` be a density in `z`, `x`, `y`, and let the event `A` of `z` lead to one of some events
    `N i` of all three, `E i` of `x, y`, or to an event `b` of `x`. If the chance of `N i` over `z`
    alone is at most `ε₁` at all `x, y`, that of `E i` over `y` and `z` at most `ε₂` at all `x`, and
    that of `b` over `x` alone at most `ε₃` at all `y, z`, then the chance of `A` is at most the
    sum of these numbers, over the events. -/
theorem integral_three_le {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {J : Z × (X × Y) → ℝ} (hJ : Measurable J)
    (hJ0 : ∀ q, 0 ≤ J q) {B : ℝ} (hJB : ∀ q, |J q| ≤ B) {ι : Type*} (s : Finset ι) {A : Set Z}
    (hA : MeasurableSet A) {N : ι → Set (Z × (X × Y))} (hN : ∀ i, MeasurableSet (N i))
    {E : ι → Set (X × Y)} (hE : ∀ i, MeasurableSet (E i)) {b : Set X} (hb : MeasurableSet b)
    (hcover : ∀ q : Z × (X × Y), q.1 ∈ A →
      (∃ i ∈ s, q ∈ N i) ∨ (∃ i ∈ s, q.2 ∈ E i) ∨ q.2.1 ∈ b) {ε₁ ε₂ ε₃ : ℝ}
    (h₁ : ∀ i ∈ s, ∀ p, ∫ z, (N i).indicator (fun _ ↦ (1 : ℝ)) (z, p) * J (z, p) ∂ρ ≤
      ε₁ * ∫ z, J (z, p) ∂ρ)
    (h₂ : ∀ i ∈ s, ∀ x, ∫ y, (E i).indicator (fun _ ↦ (1 : ℝ)) (x, y) *
      ∫ z, J (z, (x, y)) ∂ρ ∂ν ≤ ε₂ * ∫ y, ∫ z, J (z, (x, y)) ∂ρ ∂ν)
    (h₃ : ∀ z y, ∫ x, b.indicator (fun _ ↦ (1 : ℝ)) x * J (z, (x, y)) ∂μ ≤
      ε₃ * ∫ x, J (z, (x, y)) ∂μ) :
    ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z * ∫ x, ∫ y, J (z, (x, y)) ∂ν ∂μ ∂ρ ≤
      (s.card * ε₁ + s.card * ε₂ + ε₃) * ∫ z, ∫ x, ∫ y, J (z, (x, y)) ∂ν ∂μ ∂ρ := by
  obtain ⟨P, hP⟩ : ∃ P : Measure (Z × (X × Y)), P = ρ.prod (μ.prod ν) := ⟨_, rfl⟩
  have hPp : IsProbabilityMeasure P := by
    rw [hP]
    infer_instance
  have hint : ∀ S : Set (Z × (X × Y)), MeasurableSet S →
      Integrable (fun q ↦ S.indicator (fun _ ↦ (1 : ℝ)) q * J q) P := fun S hS ↦
    integrable_bdd ((measurable_const.indicator hS).mul hJ) fun q ↦ abs_ind_mul_le _ q (hJB q)
  have hJi : Integrable J P := integrable_bdd hJ hJB
  have hsec : ∀ z, Integrable (fun p ↦ J (z, p)) (μ.prod ν) := fun z ↦
    integrable_bdd (hJ.comp measurable_prodMk_left) fun p ↦ hJB (z, p)
  have mA : MeasurableSet ((fun q : Z × (X × Y) ↦ q.1) ⁻¹' A) := measurable_fst hA
  have mE : ∀ i, MeasurableSet ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i) := fun i ↦
    measurable_snd (hE i)
  have mb : MeasurableSet ((fun q : Z × (X × Y) ↦ q.2.1) ⁻¹' b) := measurable_snd.fst hb
  have hT : ∫ z, ∫ x, ∫ y, J (z, (x, y)) ∂ν ∂μ ∂ρ = ∫ q, J q ∂P := by
    rw [hP] at hJi ⊢
    rw [integral_prod _ hJi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      (integral_prod _ (hsec z)).symm)
  have hL : ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z * ∫ x, ∫ y, J (z, (x, y)) ∂ν ∂μ ∂ρ =
      ∫ q, ((fun q : Z × (X × Y) ↦ q.1) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P := by
    have h := hint _ mA
    rw [hP] at h ⊢
    rw [integral_prod _ h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [ind_preimage]
    rw [integral_const_mul]
    exact congrArg (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) z * t) (integral_prod _ (hsec z)).symm
  have hpt : ∀ q, ((fun q : Z × (X × Y) ↦ q.1) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) q * J q ≤
      (∑ i ∈ s, (N i).indicator (fun _ ↦ (1 : ℝ)) q * J q) +
        (∑ i ∈ s, ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator (fun _ ↦ (1 : ℝ)) q * J q) +
          ((fun q : Z × (X × Y) ↦ q.2.1) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) q * J q := by
    intro q
    have n0 : ∀ S : Set (Z × (X × Y)), 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) q * J q := fun S ↦
      mul_nonneg (ind_nonneg S q) (hJ0 q)
    have s1 := Finset.sum_nonneg fun i (_ : i ∈ s) ↦ n0 (N i)
    have s2 := Finset.sum_nonneg fun i (_ : i ∈ s) ↦ n0 ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i)
    have s3 := n0 ((fun q : Z × (X × Y) ↦ q.2.1) ⁻¹' b)
    by_cases hq : q.1 ∈ A
    · rw [ind_preimage, Set.indicator_of_mem hq, one_mul]
      rcases hcover q hq with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h
      · have h5 := Finset.single_le_sum (fun i (_ : i ∈ s) ↦ n0 (N i)) hi
        rw [Set.indicator_of_mem h, one_mul] at h5
        linarith
      · have h5 := Finset.single_le_sum
          (fun i (_ : i ∈ s) ↦ n0 ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i)) hi
        rw [ind_preimage, Set.indicator_of_mem h, one_mul] at h5
        linarith
      · rw [ind_preimage (fun q : Z × (X × Y) ↦ q.2.1), Set.indicator_of_mem h, one_mul]
        linarith
    · rw [ind_preimage, Set.indicator_of_notMem hq, zero_mul]
      linarith
  have iF : Integrable (fun q ↦ ∑ i ∈ s, (N i).indicator (fun _ ↦ (1 : ℝ)) q * J q) P :=
    integrable_finsetSum s fun i _ ↦ hint _ (hN i)
  have iG : Integrable (fun q ↦ ∑ i ∈ s,
      ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator (fun _ ↦ (1 : ℝ)) q * J q) P :=
    integrable_finsetSum s fun i _ ↦ hint _ (mE i)
  have iFG : Integrable (fun q ↦ (∑ i ∈ s, (N i).indicator (fun _ ↦ (1 : ℝ)) q * J q) +
      ∑ i ∈ s, ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator (fun _ ↦ (1 : ℝ)) q * J q) P :=
    iF.add iG
  have hsplit : ∫ q, ((∑ i ∈ s, (N i).indicator (fun _ ↦ (1 : ℝ)) q * J q) +
        (∑ i ∈ s, ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator (fun _ ↦ (1 : ℝ)) q * J q) +
          ((fun q : Z × (X × Y) ↦ q.2.1) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) q * J q) ∂P =
      (∑ i ∈ s, ∫ q, (N i).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P) +
        (∑ i ∈ s, ∫ q, ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator (fun _ ↦ (1 : ℝ)) q *
          J q ∂P) +
          ∫ q, ((fun q : Z × (X × Y) ↦ q.2.1) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P := by
    rw [integral_add iFG (hint _ mb), integral_add iF iG,
      integral_finsetSum s fun i _ ↦ hint _ (hN i), integral_finsetSum s fun i _ ↦ hint _ (mE i)]
  have hsum : ∫ q, ((fun q : Z × (X × Y) ↦ q.1) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P ≤
      (∑ i ∈ s, ∫ q, (N i).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P) +
        (∑ i ∈ s, ∫ q, ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator (fun _ ↦ (1 : ℝ)) q *
          J q ∂P) +
          ∫ q, ((fun q : Z × (X × Y) ↦ q.2.1) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P := by
    rw [← hsplit]
    exact integral_mono (hint _ mA) (iFG.add (hint _ mb)) hpt
  have t1 : ∀ i ∈ s, ∫ q, (N i).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P ≤ ε₁ * ∫ q, J q ∂P := by
    intro i hi
    have h := hint _ (hN i)
    rw [hP] at h hJi ⊢
    exact integral_le_of_left h hJi (h₁ i hi)
  have t2 : ∀ i ∈ s, ∫ q, ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator (fun _ ↦ (1 : ℝ)) q *
      J q ∂P ≤ ε₂ * ∫ q, J q ∂P := by
    intro i hi
    have h := hint _ (mE i)
    rw [hP] at h hJi ⊢
    have e1 : ∀ p : X × Y, ∫ z, ((fun q : Z × (X × Y) ↦ q.2) ⁻¹' E i).indicator
        (fun _ ↦ (1 : ℝ)) (z, p) * J (z, p) ∂ρ =
          (E i).indicator (fun _ ↦ (1 : ℝ)) p * ∫ z, J (z, p) ∂ρ := fun p ↦ by
      simp only [ind_preimage]
      rw [integral_const_mul]
    have i2 := h.integral_prod_right
    simp only [e1] at i2
    rw [integral_prod_symm _ h, integral_prod_symm _ hJi]
    simp only [e1]
    exact integral_le_of_right i2 hJi.integral_prod_right (h₂ i hi)
  have t3 : ∫ q, ((fun q : Z × (X × Y) ↦ q.2.1) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) q * J q ∂P ≤
      ε₃ * ∫ q, J q ∂P := by
    have h := hint _ mb
    rw [hP] at h hJi ⊢
    refine integral_le_of_right h hJi fun z ↦ ?_
    have m4 : MeasurableSet ((fun p : X × Y ↦ p.1) ⁻¹' b) := measurable_fst hb
    have i4 : Integrable (fun p : X × Y ↦
        ((fun p : X × Y ↦ p.1) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) p * J (z, p)) (μ.prod ν) :=
      integrable_bdd ((measurable_const.indicator m4).mul (hJ.comp measurable_prodMk_left))
        fun p ↦ abs_ind_mul_le _ p (hJB (z, p))
    have h5 := integral_le_of_left i4 (hsec z) (ε := ε₃) fun y ↦ by
      simpa only [ind_preimage] using h₃ z y
    simpa only [ind_preimage] using h5
  rw [hL, hT]
  refine hsum.trans ?_
  have u1 := Finset.sum_le_sum t1
  have u2 := Finset.sum_le_sum t2
  rw [Finset.sum_const, nsmul_eq_mul] at u1 u2
  calc _ ≤ (s.card : ℝ) * (ε₁ * ∫ q, J q ∂P) + (s.card : ℝ) * (ε₂ * ∫ q, J q ∂P) +
        ε₃ * ∫ q, J q ∂P := add_le_add (add_le_add u1 u2) t3
    _ = _ := by ring

end Three

/-! ## Section 5. The coarse field of one step -/

section Links

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- The integral over the free links of a product over all links: the integrals of the factors of
    the free links times the factors of the others at their held values. -/
theorem integral_patch_prod (T : Link4D Nc → Prop) [DecidablePred T] (V : Link4D Nc → SU2Group)
    (g : Link4D Nc → SU2Group → ℝ) :
    ∫ v : Subtype T → SU2Group, ∏ ℓ, g ℓ (patchLinks T v V ℓ)
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) =
      (∏ ℓ : Subtype T, ∫ u, g ℓ u ∂probHaar SU2Group) * ∏ ℓ : {ℓ // ¬ T ℓ}, g ℓ (V ℓ) := by
  have h : ∀ v : Subtype T → SU2Group, ∏ ℓ, g ℓ (patchLinks T v V ℓ) =
      (∏ ℓ : Subtype T, g ℓ (v ℓ)) * ∏ ℓ : {ℓ // ¬ T ℓ}, g ℓ (V ℓ) := by
    intro v
    rw [← Fintype.prod_subtype_mul_prod_subtype T]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun ℓ _ ↦ ?_)
      (Finset.prod_congr rfl fun ℓ _ ↦ ?_)
    · exact congrArg (g ℓ) (patchLinks_of_pos T v V ℓ.2)
    · exact congrArg (g ℓ) (patchLinks_of_neg T v V ℓ.2)
  have h' : ∫ v : Subtype T → SU2Group, ∏ ℓ : Subtype T, g ℓ (v ℓ)
      ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) =
        ∏ ℓ : Subtype T, ∫ u, g ℓ u ∂probHaar SU2Group :=
    integral_fintype_prod_eq_prod fun (ℓ : Subtype T) (u : SU2Group) ↦ g ℓ u
  simp only [h]
  rw [integral_mul_const, h']

/-- A bound for one free link under its own factor holds under the product over all links. -/
theorem integral_patch_le (T : Link4D Nc → Prop) [DecidablePred T] (V : Link4D Nc → SU2Group)
    {g : Link4D Nc → SU2Group → ℝ} (hg : ∀ ℓ, Measurable (g ℓ)) (hg0 : ∀ ℓ u, 0 ≤ g ℓ u)
    {ℓ₀ : Link4D Nc} (h₀ : T ℓ₀) {K : SU2Group → ℝ} (hK : Measurable K) {ε : ℝ}
    (h : ∫ u, K u * g ℓ₀ u ∂probHaar SU2Group ≤ ε * ∫ u, g ℓ₀ u ∂probHaar SU2Group) :
    ∫ v : Subtype T → SU2Group, K (v ⟨ℓ₀, h₀⟩) * ∏ ℓ, g ℓ (patchLinks T v V ℓ)
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) ≤
      ε * ∫ v : Subtype T → SU2Group, ∏ ℓ, g ℓ (patchLinks T v V ℓ)
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) := by
  classical
  have e : ∀ v : Subtype T → SU2Group, ∏ ℓ, g ℓ (patchLinks T v V ℓ) =
      g ℓ₀ (v ⟨ℓ₀, h₀⟩) * ∏ ℓ ∈ Finset.univ.erase ℓ₀, g ℓ (patchLinks T v V ℓ) := by
    intro v
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ g ℓ (patchLinks T v V ℓ))
      (Finset.mem_univ ℓ₀), patchLinks_of_pos T v V h₀]
  have h' : ∫ v : Subtype T → SU2Group, K (v ⟨ℓ₀, h₀⟩) * g ℓ₀ (v ⟨ℓ₀, h₀⟩)
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) ≤
      ε * ∫ v : Subtype T → SU2Group, g ℓ₀ (v ⟨ℓ₀, h₀⟩)
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) := by
    have e₁ := integral_comp_eval (μ := fun _ : Subtype T ↦ probHaar SU2Group) (i := ⟨ℓ₀, h₀⟩)
      (f := fun u ↦ K u * g ℓ₀ u) (hK.mul (hg ℓ₀)).aestronglyMeasurable
    have e₂ := integral_comp_eval (μ := fun _ : Subtype T ↦ probHaar SU2Group) (i := ⟨ℓ₀, h₀⟩)
      (f := g ℓ₀) (hg ℓ₀).aestronglyMeasurable
    exact (le_of_eq e₁).trans (h.trans (le_of_eq (congrArg (fun x ↦ ε * x) e₂.symm)))
  simp only [e]
  refine integral_disjoint_le (μ := probHaar SU2Group) (fun i : Subtype T ↦ i = ⟨ℓ₀, h₀⟩)
    (K := fun v ↦ K (v ⟨ℓ₀, h₀⟩)) (F₁ := fun v ↦ g ℓ₀ (v ⟨ℓ₀, h₀⟩))
    (F₂ := fun v ↦ ∏ ℓ ∈ Finset.univ.erase ℓ₀, g ℓ (patchLinks T v V ℓ))
    (fun v v' hv ↦ congrArg K (hv _ rfl)) (fun v v' hv ↦ congrArg (g ℓ₀) (hv _ rfl))
    (fun v v' hv ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ congrArg (g ℓ) ?_)
    (fun v ↦ Finset.prod_nonneg fun ℓ _ ↦ hg0 ℓ _) h'
  by_cases hT : T ℓ
  · rw [patchLinks_of_pos T v V hT, patchLinks_of_pos T v' V hT]
    exact hv ⟨ℓ, hT⟩ fun h1 ↦ (Finset.ne_of_mem_erase hℓ) (congrArg Subtype.val h1)
  · rw [patchLinks_of_neg T v V hT, patchLinks_of_neg T v' V hT]

omit [∀ μ, NeZero (Nc μ)] in
/-- The law of a coarse link reads the frames of its two ends alone. -/
theorem linkLaw_congr (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → SU2Group)
    {r r' : Site4D Nc × Site4D Nf → SU2Group} {ℓ : Link4D Nc}
    (h₁ : ∀ z, r (ℓ.1, z) = r' (ℓ.1, z))
    (h₂ : ∀ z, r (shiftSite4D ℓ.1 ℓ.2, z) = r' (shiftSite4D ℓ.1 ℓ.2, z)) (v : SU2Group) :
    linkLaw χ a L w U r ℓ v = linkLaw χ a L w U r' ℓ v := by
  have h : ∀ z, framedLine L U r ℓ z = framedLine L U r' ℓ z := fun z ↦ by
    unfold framedLine
    rw [h₁, h₂]
  unfold linkLaw linePull
  simp only [h]

end Links

section Step

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(5) `coarseWeight`.** THE WEIGHT OF THE COARSE FIELD after one step with frames drawn at
    random, over the weight `W` of the fine field. -/
def coarseWeight (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (W : (Link4D Nf → SU2Group) → ℝ) (V : Link4D Nc → SU2Group) :
    ℝ :=
  ∫ U, W U * frameKer χ B m a L w U V ∂linkHaar4D SU2Group Nf

theorem continuous_mul_frameKer (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) {W : (Link4D Nf → SU2Group) → ℝ} (hW : Continuous W) :
    Continuous fun q : (Link4D Nc → SU2Group) × (Link4D Nf → SU2Group) ↦
      W q.2 * frameKer χ B m a L w q.2 q.1 := by
  have h1 : Continuous fun q : (Link4D Nc → SU2Group) × (Link4D Nf → SU2Group) ↦ (q.2, q.1) :=
    continuous_snd.prodMk continuous_fst
  have h2 := (continuous_frameKer (continuous_charPlaq SU2Group su2FundRep) B m a L w).comp h1
  exact (hW.comp continuous_snd).mul h2

/-- **(5) `continuous_coarseWeight`, `coarseWeight_pos`.** The weight of the coarse field is
    continuous and positive when that of the fine field is. -/
theorem continuous_coarseWeight (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) {W : (Link4D Nf → SU2Group) → ℝ} (hW : Continuous W) :
    Continuous (coarseWeight B m a L w W) :=
  continuous_integral_cont (f := fun (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group) ↦
    W U * frameKer χ B m a L w U V) (continuous_mul_frameKer B m a L w hW)

theorem coarseWeight_pos (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) {W : (Link4D Nf → SU2Group) → ℝ} (hW : Continuous W)
    (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → SU2Group) : 0 < coarseWeight B m a L w W V := by
  have h1 : Continuous fun U : Link4D Nf → SU2Group ↦ (V, U) :=
    continuous_const.prodMk continuous_id
  have h2 := (continuous_mul_frameKer B m a L w hW).comp h1
  exact integral_pos_cont h2 fun U ↦ mul_pos (hWpos U)
    (frameKer_pos (continuous_charPlaq SU2Group su2FundRep) B m a L w U V)

/-- The joint density of the frames and the coarse field is continuous in all its variables. -/
theorem continuous_frameDensity_joint (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) :
    Continuous fun q : ((Link4D Nf → SU2Group) × (Link4D Nc → SU2Group)) ×
      (Site4D Nc × Site4D Nf → SU2Group) ↦ frameDensity χ B m a L w q.1.1 q.2 q.1.2 := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have h2 : Continuous fun U : Link4D Nf → SU2Group ↦
      ∫ r', Real.exp (-(m * frameEnergy χ B U r')) ∂frameHaar SU2Group Nf Nc :=
    continuous_integral_cont (f := fun (U : Link4D Nf → SU2Group)
      (r' : Site4D Nc × Site4D Nf → SU2Group) ↦ Real.exp (-(m * frameEnergy χ B U r')))
      (continuous_frameExp hs B m)
  have h3 := (continuous_frameWeight hs B m a L w).div
    (h2.comp (continuous_fst.comp continuous_fst)) fun q ↦ (frameNorm_pos hs B m q.1.1).ne'
  exact h3

omit [∀ μ, NeZero (Nc μ)] in
theorem continuous_stepMean (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (ℓ : Link4D Nc) :
    Continuous fun q : (Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group) ↦
      stepMean L w q.1 q.2 ℓ := by
  have h1 : ∀ x, Continuous fun q : (Link4D Nf → SU2Group) ×
      (Site4D Nc × Site4D Nf → SU2Group) ↦ q.2 x := fun x ↦
    (continuous_apply x).comp continuous_snd
  have h2 : ∀ z, Continuous fun q : (Link4D Nf → SU2Group) ×
      (Site4D Nc × Site4D Nf → SU2Group) ↦
        Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D.lineHol q.1 z ℓ.2 L := fun z ↦
    (continuous_axisHol z ℓ.2 L).comp continuous_fst
  unfold stepMean framedLine
  refine continuous_finsetSum _ fun z _ ↦ ?_
  have h3 := ((h1 (ℓ.1, z)).inv.mul (h2 z)).mul (h1 (shiftSite4D ℓ.1 ℓ.2,
    Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D.along z ℓ.2 L))
  exact (continuous_quat.comp h3).const_smul (w ℓ z)

/-- The joint density of one step splits into the weight of the frames and the product of the laws
    of the coarse links. -/
theorem frameDensity_eq (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :
    frameDensity χ B m a L w U r V =
      Real.exp (-(m * frameEnergy χ B U r)) /
        (∫ r', Real.exp (-(m * frameEnergy χ B U r')) ∂frameHaar SU2Group Nf Nc) *
          ∏ ℓ, linkLaw χ a L w U r ℓ (V ℓ) := by
  unfold frameDensity
  rw [mul_div_right_comm]

end Step

/-! ## Section 6. The chance of a rough coarse plaquette at every outside -/

section Main

variable {Nf Nc : Fin 4 → ℕ}

/-- **(6) `sideOf`.** The four sides of a coarse plaquette. -/
def sideOf (P : Plaquette4D Nc) : Fin 4 → Link4D Nc :=
  ![(P.1, P.2.1.1), (shiftSite4D P.1 P.2.1.1, P.2.1.2), (shiftSite4D P.1 P.2.1.2, P.2.1.1),
    (P.1, P.2.1.2)]

/-- **(6) `cornerOf`.** The four corners of a coarse plaquette. -/
def cornerOf (P : Plaquette4D Nc) : Fin 4 → Site4D Nc :=
  ![P.1, shiftSite4D P.1 P.2.1.1, shiftSite4D (shiftSite4D P.1 P.2.1.1) P.2.1.2,
    shiftSite4D P.1 P.2.1.2]

/-- **(6) `HoldsCorners`.** The set `T` of the free coarse links holds every link with an end at one
    of the four corners of the plaquette. -/
def HoldsCorners (P : Plaquette4D Nc) (T : Link4D Nc → Prop) : Prop :=
  ∀ (j : Fin 4) (ℓ : Link4D Nc),
    ℓ.1 = cornerOf P j ∨ shiftSite4D ℓ.1 ℓ.2 = cornerOf P j → T ℓ

theorem side_mem {P : Plaquette4D Nc} {T : Link4D Nc → Prop} (hT : HoldsCorners P T)
    (j : Fin 4) : T (sideOf P j) := by
  fin_cases j
  · exact hT 0 _ (Or.inl rfl)
  · exact hT 1 _ (Or.inl rfl)
  · exact hT 3 _ (Or.inl rfl)
  · exact hT 0 _ (Or.inl rfl)

/-- One of the eight terms that bound a number `t` is an eighth of it. -/
theorem exists_large_of_le {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 0 < L) {M E : Fin 4 → ℝ}
    (h : t ≤ (√(2 * M 0) + √(2 * M 1) + √(2 * M 2) + √(2 * M 3)) +
      128 / L * (√(E 0) + √(E 1) + √(E 2) + √(E 3))) :
    (∃ j, t ^ 2 / 128 ≤ M j) ∨ ∃ j, (t * L) ^ 2 / 2 ^ 20 ≤ E j := by
  by_contra hno
  rw [not_or, not_exists, not_exists] at hno
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 : ∀ j, √(2 * M j) < t / 8 := fun j ↦ by
    have h2 := not_le.mp (hno.1 j)
    rw [Real.sqrt_lt' (by positivity), div_pow]
    linarith
  have h3 : ∀ j, √(E j) < t * L / 1024 := fun j ↦ by
    have h2 := not_le.mp (hno.2 j)
    have h4 : (t * L / 1024) ^ 2 = (t * L) ^ 2 / 2 ^ 20 := by
      rw [div_pow]
      norm_num
    rw [Real.sqrt_lt' (by positivity), h4]
    exact h2
  have h5 : 128 / (L : ℝ) * (√(E 0) + √(E 1) + √(E 2) + √(E 3)) ≤
      128 / L * (4 * (t * L / 1024)) :=
    mul_le_mul_of_nonneg_left (by linarith [h3 0, h3 1, h3 2, h3 3]) (by positivity)
  have h6 : 128 / (L : ℝ) * (4 * (t * L / 1024)) = t / 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hL0.ne']
    ring
  linarith [h1 0, h1 1, h1 2, h1 3]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(6) `noise_or_energy_of_rough`.** A rough coarse plaquette has a side with a large noise or a
    corner whose frames have a large energy, for every fine field, all frames and every coarse
    field. -/
theorem noise_or_energy_of_rough {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hNc : ∀ μ, 2 ≤ Nc μ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (P : Plaquette4D Nc) {t : ℝ} (ht : 0 < t)
    (h : t ^ 2 ≤ 2 - χ (plaquetteHolonomy4D V P)) :
    (∃ j, t ^ 2 / 128 ≤ noise (stepMean L (blockWeight L) U r (sideOf P j))
      (quat (V (sideOf P j)))) ∨
      ∃ j, (t * L) ^ 2 / 2 ^ 20 ≤ cornerEnergy (cubeLinks L) U r (cornerOf P j) := by
  obtain ⟨y, ⟨⟨i, k⟩, hik⟩⟩ := P
  have h1 := su2_block_plaquette_le hL hNf hNc U r V y hik
  have h2 : t ≤ ‖quat (plaquetteHolonomy4D V (y, ⟨(i, k), hik⟩)) - 1‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [charPlaq_eq_two_sub] at h
    linarith
  exact exists_large_of_le ht hL
    (M := fun j ↦ noise (stepMean L (blockWeight L) U r (sideOf (y, ⟨(i, k), hik⟩) j))
      (quat (V (sideOf (y, ⟨(i, k), hik⟩) j))))
    (E := fun j ↦ cornerEnergy (cubeLinks L) U r (cornerOf (y, ⟨(i, k), hik⟩) j)) (h2.trans h1)

theorem ind_congr {α β : Type*} {S : Set α} {S' : Set β} {x : α} {y : β} (h : x ∈ S ↔ y ∈ S') :
    S.indicator (fun _ ↦ (1 : ℝ)) x = S'.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.mp hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hy ↦ hx (h.mpr hy)]

/-- The chance of a large noise of one free side, the fine field and the frames held. -/
theorem side_chance_le {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (B : Site4D Nc → Finset (Link4D Nf)) (m : ℝ) {a : ℝ} (ha : 0 ≤ a) {c : ℝ} (hc : 0 ≤ c)
    (T : Link4D Nc → Prop) [DecidablePred T] {ℓ₀ : Link4D Nc} (h₀ : T ℓ₀) {τ h : ℝ} (hh : 0 < h)
    (hτ : h ≤ smallBall τ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) :
    ∫ v : Subtype T → SU2Group, {v : Subtype T → SU2Group | τ ≤ noise (stepMean L (blockWeight L)
        U r ℓ₀) (quat (v ⟨ℓ₀, h₀⟩))}.indicator (fun _ ↦ (1 : ℝ)) v *
          (c * frameDensity χ B m a L (blockWeight L) U r (patchLinks T v V))
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) ≤
      Real.exp (-(a * τ)) / h * ∫ v : Subtype T → SU2Group,
        c * frameDensity χ B m a L (blockWeight L) U r (patchLinks T v V)
          ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨g, hg⟩ : ∃ g : Link4D Nc → SU2Group → ℝ, ∀ ℓ, g ℓ =
      linkLaw χ a L (blockWeight L) U r ℓ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : SU2Group → ℝ, K = {u : SU2Group | τ ≤ noise (stepMean L (blockWeight L)
      U r ℓ₀) (quat u)}.indicator (fun _ ↦ (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = c * (Real.exp (-(m * frameEnergy χ B U r)) /
      ∫ r', Real.exp (-(m * frameEnergy χ B U r')) ∂frameHaar SU2Group Nf Nc) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact mul_nonneg hc (div_nonneg (Real.exp_pos _).le (frameNorm_pos hs B m U).le)
  have e : ∀ v : Subtype T → SU2Group,
      c * frameDensity χ B m a L (blockWeight L) U r (patchLinks T v V) =
        d * ∏ ℓ, g ℓ (patchLinks T v V ℓ) := by
    intro v
    simp only [hg]
    rw [frameDensity_eq, hd, mul_assoc]
  have hgc : ∀ ℓ, Continuous (g ℓ) := fun ℓ ↦ by
    rw [hg]
    exact (continuous_linkExp_right hs a L (blockWeight L) U r ℓ).div_const _
  have hKm : Measurable K := by
    rw [hK]
    exact measurable_const.indicator
      (isClosed_le continuous_const (continuous_noise _)).measurableSet
  have h1 : ∫ u, K u * g ℓ₀ u ∂probHaar SU2Group ≤
      Real.exp (-(a * τ)) / h * ∫ u, g ℓ₀ u ∂probHaar SU2Group := by
    rw [hg, hK, integral_linkLaw hs a L (blockWeight L) U r ℓ₀, mul_one]
    exact noise_chance_le (fun z ↦ blockWeight_nonneg L ℓ₀ z) (sum_blockWeight_eq_one hL hNf ℓ₀)
      ha hh hτ U r
  have h2 := integral_patch_le T V (fun ℓ ↦ (hgc ℓ).measurable) (fun ℓ u ↦ by
    rw [hg]
    exact (linkLaw_pos hs a L (blockWeight L) U r ℓ u).le) h₀ hKm h1
  have h3 : ∀ v : Subtype T → SU2Group, {v : Subtype T → SU2Group | τ ≤ noise (stepMean L
      (blockWeight L) U r ℓ₀) (quat (v ⟨ℓ₀, h₀⟩))}.indicator (fun _ ↦ (1 : ℝ)) v =
        K (v ⟨ℓ₀, h₀⟩) := fun v ↦ by
    rw [hK]
    exact ind_congr Iff.rfl
  simp only [h3, e]
  have h4 : ∀ v : Subtype T → SU2Group, K (v ⟨ℓ₀, h₀⟩) * (d * ∏ ℓ, g ℓ (patchLinks T v V ℓ)) =
      d * (K (v ⟨ℓ₀, h₀⟩) * ∏ ℓ, g ℓ (patchLinks T v V ℓ)) := fun v ↦ mul_left_comm _ _ _
  simp only [h4]
  rw [integral_const_mul, integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 hd0

/-- The chance of frames of one corner above the least energy, the fine field held and the free
    coarse links integrated: every link with an end at the corner is free. -/
theorem corner_chance_le {L : ℕ} (B : Site4D Nc → Finset (Link4D Nf)) {m a : ℝ} (hm : 0 ≤ m)
    (w : Link4D Nc → Site4D Nf → ℝ) {c : ℝ} (hc : 0 ≤ c) (T : Link4D Nc → Prop)
    [DecidablePred T] {y₀ : Site4D Nc}
    (hT : ∀ ℓ : Link4D Nc, ℓ.1 = y₀ ∨ shiftSite4D ℓ.1 ℓ.2 = y₀ → T ℓ) {e₀ τ ε h : ℝ} (hh : 0 < h)
    (hε : h ≤ smallBall ε) (hτ : 4 * √ε * (B y₀).card ≤ τ / 2) (U : Link4D Nf → SU2Group)
    {q₀ : Site4D Nf → SU2Group}
    (hq₀ : ∑ e ∈ B y₀, (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) ≤ e₀)
    (V : Link4D Nc → SU2Group) :
    ∫ r, {r | e₀ + τ ≤ cornerEnergy B U r y₀}.indicator (fun _ ↦ (1 : ℝ)) r *
        ∫ v : Subtype T → SU2Group, c * frameDensity χ B m a L w U r (patchLinks T v V)
          ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) ∂frameHaar SU2Group Nf Nc ≤
      Real.exp (-(m * (τ / 2))) / h ^ (2 * (B y₀).card) *
        ∫ r, ∫ v : Subtype T → SU2Group, c * frameDensity χ B m a L w U r (patchLinks T v V)
          ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) ∂frameHaar SU2Group Nf Nc := by
  classical
  have hs := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ r', Real.exp (-(m * frameEnergy χ B U r'))
      ∂frameHaar SU2Group Nf Nc := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZ]
    exact frameNorm_pos hs B m U
  obtain ⟨R, hR⟩ : ∃ R : (Site4D Nc × Site4D Nf → SU2Group) → ℝ, ∀ r, R r = c / Z *
      Real.exp (-(m * ∑ y ∈ Finset.univ.erase y₀, cornerEnergy B U r y)) *
        ∏ ℓ : {ℓ // ¬ T ℓ}, linkLaw χ a L w U r ℓ (V ℓ) := ⟨_, fun _ ↦ rfl⟩
  have e : ∀ r, ∫ v : Subtype T → SU2Group, c * frameDensity χ B m a L w U r (patchLinks T v V)
      ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) =
        Real.exp (-(m * cornerEnergy B U r y₀)) * R r := by
    intro r
    have e1 : ∀ v : Subtype T → SU2Group, c * frameDensity χ B m a L w U r (patchLinks T v V) =
        c * (Real.exp (-(m * frameEnergy χ B U r)) / Z) *
          ∏ ℓ, linkLaw χ a L w U r ℓ (patchLinks T v V ℓ) := fun v ↦ by
      rw [frameDensity_eq, ← hZ, mul_assoc]
    have e2 := integral_patch_prod T V (linkLaw χ a L w U r)
    have e3 : ∏ ℓ : Subtype T, ∫ u, linkLaw χ a L w U r ℓ u ∂probHaar SU2Group = 1 :=
      Finset.prod_eq_one fun ℓ _ ↦ integral_linkLaw hs a L w U r ℓ
    have e4 : Real.exp (-(m * frameEnergy χ B U r)) = Real.exp (-(m * cornerEnergy B U r y₀)) *
        Real.exp (-(m * ∑ y ∈ Finset.univ.erase y₀, cornerEnergy B U r y)) := by
      rw [frameEnergy_eq, ← Finset.add_sum_erase Finset.univ (fun y ↦ cornerEnergy B U r y)
        (Finset.mem_univ y₀), ← Real.exp_add]
      congr 1
      ring
    simp only [e1]
    rw [integral_const_mul, e2, e3, one_mul, hR, e4]
    ring
  simp only [e]
  refine integral_disjoint_le (μ := probHaar SU2Group)
    (fun x : Site4D Nc × Site4D Nf ↦ x.1 = y₀)
    (K := fun r ↦ {r | e₀ + τ ≤ cornerEnergy B U r y₀}.indicator (fun _ ↦ (1 : ℝ)) r)
    (F₁ := fun r ↦ Real.exp (-(m * cornerEnergy B U r y₀))) (F₂ := R) (fun r r' hr ↦ ?_)
    (fun r r' hr ↦ ?_) (fun r r' hr ↦ ?_) (fun r ↦ ?_)
    (frame_chance_le B U y₀ hm hh hε hτ hq₀)
  · have h1 : cornerEnergy B U r y₀ = cornerEnergy B U r' y₀ := by
      unfold cornerEnergy
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [hr (y₀, e.1) rfl, hr (y₀, shiftSite4D e.1 e.2) rfl]
    refine ind_congr ?_
    change e₀ + τ ≤ cornerEnergy B U r y₀ ↔ e₀ + τ ≤ cornerEnergy B U r' y₀
    rw [h1]
  · have h1 : cornerEnergy B U r y₀ = cornerEnergy B U r' y₀ := by
      unfold cornerEnergy
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [hr (y₀, e.1) rfl, hr (y₀, shiftSite4D e.1 e.2) rfl]
    change Real.exp (-(m * cornerEnergy B U r y₀)) = Real.exp (-(m * cornerEnergy B U r' y₀))
    rw [h1]
  · have h1 : ∀ y ∈ Finset.univ.erase y₀, cornerEnergy B U r y = cornerEnergy B U r' y := by
      intro y hy
      have hy0 : y ≠ y₀ := Finset.ne_of_mem_erase hy
      unfold cornerEnergy
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [hr (y, e.1) hy0, hr (y, shiftSite4D e.1 e.2) hy0]
    have h2 : ∀ ℓ : {ℓ // ¬ T ℓ}, linkLaw χ a L w U r ℓ (V ℓ) = linkLaw χ a L w U r' ℓ (V ℓ) :=
      fun ℓ ↦ linkLaw_congr a L w U (fun z ↦ hr (ℓ.1.1, z) fun h3 ↦ ℓ.2 (hT ℓ (Or.inl h3)))
        (fun z ↦ hr (shiftSite4D ℓ.1.1 ℓ.1.2, z) fun h3 ↦ ℓ.2 (hT ℓ (Or.inr h3))) (V ℓ)
    rw [hR, hR, Finset.sum_congr rfl h1, Finset.prod_congr rfl fun ℓ _ ↦ h2 ℓ]
  · rw [hR]
    exact mul_nonneg (mul_nonneg (div_nonneg hc hZ0.le) (Real.exp_pos _).le)
      (Finset.prod_nonneg fun ℓ _ ↦ (linkLaw_pos hs a L w U r ℓ (V ℓ)).le)

/-- **(6) `rough_integral_le`.** The chance of a rough coarse plaquette over its free links, the
    integrals written out: the noise of the four sides, the energy of the four corners, and the
    set `b` of fine fields off which every corner has frames of a small energy. -/
theorem rough_integral_le {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hNc : ∀ μ, 2 ≤ Nc μ) {m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) {W : (Link4D Nf → SU2Group) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (P : Plaquette4D Nc) {t : ℝ} (ht : 0 < t)
    (T : Link4D Nc → Prop) [DecidablePred T] (hT : HoldsCorners P T) {n : ℕ}
    (hn : ∀ y : Site4D Nc, (cubeLinks L y : Finset (Link4D Nf)).card ≤ n) {h₁ h₂ ε ε₃ : ℝ}
    (hh₁ : 0 < h₁) (hτ₁ : h₁ ≤ smallBall (t ^ 2 / 128)) (hh₂ : 0 < h₂) (hε : h₂ ≤ smallBall ε)
    (hnε : 4 * √ε * n ≤ (t * L) ^ 2 / 2 ^ 22) {b : Set (Link4D Nf → SU2Group)}
    (hb : MeasurableSet b)
    (hgood : ∀ U, U ∉ b → ∀ j, ∃ q₀ : Site4D Nf → SU2Group,
      ∑ e ∈ cubeLinks L (cornerOf P j),
        (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) ≤ (t * L) ^ 2 / 2 ^ 21)
    (hbad : ∀ (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group),
      ∫ U, b.indicator (fun _ ↦ (1 : ℝ)) U *
          (W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V)
            ∂linkHaar4D SU2Group Nf ≤
        ε₃ * ∫ U, W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V
          ∂linkHaar4D SU2Group Nf) (V : Link4D Nc → SU2Group) :
    ∫ v : Subtype T → SU2Group, {v : Subtype T → SU2Group |
        t ^ 2 ≤ 2 - χ (plaquetteHolonomy4D (patchLinks T v V) P)}.indicator (fun _ ↦ (1 : ℝ)) v *
          coarseWeight (cubeLinks L) m a L (blockWeight L) W (patchLinks T v V)
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) ≤
      (4 * (Real.exp (-(a * (t ^ 2 / 128))) / h₁) +
        4 * (Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) / h₂ ^ (2 * n)) + ε₃) *
        ∫ v : Subtype T → SU2Group,
          coarseWeight (cubeLinks L) m a L (blockWeight L) W (patchLinks T v V)
            ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hpatch : Continuous fun v : Subtype T → SU2Group ↦ patchLinks T v V := by
    have c1 : Continuous fun v : Subtype T → SU2Group ↦ (V, v) :=
      continuous_const.prodMk continuous_id
    have c2 := (continuous_patchLinks_pair SU2Group T).comp c1
    exact c2
  obtain ⟨J, hJ, hJc⟩ : ∃ J : (Subtype T → SU2Group) ×
      ((Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group)) → ℝ,
      (∀ v U r, J (v, (U, r)) = W U *
        frameDensity χ (cubeLinks L) m a L (blockWeight L) U r (patchLinks T v V)) ∧
          Continuous J := by
    refine ⟨fun q ↦ W q.2.1 * frameDensity χ (cubeLinks L) m a L (blockWeight L) q.2.1 q.2.2
      (patchLinks T q.1 V), fun _ _ _ ↦ rfl, ?_⟩
    have c1 : Continuous fun q : (Subtype T → SU2Group) ×
        ((Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group)) ↦
          ((q.2.1, patchLinks T q.1 V), q.2.2) :=
      ((continuous_fst.comp continuous_snd).prodMk (hpatch.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)
    have c2 := (continuous_frameDensity_joint (cubeLinks L) m a L (blockWeight L)).comp c1
    exact (hW.comp (continuous_fst.comp continuous_snd)).mul c2
  have hJ0 : ∀ q, 0 ≤ J q := by
    rintro ⟨v, U, r⟩
    rw [hJ]
    exact mul_nonneg (hWpos U).le
      (frameDensity_pos hs (cubeLinks L) m a L (blockWeight L) U r _).le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ q, |J q| ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hJc.continuousOn
    exact ⟨K, fun q ↦ by
      rw [← Real.norm_eq_abs]
      exact hK q (Set.mem_univ q)⟩
  obtain ⟨A, hA⟩ : ∃ A : Set (Subtype T → SU2Group), A = {v : Subtype T → SU2Group |
      t ^ 2 ≤ 2 - χ (plaquetteHolonomy4D (patchLinks T v V) P)} := ⟨_, rfl⟩
  have mA : MeasurableSet A := by
    rw [hA]
    exact (isClosed_le continuous_const (continuous_const.sub
      (hs.comp ((continuous_plaquetteHolonomy4D SU2Group P).comp hpatch)))).measurableSet
  obtain ⟨N, hN⟩ : ∃ N : Fin 4 → Set ((Subtype T → SU2Group) ×
      ((Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group))), ∀ j, N j =
        {q | t ^ 2 / 128 ≤ noise (stepMean L (blockWeight L) q.2.1 q.2.2 (sideOf P j))
          (quat (q.1 ⟨sideOf P j, side_mem hT j⟩))} := ⟨_, fun _ ↦ rfl⟩
  have mN : ∀ j, MeasurableSet (N j) := by
    intro j
    rw [hN]
    have c1 := (continuous_stepMean (Nf := Nf) L (blockWeight L) (sideOf P j)).comp
      (continuous_snd : Continuous fun q : (Subtype T → SU2Group) ×
        ((Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group)) ↦ q.2)
    have c2 : Continuous fun q : (Subtype T → SU2Group) ×
        ((Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group)) ↦
          quat (q.1 ⟨sideOf P j, side_mem hT j⟩) :=
      continuous_quat.comp ((continuous_apply _).comp continuous_fst)
    have c3 : Continuous fun q : (Subtype T → SU2Group) ×
        ((Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group)) ↦
          noise (stepMean L (blockWeight L) q.2.1 q.2.2 (sideOf P j))
            (quat (q.1 ⟨sideOf P j, side_mem hT j⟩)) := by
      unfold noise
      exact c1.norm.sub (c1.inner c2)
    exact (isClosed_le continuous_const c3).measurableSet
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → Set ((Link4D Nf → SU2Group) ×
      (Site4D Nc × Site4D Nf → SU2Group)), ∀ j, E j =
        {p | p.1 ∉ b ∧ (t * L) ^ 2 / 2 ^ 20 ≤ cornerEnergy (cubeLinks L) p.1 p.2 (cornerOf P j)} :=
    ⟨_, fun _ ↦ rfl⟩
  have mE : ∀ j, MeasurableSet (E j) := by
    intro j
    rw [hE]
    have c1 : MeasurableSet {p : (Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group) |
        (t * L) ^ 2 / 2 ^ 20 ≤ cornerEnergy (cubeLinks L) p.1 p.2 (cornerOf P j)} :=
      (isClosed_le continuous_const
        (continuous_cornerEnergy (cubeLinks L) (cornerOf P j))).measurableSet
    exact (measurable_fst hb.compl).inter c1
  have hcover : ∀ q : (Subtype T → SU2Group) ×
      ((Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group)), q.1 ∈ A →
        (∃ i ∈ Finset.univ, q ∈ N i) ∨ (∃ i ∈ Finset.univ, q.2 ∈ E i) ∨ q.2.1 ∈ b := by
    rintro ⟨v, U, r⟩ hq
    rw [hA] at hq
    rcases noise_or_energy_of_rough hL hNf hNc U r (patchLinks T v V) P ht hq with
      ⟨j, hj⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨j, Finset.mem_univ j, ?_⟩
      rw [patchLinks_of_pos T v V (side_mem hT j)] at hj
      rw [hN]
      exact hj
    · by_cases hU : U ∈ b
      · exact Or.inr (Or.inr hU)
      · refine Or.inr (Or.inl ⟨j, Finset.mem_univ j, ?_⟩)
        rw [hE]
        exact ⟨hU, hj⟩
  have k₁ : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      ∀ p : (Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group),
        ∫ v, (N j).indicator (fun _ ↦ (1 : ℝ)) (v, p) * J (v, p)
          ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) ≤
            Real.exp (-(a * (t ^ 2 / 128))) / h₁ *
              ∫ v, J (v, p) ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) := by
    rintro j - ⟨U, r⟩
    have h := side_chance_le hL hNf (cubeLinks L) m ha (hWpos U).le T (side_mem hT j) hh₁ hτ₁
      U r V
    have e : ∀ v, (N j).indicator (fun _ ↦ (1 : ℝ)) (v, (U, r)) =
        {v : Subtype T → SU2Group | t ^ 2 / 128 ≤ noise (stepMean L (blockWeight L) U r
          (sideOf P j)) (quat (v ⟨sideOf P j, side_mem hT j⟩))}.indicator
            (fun _ ↦ (1 : ℝ)) v := fun v ↦ by
      rw [hN]
      exact ind_congr Iff.rfl
    simp only [e, hJ]
    exact h
  have k₂ : ∀ j ∈ (Finset.univ : Finset (Fin 4)), ∀ U : Link4D Nf → SU2Group,
      ∫ r, (E j).indicator (fun _ ↦ (1 : ℝ)) (U, r) *
        ∫ v, J (v, (U, r)) ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group)
          ∂frameHaar SU2Group Nf Nc ≤
        Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) / h₂ ^ (2 * n) *
          ∫ r, ∫ v, J (v, (U, r)) ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group)
            ∂frameHaar SU2Group Nf Nc := by
    intro j _ U
    have hpos : 0 ≤ ∫ r, ∫ v, J (v, (U, r)) ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group)
        ∂frameHaar SU2Group Nf Nc :=
      integral_nonneg fun r ↦ integral_nonneg fun v ↦ hJ0 _
    by_cases hU : U ∈ b
    · have e : ∀ r, (E j).indicator (fun _ ↦ (1 : ℝ)) (U, r) = 0 := fun r ↦ by
        rw [hE]
        exact Set.indicator_of_notMem (fun h ↦ h.1 hU) _
      simp only [e, zero_mul, integral_zero]
      exact mul_nonneg (div_pos (Real.exp_pos _) (pow_pos hh₂ _)).le hpos
    · obtain ⟨q₀, hq₀⟩ := hgood U hU j
      have hcard := hn (cornerOf P j)
      have e₁ : (t * L) ^ 2 / 2 ^ 21 + (t * L) ^ 2 / 2 ^ 21 = (t * L) ^ 2 / 2 ^ 20 := by ring
      have e₂ : (t * L) ^ 2 / 2 ^ 21 / 2 = (t * L) ^ 2 / 2 ^ 22 := by ring
      have hτ : 4 * √ε * (cubeLinks L (cornerOf P j) : Finset (Link4D Nf)).card ≤
          (t * L) ^ 2 / 2 ^ 21 / 2 := by
        rw [e₂]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)).trans hnε
      have h := corner_chance_le (L := L) (cubeLinks L) hm (blockWeight L) (a := a) (hWpos U).le T
        (y₀ := cornerOf P j) (fun ℓ hℓ ↦ hT j ℓ hℓ) hh₂ hε hτ U hq₀ V
      rw [e₁, e₂] at h
      have e : ∀ r, (E j).indicator (fun _ ↦ (1 : ℝ)) (U, r) =
          {r : Site4D Nc × Site4D Nf → SU2Group | (t * L) ^ 2 / 2 ^ 20 ≤
            cornerEnergy (cubeLinks L) U r (cornerOf P j)}.indicator (fun _ ↦ (1 : ℝ)) r :=
        fun r ↦ by
          rw [hE]
          exact ind_congr ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨hU, h1⟩⟩
      have hw : Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) /
          h₂ ^ (2 * (cubeLinks L (cornerOf P j) : Finset (Link4D Nf)).card) ≤
            Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) / h₂ ^ (2 * n) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hh₂ _)
          (pow_le_pow_of_le_one hh₂.le (hε.trans (smallBall_le_one ε))
            (Nat.mul_le_mul_left 2 hcard))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hpos)
      simp only [e, hJ]
      exact h
  have k₃ : ∀ (v : Subtype T → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group),
      ∫ U, b.indicator (fun _ ↦ (1 : ℝ)) U * J (v, (U, r)) ∂linkHaar4D SU2Group Nf ≤
        ε₃ * ∫ U, J (v, (U, r)) ∂linkHaar4D SU2Group Nf := by
    intro v r
    simp only [hJ]
    exact hbad r _
  have key := integral_three_le (μ := linkHaar4D SU2Group Nf) (ν := frameHaar SU2Group Nf Nc)
    (ρ := Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) hJc.measurable hJ0 hK Finset.univ mA
    mN mE hb hcover k₁ k₂ k₃
  have hcw : ∀ v, ∫ U, ∫ r, J (v, (U, r)) ∂frameHaar SU2Group Nf Nc ∂linkHaar4D SU2Group Nf =
      coarseWeight (cubeLinks L) m a L (blockWeight L) W (patchLinks T v V) := by
    intro v
    unfold coarseWeight
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change ∫ r, J (v, (U, r)) ∂frameHaar SU2Group Nf Nc = W U *
      frameKer χ (cubeLinks L) m a L (blockWeight L) U (patchLinks T v V)
    simp only [hJ]
    rw [integral_const_mul, integral_frameDensity]
  simp only [hcw] at key
  rw [Finset.card_univ, Fintype.card_fin] at key
  push_cast at key
  rw [hA] at key
  exact key

/-- **(6) `su2_rough_coarse_chance_le`.** A ROUGH COARSE PLAQUETTE IS RARE AT EVERY OUTSIDE. One
    step of side `L` with random frames is taken over ANY continuous positive weight `W` of the
    fine field. For every set `T` of free coarse links that holds all links with an end at a corner
    of the plaquette `P` and EVERY VALUE `V` of the coarse field off `T`, the chance of
    `t² ≤ 2 - Re tr V(∂P)` is at most the sum of three numbers: four times `exp (-a t²/128) / h₁`
    for the noise of the sides, four times `exp (-m (t L)² / 2²²) / h₂ ^ (2 n)` for the frames of
    the corners, and the chance `ε₃`, at all frames and every coarse field, of the set `b` of fine
    fields off which every corner has frames with an energy of at most `(t L)² / 2²¹`. -/
theorem su2_rough_coarse_chance_le {Nx : Fin 4 → ℕ} [∀ μ, NeZero (Nx μ)] {L : ℕ} (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 2 ≤ Nc μ) {m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    {W : (Link4D Nf → SU2Group) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (P : Plaquette4D Nc) {t : ℝ} (ht : 0 < t) (T : Link4D Nc → Prop) [DecidablePred T]
    (hT : HoldsCorners P T) {n : ℕ}
    (hn : ∀ y : Site4D Nc, (cubeLinks L y : Finset (Link4D Nf)).card ≤ n) {h₁ h₂ ε ε₃ : ℝ}
    (hh₁ : 0 < h₁) (hτ₁ : h₁ ≤ smallBall (t ^ 2 / 128)) (hh₂ : 0 < h₂) (hε : h₂ ≤ smallBall ε)
    (hnε : 4 * √ε * n ≤ (t * L) ^ 2 / 2 ^ 22) {b : Set (Link4D Nf → SU2Group)}
    (hb : MeasurableSet b)
    (hgood : ∀ U, U ∉ b → ∀ j, ∃ q₀ : Site4D Nf → SU2Group,
      ∑ e ∈ cubeLinks L (cornerOf P j),
        (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) ≤ (t * L) ^ 2 / 2 ^ 21)
    (hbad : ∀ (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group),
      ∫ U, b.indicator (fun _ ↦ (1 : ℝ)) U *
          (W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V)
            ∂linkHaar4D SU2Group Nf ≤
        ε₃ * ∫ U, W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V
          ∂linkHaar4D SU2Group Nf) (Vx : Link4D Nx → SU2Group) (V : Link4D Nc → SU2Group) :
    stepSetCondExpectW SU2Group (Nf := Nc) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
        (coarseWeight (cubeLinks L) m a L (blockWeight L) W) T
        (fun V' ↦ {g : SU2Group | t ^ 2 ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ))
          (plaquetteHolonomy4D V' P)) Vx V ≤
      4 * (Real.exp (-(a * (t ^ 2 / 128))) / h₁) +
        4 * (Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) / h₂ ^ (2 * n)) + ε₃ := by
  have hpatch : Continuous fun v : Subtype T → SU2Group ↦ patchLinks T v V := by
    have c1 : Continuous fun v : Subtype T → SU2Group ↦ (V, v) :=
      continuous_const.prodMk continuous_id
    have c2 := (continuous_patchLinks_pair SU2Group T).comp c1
    exact c2
  have c3 := (continuous_coarseWeight (cubeLinks L) m a L (blockWeight L) hW).comp hpatch
  have hpos : 0 < ∫ v : Subtype T → SU2Group,
      coarseWeight (cubeLinks L) m a L (blockWeight L) W (patchLinks T v V)
        ∂(Measure.pi fun _ : Subtype T ↦ probHaar SU2Group) :=
    integral_pos_cont c3 fun v ↦ coarseWeight_pos (cubeLinks L) m a L (blockWeight L) hW hWpos _
  rw [stepSetCondExpectW_zero SU2Group continuous_const, div_le_iff₀ hpos]
  have h := rough_integral_le hL hNf hNc hm ha hW hWpos P ht T hT hn hh₁ hτ₁ hh₂ hε hnε hb hgood
    hbad V
  have e : ∀ v : Subtype T → SU2Group,
      coarseWeight (cubeLinks L) m a L (blockWeight L) W (patchLinks T v V) *
        {g : SU2Group | t ^ 2 ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ))
          (plaquetteHolonomy4D (patchLinks T v V) P) =
      {v : Subtype T → SU2Group | t ^ 2 ≤ 2 - χ (plaquetteHolonomy4D
        (patchLinks T v V) P)}.indicator (fun _ ↦ (1 : ℝ)) v *
          coarseWeight (cubeLinks L) m a L (blockWeight L) W (patchLinks T v V) := by
    intro v
    rw [mul_comm]
    exact congrArg (fun x ↦ x * coarseWeight (cubeLinks L) m a L (blockWeight L) W
      (patchLinks T v V)) (ind_congr Iff.rfl)
  simp only [e]
  exact h

end Main

/-! ## Section 7. The fine plaquettes of the four cubes -/

section Cubes

/-- The integral over a set that some sets cover is at most the sum over these sets. -/
theorem integral_cover_le {Y ι : Type*} [MeasurableSpace Y] {ν : Measure Y} (s : Finset ι)
    {S : ι → Set Y} {ω : Y → ℝ} (hω : ∀ y, 0 ≤ ω y)
    (hint : ∀ i ∈ s, Integrable (fun y ↦ (S i).indicator (fun _ ↦ (1 : ℝ)) y * ω y) ν)
    {b : Set Y} (hb : Integrable (fun y ↦ b.indicator (fun _ ↦ (1 : ℝ)) y * ω y) ν)
    (hcov : ∀ y ∈ b, ∃ i ∈ s, y ∈ S i) {ε I : ℝ}
    (h : ∀ i ∈ s, ∫ y, (S i).indicator (fun _ ↦ (1 : ℝ)) y * ω y ∂ν ≤ ε * I) :
    ∫ y, b.indicator (fun _ ↦ (1 : ℝ)) y * ω y ∂ν ≤ s.card * (ε * I) := by
  have h0 : ∀ i y, 0 ≤ (S i).indicator (fun _ ↦ (1 : ℝ)) y * ω y := fun i y ↦
    mul_nonneg (ind_nonneg (S i) y) (hω y)
  have h1 : ∀ y, b.indicator (fun _ ↦ (1 : ℝ)) y * ω y ≤
      ∑ i ∈ s, (S i).indicator (fun _ ↦ (1 : ℝ)) y * ω y := by
    intro y
    by_cases hy : y ∈ b
    · obtain ⟨i, hi, hyi⟩ := hcov y hy
      have h2 := Finset.single_le_sum (fun i (_ : i ∈ s) ↦ h0 i y) hi
      rw [Set.indicator_of_mem hyi] at h2
      rw [Set.indicator_of_mem hy]
      exact h2
    · rw [Set.indicator_of_notMem hy, zero_mul]
      exact Finset.sum_nonneg fun i _ ↦ h0 i y
  have h2 := integral_mono hb (integrable_finsetSum s hint) h1
  rw [integral_finsetSum s hint] at h2
  refine h2.trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

theorem card_innerPlaqs_le {N : Fin 4 → ℕ} (x₀ : Site4D N) (n : ℕ) :
    ((innerPlaqs x₀ n).card : ℝ) ≤ 6 * (n : ℝ) ^ 4 := by
  have h0 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  have h1 : (innerPlaqs x₀ n).card ≤ n ^ 4 * 6 := by
    unfold innerPlaqs
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (le_of_eq ?_))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      h0]
  have h2 : ((innerPlaqs x₀ n).card : ℝ) ≤ (n : ℝ) ^ 4 * 6 := by exact_mod_cast h1
  linarith

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(7) `cubeBase`.** The first fine site of the cube of side `3 L` about a coarse site. -/
def cubeBase (L : ℕ) (y : Site4D Nc) : Site4D Nf := blockBase L fun μ ↦ y μ - 1

/-- **(7) `cubeLinks_subset_innerLinks`.** On a torus with at least four blocks a side the links of
    the cube about a coarse site are inner links of a cube with `3 L` sites a side. -/
theorem cubeLinks_subset_innerLinks (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hNc : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc) :
    (cubeLinks L y : Finset (Link4D Nf)) ⊆ innerLinks (cubeBase L y) (3 * L) := by
  classical
  intro e he
  obtain ⟨x, κ⟩ := e
  unfold cubeLinks at he
  obtain ⟨-, ⟨t, ht⟩, ⟨t', ht'⟩⟩ := Finset.mem_filter.mp he
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℕ, ∀ μ, a μ = L * (t μ : ℕ) + (x μ).val % L := ⟨_, fun _ ↦ rfl⟩
  have h1 : x = pt (cubeBase L y) a := by
    have h2 : x = pt (cubeBase L y) fun μ ↦ L * (t μ : ℕ) + (x μ).val % L :=
      eq_pt_of_coarseOf hNf (fun μ ↦ y μ - 1 : Site4D Nc) (fun μ ↦ (t μ : ℕ)) fun μ ↦ by
        have h3 : (coarseOf L x : Site4D Nc) μ + 1 = y μ + ((t μ : ℕ) : ZMod (Nc μ)) := ht μ
        change (coarseOf L x : Site4D Nc) μ = y μ - 1 + ((t μ : ℕ) : ZMod (Nc μ))
        linear_combination h3
    exact h2.trans (congrArg (pt (cubeBase L y)) (funext fun μ ↦ (ha μ).symm))
  have h4 : ∀ μ, a μ < 3 * L := fun μ ↦ by
    rw [ha μ]
    have h5 := Nat.mod_lt (x μ).val hL
    have h6 : (t μ : ℕ) ≤ 2 := by
      have h7 := (t μ).isLt
      omega
    have h7 := Nat.mul_le_mul_left L h6
    omega
  have h5 : a κ + 1 < 3 * L := by
    by_contra h6
    have h7 : a κ + 1 = L * 3 := by
      have h8 := h4 κ
      omega
    have h9 : (coarseOf L (shiftSite4D x κ) : Site4D Nc) κ =
        y κ - 1 + ((3 : ℕ) : ZMod (Nc κ)) := by
      rw [h1, shift_pt]
      unfold cubeBase
      rw [coarseOf_pt hL hNf, Function.update_self, h7, Nat.mul_div_cancel_left 3 hL]
    have h10 : (coarseOf L (shiftSite4D x κ) : Site4D Nc) κ + 1 =
        y κ + ((t' κ : ℕ) : ZMod (Nc κ)) := ht' κ
    rw [h9] at h10
    have h11 : ((3 : ℕ) : ZMod (Nc κ)) = ((t' κ : ℕ) : ZMod (Nc κ)) := by
      linear_combination h10
    have h12 := congrArg ZMod.val h11
    have h13 := hNc κ
    have h14 := (t' κ).isLt
    have h15 : ((3 : ℕ) : ZMod (Nc κ)).val = 3 := ZMod.val_natCast_of_lt (by omega)
    have h16 : ((t' κ : ℕ) : ZMod (Nc κ)).val = (t' κ : ℕ) := ZMod.val_natCast_of_lt (by omega)
    rw [h15, h16] at h12
    omega
  rw [h1]
  exact mem_innerLinks _ h4 h5

theorem card_cubeLinks_le_side (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) : (cubeLinks L y : Finset (Link4D Nf)).card ≤ 4 * (3 * L) ^ 4 := by
  refine (Finset.card_le_card (cubeLinks_subset_innerLinks hL hNf hNc y)).trans ?_
  have h := card_innerLinks_le (cubeBase L y : Site4D Nf) (3 * L)
  exact_mod_cast h

/-- **(7) `exists_frames_of_good`.** If all plaquettes of the cube with `3 L` sites a side have a
    defect of at most `δ`, then the corner has frames with an energy of at most `13122 L⁶ δ`. -/
theorem exists_frames_of_good (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (U : Link4D Nf → SU2Group) (y : Site4D Nc)
    (h : ∀ p ∈ innerPlaqs (cubeBase L y : Site4D Nf) (3 * L),
      2 - χ (plaquetteHolonomy4D U p) ≤ δ) :
    ∃ q₀ : Site4D Nf → SU2Group, ∑ e ∈ cubeLinks L y,
      (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) ≤ 13122 * (L : ℝ) ^ 6 * δ := by
  have hN : ∀ μ, 3 * L ≤ Nf μ := fun μ ↦ by
    rw [hNf μ, Nat.mul_comm 3 L]
    have h1 := hNc μ
    exact Nat.mul_le_mul_left L (by omega)
  obtain ⟨q, hq⟩ := su2_exists_frames (by omega : 0 < 3 * L) hN U (cubeBase L y) ∅
  refine ⟨q, ?_⟩
  have h0 : ∀ g : SU2Group, 0 ≤ 2 - χ g := fun g ↦ by
    have h1 := (abs_le.mp (abs_su2_le g)).2
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ p ∈ (innerPlaqs (cubeBase L y : Site4D Nf) (3 * L)).filter
      (· ∉ (∅ : Finset (Plaquette4D Nf))), (2 - χ (plaquetteHolonomy4D U p)) := ⟨_, rfl⟩
  have h1 : S ≤ 486 * (L : ℝ) ^ 4 * δ := by
    have h2 := Finset.sum_le_card_nsmul ((innerPlaqs (cubeBase L y : Site4D Nf) (3 * L)).filter
      (· ∉ (∅ : Finset (Plaquette4D Nf)))) (fun p ↦ 2 - χ (plaquetteHolonomy4D U p)) δ
        fun p hp ↦ h p (Finset.mem_filter.mp hp).1
    rw [← hS, nsmul_eq_mul] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hδ)
    refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
    refine (card_innerPlaqs_le _ _).trans (le_of_eq ?_)
    push_cast
    ring
  have h3 : ((innerPlaqs (cubeBase L y : Site4D Nf) (3 * L)).filter
      (· ∈ (∅ : Finset (Plaquette4D Nf)))).card = 0 := by simp
  have h6 : ((3 * L : ℕ) : ℝ) = 3 * (L : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [← hS, h3, h6, Nat.cast_zero, mul_zero, add_zero] at hq
  have h4 : ∑ e ∈ cubeLinks L y, (χ 1 - χ ((q e.1)⁻¹ * U e * q (shiftSite4D e.1 e.2))) ≤
      ∑ e ∈ innerLinks (cubeBase L y : Site4D Nf) (3 * L),
        (2 - χ ((q e.1)⁻¹ * U e * q (shiftSite4D e.1 e.2))) := by
    simp only [charPlaq_one_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (cubeLinks_subset_innerLinks hL hNf hNc y)
      fun e _ _ ↦ h0 _
  refine h4.trans (hq.trans ?_)
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 27 * (L : ℝ) ^ 2)
  calc 3 * (3 * (L : ℝ)) ^ 2 * S = 27 * (L : ℝ) ^ 2 * S := by ring
    _ ≤ 27 * (L : ℝ) ^ 2 * (486 * (L : ℝ) ^ 4 * δ) := h5
    _ = 13122 * (L : ℝ) ^ 6 * δ := by ring

/-- **(7) `cubePlaqs`.** The fine plaquettes of the four cubes about the corners of a coarse
    plaquette. -/
def cubePlaqs (L : ℕ) (P : Plaquette4D Nc) : Finset (Plaquette4D Nf) :=
  (Finset.univ : Finset (Fin 4)).biUnion fun j ↦ innerPlaqs (cubeBase L (cornerOf P j)) (3 * L)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem card_cubePlaqs_le (P : Plaquette4D Nc) :
    ((cubePlaqs L P : Finset (Plaquette4D Nf)).card : ℝ) ≤ 1944 * (L : ℝ) ^ 4 := by
  unfold cubePlaqs
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ card_innerPlaqs_le _ _).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Cubes

section OneStep

/-- **(7) `su2_rough_coarse_chance_of_fine`.** ONE STEP KEEPS THE RARENESS OF ROUGH PLAQUETTES AT
    EVERY OUTSIDE. For every threshold `t > 0` and every side `L` there is a number `C` such that
    for every torus with at least four blocks a side, ANY continuous positive weight `W` of the fine
    field and all sharpnesses `m, a ≥ 0` of the step: if under `W` times the density of the frames
    `r` and the coarse field `V'` every fine plaquette has a defect of at least `δ` with a chance of
    at most `ε₀`, at all `r` and `V'`, with `13122 L⁴ δ ≤ t² / 2²¹`, then a coarse plaquette `P` has
    a defect of at least `t²` with a chance of at most
    `C (exp (-a t² / 128) + exp (-m (t L)² / 2²²) + ε₀)`, for every set of free coarse links that
    holds the links at its corners and EVERY VALUE of the coarse field off this set. -/
theorem su2_rough_coarse_chance_of_fine {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Nf Nc Nx : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      [∀ μ, NeZero (Nx μ)] (m a δ ε₀ : ℝ) (W : (Link4D Nf → SU2Group) → ℝ) (P : Plaquette4D Nc)
      (T : Link4D Nc → Prop) [DecidablePred T] (Vx : Link4D Nx → SU2Group)
      (V : Link4D Nc → SU2Group),
      (∀ μ, Nf μ = L * Nc μ) → (∀ μ, 4 ≤ Nc μ) → 0 ≤ m → 0 ≤ a → 0 ≤ δ →
      13122 * (L : ℝ) ^ 4 * δ ≤ t ^ 2 / 2 ^ 21 → 0 ≤ ε₀ → Continuous W → (∀ U, 0 < W U) →
      HoldsCorners P T →
      (∀ (p : Plaquette4D Nf) (r : Site4D Nc × Site4D Nf → SU2Group)
        (V' : Link4D Nc → SU2Group),
        ∫ U, {U : Link4D Nf → SU2Group | δ ≤ 2 - χ (plaquetteHolonomy4D U p)}.indicator
            (fun _ ↦ (1 : ℝ)) U *
              (W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V')
                ∂linkHaar4D SU2Group Nf ≤
          ε₀ * ∫ U, W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V'
            ∂linkHaar4D SU2Group Nf) →
      stepSetCondExpectW SU2Group (Nf := Nc) (Nc := Nx) (fun _ ↦ (0 : ℝ)) 0
          (coarseWeight (cubeLinks L) m a L (blockWeight L) W) T
          (fun V' ↦ {g : SU2Group | t ^ 2 ≤ 2 - χ g}.indicator (fun _ ↦ (1 : ℝ))
            (plaquetteHolonomy4D V' P)) Vx V ≤
        C * (Real.exp (-(a * (t ^ 2 / 128))) + Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) + ε₀) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4 * (3 * L) ^ 4 := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by
    rw [hn]
    positivity)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((t * L) ^ 2 / (2 ^ 24 * n)) ^ 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hsq : √ε = (t * L) ^ 2 / (2 ^ 24 * n) := by
    rw [hε]
    exact Real.sqrt_sq (by positivity)
  have hnε : 4 * √ε * n ≤ (t * L) ^ 2 / 2 ^ 22 := by
    rw [hsq]
    have h1 : 4 * ((t * L) ^ 2 / (2 ^ 24 * n)) * n = (t * L) ^ 2 / 2 ^ 22 * ((n : ℝ) / n) := by ring
    rw [h1, div_self hn0.ne', mul_one]
  have h₁ : 0 < smallBall (t ^ 2 / 128) := smallBall_pos (by positivity)
  have h₂ : 0 < smallBall ε := smallBall_pos hε0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 / smallBall (t ^ 2 / 128) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 / smallBall ε ^ (2 * n) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact div_pos (by norm_num) h₁
  have hB0 : 0 < B := by
    rw [hB]
    exact div_pos (by norm_num) (pow_pos h₂ _)
  have hD0 : (0 : ℝ) < 1944 * (L : ℝ) ^ 4 := by positivity
  refine ⟨A + B + 1944 * (L : ℝ) ^ 4, by linarith, ?_⟩
  intro Nf Nc Nx _ _ _ m a δ ε₀ W P T _ Vx V hNf hNc hm ha hδ hδt hε₀ hW hWpos hT hfine
  have hs := continuous_charPlaq SU2Group su2FundRep
  have mS : ∀ p : Plaquette4D Nf,
      MeasurableSet {U : Link4D Nf → SU2Group | δ ≤ 2 - χ (plaquetteHolonomy4D U p)} := fun p ↦
    (isClosed_le continuous_const
      (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D SU2Group p)))).measurableSet
  obtain ⟨b, hb⟩ : ∃ b : Set (Link4D Nf → SU2Group), b = ⋃ p ∈ cubePlaqs L P,
      {U : Link4D Nf → SU2Group | δ ≤ 2 - χ (plaquetteHolonomy4D U p)} := ⟨_, rfl⟩
  have mb : MeasurableSet b := by
    rw [hb]
    exact Finset.measurableSet_biUnion _ fun p _ ↦ mS p
  have hgood : ∀ U, U ∉ b → ∀ j, ∃ q₀ : Site4D Nf → SU2Group,
      ∑ e ∈ cubeLinks L (cornerOf P j),
        (χ 1 - χ ((q₀ e.1)⁻¹ * U e * q₀ (shiftSite4D e.1 e.2))) ≤ (t * L) ^ 2 / 2 ^ 21 := by
    intro U hU j
    obtain ⟨q₀, hq₀⟩ := exists_frames_of_good hL hNf hNc hδ U (cornerOf P j) fun p hp ↦ by
      by_contra hno
      refine hU ?_
      rw [hb]
      exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩,
        (not_le.mp hno).le⟩
    refine ⟨q₀, hq₀.trans ?_⟩
    have h3 := mul_le_mul_of_nonneg_left hδt (sq_nonneg (L : ℝ))
    calc 13122 * (L : ℝ) ^ 6 * δ = (L : ℝ) ^ 2 * (13122 * (L : ℝ) ^ 4 * δ) := by ring
      _ ≤ (L : ℝ) ^ 2 * (t ^ 2 / 2 ^ 21) := h3
      _ = (t * L) ^ 2 / 2 ^ 21 := by ring
  have hbad : ∀ (r : Site4D Nc × Site4D Nf → SU2Group) (V' : Link4D Nc → SU2Group),
      ∫ U, b.indicator (fun _ ↦ (1 : ℝ)) U *
          (W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V')
            ∂linkHaar4D SU2Group Nf ≤
        1944 * (L : ℝ) ^ 4 * ε₀ *
          ∫ U, W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V'
            ∂linkHaar4D SU2Group Nf := by
    intro r V'
    obtain ⟨ω, hω⟩ : ∃ ω : (Link4D Nf → SU2Group) → ℝ, ω = fun U ↦
        W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V' := ⟨_, rfl⟩
    have hωc : Continuous ω := by
      rw [hω]
      exact hW.mul (continuous_frameDensity hs (cubeLinks L) m a L (blockWeight L) r V')
    have hω0 : ∀ U, 0 ≤ ω U := fun U ↦ by
      rw [hω]
      exact mul_nonneg (hWpos U).le
        (frameDensity_pos hs (cubeLinks L) m a L (blockWeight L) U r V').le
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ U, |ω U| ≤ K := by
      obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hωc.continuousOn
      exact ⟨K, fun U ↦ by
        rw [← Real.norm_eq_abs]
        exact hK U (Set.mem_univ U)⟩
    have hint : ∀ S : Set (Link4D Nf → SU2Group), MeasurableSet S →
        Integrable (fun U ↦ S.indicator (fun _ ↦ (1 : ℝ)) U * ω U) (linkHaar4D SU2Group Nf) :=
      fun S hS ↦ integrable_bdd ((measurable_const.indicator hS).mul hωc.measurable)
        fun U ↦ abs_ind_mul_le S U (hK U)
    have h4 := fun p ↦ hfine p r V'
    have e1 : (fun U ↦ W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V') = ω :=
      hω.symm
    have e2 : ∀ U, W U * frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V' = ω U :=
      fun U ↦ congrFun e1 U
    simp only [e2] at h4 ⊢
    have h5 := integral_cover_le (ν := linkHaar4D SU2Group Nf) (cubePlaqs L P) hω0
      (S := fun p ↦ {U : Link4D Nf → SU2Group | δ ≤ 2 - χ (plaquetteHolonomy4D U p)})
      (fun p _ ↦ hint _ (mS p)) (hint b mb) (fun U hU ↦ by
        rw [hb] at hU
        obtain ⟨p, hp, h6⟩ := Set.mem_iUnion₂.mp hU
        exact ⟨p, hp, h6⟩) fun p _ ↦ h4 p
    refine h5.trans ?_
    have h7 : 0 ≤ ε₀ * ∫ U, ω U ∂linkHaar4D SU2Group Nf :=
      mul_nonneg hε₀ (integral_nonneg hω0)
    refine (mul_le_mul_of_nonneg_right (card_cubePlaqs_le P) h7).trans (le_of_eq ?_)
    ring
  have hcard : ∀ y : Site4D Nc, (cubeLinks L y : Finset (Link4D Nf)).card ≤ n := fun y ↦ by
    rw [hn]
    exact card_cubeLinks_le_side hL hNf hNc y
  have hNc2 : ∀ μ, 2 ≤ Nc μ := fun μ ↦ by
    have h8 := hNc μ
    omega
  have h := su2_rough_coarse_chance_le (Nx := Nx) hL hNf hNc2 hm ha hW hWpos P ht T hT hcard h₁
    le_rfl h₂ le_rfl hnε mb hgood hbad Vx V
  refine h.trans ?_
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = Real.exp (-(a * (t ^ 2 / 128))) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ℝ, e₂ = Real.exp (-(m * ((t * L) ^ 2 / 2 ^ 22))) := ⟨_, rfl⟩
  have p₁ : 0 < e₁ := by
    rw [he₁]
    exact Real.exp_pos _
  have p₂ : 0 < e₂ := by
    rw [he₂]
    exact Real.exp_pos _
  rw [← he₁, ← he₂]
  calc 4 * (e₁ / smallBall (t ^ 2 / 128)) + 4 * (e₂ / smallBall ε ^ (2 * n)) +
        1944 * (L : ℝ) ^ 4 * ε₀ = A * e₁ + B * e₂ + 1944 * (L : ℝ) ^ 4 * ε₀ := by
        rw [hA, hB]
        ring
    _ ≤ A * (e₁ + e₂ + ε₀) + B * (e₁ + e₂ + ε₀) + 1944 * (L : ℝ) ^ 4 * (e₁ + e₂ + ε₀) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA0.le)
          (mul_le_mul_of_nonneg_left (by linarith) hB0.le))
          (mul_le_mul_of_nonneg_left (by linarith) hD0.le)
    _ = (A + B + 1944 * (L : ℝ) ^ 4) * (e₁ + e₂ + ε₀) := by ring

end OneStep

end

end Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
