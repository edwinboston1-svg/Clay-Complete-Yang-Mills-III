/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
import Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
/-!
# The own frames of the fine sites are released one by one in the law of a block step

Namespace `Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D`.

## What it binds

The variables of a block step of the side `L` in SU(2) over a held coarse field are the fine links
and the frames of the coarse sites at the fine sites. `turnCells g x` is the configuration `x` after
the turn `g` of the fine sites: a link is multiplied at both ends, a frame at its fine site.
`ownFrame L x z` is the frame of the fine site `z` in its own block, `pull b` the weight
`exp (- b |u - 1| ^ 2)` of one frame, `pullMass b` its integral, and `held L b J` the product of the
pulls over the fine sites of the set `J`. `TouchedBy z` are the cells that a turn of `z` moves.

## What it proves

1. `lmarginal_map`: a marginal does not change when every coordinate is moved by a map that keeps
   Haar measure and moves nothing off the integrated set.
2. `lmarginal_average`: a marginal is the marginal of the mean over the turns of one fine site, if
   all cells that the site touches are integrated.
3. `le_pullMass`, `farMass_le_mul`: the mass of the pull is at least `exp (- 32) M ^ (- 8)` for
   `b ≤ M ^ 2`, and a frame under the pull is farther than `ρ` from the unit with a chance of at
   most `exp (32 - b ρ ^ 2) M ^ 8`.
4. `release_one`, `release_all`: THE PULLS ARE RELEASED. For a weight that does not change under the
   turns the marginal with the pulls of a set of sites is the power of the mass of the pull times
   the marginal without them.
5. `chance_held_le`: an event that does not change under the turns keeps its chance under the pulls.
   `chance_far_le`: an own frame is rarely far from the unit. `chance_bad_le`: both together.

## The proof

Turn one fine site and integrate over the turn: the weight and the pulls of the other sites stay,
and the frame of the site itself runs over the group with Haar measure, whatever it was. The mass of
the pull is bounded from below on a ball of the squared radius `32 / M ^ 2`.

## The row

The pulls take the freedom to turn the fine sites away, so that the potential has a gap in all
variables. This module shows that they cost nothing: the chances of events that the turns do not
change are the same with them and without them, at every outside.

## The constants at the values the hypotheses force

`exp (32 - b ρ ^ 2) M ^ 8`. AGAINST THE QUANTITY IT STANDS BESIDE: with `M` a power of `b` it is
below every power of `1 / b` as soon as `b ρ ^ 2` is a large multiple of the logarithm of `b`.

## The controls

No site in the set: the two marginals are one. The forged claim leaves the factor
`exp 32 M ^ 8` out: in three dimensions the chance to be farther than `ρ` is larger than
`exp (- b ρ ^ 2)`.

## The field it works towards

The chance at every outside that a cell of a ball is not clean, which the exchange of outsides at
every level asks (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`lmarginal_map`; `cellTurn`; `turnCells`; `fieldOf_turnCells`; `framesOf_turnCells`; `oneTurn`;
`oneTurn_self`; `oneTurn_of_ne`; `TouchedBy`; `measurePreserving_cellTurn`;
`cellTurn_of_not_touched`; `measurable_oneTurn`; `measurable_turnCells`; `lmarginal_average`;
`pull`; `measurable_pull`; `pullMass`; `le_pullMass`; `pullMass_ne_top`; `farFrom`;
`measurableSet_farFrom`; `farMass_le`; `farMass_le_mul`; `ownFrame`; `held`; `measurable_ownFrame`;
`measurable_held`; `ownFrame_turn_self`; `ownFrame_turn_of_ne`; `held_turn`; `release_one`;
`release_all`; `chance_held_le`; `chance_far_le`; `chance_bad_le`.

## The domain of the statements

Every pair of tori and every side of the blocks; every measurable weight that the turns do not
change; every outside; pulls with a sharpness of at least zero.
-/

set_option autoImplicit false

namespace Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D



noncomputable section

open MeasureTheory Function
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat smallBall smallBall_ge smallBall_pos)
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
  (nearSet mem_nearSet_iff measurableSet_nearSet measure_nearSet)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf updateFinset_on updateFinset_off)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D (turnedField
  turnedFrames)

/-! ## 1. A marginal after a map of every coordinate that keeps its measure -/

/-- A marginal over the coordinates of `S` does not change when every coordinate is moved by a map
that keeps Haar measure and moves nothing off `S`. -/
theorem lmarginal_map {I : Type*} [DecidableEq I] {S : Finset I} {φ : I → SU2Group → SU2Group}
    (hφ : ∀ i, MeasurePreserving (φ i) (probHaar SU2Group) (probHaar SU2Group))
    (hoff : ∀ i, i ∉ S → ∀ u, φ i u = u) {F : (I → SU2Group) → ℝ≥0∞} (hF : Measurable F)
    (x₀ : I → SU2Group) :
    (∫⋯∫⁻_S, (fun x ↦ F fun i ↦ φ i (x i)) ∂fun _ ↦ probHaar SU2Group) x₀ =
      (∫⋯∫⁻_S, F ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have h1 : MeasurePreserving (fun (y : ∀ _ : S, SU2Group) (i : S) ↦ φ i (y i))
      (Measure.pi fun _ ↦ probHaar SU2Group) (Measure.pi fun _ ↦ probHaar SU2Group) :=
    measurePreserving_pi _ _ fun i ↦ hφ i
  have h2 : Measurable fun y : ∀ _ : S, SU2Group ↦ F (updateFinset x₀ S y) :=
    hF.comp measurable_updateFinset
  have h3 := h1.lintegral_comp h2
  have h4 : ∀ y : ∀ _ : S, SU2Group, (fun i ↦ φ i (updateFinset x₀ S y i)) =
      updateFinset x₀ S fun i ↦ φ i (y i) := fun y ↦ by
    funext i
    by_cases hi : i ∈ S
    · have e1 : updateFinset x₀ S y i = y ⟨i, hi⟩ := updateFinset_on x₀ S y ⟨i, hi⟩
      have e2 : updateFinset x₀ S (fun i ↦ φ i (y i)) i = φ i (y ⟨i, hi⟩) :=
        updateFinset_on x₀ S (fun i ↦ φ i (y i)) ⟨i, hi⟩
      rw [e1, e2]
    · rw [updateFinset_off x₀ S y i hi, updateFinset_off x₀ S _ i hi, hoff i hi]
  change ∫⁻ y, F (fun i ↦ φ i (updateFinset x₀ S y i)) ∂Measure.pi (fun _ : S ↦
      probHaar SU2Group) = ∫⁻ y, F (updateFinset x₀ S y) ∂Measure.pi fun _ : S ↦ probHaar SU2Group
  simp only [h4]
  exact h3

/-! ## 2. The turn of one fine site -/

section Turn

variable {Nf Nc : Fin 4 → ℕ}

/-- What a turn `g` of the fine sites does to one cell: a link is multiplied at both ends, a frame
at its fine site. -/
def cellTurn (g : Site4D Nf → SU2Group) : StepCell Nf Nc → SU2Group → SU2Group
  | .inl e, v => g e.1 * v * (g (shiftSite4D e.1 e.2))⁻¹
  | .inr p, v => g p.2 * v

/-- A CONFIGURATION AFTER A TURN OF THE FINE SITES. -/
def turnCells (g : Site4D Nf → SU2Group) (x : StepCell Nf Nc → SU2Group) :
    StepCell Nf Nc → SU2Group := fun i ↦ cellTurn g i (x i)

theorem fieldOf_turnCells (g : Site4D Nf → SU2Group) (x : StepCell Nf Nc → SU2Group) :
    fieldOf (turnCells g x) = turnedField g (fieldOf x) := rfl

theorem framesOf_turnCells (g : Site4D Nf → SU2Group) (x : StepCell Nf Nc → SU2Group) :
    framesOf (turnCells g x) = turnedFrames g (framesOf x) := rfl

open Classical in
/-- The turn of one fine site. -/
def oneTurn (z : Site4D Nf) (u : SU2Group) : Site4D Nf → SU2Group :=
  fun z' ↦ if z' = z then u else 1

theorem oneTurn_self (z : Site4D Nf) (u : SU2Group) : oneTurn z u z = u := by
  classical
  unfold oneTurn
  simp only [↓reduceIte]

theorem oneTurn_of_ne {z z' : Site4D Nf} (h : z' ≠ z) (u : SU2Group) : oneTurn z u z' = 1 := by
  classical
  unfold oneTurn
  simp only [h, ↓reduceIte]

/-- The cells that the turn of a fine site moves: the links that begin or end there, and the
frames there. -/
def TouchedBy (z : Site4D Nf) : StepCell Nf Nc → Prop
  | .inl e => e.1 = z ∨ shiftSite4D e.1 e.2 = z
  | .inr p => p.2 = z

theorem measurePreserving_cellTurn (g : Site4D Nf → SU2Group) (i : StepCell Nf Nc) :
    MeasurePreserving (cellTurn g i) (probHaar SU2Group) (probHaar SU2Group) := by
  rcases i with e | p
  · exact (measurePreserving_mul_right (probHaar SU2Group) (g (shiftSite4D e.1 e.2))⁻¹).comp
      (measurePreserving_mul_left (probHaar SU2Group) (g e.1))
  · exact measurePreserving_mul_left (probHaar SU2Group) (g p.2)

theorem cellTurn_of_not_touched {z : Site4D Nf} {i : StepCell Nf Nc} (h : ¬ TouchedBy z i)
    (u v : SU2Group) : cellTurn (oneTurn z u) i v = v := by
  rcases i with e | p
  · have h1 : e.1 ≠ z := fun h' ↦ h (Or.inl h')
    have h2 : shiftSite4D e.1 e.2 ≠ z := fun h' ↦ h (Or.inr h')
    change oneTurn z u e.1 * v * (oneTurn z u (shiftSite4D e.1 e.2))⁻¹ = v
    rw [oneTurn_of_ne h1, oneTurn_of_ne h2, one_mul, inv_one, mul_one]
  · have h1 : p.2 ≠ z := h
    change oneTurn z u p.2 * v = v
    rw [oneTurn_of_ne h1, one_mul]

theorem measurable_oneTurn {Y : Type*} [MeasurableSpace Y] {f : Y → SU2Group}
    (hf : Measurable f) (z z' : Site4D Nf) : Measurable fun y ↦ oneTurn z (f y) z' := by
  by_cases h : z' = z
  · subst h
    simp only [oneTurn_self]
    exact hf
  · simp only [oneTurn_of_ne h]
    exact measurable_const

theorem measurable_turnCells {Y : Type*} [MeasurableSpace Y] {f : Y → SU2Group}
    {x : Y → StepCell Nf Nc → SU2Group} (hf : Measurable f) (hx : ∀ i, Measurable fun y ↦ x y i)
    (z : Site4D Nf) : Measurable fun y ↦ turnCells (oneTurn z (f y)) (x y) := by
  refine Measurable.of_eval fun i ↦ ?_
  rcases i with e | p
  · exact ((measurable_oneTurn hf z e.1).mul (hx (Sum.inl e))).mul
      (measurable_oneTurn hf z (shiftSite4D e.1 e.2)).inv
  · exact (measurable_oneTurn hf z p.2).mul (hx (Sum.inr p))

variable [DecidableEq (StepCell Nf Nc)]

/-- **A MARGINAL IS THE MARGINAL OF THE MEAN OVER THE TURNS OF ONE FINE SITE**, if all cells that
the site touches are integrated. -/
theorem lmarginal_average {z : Site4D Nf} {S : Finset (StepCell Nf Nc)}
    (hS : ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S) {F : (StepCell Nf Nc → SU2Group) → ℝ≥0∞}
    (hF : Measurable F) (x₀ : StepCell Nf Nc → SU2Group) :
    (∫⋯∫⁻_S, F ∂fun _ ↦ probHaar SU2Group) x₀ =
      (∫⋯∫⁻_S, (fun x ↦ ∫⁻ u, F (turnCells (oneTurn z u) x) ∂probHaar SU2Group)
        ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have h1 : ∀ u : SU2Group, (∫⋯∫⁻_S, (fun x ↦ F (turnCells (oneTurn z u) x))
      ∂fun _ ↦ probHaar SU2Group) x₀ = (∫⋯∫⁻_S, F ∂fun _ ↦ probHaar SU2Group) x₀ := fun u ↦
    lmarginal_map (measurePreserving_cellTurn (oneTurn z u))
      (fun i hi v ↦ cellTurn_of_not_touched (fun h ↦ hi (hS i h)) u v) hF x₀
  have h2 : ∫⁻ u, (∫⋯∫⁻_S, (fun x ↦ F (turnCells (oneTurn z u) x))
      ∂fun _ ↦ probHaar SU2Group) x₀ ∂probHaar SU2Group =
        (∫⋯∫⁻_S, F ∂fun _ ↦ probHaar SU2Group) x₀ := by
    simp only [h1]
    rw [lintegral_const, measure_univ, mul_one]
  rw [← h2]
  have h3 : Measurable (uncurry fun (u : SU2Group) (y : ∀ _ : S, SU2Group) ↦
      F (turnCells (oneTurn z u) (updateFinset x₀ S y))) :=
    hF.comp (measurable_turnCells measurable_fst (fun i ↦ (measurable_pi_apply i).comp
      (measurable_updateFinset.comp measurable_snd)) z)
  exact lintegral_lintegral_swap h3.aemeasurable

end Turn

/-! ## 3. The pull that holds the own frames at the unit -/

section Pull

/-- THE PULL OF ONE FRAME TO THE UNIT, with the sharpness `b`. -/
def pull (b : ℝ) (u : SU2Group) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(b * ‖quat u - 1‖ ^ 2)))

theorem measurable_pull (b : ℝ) : Measurable (pull b) := by
  have h : Continuous fun u : SU2Group ↦ Real.exp (-(b * ‖quat u - 1‖ ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_quat.sub continuous_const).norm.pow 2)).neg
  exact h.measurable.ennreal_ofReal

/-- The mass of the pull. -/
def pullMass (b : ℝ) : ℝ≥0∞ := ∫⁻ u, pull b u ∂probHaar SU2Group

/-- The mass of the pull is at least a power of any number `M` with `b ≤ M ^ 2`. -/
theorem le_pullMass {b : ℝ} (hb : 0 ≤ b) {M : ℕ} (hM : 0 < M) (hbM : b ≤ (M : ℝ) ^ 2) :
    ENNReal.ofReal (Real.exp (-32) * ((M : ℝ) ^ 8)⁻¹) ≤ pullMass b := by
  have M0 : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hM) 2
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 32 / (M : ℝ) ^ 2 := ⟨_, rfl⟩
  have hbε : b * ε ≤ 32 := by
    have h1 := mul_le_mul_of_nonneg_right hbM (div_pos (by norm_num : (0 : ℝ) < 32) M0).le
    rwa [mul_div_cancel₀ _ M0.ne', ← hε] at h1
  have h16 : 16 < ε * (M : ℝ) ^ 2 := by
    rw [hε, div_mul_cancel₀ _ M0.ne']
    norm_num
  have h1 : ENNReal.ofReal (Real.exp (-32) * ((M : ℝ) ^ 8)⁻¹) ≤
      ENNReal.ofReal (Real.exp (-32)) * (probHaar SU2Group) (nearSet ε 1) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_measureReal, measure_nearSet]
    exact ENNReal.ofReal_le_ofReal (smallBall_ge hM h16)
  refine h1.trans ?_
  have h2 : ∫⁻ u, (nearSet ε 1).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-32))) u
      ∂probHaar SU2Group = ENNReal.ofReal (Real.exp (-32)) * (probHaar SU2Group) (nearSet ε 1) :=
    lintegral_indicator_const (measurableSet_nearSet ε 1) _
  rw [← h2]
  refine lintegral_mono fun u ↦ ?_
  by_cases hu : u ∈ nearSet ε 1
  · rw [Set.indicator_of_mem hu]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h3 := mem_nearSet_iff.mp hu
    rw [quat_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hb
    linarith only [h4, hbε]
  · rw [Set.indicator_of_notMem hu]
    exact zero_le

theorem pullMass_ne_top (b : ℝ) (hb : 0 ≤ b) : pullMass b ≠ ∞ := by
  have h1 : pullMass b ≤ ∫⁻ _ : SU2Group, 1 ∂probHaar SU2Group := lintegral_mono fun u ↦ by
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)).trans
      (le_of_eq ENNReal.ofReal_one)
    exact neg_nonpos.mpr (mul_nonneg hb (sq_nonneg _))
  rw [lintegral_one, measure_univ] at h1
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h1

/-- The elements farther than `ρ` from the unit. -/
def farFrom (ρ : ℝ) : Set SU2Group := {u | ρ < ‖quat u - 1‖}

theorem measurableSet_farFrom (ρ : ℝ) : MeasurableSet (farFrom ρ) :=
  (isOpen_lt continuous_const (continuous_quat.sub continuous_const).norm).measurableSet

/-- The mass of the pull far from the unit. -/
theorem farMass_le {b : ℝ} (hb : 0 ≤ b) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ u, (farFrom ρ).indicator (pull b) u ∂probHaar SU2Group ≤
      ENNReal.ofReal (Real.exp (-(b * ρ ^ 2))) := by
  have h1 : ∫⁻ u, (farFrom ρ).indicator (pull b) u ∂probHaar SU2Group ≤
      ∫⁻ _ : SU2Group, ENNReal.ofReal (Real.exp (-(b * ρ ^ 2))) ∂probHaar SU2Group := by
    refine lintegral_mono fun u ↦ ?_
    by_cases hu : u ∈ farFrom ρ
    · rw [Set.indicator_of_mem hu]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (le_of_lt hu) 2) hb
    · rw [Set.indicator_of_notMem hu]
      exact zero_le
  rwa [lintegral_const, measure_univ, mul_one] at h1

/-- **A FRAME UNDER THE PULL IS RARELY FAR FROM THE UNIT.** -/
theorem farMass_le_mul {b : ℝ} (hb : 0 ≤ b) {ρ : ℝ} (hρ : 0 ≤ ρ) {M : ℕ} (hM : 0 < M)
    (hbM : b ≤ (M : ℝ) ^ 2) : ∫⁻ u, (farFrom ρ).indicator (pull b) u ∂probHaar SU2Group ≤
      ENNReal.ofReal (Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8) * pullMass b := by
  have M0 : (0 : ℝ) < (M : ℝ) ^ 8 := pow_pos (Nat.cast_pos.mpr hM) 8
  refine (farMass_le hb hρ).trans ?_
  have h1 : Real.exp (-(b * ρ ^ 2)) =
      Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8 * (Real.exp (-32) * ((M : ℝ) ^ 8)⁻¹) := by
    have h2 : Real.exp (-(b * ρ ^ 2)) = Real.exp (32 - b * ρ ^ 2) * Real.exp (-32) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    field_simp
  rw [h1, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (le_pullMass hb hM hbM) _

end Pull

/-! ## 4. The frames that are held are released one by one -/

section Release

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- The frame of a fine site in its own block. -/
def ownFrame (L : ℕ) (x : StepCell Nf Nc → SU2Group) (z : Site4D Nf) : SU2Group :=
  x (Sum.inr (coarseOf L z, z))

/-- THE PULLS OF THE OWN FRAMES at the fine sites of the set `J`. -/
def held (L : ℕ) (b : ℝ) (J : Finset (Site4D Nf)) (x : StepCell Nf Nc → SU2Group) : ℝ≥0∞ :=
  ∏ z ∈ J, pull b (ownFrame L x z)

theorem measurable_ownFrame (z : Site4D Nf) :
    Measurable fun x : StepCell Nf Nc → SU2Group ↦ ownFrame L x z :=
  measurable_pi_apply (Sum.inr (coarseOf L z, z))

theorem measurable_held (b : ℝ) (J : Finset (Site4D Nf)) :
    Measurable (held (Nc := Nc) L b J) :=
  Finset.measurable_prod _ fun z _ ↦ (measurable_pull b).comp (measurable_ownFrame z)

theorem ownFrame_turn_self (z : Site4D Nf) (u : SU2Group) (x : StepCell Nf Nc → SU2Group) :
    ownFrame L (turnCells (oneTurn z u) x) z = u * ownFrame L x z := by
  change oneTurn z u z * x (Sum.inr (coarseOf L z, z)) = u * x (Sum.inr (coarseOf L z, z))
  rw [oneTurn_self]

theorem ownFrame_turn_of_ne {z z' : Site4D Nf} (h : z' ≠ z) (u : SU2Group)
    (x : StepCell Nf Nc → SU2Group) :
    ownFrame L (turnCells (oneTurn z u) x) z' = ownFrame L x z' := by
  change oneTurn z u z' * x (Sum.inr (coarseOf L z', z')) = x (Sum.inr (coarseOf L z', z'))
  rw [oneTurn_of_ne h, one_mul]

theorem held_turn {z : Site4D Nf} {J : Finset (Site4D Nf)} (h : z ∉ J) (b : ℝ) (u : SU2Group)
    (x : StepCell Nf Nc → SU2Group) : held L b J (turnCells (oneTurn z u) x) = held L b J x := by
  unfold held
  refine Finset.prod_congr rfl fun z' hz' ↦ ?_
  have hne : z' ≠ z := fun e ↦ h (by
    rw [← e]
    exact hz')
  rw [ownFrame_turn_of_ne hne]

variable [DecidableEq (StepCell Nf Nc)] {S : Finset (StepCell Nf Nc)}
  {B : (StepCell Nf Nc → SU2Group) → ℝ≥0∞} {b : ℝ}

/-- **ONE OWN FRAME IS RELEASED.** A weight that does not change under the turns, times the pulls at
the sites of `J` and any function of the own frame of another site `z`: the marginal is the mean of
the function times the marginal without it. -/
theorem release_one {z : Site4D Nf} (hS : ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S)
    (hB : Measurable B) (hBt : ∀ g x, B (turnCells g x) = B x) {J : Finset (Site4D Nf)}
    (hz : z ∉ J) {f : SU2Group → ℝ≥0∞} (hf : Measurable f) (x₀ : StepCell Nf Nc → SU2Group) :
    (∫⋯∫⁻_S, (fun x ↦ f (ownFrame L x z) * (B x * held L b J x)) ∂fun _ ↦ probHaar SU2Group) x₀ =
      (∫⁻ u, f u ∂probHaar SU2Group) *
        (∫⋯∫⁻_S, (fun x ↦ B x * held L b J x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have m1 : Measurable fun x : StepCell Nf Nc → SU2Group ↦ B x * held L b J x :=
    hB.mul (measurable_held b J)
  have m2 : Measurable fun x : StepCell Nf Nc → SU2Group ↦
      f (ownFrame L x z) * (B x * held L b J x) := (hf.comp (measurable_ownFrame z)).mul m1
  rw [lmarginal_average hS m2 x₀]
  have h1 : ∀ x : StepCell Nf Nc → SU2Group,
      ∫⁻ u, f (ownFrame L (turnCells (oneTurn z u) x) z) * (B (turnCells (oneTurn z u) x) *
        held L b J (turnCells (oneTurn z u) x)) ∂probHaar SU2Group =
          (∫⁻ u, f u ∂probHaar SU2Group) * (B x * held L b J x) := fun x ↦ by
    simp only [ownFrame_turn_self, hBt, held_turn hz]
    have m3 : Measurable fun u : SU2Group ↦ f (u * ownFrame L x z) :=
      hf.comp (measurable_mul_const _)
    rw [lintegral_mul_const _ m3, lintegral_mul_right_eq_self f (ownFrame L x z)]
  simp only [h1]
  exact lintegral_const_mul _ (m1.comp measurable_updateFinset)

variable [DecidableEq (Site4D Nf)]

/-- **ALL OWN FRAMES OF A SET ARE RELEASED.** -/
theorem release_all {I : Finset (Site4D Nf)}
    (hS : ∀ z ∈ I, ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S)
    (hB : Measurable B) (hBt : ∀ g x, B (turnCells g x) = B x) {J : Finset (Site4D Nf)}
    (hIJ : Disjoint I J) (x₀ : StepCell Nf Nc → SU2Group) :
    (∫⋯∫⁻_S, (fun x ↦ B x * held L b (I ∪ J) x) ∂fun _ ↦ probHaar SU2Group) x₀ =
      pullMass b ^ I.card *
        (∫⋯∫⁻_S, (fun x ↦ B x * held L b J x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union, Finset.card_empty, pow_zero, one_mul]
  | insert z I hz ih =>
    have h1 : z ∉ I ∪ J := fun h ↦ by
      rcases Finset.mem_union.mp h with h2 | h2
      · exact hz h2
      · exact Finset.disjoint_left.mp hIJ (Finset.mem_insert_self z I) h2
    have h2 := ih (fun z' hz' ↦ hS z' (Finset.mem_insert_of_mem hz'))
      (Finset.disjoint_of_subset_left (Finset.subset_insert z I) hIJ)
    have h3 := release_one (L := L) (b := b) (hS z (Finset.mem_insert_self z I)) hB hBt h1
      (measurable_pull b) x₀
    have h4 : (fun x : StepCell Nf Nc → SU2Group ↦ B x * held L b (insert z I ∪ J) x) =
        fun x ↦ pull b (ownFrame L x z) * (B x * held L b (I ∪ J) x) := funext fun x ↦ by
      have h5 : held L b (insert z I ∪ J) x =
          pull b (ownFrame L x z) * held L b (I ∪ J) x := by
        unfold held
        rw [Finset.insert_union, Finset.prod_insert h1]
      rw [h5]
      ring
    rw [h4, h3, h2, Finset.card_insert_of_notMem hz, pow_succ]
    change pullMass b * _ = _
    ring

/-- **AN EVENT OF THE RELEASED LAW KEEPS ITS CHANCE UNDER THE PULLS**, if it does not change under
the turns. -/
theorem chance_held_le {I J : Finset (Site4D Nf)}
    (hS : ∀ z ∈ I, ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S)
    (hB : Measurable B) (hBt : ∀ g x, B (turnCells g x) = B x) (hIJ : Disjoint I J)
    {E : Set (StepCell Nf Nc → SU2Group)} (hE : MeasurableSet E)
    (hEt : ∀ g x, turnCells g x ∈ E ↔ x ∈ E) {q : ℝ≥0∞} {x₀ : StepCell Nf Nc → SU2Group}
    (hq : (∫⋯∫⁻_S, E.indicator (fun x ↦ B x * held L b J x) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      q * (∫⋯∫⁻_S, (fun x ↦ B x * held L b J x) ∂fun _ ↦ probHaar SU2Group) x₀) :
    (∫⋯∫⁻_S, E.indicator (fun x ↦ B x * held L b (I ∪ J) x) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      q * (∫⋯∫⁻_S, (fun x ↦ B x * held L b (I ∪ J) x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have e : ∀ K : Finset (Site4D Nf), E.indicator (fun x ↦ B x * held L b K x) =
      fun x ↦ E.indicator B x * held L b K x := fun K ↦ funext fun x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  have h1 : ∀ g x, E.indicator B (turnCells g x) = E.indicator B x := fun g x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hEt g x).mpr hx), hBt]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h ↦ hx ((hEt g x).mp h)]
  rw [e] at hq ⊢
  rw [release_all hS (hB.indicator hE) h1 hIJ x₀, release_all hS hB hBt hIJ x₀, mul_left_comm]
  exact mul_le_mul_right hq _

omit [DecidableEq (Site4D Nf)] in
/-- **THE OWN FRAME OF A FINE SITE IS RARELY FAR FROM THE UNIT**, at every outside of a set that
holds all cells that the site touches. -/
theorem chance_far_le {z : Site4D Nf} (hS : ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S)
    (hB : Measurable B) (hBt : ∀ g x, B (turnCells g x) = B x) {J : Finset (Site4D Nf)}
    (hz : z ∈ J) (hb : 0 ≤ b) {ρ : ℝ} (hρ : 0 ≤ ρ) {M : ℕ} (hM : 0 < M) (hbM : b ≤ (M : ℝ) ^ 2)
    (x₀ : StepCell Nf Nc → SU2Group) :
    (∫⋯∫⁻_S, {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator (fun x ↦ B x * held L b J x)
      ∂fun _ ↦ probHaar SU2Group) x₀ ≤ ENNReal.ofReal (Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8) *
        (∫⋯∫⁻_S, (fun x ↦ B x * held L b J x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  classical
  have hJ : ∀ x : StepCell Nf Nc → SU2Group,
      held L b J x = pull b (ownFrame L x z) * held L b (J.erase z) x := fun x ↦ by
    unfold held
    rw [Finset.mul_prod_erase J (fun z ↦ pull b (ownFrame L x z)) hz]
  have e1 : {x : StepCell Nf Nc → SU2Group | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator
      (fun x ↦ B x * held L b J x) = fun x ↦ (farFrom ρ).indicator (pull b) (ownFrame L x z) *
        (B x * held L b (J.erase z) x) := funext fun x ↦ by
    by_cases hx : ρ < ‖quat (ownFrame L x z) - 1‖
    · have h1 : x ∈ {x : StepCell Nf Nc → SU2Group | ρ < ‖quat (ownFrame L x z) - 1‖} := hx
      have h2 : ownFrame L x z ∈ farFrom ρ := hx
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hJ]
      ring
    · have h1 : x ∉ {x : StepCell Nf Nc → SU2Group | ρ < ‖quat (ownFrame L x z) - 1‖} := hx
      have h2 : ownFrame L x z ∉ farFrom ρ := hx
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_mul]
  have e2 : (fun x : StepCell Nf Nc → SU2Group ↦ B x * held L b J x) = fun x ↦
      pull b (ownFrame L x z) * (B x * held L b (J.erase z) x) := funext fun x ↦ by
    rw [hJ]
    ring
  rw [e1, e2, release_one hS hB hBt (Finset.notMem_erase z J)
    ((measurable_pull b).indicator (measurableSet_farFrom ρ)) x₀,
    release_one hS hB hBt (Finset.notMem_erase z J) (measurable_pull b) x₀, ← mul_assoc]
  exact mul_le_mul_left (farMass_le_mul hb hρ hM hbM) _

/-- **THE TWO EVENTS TOGETHER.** An event that does not change under the turns, and the own frames
of the sites of `I` far from the unit: the chance of one of them is at most the chance of the first
under the released law and the number of the sites times the chance of a frame. -/
theorem chance_bad_le {I J : Finset (Site4D Nf)}
    (hS : ∀ z ∈ I, ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S)
    (hB : Measurable B) (hBt : ∀ g x, B (turnCells g x) = B x) (hIJ : Disjoint I J)
    {E : Set (StepCell Nf Nc → SU2Group)} (hE : MeasurableSet E)
    (hEt : ∀ g x, turnCells g x ∈ E ↔ x ∈ E) {q : ℝ≥0∞} {x₀ : StepCell Nf Nc → SU2Group}
    (hq : (∫⋯∫⁻_S, E.indicator (fun x ↦ B x * held L b J x) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      q * (∫⋯∫⁻_S, (fun x ↦ B x * held L b J x) ∂fun _ ↦ probHaar SU2Group) x₀) (hb : 0 ≤ b)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {M : ℕ} (hM : 0 < M) (hbM : b ≤ (M : ℝ) ^ 2) :
    (∫⋯∫⁻_S, {x | x ∈ E ∨ ∃ z ∈ I, ρ < ‖quat (ownFrame L x z) - 1‖}.indicator
      (fun x ↦ B x * held L b (I ∪ J) x) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
        (q + I.card * ENNReal.ofReal (Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8)) *
          (∫⋯∫⁻_S, (fun x ↦ B x * held L b (I ∪ J) x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨W, hW⟩ : ∃ W : (StepCell Nf Nc → SU2Group) → ℝ≥0∞,
      W = fun x ↦ B x * held L b (I ∪ J) x := ⟨_, rfl⟩
  have Wm : Measurable W := by
    rw [hW]
    exact hB.mul (measurable_held b _)
  have h1 := chance_held_le (L := L) (b := b) hS hB hBt hIJ hE hEt hq
  have h2 : ∀ z ∈ I, (∫⋯∫⁻_S, {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W
      ∂fun _ ↦ probHaar SU2Group) x₀ ≤ ENNReal.ofReal (Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8) *
        (∫⋯∫⁻_S, W ∂fun _ ↦ probHaar SU2Group) x₀ := fun z hz ↦ by
    rw [hW]
    exact chance_far_le (hS z hz) hB hBt (Finset.mem_union_left J hz) hb hρ hM hbM x₀
  rw [← hW] at h1 ⊢
  have far_meas : ∀ z : Site4D Nf,
      MeasurableSet {x : StepCell Nf Nc → SU2Group | ρ < ‖quat (ownFrame L x z) - 1‖} := fun z ↦
    measurable_ownFrame z (measurableSet_farFrom ρ)
  have h3 : ∀ x, {x | x ∈ E ∨ ∃ z ∈ I, ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W x ≤
      E.indicator W x + ∑ z ∈ I, {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W x := fun x ↦ by
    by_cases hx : x ∈ {x | x ∈ E ∨ ∃ z ∈ I, ρ < ‖quat (ownFrame L x z) - 1‖}
    · rw [Set.indicator_of_mem hx]
      rcases hx with hx | ⟨z, hz, hx⟩
      · rw [Set.indicator_of_mem hx]
        exact le_self_add
      · have h4 : W x = {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W x := by
          rw [Set.indicator_of_mem]
          exact hx
        calc W x = {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W x := h4
          _ ≤ ∑ z ∈ I, {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W x :=
              Finset.single_le_sum (f := fun z ↦
                {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W x) (fun _ _ ↦ zero_le) hz
          _ ≤ _ := le_add_self
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have um : Measurable fun y : ∀ _ : S, SU2Group ↦ updateFinset x₀ S y := measurable_updateFinset
  calc (∫⋯∫⁻_S, {x | x ∈ E ∨ ∃ z ∈ I, ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W
        ∂fun _ ↦ probHaar SU2Group) x₀
      ≤ (∫⋯∫⁻_S, (fun x ↦ E.indicator W x + ∑ z ∈ I,
          {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W x) ∂fun _ ↦ probHaar SU2Group) x₀ :=
        lmarginal_mono (fun x ↦ h3 x) x₀
    _ = (∫⋯∫⁻_S, E.indicator W ∂fun _ ↦ probHaar SU2Group) x₀ + ∑ z ∈ I,
          (∫⋯∫⁻_S, {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W
            ∂fun _ ↦ probHaar SU2Group) x₀ := by
        change ∫⁻ y, (E.indicator W (updateFinset x₀ S y) + ∑ z ∈ I,
          {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W (updateFinset x₀ S y))
            ∂Measure.pi (fun _ : S ↦ probHaar SU2Group) = _
        have m3 : Measurable fun y : ∀ _ : S, SU2Group ↦ E.indicator W (updateFinset x₀ S y) :=
          (Wm.indicator hE).comp um
        have m4 : ∀ z ∈ I, Measurable fun y : ∀ _ : S, SU2Group ↦
            {x | ρ < ‖quat (ownFrame L x z) - 1‖}.indicator W (updateFinset x₀ S y) := fun z _ ↦
          (Wm.indicator (far_meas z)).comp um
        rw [lintegral_add_left m3, lintegral_finsetSum I m4]
        rfl
    _ ≤ q * (∫⋯∫⁻_S, W ∂fun _ ↦ probHaar SU2Group) x₀ + ∑ _z ∈ I,
          ENNReal.ofReal (Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8) *
            (∫⋯∫⁻_S, W ∂fun _ ↦ probHaar SU2Group) x₀ := add_le_add h1 (Finset.sum_le_sum h2)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← add_mul]

end Release

end

end Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D
