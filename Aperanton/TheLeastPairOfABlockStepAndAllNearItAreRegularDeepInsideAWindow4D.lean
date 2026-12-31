/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
import Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D
/-!
# The least pair of a block step, and all near it, are regular deep inside a window

Namespace `Aperanton.TheLeastPairOfABlockStepAndAllNearItAreRegularDeepInsideAWindow4D`.

## What it binds

One block step of the side `L = 2 ^ J` in SU(2) with frames over a held coarse field `V`.
`siteEnergy α₁ α₂` is the energy of one coarse site: the plaquettes of its block, `α₁` times the
noise of its four coarse links, `α₂ / L ^ 2` times the energy of its frames above the least one.
`SmallSite L V U r η y` says that every plaquette and framed link of the cube of `y`, every line of
its coarse links against `V`, and every own frame of its block is within `η`. `RegularSite` adds the
two mean energies that the convexity of the potential reads. `NearRef L y ε x p` says that all cells
near `y` are within `ε` of the reference `p`.

## What it proves

1. `smallSite_of_energy`: SMALL ENERGIES MAKE SMALL DEFECTS. If the coarse sites at most two steps
   from `y` have an energy of at most `e`, then all defects at `y` are at most `η`, for
   `η ^ 2 ≥ 2 (1 / α₁ + 132 (87480 + 1 / α₂)) L ^ 4 e`.
2. `smallSite_of_cannotSave`: A PAIR THAT CANNOT SAVE HAS SMALL DEFECTS DEEP IN A WINDOW, for
   `η ^ 2 ≥ C L ^ 4 (t ^ 2 m ^ 4 + δ + θ ^ k m ^ 4 L ^ 4)`, when the coarse plaquettes are at most
   `t` in a window of `m` coarse sites a side, the pair cannot save more than `δ` there, and the
   site lies `3 + 12 k` places inside the wall.
3. `smallSite_of_nearRef`: a configuration within `ε` of a reference with defects `η` has defects of
   at most `η + (L + 4) ε`.
4. `chance_not_regular`: AT EVERY OUTSIDE ALL COARSE SITES DEEP IN A WINDOW ARE REGULAR, except with
   the small chance that the cells there are not near the least pair.

## The proof

A plaquette is a term of the energy of the block of its first corner, a framed link a term of the
energy of the frames, and one of the `L ^ 4` lines of a coarse link has at most `2 L ^ 4` times the
distance of their mean from the link. The energy of a pair that cannot save falls from the wall of a
window inwards. The least pair over the coarse field cannot save anything in any window.

## The row

This joins the two halves of the statement on one ball of cells by which outsides are exchanged
across a clean layer of the coarse field: cells off the reference are rare at every outside, and
where the cells are near the reference the potential of the step has a gap in every free direction.
Both read the one least pair over the coarse field.

## The constants at the values the hypotheses force

The number of `α₁` and `α₂` is about `2.4 · 10 ^ 7` for `α₁ = 2`, `α₂ = 1`; `C` is that number and
`1.62 · 10 ^ 10` times the number of the energy inside a window. AGAINST THE QUANTITY IT STANDS
BESIDE: the gap asks defects of about `L ^ (-20)`, so coarse plaquettes of a power of `1 / L`.

## The controls

The coarse field one: the least pair is the field one with frames one, and all defects are zero. The
forged claim leaves the distance `ε` out: one moved link is a defect.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`within_of_nearBlock`; `sq_plaq_le`; `cornerEnergy_eq_sum`; `sq_line_le`; `defectNumber`;
`defectNumber_ge`; `smallSite_of_energy`; `smallSite_of_cannotSave`; `smallSite_of_nearRef`;
`sharpness_le`; `chance_not_regular`.

## The domain of the statements

SU(2) in four dimensions; every torus with `Nf = 2 ^ J Nc`, `J > 0`, a window of `m + 4` coarse
sites at most the side of the torus; every coarse field with small plaquettes in the window; `α₁`,
`α₂` positive; for the chance every coupling `β ≥ 1` and every outside.
-/

set_option autoImplicit false

namespace Aperanton.TheLeastPairOfABlockStepAndAllNearItAreRegularDeepInsideAWindow4D



noncomputable section

open MeasureTheory
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell squareHol_one)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_one
  norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt shift_pt
  quatHom)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink
  charPlaq_one_eq stepMean cornerEnergy)
open Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D
  (two_mul_one_sub_inner)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (blockPlaq
  siteEnergy siteEnergy_nonneg)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave window_energy_le)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf cellWeight innerCells)
open Aperanton.LinkFieldsOnABox4D (Pt up)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  midBlock card_midBlock)
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D (Within within_self
  within_add within_shift parts_le corner_le_of_near one_sub_inner_le)
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
  (stepMean_eq_base)
open Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D (within_win win_mono
  up_mem_win)
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
  (framesAt)
open Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D (sitePlaqs)
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D (RegularSite)
open Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
  (SmallSite regularSite_of_small smallSite_move)
open Aperanton.AtEveryOutsideTheFieldOfABlockStepIsOneFieldUpToATurnExceptWithASmallChance4D
  (bound_mono)
open Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D (TouchedBy held)
open Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D
  (NearRef exists_least_pair chance_off_reference innerSites)

/-! ## 1. The defects of a coarse site by the energies near it -/

section OneSite

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ} {y : Site4D Nc}

/-- The block of a fine site near a coarse site is at most one step from it. -/
theorem within_of_nearBlock {z : Site4D Nf} (h : NearBlock L y z) :
    Within 1 y (coarseOf L z) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨fun μ ↦ ((t μ : Fin 3) : ℕ), fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h1 := (t μ).isLt
    change ((t μ : Fin 3) : ℕ) ≤ 2 * 1
    omega
  · rw [Nat.cast_one]
    exact ht μ

variable [∀ μ, NeZero (Nf μ)]

/-- The square of the distance of a plaquette from the unit is a term of the energy of the block of
its first corner. -/
theorem sq_plaq_le (L : ℕ) (U : Link4D Nf → SU2Group) (p : Plaquette4D Nf) :
    ‖quat (plaquetteHolonomy4D U p) - 1‖ ^ 2 ≤ blockPlaq L U (coarseOf L p.1 : Site4D Nc) := by
  classical
  have e : ‖quat (plaquetteHolonomy4D U p) - 1‖ = cell quatHom U p.1 p.2.1.1 p.2.1.2 := by
    unfold cell
    rw [squareHol_one]
    rfl
  rw [e]
  have h1 : cell quatHom U p.1 p.2.1.1 p.2.1.2 ^ 2 ≤ ∑ i, cell quatHom U p.1 p.2.1.1 i ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ cell quatHom U p.1 p.2.1.1 i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.2.1.2)
  have h2 : ∑ i, cell quatHom U p.1 p.2.1.1 i ^ 2 ≤ ∑ κ, ∑ i, cell quatHom U p.1 κ i ^ 2 :=
    Finset.single_le_sum (f := fun κ ↦ ∑ i, cell quatHom U p.1 κ i ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.2.1.1)
  have h3 : ∑ κ, ∑ i, cell quatHom U p.1 κ i ^ 2 ≤
      blockPlaq L U (coarseOf L p.1 : Site4D Nc) := by
    unfold blockPlaq
    exact Finset.single_le_sum (f := fun z : Site4D Nf ↦ ∑ κ, ∑ i, cell quatHom U z κ i ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  exact h1.trans (h2.trans h3)

/-- The energy of the frames of a coarse site is the sum of the squares of the distances of its
framed links from the unit. -/
theorem cornerEnergy_eq_sum (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    cornerEnergy (cubeLinks L) U r y =
      ∑ e ∈ cubeLinks L y, ‖quat (framedLink U (framesAt r y) e) - 1‖ ^ 2 := by
  unfold cornerEnergy
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have e1 : framedLink U (framesAt r y) e =
      (r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2) := rfl
  rw [e1, charPlaq_one_eq, charPlaq_eq_two_sub]
  ring

variable [∀ μ, NeZero (Nc μ)]

/-- Every line of a coarse link is as near to the value of the link as the mean of the lines is, up
to a factor `2 L ^ 4`. -/
theorem sq_line_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group)
    (y : Site4D Nc) (ν : Fin 4) {b : Pt} (hb : b ∈ midBlock L) :
    ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) b)) - quat (V (y, ν))‖ ^ 2 ≤
      2 * (L : ℝ) ^ 4 *
        (1 - inner ℝ (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν)))) := by
  have h1 : 2 * (1 - inner ℝ (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν)))) =
      ((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ midBlock L,
        ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) a)) - quat (V (y, ν))‖ ^ 2 := by
    have h := two_mul_one_sub_inner (A := midBlock L)
      (X := fun a ↦ quat (framedLine L U r (y, ν) (pt (cubeBase L y) a))) ⟨b, hb⟩
      (fun _ ↦ norm_quat _) (norm_quat (V (y, ν)))
    rw [card_midBlock] at h
    rw [stepMean_eq_base hL hNf h4 U r y ν]
    exact h
  have h2 := Finset.single_le_sum
    (f := fun a ↦ ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) a)) - quat (V (y, ν))‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) hb
  have hL' : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hL) 4
  refine h2.trans (le_of_eq ?_)
  have h3 : ∑ a ∈ midBlock L,
      ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) a)) - quat (V (y, ν))‖ ^ 2 =
        (L : ℝ) ^ 4 * (((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ midBlock L,
          ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) a)) - quat (V (y, ν))‖ ^ 2) :=
    (mul_inv_cancel_left₀ hL'.ne' _).symm
  rw [h3, ← h1]
  ring

/-- **`defectNumber`.** The number of `α₁` and `α₂` between the energies near a coarse site and the
squares of its defects. -/
def defectNumber (α₁ α₂ : ℝ) : ℝ := 2 * (1 / α₁ + 132 * (87480 + 1 / α₂))

variable {α₁ α₂ e η : ℝ} {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group}

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem defectNumber_ge (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    87480 + 1 / α₂ ≤ defectNumber α₁ α₂ ∧ 1 ≤ defectNumber α₁ α₂ := by
  have k1 := one_div_pos.mpr h₁
  have k2 := one_div_pos.mpr h₂
  unfold defectNumber
  constructor <;> linarith only [k1, k2]

/-- **SMALL ENERGIES MAKE A COARSE SITE WITH SMALL DEFECTS.** If the energies of all coarse sites at
most two steps from `y` are at most a small `e`, and the own frames of the block of `y` are within
`η` of the unit, then every defect of `y` is at most `η`, as soon as `η ^ 2` is at least the number
of `α₁` and `α₂` times `L ^ 4 e`. -/
theorem smallSite_of_energy (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (he : 81 * e ≤ 1 / 200000000)
    (h : ∀ y', Within 2 y y' → siteEnergy α₁ α₂ L U r V y' ≤ e) (η0 : 0 ≤ η)
    (hη : defectNumber α₁ α₂ * ((L : ℝ) ^ 4 * e) ≤ η ^ 2)
    (hown : ∀ z, (coarseOf L z : Site4D Nc) = y → ‖quat (r (y, z)) - 1‖ ≤ η) :
    SmallSite L V U r η y := by
  classical
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have L2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by linarith only [L1]) 2
  have L4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ L1
  have L24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  have e0 : 0 ≤ e := (siteEnergy_nonneg h₁.le h₂.le L U r V y).trans (h y (within_self 2 y))
  obtain ⟨D1, D2⟩ := defectNumber_ge h₁ h₂
  have k2 := one_div_pos.mpr h₂
  have near1 : ∀ y', Within 1 y y' → Within 2 y y' := fun y' hy ↦ within_add hy (within_self 1 y')
  have E1 : e ≤ η ^ 2 := by
    have j1 : e ≤ (L : ℝ) ^ 4 * e := le_mul_of_one_le_left e0 L4
    have j2 : (L : ℝ) ^ 4 * e ≤ defectNumber α₁ α₂ * ((L : ℝ) ^ 4 * e) :=
      le_mul_of_one_le_left (e0.trans j1) D2
    exact j1.trans (j2.trans hη)
  have E2 : (87480 + 1 / α₂) * e * (L : ℝ) ^ 2 ≤ η ^ 2 := by
    have j1 : (87480 + 1 / α₂) * e * (L : ℝ) ^ 2 ≤ (87480 + 1 / α₂) * e * (L : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left L24 (mul_nonneg (by linarith only [k2]) e0)
    have j2 := mul_le_mul_of_nonneg_right D1 (mul_nonneg (zero_le_one.trans L4) e0)
    linarith only [j1, j2, hη]
  have c1 := corner_le_of_near (U := U) (r := r) (V := V) h₁ h₂ hL hNf h4 he
    fun y' hy ↦ h y' (near1 y' hy)
  refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_, fun ν b hb ↦ ?_, hown⟩
  · have j1 : ((p.1, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y := (Finset.mem_filter.mp hp).2.1
    have j2 : NearBlock L y p.1 := (Finset.mem_filter.mp j1).2.1
    have j3 := (parts_le h₁ h₂ hL (h _ (near1 _ (within_of_nearBlock j2)))).1
    exact le_of_sq_le_sq ((sq_plaq_le L U p).trans (j3.trans E1)) η0
  · rw [cornerEnergy_eq_sum] at c1
    have j1 := Finset.single_le_sum
      (f := fun e ↦ ‖quat (framedLink U (framesAt r y) e) - 1‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hl
    exact le_of_sq_le_sq (j1.trans (c1.trans E2)) η0
  · have c2 := corner_le_of_near (y := shiftSite4D y ν) (U := U) (r := r) (V := V) h₁ h₂ hL hNf
      h4 he fun y' hy ↦ h y' (within_add (within_shift y ν) hy)
    have j1 := one_sub_inner_le (U := U) (r := r) (V := V) hL hNf h4 y ν
    have j2 := (parts_le h₁ h₂ hL (h y (within_self 2 y))).2.1 ν
    have j3 := sq_line_le hL hNf h4 U r V y ν hb
    have j4 : 66 / (L : ℝ) ^ 2 * (cornerEnergy (cubeLinks L) U r y +
        cornerEnergy (cubeLinks L) U r (shiftSite4D y ν)) ≤ 132 * ((87480 + 1 / α₂) * e) := by
      have j5 := mul_le_mul_of_nonneg_left (add_le_add c1 c2)
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 66) L2.le)
      have j6 : 66 / (L : ℝ) ^ 2 * ((87480 + 1 / α₂) * e * (L : ℝ) ^ 2 +
          (87480 + 1 / α₂) * e * (L : ℝ) ^ 2) =
            132 * ((87480 + 1 / α₂) * e) * ((L : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
      rw [j6, div_self L2.ne', mul_one] at j5
      exact j5
    have j7 : 1 - inner ℝ (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))) ≤
        (1 / α₁ + 132 * (87480 + 1 / α₂)) * e := by
      have j8 : (1 / α₁ + 132 * (87480 + 1 / α₂)) * e =
          e / α₁ + 132 * ((87480 + 1 / α₂) * e) := by ring
      rw [j8]
      linarith only [j1, j2, j4]
    have j9 := mul_le_mul_of_nonneg_left j7
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans L4))
    have j10 : 2 * (L : ℝ) ^ 4 * ((1 / α₁ + 132 * (87480 + 1 / α₂)) * e) =
        defectNumber α₁ α₂ * ((L : ℝ) ^ 4 * e) := by
      unfold defectNumber
      ring
    rw [j10] at j9
    exact le_of_sq_le_sq (j3.trans (j9.trans hη)) η0

end OneSite

/-! ## 2. A pair that cannot save has small defects deep in a window -/

section Window

/-- **A PAIR THAT CANNOT SAVE HAS SMALL DEFECTS DEEP IN A WINDOW.** The coarse field `V` has
plaquettes of at most `t` in a window of `m` coarse sites a side, and the pair of a fine field and
frames over it cannot save more than `δ` there. Then at every coarse site at a distance of at least
`3 + 12 k` from the wall all defects of the pair are at most `η`, as soon as the own frames are
within `η` of the unit and `η ^ 2` is at least
`C L ^ 4 (t ^ 2 m ^ 4 + δ + θ ^ k m ^ 4 L ^ 4)` for the side `L = 2 ^ J` of the blocks. The numbers
`C` and `θ < 1` depend on `α₁` and `α₂` alone. -/
theorem smallSite_of_cannotSave {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) : ∃ C θ : ℝ, 0 < C ∧
    0 ≤ θ ∧ θ < 1 ∧ ∀ (J m k : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t δ η : ℝ), 0 < J →
        (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ t → 0 ≤ δ →
          (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
            CannotSave α₁ α₂ (2 ^ J) y₀ m δ U r V → 0 ≤ η → η ≤ 1 →
              C * (((2 ^ J : ℕ) : ℝ) ^ 4 * (t ^ 2 * (m : ℝ) ^ 4 + δ +
                θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ η ^ 2 →
                (∀ z, ‖quat (r ((coarseOf (2 ^ J) z : Site4D Nc), z)) - 1‖ ≤ η) →
                  ∀ c ∈ Win (3 + 12 * k) (m - 12 * k - 2),
                    SmallSite (2 ^ J) V U r η (pt y₀ c) := by
  obtain ⟨C, θ, hC, θ0, θ1, hW⟩ := window_energy_le h₁ h₂
  have D2 := (defectNumber_ge h₁ h₂).2
  refine ⟨(defectNumber α₁ α₂ + 16200000000) * C, θ, mul_pos (by linarith only [D2]) hC, θ0, θ1,
    ?_⟩
  intro J m k Nf Nc _ _ U r V y₀ t δ η hJ hNf hm ht hδ hV hs η0 η1 hη hown c hc
  have hL : 0 < 2 ^ J := pow_pos two_pos J
  have L1 : (1 : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast hL
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ((2 ^ J : ℕ) : ℝ) := ⟨_, rfl⟩
  have h4 : ∀ μ, 4 ≤ Nc μ := fun μ ↦ (Nat.le_add_left 4 m).trans (hm μ)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = t ^ 2 * (m : ℝ) ^ 4 + δ +
      θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    positivity
  have H : ∑ c ∈ Win (1 + 12 * k) (m - 12 * k), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) ≤
      C * S := by
    refine (hW J Nf Nc y₀ m k t δ U r V hJ hNf hm ht hδ hV hs).trans (le_of_eq ?_)
    rw [hS]
    ring
  rw [← hS, ← hl] at hη
  rw [← hl] at L1
  have l4 : (1 : ℝ) ≤ l ^ 4 := one_le_pow₀ L1
  have CS : 0 ≤ C * S := mul_nonneg hC.le S0
  have CS4 : C * S ≤ l ^ 4 * (C * S) := le_mul_of_one_le_left CS l4
  have e1 : (defectNumber α₁ α₂ + 16200000000) * C * (l ^ 4 * S) =
      defectNumber α₁ α₂ * (l ^ 4 * (C * S)) + 16200000000 * (l ^ 4 * (C * S)) := by ring
  rw [e1] at hη
  have p1 : 0 ≤ defectNumber α₁ α₂ * (l ^ 4 * (C * S)) :=
    mul_nonneg (zero_le_one.trans D2) (CS.trans CS4)
  have p2 : η ^ 2 ≤ 1 := pow_le_one₀ η0 η1
  refine smallSite_of_energy (e := C * S) h₁ h₂ hL hNf h4 ?_ (fun y' hy' ↦ ?_) η0 ?_
    fun z hz ↦ ?_
  · linarith only [CS4, hη, p1, p2]
  · obtain ⟨c', hc', rfl, -⟩ := within_win (by omega) hc hy'
    have hw := mem_win.mp hc 0
    have hc2 : c' ∈ Win (1 + 12 * k) (m - 12 * k) := win_mono (by omega) (by omega) hc'
    exact (Finset.single_le_sum
      (f := fun c ↦ siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c))
        (fun c _ ↦ siteEnergy_nonneg h₁.le h₂.le _ U r V _) hc2).trans H
  · rw [← hl]
    linarith only [hη, CS.trans CS4]
  · have h := hown z
    rw [hz] at h
    exact h

end Window

/-! ## 3. Every configuration near a small one is small -/

section Near

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **ALL NEAR A SMALL SITE IS SMALL.** If the reference `p` has defects of at most `η` at the
coarse site `y`, and `x` is within `ε` of it at `y` and at the four next coarse sites, then the
defects of `x` at `y` are at most `η + (L + 4) ε`. -/
theorem smallSite_of_nearRef {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) {V : Link4D Nc → SU2Group} {x p : StepCell Nf Nc → SU2Group} {η ε : ℝ}
    {y : Site4D Nc}
    (hs : SmallSite L V (fieldOf p) (framesOf p) η y) (hε : 0 ≤ ε) (h0 : NearRef L y ε x p)
    (h1 : ∀ ν, NearRef L (shiftSite4D y ν) ε x p) :
    SmallSite L V (fieldOf x) (framesOf x) (η + (L + 4) * ε) y :=
  smallSite_move hs hL hNf h4 hε h0.1 (fun z hz ↦ h0.2 y z hz hz) fun ν z hz ↦ (h1 ν).2 _ z hz hz

end Near

/-! ## 4. All coarse sites deep in a window are regular, except with a small chance -/

section Chance

/-- The two sharpnesses of a step at the coupling `β` are at most `M ^ 2`. -/
theorem sharpness_le {α₁ α₂ β m l M : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (hβ : 1 ≤ β) (hm : 1 ≤ m)
    (hl : 1 ≤ l) (hM : 4 * (β * (128 + 12 * α₁ + 2592 * α₂) * (m ^ 4 * l ^ 4)) < M) :
    α₂ * β / (2 * l ^ 2) ≤ M ^ 2 ∧ α₁ * β / 4 ≤ M ^ 2 ∧ 1 ≤ M := by
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  have q1 : (1 : ℝ) ≤ m ^ 4 * l ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ hl)
  have b1 : 0 < α₁ * β := mul_pos a₁ β0
  have b2 : 0 < α₂ * β := mul_pos a₂ β0
  have q2 : β * (128 + 12 * α₁ + 2592 * α₂) ≤
      β * (128 + 12 * α₁ + 2592 * α₂) * (m ^ 4 * l ^ 4) :=
    le_mul_of_one_le_right (mul_pos β0 (by linarith only [a₁, a₂])).le q1
  have q3 : β * (128 + 12 * α₁ + 2592 * α₂) =
      128 * β + 12 * (α₁ * β) + 2592 * (α₂ * β) := by ring
  rw [q3] at q2
  have q4 : 128 * β + 12 * (α₁ * β) + 2592 * (α₂ * β) ≤ M := by
    linarith only [q2, hM, b1, b2, β0]
  have M1 : 1 ≤ M := by linarith only [q4, b1, b2, hβ]
  have M2 : M ≤ M ^ 2 := by
    have h := mul_le_mul_of_nonneg_left M1 (zero_le_one.trans M1)
    rw [mul_one, ← sq] at h
    exact h
  refine ⟨?_, by linarith only [q4, M2, b1, b2, β0], M1⟩
  have q5 : α₂ * β / (2 * l ^ 2) ≤ α₂ * β :=
    div_le_self b2.le (by linarith only [one_le_pow₀ (n := 2) hl])
  linarith only [q5, q4, M2, b1, b2, β0]

/-- **AT EVERY OUTSIDE ALL COARSE SITES DEEP IN A WINDOW ARE REGULAR, EXCEPT WITH A SMALL CHANCE.**
The coarse field `V` is held, with plaquettes of at most `t` in a window of `m` coarse sites a side.
The law of the fine links and the frames has Wilson's weight at the coupling `β`, the density of the
frames and the coarse links, and a pull of the sharpness `b` on every own frame. If the numbers `t`,
`δ`, `θ ^ k`, `σ`, `ρ` and `η` are small as said, then at every outside `x₀` of a set `S` that holds
the inner cells of the window and all that the turns of their fine sites touch, every coarse site
deep in the window is regular with the number `η'`, except with the chance of
`chance_off_reference`. At regular coarse sites the potential of the step is convex. -/
theorem chance_not_regular {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) : ∃ C θ : ℝ, 0 < C ∧
    0 ≤ θ ∧ θ < 1 ∧ ∀ (J m k : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t δ η : ℝ),
        0 < J → 0 < m → (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ t → 0 ≤ δ →
          (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
            C * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
              θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ 1 →
      0 ≤ η → η ≤ 1 → C * (((2 ^ J : ℕ) : ℝ) ^ 4 * (t ^ 2 * (m : ℝ) ^ 4 +
        θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ η ^ 2 →
      ∀ (M R : ℕ) (β b σ ρ ζ η' : ℝ) (S : Finset (StepCell Nf Nc))
        (x₀ : StepCell Nf Nc → SU2Group),
        1 ≤ β → 4 * (β * (128 + 12 * α₁ + 2592 * α₂) *
          ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)) < M → 0 ≤ b → b ≤ (M : ℝ) ^ 2 → 0 ≤ σ → 0 ≤ ρ →
        C * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 * (((2 ^ J : ℕ) : ℝ) ^ 6 * δ +
          ((2 ^ J : ℕ) : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (C * ((J : ℝ) + 1) ^ 2)))))) ≤ σ ^ 2 →
        ζ = η + (((2 ^ J : ℕ) : ℝ) + 4) * (3 * (σ + ρ)) → ζ ≤ η' →
        648 * ((2 ^ J : ℕ) : ℝ) ^ 4 * (α₂ * β / (2 * ((2 ^ J : ℕ) : ℝ) ^ 2) * ζ ^ 2 + 128 +
          Real.log M) ≤ α₂ * β / (2 * ((2 ^ J : ℕ) : ℝ) ^ 2) * η' ^ 2 →
        2 * ζ + √((2 * (α₁ * β / 4 * ζ ^ 2) + 64 + 8 * Real.log M) / (α₁ * β / 4)) ≤ η' →
        innerCells Nf (2 ^ J) y₀ m ⊆ S →
        (∀ z ∈ innerSites Nf (2 ^ J) y₀ m, ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S) →
        (∫⋯∫⁻_S, {x | ¬ ∀ c ∈ Win (8 + 12 * k + R) (m - (8 + 12 * k) - R - 1),
            RegularSite (2 ^ J) (α₂ * β / (2 * ((2 ^ J : ℕ) : ℝ) ^ 2)) (α₁ * β / 4) V (fieldOf x)
              (framesOf x) η' (pt y₀ c)}.indicator
                (fun x ↦ ENNReal.ofReal (cellWeight α₁ α₂ β (2 ^ J) V x) *
                  held (2 ^ J) b Finset.univ x) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
          (ENNReal.ofReal (Real.exp (12 * (m : ℝ) ^ 4 - β / 2 * δ) *
              (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4))) +
            (innerSites Nf (2 ^ J) y₀ m).card *
              ENNReal.ofReal (Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8)) *
            (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (cellWeight α₁ α₂ β (2 ^ J) V x) *
              held (2 ^ J) b Finset.univ x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨C₁, θ₁, hC₁, θ₁0, θ₁1, H₁⟩ := chance_off_reference a₁ a₂
  obtain ⟨C₂, θ₂, hC₂, θ₂0, θ₂1, H₂⟩ := smallSite_of_cannotSave a₁ a₂
  refine ⟨max C₁ C₂, max θ₁ θ₂, lt_max_of_lt_left hC₁, le_max_of_le_left θ₁0, max_lt θ₁1 θ₂1, ?_⟩
  intro J m k Nf Nc _ _ V y₀ t δ η hJ hm0 hNf hm ht hδ hV h6 η0 η1 hη M R β b σ ρ ζ η' S x₀ hβ hM
    hb hbM hσ hρ hR hζ hζ' hc1 hc2 hS hS'
  have hL : 0 < 2 ^ J := pow_pos two_pos J
  have L1 : (1 : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast hL
  have m1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have h4 : ∀ μ, 4 ≤ Nc μ := fun μ ↦ (Nat.le_add_left 4 m).trans (hm μ)
  have θa : θ₁ ^ k ≤ max θ₁ θ₂ ^ k := pow_le_pow_left₀ θ₁0 (le_max_left _ _) k
  have θb : θ₂ ^ k ≤ max θ₁ θ₂ ^ k := pow_le_pow_left₀ θ₂0 (le_max_right _ _) k
  have q0 : 0 ≤ (m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4 := by positivity
  obtain ⟨p, hp, hown⟩ := exists_least_pair α₁ α₂ hL hNf V
  have k1 : C₁ * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
      θ₁ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ 1 := by
    refine le_trans (mul_le_mul (le_max_left C₁ C₂) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right θa q0)) (by positivity)) ?_ ?_) h6
    · positivity
    · exact (lt_max_of_lt_left hC₁).le
  have k2 : C₂ * (((2 ^ J : ℕ) : ℝ) ^ 4 * (t ^ 2 * (m : ℝ) ^ 4 + 0 +
      θ₂ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ η ^ 2 := by
    rw [add_zero]
    refine le_trans (mul_le_mul (le_max_right C₁ C₂) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right θb q0)) (by positivity)) ?_ ?_) hη
    · positivity
    · exact (lt_max_of_lt_left hC₁).le
  have k3 := (bound_mono (j := ((J : ℝ) + 1) ^ 2) (n := (m : ℝ)) (m := (m : ℝ))
    (A := ((2 ^ J : ℕ) : ℝ) ^ 6 * δ) (B := ((2 ^ J : ℕ) : ℝ) ^ 4) (R := (R : ℝ)) hC₁
      (le_max_left C₁ C₂) (by positivity) (by positivity) le_rfl (by positivity) (by positivity)
        (Nat.cast_nonneg R)).trans hR
  have hpS := H₂ J m k Nf Nc (fieldOf p) (framesOf p) V y₀ t 0 η hJ hNf hm ht le_rfl hV
    (hp y₀ m 0 hm le_rfl) η0 η1 k2 fun z ↦ by
      have h : framesOf p ((coarseOf (2 ^ J) z : Site4D Nc), z) = 1 := hown z
      rw [h, quat_one, sub_self, norm_zero]
      exact η0
  obtain ⟨s1, s2, M1⟩ := sharpness_le a₁ a₂ hβ m1 L1 hM
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  have main := H₁ J m k Nf Nc V y₀ t δ p hJ hm0 hNf hm ht hδ hV k1 (hp y₀ m δ hm hδ) hown M R β b
    σ ρ S x₀ hβ hM hb hbM hσ hρ k3 hS hS'
  refine le_trans ?_ main
  refine lmarginal_mono (fun x ↦ ?_) x₀
  refine Set.indicator_le_indicator_of_subset (fun x hx ↦ ?_) (fun _ ↦ zero_le) x
  intro hall
  refine hx fun c hc ↦ ?_
  have hcw := mem_win.mp hc 0
  have g0 := hall c (win_mono le_rfl (by omega) hc)
  have g1 : ∀ ν, NearRef (2 ^ J) (shiftSite4D (pt y₀ c) ν) (3 * (σ + ρ)) x p := fun ν ↦ by
    have e : shiftSite4D (pt y₀ c) ν = pt y₀ (up c ν) := shift_pt _ _ _
    rw [e]
    exact hall _ (win_mono le_rfl (by omega) (up_mem_win hc ν))
  have hsm := smallSite_of_nearRef hL hNf h4 (hpS c (win_mono (by omega) (by omega) hc))
    (by positivity) g0 g1
  rw [← hζ] at hsm
  exact regularSite_of_small hsm hL hNf h4 (by positivity) (by positivity)
    (by exact_mod_cast (zero_lt_one.trans_le M1)) s1 s2 hζ' hc1 hc2

end Chance

end

end Aperanton.TheLeastPairOfABlockStepAndAllNearItAreRegularDeepInsideAWindow4D
