/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheBallOfAGoodCellOfABlockStepHasAGapAndFallingRowsAtEveryOutside4D
/-!
# The weight of one block step over Wilson's weight splits across a clean layer

Namespace `Aperanton.TheWeightOfOneBlockStepOverWilsonsWeightSplitsAcrossACleanLayer4D`.

## What it binds

One framed block step of the side `L = 2 ^ J` in SU(2) over Wilson's weight on the four-dimensional
torus: `stepValue α₁ α₂ κ V` is the integral of Wilson's weight with the coupling `κ` times the
densities of the frames and of the coarse links, over all fine links and all frames, as a function
of the coarse field `V` (`effWeight` of a tower of one step, root 3086). Four coarse fields agree
off two sets `A` and `B` of coarse sites, and there their plaquettes are at most `1 / L ^ 44`. On
`A` and `B` they are any fields.

## What it proves

1. `room_le`, `exists_side`: every side condition of the step holds from one number of doublings on.
2. `smallOff_congr`: a coarse field that agrees with a clean one off the two sets is clean there.
3. `stepValue_splits`: THE WEIGHT OF ONE BLOCK STEP OVER WILSON'S WEIGHT SPLITS ACROSS A CLEAN
   LAYER. The mixed difference of the logarithm of the weight for a change next to `A` and a change
   next to `B` falls faster than every power of the side, with one factor for every stride of
   `75 L ^ (2 C + 38)` coarse links between the two sets. The coupling lies between the power `106`
   and any fixed power `C` of the side. The bound is free of the size of the torus and of the four
   fields.

## The proof

The exchange of outsides across a clean layer asks two properties of the law in one ball, over each
of two coarse fields that differ next to `B` alone, with one reference for both: a rough ball is
rare at every outside, and the effective potential of the ball has a gap and falling rows. Both are
theorems for one block step over Wilson's weight, with the pair of least energy as the reference.
The energy of a coarse site reads the coarse field at the links that start there, so the pair of
least energy over one of the two fields saves nothing over the other in all windows off `B`.

## The row

The exchange of outsides across a clean layer at the first level (roots 2982, 3002), with its two
inputs proved for Wilson's weight.

## The constants at the values the hypotheses force

The bound is `8 π α₁ κ |A| ^ 2 / L ^ ((8 C + 161) (n₀ + 1))`. The coupling is at most `L ^ C`, so
for two sets of at most `L ^ (3 C)` sites the bound is below one already at `n₀ = 0`.

## The controls

For `V₁₀ = V₀₀` the mixed difference is zero. The forged claim leaves out the distance of the two
sets: two changes at neighbouring sites meet in one plaquette or one noise, and the number of the
strides, which would then be free, makes the bound zero.

## The field it works towards

The law of the coarse field of every level (roots 2982, 3002). The end theorem of SU(2) (root 2935)
asks it in its second hypothesis.

## The names it supplies

`room_le`; `exists_side`; `smallOff_congr`; `stepValue`; `stepValue_splits`.

## The domain of the statements

SU(2); every coarse torus with sides of at least `4 L + 4`; every two sets of coarse sites; every
four coarse fields with the agreement above; every coupling between two powers of the side.
-/

set_option autoImplicit false

namespace Aperanton.TheWeightOfOneBlockStepOverWilsonsWeightSplitsAcrossACleanLayer4D



noncomputable section

open MeasureTheory Function
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell squareHol_one)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D (effWeight)
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D (TurnWeight)
open Aperanton.TowerInExponentialCharts4D
open Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D (weightSlope)
open Aperanton.NumbersOfTheStepsFit4D (SlowSides radii strides)
open Aperanton.EffectiveWeightOfATowerOfSU2FromTwoRates4D (trace2 tracePull tracePull_weight
  smallSide_su2)
open Aperanton.GapAndFallOfTheSecondDerivatives4D (su2_effWeight_exchange_of_gap_and_fall)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell)
open Aperanton.TheChanceOfACellFarFromTheLeastPairIsBelowEveryPowerOfTheSide4D (exists_doublings
  side_pow_le_exp)
open Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D (cellsFrom)
open Aperanton.TheBallOfAGoodCellOfABlockStepIsRarelyRoughAtEveryOutside4D (SmallOff LeastOff
  exists_leastOff)
open Aperanton.TheBallOfAGoodCellOfABlockStepHasAGapAndFallingRowsAtEveryOutside4D
  (reference_const exists_tracePull_eq lawInPowers_one)

/-! ## 1. The numbers of one step -/

section Numbers

/-- THE SLOPE of the logarithm of the weight of one block step over Wilson's weight, times the half
side of the boxes, is below the coupling. -/
theorem room_le {α₁ α₂ κ l : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (hκ : 0 < κ)
    (hl : 324 * α₂ + 5 * α₁ + 24 ≤ l) (i : ℕ) :
    weightSlope 1 κ (fun _ ↦ α₂ * κ / (2 * l ^ 2)) (fun _ ↦ α₁ * κ / 4) i * 6 *
      (3 * l⁻¹ ^ 33) ≤ κ := by
  have l24 : 24 ≤ l := by linarith only [hl, a₁, a₂]
  have l0 : 0 < l := by linarith only [l24]
  have v0 : 0 < l⁻¹ := inv_pos.mpr l0
  have hv : l * l⁻¹ = 1 := mul_inv_cancel₀ l0.ne'
  have v1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [l24])
  have h1 : 648 * (α₂ * κ / (2 * l ^ 2)) ≤ 324 * α₂ * κ := by
    have h2 : 1 ≤ l ^ 2 := one_le_pow₀ (by linarith only [l24])
    have h3 : α₂ * κ / (2 * l ^ 2) ≤ α₂ * κ / 2 :=
      div_le_div_of_nonneg_left (mul_pos a₂ hκ).le two_pos (by linarith only [h2])
    linarith only [h3]
  have h2 : (if i + 1 = 1 then 24 * |κ| else 0) ≤ 24 * κ := by
    split_ifs
    · exact le_of_eq (by rw [abs_of_pos hκ])
    · linarith only [hκ]
  have h3 : weightSlope 1 κ (fun _ ↦ α₂ * κ / (2 * l ^ 2)) (fun _ ↦ α₁ * κ / 4) i ≤ κ * l := by
    have h4 : κ * (324 * α₂ + 5 * α₁ + 24) ≤ κ * l := mul_le_mul_of_nonneg_left hl hκ.le
    have h5 : 0 ≤ α₁ * κ := (mul_pos a₁ hκ).le
    have h6 : weightSlope 1 κ (fun _ ↦ α₂ * κ / (2 * l ^ 2)) (fun _ ↦ α₁ * κ / 4) i =
        648 * (α₂ * κ / (2 * l ^ 2)) + 16 * (α₁ * κ / 4) + α₁ * κ / 4 +
          if i + 1 = 1 then 24 * |κ| else 0 := rfl
    rw [h6]
    linarith only [h1, h2, h4, h5]
  have h6 : 0 ≤ 6 * (3 * l⁻¹ ^ 33) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg v0.le _))
  have h7 : l⁻¹ ^ 32 ≤ l⁻¹ := pow_le_of_le_one v0.le v1 (by norm_num)
  have h8 : 18 * l⁻¹ ≤ 1 := by
    have h9 : 18 * l⁻¹ ≤ l * l⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [l24]) v0.le
    rwa [hv] at h9
  calc weightSlope 1 κ (fun _ ↦ α₂ * κ / (2 * l ^ 2)) (fun _ ↦ α₁ * κ / 4) i * 6 *
        (3 * l⁻¹ ^ 33) =
        weightSlope 1 κ (fun _ ↦ α₂ * κ / (2 * l ^ 2)) (fun _ ↦ α₁ * κ / 4) i *
          (6 * (3 * l⁻¹ ^ 33)) := mul_assoc _ _ _
    _ ≤ κ * l * (6 * (3 * l⁻¹ ^ 33)) := mul_le_mul_of_nonneg_right h3 h6
    _ = κ * (18 * ((l * l⁻¹) * l⁻¹ ^ 32)) := by ring
    _ ≤ κ * 1 := by
        rw [hv, one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith only [h7, h8]) hκ.le
    _ = κ := mul_one κ

/-- **EVERY SIDE CONDITION OF THE STEP HOLDS FROM ONE NUMBER OF DOUBLINGS ON.** -/
theorem exists_side (α₁ α₂ : ℝ) (C D P : ℕ) {r : ℝ} (hr : 0 < r) : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
    324 * α₂ + 5 * α₁ + 24 ≤ ((2 ^ J : ℕ) : ℝ) ∧ 1500 ≤ 2 ^ J ∧ 28 * D + P + 61 ≤ 2 ^ J ∧
      C + 3 ≤ 2 ^ J / 150 ∧ ((2 ^ J : ℕ) : ℝ) ^ C ≤ Real.exp ((2 ^ J : ℕ) : ℝ) ∧
        3 * ((2 ^ J : ℕ) : ℝ)⁻¹ ^ 33 ≤ r / 3 := by
  obtain ⟨J₁, h₁⟩ := exists_doublings (324 * α₂ + 5 * α₁ + 24) 0
  obtain ⟨J₂, h₂⟩ := exists_doublings ((1500 + (28 * D + P + 61) + 150 * (C + 3) : ℕ) : ℝ) 0
  obtain ⟨J₃, h₃⟩ := exists_doublings (C : ℝ) 1
  obtain ⟨J₄, h₄⟩ := exists_doublings (9 / r) 0
  refine ⟨max (max J₁ J₂) (max J₃ J₄), fun J hJ ↦ ?_⟩
  have g₁ := h₁ J (((le_max_left _ _).trans (le_max_left _ _)).trans hJ)
  have g₂ := h₂ J (((le_max_right _ _).trans (le_max_left _ _)).trans hJ)
  have g₃ := h₃ J (((le_max_left _ _).trans (le_max_right _ _)).trans hJ)
  have g₄ := h₄ J (((le_max_right _ _).trans (le_max_right _ _)).trans hJ)
  rw [pow_zero, mul_one] at g₁ g₂ g₄
  rw [pow_one] at g₃
  have k₂ : 1500 + (28 * D + P + 61) + 150 * (C + 3) ≤ 2 ^ J := Nat.cast_le.mp g₂
  have l1 : 1 ≤ ((2 ^ J : ℕ) : ℝ) := Nat.one_le_cast.mpr Nat.one_le_two_pow
  have l0 : 0 < ((2 ^ J : ℕ) : ℝ) := by linarith only [l1]
  have k₃ : 1500 ≤ 2 ^ J :=
    ((Nat.le_add_right 1500 _).trans (Nat.le_add_right _ _)).trans k₂
  have k₄ : 28 * D + P + 61 ≤ 2 ^ J :=
    ((Nat.le_add_left _ 1500).trans (Nat.le_add_right _ _)).trans k₂
  have k₅ : (C + 3) * 150 ≤ 2 ^ J :=
    ((le_of_eq (Nat.mul_comm _ _)).trans (Nat.le_add_left _ _)).trans k₂
  refine ⟨g₁, k₃, k₄, (Nat.le_div_iff_mul_le (by norm_num)).mpr k₅, ?_, ?_⟩
  · refine (side_pow_le_exp J C).trans (Real.exp_le_exp.mpr ?_)
    have h : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    linarith only [g₃, h]
  · have v0 : 0 < ((2 ^ J : ℕ) : ℝ)⁻¹ := inv_pos.mpr l0
    have h1 : ((2 ^ J : ℕ) : ℝ)⁻¹ ^ 33 ≤ ((2 ^ J : ℕ) : ℝ)⁻¹ :=
      pow_le_of_le_one v0.le (inv_le_one_of_one_le₀ l1) (by norm_num)
    have h2 : 9 ≤ ((2 ^ J : ℕ) : ℝ) * r := (div_le_iff₀ hr).mp g₄
    have h3 : 9 * ((2 ^ J : ℕ) : ℝ)⁻¹ ≤ r := by
      have h4 := mul_le_mul_of_nonneg_right h2 v0.le
      have h5 : ((2 ^ J : ℕ) : ℝ) * r * ((2 ^ J : ℕ) : ℝ)⁻¹ = r := by
        rw [mul_right_comm, mul_inv_cancel₀ l0.ne', one_mul]
      rwa [h5] at h4
    linarith only [h1, h3]

end Numbers

/-! ## 2. A coarse field that is clean off two sets -/

/-- Two coarse fields that agree off the two sets are small together off them. -/
theorem smallOff_congr {Nc : Fin 4 → ℕ} {A B : Finset (Site4D Nc)} {V W : Link4D Nc → SU2Group}
    {t : ℝ} (h : SmallOff A B V t) (hW : ∀ ℓ : Link4D Nc, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V ℓ) :
    SmallOff A B W t := by
  intro y κ i h1 h2 h3
  have e : cell quatHom W y κ i = cell quatHom V y κ i := by
    unfold cell
    rw [squareHol_one, squareHol_one, hW (y, κ) h1.1 h1.2, hW (shiftSite4D y κ, i) h2.1 h2.2,
      hW (shiftSite4D y i, κ) h3.1 h3.2, hW (y, i) h1.1 h1.2]
  rw [e]
  exact h y κ i h1 h2 h3

/-! ## 3. The weight of one block step over Wilson's weight splits across a clean layer -/

section Step

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- THE WEIGHT OF A COARSE FIELD AFTER ONE FRAMED BLOCK STEP OVER WILSON'S WEIGHT with the coupling
`κ`: the integral over all fine links and all frames. The noises of the coarse links have the
sharpness `α₁ κ / 4`, the frames `α₂ κ / (2 L ^ 2)`. -/
def stepValue (α₁ α₂ κ : ℝ) (V : Link4D (side N L 0) → SU2Group) : ℝ :=
  effWeight trace2 κ (fun _ ↦ α₂ * κ / (2 * (L 0 : ℝ) ^ 2)) (fun _ ↦ α₁ * κ / 4) 1 V

/-- **THE WEIGHT OF ONE BLOCK STEP OVER WILSON'S WEIGHT SPLITS ACROSS A CLEAN LAYER.** One framed
block step of the side `L 0 = 2 ^ J` in SU(2), on a coarse torus with sides of at least
`4 * 2 ^ J + 4`, over Wilson's weight with a coupling between the power `106` and any fixed power
`C` of the side. Four coarse fields agree off `A` and `B`, and there their plaquettes are at most
`1 / L ^ 44`; on `A` and `B` they are any fields. If `A` and `B` are farther apart than
`75 (n₀ + 1) + 78` times the power `2 C + 38` of the side, then the mixed difference of the
logarithm of the weight is at most a number of the order of the coupling times
`|A| ^ 2 / L ^ ((8 C + 161) (n₀ + 1))`. The side has to exceed a number that depends on `α₁`, `α₂`,
`C` alone; the size of the torus and the four fields do not enter. -/
theorem stepValue_splits {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (C : ℕ) :
    ∃ J₀ : ℕ, ∀ (J : ℕ) (N : Fin 4 → ℕ) (L : ℕ → ℕ) [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
      (A B : Finset (Site4D (side N L 0))) (κ : ℝ)
      (V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → SU2Group) (n₀ : ℕ),
      J₀ ≤ J → (∀ i, L i = 2 ^ J) → (∀ μ, 4 * 2 ^ J + 4 ≤ side N L 0 μ) →
      (L 0 : ℝ) ^ 106 ≤ κ → κ ≤ (L 0 : ℝ) ^ C → A.Nonempty →
      (∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) → (∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) → (∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ) →
      SmallOff A B V₀₀ ((L 0 : ℝ)⁻¹ ^ 44) →
      (∀ b ∈ B, ∀ a' ∈ A, ((n₀ : ℝ) + 1) * (75 * (L 0 : ℝ) ^ (2 * C + 38)) +
        78 * (L 0 : ℝ) ^ (2 * C + 38) < dist (place N L 0 a') (place N L 0 b)) →
        |Real.log (stepValue α₁ α₂ κ V₁₁) - Real.log (stepValue α₁ α₂ κ V₁₀) -
          Real.log (stepValue α₁ α₂ κ V₀₁) + Real.log (stepValue α₁ α₂ κ V₀₀)| ≤
            16 * (α₁ * κ / 4 * (2 * Real.pi) * A.card) *
              (A.card * ((L 0 : ℝ) ^ ((8 * C + 161) * (n₀ + 1)))⁻¹) := by
  have hr := haarChartRadius_pos su2Subgroup isClosed_su2Subgroup
  obtain ⟨J₁, h₁⟩ := exists_side α₁ α₂ C (2 * C + 38) (C + 18) hr
  obtain ⟨J₂, h₂⟩ := lawInPowers_one a₁ a₂ (2 * C + 38) (C + 18) (by omega)
  refine ⟨max J₁ J₂, ?_⟩
  intro J N L _ _ A B κ V₀₀ V₁₀ V₀₁ V₁₁ n₀ hJ hL hN hκ hκ' hA h10 h11 h01 h11' hsm hAB
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h₁ J ((le_max_left _ _).trans hJ)
  have hL0 : ((2 ^ J : ℕ) : ℝ) = (L 0 : ℝ) := by rw [hL 0]
  have hL0' : 0 < L 0 := Nat.pos_of_ne_zero (NeZero.ne (L 0))
  have l1 : (1 : ℝ) ≤ L 0 := Nat.one_le_cast.mpr hL0'
  have l0 : (0 : ℝ) < L 0 := by linarith only [l1]
  have κ0 : 0 < κ := (pow_pos l0 _).trans_le hκ
  rw [hL0] at k1 k5 k6
  have hexp : κ ≤ Real.exp (L 0) := hκ'.trans k5
  have v0 : 0 < (L 0 : ℝ)⁻¹ := inv_pos.mpr l0
  have ρ0 : 0 < 3 * (L 0 : ℝ)⁻¹ ^ 33 := mul_pos three_pos (pow_pos v0 _)
  have ρ1 : 3 * (L 0 : ℝ)⁻¹ ^ 33 ≤ 1 := by
    have h1 : (L 0 : ℝ)⁻¹ ^ 33 ≤ (L 0 : ℝ)⁻¹ :=
      pow_le_of_le_one v0.le (inv_le_one_of_one_le₀ l1) (by norm_num)
    have h2 : 24 * (L 0 : ℝ)⁻¹ ≤ L 0 * (L 0 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith only [k1, a₁, a₂]) v0.le
    rw [mul_inv_cancel₀ l0.ne'] at h2
    linarith only [h1, h2]
  -- the radius of a step in blocks
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, ∀ i, w i = L i ^ (2 * C + 38) := ⟨_, fun _ ↦ rfl⟩
  have hpow : L 0 ^ 2 ≤ w 0 := by
    rw [hw 0, hL 0]
    exact Nat.pow_le_pow_right (Nat.two_pow_pos J) (by omega)
  have hslow : SlowSides (2 * C + 38) L w :=
    { large := fun i ↦ k2.trans_eq (hL i).symm
      mono := fun i ↦ le_of_eq ((hL i).trans (hL (i + 1)).symm)
      three_le := fun i ↦ by
        rw [hw i, hL i]
        exact (by omega : 3 ≤ 2 ^ J).trans (Nat.le_self_pow (by omega) (2 ^ J))
      le_power := fun i ↦ (hw i).le
      double := fun i ↦ by
        rw [hw i, hw (i + 1), hL i, hL (i + 1)]
        exact Nat.le_mul_of_pos_left _ Nat.two_pos }
  have hw0 : ((w 0 : ℕ) : ℝ) = (L 0 : ℝ) ^ (2 * C + 38) := by rw [hw 0, Nat.cast_pow]
  have hwide : 2 * 2 ^ J + 8 ≤ w 0 := by
    refine le_trans ?_ hpow
    rw [hL 0, pow_two]
    calc 2 * 2 ^ J + 8 ≤ 3 * 2 ^ J := by omega
      _ ≤ 2 ^ J * 2 ^ J := Nat.mul_le_mul_right _ (by omega)
  have hC : κ * (L 0 : ℝ) ^ 14 ≤ (L 0 : ℝ) ^ (C + 18) := by
    calc κ * (L 0 : ℝ) ^ 14 ≤ (L 0 : ℝ) ^ C * (L 0 : ℝ) ^ 18 :=
          mul_le_mul hκ' (pow_le_pow_right₀ l1 (by norm_num)) (pow_nonneg l0.le _)
            (pow_nonneg l0.le _)
      _ = (L 0 : ℝ) ^ (C + 18) := (pow_add _ _ _).symm
  obtain ⟨c₀, hc₀⟩ := exists_tracePull_eq κ
  have hNf : ∀ μ, side N L 1 μ = L 0 * side N L 0 μ := side_succ N L 0
  have key := su2_effWeight_exchange_of_gap_and_fall (N := N) (T := 1) (P := C + 18)
    (ρ := fun _ ↦ 3 * (L 0 : ℝ)⁻¹ ^ 33) (A := A) (B := B) hslow
    (fun i ↦ k3.trans_eq (hL i).symm) (fun i ↦ by
      rw [hw i]
      exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne (L i))) (by omega)) κ
    (m := fun _ ↦ α₂ * κ / (2 * (L 0 : ℝ) ^ 2)) (a := fun _ ↦ α₁ * κ / 4)
    (fun _ ↦ div_pos (mul_pos a₂ κ0) (mul_pos two_pos (pow_pos l0 2)))
    (fun _ ↦ (div_pos (mul_pos a₁ κ0) four_pos).le) (div_pos (mul_pos a₁ κ0) four_pos)
    (fun _ ↦ ρ0) (fun _ ↦ k6) (fun _ _ ↦ Pi.single (fun _ ↦ 1) κ) Nat.one_pos
    (fun i ↦ (room_le a₁ a₂ κ0 k1 i).trans (hκ'.trans (by
      have h1 : ((L i : ℕ) : ℝ) = L 0 := by rw [hL i, hL 0]
      rw [h1]
      refine pow_le_pow_right₀ l1 ?_
      unfold strides
      rw [hL i]
      omega)))
    (K := fun _ ↦ κ) (fun _ ↦ κ0) (fun i ↦ by
      have h1 : ((L i : ℕ) : ℝ) = L 0 := by rw [hL i, hL 0]
      rw [h1]
      refine le_trans ?_ hexp
      calc κ * (3 * (L 0 : ℝ)⁻¹ ^ 33) ^ 2 ≤ κ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ ρ0.le ρ1) κ0.le
        _ = κ := mul_one κ)
    hA h10 h11 h01 h11' (fun W W' hWV hWW ↦ by
      obtain ⟨p₀, hp₀⟩ := exists_leastOff (Nf := side N L 1) α₁ α₂ hL0' hNf A B W
      have hlaw := fun (Y : Link4D (side N L 0) → SU2Group)
          (hY : SmallOff A B Y ((L 0 : ℝ)⁻¹ ^ 44)) (hY' : LeastOff α₁ α₂ (L 0) A B Y p₀) ↦
        h₂ J N L w A B κ c₀ (fun _ ↦ α₂ * κ / (2 * (L 0 : ℝ) ^ 2)) (fun _ ↦ α₁ * κ / 4)
          (fun _ _ ↦ tracePull (Pi.single (fun _ ↦ 1) κ)) (fun _ ↦ 3 * (L 0 : ℝ)⁻¹ ^ 33) Y p₀
          (fun _ ↦ smallSide_su2 ρ0 k6) (fun _ _ ↦ (tracePull_weight _).1)
          ((le_max_right _ _).trans hJ) hL hslow hwide hN rfl rfl (fun _ t ↦ hc₀ t)
          (fun _ _ ↦ (tracePull_weight _).2) hκ hC hexp rfl hY hY'
      exact ⟨Set.univ, _, _, _, hlaw W (smallOff_congr hsm hWV) (hp₀ W fun _ _ ↦ rfl),
        hlaw W' (smallOff_congr hsm fun ℓ h1 h2 ↦ (hWW ℓ h2).trans (hWV ℓ h1 h2)) (hp₀ W' hWW)⟩)
    (n₀ := n₀) (fun b hb a' ha' ↦ by
      rw [hw0]
      exact hAB b hb a' ha')
  refine key.trans (le_of_eq ?_)
  rw [show 4 * (2 * C + 38) + 9 = 8 * C + 161 by ring]

end Step

end

end Aperanton.TheWeightOfOneBlockStepOverWilsonsWeightSplitsAcrossACleanLayer4D
