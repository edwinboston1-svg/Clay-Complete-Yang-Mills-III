/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdCumulantThroughALadderOfRungs4D
import Aperanton.PinnedBlockIsTheCouplingDerivativeOfTheLogBaseWeight4D
import Aperanton.SignedCurvatureAtVanishingWilsonDefectAndSlope4D

/-!
# The curvature of the swap defect through the pinned block, with no power of the side

Namespace `Aperanton.CurvatureOfTheSwapDefectThroughThePinnedBlock4D`.

## What it binds

The curvature `defectCurvature` of the swap defect, twice the variance of the action of the half
box less the variance of the action of the full box; the ladder of `r` block steps over a base box
of the side `M_b` with its pinned block `pinnedBlock` (root 970), the mean `ladderMean` under the
weight of the coarsest field and the covariance `condCov` at a fixed coarsest field (roots 1258 and
2498); the crossings of the Wilson boxes of SU(2) and the bound at vanishing defect and slope
(root 2719).

## What it proves

1. THE COVARIANCE THROUGH THE COARSEST FIELD (`cov_through_ladder`). The covariance of two
   functions of the finest field under Wilson's measure is the mean, under the weight of the
   coarsest field, of their covariance at that field, plus the covariance of their pinned blocks.
2. THE VARIANCE OF THE ACTION FROM THE CELLS (`actionVariance_sub_mem_of_cells`). Cells that sum to
   the action, with pinned blocks within `K₁ / 2` of centres and covariances with the action at a
   fixed coarsest field within `K₂ / 2` of centres `h c`: the variance of the action less the sum
   of the centres `h c` lies between `- card · K₂ / 2` and `card · K₂ / 2 + (card · K₁ / 2)²`.
3. THE CURVATURE WITH NO POWER OF THE SIDE (`PinnedCells`, `defectCurvature_mem_of_cells`). On the
   side `2 ^ r · M_b`, with one cell at each site of the base boxes of the side `M_b` and the
   centres of the covariances of the two boxes cancelling up to `ρ`:
   `- (16 M_b⁴ K₂ + ρ + 64 M_b⁸ K₁²) ≤ 2 Var_half - Var_full ≤ 16 M_b⁴ K₂ + ρ + 32 M_b⁸ K₁²`.
   The number `r` of block steps does not enter the bound. So for every `a` in `(0, 1]`
   `a (log a)² (2 Var_half - Var_full)` is at most the same number
   (`weighted_defectCurvature_le_of_cells`).
4. THE SECOND ORDER OF A CELL IS A DERIVATIVE (`hasDerivAt_pinnedBlock`). At fixed sharpnesses of
   the ladder the covariance of a cell with the action at a fixed coarsest field is the derivative
   in the coupling of the pinned block of the cell: `K₂` is the oscillation in the coarsest field
   of the derivative in the coupling of the function whose oscillation is `K₁`.
5. COLD COUPLINGS OF SU(2) FROM THE CELLS AT THE POINTS OF SMALL RESPONSE
   (`coldCoupling_of_cells_at_small_response`). If a box of the side `N` is cold at `187 / 1000`
   and, for infinitely many doublings of `N`, the cells are held with the number of 3 at most `C`
   at the couplings below `β` where the defect lies in `(0, ε)` and the slope in `[ε / 4, ε / 2]`,
   then a box is cold at `β`; `C` and `ε` may depend on `β`.

## From which hypotheses

1 and 4 from the continuity of the functions. 2 and 3 from the bounds of the cells, which are the
fields of `PinnedCells`. 5 from these bounds at the couplings named, and one cold box at
`187 / 1000` (such a side `N` stands in the library,
`ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D`).

## The constants at the values the hypotheses force

`16 M_b⁴ = 65536` at `M_b = 8`; `K₁` is a derivative in the coupling of the logarithm of a weight
of the coarsest field per cell, and `K₂` its second derivative. In the first order the same cells
give `|slope| ≤ 16 M_b⁴ K₁ + ρ₁` (root 970).

## The controls

`condCov_zero_sharpness`: at the sharpness zero the covariance at a fixed coarsest field is the
covariance under Wilson's measure at every coarsest field, so `K₁ = K₂ = 0` and the whole
curvature is the mismatch `ρ` of the centres: 3 is an equality there. The forged claim leaves `ρ`
out.

## The field it works towards

The uniform bound of `A (log A)² (2 Var_half - Var_full)` in the region of small response, for the
cold schedule, the first premise of the theorem for SU(2).

## The names it supplies

`ladderMean_const`; `ladderMean_const_mul`; `abs_ladderMean_sub_le`; `ladderCov_self_eq`;
`ladderCov_self_mem`; `continuous_condCov`; `cov_through_ladder`; `condCov_sum`;
`actionVariance_sub_mem_of_cells`; `actionVariance_congr_box`; `PinnedCells`;
`PinnedCells.nonneg`; `defectCurvature_mem_of_cells`; `mul_log_sq_le_one`;
`weighted_defectCurvature_le_of_cells`; `hasDerivAt_integral_mul_exp`; `hasDerivAt_pinnedBlock`;
`condCov_zero_sharpness`; `coldCoupling_of_cells_at_small_response`.
-/

set_option autoImplicit false

namespace Aperanton.CurvatureOfTheSwapDefectThroughThePinnedBlock4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.FourPointCumulantThroughALadderOfRungs4D
open Aperanton.ThirdCumulantThroughALadderOfRungs4D
open Aperanton.PinnedBlockIsTheCouplingDerivativeOfTheLogBaseWeight4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D (start_pos)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (signed_variance)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.WilsonSmallSlope (unbounded_at_zero_slope)

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The mean under the weight of the coarsest field -/

/-- The mean under the weight of the coarsest field of a constant is the constant. -/
theorem ladderMean_const {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (c : ℝ) :
    ladderMean G s aSeq β Nc r (fun _ ↦ c) = c := by
  obtain ⟨m, M, hW⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β Nc r)
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β Nc r V)
  obtain ⟨K, hK⟩ := exists_obs_of_continuous (S := Link4D Nc) (G := G)
    (continuous_const : Continuous fun _ : Link4D Nc → G ↦ c)
  exact le_antisymm
    (Aperanton.Measure.gibbs_le_of_le (μ := probHaar G) hW hK c fun _ ↦ le_rfl)
    (Aperanton.Measure.le_gibbs_of_le (μ := probHaar G) hW hK c fun _ ↦ le_rfl)

/-- The mean under the weight of the coarsest field of a multiple is the multiple. -/
theorem ladderMean_const_mul (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (c : ℝ) (f : (Link4D Nc → G) → ℝ) :
    ladderMean G s aSeq β Nc r (fun V ↦ c * f V) = c * ladderMean G s aSeq β Nc r f := by
  unfold ladderMean Aperanton.Measure.gibbs
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun V ↦ by ring)

/-- A function that stays within `δ` of a number at every coarsest field has its mean under the
    weight of the coarsest field within `δ` of that number. -/
theorem abs_ladderMean_sub_le {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {f : (Link4D Nc → G) → ℝ}
    (hf : Continuous f) {c δ : ℝ} (h : ∀ V, |f V - c| ≤ δ) :
    |ladderMean G s aSeq β Nc r f - c| ≤ δ := by
  obtain ⟨m, M, hW⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β Nc r)
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β Nc r V)
  obtain ⟨K, hK⟩ := exists_obs_of_continuous hf
  have h1 := Aperanton.Measure.gibbs_le_of_le (μ := probHaar G) hW hK (c + δ)
    fun V ↦ by linarith [(abs_le.mp (h V)).2]
  have h2 := Aperanton.Measure.le_gibbs_of_le (μ := probHaar G) hW hK (c - δ)
    fun V ↦ by linarith [(abs_le.mp (h V)).1]
  unfold ladderMean
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The variance under the weight of the coarsest field, read from any centre. -/
theorem ladderCov_self_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {f : (Link4D Nc → G) → ℝ}
    (hf : Continuous f) (c : ℝ) :
    ladderCov G s aSeq β Nc r f f =
      ladderMean G s aSeq β Nc r (fun V ↦ (f V - c) ^ 2) -
        (ladderMean G s aSeq β Nc r f - c) ^ 2 := by
  have h2 : Continuous fun V : Link4D Nc → G ↦ f V * f V := hf.mul hf
  have h1 : Continuous fun V : Link4D Nc → G ↦ 2 * c * f V := continuous_const.mul hf
  have e : (fun V : Link4D Nc → G ↦ (f V - c) ^ 2) =
      fun V ↦ f V * f V - (2 * c * f V - c ^ 2) := funext fun V ↦ by ring
  have h5 : Continuous fun V : Link4D Nc → G ↦ 2 * c * f V - c ^ 2 := h1.sub continuous_const
  have h3 := ladderMean_sub hs aSeq β Nc r h2 h5
  have h4 := ladderMean_sub hs aSeq β Nc r h1 (continuous_const (y := c ^ 2))
  rw [ladderMean_const hs aSeq β Nc r (c ^ 2),
    ladderMean_const_mul s aSeq β Nc r (2 * c) f] at h4
  rw [e, h3, h4]
  unfold ladderCov
  ring

/-- The variance under the weight of the coarsest field of a function that stays within `δ` of
    a number lies between zero and `δ ^ 2`. -/
theorem ladderCov_self_mem {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {f : (Link4D Nc → G) → ℝ}
    (hf : Continuous f) {c δ : ℝ} (h : ∀ V, |f V - c| ≤ δ) :
    0 ≤ ladderCov G s aSeq β Nc r f f ∧ ladderCov G s aSeq β Nc r f f ≤ δ ^ 2 := by
  obtain ⟨m, M, hW⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β Nc r)
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β Nc r V)
  have hsq : ∀ c' : ℝ, Continuous fun V : Link4D Nc → G ↦ (f V - c') ^ 2 :=
    fun c' ↦ (hf.sub continuous_const).pow 2
  constructor
  · obtain ⟨K, hK⟩ := exists_obs_of_continuous (hsq (ladderMean G s aSeq β Nc r f))
    have h0 := Aperanton.Measure.le_gibbs_of_le (μ := probHaar G) hW hK 0
      fun V ↦ sq_nonneg _
    rw [ladderCov_self_eq hs aSeq β Nc r hf (ladderMean G s aSeq β Nc r f), sub_self]
    have h1 : 0 ≤ ladderMean G s aSeq β Nc r
        (fun V ↦ (f V - ladderMean G s aSeq β Nc r f) ^ 2) := h0
    linarith
  · obtain ⟨K, hK⟩ := exists_obs_of_continuous (hsq c)
    have h0 := Aperanton.Measure.gibbs_le_of_le (μ := probHaar G) hW hK (δ ^ 2)
      fun V ↦ by
        have h1 := h V
        exact sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    rw [ladderCov_self_eq hs aSeq β Nc r hf c]
    have h1 : ladderMean G s aSeq β Nc r (fun V ↦ (f V - c) ^ 2) ≤ δ ^ 2 := h0
    linarith [sq_nonneg (ladderMean G s aSeq β Nc r f - c)]

/-! ## Section 2. The covariance through the coarsest field -/

/-- The covariance at a fixed coarsest field is continuous in that field. -/
theorem continuous_condCov {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {A B : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (condCov s aSeq β Nc r A B) := by
  change Continuous (fun V ↦ pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U) V -
    pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V)
  exact (continuous_pinnedBlock G hs aSeq β Nc r (hA.mul hB)).sub
    ((continuous_pinnedBlock G hs aSeq β Nc r hA).mul
      (continuous_pinnedBlock G hs aSeq β Nc r hB))

/-- **THE COVARIANCE THROUGH THE COARSEST FIELD.** For two continuous functions of the finest
    field, their covariance under Wilson's measure is the mean, under the weight of the
    coarsest field, of their covariance at that field, plus the covariance of their pinned
    blocks. -/
theorem cov_through_ladder {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {A B : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hA : Continuous A) (hB : Continuous B) :
    ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ A U * B U) -
        ymExpect4D G s β (scaleBox4D r Nc) A * ymExpect4D G s β (scaleBox4D r Nc) B =
      ladderMean G s aSeq β Nc r (condCov s aSeq β Nc r A B) +
        ladderCov G s aSeq β Nc r (pinnedBlock s aSeq β Nc r A)
          (pinnedBlock s aSeq β Nc r B) := by
  have cAB : Continuous fun U ↦ A U * B U := hA.mul hB
  have mA := continuous_pinnedBlock G hs aSeq β Nc r hA
  have mB := continuous_pinnedBlock G hs aSeq β Nc r hB
  have mAB : Continuous fun V ↦
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V := mA.mul mB
  have h1 := ladderMean_sub hs aSeq β Nc r (continuous_pinnedBlock G hs aSeq β Nc r cAB) mAB
  have h2 : ladderMean G s aSeq β Nc r (condCov s aSeq β Nc r A B) =
      ladderMean G s aSeq β Nc r (pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U)) -
        ladderMean G s aSeq β Nc r (fun V ↦
          pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V) := h1
  rw [ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r cAB,
    ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hA,
    ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r hB, h2]
  unfold ladderCov
  ring

/-- The covariance at a fixed coarsest field of a finite sum of cells is the sum of theirs. -/
theorem condCov_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {ι : Type*} [Fintype ι]
    {φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : ∀ c, Continuous (φ c))
    {B : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hB : Continuous B) (V : Link4D Nc → G) :
    condCov s aSeq β Nc r (fun U ↦ ∑ c, φ c U) B V =
      ∑ c, condCov s aSeq β Nc r (φ c) B V := by
  unfold condCov
  have e : (fun U ↦ (∑ c, φ c U) * B U) = fun U ↦ ∑ c, φ c U * B U :=
    funext fun U ↦ Finset.sum_mul _ _ _
  rw [e, pinnedBlock_finset_sum hs aSeq β Nc r Finset.univ (fun c U ↦ φ c U * B U)
      (fun c _ ↦ (hφ c).mul hB) V,
    pinnedBlock_finset_sum hs aSeq β Nc r Finset.univ φ (fun c _ ↦ hφ c) V,
    Finset.sum_sub_distrib, Finset.sum_mul]

/-! ## Section 3. The variance of the action from the cells at a fixed coarsest field -/

/-- **THE VARIANCE OF THE ACTION FROM THE CELLS.** Cells `φ c` that sum to the action, whose
    pinned blocks stay within `K₁ / 2` of centres and whose covariances with the action at a
    fixed coarsest field stay within `K₂ / 2` of centres `h c`: the variance of the action
    less the sum of the centres `h c` lies between `- card · K₂ / 2` and
    `card · K₂ / 2 + (card · K₁ / 2) ^ 2`. -/
theorem actionVariance_sub_mem_of_cells {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {ι : Type*} [Fintype ι]
    {φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : ∀ c, Continuous (φ c))
    (hsum : ∀ U, ∑ c, φ c U = plaqSum s U) {g h : ι → ℝ} {K₁ K₂ : ℝ}
    (h1 : ∀ c V, |pinnedBlock s aSeq β Nc r (φ c) V - g c| ≤ K₁ / 2)
    (h2 : ∀ c V, |condCov s aSeq β Nc r (φ c) (plaqSum s) V - h c| ≤ K₂ / 2) :
    -((Fintype.card ι : ℝ) * (K₂ / 2)) ≤
        actionVariance (G := G) s β (scaleBox4D r Nc) - ∑ c, h c ∧
      actionVariance (G := G) s β (scaleBox4D r Nc) - ∑ c, h c ≤
        (Fintype.card ι : ℝ) * (K₂ / 2) + ((Fintype.card ι : ℝ) * (K₁ / 2)) ^ 2 := by
  have hS : Continuous (plaqSum s : (Link4D (scaleBox4D r Nc) → G) → ℝ) :=
    continuous_plaqSum (N := scaleBox4D r Nc) hs
  have hfun : (plaqSum s : (Link4D (scaleBox4D r Nc) → G) → ℝ) = fun U ↦ ∑ c, φ c U :=
    funext fun U ↦ (hsum U).symm
  have hcard : ∀ (x : ι → ℝ) (y : ι → ℝ) (δ : ℝ), (∀ c, |x c - y c| ≤ δ) →
      |∑ c, x c - ∑ c, y c| ≤ (Fintype.card ι : ℝ) * δ := by
    intro x y δ hxy
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ ↦ hxy c).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hP : ∀ V, |pinnedBlock s aSeq β Nc r (plaqSum s) V - ∑ c, g c| ≤
      (Fintype.card ι : ℝ) * (K₁ / 2) := by
    intro V
    rw [hfun, pinnedBlock_finset_sum hs aSeq β Nc r Finset.univ φ (fun c _ ↦ hφ c) V]
    exact hcard _ _ _ fun c ↦ h1 c V
  have hC : ∀ V, |condCov s aSeq β Nc r (plaqSum s) (plaqSum s) V - ∑ c, h c| ≤
      (Fintype.card ι : ℝ) * (K₂ / 2) := by
    intro V
    have e : condCov s aSeq β Nc r (plaqSum s) (plaqSum s) V =
        ∑ c, condCov s aSeq β Nc r (φ c) (plaqSum s) V := by
      rw [← condCov_sum hs aSeq β Nc r hφ hS V, ← hfun]
    rw [e]
    exact hcard _ _ _ fun c ↦ h2 c V
  have hv : actionVariance (G := G) s β (scaleBox4D r Nc) =
      ladderMean G s aSeq β Nc r (condCov s aSeq β Nc r (plaqSum s) (plaqSum s)) +
        ladderCov G s aSeq β Nc r (pinnedBlock s aSeq β Nc r (plaqSum s))
          (pinnedBlock s aSeq β Nc r (plaqSum s)) := by
    rw [← cov_through_ladder hs aSeq β Nc r hS hS]
    unfold actionVariance
    rw [pow_two]
    congr 2
    exact funext fun U ↦ pow_two _
  have a := abs_le.mp (abs_ladderMean_sub_le hs aSeq β Nc r
    (continuous_condCov hs aSeq β Nc r hS hS) hC)
  have b := ladderCov_self_mem hs aSeq β Nc r (continuous_pinnedBlock G hs aSeq β Nc r hS) hP
  rw [hv]
  constructor
  · linarith [a.1, b.1]
  · linarith [a.2, b.2]

/-! ## Section 4. The curvature of the swap defect -/

omit [T2Space G] [SecondCountableTopology G] in
/-- The variance of the action on two boxes that are equal. -/
theorem actionVariance_congr_box {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)]
    [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) (s : G → ℝ) (β : ℝ) :
    actionVariance (G := G) s β N₂ = actionVariance (G := G) s β N₁ := by
  subst h
  rfl

/-- **THE CELLS OF THE TWO BOXES AT THE FIRST AND SECOND ORDER.** On the side `2 ^ r * M_b`,
    with the half box and the full box each reached by `r` block steps from the base boxes of
    the side `M_b`: cells that sum to the action, one at each site of the base box; their
    pinned blocks within `K₁ / 2` of centres and their covariances with the action at a fixed
    coarsest field within `K₂ / 2` of centres; and the centres of the covariances of the two
    boxes cancel up to `ρ`. -/
structure PinnedCells (s : G → ℝ) (β : ℝ) (M_b : ℕ) [NeZero M_b] (r : ℕ) (K₁ K₂ ρ : ℝ) where
  /-- The sharpnesses of the ladder of the half box. -/
  aHalf : ℕ → ℝ
  /-- The sharpnesses of the ladder of the full box. -/
  aFull : ℕ → ℝ
  /-- The cells of the half box. -/
  cellHalf : Site4D (boxHalf4D M_b) → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ
  /-- The cells of the full box. -/
  cellFull : Site4D (boxFull4D M_b) → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ
  contHalf : ∀ c, Continuous (cellHalf c)
  contFull : ∀ c, Continuous (cellFull c)
  sumHalf : ∀ U, ∑ c, cellHalf c U = plaqSum s U
  sumFull : ∀ U, ∑ c, cellFull c U = plaqSum s U
  /-- The centres of the pinned blocks of the half box. -/
  meanHalf : Site4D (boxHalf4D M_b) → ℝ
  /-- The centres of the pinned blocks of the full box. -/
  meanFull : Site4D (boxFull4D M_b) → ℝ
  /-- The centres of the covariances of the half box. -/
  covHalf : Site4D (boxHalf4D M_b) → ℝ
  /-- The centres of the covariances of the full box. -/
  covFull : Site4D (boxFull4D M_b) → ℝ
  firstHalf : ∀ c V, |pinnedBlock s aHalf β (boxHalf4D M_b) r (cellHalf c) V - meanHalf c| ≤
    K₁ / 2
  firstFull : ∀ c V, |pinnedBlock s aFull β (boxFull4D M_b) r (cellFull c) V - meanFull c| ≤
    K₁ / 2
  secondHalf : ∀ c V,
    |condCov s aHalf β (boxHalf4D M_b) r (cellHalf c) (plaqSum s) V - covHalf c| ≤ K₂ / 2
  secondFull : ∀ c V,
    |condCov s aFull β (boxFull4D M_b) r (cellFull c) (plaqSum s) V - covFull c| ≤ K₂ / 2
  cancel : |2 * ∑ c, covHalf c - ∑ c, covFull c| ≤ ρ

/-- The two bounds of the cells are nonnegative numbers. -/
theorem PinnedCells.nonneg {s : G → ℝ} {β : ℝ} {M_b : ℕ} [NeZero M_b] {r : ℕ} {K₁ K₂ ρ : ℝ}
    (P : PinnedCells s β M_b r K₁ K₂ ρ) : 0 ≤ K₂ ∧ 0 ≤ ρ := by
  have h := (abs_nonneg _).trans (P.secondHalf 0 (fun _ ↦ 1))
  exact ⟨by linarith, (abs_nonneg _).trans P.cancel⟩

/-- **THE CURVATURE OF THE SWAP DEFECT FROM THE CELLS OF A BASE BOX OF FIXED SIDE.** The
    variances of the two boxes are read cell by cell at a fixed coarsest field; the centres of
    the cells of the half box, twice, and of the full box cancel, and what is left is free of
    the number `r` of block steps: on the side `2 ^ r * M_b`
    `- (16 M_b⁴ K₂ + ρ + 64 M_b⁸ K₁²) ≤ 2 Var_half - Var_full ≤ 16 M_b⁴ K₂ + ρ + 32 M_b⁸ K₁²`. -/
theorem defectCurvature_mem_of_cells {s : G → ℝ} (hs : Continuous s) {β : ℝ} {M_b : ℕ}
    [NeZero M_b] {r : ℕ} {K₁ K₂ ρ : ℝ} (P : PinnedCells s β M_b r K₁ K₂ ρ) :
    -(16 * (M_b : ℝ) ^ 4 * K₂ + ρ + 64 * (M_b : ℝ) ^ 8 * K₁ ^ 2) ≤
        defectCurvature (G := G) s β (2 ^ r * M_b) ∧
      defectCurvature (G := G) s β (2 ^ r * M_b) ≤
        16 * (M_b : ℝ) ^ 4 * K₂ + ρ + 32 * (M_b : ℝ) ^ 8 * K₁ ^ 2 := by
  have hL : 0 < 2 ^ r * M_b := Nat.mul_pos (pow_pos two_pos r) (NeZero.pos M_b)
  have : NeZero (2 ^ r * M_b) := ⟨hL.ne'⟩
  have hH : actionVarianceHalf (G := G) s β (2 ^ r * M_b) =
      actionVariance (G := G) s β (scaleBox4D r (boxHalf4D M_b)) := by
    rw [actionVarianceHalf_of_pos s β hL]
    exact actionVariance_congr_box (scaleBox4D_boxHalf4D r M_b) s β
  have hF : actionVarianceFull (G := G) s β (2 ^ r * M_b) =
      actionVariance (G := G) s β (scaleBox4D r (boxFull4D M_b)) := by
    rw [actionVarianceFull_of_pos s β hL]
    exact actionVariance_congr_box (scaleBox4D_boxFull4D r M_b) s β
  have ch : (Fintype.card (Site4D (boxHalf4D M_b)) : ℝ) = 8 * (M_b : ℝ) ^ 4 := by
    rw [card_site4D, Nat.cast_prod, boxHalf4D_prod]
  have cf : (Fintype.card (Site4D (boxFull4D M_b)) : ℝ) = 16 * (M_b : ℝ) ^ 4 := by
    rw [card_site4D, Nat.cast_prod, boxFull4D_prod]
  have a := actionVariance_sub_mem_of_cells hs P.aHalf β (boxHalf4D M_b) r P.contHalf
    P.sumHalf P.firstHalf P.secondHalf
  have b := actionVariance_sub_mem_of_cells hs P.aFull β (boxFull4D M_b) r P.contFull
    P.sumFull P.firstFull P.secondFull
  have c := abs_le.mp P.cancel
  rw [ch] at a
  rw [cf] at b
  unfold defectCurvature
  rw [hH, hF]
  have e1 : (8 * (M_b : ℝ) ^ 4 * (K₁ / 2)) ^ 2 = 16 * (M_b : ℝ) ^ 8 * K₁ ^ 2 := by ring
  have e2 : (16 * (M_b : ℝ) ^ 4 * (K₁ / 2)) ^ 2 = 64 * (M_b : ℝ) ^ 8 * K₁ ^ 2 := by ring
  rw [e1] at a
  rw [e2] at b
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- The weight `a (log a) ^ 2` of a defect `a` in `(0, 1]` is at most one. -/
theorem mul_log_sq_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : a * Real.log a ^ 2 ≤ 1 := by
  have hu : 0 ≤ -Real.log a := by linarith [Real.log_nonpos ha.le ha1]
  have h1 : -Real.log a ≤ Real.exp (-Real.log a / 2) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ -Real.log a / 2 by linarith)
    nlinarith [sq_nonneg (-Real.log a / 2 - 1)]
  have h2 : Real.log a ^ 2 ≤ Real.exp (-Real.log a) := by
    have h := pow_le_pow_left₀ hu h1 2
    rw [← Real.exp_nat_mul] at h
    calc Real.log a ^ 2 = (-Real.log a) ^ 2 := by ring
      _ ≤ Real.exp ((2 : ℕ) * (-Real.log a / 2)) := h
      _ = Real.exp (-Real.log a) := by congr 1; push_cast; ring
  rw [Real.exp_neg, Real.exp_log ha] at h2
  calc a * Real.log a ^ 2 ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left h2 ha.le
    _ = 1 := mul_inv_cancel₀ ha.ne'

/-- **THE WEIGHTED CURVATURE WITH NO POWER OF THE SIDE.** From the cells of a base box of the
    side `M_b`, for every defect `a` in `(0, 1]`:
    `a (log a)² (2 Var_half - Var_full) ≤ 16 M_b⁴ K₂ + ρ + 32 M_b⁸ K₁²` on the side
    `2 ^ r * M_b`, whatever the number `r` of block steps is. -/
theorem weighted_defectCurvature_le_of_cells {s : G → ℝ} (hs : Continuous s) {β : ℝ}
    {M_b : ℕ} [NeZero M_b] {r : ℕ} {K₁ K₂ ρ : ℝ} (P : PinnedCells s β M_b r K₁ K₂ ρ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    a * Real.log a ^ 2 * defectCurvature (G := G) s β (2 ^ r * M_b) ≤
      16 * (M_b : ℝ) ^ 4 * K₂ + ρ + 32 * (M_b : ℝ) ^ 8 * K₁ ^ 2 := by
  have h0 : 0 ≤ 16 * (M_b : ℝ) ^ 4 * K₂ + ρ + 32 * (M_b : ℝ) ^ 8 * K₁ ^ 2 := by
    have h := P.nonneg
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * (M_b : ℝ) ^ 4) h.1
    have := h.2
    positivity
  have h1 : 0 ≤ a * Real.log a ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  calc a * Real.log a ^ 2 * defectCurvature (G := G) s β (2 ^ r * M_b)
      ≤ a * Real.log a ^ 2 * (16 * (M_b : ℝ) ^ 4 * K₂ + ρ + 32 * (M_b : ℝ) ^ 8 * K₁ ^ 2) :=
        mul_le_mul_of_nonneg_left (defectCurvature_mem_of_cells hs P).2 h1
    _ ≤ 1 * (16 * (M_b : ℝ) ^ 4 * K₂ + ρ + 32 * (M_b : ℝ) ^ 8 * K₁ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_log_sq_le_one ha ha1) h0
    _ = _ := one_mul _

/-! ## Section 5. The covariance at a fixed coarsest field is a derivative in the coupling -/

/-- An integral of a continuous function times the exponential of a multiple of another one,
    on a compact space with a finite measure, has the expected derivative in the multiple. -/
theorem hasDerivAt_integral_mul_exp {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f ψ : Ω → ℝ} (hf : Continuous f) (hψ : Continuous ψ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ ω, f ω * Real.exp (τ * ψ ω) ∂μ)
      (∫ ω, f ω * (Real.exp (t * ψ ω) * ψ ω) ∂μ) t := by
  obtain ⟨Cf, hCf⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Ω)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Cψ, hCψ⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Ω)).exists_bound_of_continuousOn hψ.continuousOn
  have hfb : ∀ ω, |f ω| ≤ Cf := fun ω ↦ by simpa using hCf ω (Set.mem_univ ω)
  have hψb : ∀ ω, |ψ ω| ≤ Cψ := fun ω ↦ by simpa using hCψ ω (Set.mem_univ ω)
  have hC1 : 0 ≤ Cf := (abs_nonneg _).trans (hfb (Classical.arbitrary Ω))
  have hC2 : 0 ≤ Cψ := (abs_nonneg _).trans (hψb (Classical.arbitrary Ω))
  have hcF : ∀ b : ℝ, Continuous fun ω ↦ f ω * Real.exp (b * ψ ω) :=
    fun b ↦ hf.mul (Real.continuous_exp.comp (continuous_const.mul hψ))
  have hcF' : Continuous fun ω ↦ f ω * (Real.exp (t * ψ ω) * ψ ω) :=
    hf.mul ((Real.continuous_exp.comp (continuous_const.mul hψ)).mul hψ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (b : ℝ) (ω : Ω) ↦ f ω * Real.exp (b * ψ ω))
    (F' := fun (b : ℝ) (ω : Ω) ↦ f ω * (Real.exp (b * ψ ω) * ψ ω))
    (x₀ := t) (bound := fun _ ↦ Cf * (Real.exp ((|t| + 1) * Cψ) * Cψ))
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun b ↦ (hcF b).aestronglyMeasurable)
    ((hcF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcF'.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · refine Eventually.of_forall fun ω b hb ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hb1 : |b| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub b t]
    have he : Real.exp (b * ψ ω) ≤ Real.exp ((|t| + 1) * Cψ) := by
      apply Real.exp_le_exp.mpr
      calc b * ψ ω ≤ |b * ψ ω| := le_abs_self _
        _ = |b| * |ψ ω| := abs_mul _ _
        _ ≤ (|t| + 1) * Cψ := mul_le_mul hb1 (hψb ω) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hfb ω) (mul_le_mul he (hψb ω) (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hC1
  · refine Eventually.of_forall fun ω b _ ↦ ?_
    have h1 : HasDerivAt (fun b' : ℝ ↦ b' * ψ ω) (ψ ω) b := by
      simpa using (hasDerivAt_id b).mul_const (ψ ω)
    exact h1.exp.const_mul _

/-- **THE COVARIANCE AT A FIXED COARSEST FIELD IS THE DERIVATIVE OF THE PINNED BLOCK IN THE
    COUPLING**, at fixed sharpnesses of the ladder: so the second order of the cells is the
    derivative in the coupling of their first order. -/
theorem hasDerivAt_pinnedBlock {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G) :
    HasDerivAt (fun b : ℝ ↦ pinnedBlock s aSeq b Nc r φ V)
      (condCov s aSeq β Nc r φ (plaqSum s) V) β := by
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hne : Nonempty (TrajLink4D Nc r → G) := ⟨fun _ ↦ 1⟩
  have hB := continuous_iterTrajBoltzmann G hs aSeq β Nc r V
  have hS : Continuous fun ω : TrajLink4D Nc r → G ↦ plaqSum s (trajTopConfig V ω) :=
    (continuous_plaqSum (N := scaleBox4D r Nc) hs).comp (continuous_trajTopConfig G V)
  have hΦ : Continuous fun ω : TrajLink4D Nc r → G ↦ φ (trajTopConfig V ω) :=
    hφ.comp (continuous_trajTopConfig G V)
  have hZ : 0 < iterTrajPartition G s aSeq β Nc r V :=
    iterTrajExpect_pos_den G hs aSeq β Nc r V
  have hBΦ : Continuous fun ω : TrajLink4D Nc r → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω * φ (trajTopConfig V ω) := hB.mul hΦ
  have hN := hasDerivAt_integral_mul_exp (trajHaar4D G Nc r) hBΦ hS 0
  have hD := hasDerivAt_integral_mul_exp (trajHaar4D G Nc r) hB hS 0
  have hN' : HasDerivAt (fun b : ℝ ↦ ∫ ω : TrajLink4D Nc r → G,
        iterTrajBoltzmann G s aSeq b Nc r V ω * φ (trajTopConfig V ω) ∂(trajHaar4D G Nc r))
      (∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r V ω *
        (φ (trajTopConfig V ω) * plaqSum s (trajTopConfig V ω)) ∂(trajHaar4D G Nc r)) β := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ ∫ ω : TrajLink4D Nc r → G,
          iterTrajBoltzmann G s aSeq β Nc r V ω * φ (trajTopConfig V ω) *
            Real.exp (τ * plaqSum s (trajTopConfig V ω)) ∂(trajHaar4D G Nc r))
        (∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r V ω *
          (φ (trajTopConfig V ω) * plaqSum s (trajTopConfig V ω)) ∂(trajHaar4D G Nc r))
        (β - β) := by
      rw [sub_self]
      refine hN.congr_deriv (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
      change _ * (Real.exp (0 * _) * _) = _
      rw [zero_mul, Real.exp_zero, one_mul]
      exact mul_assoc _ _ _
    refine (h1.comp_sub_const β β).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have h2 := iterTrajBoltzmann_add_coupling s aSeq β (b - β) Nc r V ω
    rw [add_sub_cancel] at h2
    change iterTrajBoltzmann G s aSeq b Nc r V ω * φ (trajTopConfig V ω) = _
    rw [h2]
    ring
  have hD' : HasDerivAt (fun b : ℝ ↦ iterTrajPartition G s aSeq b Nc r V)
      (∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r V ω *
        plaqSum s (trajTopConfig V ω) ∂(trajHaar4D G Nc r)) β := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ ∫ ω : TrajLink4D Nc r → G,
          iterTrajBoltzmann G s aSeq β Nc r V ω *
            Real.exp (τ * plaqSum s (trajTopConfig V ω)) ∂(trajHaar4D G Nc r))
        (∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r V ω *
          plaqSum s (trajTopConfig V ω) ∂(trajHaar4D G Nc r)) (β - β) := by
      rw [sub_self]
      refine hD.congr_deriv (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
      change _ * (Real.exp (0 * _) * _) = _
      rw [zero_mul, Real.exp_zero, one_mul]
    refine (h1.comp_sub_const β β).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
    unfold iterTrajPartition
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have h2 := iterTrajBoltzmann_add_coupling s aSeq β (b - β) Nc r V ω
    rw [add_sub_cancel] at h2
    exact h2
  have h := hN'.fun_div hD' hZ.ne'
  refine h.congr_deriv ?_
  unfold condCov pinnedBlock iterTrajExpect
  field_simp

/-! ## Section 6. The control -/

/-- **THE CONTROL: THE CENTRES CARRY THE CURVATURE AT THE SHARPNESS ZERO.** With at least one
    rung and every sharpness zero the covariance of two functions at a fixed coarsest field is
    their covariance under Wilson's measure, at every coarsest field: its oscillation is zero,
    and the whole curvature sits in the mismatch `ρ` of the centres. -/
theorem condCov_zero_sharpness {s : G → ℝ} (hs : Continuous s) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {A B : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (V : Link4D Nc → G) :
    condCov s (fun _ ↦ 0) β Nc (r + 1) A B V =
      ymExpect4D G s β (scaleBox4D (r + 1) Nc) (fun U ↦ A U * B U) -
        ymExpect4D G s β (scaleBox4D (r + 1) Nc) A *
          ymExpect4D G s β (scaleBox4D (r + 1) Nc) B := by
  have cAB : Continuous fun U ↦ A U * B U := hA.mul hB
  unfold condCov
  rw [pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r cAB V,
    pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r hA V,
    pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r hB V]

/-! ## Section 7. Cold couplings from the cells at the points of small response -/

/-- **A COLD COUPLING FROM THE CELLS AT THE POINTS OF SMALL RESPONSE** (SU(2)). Let the box of
    the side `N` be cold at the coupling `187 / 1000`. If, for infinitely many doublings `k`,
    the cells of a base box of some side `M_b` are held at every coupling `t < β` at which the
    defect of the side `2 · 2 ^ k N` lies in `(0, ε)` and its slope in `[ε / 4, ε / 2]`, with
    `16 M_b⁴ K₂ + ρ + 32 M_b⁸ K₁²` at most one number `C`, then a box is cold at `β`. The
    number `C` may depend on `β`. -/
theorem coldCoupling_of_cells_at_small_response {N : ℕ} [NeZero N]
    (hN : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (187 / 1000) N ≤ 1 / 80)
    {β ε C : ℝ} (hβ : 187 / 1000 ≤ β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∃ᶠ k : ℕ in atTop, ∀ t : ℝ, 0 < t → t < β →
      0 < swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq t (2 * dyadicConfBase N k) →
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq t (2 * dyadicConfBase N k) < ε →
      ε / 4 ≤ defectSlope (G := SU2Group) su2GaugeCarrier.wilsonPlaq t
        (2 * dyadicConfBase N k) →
      defectSlope (G := SU2Group) su2GaugeCarrier.wilsonPlaq t (2 * dyadicConfBase N k) ≤
        ε / 2 →
      ∃ (M_b r : ℕ) (_ : NeZero M_b) (K₁ K₂ ρ : ℝ), 2 ^ r * M_b = 2 * dyadicConfBase N k ∧
        Nonempty (PinnedCells (G := SU2Group) su2GaugeCarrier.wilsonPlaq t M_b r K₁ K₂ ρ) ∧
        16 * (M_b : ℝ) ^ 4 * K₂ + ρ + 32 * (M_b : ℝ) ^ 8 * K₁ ^ 2 ≤ C) :
    ColdCoupling (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) β := by
  by_contra hf
  have hC : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨k, hk, t, ht, htβ, hA, hS, -, hQ, -⟩ :=
    (h.and_eventually (unbounded_at_zero_slope N hN hβ hf 0 hε hC)).exists
  have ht0 : 0 < t := (start_pos N 0).trans ht.1
  obtain ⟨M_b, r, hM, K₁, K₂, ρ, hside, ⟨P⟩, hP⟩ := hk t ht0 htβ hA.1 hA.2 hS.1 hS.2
  have h1 := weighted_defectCurvature_le_of_cells
    su2GaugeCarrier.continuous_wilsonPlaq P hA.1 (hA.2.le.trans hε1)
  rw [hside] at h1
  have h2 : max C 1 < swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq t
        (2 * dyadicConfBase N k) *
      Real.log (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq t
        (2 * dyadicConfBase N k)) ^ 2 *
      defectCurvature (G := SU2Group) su2GaugeCarrier.wilsonPlaq t (2 * dyadicConfBase N k) := by
    rw [signed_variance] at hQ
    exact hQ
  linarith [le_max_left C 1]

end

end Aperanton.CurvatureOfTheSwapDefectThroughThePinnedBlock4D
