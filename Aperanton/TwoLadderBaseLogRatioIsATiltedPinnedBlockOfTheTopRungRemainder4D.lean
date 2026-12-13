/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseTimeSeamDefectComparison4D
import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
import Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D

/-!
# The base log-ratio of the two ladders of the matching is a tilted pinned block of the
# top-rung remainder
(`Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D`, `TLR1` to `TLR9`)

The fourth clause of the matching form compares two ladders: `r + 1` rungs from Wilson's weight
at a coupling `βl` on the side `2 ^ (r + 1) L_c`, and `r` rungs from Wilson's weight at a
coupling `βs` on the side `2 ^ r L_c`. With one sequence of widths the two ladders share their
`r` lower rungs, and the longer one has one more rung at the top. After that rung the longer
ladder stands on the lattice of the shorter one with the weight `X`, the one-step weight of
Wilson's weight at `βl`. So the two ladders are ONE ladder with two finest weights, `X` and
Wilson's weight at `βs`, and `X` is Wilson's weight at `βs` times `exp φ`, `φ` the TOP-RUNG
REMAINDER `log X - log (Wilson's weight at βs)`. The library's dial (root 981) then writes the
comparison through the pinned blocks of the shorter ladder.

## What it binds

`stepStapledWeight`, `iterStapledWeight`, `iterStapledWeight_eq_traj_integral`,
`iterStapledBoltzmann4D`, `iterStapledBoltzmann4D_partition_eq`, `iterTrajBoltzmann`,
`iterTrajPartition_eq_iterStapledBoltzmann4D`; `dialledCoarseWeight`,
`hasDerivAt_log_dialledCoarseWeight` of root 981 and `tiltedPinnedBlock`;
`swapDefect4D_eq_seamDefect_add_marginalDefect`, `log_wilsonPartition4D_scaleBox_eq` of the
seam split; `unboundedCold_of_entry_box_and_matching`, `iterate_ge_of_step` of root 1146.

## What it proves

1. **`TLR1` (`topRungWeight`, `topRungRemainder`, `exp_topRungRemainder`).** The weight after
   the top rung, continuous and positive, and the top-rung remainder `φ`, continuous, with
   `exp φ = X / (Wilson's weight at βs)`.
2. **`TLR2` (`dialledCoarseWeight_one_topRungRemainder`, `dialledCoarseWeight_zero`).** The
   coarsest weight of the longer ladder is the weight of the shorter ladder dialled by `φ` at
   the dial `1`; at the dial `0` it is the weight of the shorter ladder.
3. **`TLR3` (`twoLadderLogRatio`, `exists_twoLadderLogRatio_eq_tiltedPinnedBlock`).** THE BASE
   LOG-RATIO IS A TILTED PINNED BLOCK: at every base field `V` there is a dial `t` in `(0, 1)`
   with `log W_long(V) - log W_short(V)` equal to the pinned block of `φ` at `V` under the
   shorter ladder tilted by `exp (t φ)`.
4. **`TLR4` (`abs_twoLadderLogRatio_sub_le_of_tiltedPinnedBlock`).** If the tilted pinned
   blocks of `φ` at `V` are within `δ` of `c` at every dial of `(0, 1)`, so is the log-ratio.
5. **`TLR5` (`abs_log_partition_ratio_sub_le`).** A base log-ratio within `δ` of `c` at every
   base field gives the logs of the two partition functions within `δ` of `c`.
6. **`TLR6` (`swapDefect4D_two_pow_eq_log_partitions`).** The swap defect on the side
   `2 ^ r L_c` through the partition functions of the two scaled base boxes.
7. **`TLR7` (`abs_swapDefect4D_oneStep_sub_le_of_logRatios`,
   `abs_swapDefect4D_oneStep_sub_anchor_le`).** THE ONE-STEP MATCHING IS AN ANCHOR UP TO THE
   OSCILLATIONS: for every pair of reference base fields,
   `|A(βl, 2^(r+1) L_c) - A(βs, 2^r L_c) - (2 ρ_h(V_h) - ρ_f(V_f))| ≤ 2 o_h + o_f`, `ρ` the
   base log-ratio and `o` a bound of its oscillation over the base fields.
8. **`TLR8` (`abs_swapDefect4D_oneStep_sub_le_of_tiltedPinnedBlocks`).** THE ONE-STEP MATCHING
   FROM THE TILTED PINNED BLOCKS: tilted pinned blocks of the top-rung remainders within `δ_h`
   of `c_h` on the half box and within `δ_f` of `c_f` on the full box, at every dial of
   `(0, 1)` and every base field, give
   `|A(βl, 2^(r+1) L_c) - A(βs, 2^r L_c) - (2 c_h - c_f)| ≤ 2 δ_h + δ_f`.
9. **`TLR9` (`unboundedCold_of_entry_box_and_tiltedPinnedBlocks`).** THE WELD: root 1146's
   unbounded cold couplings from the entry box, with its matching clause supplied by the
   tilted pinned blocks of the top-rung remainders along the inverse flow.

## Its strength

`TLR1` to `TLR8` hold for every compact group, every continuous plaquette function, every
sequence of widths, every base box and every depth, with no hypothesis beyond the ones named;
in `TLR6` to `TLR8` the couplings are nonnegative. The pinned blocks are those of ONE ladder,
the shorter one, and of ONE observable: the matching clause is a statement of the same kind as
the slope, whose pinned block is that of the plaquette sum. In `TLR9` the entry box, the step
map and the bounds of the tilted pinned blocks are hypotheses. The count read from root 961
stays seven.
-/

set_option autoImplicit false

namespace Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.TwistExcessActionThroughThePinnedBlock4D
open Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## The top rung -/

/-- **`TLR1` (`topRungWeight`).** The weight on the level `r` after the top rung of the ladder
    of depth `r + 1` from Wilson's weight at `βl`. -/
def topRungWeight (s : G → ℝ) (aSeq : ℕ → ℝ) (βl : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) : (Link4D (scaleBox4D r Nc) → G) → ℝ :=
  stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) s (aSeq r)
    (wilsonBoltzmann4D s βl)

/-- The weight after the top rung is continuous. -/
theorem continuous_topRungWeight {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (βl : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (topRungWeight s aSeq βl Nc r) :=
  continuous_stepStapledWeight G hs (aSeq r) (continuous_wilsonBoltzmann4D G hs βl)

/-- The weight after the top rung is positive. -/
theorem topRungWeight_pos {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (βl : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (U : Link4D (scaleBox4D r Nc) → G) :
    0 < topRungWeight s aSeq βl Nc r U :=
  stepStapledWeight_pos G hs (aSeq r) (continuous_wilsonBoltzmann4D G hs βl)
    (fun U' ↦ wilsonBoltzmann4D_pos s βl U') U

/-- **`TLR1` (`topRungRemainder`).** THE TOP-RUNG REMAINDER: the log of the weight after the
    top rung of the longer ladder less the log of Wilson's weight at `βs`, on the lattice of
    the shorter ladder. -/
def topRungRemainder (s : G → ℝ) (aSeq : ℕ → ℝ) (βl βs : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (U : Link4D (scaleBox4D r Nc) → G) : ℝ :=
  Real.log (topRungWeight s aSeq βl Nc r U) - Real.log (wilsonBoltzmann4D s βs U)

/-- The top-rung remainder is continuous. -/
theorem continuous_topRungRemainder {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (βl βs : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (topRungRemainder s aSeq βl βs Nc r) := by
  unfold topRungRemainder
  exact ((continuous_topRungWeight hs aSeq βl Nc r).log
      fun U ↦ (topRungWeight_pos hs aSeq βl Nc r U).ne').sub
    ((continuous_wilsonBoltzmann4D G hs βs).log fun U ↦ (wilsonBoltzmann4D_pos s βs U).ne')

/-- **`TLR1` (`exp_topRungRemainder`).** The exponential of the top-rung remainder is the
    weight after the top rung over Wilson's weight at `βs`. -/
theorem exp_topRungRemainder {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (βl βs : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (U : Link4D (scaleBox4D r Nc) → G) :
    Real.exp (topRungRemainder s aSeq βl βs Nc r U) =
      topRungWeight s aSeq βl Nc r U / wilsonBoltzmann4D s βs U := by
  unfold topRungRemainder
  rw [Real.exp_sub, Real.exp_log (topRungWeight_pos hs aSeq βl Nc r U),
    Real.exp_log (wilsonBoltzmann4D_pos s βs U)]

/-! ## The dial from the shorter ladder to the longer one -/

/-- **`TLR2` (`dialledCoarseWeight_one_topRungRemainder`).** The coarsest weight of the ladder
    of depth `r + 1` from Wilson's weight at `βl` is the coarsest weight of the ladder of depth
    `r` from Wilson's weight at `βs`, dialled by the top-rung remainder at the dial `1`. -/
theorem dialledCoarseWeight_one_topRungRemainder {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (βl βs : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) :
    dialledCoarseWeight s aSeq βs Nc r (topRungRemainder s aSeq βl βs Nc r) 1 V =
      iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V := by
  have hstep : iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V =
      iterStapledWeight G s aSeq Nc r (topRungWeight s aSeq βl Nc r) V := rfl
  rw [hstep, iterStapledWeight_eq_traj_integral G hs aSeq Nc r
    (continuous_topRungWeight hs aSeq βl Nc r) V]
  unfold dialledCoarseWeight
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hW := wilsonBoltzmann4D_pos s βs (trajTopConfig V ω)
  have e : ∀ W P Y : ℝ, W ≠ 0 → W * P * (Y / W) = P * Y := fun W P Y hW0 ↦ by
    rw [mul_div_assoc', div_eq_iff hW0]
    ring
  change iterTrajBoltzmann G s aSeq βs Nc r V ω *
      Real.exp (1 * topRungRemainder s aSeq βl βs Nc r (trajTopConfig V ω)) = _
  rw [one_mul, exp_topRungRemainder hs]
  unfold iterTrajBoltzmann
  exact e _ _ _ hW.ne'

/-- **`TLR2` (`dialledCoarseWeight_zero`).** At the dial `0` the dialled weight is the coarsest
    weight of the ladder. -/
theorem dialledCoarseWeight_zero {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) :
    dialledCoarseWeight s aSeq β Nc r φ 0 V = iterStapledBoltzmann4D G s aSeq β Nc r V := by
  have h : dialledCoarseWeight s aSeq β Nc r φ 0 V = iterTrajPartition G s aSeq β Nc r V := by
    unfold dialledCoarseWeight iterTrajPartition
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [zero_mul, Real.exp_zero, mul_one]
  rw [h, iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r V]

/-- **`TLR3` (`twoLadderLogRatio`).** THE BASE LOG-RATIO of the two ladders: the log of the
    coarsest weight of the ladder of depth `r + 1` from Wilson's weight at `βl` less the log of
    the coarsest weight of the ladder of depth `r` from Wilson's weight at `βs`. -/
def twoLadderLogRatio (s : G → ℝ) (aSeq : ℕ → ℝ) (βl βs : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) : ℝ :=
  Real.log (iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V) -
    Real.log (iterStapledBoltzmann4D G s aSeq βs Nc r V)

/-- **`TLR3` (`exists_twoLadderLogRatio_eq_tiltedPinnedBlock`).** THE BASE LOG-RATIO IS A TILTED
    PINNED BLOCK of the top-rung remainder, at a dial of `(0, 1)`. -/
theorem exists_twoLadderLogRatio_eq_tiltedPinnedBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (βl βs : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      twoLadderLogRatio s aSeq βl βs Nc r V =
        tiltedPinnedBlock s aSeq βs Nc r
          (fun U ↦ Real.exp (t * topRungRemainder s aSeq βl βs Nc r U))
          (topRungRemainder s aSeq βl βs Nc r) V := by
  have hφ := continuous_topRungRemainder hs aSeq βl βs Nc r
  have hd : ∀ t : ℝ, HasDerivAt
      (fun τ : ℝ ↦ Real.log
        (dialledCoarseWeight s aSeq βs Nc r (topRungRemainder s aSeq βl βs Nc r) τ V))
      (tiltedPinnedBlock s aSeq βs Nc r
        (fun U ↦ Real.exp (t * topRungRemainder s aSeq βl βs Nc r U))
        (topRungRemainder s aSeq βl βs Nc r) V) t :=
    fun t ↦ hasDerivAt_log_dialledCoarseWeight hs aSeq βs Nc r hφ V t
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ ↦ Real.log
      (dialledCoarseWeight s aSeq βs Nc r (topRungRemainder s aSeq βl βs Nc r) τ V))
    (fun t : ℝ ↦ tiltedPinnedBlock s aSeq βs Nc r
      (fun U ↦ Real.exp (t * topRungRemainder s aSeq βl βs Nc r U))
      (topRungRemainder s aSeq βl βs Nc r) V)
    (zero_lt_one' ℝ)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hd x)
  refine ⟨t, ht, ?_⟩
  have h1 := dialledCoarseWeight_one_topRungRemainder hs aSeq βl βs Nc r V
  have h0 := dialledCoarseWeight_zero hs aSeq βs Nc r (topRungRemainder s aSeq βl βs Nc r) V
  simp only [h1, h0, sub_zero, div_one] at hslope
  unfold twoLadderLogRatio
  exact hslope.symm

/-- **`TLR4` (`abs_twoLadderLogRatio_sub_le_of_tiltedPinnedBlock`).** Tilted pinned blocks of
    the top-rung remainder at `V` within `δ` of `c` at every dial of `(0, 1)` put the base
    log-ratio at `V` within `δ` of `c`. -/
theorem abs_twoLadderLogRatio_sub_le_of_tiltedPinnedBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (βl βs : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {c δ : ℝ}
    (V : Link4D Nc → G)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |tiltedPinnedBlock s aSeq βs Nc r
          (fun U ↦ Real.exp (t * topRungRemainder s aSeq βl βs Nc r U))
          (topRungRemainder s aSeq βl βs Nc r) V - c| ≤ δ) :
    |twoLadderLogRatio s aSeq βl βs Nc r V - c| ≤ δ := by
  obtain ⟨t, ht, he⟩ := exists_twoLadderLogRatio_eq_tiltedPinnedBlock hs aSeq βl βs Nc r V
  rw [he]
  exact h t ht

/-! ## From the base log-ratio to the swap defects -/

/-- **`TLR5` (`abs_log_partition_ratio_sub_le`).** A base log-ratio within `δ` of `c` at every
    base field puts the difference of the logs of the two partition functions within `δ` of
    `c`. -/
theorem abs_log_partition_ratio_sub_le {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (βl βs : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {c δ : ℝ}
    (h : ∀ V : Link4D Nc → G, |twoLadderLogRatio s aSeq βl βs Nc r V - c| ≤ δ) :
    |Real.log (wilsonPartition4D G s βl (scaleBox4D (r + 1) Nc)) -
        Real.log (wilsonPartition4D G s βs (scaleBox4D r Nc)) - c| ≤ δ := by
  have hWlpos : ∀ V, 0 < iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V :=
    fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq βl Nc (r + 1) V
  have hWspos : ∀ V, 0 < iterStapledBoltzmann4D G s aSeq βs Nc r V :=
    fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq βs Nc r V
  have hil : Integrable (iterStapledBoltzmann4D G s aSeq βl Nc (r + 1)) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_iterStapledBoltzmann4D' G hs aSeq βl Nc (r + 1))
  have his : Integrable (iterStapledBoltzmann4D G s aSeq βs Nc r) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_iterStapledBoltzmann4D' G hs aSeq βs Nc r)
  have hZl := iterStapledBoltzmann4D_partition_eq G hs aSeq βl Nc (r + 1)
  have hZs := iterStapledBoltzmann4D_partition_eq G hs aSeq βs Nc r
  have hup : ∀ V, iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V ≤
      Real.exp (c + δ) * iterStapledBoltzmann4D G s aSeq βs Nc r V := fun V ↦ by
    have h1 := (abs_le.mp (h V)).2
    unfold twoLadderLogRatio at h1
    have h2 : Real.log (iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V) ≤
        c + δ + Real.log (iterStapledBoltzmann4D G s aSeq βs Nc r V) := by linarith
    have h3 := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log (hWlpos V), Real.exp_add, Real.exp_log (hWspos V)] at h3
  have hlo : ∀ V, Real.exp (c - δ) * iterStapledBoltzmann4D G s aSeq βs Nc r V ≤
      iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V := fun V ↦ by
    have h1 := (abs_le.mp (h V)).1
    unfold twoLadderLogRatio at h1
    have h2 : c - δ + Real.log (iterStapledBoltzmann4D G s aSeq βs Nc r V) ≤
        Real.log (iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V) := by linarith
    have h3 := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log (hWlpos V), Real.exp_add, Real.exp_log (hWspos V)] at h3
  have hI1 : ∫ V, iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V ∂(linkHaar4D G Nc) ≤
      Real.exp (c + δ) * ∫ V, iterStapledBoltzmann4D G s aSeq βs Nc r V ∂(linkHaar4D G Nc) := by
    rw [← integral_const_mul]
    exact integral_mono hil (his.const_mul _) hup
  have hI2 : Real.exp (c - δ) *
      ∫ V, iterStapledBoltzmann4D G s aSeq βs Nc r V ∂(linkHaar4D G Nc) ≤
      ∫ V, iterStapledBoltzmann4D G s aSeq βl Nc (r + 1) V ∂(linkHaar4D G Nc) := by
    rw [← integral_const_mul]
    exact integral_mono (his.const_mul _) hil hlo
  rw [hZl, hZs] at hI1 hI2
  have hZlp := wilsonPartition4D_pos G hs βl (scaleBox4D (r + 1) Nc)
  have hZsp := wilsonPartition4D_pos G hs βs (scaleBox4D r Nc)
  have hL1 := Real.log_le_log hZlp hI1
  have hL2 := Real.log_le_log (mul_pos (Real.exp_pos (c - δ)) hZsp) hI2
  rw [Real.log_mul (Real.exp_pos _).ne' hZsp.ne', Real.log_exp] at hL1 hL2
  rw [abs_le]
  constructor <;> linarith

/-- **`TLR6` (`swapDefect4D_two_pow_eq_log_partitions`).** The swap defect on the side
    `2 ^ r L_c` through the partition functions of the two scaled base boxes. -/
theorem swapDefect4D_two_pow_eq_log_partitions {s : G → ℝ} (hs : Continuous s) {β : ℝ}
    (hβ : 0 ≤ β) (L_c : ℕ) [NeZero L_c] (r : ℕ) :
    swapDefect4D G s β (2 ^ r * L_c) =
      2 * Real.log (wilsonPartition4D G s β (scaleBox4D r (boxHalf4D L_c))) -
        Real.log (wilsonPartition4D G s β (scaleBox4D r (boxFull4D L_c))) := by
  rw [swapDefect4D_eq_seamDefect_add_marginalDefect G hs (fun _ ↦ 0) hβ L_c r
      (fun _ ↦ 1) (fun _ ↦ 1),
    log_wilsonPartition4D_scaleBox_eq G hs (fun _ ↦ 0) β (boxHalf4D L_c) r (fun _ ↦ 1),
    log_wilsonPartition4D_scaleBox_eq G hs (fun _ ↦ 0) β (boxFull4D L_c) r (fun _ ↦ 1)]
  unfold seamDefect marginalDefect
  ring

/-- **`TLR7` (`abs_swapDefect4D_oneStep_sub_le_of_logRatios`).** Base log-ratios within `δ_h` of
    `c_h` on the half box and within `δ_f` of `c_f` on the full box put the difference of the
    swap defects of the sides `2 ^ (r + 1) L_c` and `2 ^ r L_c` within `2 δ_h + δ_f` of
    `2 c_h - c_f`. -/
theorem abs_swapDefect4D_oneStep_sub_le_of_logRatios {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) {βl βs : ℝ} (hβl : 0 ≤ βl) (hβs : 0 ≤ βs) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {c_h c_f δ_h δ_f : ℝ}
    (hh : ∀ V : Link4D (boxHalf4D L_c) → G,
      |twoLadderLogRatio s aSeq βl βs (boxHalf4D L_c) r V - c_h| ≤ δ_h)
    (hf : ∀ V : Link4D (boxFull4D L_c) → G,
      |twoLadderLogRatio s aSeq βl βs (boxFull4D L_c) r V - c_f| ≤ δ_f) :
    |swapDefect4D G s βl (2 ^ (r + 1) * L_c) - swapDefect4D G s βs (2 ^ r * L_c) -
        (2 * c_h - c_f)| ≤ 2 * δ_h + δ_f := by
  have h1 := abs_le.mp (abs_log_partition_ratio_sub_le hs aSeq βl βs (boxHalf4D L_c) r hh)
  have h2 := abs_le.mp (abs_log_partition_ratio_sub_le hs aSeq βl βs (boxFull4D L_c) r hf)
  rw [swapDefect4D_two_pow_eq_log_partitions hs hβl L_c (r + 1),
    swapDefect4D_two_pow_eq_log_partitions hs hβs L_c r, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`TLR7` (`abs_swapDefect4D_oneStep_sub_anchor_le`).** THE ONE-STEP MATCHING IS AN ANCHOR UP
    TO THE OSCILLATIONS OF THE BASE LOG-RATIO: for every pair of reference base fields, the
    difference of the swap defects of the two sides is within `2 o_h + o_f` of
    `2 ρ_h(V_h) - ρ_f(V_f)`, `o_h` and `o_f` bounding the oscillations of the base log-ratios
    over the base fields of the half and of the full box. -/
theorem abs_swapDefect4D_oneStep_sub_anchor_le {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) {βl βs : ℝ} (hβl : 0 ≤ βl) (hβs : 0 ≤ βs) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {o_h o_f : ℝ}
    (hoh : ∀ V V' : Link4D (boxHalf4D L_c) → G,
      |twoLadderLogRatio s aSeq βl βs (boxHalf4D L_c) r V -
        twoLadderLogRatio s aSeq βl βs (boxHalf4D L_c) r V'| ≤ o_h)
    (hof : ∀ V V' : Link4D (boxFull4D L_c) → G,
      |twoLadderLogRatio s aSeq βl βs (boxFull4D L_c) r V -
        twoLadderLogRatio s aSeq βl βs (boxFull4D L_c) r V'| ≤ o_f)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    |swapDefect4D G s βl (2 ^ (r + 1) * L_c) - swapDefect4D G s βs (2 ^ r * L_c) -
        (2 * twoLadderLogRatio s aSeq βl βs (boxHalf4D L_c) r V_h -
          twoLadderLogRatio s aSeq βl βs (boxFull4D L_c) r V_f)| ≤ 2 * o_h + o_f :=
  abs_swapDefect4D_oneStep_sub_le_of_logRatios hs aSeq hβl hβs L_c r
    (fun V ↦ hoh V V_h) (fun V ↦ hof V V_f)

/-- **`TLR8` (`abs_swapDefect4D_oneStep_sub_le_of_tiltedPinnedBlocks`).** THE ONE-STEP MATCHING
    FROM THE TILTED PINNED BLOCKS of the top-rung remainders. -/
theorem abs_swapDefect4D_oneStep_sub_le_of_tiltedPinnedBlocks {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) {βl βs : ℝ} (hβl : 0 ≤ βl) (hβs : 0 ≤ βs) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {c_h c_f δ_h δ_f : ℝ}
    (hh : ∀ V : Link4D (boxHalf4D L_c) → G, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |tiltedPinnedBlock s aSeq βs (boxHalf4D L_c) r
          (fun U ↦ Real.exp (t * topRungRemainder s aSeq βl βs (boxHalf4D L_c) r U))
          (topRungRemainder s aSeq βl βs (boxHalf4D L_c) r) V - c_h| ≤ δ_h)
    (hf : ∀ V : Link4D (boxFull4D L_c) → G, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |tiltedPinnedBlock s aSeq βs (boxFull4D L_c) r
          (fun U ↦ Real.exp (t * topRungRemainder s aSeq βl βs (boxFull4D L_c) r U))
          (topRungRemainder s aSeq βl βs (boxFull4D L_c) r) V - c_f| ≤ δ_f) :
    |swapDefect4D G s βl (2 ^ (r + 1) * L_c) - swapDefect4D G s βs (2 ^ r * L_c) -
        (2 * c_h - c_f)| ≤ 2 * δ_h + δ_f :=
  abs_swapDefect4D_oneStep_sub_le_of_logRatios hs aSeq hβl hβs L_c r
    (fun V ↦ abs_twoLadderLogRatio_sub_le_of_tiltedPinnedBlock hs aSeq βl βs (boxHalf4D L_c) r
      V (hh V))
    (fun V ↦ abs_twoLadderLogRatio_sub_le_of_tiltedPinnedBlock hs aSeq βl βs (boxFull4D L_c) r
      V (hf V))

/-! ## The weld into the entry form -/

/-- **`TLR9` (`unboundedCold_of_entry_box_and_tiltedPinnedBlocks`).** UNBOUNDED COLD FROM THE
    ENTRY BOX AND THE TILTED PINNED BLOCKS OF THE TOP-RUNG REMAINDERS. Root 1146's theorem with
    its matching clause supplied: at every depth `k` and every base coupling `x` above `X`,
    widths and a constant `c_h` with the tilted pinned blocks of the top-rung remainder between
    the couplings `R^[k + 1] x` and `R^[k] x` within `δ_h` of `c_h` on the half box and within
    `δ_f` of `2 c_h` on the full box, `2 δ_h + δ_f ≤ δ k`. -/
theorem unboundedCold_of_entry_box_and_tiltedPinnedBlocks
    (L : IsCompactConnectedSimpleLieGroup G) {M₁ : ℕ} [NeZero M₁] {R : ℝ → ℝ}
    {X w₀ κ₀ η₀ t Δ c : ℝ} {δ : ℕ → ℝ} (hX0 : 0 ≤ X)
    (hc : 0 < c) (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x)
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ lastColdOf G L M₁ - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, lastColdOf G L M₁ - w₀ ≤ x' → x' ≤ x → x ≤ lastColdOf G L M₁ + w₀ →
      κ₀ * (x - x') ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁ -
        swapDefect4D G L.carrier.wilsonPlaq x' M₁)
    (hmargin0 : ∀ x, lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hpin : ∀ k x, X ≤ x → ∃ (aSeq : ℕ → ℝ) (c_h δ_h δ_f : ℝ),
      (∀ V : Link4D (boxHalf4D M₁) → G, ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        |tiltedPinnedBlock L.carrier.wilsonPlaq aSeq (R^[k] x) (boxHalf4D M₁) k
            (fun U ↦ Real.exp (τ * topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x)
              (R^[k] x) (boxHalf4D M₁) k U))
            (topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x) (R^[k] x)
              (boxHalf4D M₁) k) V - c_h| ≤ δ_h) ∧
      (∀ V : Link4D (boxFull4D M₁) → G, ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        |tiltedPinnedBlock L.carrier.wilsonPlaq aSeq (R^[k] x) (boxFull4D M₁) k
            (fun U ↦ Real.exp (τ * topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x)
              (R^[k] x) (boxFull4D M₁) k U))
            (topRungRemainder L.carrier.wilsonPlaq aSeq (R^[k + 1] x) (R^[k] x)
              (boxFull4D M₁) k) V - 2 * c_h| ≤ δ_f) ∧
      2 * δ_h + δ_f ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_entry_box_and_matching G L (NeZero.pos M₁) hc hstep hstrict hsurj hX
    ht0 ht hκ₀ hslope0 hmargin0 (fun k x hx ↦ ?_) hΔ hΔκ hΔη
  obtain ⟨aSeq, c_h, δ_h, δ_f, hh, hf, hsum⟩ := hpin k x hx
  have hge : ∀ n : ℕ, 0 ≤ R^[n] x := fun n ↦ by
    have h1 := iterate_ge_of_step hc.le hstep n x hx
    have h2 : 0 ≤ c * (n : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg n)
    linarith
  have h := abs_swapDefect4D_oneStep_sub_le_of_tiltedPinnedBlocks
    L.carrier.continuous_wilsonPlaq aSeq (hge (k + 1)) (hge k) M₁ k hh hf
  have e : (2 * c_h - 2 * c_h : ℝ) = 0 := by ring
  rw [e, sub_zero] at h
  exact h.trans hsum

end

end Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D
