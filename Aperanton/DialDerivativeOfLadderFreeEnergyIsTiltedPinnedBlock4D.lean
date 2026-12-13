/-
  Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
  The pickup of a rung as a dial derivative. With the weight of the finest box multiplied by
  `exp (τ φ)`, the logarithm of the weight of the coarsest field of the ladder has, in the
  dial `τ`, the derivative the tilted pinned block of `φ`; at the dial `0` it is the pinned
  block of `φ`. The level block of `φ` at a level is the conditional mean of its level block
  one level up, so the oscillation of the pickup does not grow through a rung.
-/
import Aperanton.TwistExcessActionThroughThePinnedBlock4D
import Aperanton.PinnedBlockOscillationAlongTheRungs4D

/-!
# The dial derivative of the free energy of the ladder is the tilted pinned block

## What it binds

The ladder of `r` block steps over a coarsest box: its weight `iterTrajBoltzmann` of a
trajectory, its partition function at a fixed coarsest field `iterTrajPartition`, its pinned
block `pinnedBlock` (root 970), the tilted pinned block `tiltedPinnedBlock` (root 980), and
the level blocks `levelBlock` with their oscillation bound `OscLe` (root 971).

## What the module proves

* `DDL1` (`hasDerivAt_pinnedBlock_exp_dial`, `hasDerivAt_log_pinnedBlock_exp_dial`,
  `hasDerivAt_log_pinnedBlock_exp_dial_zero`). For `φ` continuous on the finest box: the
  pinned block of `exp (τ φ)` has, in `τ`, the derivative the pinned block of
  `exp (t φ) φ`; its logarithm has the derivative `tiltedPinnedBlock (exp (t φ)) φ`; at
  `t = 0` that is the pinned block of `φ`.
* `DDL2` (`dialledCoarseWeight`, `dialledCoarseWeight_eq`, `dialledCoarseWeight_pos`,
  `hasDerivAt_log_dialledCoarseWeight`, `hasDerivAt_log_dialledCoarseWeight_zero`). THE DIAL
  DERIVATIVE OF THE INTEGRATED FREE ENERGY. The weight of the coarsest field of the ladder
  whose finest weight is multiplied by `exp (τ φ)` is the integral of the ladder's weight
  times `exp (τ φ)` of the finest configuration; it is the partition function at the
  coarsest field times the pinned block of `exp (τ φ)`; its logarithm has, in the dial, the
  derivative the tilted pinned block of `φ`, and at the dial `0` the pinned block of `φ`.
* `DDL3` (`levelBlock_eq_trajCondExpect_succ`, `levelBlock_oscLe_succ`,
  `levelBlock_zero_oscLe_of_level`, `pinnedBlock_oscLe_of_level`). THE TOWER RULE OF THE
  PICKUP. The level block of `φ` at the level `j` is the conditional mean, over the links
  above `j`, of its level block at `j + 1`; so a bound of the oscillation at the level
  `j + 1` is a bound at the level `j`, a bound at any level `J` is a bound at the level `0`,
  and the pinned block of `φ` at two coarsest fields differs by at most that bound.

## How it meets the other roots

It is the form of Task A4 of the plan of the seven statements after the task's SWITCH: the
bed of its Step 1 (the compiled one-mode dial bed) reads a term of the order `1/β` in the
response of the plaquette deficit alone and none in the dial of the whole exponent, so the
pickup of a rung is the dial derivative of that rung's integrated free energy. `DDL2` says
what that derivative is on the ladder's own objects, and `DDL3` is the exact commutation of
the dial derivative with the tower rule (root 971's rule of a cell, with one child). The
tilt is root 980's. The count read from root 961 stays seven.

## Its strength

Every statement has no hypothesis beyond the continuity of `φ` and of the plaquette
function, and, in `DDL3`, the bound of the oscillation at the upper level. No statement of
the module bounds a response; the stiffness statements (d1) to (d3) of the plan's section 3
are not in it.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every continuous
plaquette function, every coupling, every sharpness sequence, every coarsest box with
nonzero sides, every number of block steps, every continuous function of the finest
configuration, every dial value.
-/

set_option autoImplicit false

namespace Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.TwistExcessActionThroughThePinnedBlock4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`DDL1`). The pinned block of `exp (τ φ)` in the dial -/

/-- **`DDL1` (`hasDerivAt_pinnedBlock_exp_dial`).** The pinned block of `exp (τ φ)` has, in
    the dial `τ`, the derivative the pinned block of `exp (t φ) φ`. -/
theorem hasDerivAt_pinnedBlock_exp_dial {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G)
    (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (τ * φ U)) V)
      (pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (t * φ U) * φ U) V) t := by
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hB := continuous_iterTrajBoltzmann G hs aSeq β Nc r V
  have hΨ : Continuous fun ω : TrajLink4D Nc r → G ↦ φ (trajTopConfig V ω) :=
    hφ.comp (continuous_trajTopConfig G V)
  obtain ⟨CB, hCB⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (TrajLink4D Nc r → G))).exists_bound_of_continuousOn
      hB.continuousOn
  obtain ⟨CΨ₀, hCΨ₀⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (TrajLink4D Nc r → G))).exists_bound_of_continuousOn
      hΨ.continuousOn
  set CΨ : ℝ := max CΨ₀ 0
  have hCΨ_nn : 0 ≤ CΨ := le_max_right _ _
  have hΨb : ∀ ω : TrajLink4D Nc r → G, |φ (trajTopConfig V ω)| ≤ CΨ := fun ω ↦ by
    have h1 := hCΨ₀ ω (Set.mem_univ ω)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hBb : ∀ ω : TrajLink4D Nc r → G, |iterTrajBoltzmann G s aSeq β Nc r V ω| ≤ CB :=
    fun ω ↦ by
      have h1 := hCB ω (Set.mem_univ ω)
      rwa [Real.norm_eq_abs] at h1
  have hCB_nn : 0 ≤ CB := (abs_nonneg _).trans (hBb (fun _ ↦ 1))
  have h_bound : ∀ᵐ ω ∂(trajHaar4D G Nc r), ∀ b ∈ Metric.ball t 1,
      ‖iterTrajBoltzmann G s aSeq β Nc r V ω *
        (Real.exp (b * φ (trajTopConfig V ω)) * φ (trajTopConfig V ω))‖ ≤
        CB * (Real.exp ((|t| + 1) * CΨ) * CΨ) := by
    refine Filter.Eventually.of_forall fun ω b hb ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hb1 : |b| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub b t]
    have hexp : Real.exp (b * φ (trajTopConfig V ω)) ≤ Real.exp ((|t| + 1) * CΨ) := by
      apply Real.exp_le_exp.mpr
      calc b * φ (trajTopConfig V ω) ≤ |b * φ (trajTopConfig V ω)| := le_abs_self _
        _ = |b| * |φ (trajTopConfig V ω)| := abs_mul _ _
        _ ≤ (|t| + 1) * CΨ := mul_le_mul hb1 (hΨb ω) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hBb ω) (mul_le_mul hexp (hΨb ω) (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hCB_nn
  have h_diff : ∀ᵐ ω ∂(trajHaar4D G Nc r), ∀ b ∈ Metric.ball t 1,
      HasDerivAt (fun b' : ℝ ↦ iterTrajBoltzmann G s aSeq β Nc r V ω *
          Real.exp (b' * φ (trajTopConfig V ω)))
        (iterTrajBoltzmann G s aSeq β Nc r V ω *
          (Real.exp (b * φ (trajTopConfig V ω)) * φ (trajTopConfig V ω))) b := by
    refine Filter.Eventually.of_forall fun ω b _ ↦ ?_
    have h1 : HasDerivAt (fun b' : ℝ ↦ b' * φ (trajTopConfig V ω))
        (φ (trajTopConfig V ω)) b := by
      simpa using (hasDerivAt_id b).mul_const (φ (trajTopConfig V ω))
    exact h1.exp.const_mul _
  have hcontF : ∀ b : ℝ, Continuous fun ω : TrajLink4D Nc r → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω * Real.exp (b * φ (trajTopConfig V ω)) :=
    fun b ↦ hB.mul (Real.continuous_exp.comp (continuous_const.mul hΨ))
  have hcontF' : Continuous fun ω : TrajLink4D Nc r → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω *
        (Real.exp (t * φ (trajTopConfig V ω)) * φ (trajTopConfig V ω)) :=
    hB.mul ((Real.continuous_exp.comp (continuous_const.mul hΨ)).mul hΨ)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := trajHaar4D G Nc r)
    (F := fun (b : ℝ) (ω : TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω * Real.exp (b * φ (trajTopConfig V ω)))
    (F' := fun (b : ℝ) (ω : TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω *
        (Real.exp (b * φ (trajTopConfig V ω)) * φ (trajTopConfig V ω)))
    (x₀ := t) (bound := fun _ ↦ CB * (Real.exp ((|t| + 1) * CΨ) * CΨ))
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun b ↦ (hcontF b).aestronglyMeasurable)
    ((hcontF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcontF'.aestronglyMeasurable
    h_bound (integrable_const _) h_diff).2
  unfold pinnedBlock iterTrajExpect
  exact hmain.div_const _

/-- **`DDL1` (`hasDerivAt_log_pinnedBlock_exp_dial`).** The logarithm of the pinned block of
    `exp (τ φ)` has, in the dial, the derivative the tilted pinned block of `φ` under the tilt
    `exp (t φ)`. -/
theorem hasDerivAt_log_pinnedBlock_exp_dial {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G)
    (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (τ * φ U)) V))
      (tiltedPinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (t * φ U)) φ V) t := by
  have hcρ : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ Real.exp (t * φ U) :=
    Real.continuous_exp.comp (continuous_const.mul hφ)
  have hpos : 0 < pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (t * φ U)) V :=
    pinnedBlock_pos hs aSeq β Nc r hcρ (fun U ↦ Real.exp_pos _) V
  have h := (hasDerivAt_pinnedBlock_exp_dial hs aSeq β Nc r hφ V t).log hpos.ne'
  unfold tiltedPinnedBlock
  exact h

/-- **`DDL1` (`hasDerivAt_log_pinnedBlock_exp_dial_zero`).** At the dial `0` the derivative is
    the pinned block of `φ`. -/
theorem hasDerivAt_log_pinnedBlock_exp_dial_zero {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (τ * φ U)) V))
      (pinnedBlock s aSeq β Nc r φ V) 0 := by
  have h := hasDerivAt_log_pinnedBlock_exp_dial hs aSeq β Nc r hφ V 0
  have hfun : (fun U : Link4D (scaleBox4D r Nc) → G ↦ Real.exp (0 * φ U)) =
      fun _ ↦ (1 : ℝ) := by
    funext U
    rw [zero_mul, Real.exp_zero]
  rw [hfun, tiltedPinnedBlock_one hs aSeq β Nc r φ V] at h
  exact h

/-! ## Section 2 (`DDL2`). The dial derivative of the integrated free energy -/

/-- **`DDL2` (`dialledCoarseWeight`).** The weight of the coarsest field of the ladder whose
    finest weight is multiplied by `exp (τ φ)`. -/
def dialledCoarseWeight (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (τ : ℝ)
    (V : Link4D Nc → G) : ℝ :=
  ∫ ω : TrajLink4D Nc r → G, iterTrajBoltzmann G s aSeq β Nc r V ω *
    Real.exp (τ * φ (trajTopConfig V ω)) ∂(trajHaar4D G Nc r)

/-- **`DDL2` (`dialledCoarseWeight_eq`).** The dialled weight of the coarsest field is the
    partition function at that field times the pinned block of `exp (τ φ)`. -/
theorem dialledCoarseWeight_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (τ : ℝ) (V : Link4D Nc → G) :
    dialledCoarseWeight s aSeq β Nc r φ τ V =
      iterTrajPartition G s aSeq β Nc r V *
        pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (τ * φ U)) V := by
  have hZ := iterTrajExpect_pos_den G hs aSeq β Nc r V
  have h : pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (τ * φ U)) V =
      dialledCoarseWeight s aSeq β Nc r φ τ V / iterTrajPartition G s aSeq β Nc r V := rfl
  rw [h]
  field_simp

/-- **`DDL2` (`dialledCoarseWeight_pos`).** The dialled weight is positive. -/
theorem dialledCoarseWeight_pos {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (τ : ℝ)
    (V : Link4D Nc → G) : 0 < dialledCoarseWeight s aSeq β Nc r φ τ V := by
  have hcρ : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ Real.exp (τ * φ U) :=
    Real.continuous_exp.comp (continuous_const.mul hφ)
  rw [dialledCoarseWeight_eq hs aSeq β Nc r φ τ V]
  exact mul_pos (iterTrajExpect_pos_den G hs aSeq β Nc r V)
    (pinnedBlock_pos hs aSeq β Nc r hcρ (fun U ↦ Real.exp_pos _) V)

/-- **`DDL2` (`hasDerivAt_log_dialledCoarseWeight`).** THE DIAL DERIVATIVE OF THE INTEGRATED
    FREE ENERGY: the logarithm of the weight of the coarsest field of the dialled ladder has,
    in the dial, the derivative the tilted pinned block of `φ` under the tilt `exp (t φ)`. -/
theorem hasDerivAt_log_dialledCoarseWeight {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G)
    (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (dialledCoarseWeight s aSeq β Nc r φ τ V))
      (tiltedPinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (t * φ U)) φ V) t := by
  have hZ := iterTrajExpect_pos_den G hs aSeq β Nc r V
  have hfun : (fun τ : ℝ ↦ Real.log (dialledCoarseWeight s aSeq β Nc r φ τ V)) =
      fun τ : ℝ ↦ Real.log (iterTrajPartition G s aSeq β Nc r V) +
        Real.log (pinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (τ * φ U)) V) := by
    funext τ
    have hcρ : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ Real.exp (τ * φ U) :=
      Real.continuous_exp.comp (continuous_const.mul hφ)
    rw [dialledCoarseWeight_eq hs aSeq β Nc r φ τ V, Real.log_mul hZ.ne'
      (pinnedBlock_pos hs aSeq β Nc r hcρ (fun U ↦ Real.exp_pos _) V).ne']
  rw [hfun]
  exact (hasDerivAt_log_pinnedBlock_exp_dial hs aSeq β Nc r hφ V t).const_add _

/-- **`DDL2` (`hasDerivAt_log_dialledCoarseWeight_zero`).** At the dial `0` the derivative of
    the logarithm of the dialled weight of the coarsest field is the pinned block of `φ`. -/
theorem hasDerivAt_log_dialledCoarseWeight_zero {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (dialledCoarseWeight s aSeq β Nc r φ τ V))
      (pinnedBlock s aSeq β Nc r φ V) 0 := by
  have h := hasDerivAt_log_dialledCoarseWeight hs aSeq β Nc r hφ V 0
  have hfun : (fun U : Link4D (scaleBox4D r Nc) → G ↦ Real.exp (0 * φ U)) =
      fun _ ↦ (1 : ℝ) := by
    funext U
    rw [zero_mul, Real.exp_zero]
  rw [hfun, tiltedPinnedBlock_one hs aSeq β Nc r φ V] at h
  exact h

/-! ## Section 3 (`DDL3`). The tower rule of the pickup -/

/-- **`DDL3` (`levelBlock_eq_trajCondExpect_succ`).** The level block of `φ` at the level `j`
    is the conditional mean, over the links above `j`, of its level block at `j + 1`. -/
theorem levelBlock_eq_trajCondExpect_succ {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r j φ V ω =
      trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r j)
        (fun ω' ↦ levelBlock s aSeq β Nc r (j + 1) φ V ω') V ω := by
  have h := levelBlock_eq_trajCondExpect_sum_children hs aSeq β Nc r j
    ({()} : Finset Unit) (fun _ ↦ φ) (fun _ _ ↦ hφ) V ω
  simp only [Finset.sum_singleton] at h
  exact h

/-- **`DDL3` (`levelBlock_oscLe_succ`).** A bound of the oscillation of the level block of
    `φ` at the level `j + 1` is a bound at the level `j`. -/
theorem levelBlock_oscLe_succ {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s aSeq β Nc r (j + 1) φ) K) :
    OscLe (levelBlock s aSeq β Nc r j φ) K := by
  have h := levelBlock_oscLe_sum_children hs aSeq β Nc r j ({()} : Finset Unit)
    (fun _ ↦ φ) (fun _ _ ↦ hφ) (K := K) (fun _ _ ↦ hK)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at h
  exact h

/-- **`DDL3` (`levelBlock_zero_oscLe_of_level`).** A bound of the oscillation of the level
    block of `φ` at any level `J` is a bound at the level `0`. -/
theorem levelBlock_zero_oscLe_of_level {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ} :
    ∀ J : ℕ, OscLe (levelBlock s aSeq β Nc r J φ) K →
      OscLe (levelBlock s aSeq β Nc r 0 φ) K
  | 0, h => h
  | J + 1, h =>
    levelBlock_zero_oscLe_of_level hs aSeq β Nc r hφ J
      (levelBlock_oscLe_succ hs aSeq β Nc r J hφ h)

/-- **`DDL3` (`pinnedBlock_oscLe_of_level`).** THE PICKUP DOES NOT GAIN OSCILLATION THROUGH
    THE RUNGS: FROM a bound `K` of the oscillation of the level block of `φ` at a level `J`,
    the pinned block of `φ`, which is the derivative at the dial `0` of the logarithm of the
    dialled weight of the coarsest field, differs at two coarsest fields by at most `K`. -/
theorem pinnedBlock_oscLe_of_level {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ} (J : ℕ)
    (hK : OscLe (levelBlock s aSeq β Nc r J φ) K) (V V' : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r φ V - pinnedBlock s aSeq β Nc r φ V' ≤ K := by
  have h0 := levelBlock_zero_oscLe_of_level hs aSeq β Nc r hφ J hK
  rw [pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V (fun _ ↦ 1),
    pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V' (fun _ ↦ 1)]
  exact h0 V (fun _ ↦ 1) V' (fun _ ↦ 1)

end

end Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
