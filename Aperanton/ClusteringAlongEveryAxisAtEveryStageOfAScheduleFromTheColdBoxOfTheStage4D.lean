/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
import Aperanton.OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D

/-!
# Clustering along every axis at every stage of a schedule, from the cold box of the stage

Namespace `Aperanton.ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D`.

`ymExpect4D_axis_slabSum_cluster_of_one_cold_box`
(`OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D`)
gives, from one cold box of the side `N₀` at a coupling, one rate `log 2 / (64 N₀)` of clustering
on every cubic torus of the side `2N`, `N ≥ 32 N₀`, along every axis. The walk along a schedule
holds a cold box of the side `stageSide J M₀ k` at the coupling `b k` at every stage
(`swapDefect4D_stageSide_le`). Here the two are joined.

* `carrier_axis_slabSum_cluster_at_the_stage_sides`: for a gauge carrier, with the step asked
  at the one box of each stage: at every stage `k`, on the cubic torus of the side `2N` with
  `32 (2 ^ j · stageSide J M₀ k) ≤ N < 64 (2 ^ j · stageSide J M₀ k)`, along every axis, the
  covariance of two slab sums at the distance `dd` at the coupling `b k` is at most
  `W₁ W₂ ((1 / 2) ^ ((dd + 1) / (64 · stageSide J M₀ k)) + (3 / 10) (1 / 2) ^ (2 ^ j))`.
* `simple_axis_slabSum_cluster_at_the_stage_sides`: every compact connected simple Lie group at
  the base side `13728`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.InfiniteVolumeCoherent4D Aperanton.WilsonSlabCluster4D
open Aperanton.OneColdBoxClusteringRate4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

noncomputable section

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Clustering along every axis at every stage.** For a gauge carrier, couplings `b k ≥ 0`, a
    side `M₀ > 0` cold at `b 0` and depths `J k`, with the step asked at the one box of each
    stage as in `swapDefect4D_stageSide_le`: at every stage `k`, on the cubic torus of the side
    `2N` with `32 (2 ^ j · stageSide J M₀ k) ≤ N < 64 (2 ^ j · stageSide J M₀ k)`, along every
    axis `μ`, two slab sums at the distance `dd` satisfy at the coupling `b k`

    `|⟨F₁ F₂⟩ - ⟨F₁⟩ ⟨F₂⟩| ≤`
    `W₁ W₂ ((1/2) ^ ((dd + 1) / (64 · stageSide J M₀ k)) + (3/10) (1/2) ^ (2 ^ j))`. -/
theorem carrier_axis_slabSum_cluster_at_the_stage_sides {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J M₀ k)) ≤ deepBar (J k) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J M₀ k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) ≤ 1 / 45)
    (k j : ℕ) (N : ℕ) [NeZero N] (hlo : 32 * (2 ^ j * stageSide J M₀ k) ≤ N)
    (hhi : N < 64 * (2 ^ j * stageSide J M₀ k))
    (μ : Fin 4) (p : ZMod (2 * N)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (dd g' : ℕ)
    (hL : s₁ + dd + s₂ + g' = 2 * N) (hg' : N ≤ g' + 1)
    {W₁ W₂ : ℝ}
    {F₁ F₂ : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
    (h₁ : IsSlabSum p s₁ W₁ F₁)
    (h₂ : IsSlabSum (p + ((s₁ + dd : ℕ) : ZMod (2 * N))) s₂ W₂ F₂) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    |ymExpect4D G C.wilsonPlaq (b k) (cube4 (2 * N))
        (fun U ↦ axisSlabObs μ F₁ U * axisSlabObs μ F₂ U) -
      ymExpect4D G C.wilsonPlaq (b k) (cube4 (2 * N)) (axisSlabObs μ F₁) *
        ymExpect4D G C.wilsonPlaq (b k) (cube4 (2 * N)) (axisSlabObs μ F₂)| ≤
      W₁ * W₂ * ((1 / 2 : ℝ) ^ (((dd + 1 : ℕ) : ℝ) / (64 * (stageSide J M₀ k : ℝ))) +
        (3 / 10) * (1 / 2 : ℝ) ^ (2 ^ j)) :=
  ymExpect4D_axis_slabSum_cluster_of_one_cold_box C (hbpos k)
    (lt_of_lt_of_le hM₀ (le_stageSide J M₀ k))
    (swapDefect4D_stageSide_le C J b hM₀ hbase hstep k) j N hlo hhi μ p hs₁ hs₂ dd g' hL hg'
    h₁ h₂

end Carrier

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Clustering along every axis at every stage, for every compact connected simple Lie
    group.** With the proved cold window at the side `13728`, couplings `b k ≥ 0` with `b 0` in
    that window, depths `J k`, and the step asked at the one box of each stage as in
    `simple_swapDefect4D_stageSide_le`: at every stage `k`, on the cubic torus of the side `2N`
    with `32 (2 ^ j · stageSide J 13728 k) ≤ N < 64 (2 ^ j · stageSide J 13728 k)`, along every
    axis, two slab sums at the distance `dd` satisfy at the coupling `b k`

    `|⟨F₁ F₂⟩ - ⟨F₁⟩ ⟨F₂⟩| ≤`
    `W₁ W₂ ((1/2) ^ ((dd + 1) / (64 · stageSide J 13728 k)) + (3/10) (1/2) ^ (2 ^ j))`. -/
theorem simple_axis_slabSum_cluster_at_the_stage_sides
    (L₀ : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ) (b : ℕ → ℝ)
    (hbpos : ∀ k : ℕ, 0 ≤ b k) (hb0' : b 0 ≤ dobrushinColdCeiling L₀.repDim)
    (hstep : ∀ k : ℕ,
      swapDefect4D G L₀.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L₀.carrier.wilsonPlaq (b k)
        (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤ deepBar (J k + 1) →
      swapDefect4D G L₀.carrier.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) ≤ 1 / 45)
    (k j : ℕ) (N : ℕ) [NeZero N] (hlo : 32 * (2 ^ j * stageSide J 13728 k) ≤ N)
    (hhi : N < 64 * (2 ^ j * stageSide J 13728 k))
    (μ : Fin 4) (p : ZMod (2 * N)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (dd g' : ℕ)
    (hL : s₁ + dd + s₂ + g' = 2 * N) (hg' : N ≤ g' + 1)
    {W₁ W₂ : ℝ}
    {F₁ F₂ : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
    (h₁ : IsSlabSum p s₁ W₁ F₁)
    (h₂ : IsSlabSum (p + ((s₁ + dd : ℕ) : ZMod (2 * N))) s₂ W₂ F₂) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    |ymExpect4D G L₀.carrier.wilsonPlaq (b k) (cube4 (2 * N))
        (fun U ↦ axisSlabObs μ F₁ U * axisSlabObs μ F₂ U) -
      ymExpect4D G L₀.carrier.wilsonPlaq (b k) (cube4 (2 * N)) (axisSlabObs μ F₁) *
        ymExpect4D G L₀.carrier.wilsonPlaq (b k) (cube4 (2 * N)) (axisSlabObs μ F₂)| ≤
      W₁ * W₂ * ((1 / 2 : ℝ) ^ (((dd + 1 : ℕ) : ℝ) / (64 * (stageSide J 13728 k : ℝ))) +
        (3 / 10) * (1 / 2 : ℝ) ^ (2 ^ j)) :=
  carrier_axis_slabSum_cluster_at_the_stage_sides L₀.carrier J b hbpos (M₀ := 13728)
    (by norm_num) (((simple_dobrushin_cold_window G L₀).2.1 (hbpos 0) hb0').2 le_rfl) hstep
    k j N hlo hhi μ p hs₁ hs₂ dd g' hL hg' h₁ h₂

end Simple

end

end Aperanton.ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D
