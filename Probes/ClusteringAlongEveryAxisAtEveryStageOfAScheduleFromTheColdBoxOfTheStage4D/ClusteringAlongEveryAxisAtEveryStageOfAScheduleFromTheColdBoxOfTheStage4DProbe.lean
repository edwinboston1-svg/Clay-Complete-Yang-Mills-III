import Aperanton.ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D

/-!
# Known answers of
  `ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D`

K1: at `j = 0` the second term of the bound is `(3 / 10) · (1 / 2) = 3 / 20`.
K2: at the stage zero the side of the stage is the base side `M₀`, and the statement reads as
the statement on one cold box at the base box: the rate is `log 2 / (64 M₀)` on the cubic tori
of the side `2N` with `32 (2 ^ j M₀) ≤ N < 64 (2 ^ j M₀)`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.SwapDefectEnlargement
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.InfiniteVolumeCoherent4D Aperanton.WilsonSlabCluster4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
open Aperanton.ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D

example : (3 / 10 : ℝ) * (1 / 2) ^ (2 ^ 0) = 3 / 20 := by norm_num

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J M₀ k)) ≤ deepBar (J k) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J M₀ k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) ≤ 1 / 45)
    (j : ℕ) (N : ℕ) [NeZero N] (hlo : 32 * (2 ^ j * M₀) ≤ N) (hhi : N < 64 * (2 ^ j * M₀))
    (μ : Fin 4) (p : ZMod (2 * N)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (dd g' : ℕ)
    (hL : s₁ + dd + s₂ + g' = 2 * N) (hg' : N ≤ g' + 1)
    {W₁ W₂ : ℝ}
    {F₁ F₂ : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
    (h₁ : IsSlabSum p s₁ W₁ F₁)
    (h₂ : IsSlabSum (p + ((s₁ + dd : ℕ) : ZMod (2 * N))) s₂ W₂ F₂) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    |ymExpect4D G C.wilsonPlaq (b 0) (cube4 (2 * N))
        (fun U ↦ axisSlabObs μ F₁ U * axisSlabObs μ F₂ U) -
      ymExpect4D G C.wilsonPlaq (b 0) (cube4 (2 * N)) (axisSlabObs μ F₁) *
        ymExpect4D G C.wilsonPlaq (b 0) (cube4 (2 * N)) (axisSlabObs μ F₂)| ≤
      W₁ * W₂ * ((1 / 2 : ℝ) ^ (((dd + 1 : ℕ) : ℝ) / (64 * (M₀ : ℝ))) +
        (3 / 10) * (1 / 2 : ℝ) ^ (2 ^ j)) :=
  carrier_axis_slabSum_cluster_at_the_stage_sides C J b hbpos hM₀ hbase hstep 0 j N hlo hhi μ p
    hs₁ hs₂ dd g' hL hg' h₁ h₂
