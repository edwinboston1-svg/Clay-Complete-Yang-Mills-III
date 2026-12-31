import Aperanton.ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D

/-!
# A forged claim, staked to be refused

`carrier_axis_slabSum_cluster_at_the_stage_sides` claimed with twice the rate: the exponent
`(dd + 1) / (32 · stageSide J M₀ k)` in the place of `(dd + 1) / (64 · stageSide J M₀ k)`. Staked
before the run: `LEAN_RC=1`, one error (a type mismatch).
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
      W₁ * W₂ * ((1 / 2 : ℝ) ^ (((dd + 1 : ℕ) : ℝ) / (32 * (stageSide J M₀ k : ℝ))) +
        (3 / 10) * (1 / 2 : ℝ) ^ (2 ^ j)) :=
  carrier_axis_slabSum_cluster_at_the_stage_sides C J b hbpos hM₀ hbase hstep k j N hlo hhi μ p
    hs₁ hs₂ dd g' hL hg' h₁ h₂
