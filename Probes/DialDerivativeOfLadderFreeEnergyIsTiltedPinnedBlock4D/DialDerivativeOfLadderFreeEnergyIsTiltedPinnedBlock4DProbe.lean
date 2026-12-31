import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

/-!
# Probe of the dial derivative of the free energy of the ladder (known answers)
-/

set_option autoImplicit false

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
open Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/- PROBE 1 (a constant): for `φ = c` the pinned block of `exp (τ c)` is `exp (τ c)` at every
   ladder, so the derivative of its logarithm in the dial is `c`, at every dial value. -/
example {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (c : ℝ) (V : Link4D Nc → G) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (pinnedBlock s aSeq β Nc r
        (fun _ : Link4D (scaleBox4D r Nc) → G ↦ Real.exp (τ * c)) V)) c t := by
  have h := hasDerivAt_log_pinnedBlock_exp_dial hs aSeq β Nc r
    (φ := fun _ : Link4D (scaleBox4D r Nc) → G ↦ c) continuous_const V t
  rw [tiltedPinnedBlock_const hs aSeq β Nc r continuous_const (fun _ ↦ Real.exp_pos _) c V]
    at h
  exact h

/- PROBE 2 (no rung): with no rung the pinned block of `φ` is `φ`, so the derivative at the
   dial 0 of the logarithm of the dialled weight of the coarsest field is `φ V`. -/
example {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {φ : (Link4D (scaleBox4D 0 Nc) → G) → ℝ} (hφ : Continuous φ)
    (V : Link4D Nc → G) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (dialledCoarseWeight s aSeq β Nc 0 φ τ V)) (φ V) 0 := by
  have h := hasDerivAt_log_dialledCoarseWeight_zero hs aSeq β Nc 0 hφ V
  rw [pinnedBlock_zero_rungs hs aSeq β Nc φ V] at h
  exact h

/- PROBE 3 (the range): for `φ` with values in `[m, M]` the pinned block at two coarsest
   fields differs by at most `M - m`, read through the level `r`. -/
example {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hφ : Continuous φ) {m M : ℝ} (hrange : ∀ U, m ≤ φ U ∧ φ U ≤ M)
    (V V' : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r φ V - pinnedBlock s aSeq β Nc r φ V' ≤ M - m :=
  pinnedBlock_oscLe_of_level hs aSeq β Nc r hφ r
    (levelBlock_oscLe_of_range hs aSeq β Nc r r hφ hrange) V V'

/- PROBE 4 (the dial 0 of the weight): at the dial 0 the dialled weight of the coarsest field
   is the partition function at that field. -/
example {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (V : Link4D Nc → G) :
    dialledCoarseWeight s aSeq β Nc r φ 0 V = iterTrajPartition G s aSeq β Nc r V := by
  have h1 : pinnedBlock s aSeq β Nc r (fun _ : Link4D (scaleBox4D r Nc) → G ↦ (1 : ℝ)) V = 1 :=
    iterTrajExpect_const G hs aSeq β Nc r V 1
  rw [dialledCoarseWeight_eq hs aSeq β Nc r φ 0 V]
  simp only [zero_mul, Real.exp_zero]
  rw [h1, mul_one]
