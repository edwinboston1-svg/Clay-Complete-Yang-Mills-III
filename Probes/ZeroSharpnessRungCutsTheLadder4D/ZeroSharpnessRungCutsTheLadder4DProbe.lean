import Aperanton.ZeroSharpnessRungCutsTheLadder4D

/-!
# Probe of the rung of sharpness zero (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.ZeroSharpnessRungCutsTheLadder4D

/- PROBE 1 (a ladder whose first rung alone has sharpness zero, the others sharpness one):
   the level block at the level 0 takes one value. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V V' : Link4D Nc → G) (ω ω' : TrajLink4D Nc (r + 1) → G) :
    levelBlock s (fun i ↦ if i = 0 then 0 else 1) β Nc (r + 1) 0 φ V ω =
      levelBlock s (fun i ↦ if i = 0 then 0 else 1) β Nc (r + 1) 0 φ V' ω' :=
  levelBlock_eq_of_zero_sharpness hs _ β Nc (r + 1) (Nat.succ_pos r) (by simp) φ V V' ω ω'

/- PROBE 2 (the last rung alone has sharpness zero): the pinned block of a continuous
   function does not move with the coarsest field. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hφ : Continuous φ)
    (V V' : Link4D Nc → G) :
    pinnedBlock s (fun i ↦ if i = r then 0 else 1) β Nc (r + 1) φ V =
      pinnedBlock s (fun i ↦ if i = r then 0 else 1) β Nc (r + 1) φ V' :=
  pinnedBlock_eq_of_zero_sharpness_rung hs _ β Nc (r + 1) (Nat.lt_succ_self r) (by simp)
    hφ V V'

/- PROBE 3 (the soft rung statement at such a rung): the factor 1 / 2 at K = 2. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : ℕ → (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ) (c : ℕ) :
    OscLe (levelBlock s (fun _ ↦ 0) β Nc (r + 1) 0 (φ c)) (2 / 2) :=
  softRung_of_zero_sharpness hs (fun _ ↦ 0) β Nc (r + 1) (Nat.succ_pos r) rfl φ
    (by norm_num) c
