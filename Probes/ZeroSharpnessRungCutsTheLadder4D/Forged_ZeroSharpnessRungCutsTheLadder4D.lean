import Aperanton.ZeroSharpnessRungCutsTheLadder4D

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

/- THE KNOWN ANSWER, FROM THE MODULE'S OWN LAW: at a rung of sharpness zero the level block
   has oscillation at most 0. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ} (hj : j₀ < r)
    (ha : aSeq j₀ = 0) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    OscLe (levelBlock s aSeq β Nc r j₀ φ) 0 :=
  levelBlock_oscLe_zero_of_zero_sharpness hs aSeq β Nc r hj ha φ

/- FORGED CONTROL. A false claim that must be rejected: an oscillation at most `-1` (no
   function has it: its value at a pair minus itself is 0). The statement that holds is
   taken from the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ} (hj : j₀ < r)
    (ha : aSeq j₀ = 0) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    OscLe (levelBlock s aSeq β Nc r j₀ φ) (-1) := by
  have htrue : OscLe (levelBlock s aSeq β Nc r j₀ φ) 0 :=
    levelBlock_oscLe_zero_of_zero_sharpness hs aSeq β Nc r hj ha φ
  exact htrue
