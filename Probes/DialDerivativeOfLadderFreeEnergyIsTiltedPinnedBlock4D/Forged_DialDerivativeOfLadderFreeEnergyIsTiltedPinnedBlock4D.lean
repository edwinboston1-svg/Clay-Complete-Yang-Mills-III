import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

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

/- FORGED CONTROL. A false claim that must be rejected: the derivative in the dial of the
   logarithm of the dialled weight of the coarsest field claimed to be the pinned block of
   `φ` at EVERY dial value, the tilt left out. By the module's law the derivative at the dial
   `t` is the tilted pinned block under `exp (t φ)`, and it is the pinned block at the dial 0
   (the probe's case); the claim would make the logarithm of the dialled weight a linear
   function of the dial. The statement that holds is taken from the module's law first; the
   false claim is then compared with it. -/
example {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hφ : Continuous φ) (V : Link4D Nc → G) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (dialledCoarseWeight s aSeq β Nc r φ τ V))
      (pinnedBlock s aSeq β Nc r φ V) t := by
  have htrue : HasDerivAt (fun τ : ℝ ↦ Real.log (dialledCoarseWeight s aSeq β Nc r φ τ V))
      (tiltedPinnedBlock s aSeq β Nc r (fun U ↦ Real.exp (t * φ U)) φ V) t :=
    hasDerivAt_log_dialledCoarseWeight hs aSeq β Nc r hφ V t
  exact htrue
