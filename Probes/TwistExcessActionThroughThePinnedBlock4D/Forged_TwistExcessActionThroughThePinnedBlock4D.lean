import Aperanton.TwistExcessActionThroughThePinnedBlock4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwistExcessActionThroughThePinnedBlock4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/- FORGED CONTROL. A false claim that must be rejected: the difference of Wilson's mean of
   `f'` and the tilted mean of `f` bounded by the two oscillations alone, the mismatch of the
   centres left out. By the module's own beds (the probe's first case) two constants `c'`,
   `c` have pinned blocks of oscillation 0 at every ladder and the difference `c' - c`. The
   statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {s : G → ℝ} (hs : Continuous s) (aSeq aSeq' : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {ρ f f' : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hρ : Continuous ρ) (hρpos : ∀ U, 0 < ρ U) (hf : Continuous f) (hf' : Continuous f')
    {g g_tw δ δ_tw : ℝ}
    (hplain : ∀ V : Link4D Nc → G, |pinnedBlock s aSeq β Nc r f' V - g| ≤ δ)
    (htw : ∀ V : Link4D Nc → G,
      |tiltedPinnedBlock s aSeq' β Nc r ρ f V - g_tw| ≤ δ_tw) :
    |ymExpect4D G s β (scaleBox4D r Nc) f' -
        ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U) /
          ymExpect4D G s β (scaleBox4D r Nc) ρ| ≤ δ + δ_tw := by
  have htrue : |(ymExpect4D G s β (scaleBox4D r Nc) f' -
        ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U) /
          ymExpect4D G s β (scaleBox4D r Nc) ρ) - (g - g_tw)| ≤ δ + δ_tw :=
    abs_mean_sub_tiltedMean_sub_le_of_pinnedBlock_osc hs aSeq aSeq' β Nc r hρ hρpos hf hf'
      hplain htw
  exact htrue
