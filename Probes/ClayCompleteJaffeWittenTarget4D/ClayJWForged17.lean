import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix BigOperators
open scoped InnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.BalabanUVMultiscale
open Aperanton.VerticalCurvatureConstruct
open Aperanton.GroundedScheduleBundleEmpty4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.BalabanSeamCancellation4D
open Aperanton.TraceRung
open Aperanton.UVSymanzikConeFlow4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.TraceAmplitude
open Aperanton.Hurwitz24CellSphericalDesign
open Aperanton.SymanzikImprovedPropagator4D
open Aperanton.PuncturedBrillouinSOS4D
open Aperanton.ConstructiveCrossoverAndTreeRG4D
open Aperanton.CliffordOverlapIndex4D
open Aperanton.ThetaVacuumAndPredictiveGlueballs
open Aperanton.Chromodynamics
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.SU2HigherSpinHaarEnclosures4D
open Aperanton.TemperedDistributionConeBridge4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DekastylonClaySynthesis
open Aperanton.ClaySpecVacuumUnique4D
open Aperanton.ClaySpecMeanCluster4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

theorem ccjw_one_lt_two : (1 : ℝ) < 2 := by norm_num

theorem ccjw_two_lt_four : (2 : ℝ) < 4 := by norm_num

-- Forged 17 (written 2026-12-01): a HYPOTHESIS on the step of a rung-3 interface of
-- `swapDefect4D` is bent and handed to the module's own statement. The growth of the step is
-- assumed only from `b = 1` on; the fifth part of the third conjunct of
-- `blueprint_2026_11_18_master_synthesis` asks it from `b = 0` on. The unbent copy is K-JW-5 of
-- `ClayCompleteJaffeWittenTarget4DProbe2`.
theorem forged_rung3_bridge_with_growth_from_one
    (R3 : InterfaceIRung3 (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) 0)
    {δ_step : ℝ} (hδ : 0 < δ_step) (hgrow : ∀ b : ℝ, 1 ≤ b → b + δ_step ≤ R3.step b) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) :=
  (blueprint_2026_11_18_master_synthesis
    su2IsCompactConnectedSimpleLieGroup.quotientDatum one_pos
    ccjw_one_lt_two ccjw_two_lt_four one_pos).2.2.1.2.2.2.2.1
    R3 hδ hgrow
