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

-- Forged 16 (written 2026-12-01): a HYPOTHESIS on `swapDefect4D` is bent and handed to the
-- module's own statement. The slope bound is assumed only on the band up to `1 / 76`; the sixth
-- part of the third conjunct of `blueprint_2026_11_18_master_synthesis` asks it on the band up
-- to `1 / 75`. The unbent copy is K-JW-6 of `ClayCompleteJaffeWittenTarget4DProbe2`.
theorem forged_slope_bridge_on_a_smaller_band
    {M : ℕ} {C_slope : ℝ} (hM : 0 < M) (hC : 0 < C_slope)
    (hslope : ∀ (k : ℕ) (β : ℝ),
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf SU2Group
          su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
        1 / 76 →
      Aperanton.Klitys.defectSlope
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
        C_slope * Real.log (2 * ((2 ^ k * M : ℕ) : ℝ))) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (blueprint_2026_11_18_master_synthesis
    su2IsCompactConnectedSimpleLieGroup.quotientDatum one_pos
    ccjw_one_lt_two ccjw_two_lt_four one_pos).2.2.1.2.2.2.2.2
    hM hC hslope
