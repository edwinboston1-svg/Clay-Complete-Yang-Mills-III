/-
  SeparatedShellBridgeIICollarProbe.lean
  --------------------------------------
  Bare-import probe and axiom audit for
  SeparatedShellBridgeIICollarAndAllDGramDischarge4D.
-/
import Aperanton.SeparatedShellBridgeIICollarAndAllDGramDischarge4D

set_option autoImplicit false

namespace Aperanton.SeparatedShellBridgeIICollarProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.Peristrophe Aperanton.UVOctaveScales4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.SeparatedShellBridgeIICollarAndAllDGramDischarge4D

/-- Concrete probe checking `D = 3` normalized vs unnormalized Gram ratios, `SU(2)` `n = 2`
    zero-mean centering shift `= 3^2 = 9`, `Spin(8)` coupling ratio `1 / 2`, and `SO(5)`
    `pi1Order = 2`. -/
theorem probe_d3_gram_zeroMeanShift_and_spin8_so5 (y : SpacetimeN 2) :
    ((3 - 1 : ℕ) : ℝ) * (1 / 4 : ℝ) < 1 ∧
    siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 (cube4 4) 1
        (fun x U ↦
          rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier 1 0 (cube4 4) x U + 3)
        2 y -
      siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 (cube4 4) 1
        (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier 1 0 (cube4 4)) 2 y = 9 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    (CompactSimpleGaugeFamily.soOdd 2 le_rfl).pi1Order = 2 := by
  have h := d3_scaling_hierarchy_normalized_gram_and_zeroMeanShift_checks 0 1 3 4 y
  refine ⟨h.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  linarith [h.2.2.1]

#print axioms probe_d3_gram_zeroMeanShift_and_spin8_so5

end Aperanton.SeparatedShellBridgeIICollarProbe
