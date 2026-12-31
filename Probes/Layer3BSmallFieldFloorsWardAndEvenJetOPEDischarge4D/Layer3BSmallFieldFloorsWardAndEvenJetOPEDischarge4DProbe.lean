/-
  Layer3BSmallFieldFloorsWardOPEProbe.lean
  ----------------------------------------
  Bare-import probe and axiom audit for
  Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D.
-/
import Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D

set_option autoImplicit false

namespace Aperanton.Layer3BSmallFieldFloorsWardOPEProbe

open Aperanton
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D

/-- Concrete `SU(2)` probe checking temporal Maxwell Wick positivity (`6 / π⁴ > 0`, `4 / π⁴ > 0`,
    magnetic foil `-2 / π⁴ < 0`) and
    `globalPlaqSmallFieldEvent lfwoSU2FaithfulCarrier 5 4 = Set.univ`. -/
theorem probe_su2_maxwellWick_and_smallFieldUniv :
    0 < -((lfwoExcitedQuadMat 0 * cbpbContCurvCovMat ![1, 0, 0, 0] *
        lfwoExcitedQuadMat 0 * cbpbContCurvCovMat ![1, 0, 0, 0]).trace) ∧
    0 < -((lfwoExcitedQuadMat 1 * cbpbContCurvCovMat ![1, 0, 0, 0] *
        lfwoExcitedQuadMat 1 * cbpbContCurvCovMat ![1, 0, 0, 0]).trace) ∧
    -((lfwoMagneticFoilMat * cbpbContCurvCovMat ![1, 0, 0, 0] *
        lfwoMagneticFoilMat * cbpbContCurvCovMat ![1, 0, 0, 0]).trace) < 0 ∧
    globalPlaqSmallFieldEvent lfwoSU2FaithfulCarrier 5 4 = Set.univ := by
  have h := su2_maxwellWick_smallFieldUniv_and_evenJet_checks 4
  have hf := contMaxwellExcitedWickTrace_temporal_and_foil (z₀ := 1) one_ne_zero
  exact ⟨(h.1 0).2, (h.1 1).2, hf.2.2, h.2.2.1⟩

#print axioms probe_su2_maxwellWick_and_smallFieldUniv

end Aperanton.Layer3BSmallFieldFloorsWardOPEProbe
