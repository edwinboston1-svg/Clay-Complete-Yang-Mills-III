import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Control `Forged6` for `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D`

Round R10; the stake page's 9P.5, 1.

A member of `OPERemainderExponent4D` with the bounded exponent `fun _ ↦ 0`: in the place of the
field `hatTop` (the exponent tends to infinity) stands the proof that a constant tends to its
value. The remainder of an expansion with a bounded exponent would not improve with more terms.

Lean must refuse the third component with one type mismatch.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D Cube4D torusD1 torusD2 torusD2_comp_torusD1)
open Aperanton.TorusH2ExactClassification4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4
  (ofPerm reflAxis toOrthogonal toOrthogonal_mulVec toMatrix smul_apply ofPerm_perm
   reflAxis_perm reflAxis_neg_apply card_signedPerm4)
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

namespace Aperanton.Probes.MultiChannelCurvedUVAndOPEDischarge4D.Forged6

noncomputable section

def forged6_bounded_exponent : OPERemainderExponent4D :=
  ⟨fun _ ↦ 0, by norm_num,
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))⟩

end

end Aperanton.Probes.MultiChannelCurvedUVAndOPEDischarge4D.Forged6
