/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

/-!
# Forged Control 1 (`IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged1`)

Bends the Combes–Thomas exponential shell covariance decay hypothesis `hcov_ct` on
`duhamelSinglePlaqCollarCov` from `Real.exp (-(m_CT * ...))` to growing `Real.exp (m_CT * ...)` in
`collarWeibullMGF_of_combesThomas_shellDecay` (`SCWO1a-2`; unbent copy in `K1` of `Probe.lean`).
Must fail to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`) at `hcov_ct_bent`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged1

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

theorem forged_collarWeibullMGF_with_growing_shellCov
    {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R) (β C_CT : ℝ) {m_CT : ℝ} (hm_CT : 0 < m_CT)
    (p_uv L_w : ℕ) (E_good : Set (Link4D (cube4 M) → SU3Group))
    (hloc : ∀ U₁ U₂ : Link4D (cube4 M) → SU3Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) →
      plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U₁ =
        plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U₂)
    (hcov_ct_bent : ∀ U ∈ E_good, ∀ (j : Fin R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M (R + j.1) 0,
        |duhamelSinglePlaqCollarCov SU3Group su3GaugeCarrier.wilsonPlaq β M (R + j.1) 0
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0) 1 U p t| ≤
          C_CT * Real.exp (m_CT * ((R + j.1 + 2 : ℕ) : ℝ)))
    (W : Link4D (cube4 M) → SU3Group) :
    ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar SU3Group su3GaugeCarrier.wilsonPlaq β M R
            (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
            (768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)) p_uv L_w U)) W ≤
      Real.exp 1 :=
  (collarWeibullMGF_of_combesThomas_shellDecay SU3Group
    su3GaugeCarrier.continuous_wilsonPlaq β hR1
    (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
    (continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq (N := cube4 M) 0)
    hloc C_CT hm_CT p_uv L_w E_good hcov_ct_bent).2 W

end Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged1
