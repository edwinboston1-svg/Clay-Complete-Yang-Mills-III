import Aperanton.RoughStoppingDomainStrongMarkov4D

-- Supplementary control 5 of `Aperanton.RoughStoppingDomainStrongMarkov4D`, written 2026-12-01.
-- It is the control that Sections 44 and 45 of the covariant page staked as `Forged1`: the side
-- condition `4 * R + 4 ≤ M` of `SDSM1` weakened to `2 * R ≤ M`, at `SU2Group`.
-- The first theorem is the unbent twin and must compile. The second must be rejected at
-- `hM_weak`. The refusal shows that the theorem asks the side condition; whether the claim
-- fails on such a torus is not decided by this file.

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D

namespace Aperanton.Probes.RoughStoppingDomainStrongMarkov4D

/-- The unbent twin: on `SU2Group`, under the side condition of `SDSM1`, the good event and the
    event `roughStopDom = D` are measurable. -/
theorem forged5_twin_su2_measurable
    (hs : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) (δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (z : Site4D (cube4 M))
    (D : Finset (Site4D (cube4 M))) :
    MeasurableSet
        (roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ M z R) ∧
      MeasurableSet {U : Link4D (cube4 M) → SU2Group |
        roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ M z R U = D} :=
  ⟨(roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.1,
    (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.2.1 D⟩

/-- **Forged5:** the same claimed on a torus whose side is only known to satisfy `2 * R ≤ M`
    (the theorem asks `4 * R + 4 ≤ M`). Must be rejected. -/
theorem forged5_su2_measurable_small_torus
    (hs : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) (δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM_weak : 2 * R ≤ M) (z : Site4D (cube4 M)) :
    MeasurableSet
      (roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ M z R) :=
  (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM_weak z).2.2.2.2.1

end Aperanton.Probes.RoughStoppingDomainStrongMarkov4D
