import Aperanton.RoughStoppingDomainStrongMarkov4D

-- Supplementary control 7 of `Aperanton.RoughStoppingDomainStrongMarkov4D`, written 2026-12-01.
-- It is the control that Section 45 of the covariant page staked as `Forged4`: the smallness
-- `(1 - cos (q π / m)) / 6 < δ₀` of the constant field of `SDSM4` weakened to `≤ δ₀`. At
-- equality every cube of the constant field is rough (`isRoughCube4D` is `δ₀ ≤ deficit`), so
-- the claim below is false there. The first theorem is the unbent twin and must compile. The
-- second must be rejected at `hsmall_weak`.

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

/-- The unbent twin: on the even torus there is an `SU2Group` configuration in the good event
    whose cell deficit is `(1 - cos (q π / m)) / 6` at every site, GIVEN that this number is
    below `δ₀`. -/
theorem forged7_twin_su2_constField_in_goodEvent
    {m R q : ℕ} [NeZero (2 * m)] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ 2 * m)
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    {δ₀ : ℝ} (hδ0_pos : 0 < δ₀) (hδ0_le2 : δ₀ ≤ 2)
    (hsmall_mag : (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6 < δ₀) :
    ∃ U_const : Link4D (cube4 (2 * m)) → SU2Group,
      U_const ∈ roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀
          (2 * m) 0 R ∧
        ∀ x : Site4D (cube4 (2 * m)),
          1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x U_const =
            (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6 := by
  obtain ⟨_, ⟨U_const, hmem, _, _, hdef, _⟩, _, _⟩ :=
    su2_stoppingDomain_vacuum_constField_and_roughRay_foils hR hM hq1 hqm hδ0_pos
      hδ0_le2 hsmall_mag
  exact ⟨U_const, hmem, hdef⟩

/-- **Forged7:** the same claimed when the deficit of the constant field is only known to be at
    most `δ₀` (the theorem asks that it be below `δ₀`). Must be rejected. -/
theorem forged7_su2_constField_in_goodEvent_at_threshold
    {m R q : ℕ} [NeZero (2 * m)] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ 2 * m)
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    {δ₀ : ℝ} (hδ0_pos : 0 < δ₀) (hδ0_le2 : δ₀ ≤ 2)
    (hsmall_weak : (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6 ≤ δ₀) :
    ∃ U_const : Link4D (cube4 (2 * m)) → SU2Group,
      U_const ∈ roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀
          (2 * m) 0 R ∧
        ∀ x : Site4D (cube4 (2 * m)),
          1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x U_const =
            (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6 := by
  obtain ⟨_, ⟨U_const, hmem, _, _, hdef, _⟩, _, _⟩ :=
    su2_stoppingDomain_vacuum_constField_and_roughRay_foils hR hM hq1 hqm hδ0_pos
      hδ0_le2 hsmall_weak
  exact ⟨U_const, hmem, hdef⟩

end Aperanton.Probes.RoughStoppingDomainStrongMarkov4D
