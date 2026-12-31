import Aperanton.RoughStoppingDomainStrongMarkov4D

-- Forged control 1 of `Aperanton.RoughStoppingDomainStrongMarkov4D`, written 2026-11-30.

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

/-- **Forged1:** the tower law of Wilson's measure `ymExpect4D` claimed for a `g` that is only
    known to take equal values on configurations that agree on the INTERIOR links of `D` (the
    reverse of `hg_ext`, which asks that `g` does not see the interior links). Must be rejected. -/
theorem forged1_tower_reversed_locality
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M)))
    {g f : (Link4D (cube4 M) → G) → ℝ}
    (hg_meas : Measurable g) {Mg : ℝ} (hg_bdd : ∀ U, |g U| ≤ Mg) (hf_cont : Continuous f)
    (hg_int : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), domIntLinkPred M D e → U₁ e = U₂ e) → g U₁ = g U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ g U * f U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ g U * domCondExpect G s β M D f U) :=
  ymExpect4D_domCondExpect_tower hs β D hg_meas hg_bdd hf_cont hg_int

end Aperanton.Probes.RoughStoppingDomainStrongMarkov4D
