import Aperanton.RoughStoppingDomainStrongMarkov4D

-- Forged control 2 of `Aperanton.RoughStoppingDomainStrongMarkov4D`, written 2026-11-30.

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

/-- **Forged2:** the factorization of `ymExpect4D` at the random stopping domains claimed with
    the centres at mutual distance only `2 * R` (the theorem asks `4 * R + 4`, so that two
    stopping domains never share a plaquette). Must be rejected. -/
theorem forged2_factorization_weak_separation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (x : Fin k → Site4D (cube4 M))
    (hsep_weak : ∀ i j : Fin k, i ≠ j → 2 * R ≤ torusInfDist M (x i) (x j))
    (f : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_loc : ∀ i U₁ U₂,
      (∀ e : Link4D (cube4 M), torusInfDist M (x i) e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) →
      f i U₁ = f i U₂) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R).indicator
          (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R).indicator
          (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, domCondExpect G s β M (roughStopDom s δ₀ M (x i) R U) (f i) U) :=
  ymExpect4D_kPoint_stoppingDom_factorization hs β δ₀ hR hM x hsep_weak f hf_cont hf_loc

end Aperanton.Probes.RoughStoppingDomainStrongMarkov4D
