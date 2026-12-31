import Aperanton.FarGeometryOneLemmaHmgfHoffB4D

/-! Control 2 of `FarGeometryOneLemmaHmgfHoffB4D`:
the shell clause offered a bound in which the exterior enters with the sum of the two slopes
in place of their difference. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.ConditionalVarianceShellDecomposition4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ)
    (z : Site4D (cube4 M)) {ψ : (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous ψ)
    (c B t θ₁ θ₂ κ₁ κ₂ : ℝ) (W : Link4D (cube4 M) → G)
    (hbad : ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp ((t + θ₁) * ballIncrement G s β M r (2 * r) z ψ U)) W ≤
      Real.exp (B + (θ₂ + θ₁) * (ballCondExpect G s β M (2 * r) z ψ W - c) + (κ₂ - κ₁))) :
    ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z ψ U +
          (θ₁ * (ballCondExpect G s β M r z ψ U - c) + κ₁))) W ≤
      Real.exp (B + (θ₂ * (ballCondExpect G s β M (2 * r) z ψ W - c) + κ₂)) :=
  shell_clause_of_stateDependent_increment_bound G hs β r z hψ c B t θ₁ θ₂ κ₁ κ₂ W hbad
