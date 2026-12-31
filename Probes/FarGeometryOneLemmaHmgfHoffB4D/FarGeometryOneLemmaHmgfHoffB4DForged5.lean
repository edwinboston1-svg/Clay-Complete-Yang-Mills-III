import Aperanton.FarGeometryOneLemmaHmgfHoffB4D

/-! Control 5 of `FarGeometryOneLemmaHmgfHoffB4D`:
the Riccati weld offered a potential whose slope at the base radius is `1` and not `0`. -/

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

example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hR_lt : R < M / 16) (C_sh t : ℝ)
    (θ κ : ℕ → ℝ) (hbad : θ R = 1) (hκR : κ R = 0)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < M / 16 → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < M / 16 → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hS : ∀ r : ℕ, R ≤ r → r < M / 16 → ∀ W ∈ E_sh r,
      ballCondExpect G s β M (2 * r) 0
          (fun U ↦ Real.exp ((t + θ r) * ballIncrement G s β M r (2 * r) 0
            (plaqCubeCellField s 0) U)) W ≤
        Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
          (θ (2 * r) - θ r) *
            (ballCondExpect G s β M (2 * r) 0 (plaqCubeCellField s 0) W -
              fieldMean s β (cube4 M) (plaqCubeCellField s)) +
          (κ (2 * r) - κ r))) :
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR (M / 16)), E_sh (2 ^ j * R)).indicator
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R 0 (plaqCubeCellField s 0) U -
            fieldMean s β (cube4 M) (plaqCubeCellField s))))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (t * ballIncrement G s β M (dyadicTopSixteenth M R hR) (M / 2) 0
              (plaqCubeCellField s 0) U +
            (θ (dyadicTopSixteenth M R hR) *
                (ballCondExpect G s β M (dyadicTopSixteenth M R hR) 0
                    (plaqCubeCellField s 0) U -
                  fieldMean s β (cube4 M) (plaqCubeCellField s)) +
              κ (dyadicTopSixteenth M R hR)))) :=
  riccati_mgf_of_affine_potential G hs β hR hR_lt C_sh t θ κ hbad hκR E_sh hE_meas hE_ext hS
