import Aperanton.FarGeometryOneLemmaHmgfHoffB4D

/-! Control 1 of `FarGeometryOneLemmaHmgfHoffB4D`:
the closing row offered the lemma at twice the annulus constant (a hypothesis on the lattice
measure: the sub-Gaussian size of the increment doubled). -/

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

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM12 : 12 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀) (hδ_band : 0 < δ_band)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ : Tendsto β_sc atTop atTop) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      (FarGeometryIncrementHyp L F ℓ_conf (2 * C_ann₀) δ_uv δ_band A_G M₁ K β_sc →
        1 ≤ halfTorusHoffBConst M_mgf C_ann₀ δ_uv) :=
  (hmgf_and_hoffB_of_farGeometry_increment L).imp fun A_G h ↦
    ⟨h.1, fun hbad ↦
      (h.2 F hplaq hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band (M₁ := M₁) hK hβ hbad).2.1⟩
