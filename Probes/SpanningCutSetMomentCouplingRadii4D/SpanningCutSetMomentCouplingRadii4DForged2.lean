import Aperanton.SpanningCutSetMomentCouplingRadii4D

/-!
# Control 2 of SpanningCutSetMomentCouplingRadii4D: another plaquette function

The clause is proved for a carrier whose plaquette function IS the simple group's own. Here
the hypothesis says only that it equals itself: the measure is bent.

The Clay-synthesis page's 9AA.5. It must stop with exactly one error. 2026-11-29.
Written by the script s3/repair/c3/gen_probes_c3.mjs from the text of the module.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.UVBareWilsonSubExpMoments4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D

namespace Aperanton.SpanningCutSetMomentCouplingRadii4DForged2

noncomputable section

theorem forged_plaquette_function_not_the_groups
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = F.wilsonPlaq →
      ∀ (ε₀ : ℝ) {C_ann₀ M_mgf : ℝ}, 0 < C_ann₀ → 12 ≤ M_mgf →
      ∀ (n M : ℕ) [NeZero M], M = 2 * n → ∀ {β : ℝ}, 1 ≤ β → ∀ {R : ℕ}, 1 ≤ R →
        4 * A_G * (1 + Real.log β) * (R : ℝ) ^ 4 ≤ F.c_R * C_ann₀ * (L.repDim : ℝ) * β →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (spanningCutSetGoodEvent4D F ε₀ M R)
            (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G F.wilsonPlaq β M R
                (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  obtain ⟨A_G, hAG, h⟩ := spanningCutSet_mgf_coupling_radii L
  exact ⟨A_G, hAG, fun {d} F hplaq ε₀ {C_ann₀ M_mgf} hC₀ hMmgf n M _ hMn {β} hβ {R} hR hrange ↦
    h F hplaq ε₀ hC₀ hMmgf n M hMn hβ hR hrange⟩

end

end Aperanton.SpanningCutSetMomentCouplingRadii4DForged2
