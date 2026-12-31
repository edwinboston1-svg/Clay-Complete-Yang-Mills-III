import Aperanton.SpanningCutSetMomentCouplingRadii4D

/-!
# Probe of SpanningCutSetMomentCouplingRadii4D (the Clay-synthesis page's 9AA)

P1: `C0` at numbers: the range holds eventually in the coupling.
P2: the hypotheses of `C2` are met together. For a faithful carrier whose plaquette function is
the group's own, at every radius `R ≥ 1` on every cubic torus of even side, the moment bound
of `hmgf` holds at `M_mgf = 12` EVENTUALLY IN THE COUPLING: `C0` supplies the range.
P3: the hypothesis on the plaquette function is met by the carrier that the library makes from
a simple group with a faithful defining representation, by `rfl`; at SU(2) the row P2 reads on
that carrier.

No row proves a decay, a cold box or a hypothesis of a route. 2026-11-29.
Written by the script s3/repair/c3/gen_probes_c3.mjs.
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

namespace Aperanton.SpanningCutSetMomentCouplingRadii4DProbe

noncomputable section

/-- P1. `C0` at numbers. -/
theorem p1_range_at_numbers :
    ∀ᶠ β : ℝ in atTop, 4 * 5 * (1 + Real.log β) * ((3 : ℕ) : ℝ) ^ 4 ≤ 1 / 7 * β :=
  coupling_range_eventually (by norm_num) (by norm_num) 3

/-- P2. The hypotheses of `C2` are met together, eventually in the coupling. -/
theorem p2_clause_eventually_in_the_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    (ε₀ : ℝ) {C_ann₀ : ℝ} (hC₀ : 0 < C_ann₀)
    (n M : ℕ) [NeZero M] (hM : M = 2 * n) {R : ℕ} (hR : 1 ≤ R) :
    ∀ᶠ β : ℝ in atTop,
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ M R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq β M R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ 12 := by
  obtain ⟨A_G, hAG, h⟩ := spanningCutSet_mgf_coupling_radii L
  have hd : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.carrier.two_le_dim)
  have hc : 0 < F.c_R * C_ann₀ * (L.repDim : ℝ) := mul_pos (mul_pos F.hc_R_pos hC₀) hd
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    coupling_range_eventually (le_trans zero_le_one hAG) hc R] with β hβ hrange
  exact h F hplaq ε₀ hC₀ le_rfl n M hM hβ hR hrange

/-- P3. The carrier made from a simple group has the group's own plaquette function. -/
theorem p3_ofSimpleLieGroup_plaq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hfaith : Function.Injective L.carrier.rep.ρ) :
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq = L.carrier.wilsonPlaq :=
  rfl

/-- The carrier of SU(2). -/
abbrev F_su2 : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- P3 at SU(2): the row P2 on the carrier of SU(2), the torus of side 4, the radius 2. -/
theorem p3_su2 (ε₀ : ℝ) {C_ann₀ : ℝ} (hC₀ : 0 < C_ann₀) :
    ∀ᶠ β : ℝ in atTop,
      ymExpect4D SU2Group F_su2.wilsonPlaq β (cube4 4)
        (Set.indicator (spanningCutSetGoodEvent4D F_su2 ε₀ 4 2)
          (fun U ↦ Real.exp (((F_su2.c_R * C_ann₀)⁻¹ * ((2 : ℕ) : ℝ) ^ 4) *
            |annulusCondCentred SU2Group F_su2.wilsonPlaq β 4 2
              (plaqCubeCellField F_su2.wilsonPlaq) 0 U|))) ≤ 12 :=
  p2_clause_eventually_in_the_coupling su2IsCompactConnectedSimpleLieGroup F_su2 rfl ε₀ hC₀
    2 4 rfl (by norm_num)

end

end Aperanton.SpanningCutSetMomentCouplingRadii4DProbe
