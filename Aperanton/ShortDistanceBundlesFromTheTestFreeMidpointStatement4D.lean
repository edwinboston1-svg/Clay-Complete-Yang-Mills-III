/-
  Aperanton.ShortDistanceBundlesFromTheTestFreeMidpointStatement4D
  The three short-distance bundles that every finish line consumes, from the third, fourth and sixth
  statements and the test-free midpoint statement in the place of the fifth.
-/
import Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D

set_option linter.style.header false

/-
# The three short-distance bundles from the test-free midpoint statement in the place of S5

WHAT IT PROVES. `threeBundles_of_testFreeMidpoint_and_named_statements`: the two UV-window
bundles of root 883 and the Layer-2A bundle of root 626 on the spanning-cut-set event
(`CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp`, `CoverUVWindowGoodEventTwoLoopLayer2AHyp`,
`CoverSpanningCutSetLayer2AHyp`).

FROM WHICH HYPOTHESES. A schedule that tends to infinity; the clause hmgf on the
spanning-cut-set event (S3); `SpanningCutSetCondPlanarSquareBoxHyp` (S4);
`TestFreeOffDiagMidpointHyp` IN THE PLACE OF `SpanningCutSetFiniteModeO4MidpointHyp` (S5);
`SpanningCutSetLogSubgridTwoLoopCoarseHyp` (S6). The test-free statement asks kernels that
may move with the index of the schedule, on Wilson's own mean `siteCorrSites`, with no
conditioning event; the library derives it from S5 along every schedule that tends to
infinity (`testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4`), so the hypothesis here
is the weaker one. It is a hypothesis: no module proves it on a cold schedule.

DOMAIN. Every compact connected simple Lie group with a faithful carrier of the group's
dimension whose plaquette function is the group's and whose constant is the Killing ratio;
every base side, every exponent sequence, every schedule that tends to infinity.
-/

namespace Aperanton.ShortDistanceBundlesFromTheTestFreeMidpointStatement4D

open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D in
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D in
/-- The three short-distance bundles FROM hmgf, S4, the test-free midpoint statement and S6
    on a schedule that tends to infinity. The finite-mode statement S5 is not used. -/
theorem threeBundles_of_testFreeMidpoint_and_named_statements
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = Aperanton.SimpleLieKillingCasimir4D.killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Filter.Tendsto β_sc Filter.atTop Filter.atTop)
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hmgf : ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
      1 ≤ R →
      (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      Aperanton.LatticeGaugeModel4D.ymExpect4D G F_sc.wilsonPlaq (β_sc m)
        (Aperanton.Peristrophe.cube4
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
        (Set.indicator
          (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D
            F_sc ε₀ (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G F_sc.wilsonPlaq
              (β_sc m) (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤
        M_mgf)
    (hUrsHyp :
      Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.SpanningCutSetCondPlanarSquareBoxHyp
        L F_sc hℓ M₁ K β_sc)
    (hfree :
      Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D.TestFreeOffDiagMidpointHyp
        F_sc ℓ_conf M₁ K β_sc)
    (hmatchHyp :
      Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.SpanningCutSetLogSubgridTwoLoopCoarseHyp
        L F_sc ℓ_conf M₁ K β_sc) :
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp
        L F_sc ℓ_conf M₁ K β_sc ∧
    CoverUVWindowGoodEventTwoLoopLayer2AHyp
        L F_sc ℓ_conf M₁ K β_sc ∧
    Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.CoverSpanningCutSetLayer2AHyp
        L F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.hUrs_uvWindow_of_spanningCutSet_condBox
      L F_sc hℓ M₁ K hβ_top hUrsHyp
  have hmid :=
    Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D.hmid_tendsto_of_testFree_shellC2_kernel
      F_sc hfree
  obtain ⟨_, Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid
      L F_sc hplaq hℓ M₁ K hβ_top hmatchHyp
  exact
    Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.uvWindowSpanningCutSet_and_goodEvent_of_clauses
      L F_sc hplaq hcR hβ_top hC₀ hM_mgf huv_pos huv_le1 hε₀ hmgf hmid hΛ hcont hmdl_eq hmatch
      hδ4 hUrs

end Aperanton.ShortDistanceBundlesFromTheTestFreeMidpointStatement4D
