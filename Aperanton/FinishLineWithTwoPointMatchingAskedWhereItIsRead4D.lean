/-
  Aperanton.FinishLineWithTwoPointMatchingAskedWhereItIsRead4D
  The finish line with the sixth statement replaced by the two weaker statements that the proof
  reads: the leading short-distance law on the cold two-loop schedules, and the two-loop matching
  on the last cold schedule alone.
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

set_option linter.style.header false

/-!
The finish line with the two-point matching asked where it is read.

WHAT IT BINDS. Wilson's site two-point function `siteCorr` of the faithful rescaled cube field
on the cubes of the two-loop torus tower along a coupling schedule, with its leading
short-distance model `twoPointRadialAF` at the amplitude `cAFCube`; the sixth named statement
of the finish line, `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (the two-loop matching of the
conditioned two-point function); the bundle `CoverSpanningCutSetLayer2AHyp`; the read
schedules `ColdReadSchedule`; the last cold schedule `dyadicLastColdSchedule`; the four
finish-line structures.

WHAT IT PROVES.
* `LeadingTwoPointLaw` (a definition): the leading law of the site two-point function, weight
  `r ^ 8 * log (1 / r) ^ 2`, model `twoPointRadialAF (cAFCube d c_R dim)`, in the shape of the
  bare clause of the library's `hcoarse_af_iff_bare_hLat_af`.
* `coverSpanningCutSetLayer2A_of_leadingTwoPointLaw`: the bundle
  `CoverSpanningCutSetLayer2AHyp` FROM the annulus clause, the fourth and the fifth named
  statement and `LeadingTwoPointLaw`. The two-loop matching is not among its hypotheses.
* `leadingTwoPointLaw_of_twoLoopMatching`: the sixth named statement gives
  `LeadingTwoPointLaw` along a schedule that tends to infinity (the new hypothesis follows
  from the old one).
* `clayComplete4D_of_named_statements_with_twoPoint_matching_where_read`: the four
  finish-line structures FROM the hypotheses of root 961's theorem, with its hypothesis on
  the two-point matching replaced by two weaker ones: `LeadingTwoPointLaw` on the two-loop
  schedules whose dyadic boxes are cold, and the sixth named statement on ONE schedule, the
  last cold schedule of the base `M₀`, for torus exponents with `m ≤ K m`.
* `twoPoint_matching_where_read_of_matching_along_read_schedules`: root 961's hypothesis on
  the two-point matching gives both of the weaker ones.

FROM WHICH HYPOTHESES. The first two theorems take the named statements they list and prove
none of them. The finish line takes the first five and the seventh named statement as root
961 takes them, and in the place of the sixth the two statements above. No statement of this
module proves a named statement of the finish line.

THE DOMAIN. Compact connected simple groups with a faithful carrier of the group's own
dimension; for the finish line simply connected groups whose carrier is faithful,
`0 < ℓ_conf`, a base side `M₀ ≠ 0`.
-/

namespace Aperanton.FinishLineWithTwoPointMatchingAskedWhereItIsRead4D

/-- The leading short-distance law of the site two-point function of the faithful rescaled
    cube field along a schedule: for every `ε` there is `r₀`; at every `0 < r ≤ r₀` and every
    `δ` with `4 δ ≤ r`, eventually in `m`, on the `δ`-window of the pair `(0, r e₀)`, the
    two-point function is within `ε / (r ^ 8 * log (1 / r) ^ 2)` of
    `twoPointRadialAF (cAFCube d c_R dim)` at the distance of the pair. -/
def LeadingTwoPointLaw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
    ∀ᶠ m : ℕ in Filter.atTop, ∀ x : Aperanton.ClayYangMillsDefs.SpacetimeN 2,
      Aperanton.ClayMillenniumSpec4D.euclidNormSq4 (x 0) ≤ δ ^ 2 →
      Aperanton.ClayMillenniumSpec4D.euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        |Aperanton.Peristrophe.siteCorr F.wilsonPlaq (β_sc m)
            (Aperanton.Peristrophe.cube4
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
            (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m)
            (Aperanton.FaithfulRescaledCubeField4D.faithfulRescaledCubeField F
              (Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F.c_R
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (Aperanton.Peristrophe.cube4
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))) 2 x -
          Aperanton.UVShortDistanceAFAndAnnulus4D.twoPointRadialAF
            (Aperanton.UVShortDistanceAFAndAnnulus4D.cAFCube d F.c_R
              (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L))
            (Aperanton.ClayCompleteJaffeWittenTarget4D.euclidNorm4 (x 0 - x 1))| ≤ ε

open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D in
/-- The bundle `CoverSpanningCutSetLayer2AHyp` FROM the annulus clause, the fourth and the
    fifth named statement and the leading law of the two-point function. -/
theorem coverSpanningCutSetLayer2A_of_leadingTwoPointLaw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G L.repDim)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Filter.Tendsto β_sc Filter.atTop Filter.atTop)
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hmgf : ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      Aperanton.LatticeGaugeModel4D.ymExpect4D G F_sc.wilsonPlaq (β_sc m)
        (Aperanton.Peristrophe.cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
        (Set.indicator
          (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F_sc ε₀
            (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G F_sc.wilsonPlaq (β_sc
                m)
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤
        M_mgf)
    (hUrsHyp : Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.SpanningCutSetCondPlanarSquareBoxHyp
      L F_sc hℓ M₁ K β_sc)
    (hmidHyp :
        Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D.SpanningCutSetFiniteModeO4MidpointHyp
      F_sc ℓ_conf M₁ K β_sc)
    (hlead : LeadingTwoPointLaw L F_sc ℓ_conf M₁ K β_sc) :
    Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.CoverSpanningCutSetLayer2AHyp
      L F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.hUrs_uvWindow_of_spanningCutSet_condBox
      L F_sc hℓ M₁ K hβ_top hUrsHyp
  have hmid :=
    hmid_uvWindow_of_spanningCutSet_finiteModeO4
      F_sc hℓ M₁ K hβ_top hmidHyp
  obtain ⟨aSeq, s₁, hcoarse⟩ :=
    (Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D.hcoarse_af_iff_bare_hLat_af
      L F_sc ℓ_conf M₁ K β_sc).mpr hlead
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4,
    hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4, hmgf, hmid, hcoarse, hUrs⟩

/-- The sixth named statement gives the leading law along a schedule that tends to infinity. -/
theorem leadingTwoPointLaw_of_twoLoopMatching
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = Aperanton.SimpleLieKillingCasimir4D.killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Filter.Tendsto β_sc Filter.atTop Filter.atTop)
    (hS6 : Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.SpanningCutSetLogSubgridTwoLoopCoarseHyp
      L F_sc ℓ_conf M₁ K β_sc) :
    LeadingTwoPointLaw L F_sc ℓ_conf M₁ K β_sc :=
  (Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D.hcoarse_af_iff_bare_hLat_af
    L F_sc ℓ_conf M₁ K β_sc).mp
    (Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D.hcoarse_af_of_spanningCutSet_logSubgrid
      L F_sc hplaq hcR hℓ M₁ K hβ_top hS6)

open Aperanton.FrequentCompactWindowNeutralFluxUNB4D in
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D in
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D in
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D in
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D in
open Aperanton.UVTwistedStapledTwoLoopIncrement4D in
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D in
/-- THE FINISH LINE WITH THE TWO-POINT MATCHING ASKED WHERE IT IS READ. The four structures
    FROM the hypotheses of root 961's theorem, the hypothesis on the two-point matching
    replaced by the leading law on the cold two-loop schedules and the two-loop matching on
    the last cold schedule of the base `M₀` alone. -/
theorem clayComplete4D_of_named_statements_with_twoPoint_matching_where_read
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G L.repDim)
    (hF : F = Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤
          Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor)
    (hanchor_c1 :
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
          1 ≤ R →
          (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          Aperanton.LatticeGaugeModel4D.ymExpect4D G F.wilsonPlaq (β_sc m)
            (Aperanton.Peristrophe.cube4
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
            (Set.indicator
              (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G F.wilsonPlaq
                  (β_sc m) (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
                  (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F M₀ M₁ β_sc →
      Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.SpanningCutSetCondPlanarSquareBoxHyp
        L F hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F M₀ M₁ β_sc →
      Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D.SpanningCutSetFiniteModeO4MidpointHyp
        F ℓ_conf M₁ K β_sc)
    (hlead : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β₁ →
      (∀ m : ℕ, -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ δβ m) →
      Filter.Tendsto δβ Filter.atTop (nhds 0) →
      (∀ m : ℕ,
        Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
          (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
          (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
      LeadingTwoPointLaw L F ℓ_conf M₁ K
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ))
    (hmatch_lc : ∀ (K : ℕ → ℕ), Filter.Tendsto K Filter.atTop Filter.atTop →
      (∀ m : ℕ, m ≤ K m) →
      Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.SpanningCutSetLogSubgridTwoLoopCoarseHyp
        L F ℓ_conf M₀ K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀))
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G
        d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Filter.Tendsto K Filter.atTop Filter.atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Filter.Tendsto δβ_G Filter.atTop (nhds 0) →
        (∀ m : ℕ,
          Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
            (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross δβ_G m)
            (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp
          L F F_faith ℓ_conf M₁ K
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Filter.Tendsto K Filter.atTop Filter.atTop →
      (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp
        L F F ℓ_conf M₀ K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀)) :
    Nonempty (Aperanton.ClayMillenniumSpec4D.GroundedYangMills4D G L) ∧
    Nonempty (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F,
      Nonempty (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteFaithfulYangMills4D G
          F_faith)) ∧
    Nonempty (Aperanton.CorrelatorAsymptoticFreedomTarget4D.ClayCompleteCorrelatorYangMills4D G L)
        := by
  subst hF
  set F_sc := Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨_, hunb, htend_lc, _⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich
      L F_sc hℓ hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  have hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ,
          -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Filter.Tendsto δβ_sc₁ Filter.atTop (nhds 0) →
        (∀ m : ℕ,
          Aperanton.LatticeGaugeModel4D.swapDefect4D G F_sc.wilsonPlaq
            (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule
              F_sc β_sc₁ δβ_sc₁ m)
            (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp
          L F_sc ℓ_conf M₁ K
          (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule
            F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Filter.Tendsto
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
        Filter.atTop Filter.atTop :=
      (Aperanton.UVTwistedStapledTwoLoopIncrement4D.faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop
        L F_sc hM₁ hβ₁ hδ₁).1
    have hread :
        Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
          L F_sc M₀ M₁
          (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule
            F_sc β_sc₁ δβ_sc₁) :=
      coldReadSchedule_of_cold_twoLoop
        L F_sc M₀ hβ₁ hδ₁ hδ0 hcold
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
        hK_top hread
    exact coverSpanningCutSetLayer2A_of_leadingTwoPointLaw L F_sc hℓ M₁ K hβ_top
      hC₀ hMm huv huv1 hε₀ hmgf'
      (hUrsHyp (M₁ := M₁) K _ hK_top hread) (hmidHyp (M₁ := M₁) K _ hK_top hread)
      (hlead (M₁ := M₁) K β_sc₁ δβ_sc₁ hK_top hβ₁ hδ₁ hδ0 hcold)
  have hlayer3B_cf :
      Aperanton.IdentityCoverClusterDischarge4D.Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp
        L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass
      L F_sc rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.clayComplete4D_of_uv_coldTilt_twoLoop_sandwich
      L F_sc rfl rfl hℓ hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand hlayer2A_span hlayer3B_cf
  have hread_lc :
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F_sc M₀ M₀
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀) :=
    Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.coldReadSchedule_lastCold
      L F_sc M₀
  have hcorr :
      Nonempty (Aperanton.CorrelatorAsymptoticFreedomTarget4D.ClayCompleteCorrelatorYangMills4D G L)
          :=
    clayCompleteCorrelator_of_named_statements
      L hfaith F_sc hℓ hM₀
      (fun {B} hB ↦
        (unboundedCold_iff_frequent_compact_ceiling_step
          G L hM₀).mp hunb hB)
      (fun K hK_top _ ↦ hmgf (M₁ := M₀) K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦ hUrsHyp (M₁ := M₀) K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦ hmidHyp (M₁ := M₀) K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀) hK_top hread_lc)
      (fun K hK_top hKm ↦ hmatch_lc K hK_top hKm)
      (fun K hK_top hKm ↦ hfb3B_lc K hK_top hKm)
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D in
/-- Root 961's hypothesis on the two-point matching gives both hypotheses of the finish line
    above: the new list is implied by the old one. -/
theorem twoPoint_matching_where_read_of_matching_along_read_schedules
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G L.repDim)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F.c_R = Aperanton.SimpleLieKillingCasimir4D.killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F M₀ M₁ β_sc →
      Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.SpanningCutSetLogSubgridTwoLoopCoarseHyp
        L F ℓ_conf M₁ K β_sc) :
    (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β₁ →
      (∀ m : ℕ, -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ δβ m) →
      Filter.Tendsto δβ Filter.atTop (nhds 0) →
      (∀ m : ℕ,
        Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
          (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
          (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
      LeadingTwoPointLaw L F ℓ_conf M₁ K
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ)) ∧
    (∀ (K : ℕ → ℕ), Filter.Tendsto K Filter.atTop Filter.atTop → (∀ m : ℕ, m ≤ K m) →
      Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.SpanningCutSetLogSubgridTwoLoopCoarseHyp
        L F ℓ_conf M₀ K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀)) := by
  refine ⟨?_, ?_⟩
  · intro M₁ _ K β₁ δβ hK hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Filter.Tendsto
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ)
        Filter.atTop Filter.atTop :=
      (Aperanton.UVTwistedStapledTwoLoopIncrement4D.faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop
        L F hM₁ hβ₁ hδ₁).1
    exact leadingTwoPointLaw_of_twoLoopMatching L F hplaq hcR hℓ M₁ K hβ_top
      (hmatchHyp (M₁ := M₁) K _ hK
        (coldReadSchedule_of_cold_twoLoop
          L F M₀ hβ₁ hδ₁ hδ0 hcold))
  · intro K hK _
    exact hmatchHyp (M₁ := M₀) K _ hK
      (coldReadSchedule_lastCold
        L F M₀)

end Aperanton.FinishLineWithTwoPointMatchingAskedWhereItIsRead4D
