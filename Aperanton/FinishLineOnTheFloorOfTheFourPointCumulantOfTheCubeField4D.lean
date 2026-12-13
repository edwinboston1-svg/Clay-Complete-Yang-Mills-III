/-
  Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
  The finish line with, in the place of the fourth statement, a positive floor of Wilson's own
  rescaled four-point cumulant of the cell field on the support of one test quadruple, along the
  read schedules that tend to infinity; the fourth statement implies that floor.
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

set_option linter.style.header false

/-!
THE FINISH LINE ON A FLOOR OF THE FOUR-POINT CUMULANT OF THE CUBE FIELD

WHAT IT BINDS. Wilson's expectation `ymExpect4D` through the connected four-site cumulant
`connSiteCumulant4` of the 24-face cell field `plaqCubeCellField`, with the canonical cube
scale, on the two-loop torus tower along a coupling schedule; the clause hUrs of the
short-distance bundles; the four finish-line structures of root 961.

WHAT THE MODULE PROVES.
(1) `CubeFieldFourPointFloorHyp` is a statement and not a theorem: one test quadruple with
    real, non-negative functions and a positive product of integrals, and a number `c > 0`
    such that, at every large rung and every point of the support of the quadruple,
    `c ≤ Z_m ^ 4 * connSiteCumulant4` of the cell field at the cells of the point. It names no
    conditioning event, no tree-level shape and no effective coupling.
(2) `hUrs_of_cubeFieldFourPointFloor`: FROM the floor, the clause hUrs in the words in which
    the short-distance bundles take it.
(3) `cubeFieldFourPointFloor_of_faithfulUVBoxCumulant4` and
    `cubeFieldFourPointFloor_of_condPlanarSquareBox`: the floor FROM the unconditioned
    two-sided box statement, and FROM the fourth named statement S4 on a schedule that tends
    to infinity. S4 is at least as strong as the floor.
(4) `clayComplete4D_of_uvSandwich_fourPointFloor_and_named_statements_along_read_schedules`:
    the conclusion of root 961's finish line FROM S1, S2 as one inequality with the two size
    conditions, S3, S5, S6 and S7 exactly as root 961 takes them and, in the place of S4, the
    floor along every read schedule that tends to infinity.

ITS STRENGTH. The floor is a hypothesis; no statement of the module derives it. The finish
line takes six of root 961's seven named statements unchanged. The count read from root 961
does not move: this is a change of form of one hypothesis, entered as a tool.

THE DOMAIN. (2): every compact second countable Hausdorff group with a faithful carrier, every
schedule. (3): compact connected simple groups with a faithful carrier, `ℓ_conf > 0`. (4):
simply connected compact connected simple groups whose carrier is faithful, `ℓ_conf > 0`,
base side `M₀ ≠ 0`.
-/

namespace Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D

/-- **The floor of the four-point cumulant of the cube field.** One test quadruple with real,
    non-negative functions and a positive product of integrals, and `c > 0` with
    `c ≤ Z_m ^ 4 * connSiteCumulant4` of the cell field at every point of the support, at every
    large rung. Wilson's own expectation; no event, no shape, no effective coupling. -/
def CubeFieldFourPointFloorHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (T₀ : Aperanton.ClayMillenniumSpec4D.SeparatedTestQuadruple4D) (c : ℝ),
    (∀ (i : Fin 4) (v : Aperanton.ClayYangMillsDefs.Spacetime4), ((T₀.f i) v).im = 0) ∧
    (∀ (i : Fin 4) (v : Aperanton.ClayYangMillsDefs.Spacetime4), 0 ≤ ((T₀.f i) v).re) ∧
    0 < Aperanton.LatticePlanarSquareCumulant4D.quadIntegralProd T₀ ∧
    0 < c ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ x : Aperanton.ClayYangMillsDefs.SpacetimeN 4,
      (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
      c ≤ Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F_sc.c_R
            (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m ^ 4 *
          Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m)
            (Aperanton.Peristrophe.cube4
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F_sc.wilsonPlaq)
            (fun i ↦ Aperanton.Peristrophe.idxSite
              (Aperanton.Peristrophe.cube4
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
              (Aperanton.Peristrophe.cellIdx
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m) 4 x i))

/-- **The scalar step.** Within a quarter of `u A` in units of `U A`, with `u` within a quarter
    of `U`, the value is at least half of `U A`. -/
theorem half_floor_of_quarter_window {W u U A : ℝ} (hA : 0 ≤ A)
    (h1 : |W - u * A| ≤ 1 / 4 * (U * A)) (hv : |u - U| ≤ 1 / 4 * U) :
    1 / 2 * (U * A) ≤ W := by
  rw [abs_le] at h1 hv
  obtain ⟨h1a, _⟩ := h1
  obtain ⟨hva, _⟩ := hv
  have hlo : 3 / 4 * (U * A) ≤ u * A := by
    have h := mul_le_mul_of_nonneg_right (show 3 / 4 * U ≤ u by linarith) hA
    have e : 3 / 4 * U * A = 3 / 4 * (U * A) := by ring
    rw [e] at h
    exact h
  linarith

open Aperanton.LatticePlanarSquareCumulant4D in
/-- **The clause hUrs FROM the floor.** The floor gives a test quadruple and `δ4 > 0` with
    `δ4 ≤ ‖ursellCumulant4 (the rescaled family at m) T₀‖` at every large rung: the clause of
    the short-distance bundles, in their words. -/
theorem hUrs_of_cubeFieldFourPointFloor
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : CubeFieldFourPointFloorHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (T₀ : Aperanton.ClayMillenniumSpec4D.SeparatedTestQuadruple4D) (δ4 : ℝ),
      0 < δ4 ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        δ4 ≤ ‖Aperanton.ClayMillenniumSpec4D.ursellCumulant4
          (Aperanton.FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F_sc
            (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K)
            (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁)
            β_sc
            (Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F_sc.c_R
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  obtain ⟨T₀, c, him, hnn, hI, hc, hev⟩ := h
  have hs : Continuous F_sc.wilsonPlaq :=
    Aperanton.LatticeGaugeModel4D.continuous_charPlaq G_sc F_sc.rep
  refine ⟨T₀, c * Aperanton.LatticePlanarSquareCumulant4D.quadIntegralProd T₀,
    mul_pos hc hI, ?_⟩
  filter_upwards [hev] with m hm
  exact (ursellCumulant4_latS_centred_aff_lower_bound_of_site_window
    hs (β_sc m)
    (Aperanton.Peristrophe.cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m)
    (Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F_sc.c_R
      (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m)
    (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F_sc.wilsonPlaq)
    (fun y ↦ Aperanton.ContinuumO4Restoration4D.continuous_plaqCubeCellField hs y)
    (fun y v U ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_shift F_sc.wilsonPlaq y v U)
    T₀ him hnn hI hc hm).2.2

open Aperanton.PlanarSquareUrsellAndX3Exclusion4D in
/-- **The floor FROM the unconditioned two-sided box statement.** `FaithfulUVBoxCumulant4Hyp`
    (within a quarter of the free value, the coupling bounded below) gives the floor at the
    planar-square quadruple of its octave, with `c` one half of the free value at the square
    times the fourth power of the floor of the coupling. -/
theorem cubeFieldFourPointFloor_of_faithfulUVBoxCumulant4
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hbox : Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D.FaithfulUVBoxCumulant4Hyp
      L_sc F_sc hℓ M₁ K β_sc) :
    CubeFieldFourPointFloorHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨s₀, g_floor, g_eff, hg, hev⟩ := hbox
  set r₀ : ℝ := Aperanton.UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 20
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀, Aperanton.UVOctaveScales4D.uvOctaveScale]
    positivity
  have hρ : 0 < Aperanton.UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 5120 := by
    unfold Aperanton.UVOctaveScales4D.uvOctaveScale
    positivity
  have hρ_le : Aperanton.UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 5120 ≤ r₀ / 8 := by
    dsimp only [r₀]
    linarith
  have hprops :=
    Aperanton.LatticePlanarSquareCumulant4D.planarSquareBumpQuadruple4D_props hr₀ hρ hρ_le
  have hd_pos : 0 < Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc :=
    lt_of_lt_of_le (by decide : 0 < 3)
      (Aperanton.SimpleLieMatrixReduction4D.three_le_finrank_lieTangent L_sc)
  have hpu1 :=
    planar_square_48_wick_budget_reconciles_ymFreeUrsell4
      hd_pos hr₀
  have hU_pos : 0 < Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
      (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
      (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) := by
    rw [← hpu1.2.2.2.2.2.1]
    have hdR : (0 : ℝ) < (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc : ℝ) :=
      Nat.cast_pos.mpr hd_pos
    have hbud : (0 : ℝ) <
        (Aperanton.PlanarSquareUrsellAndX3Exclusion4D.wickSquare48TotalBudget : ℝ) := by
      rw [hpu1.2.2.2.1]
      norm_num
    positivity
  refine ⟨Aperanton.UVPlanarSquareCumulantDischarge4D.uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀,
    1 / 2 * (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
      (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
      (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * g_floor ^ 4),
    hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.2.2, by positivity, ?_⟩
  filter_upwards [hev] with m ⟨hgm, hxm⟩
  intro x hx
  have hg4_ge : g_floor ^ 4 ≤ (g_eff m) ^ 4 := by
    have h1 : g_floor ^ 4 ≤ |g_eff m| ^ 4 := pow_le_pow_left₀ hg.le hgm 4
    have h2 : |g_eff m| ^ 4 = (g_eff m) ^ 4 := by
      calc |g_eff m| ^ 4 = (|g_eff m| ^ 2) ^ 2 := by ring
        _ = ((g_eff m) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (g_eff m) ^ 4 := by ring
    rwa [h2] at h1
  have hg4_nn : 0 ≤ (g_eff m) ^ 4 := by positivity
  have hvar : |Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc) x -
      Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀)| ≤
      1 / 4 * Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) :=
    Aperanton.UVPlanarSquareCumulantDischarge4D.ymFreeUrsell4_uvPlanarSquare_rel_variation
      L_sc hℓ s₀ hx
  have hW := half_floor_of_quarter_window hg4_nn (hxm x hx) hvar
  have hc : 1 / 2 * (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * g_floor ^ 4) ≤
      1 / 2 * (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * (g_eff m) ^ 4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg4_ge hU_pos.le) (by norm_num)
  exact hc.trans hW

/-- **The floor FROM S4.** On a schedule that tends to infinity the fourth named statement
    gives the floor: S4 is at least as strong. -/
theorem cubeFieldFourPointFloor_of_condPlanarSquareBox
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hβ_top : Filter.Tendsto β_sc Filter.atTop Filter.atTop)
    (hcond : Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.SpanningCutSetCondPlanarSquareBoxHyp
      L_sc F_sc hℓ M₁ K β_sc) :
    CubeFieldFourPointFloorHyp F_sc ℓ_conf M₁ K β_sc :=
  cubeFieldFourPointFloor_of_faithfulUVBoxCumulant4 L_sc F_sc hℓ M₁ K β_sc
    (Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.faithfulUVBoxCumulant4_of_spanningCutSet_condBox
      L_sc F_sc hℓ M₁ K hβ_top hcond)

set_option maxHeartbeats 1000000 in
-- a long statement (seven hypotheses written in full): the default limit is raised for it
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D in
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D in
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D in
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D in
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D in
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D in
open Aperanton.UVTwistedStapledTwoLoopIncrement4D in
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D in
/-- **THE FINISH LINE WITH THE FLOOR IN THE PLACE OF S4.** For a simply connected compact
    connected simple Lie group whose carrier is faithful: FROM S1 (the sandwich above `β_uv`),
    S2 as one inequality on one box with the two size conditions, hmgf (S3), S5, S6 at every
    read schedule, S7 in its two forms, and the floor of the four-point cumulant of the cube
    field at every read schedule that tends to infinity: the four finish-line structures are
    inhabited. -/
theorem clayComplete4D_of_uvSandwich_fourPointFloor_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤
          Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor)
    (hanchor_c1 :
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
          Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        β_uv C_rem)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
          1 ≤ R →
          (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          Aperanton.LatticeGaugeModel4D.ymExpect4D G
            (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
              hfaith).wilsonPlaq
            (β_sc m)
            (Aperanton.Peristrophe.cube4
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
            (Set.indicator
              (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D
                (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
                ε₀ (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                      hfaith).c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                  |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G
                    (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                      hfaith).wilsonPlaq
                    (β_sc m) (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
                    (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField
                      (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                        hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hFloor : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Filter.Tendsto β_sc Filter.atTop Filter.atTop →
      CubeFieldFourPointFloorHyp
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D.SpanningCutSetFiniteModeO4MidpointHyp
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ}
      (F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Filter.Tendsto K Filter.atTop Filter.atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Filter.Tendsto δβ_G Filter.atTop (nhds 0) →
        (∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
            hfaith).wilsonPlaq
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross δβ_G m)
          (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp
          L
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
          F_faith ℓ_conf M₁ K
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Filter.Tendsto K Filter.atTop Filter.atTop →
      (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp
        L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀)) :
    Nonempty (Aperanton.ClayMillenniumSpec4D.GroundedYangMills4D G L) ∧
    Nonempty (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F,
      Nonempty (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteFaithfulYangMills4D G
        F_faith)) ∧
    Nonempty (Aperanton.CorrelatorAsymptoticFreedomTarget4D.ClayCompleteCorrelatorYangMills4D
      G L) := by
  set F_sc := Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq := rfl
  have hcR : F_sc.c_R = Aperanton.SimpleLieKillingCasimir4D.killingRatio L := rfl
  obtain ⟨_, hunb, _, _⟩ :=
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
            (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F_sc
              β_sc₁ δβ_sc₁ m)
            (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp
          L F_sc ℓ_conf M₁ K
          (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F_sc
            β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Filter.Tendsto
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F_sc
          β_sc₁ δβ_sc₁) Filter.atTop Filter.atTop :=
      (Aperanton.UVTwistedStapledTwoLoopIncrement4D.faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop
        L F_sc hM₁ hβ₁ hδ₁).1
    have hread :
        Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
          L F_sc M₀ M₁
          (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F_sc
            β_sc₁ δβ_sc₁) :=
      coldReadSchedule_of_cold_twoLoop
        L F_sc M₀ hβ₁ hδ₁ hδ0 hcold
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F_sc
          β_sc₁ δβ_sc₁) hK_top hread
    obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
      hUrs_of_cubeFieldFourPointFloor F_sc ℓ_conf M₁ K _
        (hFloor (M₁ := M₁) K _ hK_top hread hβ_top)
    have hmid :=
      hmid_uvWindow_of_spanningCutSet_finiteModeO4
        F_sc hℓ M₁ K hβ_top (hmidHyp (M₁ := M₁) K _ hK_top hread)
    obtain ⟨_, Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
      hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid
        L F_sc hplaq hℓ M₁ K hβ_top (hmatchHyp (M₁ := M₁) K _ hK_top hread)
    exact (uvWindowSpanningCutSet_and_goodEvent_of_clauses
      L F_sc hplaq hcR hβ_top hC₀ hMm huv huv1 hε₀ hmgf' hmid hΛ hcont hmdl_eq hmatch
      hδ4 hUrs).2.2
  have hlayer3B_cf :
      Aperanton.IdentityCoverClusterDischarge4D.Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp
        L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass
      L F_sc hplaq hcR hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.clayComplete4D_of_uv_coldTilt_twoLoop_sandwich
      L F_sc hplaq hcR hℓ hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand hlayer2A_span
      hlayer3B_cf
  have hread_lc :
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F_sc M₀ M₀
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀) :=
    Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.coldReadSchedule_lastCold
      L F_sc M₀
  have hβ_lc : Filter.Tendsto
      (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀) Filter.atTop Filter.atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule
      G L hM₀).mp hunb
  have hcorr : Nonempty
      (Aperanton.CorrelatorAsymptoticFreedomTarget4D.ClayCompleteCorrelatorYangMills4D G L) := by
    refine clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_freeBaseTower3B
      L hfaith F_sc hℓ hM₀
      (fun {B} hB ↦
        (unboundedCold_iff_frequent_compact_ceiling_step
          G L hM₀).mp hunb hB)
      (fun K hK_top hKm ↦ ?_)
      (fun K hK_top hKm ↦ hfb3B_lc K hK_top hKm)
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₀) K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀) hK_top hread_lc
    obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
      hUrs_of_cubeFieldFourPointFloor F_sc ℓ_conf M₀ K _
        (hFloor (M₁ := M₀) K _ hK_top hread_lc hβ_lc)
    have hmid :=
      hmid_uvWindow_of_spanningCutSet_finiteModeO4
        F_sc hℓ M₀ K hβ_lc (hmidHyp (M₁ := M₀) K _ hK_top hread_lc)
    obtain ⟨c_AF, Λ_YM, mdl₂, hc_AF, hΛ, hcont, hmdl_eq, hmatch⟩ :=
      Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.hmatch_uvWindow_of_spanningCutSet_logSubgrid
        L F_sc hplaq hℓ M₀ K hβ_lc (hmatchHyp (M₁ := M₀) K _ hK_top hread_lc)
    exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, c_AF, Λ_YM, mdl₂, T₀, δ4,
      hC₀, hMm, huv, huv1, hε₀, hc_AF, hΛ, hδ4,
      hmgf', hmid, hcont, hmdl_eq, hmatch, hUrs⟩
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

end Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
