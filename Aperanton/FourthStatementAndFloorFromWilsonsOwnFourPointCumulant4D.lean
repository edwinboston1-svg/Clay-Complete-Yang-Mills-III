/-
  Aperanton.FourthStatementAndFloorFromWilsonsOwnFourPointCumulant4D
  Two tools on Wilson's own four-point cumulant: the fourth statement from the same two-sided
  statement without the conditioning event, and the floor of the new finish line from a coupling
  window and a one-sided remainder beyond tree level.
-/
import Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D

set_option linter.style.header false

/-!
THE FOURTH STATEMENT AND THE FLOOR FROM WILSON'S OWN FOUR-POINT CUMULANT

WHAT IT BINDS. Wilson's expectation `ymExpect4D` through `connSiteCumulant4` of the cell field
`plaqCubeCellField` with the canonical cube scale on the two-loop torus tower; the conditioned
cumulant `condSiteCumulant4Good4D` on the spanning-cut-set event; the fourth named statement
`SpanningCutSetCondPlanarSquareBoxHyp`; the floor `CubeFieldFourPointFloorHyp` of root 1224,
whose module this one reads.

WHAT THE MODULE PROVES.
(1) `condPlanarSquareBox_of_unconditioned_box`: on a schedule that tends to infinity, S4 FROM
    the same two-sided statement on Wilson's own cumulant with a tolerance `θ < 1/8` in the
    place of `1/8`. The event of S4 is taken at the threshold 1 and the excision of root 933
    is used in the reverse direction: the conditioning of S4 carries no content beyond the
    margin `1/8 - θ`.
(2) `cubeFieldFourPointFloor_of_treeLevel_lower_remainder`: the floor FROM a window
    `g_lo ≤ g m ≤ g_hi` of a coupling and a ONE-SIDED remainder beyond tree level on Wilson's
    own cumulant, `U₄(x) g⁴ - C g⁶ ≤ Z_m⁴ u₄`, with `C g_hi² ≤ U₄(square) / 2`.

ITS STRENGTH. Both theorems take their statement about the cumulant as a hypothesis; neither
derives it. (1) is a change of form of S4. (2) is the twin of root 1145 for the floor: the
tolerance one half in the place of one eighth, a lower bound in the place of a two-sided one,
and no event.

THE DOMAIN. Compact connected simple groups with a faithful carrier, `ℓ_conf > 0`, base side
`M₁ ≠ 0`; (1) along schedules that tend to infinity, (2) along every schedule.
-/

namespace Aperanton.FourthStatementAndFloorFromWilsonsOwnFourPointCumulant4D

/-- A bound of `Z |a - b|` is a bound of `|Z b - Z a|` for `Z ≥ 0`. -/
theorem scaled_abs_diff_le {Z a b ε η : ℝ} (hZ : 0 ≤ Z) (h : Z * |a - b| ≤ ε) (hε : ε ≤ η) :
    |Z * b - Z * a| ≤ η := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hZ, abs_sub_comm]
  exact h.trans hε

/-- The triangle step of the reverse excision. -/
theorem within_eighth_of_excision {A B Fv U θ η g4 : ℝ} (h1 : |A - B| ≤ η)
    (h2 : |B - Fv| ≤ θ * (U * g4)) (h3 : η ≤ (1 / 8 - θ) * (U * g4)) :
    |A - Fv| ≤ 1 / 8 * (U * g4) := by
  have htri := abs_add_le (A - B) (B - Fv)
  rw [sub_add_sub_cancel] at htri
  have e : (1 / 8 - θ) * (U * g4) = 1 / 8 * (U * g4) - θ * (U * g4) := by ring
  rw [e] at h3
  linarith

/-- The scalar step of the floor from a one-sided remainder beyond tree level. -/
theorem quarter_floor_of_lower_remainder {W u U C g g_lo g_hi : ℝ}
    (hC0 : 0 ≤ C) (hlo : 0 < g_lo) (hg1 : g_lo ≤ g) (hg2 : g ≤ g_hi)
    (hC : C * g_hi ^ 2 ≤ 1 / 2 * U) (hv : |u - U| ≤ 1 / 4 * U)
    (hrem : u * g ^ 4 - C * g ^ 6 ≤ W) :
    1 / 4 * (U * g_lo ^ 4) ≤ W := by
  have hg0 : 0 < g := lt_of_lt_of_le hlo hg1
  have h4 : 0 ≤ g ^ 4 := by positivity
  have h2 : g ^ 2 ≤ g_hi ^ 2 := pow_le_pow_left₀ hg0.le hg2 2
  have hCg : C * g ^ 6 ≤ 1 / 2 * (U * g ^ 4) := by
    calc C * g ^ 6 = (C * g ^ 2) * g ^ 4 := by ring
      _ ≤ (C * g_hi ^ 2) * g ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) h4
      _ ≤ (1 / 2 * U) * g ^ 4 := mul_le_mul_of_nonneg_right hC h4
      _ = 1 / 2 * (U * g ^ 4) := by ring
  rw [abs_le] at hv
  obtain ⟨hva, hvb⟩ := hv
  have hU0 : 0 ≤ U := by linarith
  have hu : 3 / 4 * (U * g ^ 4) ≤ u * g ^ 4 := by
    have h := mul_le_mul_of_nonneg_right (show 3 / 4 * U ≤ u by linarith) h4
    have e : 3 / 4 * U * g ^ 4 = 3 / 4 * (U * g ^ 4) := by ring
    rw [e] at h
    exact h
  have hgl : g_lo ^ 4 ≤ g ^ 4 := pow_le_pow_left₀ hlo.le hg1 4
  have hUg : U * g_lo ^ 4 ≤ U * g ^ 4 := mul_le_mul_of_nonneg_left hgl hU0
  linarith

open Aperanton.PlanarSquareUrsellAndX3Exclusion4D in
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D in
/-- **S4 FROM Wilson's own cumulant.** On a schedule that tends to infinity, the two-sided
    planar-square statement on the unconditioned cumulant with a tolerance `θ < 1/8` gives the
    fourth named statement, with the event at the threshold 1. -/
theorem condPlanarSquareBox_of_unconditioned_box
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hβ_top : Filter.Tendsto β_sc Filter.atTop Filter.atTop)
    (h : ∃ (s₀ : ℕ) (θ g_floor : ℝ) (g_eff : ℕ → ℝ),
      θ < 1 / 8 ∧ 0 < g_floor ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        g_floor ≤ |g_eff m| ∧
        ∀ x : Aperanton.ClayYangMillsDefs.SpacetimeN 4,
          (∀ i : Fin 4,
            (Aperanton.UVPlanarSquareCumulantDischarge4D.uvPlanarSquareQuadruple4D
              ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
          |Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F_sc.c_R
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m ^ 4 *
              Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4 G_sc F_sc.wilsonPlaq
                (β_sc m)
                (Aperanton.Peristrophe.cube4
                  (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
                (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F_sc.wilsonPlaq)
                (fun i ↦ Aperanton.Peristrophe.idxSite
                  (Aperanton.Peristrophe.cube4
                    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
                  (Aperanton.Peristrophe.cellIdx
                    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
            Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
              (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          θ * (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
              (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
              (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D
                (Aperanton.UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.SpanningCutSetCondPlanarSquareBoxHyp
      L_sc F_sc hℓ M₁ K β_sc := by
  obtain ⟨s₀, θ, g_floor, g_eff, hθ, hg, hev⟩ := h
  obtain ⟨ε_exc, _, hε_zero, hev_exc⟩ :=
    spanningCutSet_rescaled_cumulant4_excision_tendsto_zero
      (M₁ := M₁) F_sc hℓ (one_pos : (0 : ℝ) < 1) K hβ_top
  set r₀ : ℝ := Aperanton.UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 20
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀, Aperanton.UVOctaveScales4D.uvOctaveScale]
    positivity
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
  have hθ' : 0 < 1 / 8 - θ := sub_pos.mpr hθ
  have hη_pos : 0 < (1 / 8 - θ) *
      (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * g_floor ^ 4) :=
    mul_pos hθ' (mul_pos hU_pos (pow_pos hg 4))
  refine ⟨s₀, 1, g_floor, g_eff, one_pos, hg, ?_⟩
  filter_upwards [hev, hev_exc, hε_zero.eventually (Iic_mem_nhds hη_pos)]
    with m ⟨hgm, hxm⟩ ⟨_, hexc_m⟩ hε_mem
  refine ⟨hgm, fun x hx ↦ ?_⟩
  have hε_le : ε_exc m ≤ (1 / 8 - θ) *
      (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * g_floor ^ 4) := hε_mem
  have hg4_ge : g_floor ^ 4 ≤ (g_eff m) ^ 4 := by
    have h1 : g_floor ^ 4 ≤ |g_eff m| ^ 4 := pow_le_pow_left₀ hg.le hgm 4
    have h2 : |g_eff m| ^ 4 = (g_eff m) ^ 4 := by
      calc |g_eff m| ^ 4 = (|g_eff m| ^ 2) ^ 2 := by ring
        _ = ((g_eff m) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (g_eff m) ^ 4 := by ring
    rwa [h2] at h1
  have hZ4_nn : 0 ≤ Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F_sc.c_R
      (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m ^ 4 := by positivity
  have hmargin : (1 / 8 - θ) *
      (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * g_floor ^ 4) ≤
      (1 / 8 - θ) *
      (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * (g_eff m) ^ 4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg4_ge hU_pos.le) hθ'.le
  exact within_eighth_of_excision
    (scaled_abs_diff_le hZ4_nn
      (hexc_m (fun i ↦ Aperanton.Peristrophe.idxSite
        (Aperanton.Peristrophe.cube4
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
        (Aperanton.Peristrophe.cellIdx
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m) 4 x i)))
      (hε_le.trans hmargin))
    (hxm x hx) le_rfl

open Aperanton.PlanarSquareUrsellAndX3Exclusion4D in
/-- **The floor FROM a one-sided remainder beyond tree level.** A window `g_lo ≤ g m ≤ g_hi`
    with `0 < g_lo`, and on the support of the planar-square quadruple of the octave `s₀` the
    lower bound `U₄(x) (g m)⁴ - C (g m)⁶ ≤ Z_m⁴ u₄` on Wilson's own cumulant, with
    `C g_hi² ≤ U₄(square) / 2`, give the floor with `c = U₄(square) g_lo⁴ / 4`. -/
theorem cubeFieldFourPointFloor_of_treeLevel_lower_remainder
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (s₀ : ℕ) {g_lo g_hi C : ℝ} (g : ℕ → ℝ)
    (hlo : 0 < g_lo) (hC0 : 0 ≤ C)
    (hwin : ∀ᶠ m : ℕ in Filter.atTop, g_lo ≤ g m ∧ g m ≤ g_hi)
    (hC : C * g_hi ^ 2 ≤ (1 / 2 : ℝ) *
      Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
        (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D
          (Aperanton.UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 20)))
    (hrem : ∀ᶠ m : ℕ in Filter.atTop, ∀ x : Aperanton.ClayYangMillsDefs.SpacetimeN 4,
      (∀ i : Fin 4,
        (Aperanton.UVPlanarSquareCumulantDischarge4D.uvPlanarSquareQuadruple4D
          ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
      Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
          (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc) x * (g m) ^ 4 -
        C * (g m) ^ 6 ≤
      Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F_sc.c_R
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m ^ 4 *
        Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m)
          (Aperanton.Peristrophe.cube4
            (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F_sc.wilsonPlaq)
          (fun i ↦ Aperanton.Peristrophe.idxSite
            (Aperanton.Peristrophe.cube4
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
            (Aperanton.Peristrophe.cellIdx
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m) 4 x i))) :
    Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D.CubeFieldFourPointFloorHyp
      F_sc ℓ_conf M₁ K β_sc := by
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
    1 / 4 * (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
      (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L_sc)
      (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r₀) * g_lo ^ 4),
    hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.2.2, by positivity, ?_⟩
  filter_upwards [hwin, hrem] with m hw hr
  intro x hx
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
  exact quarter_floor_of_lower_remainder hC0 hlo hw.1 hw.2 hC hvar (hr x hx)

end Aperanton.FourthStatementAndFloorFromWilsonsOwnFourPointCumulant4D
