/-
  Aperanton.FourthStatementIsItsSmallFieldFormAndForcesACumulantFloor4D
  The fourth marked statement and its small-field transfer form are one proposition; and the
  fourth statement forces a positive floor, uniform in the rung, of the rescaled conditioned
  four-point cumulant on the support of the planar-square quadruple.
-/
import Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D

set_option linter.style.header false

/-!
# The fourth statement is its small-field transfer form, and it forces a floor of the cumulant

## What it binds

`SpanningCutSetCondPlanarSquareBoxHyp` (the fourth marked statement),
`SmallFieldGaussianCoarsePlanarSquareTransferHyp` (the form of it that the paper tables beside
it), `condSiteCumulant4Good4D` (the conditioned four-point cumulant on the good event),
`canonicalCubeScale`, `ymFreeUrsell4`, `uvPlanarSquareQuadruple4D`.

## What it proves

* `condBox_iff_smallFieldTransfer`: THE TWO ARE ONE PROPOSITION. With no hypothesis, on every
  schedule: the fourth statement holds if and only if its small-field transfer form holds. The
  two intermediate functions of the transfer form are bound by existential quantifiers and by
  nothing else, so they are taken on the segment from the free value to the cumulant, at one
  quarter and at one half of it (`split_in_three`); the converse is the library's
  `spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer`.
* `condFloor_and_ratio_of_condBox`: WHAT EVERY FILLING OF THE FOURTH STATEMENT MUST EXHIBIT.
  FROM the fourth statement on a schedule: there are an octave `s₀`, a constant `ε₀ > 0` of the
  good event and `c > 0` such that, eventually in the rung `m`, at every point of the support
  of the planar-square quadruple the rescaled conditioned cumulant is at least `c`, and its
  values at two points of the support differ by a factor of at most `11/5`.

## Its domain

Every compact connected simple Lie group datum with a faithful carrier, every `ℓ_conf > 0`,
every base `M₁ ≠ 0`, every `K` and every schedule `β_sc`. No coldness is asked here: both
results are about the fourth statement as it is typed.

## Its strength

Two tools. Neither proves the fourth statement, and the count of the seven does not move. The
first says that the small-field transfer form is no narrower than the fourth statement: a proof
through it must still produce everything the fourth statement asks. The second is a necessary
condition: a schedule along which the rescaled conditioned cumulant has no positive floor on
the support, or varies by more than `11/5` across it, is one on which the fourth statement
fails. The kernel accepted both on 2026-12-11 (the checks `1e5ff32f2206` and
`38c6e57bc674`); the proofs below are those texts.
-/

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D

namespace Aperanton.FourthStatementIsItsSmallFieldFormAndForcesACumulantFloor4D

/-- A number within `U/8` of `F` is reached from `F` in three steps of sizes `U/32`, `U/32` and
    `U/16`, through the points at one quarter and at one half of the way. -/
theorem split_in_three {W F U : ℝ} (h : |W - F| ≤ 1 / 8 * U) :
    |F + (W - F) / 4 - F| ≤ 1 / 32 * U ∧
    |F + (W - F) / 2 - (F + (W - F) / 4)| ≤ 1 / 32 * U ∧
    |W - (F + (W - F) / 2)| ≤ 1 / 16 * U := by
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **The fourth statement and its small-field transfer form are one proposition.** No
    hypothesis; every compact connected simple Lie group datum with a faithful carrier, every
    `ℓ_conf > 0`, every base `M₁ ≠ 0`, every `K` and every schedule. The two intermediate functions
    of the transfer form are taken at one quarter and at one half of the way from the free value
    to the cumulant. -/
theorem condBox_iff_smallFieldTransfer
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc ↔
      SmallFieldGaussianCoarsePlanarSquareTransferHyp L_sc F_sc hℓ M₁ K β_sc := by
  constructor
  · rintro ⟨s₀, ε₀, g_floor, g_eff, hε₀, hg, hev⟩
    refine ⟨s₀, ε₀, g_floor, g_eff,
      (fun m x ↦ ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4 +
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
          ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4) / 4),
      (fun m x ↦ ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4 +
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
          ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4) / 2),
      hε₀, hg, ?_⟩
    filter_upwards [hev] with m hm
    dsimp only at hm ⊢
    refine ⟨hm.1, fun x hx ↦ ?_⟩
    exact split_in_three (hm.2 x hx)
  · exact fun h ↦
      spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer L_sc F_sc hℓ M₁ K β_sc h

/-- From `|W − u A| ≤ (U A)/8` and `|u − U| ≤ U/4` with `A ≥ 0`: `(5/8) U A ≤ W ≤ (11/8) U A`. -/
theorem two_sided {W u U A : ℝ} (hA : 0 ≤ A)
    (h1 : |W - u * A| ≤ 1 / 8 * (U * A)) (hv : |u - U| ≤ 1 / 4 * U) :
    5 / 8 * (U * A) ≤ W ∧ W ≤ 11 / 8 * (U * A) := by
  rw [abs_le] at h1 hv
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨hva, hvb⟩ := hv
  have hlo : 3 / 4 * (U * A) ≤ u * A := by
    have h := mul_le_mul_of_nonneg_right (show 3 / 4 * U ≤ u by linarith) hA
    have e : 3 / 4 * U * A = 3 / 4 * (U * A) := by ring
    rw [e] at h
    exact h
  have hhi : u * A ≤ 5 / 4 * (U * A) := by
    have h := mul_le_mul_of_nonneg_right (show u ≤ 5 / 4 * U by linarith) hA
    have e : 5 / 4 * U * A = 5 / 4 * (U * A) := by ring
    rw [e] at h
    exact h
  exact ⟨by linarith, by linarith⟩

/-- Two numbers between `(5/8) B` and `(11/8) B`: the first is at least any `c ≤ (5/8) B`, and it
    is at most `11/5` of the second. -/
theorem floor_and_ratio {Wx Wy B c : ℝ} (hc : c ≤ 5 / 8 * B)
    (hx : 5 / 8 * B ≤ Wx ∧ Wx ≤ 11 / 8 * B) (hy : 5 / 8 * B ≤ Wy ∧ Wy ≤ 11 / 8 * B) :
    c ≤ Wx ∧ Wx ≤ 11 / 5 * Wy :=
  ⟨by linarith [hx.1], by linarith [hx.2, hy.1]⟩

/-- **What every filling of the fourth statement must exhibit.** FROM the fourth statement on a
    schedule: an octave `s₀`, `ε₀ > 0` and `c > 0` such that, eventually in the rung, the rescaled
    conditioned four-point cumulant is at least `c` at every point of the support of the
    planar-square quadruple, and its values at two points of the support differ by a factor of at
    most `11/5`. Domain: as `condBox_iff_smallFieldTransfer`. -/
theorem condFloor_and_ratio_of_condBox
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc) :
    ∃ (s₀ : ℕ) (ε₀ c : ℝ), 0 < ε₀ ∧ 0 < c ∧
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        c ≤ canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) ∧
        ∀ y : SpacetimeN 4,
          (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (y i) ≠ 0) →
          canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) ≤
          11 / 5 * (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 y i))) := by
  obtain ⟨s₀, ε₀, g_floor, g_eff, hε₀, hg, hev⟩ := h
  set r₀ : ℝ := uvOctaveScale ℓ_conf s₀ / 20
  have hr₀ : 0 < r₀ := by dsimp only [r₀, uvOctaveScale]; positivity
  have hd_pos : 0 < simpleLieDim L_sc :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc)
  have hpu1 := planar_square_48_wick_budget_reconciles_ymFreeUrsell4 hd_pos hr₀
  have hU_pos : 0 < ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) := by
    rw [← hpu1.2.2.2.2.2.1]
    have hdR : (0 : ℝ) < (simpleLieDim L_sc : ℝ) := Nat.cast_pos.mpr hd_pos
    have hbud : (0 : ℝ) < (wickSquare48TotalBudget : ℝ) := by
      rw [hpu1.2.2.2.1]
      norm_num
    positivity
  refine ⟨s₀, ε₀,
    5 / 8 * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * g_floor ^ 4),
    hε₀, by positivity, ?_⟩
  filter_upwards [hev] with m hm
  obtain ⟨hgm, hxm⟩ := hm
  have hg4_ge : g_floor ^ 4 ≤ (g_eff m) ^ 4 := by
    have h1 : g_floor ^ 4 ≤ |g_eff m| ^ 4 := pow_le_pow_left₀ hg.le hgm 4
    have h2 : |g_eff m| ^ 4 = (g_eff m) ^ 4 := by
      calc |g_eff m| ^ 4 = (|g_eff m| ^ 2) ^ 2 := by ring
        _ = ((g_eff m) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (g_eff m) ^ 4 := by ring
    rwa [h2] at h1
  have hg4_nn : 0 ≤ (g_eff m) ^ 4 := by positivity
  have hc : 5 / 8 * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * g_floor ^ 4) ≤
      5 / 8 * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg4_ge hU_pos.le) (by norm_num)
  have key : ∀ z : SpacetimeN 4,
      (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (z i) ≠ 0) →
      5 / 8 * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ≤
        canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
          condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
              (dyadicConfBase M₁ m))
            (plaqCubeCellField F_sc.wilsonPlaq)
            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 z i)) ∧
      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
          condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
              (dyadicConfBase M₁ m))
            (plaqCubeCellField F_sc.wilsonPlaq)
            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 z i)) ≤
        11 / 8 * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
    intro z hz
    have hvar : |ymFreeUrsell4 (simpleLieDim L_sc) z -
        ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀)| ≤
        1 / 4 * ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) :=
      ymFreeUrsell4_uvPlanarSquare_rel_variation L_sc hℓ s₀ hz
    exact two_sided hg4_nn (hxm z hz) hvar
  intro x hx
  exact ⟨(floor_and_ratio hc (key x hx) (key x hx)).1,
    fun y hy ↦ (floor_and_ratio hc (key x hx) (key y hy)).2⟩

end Aperanton.FourthStatementIsItsSmallFieldFormAndForcesACumulantFloor4D
