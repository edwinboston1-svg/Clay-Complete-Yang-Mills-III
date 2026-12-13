/-
  Aperanton.FinishLineFromRungTermsOfThePyramid4D
  The finish line with its third statement in the form of the rung terms. Along the schedules
  that root 961's weld reads: a ladder at every radius of the short-distance window above a
  fixed one, the telescope of the pyramid's centred mean into rung terms, and the bounds of
  the conditional exponential moments of the rung terms. From these, the two ladder bounds
  that root 965 asks, and through root 966 the four finish-line structures. The radius
  relations of the ladder are root 966's; root 953's pair of relations is put on its bed.
-/
import Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D

/-!
# The finish line from the rung terms of the pyramid

## What it binds

Wilson's expectation `ymExpect4D` on the cubes of the two-loop torus tower along the read
schedules of root 961 (`ColdReadSchedule`), the ladder's expectation `iterTowerExpect4D`, the
conditional mean over the pyramid `pyrCondExpect` of the cell field, the conditional mean
over a set of the ladder's links `trajCondExpect`, root 965's cutoff `bottleneckSpanBump4D`,
root 966's theorem from the telescope to the two ladder bounds and its weld of the four
finish-line structures `GroundedYangMills4D`, `ClayCompleteYangMills4D`,
`ClayCompleteFaithfulYangMills4D`, `ClayCompleteCorrelatorYangMills4D`.

## What the module proves

* `FRT1` (`strict_rung_relations_pin_base_radius`, `no_strict_ladder_of_capped_base_radius`,
  `exists_ladder_shape_at_every_radius`). THE RADIUS RELATIONS OF THE LADDER ON THEIR BED.
  Root 953's pair, `2 ^ (r + 1) * (R' + 1) ≤ R + 1` and `R ≤ 2 ^ (r + 1) * (R' + 1)`, leaves at
  every radius `R = 4 k + 1` exactly one ladder: one rung over the base radius `2 k`. So with
  the base radius capped at `R_cap < 2 k` that pair has no ladder at `R = 4 k + 1`. Root 966's
  pair, `2 ^ (r + 1) * (R' + 1) ≤ R + 1` and `R ≤ 2 ^ (r + 1) * (R' + 2)`, has a ladder at
  every radius above `2 (M_base + 1)` with the base radius between `M_base` and
  `2 M_base + 1`.
* `FRT2` (`RungTermsUVWindowHyp`, `largeRadius_pyramid_bounds_of_rungTerms`). S3′ AT ONE
  SCHEDULE, AND THE TWO LADDER BOUNDS FROM IT. `RungTermsUVWindowHyp` asks constants
  `C_ann₀ ≥ 1`, `C_step ≥ 0`, `0 ≤ ρ_pad ≤ 1 / 32`, `0 < δ_uv ≤ 1`, `ε₀ > 0`, `R_small` with
  `2 R_small ^ 4 / c_R ≤ C_ann₀` and `M_base`, and, eventually along the schedule, for every
  radius `R > R_small` of the window: a ladder of `r + 1` rungs over a coarse cube with base
  radius `R' ≤ 2 M_base + 1` in root 966's relations, nested sets `Q` of the ladder's links,
  and rung terms `d j` (`j < r + 1`) that are continuous, do not read `Q j`, sum to the
  centred mean of the cell field over the pyramid, and whose conditional means over
  `Q (j + 1)` of `exp (± a d j)`, `a = (c_R C_ann₀)⁻¹ R ^ 4`, are at most
  `exp (a C_step (1 / 16) ^ (r + 1 - j) ρ_pad ^ (j + 1))` at every coarsest field and every
  configuration of the other links; the cutoff `bottleneckSpanBump4D` at the top of the
  ladder does not read `Q (r + 1)`. FROM it: the hypothesis `hpyr_large` of root 965's
  theorem, with the two ladder bounds at `exp (C_step (2 M_base + 3) ^ 4 / (c_R C_ann₀))`.
* `FRT3` (`RungTermsAlongReadSchedulesHyp`,
  `clayComplete4D_of_rungTerms_and_named_statements`). THE WELD WITH S3′. For a simply
  connected compact connected simple Lie group whose carrier is faithful: FROM S1 (root 942's
  sandwich above `β_uv`), the inequality of S2 on one box, S3′ (`RungTermsUVWindowHyp` at
  every read schedule), S4, S5, S6 at every read schedule, and S7 at every two-loop schedule
  of the group whose dyadic boxes are cold and at the last cold schedule: the four
  finish-line structures are inhabited.

## How it meets the other roots

Root 961's weld takes the clause hmgf on the spanning-cut-set event of each radius. Root 965
reaches the same place of the short-distance bundle with a family of good events FROM the
two ladder bounds `hpyr_large`, and root 966 welds the finish line on `hpyr_large`. `FRT2` is
the step before it: the two ladder bounds FROM the rung terms, by root 966's all-radius
form of root 953's telescope. `FRT3` is root 966's weld composed with `FRT2`. `FRT1` records
why the relations are root 966's: with root 953's pair and one constant for every radius
(a capped base radius) the statement has no ladder at the radii `4 k + 1`.

## Its strength

`FRT1` has no hypothesis beyond the relations it names. `FRT2` takes `RungTermsUVWindowHyp`;
`FRT3` takes S1, the inequality of S2, S3′, S4, S5, S6, S7; no statement of the module derives
one of them. The list of `FRT3` is root 961's list with hmgf replaced by S3′.

## The domain of the theorems

`FRT1`: natural numbers; `M_base ≥ 1`, `R > 2 (M_base + 1)` for the last statement. `FRT2`:
every compact second countable Hausdorff group with a faithful carrier, every schedule.
`FRT3`: simply connected compact connected simple Lie groups whose carrier is faithful,
`ℓ_conf > 0`, base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.FinishLineFromRungTermsOfThePyramid4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D

noncomputable section

/-! ## Section 1 (`FRT1`). The radius relations of the ladder on their bed -/

/-- **`FRT1` (`strict_rung_relations_pin_base_radius`).** ROOT 953'S PAIR OF RADIUS RELATIONS
    LEAVES ONE LADDER AT THE RADII `4 k + 1`: from `2 ^ (r + 1) * (R' + 1) ≤ R + 1` and
    `R ≤ 2 ^ (r + 1) * (R' + 1)` at `R = 4 k + 1`, the ladder has one rung (`r = 0`) and the
    base radius is `2 k`. -/
theorem strict_rung_relations_pin_base_radius {k r R' : ℕ}
    (hlo : 2 ^ (r + 1) * (R' + 1) ≤ (4 * k + 1) + 1)
    (hhi : 4 * k + 1 ≤ 2 ^ (r + 1) * (R' + 1)) :
    r = 0 ∧ R' = 2 * k := by
  have hr : r = 0 := by
    by_contra hne
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have h4 : 2 ^ (r' + 1 + 1) * (R' + 1) = 4 * (2 ^ r' * (R' + 1)) := by ring
    rw [h4] at hlo hhi
    generalize 2 ^ r' * (R' + 1) = t at hlo hhi
    omega
  subst hr
  have h2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
  rw [h2] at hlo hhi
  exact ⟨rfl, by omega⟩

/-- **`FRT1` (`no_strict_ladder_of_capped_base_radius`).** With the base radius capped at
    `R_cap < 2 k`, root 953's pair of radius relations has no ladder at the radius
    `4 k + 1`. -/
theorem no_strict_ladder_of_capped_base_radius {k R_cap : ℕ} (hcap : R_cap < 2 * k) :
    ¬ ∃ r R' : ℕ, R' ≤ R_cap ∧ 2 ^ (r + 1) * (R' + 1) ≤ (4 * k + 1) + 1 ∧
      4 * k + 1 ≤ 2 ^ (r + 1) * (R' + 1) := by
  rintro ⟨r, R', hR', hlo, hhi⟩
  have h := (strict_rung_relations_pin_base_radius hlo hhi).2
  omega

/-- **`FRT1` (`exists_ladder_shape_at_every_radius`).** Root 966's pair of radius relations
    has a ladder at every radius above `2 (M_base + 1)`, with the base radius between `M_base`
    and `2 M_base + 1`. -/
theorem exists_ladder_shape_at_every_radius {M_base R : ℕ} (hMb : 1 ≤ M_base)
    (hR : 2 * (M_base + 1) < R) :
    ∃ r R' : ℕ, M_base ≤ R' ∧ R' ≤ 2 * M_base + 1 ∧
      2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧ R ≤ 2 ^ (r + 1) * (R' + 2) := by
  obtain ⟨hlo, hhi, hρ_lo, hρ_hi, _⟩ := dyadicRadix_pyramid_bounds_and_scaleBox hMb hR
  exact ⟨dyadicRadixPyrHeight M_base R, dyadicRadixCoarseRadius M_base R, hlo, hhi, hρ_lo,
    Nat.le_of_lt (Nat.lt_of_succ_lt hρ_hi)⟩

/-! ## Section 2 (`FRT2`). S3′ at one schedule, and the two ladder bounds from it -/

/-- **`FRT2` (`RungTermsUVWindowHyp`).** S3′ AT ONE SCHEDULE: eventually along the schedule,
    for every radius of the short-distance window above `R_small`, a ladder in root 966's
    radius relations with base radius at most `2 M_base + 1`, the telescope of the pyramid's
    centred mean of the cell field into rung terms `d j` along nested sets `Q` of the ladder's
    links, and the bounds of the conditional exponential moments of the rung terms. -/
def RungTermsUVWindowHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ C_step ρ_pad δ_uv ε₀ : ℝ) (R_small M_base : ℕ),
    1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
    0 ≤ C_step ∧ 0 ≤ ρ_pad ∧ ρ_pad ≤ 1 / 32 ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m))
        (Q : ℕ → TrajLink4D (cube4 M_c) (r + 1) → Prop) (_ : ∀ k, DecidablePred (Q k))
        (d : ℕ → (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        R ≤ 2 ^ (r + 1) * (R' + 2) ∧
        R' ≤ 2 * M_base + 1 ∧
        (∀ k : ℕ, ∀ q : TrajLink4D (cube4 M_c) (r + 1), Q k q → Q (k + 1) q) ∧
        (∀ j < r + 1, Continuous (d j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
          d j (V, ω₁) = d j (V, ω₂)) ∧
        (∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₁)))) =
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₂))))) ∧
        (∀ p : (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U)) p.1 p.2 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq) =
          ∑ j ∈ Finset.range (r + 1), d j p) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
            (fun ω' ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω ≤
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)))) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
            (fun ω' ↦ Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω ≤
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))))

/-- **`FRT2` (`largeRadius_pyramid_bounds_of_rungTerms`).** THE TWO LADDER BOUNDS FROM THE RUNG
    TERMS: `RungTermsUVWindowHyp` gives the hypothesis `hpyr_large` of root 965's theorem
    (constants, and eventually, at every radius of the window above `R_small`, a ladder on
    which the two exponential moments of the cutoff times `exp (± a (pyramid mean - mean))`
    are at most `M₁_pyr`), with `M₁_pyr = exp (C_step (2 M_base + 3) ^ 4 / (c_R C_ann₀))`. -/
theorem largeRadius_pyramid_bounds_of_rungTerms
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (C_ann₀ M₁_pyr δ_uv ε₀ : ℝ) (R_small : ℕ),
      1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
      0 ≤ M₁_pyr ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
          (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
          2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
          iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
                (castCfg h (towerTopConfig (r + 1) tr)) *
              Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
          iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
                (castCfg h (towerTopConfig (r + 1) tr)) *
              Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr := by
  obtain ⟨C_ann₀, C_step, ρ_pad, δ_uv, ε₀, R_small, M_base, hC₀, hC_small, hC, hρ0, hρ32,
    huv_pos, huv_le1, hε₀, hev⟩ := hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  refine ⟨C_ann₀,
    Real.exp (C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (F_sc.c_R * C_ann₀)), δ_uv, ε₀,
    R_small, hC₀, hC_small, (Real.exp_pos _).le, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hρ_hi, hRp, hQ, hd_cont, hd_off,
    hχ_off, htel, hstep_pos, hstep_neg⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  have hR1 : 1 ≤ R := by omega
  obtain ⟨hχ_c, hχ_bd, hχ_ext, _, _⟩ :=
    bottleneckSpanBump4D_laws F_sc hε₀ (twoLoopTorusSide M₁ K m) R
  have hψ0 : Continuous (plaqCubeCellField F_sc.wilsonPlaq
      (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := continuous_plaqCubeCellField hs 0
  -- a bound of the centred ball mean: root 966's theorem asks one for its third conclusion;
  -- the two ladder bounds read here do not depend on it
  have hball_c : Continuous
      (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
        ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
            (plaqCubeCellField F_sc.wilsonPlaq 0) U -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)) :=
    (continuous_ballCondExpect G_sc hs (β_sc m) (twoLoopTorusSide M₁ K m) R 0 hψ0).2.sub
      continuous_const
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hball_c.continuousOn
  have hB' : ∀ U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc,
      |ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
            (plaqCubeCellField F_sc.wilsonPlaq 0) U -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤ B := fun U ↦ by
    have h := hB U (Set.mem_univ U)
    rwa [Real.norm_eq_abs] at h
  have hall := allRadius_multiRung_pyramid_annulusCondCentred_mgf G_sc hs aSeq (β_sc m)
    (M_base := M_base) hsc hR1 hρ_lo hρ_hi hRp (ψ := plaqCubeCellField F_sc.wilsonPlaq) hψ0
    hcR_pos hC_pos hC hρ0 hρ32 hB' hχ_c (fun U ↦ (hχ_bd U).1) (fun U ↦ (hχ_bd U).2) hχ_ext
    Q hQ d hd_cont hd_off hχ_off htel hstep_pos hstep_neg
  exact ⟨M_c, r, R', hMc_nz, aSeq, hsc, hρ_lo, hall.1, hall.2.1⟩

/-! ## Section 3 (`FRT3`). The weld with S3′ -/

/-- **`FRT3` (`RungTermsAlongReadSchedulesHyp`).** S3′: `RungTermsUVWindowHyp` at every
    schedule that root 961's weld reads, for every torus exponent that tends to infinity. -/
def RungTermsAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    RungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc

/-- **`FRT3` (`clayComplete4D_of_rungTerms_and_named_statements`).** THE WELD OF THE FOUR
    STRUCTURES WITH S3 IN THE FORM OF THE RUNG TERMS. For a simply connected compact connected
    simple Lie group whose carrier is faithful: from S1 (root 942's sandwich above `β_uv`),
    S2 as one inequality on one box, S3′ (the rung terms at every read schedule), S4, S5, S6
    at every read schedule, and S7 at every two-loop schedule of the group whose dyadic boxes
    are cold and at the last cold schedule: the four finish-line structures are inhabited. -/
theorem clayComplete4D_of_rungTerms_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hrung :
      RungTermsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  unfold RungTermsAlongReadSchedulesHyp at hrung
  refine clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules L hfaith hℓ
    hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand ?_ hUrsHyp hmidHyp hmatchHyp hfb3B_tl
    hfb3B_lc
  intro M₁ _ K β_sc hK_top hread
  exact largeRadius_pyramid_bounds_of_rungTerms _ (hrung (M₁ := M₁) K β_sc hK_top hread)

end

end Aperanton.FinishLineFromRungTermsOfThePyramid4D
