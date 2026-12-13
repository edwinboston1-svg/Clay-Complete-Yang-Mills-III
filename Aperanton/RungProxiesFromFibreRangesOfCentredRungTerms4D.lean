/-
  Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D
  Hoeffding's bound of a conditional moment of the ladder with a range read on the fibre, and
  the third statement in the form of the ranges of centred rung terms: it gives the form of
  the rung proxies, hence the two ladder bounds and the four finish-line structures.
-/
import Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D

set_option linter.style.header false

/-!
# The rung proxies from the ranges of centred rung terms on their fibres

## What it binds
The conditional mean `trajCondExpect` over a set of the ladder's links, its fibre
`patchTraj P u ω` through a trajectory, the statement `RungProxiesUVWindowHyp` of the rung
proxies with its theorem to the two ladder bounds and its weld of the four finish-line
structures.

## What it proves
* `RFR1` (`trajCondExpect_le_of_fibre_le`). The conditional mean over a set of links is
  monotone in the values of the function ON THE FIBRE through the trajectory: no comparison is
  asked at another exterior.
* `RFR2` (`trajCondExpect_exp_le_of_centred_fibre_range`). HOEFFDING'S BOUND WITH A RANGE READ
  ON THE FIBRE. If the conditional mean of `D` over `P` at the trajectory `ω` is zero and
  `|D| ≤ c` on the fibre through `ω`, then the conditional mean of `exp (t D)` at `ω` is at
  most `exp (t² c² / 2)`. The number `c` may depend on `ω` in any way.
* `RFR3` (`RungRangesUVWindowHyp`, `rungProxiesUVWindow_of_rungRanges`). THE THIRD STATEMENT IN
  THE FORM OF THE RANGES. `RungRangesUVWindowHyp` asks rung terms that telescope the pyramid's
  centred mean and are centred under the conditional mean over `Q (j + 1)`, continuous ranges
  `c j` that do not read `Q (j + 1)` and bound `|d j|` on each fibre of `Q (j + 1)`, and ONE
  NUMBER: a bound `M_W` of the ladder's expectation of the cutoff times
  `exp (2 a² Σ (c j)²)`, `a = (c_R C_ann₀)⁻¹ R ^ 4`. It gives `RungProxiesUVWindowHyp` with the
  proxies `w j = 2 a² (c j)²`.
* `RFR4` (`RungRangesAlongReadSchedulesHyp`, `rungProxiesAlongReadSchedules_of_rungRanges`,
  `clayComplete4D_of_rungRanges_and_named_statements`). The weld of the four finish-line
  structures with the third statement in the form of the ranges.

## How it meets the other roots
The Azuma and Hoeffding chain of the ladder's conditional means takes one bound `c j` of each
increment at every trajectory. Here the range of a rung term is a function of the exterior of
its set of links, and the bound quadratic in the parameter is used as it stands: the passage
to the two ladder bounds is the halving inequality of the module of the rung proxies, and the
dependence on the exterior is collected in the one expectation of the cutoff times
`exp (2 a² Σ (c j)²)`.

## Its strength
`RFR1` and `RFR2` take no named hypothesis. `RFR3` and `RFR4` take the ranges and the number
`M_W` as hypotheses; no statement of the module derives them. The count read from the finish
line of the named statements stays seven.

## The domain of the theorems
`RFR1`, `RFR2`: every compact second-countable Hausdorff group, every continuous plaquette
function, every box, height and set of links. `RFR3`: every such group with a faithful
carrier, every schedule. `RFR4`: simply connected compact connected simple Lie groups whose
carrier is faithful, `ℓ_conf > 0`, base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D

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
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D

noncomputable section

/-! ## Section 1 (`RFR1`, `RFR2`). The conditional mean on one fibre -/

/-- **`RFR1` (`trajCondExpect_le_of_fibre_le`).** The conditional mean over a set of links is
    monotone in the values of the function on the fibre through the trajectory. -/
theorem trajCondExpect_le_of_fibre_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ₁ Ψ₂ : (TrajLink4D Nc r → G) → ℝ} (h₁ : Continuous Ψ₁) (h₂ : Continuous Ψ₂)
    (ω : TrajLink4D Nc r → G)
    (hle : ∀ u_in : Subtype P → G, Ψ₁ (patchTraj P u_in ω) ≤ Ψ₂ (patchTraj P u_in ω)) :
    trajCondExpect G s aSeq β₀ Nc r P Ψ₁ V ω ≤ trajCondExpect G s aSeq β₀ Nc r P Ψ₂ V ω := by
  unfold trajCondExpect
  refine div_le_div_of_nonneg_right ?_ (trajCondPartition_pos G hs aSeq β₀ Nc r P V ω).le
  exact integral_mono (integrable_trajCond_integrand G hs aSeq β₀ Nc r P V h₁ ω)
    (integrable_trajCond_integrand G hs aSeq β₀ Nc r P V h₂ ω)
    (fun u_in ↦ mul_le_mul_of_nonneg_left (hle u_in)
      (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V _).le)

/-- **`RFR2` (`trajCondExpect_exp_le_of_centred_fibre_range`).** HOEFFDING'S BOUND WITH A RANGE
    READ ON THE FIBRE: if the conditional mean of `D` at `ω` is zero and `|D| ≤ c` on the fibre
    through `ω`, the conditional mean of `exp (t D)` at `ω` is at most `exp (t² c² / 2)`. -/
theorem trajCondExpect_exp_le_of_centred_fibre_range
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {D : (TrajLink4D Nc r → G) → ℝ} (hD : Continuous D) (ω : TrajLink4D Nc r → G)
    (hcen : trajCondExpect G s aSeq β₀ Nc r P D V ω = 0) {c : ℝ}
    (hb : ∀ u_in : Subtype P → G, |D (patchTraj P u_in ω)| ≤ c) (t : ℝ) :
    trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (t * D ω')) V ω ≤
      Real.exp (t ^ 2 * c ^ 2 / 2) := by
  have hexp_c : Continuous (fun ω' : TrajLink4D Nc r → G ↦ Real.exp (t * D ω')) :=
    Real.continuous_exp.comp (continuous_const.mul hD)
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hb (fun q ↦ ω q.1))
  rcases hc0.eq_or_lt with hc | hc
  · subst hc
    have hle : ∀ u_in : Subtype P → G, Real.exp (t * D (patchTraj P u_in ω)) ≤ 1 :=
      fun u_in ↦ by
        have h0 : D (patchTraj P u_in ω) = 0 :=
          abs_eq_zero.mp (le_antisymm (hb u_in) (abs_nonneg _))
        rw [h0, mul_zero, Real.exp_zero]
    have h := trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r P V
      (Ψ₁ := fun ω' ↦ Real.exp (t * D ω')) (Ψ₂ := fun _ ↦ (1 : ℝ)) hexp_c continuous_const ω
      hle
    rw [trajCondExpect_const G hs aSeq β₀ Nc r P V ω 1] at h
    have e : Real.exp (t ^ 2 * (0 : ℝ) ^ 2 / 2) = 1 := by norm_num
    rw [e]
    exact h
  · have hle : ∀ u_in : Subtype P → G,
        Real.exp (t * D (patchTraj P u_in ω)) ≤
          Real.cosh (t * c) + Real.sinh (t * c) / c * D (patchTraj P u_in ω) :=
      fun u_in ↦ by
        have hs1 : |D (patchTraj P u_in ω) / c| ≤ 1 := by
          rw [abs_div, abs_of_pos hc, div_le_one hc]
          exact hb u_in
        have h := exp_mul_le_cosh_add_sinh_mul (y := t * c) hs1
        have e : t * c * (D (patchTraj P u_in ω) / c) = t * D (patchTraj P u_in ω) := by
          field_simp
        rw [e] at h
        calc Real.exp (t * D (patchTraj P u_in ω))
            ≤ Real.cosh (t * c) + D (patchTraj P u_in ω) / c * Real.sinh (t * c) := h
          _ = Real.cosh (t * c) + Real.sinh (t * c) / c * D (patchTraj P u_in ω) := by ring
    have hlin_c : Continuous (fun ω' : TrajLink4D Nc r → G ↦ Real.sinh (t * c) / c * D ω') :=
      continuous_const.mul hD
    have h := trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r P V
      (Ψ₁ := fun ω' ↦ Real.exp (t * D ω'))
      (Ψ₂ := fun ω' ↦ Real.cosh (t * c) + Real.sinh (t * c) / c * D ω') hexp_c
      (continuous_const.add hlin_c) ω hle
    rw [trajCondExpect_add G hs aSeq β₀ Nc r P V (Ψ₁ := fun _ ↦ Real.cosh (t * c))
        (Ψ₂ := fun ω' ↦ Real.sinh (t * c) / c * D ω') continuous_const hlin_c ω,
      trajCondExpect_const G hs aSeq β₀ Nc r P V ω (Real.cosh (t * c)),
      trajCondExpect_const_mul G aSeq β₀ Nc r P V (Real.sinh (t * c) / c) D ω, hcen, mul_zero,
      add_zero] at h
    refine h.trans ((Real.cosh_le_exp_half_sq (t * c)).trans (le_of_eq ?_))
    congr 1
    ring

/-! ## Section 2 (`RFR3`). The third statement in the form of the ranges -/

/-- **`RFR3` (`RungRangesUVWindowHyp`).** THE THIRD STATEMENT IN THE FORM OF THE RANGES, AT ONE
    SCHEDULE: as `RungProxiesUVWindowHyp`, with rung terms that are centred under the
    conditional mean over `Q (j + 1)`, continuous ranges `c j` that do not read `Q (j + 1)` and
    bound `|d j|` on each fibre of `Q (j + 1)`, and a bound `M_W` of the ladder's expectation of
    the cutoff times `exp (Σ 2 a² (c j)²)`, `a = (c_R C_ann₀)⁻¹ R ^ 4`. -/
def RungRangesUVWindowHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_W δ_uv ε₀ : ℝ) (R_small : ℕ),
    1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
    0 ≤ M_W ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m))
        (Q : ℕ → TrajLink4D (cube4 M_c) (r + 1) → Prop) (_ : ∀ k, DecidablePred (Q k))
        (d c : ℕ → (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        (∀ k : ℕ, ∀ q : TrajLink4D (cube4 M_c) (r + 1), Q k q → Q (k + 1) q) ∧
        (∀ j < r + 1, Continuous (d j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
          d j (V, ω₁) = d j (V, ω₂)) ∧
        (∀ j < r + 1, Continuous (c j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
          c j (V, ω₁) = c j (V, ω₂)) ∧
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
            (fun ω' ↦ d j (V, ω')) V ω = 0) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω ω' : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω' q = ω q) →
          |d j (V, ω')| ≤ c j (V, ω)) ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (∑ j ∈ Finset.range (r + 1),
              2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) ^ 2 *
                (c j (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr)) ^ 2)) ≤ M_W

/-- **`RFR3` (`rungProxiesUVWindow_of_rungRanges`).** The form of the ranges gives the form of
    the rung proxies, with the same constants and the proxies `w j = 2 a² (c j)²`. -/
theorem rungProxiesUVWindow_of_rungRanges
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungRangesUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, c, hρ_lo, hQ, hd_cont, hd_off, hc_cont,
    hc_off, hχ_off, htel, hcen, hrange, hW⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  have hmom : ∀ (t : ℝ), ∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
      (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
      trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (t * d j (V, ω'))) V ω ≤
      Real.exp (t ^ 2 * (c j (V, ω)) ^ 2 / 2) := fun t j hj V ω ↦
    trajCondExpect_exp_le_of_centred_fibre_range G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) V (D := fun ω' ↦ d j (V, ω'))
      ((hd_cont j hj).comp (Continuous.prodMk continuous_const continuous_id)) ω
      (hcen j hj V ω)
      (fun u_in ↦ hrange j hj V ω _
        (fun q hq ↦ patchTraj_of_neg (Q (j + 1)) u_in ω hq)) t
  refine ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d,
    fun j p ↦ 2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) ^ 2 * (c j p) ^ 2,
    hρ_lo, hQ, hd_cont, hd_off,
    fun j hj ↦ continuous_const.mul ((hc_cont j hj).pow 2),
    fun j hj V ω₁ ω₂ hoff ↦ by
      beta_reduce
      rw [hc_off j hj V ω₁ ω₂ hoff],
    hχ_off, htel, ?_, ?_, hW⟩
  · intro j hj V ω
    refine (hmom _ j hj V ω).trans (le_of_eq ?_)
    congr 1
    ring
  · intro j hj V ω
    refine (hmom _ j hj V ω).trans (le_of_eq ?_)
    congr 1
    ring

/-! ## Section 3 (`RFR4`). The weld with the third statement in the form of the ranges -/

/-- **`RFR4` (`RungRangesAlongReadSchedulesHyp`).** The third statement in the form of the
    ranges: `RungRangesUVWindowHyp` at every read schedule, for every torus exponent that tends
    to infinity. -/
def RungRangesAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    RungRangesUVWindowHyp F_sc ℓ_conf M₁ K β_sc

/-- **`RFR4` (`rungProxiesAlongReadSchedules_of_rungRanges`).** The form of the ranges at every
    read schedule gives the form of the rung proxies at every read schedule. -/
theorem rungProxiesAlongReadSchedules_of_rungRanges
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ}
    (hrung : RungRangesAlongReadSchedulesHyp L F_sc ℓ_conf M₀) :
    RungProxiesAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  intro M₁ _ K β_sc hK_top hread
  exact rungProxiesUVWindow_of_rungRanges F_sc (hrung (M₁ := M₁) K β_sc hK_top hread)

/-- **`RFR4` (`clayComplete4D_of_rungRanges_and_named_statements`).** THE WELD OF THE FOUR
    STRUCTURES WITH THE THIRD STATEMENT IN THE FORM OF THE RANGES: as the weld on the rung
    proxies, with the ranges of centred rung terms at every read schedule. -/
theorem clayComplete4D_of_rungRanges_and_named_statements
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
      RungRangesAlongReadSchedulesHyp L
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
  exact clayComplete4D_of_rungProxies_and_named_statements L hfaith hℓ hanchor_uv_enter
    hanchor_c1 hanchor_rem huv_sand (rungProxiesAlongReadSchedules_of_rungRanges L _ hrung)
    hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

end

end Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D
