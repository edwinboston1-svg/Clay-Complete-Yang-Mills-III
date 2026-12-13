/-
  Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D
  The third statement in the form of the product of the conditional moments of the rung terms:
  one bound of the ladder's expectation of the cutoff times the product over the rungs of the
  two conditional moments at the doubled parameter gives the form of the rung proxies, with no
  auxiliary function to choose.
-/
import Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D

set_option linter.style.header false

/-!
# The rung proxies from the product of the conditional moments of the rung terms

## What it binds
The conditional mean `trajCondExpect` over a set of the ladder's links, its joint continuity
`continuous_trajCondExpect_joint`, the ladder's expectation `iterTowerExpect4D`, the cutoff
`bottleneckSpanBump4D`, and the statement `RungProxiesUVWindowHyp` of the rung proxies.

## What it proves
* `RMP1` (`trajCondExpect_exp_pos`). The conditional mean of the exponential of a continuous
  function is positive.
* `RMP2` (`RungMomentProductUVWindowHyp`, `rungProxiesUVWindow_of_rungMomentProduct`). THE
  THIRD STATEMENT IN THE FORM OF THE PRODUCT OF THE CONDITIONAL MOMENTS.
  `RungMomentProductUVWindowHyp` asks, eventually along the schedule and at every radius of the
  window above `R_small`: a ladder, nested link sets, rung terms that telescope the pyramid's
  centred mean of the cell field, and ONE NUMBER `M_W` that bounds the ladder's expectation of
  the cutoff times the product over the rungs `j` of
  `E[exp (2 a d j) | off Q (j+1)] + E[exp (−2 a d j) | off Q (j+1)]`, `a = (c_R C_ann₀)⁻¹ R ^ 4`.
  It gives `RungProxiesUVWindowHyp` with the same constants: the proxies are the logarithms of
  those sums, which are continuous, do not read `Q (j + 1)`, and bound both moments.
* `RMP3` (`RungMomentProductAlongReadSchedulesHyp`,
  `rungProxiesAlongReadSchedules_of_rungMomentProduct`,
  `clayComplete4D_of_rungMomentProduct_and_named_statements`). The weld of the four finish-line
  structures with the third statement in this form.

## How it meets the other roots
The form of the rung proxies leaves the proxies to be chosen. Here they are the conditional
moments themselves, so the statement names the rung terms and one expectation and nothing
else. Every other form on file (one number per rung, ranges read on the fibres) is a way of
bounding that one expectation.

## Its strength
`RMP1` takes no named hypothesis. `RMP2` and `RMP3` take the rung terms and the number `M_W` as
hypotheses; no statement of the module derives them. The count read from the finish line of the
named statements stays seven.

## The domain of the theorems
`RMP1`: every compact second-countable Hausdorff group, every continuous plaquette function,
every box, height and set of links. `RMP2`: every such group with a faithful carrier, every
schedule. `RMP3`: simply connected compact connected simple Lie groups whose carrier is
faithful, `ℓ_conf > 0`, base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D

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
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D

noncomputable section

/-! ## Section 1 (`RMP1`). Positivity of a conditional mean of an exponential -/

/-- **`RMP1` (`trajCondExpect_exp_pos`).** The conditional mean of the exponential of a
    continuous function is positive. -/
theorem trajCondExpect_exp_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {g : (TrajLink4D Nc r → G) → ℝ} (hg : Continuous g) (ω : TrajLink4D Nc r → G) :
    0 < trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Real.exp (g ω')) V ω := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hle : ∀ u_in : Subtype P → G,
      Real.exp (-B) ≤ Real.exp (g (patchTraj P u_in ω)) := fun u_in ↦ by
    have h := hB (patchTraj P u_in ω) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1])
  have h := trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r P V
    (Ψ₁ := fun _ ↦ Real.exp (-B)) (Ψ₂ := fun ω' ↦ Real.exp (g ω')) continuous_const
    (Real.continuous_exp.comp hg) ω hle
  rw [trajCondExpect_const G hs aSeq β₀ Nc r P V ω (Real.exp (-B))] at h
  exact lt_of_lt_of_le (Real.exp_pos _) h

/-! ## Section 2 (`RMP2`). The third statement in the form of the product of the moments -/

/-- **`RMP2` (`RungMomentProductUVWindowHyp`).** THE THIRD STATEMENT IN THE FORM OF THE PRODUCT
    OF THE CONDITIONAL MOMENTS, AT ONE SCHEDULE: a ladder, nested link sets, rung terms that
    telescope the pyramid's centred mean of the cell field, and a bound `M_W` of the ladder's
    expectation of the cutoff times the product over the rungs of the sum of the two
    conditional moments of the rung term at the parameters `± 2 a`,
    `a = (c_R C_ann₀)⁻¹ R ^ 4`. -/
def RungMomentProductUVWindowHyp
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
        (d : ℕ → (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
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
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (castCfg h (towerTopConfig (r + 1) tr)) *
            ∏ j ∈ Finset.range (r + 1),
              (trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
                  (Q (j + 1))
                  (fun ω' ↦ Real.exp ((2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
                    d j ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1, ω')))
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 +
                trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
                  (Q (j + 1))
                  (fun ω' ↦ Real.exp ((2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
                    d j ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1, ω')))
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).1
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2)) ≤ M_W

/-- **`RMP2` (`rungProxiesUVWindow_of_rungMomentProduct`).** The form of the product of the
    conditional moments gives the form of the rung proxies, with the same constants: the
    proxies are the logarithms of the sums of the two conditional moments. -/
theorem rungProxiesUVWindow_of_rungMomentProduct
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungMomentProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hQ, hd_cont, hd_off, hχ_off, htel,
    hW⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  let mom : ℝ → ℕ →
      (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ :=
    fun t j p ↦ trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) (fun ω' ↦ Real.exp (t * d j (p.1, ω'))) p.1 p.2
  have hmom_c : ∀ t : ℝ, ∀ j < r + 1, Continuous (mom t j) := fun t j hj ↦
    continuous_trajCondExpect_joint G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
      (Real.continuous_exp.comp (continuous_const.mul (hd_cont j hj)))
  have hmom_pos : ∀ t : ℝ, ∀ j < r + 1, ∀ p, 0 < mom t j p := fun t j hj p ↦
    trajCondExpect_exp_pos G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1)) p.1
      (g := fun ω' ↦ t * d j (p.1, ω'))
      (continuous_const.mul
        ((hd_cont j hj).comp (Continuous.prodMk continuous_const continuous_id))) p.2
  have hmom_off : ∀ (t : ℝ) (j : ℕ) (V : Link4D (cube4 M_c) → G_sc)
      (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
      (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
      mom t j (V, ω₁) = mom t j (V, ω₂) := fun t j V ω₁ ω₂ hoff ↦
    trajCondExpect_congr_off G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
      (Q (j + 1)) _ V hoff
  refine ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d,
    fun j p ↦ Real.log (mom (2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j p +
      mom (2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) j p),
    hρ_lo, hQ, hd_cont, hd_off, ?_, ?_, hχ_off, htel, ?_, ?_, ?_⟩
  · intro j hj
    exact ((hmom_c _ j hj).add (hmom_c _ j hj)).log fun p ↦
      (add_pos (hmom_pos _ j hj p) (hmom_pos _ j hj p)).ne'
  · intro j hj V ω₁ ω₂ hoff
    beta_reduce
    rw [hmom_off _ j V ω₁ ω₂ hoff, hmom_off _ j V ω₁ ω₂ hoff]
  · intro j hj V ω
    rw [Real.exp_log (add_pos (hmom_pos _ j hj (V, ω)) (hmom_pos _ j hj (V, ω)))]
    exact le_add_of_nonneg_right (hmom_pos _ j hj (V, ω)).le
  · intro j hj V ω
    rw [Real.exp_log (add_pos (hmom_pos _ j hj (V, ω)) (hmom_pos _ j hj (V, ω)))]
    exact le_add_of_nonneg_left (hmom_pos _ j hj (V, ω)).le
  · refine le_of_eq_of_le ?_ hW
    congr 1
    funext tr
    congr 1
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact Real.exp_log (add_pos (hmom_pos _ j (Finset.mem_range.mp hj) _)
      (hmom_pos _ j (Finset.mem_range.mp hj) _))

/-! ## Section 3 (`RMP3`). The weld -/

/-- **`RMP3` (`RungMomentProductAlongReadSchedulesHyp`).** The third statement in the form of
    the product of the conditional moments at every read schedule, for every torus exponent
    that tends to infinity. -/
def RungMomentProductAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    RungMomentProductUVWindowHyp F_sc ℓ_conf M₁ K β_sc

/-- **`RMP3` (`rungProxiesAlongReadSchedules_of_rungMomentProduct`).** The form of the product
    of the conditional moments at every read schedule gives the form of the rung proxies at
    every read schedule. -/
theorem rungProxiesAlongReadSchedules_of_rungMomentProduct
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ}
    (hrung : RungMomentProductAlongReadSchedulesHyp L F_sc ℓ_conf M₀) :
    RungProxiesAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  intro M₁ _ K β_sc hK_top hread
  exact rungProxiesUVWindow_of_rungMomentProduct F_sc (hrung (M₁ := M₁) K β_sc hK_top hread)

/-- **`RMP3` (`clayComplete4D_of_rungMomentProduct_and_named_statements`).** THE WELD OF THE
    FOUR STRUCTURES WITH THE THIRD STATEMENT IN THE FORM OF THE PRODUCT OF THE CONDITIONAL
    MOMENTS: as the weld on the rung proxies. -/
theorem clayComplete4D_of_rungMomentProduct_and_named_statements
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
      RungMomentProductAlongReadSchedulesHyp L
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
    hanchor_c1 hanchor_rem huv_sand
    (rungProxiesAlongReadSchedules_of_rungMomentProduct L _ hrung)
    hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

end

end Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D
