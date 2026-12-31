/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
import Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D
import Aperanton.UVSmallFieldMidpointO4Discharge4D
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D
import Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

/-!
# Tadpole-Renormalized Two-Loop Subgrid Coarse-to-Pair Running, Schedule-Automatic hmatch, and Weld

WHAT IT BINDS. The four-dimensional periodic Wilson measure, the spanning-cut-set small-field good
event and its conditional two-point cell correlator, the Caswell-Jones two-loop radial model and
cubic-logarithm matching weight, the Hasenfratz-transmuted continuum scale, the logarithmically
growing moving-octave subgrid depth, and all three UV-window Layer-2A target bundles.

WHAT THE MODULE PROVES.

* SFTM0 (`coarsePairTwoLoopEffLog`, `coarsePairTwoLoopEffLog_sub_twoLoopLog_eq`,
  `coarsePairTwoLoopModel_weighted_diff_tendsto_zero`,
  `unalignedCoarseRounding_singleLogDepth_pos_floor_foil`): defines the tadpole-renormalized
  two-loop coarse-to-pair effective inverse coupling `coarsePairTwoLoopEffLog` at the moving coarse
  octave with logarithmically growing subgrid depth, proves exact cancellation of all one-loop terms
  onto the pure two-loop log-of-log shift, proves uniform convergence to zero under the cubic-log
  two-loop matching weight across the off-diagonal pair window (including quadratic Brillouin
  discretization and inverse-quartic higher-loop/quartic saddle remainders), and proves a strictly
  positive asymptotic floor when pair separation is perturbed by unaligned coarse-cell rounding at
  single logarithmic subgrid depth.
* SFTM1 (`SmallFieldTwoLoopSubgridRGTransferHyp`,
  `spanningCutSetLogSubgridTwoLoopCoarse_of_smallFieldSubgridRG`,
  `hmatch_twoLoopSchedule_of_smallFieldSubgridRG`): discharges the spanning-cut-set log-subgrid
  two-loop coarse hypothesis at the Hasenfratz scale along the Caswell-Jones two-loop schedule, and
  automatically discharges schedule divergence to prove all five two-loop two-point matching
  conjuncts and the one-loop coarse asymptotic-freedom clause.
* SFTM2 (`uvWindow_and_J0_twoLoopSchedule_of_wave2_smallField`): combines the UV-window annulus
  exponential-moment clause with the three Wave-2 small-field transfer hypotheses along the
  two-loop coupling schedule (under carrier agreement) to assemble both UV-window two-loop Layer-2A
  target bundles of Root 883 and the spanning-cut-set Layer-2A bundle of Root 626 simultaneously.

THE DOMAIN OF THE THEOREMS. SFTM0 holds on faithful matrix gauge carriers with positive confinement
scale and nonzero base side. SFTM1 and SFTM2 hold on compact connected simple Lie groups and
faithful matrix gauge carriers over four-dimensional dyadic tori.

ITS PLACE IN THE LIBRARY (2026-12-09). The text was accepted by the kernel beside the library on
2026-12-08 (18:18 EST) and entered the library on 2026-12-09 by hand, its first three import lines
changed to the library's names of the modules it reads. The two-loop matching of the two-point
function (the sixth named statement of the finish line) is here FROM ONE named hypothesis,
`SmallFieldTwoLoopSubgridRGTransferHyp`; `uvWindow_and_J0_twoLoopSchedule_of_wave2_smallField`
reads the three small-field hypotheses of this module and of the two modules before it together
with the annulus exponential-moment clause `hmgf`. No module of the library proves any of the
three hypotheses; the count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldTwoLoopSubgridMatchDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D
open Aperanton.UVSmallFieldMidpointO4Discharge4D

noncomputable section

/-! ## Section 0 (SFTM0). Tadpole-renormalized two-loop coarse-to-pair running and rounding foil -/

/-- Tadpole-renormalized two-loop coarse-to-pair effective inverse coupling `(β_{s₁} - c₁ *
    (log(d_x / a_{s₁}) + C_match)) / c₁` evaluated at `s₁ := movingOctaveSel ℓ_conf M₁
    (logSubgridDepth r) r`. -/
def coarsePairTwoLoopEffLog {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ)
    (β_cross C_match κ r d_x : ℝ) : ℝ :=
  let c₁ := faithfulOneLoopSlope F
  let s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
  let u₁ := β_cross / c₁ + (s₁ : ℝ) * Real.log 2
  (u₁ - (Real.log (d_x / twoLoopSpacing ℓ_conf M₁ s₁) + C_match)) + κ * Real.log u₁

private lemma abs_log_sub_log_le_of_ge {A B m : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) :
    |Real.log A - Real.log B| ≤ |A - B| / m := by
  have hA_pos : 0 < A := lt_of_lt_of_le hm hA
  have hB_pos : 0 < B := lt_of_lt_of_le hm hB
  rcases le_total B A with hBA | hAB
  · have hnn : 0 ≤ Real.log A - Real.log B := sub_nonneg.mpr (Real.log_le_log hB_pos hBA)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hBA), ← Real.log_div hA_pos.ne' hB_pos.ne']
    have h1 : Real.log (A / B) ≤ A / B - 1 := Real.log_le_sub_one_of_pos (div_pos hA_pos hB_pos)
    have h2 : A / B - 1 = (A - B) / B := by field_simp [hB_pos.ne']
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hBA) hm hB)
  · have hnn : 0 ≤ Real.log B - Real.log A := sub_nonneg.mpr (Real.log_le_log hA_pos hAB)
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm (A : ℝ) B,
      abs_of_nonneg (sub_nonneg.mpr hAB), ← Real.log_div hB_pos.ne' hA_pos.ne']
    have h1 : Real.log (B / A) ≤ B / A - 1 := Real.log_le_sub_one_of_pos (div_pos hB_pos hA_pos)
    have h2 : B / A - 1 = (B - A) / A := by field_simp [hA_pos.ne']
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hAB) hm hA)

private lemma pairWindow_dx_sandwich {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h4δ : 4 * δ ≤ r)
    {x : SpacetimeN 2}
    (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2) (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    r / 2 ≤ euclidNorm4 (x 0 - x 1) ∧ euclidNorm4 (x 0 - x 1) ≤ (3 / 2 : ℝ) * r := by
  have hu : euclidNorm4 (x 0) ≤ δ := Real.sqrt_le_iff.mpr ⟨hδ.le, hx0⟩
  have hw : euclidNorm4 (x 1 - ![r, 0, 0, 0]) ≤ δ := Real.sqrt_le_iff.mpr ⟨hδ.le, hx1⟩
  have htri : ∀ a b : Spacetime4, euclidNorm4 (a + b) ≤ euclidNorm4 a + euclidNorm4 b := by
    intro a b
    have ha : 0 ≤ euclidNormSq4 a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ euclidNormSq4 b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤
        euclidNormSq4 a * euclidNormSq4 b := by
      have hlag : euclidNormSq4 a * euclidNormSq4 b -
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 =
          (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
          (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
          (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by
        rw [euclidNormSq4_eq, euclidNormSq4_eq]; ring
      have hnn : 0 ≤ (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
          (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
          (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by positivity
      linarith
    have hprod : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤
        Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b) := by
      have hsq_rt : (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) ^ 2 =
          euclidNormSq4 a * euclidNormSq4 b := by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
      rw [← hsq_rt] at hcs
      exact (abs_le_of_sq_le_sq' hcs (by positivity)).2
    unfold euclidNorm4
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (Real.sqrt (euclidNormSq4 a) + Real.sqrt (euclidNormSq4 b)) ^ 2 =
        euclidNormSq4 a + euclidNormSq4 b +
          2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by
      calc (Real.sqrt (euclidNormSq4 a) + Real.sqrt (euclidNormSq4 b)) ^ 2
          = (Real.sqrt (euclidNormSq4 a)) ^ 2 + (Real.sqrt (euclidNormSq4 b)) ^ 2 +
              2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by ring
        _ = euclidNormSq4 a + euclidNormSq4 b +
              2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by
            rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have h2 : euclidNormSq4 (a + b) =
        euclidNormSq4 a + euclidNormSq4 b +
          2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) := by
      rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
      simp only [Pi.add_apply]; ring
    rw [h1, h2]; linarith
  have hneg : ∀ v : Spacetime4, euclidNorm4 (-v) = euclidNorm4 v := by
    intro v; unfold euclidNorm4; rw [euclidNormSq4_eq, euclidNormSq4_eq]; simp
  have hax : euclidNorm4 (![r, 0, 0, 0] : Spacetime4) = r := by
    unfold euclidNorm4
    have hsq : euclidNormSq4 (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
      rw [euclidNormSq4_eq]; simp
    rw [hsq, Real.sqrt_sq hr.le]
  have hhi : euclidNorm4 (x 0 - x 1) ≤ (3 / 2 : ℝ) * r := by
    have hdec : x 0 - x 1 =
        (x 0 + -(x 1 - ![r, 0, 0, 0])) + -(![r, 0, 0, 0] : Spacetime4) := by abel
    have ht1 := htri (x 0 + -(x 1 - ![r, 0, 0, 0])) (-(![r, 0, 0, 0] : Spacetime4))
    have ht2 := htri (x 0) (-(x 1 - ![r, 0, 0, 0]))
    rw [← hdec, hneg, hax] at ht1
    rw [hneg] at ht2
    linarith
  have hlo : r / 2 ≤ euclidNorm4 (x 0 - x 1) := by
    have hdec : (![r, 0, 0, 0] : Spacetime4) =
        ((x 0 - (x 1 - ![r, 0, 0, 0])) + -(x 0 - x 1)) := by abel
    have ht1 := htri (x 0 - (x 1 - ![r, 0, 0, 0])) (-(x 0 - x 1))
    have ht2 := htri (x 0) (-(x 1 - ![r, 0, 0, 0]))
    rw [← sub_eq_add_neg] at ht2
    rw [← hdec, hax, hneg] at ht1
    rw [hneg] at ht2
    linarith
  exact ⟨hlo, hhi⟩

/-- **`SFTM0` (`coarsePairTwoLoopEffLog_sub_twoLoopLog_eq`).**
    Exact cancellation of all one-loop terms between `coarsePairTwoLoopEffLog` and
    `twoLoopLog κ (hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match) d_x` (`0 < ℓ_conf`, `0 < M₁`,
    `0 < d_x`), leaving solely the two-loop log-of-log shift. -/
theorem coarsePairTwoLoopEffLog_sub_twoLoopLog_eq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} (hM₁ : 0 < M₁) (β_cross C_match κ r : ℝ) {d_x : ℝ} (hdx : 0 < d_x) :
    let c₁ := faithfulOneLoopSlope F
    let s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
    let Λ_YM := hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match
    coarsePairTwoLoopEffLog F ℓ_conf M₁ β_cross C_match κ r d_x - twoLoopLog κ Λ_YM d_x =
      κ * (Real.log (β_cross / c₁ + (s₁ : ℝ) * Real.log 2) -
        Real.log (Real.log (1 / (Λ_YM * d_x)))) := by
  dsimp only
  have hcanc := (movingOctave_s1_log_cancellation F hℓ hM₁ β_cross C_match).2
    (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r) hdx
  unfold coarsePairTwoLoopEffLog twoLoopLog
  dsimp only
  rw [hcanc]
  ring

/-- **`SFTM0` (`coarsePairTwoLoopModel_weighted_diff_tendsto_zero`).**
    Uniform short-distance convergence (`∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ (0, r₀], ∀ 4 * δ ≤ r, ∀ x` in
    the `δ`-pair window): under `twoLoopMatchWeight κ Λ_YM r` (`0 ≤ κ`, `0 ≤ C_rem`, `0 < c_AF`),
    BOTH the `O(log(log(1 / r)) / log(1 / r))` two-loop log-of-log shift between
    `coarsePairTwoLoopEffLog` and `twoLoopModelRadial` AND the `O(2^{-2 * logSubgridDepth r})`
    Brillouin discretization + `O(1 / (log(1 / r))^4)` higher-loop/quartic saddle remainders
    vanish uniformly as `r → 0+`. -/
theorem coarsePairTwoLoopModel_weighted_diff_tendsto_zero
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} (hM₁ : 0 < M₁) (β_cross C_match : ℝ)
    {c_AF κ C_rem : ℝ} (hc_AF : 0 < c_AF) (hκ : 0 ≤ κ) (hC_rem : 0 ≤ C_rem) :
    let Λ_YM := hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let d_x := euclidNorm4 (x 0 - x 1)
          let ℓ_eff := coarsePairTwoLoopEffLog F ℓ_conf M₁ β_cross C_match κ r d_x
          twoLoopMatchWeight κ Λ_YM r *
            (|c_AF / (d_x ^ 8 * ℓ_eff ^ 2) - twoLoopModelRadial c_AF κ Λ_YM d_x| +
              C_rem * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 /
                  (r ^ 8 * (Real.log (1 / r)) ^ 2) +
                1 / (r ^ 8 * (Real.log (1 / r)) ^ 4))) ≤ ε := by
  dsimp only
  set Λ_YM := hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match
  have hΛ : 0 < Λ_YM := (movingOctave_s1_log_cancellation F hℓ hM₁ β_cross C_match).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro ε hε
  have hL_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_log_inv_scale one_pos
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).congr fun _ ↦ by
        simp only [one_mul]
  have hu_r_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale hΛ self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  set K_sh : ℝ := 5 * Real.log 2 + |C_match| + 1
  have hK_pos : 0 < K_sh := by dsimp only [K_sh]; positivity
  have hll_div_zero : Tendsto
      (fun r : ℝ ↦ (Real.log (Real.log (1 / r)) + K_sh) / (Real.log (1 / r) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log u + K_sh) / (u / 2)) atTop (𝓝 0) := by
      have ha : Tendsto (fun u : ℝ ↦ 2 * (Real.log u / u) + (2 * K_sh) / u) atTop
          (𝓝 (2 * 0 + 0)) :=
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 2).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      rw [mul_zero, add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
    exact h1.comp hL_top
  have hinvL_zero : Tendsto (fun r : ℝ ↦ 1 / Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL_top
  set C_maj1 : ℝ := 256 * 8192 * c_AF * (κ + 1)
  set C_maj2 : ℝ := 64 * (C_rem + 1) * (1 / 16 + 1)
  have hmaj_zero : Tendsto
      (fun r : ℝ ↦
        C_maj1 * ((Real.log (Real.log (1 / r)) + K_sh) / (Real.log (1 / r) / 2)) +
          C_maj2 * (1 / Real.log (1 / r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hll_div_zero.const_mul C_maj1).add (hinvL_zero.const_mul C_maj2)
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
    lt_min (by norm_num) (div_pos hℓ (by positivity))
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      r ≤ movingOctaveRadiusCap ℓ_conf M₁ ∧
      max (Real.exp 1) (2 * (|Real.log Λ_YM| + Real.log 2 + K_sh + 4)) ≤ Real.log (1 / r) ∧
      Real.exp 1 ≤ Real.log (1 / (Λ_YM * r)) ∧
      (κ + 1) * Real.log (Real.log (1 / (Λ_YM * r))) ≤ Real.log (1 / (Λ_YM * r)) ∧
      (κ + 1) * Real.log (Real.log (1 / r)) ≤ Real.log (1 / r) / 4 ∧
      C_maj1 * ((Real.log (Real.log (1 / r)) + K_sh) / (Real.log (1 / r) / 2)) +
        C_maj2 * (1 / Real.log (1 / r)) ≤ ε := by
    have hle_cap : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        r ≤ movingOctaveRadiusCap ℓ_conf M₁ := by
      have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < movingOctaveRadiusCap ℓ_conf M₁ :=
        nhdsWithin_le_nhds (Iio_mem_nhds hcap_pos)
      exact hlt.mono fun _ h ↦ h.le
    have hsub_log : ∀ C_k : ℝ, 0 < C_k →
        Tendsto (fun u : ℝ ↦ C_k * (Real.log u / u)) atTop (𝓝 0) := fun C_k _ ↦ by
      simpa only [mul_zero, id_eq] using
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul C_k
    have hrat1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (κ + 1) * Real.log (Real.log (1 / (Λ_YM * r))) ≤ Real.log (1 / (Λ_YM * r)) := by
      have ht := ((hsub_log (κ + 1) (by positivity)).comp hu_r_top).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [ht, hu_r_top.eventually_gt_atTop 1] with r hr hu1
      dsimp only [Function.comp_apply] at hr
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at hr
      linarith
    have hrat2 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (κ + 1) * Real.log (Real.log (1 / r)) ≤ Real.log (1 / r) / 4 := by
      have ht := ((hsub_log (κ + 1) (by positivity)).comp hL_top).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [ht, hL_top.eventually_gt_atTop 1] with r hr hL1
      dsimp only [Function.comp_apply] at hr
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at hr
      linarith
    filter_upwards [hle_cap,
      hL_top.eventually_ge_atTop
        (max (Real.exp 1) (2 * (|Real.log Λ_YM| + Real.log 2 + K_sh + 4))),
      hu_r_top.eventually_ge_atTop (Real.exp 1),
      hrat1, hrat2, hmaj_zero.eventually (Iic_mem_nhds hε)] with r h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ρ, hρ_pos, hρ⟩ := hev
  refine ⟨ρ / 2, half_pos hρ_pos, fun r hr_pos hr_le {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  have hr_dist : dist r 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    linarith
  obtain ⟨hr_cap, hL_big, hur_e, hrat_ur, hrat_L, hmaj_ε⟩ :=
    hρ ⟨Metric.mem_ball.mpr hr_dist, hr_pos⟩
  have hL_e : Real.exp 1 ≤ Real.log (1 / r) := (le_max_left _ _).trans hL_big
  have hL_2K : 2 * (|Real.log Λ_YM| + Real.log 2 + K_sh + 4) ≤ Real.log (1 / r) :=
    (le_max_right _ _).trans hL_big
  set L_r : ℝ := Real.log (1 / r)
  have hLr_pos : 0 < L_r := lt_of_lt_of_le (Real.exp_pos 1) hL_e
  have habs_Λ : 0 ≤ |Real.log Λ_YM| := abs_nonneg (Real.log Λ_YM)
  have habs_C : 0 ≤ |C_match| := abs_nonneg C_match
  obtain ⟨hdx_lo, hdx_hi⟩ := pairWindow_dx_sandwich hr_pos hδ h4δ hx0 hx1
  set d_x := euclidNorm4 (x 0 - x 1)
  have hdx_pos : 0 < d_x := lt_of_lt_of_le (half_pos hr_pos) hdx_lo
  set u_cont : ℝ := Real.log (1 / (Λ_YM * d_x))
  set u_r : ℝ := Real.log (1 / (Λ_YM * r))
  have hu_r_eq : u_r = L_r - Real.log Λ_YM := by
    dsimp only [u_r, L_r]
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hΛ.ne' hr_pos.ne']
    ring
  have hu_cont_eq : u_cont = L_r - Real.log Λ_YM - Real.log (d_x / r) := by
    dsimp only [u_cont, L_r]
    have hrew : Λ_YM * d_x = Λ_YM * r * (d_x / r) := by field_simp [hr_pos.ne']
    rw [hrew, one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_mul (mul_pos hΛ hr_pos).ne' (div_pos hdx_pos hr_pos).ne',
      Real.log_mul hΛ.ne' hr_pos.ne']
    ring
  have hlog_dxr : |Real.log (d_x / r)| ≤ Real.log 2 := by
    have hlo : (1 / 2 : ℝ) ≤ d_x / r := by rw [le_div_iff₀ hr_pos]; linarith
    have hhi : d_x / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith
    have h1 : -Real.log 2 ≤ Real.log (d_x / r) := by
      have h := Real.log_le_log (by norm_num) hlo
      rwa [one_div, Real.log_inv] at h
    have h2 : Real.log (d_x / r) ≤ Real.log 2 := Real.log_le_log (div_pos hdx_pos hr_pos) hhi
    exact abs_le.mpr ⟨h1, h2⟩
  have hu_cont_lo : L_r / 2 ≤ u_cont := by
    rw [hu_cont_eq]
    linarith [le_abs_self (Real.log Λ_YM), (abs_le.mp hlog_dxr).2, hL_2K]
  have hu_cont_hi : u_cont ≤ (3 / 2 : ℝ) * L_r := by
    rw [hu_cont_eq]
    have hneg_Λ : -|Real.log Λ_YM| ≤ Real.log Λ_YM := (abs_le.mp le_rfl).1
    linarith [hneg_Λ, (abs_le.mp hlog_dxr).1, hL_2K]
  have hu_r_hi : u_r ≤ 2 * L_r := by
    rw [hu_r_eq]
    have hneg_Λ : -|Real.log Λ_YM| ≤ Real.log Λ_YM := (abs_le.mp le_rfl).1
    linarith [hneg_Λ, hL_2K]
  have hu_r_gt1 : 1 < u_r := lt_of_lt_of_le (by linarith [Real.add_one_lt_exp one_ne_zero]) hur_e
  have hℓ_r_pos : 0 < twoLoopLog κ Λ_YM r := by
    unfold twoLoopLog
    have hll_nn : 0 ≤ Real.log u_r := Real.log_nonneg hu_r_gt1.le
    linarith [mul_nonneg hκ hll_nn]
  have hℓ_r_le : twoLoopLog κ Λ_YM r ≤ 2 * u_r := by
    unfold twoLoopLog
    have h1 : κ * Real.log u_r ≤ (κ + 1) * Real.log u_r :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hu_r_gt1.le)
    linarith [hrat_ur]
  have hℓ_r_le_4L : twoLoopLog κ Λ_YM r ≤ 4 * L_r := by linarith
  set c₁ := faithfulOneLoopSlope F
  set s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
  set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
  set u₁ := β_cross / c₁ + (s₁ : ℝ) * Real.log 2
  have hwin := movingOctaveSel_spacing_and_log_window hℓ hM₁ (logSubgridDepth r) hr_pos hr_cap
  have hdepth := logSubgridDepth_pow_and_log_bounds hr_pos hL_e
  have ha₁_pos : 0 < a₁ := (twoLoopSpacing_properties hℓ hM₁).1 s₁
  have hu₁_sub : u₁ - u_cont = Real.log (d_x / a₁) + C_match := by
    have hcanc := (movingOctave_s1_log_cancellation F hℓ hM₁ β_cross C_match).2 s₁ hdx_pos
    dsimp only [u₁, u_cont, Λ_YM, s₁, c₁, a₁] at hcanc ⊢
    linarith
  have hlog_dxa : Real.log (d_x / a₁) =
      (Real.log (1 / a₁) - L_r) + Real.log (d_x / r) := by
    dsimp only [L_r]
    have hrew : d_x / a₁ = (1 / a₁) / (1 / r) * (d_x / r) := by
      field_simp [ha₁_pos.ne', hr_pos.ne']
    rw [hrew, Real.log_mul (div_pos (one_div_pos.mpr ha₁_pos) (one_div_pos.mpr hr_pos)).ne'
      (div_pos hdx_pos hr_pos).ne',
      Real.log_div (one_div_pos.mpr ha₁_pos).ne' (one_div_pos.mpr hr_pos).ne']
  have hu₁_diff_bd : |u₁ - u_cont| ≤ Real.log L_r + K_sh := by
    rw [hu₁_sub, hlog_dxa]
    have hq_lo : 0 ≤ Real.log (1 / a₁) - L_r := by
      have h0 : 0 ≤ (logSubgridDepth r : ℝ) * Real.log 2 := by positivity
      linarith [hwin.2.2.2.2.1]
    have hq_hi : Real.log (1 / a₁) - L_r ≤ Real.log L_r + 4 * Real.log 2 := by
      linarith [hwin.2.2.2.2.2.1, hdepth.2.2]
    have habs_q : |Real.log (1 / a₁) - L_r| ≤ Real.log L_r + 4 * Real.log 2 := by
      rw [abs_of_nonneg hq_lo]; exact hq_hi
    have ht1 := abs_add_le ((Real.log (1 / a₁) - L_r) + Real.log (d_x / r)) C_match
    have ht2 := abs_add_le (Real.log (1 / a₁) - L_r) (Real.log (d_x / r))
    dsimp only [K_sh]
    linarith [hlog_dxr]
  have hu₁_lo : L_r / 2 ≤ u₁ := by
    rw [show u₁ = u_cont + (u₁ - u_cont) by ring, hu₁_sub, hlog_dxa, hu_cont_eq]
    have hq_ge2 : 2 * Real.log 2 ≤ Real.log (1 / a₁) - L_r := by
      have h2 : (2 : ℝ) ≤ (logSubgridDepth r : ℝ) := by
        unfold logSubgridDepth; exact_mod_cast Nat.le_add_left 2 _
      exact (mul_le_mul_of_nonneg_right h2 hlog2.le).trans hwin.2.2.2.2.1
    have hneg_C : -|C_match| ≤ C_match := (abs_le.mp le_rfl).1
    have hpos_Λ : Real.log Λ_YM ≤ |Real.log Λ_YM| := le_abs_self (Real.log Λ_YM)
    dsimp only [K_sh] at hL_2K
    linarith [hq_ge2, (abs_le.mp hlog_dxr).1, hneg_C, hpos_Λ, hL_2K, hlog2]
  have hlog_u_diff : |Real.log u₁ - Real.log u_cont| ≤ (Real.log L_r + K_sh) / (L_r / 2) := by
    have h1 := abs_log_sub_log_le_of_ge (half_pos hLr_pos) hu₁_lo hu_cont_lo
    exact h1.trans (div_le_div_of_nonneg_right hu₁_diff_bd (by positivity))
  set ℓ_cont : ℝ := twoLoopLog κ Λ_YM d_x
  set ℓ_eff : ℝ := coarsePairTwoLoopEffLog F ℓ_conf M₁ β_cross C_match κ r d_x
  have hu_cont_gt1 : 1 < u_cont := by dsimp only [K_sh] at hL_2K; linarith
  have hu₁_gt1 : 1 < u₁ := by dsimp only [K_sh] at hL_2K; linarith
  have hℓ_cont_ge : L_r / 2 ≤ ℓ_cont := by
    dsimp only [ℓ_cont]; unfold twoLoopLog
    have hll : 0 ≤ Real.log u_cont := Real.log_nonneg hu_cont_gt1.le
    linarith [mul_nonneg hκ hll]
  have hℓ_eff_ge : L_r / 2 ≤ ℓ_eff := by
    have hdiff := coarsePairTwoLoopEffLog_sub_twoLoopLog_eq F hℓ hM₁ β_cross C_match κ r hdx_pos
    dsimp only at hdiff
    have hrew : ℓ_eff = u_cont + κ * Real.log u₁ := by
      dsimp only [ℓ_eff, ℓ_cont, u₁, u_cont, Λ_YM, s₁, c₁] at hdiff ⊢
      unfold twoLoopLog at hdiff
      linarith
    rw [hrew]
    have hll : 0 ≤ Real.log u₁ := Real.log_nonneg hu₁_gt1.le
    linarith [mul_nonneg hκ hll]
  have hℓ_cont_pos : 0 < ℓ_cont := lt_of_lt_of_le (half_pos hLr_pos) hℓ_cont_ge
  have hℓ_eff_pos : 0 < ℓ_eff := lt_of_lt_of_le (half_pos hLr_pos) hℓ_eff_ge
  have hℓ_diff : |ℓ_eff - ℓ_cont| ≤ (κ + 1) * ((Real.log L_r + K_sh) / (L_r / 2)) := by
    have hdiff := coarsePairTwoLoopEffLog_sub_twoLoopLog_eq F hℓ hM₁ β_cross C_match κ r hdx_pos
    dsimp only [ℓ_eff, ℓ_cont, Λ_YM, c₁, s₁, u₁, u_cont] at hdiff ⊢
    rw [hdiff, abs_mul, abs_of_nonneg hκ]
    have hnn : 0 ≤ (Real.log L_r + K_sh) / (L_r / 2) :=
      div_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L_r)]) (by positivity)
    calc κ * |Real.log u₁ - Real.log u_cont|
        ≤ κ * ((Real.log L_r + K_sh) / (L_r / 2)) := mul_le_mul_of_nonneg_left hlog_u_diff hκ
      _ ≤ (κ + 1) * ((Real.log L_r + K_sh) / (L_r / 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
  have hl2_le_lL : Real.log 2 ≤ Real.log L_r := by
    have h1 : 1 ≤ Real.log L_r := by
      have h := Real.log_le_log (Real.exp_pos 1) hL_e
      rwa [Real.log_exp 1] at h
    have h2 : Real.log 2 < 1 := by
      have hl := Real.log_lt_log two_pos
        (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) < Real.exp 1)
      rwa [Real.log_exp 1] at hl
    linarith
  have hℓ_sum_le : ℓ_eff + ℓ_cont ≤ 8 * L_r := by
    have hcont_hi : ℓ_cont ≤ 4 * L_r := by
      dsimp only [ℓ_cont]; unfold twoLoopLog
      have h2L : u_cont ≤ 2 * L_r := by linarith
      have hlu : Real.log u_cont ≤ Real.log 2 + Real.log L_r := by
        have h := Real.log_le_log (lt_trans zero_lt_one hu_cont_gt1) h2L
        rwa [Real.log_mul two_ne_zero hLr_pos.ne'] at h
      have hκ_mul : κ * Real.log u_cont ≤ 2 * ((κ + 1) * Real.log L_r) := by
        have h1 : κ * Real.log u_cont ≤ (κ + 1) * Real.log u_cont :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hu_cont_gt1.le)
        have h2 : (κ + 1) * Real.log u_cont ≤ (κ + 1) * (2 * Real.log L_r) :=
          mul_le_mul_of_nonneg_left (by linarith [hlu, hl2_le_lL]) (by positivity)
        linarith
      linarith [hrat_L, hu_cont_hi]
    have hu₁_hi : u₁ ≤ 4 * L_r := by
      have h1 : Real.log L_r ≤ L_r / 4 := by
        have hnn : 0 ≤ Real.log L_r :=
          Real.log_nonneg (by linarith [Real.add_one_lt_exp one_ne_zero])
        have hm := mul_nonneg hκ hnn
        linarith [hrat_L]
      have h1' : u₁ ≤ u_cont + |u₁ - u_cont| := by linarith [le_abs_self (u₁ - u_cont)]
      dsimp only [K_sh] at hL_2K hu₁_diff_bd
      linarith [hu_cont_hi, hu₁_diff_bd, h1]
    have heff_le4 : ℓ_eff ≤ 4 * L_r := by
      have hdiff_eq := coarsePairTwoLoopEffLog_sub_twoLoopLog_eq F hℓ hM₁ β_cross C_match κ r
        hdx_pos
      dsimp only at hdiff_eq
      have hrew : ℓ_eff = u_cont + κ * Real.log u₁ := by
        dsimp only [ℓ_eff, ℓ_cont, u₁, u_cont, Λ_YM, s₁, c₁] at hdiff_eq ⊢
        unfold twoLoopLog at hdiff_eq; linarith
      rw [hrew]
      have hlu₁ : Real.log u₁ ≤ 2 * Real.log 2 + Real.log L_r := by
        have h := Real.log_le_log (lt_trans zero_lt_one hu₁_gt1) hu₁_hi
        have h4 : (4 : ℝ) * L_r = 2 * (2 * L_r) := by ring
        rw [h4, Real.log_mul two_ne_zero (by positivity),
          Real.log_mul two_ne_zero hLr_pos.ne'] at h
        linarith
      have hκ_mul : κ * Real.log u₁ ≤ 3 * ((κ + 1) * Real.log L_r) := by
        have ha : κ * Real.log u₁ ≤ (κ + 1) * Real.log u₁ :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hu₁_gt1.le)
        have hb : (κ + 1) * Real.log u₁ ≤ (κ + 1) * (3 * Real.log L_r) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith [hrat_L, hu_cont_hi]
    linarith
  have hr8_le : r ^ 8 ≤ 256 * d_x ^ 8 := by
    have h2 : r ≤ 2 * d_x := by linarith
    have hp := pow_le_pow_left₀ hr_pos.le h2 8
    have h256 : (2 * d_x) ^ 8 = 256 * d_x ^ 8 := by ring
    rwa [h256] at hp
  have hwt_le : twoLoopMatchWeight κ Λ_YM r ≤ r ^ 8 * (4 * L_r) ^ 3 := by
    unfold twoLoopMatchWeight
    rw [abs_of_pos hℓ_r_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ_r_pos.le hℓ_r_le_4L 3) (by positivity)
  have hterm1 : twoLoopMatchWeight κ Λ_YM r *
      |c_AF / (d_x ^ 8 * ℓ_eff ^ 2) - twoLoopModelRadial c_AF κ Λ_YM d_x| ≤
      C_maj1 * ((Real.log L_r + K_sh) / (L_r / 2)) := by
    have hmod_eq : twoLoopModelRadial c_AF κ Λ_YM d_x = c_AF / (d_x ^ 8 * ℓ_cont ^ 2) := rfl
    rw [hmod_eq]
    have hfrac : |c_AF / (d_x ^ 8 * ℓ_eff ^ 2) - c_AF / (d_x ^ 8 * ℓ_cont ^ 2)| =
        c_AF * |ℓ_eff - ℓ_cont| * (ℓ_eff + ℓ_cont) /
          (d_x ^ 8 * (ℓ_eff ^ 2 * ℓ_cont ^ 2)) := by
      have hid : c_AF / (d_x ^ 8 * ℓ_eff ^ 2) - c_AF / (d_x ^ 8 * ℓ_cont ^ 2) =
          -(c_AF * (ℓ_eff - ℓ_cont) * (ℓ_eff + ℓ_cont)) /
            (d_x ^ 8 * (ℓ_eff ^ 2 * ℓ_cont ^ 2)) := by
        have hd8 : d_x ^ 8 ≠ 0 := pow_ne_zero 8 hdx_pos.ne'
        have he2 : ℓ_eff ^ 2 ≠ 0 := pow_ne_zero 2 hℓ_eff_pos.ne'
        have hc2 : ℓ_cont ^ 2 ≠ 0 := pow_ne_zero 2 hℓ_cont_pos.ne'
        field_simp [hd8, he2, hc2]
        ring
      rw [hid, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hc_AF,
        abs_of_pos (add_pos hℓ_eff_pos hℓ_cont_pos),
        abs_of_pos (mul_pos (pow_pos hdx_pos 8)
          (mul_pos (sq_pos_of_pos hℓ_eff_pos) (sq_pos_of_pos hℓ_cont_pos)))]
    rw [hfrac]
    have hden_ge : (L_r / 2) ^ 4 ≤ ℓ_eff ^ 2 * ℓ_cont ^ 2 := by
      have he2 : (L_r / 2) ^ 2 ≤ ℓ_eff ^ 2 :=
        pow_le_pow_left₀ (by positivity) hℓ_eff_ge 2
      have hc2 : (L_r / 2) ^ 2 ≤ ℓ_cont ^ 2 :=
        pow_le_pow_left₀ (by positivity) hℓ_cont_ge 2
      calc (L_r / 2) ^ 4 = (L_r / 2) ^ 2 * (L_r / 2) ^ 2 := by ring
        _ ≤ ℓ_eff ^ 2 * ℓ_cont ^ 2 := mul_le_mul he2 hc2 (by positivity) (by positivity)
    have hnum_le : twoLoopMatchWeight κ Λ_YM r * (c_AF * |ℓ_eff - ℓ_cont| * (ℓ_eff + ℓ_cont)) ≤
        (256 * d_x ^ 8) * ((4 * L_r) ^ 3 * (8 * L_r)) * c_AF * |ℓ_eff - ℓ_cont| := by
      have hm1 := mul_le_mul hwt_le
        (mul_le_mul_of_nonneg_left hℓ_sum_le
          (mul_nonneg hc_AF.le (abs_nonneg (ℓ_eff - ℓ_cont))))
        (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hr8_le
        (by positivity : 0 ≤ (4 * L_r) ^ 3 * (c_AF * |ℓ_eff - ℓ_cont| * (8 * L_r)))
      linarith [(by ring : r ^ 8 * (4 * L_r) ^ 3 * (c_AF * |ℓ_eff - ℓ_cont| * (8 * L_r)) =
        r ^ 8 * ((4 * L_r) ^ 3 * (c_AF * |ℓ_eff - ℓ_cont| * (8 * L_r)))),
        (by ring : 256 * d_x ^ 8 * ((4 * L_r) ^ 3 * (c_AF * |ℓ_eff - ℓ_cont| * (8 * L_r))) =
        (256 * d_x ^ 8) * ((4 * L_r) ^ 3 * (8 * L_r)) * c_AF * |ℓ_eff - ℓ_cont|)]
    calc twoLoopMatchWeight κ Λ_YM r *
            (c_AF * |ℓ_eff - ℓ_cont| * (ℓ_eff + ℓ_cont) /
              (d_x ^ 8 * (ℓ_eff ^ 2 * ℓ_cont ^ 2)))
        = (twoLoopMatchWeight κ Λ_YM r * (c_AF * |ℓ_eff - ℓ_cont| * (ℓ_eff + ℓ_cont))) /
            (d_x ^ 8 * (ℓ_eff ^ 2 * ℓ_cont ^ 2)) := (mul_div_assoc _ _ _).symm
      _ ≤ ((256 * d_x ^ 8) * ((4 * L_r) ^ 3 * (8 * L_r)) * c_AF * |ℓ_eff - ℓ_cont|) /
            (d_x ^ 8 * (L_r / 2) ^ 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity)
            (mul_le_mul_of_nonneg_left hden_ge (by positivity))
      _ = 256 * 8192 * c_AF * |ℓ_eff - ℓ_cont| := by
          have hd8 : d_x ^ 8 ≠ 0 := pow_ne_zero 8 hdx_pos.ne'
          have hL4 : L_r ≠ 0 := hLr_pos.ne'
          field_simp [hd8, hL4]
          ring
      _ ≤ (256 * 8192 * c_AF * (κ + 1)) * ((Real.log L_r + K_sh) / (L_r / 2)) := by
          have hm := mul_le_mul_of_nonneg_left hℓ_diff (by positivity : 0 ≤ 256 * 8192 * c_AF)
          linarith [(by ring : 256 * 8192 * c_AF *
            ((κ + 1) * ((Real.log L_r + K_sh) / (L_r / 2))) =
            (256 * 8192 * c_AF * (κ + 1)) * ((Real.log L_r + K_sh) / (L_r / 2)))]
      _ = C_maj1 * ((Real.log L_r + K_sh) / (L_r / 2)) := rfl
  have hterm2 : twoLoopMatchWeight κ Λ_YM r *
      (C_rem * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 / (r ^ 8 * L_r ^ 2) +
        1 / (r ^ 8 * L_r ^ 4))) ≤
      C_maj2 * (1 / L_r) := by
    have hdisc_le : (1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 / (r ^ 8 * L_r ^ 2) ≤
        (1 / 16 : ℝ) / (r ^ 8 * L_r ^ 4) := by
      have h1 := div_le_div_of_nonneg_right hdepth.2.1 (by positivity : 0 ≤ r ^ 8 * L_r ^ 2)
      have heq : (1 / (16 * L_r ^ 2)) / (r ^ 8 * L_r ^ 2) =
          (1 / 16 : ℝ) / (r ^ 8 * L_r ^ 4) := by
        have hr8 : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
        have hLne : L_r ≠ 0 := hLr_pos.ne'
        field_simp [hr8, hLne]
      rwa [heq] at h1
    have hsum_le : (1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 / (r ^ 8 * L_r ^ 2) +
        1 / (r ^ 8 * L_r ^ 4) ≤
        (1 / 16 + 1 : ℝ) / (r ^ 8 * L_r ^ 4) := by
      rw [add_div]
      exact add_le_add hdisc_le le_rfl
    have hcrem_le : C_rem * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 / (r ^ 8 * L_r ^ 2) +
        1 / (r ^ 8 * L_r ^ 4)) ≤
        (C_rem + 1) * ((1 / 16 + 1 : ℝ) / (r ^ 8 * L_r ^ 4)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le hC_rem
      have h2 : C_rem * ((1 / 16 + 1 : ℝ) / (r ^ 8 * L_r ^ 4)) ≤
          (C_rem + 1) * ((1 / 16 + 1 : ℝ) / (r ^ 8 * L_r ^ 4)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact h1.trans h2
    calc twoLoopMatchWeight κ Λ_YM r *
            (C_rem * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 / (r ^ 8 * L_r ^ 2) +
              1 / (r ^ 8 * L_r ^ 4)))
        ≤ (r ^ 8 * (4 * L_r) ^ 3) *
            ((C_rem + 1) * ((1 / 16 + 1 : ℝ) / (r ^ 8 * L_r ^ 4))) :=
          mul_le_mul hwt_le hcrem_le (by positivity) (by positivity)
      _ = C_maj2 * (1 / L_r) := by
          dsimp only [C_maj2]
          have hr8 : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
          have hLne : L_r ≠ 0 := hLr_pos.ne'
          field_simp [hr8, hLne]
          ring
  dsimp only [L_r] at hterm1 hterm2
  rw [mul_add]
  exact (add_le_add hterm1 hterm2).trans hmaj_ε

/-- **`SFTM0` (`unalignedCoarseRounding_singleLogDepth_pos_floor_foil`).**
    Foil W2-3A: for `0 < ℓ_conf`, `0 < M₁`, `0 < c_AF`, `0 ≤ κ`, and `0 < Λ_YM`, perturbing the
    pair separation `r` by half a coarse cell `a_{s₁(r)} / 2` at single `logSubgridDepth r`
    (`s₁(r) := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r`) leaves a strictly positive
    asymptotic floor `c_AF / 64 > 0` under `twoLoopMatchWeight κ Λ_YM r`, preventing convergence
    to `0` as `r → 0+`. -/
theorem unalignedCoarseRounding_singleLogDepth_pos_floor_foil
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁)
    {c_AF κ Λ_YM : ℝ} (hc_AF : 0 < c_AF) (hκ : 0 ≤ κ) (hΛ : 0 < Λ_YM) :
    0 < c_AF / 64 ∧
    (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      let s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
      let a₁ := twoLoopSpacing ℓ_conf M₁ s₁
      c_AF / 64 ≤
        twoLoopMatchWeight κ Λ_YM r *
          |twoLoopModelRadial c_AF κ Λ_YM (r + a₁ / 2) -
            twoLoopModelRadial c_AF κ Λ_YM r|) ∧
    ¬ Tendsto
      (fun r : ℝ ↦
        let s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
        let a₁ := twoLoopSpacing ℓ_conf M₁ s₁
        twoLoopMatchWeight κ Λ_YM r *
          |twoLoopModelRadial c_AF κ Λ_YM (r + a₁ / 2) -
            twoLoopModelRadial c_AF κ Λ_YM r|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hfloor_pos : 0 < c_AF / 64 := by positivity
  have hL_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_log_inv_scale one_pos
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).congr fun _ ↦ by
        simp only [one_mul]
  have hcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ :=
    lt_min (by norm_num) (div_pos hℓ (by positivity))
  have hle_cap : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      r ≤ movingOctaveRadiusCap ℓ_conf M₁ := by
    have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < movingOctaveRadiusCap ℓ_conf M₁ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hcap_pos)
    exact hlt.mono fun _ h ↦ h.le
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      let s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
      let a₁ := twoLoopSpacing ℓ_conf M₁ s₁
      c_AF / 64 ≤
        twoLoopMatchWeight κ Λ_YM r *
          |twoLoopModelRadial c_AF κ Λ_YM (r + a₁ / 2) -
            twoLoopModelRadial c_AF κ Λ_YM r| := by
    filter_upwards [self_mem_nhdsWithin, hle_cap,
      hL_top.eventually_ge_atTop
        (max (Real.exp 1) (2 * |Real.log Λ_YM| + 4 * κ + 32))] with r hr_mem hr_cap hL_big
    dsimp only
    have hr_pos : 0 < r := hr_mem
    set L_r : ℝ := Real.log (1 / r)
    have hL_e : Real.exp 1 ≤ L_r := (le_max_left _ _).trans hL_big
    have hL_32 : 2 * |Real.log Λ_YM| + 4 * κ + 32 ≤ L_r := (le_max_right _ _).trans hL_big
    have hLr_ge32 : 32 ≤ L_r := by linarith [abs_nonneg (Real.log Λ_YM)]
    have hLr_pos : 0 < L_r := by linarith
    have h4κ_le : 4 * κ ≤ L_r := by linarith [abs_nonneg (Real.log Λ_YM)]
    set s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
    set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    have hwin := movingOctaveSel_spacing_and_log_window hℓ hM₁ (logSubgridDepth r) hr_pos hr_cap
    have hdepth := logSubgridDepth_pow_and_log_bounds hr_pos hL_e
    have ha₁_pos : 0 < a₁ := (twoLoopSpacing_properties hℓ hM₁).1 s₁
    have hpow_le : (2 : ℝ) ^ (logSubgridDepth r) ≤ 8 * L_r := by
      have hexp_pow : (2 : ℝ) ^ (logSubgridDepth r) =
          Real.exp ((logSubgridDepth r : ℝ) * Real.log 2) := by
        rw [mul_comm (logSubgridDepth r : ℝ) (Real.log 2),
          ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
      have hexp_hi : Real.exp (Real.log L_r + 3 * Real.log 2) = 8 * L_r := by
        rw [Real.exp_add, Real.exp_log hLr_pos]
        have h8 : Real.exp (3 * Real.log 2) = 8 := by
          have h23 : (3 : ℝ) * Real.log 2 = Real.log 8 := by
            have h8p : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
            rw [h8p, Real.log_pow]; norm_num
          rw [h23, Real.exp_log (by norm_num)]
        rw [h8]; ring
      rw [hexp_pow, ← hexp_hi]
      exact Real.exp_le_exp.mpr hdepth.2.2
    set t : ℝ := a₁ / (2 * r)
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_hi : t ≤ 1 / 8 := by
      have ha_hi : a₁ ≤ r / (4 * L_r) :=
        hwin.2.2.1.trans
          (div_le_div_of_nonneg_left hr_pos.le (by positivity) hdepth.1)
      have ht_Lr : t ≤ 1 / (8 * L_r) := by
        dsimp only [t]
        calc a₁ / (2 * r) ≤ (r / (4 * L_r)) / (2 * r) :=
              div_le_div_of_nonneg_right ha_hi (by positivity)
          _ = 1 / (8 * L_r) := by field_simp [hr_pos.ne', hLr_pos.ne']; ring
      exact ht_Lr.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have ht_lo : 1 / (32 * L_r) ≤ t := by
      have ha_lo : r / (8 * L_r) ≤ 2 * a₁ :=
        (div_le_div_of_nonneg_left hr_pos.le
          (pow_pos two_pos (logSubgridDepth r)) hpow_le).trans hwin.2.2.2.1.le
      have hdiv : (r / (8 * L_r)) / (4 * r) ≤ (2 * a₁) / (4 * r) :=
        div_le_div_of_nonneg_right ha_lo (by positivity)
      have h1 : (r / (8 * L_r)) / (4 * r) = 1 / (32 * L_r) := by
        field_simp [hr_pos.ne', hLr_pos.ne']; ring
      have h2 : (2 * a₁) / (4 * r) = t := by
        dsimp only [t]; field_simp [hr_pos.ne']; ring
      rwa [h1, h2] at hdiv
    set r_sh : ℝ := r + a₁ / 2
    have hr_sh_eq : r_sh = r * (1 + t) := by
      dsimp only [r_sh, t]; field_simp [hr_pos.ne']
    have hr_sh_pos : 0 < r_sh := by dsimp only [r_sh]; positivity
    set u_r : ℝ := Real.log (1 / (Λ_YM * r))
    set u_sh : ℝ := Real.log (1 / (Λ_YM * r_sh))
    have hu_r_lo : L_r / 2 ≤ u_r := by
      have hu_eq : u_r = L_r - Real.log Λ_YM := by
        dsimp only [u_r, L_r]
        rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hΛ.ne' hr_pos.ne']
        ring
      rw [hu_eq]
      linarith [le_abs_self (Real.log Λ_YM), hL_32]
    have hu_sh_eq : u_sh = u_r - Real.log (1 + t) := by
      dsimp only [u_sh, u_r]
      rw [hr_sh_eq]
      have hrew : 1 / (Λ_YM * (r * (1 + t))) = (1 / (Λ_YM * r)) / (1 + t) := by
        field_simp [hΛ.ne', hr_pos.ne', (by linarith : 1 + t ≠ 0)]
      rw [hrew, Real.log_div (one_div_pos.mpr (mul_pos hΛ hr_pos)).ne' (by linarith)]
    have hlog1t_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hlog1t_le : Real.log (1 + t) ≤ t := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
      linarith
    have hu_sh_le : u_sh ≤ u_r := by rw [hu_sh_eq]; linarith
    have hu_diff_le : u_r - u_sh ≤ t := by rw [hu_sh_eq]; linarith
    have hu_sh_lo : L_r / 4 ≤ u_sh := by rw [hu_sh_eq]; linarith
    have hu_sh_gt1 : 1 < u_sh := by linarith
    have hu_r_gt1 : 1 < u_r := lt_of_lt_of_le hu_sh_gt1 hu_sh_le
    set ℓ_r : ℝ := twoLoopLog κ Λ_YM r
    set ℓ_sh : ℝ := twoLoopLog κ Λ_YM r_sh
    have hℓ_r_lo : L_r / 2 ≤ ℓ_r := by
      dsimp only [ℓ_r]; unfold twoLoopLog
      linarith [mul_nonneg hκ (Real.log_nonneg hu_r_gt1.le)]
    have hℓ_r_ge8 : 8 ≤ ℓ_r := by linarith
    have hℓ_r_pos : 0 < ℓ_r := by linarith
    have hℓ_sh_pos : 0 < ℓ_sh := by
      dsimp only [ℓ_sh]; unfold twoLoopLog
      have h1 : 0 ≤ κ * Real.log u_sh := mul_nonneg hκ (Real.log_nonneg hu_sh_gt1.le)
      linarith
    have hℓ_sh_le : ℓ_sh ≤ ℓ_r := by
      dsimp only [ℓ_sh, ℓ_r]; unfold twoLoopLog
      have hlu : Real.log u_sh ≤ Real.log u_r :=
        Real.log_le_log (lt_trans zero_lt_one hu_sh_gt1) hu_sh_le
      linarith [mul_le_mul_of_nonneg_left hlu hκ]
    have hℓ_diff : ℓ_r - ℓ_sh ≤ 2 * t := by
      have hlu_bd := abs_log_sub_log_le_of_ge (by positivity : 0 < L_r / 4)
        (by linarith : L_r / 4 ≤ u_r) hu_sh_lo
      have hlu_nn : 0 ≤ Real.log u_r - Real.log u_sh :=
        sub_nonneg.mpr (Real.log_le_log (lt_trans zero_lt_one hu_sh_gt1) hu_sh_le)
      rw [abs_of_nonneg hlu_nn, abs_of_nonneg (sub_nonneg.mpr hu_sh_le)] at hlu_bd
      have hlu_t : Real.log u_r - Real.log u_sh ≤ 4 * t / L_r := by
        have h1 : (u_r - u_sh) / (L_r / 4) ≤ t / (L_r / 4) :=
          div_le_div_of_nonneg_right hu_diff_le (by positivity)
        have h2 : t / (L_r / 4) = 4 * t / L_r := by field_simp [hLr_pos.ne']
        linarith
      have hκ_lu : κ * (Real.log u_r - Real.log u_sh) ≤ t := by
        calc κ * (Real.log u_r - Real.log u_sh)
            ≤ κ * (4 * t / L_r) := mul_le_mul_of_nonneg_left hlu_t hκ
          _ = ((4 * κ) / L_r) * t := by ring
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right ((div_le_one hLr_pos).mpr h4κ_le) ht_pos.le
          _ = t := one_mul t
      dsimp only [ℓ_r, ℓ_sh]; unfold twoLoopLog
      linarith
    have hℓ_ratio : (1 - t / 4) * ℓ_r ≤ ℓ_sh := by
      have h1 : 2 * t ≤ (t / 4) * ℓ_r := by
        have hm := mul_le_mul_of_nonneg_left hℓ_r_ge8
          (div_nonneg ht_pos.le (by norm_num : (0 : ℝ) ≤ 4))
        linarith
      linarith
    have hℓ2_lo : (1 - t / 2) * ℓ_r ^ 2 ≤ ℓ_sh ^ 2 := by
      have hsq : ((1 - t / 4) * ℓ_r) ^ 2 ≤ ℓ_sh ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hℓ_r_pos.le) hℓ_ratio 2
      have hrem : 0 ≤ (t ^ 2 / 16) * ℓ_r ^ 2 := by positivity
      linarith [hsq, hrem, (by ring : ((1 - t / 4) * ℓ_r) ^ 2 =
        (1 - t / 2) * ℓ_r ^ 2 + (t ^ 2 / 16) * ℓ_r ^ 2)]
    have hp8_lo : 1 + 8 * t ≤ (1 + t) ^ 8 := by
      have hrem : 0 ≤ 28 * t ^ 2 + 56 * t ^ 3 + 70 * t ^ 4 + 56 * t ^ 5 +
          28 * t ^ 6 + 8 * t ^ 7 + t ^ 8 := by positivity
      linarith [(by ring : (1 + t) ^ 8 - (1 + 8 * t) =
        28 * t ^ 2 + 56 * t ^ 3 + 70 * t ^ 4 + 56 * t ^ 5 +
          28 * t ^ 6 + 8 * t ^ 7 + t ^ 8)]
    have hp8_hi : (1 + t) ^ 8 ≤ 4 := by
      have h98 : 1 + t ≤ 9 / 8 := by linarith
      exact (pow_le_pow_left₀ (by positivity) h98 8).trans (by norm_num)
    set D_r : ℝ := r ^ 8 * ℓ_r ^ 2
    set D_sh : ℝ := r_sh ^ 8 * ℓ_sh ^ 2
    have hDr_pos : 0 < D_r := by dsimp only [D_r]; positivity
    have hDsh_pos : 0 < D_sh := by dsimp only [D_sh]; positivity
    have hD_lo : (1 + 4 * t) * D_r ≤ D_sh := by
      have hm := mul_le_mul hp8_lo hℓ2_lo
        (mul_nonneg (by linarith) (sq_nonneg ℓ_r)) (by positivity)
      have hpoly : 1 + 4 * t ≤ (1 + 8 * t) * (1 - t / 2) := by
        have hnn : 0 ≤ t * (7 / 2 - 4 * t) := mul_nonneg ht_pos.le (by linarith)
        linarith [(by ring : (1 + 8 * t) * (1 - t / 2) - (1 + 4 * t) =
          t * (7 / 2 - 4 * t))]
      calc (1 + 4 * t) * D_r
          = r ^ 8 * ((1 + 4 * t) * ℓ_r ^ 2) := by dsimp only [D_r]; ring
        _ ≤ r ^ 8 * (((1 + 8 * t) * (1 - t / 2)) * ℓ_r ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpoly (by positivity)) (by positivity)
        _ = r ^ 8 * ((1 + 8 * t) * ((1 - t / 2) * ℓ_r ^ 2)) := by ring
        _ ≤ r ^ 8 * ((1 + t) ^ 8 * ℓ_sh ^ 2) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = D_sh := by dsimp only [D_sh]; rw [hr_sh_eq, mul_pow]; ring
    have hD_hi : D_sh ≤ 4 * D_r := by
      have hℓ2_le : ℓ_sh ^ 2 ≤ ℓ_r ^ 2 := pow_le_pow_left₀ hℓ_sh_pos.le hℓ_sh_le 2
      have hm := mul_le_mul hp8_hi hℓ2_le (by positivity) (by positivity)
      calc D_sh = r ^ 8 * ((1 + t) ^ 8 * ℓ_sh ^ 2) := by
            dsimp only [D_sh]; rw [hr_sh_eq, mul_pow]; ring
        _ ≤ r ^ 8 * (4 * ℓ_r ^ 2) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 4 * D_r := by dsimp only [D_r]; ring
    have hmod_le : twoLoopModelRadial c_AF κ Λ_YM r_sh ≤ twoLoopModelRadial c_AF κ Λ_YM r := by
      change c_AF / D_sh ≤ c_AF / D_r
      have hDr_le : D_r ≤ D_sh := by
        have h0 : 0 ≤ 4 * t * D_r := mul_nonneg (by positivity) hDr_pos.le
        linarith [hD_lo]
      exact div_le_div_of_nonneg_left hc_AF.le hDr_pos hDr_le
    have habs_eq : |twoLoopModelRadial c_AF κ Λ_YM r_sh - twoLoopModelRadial c_AF κ Λ_YM r| =
        c_AF * (D_sh - D_r) / (D_r * D_sh) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmod_le)]
      change c_AF / D_r - c_AF / D_sh = c_AF * (D_sh - D_r) / (D_r * D_sh)
      field_simp [hDr_pos.ne', hDsh_pos.ne']
    have hquot_lo : c_AF * t / D_r ≤ c_AF * (D_sh - D_r) / (D_r * D_sh) := by
      have hDr_le : D_r ≤ D_sh := by
        have h0 : 0 ≤ 4 * t * D_r := mul_nonneg (by positivity) hDr_pos.le
        linarith [hD_lo]
      have hnum : 4 * c_AF * t * D_r ≤ c_AF * (D_sh - D_r) := by
        have hm := mul_le_mul_of_nonneg_left hD_lo hc_AF.le
        linarith [(by ring : c_AF * ((1 + 4 * t) * D_r) = c_AF * D_r + 4 * c_AF * t * D_r),
          (by ring : c_AF * (D_sh - D_r) = c_AF * D_sh - c_AF * D_r)]
      have hden : D_r * D_sh ≤ 4 * D_r ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hD_hi hDr_pos.le
        linarith [(by ring : D_r * (4 * D_r) = 4 * D_r ^ 2)]
      calc c_AF * t / D_r = (4 * c_AF * t * D_r) / (4 * D_r ^ 2) := by
            field_simp [hDr_pos.ne']
        _ ≤ (c_AF * (D_sh - D_r)) / (D_r * D_sh) :=
            div_le_div₀ (mul_nonneg hc_AF.le (sub_nonneg.mpr hDr_le))
              hnum (mul_pos hDr_pos hDsh_pos) hden
    have hwt_eq : twoLoopMatchWeight κ Λ_YM r = D_r * ℓ_r := by
      unfold twoLoopMatchWeight
      change r ^ 8 * |ℓ_r| ^ 3 = D_r * ℓ_r
      rw [abs_of_pos hℓ_r_pos]
      dsimp only [D_r]; ring
    rw [habs_eq, hwt_eq]
    calc c_AF / 64
        = c_AF * (L_r / 2) * (1 / (32 * L_r)) := by field_simp [hLr_pos.ne']; ring
      _ ≤ c_AF * ℓ_r * t := by
          have hm := mul_le_mul hℓ_r_lo ht_lo (by positivity) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm hc_AF.le
          linarith [(by ring : c_AF * (L_r / 2 * (1 / (32 * L_r))) =
            c_AF * (L_r / 2) * (1 / (32 * L_r))),
            (by ring : c_AF * (ℓ_r * t) = c_AF * ℓ_r * t)]
      _ = (D_r * ℓ_r) * (c_AF * t / D_r) := by field_simp [hDr_pos.ne']
      _ ≤ (D_r * ℓ_r) * (c_AF * (D_sh - D_r) / (D_r * D_sh)) :=
          mul_le_mul_of_nonneg_left hquot_lo (by positivity)
  refine ⟨hfloor_pos, hev, ?_⟩
  intro htend
  have hlt := htend.eventually (Iio_mem_nhds hfloor_pos)
  have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r, hge, hlt_r⟩ := @Filter.Eventually.exists _ _ _ hnebot (hev.and hlt)
  dsimp only at hge hlt_r
  linarith

/-! ## Section 1 (SFTM1). Small-field two-loop subgrid RG transfer and schedule-automatic hmatch -/

/-- Small-field tadpole-renormalized two-loop coarse-to-pair RG transfer hypothesis on
    `spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)` along
    `twoLoopBetaSchedule G_sc L_sc β_cross δβ`: after `(m - s₁(r))` two-loop RG block steps down to
    `s₁(r) := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r`, `condSiteCorr2Match4D` matches the
    octave-`s₁(r)` pair propagator `c_AF / (d_x^8 * (coarsePairTwoLoopEffLog ...)^2)` up to
    `O(2^{-2 * logSubgridDepth r})` Brillouin discretization, `O(1 / (log(1 / r))^4)` higher-loop /
    quartic saddle remainder, the `|δβ (s₁(r))|` scheme-remainder shift, and the `m → ∞` fine-grid
    rounding tail `ε_fine r m → 0`. -/
def SmallFieldTwoLoopSubgridRGTransferHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross C_match : ℝ) (δβ : ℕ → ℝ) : Prop :=
  ∃ (ε₀ r_rg C_rem : ℝ) (ε_fine : ℝ → ℕ → ℝ),
    0 < ε₀ ∧ 0 < r_rg ∧ 0 ≤ C_rem ∧
    (∀ r : ℝ, 0 < r → r ≤ r_rg → Tendsto (ε_fine r) atTop (𝓝 0)) ∧
    ∀ (r : ℝ), 0 < r → r ≤ r_rg → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
    ∀ᶠ m : ℕ in atTop,
      ∀ (_hsm : movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let s₁ := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
        let N_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
        let β_m := twoLoopBetaSchedule G_sc L_sc β_cross δβ m
        let φ_m := rescaledCubeField L_sc.carrier Z_m β_m (cube4 N_m)
        let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
        let d_x := euclidNorm4 (x 0 - x 1)
        let c_AF := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
        let ℓ_eff := coarsePairTwoLoopEffLog F_sc ℓ_conf M₁ β_cross C_match
          (twoLoopRatio4D G_sc L_sc) r d_x
        |condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq β_m (cube4 N_m) a_m E_m φ_m x -
            c_AF / (d_x ^ 8 * ℓ_eff ^ 2)| ≤
          C_rem * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 /
              (r ^ 8 * (Real.log (1 / r)) ^ 2) +
            1 / (r ^ 8 * (Real.log (1 / r)) ^ 4) +
            |δβ s₁| / (r ^ 8 * (Real.log (1 / r)) ^ 3)) +
          ε_fine r m

private lemma tendsto_movingOctaveSel_logSubgrid_atTop (ℓ_conf : ℝ) (M₁ : ℕ) :
    Tendsto (fun r : ℝ ↦ movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_log_inv_scale one_pos
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).congr fun _ ↦ by
        simp only [one_mul]
  have hll_top : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / r)) / Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Tendsto.atTop_div_const hlog2 (Real.tendsto_log_atTop.comp hL_top)
  refine tendsto_atTop.mpr fun N ↦ ?_
  filter_upwards [hll_top.eventually_ge_atTop (N : ℝ)] with r hr
  have h1 : (N : ℝ) ≤ (Nat.ceil (Real.log (Real.log (1 / r)) / Real.log 2) : ℝ) :=
    hr.trans (Nat.le_ceil _)
  have h2 : N ≤ Nat.ceil (Real.log (Real.log (1 / r)) / Real.log 2) := Nat.cast_le.mp h1
  have h3 : N ≤ logSubgridDepth r := h2.trans (Nat.le_add_right _ 2)
  exact h3.trans (Nat.le_add_left _ _)

/-- **`SFTM1` (`spanningCutSetLogSubgridTwoLoopCoarse_of_smallFieldSubgridRG`).**
    Combines `SmallFieldTwoLoopSubgridRGTransferHyp` with
    `coarsePairTwoLoopModel_weighted_diff_tendsto_zero` and `Tendsto δβ atTop (𝓝 0)` to prove
    pinned log-subgrid two-loop conditional matching at the Hasenfratz scale
    `Λ_YM := hasenfratzLambdaYM F_sc ℓ_conf M₁ β_cross C_match`, and discharges
    `SpanningCutSetLogSubgridTwoLoopCoarseHyp`. -/
theorem spanningCutSetLogSubgridTwoLoopCoarse_of_smallFieldSubgridRG
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross C_match : ℝ) {δβ : ℕ → ℝ} (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (htrans : SmallFieldTwoLoopSubgridRGTransferHyp L_sc F_sc ℓ_conf M₁ K β_cross C_match δβ) :
    let Λ_YM := hasenfratzLambdaYM F_sc ℓ_conf M₁ β_cross C_match
    let β_sc := twoLoopBetaSchedule G_sc L_sc β_cross δβ
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            let N_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
            let φ_m := rescaledCubeField L_sc.carrier Z_m (β_sc m) (cube4 N_m)
            let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
            twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM r *
              |condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m E_m
                  φ_m x -
                twoLoopModelRadial
                  (cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc))
                  (twoLoopRatio4D G_sc L_sc) Λ_YM (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  dsimp only
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set Λ_YM := hasenfratzLambdaYM F_sc ℓ_conf M₁ β_cross C_match
  have hΛ : 0 < Λ_YM := (movingOctave_s1_log_cancellation F_sc hℓ hM₁ β_cross C_match).1
  set c_AF := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
  have hc_AF : 0 < c_AF := by
    unfold c_AF cAFCube
    have hd_pos : (0 : ℝ) < (L_sc.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L_sc.carrier.two_le_dim)
    have hcR_pos : 0 < killingRatio L_sc := killingRatio_pos L_sc
    have hdim_pos : (0 : ℝ) < (simpleLieDim L_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc))
    positivity
  set κ := twoLoopRatio4D G_sc L_sc
  have hκ : 0 ≤ κ := by dsimp only [κ]; rw [twoLoopRatio4D_eq G_sc L_sc]; norm_num
  obtain ⟨ε₀, r_rg, C_rem, ε_fine, hε₀, hr_rg, hC_rem, hfine_zero, hrg_bd⟩ := htrans
  have hpinned : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop,
        ∀ (_hsm : movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let N_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
          let β_m := twoLoopBetaSchedule G_sc L_sc β_cross δβ m
          let φ_m := rescaledCubeField L_sc.carrier Z_m β_m (cube4 N_m)
          let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
          twoLoopMatchWeight κ Λ_YM r *
            |condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq β_m (cube4 N_m) a_m E_m φ_m x -
              twoLoopModelRadial c_AF κ Λ_YM (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₁, hr₁_pos, hr₁_mod⟩ :=
      coarsePairTwoLoopModel_weighted_diff_tendsto_zero F_sc hℓ hM₁ β_cross C_match hc_AF hκ hC_rem
        (ε / 3) (by positivity)
    have hL_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      (tendsto_log_inv_scale one_pos
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).congr fun _ ↦ by
          simp only [one_mul]
    have hu_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_log_inv_scale hΛ self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    have hδ_s1_zero : Tendsto
        (fun r : ℝ ↦ 64 * (C_rem + 1) *
          |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)|)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have habs0 : Tendsto (fun m : ℕ ↦ |δβ m|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hδ_zero.abs
      simpa only [mul_zero, Function.comp_apply] using
        (habs0.comp (tendsto_movingOctaveSel_logSubgrid_atTop ℓ_conf M₁)).const_mul
          (64 * (C_rem + 1))
    have hrat_ur : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (κ + 1) * Real.log (Real.log (1 / (Λ_YM * r))) ≤ Real.log (1 / (Λ_YM * r)) := by
      have hsub : Tendsto (fun u : ℝ ↦ (κ + 1) * (Real.log u / u)) atTop (𝓝 0) := by
        simpa only [mul_zero, id_eq] using
          (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (κ + 1)
      filter_upwards [(hsub.comp hu_top).eventually (Iic_mem_nhds one_pos),
        hu_top.eventually_gt_atTop 1] with r hr hu1
      dsimp only [Function.comp_apply] at hr
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at hr
      linarith
    have hev_δ : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        1 < Real.log (1 / (Λ_YM * r)) ∧
        2 * |Real.log Λ_YM| + 2 ≤ Real.log (1 / r) ∧
        (κ + 1) * Real.log (Real.log (1 / (Λ_YM * r))) ≤ Real.log (1 / (Λ_YM * r)) ∧
        64 * (C_rem + 1) * |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)| ≤ ε / 3 := by
      filter_upwards [hu_top.eventually_gt_atTop 1,
        hL_top.eventually_ge_atTop (2 * |Real.log Λ_YM| + 2),
        hrat_ur, hδ_s1_zero.eventually (Iic_mem_nhds (by positivity : 0 < ε / 3))]
        with r h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_δ
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := hev_δ
    set r₀ : ℝ := min r_rg (min r₁ (ρ₂ / 2))
    have hr₀_pos : 0 < r₀ := lt_min hr_rg (lt_min hr₁_pos (half_pos hρ₂_pos))
    refine ⟨r₀, hr₀_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    have hr_lerg : r ≤ r_rg := hr_le.trans (min_le_left _ _)
    have hr_le1 : r ≤ r₁ := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_le2 : r ≤ ρ₂ / 2 := hr_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr_dist : dist r 0 < ρ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; linarith
    obtain ⟨hu1, hL_2Λ, hrat_r, hδ_ε3⟩ :=
      hρ₂ ⟨Metric.mem_ball.mpr hr_dist, hr_pos⟩
    set wt_r : ℝ := twoLoopMatchWeight κ Λ_YM r
    have hwt_nn : 0 ≤ wt_r := twoLoopMatchWeight_nonneg _ _ _
    have hwt_64 : wt_r ≤ 64 * r ^ 8 * (Real.log (1 / r)) ^ 3 := by
      have hLr_pos : 0 < Real.log (1 / r) := by linarith [abs_nonneg (Real.log Λ_YM)]
      have hu_le : Real.log (1 / (Λ_YM * r)) ≤ 2 * Real.log (1 / r) := by
        rw [one_div, Real.log_inv, Real.log_mul hΛ.ne' hr_pos.ne']
        have h1 : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
        have hneg : -|Real.log Λ_YM| ≤ Real.log Λ_YM := (abs_le.mp le_rfl).1
        linarith
      have hℓ_pos : 0 < twoLoopLog κ Λ_YM r := by
        unfold twoLoopLog
        linarith [mul_nonneg hκ (Real.log_nonneg hu1.le)]
      have hℓ_le : twoLoopLog κ Λ_YM r ≤ 4 * Real.log (1 / r) := by
        unfold twoLoopLog
        have h1 : κ * Real.log (Real.log (1 / (Λ_YM * r))) ≤
            (κ + 1) * Real.log (Real.log (1 / (Λ_YM * r))) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hu1.le)
        linarith
      dsimp only [wt_r]; unfold twoLoopMatchWeight
      rw [abs_of_pos hℓ_pos]
      calc r ^ 8 * (twoLoopLog κ Λ_YM r) ^ 3
          ≤ r ^ 8 * (4 * Real.log (1 / r)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ_pos.le hℓ_le 3) (by positivity)
        _ = 64 * r ^ 8 * (Real.log (1 / r)) ^ 3 := by ring
    set η_r : ℝ := (ε / 3) / (wt_r + 1)
    have hη_pos : 0 < η_r := div_pos (by positivity) (by linarith)
    filter_upwards [hrg_bd r hr_pos hr_lerg hδ h4δ,
      (hfine_zero r hr_pos hr_lerg).eventually (Iic_mem_nhds hη_pos)]
      with m hm_rg hm_fine hsm x hx0 hx1
    dsimp only
    have h1 := hm_rg hsm x hx0 hx1
    dsimp only at h1
    have hmod := hr₁_mod r hr_pos hr_le1 hδ h4δ x hx0 hx1
    dsimp only at hmod
    set N_m := twoLoopTorusSide M₁ K m
    set a_m := twoLoopSpacing ℓ_conf M₁ m
    set Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
    set β_m := twoLoopBetaSchedule G_sc L_sc β_cross δβ m
    set φ_m := rescaledCubeField L_sc.carrier Z_m β_m (cube4 N_m)
    set E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
    set d_x := euclidNorm4 (x 0 - x 1)
    set ℓ_eff := coarsePairTwoLoopEffLog F_sc ℓ_conf M₁ β_cross C_match κ r d_x
    have htri := abs_add_le
      (condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq β_m (cube4 N_m) a_m E_m φ_m x -
        c_AF / (d_x ^ 8 * ℓ_eff ^ 2))
      (c_AF / (d_x ^ 8 * ℓ_eff ^ 2) - twoLoopModelRadial c_AF κ Λ_YM d_x)
    rw [sub_add_sub_cancel] at htri
    have hLr_pos : 0 < Real.log (1 / r) := by linarith [abs_nonneg (Real.log Λ_YM)]
    have hδ_term : wt_r * (C_rem * |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)| /
        (r ^ 8 * (Real.log (1 / r)) ^ 3)) ≤ ε / 3 := by
      calc wt_r * (C_rem * |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)| /
              (r ^ 8 * (Real.log (1 / r)) ^ 3))
          ≤ (64 * r ^ 8 * (Real.log (1 / r)) ^ 3) *
              ((C_rem + 1) * |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)| /
                (r ^ 8 * (Real.log (1 / r)) ^ 3)) :=
            mul_le_mul hwt_64
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (by positivity))
              (by positivity) (by positivity)
        _ = 64 * (C_rem + 1) * |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)| := by
            have hr8 : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
            have hL3 : (Real.log (1 / r)) ^ 3 ≠ 0 := pow_ne_zero 3 hLr_pos.ne'
            field_simp [hr8, hL3]
        _ ≤ ε / 3 := hδ_ε3
    have hfine_term : wt_r * ε_fine r m ≤ ε / 3 := by
      calc wt_r * ε_fine r m
          ≤ wt_r * η_r := mul_le_mul_of_nonneg_left hm_fine hwt_nn
        _ ≤ (wt_r + 1) * η_r := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
        _ = ε / 3 := mul_div_cancel₀ (ε / 3) (by linarith : wt_r + 1 ≠ 0)
    have hmul_tri := mul_le_mul_of_nonneg_left htri hwt_nn
    have hmul_h1 := mul_le_mul_of_nonneg_left h1 hwt_nn
    linarith [(by ring : wt_r *
      (C_rem * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 / (r ^ 8 * (Real.log (1 / r)) ^ 2) +
          1 / (r ^ 8 * (Real.log (1 / r)) ^ 4) +
          |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)| /
            (r ^ 8 * (Real.log (1 / r)) ^ 3)) +
        ε_fine r m +
        |c_AF / (d_x ^ 8 * ℓ_eff ^ 2) - twoLoopModelRadial c_AF κ Λ_YM d_x|) =
      wt_r * (|c_AF / (d_x ^ 8 * ℓ_eff ^ 2) - twoLoopModelRadial c_AF κ Λ_YM d_x| +
        C_rem * ((1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 / (r ^ 8 * (Real.log (1 / r)) ^ 2) +
          1 / (r ^ 8 * (Real.log (1 / r)) ^ 4))) +
      wt_r * (C_rem * |δβ (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)| /
        (r ^ 8 * (Real.log (1 / r)) ^ 3)) +
      wt_r * ε_fine r m)]
  exact ⟨⟨ε₀, hε₀, hpinned⟩, ⟨ε₀, Λ_YM, hε₀, hΛ, hpinned⟩⟩

/-- **`SFTM1` (`hmatch_twoLoopSchedule_of_smallFieldSubgridRG`).**
    Under carrier agreement (`F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq`,
    `F_sc.c_R = killingRatio L_sc`), `2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross`, and
    `Tendsto δβ atTop (𝓝 0)`, automatically discharges `Tendsto (twoLoopBetaSchedule G_sc L_sc
    β_cross δβ) atTop atTop` via `twoLoopBetaSchedule_pos_and_tendsto_atTop` and proves all five
    `hmatch` conjuncts at `c_AF := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)` and
    `Λ_YM := hasenfratzLambdaYM F_sc ℓ_conf M₁ β_cross C_match`, together with `hcoarse_af`. -/
theorem hmatch_twoLoopSchedule_of_smallFieldSubgridRG
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross)
    (C_match : ℝ) {δβ : ℕ → ℝ} (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (htrans : SmallFieldTwoLoopSubgridRGTransferHyp L_sc F_sc ℓ_conf M₁ K β_cross C_match δβ) :
    let c_AF := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
    let Λ_YM := hasenfratzLambdaYM F_sc ℓ_conf M₁ β_cross C_match
    let β_sc := twoLoopBetaSchedule G_sc L_sc β_cross δβ
    0 < c_AF ∧ 0 < Λ_YM ∧
    (∃ mdl₂ : ℝ → ℝ,
      ContinuousOn mdl₂ (Set.Ioi 0) ∧
      (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r) ∧
      LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
        (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
        (twoLoopSpacing ℓ_conf M₁) β_sc
        (fun m ↦ rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
        (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂) ∧
    (∃ (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ),
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
          let φ_coarse := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
                (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
              twoPointRadialAF (cAFCube L_sc.repDim F_sc.c_R (simpleLieDim L_sc))
                (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  dsimp only
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set c_AF := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
  set Λ_YM := hasenfratzLambdaYM F_sc ℓ_conf M₁ β_cross C_match
  set β_sc := twoLoopBetaSchedule G_sc L_sc β_cross δβ
  have hc_AF : 0 < c_AF := by
    unfold c_AF cAFCube
    have hd_pos : (0 : ℝ) < (L_sc.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L_sc.carrier.two_le_dim)
    have hcR_pos : 0 < killingRatio L_sc := killingRatio_pos L_sc
    have hdim_pos : (0 : ℝ) < (simpleLieDim L_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc))
    positivity
  have hΛ : 0 < Λ_YM := (movingOctave_s1_log_cancellation F_sc hℓ hM₁ β_cross C_match).1
  have hc₁_pos : 0 < oneLoopBetaSlope4D G_sc L_sc := (oneLoopSlope_and_dyadicStep_pos G_sc L_sc).1
  have hβ0_top : Tendsto (twoLoopBetaSchedule G_sc L_sc β_cross (fun _ ↦ 0)) atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G_sc L_sc hβc (fun _ ↦ by linarith)).2.2
  have hβ_top : Tendsto β_sc atTop atTop := by
    have hsum : Tendsto (fun m : ℕ ↦ twoLoopBetaSchedule G_sc L_sc β_cross (fun _ ↦ 0) m + δβ m)
        atTop atTop :=
      hβ0_top.atTop_add hδ_zero
    refine hsum.congr fun m ↦ ?_
    dsimp only [β_sc]; unfold twoLoopBetaSchedule; dsimp only; ring
  obtain ⟨⟨ε₀, hε₀, hpinned⟩, _⟩ :=
    spanningCutSetLogSubgridTwoLoopCoarse_of_smallFieldSubgridRG L_sc F_sc hℓ M₁ K β_cross C_match
      hδ_zero htrans
  have hκ_nn : 0 ≤ twoLoopRatio4D G_sc L_sc := by
    rw [twoLoopRatio4D_eq G_sc L_sc]; norm_num
  set r_cut : ℝ := Real.exp (-1) / Λ_YM
  have hrcut_pos : 0 < r_cut := div_pos (Real.exp_pos (-1)) hΛ
  let mdl₂ : ℝ → ℝ := twoLoopModelCut c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r_cut
  have hmdl_cont : ContinuousOn mdl₂ (Set.Ioi 0) :=
    continuousOn_twoLoopModelCut c_AF hκ_nn hΛ
  have hmdl_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r :=
    twoLoopModelCut_eventuallyEq c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM hrcut_pos
  obtain ⟨ε_exc, _, hε_zero, hev_exc⟩ :=
    spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero (M₁ := M₁) F_sc hℓ hε₀ K hβ_top 2
  have hmatch : LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ := by
    intro ε hε
    obtain ⟨r₁, hr₁_pos, hr₁_cond⟩ := hpinned (ε / 2) (half_pos hε)
    refine ⟨min r₁ ((2 / 3 : ℝ) * r_cut), lt_min hr₁_pos (by positivity),
      fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    have hr_le1 : r ≤ r₁ := hr_le.trans (min_le_left _ _)
    have hr_lerc : r ≤ (2 / 3 : ℝ) * r_cut := hr_le.trans (min_le_right _ _)
    set wt_r : ℝ := twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM r
    have hwt_nn : 0 ≤ wt_r := twoLoopMatchWeight_nonneg _ _ _
    set η_r : ℝ := (ε / 2) / (wt_r + 1)
    have hη_pos : 0 < η_r := div_pos (half_pos hε) (by linarith)
    filter_upwards [eventually_ge_atTop (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r),
      hr₁_cond r hr_pos hr_le1 hδ h4δ, hev_exc,
      hε_zero.eventually (Iic_mem_nhds hη_pos)] with m hsm hm_cond hm_exc hm_η x hx0 hx1
    have hdx_hi : euclidNorm4 (x 0 - x 1) ≤ r_cut := by
      have hhi := (pairWindow_dx_sandwich hr_pos hδ h4δ hx0 hx1).2
      linarith
    have hmdl_dx : mdl₂ (euclidNorm4 (x 0 - x 1)) =
        twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM (euclidNorm4 (x 0 - x 1)) := by
      dsimp only [mdl₂]; unfold twoLoopModelCut; rw [min_eq_left hdx_hi]
    rw [hmdl_dx]
    have h1 := hm_cond hsm x hx0 hx1
    dsimp only at h1 hm_exc
    set N_m := twoLoopTorusSide M₁ K m
    set a_m := twoLoopSpacing ℓ_conf M₁ m
    have hφ_eq : faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m) =
      rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
        (cube4 N_m) := by
      unfold faithfulRescaledCubeField rescaledCubeField
      rw [hplaq, hcR]
    have hexc_x := hm_exc (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 2 x i))
    rw [hφ_eq, hplaq] at hexc_x
    change |siteCorr L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 N_m)) 2 x -
      condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m
        (spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m))
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 N_m)) x| ≤ ε_exc m at hexc_x
    have h2 : wt_r *
        |siteCorr L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m
            (rescaledCubeField L_sc.carrier
              (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (cube4 N_m)) 2 x -
          condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m
            (spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m))
            (rescaledCubeField L_sc.carrier
              (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (cube4 N_m)) x| ≤ ε / 2 := by
      calc wt_r * |_ - _|
          ≤ wt_r * η_r := mul_le_mul_of_nonneg_left (hexc_x.trans hm_η) hwt_nn
        _ ≤ (wt_r + 1) * η_r := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) (by linarith : wt_r + 1 ≠ 0)
    have htri := abs_add_le
      (siteCorr L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 N_m)) 2 x -
        condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m
          (spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m))
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 N_m)) x)
      (condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m
          (spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m))
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 N_m)) x -
        twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM (euclidNorm4 (x 0 - x 1)))
    rw [sub_add_sub_cancel] at htri
    have hmul_tri := mul_le_mul_of_nonneg_left htri hwt_nn
    linarith
  exact ⟨hc_AF, hΛ, ⟨mdl₂, hmdl_cont, hmdl_eq, hmatch⟩,
    hcoarse_af_of_hmatch_uvWindow L_sc F_sc hplaq hcR ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch⟩

/-! ## Section 2 (SFTM2). Joint Wave-2 assembly of all three UV-window Layer-2A target bundles -/

/-- **`SFTM2` (`uvWindow_and_J0_twoLoopSchedule_of_wave2_smallField`).**
    Combines the UV-window `hmgf` clause (`1 ≤ R`, `R * a_m ≤ δ_uv / 16`) with all three Wave-2
    small-field hypotheses (`SmallFieldGaussianCoarsePlanarSquareTransferHyp`,
    `SmallFieldWickMidpointExpansionHyp`, and `SmallFieldTwoLoopSubgridRGTransferHyp`) along
    `twoLoopBetaSchedule G_sc L_sc β_cross δβ` (under carrier agreement `d_sc = L_sc.repDim`,
    `F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq`, `F_sc.c_R = killingRatio L_sc`,
    `2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross`, `∀ m, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ m`,
    `Tendsto δβ atTop (𝓝 0)`), discharging schedule divergence internally to assemble
    `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp`, `CoverUVWindowGoodEventTwoLoopLayer2AHyp`,
    and `CoverSpanningCutSetLayer2AHyp` (`J0`) simultaneously. -/
theorem uvWindow_and_J0_twoLoopSchedule_of_wave2_smallField
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross)
    (C_match : ℝ) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq
          (twoLoopBetaSchedule G_sc L_sc β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq
              (twoLoopBetaSchedule G_sc L_sc β_cross δβ m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hwick : SmallFieldWickMidpointExpansionHyp F_sc ℓ_conf M₁ K
      (twoLoopBetaSchedule G_sc L_sc β_cross δβ))
    (hsubgrid : SmallFieldTwoLoopSubgridRGTransferHyp L_sc F_sc ℓ_conf M₁ K β_cross C_match δβ)
    (hgauss : SmallFieldGaussianCoarsePlanarSquareTransferHyp L_sc F_sc hℓ M₁ K
      (twoLoopBetaSchedule G_sc L_sc β_cross δβ)) :
    let β_sc := twoLoopBetaSchedule G_sc L_sc β_cross δβ
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc ∧
    CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc ∧
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  dsimp only
  have hβ_top : Tendsto (twoLoopBetaSchedule G_sc L_sc β_cross δβ) atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G_sc L_sc hβc hδ_lo).2.2
  have hmid :=
    (hmid_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldWick L_sc F_sc hℓ M₁ K).2.1
      hβc hδ_lo hwick
  obtain ⟨_, hΛ, ⟨mdl₂, hmdl_cont, hmdl_eq, hmatch⟩, _⟩ :=
    hmatch_twoLoopSchedule_of_smallFieldSubgridRG L_sc F_sc hplaq hcR hℓ M₁ K hβc C_match
      hδ_zero hsubgrid
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    (hUrs_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldGaussianTransfer
      L_sc F_sc hℓ M₁ K).2.2.1 hβc hδ_lo hgauss
  exact uvWindowSpanningCutSet_and_goodEvent_of_clauses L_sc F_sc hplaq hcR hβ_top
    hC₀ hM_mgf huv_pos huv_le1 hε₀ hmgf hmid hΛ hmdl_cont hmdl_eq hmatch hδ4 hUrs

end

end Aperanton.UVSmallFieldTwoLoopSubgridMatchDischarge4D
