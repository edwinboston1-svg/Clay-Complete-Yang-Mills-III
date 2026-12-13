import Aperanton.FarGeometryCorrelatorClayWeld4D

/-!
# One asymptotic-freedom hypothesis: the two-loop matching of the lattice two-point functions
  gives the leading law, and the route to the Clay-complete target on the correlators asks it once
  (`Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D`)

Staked before any library text of this file in section 13.17 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`SAF0` to `SAF6`. 2026-12-03.

## What this file proves

- `SAF1` (`latticeLeadingMatch_of_twoLoopMatch`): a matching of the lattice site two-point
  functions with a model that equals the two-loop model `twoLoopModelRadial c κ Λ` near `0`, at
  the weight `r ^ 8 |ℓ(r)| ^ 3`, gives the matching with the leading model
  `twoPointRadialAF c` at the weight `r ^ 8 (log (1 / r)) ^ 2`: the hypothesis `hLat_af` of
  the library's routes follows from `hLat_af2`. `SAF1b` (`latticeTwoPointMatch_subseq`): a
  matching passes to every subsequence.
- `SAF0a` (`FreeScheduleLayer3BDataNoAFHyp`) and `SAF0b`
  (`FreeScheduleLayer3BNoAFAtLatticeLimitHyp`), definitions: the bundles `UCC0a` and `UCC0b`
  without the scale `Λ_YM`, the model and the two-loop matching (the first six groups of
  `UCC0a`); the other 37 groups word for word, cut from the statement of `FSW2` by a script.
- `SAF2` (`clayCompleteCorrelator_of_meshContraction_twoLoopMatch_and_layer3B_atLatticeLimit`):
  `UCC1` with `hLat_af` replaced by the two-loop matching along the sequence, and `UCC0b` by
  `SAF0b`.
- `SAF3` (`clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_layer3B_atLatticeLimit`):
  any positive divergent schedule of couplings that is cold at the dyadic sides; the walls
  `hoffB`, `hrot`, the two-loop matching and the floor of the fourth cumulant, and `SAF0b`.
  The variance floor is derived from `SAF1`.
- `SAF4a` (`CoverFarGeometryTwoLoopLayer2AHyp`, a definition): the far-geometry increment bound
  at a constant `A_G`, the midpoint approximation, the two-loop matching at a scale `Λ_YM`, and
  the floor of the fourth cumulant. `SAF4`
  (`clayCompleteCorrelator_of_coldSchedule_farGeometry_twoLoop_and_layer3B_atLatticeLimit`):
  there is `A_G ≥ 1` such that `SAF4a` at `A_G` and `SAF0b` along a cold schedule give
  `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`: `OL2` gives `hoffB` from the far-geometry
  bound, the library's midpoint theorem gives `hrot`, and `SAF3` concludes.
- `SAF5` (`clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_layer3B`): `SAF4`
  along the last cold couplings, from `(UNB)`. `SAF6`
  (`clayCompleteCorrelator_of_step_exit_farGeometry_twoLoop_and_layer3B`): from the step and
  the exit.

## The hypotheses its rows take

`SAF6` takes: `StepS` and `ExitX`; along the last cold couplings, for every divergent number of
doublings, the far-geometry increment bound, the midpoint approximation, the two-loop matching
of the site two-point functions at one scale, and the floor of the fourth cumulant (`SAF4a`);
and the Layer-3B data without their asymptotic-freedom groups at every lattice limit
(`SAF0b`). Asymptotic freedom enters once, as the two-loop matching.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D

/-! ## Section 1 (`SAF1`, `SAF0a`). The leading matching from the two-loop matching -/

noncomputable section Analysis

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.QuotientCoverAndUVEquiv4D (faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange)
open SynthesisCrownCenteredRenormWeld
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D

private lemma euclidNorm4_triangle_saf (u v : Spacetime4) :
    euclidNorm4 (u + v) ≤ euclidNorm4 u + euclidNorm4 v := by
  unfold euclidNorm4
  have hu : 0 ≤ euclidNormSq4 u := by
    rw [euclidNormSq4_eq]; positivity
  have hv : 0 ≤ euclidNormSq4 v := by
    rw [euclidNormSq4_eq]; positivity
  have hcs : (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      euclidNormSq4 u * euclidNormSq4 v := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 0 * v 3 - u 3 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hprod : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 ≤
      Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v) := by
    have hsq_rt : (Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v)) ^ 2 =
        euclidNormSq4 u * euclidNormSq4 v := by
      rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [← hsq_rt] at hcs
    exact (abs_le_of_sq_le_sq' hcs (by positivity)).2
  have hexp : euclidNormSq4 (u + v) ≤
      (Real.sqrt (euclidNormSq4 u) + Real.sqrt (euclidNormSq4 v)) ^ 2 := by
    have h1 : (Real.sqrt (euclidNormSq4 u) + Real.sqrt (euclidNormSq4 v)) ^ 2 =
        euclidNormSq4 u + euclidNormSq4 v +
          2 * (Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v)) := by
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [euclidNormSq4_eq, euclidNormSq4_eq] at hprod
    rw [h1, euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.add_apply]
    nlinarith [hprod]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hexp⟩

private lemma euclidNorm4_neg_saf (u : Spacetime4) : euclidNorm4 (-u) = euclidNorm4 u := by
  unfold euclidNorm4
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  simp

private lemma euclidNorm4_le_of_sq_le_saf {u : Spacetime4} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : euclidNormSq4 u ≤ δ ^ 2) : euclidNorm4 u ≤ δ := by
  unfold euclidNorm4
  exact Real.sqrt_le_iff.mpr ⟨hδ, h⟩

private lemma euclidNorm4_axis_saf {r : ℝ} (hr : 0 ≤ r) :
    euclidNorm4 (![r, 0, 0, 0] : Spacetime4) = r := by
  unfold euclidNorm4
  have h : euclidNormSq4 (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
    rw [euclidNormSq4_eq]
    simp
  rw [h, Real.sqrt_sq hr]

/-- The radial distance of a pair in the `δ`-windows of `0` and `r e₀` lies in `[r/2, 3r/2]`
    when `4 δ ≤ r`. -/
private lemma radial_window_saf {x : SpacetimeN 2} {r δ : ℝ} (hδ : 0 < δ) (h4 : 4 * δ ≤ r)
    (h0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (h1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    r / 2 ≤ euclidNorm4 (x 0 - x 1) ∧ euclidNorm4 (x 0 - x 1) ≤ 3 * r / 2 := by
  have hr : 0 ≤ r := by linarith
  have hu := euclidNorm4_le_of_sq_le_saf hδ.le h0
  have hw := euclidNorm4_le_of_sq_le_saf hδ.le h1
  have he := euclidNorm4_axis_saf hr
  constructor
  · have hdec : (![r, 0, 0, 0] : Spacetime4) =
        (x 0 + -(x 0 - x 1)) + -(x 1 - ![r, 0, 0, 0]) := by abel
    have ht := euclidNorm4_triangle_saf (x 0 + -(x 0 - x 1)) (-(x 1 - ![r, 0, 0, 0]))
    have ht' := euclidNorm4_triangle_saf (x 0) (-(x 0 - x 1))
    rw [← hdec, he, euclidNorm4_neg_saf] at ht
    rw [euclidNorm4_neg_saf] at ht'
    linarith
  · have hdec : x 0 - x 1 =
        (x 0 + -(x 1 - ![r, 0, 0, 0])) + -(![r, 0, 0, 0] : Spacetime4) := by abel
    have ht := euclidNorm4_triangle_saf (x 0 + -(x 1 - ![r, 0, 0, 0]))
      (-(![r, 0, 0, 0] : Spacetime4))
    have ht' := euclidNorm4_triangle_saf (x 0) (-(x 1 - ![r, 0, 0, 0]))
    rw [← hdec, euclidNorm4_neg_saf, he] at ht
    rw [euclidNorm4_neg_saf] at ht'
    linarith

private lemma exists_pos_forall_of_eventually_nhdsGT_saf {P : ℝ → Prop}
    (h : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), P r) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → P r := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨ε / 2, by positivity, fun r hr hr_le ↦ hball ?_ hr⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr]
  linarith

private lemma tendsto_log_inv_nhdsGT_saf :
    Tendsto (fun ρ : ℝ ↦ Real.log (1 / ρ)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h := tendsto_log_inv_scale_nhdsGT (Λ := 1) one_pos
  exact h.congr fun ρ ↦ by rw [one_mul]

private lemma tendsto_twoLoopRatio_atTop_saf (κ a : ℝ) :
    Tendsto (fun u : ℝ ↦ ((u - a) + κ * Real.log (u - a)) / u) atTop (𝓝 1) := by
  have hid : Tendsto (fun u : ℝ ↦ u) atTop atTop := tendsto_id
  have h1 : Tendsto (fun u : ℝ ↦ (u - a) / u) atTop (𝓝 1) := by
    have h : Tendsto (fun u : ℝ ↦ 1 - a / u) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hid)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with u hu
    rw [sub_div, div_self hu]
  have hsub : Tendsto (fun u : ℝ ↦ u - a) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-a) hid
    exact h.congr fun u ↦ by ring
  have h2 : Tendsto (fun u : ℝ ↦ Real.log (u - a) / (u - a)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hsub
  have h3 : Tendsto (fun u : ℝ ↦ κ * (Real.log (u - a) / (u - a) * ((u - a) / u))) atTop
      (𝓝 (κ * (0 * 1))) := (h2.mul h1).const_mul κ
  have h4 : Tendsto (fun u : ℝ ↦ (u - a) / u +
      κ * (Real.log (u - a) / (u - a) * ((u - a) / u))) atTop (𝓝 (1 + κ * (0 * 1))) :=
    h1.add h3
  rw [show (1 : ℝ) + κ * (0 * 1) = 1 by ring] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 a)] with u hu
  have hu0 : u ≠ 0 := ne_of_gt (lt_of_le_of_lt (le_max_left 0 a) hu)
  have hua : u - a ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt (le_max_right 0 a) hu))
  have hmul : Real.log (u - a) / (u - a) * ((u - a) / u) = Real.log (u - a) / u := by
    rw [div_mul_div_comm, mul_comm (Real.log (u - a)) (u - a), mul_div_mul_left _ _ hua]
  rw [hmul, ← mul_div_assoc, ← add_div]

private lemma tendsto_twoLoopLog_div_log_saf (κ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun ρ : ℝ ↦ twoLoopLog κ Λ ρ / Real.log (1 / ρ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have h := (tendsto_twoLoopRatio_atTop_saf κ (Real.log Λ)).comp tendsto_log_inv_nhdsGT_saf
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hlog : Real.log (1 / (Λ * ρ)) = Real.log (1 / ρ) - Real.log Λ := by
    rw [one_div, Real.log_inv, Real.log_mul hΛ.ne' hρ0.ne', one_div, Real.log_inv]
    ring
  simp only [Function.comp_apply, twoLoopLog, hlog]

private lemma eventually_leadingWeight_le_twoLoopMatchWeight_saf (κ : ℝ) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      r ^ 8 * (Real.log (1 / r)) ^ 2 ≤ twoLoopMatchWeight κ Λ r := by
  have h12 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 2 : ℝ) < twoLoopLog κ Λ r / Real.log (1 / r) :=
    (tendsto_twoLoopLog_div_log_saf κ hΛ).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h12, tendsto_log_inv_nhdsGT_saf.eventually_ge_atTop 8] with r h1 h8
  have hu_pos : 0 < Real.log (1 / r) := by linarith
  have hℓ : Real.log (1 / r) / 2 < twoLoopLog κ Λ r := by
    have h := (lt_div_iff₀ hu_pos).mp h1
    linarith
  have hℓ_pos : 0 < twoLoopLog κ Λ r := by linarith
  have ha : (Real.log (1 / r) / 2) ^ 3 ≤ (twoLoopLog κ Λ r) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hℓ.le 3
  have hb : (Real.log (1 / r)) ^ 2 ≤ (Real.log (1 / r) / 2) ^ 3 := by
    have hc : (Real.log (1 / r) / 2) ^ 3 = (Real.log (1 / r)) ^ 2 * (Real.log (1 / r) / 8) := by
      ring
    rw [hc]
    have h18 : (1 : ℝ) ≤ Real.log (1 / r) / 8 := by linarith
    nlinarith [sq_nonneg (Real.log (1 / r))]
  unfold twoLoopMatchWeight
  rw [abs_of_pos hℓ_pos]
  exact mul_le_mul_of_nonneg_left (hb.trans ha) (by positivity)

private lemma tendsto_sq_div_one_add_sq_saf :
    Tendsto (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)) atTop (𝓝 1) := by
  have hden : Tendsto (fun u : ℝ ↦ 1 + u ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun u : ℝ ↦ 1 - 1 / (1 + u ^ 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  rw [sub_zero] at h
  refine h.congr fun u ↦ ?_
  have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hpos, sub_mul, div_mul_cancel₀ _ hpos]
  ring

private lemma weight_mul_div_saf (p U c D : ℝ) (hp : p ≠ 0) :
    p * U * (c / (p * D)) = c * (U / D) := by
  rw [mul_div_assoc', mul_assoc, mul_div_mul_left _ _ hp, mul_comm U c, mul_div_assoc]

private lemma tendsto_leadingWeight_mul_model_sub_saf (c κ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ 8 * (Real.log (1 / ρ)) ^ 2 *
      (twoLoopModelRadial c κ Λ ρ - twoPointRadialAF c ρ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hA : Tendsto (fun ρ : ℝ ↦ ((twoLoopLog κ Λ ρ / Real.log (1 / ρ))⁻¹) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 : ℝ)⁻¹ ^ 2)) :=
    ((tendsto_twoLoopLog_div_log_saf κ hΛ).inv₀ one_ne_zero).pow 2
  have hB : Tendsto
      (fun ρ : ℝ ↦ (Real.log (1 / ρ)) ^ 2 / (1 + (Real.log (1 / ρ)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
    tendsto_sq_div_one_add_sq_saf.comp tendsto_log_inv_nhdsGT_saf
  have hAB : Tendsto (fun ρ : ℝ ↦ c * (((twoLoopLog κ Λ ρ / Real.log (1 / ρ))⁻¹) ^ 2 -
      (Real.log (1 / ρ)) ^ 2 / (1 + (Real.log (1 / ρ)) ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c * ((1 : ℝ)⁻¹ ^ 2 - 1))) :=
    (hA.sub hB).const_mul c
  rw [show c * ((1 : ℝ)⁻¹ ^ 2 - 1) = 0 by norm_num] at hAB
  refine hAB.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hρ8 : (ρ ^ 8 : ℝ) ≠ 0 := by positivity
  change c * (((twoLoopLog κ Λ ρ / Real.log (1 / ρ))⁻¹) ^ 2 -
      (Real.log (1 / ρ)) ^ 2 / (1 + (Real.log (1 / ρ)) ^ 2)) =
    ρ ^ 8 * (Real.log (1 / ρ)) ^ 2 * (c / (ρ ^ 8 * (twoLoopLog κ Λ ρ) ^ 2) -
      c / (ρ ^ 8 * (1 + (Real.log (1 / ρ)) ^ 2)))
  rw [mul_sub (ρ ^ 8 * (Real.log (1 / ρ)) ^ 2), weight_mul_div_saf _ _ _ _ hρ8,
    weight_mul_div_saf _ _ _ _ hρ8, inv_div, div_pow, mul_sub]

private lemma leadingWeight_le_window_saf {r ρ : ℝ} (hr : 0 < r) (hr49 : r ≤ 4 / 9)
    (hlo : r / 2 ≤ ρ) (hhi : ρ ≤ 3 * r / 2) :
    r ^ 8 * (Real.log (1 / r)) ^ 2 ≤ 1024 * (ρ ^ 8 * (Real.log (1 / ρ)) ^ 2) := by
  have hρ : 0 < ρ := by linarith
  have h8 : r ^ 8 ≤ 256 * ρ ^ 8 := by
    have h := pow_le_pow_left₀ hr.le (by linarith : r ≤ 2 * ρ) 8
    calc r ^ 8 ≤ (2 * ρ) ^ 8 := h
      _ = 256 * ρ ^ 8 := by ring
  have hlr : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hlρ : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
  have h1 : Real.log r ≤ Real.log (4 / 9) := Real.log_le_log hr hr49
  have h2 : Real.log ρ ≤ Real.log (3 * r / 2) := Real.log_le_log hρ hhi
  have h3 : Real.log (3 * r / 2) = Real.log (3 / 2) + Real.log r := by
    rw [show 3 * r / 2 = 3 / 2 * r by ring, Real.log_mul (by norm_num) hr.ne']
  have h49 : Real.log (4 / 9 : ℝ) = -(2 * Real.log (3 / 2)) := by
    rw [show (4 / 9 : ℝ) = ((3 / 2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have h32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hnn : 0 ≤ Real.log (1 / r) := by rw [hlr]; linarith
  have hle : Real.log (1 / r) ≤ 2 * Real.log (1 / ρ) := by rw [hlr, hlρ]; linarith
  have hsq : (Real.log (1 / r)) ^ 2 ≤ 4 * (Real.log (1 / ρ)) ^ 2 := by nlinarith
  calc r ^ 8 * (Real.log (1 / r)) ^ 2
      ≤ (256 * ρ ^ 8) * (4 * (Real.log (1 / ρ)) ^ 2) :=
        mul_le_mul h8 hsq (sq_nonneg _) (by positivity)
    _ = 1024 * (ρ ^ 8 * (Real.log (1 / ρ)) ^ 2) := by ring

private lemma weighted_abs_triangle_saf {w₁ w₂ s m₂ a ε : ℝ} (hw : w₁ ≤ w₂) (hw₁ : 0 ≤ w₁)
    (h2 : w₂ * |s - m₂| ≤ ε / 2) (h3 : w₁ * |m₂ - a| ≤ ε / 2) : w₁ * |s - a| ≤ ε := by
  have htri : |s - a| ≤ |s - m₂| + |m₂ - a| := abs_sub_le s m₂ a
  have h1 : w₁ * |s - m₂| ≤ w₂ * |s - m₂| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  calc w₁ * |s - a| ≤ w₁ * (|s - m₂| + |m₂ - a|) := mul_le_mul_of_nonneg_left htri hw₁
    _ = w₁ * |s - m₂| + w₁ * |m₂ - a| := by ring
    _ ≤ ε := by linarith

/-- **`SAF1` (`latticeLeadingMatch_of_twoLoopMatch`).** The two-loop matching of the lattice
    site two-point functions gives their leading matching: on the window `[r/2, 3r/2]` the
    leading weight at `r` is at most `1024` times the leading weight at the radial distance,
    the leading weight is at most the two-loop weight near `0`, and the two models differ by
    `o(1 / (ρ ^ 8 (log (1 / ρ)) ^ 2))`. -/
theorem latticeLeadingMatch_of_twoLoopMatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (c κ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (mdl₂ : ℝ → ℝ)
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), mdl₂ r = twoLoopModelRadial c κ Λ r)
    (h2 : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat (twoLoopMatchWeight κ Λ) mdl₂) :
    LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (fun r ↦ r ^ 8 * (Real.log (1 / r)) ^ 2) (twoPointRadialAF c) := by
  intro ε hε
  obtain ⟨r₀', hr₀', h2'⟩ := h2 (ε / 2) (by positivity)
  have hη : (0 : ℝ) < ε / 2048 := by positivity
  have hevF2 : ∀ᶠ ρ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |ρ ^ 8 * (Real.log (1 / ρ)) ^ 2 *
        (twoLoopModelRadial c κ Λ ρ - twoPointRadialAF c ρ)| < ε / 2048 := by
    have h := Metric.tendsto_nhds.mp (tendsto_leadingWeight_mul_model_sub_saf c κ hΛ)
      (ε / 2048) hη
    filter_upwards [h] with ρ hρ
    rwa [Real.dist_eq, sub_zero] at hρ
  obtain ⟨ρ₁, hρ₁, hP⟩ := exists_pos_forall_of_eventually_nhdsGT_saf (hmdl₂_eq.and hevF2)
  obtain ⟨r₁, hr₁, hW⟩ := exists_pos_forall_of_eventually_nhdsGT_saf
    (eventually_leadingWeight_le_twoLoopMatchWeight_saf κ hΛ)
  refine ⟨min (min r₀' r₁) (min (4 / 9) (2 / 3 * ρ₁)), by positivity,
    fun r hr hr_le {δ} hδ h4 ↦ ?_⟩
  have hr_le0 : r ≤ r₀' := hr_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_le1 : r ≤ r₁ := hr_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_le49 : r ≤ 4 / 9 := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_leρ : r ≤ 2 / 3 * ρ₁ := hr_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [h2' r hr hr_le0 hδ h4] with m hm x hx0 hx1
  have hwin := radial_window_saf hδ h4 hx0 hx1
  have hρ_pos : 0 < euclidNorm4 (x 0 - x 1) := by linarith [hwin.1]
  have hρ_le : euclidNorm4 (x 0 - x 1) ≤ ρ₁ := by linarith [hwin.2]
  obtain ⟨hmdl, hdiff⟩ := hP _ hρ_pos hρ_le
  have hm' := hm x hx0 hx1
  have hw := hW r hr hr_le1
  have hwin8 := leadingWeight_le_window_saf hr hr_le49 hwin.1 hwin.2
  have hwt_nn : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 := by positivity
  have hρw_nn : 0 ≤ (euclidNorm4 (x 0 - x 1)) ^ 8 *
      (Real.log (1 / euclidNorm4 (x 0 - x 1))) ^ 2 := by positivity
  rw [abs_mul, abs_of_nonneg hρw_nn] at hdiff
  have h3 : r ^ 8 * (Real.log (1 / r)) ^ 2 *
      |mdl₂ (euclidNorm4 (x 0 - x 1)) - twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤
      ε / 2 := by
    rw [hmdl]
    have h1 := mul_le_mul_of_nonneg_right hwin8
      (abs_nonneg (twoLoopModelRadial c κ Λ (euclidNorm4 (x 0 - x 1)) -
        twoPointRadialAF c (euclidNorm4 (x 0 - x 1))))
    linarith
  exact weighted_abs_triangle_saf hw hwt_nn hm' h3

/-- **`SAF1b` (`latticeTwoPointMatch_subseq`).** A matching of the lattice two-point functions
    passes to every subsequence. -/
theorem latticeTwoPointMatch_subseq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (wt mdl : ℝ → ℝ) (ν : ℕ → ℕ) (hν : StrictMono ν)
    (h : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat wt mdl) :
    LatticeTwoPointMatch L (fun k ↦ N_lat (ν k)) (fun k ↦ hN_pos (ν k)) (fun k ↦ a_lat (ν k))
      (fun k ↦ β_lat (ν k)) (fun k ↦ φ_lat (ν k)) wt mdl := by
  intro ε hε
  obtain ⟨r₀, hr₀, h'⟩ := h ε hε
  exact ⟨r₀, hr₀, fun r hr hr_le {δ} hδ h4 ↦
    hν.tendsto_atTop.eventually (h' r hr hr_le hδ h4)⟩

/-- **`SAF0a` (`FreeScheduleLayer3BDataNoAFHyp`).** The data `UCC0a` without its first six
    groups (the scale, the model and the two-loop matching): the text after `∃` is the binder
    text of `FSW2` from `base_renorm` on. -/
def FreeScheduleLayer3BDataNoAFHyp
    (E_ope : OPERemainderExponent4D)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (a_sub β_sub Z_sub : ℕ → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (Δ : ℝ) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D)
    (z_tr : ℝ)
    (_ : z_tr ≠ 0)
    (_ : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (_ : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      base_renorm.Z_curvQuad j i k l k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad i j l k k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad k l i j k_idx = base_renorm.Z_curvQuad i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (_ :
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
            (a_sub k) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
              (fun j ↦ rescaledCubeField L.carrier
                (Z_sub j)
                (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) F_s.1)
          atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (_ :
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_sub k : ℝ) * a_sub k / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
              (a_sub k) n
              (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
                (fun j ↦ rescaledCubeField L.carrier
                  (Z_sub j)
                  (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) y| ≤
              M_shell n αs δ)
    (_ : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    (θ_sign : FullChannelIdx4D → ℝ)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    (Δ_full : ℝ)
    (_ : 0 < Δ_full)
    (_ : Δ_full ≤ Δ)
    (_ : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (_ : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4, c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
        let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
        Tendsto (fun R_idx : ℕ ↦
          ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
          atTop
          (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (r_base : ℝ)
    (_ : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (_ :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ),
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)

end Analysis

/-! ## Sections 2 to 4 (`SAF0b` to `SAF6`). The lattice limit and the routes -/

noncomputable section Routes

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D (halfTorusHoffBConst)

/-- **`SAF0b` (`FreeScheduleLayer3BNoAFAtLatticeLimitHyp`).** The data `SAF0a` at every
    subsequence `ν` of the schedule and every limit family `S` of the lattice Schwinger
    functions along `ν` with the premises of `UCC0b`. -/
def FreeScheduleLayer3BNoAFAtLatticeLimitHyp
    (E_ope : OPERemainderExponent4D)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat Z_lat : ℕ → ℝ) (Δ : ℝ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k))
          (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
          n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    FreeScheduleLayer3BDataNoAFHyp E_ope L F_faith (fun k ↦ N_lat (ν k)) (fun k ↦ a_lat (ν k))
      (fun k ↦ β_lat (ν k)) (fun k ↦ Z_lat (ν k)) hC₀ S hlaws ho4 hreal Δ

/-- **`SAF2`.** `UCC1` with the leading law replaced by the two-loop matching along the
    sequence: `SAF1` gives the leading matching, `SAF1b` carries both matchings to the
    subsequence of the limit, `SAF0b` gives the other data, `FSW2` concludes. -/
theorem clayCompleteCorrelator_of_meshContraction_twoLoopMatch_and_layer3B_atLatticeLimit
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_atTop : Tendsto β_lat atTop atTop)
    (Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat) Δ δ)
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖)
    {c_AF : ℝ} (hc_AF : 0 < c_AF) {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L N_lat
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat m))) a_lat β_lat
      (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (h3B : FreeScheduleLayer3BNoAFAtLatticeLimitHyp E_ope L F_faith N_lat a_lat β_lat Z_lat
      Δ) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, _hS, hgap_S⟩ :=
    carrier_rescaled_cube_laws_gap_ball_mesh L.carrier N_lat hN_even a_lat ha_pos ha_zero hIR
      β_lat Z_lat R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot hΔ hδ hgapV
  have hgap_canon : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ := by
    convert hgap_S
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (Aperanton.SchwingerCauchyAndComputedMask4D.ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k))
      S T₀ hconv hδ4 hUrs_ev).2.2
  have hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) := fun f₁ ↦ by
    have h0 : S 1 f₁ = 0 := tendsto_nhds_unique (hconv 1 f₁)
      (tendsto_const_nhds.congr fun k ↦
        (rescaledCubeField_latticeSchwinger_one_eq_zero L.carrier (Z_lat (ν k)) (β_lat (ν k))
          (a_lat (ν k)) (N_lat (ν k)) f₁.1).symm)
    rw [h0, zero_mul]
  have hLat_af := latticeLeadingMatch_of_twoLoopMatch L N_lat _ a_lat β_lat _ c_AF
    (twoLoopRatio4D G L) hΛ_pos mdl₂ hmdl₂_eq hLat_af2
  have hLat_af_ν := latticeTwoPointMatch_subseq L N_lat _ a_lat β_lat _ _ _ ν hν hLat_af
  have hLat_af2_ν := latticeTwoPointMatch_subseq L N_lat _ a_lat β_lat _ _ _ ν hν hLat_af2
  obtain ⟨base_renorm, z_tr, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, S_mix, hLat_mix, M_shell, hM_shell,
    hSO3_sp, θ_sign, sys, hTimeRefl, Δ_full, hΔ_full_pos, hΔ_full_le, hgap_mc, hEuclid_ward,
    hExcited_curvQuad_weyl, hExcited_pseudoscalar0mp, hExcited_stress01, hPoly_excited, q_norm,
    hLoopPoly_norm_upper, hLoopPoly_norm_lower, hDim_filtration_unbounded, hLocal_noether, r_base,
    hr_base_pos, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hWilsonC_power_log_bound, remConst, hOPE_remainder⟩ :=
    h3B hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap_canon hS1_zero ⟨T₀, hUrs⟩ hLat_af_ν
  exact clayCompleteCorrelator_of_freeSchedule_centeredRenorm_and_ward_ope L F_faith
    (fun k ↦ N_lat (ν k)) (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k))
    (ha_zero.comp hν.tendsto_atTop) (hIR.comp hν.tendsto_atTop) (fun k ↦ β_lat (ν k))
    (fun k ↦ hβ_pos (ν k)) (hβ_atTop.comp hν.tendsto_atTop) (fun k ↦ Z_lat (ν k)) hC₀ S hlaws hconv
    ho4 hreal hEuc hgap_canon hS1_zero ⟨T₀, hUrs⟩ hc_AF hLat_af_ν hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq
    hLat_af2_ν base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm S_mix hLat_mix M_shell hM_shell hSO3_sp
    sys hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc hEuclid_ward hExcited_curvQuad_weyl
    hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm hLoopPoly_norm_upper
    hLoopPoly_norm_lower hDim_filtration_unbounded hLocal_noether r_base hr_base_pos opeBasis
    offScalarIdentityC wilsonC logPower ampBound hWilsonC_power_log_bound remConst hOPE_remainder

/-- **`SAF3`.** Any positive divergent schedule of couplings that is cold at the sides
    `dyadicConfBase M₀ m`; for every divergent number of doublings the walls `hoffB` and
    `hrot`, the two-loop matching at a scale `Λ_YM` and the floor of the fourth cumulant; and
    `SAF0b` at the rate `log (20/17) / ℓ_conf`. The variance floor comes from `SAF1` and the
    library's `rescaled_hv_floor_of_offDiag_hLat_af`. -/
theorem clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_layer3B_atLatticeLimit
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hUV_walls : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF) (Λ_YM : ℝ) (_ : 0 < Λ_YM)
        (mdl₂ : ℝ → ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        ContinuousOn mdl₂ (Set.Ioi 0) ∧
        (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
          mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r) ∧
        LatticeTwoPointMatch L (twoLoopTorusSide M₀ K)
          (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₀ K m)))
          (twoLoopSpacing ℓ_conf M₀) β_lat
          (fun m ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)))
          (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂ ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_lat
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      FreeScheduleLayer3BNoAFAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) β_lat
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
        (Real.log (20 / 17) / ℓ_conf)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨K, hK⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  obtain ⟨hK_top, hdecay⟩ := hK K (fun _ ↦ le_rfl)
  obtain ⟨C₀, hC₀, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4, hδ4, hoffB, hrot, hmdl₂_cont,
    hmdl₂_eq, hLat_af2, hUrs4⟩ := hUV_walls K hK_top
  have hLat_af := latticeLeadingMatch_of_twoLoopMatch L (twoLoopTorusSide M₀ K) _
    (twoLoopSpacing ℓ_conf M₀) β_lat _ c_AF (twoLoopRatio4D G L) hΛ_pos mdl₂ hmdl₂_eq hLat_af2
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K
    β_lat hLat_af
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  exact clayCompleteCorrelator_of_meshContraction_twoLoopMatch_and_layer3B_atLatticeLimit L
    F_faith (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos hβ_top
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrs4 hc_AF hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2 (h3B K hK_top)

/-- **`SAF4a` (`CoverFarGeometryTwoLoopLayer2AHyp`).** The far-geometry increment bound at the
    constant `A_G`, the midpoint approximation, the two-loop matching of the site two-point
    functions at a scale `Λ_YM`, and the floor of the fourth cumulant. The midpoint clause
    and the cumulant clause are cut from the text of `J0`. -/
def CoverFarGeometryTwoLoopLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf A_G : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ δ_uv δ_band c_AF Λ_YM : ℝ) (mdl₂ : ℝ → ℝ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ_band ∧ 0 < c_AF ∧ 0 < Λ_YM ∧ 0 < δ4 ∧
    FarGeometryIncrementHyp L_sc F_sc ℓ_conf C_ann₀ δ_uv δ_band A_G M₁ K β_sc ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    ContinuousOn mdl₂ (Set.Ioi 0) ∧
    (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r) ∧
    LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- **`SAF4`.** There is `A_G ≥ 1` (the constant of `OL2`) such that, along any positive
    divergent schedule of couplings that is cold at the dyadic sides, `SAF4a` at `A_G` and
    `SAF0b` give the Clay-complete target on the correlators: `OL2` gives `hoffB` in both
    forms, the library's midpoint theorem gives `hrot`, `SAF3` concludes. -/
theorem clayCompleteCorrelator_of_coldSchedule_farGeometry_twoLoop_and_layer3B_atLatticeLimit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        (β_lat : ℕ → ℝ), (∀ m : ℕ, 0 < β_lat m) → Tendsto β_lat atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K β_lat) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          FreeScheduleLayer3BNoAFAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀) β_lat
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
            (Real.log (20 / 17) / ℓ_conf)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, hOL2⟩ := hmgf_and_hoffB_of_farGeometry_increment L
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ β_lat hβ_pos hβ_top hcold hfg
    h3B ↦ ?_⟩
  refine clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_layer3B_atLatticeLimit L
    F_faith hℓ β_lat hβ_pos hβ_top hcold (fun K hK_top ↦ ?_) h3B
  obtain ⟨C_ann₀, δ_uv, δ_band, c_AF, Λ_YM, mdl₂, T₀, δ4, hC₀, huv_pos, huv_le1, hband,
    hc_AF, hΛ_pos, hδ4, hOL, hmid, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩ := hfg K hK_top
  obtain ⟨_hmgf, hC1, hoff_lin, hoff_sq⟩ :=
    hOL2 (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hC₀ (le_refl (12 : ℝ))
      huv_pos huv_le1 one_pos hband hK_top hβ_top hOL
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
              (canonicalCubeScale (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R
                (twoLoopSpacing ℓ_conf M₀) m) (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨(halfTorusHoffBConst 12 C_ann₀ δ_uv) ^ k * (Nat.factorial k : ℝ) *
      (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ (halfTorusHoffBConst 12 C_ann₀ δ_uv) ^ k :=
      pow_nonneg (by linarith [hC1]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨_ho4, hrot⟩ := midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ β_lat K hK_top hoff_shell hmid
  exact ⟨halfTorusHoffBConst 12 C_ann₀ δ_uv, hC1, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4,
    hδ4, hoff_sq, hrot, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩

/-- **`SAF5`.** `SAF4` along the last cold couplings at the sides `dyadicConfBase M₀ m`, which
    `(UNB)` makes divergent. -/
theorem clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_layer3B
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀],
        UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          FreeScheduleLayer3BNoAFAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀) (dyadicLastColdSchedule G L M₀)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
            (Real.log (20 / 17) / ℓ_conf)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_coldSchedule_farGeometry_twoLoop_and_layer3B_atLatticeLimit L
      hfaith
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ hU hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact h F_faith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
    ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU)
    (dyadicLastColdSchedule_cold G L hM₀) hfg h3B

/-- **`SAF6`.** `SAF5` with `(UNB)` replaced by the step and the exit at one side `M_x` for a
    faithful carrier with the plaquette function of `L` (`SX2`). -/
theorem clayCompleteCorrelator_of_step_exit_farGeometry_twoLoop_and_layer3B
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target c_lo : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → 0 < c_lo → β_floor ≤ β_target →
        ∀ (M_x : ℕ) [NeZero M_x],
        StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M_x →
        ExitX G F r₀ B_Φ C_rect β_floor β_target M_x →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          FreeScheduleLayer3BNoAFAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀) (dyadicLastColdSchedule G L M₀)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
            (Real.log (20 / 17) / ℓ_conf)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_layer3B L hfaith
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {B_Φ C_rect β_floor β_target c_lo} hBΦ hC_rect hfloor_nn hc_lo hfl_t M_x _ hS hX hfg
    h3B ↦ ?_⟩
  have hU := (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect hfloor_nn
    hc_lo hfl_t M_x hS hX).2
  rw [hplaq] at hU
  exact h F_faith hℓ hU hfg h3B

end Routes

end Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
