/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

/-!
# Single-Plaquette Quartic Casimir Variance & Uniform `t ∈ [0, 1]` Bad-Event Tail Discharge
(`Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D`)

Wave-6 Wall-3A synthesis (`SPQV1`–`SPQV4`, pre-code staked in `STAKE_SPQV_WAVE6.md` strictly
before
code) advancing `Spin4kAndQuotientBridgeIIDuhamelCollar4D` (`B2DC1`–`B2DC4`) and
`All20FamiliesLayer3ATransferMasterWeld4D` (`L3AM1`–`L3AM2`):

1. **`SPQV1` (`singlePlaqQuarticDefect_scale_and_global_sq_deficit_bound`,
   `ymExpect4D_var_le_sq_expect`, `plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound`,
   `plaqQuarticDefectVar_tendsto_zero_evenBox`):**
   - Proves exact `a⁻¹ ^ 4` / `(a⁻¹ ^ 4) ^ 2` scaling homogeneity of `singlePlaqQuarticDefect`
     and
     `plaqQuarticDefectVar`.
   - Combines `exists_ball_subset_exp_lieTangent`, `coverLieEquiv_exp_and_commutator` (`QHBD1a`),
     `killingAmplitudeRatio_pos_and_plaq_quartic_diff` (`QCUv1a`), and `faithful_wilsonPlaq_laws`
     to prove **globally on all of `G_sc` (including all non-trivial central sheets
     `z ∈ π_G.ker \ {1}`)**:
     `∃ C_q > 0, ∀ (a : ℝ) (u : G_sc), |singlePlaqQuarticDefect F_sc L π_G a u| ≤
     |a|⁻¹ ^ 4 * C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2`.
   - Combines `SPQV1a` with `SCHF1c` (`faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox`) via
     an indicator-free continuous majorant at `δ = ((8 * finrank ℝ F_sc.lieAlg + 4) * log β_sc)
     /
     β_sc` (`2 ≤ β_sc`) to prove **unconditionally** (`0` open hypotheses) across every even
     torus
     `cube4 (2 * n)` (`n ≥ 1`), every `2 ≤ β_sc`, and every `a : ℝ`:
     `0 ≤ plaqQuarticDefectVar F_sc L π_G β_sc (2 * n) a ≤
     C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4`,
     yielding `Tendsto (fun m ↦ plaqQuarticDefectVar F_sc L π_G (β_m m) (2 * n_m m) (a_m m))
     atTop (𝓝 0)` whenever `|a_m m|⁻¹ ^ 8 * (Real.log (β_m m)) ^ 4 / (β_m m) ^ 4 → 0` (in
     particular unconditionally at every fixed `a : ℝ`, including `a = 1`, along
     `(twoLoopBetaSchedule, twoLoopTorusSide)` across all `20` compact simple Lie families).

2. **`SPQV2` (`duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox`,
   `duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox`,
   `duhamelBridgePlaq_pureRep_compactSub_and_spin8_tOne_degeneracy`):**
   - Proves continuity, conjugation invariance, inversion invariance, ceiling bound
     `duhamelBridgeCeiling`, unique global peak at `1 ∈ G_sc` on `t ∈ [0, 1)` (`0 < β₀`,
     `0 ≤ β₁`, `s₁ u ≤ s₁ 1`), and ceiling-form 4D single-class
     multi-plaquette chessboard bounds on `cube4 (2 * n)`.
   - For every finite central quotient `(G_sc, G, F_sc, L, π_G, π)` with
     `π_G.ker ≤ Subgroup.center G_sc` and `Function.Injective L.carrier.rep.ρ` (verified here
     with
     `0` open hypotheses on all `10` non-simply-connected compact simple Lie families), proves the
     **uniform `t ∈ [0, 1]`, volume-free (`M`-independent)** Peierls bound
     `duhamelActionExpect ... ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (2 * n) R_cut
     z)ᶜ.indicator
     1) t ≤ (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * exp(-(kappaBanachUV * R_cut))`,
     and at cut-radius `spqvCutRadius m d := max (d / 2 + 2) (2 ^ (m / 2))` discharges the full
     rescaled `(d + 1)⁻⁶` bad-event tail `ε_tail m → 0` **unconditionally (`0` open
     hypotheses)**
     along `(twoLoopBetaSchedule, superAlphaSchedule)` for every power `q_pow : ℕ`.
   - Proves the untamed `t ∈ [0, 1 - η₀]` Peierls bound alongside a **compiled `Spin(8)` `t =
     1`
     sharpness witness** showing `∃ z_- : Spin4kGroup 2, z_- ≠ 1 ∧ duhamelBridgePlaq ... 1 z_-
     =
     duhamelBridgePlaq ... 1 1`.

3. **`SPQV3` (`spqvCutRadius`, `shiftedSpanningCutSet_collar_split_of_le`,
   `separated_cubeQuarticDefect_expect_collar_and_peierls_bound`, `CollarOnlyBridgeIIHyp`,
   `PureSpin4kCollarOnlyHyp`, `hlayer3A_transfer_of_collarOnlyBridgeII`,
   `spanningCutSet_fourLayer_clayComplete4D_of_collarOnlyBridgeII`,
   `centralCover_clusterFree_clayComplete4D_of_collarOnlyBridgeII`,
   `all20_collarOnly_layer3A_master_weld`):**
   - Replaces `NTCB4b`'s coincident-point Cauchy–Schwarz step on separated insertions
     `y ∈ offDiagShell4D n δ` by `t = 0` `(2 * 2^(m/2) + 1)`-ball conditioning + unconditional
     `SCHF3a` `exp(-(kappaBanachUV * (2^(m/2) + 2)))` Peierls tail, **retiring coincident-point
     `plaqQuarticDefectVar → 0` AND retiring `ε_tail1` / `ε_tail` (`0` open bad-event tail
     hypotheses on all `10` central-quotient families)** in `CollarOnlyBridgeIIHyp`.

4. **`SPQV4` (`su3_spqv_quarticVar_and_badTail_unconditional`,
   `spin8_collarOnly_and_tOne_sharpness_weld`, `su2_so3_collarOnly_and_clayComplete4D_weld`):**
   - Concrete instantiations on `SU(3)`, `Spin(8)`, and `SU(2) → SO(3)`.

## What this file does not prove

- Along `twoLoopSpacing ℓ_conf M₁ m`, coincident-point `plaqQuarticDefectVar` carries rescaled
  `|a_m|⁻¹ ^ 8 ~ 2 ^ (8 * m)` against `(log β_m) ^ 4 / β_m ^ 4 ~ (log m) ^ 4 / m ^ 4`; `SPQV1`
  proves decay at fixed or tame scales, while `SPQV3` retires coincident-point quartic variance in
  favor of separated `(2 * 2^(m/2) + 1)`-ball `t = 0` collar covariance on `offDiagShell4D n δ`.
- `W`-integrated `(2 * R + 1)`-ball product collar Duhamel covariance decay on
  `shiftedSpanningCutSetGoodEvent4D` (`§9CM.6` product form with zero one-site `L²` clauses),
  near-insertion `d < 4` covariance, separated `(n - 1)`-point spectator mean bounds, `Spin(4k)`
  untamed `t = 1` tail control, and non-trivial-center Bridge-I local `L_box` collar decay remain
  explicit in `CollarOnlyBridgeIIHyp` / `PureSpin4kCollarOnlyHyp`.
- Cover two-loop schedule coldness `hcold_sc`, Layer 2A (`CoverSpanningCutSetLayer2AHyp`), and
  Layer 3B (`Layer3BSubExpMGFAtLatticeLimitHyp` /
  `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`) remain explicit hypotheses.
- `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
  proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
- No proof holes, no added postulates, no kernel-bypass evaluators.

## Attribution (`W = 0`)

Reflection positivity chessboard inequalities, Peierls walk counting, and local Lie exponential
charts carry `W = 0` as classical techniques; the global `G_sc` squared-deficit majorant,
`(log β)^4 / β^4` variance decay, `t ∈ [0, 1]` ceiling-form `duhamelBridgePlaq` Peierls bad-tail
discharge, separated `t = 0` quartic-defect collar split, and all-20-family Lean 4 kernel welds are
earned here.
-/

set_option autoImplicit false

namespace Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.MonopoleFreeOpenCylinder4D (ymExpect4D_perm_axes mkSite4D)
open Aperanton.PlaquetteLargeFieldRate4D (exists_perm_plane plaqVal_shiftConfig)
open Aperanton.WeakCouplingFloor4D (wilsonPartition4D_ge_smallBall)
open Aperanton.LorentzForwardTube4D (pow_mul_exp_neg_le)
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

noncomputable section

/-!
## Section 1 (`SPQV1`): Global Squared-Deficit Bound & `O(|a|⁻⁸ (log β)⁴ / β⁴)` Chessboard
Decay of
`plaqQuarticDefectVar` (`0` Open Hypotheses)
-/

/-- **`SPQV1-var` (`ymExpect4D_var_le_sq_expect` — zero open hypotheses):**
    For any continuous observable `f : (Link4D N → G) → ℝ` under Wilson expectation
    `ymExpect4D`,
    `0 ≤ E[(f - E[f])^2]` and `E[(f - E[f])^2] ≤ E[f^2]`. -/
theorem ymExpect4D_var_le_sq_expect
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) :
    0 ≤ ymExpect4D G s β N (fun U ↦ (f U - ymExpect4D G s β N f) ^ 2) ∧
      ymExpect4D G s β N (fun U ↦ (f U - ymExpect4D G s β N f) ^ 2) ≤
        ymExpect4D G s β N (fun U ↦ (f U) ^ 2) := by
  set m_f : ℝ := ymExpect4D G s β N f
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hvar_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ (f U - m_f) ^ 2) :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
  have hpt : (fun U ↦ (f U - m_f) ^ 2) =
      fun U ↦ ((f U) ^ 2 - (2 * m_f) * f U) + m_f ^ 2 := by
    funext U; ring
  have hsq_c : Continuous (fun U ↦ (f U) ^ 2) := hf.pow 2
  have hmul_c : Continuous (fun U ↦ (2 * m_f) * f U) := continuous_const.mul hf
  have hsub_c : Continuous (fun U ↦ (f U) ^ 2 - (2 * m_f) * f U) := hsq_c.sub hmul_c
  have hexp_eq : ymExpect4D G s β N (fun U ↦ (f U - m_f) ^ 2) =
      ymExpect4D G s β N (fun U ↦ (f U) ^ 2) - m_f ^ 2 := by
    rw [hpt,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (F := fun U ↦ (f U) ^ 2 - (2 * m_f) * f U) (F' := fun _ ↦ m_f ^ 2)
        hsub_c continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
        (F := fun U ↦ (f U) ^ 2) (F' := fun U ↦ (2 * m_f) * f U) hsq_c hmul_c,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (2 * m_f) f,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (m_f ^ 2)]
    dsimp only [m_f]
    ring
  refine ⟨hvar_nn, ?_⟩
  have hsq_nn : 0 ≤ m_f ^ 2 := sq_nonneg m_f
  linarith

/-- **`SPQV1a` (`singlePlaqQuarticDefect_scale_and_global_sq_deficit_bound` — zero open
    hypotheses):**
    1. Exact `a⁻¹ ^ 4` and `(a⁻¹ ^ 4) ^ 2` scaling homogeneity of `singlePlaqQuarticDefect`
       and
       `plaqQuarticDefectVar`;
    2. **Global squared-deficit domination on all of `G_sc` (including all non-trivial central
       sheets `z ∈ π_G.ker \ {1}`):** there exists `C_q > 0` such that for **every** `a : ℝ`
       and
       **every** `u : G_sc`,
       `|singlePlaqQuarticDefect F_sc L π_G a u| ≤ |a|⁻¹ ^ 4 * C_q * ((d_sc : ℝ) -
       F_sc.wilsonPlaq u) ^ 2`. -/
theorem singlePlaqQuarticDefect_scale_and_global_sq_deficit_bound
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    (∀ (a : ℝ) (u : G_sc),
      singlePlaqQuarticDefect F_sc L π_G a u =
        a⁻¹ ^ 4 * singlePlaqQuarticDefect F_sc L π_G 1 u) ∧
    (∀ (β_sc : ℝ) (M : ℕ) [NeZero M] (a : ℝ),
      plaqQuarticDefectVar F_sc L π_G β_sc M a =
        (a⁻¹ ^ 4) ^ 2 * plaqQuarticDefectVar F_sc L π_G β_sc M 1) ∧
    (∃ C_q : ℝ, 0 < C_q ∧
      ∀ (a : ℝ) (u : G_sc),
        |singlePlaqQuarticDefect F_sc L π_G a u| ≤
          |a|⁻¹ ^ 4 * C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2) := by
  have hscale_pt : ∀ (a : ℝ) (u : G_sc),
      singlePlaqQuarticDefect F_sc L π_G a u =
        a⁻¹ ^ 4 * singlePlaqQuarticDefect F_sc L π_G 1 u := fun a u ↦ by
    unfold singlePlaqQuarticDefect
    ring
  have hscale_var : ∀ (β_sc : ℝ) (M : ℕ) [NeZero M] (a : ℝ),
      plaqQuarticDefectVar F_sc L π_G β_sc M a =
        (a⁻¹ ^ 4) ^ 2 * plaqQuarticDefectVar F_sc L π_G β_sc M 1 := by
    intro β_sc M _ a
    unfold plaqQuarticDefectVar
    let q1 : (Link4D (cube4 M) → G_sc) → ℝ :=
      fun V ↦ singlePlaqQuarticDefect F_sc L π_G 1 (plaquetteHolonomy4D V (originPlaq4D M))
    have hmean : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          (fun V ↦ singlePlaqQuarticDefect F_sc L π_G a
            (plaquetteHolonomy4D V (originPlaq4D M))) =
        a⁻¹ ^ 4 * ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) q1 := by
      have hfn : (fun V : Link4D (cube4 M) → G_sc ↦
            singlePlaqQuarticDefect F_sc L π_G a (plaquetteHolonomy4D V (originPlaq4D M))) =
          fun V ↦ a⁻¹ ^ 4 * q1 V := funext fun V ↦ hscale_pt a _
      rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    have hsq_fn : (fun U : Link4D (cube4 M) → G_sc ↦
          (singlePlaqQuarticDefect F_sc L π_G a (plaquetteHolonomy4D U (originPlaq4D M)) -
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              (fun V ↦ singlePlaqQuarticDefect F_sc L π_G a
                (plaquetteHolonomy4D V (originPlaq4D M)))) ^ 2) =
        fun U ↦ (a⁻¹ ^ 4) ^ 2 *
          (q1 U - ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) q1) ^ 2 := by
      funext U
      rw [hscale_pt a _, hmean]
      dsimp only [q1]
      ring
    rw [hsq_fn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  refine ⟨hscale_pt, hscale_var, ?_⟩
  have _ := hπG_cont
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hdef_sq := hlaws.2.2.2.2.2.2.1
  let H_F : Subgroup (Matrix.unitaryGroup (Fin d_sc) ℂ) := faithfulCarrierRange F_sc
  have hClosed_F : IsClosed (H_F : Set (Matrix.unitaryGroup (Fin d_sc) ℂ)) :=
    (isCompact_range (continuous_repToUnitaryHom F_sc.rep)).isClosed
  have hlie_eq : F_sc.lieAlg = lieTangent H_F hClosed_F := by
    ext X
    constructor
    · intro hX
      refine ⟨F_sc.hLie_skew X hX, fun t ↦ ?_⟩
      obtain ⟨g, hg⟩ := F_sc.hLie_exp X hX t
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨hskew, hexp⟩
      refine F_sc.hLie_maximal X hskew fun t ↦ ?_
      obtain ⟨g, hg⟩ := hexp t
      exact ⟨g, congrArg Subtype.val hg⟩
  obtain ⟨δ₀, hδ₀_pos, hsurj_exp⟩ := exists_ball_subset_exp_lieTangent H_F hClosed_F
  set r₀ : ℝ := min (δ₀ / 2) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hr₀_lt_δ : r₀ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have h2r₀_le1 : 2 * r₀ ≤ 1 := by
    have hle : r₀ ≤ 1 / 4 := min_le_right _ _
    linarith
  let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hπ_ker_fin
  have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hπ_ker_fin
  have hqcu := killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L
  have hamp_pos : 0 < killingAmplitudeRatio F_sc L := hqcu.1
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  let r_rat : ℝ := F_sc.c_R / killingRatio L
  have hrr_pos : 0 < r_rat := div_pos hcR_pos hkL_pos
  let C_qcu : ℝ :=
    ((L.repDim : ℝ) * killingRatio L)⁻¹ *
      (r_rat * ((d_sc : ℝ) / 24) * Real.exp 1 +
        ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_rat) * r_rat ^ 2)
  have hCqcu_pos : 0 < C_qcu := by dsimp only [C_qcu]; positivity
  let B_far : ℝ :=
    2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹
  have hBfar_pos : 0 < B_far := by dsimp only [B_far]; positivity
  let C_near : ℝ := 64 * C_qcu + 1
  let C_out : ℝ := (4 * B_far) / (r₀ ^ 4) + 1
  let C_q : ℝ := max C_near C_out
  have hCq_pos : 0 < C_q := lt_of_lt_of_le (by dsimp only [C_near]; positivity) (le_max_left _ _)
  refine ⟨C_q, hCq_pos, fun a u ↦ ?_⟩
  have h1_bound : |singlePlaqQuarticDefect F_sc L π_G 1 u| ≤
      C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 := by
    have h1_abs : |singlePlaqQuarticDefect F_sc L π_G 1 u| =
        |(killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)) -
          killingAmplitudeRatio F_sc L *
            ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ)))| := by
      unfold singlePlaqQuarticDefect
      rw [inv_one, one_pow, neg_one_mul, abs_neg]
    rw [h1_abs]
    by_cases hball : frobNorm (F_sc.rep.ρ u - 1) < r₀
    · have hu_mem : repToUnitaryHom F_sc.rep u ∈ H_F := ⟨u, rfl⟩
      have hval_u : ((repToUnitaryHom F_sc.rep u : Matrix.unitaryGroup (Fin d_sc) ℂ) :
          Matrix (Fin d_sc) (Fin d_sc) ℂ) = F_sc.rep.ρ u := rfl
      obtain ⟨P, hP_tan, hP_le, hP_exp⟩ :=
        hsurj_exp (repToUnitaryHom F_sc.rep u) hu_mem
          (by rw [hval_u]; exact hball.trans hr₀_lt_δ)
      have hP_lie : P ∈ F_sc.lieAlg := hlie_eq.symm ▸ hP_tan
      let X : F_sc.lieAlg := ⟨P, hP_lie⟩
      have hρ_exp : F_sc.rep.ρ u = NormedSpace.exp X.1 := by
        have h1 : F_sc.rep.ρ u = NormedSpace.exp ((1 : ℝ) • X.1) := by
          rw [one_smul]; exact congrArg Subtype.val hP_exp
        simpa only [one_smul] using h1
      have hπ_exp : (((π u).1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp (Φ X).1 := by
        have h1 := hΦ_props.1 X u 1 (by simpa only [one_smul] using hρ_exp)
        simpa only [one_smul] using h1
      have hX_le1 : frobNorm X.1 ≤ 1 := by
        change frobNorm P ≤ 1
        rw [hval_u] at hP_le
        linarith
      have hX_sq_le : frobNorm X.1 ^ 2 ≤ 8 * ((d_sc : ℝ) - F_sc.wilsonPlaq u) := by
        change frobNorm P ^ 2 ≤ _
        rw [hval_u] at hP_le
        have hsq : frobNorm P ^ 2 ≤ (2 * frobNorm (F_sc.rep.ρ u - 1)) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hP_le 2
        have h2 := hdef_sq u
        nlinarith
      have hX4_le : frobNorm X.1 ^ 4 ≤ 64 * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 := by
        have h4 : frobNorm X.1 ^ 4 = (frobNorm X.1 ^ 2) ^ 2 := by ring
        rw [h4]
        have hsq2 : (frobNorm X.1 ^ 2) ^ 2 ≤ (8 * ((d_sc : ℝ) - F_sc.wilsonPlaq u)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hX_sq_le 2
        exact hsq2.trans_eq (by ring)
      have hmat : L.carrier.wilsonPlaq (π_G u) = matrixPlaq L (π u) := by
        rw [hcompat u, ← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq,
            wilsonPlaq_carrierOnto]
      rw [hmat]
      have hrem := hqcu.2.2.2 Φ hΦ_props.2.1 X hX_le1 hρ_exp hπ_exp
      calc |(killingRatio L)⁻¹ * (1 - matrixPlaq L (π u) / (L.repDim : ℝ)) -
              killingAmplitudeRatio F_sc L *
                ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ)))|
          ≤ C_qcu * frobNorm X.1 ^ 4 := hrem
        _ ≤ C_qcu * (64 * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2) :=
            mul_le_mul_of_nonneg_left hX4_le hCqcu_pos.le
        _ ≤ C_near * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 := by
            dsimp only [C_near]; nlinarith [sq_nonneg ((d_sc : ℝ) - F_sc.wilsonPlaq u)]
        _ ≤ C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · have hge_r₀ : r₀ ≤ frobNorm (F_sc.rep.ρ u - 1) := not_lt.mp hball
      have hsc_ge : r₀ ^ 2 / 2 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u := by
        have hsq : r₀ ^ 2 ≤ frobNorm (F_sc.rep.ρ u - 1) ^ 2 :=
          pow_le_pow_left₀ hr₀_pos.le hge_r₀ 2
        have h2 := hdef_sq u
        linarith
      have hsc_sq_ge : r₀ ^ 4 / 4 ≤ ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 := by
        have hsq2 : (r₀ ^ 2 / 2) ^ 2 ≤ ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsc_ge 2
        exact (by ring : r₀ ^ 4 / 4 = (r₀ ^ 2 / 2) ^ 2).le.trans hsq2
      have hG_abs : |L.carrier.wilsonPlaq (π_G u)| ≤ (L.repDim : ℝ) :=
        abs_charPlaq_le_dim G L.carrier.rep (π_G u)
      have hF_abs : |F_sc.wilsonPlaq u| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1 u
      have hG_div : |1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)| ≤ 2 := by
        have h1 : -(L.repDim : ℝ) ≤ L.carrier.wilsonPlaq (π_G u) := neg_le_of_abs_le hG_abs
        have h2 : L.carrier.wilsonPlaq (π_G u) ≤ (L.repDim : ℝ) := le_of_abs_le hG_abs
        have hd1 : -(1 : ℝ) ≤ L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ) := by
          rw [le_div_iff₀ hd_G_pos]; linarith
        have hd2 : L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ) ≤ 1 :=
          (div_le_one hd_G_pos).mpr h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hF_div : |1 - F_sc.wilsonPlaq u / (d_sc : ℝ)| ≤ 2 := by
        have h1 : -(d_sc : ℝ) ≤ F_sc.wilsonPlaq u := neg_le_of_abs_le hF_abs
        have h2 : F_sc.wilsonPlaq u ≤ (d_sc : ℝ) := le_of_abs_le hF_abs
        have hd1 : -(1 : ℝ) ≤ F_sc.wilsonPlaq u / (d_sc : ℝ) := by
          rw [le_div_iff₀ hd_sc_pos]; linarith
        have hd2 : F_sc.wilsonPlaq u / (d_sc : ℝ) ≤ 1 :=
          (div_le_one hd_sc_pos).mpr h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hfar_le :
          |(killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)) -
              killingAmplitudeRatio F_sc L *
                ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ)))| ≤ B_far := by
        have htri := abs_sub
          ((killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)))
          (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u /
              (d_sc : ℝ))))
        rw [abs_mul, abs_of_pos (inv_pos.mpr hkL_pos), abs_mul, abs_of_pos hamp_pos,
          abs_mul, abs_of_pos (inv_pos.mpr hcR_pos)] at htri
        have hm1 := mul_le_mul_of_nonneg_left hG_div (inv_pos.mpr hkL_pos).le
        have hm2 := mul_le_mul_of_nonneg_left hF_div (mul_pos hamp_pos (inv_pos.mpr hcR_pos)).le
        dsimp only [B_far]
        linarith
      have hr4_pos : 0 < r₀ ^ 4 := pow_pos hr₀_pos 4
      calc |(killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)) -
              killingAmplitudeRatio F_sc L *
                ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ)))|
          ≤ B_far := hfar_le
        _ = ((4 * B_far) / (r₀ ^ 4)) * (r₀ ^ 4 / 4) := by field_simp [hr4_pos.ne']
        _ ≤ C_out * (r₀ ^ 4 / 4) := by dsimp only [C_out]; nlinarith
        _ ≤ C_out * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 :=
            mul_le_mul_of_nonneg_left hsc_sq_ge (by dsimp only [C_out]; positivity)
        _ ≤ C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  rw [hscale_pt a u, abs_mul, abs_pow, abs_inv]
  calc |a|⁻¹ ^ 4 * |singlePlaqQuarticDefect F_sc L π_G 1 u|
      ≤ |a|⁻¹ ^ 4 * (C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2) :=
        mul_le_mul_of_nonneg_left h1_bound (by positivity)
    _ = |a|⁻¹ ^ 4 * C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ^ 2 := by ring

/-- **`SPQV1b` (`plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound` — zero open
hypotheses):**
    Unconditional 4D even-box chessboard decay of single-plaquette quartic Casimir defect variance:
    there exists `C_var > 0` such that for **every** even torus `cube4 M`
    (`M = 2 * n`, `[NeZero M]`),
    **every** `2 ≤ β_sc`, and **every** `a : ℝ`,
    `0 ≤ plaqQuarticDefectVar F_sc L π_G β_sc M a ≤
      C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4`. -/
theorem plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    ∃ C_var : ℝ, 0 < C_var ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β_sc : ℝ}, 2 ≤ β_sc → ∀ (a : ℝ),
        0 ≤ plaqQuarticDefectVar F_sc L π_G β_sc M a ∧
          plaqQuarticDefectVar F_sc L π_G β_sc M a ≤
            C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4 := by
  obtain ⟨_, _, C_q, hCq_pos, hpt_q⟩ :=
    singlePlaqQuarticDefect_scale_and_global_sq_deficit_bound F_sc L π_G hπG_cont
      π hπ_cont hπ_surj hπ_ker_fin hcompat
  obtain ⟨C_rate, hCrate_pos, hmulti⟩ :=
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F_sc).1
  set k_dim : ℕ := Module.finrank ℝ F_sc.lieAlg
  set p_deg : ℕ := 8 * k_dim + 4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_var : ℝ :=
    C_q ^ 2 * ((p_deg : ℝ) ^ 4 + (2 * (d_sc : ℝ)) ^ 4 * C_rate / (Real.log 2) ^ 4) + 1
  have hCvar_pos : 0 < C_var := by dsimp only [C_var]; positivity
  refine ⟨C_var, hCvar_pos, fun {M n} iM hM {β_sc} hβ2 a ↦ ?_⟩
  have hβ1 : 1 ≤ β_sc := by linarith
  have hβ_pos : 0 < β_sc := by linarith
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  let p₀ : Plaquette4D (cube4 M) := originPlaq4D M
  let q_obs : (Link4D (cube4 M) → G_sc) → ℝ :=
    fun U ↦ singlePlaqQuarticDefect F_sc L π_G a (plaquetteHolonomy4D U p₀)
  have hq_cont : Continuous q_obs := by
    dsimp only [q_obs]
    unfold singlePlaqQuarticDefect
    exact continuous_const.mul
      ((continuous_const.mul (continuous_const.sub
          ((hsP_cont.comp (continuous_plaquetteHolonomy4D G_sc p₀)).div_const _))).sub
        (continuous_const.mul (continuous_const.mul (continuous_const.sub
          ((hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc p₀)).div_const _)))))
  have hvar := ymExpect4D_var_le_sq_expect hsF_cont β_sc hq_cont
  refine ⟨hvar.1, ?_⟩
  -- Single-plaquette `J = {p₀}` exponential deficit moment from `SCHF1c`
  have hmom0 := hmulti (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hM) hβ1 hβ_pos.le le_rfl
    (plaqTransverseClass p₀) {p₀} (fun p hp ↦ by rw [Finset.mem_singleton.mp hp])
  rw [Finset.card_singleton, pow_one] at hmom0
  have hprod_eq : (fun U : Link4D (cube4 M) → G_sc ↦
        ∏ p ∈ ({p₀} : Finset (Plaquette4D (cube4 M))),
          Real.exp (β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p)))) =
      fun U ↦ Real.exp (β_sc * ((d_sc : ℝ) -
          F_sc.wilsonPlaq (plaquetteHolonomy4D U p₀))) := by
    funext U; exact Finset.prod_singleton _ _
  rw [hprod_eq] at hmom0
  -- Continuous majorant at `δ = (p_deg * log β_sc) / β_sc`
  have hlog_ge : Real.log 2 ≤ Real.log β_sc := Real.log_le_log (by norm_num) hβ2
  have hlog_pos : 0 < Real.log β_sc := lt_of_lt_of_le hlog2_pos hlog_ge
  set δ : ℝ := ((p_deg : ℝ) * Real.log β_sc) / β_sc
  have hδ_pos : 0 < δ := div_pos (by positivity) hβ_pos
  let maj : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
    |a|⁻¹ ^ 8 * C_q ^ 2 *
      (δ ^ 4 + (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) *
        Real.exp (β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p₀))))
  have hmaj_cont : Continuous maj :=
    continuous_const.mul (continuous_const.add
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub
          (hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc p₀)))))))
  have hpt_maj : ∀ U : Link4D (cube4 M) → G_sc, (q_obs U) ^ 2 ≤ maj U := fun U ↦ by
    set u := plaquetteHolonomy4D U p₀
    set Δ : ℝ := (d_sc : ℝ) - F_sc.wilsonPlaq u
    have hΔ_nn : 0 ≤ Δ := by
      have hd := hlaws.2.2.2.2.2.2.1 u
      nlinarith [sq_nonneg (frobNorm (F_sc.rep.ρ u - 1))]
    have hΔ_hi : Δ ≤ 2 * (d_sc : ℝ) := by
      have habs := hlaws.2.2.2.2.2.1 u
      have hlo : -(d_sc : ℝ) ≤ F_sc.wilsonPlaq u := neg_le_of_abs_le habs
      dsimp only [Δ]; linarith
    have hq_sq : (q_obs U) ^ 2 ≤ |a|⁻¹ ^ 8 * C_q ^ 2 * Δ ^ 4 := by
      have h1 := hpt_q a u
      have hsq : |q_obs U| ^ 2 ≤ (|a|⁻¹ ^ 4 * C_q * Δ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    have hΔ4_maj : Δ ^ 4 ≤ δ ^ 4 + (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) *
        Real.exp (β_sc * Δ) := by
      by_cases hle : Δ ≤ δ
      · have h1 : Δ ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ hΔ_nn hle 4
        have h2 : 0 ≤ (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) * Real.exp (β_sc *
            Δ) := by
          positivity
        linarith
      · have hgt : δ < Δ := not_le.mp hle
        have hexp1 : 1 ≤ Real.exp (-(β_sc * δ)) * Real.exp (β_sc * Δ) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have h4 : Δ ^ 4 ≤ (2 * (d_sc : ℝ)) ^ 4 := pow_le_pow_left₀ hΔ_nn hΔ_hi 4
        have hm := mul_le_mul h4 hexp1 (by norm_num) (by positivity)
        rw [mul_one] at hm
        have hδ4_nn : 0 ≤ δ ^ 4 := by positivity
        linarith
    calc (q_obs U) ^ 2 ≤ |a|⁻¹ ^ 8 * C_q ^ 2 * Δ ^ 4 := hq_sq
      _ ≤ maj U := mul_le_mul_of_nonneg_left hΔ4_maj (by positivity)
  -- Monotonicity and linearity of `ymExpect4D`
  have hZ_pos := wilsonPartition4D_pos G_sc hsF_cont β_sc (cube4 M)
  have hB_w := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hsF_cont β_sc
  have hi_q2 : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * (q_obs U) ^ 2)
      (linkHaar4D G_sc (cube4 M)) :=
    (hB_w.mul (hq_cont.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_maj : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * maj U)
      (linkHaar4D G_sc (cube4 M)) :=
    (hB_w.mul hmaj_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_q2 : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ (q_obs U) ^ 2) ≤
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) maj := by
    unfold ymExpect4D
    exact div_le_div_of_nonneg_right
      (integral_mono hi_q2 hi_maj fun U ↦
          mul_le_mul_of_nonneg_left (hpt_maj U) (Real.exp_pos _).le)
      hZ_pos.le
  have hexp_maj : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) maj =
      |a|⁻¹ ^ 8 * C_q ^ 2 *
        (δ ^ 4 + (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) *
          ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦ Real.exp (β_sc *
              ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p₀))))) := by
    dsimp only [maj]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G_sc hsF_cont β_sc (cube4 M)
        (F := fun _ ↦ δ ^ 4)
        (F' := fun U ↦ (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) *
          Real.exp (β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p₀))))
        continuous_const
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc p₀)))))),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_cont β_sc (cube4 M),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  -- Evaluate `exp(-(β_sc * δ)) * β_sc ^ (8 * k_dim) = (β_sc ^ 4)⁻¹`
  have hexp_βδ : Real.exp (-(β_sc * δ)) * β_sc ^ (8 * k_dim) = (β_sc ^ 4)⁻¹ := by
    have hmul : β_sc * δ = (p_deg : ℝ) * Real.log β_sc := by
      dsimp only [δ]; field_simp [hβ_pos.ne']
    rw [hmul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hβ_pos]
    dsimp only [p_deg]
    rw [pow_add]
    field_simp [hβ_pos.ne']
  have h1_le_log : 1 ≤ (Real.log β_sc) ^ 4 / (Real.log 2) ^ 4 := by
    rw [one_le_div (pow_pos hlog2_pos 4)]
    exact pow_le_pow_left₀ hlog2_pos.le hlog_ge 4
  have hδ4_eq : δ ^ 4 = (p_deg : ℝ) ^ 4 * (Real.log β_sc) ^ 4 / β_sc ^ 4 := by
    dsimp only [δ]; ring
  have htail_le :
      (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) *
          ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦ Real.exp (β_sc *
              ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p₀)))) ≤
        ((2 * (d_sc : ℝ)) ^ 4 * C_rate / (Real.log 2) ^ 4) *
          (Real.log β_sc) ^ 4 / β_sc ^ 4 := by
    have hinv_nn : 0 ≤ (β_sc ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hβ_pos.le 4)
    have h1_mul : (β_sc ^ 4)⁻¹ ≤ ((Real.log β_sc) ^ 4 / (Real.log 2) ^ 4) *
        (β_sc ^ 4)⁻¹ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_log hinv_nn
    calc (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) *
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) _
        ≤ (2 * (d_sc : ℝ)) ^ 4 * Real.exp (-(β_sc * δ)) * (C_rate * β_sc ^ (8 * k_dim)) :=
          mul_le_mul_of_nonneg_left hmom0 (by positivity)
      _ = (2 * (d_sc : ℝ)) ^ 4 * C_rate *
            (Real.exp (-(β_sc * δ)) * β_sc ^ (8 * k_dim)) := by ring
      _ = (2 * (d_sc : ℝ)) ^ 4 * C_rate * (β_sc ^ 4)⁻¹ := by rw [hexp_βδ]
      _ ≤ (2 * (d_sc : ℝ)) ^ 4 * C_rate *
            (((Real.log β_sc) ^ 4 / (Real.log 2) ^ 4) * (β_sc ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left h1_mul (by positivity)
      _ = ((2 * (d_sc : ℝ)) ^ 4 * C_rate / (Real.log 2) ^ 4) *
            (Real.log β_sc) ^ 4 / β_sc ^ 4 := by ring
  calc plaqQuarticDefectVar F_sc L π_G β_sc M a
      ≤ ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ (q_obs U) ^ 2) := hvar.2
    _ ≤ ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) maj := hexp_q2
    _ ≤ |a|⁻¹ ^ 8 * C_q ^ 2 *
          ((p_deg : ℝ) ^ 4 * (Real.log β_sc) ^ 4 / β_sc ^ 4 +
            ((2 * (d_sc : ℝ)) ^ 4 * C_rate / (Real.log 2) ^ 4) *
              (Real.log β_sc) ^ 4 / β_sc ^ 4) := by
        rw [hexp_maj, hδ4_eq]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl htail_le) (by positivity)
    _ = (C_q ^ 2 * ((p_deg : ℝ) ^ 4 + (2 * (d_sc : ℝ)) ^ 4 * C_rate / (Real.log 2) ^ 4)) *
          (|a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4) := by ring
    _ ≤ C_var * (|a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_var]; linarith only []) (by positivity)
    _ = C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4 := by ring

/-- **`SPQV1c` (`plaqQuarticDefectVar_tendsto_zero_evenBox` — zero open hypotheses):**
    1. Whenever `Tendsto β_m atTop atTop` and `Tendsto (fun m ↦ |a_m m|⁻¹ ^ 8 *
       (Real.log (β_m m)) ^ 4 / (β_m m) ^ 4) atTop (𝓝 0)`, `plaqQuarticDefectVar` tends to `0`
       unconditionally across any sequence of even tori `cube4 (M_m m)` (`M_m m = 2 * n_m m`);
    2. In particular, for **every fixed scale `a : ℝ`** (including dimensionless `a = 1`),
       `plaqQuarticDefectVar F_sc L π_G (β_m m) (M_m m) a → 0` **unconditionally** (`0` open
       hypotheses) whenever `Tendsto β_m atTop atTop`! -/
theorem plaqQuarticDefectVar_tendsto_zero_evenBox
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    (∀ {β_m : ℕ → ℝ}, Tendsto β_m atTop atTop →
      ∀ {M_m n_m : ℕ → ℕ} [∀ m : ℕ, NeZero (M_m m)],
      (∀ m : ℕ, M_m m = 2 * n_m m) → ∀ {a_m : ℕ → ℝ},
      Tendsto (fun m : ℕ ↦ |a_m m|⁻¹ ^ 8 * (Real.log (β_m m)) ^ 4 / (β_m m) ^ 4)
        atTop (𝓝 0) →
      Tendsto (fun m : ℕ ↦ plaqQuarticDefectVar F_sc L π_G (β_m m) (M_m m) (a_m m))
        atTop (𝓝 0)) ∧
    (∀ {β_m : ℕ → ℝ}, Tendsto β_m atTop atTop →
      ∀ {M_m n_m : ℕ → ℕ} [∀ m : ℕ, NeZero (M_m m)],
      (∀ m : ℕ, M_m m = 2 * n_m m) → ∀ (a : ℝ),
      Tendsto (fun m : ℕ ↦ plaqQuarticDefectVar F_sc L π_G (β_m m) (M_m m) a)
        atTop (𝓝 0)) := by
  obtain ⟨C_var, hCvar_pos, hbd⟩ :=
    plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound F_sc L π_G hπG_cont
      π hπ_cont hπ_surj hπ_ker_fin hcompat
  have hmain : ∀ {β_m : ℕ → ℝ}, Tendsto β_m atTop atTop →
      ∀ {M_m n_m : ℕ → ℕ} [∀ m : ℕ, NeZero (M_m m)],
      (∀ m : ℕ, M_m m = 2 * n_m m) → ∀ {a_m : ℕ → ℝ},
      Tendsto (fun m : ℕ ↦ |a_m m|⁻¹ ^ 8 * (Real.log (β_m m)) ^ 4 / (β_m m) ^ 4)
        atTop (𝓝 0) →
      Tendsto (fun m : ℕ ↦ plaqQuarticDefectVar F_sc L π_G (β_m m) (M_m m) (a_m m))
        atTop (𝓝 0) := by
    intro β_m hβ_top M_m n_m _ hM a_m hrate0
    have hmaj0 : Tendsto (fun m : ℕ ↦
        C_var * (|a_m m|⁻¹ ^ 8 * (Real.log (β_m m)) ^ 4 / (β_m m) ^ 4)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrate0.const_mul C_var
    refine squeeze_zero' ?_ ?_ hmaj0
    · filter_upwards [hβ_top.eventually_ge_atTop 2] with m hm2
      exact (hbd (hM m) hm2 (a_m m)).1
    · filter_upwards [hβ_top.eventually_ge_atTop 2] with m hm2
      exact (hbd (hM m) hm2 (a_m m)).2.trans_eq (by ring)
  refine ⟨hmain, fun {β_m} hβ_top {M_m n_m} _ hM a ↦ hmain hβ_top hM ?_⟩
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    simpa only [pow_one, one_mul, add_zero] using h1
  have hcomp : Tendsto (fun m : ℕ ↦ (Real.log (β_m m) / β_m m) ^ 4) atTop (𝓝 0) := by
    have hp := (hlog_div.comp hβ_top).pow 4
    simpa only [zero_pow (by decide : 4 ≠ 0), Function.comp_apply] using hp
  have hmul : Tendsto (fun m : ℕ ↦ |a|⁻¹ ^ 8 * (Real.log (β_m m) /
      β_m m) ^ 4) atTop (𝓝 0) := by
    simpa only [mul_zero] using hcomp.const_mul (|a|⁻¹ ^ 8)
  exact hmul.congr fun m ↦ by rw [div_pow]; ring

/-!
## Section 2 (`SPQV2`): Ceiling-Form Multi-Plaquette Chessboard & Uniform `t ∈ [0, 1]` Peierls
Bad-Event Tail Discharge for `duhamelBridgePlaq` (`0` Open Hypotheses)
-/

/-- Interpolated ceiling `(1 - t) * β₀ * d₀ + t * β₁ * d₁` dominating `duhamelBridgePlaq
s₀ s₁ β₀ β₁
    t` across all `t ∈ [0, 1]` (without requiring `s₁ 1 = d₁`, cleanly absorbing
    `sheetTamedCoverPlaq`
    at `u = 1`). -/
def duhamelBridgeCeiling (d₀ d₁ β₀ β₁ t : ℝ) : ℝ :=
  (1 - t) * β₀ * d₀ + t * β₁ * d₁

/-- Stretched-exponential cut-radius `max (d / 2 + 2) (2 ^ (m / 2))`: satisfies both
    `d / 2 + 2 ≤ spqvCutRadius m d` (preserving 100% exteriority to
    `ballLinkPred N_m (d / 2) p.1`) and `2 ^ (m / 2) ≤ spqvCutRadius m d`
    (crushing `|a_m|⁻¹ ^ (4 * q)` across all `q : ℕ`). -/
def spqvCutRadius (m d : ℕ) : ℕ :=
  max (d / 2 + 2) (2 ^ (m / 2))

private lemma zmod_add_one_val_of_lt_spqv {m : ℕ} [NeZero m] {t : ZMod m} (ht : t.val + 1 < m) :
    (t + 1).val = t.val + 1 := by
  have hcast : t + 1 = (((t.val + 1 : ℕ)) : ZMod m) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast_of_lt ht]

private abbrev SpqvOrbitIdx (N n : Fin 4 → ℕ) : Type :=
  ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3)

private def spqvOrbitSite {N n : Fin 4 → ℕ} (idx : SpqvOrbitIdx N n) : Site4D N :=
  mkSite4D (N := N) idx.1 idx.2.1 ((2 * idx.2.2.1.val + 1 : ℕ) : ZMod (N 2))
    ((2 * idx.2.2.2.val + 1 : ℕ) : ZMod (N 3))

private def spqvPlanePerm (pl : PlaqPlane4D) : Equiv.Perm (Fin 4) :=
  Equiv.swap pl.1.2 0 * Equiv.swap (Equiv.swap pl.1.2 0 pl.1.1) 1

private lemma spqvPlanePerm_one (pl : PlaqPlane4D) : spqvPlanePerm pl 1 = pl.1.1 := by
  unfold spqvPlanePerm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_self]

private lemma spqvPlanePerm_zero (pl : PlaqPlane4D) : spqvPlanePerm pl 0 = pl.1.2 := by
  unfold spqvPlanePerm
  have hne : pl.1.1 ≠ pl.1.2 := ne_of_lt pl.2
  have hc : Equiv.swap pl.1.2 0 pl.1.1 ≠ 0 := by
    intro h
    have h2 := congrArg (Equiv.swap pl.1.2 0) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
    exact hne h2
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (b := 1) hc.symm (by decide),
    Equiv.swap_apply_right]

private lemma card_plaqClass24_spqv : Fintype.card PlaqClass24 = 24 := by
  decide

private lemma evenOrbitProd_eq_zmod_spqv
    {G : Type} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (_hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)]
    (h : ℝ → ℝ) (s : G → ℝ) (U : Link4D N → G) :
    ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        h (plaqVal s 0 1 lt01 U (spqvOrbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃))) =
      evenOrbitProd h s n U := by
  unfold evenOrbitProd spqvOrbitSite
  refine Finset.prod_bij (fun k₃ _ ↦ k₃.val)
    (fun k₃ _ ↦ Finset.mem_range.mpr (ZMod.val_lt k₃))
    (fun a _ b _ hab ↦ ZMod.val_injective (n 3) hab)
    (fun j₃ hj₃ ↦ ⟨(j₃ : ZMod (n 3)), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₃)⟩)
    fun k₃ _ ↦ ?_
  refine Finset.prod_bij (fun k₂ _ ↦ k₂.val)
    (fun k₂ _ ↦ Finset.mem_range.mpr (ZMod.val_lt k₂))
    (fun a _ b _ hab ↦ ZMod.val_injective (n 2) hab)
    (fun j₂ hj₂ ↦ ⟨(j₂ : ZMod (n 2)), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)⟩)
    fun _ _ ↦ rfl

private def spqvOrbitFac
    {G : Type} [Group G] {N : Fin 4 → ℕ} (n : Fin 4 → ℕ)
    (h : ℝ → ℝ) (s : G → ℝ) (S : Finset (SpqvOrbitIdx N n)) :
    SpqvOrbitIdx N n → (Link4D N → G) → SpqvOrbitIdx N n → ℝ :=
  fun p U q ↦
    if p ∈ S then h (plaqVal s 0 1 lt01 U (spqvOrbitSite (N := N) (n := n) q)) else 1

private lemma spqv_chessboard_step1
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    [NeZero (n 2)] [NeZero (n 3)] {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh_pos : ∀ r, 0 < h r)
    (S : Finset (SpqvOrbitIdx N n)) (i₀ : ZMod (N 0)) :
    (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1),
        ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, t₁, k₂, k₃) U (t₀, t₁, k₂, k₃))) ^ (2 * n 1) ≤
      ∏ i₁ : ZMod (N 1), ymExpect4D G s β N (fun U ↦
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) := by
  classical
  open Aperanton.WilsonTimeSymmetries4D in
  have hn1 : 0 < n 1 := half_side_pos hN 1
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (k₂ : ZMod (n 2)) (k₃ : ZMod (n 3)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U)
          (spqvOrbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) =
        plaqVal s 0 1 lt01 U
          (mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) := fun U t₀ t₁ k₂ k₃ ↦ by
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt01 (by decide) (by decide)]
    have hx : permSitePull σ (spqvOrbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) =
        mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
          ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  have hswap_prod : ∀ U : Link4D (N ∘ σ) → G,
      (∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, t₁, k₂, k₃) (permLinkConfig G σ U) (t₀, t₁, k₂,
              k₃)) =
        ∏ t₁ : ZMod ((N ∘ σ) 0), ∏ t₀ : ZMod ((N ∘ σ) 1), ∏ k₂ : ZMod (n 2),
            ∏ k₃ : ZMod (n 3),
          if (i₀, t₁, k₂, k₃) ∈ S then
            h (plaqVal s 0 1 lt01 U
              (mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))))
          else 1 := fun U ↦ by
    dsimp only [spqvOrbitFac]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
      Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
    split
    · rename_i h1; split
      · exact congrArg h (hpull U t₀ t₁ k₂ k₃)
      · rename_i h2; exact absurd h1 h2
    · rename_i h1; split
      · rename_i h2; exact absurd h2 h1
      · rfl
  simp_rw [hswap_prod]
  let f1 : ZMod ((N ∘ σ) 0) → (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun i₁ U t₁ ↦ ∏ t₀ : ZMod ((N ∘ σ) 1), ∏ k₂ : ZMod (n 2),
        ∏ k₃ : ZMod (n 3),
      if (i₀, i₁, k₂, k₃) ∈ S then
        h (plaqVal s 0 1 lt01 U
          (mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))))
      else 1
  have hN1_even : (N ∘ σ) 0 = 2 * n 1 := by change N 1 = _; exact hN 1
  have hm1 := ymExpect4D_even_slab_multi_axis0 (N := N ∘ σ) hN1_even hn1 hs hs_conj hs_inv β f1
    (fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦
      continuous_finsetProd _ fun _ _ ↦ by
        split_ifs
        · exact hh.comp (continuous_plaqVal hs 0 1 lt01 _)
        · exact continuous_const)
    (fun _ _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      Finset.prod_pos fun _ _ ↦ by split_ifs <;> [exact hh_pos _; exact zero_lt_one])
    (fun _ t ht U V hUV ↦ Finset.prod_congr rfl fun t₀ _ ↦
        Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        split_ifs
        · have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₀
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0).val < n 1 := by
            change ((t : ZMod ((N ∘ σ) 0))).val < n 1
            rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
          rw [plaqVal_supp_time hN1_even s 1 lt01 hv hUV]
        · rfl)
    (fun _ U t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        split_ifs
        · rw [plaqVal_refl_time hs_conj hs_inv]
          have h0 : mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val +
              1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) 0 = t₁ := rfl
          have hu : Function.update (mkSite4D (N := N ∘ σ) t₁ t₀
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0 (-t₁ - 1) =
              mkSite4D (N := N ∘ σ) (-t₁ - 1) t₀ ((2 * k₂.val +
                  1 : ℕ) : ZMod ((N ∘ σ) 2))
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
            ext ν; fin_cases ν <;> simp [mkSite4D]
          rw [h0, hu]
        · rfl)
    (fun _ U j t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        split_ifs
        · rw [plaqVal_shift0]
          have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₁ t₀
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) =
              mkSite4D (N := N ∘ σ) (t₁ + (j : ZMod ((N ∘ σ) 0))) t₀
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
            ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
          rw [hu]
        · rfl)
    id
  refine hm1.trans_eq (Finset.prod_congr rfl fun i₁ _ ↦ ?_)
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  congr 1; funext U
  dsimp only [f1, spqvOrbitFac]
  refine Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
    Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
  simp only [id_eq]
  split
  · rename_i h1; split
    · exact (congrArg h (hpull U t₀ t₁ k₂ k₃)).symm
    · rename_i h2; exact absurd h1 h2
  · rename_i h1; split
    · rename_i h2; exact absurd h2 h1
    · rfl

private lemma spqv_chessboard_step2
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    [NeZero (n 2)] [NeZero (n 3)] {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh_pos : ∀ r, 0 < h r)
    (S : Finset (SpqvOrbitIdx N n)) (i₀ : ZMod (N 0)) (i₁ : ZMod (N 1)) :
    (ymExpect4D G s β N (fun U ↦
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃))) ^ (n 2) ≤
      ∏ i₂ : ZMod (n 2), ymExpect4D G s β N (fun U ↦
        ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) := by
  open Aperanton.WilsonTimeSymmetries4D in
  have hn2 : 0 < n 2 := half_side_pos hN 2
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (t₂ : ZMod (N 2)) (k₃ : ZMod (n 3)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U)
          (mkSite4D (N := N) t₀ t₁ t₂ ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))) =
        plaqVal s 1 2 lt12 U
          (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ ((2 * k₃.val +
              1 : ℕ) : ZMod ((N ∘ σ) 3))) := by
    intro U t₀ t₁ t₂ k₃
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt12 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ ((2 * k₃.val +
        1 : ℕ) : ZMod (N 3))) =
        mkSite4D (N := N ∘ σ) t₂ t₁ t₀ ((2 * k₃.val +
            1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  let f2 : ZMod (n 2) → (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun i₂ U t₂ ↦ ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 2),
        ∏ k₃ : ZMod (n 3),
      if (i₀, i₁, i₂, k₃) ∈ S then
        h (plaqVal s 1 2 lt12 U
          (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ ((2 * k₃.val +
              1 : ℕ) : ZMod ((N ∘ σ) 3))))
      else 1
  have hN2_even : (N ∘ σ) 0 = 2 * n 2 := by change N 2 = _; exact hN 2
  have hm2 := ymExpect4D_even_odd_slice_multi_axis0 (N := N ∘ σ) (n := n 2) hN2_even hn2
    hs hs_conj hs_inv β f2
    (fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦
      continuous_finsetProd _ fun _ _ ↦ by
        split_ifs
        · exact hh.comp (continuous_plaqVal hs 1 2 lt12 _)
        · exact continuous_const)
    (fun _ _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      Finset.prod_pos fun _ _ ↦ by split_ifs <;> [exact hh_pos _; exact zero_lt_one])
    (fun _ t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        split_ifs
        · have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁ t₀
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0).val ≤ n 2 := by
            change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 2
            rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
          rw [plaqVal_supp_space s 1 2 lt12 (by decide) hv hUV]
        · rfl)
    (fun _ U t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        split_ifs
        · rw [plaqVal_refl_space hs_conj hs_inv 1 2 lt12 (by decide)]
          have h0 : mkSite4D (N := N ∘ σ) t₂ t₁ t₀
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) 0 = t₂ := rfl
          have hu : Function.update (mkSite4D (N := N ∘ σ) t₂ t₁ t₀
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0 (-t₂) =
              mkSite4D (N := N ∘ σ) (-t₂) t₁ t₀
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
            ext ν; fin_cases ν <;> simp [mkSite4D]
          rw [h0, hu]
        · rfl)
    (fun _ U j t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        split_ifs
        · rw [plaqVal_shift0]
          have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₂ t₁ t₀
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) =
              mkSite4D (N := N ∘ σ) (t₂ + (j : ZMod ((N ∘ σ) 0))) t₁ t₀
                ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
            ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
          rw [hu]
        · rfl)
    id
  have hlhs2 : ymExpect4D G s β N (fun U ↦
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) =
      ymExpect4D G s β (N ∘ σ) (fun U ↦
        ∏ k₂ : ZMod (n 2), f2 k₂ U ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 0))) := by
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    congr 1; funext U
    dsimp only [f2, spqvOrbitFac, spqvOrbitSite]
    have hcomm : (∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2),
        ∏ k₃ : ZMod (n 3),
          if (i₀, i₁, k₂, k₃) ∈ S then
            h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
          else 1) =
        ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
          if (i₀, i₁, k₂, k₃) ∈ S then
            h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
          else 1 := by
      simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (ZMod (N 0))))]
      exact Finset.prod_comm
    rw [hcomm]
    refine Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
    by_cases hmem : (i₀, i₁, k₂, k₃) ∈ S
    · simp only [hmem, ↓reduceIte]; exact congrArg h (hpull U t₀ t₁ _ k₃)
    · simp only [hmem, ↓reduceIte]
  rw [hlhs2]
  refine hm2.trans_eq (Finset.prod_congr rfl fun i₂ _ ↦ ?_)
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  congr 1; funext U
  dsimp only [f2, spqvOrbitFac, spqvOrbitSite]
  refine Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
    Finset.prod_congr rfl fun t₀ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦ ?_
  by_cases hmem : (i₀, i₁, i₂, k₃) ∈ S
  · simp only [id_eq, hmem, ↓reduceIte]; exact (congrArg h (hpull U t₀ t₁ _ k₃)).symm
  · simp only [id_eq, hmem, ↓reduceIte]

private lemma spqv_chessboard_step3
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    [NeZero (n 2)] [NeZero (n 3)] {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh_pos : ∀ r, 0 < h r)
    (S : Finset (SpqvOrbitIdx N n))
    (i₀ : ZMod (N 0)) (i₁ : ZMod (N 1)) (i₂ : ZMod (n 2)) :
    (ymExpect4D G s β N (fun U ↦
        ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃))) ^ (n 3) ≤
      ∏ i₃ : ZMod (n 3), ymExpect4D G s β N (fun U ↦
        if (i₀, i₁, i₂, i₃) ∈ S then evenOrbitProd h s n U else 1) := by
  open Aperanton.WilsonTimeSymmetries4D in
  have hn3 : 0 < n 3 := half_side_pos hN 3
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (k₂ : ZMod (n 2)) (t₃ : ZMod (N 3)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U)
          (mkSite4D (N := N) t₀ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₃) =
        plaqVal s 1 3 lt13 U
          (mkSite4D (N := N ∘ σ) t₃ t₁ ((2 * k₂.val +
              1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) := by
    intro U t₀ t₁ k₂ t₃
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt13 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁
          ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₃) =
        mkSite4D (N := N ∘ σ) t₃ t₁ ((2 * k₂.val +
            1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  let f3 : ZMod (n 3) → (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun i₃ U t₃ ↦ ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod ((N ∘ σ) 1),
        ∏ t₀ : ZMod ((N ∘ σ) 3),
      if (i₀, i₁, i₂, i₃) ∈ S then
        h (plaqVal s 1 3 lt13 U
          (mkSite4D (N := N ∘ σ) t₃ t₁ ((2 * k₂.val +
              1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀))
      else 1
  have hN3_even : (N ∘ σ) 0 = 2 * n 3 := by change N 3 = _; exact hN 3
  have hm3 := ymExpect4D_even_odd_slice_multi_axis0 (N := N ∘ σ) (n := n 3) hN3_even hn3
    hs hs_conj hs_inv β f3
    (fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦
      continuous_finsetProd _ fun _ _ ↦ by
        split_ifs
        · exact hh.comp (continuous_plaqVal hs 1 3 lt13 _)
        · exact continuous_const)
    (fun _ _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      Finset.prod_pos fun _ _ ↦ by split_ifs <;> [exact hh_pos _; exact zero_lt_one])
    (fun _ t ht U V hUV ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        split_ifs
        · have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0).val ≤ n 3 := by
            change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 3
            rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
          rw [plaqVal_supp_space s 1 3 lt13 (by decide) hv hUV]
        · rfl)
    (fun _ U t₃ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        split_ifs
        · rw [plaqVal_refl_space hs_conj hs_inv 1 3 lt13 (by decide)]
          have h0 : mkSite4D (N := N ∘ σ) t₃ t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ 0 = t₃ := rfl
          have hu : Function.update (mkSite4D (N := N ∘ σ) t₃ t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0 (-t₃) =
              mkSite4D (N := N ∘ σ) (-t₃) t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
            ext ν; fin_cases ν <;> simp [mkSite4D]
          rw [h0, hu]
        · rfl)
    (fun _ U j t₃ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        split_ifs
        · rw [plaqVal_shift0]
          have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₃ t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) =
              mkSite4D (N := N ∘ σ) (t₃ + (j : ZMod ((N ∘ σ) 0))) t₁
                ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
            ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
          rw [hu]
        · rfl)
    id
  have hlhs3 : ymExpect4D G s β N (fun U ↦
        ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) =
      ymExpect4D G s β (N ∘ σ) (fun U ↦
        ∏ k₃ : ZMod (n 3), f3 k₃ U ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 0))) := by
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    congr 1; funext U
    dsimp only [f3, spqvOrbitFac, spqvOrbitSite]
    have hcomm : (∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        ∏ k₃ : ZMod (n 3),
          if (i₀, i₁, i₂, k₃) ∈ S then
            h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
          else 1) =
        ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          if (i₀, i₁, i₂, k₃) ∈ S then
            h (plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))
          else 1 := by
      simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (ZMod (N 0))))]
      simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (ZMod (N 1))))]
      exact Finset.prod_comm
    rw [hcomm]
    refine Finset.prod_congr rfl fun k₃ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ ?_
    by_cases hmem : (i₀, i₁, i₂, k₃) ∈ S
    · simp only [hmem, ↓reduceIte]; exact congrArg h (hpull U t₀ t₁ k₂ _)
    · simp only [hmem, ↓reduceIte]
  rw [hlhs3]
  refine hm3.trans_eq (Finset.prod_congr rfl fun i₃ _ ↦ ?_)
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  congr 1; funext U
  dsimp only [f3]
  by_cases hmem : (i₀, i₁, i₂, i₃) ∈ S
  · simp only [id_eq, hmem, ↓reduceIte]
    rw [← evenOrbitProd_eq_zmod_spqv n hN h s (permLinkConfig G σ U)]
    refine Finset.prod_congr rfl fun k₃ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ ?_
    exact (congrArg h (hpull U t₀ t₁ k₂ _)).symm
  · simp only [id_eq, hmem, ↓reduceIte, Finset.prod_const_one]

private lemma ymExpect4D_orbitSubset_chessboard_spqv
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    [NeZero (n 2)] [NeZero (n 3)] {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh_pos : ∀ r, 0 < h r)
    (S : Finset (SpqvOrbitIdx N n)) :
    (ymExpect4D G s β N (fun U ↦
        ∏ idx ∈ S, h (plaqVal s 0 1 lt01 U (spqvOrbitSite (N := N) (n := n) idx)))) ^
        (2 * n 0 * (2 * n 1) * n 2 * n 3) ≤
      (ymExpect4D G s β N (fun U ↦ evenOrbitProd h s n U)) ^ S.card := by
  open Aperanton.WilsonTimeSymmetries4D in
  have hn0 : 0 < n 0 := half_side_pos hN 0
  have hfac_cont : ∀ p q, Continuous fun U ↦ spqvOrbitFac n h s S p U q := fun p q ↦ by
    unfold spqvOrbitFac; split_ifs
    · exact hh.comp (continuous_plaqVal hs 0 1 lt01 _)
    · exact continuous_const
  have hfac_pos : ∀ p U q, 0 < spqvOrbitFac n h s S p U q := fun p U q ↦ by
    unfold spqvOrbitFac; split_ifs
    · exact hh_pos _
    · exact zero_lt_one
  have hlhs_eq :
      (fun U ↦ ∏ idx ∈ S, h (plaqVal s 0 1 lt01 U (spqvOrbitSite (N := N) (n := n) idx))) =
      fun U ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2),
          ∏ k₃ : ZMod (n 3),
        spqvOrbitFac n h s S (t₀, t₁, k₂, k₃) U (t₀, t₁, k₂, k₃) := by
    funext U
    have hprod_all : (∏ idx : SpqvOrbitIdx N n, spqvOrbitFac n h s S idx U idx) =
        ∏ idx ∈ S, h (plaqVal s 0 1 lt01 U (spqvOrbitSite (N := N) (n := n) idx)) := by
      unfold spqvOrbitFac
      rw [← Finset.prod_filter]
      congr 1; ext idx; simp
    rw [← hprod_all]
    simp only [Fintype.prod_prod_type]
  rw [hlhs_eq]
  let f0 : ZMod (N 0) → (Link4D N → G) → ZMod (N 0) → ℝ :=
    fun i₀ U t₀ ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
      spqvOrbitFac n h s S (i₀, t₁, k₂, k₃) U (t₀, t₁, k₂, k₃)
  have hstep0 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^ (2 *
      n 0) ≤
      ∏ i₀ : ZMod (N 0), ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0),
          f0 i₀ U t₀) :=
    ymExpect4D_even_slab_multi_axis0 (hN 0) hn0 hs hs_conj hs_inv β f0
      (fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦
        continuous_finsetProd _ fun _ _ ↦ hfac_cont _ _)
      (fun _ _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ hfac_pos _ _ _)
      (fun _ t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦
          Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          unfold spqvOrbitFac; split_ifs
          · have hv : ((spqvOrbitSite (N := N) (n := n)
                ((t : ZMod (N 0)), t₁, k₂, k₃)) 0).val < n 0 := by
              change ((t : ZMod (N 0))).val < n 0
              rw [ZMod.val_natCast_of_lt (by have := hN 0; omega)]; exact ht
            rw [plaqVal_supp_time (hN 0) s 1 lt01 hv hUV]
          · rfl)
      (fun _ U t₀ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          unfold spqvOrbitFac; split_ifs
          · rw [plaqVal_refl_time hs_conj hs_inv]
            have h0 : spqvOrbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃) 0 = t₀ := rfl
            have hu : Function.update
                (spqvOrbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) 0 (-t₀ - 1) =
                spqvOrbitSite (N := N) (n := n) (-t₀ - 1, t₁, k₂, k₃) := by
              ext ν; fin_cases ν <;> simp [spqvOrbitSite, mkSite4D]
            rw [h0, hu]
          · rfl)
      (fun _ U j t₀ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
        Finset.prod_congr rfl fun k₃ _ ↦ by
          unfold spqvOrbitFac; split_ifs
          · rw [plaqVal_shift0]
            have hu : shift0Site j (spqvOrbitSite (N := N) (n := n) (t₀, t₁, k₂, k₃)) =
                spqvOrbitSite (N := N) (n := n) (t₀ + (j : ZMod (N 0)), t₁, k₂, k₃) := by
              ext ν; fin_cases ν <;> simp [spqvOrbitSite, shift0Site, mkSite4D]
            rw [hu]
          · rfl)
      id
  have hE0_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have hE1_nn : ∀ i₀, 0 ≤ ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0),
      f0 i₀ U t₀) :=
    fun _ ↦ Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have hE2_nn : ∀ i₀ i₁, 0 ≤ ymExpect4D G s β N (fun U ↦
      ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        spqvOrbitFac n h s S (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) := fun _ _ ↦
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have hE3_nn : ∀ i₀ i₁ i₂, 0 ≤ ymExpect4D G s β N (fun U ↦
      ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
        spqvOrbitFac n h s S (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) := fun _ _ _ ↦
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hfac_pos _ _ _).le
  have ha1 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^
        (2 * n 0 * (2 * n 1)) ≤
      ∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ymExpect4D G s β N (fun U ↦
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, k₂, k₃) U (t₀, t₁, k₂, k₃)) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hE0_nn _) hstep0 (2 * n 1)).trans ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun i₀ _ ↦ pow_nonneg (hE1_nn i₀) _) fun i₀ _ ↦
      spqv_chessboard_step1 n hN hs hs_conj hs_inv β hh hh_pos S i₀
  have ha2 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^
        (2 * n 0 * (2 * n 1) * n 2) ≤
      ∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ∏ i₂ : ZMod (n 2),
          ymExpect4D G s β N (fun U ↦
        ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), ∏ k₃ : ZMod (n 3),
          spqvOrbitFac n h s S (i₀, i₁, i₂, k₃) U (t₀, t₁, k₂, k₃)) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hE0_nn _) ha1 (n 2)).trans ?_
    simp_rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        pow_nonneg (hE2_nn _ _) _)
      fun i₀ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (hE2_nn _ _) _) fun i₁ _ ↦
        spqv_chessboard_step2 n hN hs hs_conj hs_inv β hh hh_pos S i₀ i₁
  have ha3 : (ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), f0 t₀ U t₀)) ^
        (2 * n 0 * (2 * n 1) * n 2 * n 3) ≤
      ∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ∏ i₂ : ZMod (n 2), ∏ i₃ : ZMod (n 3),
        ymExpect4D G s β N (fun U ↦
          if (i₀, i₁, i₂, i₃) ∈ S then evenOrbitProd h s n U else 1) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hE0_nn _) ha2 (n 3)).trans ?_
    simp_rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        pow_nonneg (hE3_nn _ _ _) _)
      fun i₀ _ ↦ Finset.prod_le_prod₀
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hE3_nn _ _ _) _)
        fun i₁ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (hE3_nn _ _ _) _)
          fun i₂ _ ↦ spqv_chessboard_step3 n hN hs hs_conj hs_inv β hh hh_pos S i₀ i₁ i₂
  refine ha3.trans_eq ?_
  have hflat : (∏ i₀ : ZMod (N 0), ∏ i₁ : ZMod (N 1), ∏ i₂ : ZMod (n 2),
      ∏ i₃ : ZMod (n 3),
        ymExpect4D G s β N (fun U ↦
          if (i₀, i₁, i₂, i₃) ∈ S then evenOrbitProd h s n U else 1)) =
      ∏ idx : SpqvOrbitIdx N n,
        if idx ∈ S then ymExpect4D G s β N (fun U ↦ evenOrbitProd h s n U) else 1 := by
    simp only [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i₀ _ ↦ Finset.prod_congr rfl fun i₁ _ ↦
      Finset.prod_congr rfl fun i₂ _ ↦ Finset.prod_congr rfl fun i₃ _ ↦ ?_
    by_cases hmem : (i₀, i₁, i₂, i₃) ∈ S
    · simp only [hmem, ↓reduceIte]
    · simp only [hmem, ↓reduceIte]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  rw [hflat, ← Finset.prod_filter, Finset.prod_const]
  congr 2; ext idx; simp

private lemma ymExpect4D_ceiling_singleClass_exp_le_spqv
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {D : ℝ} (hceil : ∀ g : G, s g ≤ D)
    {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {m_fl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m_fl ≤ s (a * b * c⁻¹ * d⁻¹))
    (cls : PlaqClass24) (J : Finset (Plaquette4D N))
    (hJ : ∀ p ∈ J, plaqTransverseClass p = cls) :
    ymExpect4D G s 1 N (fun U ↦
        ∏ p ∈ J, Real.exp (D - s (plaquetteHolonomy4D U p))) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * (D - m_fl))) ^ J.card := by
  classical
  rcases cls with ⟨pl, ⟨p2, p3⟩⟩
  let σ : Equiv.Perm (Fin 4) := spqvPlanePerm pl
  let N' : Fin 4 → ℕ := N ∘ σ
  let n' : Fin 4 → ℕ := n ∘ σ
  let _ : ∀ ν, NeZero (N' ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hN' : ∀ ν, N' ν = 2 * n' ν := fun ν ↦ hN (σ ν)
  have : NeZero (n' 2) := ⟨(half_side_pos hN' 2).ne'⟩
  have : NeZero (n' 3) := ⟨(half_side_pos hN' 3).ne'⟩
  let s2 : ZMod (N' 2) := if p2.1 = 0 then 1 else 0
  let s3 : ZMod (N' 3) := if p3.1 = 0 then 1 else 0
  let v : Site4D N' := mkSite4D (N := N') 0 0 s2 s3
  have hodd_shift_coord : ∀ {M k : ℕ} [NeZero M] [NeZero k] (hM : M = 2 * k)
      (z : ZMod M) (par : Fin 2), z.val % 2 = par.1 →
      ∃ j : ZMod k,
        z + (if par.1 = 0 then (1 : ZMod M) else 0) = ((2 * j.val + 1 : ℕ) : ZMod M) := by
    intro M k _ _ hM z par hpar
    set sh : ZMod M := if par.1 = 0 then 1 else 0
    have hz : z.val < M := ZMod.val_lt z
    have hpar_lt : par.1 < 2 := par.2
    have hval_odd : (z + sh).val % 2 = 1 := by
      dsimp only [sh]
      by_cases hp0 : par.1 = 0
      · simp only [hp0, ↓reduceIte]
        have hlt : z.val + 1 < M := by omega
        rw [zmod_add_one_val_of_lt_spqv hlt]; omega
      · simp only [hp0, ↓reduceIte, add_zero]; omega
    have hval_lt : (z + sh).val < M := ZMod.val_lt (z + sh)
    set q : ℕ := (z + sh).val / 2
    have hq_lt : q < k := by omega
    refine ⟨(q : ZMod k), ?_⟩
    rw [ZMod.val_natCast_of_lt hq_lt]
    have h2q : 2 * q + 1 = (z + sh).val := by omega
    rw [h2q, ZMod.natCast_zmod_val]
  have hmap_ex : ∀ p ∈ J, ∃ idx : SpqvOrbitIdx N' n',
      spqvOrbitSite (N := N') (n := n') idx = permSitePull σ p.1 + v := fun p hp ↦ by
    have hcls := hJ p hp
    have hpl : p.2 = pl := congrArg Prod.fst hcls
    have h2p : (p.1 (σ 2)).val % 2 = p2.1 := by
      have h2 := congrArg (fun c : PlaqClass24 ↦ c.2.1.1) hcls
      dsimp only [plaqTransverseClass] at h2
      rw [hpl] at h2
      exact h2
    have h3p : (p.1 (σ 3)).val % 2 = p3.1 := by
      have h3 := congrArg (fun c : PlaqClass24 ↦ c.2.2.1) hcls
      dsimp only [plaqTransverseClass] at h3
      rw [hpl] at h3
      exact h3
    obtain ⟨j2, hj2⟩ := hodd_shift_coord (hN' 2) (permSitePull σ p.1 2) p2 h2p
    obtain ⟨j3, hj3⟩ := hodd_shift_coord (hN' 3) (permSitePull σ p.1 3) p3 h3p
    refine ⟨(permSitePull σ p.1 0, permSitePull σ p.1 1, j2, j3), ?_⟩
    ext ν
    fin_cases ν
    · simp [spqvOrbitSite, mkSite4D, v]
    · simp [spqvOrbitSite, mkSite4D, v]
    · change ((2 * j2.val + 1 : ℕ) : ZMod (N' 2)) = permSitePull σ p.1 2 + s2
      exact hj2.symm
    · change ((2 * j3.val + 1 : ℕ) : ZMod (N' 3)) = permSitePull σ p.1 3 + s3
      exact hj3.symm
  let toOrb : Plaquette4D N → SpqvOrbitIdx N' n' := fun p ↦
    if hp : p ∈ J then Classical.choose (hmap_ex p hp) else (0, 0, 0, 0)
  have htoOrb_eq : ∀ p (hp : p ∈ J),
      spqvOrbitSite (N := N') (n := n') (toOrb p) = permSitePull σ p.1 + v := fun p hp ↦ by
    simp only [toOrb, hp, ↓reduceDIte]
    exact Classical.choose_spec (hmap_ex p hp)
  have htoOrb_inj : Set.InjOn toOrb J := fun p hp q hq hpq ↦ by
    have hsite : permSitePull σ p.1 + v = permSitePull σ q.1 + v := by
      rw [← htoOrb_eq p hp, ← htoOrb_eq q hq, hpq]
    have hpull : permSitePull σ p.1 = permSitePull σ q.1 := add_right_cancel hsite
    have hx : p.1 = q.1 := (Equiv.piCongrLeft (fun μ ↦ ZMod (N μ)) σ).symm.injective hpull
    have hpl_p : p.2 = pl := congrArg Prod.fst (hJ p hp)
    have hpl_q : q.2 = pl := congrArg Prod.fst (hJ q hq)
    exact Prod.ext hx (hpl_p.trans hpl_q.symm)
  set S : Finset (SpqvOrbitIdx N' n') := J.image toOrb
  have hS_card : S.card = J.card := Finset.card_image_of_injOn htoOrb_inj
  have htrans : ymExpect4D G s 1 N (fun U ↦
        ∏ p ∈ J, Real.exp (D - s (plaquetteHolonomy4D U p))) =
      ymExpect4D G s 1 N' (fun U ↦
        ∏ idx ∈ S, Real.exp (D - plaqVal s 0 1 lt01 U
          (spqvOrbitSite (N := N') (n := n') idx))) := by
    rw [← ymExpect4D_perm_axes G hs_inv 1 N σ, ← ymExpect4D_shiftConfig s 1 (-v)]
    congr 1; funext U
    rw [Finset.prod_image htoOrb_inj]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpl_p : p.2 = pl := congrArg Prod.fst (hJ p hp)
    have hval1 : s (plaquetteHolonomy4D (permLinkConfig G σ (shiftConfig (-v) U)) p) =
        plaqVal s 0 1 lt01 (shiftConfig (-v) U) (permSitePull σ p.1) := by
      have hp_eq : p = (p.1, pl) := Prod.ext rfl hpl_p
      rw [hp_eq]
      exact plaqVal_perm_rev hs_inv σ (shiftConfig (-v) U) p.1 pl.2 lt01
        (spqvPlanePerm_one pl) (spqvPlanePerm_zero pl)
    have hval2 : plaqVal s 0 1 lt01 (shiftConfig (-v) U) (permSitePull σ p.1) =
        plaqVal s 0 1 lt01 U (permSitePull σ p.1 + v) := by
      have hadd : permSitePull σ p.1 = (permSitePull σ p.1 + v) + (-v) := by abel
      conv_lhs => rw [hadd]
      exact plaqVal_shiftConfig s 0 1 lt01 (-v) U (permSitePull σ p.1 + v)
    rw [hval1, hval2, ← htoOrb_eq p hp]
  rw [htrans, ← hS_card]
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  set V : ℕ := 2 * n' 0 * (2 * n' 1) * n' 2 * n' 3
  have hVpos : 0 < V :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.two_pos (half_side_pos hN' 0))
      (Nat.mul_pos Nat.two_pos (half_side_pos hN' 1))) (half_side_pos hN' 2)) (half_side_pos hN' 3)
  have hVne : V ≠ 0 := hVpos.ne'
  have hcardL : Fintype.card (Link4D N') = 16 * V := by
    rw [card_link4D, Fin.prod_univ_four, hN' 0, hN' 1, hN' 2, hN' 3]; dsimp only [V]; ring
  have hcardP : (Fintype.card (Plaquette4D N') : ℝ) = 24 * (V : ℝ) := by
    have hnat : Fintype.card (Plaquette4D N') = 24 * V := by
      rw [card_plaquette4D, Fin.prod_univ_four, hN' 0, hN' 1, hN' 2, hN' 3]; dsimp only [V]; ring
    rw [hnat]; norm_num
  set K : ℝ := (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * (D - m_fl))
  have hK_nn : 0 ≤ K := mul_nonneg (pow_nonneg (inv_nonneg.mpr hv.le) 16) (Real.exp_pos _).le
  let h_exp : ℝ → ℝ := fun r ↦ Real.exp (D - r)
  have hh_cont : Continuous h_exp :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id)
  set Y : ℝ := ymExpect4D G s 1 N' (fun U ↦ evenOrbitProd h_exp s n' U)
  have hY_nn : 0 ≤ Y := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs 1 N' fun U ↦ by
    unfold evenOrbitProd
    exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hZ_pos := wilsonPartition4D_pos G hs 1 N'
  have horb_cont : Continuous (fun U : Link4D N' → G ↦ evenOrbitProd h_exp s n' U) :=
    continuous_evenOrbitProd hh_cont hs n'
  have hA_pt : ∀ U : Link4D N' → G,
      wilsonBoltzmann4D s 1 U * evenOrbitProd h_exp s n' U ≤ Real.exp (D * (24 * (V : ℝ))) := by
    intro U
    have horb_sum := evenOrbit_sum_le n' hN'
      (fun q : Plaquette4D N' ↦ D - s (plaquetteHolonomy4D U q))
      (fun _ ↦ sub_nonneg.mpr (hceil _))
    have horb_prod_eq : evenOrbitProd h_exp s n' U =
        Real.exp (∑ j₃ ∈ Finset.range (n' 3), ∑ j₂ ∈ Finset.range (n' 2),
          ∑ t₁ : ZMod (N' 1), ∑ t₀ : ZMod (N' 0),
            (D - s (plaquetteHolonomy4D U
              (mkSite4D (N := N') t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N' 2))
                ((2 * j₃ + 1 : ℕ) : ZMod (N' 3)), ⟨(0, 1), lt01⟩)))) := by
      unfold evenOrbitProd h_exp plaqVal; simp only [Real.exp_sum]
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [horb_prod_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htot : 1 * (∑ q : Plaquette4D N', s (plaquetteHolonomy4D U q)) +
        ∑ q : Plaquette4D N', (D - s (plaquetteHolonomy4D U q)) = D * (24 * (V : ℝ)) := by
      rw [one_mul, ← Finset.sum_add_distrib]
      have hsum_D : (∑ q : Plaquette4D N',
          (s (plaquetteHolonomy4D U q) + (D - s (plaquetteHolonomy4D U q)))) =
          (Fintype.card (Plaquette4D N') : ℝ) * D := by
        simp only [add_sub_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_D, hcardP]; ring
    linarith
  have hB_cont := continuous_wilsonBoltzmann4D G (N := N') hs 1
  have hint_orb : Integrable (fun U ↦ wilsonBoltzmann4D s 1 U * evenOrbitProd h_exp s n' U)
      (linkHaar4D G N') :=
    (hB_cont.mul horb_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA_int := integral_mono hint_orb (integrable_const _) hA_pt
  rw [integral_const, probReal_univ, one_smul] at hA_int
  have hA : Y * wilsonPartition4D G s 1 N' ≤ Real.exp (D * (24 * (V : ℝ))) := by
    dsimp only [Y]; unfold ymExpect4D; rwa [div_mul_cancel₀ _ hZ_pos.ne']
  have hlow := wilsonPartition4D_ge_smallBall hs hW hm zero_le_one N'
  rw [hcardL, hcardP, one_mul] at hlow
  have hY_le_KV : Y ≤ K ^ V := by
    set c_low : ℝ := ((probHaar G) W).toReal ^ (16 * V) * Real.exp (m_fl * (24 * (V : ℝ)))
    have hc_pos : 0 < c_low := mul_pos (pow_pos hv _) (Real.exp_pos _)
    have h1 : Y * c_low ≤ Real.exp (D * (24 * (V : ℝ))) :=
      (mul_le_mul_of_nonneg_left hlow hY_nn).trans hA
    have hvv : (((probHaar G) W).toReal⁻¹ ^ 16) ^ V * ((probHaar G) W).toReal ^ (16 * V) =
        1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hv.ne', one_pow]
    have hee : Real.exp (24 * (D - m_fl)) ^ V * Real.exp (m_fl * (24 * (V : ℝ))) =
        Real.exp (D * (24 * (V : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hid : K ^ V * c_low = Real.exp (D * (24 * (V : ℝ))) := by
      dsimp only [K, c_low]
      calc ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * (D - m_fl))) ^ V *
            (((probHaar G) W).toReal ^ (16 * V) * Real.exp (m_fl * (24 * (V : ℝ))))
          = ((((probHaar G) W).toReal⁻¹ ^ 16) ^ V * ((probHaar G) W).toReal ^ (16 * V)) *
              (Real.exp (24 * (D - m_fl)) ^ V * Real.exp (m_fl * (24 * (V : ℝ)))) := by
            rw [mul_pow]; ring
        _ = Real.exp (D * (24 * (V : ℝ))) := by rw [hvv, hee, one_mul]
    rw [← hid] at h1
    exact le_of_mul_le_mul_right h1 hc_pos
  have hch := ymExpect4D_orbitSubset_chessboard_spqv n' hN' hs hs_conj hs_inv 1 hh_cont
    (fun _ ↦ Real.exp_pos _) S
  have hpow_le : (ymExpect4D G s 1 N' (fun U ↦
        ∏ idx ∈ S, Real.exp (D - plaqVal s 0 1 lt01 U
          (spqvOrbitSite (N := N') (n := n') idx)))) ^ V ≤ (K ^ S.card) ^ V := by
    calc _ ≤ Y ^ S.card := hch
      _ ≤ (K ^ V) ^ S.card := pow_le_pow_left₀ hY_nn hY_le_KV S.card
      _ = (K ^ S.card) ^ V := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ hVne (pow_nonneg hK_nn S.card) hpow_le

/-- **`SPQV2a` (`duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox` — zero open hypotheses):**
    1. Continuity, conjugation invariance, inversion invariance, ceiling bound
       `duhamelBridgePlaq s₀ s₁ β₀ β₁ t u ≤ duhamelBridgeCeiling d₀ d₁ β₀ β₁
       t`, and strict unique
       global maximum at `1 ∈ G_sc` on `t ∈ [0, 1)` (when `s₀ = F_sc.wilsonPlaq`, `0 < β₀`,
       `0 ≤ β₁`, `s₁ u ≤ s₁ 1`);
    2. Ceiling-form 4D single-class multi-plaquette chessboard bound on `cube4 (2 * n)` at unit
       coupling (`duhamelActionExpect`). -/
theorem duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {s₁ : G_sc → ℝ} (hs₁_cont : Continuous s₁)
    (hs₁_conj : ∀ g u : G_sc, s₁ (g * u * g⁻¹) = s₁ u)
    (hs₁_inv : ∀ u : G_sc, s₁ u⁻¹ = s₁ u) :
    (∀ (β₀ β₁ t : ℝ),
      Continuous (duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t) ∧
      (∀ g u : G_sc,
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t (g * u * g⁻¹) =
          duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u) ∧
      (∀ u : G_sc,
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u⁻¹ =
          duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u)) ∧
    (∀ {d₁ β₀ β₁ t : ℝ}, 0 ≤ β₀ → 0 ≤ β₁ → t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ u : G_sc, s₁ u ≤ d₁) →
      ∀ u : G_sc,
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u ≤
          duhamelBridgeCeiling (d_sc : ℝ) d₁ β₀ β₁ t) ∧
    (∀ {β₀ β₁ t : ℝ}, 0 < β₀ → 0 ≤ β₁ → 0 ≤ t → t < 1 →
      (∀ u : G_sc, s₁ u ≤ s₁ 1) →
      ∀ u : G_sc,
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u ≤
          duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t 1 ∧
        (duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u =
          duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t 1 ↔ u = 1)) ∧
    (∀ {d₁ β₀ β₁ t : ℝ}, 0 ≤ β₀ → 0 ≤ β₁ → t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ u : G_sc, s₁ u ≤ d₁) →
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 *
          n μ) →
      ∀ {W : Set G_sc}, IsOpen W → (1 : G_sc) ∈ W →
      ∀ {m_fl : ℝ},
        (∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ e ∈ W,
          m_fl ≤ duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t (a * b * c⁻¹ *
              e⁻¹)) →
      ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D N)),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D G_sc (duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t) 1 N
            (fun U ↦ ∏ p ∈ J, Real.exp (duhamelBridgeCeiling (d_sc : ℝ) d₁ β₀ β₁ t -
              duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t (plaquetteHolonomy4D U p))) ≤
          ((((probHaar G_sc) W).toReal)⁻¹ ^ 16 *
            Real.exp (24 * (duhamelBridgeCeiling (d_sc : ℝ) d₁ β₀ β₁ t -
                m_fl))) ^ J.card) := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsymm : ∀ (β₀ β₁ t : ℝ),
      Continuous (duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t) ∧
      (∀ g u : G_sc,
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t (g * u * g⁻¹) =
          duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u) ∧
      (∀ u : G_sc,
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u⁻¹ =
          duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u) := fun β₀ β₁ t ↦ by
    refine ⟨?_, fun g u ↦ ?_, fun u ↦ ?_⟩
    · unfold duhamelBridgePlaq
      exact (continuous_const.mul hlaws.2.1).add (continuous_const.mul hs₁_cont)
    · unfold duhamelBridgePlaq
      rw [hlaws.2.2.1 g u, hs₁_conj g u]
    · unfold duhamelBridgePlaq
      rw [hlaws.2.2.2.1 u, hs₁_inv u]
  have hceil : ∀ {d₁ β₀ β₁ t : ℝ}, 0 ≤ β₀ → 0 ≤ β₁ →
      t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ u : G_sc, s₁ u ≤ d₁) →
      ∀ u : G_sc,
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u ≤
          duhamelBridgeCeiling (d_sc : ℝ) d₁ β₀ β₁ t := by
    intro d₁ β₀ β₁ t hβ₀ hβ₁ ht hs₁_le u
    unfold duhamelBridgePlaq duhamelBridgeCeiling
    have hF_le : F_sc.wilsonPlaq u ≤ (d_sc : ℝ) := le_of_abs_le (hlaws.2.2.2.2.2.1 u)
    have h1mt : 0 ≤ (1 - t) * β₀ := mul_nonneg (sub_nonneg.mpr ht.2) hβ₀
    have ht1 : 0 ≤ t * β₁ := mul_nonneg ht.1 hβ₁
    exact add_le_add (mul_le_mul_of_nonneg_left hF_le h1mt)
      (mul_le_mul_of_nonneg_left (hs₁_le u) ht1)
  refine ⟨hsymm, hceil, ?_, ?_⟩
  · intro β₀ β₁ t hβ₀ hβ₁ ht0 ht1 hs₁_max u
    have h1mt_pos : 0 < (1 - t) * β₀ := mul_pos (sub_pos.mpr ht1) hβ₀
    have ht_nn : 0 ≤ t * β₁ := mul_nonneg ht0 hβ₁
    have hF_le : F_sc.wilsonPlaq u ≤ F_sc.wilsonPlaq 1 := by
      rw [hlaws.2.2.2.2.1]; exact le_of_abs_le (hlaws.2.2.2.2.2.1 u)
    have hle : duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t u ≤
        duhamelBridgePlaq F_sc.wilsonPlaq s₁ β₀ β₁ t 1 := by
      unfold duhamelBridgePlaq
      exact add_le_add (mul_le_mul_of_nonneg_left hF_le h1mt_pos.le)
        (mul_le_mul_of_nonneg_left (hs₁_max u) ht_nn)
    refine ⟨hle, ⟨fun heq ↦ ?_, fun hu1 ↦ hu1 ▸ rfl⟩⟩
    unfold duhamelBridgePlaq at heq
    have hs₁_sub : 0 ≤ t * β₁ * (s₁ 1 -
        s₁ u) := mul_nonneg ht_nn (sub_nonneg.mpr (hs₁_max u))
    have hF_sub : 0 ≤ (1 - t) * β₀ * (F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq u) :=
      mul_nonneg h1mt_pos.le (sub_nonneg.mpr hF_le)
    have hsum0 : (1 - t) * β₀ * (F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq u) +
        t * β₁ * (s₁ 1 - s₁ u) = 0 := by linarith
    have hprod0 : (1 - t) * β₀ * (F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq u) = 0 := by linarith
    rcases mul_eq_zero.mp hprod0 with h0 | hdiff0
    · linarith
    · have hFeq : F_sc.wilsonPlaq u = (d_sc : ℝ) := by
        rw [← hlaws.2.2.2.2.1]; linarith
      exact (hlaws.2.2.2.2.2.2.2 u).mp hFeq
  · intro d₁ β₀ β₁ t hβ₀ hβ₁ ht hs₁_le N _ n hN W hW h1W m_fl hm cls J hJ
    obtain ⟨hs_c, hs_cj, hs_iv⟩ := hsymm β₀ β₁ t
    exact ymExpect4D_ceiling_singleClass_exp_le_spqv n hN hs_c hs_cj hs_iv
      (hceil hβ₀ hβ₁ ht hs₁_le) hW h1W hm cls J hJ

section SpqvWalkPeierls

private abbrev SpqvWalkCode (R : ℕ) : Type :=
  (Fin 4 → Fin (2 * R + 1)) × (Fin R → (Fin 4 → Fin 3))

private abbrev SpqvBadTuple (R : ℕ) : Type :=
  SpqvWalkCode R × PlaqClass24 × (Fin (R + 1) → Bool)

private def spqvDecodeWalkNat (M R : ℕ) (w : SpqvWalkCode R) (k : ℕ) : Site4D (cube4 M) :=
  match k with
  | 0 => fun μ ↦ (((w.1 μ : ℕ) : ℤ) - (R : ℤ) : ZMod M)
  | k' + 1 =>
    if hk : k' < R then
      fun μ ↦ spqvDecodeWalkNat M R w k' μ +
        ((((w.2 ⟨k', hk⟩ μ : ℕ) : ℤ) - 1 : ℤ) : ZMod (cube4 M μ))
    else
      spqvDecodeWalkNat M R w k'

private def spqvDecodeWalk (M R : ℕ) (w : SpqvWalkCode R) (i : Fin (R + 1)) : Site4D (cube4 M) :=
  spqvDecodeWalkNat M R w i.1

private def spqvBadPlaqs (M R : ℕ) [NeZero M] (t : SpqvBadTuple R) :
    Finset (Plaquette4D (cube4 M)) :=
  (Finset.univ.filter fun i : Fin (R + 1) ↦
    t.2.2 i = true ∧ plaqTransverseClass (spqvDecodeWalk M R t.1 i, t.2.1.1) = t.2.1).image
    fun i ↦ (spqvDecodeWalk M R t.1 i, t.2.1.1)

private def spqvValidBadTuples (M R : ℕ) [NeZero M] : Finset (SpqvBadTuple R) :=
  Finset.univ.filter fun t : SpqvBadTuple R ↦ R / 24 + 1 ≤ (spqvBadPlaqs M R t).card

private lemma card_spqvBadTuple (R : ℕ) :
    Fintype.card (SpqvBadTuple R) = (2 * R + 1) ^ 4 * 81 ^ R * 24 * 2 ^ (R + 1) := by
  have hwalk : Fintype.card (SpqvWalkCode R) = (2 * R + 1) ^ 4 * 81 ^ R := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have h81 : (3 : ℕ) ^ 4 = 81 := by decide
    rw [h81]
  rw [Fintype.card_prod, hwalk, Fintype.card_prod, card_plaqClass24_spqv, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  ring

private lemma exists_nodup_spanningRoughPath_spqv
    {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M R : ℕ}
    {U : Link4D (cube4 M) → G} {γ₀ : List (Site4D (cube4 M))}
    (hγ₀ : IsSpanningRoughPath4D F ε₀ M R U γ₀) :
    ∃ γ : List (Site4D (cube4 M)), γ.Nodup ∧ IsSpanningRoughPath4D F ε₀ M R U γ := by
  classical
  have haux : ∀ k : ℕ, ∀ γ : List (Site4D (cube4 M)), γ.length ≤ k →
      IsSpanningRoughPath4D F ε₀ M R U γ →
      ∃ γ' : List (Site4D (cube4 M)), γ'.Nodup ∧ IsSpanningRoughPath4D F ε₀ M R U γ' := by
    intro k
    induction k with
    | zero =>
      intro γ hlen ⟨hne, _⟩
      exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hne
    | succ k ih =>
      intro γ hlen hspan
      by_cases hnd : γ.Nodup
      · exact ⟨γ, hnd, hspan⟩
      · obtain ⟨hne, hpath, hmem, hhd, hlast⟩ := hspan
        rw [List.Nodup, List.pairwise_iff_getElem] at hnd
        push Not at hnd
        obtain ⟨i, j, hi, hj, hlt, hij_eq⟩ := hnd
        set γ₁ : List (Site4D (cube4 M)) := γ.take (i + 1) ++ γ.drop (j + 1)
        have hlen₁ : γ₁.length = (i + 1) + (γ.length - (j + 1)) := by
          dsimp only [γ₁]
          rw [List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (by omega : i + 1 ≤ γ.length)]
        have hne₁ : γ₁ ≠ [] := by
          intro hemp
          have h0 : γ₁.length = 0 := by rw [hemp]; rfl
          omega
        have hmem₁ : ∀ x ∈ γ₁,
            isRoughSite4D F ε₀ U x ∧ R ≤ torusInfDist M 0 x ∧ torusInfDist M 0 x ≤ 2 *
                R := by
          intro x hx
          dsimp only [γ₁] at hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hmem x (List.mem_of_mem_take h1)
          · exact hmem x (List.mem_of_mem_drop h2)
        have hhd₁ : torusInfDist M 0 (γ₁.head hne₁) = R := by
          have h0 : γ₁.head hne₁ = γ.head hne := by
            rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
            dsimp only [γ₁]
            rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
          rw [h0]; exact hhd
        have hlast₁ : torusInfDist M 0 (γ₁.getLast hne₁) = 2 * R := by
          have hL : γ₁.getLast hne₁ = γ.getLast hne := by
            by_cases hjL : j + 1 = γ.length
            · have hdrop_nil : γ.drop (j + 1) = [] := by
                rw [List.drop_eq_nil_iff]; omega
              have hγ1_eq : γ₁ = γ.take (i + 1) := by dsimp [γ₁]; rw [hdrop_nil,
                  List.append_nil]
              rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              have he1 : γ₁[γ₁.length - 1]'(by omega) = γ[i]'hi := by
                simp only [hγ1_eq, List.getElem_take]
                congr 1; rw [List.length_take, Nat.min_eq_left (by omega)]; omega
              rw [he1, hij_eq]
              congr 1; omega
            · rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              have hlen_t : (γ.take (i + 1)).length = i + 1 := by
                rw [List.length_take]; omega
              have hge_t : (γ.take (i + 1)).length ≤ γ₁.length - 1 := by omega
              dsimp only [γ₁]
              rw [List.getElem_append_right (by dsimp only [γ₁] at hge_t; exact hge_t),
                List.getElem_drop]
              congr 1
              rw [List.length_append, List.length_take, List.length_drop,
                Nat.min_eq_left (by omega : i + 1 ≤ γ.length)]
              omega
          rw [hL]; exact hlast
        have hpath₁ : IsLInfPath4D M γ₁ := by
          intro t ht
          have hlen_t : (γ.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
          by_cases ht1 : t + 1 < i + 1
          · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[t]'(by omega) := by
              dsimp only [γ₁]
              rw [List.getElem_append_left (by omega), List.getElem_take]
            have e2 : γ₁[t + 1]'ht = γ[t + 1]'(by omega) := by
              dsimp only [γ₁]
              rw [List.getElem_append_left (by omega), List.getElem_take]
            rw [e1, e2]; exact hpath t (by omega)
          · by_cases ht2 : t = i
            · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) = γ[i]'hi := by
                dsimp only [γ₁]
                rw [List.getElem_append_left (by omega), List.getElem_take]; congr 1
              have e2 : γ₁[t + 1]'ht = γ[j + 1]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              rw [e1, e2, hij_eq]; exact hpath j (by omega)
            · have e1 : γ₁[t]'(Nat.lt_of_succ_lt ht) =
                  γ[(j + 1) + (t - (i + 1))]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              have e2 : γ₁[t + 1]'ht =
                  γ[(j + 1) + (t - (i + 1)) + 1]'(by omega) := by
                dsimp only [γ₁]
                rw [List.getElem_append_right (by omega), List.getElem_drop]
                congr 1; omega
              rw [e1, e2]; exact hpath ((j + 1) + (t - (i + 1))) (by omega)
        exact ih γ₁ (by omega) ⟨hne₁, hpath₁, hmem₁, hhd₁, hlast₁⟩
  exact haux γ₀.length γ₀ le_rfl hγ₀

private lemma exists_spqvBadTuple_of_not_mem_spanningCutSet
    {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M R : ℕ} [NeZero M]
    {U : Link4D (cube4 M) → G} (hU : U ∈ (spanningCutSetGoodEvent4D F ε₀ M R)ᶜ) :
    ∃ t ∈ spqvValidBadTuples M R,
      ∀ q ∈ spqvBadPlaqs M R t,
        ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U q) := by
  classical
  rw [Set.mem_compl_iff, spanningCutSetGoodEvent4D, Set.mem_ofPred_eq, not_not] at hU
  obtain ⟨γ₀, hγ₀⟩ := hU
  obtain ⟨γ, hnd, hspan⟩ := exists_nodup_spanningRoughPath_spqv F ε₀ hγ₀
  have hlen_ge : R + 1 ≤ γ.length := by
    obtain ⟨hne, hpath, _, hhd, hlast⟩ := hspan
    have hlen_pos : 0 < γ.length := List.length_pos_iff.mpr hne
    have hdist : ∀ (k : ℕ) (hk : k < γ.length),
        torusInfDist M 0 (γ[k]'hk) ≤ torusInfDist M 0 (γ[0]'hlen_pos) + k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have htri := torusInfDist_triangle (M := M) 0 (γ[k]'(by omega)) (γ[k + 1]'hk)
        have hst := hpath k hk
        have hprev := ih (by omega)
        omega
    have hL := hdist (γ.length - 1) (by omega)
    have h0 : γ[0]'hlen_pos = γ.head hne := (List.head_eq_getElem_zero hne).symm
    have h1 : γ[γ.length - 1]'(by omega) = γ.getLast hne := (List.getLast_eq_getElem hne).symm
    rw [h0, h1, hhd, hlast] at hL
    omega
  obtain ⟨hne, hpath, hmem, hhd, _⟩ := hspan
  set p : List (Site4D (cube4 M)) := γ.take (R + 1)
  have hp_len : p.length = R + 1 := by
    dsimp only [p]; rw [List.length_take, Nat.min_eq_left hlen_ge]
  have hp_nd : p.Nodup := hnd.take
  have hp_path : IsLInfPath4D M p := fun i hi ↦ by
    have hi_lt : i + 1 < γ.length := by omega
    have e1 : p[i]'(Nat.lt_of_succ_lt hi) = γ[i]'(by omega) := List.getElem_take
    have e2 : p[i + 1]'hi = γ[i + 1]'hi_lt := List.getElem_take
    rw [e1, e2]; exact hpath i hi_lt
  have hp_hd : torusInfDist M 0 (p[0]'(by omega)) ≤ R := by
    have e0 : p[0]'(by omega) = γ.head hne := by
      rw [List.head_eq_getElem_zero]; exact List.getElem_take
    rw [e0, hhd]
  have hball_code : ∀ {u : ZMod M}, torusCoordDist M 0 u ≤ R →
      ∃ c : Fin (2 * R + 1), (((c : ℕ) : ℤ) - (R : ℤ) : ZMod M) = u := by
    intro u hu
    unfold torusCoordDist at hu
    rw [zero_sub, sub_zero] at hu
    rcases min_le_iff.mp hu with hneg | hpos
    · refine ⟨⟨R - (-u).val, by omega⟩, ?_⟩
      have hsub : (((R - (-u).val : ℕ) : ℤ) - (R : ℤ)) = -(((-u).val : ℕ) : ℤ) := by omega
      dsimp only
      rw [← Int.cast_sub, hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]
    · refine ⟨⟨R + u.val, by omega⟩, ?_⟩
      have hadd : (((R + u.val : ℕ) : ℤ) - (R : ℤ)) = ((u.val : ℕ) : ℤ) := by omega
      dsimp only
      rw [← Int.cast_sub, hadd, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hstep_code : ∀ {u v : ZMod M}, torusCoordDist M u v ≤ 1 →
      ∃ δ : Fin 3, u + ((((δ : ℕ) : ℤ) - 1 : ℤ) : ZMod M) = v := by
    intro u v huv
    unfold torusCoordDist at huv
    rcases min_le_iff.mp huv with h1 | h2
    · refine ⟨⟨1 - (u - v).val, by omega⟩, ?_⟩
      have hsub : (((1 - (u - v).val : ℕ) : ℤ) - 1) = -(((u - v).val : ℕ) : ℤ) := by omega
      rw [hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · refine ⟨⟨1 + (v - u).val, by omega⟩, ?_⟩
      have hadd : (((1 + (v - u).val : ℕ) : ℤ) - 1) = (((v - u).val : ℕ) : ℤ) := by omega
      rw [hadd, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  have hcoord0 : ∀ μ : Fin 4, ∃ c : Fin (2 * R + 1),
      (((c : ℕ) : ℤ) - (R : ℤ) : ZMod M) = (p[0]'(by omega)) μ := fun μ ↦
    hball_code ((Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (0 : ZMod M)
      ((p[0]'(by omega)) ν)) (Finset.mem_univ μ)).trans hp_hd)
  choose c0 hc0 using hcoord0
  have hstep : ∀ (k : Fin R) (μ : Fin 4), ∃ δ : Fin 3,
      (p[k.1]'(by omega)) μ + ((((δ : ℕ) : ℤ) - 1 : ℤ) : ZMod (cube4 M μ)) =
        (p[k.1 + 1]'(by omega)) μ := fun k μ ↦
    hstep_code ((Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M
      ((p[k.1]'(by omega)) ν) ((p[k.1 + 1]'(by omega)) ν))
      (Finset.mem_univ μ)).trans (hp_path k.1 (by omega)))
  choose step hstep_eq using hstep
  let w : SpqvWalkCode R := (c0, step)
  have hw : ∀ i : Fin (R + 1), spqvDecodeWalk M R w i = p[i.1]'(by omega) := by
    have hind : ∀ (k : ℕ) (hk : k < R + 1), spqvDecodeWalkNat M R w k = p[k]'(by omega) := by
      intro k
      induction k with
      | zero => intro _; ext μ; exact hc0 μ
      | succ k ih =>
        intro hk
        have hkR : k < R := by omega
        simp only [spqvDecodeWalkNat, hkR, ↓reduceDIte]
        ext μ; rw [ih (by omega)]; exact hstep_eq ⟨k, hkR⟩ μ
    exact fun i ↦ hind i.1 i.2
  have hrough_i : ∀ i : Fin (R + 1), ∃ pl : PlaqPlane4D,
      ε₀ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (spqvDecodeWalk M R w i, pl)) :=
    fun i ↦ by
      have hmem_p : spqvDecodeWalk M R w i ∈ γ := by
        rw [hw i]
        exact List.mem_of_mem_take (List.getElem_mem (by omega : i.1 < p.length))
      exact (hmem _ hmem_p).1
  choose pl_of hpl_of using hrough_i
  let cls_of : Fin (R + 1) → PlaqClass24 :=
    fun i ↦ plaqTransverseClass (spqvDecodeWalk M R w i, pl_of i)
  have hex_cls : ∃ c₀ : PlaqClass24,
      R / 24 + 1 ≤ (Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c₀).card := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ c : PlaqClass24,
        (Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c).card = R + 1 := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin (R + 1))))
        (t := (Finset.univ : Finset PlaqClass24)) (g := cls_of)
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hsum_le : ∑ c : PlaqClass24,
        (Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c).card ≤
        ∑ _c : PlaqClass24, (R / 24) :=
      Finset.sum_le_sum fun c _ ↦ Nat.le_of_lt_succ (hall c)
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, card_plaqClass24_spqv, smul_eq_mul] at hsum_le
    omega
  obtain ⟨c₀, hc₀⟩ := hex_cls
  let S_i : Finset (Fin (R + 1)) := Finset.univ.filter fun i : Fin (R + 1) ↦ cls_of i = c₀
  let mask : Fin (R + 1) → Bool := fun i ↦ decide (i ∈ S_i)
  let t : SpqvBadTuple R := (w, c₀, mask)
  have hpl_eq : ∀ i ∈ S_i, pl_of i = c₀.1 := fun i hi ↦
    congrArg Prod.fst (Finset.mem_filter.mp hi).2
  have hsub_idx : S_i ⊆ Finset.univ.filter fun i : Fin (R + 1) ↦
      t.2.2 i = true ∧ plaqTransverseClass (spqvDecodeWalk M R t.1 i, t.2.1.1) = t.2.1 := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t, mask, hi], ?_⟩
    have hcls : cls_of i = c₀ := (Finset.mem_filter.mp hi).2
    have hp1 : pl_of i = c₀.1 := hpl_eq i hi
    dsimp only [t, cls_of] at hcls ⊢
    rwa [← hp1]
  have hinj_decode :
      Set.InjOn (fun i : Fin (R + 1) ↦ (spqvDecodeWalk M R w i, c₀.1)) (S_i : Set _) := by
    intro a _ b _ hab
    have hsite : spqvDecodeWalk M R w a = spqvDecodeWalk M R w b := congrArg Prod.fst hab
    rw [hw a, hw b] at hsite
    have hpw := List.pairwise_iff_getElem.mp hp_nd
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hsite (hpw a.1 b.1 (by omega) (by omega) hlt)
    · exact Fin.ext heq
    · exact absurd hsite.symm (hpw b.1 a.1 (by omega) (by omega) hgt)
  have hcard_ge : R / 24 + 1 ≤ (spqvBadPlaqs M R t).card := by
    have himg_sub : S_i.image (fun i : Fin (R + 1) ↦ (spqvDecodeWalk M R w i, c₀.1)) ⊆
        spqvBadPlaqs M R t := Finset.image_subset_image hsub_idx
    calc R / 24 + 1 ≤ S_i.card := hc₀
      _ = (S_i.image (fun i : Fin (R + 1) ↦ (spqvDecodeWalk M R w i, c₀.1))).card :=
          (Finset.card_image_of_injOn hinj_decode).symm
      _ ≤ (spqvBadPlaqs M R t).card := Finset.card_le_card himg_sub
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_ge⟩, fun q hq ↦ ?_⟩
  obtain ⟨i, hi_filt, rfl⟩ := Finset.mem_image.mp hq
  have hi_mask : mask i = true := (Finset.mem_filter.mp hi_filt).2.1
  have hi_mem : i ∈ S_i := by simpa [mask] using hi_mask
  rw [← hpl_eq i hi_mem]
  exact hpl_of i

private lemma generalCeiling_spanningCutSet_peierls_le_spqv
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {s : G_sc → ℝ} (hs : Continuous s)
    {D Λ B_mom ε₀ : ℝ} (hΛ : 0 ≤ Λ) (hBmom : 0 < B_mom)
    {M n R : ℕ} [NeZero M] (_hM : M = 2 * n) (hR1 : 1 ≤ R)
    (hrough_drop : ∀ u : G_sc, ε₀ ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u → Λ ≤ D - s u)
    (hmulti : ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D (cube4 M))),
      (∀ p ∈ J, plaqTransverseClass p = cls) →
      ymExpect4D G_sc s 1 (cube4 M)
        (fun U ↦ ∏ p ∈ J, Real.exp (D - s (plaquetteHolonomy4D U p))) ≤ B_mom ^ J.card)
    (hthresh : B_mom * Real.exp (-Λ) ≤ ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24) :
    ymExpect4D G_sc s 1 (cube4 M)
        ((spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  have _ := hΛ
  have hmeas_good : MeasurableSet (spanningCutSetGoodEvent4D F_sc ε₀ M R) :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  have hmeas_bad : MeasurableSet (spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ := hmeas_good.compl
  let major : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
    ∑ t ∈ spqvValidBadTuples M R,
      Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
        ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q))
  have hmaj_cont : Continuous major :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun q _ ↦ Real.continuous_exp.comp
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G_sc q))))
  have hpt : ∀ U : Link4D (cube4 M) → G_sc,
      (spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤
          major U := fun U ↦ by
    by_cases hU : U ∈ (spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ
    · rw [Set.indicator_of_mem hU]
      obtain ⟨t, ht_mem,
          ht_rough⟩ := exists_spqvBadTuple_of_not_mem_spanningCutSet F_sc ε₀ hU
      have hterm_ge1 : (1 : ℝ) ≤
          Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
            ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q)) := by
        rw [← Real.exp_sum, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have hsum_ge : Λ * ((spqvBadPlaqs M R t).card : ℝ) ≤
            ∑ q ∈ spqvBadPlaqs M R t, (D - s (plaquetteHolonomy4D U q)) := by
          calc Λ * ((spqvBadPlaqs M R t).card : ℝ)
              = ∑ _q ∈ spqvBadPlaqs M R t, Λ := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ q ∈ spqvBadPlaqs M R t, (D - s (plaquetteHolonomy4D U q)) :=
                Finset.sum_le_sum fun q hq ↦ hrough_drop _ (ht_rough q hq)
        linarith
      exact hterm_ge1.trans (Finset.single_le_sum
        (f := fun t' : SpqvBadTuple R ↦
          Real.exp (-(Λ * ((spqvBadPlaqs M R t').card : ℝ))) *
            ∏ q ∈ spqvBadPlaqs M R t', Real.exp (D - s (plaquetteHolonomy4D U q)))
        (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
        ht_mem)
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs 1
  have hZ_pos := wilsonPartition4D_pos G_sc hs 1 (cube4 M)
  have hint_lhs : Integrable (fun U : Link4D (cube4 M) → G_sc ↦
      wilsonBoltzmann4D s 1 U *
        (spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G_sc (cube4 M)) := by
    have h1 : Integrable (fun U : Link4D (cube4 M) → G_sc ↦ wilsonBoltzmann4D s 1 U)
        (linkHaar4D G_sc (cube4 M)) :=
      hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine h1.mono'
      (hB_cont.aestronglyMeasurable.mul
        (measurable_const.indicator hmeas_bad).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ 1 U)]
    by_cases hU : U ∈ (spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ
    · rw [Set.indicator_of_mem hU, abs_one, mul_one]
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]; exact (wilsonBoltzmann4D_pos _ 1 U).le
  have hint_rhs : Integrable (fun U : Link4D (cube4 M) → G_sc ↦
      wilsonBoltzmann4D s 1 U * major U) (linkHaar4D G_sc (cube4 M)) :=
    (hB_cont.mul hmaj_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_le : ymExpect4D G_sc s 1 (cube4 M)
        ((spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ymExpect4D G_sc s 1 (cube4 M) major := by
    unfold ymExpect4D
    exact div_le_div_of_nonneg_right
      (integral_mono hint_lhs hint_rhs fun U ↦
        mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos _ 1 U).le)
      hZ_pos.le
  have hmaj_sum : ymExpect4D G_sc s 1 (cube4 M) major =
      ∑ t ∈ spqvValidBadTuples M R,
        Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
          ymExpect4D G_sc s 1 (cube4 M) (fun U ↦
            ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q))) := by
    unfold ymExpect4D; dsimp only [major]
    have hterm_int : ∀ t ∈ spqvValidBadTuples M R, Integrable (fun U : Link4D (cube4 M) →
        G_sc ↦
        wilsonBoltzmann4D s 1 U *
          (Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
            ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q))))
        (linkHaar4D G_sc (cube4 M)) := fun t _ ↦
      (hB_cont.mul (continuous_const.mul (continuous_finsetProd _ fun q _ ↦
        Real.continuous_exp.comp (continuous_const.sub
          (hs.comp (continuous_plaquetteHolonomy4D G_sc q)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum (spqvValidBadTuples M R) hterm_int, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hassoc : (fun U : Link4D (cube4 M) → G_sc ↦
          wilsonBoltzmann4D s 1 U *
            (Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
              ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q)))) =
        fun U ↦ Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
          (wilsonBoltzmann4D s 1 U *
            ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q))) := by
      funext U; ring
    rw [hassoc, integral_const_mul, mul_div_assoc]
  set q_rate : ℝ := B_mom * Real.exp (-Λ)
  have hq_nn : 0 ≤ q_rate := by dsimp only [q_rate]; positivity
  set u : ℝ := (200 * Real.exp kappaBanachUV)⁻¹
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hu_pos : 0 < u := inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]
    have h1 : (1 : ℝ) ≤ 200 * Real.exp kappaBanachUV := by
      have he : 1 ≤ Real.exp kappaBanachUV := Real.one_le_exp hκ_pos.le
      linarith
    exact inv_le_one_of_one_le₀ h1
  have hterm_le : ∀ t ∈ spqvValidBadTuples M R,
      Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
        ymExpect4D G_sc s 1 (cube4 M) (fun U ↦
          ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q))) ≤ u ^ R := by
    intro t ht
    have hcard_ge : R / 24 + 1 ≤ (spqvBadPlaqs M R t).card := (Finset.mem_filter.mp ht).2
    have hcls_t : ∀ q ∈ spqvBadPlaqs M R t, plaqTransverseClass q = t.2.1 := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hi).2.2
    have hmom := hmulti t.2.1 (spqvBadPlaqs M R t) hcls_t
    have hexp_pow : Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) =
        Real.exp (-Λ) ^ (spqvBadPlaqs M R t).card := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul_le : Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
        ymExpect4D G_sc s 1 (cube4 M) (fun U ↦
          ∏ q ∈ spqvBadPlaqs M R t, Real.exp (D - s (plaquetteHolonomy4D U q))) ≤
        q_rate ^ (spqvBadPlaqs M R t).card := by
      calc _ ≤ Real.exp (-(Λ * ((spqvBadPlaqs M R t).card : ℝ))) *
              B_mom ^ (spqvBadPlaqs M R t).card :=
            mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
        _ = q_rate ^ (spqvBadPlaqs M R t).card := by
            dsimp only [q_rate]; rw [hexp_pow, ← mul_pow, mul_comm]
    have hq_le1 : q_rate ≤ 1 := hthresh.trans (pow_le_one₀ hu_pos.le hu_le1)
    calc _ ≤ q_rate ^ (spqvBadPlaqs M R t).card := hmul_le
      _ ≤ q_rate ^ (R / 24 + 1) := pow_le_pow_of_le_one hq_nn hq_le1 hcard_ge
      _ ≤ (u ^ 24) ^ (R / 24 + 1) := pow_le_pow_left₀ hq_nn hthresh _
      _ = u ^ (24 * (R / 24 + 1)) := by rw [← pow_mul]
      _ ≤ u ^ R := pow_le_pow_of_le_one hu_pos.le hu_le1 (by omega)
  have hsum_bound : ymExpect4D G_sc s 1 (cube4 M) major ≤
      ((spqvValidBadTuples M R).card : ℝ) * u ^ R := by
    rw [hmaj_sum]
    calc _ ≤ ∑ _t ∈ spqvValidBadTuples M R, u ^ R := Finset.sum_le_sum hterm_le
      _ = ((spqvValidBadTuples M R).card : ℝ) * u ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((spqvValidBadTuples M R).card : ℝ) ≤
      48 * ((2 * (R : ℝ) + 1) ^ 4) * (162 : ℝ) ^ R := by
    have hnat : (spqvValidBadTuples M R).card ≤ (2 * R + 1) ^ 4 * 81 ^ R * 24 * 2 ^ (R + 1) :=
      (Finset.card_le_univ _).trans_eq (card_spqvBadTuple R)
    have hcast : ((spqvValidBadTuples M R).card : ℝ) ≤
        (((2 * R + 1) ^ 4 * 81 ^ R * 24 * 2 ^ (R + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    refine hcast.trans_eq ?_
    push_cast; rw [pow_succ]
    have h162 : (81 : ℝ) ^ R * (2 : ℝ) ^ R = (162 : ℝ) ^ R := by rw [← mul_pow]; norm_num
    calc ((2 * (R : ℝ) + 1) ^ 4 * 81 ^ R * 24 * (2 ^ R * 2))
        = 48 * (2 * (R : ℝ) + 1) ^ 4 * (81 ^ R * 2 ^ R) := by ring
      _ = 48 * (2 * (R : ℝ) + 1) ^ 4 * 162 ^ R := by rw [h162]
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR1
  have hpoly_le : (2 * (R : ℝ) + 1) ^ 4 ≤ 81 * (R : ℝ) ^ 4 := by
    have h1 : 2 * (R : ℝ) + 1 ≤ 3 * (R : ℝ) := by linarith
    exact (pow_le_pow_left₀ (by linarith) h1 4).trans_eq (by ring)
  have hgeo_eq : (162 : ℝ) ^ R * u ^ R =
      Real.exp (-(Real.log (100 / 81) * (R : ℝ))) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    dsimp only [u]
    rw [mul_inv, mul_pow, ← mul_assoc, ← mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
    have hratio : (162 : ℝ) * (200 : ℝ)⁻¹ = (81 / 100 : ℝ) := by norm_num
    rw [hratio]
    have h81_eq : (81 / 100 : ℝ) = Real.exp (-Real.log (100 / 81)) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 100 / 81)]; norm_num
    rw [h81_eq, ← Real.exp_nat_mul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hlog_pos : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
  have hR4_exp : (R : ℝ) ^ 4 * Real.exp (-(Real.log (100 / 81) * (R : ℝ))) ≤
      (4 / Real.log (100 / 81)) ^ 4 := by
    simpa only [neg_mul, Nat.cast_ofNat] using pow_mul_exp_neg_le hlog_pos (Nat.cast_nonneg R) 4
  calc ymExpect4D G_sc s 1 (cube4 M)
          ((spanningCutSetGoodEvent4D F_sc ε₀ M R)ᶜ.indicator fun _ ↦ (1 : ℝ))
      ≤ ymExpect4D G_sc s 1 (cube4 M) major := hexp_le
    _ ≤ ((spqvValidBadTuples M R).card : ℝ) * u ^ R := hsum_bound
    _ ≤ (48 * ((2 * (R : ℝ) + 1) ^ 4) * (162 : ℝ) ^ R) * u ^ R :=
        mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hu_pos.le R)
    _ = 48 * (2 * (R : ℝ) + 1) ^ 4 * ((162 : ℝ) ^ R * u ^ R) := by ring
    _ ≤ 48 * (81 * (R : ℝ) ^ 4) * ((162 : ℝ) ^ R * u ^ R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_le (by norm_num))
          (mul_nonneg (pow_nonneg (by norm_num) R) (pow_nonneg hu_pos.le R))
    _ = 48 * 81 * ((R : ℝ) ^ 4 * Real.exp (-(Real.log (100 / 81) * (R : ℝ)))) *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by rw [hgeo_eq]; ring
    _ ≤ 48 * 81 * (4 / Real.log (100 / 81)) ^ 4 * Real.exp (-(kappaBanachUV * (R : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR4_exp (by norm_num))
          (Real.exp_pos _).le

private lemma twoSheet_plaq_diff_spqv
    {G_sc H : Type} [Group G_sc] [TopologicalSpace G_sc]
    [IsTopologicalGroup G_sc] [CompactSpace G_sc] [Group H]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [Fintype π.ker]
    {w : G_sc} (hw : (d_sc : ℝ) - F_sc.wilsonPlaq w ≤ centralKernelPlaqGap F_sc π / 4)
    {z : π.ker} (hz_ne1 : z ≠ 1) :
    F_sc.wilsonPlaq (z.1 * w) - F_sc.wilsonPlaq w ≤ -(centralKernelPlaqGap F_sc π / 2) := by
  classical
  set δ_Z := centralKernelPlaqGap F_sc π
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  let u := z.1 * w
  by_contra hnot_le
  have hgt : 0 < (F_sc.wilsonPlaq u - F_sc.wilsonPlaq w) + δ_Z / 2 := by
    linarith [not_le.mp hnot_le]
  set Δ : ℝ := F_sc.wilsonPlaq u - F_sc.wilsonPlaq w
  set C_k : ℝ := ((Fintype.card π.ker - 1 : ℕ) : ℝ)
  have hCk_nn : 0 ≤ C_k := Nat.cast_nonneg _
  have h2C_pos : 0 < 2 * C_k + 1 := by positivity
  set L_c : ℝ := Real.log (2 * C_k + 1)
  set α₀ : ℝ := max 0 (max (L_c / (δ_Z / 2)) ((L_c + 1) / (Δ + δ_Z / 2)))
  have hα₀_nn : 0 ≤ α₀ := le_max_left _ _
  have hα₀_1 : L_c / (δ_Z / 2) ≤ α₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hα₀_2 : (L_c + 1) / (Δ + δ_Z / 2) ≤
      α₀ := (le_max_right _ _).trans (le_max_right _ _)
  have h1_ne_zinv : (1 : π.ker) ≠ z⁻¹ := fun h1 ↦ hz_ne1 (inv_eq_one.mp h1.symm)
  let E₀ : ℝ := Real.exp (α₀ * F_sc.wilsonPlaq w)
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hpair_le : E₀ * (1 + Real.exp (α₀ * Δ)) ≤
      ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) := by
    let s2 : Finset π.ker := {1, z⁻¹}
    have hs2_le : ∑ z' ∈ s2, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) ≤
        ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hs2_eq : ∑ z' ∈ s2, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) =
        E₀ + Real.exp (α₀ * F_sc.wilsonPlaq u) := by
      dsimp only [s2, E₀, u]
      rw [Finset.sum_pair h1_ne_zinv, Subgroup.coe_one, inv_one, one_mul,
        Subgroup.coe_inv, inv_inv]
    have hmul_eq : E₀ * (1 + Real.exp (α₀ * Δ)) = E₀ + Real.exp (α₀ *
        F_sc.wilsonPlaq u) := by
      dsimp only [E₀, Δ]; rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    linarith
  have hden0_pos : 0 < ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) :=
    lt_of_lt_of_le (mul_pos hE₀_pos (by positivity)) hpair_le
  have hsw0_pos : 0 < sheetWeight F_sc π α₀ w := div_pos hE₀_pos hden0_pos
  have hsw0_le : sheetWeight F_sc π α₀ w ≤ (1 + Real.exp (α₀ * Δ))⁻¹ := by
    have h1 : sheetWeight F_sc π α₀ w ≤ E₀ / (E₀ * (1 + Real.exp (α₀ * Δ))) :=
      div_le_div_of_nonneg_left hE₀_pos.le (mul_pos hE₀_pos (by positivity)) hpair_le
    exact h1.trans_eq (by field_simp [hE₀_pos.ne'])
  have hlog_lo := (hlog_bd.2.1 hα₀_nn w hw).1
  have hlog_hi : Real.log (sheetWeight F_sc π α₀ w) ≤ -Real.log (1 + Real.exp (α₀ * Δ)) :=
    (Real.log_le_log hsw0_pos hsw0_le).trans_eq (Real.log_inv _)
  set t₀ : ℝ := C_k * Real.exp (-(α₀ * (δ_Z / 2)))
  have hexp_t₀ : 1 + Real.exp (α₀ * Δ) ≤ Real.exp t₀ := by
    have h := Real.exp_le_exp.mpr (by linarith : Real.log (1 + Real.exp (α₀ * Δ)) ≤ t₀)
    rwa [Real.exp_log (by positivity)] at h
  have hLc_le : L_c ≤ α₀ * (δ_Z / 2) := (div_le_iff₀ (half_pos hδZ_pos)).mp hα₀_1
  have h2C_le : 2 * C_k + 1 ≤ Real.exp (α₀ * (δ_Z / 2)) :=
    (Real.exp_log h2C_pos).symm.le.trans (Real.exp_le_exp.mpr hLc_le)
  have ht₀_half : t₀ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right h2C_le (Real.exp_pos (-(α₀ * (δ_Z / 2)))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hnonneg_e : 0 ≤ Real.exp (-(α₀ * (δ_Z / 2))) := (Real.exp_pos _).le
    dsimp only [t₀]; linarith
  have hexp_2t : Real.exp t₀ ≤ 1 + 2 * t₀ := by
    have h1mt : 1 - t₀ ≤ Real.exp (-t₀) := by linarith [Real.add_one_le_exp (-t₀)]
    have hm1 := mul_le_mul_of_nonneg_right h1mt (Real.exp_pos t₀).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm1
    have ht₀_nn : 0 ≤ t₀ := mul_nonneg hCk_nn (Real.exp_pos _).le
    nlinarith
  have hΔ_2t : Real.exp (α₀ * Δ) ≤ 2 * C_k * Real.exp (-(α₀ * (δ_Z / 2))) := by
    dsimp only [t₀] at hexp_t₀ hexp_2t; linarith
  have hsum_2C : Real.exp (α₀ * (Δ + δ_Z / 2)) ≤ 2 * C_k := by
    have hm2 := mul_le_mul_of_nonneg_right hΔ_2t (Real.exp_pos (α₀ * (δ_Z / 2))).le
    have lhs_eq : Real.exp (α₀ * Δ) * Real.exp (α₀ * (δ_Z / 2)) =
        Real.exp (α₀ * (Δ + δ_Z / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have rhs_eq : 2 * C_k * Real.exp (-(α₀ * (δ_Z / 2))) *
        Real.exp (α₀ * (δ_Z / 2)) = 2 * C_k := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hLc1_le : L_c + 1 ≤ α₀ * (Δ + δ_Z / 2) := (div_le_iff₀ hgt).mp hα₀_2
  have hgt_2C : 2 * C_k + 1 < Real.exp (α₀ * (Δ + δ_Z / 2)) := by
    calc 2 * C_k + 1 = Real.exp L_c := (Real.exp_log h2C_pos).symm
      _ < Real.exp (L_c + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ ≤ Real.exp (α₀ * (Δ + δ_Z / 2)) := Real.exp_le_exp.mpr hLc1_le
  linarith

private lemma stretchedExp_beats_dyadicPow_and_poly_spqv
    {c : ℝ} (hc : 0 < c) (P R_pow : ℕ) :
    Tendsto (fun m : ℕ ↦
      ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m *
        Real.exp (-(c * ((2 ^ (m / 2) : ℕ) : ℝ)))) atTop (𝓝 0) := by
  -- Use `u_m = c * 2 ^ (m / 2) → +∞` and `(2 ^ R_pow) ^ m ≤ 2 ^ R_pow * X ^ (2 * R_pow)`
  have hhalf_ge : ∀ m : ℕ, (2 : ℝ) ^ m ≤ 2 * ((2 ^ (m / 2) : ℕ) : ℝ) ^ 2 := fun m ↦ by
    push_cast
    rw [← pow_mul]
    have hm_le : m ≤ 2 * (m / 2) + 1 := by omega
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * (m / 2) + 1) :=
          pow_le_pow_right₀ (by norm_num) hm_le
      _ = 2 * (2 : ℝ) ^ ((m / 2) * 2) := by rw [pow_succ, mul_comm 2 (m / 2), mul_comm]
  have hm_le_pow : ∀ m : ℕ, (m : ℝ) + 1 ≤ 3 * ((2 ^ (m / 2) : ℕ) : ℝ) ^ 2 := fun m ↦
      by
    have h1 : m + 1 ≤ 2 ^ m + 1 := Nat.add_le_add_right m.lt_two_pow_self.le 1
    have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m + 1 := by exact_mod_cast h1
    have hge1 : (1 : ℝ) ≤ ((2 ^ (m / 2) : ℕ) : ℝ) ^ 2 := by
      have hp : 1 ≤ 2 ^ (m / 2) := Nat.one_le_two_pow
      have hpr : (1 : ℝ) ≤ ((2 ^ (m / 2) : ℕ) : ℝ) := Nat.one_le_cast.mpr hp
      nlinarith
    linarith [hhalf_ge m]
  set K_pow : ℕ := 2 * P + 2 * R_pow
  have hu_top : Tendsto (fun m : ℕ ↦ c * ((2 ^ (m / 2) : ℕ) : ℝ)) atTop atTop := by
    have hdiv_top : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
    have h2_top : Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact Tendsto.const_mul_atTop hc (h2_top.comp hdiv_top)
  have hexp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K_pow).comp hu_top
  set C_maj : ℝ := (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * (c⁻¹) ^ K_pow
  have hmaj0 : Tendsto (fun m : ℕ ↦
      C_maj * ((c * ((2 ^ (m / 2) : ℕ) : ℝ)) ^ K_pow *
        Real.exp (-(c * ((2 ^ (m / 2) : ℕ) : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hexp0.const_mul C_maj
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hmaj0
  set X : ℝ := ((2 ^ (m / 2) : ℕ) : ℝ)
  have hX_pos : 0 < X := by
    dsimp only [X]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hP_le : ((m : ℝ) + 1) ^ P ≤ (3 : ℝ) ^ P * X ^ (2 * P) := by
    calc ((m : ℝ) + 1) ^ P ≤ (3 *
        X ^ 2) ^ P := pow_le_pow_left₀ (by positivity) (hm_le_pow m) P
      _ = (3 : ℝ) ^ P * X ^ (2 * P) := by rw [mul_pow, ← pow_mul]
  have hR_le : ((2 : ℝ) ^ R_pow) ^ m ≤ (2 : ℝ) ^ R_pow * X ^ (2 * R_pow) := by
    rw [← pow_mul, mul_comm R_pow m, pow_mul]
    calc ((2 : ℝ) ^ m) ^ R_pow ≤ (2 * X ^ 2) ^ R_pow :=
          pow_le_pow_left₀ (by positivity) (hhalf_ge m) R_pow
      _ = (2 : ℝ) ^ R_pow * X ^ (2 * R_pow) := by rw [mul_pow, ← pow_mul]
  have hprod_le : ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m ≤
      (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * X ^ K_pow := by
    calc ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m
        ≤ ((3 : ℝ) ^ P * X ^ (2 * P)) * ((2 : ℝ) ^ R_pow * X ^ (2 * R_pow)) :=
          mul_le_mul hP_le hR_le (by positivity) (by positivity)
      _ = (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * (X ^ (2 * P) * X ^ (2 * R_pow)) := by ring
      _ = (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * X ^ K_pow := by rw [← pow_add X (2 * P) (2 * R_pow)]
  have hcX : (c⁻¹) ^ K_pow * (c * X) ^ K_pow = X ^ K_pow := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  calc ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m * Real.exp (-(c * X))
      ≤ ((3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * X ^ K_pow) * Real.exp (-(c * X)) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ = C_maj * ((c * X) ^ K_pow * Real.exp (-(c * X))) := by
        dsimp only [C_maj]; rw [← hcX]; ring

end SpqvWalkPeierls

private lemma duhamelBridgePlaq_sheetTamed_peierls_part1_spqv
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker]
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (C_interp δ_0 : ℝ), 0 < C_interp ∧ 0 < δ_0 ∧
      ∀ {M n R_cut : ℕ} [NeZero M], M = 2 * n → 1 ≤ R_cut →
        ∀ {β_sc β_G α : ℝ}, 1 ≤ β_sc → 1 ≤ β_G → 0 ≤ α →
        C_interp * (β_sc + β_G) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
            Real.exp (-((1 / 2 : ℝ) *
              min (β_sc * ε₀) (min (β_G * δ_0) (α * (centralKernelPlaqGap F_sc π_G /
                  2))))) ≤
          ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (z : Site4D (cube4 M)),
          duhamelActionExpect (linkHaar4D G_sc (cube4 M))
              (wilsonAction4D F_sc.wilsonPlaq β_sc)
              (wilsonAction4D (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦
                  (1 : ℝ))
              t ≤
            (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
              Real.exp (-(kappaBanachUV * (R_cut : ℝ))) := by
  classical
  let π : G_sc →* carrierRange L := (carrierOnto L).comp π_G
  have hπ_cont : Continuous π := (carrierOntoCont L).comp hπG_cont
  have hπ_surj : Function.Surjective π := (carrierOntoSurj L).comp hπG_surj
  have honto_inj : Function.Injective (carrierOnto L) := fun a b hab ↦ by
    have hρ : L.carrier.rep.ρ a = L.carrier.rep.ρ b :=
      congrArg (fun x : carrierRange L ↦ (x.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) hab
    exact hfaith_G hρ
  have hker_eq : π.ker = π_G.ker := by
    ext u
    simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact ⟨fun hu ↦ honto_inj (hu.trans (map_one (carrierOnto L)).symm),
      fun hu ↦ by rw [hu, map_one]⟩
  have hπ_ker_fin : (π.ker : Set G_sc).Finite := by rw [hker_eq]; exact Set.toFinite _
  obtain ⟨C_lip, hClip_pos, hlip⟩ :=
    quotient_plaq_deficit_le_mul_cover_deficit F_sc L π hπ_cont hπ_surj hπ_ker_fin
  obtain ⟨C_ball, hCball_pos, hball⟩ := faithful_ball_mass_ge F_sc
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π_G
  set δ_Z := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  set k_dim : ℕ := Module.finrank ℝ F_sc.lieAlg
  set κ_rad : ℝ := min 1 (Real.sqrt (δ_Z / 64))
  have hκ_pos : 0 < κ_rad := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hκ_le1 : κ_rad ≤ 1 := min_le_left _ _
  have hκ_sq : 16 * κ_rad ^ 2 ≤ δ_Z / 4 := by
    have hle : κ_rad ≤ Real.sqrt (δ_Z / 64) := min_le_right _ _
    have hsq : κ_rad ^ 2 ≤ (Real.sqrt (δ_Z / 64)) ^ 2 := pow_le_pow_left₀ hκ_pos.le hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  let C_interp : ℝ :=
    (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 *
      Real.exp (24 * (16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ)))
  have hCint_pos : 0 < C_interp :=
    mul_pos (pow_pos (inv_pos.mpr (mul_pos hCball_pos (pow_pos hκ_pos _))) 16) (Real.exp_pos _)
  let V_sm : Set G_sc := {w : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq w < min ε₀ (δ_Z / 4)}
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hVsm_open : IsOpen V_sm :=
    isOpen_lt (continuous_const.sub hlaws.2.1) continuous_const
  have h1_Vsm : (1 : G_sc) ∈ V_sm := by
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < min ε₀ (δ_Z / 4)
    rw [hlaws.2.2.2.2.1, sub_self]; exact lt_min hε₀ (by positivity)
  have hopen_π : IsOpenMap π := isOpenMap_of_continuous_surjective_hom π hπ_cont hπ_surj
  obtain ⟨δ_0, hδ0_pos, hδ0_in⟩ :=
    exists_plaquette_deficit_threshold_for_open_nhds L
      (hopen_π V_sm hVsm_open) ⟨1, h1_Vsm, map_one π⟩
  refine ⟨C_interp, δ_0, hCint_pos, hδ0_pos, ?_⟩
  intro M n R_cut _ hM hR1 β_sc β_G α hβ_sc hβ_G hα hthresh t ht z
  have hβsc_pos : 0 < β_sc := lt_of_lt_of_le zero_lt_one hβ_sc
  have hβG_pos : 0 < β_G := lt_of_lt_of_le zero_lt_one hβ_G
  let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
  have hst_laws := sheetTamedCoverPlaq_laws F_sc π_G hπG_cent
    (L.carrier.continuous_wilsonPlaq.comp hπG_cont)
    (fun g h ↦ charPlaq_conj G L.carrier.rep h g)
    (fun g ↦ charPlaq_inv G L.carrier.rep g)
  have hs_tamed_cont : Continuous s_tamed := hst_laws.1 β_G α
  have hs_tamed_conj : ∀ g u : G_sc, s_tamed (g * u * g⁻¹) = s_tamed u :=
    fun g u ↦ hst_laws.2.1 β_G α u g
  have hs_tamed_inv : ∀ u : G_sc, s_tamed u⁻¹ = s_tamed u := hst_laws.2.2.1 β_G α
  have hsw_bds : ∀ u : G_sc, 0 < sheetWeight F_sc π_G α u ∧ sheetWeight F_sc π_G α u ≤
      1 :=
    fun u ↦ by
      unfold sheetWeight
      have h1 : 0 < Real.exp (α * F_sc.wilsonPlaq u) := Real.exp_pos _
      have hle : Real.exp (α * F_sc.wilsonPlaq u) ≤
          ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)) := by
        have heq : Real.exp (α * F_sc.wilsonPlaq u) =
            Real.exp (α * F_sc.wilsonPlaq ((1 : π_G.ker).1⁻¹ * u)) := by simp
        rw [heq]
        exact Finset.single_le_sum
          (f := fun z' : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (1 : π_G.ker))
      exact ⟨div_pos h1 (lt_of_lt_of_le h1 hle), (div_le_one (lt_of_lt_of_le h1 hle)).mpr hle⟩
  have hs_tamed_le_G : ∀ u : G_sc, s_tamed u ≤ L.carrier.wilsonPlaq (π_G u) := fun u ↦ by
    dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
    have hlog_le0 : Real.log (sheetWeight F_sc π_G α u) ≤ 0 :=
      Real.log_nonpos (hsw_bds u).1.le (hsw_bds u).2
    have hm := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hβG_pos).le hlog_le0
    linarith only [hm]
  have hs_tamed_le_dG : ∀ u : G_sc, s_tamed u ≤ (L.repDim : ℝ) := fun u ↦
    (hs_tamed_le_G u).trans (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G u)))
  let s_t : G_sc → ℝ := duhamelBridgePlaq F_sc.wilsonPlaq s_tamed β_sc β_G t
  let D_t : ℝ := duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t
  have hspqv2a := duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox F_sc
    hs_tamed_cont hs_tamed_conj hs_tamed_inv
  have hs_t_cont : Continuous s_t := (hspqv2a.1 β_sc β_G t).1
  have hduh_eq := (duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq
    hlaws.2.1 hs_tamed_cont β_sc β_G t (M := M)).2.2
    ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦ (1 : ℝ))
  have hshift_eq := ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1
    R_cut z).2.2 s_t 1
  rw [hduh_eq, hshift_eq]
  have hsum_pos : 0 < β_sc + β_G := add_pos hβsc_pos hβG_pos
  have hsum_ge1 : 1 ≤ β_sc + β_G := by linarith only [hβ_sc, hβ_G]
  have hsqrt_pos : 0 < Real.sqrt (β_sc + β_G) := Real.sqrt_pos.mpr hsum_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (β_sc + β_G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsum_ge1
  let r : ℝ := κ_rad / Real.sqrt (β_sc + β_G)
  have hr0 : 0 < r := div_pos hκ_pos hsqrt_pos
  have hr1 : r ≤ 1 := (div_le_one hsqrt_pos).mpr (hκ_le1.trans hsqrt_ge1)
  have hr2 : r ^ 2 = κ_rad ^ 2 / (β_sc + β_G) := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt hsum_pos.le]
  let W_ball : Set G_sc := {g : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq g < r ^ 2}
  have hW_open : IsOpen W_ball := isOpen_lt (continuous_const.sub hlaws.2.1) continuous_const
  have h1W : (1 : G_sc) ∈ W_ball := by
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < r ^ 2
    rw [hlaws.2.2.2.2.1, sub_self]; exact sq_pos_of_pos hr0
  let m_fl : ℝ := D_t - (16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ))
  have hm_floor : ∀ a ∈ W_ball, ∀ b ∈ W_ball, ∀ c ∈ W_ball, ∀ e ∈ W_ball,
      m_fl ≤ s_t (a * b * c⁻¹ * e⁻¹) := by
    intro a ha b hb c hc e he
    set u := a * b * c⁻¹ * e⁻¹
    have hsc_16 : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ 16 * r ^ 2 := by
      have ha' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep a < r ^ 2 := by rw [← hlaws.1]; exact ha
      have hb' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep b < r ^ 2 := by rw [← hlaws.1]; exact hb
      have hc' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep c < r ^ 2 := by rw [← hlaws.1]; exact hc
      have he' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep e < r ^ 2 := by rw [← hlaws.1]; exact he
      have hfl := Aperanton.CarrierSmallBallRate4D.carrier_plaquette_floor F_sc.rep ha' hb' hc' he'
      rw [← hlaws.1] at hfl
      linarith only [hfl]
    have hr2_le_κ : r ^ 2 ≤ κ_rad ^ 2 := by
        rw [hr2]; exact div_le_self (sq_nonneg κ_rad) hsum_ge1
    have hsc_δZ : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4 := by
      linarith only [hsc_16, hr2_le_κ, hκ_sq]
    have hG_eq_mat : L.carrier.wilsonPlaq (π_G u) = matrixPlaq L (π u) := by
      dsimp only [π, MonoidHom.comp_apply]
      rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq, wilsonPlaq_carrierOnto]
    have hG_def : (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) ≤ C_lip * (16 * r ^ 2) := by
      rw [hG_eq_mat]; exact (hlip u).trans (mul_le_mul_of_nonneg_left hsc_16 hClip_pos.le)
    have hlog_ge := (hlog_bd.2.1 hα u hsc_δZ).1
    have hexp_le1 : Real.exp (-(α * (δ_Z / 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα (half_pos hδZ_pos).le))
    have hsub_le : ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) ≤ (Fintype.card π_G.ker : ℝ) := by
      exact_mod_cast Nat.sub_le (Fintype.card π_G.ker) 1
    have hcard_le : ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2))) ≤
        (Fintype.card π_G.ker : ℝ) :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hexp_le1).trans hsub_le
    have hsw_drop : t * β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u) ≤
        (Fintype.card π_G.ker : ℝ) := by
      have h1 : β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u) =
          -Real.log (sheetWeight F_sc π_G α u) := by
        dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
        field_simp [hβG_pos.ne']; ring
      have h2 : -Real.log (sheetWeight F_sc π_G α u) ≤ (Fintype.card π_G.ker : ℝ) := by
        linarith only [hlog_ge, hcard_le]
      calc t * β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u)
          = t * (β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u)) := by ring
        _ = t * (-Real.log (sheetWeight F_sc π_G α u)) := by rw [h1]
        _ ≤ 1 * (Fintype.card π_G.ker : ℝ) :=
            mul_le_mul ht.2 h2 (neg_nonneg.mpr (Real.log_nonpos (hsw_bds u).1.le (hsw_bds u).2))
              zero_le_one
        _ = (Fintype.card π_G.ker : ℝ) := one_mul _
    have hκ_le1_sq : κ_rad ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hκ_pos.le hκ_le1 2
    have hr2_sum : (β_sc + β_G) * r ^ 2 ≤ 1 := by
      rw [hr2]; field_simp [hsum_pos.ne']; exact hκ_le1_sq
    have hlin1 : (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤ 16 * (β_sc * r ^ 2) := by
      have h1mt_le : (1 - t) * β_sc ≤ β_sc :=
        (mul_le_of_le_one_left hβsc_pos.le (by linarith only [ht.1]))
      have hsc_nn : 0 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u :=
        sub_nonneg.mpr (le_of_abs_le (hlaws.2.2.2.2.2.1 u))
      calc (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u)
          ≤ β_sc * (16 * r ^ 2) := mul_le_mul h1mt_le hsc_16 hsc_nn hβsc_pos.le
        _ = 16 * (β_sc * r ^ 2) := by ring
    have hlin2 : t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) ≤
        16 * C_lip * (β_G * r ^ 2) := by
      have ht_le : t * β_G ≤ β_G := mul_le_of_le_one_left hβG_pos.le ht.2
      have hG_nn : 0 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) :=
        sub_nonneg.mpr (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G u)))
      calc t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u))
          ≤ β_G * (C_lip * (16 * r ^ 2)) := mul_le_mul ht_le hG_def hG_nn hβG_pos.le
        _ = 16 * C_lip * (β_G * r ^ 2) := by ring
    have hD_sub : D_t - s_t u ≤ 16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ) := by
      have hsplit : D_t - s_t u =
          (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
            t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) +
            t * β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u) := by
        dsimp only [D_t, s_t]; unfold duhamelBridgeCeiling duhamelBridgePlaq; ring
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      have h1 : β_sc * r ^ 2 ≤ 1 := by
        have hbg_nn : 0 ≤ β_G * r ^ 2 := mul_nonneg hβG_pos.le hr2_nn
        have hadd : β_sc * r ^ 2 + β_G * r ^ 2 = (β_sc + β_G) * r ^ 2 := by ring
        linarith only [hr2_sum, hbg_nn, hadd]
      have h2 : β_G * r ^ 2 ≤ 1 := by
        have hbsc_nn : 0 ≤ β_sc * r ^ 2 := mul_nonneg hβsc_pos.le hr2_nn
        have hadd : β_sc * r ^ 2 + β_G * r ^ 2 = (β_sc + β_G) * r ^ 2 := by ring
        linarith only [hr2_sum, hbsc_nn, hadd]
      have h2c : 16 * C_lip * (β_G * r ^ 2) ≤ 16 * C_lip :=
        mul_le_of_le_one_right (mul_nonneg (by norm_num) hClip_pos.le) h2
      linarith only [hsplit, hlin1, hlin2, hsw_drop, h1, h2c]
    dsimp only [m_fl]
    linarith only [hD_sub]
  set B_mom : ℝ := C_interp * (β_sc + β_G) ^ (8 * k_dim)
  have hBmom_pos : 0 < B_mom := mul_pos hCint_pos (pow_pos hsum_pos _)
  have hmulti_s : ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D (cube4 M))),
      (∀ p ∈ J, plaqTransverseClass p = cls) →
      ymExpect4D G_sc s_t 1 (cube4 M)
        (fun U ↦ ∏ p ∈ J, Real.exp (D_t - s_t (plaquetteHolonomy4D U p))) ≤
            B_mom ^ J.card := by
    intro cls J hJ
    have hch := hspqv2a.2.2.2 hβsc_pos.le hβG_pos.le ht hs_tamed_le_dG
      (fun _ ↦ n) (fun _ ↦ hM) hW_open h1W hm_floor cls J hJ
    have hv_ball := hball r hr0 hr1
    have hv_pos : 0 < C_ball * r ^ k_dim := mul_pos hCball_pos (pow_pos hr0 k_dim)
    have hv_meas_pos : 0 < ((probHaar G_sc) W_ball).toReal := lt_of_lt_of_le hv_pos hv_ball
    have hinv16 : (((probHaar G_sc) W_ball).toReal)⁻¹ ^ 16 ≤ (C_ball * r ^ k_dim)⁻¹ ^ 16 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hv_meas_pos.le) (inv_anti₀ hv_pos hv_ball) 16
    have hr_pow : ((C_ball * r ^ k_dim)⁻¹) ^ 16 =
        (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 * (β_sc + β_G) ^ (8 * k_dim) := by
      have hr_eq : r ^ k_dim = κ_rad ^ k_dim / (Real.sqrt (β_sc + β_G)) ^ k_dim := by
        dsimp only [r]; rw [div_pow]
      have hsq_pow : ((Real.sqrt (β_sc + β_G)) ^ k_dim) ^ 16 = (β_sc + β_G) ^ (8 * k_dim) := by
        rw [← pow_mul]
        have hm16 : k_dim * 16 = 2 * (8 * k_dim) := by ring
        rw [hm16, pow_mul, Real.sq_sqrt hsum_pos.le]
      rw [hr_eq, mul_div_assoc', inv_div, div_pow, hsq_pow, div_eq_mul_inv, mul_comm, inv_pow]
    have hsub_m : D_t - m_fl = 16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ) := by
      dsimp only [m_fl]; ring
    have hbase_le : (((probHaar G_sc) W_ball).toReal)⁻¹ ^ 16 * Real.exp (24 * (D_t - m_fl)) ≤
        B_mom := by
      rw [hsub_m]
      calc (((probHaar G_sc) W_ball).toReal)⁻¹ ^ 16 *
            Real.exp (24 * (16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ)))
          ≤ (C_ball * r ^ k_dim)⁻¹ ^ 16 *
              Real.exp (24 * (16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv16 (Real.exp_pos _).le
        _ = B_mom := by rw [hr_pow]; dsimp only [B_mom, C_interp]; ring
    exact hch.trans (pow_le_pow_left₀ (by positivity) hbase_le J.card)
  set Λ : ℝ := (1 / 2 : ℝ) * min (β_sc * ε₀) (min (β_G * δ_0) (α * (δ_Z / 2)))
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hrough_drop : ∀ u : G_sc, ε₀ ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u → Λ ≤ D_t -
      s_t u := by
    intro u hu_rough
    have hsplit : D_t - s_t u =
        (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
          t * β_G * ((L.repDim : ℝ) - s_tamed u) := by
      dsimp only [D_t, s_t]; unfold duhamelBridgeCeiling duhamelBridgePlaq; ring
    have hterm1_nn : 0 ≤ (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hβsc_pos.le) (hε₀.le.trans hu_rough)
    have hterm2_nn : 0 ≤ t * β_G * ((L.repDim : ℝ) - s_tamed u) :=
      mul_nonneg (mul_nonneg ht.1 hβG_pos.le) (sub_nonneg.mpr (hs_tamed_le_dG u))
    by_cases ht_half : t ≤ 1 / 2
    · have h1 : (1 / 2 : ℝ) * (β_sc * ε₀) ≤
          (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) := by
        have h1mt : (1 / 2 : ℝ) * β_sc ≤ (1 - t) * β_sc :=
          mul_le_mul_of_nonneg_right (by linarith only [ht_half]) hβsc_pos.le
        calc (1 / 2 : ℝ) * (β_sc * ε₀) = ((1 / 2 : ℝ) * β_sc) * ε₀ := by ring
          _ ≤ ((1 - t) * β_sc) * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
              mul_le_mul h1mt hu_rough hε₀.le (mul_nonneg (sub_nonneg.mpr ht.2) hβsc_pos.le)
      have hΛ_le : Λ ≤ (1 / 2 : ℝ) * (β_sc * ε₀) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith only [hsplit, h1, hterm2_nn, hΛ_le]
    · have ht_gt : 1 / 2 < t := not_le.mp ht_half
      by_cases hq_ge : δ_0 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)
      · have hd_ge : δ_0 ≤ (L.repDim : ℝ) - s_tamed u := by
          have hs_le := hs_tamed_le_G u
          linarith only [hq_ge, hs_le]
        have h2 : (1 / 2 : ℝ) * (β_G * δ_0) ≤ t * β_G * ((L.repDim : ℝ) - s_tamed u) := by
          have ht_bG : (1 / 2 : ℝ) * β_G ≤ t * β_G :=
            mul_le_mul_of_nonneg_right ht_gt.le hβG_pos.le
          calc (1 / 2 : ℝ) * (β_G * δ_0) = ((1 / 2 : ℝ) * β_G) * δ_0 := by ring
            _ ≤ (t * β_G) * ((L.repDim : ℝ) - s_tamed u) :=
                mul_le_mul ht_bG hd_ge hδ0_pos.le (mul_nonneg ht.1 hβG_pos.le)
        have hΛ_le : Λ ≤ (1 / 2 : ℝ) * (β_G * δ_0) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
        linarith only [hsplit, hterm1_nn, h2, hΛ_le]
      · have hq_lt : (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) < δ_0 := not_le.mp hq_ge
        obtain ⟨w, hw_sm, hw_π⟩ := hδ0_in (π_G u) hq_lt
        have hz_ker : u * w⁻¹ ∈ π_G.ker := by
          rw [← hker_eq, MonoidHom.mem_ker, map_mul, map_inv]
          change π u * (π w)⁻¹ = 1
          have hπu : π u = carrierOnto L (π_G u) := rfl
          rw [hπu, ← hw_π, mul_inv_cancel]
        let z_k : π_G.ker := ⟨u * w⁻¹, hz_ker⟩
        have hu_eq : u = z_k.1 * w := by dsimp only [z_k]; group
        have hz_ne1 : z_k ≠ 1 := by
          intro hz1
          have huw : u = w := by rw [hu_eq, hz1, Subgroup.coe_one, one_mul]
          have hlt : (d_sc : ℝ) - F_sc.wilsonPlaq w < ε₀ :=
            lt_of_lt_of_le hw_sm (min_le_left _ _)
          rw [← huw] at hlt; linarith only [hu_rough, hlt]
        have hw_δZ : (d_sc : ℝ) - F_sc.wilsonPlaq w ≤ δ_Z / 4 :=
          (lt_of_lt_of_le hw_sm (min_le_right _ _)).le
        have hdiff : F_sc.wilsonPlaq u - F_sc.wilsonPlaq w ≤ -(δ_Z / 2) := by
          rw [hu_eq]; exact twoSheet_plaq_diff_spqv F_sc π_G hw_δZ hz_ne1
        have hsw_le : sheetWeight F_sc π_G α u ≤ Real.exp (-(α * (δ_Z / 2))) := by
          unfold sheetWeight
          have hden_ge : Real.exp (α * F_sc.wilsonPlaq w) ≤
              ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)) := by
            have hterm : Real.exp (α * F_sc.wilsonPlaq w) =
                Real.exp (α * F_sc.wilsonPlaq (z_k.1⁻¹ * u)) := by
              rw [hu_eq, inv_mul_cancel_left]
            rw [hterm]
            exact Finset.single_le_sum
              (f := fun z' : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)))
              (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ z_k)
          have hmul_α : α * (F_sc.wilsonPlaq u - F_sc.wilsonPlaq w) ≤ -(α * (δ_Z / 2)) := by
            simpa only [mul_neg] using mul_le_mul_of_nonneg_left hdiff hα
          calc Real.exp (α * F_sc.wilsonPlaq u) /
                ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u))
              ≤ Real.exp (α * F_sc.wilsonPlaq u) / Real.exp (α * F_sc.wilsonPlaq w) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
            _ = Real.exp (α * (F_sc.wilsonPlaq u - F_sc.wilsonPlaq w)) := by
                rw [← Real.exp_sub]; congr 1; ring
            _ ≤ Real.exp (-(α * (δ_Z / 2))) := Real.exp_le_exp.mpr hmul_α
        have hlog_le : Real.log (sheetWeight F_sc π_G α u) ≤ -(α * (δ_Z / 2)) :=
          (Real.log_le_log (hsw_bds u).1 hsw_le).trans_eq (Real.log_exp _)
        have hdrop_α : α * (δ_Z / 2) ≤ β_G * ((L.repDim : ℝ) - s_tamed u) := by
          have h1 : β_G * ((L.repDim : ℝ) - s_tamed u) =
              β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) -
                Real.log (sheetWeight F_sc π_G α u) := by
            dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
            field_simp [hβG_pos.ne']; ring
          have hG_nn : 0 ≤ β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) :=
            mul_nonneg hβG_pos.le
              (sub_nonneg.mpr (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G u))))
          linarith only [h1, hG_nn, hlog_le]
        have h2 : (1 / 2 : ℝ) * (α * (δ_Z / 2)) ≤ t * β_G * ((L.repDim : ℝ) -
            s_tamed u) := by
          calc (1 / 2 : ℝ) * (α * (δ_Z / 2))
              ≤ t * (β_G * ((L.repDim : ℝ) - s_tamed u)) :=
                mul_le_mul ht_gt.le hdrop_α (by positivity) ht.1
            _ = t * β_G * ((L.repDim : ℝ) - s_tamed u) := by ring
        have hΛ_le : Λ ≤ (1 / 2 : ℝ) * (α * (δ_Z / 2)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
        linarith only [hsplit, hterm1_nn, h2, hΛ_le]
  exact generalCeiling_spanningCutSet_peierls_le_spqv F_sc hs_t_cont hΛ_nn hBmom_pos
    hM hR1 hrough_drop hmulti_s hthresh

/-- **`SPQV2b` (`duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox` — zero open hypotheses):**
    1. **Uniform `t ∈ [0, 1]`, volume-free (`M`-independent) Peierls tail bound:** for any finite
       central cover `(G_sc, G, F_sc, L, π_G, π)` with `π_G.ker ≤ Subgroup.center G_sc` and
       `Function.Injective L.carrier.rep.ρ` (holding with `0` open hypotheses on all `10`
       central-quotient families!), for every `0 < ε₀`, there exist `0 < C_interp` and `0 < δ_0`
       such that whenever `1 ≤ β_sc`, `1 ≤ β_G`, `0 ≤ α` satisfy the weak-coupling
       threshold,
       **for every `t ∈ [0, 1]`, every even torus `cube4 M` (`M = 2 * n`), every `1 ≤ R_cut`,
       and
       every `z : Site4D (cube4 M)`**:
       `duhamelActionExpect ... ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut
       z)ᶜ.indicator 1)
         t ≤ (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * exp(-(kappaBanachUV * R_cut))`;
    2. **Unconditional (`0` open hypotheses) `(d + 1)⁻⁶` rescaled bad-event tail discharge along
       `(twoLoopBetaSchedule, superAlphaSchedule)`** at `spqvCutRadius m d = max (d / 2 + 2)
       (2 ^ (m / 2))` for **every** power `q_pow : ℕ` (`q_pow = 1` and `q_pow = k` for all `k ≥
       2`)!
-/
theorem duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker]
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (C_interp δ_0 : ℝ), 0 < C_interp ∧ 0 < δ_0 ∧
      (∀ {M n R_cut : ℕ} [NeZero M], M = 2 * n → 1 ≤ R_cut →
        ∀ {β_sc β_G α : ℝ}, 1 ≤ β_sc → 1 ≤ β_G → 0 ≤ α →
        C_interp * (β_sc + β_G) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
            Real.exp (-((1 / 2 : ℝ) *
              min (β_sc * ε₀) (min (β_G * δ_0) (α * (centralKernelPlaqGap F_sc π_G /
                  2))))) ≤
          ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (z : Site4D (cube4 M)),
          duhamelActionExpect (linkHaar4D G_sc (cube4 M))
              (wilsonAction4D F_sc.wilsonPlaq β_sc)
              (wilsonAction4D (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦
                  (1 : ℝ))
              t ≤
            (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
              Real.exp (-(kappaBanachUV * (R_cut : ℝ)))) ∧
      (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
        ∀ {M₁ : ℕ} [NeZero M₁] {β_cross : ℝ},
          2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ) (Δβ : ℝ) (q_pow : ℕ),
          ∃ ε_tail : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_tail m) ∧
              Tendsto ε_tail atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop,
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ∀ (d : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
                4 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ q_pow *
                  bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule (centralKernelPlaqGap F_sc π_G)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ) *
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          Δβ))
                    (wilsonAction4D
                      (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule (centralKernelPlaqGap F_sc π_G)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                      (spqvCutRadius m d) z)ᶜ.indicator fun _ ↦ (1 : ℝ)) t ≤
                  ε_tail m / ((d + 1 : ℕ) : ℝ) ^ 6) := by
  obtain ⟨C_interp, δ_0, hCint_pos, hδ0_pos, hpart1⟩ :=
    duhamelBridgePlaq_sheetTamed_peierls_part1_spqv F_sc L π_G hπG_cont hπG_surj hπG_cent
      hfaith_G hε₀
  set δ_Z := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π_G).1
  set k_dim : ℕ := Module.finrank ℝ F_sc.lieAlg
  refine ⟨C_interp, δ_0, hCint_pos, hδ0_pos, hpart1, ?_⟩
  intro ℓ_conf hℓ M₁ iM₁ β_cross hβc δβ hδ_lo hδ_zero K Δβ q_pow
  let a_lat := twoLoopSpacing ℓ_conf M₁
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ
  let α_seq := superAlphaSchedule δ_Z a_lat
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hrK_pos : 0 < killingCouplingRatio F_sc L := div_pos F_sc.hc_R_pos hkL_pos
  have hβG_top : Tendsto β_G atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
  have hβsc_top : Tendsto β_sc atTop atTop :=
    (Tendsto.const_mul_atTop hrK_pos hβG_top).atTop_add tendsto_const_nhds
  set c₁ : ℝ := oneLoopBetaSlope4D G L
  have hc1_pos : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβc_pos : 0 < β_cross := by linarith only [hc1_pos, hβc]
  have hδ_le1 : ∀ᶠ m : ℕ in atTop, δβ m ≤ 1 := hδ_zero.eventually (Iic_mem_nhds one_pos)
  let C_linG : ℝ := 2 * β_cross + 2 * (c₁ * Real.log 2) + 1
  have hClinG_pos : 0 < C_linG := by dsimp only [C_linG]; positivity
  have hβG_lin : ∀ᶠ m : ℕ in atTop, β_G m ≤ C_linG * ((m : ℝ) + 1) := by
    filter_upwards [hδ_le1] with m hδm
    dsimp only [β_G, C_linG]; unfold twoLoopBetaSchedule; dsimp only
    change β_cross + (m : ℝ) * (c₁ * Real.log 2) +
        c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m ≤
      (2 * β_cross + 2 * (c₁ * Real.log 2) + 1) * ((m : ℝ) + 1)
    have harg_pos : 0 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by positivity
    have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
        β_cross / c₁ + (m : ℝ) * Real.log 2 := by
      have hl := Real.log_le_sub_one_of_pos harg_pos
      linarith only [hl]
    have hstep := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ c₁ * (51 / 121 : ℝ))
    have hrhs : c₁ * (51 / 121 : ℝ) * (β_cross / c₁ + (m : ℝ) * Real.log 2) =
        (51 / 121 : ℝ) * β_cross + (51 / 121 : ℝ) * ((m : ℝ) * (c₁ * Real.log 2)) := by
      field_simp [hc1_pos.ne']
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 0 ≤ (2 * β_cross + 1) * (m : ℝ) := by positivity
    have h2 : 0 ≤ 2 * (c₁ * Real.log 2) := by positivity
    have h3 : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    linarith only [hδm, hstep, hrhs, hβc_pos, h1, h2, h3]
  have hthresh_ev : ∀ᶠ m : ℕ in atTop,
      1 ≤ β_sc m ∧ 1 ≤ β_G m ∧ 0 ≤ α_seq m ∧
      C_interp * (β_sc m + β_G m) ^ (8 * k_dim) *
          Real.exp (-((1 / 2 : ℝ) *
            min (β_sc m * ε₀) (min (β_G m * δ_0) (α_seq m * (δ_Z / 2))))) ≤
        ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 := by
    have hβG_lb : ∀ m : ℕ, c₁ * Real.log 2 * (m : ℝ) ≤ β_G m := fun m ↦ by
      dsimp only [β_G]; unfold twoLoopBetaSchedule; dsimp only
      change c₁ * Real.log 2 * (m : ℝ) ≤
        β_cross + (m : ℝ) * (c₁ * Real.log 2) +
          c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m
      have hβc_ge : c₁ ≤ β_cross := by linarith only [hc1_pos, hβc]
      have hdiv_ge1 : 1 ≤ β_cross / c₁ := (one_le_div hc1_pos).mpr hβc_ge
      have hlg2 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlg2_pos.le
      have hlog_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
        Real.log_nonneg (by linarith only [hdiv_ge1, hlg2])
      have h2l_nn : 0 ≤ c₁ * (51 / 121 : ℝ) *
          Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) := by positivity
      have hd_lo : -c₁ ≤ δβ m := hδ_lo m
      linarith only [hβc, hc1_pos, h2l_nn, hd_lo]
    have hα_ge_m : ∀ m : ℕ, (m : ℝ) ≤ α_seq m := fun m ↦ by
      dsimp only [α_seq]; unfold superAlphaSchedule
      have hnn : 0 ≤ (2 / δ_Z) * ((Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2 + (m : ℝ)) := by
        positivity
      linarith only [hnn]
    set γ_min : ℝ := (1 / 4 : ℝ) *
      min (killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀)
        (min (c₁ * Real.log 2 * δ_0) (δ_Z / 2))
    have hγ_pos : 0 < γ_min := by
      dsimp only [γ_min]
      exact mul_pos (by norm_num)
        (lt_min (by positivity) (lt_min (by positivity) (half_pos hδZ_pos)))
    have hrate0 : Tendsto (fun m : ℕ ↦
        C_interp * (β_sc m + β_G m) ^ (8 * k_dim) *
          Real.exp (-((1 / 2 : ℝ) *
            min (β_sc m * ε₀) (min (β_G m * δ_0) (α_seq m * (δ_Z /
                2)))))) atTop (𝓝 0) := by
      let C_sum : ℝ := (killingCouplingRatio F_sc L + 1) * C_linG + |Δβ| + 1
      have hCsum_pos : 0 < C_sum := by dsimp only [C_sum]; positivity
      have hm_top : Tendsto (fun m : ℕ ↦ γ_min * ((m : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop hγ_pos
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (8 * k_dim)).comp hm_top
      let K_c : ℝ := C_interp * (C_sum / γ_min) ^ (8 * k_dim) * Real.exp (2 * γ_min)
      have hmaj0 : Tendsto (fun m : ℕ ↦
          K_c * ((γ_min * ((m : ℝ) + 1)) ^ (8 * k_dim) *
            Real.exp (-(γ_min * ((m : ℝ) + 1))))) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using hp0.const_mul K_c
      have hm_big : ∀ᶠ m : ℕ in atTop,
          2 * (|Δβ| * ε₀ + 4 * γ_min) ≤
            killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀ * (m : ℝ) := by
        have hslope_pos : 0 < killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀ := by
            positivity
        exact (Tendsto.const_mul_atTop hslope_pos tendsto_natCast_atTop_atTop).eventually_ge_atTop _
      refine squeeze_zero' ?_ ?_ hmaj0
      · filter_upwards [hβsc_top.eventually_ge_atTop 1, hβG_top.eventually_ge_atTop 1]
          with m h1 h2
        exact mul_nonneg (mul_nonneg hCint_pos.le
          (pow_nonneg (by linarith only [h1, h2]) _)) (Real.exp_pos _).le
      · filter_upwards [hβsc_top.eventually_ge_atTop 1, hβG_top.eventually_ge_atTop 1,
          hβG_lin, hm_big, eventually_ge_atTop 1] with m hsc1 hG1 hGlin hmb hm1
        have hsum_le : β_sc m + β_G m ≤ C_sum * ((m : ℝ) + 1) := by
          dsimp only [β_sc, C_sum]
          have hm_lin := mul_le_mul_of_nonneg_left hGlin hrK_pos.le
          have hlin_id : killingCouplingRatio F_sc L * (C_linG * ((m : ℝ) + 1)) +
              C_linG * ((m : ℝ) + 1) =
              ((killingCouplingRatio F_sc L + 1) * C_linG) * ((m : ℝ) + 1) := by ring
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hΔ_le : Δβ ≤ (|Δβ| + 1) * ((m : ℝ) + 1) := by
            have hd1 : Δβ ≤ |Δβ| := le_abs_self Δβ
            have hd2 : 0 ≤ |Δβ| * (m : ℝ) := mul_nonneg (abs_nonneg Δβ) hm_nn
            linarith only [hd1, hd2, hm_nn]
          have hrhs_id : (((killingCouplingRatio F_sc L + 1) * C_linG) + |Δβ| + 1) *
              ((m : ℝ) + 1) =
              ((killingCouplingRatio F_sc L + 1) * C_linG) * ((m : ℝ) + 1) +
                (|Δβ| + 1) * ((m : ℝ) + 1) := by ring
          linarith only [hGlin, hm_lin, hlin_id, hΔ_le, hrhs_id]
        have hpow_le : (β_sc m + β_G m) ^ (8 * k_dim) ≤
            (C_sum / γ_min) ^ (8 * k_dim) * (γ_min * ((m : ℝ) + 1)) ^ (8 * k_dim) := by
          rw [← mul_pow]
          have heq : (C_sum / γ_min) * (γ_min * ((m : ℝ) + 1)) = C_sum * ((m : ℝ) + 1) := by
            field_simp [hγ_pos.ne']
          rw [heq]
          exact pow_le_pow_left₀ (by linarith only [hsc1, hG1]) hsum_le (8 * k_dim)
        have hΛ_ge : γ_min * ((m : ℝ) + 1) - 2 * γ_min ≤
            (1 / 2 : ℝ) * min (β_sc m * ε₀) (min (β_G m * δ_0) (α_seq m * (δ_Z /
                2))) := by
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
          have hm_sub_nn : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hm_ge1
          have h1_lb : 2 * (γ_min * ((m : ℝ) - 1)) ≤ β_sc m * ε₀ := by
            have hlbG : (killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀) * (m : ℝ) ≤
                killingCouplingRatio F_sc L * β_G m * ε₀ := by
              have h := mul_le_mul_of_nonneg_left (hβG_lb m) (mul_pos hrK_pos hε₀).le
              linarith only [h]
            have hγ1 : (4 * γ_min) * (m : ℝ) ≤
                (killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀) * (m : ℝ) := by
              have hle : 4 * γ_min ≤ killingCouplingRatio F_sc L * (c₁ * Real.log 2) *
                  ε₀ := by
                dsimp only [γ_min]
                have hm_l := min_le_left
                  (killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀)
                  (min (c₁ * Real.log 2 * δ_0) (δ_Z / 2))
                linarith only [hm_l]
              exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg m)
            have hΔ_lo : -(|Δβ| * ε₀) ≤ Δβ * ε₀ := by
              simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le Δβ) hε₀.le
            have hexp_sc : β_sc m * ε₀ = killingCouplingRatio F_sc L * β_G m * ε₀ + Δβ *
                ε₀ := by
              dsimp only [β_sc]; ring
            linarith only [hlbG, hγ1, hmb, hΔ_lo, hexp_sc, hγ_pos]
          have h2_lb : 2 * (γ_min * ((m : ℝ) - 1)) ≤ β_G m * δ_0 := by
            have hlbG : (c₁ * Real.log 2 * δ_0) * (m : ℝ) ≤ β_G m * δ_0 := by
              have h := mul_le_mul_of_nonneg_right (hβG_lb m) hδ0_pos.le
              linarith only [h]
            have hγ2 : (4 * γ_min) * ((m : ℝ) - 1) ≤ (c₁ * Real.log 2 * δ_0) * ((m : ℝ) -
                1) := by
              have hle : 4 * γ_min ≤ c₁ * Real.log 2 * δ_0 := by
                dsimp only [γ_min]
                have hm_r := (min_le_right
                  (killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀) _).trans
                  (min_le_left (c₁ * Real.log 2 * δ_0) (δ_Z / 2))
                linarith only [hm_r]
              exact mul_le_mul_of_nonneg_right hle hm_sub_nn
            have hpos_c : 0 ≤ c₁ * Real.log 2 * δ_0 := by positivity
            have hpos_g : 0 ≤ γ_min * ((m : ℝ) - 1) := mul_nonneg hγ_pos.le hm_sub_nn
            linarith only [hlbG, hγ2, hpos_c, hpos_g]
          have h3_lb : 2 * (γ_min * ((m : ℝ) - 1)) ≤ α_seq m * (δ_Z / 2) := by
            have hlbα : (m : ℝ) * (δ_Z / 2) ≤ α_seq m * (δ_Z / 2) :=
              mul_le_mul_of_nonneg_right (hα_ge_m m) (half_pos hδZ_pos).le
            have hγ3 : (4 * γ_min) * ((m : ℝ) - 1) ≤ (δ_Z / 2) * ((m : ℝ) - 1) := by
              have hle : 4 * γ_min ≤ δ_Z / 2 := by
                dsimp only [γ_min]
                have hm_r := (min_le_right
                  (killingCouplingRatio F_sc L * (c₁ * Real.log 2) * ε₀) _).trans
                  (min_le_right (c₁ * Real.log 2 * δ_0) (δ_Z / 2))
                linarith only [hm_r]
              exact mul_le_mul_of_nonneg_right hle hm_sub_nn
            have hpos_g : 0 ≤ γ_min * ((m : ℝ) - 1) := mul_nonneg hγ_pos.le hm_sub_nn
            linarith only [hlbα, hγ3, hδZ_pos, hpos_g]
          have hmin_ge : 2 * (γ_min * ((m : ℝ) - 1)) ≤
              min (β_sc m * ε₀) (min (β_G m * δ_0) (α_seq m * (δ_Z / 2))) :=
            le_min h1_lb (le_min h2_lb h3_lb)
          linarith only [hmin_ge]
        have hexp_le : Real.exp (-((1 / 2 : ℝ) *
              min (β_sc m * ε₀) (min (β_G m * δ_0) (α_seq m * (δ_Z / 2))))) ≤
            Real.exp (2 * γ_min) * Real.exp (-(γ_min * ((m : ℝ) + 1))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hΛ_ge])
        calc C_interp * (β_sc m + β_G m) ^ (8 * k_dim) *
              Real.exp (-((1 / 2 : ℝ) *
                min (β_sc m * ε₀) (min (β_G m * δ_0) (α_seq m * (δ_Z / 2)))))
            ≤ C_interp * ((C_sum / γ_min) ^ (8 * k_dim) * (γ_min * ((m : ℝ) + 1)) ^ (8 *
                k_dim)) *
                (Real.exp (2 * γ_min) * Real.exp (-(γ_min * ((m : ℝ) + 1)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hCint_pos.le) hexp_le
                (Real.exp_pos _).le
                (mul_nonneg hCint_pos.le (mul_nonneg (pow_nonneg (div_pos hCsum_pos hγ_pos).le _)
                  (pow_nonneg (by positivity) _)))
          _ = K_c * ((γ_min * ((m : ℝ) + 1)) ^ (8 * k_dim) *
                Real.exp (-(γ_min * ((m : ℝ) + 1)))) := by dsimp only [K_c]; ring
    have hu24_pos : 0 < ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 :=
      pow_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))) 24
    filter_upwards [hβsc_top.eventually_ge_atTop 1, hβG_top.eventually_ge_atTop 1,
      hrate0.eventually (Iic_mem_nhds hu24_pos)] with m h1 h2 h3
    exact ⟨h1, h2, (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat ha_pos).1 m,
        h3⟩
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith only [hs3])
    linarith only [hlog]
  set C_peierls : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hCp_pos : 0 < C_peierls := by
    dsimp only [C_peierls]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 100 / 81)
    positivity
  set C_d6 : ℝ := (24 / kappaBanachUV) ^ 6 * Real.exp (kappaBanachUV / 2)
  have hCd6_pos : 0 < C_d6 :=
    mul_pos (pow_pos (div_pos (by norm_num) hκ_pos) 6) (Real.exp_pos _)
  let ε_tail : ℕ → ℝ := fun m ↦
    4 * |canonicalCubeScale (killingRatio L) a_lat m| ^ q_pow *
      bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
        (β_G m) (α_seq m) (β_sc m) *
      C_peierls * C_d6 * Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ)))
  have hb_nn_all : ∀ m : ℕ, 0 ≤ bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
      (β_G m) (α_seq m) (β_sc m) := fun m ↦ by
    unfold bridgeIIPlaqSupBound; positivity
  have hε_nn : ∀ m : ℕ, 0 ≤ ε_tail m := fun m ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg _) _)) (hb_nn_all m))
      hCp_pos.le) hCd6_pos.le) (Real.exp_pos _).le
  have hε_zero : Tendsto ε_tail atTop (𝓝 0) := by
    have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
    let C_Z1 : ℝ := (killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4 + 1
    have hCZ_pos : 0 < C_Z1 := by dsimp only [C_Z1]; positivity
    have ha_eq_all : ∀ m : ℕ, a_lat m = (ℓ_conf / (M₁ : ℝ)) *
        ((2 : ℝ) ^ m)⁻¹ := fun m ↦ by
      dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
      push_cast; field_simp [hM1_pos.ne']
    have hZ_pow : ∀ m : ℕ,
        |canonicalCubeScale (killingRatio L) a_lat m| ^ q_pow ≤
          C_Z1 ^ q_pow * ((2 : ℝ) ^ (4 * q_pow)) ^ m := fun m ↦ by
      have h1_le : |canonicalCubeScale (killingRatio L) a_lat m| ≤ C_Z1 *
          ((2 : ℝ) ^ 4) ^ m := by
        unfold canonicalCubeScale
        rw [ha_eq_all m, mul_inv, inv_inv, mul_pow, abs_mul,
          abs_of_pos (inv_pos.mpr hkL_pos),
          abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
          abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_Z1]; linarith only []) (by positivity)
      calc |canonicalCubeScale (killingRatio L) a_lat m| ^ q_pow
          ≤ (C_Z1 * ((2 : ℝ) ^ 4) ^ m) ^ q_pow := pow_le_pow_left₀ (abs_nonneg _) h1_le q_pow
        _ = C_Z1 ^ q_pow * ((2 : ℝ) ^ (4 * q_pow)) ^ m := by
            rw [mul_pow]; congr 1
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    let C_log0 : ℝ := |Real.log (ℓ_conf / (M₁ : ℝ))| + Real.log 2 + 1
    have hClog0_pos : 0 < C_log0 := by dsimp only [C_log0]; positivity
    let C_α : ℝ := (2 / δ_Z) * (C_log0 ^ 2 + 2) + 1
    have hCα_pos : 0 < C_α := by dsimp only [C_α]; positivity
    let C_B : ℝ :=
      C_linG * (L.repDim : ℝ) + 2 * C_α * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ) +
        (killingCouplingRatio F_sc L * C_linG + |Δβ|) * (d_sc : ℝ) + 1
    have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
    have hsup_le : ∀ᶠ m : ℕ in atTop,
        bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
          (β_G m) (α_seq m) (β_sc m) ≤ C_B * ((m : ℝ) + 1) ^ 2 := by
      filter_upwards [hβG_lin, hβG_top.eventually_ge_atTop 1,
        hβsc_top.eventually_ge_atTop 1] with m hG_lin hG1 hsc1
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlog_a : |Real.log (a_lat m)| ≤ C_log0 * ((m : ℝ) + 1) := by
        have ha_div : a_lat m = (ℓ_conf / (M₁ : ℝ)) / ((2 : ℝ) ^ m) := by
          rw [ha_eq_all m, ← div_eq_mul_inv]
        rw [ha_div, Real.log_div (div_pos hℓ hM1_pos).ne' (pow_pos two_pos m).ne', Real.log_pow]
        have htri := abs_sub (Real.log (ℓ_conf / (M₁ : ℝ))) ((m : ℝ) * Real.log 2)
        have hm_abs : |(m : ℝ) * Real.log 2| = (m : ℝ) * Real.log 2 :=
          abs_of_nonneg (mul_nonneg hm_nn hlg2_pos.le)
        rw [hm_abs] at htri
        have hexp_c : C_log0 * ((m : ℝ) + 1) =
            |Real.log (ℓ_conf / (M₁ : ℝ))| + (m : ℝ) * Real.log 2 +
              |Real.log (ℓ_conf / (M₁ : ℝ))| * (m : ℝ) + Real.log 2 + (m : ℝ) + 1 := by
          dsimp only [C_log0]; ring
        have h0_a : 0 ≤ |Real.log (ℓ_conf / (M₁ : ℝ))| * (m : ℝ) :=
          mul_nonneg (abs_nonneg _) hm_nn
        linarith only [htri, hexp_c, h0_a, hlg2_pos, hm_nn]
      have hsq_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [hm_nn]
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1 2
      have hlin_sq : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [hm_nn]
        calc (m : ℝ) + 1 = ((m : ℝ) + 1) * 1 := (mul_one _).symm
          _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((m : ℝ) + 1) ^ 2 := (sq _).symm
      have hm_le_sq : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by linarith only [hlin_sq]
      have hα_quad : α_seq m ≤ C_α * ((m : ℝ) + 1) ^ 2 := by
        have hsq_a : (Real.log (a_lat m)) ^ 2 ≤ C_log0 ^ 2 * ((m : ℝ) + 1) ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg _) hlog_a 2
          rw [sq_abs] at h
          exact h.trans_eq (by ring)
        dsimp only [α_seq, C_α]; unfold superAlphaSchedule
        have hm2_le : (m : ℝ) ^ 2 + (m : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
          have hsq_exp : 2 * ((m : ℝ) + 1) ^ 2 = 2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 2 := by ring
          have hm2_nn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
          linarith only [hsq_exp, hm2_nn, hm_nn]
        have hcomb := add_le_add hsq_a hm2_le
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 / δ_Z)
        have hmul_id : (2 / δ_Z) * (C_log0 ^ 2 * ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) ^ 2) +
            ((m : ℝ) + 1) ^ 2 =
            ((2 / δ_Z) * (C_log0 ^ 2 + 2) + 1) * ((m : ℝ) + 1) ^ 2 := by ring
        linarith only [hmul, hm_le_sq, hmul_id]
      unfold bridgeIIPlaqSupBound
      have hα_nn := (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat ha_pos).1 m
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hG1), abs_of_nonneg hα_nn,
        abs_of_pos (lt_of_lt_of_le zero_lt_one hsc1)]
      have hG_sq : β_G m ≤ C_linG * ((m : ℝ) + 1) ^ 2 :=
        hG_lin.trans (mul_le_mul_of_nonneg_left hlin_sq hClinG_pos.le)
      have hsc_sq : β_sc m ≤ (killingCouplingRatio F_sc L * C_linG + |Δβ|) * ((m : ℝ) +
          1) ^ 2 := by
        dsimp only [β_sc]
        have hm_sc := mul_le_mul_of_nonneg_left hG_sq hrK_pos.le
        have hd_le : Δβ ≤ |Δβ| * ((m : ℝ) + 1) ^ 2 :=
          (le_abs_self Δβ).trans (le_mul_of_one_le_right (abs_nonneg Δβ) hsq_ge1)
        have hadd_id : killingCouplingRatio F_sc L * (C_linG * ((m : ℝ) + 1) ^ 2) +
            |Δβ| * ((m : ℝ) + 1) ^ 2 =
            (killingCouplingRatio F_sc L * C_linG + |Δβ|) * ((m : ℝ) + 1) ^ 2 := by ring
        linarith only [hm_sc, hd_le, hadd_id]
      have hm_G := mul_le_mul_of_nonneg_right hG_sq (Nat.cast_nonneg L.repDim)
      have hm_α := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_quad zero_le_two) (Nat.cast_nonneg d_sc)
      have hm_s := mul_le_mul_of_nonneg_right hsc_sq (Nat.cast_nonneg d_sc)
      have hk_sq : (Fintype.card π_G.ker : ℝ) ≤
          (Fintype.card π_G.ker : ℝ) * ((m : ℝ) + 1) ^ 2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hsq_ge1
      have hCB_id : C_B * ((m : ℝ) + 1) ^ 2 =
          (C_linG * ((m : ℝ) + 1) ^ 2) * (L.repDim : ℝ) +
            (2 * (C_α * ((m : ℝ) + 1) ^ 2)) * (d_sc : ℝ) +
            (Fintype.card π_G.ker : ℝ) * ((m : ℝ) + 1) ^ 2 +
            ((killingCouplingRatio F_sc L * C_linG + |Δβ|) * ((m : ℝ) + 1) ^ 2) * (d_sc : ℝ) +
            ((m : ℝ) + 1) ^ 2 := by dsimp only [C_B]; ring
      have hsq_pos : 0 ≤ ((m : ℝ) + 1) ^ 2 := sq_nonneg _
      linarith only [hm_G, hm_α, hm_s, hk_sq, hCB_id, hsq_pos]
    have hstr0 := stretchedExp_beats_dyadicPow_and_poly_spqv
      (half_pos hκ_pos) 2 (4 * q_pow)
    let K_tot : ℝ := 4 * C_Z1 ^ q_pow * C_B * C_peierls * C_d6
    have hmaj0 : Tendsto (fun m : ℕ ↦
        K_tot * (((m : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (4 * q_pow)) ^ m *
          Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hstr0.const_mul K_tot
    refine squeeze_zero' (Eventually.of_forall hε_nn) ?_ hmaj0
    filter_upwards [hsup_le] with m hsup
    dsimp only [ε_tail, K_tot]
    have hprod_m :
        |canonicalCubeScale (killingRatio L) a_lat m| ^ q_pow *
          bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) (β_G m) (α_seq m) (β_sc m)
              ≤
        (C_Z1 ^ q_pow * ((2 : ℝ) ^ (4 * q_pow)) ^ m) * (C_B * ((m : ℝ) + 1) ^ 2) :=
      mul_le_mul (hZ_pow m) hsup (hb_nn_all m)
        (mul_nonneg (pow_nonneg hCZ_pos.le _) (by positivity))
    have hc_pos : 0 ≤ C_peierls * C_d6 *
        Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ))) :=
      mul_nonneg (mul_nonneg hCp_pos.le hCd6_pos.le) (Real.exp_pos _).le
    have hm4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_m (by norm_num : (0 : ℝ) ≤ 4)) hc_pos
    calc 4 * |canonicalCubeScale (killingRatio L) a_lat m| ^ q_pow *
            bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) (β_G m) (α_seq m) (β_sc m)
                *
            C_peierls * C_d6 *
            Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ)))
        = 4 * (|canonicalCubeScale (killingRatio L) a_lat m| ^ q_pow *
            bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) (β_G m) (α_seq m) (β_sc
                m)) *
            (C_peierls * C_d6 *
              Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by ring
      _ ≤ 4 * ((C_Z1 ^ q_pow * ((2 : ℝ) ^ (4 * q_pow)) ^ m) * (C_B * ((m : ℝ) + 1) ^ 2)) *
            (C_peierls * C_d6 *
              Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ)))) := hm4
      _ = 4 * C_Z1 ^ q_pow * C_B * C_peierls * C_d6 *
            (((m : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (4 * q_pow)) ^ m *
              Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by ring
  refine ⟨ε_tail, hε_nn, hε_zero, ?_⟩
  filter_upwards [hthresh_ev] with m ⟨h1, h2, h3, hth⟩ t ht d z
  let N_m := twoLoopTorusSide M₁ K m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hM_even : N_m = 2 * (2 ^ K m * dyadicConfBase M₁ m) := by
    dsimp only [N_m]; unfold twoLoopTorusSide; ring
  have hR_ge1 : 1 ≤ spqvCutRadius m d := by unfold spqvCutRadius; omega
  have hp_bd := hpart1 hM_even hR_ge1 h1 h2 h3 hth t ht z
  have hcut_avg :
      (((d / 2 + 2 : ℕ) : ℝ) + ((2 ^ (m / 2) : ℕ) : ℝ)) / 2 ≤
          (spqvCutRadius m d : ℝ) := by
    have hle1 : ((d / 2 + 2 : ℕ) : ℝ) ≤ (spqvCutRadius m d : ℝ) :=
      Nat.cast_le.mpr (le_max_left _ _)
    have hle2 : ((2 ^ (m / 2) : ℕ) : ℝ) ≤ (spqvCutRadius m d : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    linarith only [hle1, hle2]
  have hd_quarter : ((d + 1 : ℕ) : ℝ) / 2 ≤ ((d / 2 + 2 : ℕ) : ℝ) + 1 := by
    have hnat : d + 1 ≤ 2 * (d / 2 + 2) + 2 := by omega
    have hr : ((d + 1 : ℕ) : ℝ) ≤ 2 * ((d / 2 + 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith only [hr]
  have hd_pow6 : ((d + 1 : ℕ) : ℝ) ^ 6 *
      Real.exp (-((kappaBanachUV / 2) * ((d / 2 + 2 : ℕ) : ℝ))) ≤ C_d6 := by
    have hrate_pos : 0 < kappaBanachUV / 4 := div_pos hκ_pos (by norm_num)
    have hp6 := pow_mul_exp_neg_le hrate_pos (Nat.cast_nonneg (d + 1)) 6
    have hp6' : ((d + 1 : ℕ) : ℝ) ^ 6 *
        Real.exp (-(kappaBanachUV / 4 * ((d + 1 : ℕ) : ℝ))) ≤
        (6 / (kappaBanachUV / 4)) ^ 6 := by
      have heq : -(kappaBanachUV / 4 * ((d + 1 : ℕ) : ℝ)) =
          -(kappaBanachUV / 4) * ((d + 1 : ℕ) : ℝ) := by ring
      rw [heq]
      exact hp6
    have hexp_le : Real.exp (-((kappaBanachUV / 2) * ((d / 2 + 2 : ℕ) : ℝ))) ≤
        Real.exp (kappaBanachUV / 2) *
          Real.exp (-(kappaBanachUV / 4 * ((d + 1 : ℕ) : ℝ))) := by
      rw [← Real.exp_add]
      have hm_q := mul_le_mul_of_nonneg_left hd_quarter (half_pos hκ_pos).le
      exact Real.exp_le_exp.mpr (by linarith only [hm_q])
    calc ((d + 1 : ℕ) : ℝ) ^ 6 * Real.exp (-((kappaBanachUV / 2) * ((d / 2 + 2 : ℕ) : ℝ)))
        ≤ ((d + 1 : ℕ) : ℝ) ^ 6 *
            (Real.exp (kappaBanachUV / 2) *
              Real.exp (-(kappaBanachUV / 4 * ((d + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = Real.exp (kappaBanachUV / 2) *
            (((d + 1 : ℕ) : ℝ) ^ 6 *
              Real.exp (-(kappaBanachUV / 4 * ((d + 1 : ℕ) : ℝ)))) := by ring
      _ ≤ Real.exp (kappaBanachUV / 2) * (6 / (kappaBanachUV / 4)) ^ 6 :=
          mul_le_mul_of_nonneg_left hp6' (Real.exp_pos _).le
      _ = C_d6 := by dsimp only [C_d6]; ring
  have hd1_pos : 0 < ((d + 1 : ℕ) : ℝ) ^ 6 := by positivity
  have hexp_d6 : Real.exp (-(kappaBanachUV * (spqvCutRadius m d : ℝ))) ≤
      C_d6 * Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ))) /
        ((d + 1 : ℕ) : ℝ) ^ 6 := by
    have hexp_split : Real.exp (-(kappaBanachUV * (spqvCutRadius m d : ℝ))) ≤
        Real.exp (-((kappaBanachUV / 2) * ((d / 2 + 2 : ℕ) : ℝ))) *
          Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
      rw [← Real.exp_add]
      have hm_c := mul_le_mul_of_nonneg_left hcut_avg hκ_pos.le
      exact Real.exp_le_exp.mpr (by linarith only [hm_c])
    have hdiv_d6 : Real.exp (-((kappaBanachUV / 2) * ((d / 2 + 2 : ℕ) : ℝ))) ≤
        C_d6 / ((d + 1 : ℕ) : ℝ) ^ 6 := (le_div_iff₀ hd1_pos).mpr (by
          rw [mul_comm]; exact hd_pow6)
    calc Real.exp (-(kappaBanachUV * (spqvCutRadius m d : ℝ)))
        ≤ (C_d6 / ((d + 1 : ℕ) : ℝ) ^ 6) *
            Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ))) :=
          hexp_split.trans (mul_le_mul_of_nonneg_right hdiv_d6 (Real.exp_pos _).le)
      _ = C_d6 * Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ))) /
            ((d + 1 : ℕ) : ℝ) ^ 6 := by ring
  set pref : ℝ := 4 * |canonicalCubeScale (killingRatio L) a_lat m| ^ q_pow *
    bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) (β_G m) (α_seq m) (β_sc m)
  have hpref_nn : 0 ≤ pref :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg _) _)) (hb_nn_all m)
  calc pref * duhamelActionExpect _ _ _ _ t
      ≤ pref * (C_peierls * Real.exp (-(kappaBanachUV * (spqvCutRadius m d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hp_bd hpref_nn
    _ ≤ pref * (C_peierls *
          (C_d6 * Real.exp (-((kappaBanachUV / 2) * ((2 ^ (m / 2) : ℕ) : ℝ))) /
            ((d + 1 : ℕ) : ℝ) ^ 6)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_d6 hCp_pos.le) hpref_nn
    _ = ε_tail m / ((d + 1 : ℕ) : ℝ) ^ 6 := by dsimp only [ε_tail, pref]; ring

private lemma exists_ne_one_of_ker_card_ge_two_spqv {G_cov G : Type} [Group G_cov] [Group G]
    (π : G_cov →* G) (hcard : 2 ≤ Nat.card π.ker) :
    ∃ z : G_cov, z ≠ 1 ∧ π z = 1 := by
  by_contra hall
  have _ : Unique π.ker :=
    { default := 1
      uniq := fun k ↦ Subtype.ext (by
        by_contra hne
        exact hall ⟨k.1, hne, k.2⟩) }
  have h1 : Nat.card π.ker = 1 := Nat.card_unique
  omega

/-- **`SPQV2c` (`duhamelBridgePlaq_pureRep_compactSub_and_spin8_tOne_degeneracy` — zero open
    hypotheses):**
    1. **Untamed pure representation-change Peierls bound across `t ∈ [0, 1 - η₀]` (`0 < η₀
       ≤ 1`):**
       holds unconditionally for **every** `(G, L)` (including chiral `Spin(4k)` where
       `L.carrier = S_+` has non-trivial kernel);
    2. **Compiled `Spin(8)` `t = 1` sharpness / degeneracy theorem:** at `t = 1`, untamed
       `duhamelBridgePlaq F₈.wilsonPlaq L₈.carrier.wilsonPlaq β_sc β_G 1` fails to peak
       uniquely at
       `1 ∈ Spin4kGroup 2` (`∃ z_- ≠ 1` with `s_1(z_-) = s_1(1)` for every `β_sc, β_G :
       ℝ`). -/
theorem duhamelBridgePlaq_pureRep_compactSub_and_spin8_tOne_degeneracy :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      {ε₀ η₀ : ℝ}, 0 < ε₀ → 0 < η₀ → η₀ ≤ 1 →
      ∃ C_pure : ℝ, 0 < C_pure ∧
        ∀ {M n R_cut : ℕ} [NeZero M], M = 2 * n → 1 ≤ R_cut →
        ∀ {β_sc β_G : ℝ}, 1 ≤ β_sc → 0 ≤ β_G →
        C_pure * (β_sc + β_G) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
            Real.exp (-(η₀ * β_sc * ε₀)) ≤
          ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 →
        ∀ t ∈ Set.Icc (0 : ℝ) (1 - η₀), ∀ (z : Site4D (cube4 M)),
          duhamelActionExpect (linkHaar4D G (cube4 M))
              (wilsonAction4D F_sc.wilsonPlaq β_sc)
              (wilsonAction4D L.carrier.wilsonPlaq β_G)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦
                  (1 : ℝ))
              t ≤
            (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
              Real.exp (-(kappaBanachUV * (R_cut : ℝ)))) ∧
    (∃ z_minus : Spin4kGroup 2, z_minus ≠ 1 ∧
      ∀ (β_sc β_G : ℝ),
        duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_sc β_G 1 z_minus
              =
        duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_sc β_G 1 1) := by
  constructor
  · intro G _ _ _ _ _ _ _ _ d_sc F_sc L ε₀ η₀ hε₀ hη₀ hη₁
    obtain ⟨C_lip, hClip_pos, hlip⟩ :=
      quotient_plaq_deficit_le_mul_cover_deficit F_sc L (carrierOnto L)
        (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)
    obtain ⟨C_ball, hCball_pos, hball⟩ := faithful_ball_mass_ge F_sc
    set k_dim : ℕ := Module.finrank ℝ F_sc.lieAlg
    let C_pure : ℝ := (C_ball)⁻¹ ^ 16 * Real.exp (24 * (16 * (1 + C_lip)))
    have hCpure_pos : 0 < C_pure := by dsimp only [C_pure]; positivity
    refine ⟨C_pure, hCpure_pos,
        fun {M n R_cut} _ hM hR1 {β_sc β_G} hβ_sc hβ_G hthresh t ht z ↦ ?_⟩
    have hlaws := faithful_wilsonPlaq_laws F_sc
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hη₀]⟩
    let s_t : G → ℝ := duhamelBridgePlaq F_sc.wilsonPlaq L.carrier.wilsonPlaq β_sc β_G t
    let D_t : ℝ := duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t
    have hspqv2a := duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox F_sc
      L.carrier.continuous_wilsonPlaq
      (fun g u ↦ charPlaq_conj G L.carrier.rep g u)
      (fun u ↦ charPlaq_inv G L.carrier.rep u)
    have hs_t_cont : Continuous s_t := (hspqv2a.1 β_sc β_G t).1
    have hduh_eq := (duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq
      hlaws.2.1 L.carrier.continuous_wilsonPlaq β_sc β_G t (M := M)).2.2
      ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦ (1 : ℝ))
    have hshift_eq := ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc
        ε₀).1
      R_cut z).2.2 s_t 1
    rw [hduh_eq, hshift_eq]
    have hsum_ge1 : 1 ≤ β_sc + β_G := by linarith
    have hsum_pos : 0 < β_sc + β_G := by linarith
    let r : ℝ := 1 / Real.sqrt (β_sc + β_G)
    have hr0 : 0 < r := div_pos one_pos (Real.sqrt_pos.mpr hsum_pos)
    have hr1 : r ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hsum_pos)).mpr
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsum_ge1)
    have hr2 : r ^ 2 = (β_sc + β_G)⁻¹ := by
      dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt hsum_pos.le, one_div]
    let W_ball : Set G := {g : G | (d_sc : ℝ) - F_sc.wilsonPlaq g < r ^ 2}
    have hW_open : IsOpen W_ball := isOpen_lt (continuous_const.sub hlaws.2.1) continuous_const
    have h1W : (1 : G) ∈ W_ball := by
      change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < r ^ 2
      rw [hlaws.2.2.2.2.1, sub_self]; exact sq_pos_of_pos hr0
    let m_fl : ℝ := D_t - 16 * (1 + C_lip)
    have hm_floor : ∀ a ∈ W_ball, ∀ b ∈ W_ball, ∀ c ∈ W_ball, ∀ e ∈ W_ball,
        m_fl ≤ s_t (a * b * c⁻¹ * e⁻¹) := by
      intro a ha b hb c hc e he
      set u := a * b * c⁻¹ * e⁻¹
      have hsc_16 : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ 16 * r ^ 2 := by
        have ha' : (d_sc : ℝ) - charPlaq G F_sc.rep a < r ^ 2 := by rw [← hlaws.1]; exact ha
        have hb' : (d_sc : ℝ) - charPlaq G F_sc.rep b < r ^ 2 := by rw [← hlaws.1]; exact hb
        have hc' : (d_sc : ℝ) - charPlaq G F_sc.rep c < r ^ 2 := by rw [← hlaws.1]; exact hc
        have he' : (d_sc : ℝ) - charPlaq G F_sc.rep e < r ^ 2 := by rw [← hlaws.1]; exact he
        have hfl :=
          Aperanton.CarrierSmallBallRate4D.carrier_plaquette_floor F_sc.rep ha' hb' hc' he'
        rw [← hlaws.1] at hfl
        linarith only [hfl]
      have hG_def : (L.repDim : ℝ) - L.carrier.wilsonPlaq u ≤ C_lip * (16 * r ^ 2) := by
        have hmat : L.carrier.wilsonPlaq u = matrixPlaq L (carrierOnto L u) := by
          rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq, wilsonPlaq_carrierOnto]
        rw [hmat]; exact (hlip u).trans (mul_le_mul_of_nonneg_left hsc_16 hClip_pos.le)
      have hsplit : D_t - s_t u =
          (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
            t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq u) := by
        dsimp only [D_t, s_t]; unfold duhamelBridgeCeiling duhamelBridgePlaq; ring
      have hβsc_nn : 0 ≤ β_sc := zero_le_one.trans hβ_sc
      have hsc_nn : 0 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u :=
        sub_nonneg.mpr (le_of_abs_le (hlaws.2.2.2.2.2.1 u))
      have hG_nn : 0 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq u :=
        sub_nonneg.mpr (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep u))
      have h1 : (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤ 16 * (β_sc * r ^ 2) := by
        have hle : (1 - t) * β_sc ≤ β_sc :=
          mul_le_of_le_one_left hβsc_nn (by linarith only [ht01.1])
        exact (mul_le_mul hle hsc_16 hsc_nn hβsc_nn).trans_eq (by ring)
      have h2 : t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq u) ≤
          16 * C_lip * (β_G * r ^ 2) := by
        have hle : t * β_G ≤ β_G := mul_le_of_le_one_left hβ_G ht01.2
        exact (mul_le_mul hle hG_def hG_nn hβ_G).trans_eq (by ring)
      have hr2_sum : (β_sc + β_G) * r ^ 2 = 1 := by rw [hr2, mul_inv_cancel₀ hsum_pos.ne']
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      have hb1 : β_sc * r ^ 2 ≤ 1 := by
        have hbg : 0 ≤ β_G * r ^ 2 := mul_nonneg hβ_G hr2_nn
        have hadd : β_sc * r ^ 2 + β_G * r ^ 2 = (β_sc + β_G) * r ^ 2 := by ring
        linarith only [hr2_sum, hbg, hadd]
      have hb2 : β_G * r ^ 2 ≤ 1 := by
        have hbsc : 0 ≤ β_sc * r ^ 2 := mul_nonneg hβsc_nn hr2_nn
        have hadd : β_sc * r ^ 2 + β_G * r ^ 2 = (β_sc + β_G) * r ^ 2 := by ring
        linarith only [hr2_sum, hbsc, hadd]
      have hb2c : 16 * C_lip * (β_G * r ^ 2) ≤ 16 * C_lip :=
        mul_le_of_le_one_right (mul_nonneg (by norm_num) hClip_pos.le) hb2
      dsimp only [m_fl]
      linarith only [hsplit, h1, h2, hb1, hb2c]
    set B_mom : ℝ := C_pure * (β_sc + β_G) ^ (8 * k_dim)
    have hBmom_pos : 0 < B_mom := mul_pos hCpure_pos (pow_pos hsum_pos _)
    have hmulti_s : ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D (cube4 M))),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D G s_t 1 (cube4 M)
          (fun U ↦ ∏ p ∈ J, Real.exp (D_t - s_t (plaquetteHolonomy4D U p))) ≤
              B_mom ^ J.card := by
      intro cls J hJ
      have hch := hspqv2a.2.2.2 (zero_le_one.trans hβ_sc) hβ_G ht01
        (fun u ↦ le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep u))
        (fun _ ↦ n) (fun _ ↦ hM) hW_open h1W hm_floor cls J hJ
      have hv_ball := hball r hr0 hr1
      have hv_pos : 0 < C_ball * r ^ k_dim := mul_pos hCball_pos (pow_pos hr0 k_dim)
      have hv_meas_pos : 0 < ((probHaar G) W_ball).toReal := lt_of_lt_of_le hv_pos hv_ball
      have hinv16 : (((probHaar G) W_ball).toReal)⁻¹ ^ 16 ≤ (C_ball * r ^ k_dim)⁻¹ ^ 16 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hv_meas_pos.le) (inv_anti₀ hv_pos hv_ball) 16
      have hr_pow : ((C_ball * r ^ k_dim)⁻¹) ^ 16 =
          (C_ball)⁻¹ ^ 16 * (β_sc + β_G) ^ (8 * k_dim) := by
        have hr_eq : r ^ k_dim = 1 / (Real.sqrt (β_sc + β_G)) ^ k_dim := by
          dsimp only [r]; rw [div_pow, one_pow]
        have hsq_pow : ((Real.sqrt (β_sc + β_G)) ^ k_dim) ^ 16 = (β_sc + β_G) ^ (8 *
            k_dim) := by
          rw [← pow_mul]
          have hm16 : k_dim * 16 = 2 * (8 * k_dim) := by ring
          rw [hm16, pow_mul, Real.sq_sqrt hsum_pos.le]
        rw [hr_eq, mul_one_div, inv_div, div_pow, hsq_pow, div_eq_mul_inv, mul_comm, inv_pow]
      have hsub_m : D_t - m_fl = 16 * (1 + C_lip) := by dsimp only [m_fl]; ring
      have hbase_le : (((probHaar G) W_ball).toReal)⁻¹ ^ 16 * Real.exp (24 * (D_t - m_fl)) ≤
          B_mom := by
        rw [hsub_m]
        calc (((probHaar G) W_ball).toReal)⁻¹ ^ 16 * Real.exp (24 * (16 * (1 + C_lip)))
            ≤ (C_ball * r ^ k_dim)⁻¹ ^ 16 * Real.exp (24 * (16 * (1 + C_lip))) :=
              mul_le_mul_of_nonneg_right hinv16 (Real.exp_pos _).le
          _ = B_mom := by rw [hr_pow]; dsimp only [B_mom, C_pure]; ring
      exact hch.trans (pow_le_pow_left₀ (by positivity) hbase_le J.card)
    have hrough_drop : ∀ u : G, ε₀ ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u →
        η₀ * β_sc * ε₀ ≤ D_t - s_t u := by
      intro u hu
      have hsplit : D_t - s_t u =
          (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
            t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq u) := by
        dsimp only [D_t, s_t]; unfold duhamelBridgeCeiling duhamelBridgePlaq; ring
      have h2_nn : 0 ≤ t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq u) :=
        mul_nonneg (mul_nonneg ht01.1 hβ_G)
          (sub_nonneg.mpr (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep u)))
      have hβsc_nn : 0 ≤ β_sc := zero_le_one.trans hβ_sc
      have h1mt_ge : η₀ * β_sc ≤ (1 - t) * β_sc :=
        mul_le_mul_of_nonneg_right (by linarith only [ht.2]) hβsc_nn
      have h1_ge : η₀ * β_sc * ε₀ ≤ (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
        mul_le_mul h1mt_ge hu hε₀.le (mul_nonneg (sub_nonneg.mpr ht01.2) hβsc_nn)
      linarith only [hsplit, h1_ge, h2_nn]
    exact generalCeiling_spanningCutSet_peierls_le_spqv F_sc hs_t_cont (by positivity)
      hBmom_pos hM hR1 hrough_drop hmulti_s hthresh
  · -- Compiled `Spin(8)` `t = 1` degeneracy witness `z_- ∈ (semiSpin4kCover 2).ker \ {1}`
    have hcard : 2 ≤ Nat.card (semiSpin4kCover 2).ker := by
      rw [(semiSpin4kCover_ker_spec 2 le_rfl).2]
    obtain ⟨z_m, hzm_ne1, _hzm_ker⟩ :=
      exists_ne_one_of_ker_card_ge_two_spqv (semiSpin4kCover 2) hcard
    refine ⟨z_m, hzm_ne1, fun β_sc β_G ↦ ?_⟩
    -- `semiSpin4kCover 2 z_m = 1` implies `S_+ z_m = 1`
    have hker_eq : (semiSpin4kCover 2).ker =
        repKer (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep := by
      have hk1 : (semiSpin4kCover 2).ker = spin4kPlusKer 2 :=
        QuotientGroup.ker_mk' (spin4kPlusKer 2)
      rw [hk1]
      exact dite_eq_left le_rfl
    have hzm_rep : z_m ∈ repKer (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep
        := by
      rw [← hker_eq]; exact _hzm_ker
    have hρ1 : (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep.ρ z_m = 1 := by
      unfold repKer at hzm_rep
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hzm_rep)
    have hw_eq :
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq z_m =
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq 1 := by
      change charPlaq (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep z_m =
        charPlaq (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep 1
      unfold charPlaq ContUnitaryRep.char
      rw [hρ1, (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep.ρ_one]
    unfold duhamelBridgePlaq
    rw [hw_eq]; ring

/-!
## Section 3 (`SPQV3`): Separated `t = 0` Quartic-Defect Collar Split, Retirement of Coincident
`plaqQuarticDefectVar` & Bad-Event Tails (`CollarOnlyBridgeIIHyp`), and All-20-Family Welds
-/

/-- **`SPQV3-aux` (`shiftedSpanningCutSet_collar_split_of_le` — zero open hypotheses):**
    Generalizes `B2DC2d.3` to **arbitrary cut-radius `R_cut ≥ R + 2`** (`1 ≤ R`), enabling
    `R_cut = spqvCutRadius m d = max (d / 2 + 2) (2 ^ (m / 2))` while keeping the `(2 * R + 1)`-ball
    `≤ 768 * (R + 2)^3` collar surface unchanged! -/
theorem shiftedSpanningCutSet_collar_split_of_le
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ε₀ : ℝ) {M : ℕ} [NeZero M]
    {s_F s_T : G_sc → ℝ} (hsF : Continuous s_F) (hsT : Continuous s_T)
    (β_sc β_G t : ℝ) {R R_cut : ℕ} (hR1 : 1 ≤ R) (hR_le : R + 2 ≤ R_cut)
    (p : Plaquette4D (cube4 M))
    {Ψ Y : (Link4D (cube4 M) → G_sc) → ℝ}
    (hΨ_c : Continuous Ψ) (hY_c : Continuous Y)
    (hΨ_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R p.1 e → U₁ e = U₂ e) → Ψ U₁ =
          Ψ U₂)
    (hY_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ballLinkPred M R p.1 e → U₁ e = U₂ e) → Y U₁ = Y U₂)
    {B_Ψ B_Y : ℝ} (hBΨ_nn : 0 ≤ B_Ψ) (hBY_nn : 0 ≤ B_Y)
    (hΨ_b : ∀ U, |Ψ U| ≤ B_Ψ) (hY_b : ∀ U, |Y U| ≤ B_Y)
    {η_col : (Link4D (cube4 M) → G_sc) → ℝ}
    (hη_c : Continuous η_col) (hη_nn : ∀ W, 0 ≤ η_col W)
    (hcol_b : ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut p.1,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ ballCollarPlaqFinset M R p.1,
        |duhamelActionCovPair (ballLinkHaar G_sc M R p.1)
            (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
              ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 (fun _ ↦
                  1) u_in)
            (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
              ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 W u_in)
            (fun u_in ↦ Y (patchBallLinks M R p.1 u_in (fun _ ↦ 1)))
            (fun u_in ↦ 1 *
              (duhamelBridgePlaq s_F s_T β_sc β_G t
                (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in W) q) -
              duhamelBridgePlaq s_F s_T β_sc β_G t
                (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in (fun _ ↦ 1)) q))) τ| ≤
          η_col W) :
    |duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut p.1).indicator (fun U ↦
          (Ψ U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) *
          (Y U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Y t))) t| ≤
      2 * Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
          (fun U ↦ (Ψ U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) ^ 2) t) *
        (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
          Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut p.1).indicator
              (fun W ↦ (η_col W) ^ 2)) t)) +
      4 * B_Ψ * B_Y * duhamelActionExpect (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut p.1)ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) t := by
  have hb2 := shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀ (M := M)
  let s_t := duhamelBridgePlaq s_F s_T β_sc β_G t
  have hduh_w := duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq
    hsF hsT β_sc β_G t (M := M)
  have hs_t_c : Continuous s_t := hduh_w.1
  let G_sp := shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut p.1
  have hG_meas : MeasurableSet G_sp := (hb2.1 R_cut p.1).2.1
  have hG_ext := hb2.2.1 hR_le p.1
  have hw_pos : ∀ U : Link4D (cube4 M) → G_sc, 0 < wilsonBoltzmann4D s_t 1 U := fun U ↦ by
    unfold wilsonBoltzmann4D; exact Real.exp_pos _
  have hZ_pos := wilsonPartition4D_pos G_sc hs_t_c 1 (cube4 M)
  have hB_wt := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_t_c 1
  obtain ⟨W_w, _, hWw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_wt.abs.continuousOn
  obtain ⟨W_η, _, hWη⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hη_c.continuousOn
  have hint_wt : ∀ (h : (Link4D (cube4 M) → G_sc) → ℝ),
      AEStronglyMeasurable h (linkHaar4D G_sc (cube4 M)) →
      ∀ {Bh : ℝ}, (∀ W, |h W| ≤ Bh) →
      Integrable (fun W ↦ wilsonBoltzmann4D s_t 1 W * h W) (linkHaar4D G_sc (cube4 M)) := by
    intro h hh_m Bh hh_b
    refine (integrable_const (|wilsonBoltzmann4D s_t 1 W_w| * max 0 Bh)).mono'
      (hB_wt.aestronglyMeasurable.mul hh_m) (Eventually.of_forall fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hWw (Set.mem_univ W))
      ((hh_b W).trans (le_max_right 0 Bh)) (abs_nonneg _) (abs_nonneg _)
  -- Rewrite all `duhamelActionExpect` terms to `ymExpect4D G_sc s_t 1 (cube4 M)`
  have hd_Ψ := hduh_w.2.2 Ψ
  have hd_Y := hduh_w.2.2 Y
  set mΨ := ymExpect4D G_sc s_t 1 (cube4 M) Ψ
  set mY := ymExpect4D G_sc s_t 1 (cube4 M) Y
  have hmΨ_b : |mΨ| ≤ B_Ψ := by
    dsimp only [mΨ]; unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hi1 := hint_wt Ψ hΨ_c.aestronglyMeasurable hΨ_b
    have hi2 := hint_wt (fun _ ↦ B_Ψ) aestronglyMeasurable_const
      (Bh := B_Ψ) (fun _ ↦ by rw [abs_of_nonneg hBΨ_nn])
    calc |∫ W, wilsonBoltzmann4D s_t 1 W * Ψ W ∂(linkHaar4D G_sc (cube4 M))|
        ≤ ∫ W, wilsonBoltzmann4D s_t 1 W * B_Ψ ∂(linkHaar4D G_sc (cube4 M)) :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
            (integral_mono hi1.norm hi2 fun W ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos W)]
              exact mul_le_mul_of_nonneg_left (hΨ_b W) (hw_pos W).le)
      _ = B_Ψ * wilsonPartition4D G_sc s_t 1 (cube4 M) := by rw [integral_mul_const, mul_comm]; rfl
  have hmY_b_init : |mY| ≤ B_Y := by
    dsimp only [mY]; unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hi1 := hint_wt Y hY_c.aestronglyMeasurable hY_b
    have hi2 := hint_wt (fun _ ↦ B_Y) aestronglyMeasurable_const
      (Bh := B_Y) (fun _ ↦ by rw [abs_of_nonneg hBY_nn])
    calc |∫ W, wilsonBoltzmann4D s_t 1 W * Y W ∂(linkHaar4D G_sc (cube4 M))|
        ≤ ∫ W, wilsonBoltzmann4D s_t 1 W * B_Y ∂(linkHaar4D G_sc (cube4 M)) :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
            (integral_mono hi1.norm hi2 fun W ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos W)]
              exact mul_le_mul_of_nonneg_left (hY_b W) (hw_pos W).le)
      _ = B_Y * wilsonPartition4D G_sc s_t 1 (cube4 M) := by rw [integral_mul_const, mul_comm]; rfl
  have hΨ_2 : ∀ W, |Ψ W - mΨ| ≤ 2 * B_Ψ := fun W ↦ by
    calc |Ψ W - mΨ| ≤ |Ψ W| + |mΨ| := abs_sub _ _
      _ ≤ B_Ψ + B_Ψ := add_le_add (hΨ_b W) hmΨ_b
      _ = 2 * B_Ψ := by ring
  have hΨm_c : Continuous (fun V : Link4D (cube4 M) → G_sc ↦ Ψ V -
      mΨ) := hΨ_c.sub continuous_const
  have hYm_c : Continuous (fun U : Link4D (cube4 M) → G_sc ↦ Y U -
      mY) := hY_c.sub continuous_const
  have hd_lhs : duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
        (G_sp.indicator fun U ↦
          (Ψ U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) *
          (Y U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Y t)) t =
      ymExpect4D G_sc s_t 1 (cube4 M)
        (G_sp.indicator fun U ↦ (Ψ U - mΨ) * (Y U - mY)) := by
    simp_rw [hd_Ψ, hd_Y]
    exact hduh_w.2.2 _
  have hd_varΨ : duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
        (fun U ↦ (Ψ U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) ^ 2) t =
      ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Ψ U - mΨ) ^ 2) := by
    simp_rw [hd_Ψ]
    exact hduh_w.2.2 _
  have hd_η2 : duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
        (G_sp.indicator fun W ↦ (η_col W) ^ 2) t =
      ymExpect4D G_sc s_t 1 (cube4 M) (G_sp.indicator fun W ↦ (η_col W) ^ 2) :=
    hduh_w.2.2 _
  have hd_tail : duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
        (G_spᶜ.indicator fun _ ↦ (1 : ℝ)) t =
      ymExpect4D G_sc s_t 1 (cube4 M) (G_spᶜ.indicator fun _ ↦ (1 : ℝ)) :=
    hduh_w.2.2 _
  rw [hd_lhs, hd_varΨ, hd_η2, hd_tail]
  have hind_prod : (G_sp.indicator fun U ↦ (Ψ U - mΨ) * (Y U - mY)) =
      fun U ↦ G_sp.indicator (fun V ↦ Ψ V - mΨ) U * (Y U - mY) := by
    funext U; by_cases hU : U ∈ G_sp <;> simp [hU]
  have htower := ymExpect4D_indicator_mul_ballCondExpect_eq G_sc hs_t_c 1 (r := R) p.1
    hG_meas hG_ext hΨm_c hYm_c (fun U₁ U₂ hU ↦ congrArg (· - mΨ) (hΨ_ext U₁ U₂ hU))
  rw [hind_prod, htower]
  let κ_Y : (Link4D (cube4 M) → G_sc) → ℝ := ballCondExpect G_sc s_t 1 M R p.1 Y
  have hκ_cont : Continuous κ_Y := (continuous_ballCondExpect G_sc hs_t_c 1 M R p.1 hY_c).2
  have hκ_sub : ∀ W, ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W = κ_Y W - mY := by
    intro W
    have hsub := Aperanton.NestedBallConditionalTowerLaw4D.ballCondExpect_sub G_sc hs_t_c 1
      (r := R) p.1 (Φ₁ := Y) (Φ₂ := fun _ ↦ mY) hY_c continuous_const W
    rw [hsub]
    have hZ_b := (ballCondPartition_pos G_sc hs_t_c 1 M R p.1 W).ne'
    have hconst : ballCondExpect G_sc s_t 1 M R p.1 (fun _ ↦ mY) W = mY := by
      unfold ballCondExpect ballCondPartition; rw [integral_mul_const]
      exact mul_div_cancel_left₀ mY hZ_b
    rw [hconst]
  have hmY_eq_κ : mY = ymExpect4D G_sc s_t 1 (cube4 M) κ_Y :=
    (Aperanton.NestedBallConditionalTowerLaw4D.ymExpect4D_ballCondExpect_eq G_sc hs_t_c 1 (r := R)
      p.1 hY_c).symm
  let κ₀ : ℝ := κ_Y (fun _ ↦ 1)
  have hκ_b : ∀ W, |κ_Y W| ≤ B_Y :=
    fun W ↦ abs_ballCondExpect_le G_sc hs_t_c 1 M R p.1 hY_c hY_b W
  have hΔ_all_b : ∀ W, |κ_Y W - κ₀| ≤ 2 * B_Y := fun W ↦ by
    calc |κ_Y W - κ₀| ≤ |κ_Y W| + |κ₀| := abs_sub _ _
      _ ≤ B_Y + B_Y := add_le_add (hκ_b W) (hκ_b (fun _ ↦ 1))
      _ = 2 * B_Y := by ring
  let K_R : ℝ := 768 * ((R + 2 : ℕ) : ℝ) ^ 3
  have hKR_nn : 0 ≤ K_R := by dsimp only [K_R]; positivity
  have hΔ_good_b : ∀ W ∈ G_sp, |κ_Y W - κ₀| ≤ K_R * η_col W := fun W hW ↦
    (ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le
      hs_t_c 1 hR1 p.1 hY_c hY_loc (fun _ ↦ 1) W).2 (hη_nn W) (hcol_b W hW)
  let g_ind : (Link4D (cube4 M) → G_sc) → ℝ := G_sp.indicator η_col
  have hg_m : AEStronglyMeasurable g_ind (linkHaar4D G_sc (cube4 M)) :=
    hη_c.aestronglyMeasurable.indicator hG_meas
  have hg_nn : ∀ W, 0 ≤ g_ind W := fun W ↦ Set.indicator_nonneg (fun W' _ ↦ hη_nn W') W
  have hg_b : ∀ W, g_ind W ≤ η_col W_η := fun W ↦ by
    dsimp only [g_ind]
    by_cases hW : W ∈ G_sp
    · rw [Set.indicator_of_mem hW]; exact hWη (Set.mem_univ W)
    · rw [Set.indicator_of_notMem hW]; exact hη_nn W_η
  have hg_sq : (fun W ↦ (g_ind W) ^ 2) = G_sp.indicator (fun W ↦ (η_col W) ^ 2) := by
    funext W; by_cases hW : W ∈ G_sp <;> simp [g_ind, hW]
  have hexp_one : ymExpect4D G_sc s_t 1 (cube4 M) (fun _ ↦ (1 : ℝ) ^ 2) = 1 := by
    unfold ymExpect4D wilsonPartition4D; simp only [one_pow, mul_one]; exact div_self hZ_pos.ne'
  set S_Ψ := Real.sqrt (ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Ψ U - mΨ) ^ 2))
  set S_η := Real.sqrt (ymExpect4D G_sc s_t 1 (cube4 M) (G_sp.indicator fun W ↦ (η_col W) ^ 2))
  let tailProb : ℝ := ymExpect4D G_sc s_t 1 (cube4 M) (G_spᶜ.indicator fun _ ↦ (1 : ℝ))
  -- Inline `ymExpect4D` Cauchy–Schwarz on nonnegative bounded observables
  have hcs_nn : ∀ {f g : (Link4D (cube4 M) → G_sc) → ℝ} {Bf Bg : ℝ},
      AEStronglyMeasurable f (linkHaar4D G_sc (cube4 M)) →
      AEStronglyMeasurable g (linkHaar4D G_sc (cube4 M)) →
      (∀ W, 0 ≤ f W) → (∀ W, f W ≤ Bf) →
      (∀ W, 0 ≤ g W) → (∀ W, g W ≤ Bg) →
      ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ f W * g W) ≤
        Real.sqrt (ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ (f W) ^ 2)) *
          Real.sqrt (ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ (g W) ^ 2)) := by
    intro f g Bf Bg hf_m hg_m hf_nn hf_b hg_nn hg_b
    have hBf_nn : 0 ≤ Bf := (hf_nn (fun _ ↦ 1)).trans (hf_b (fun _ ↦ 1))
    have hi_f2 := hint_wt (fun W ↦ (f W) ^ 2) (hf_m.pow 2) (Bh := Bf ^ 2) fun W ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hf_nn W) (hf_b W) 2
    have hi_g2 := hint_wt (fun W ↦ (g W) ^ 2) (hg_m.pow 2) (Bh := Bg ^ 2) fun W ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hg_nn W) (hg_b W) 2
    have hi_fg := hint_wt (fun W ↦ f W * g W) (hf_m.mul hg_m) (Bh := Bf * Bg) fun W ↦ by
      rw [abs_of_nonneg (mul_nonneg (hf_nn W) (hg_nn W))]
      exact mul_le_mul (hf_b W) (hg_b W) (hg_nn W) hBf_nn
    set u := ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ (f W) ^ 2)
    set v := ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ (g W) ^ 2)
    set c := ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ f W * g W)
    have hu_nn : 0 ≤ u :=
      div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
    have hv_nn : 0 ≤ v :=
      div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
    have hc_nn : 0 ≤ c :=
      div_nonneg (integral_nonneg fun W ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf_nn W) (hg_nn W))) hZ_pos.le
    have hquad : ∀ r : ℝ, 0 ≤ u - (2 * r) * c + (r ^ 2) * v := fun r ↦ by
      have hq_nn : 0 ≤ (∫ W, wilsonBoltzmann4D s_t 1 W * (f W - r * g W) ^ 2
          ∂(linkHaar4D G_sc (cube4 M))) / wilsonPartition4D G_sc s_t 1 (cube4 M) :=
        div_nonneg (integral_nonneg fun _ ↦
            mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
      have hi_diff : Integrable (fun W ↦ wilsonBoltzmann4D s_t 1 W * (f W) ^ 2 -
          (2 * r) * (wilsonBoltzmann4D s_t 1 W * (f W * g W))) (linkHaar4D G_sc (cube4 M)) :=
        hi_f2.sub (hi_fg.const_mul (2 * r))
      have hpt_q : (fun W ↦ wilsonBoltzmann4D s_t 1 W * (f W - r * g W) ^ 2) =
          fun W ↦ (wilsonBoltzmann4D s_t 1 W * (f W) ^ 2 -
              (2 * r) * (wilsonBoltzmann4D s_t 1 W * (f W * g W))) +
            (r ^ 2) * (wilsonBoltzmann4D s_t 1 W * (g W) ^ 2) := by funext W; ring
      rw [hpt_q, integral_add hi_diff (hi_g2.const_mul (r ^ 2)),
        integral_sub hi_f2 (hi_fg.const_mul (2 * r)), integral_const_mul, integral_const_mul,
        add_div, sub_div, mul_div_assoc, mul_div_assoc] at hq_nn
      exact hq_nn
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · rw [← hv0, Real.sqrt_zero, mul_zero]
      by_contra hc_not
      have hc_pos : 0 < c := lt_of_not_ge hc_not
      have hqr := hquad ((u + 1) / (2 * c))
      rw [← hv0, mul_zero, add_zero] at hqr
      have hsimp : (2 * ((u + 1) / (2 * c))) * c = u + 1 := by field_simp [hc_pos.ne']
      linarith
    · have hqr := hquad (c / v)
      have hsimp : u - (2 * (c / v)) * c + (c / v) ^ 2 * v = u - c ^ 2 / v := by
        field_simp [hv_pos.ne']; ring
      rw [hsimp] at hqr
      have hmul : c ^ 2 ≤ u * v := (div_le_iff₀ hv_pos).mp (by linarith)
      calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc_nn).symm
        _ ≤ Real.sqrt (u * v) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt u * Real.sqrt v := Real.sqrt_mul hu_nn v
  have hcs_g : ymExpect4D G_sc s_t 1 (cube4 M) g_ind ≤ S_η := by
    simpa only [one_mul, hexp_one, Real.sqrt_one, hg_sq] using
      hcs_nn aestronglyMeasurable_const hg_m (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hg_nn hg_b
  have hcs_Ψg : ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ| * g_ind W) ≤ S_Ψ *
      S_η := by
    simpa only [sq_abs, hg_sq] using
      hcs_nn hΨm_c.abs.aestronglyMeasurable hg_m (fun _ ↦ abs_nonneg _) hΨ_2 hg_nn hg_b
  have hcs_Ψ1 : ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ|) ≤ S_Ψ := by
    simpa only [mul_one, sq_abs, hexp_one, Real.sqrt_one] using
      hcs_nn hΨm_c.abs.aestronglyMeasurable aestronglyMeasurable_const
        (fun _ ↦ abs_nonneg _) hΨ_2 (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  have hSΨ_le : S_Ψ ≤ 2 * B_Ψ := by
    have hsq_le : ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Ψ U - mΨ) ^ 2) ≤ (2 *
        B_Ψ) ^ 2 := by
      unfold ymExpect4D; rw [div_le_iff₀ hZ_pos]
      have hi1 := hint_wt (fun U ↦ (Ψ U - mΨ) ^ 2) (hΨm_c.pow 2).aestronglyMeasurable
        (Bh := (2 * B_Ψ) ^ 2) fun W ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_2 W) 2
      have hi2 := hint_wt (fun _ ↦ (2 * B_Ψ) ^ 2) aestronglyMeasurable_const
        (Bh := (2 * B_Ψ) ^ 2) fun _ ↦ by rw [abs_of_nonneg (sq_nonneg _)]
      calc ∫ W, wilsonBoltzmann4D s_t 1 W * (Ψ W - mΨ) ^ 2 ∂(linkHaar4D G_sc (cube4 M))
          ≤ ∫ W, wilsonBoltzmann4D s_t 1 W * (2 * B_Ψ) ^ 2 ∂(linkHaar4D G_sc (cube4 M)) :=
            integral_mono hi1 hi2 fun W ↦ mul_le_mul_of_nonneg_left
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_2 W) 2)
              (Real.exp_pos _).le
        _ = (2 * B_Ψ) ^ 2 * wilsonPartition4D G_sc s_t 1 (cube4 M) := by
            rw [integral_mul_const, mul_comm]; rfl
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  have hmY_shift : |mY - κ₀| ≤ K_R * S_η + 2 * B_Y * tailProb := by
    have hκ0_c : Continuous (fun W : Link4D (cube4 M) → G_sc ↦ κ_Y W - κ₀) :=
      hκ_cont.sub continuous_const
    have hmean_sub : mY - κ₀ = ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ κ_Y W - κ₀) := by
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_t_c 1 (cube4 M)
          (F := κ_Y) (F' := fun _ ↦ κ₀) hκ_cont continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_t_c 1 (cube4 M) κ₀,
        ← hmY_eq_κ]
    rw [hmean_sub]
    have hi_sub := hint_wt (fun W ↦ κ_Y W - κ₀) hκ0_c.aestronglyMeasurable hΔ_all_b
    have hi_g := hint_wt g_ind hg_m (Bh := η_col W_η) fun W ↦ by
      rw [abs_of_nonneg (hg_nn W)]; exact hg_b W
    have hi_c := hint_wt (G_spᶜ.indicator fun _ ↦ (1 : ℝ))
      (aestronglyMeasurable_const.indicator hG_meas.compl) (Bh := 1) fun W ↦ by
        rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W)]
        by_cases hW : W ∈ G_spᶜ <;> simp [hW]
    have hpt_κ : ∀ W, |κ_Y W - κ₀| ≤
        K_R * g_ind W + (2 * B_Y) * G_spᶜ.indicator (fun _ ↦ (1 : ℝ)) W := fun W ↦ by
      by_cases hW : W ∈ G_sp
      · have hnc : W ∉ G_spᶜ := fun hc ↦ hc hW
        simp only [g_ind, Set.indicator_of_mem hW, Set.indicator_of_notMem hnc, mul_zero, add_zero]
        exact hΔ_good_b W hW
      · have hc : W ∈ G_spᶜ := hW
        simp only [g_ind, Set.indicator_of_notMem hW, Set.indicator_of_mem hc, mul_zero, zero_add,
          mul_one]
        exact hΔ_all_b W
    have hexp_le : |ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ κ_Y W - κ₀)| ≤
        K_R * ymExpect4D G_sc s_t 1 (cube4 M) g_ind + 2 * B_Y * tailProb := by
      dsimp only [tailProb]; unfold ymExpect4D; dsimp only
      rw [abs_div, abs_of_pos hZ_pos]
      have hi_sum1 : Integrable (fun W ↦ K_R * (wilsonBoltzmann4D s_t 1 W * g_ind W) +
          (2 * B_Y) * (wilsonBoltzmann4D s_t 1 W * G_spᶜ.indicator (fun _ ↦ (1 : ℝ)) W))
          (linkHaar4D G_sc (cube4 M)) := (hi_g.const_mul K_R).add (hi_c.const_mul (2 * B_Y))
      have hnum := ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        (integral_mono hi_sub.norm hi_sum1 fun W ↦ by
          change ‖wilsonBoltzmann4D s_t 1 W * (κ_Y W - κ₀)‖ ≤
            K_R * (wilsonBoltzmann4D s_t 1 W * g_ind W) +
              (2 * B_Y) * (wilsonBoltzmann4D s_t 1 W * G_spᶜ.indicator (fun _ ↦ (1 : ℝ)) W)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos W)]
          linarith [mul_le_mul_of_nonneg_left (hpt_κ W) (hw_pos W).le])
      have hdiv := div_le_div_of_nonneg_right hnum hZ_pos.le
      rw [integral_add (hi_g.const_mul K_R) (hi_c.const_mul (2 * B_Y)),
        integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc] at hdiv
      exact hdiv
    exact hexp_le.trans (add_le_add (mul_le_mul_of_nonneg_left hcs_g hKR_nn) le_rfl)
  have hpt_major : ∀ W : Link4D (cube4 M) → G_sc,
      |G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
          ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W| ≤
        K_R * (|Ψ W - mΨ| * g_ind W) + |mY - κ₀| * |Ψ W - mΨ| := by
    intro W; rw [hκ_sub W]
    by_cases hW : W ∈ G_sp
    · simp only [g_ind, Set.indicator_of_mem hW, abs_mul]
      have hsplit_κ : |κ_Y W - mY| ≤ K_R * η_col W + |mY - κ₀| := by
        have heq : κ_Y W - mY = (κ_Y W - κ₀) - (mY - κ₀) := by ring
        rw [heq]; exact (abs_sub _ _).trans (add_le_add (hΔ_good_b W hW) le_rfl)
      calc |Ψ W - mΨ| * |κ_Y W - mY|
          ≤ |Ψ W - mΨ| * (K_R * η_col W + |mY - κ₀|) :=
            mul_le_mul_of_nonneg_left hsplit_κ (abs_nonneg _)
        _ = K_R * (|Ψ W - mΨ| * η_col W) + |mY - κ₀| * |Ψ W - mΨ| := by ring
    · simp only [g_ind, Set.indicator_of_notMem hW, zero_mul, abs_zero]; positivity
  have hi_lhs : Integrable (fun W ↦ wilsonBoltzmann4D s_t 1 W *
        (G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
          ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W))
      (linkHaar4D G_sc (cube4 M)) :=
    hint_wt _ ((hΨm_c.aestronglyMeasurable.indicator hG_meas).mul
      (continuous_ballCondExpect G_sc hs_t_c 1 M R p.1 hYm_c).2.aestronglyMeasurable)
      (Bh := (2 * B_Ψ) * (2 * B_Y)) fun W ↦ by
        rw [hκ_sub W, abs_mul]
        have h1 : |G_sp.indicator (fun V ↦ Ψ V - mΨ) W| ≤ 2 * B_Ψ := by
          by_cases hW : W ∈ G_sp
          · rw [Set.indicator_of_mem hW]; exact hΨ_2 W
          · rw [Set.indicator_of_notMem hW, abs_zero]; positivity
        have h2 : |κ_Y W - mY| ≤ 2 * B_Y := by
          calc |κ_Y W - mY| ≤ |κ_Y W| + |mY| := abs_sub _ _
            _ ≤ B_Y + B_Y := add_le_add (hκ_b W) hmY_b_init
            _ = 2 * B_Y := by ring
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hi_Ψg := hint_wt (fun W ↦ |Ψ W - mΨ| * g_ind W)
    (hΨm_c.abs.aestronglyMeasurable.mul hg_m)
    (Bh := (2 * B_Ψ) * η_col W_η) fun W ↦ by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_nn W))]
      exact mul_le_mul (hΨ_2 W) (hg_b W) (hg_nn W) (by positivity)
  have hi_Ψ1 := hint_wt (fun W ↦ |Ψ W - mΨ|)
    hΨm_c.abs.aestronglyMeasurable (Bh := 2 * B_Ψ) fun W ↦ by rw [abs_abs]; exact hΨ_2 W
  have hexp_lhs : |ymExpect4D G_sc s_t 1 (cube4 M)
        (fun W ↦ G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
          ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W)| ≤
      K_R * ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ| * g_ind W) +
        |mY - κ₀| * ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ|) := by
    unfold ymExpect4D; dsimp only; rw [abs_div, abs_of_pos hZ_pos]
    have hi_sum2 : Integrable
        (fun W ↦ K_R * (wilsonBoltzmann4D s_t 1 W * (|Ψ W - mΨ| * g_ind W)) +
          |mY - κ₀| * (wilsonBoltzmann4D s_t 1 W * |Ψ W - mΨ|))
        (linkHaar4D G_sc (cube4 M)) :=
      (hi_Ψg.const_mul K_R).add (hi_Ψ1.const_mul |mY - κ₀|)
    have hnum := ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (integral_mono hi_lhs.norm hi_sum2 fun W ↦ by
        change ‖wilsonBoltzmann4D s_t 1 W * _‖ ≤
          K_R * (wilsonBoltzmann4D s_t 1 W * (|Ψ W - mΨ| * g_ind W)) +
            |mY - κ₀| * (wilsonBoltzmann4D s_t 1 W * |Ψ W - mΨ|)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos W)]
        linarith [mul_le_mul_of_nonneg_left (hpt_major W) (hw_pos W).le])
    have hdiv := div_le_div_of_nonneg_right hnum hZ_pos.le
    rw [integral_add (hi_Ψg.const_mul K_R) (hi_Ψ1.const_mul |mY - κ₀|),
      integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc] at hdiv
    exact hdiv
  have hΨ1_nn : 0 ≤ ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ|) :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hZ_pos.le
  have hSη_nn : 0 ≤ S_η := Real.sqrt_nonneg _
  have htail_nn : 0 ≤ tailProb :=
    div_nonneg (integral_nonneg fun W ↦ mul_nonneg (hw_pos W).le
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W)) hZ_pos.le
  have h2BYt_nn : 0 ≤ 2 * B_Y * tailProb :=
    mul_nonneg (mul_nonneg zero_le_two hBY_nn) htail_nn
  calc |ymExpect4D G_sc s_t 1 (cube4 M)
          (fun W ↦ G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
            ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W)|
      ≤ K_R * (S_Ψ * S_η) + (K_R * S_η + 2 * B_Y * tailProb) * S_Ψ :=
        hexp_lhs.trans (add_le_add (mul_le_mul_of_nonneg_left hcs_Ψg hKR_nn)
          (mul_le_mul hmY_shift hcs_Ψ1 hΨ1_nn (add_nonneg (mul_nonneg hKR_nn hSη_nn) h2BYt_nn)))
    _ = 2 * S_Ψ * (K_R * S_η) + (2 * B_Y * tailProb) * S_Ψ := by ring
    _ ≤ 2 * S_Ψ * (K_R * S_η) + (2 * B_Y * tailProb) * (2 * B_Ψ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hSΨ_le h2BYt_nn)
    _ = 2 * S_Ψ * (K_R * S_η) + 4 * B_Ψ * B_Y * tailProb := by ring

/-- Explicit sup-norm envelope for `cubeQuarticDefectField F_sc L π_G a z`. -/
def cubeQuarticSupBound
    {G_sc G : Type} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (a : ℝ) : ℝ :=
  |a|⁻¹ ^ 4 * (2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹)

private lemma torusInfDist_cubeShiftSite_le_one_spqv {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (ε : Fin 4 → Bool) :
    torusInfDist M x (cubeShiftSite x ε) ≤ 1 := by
  have hval1 : (1 : ZMod M).val ≤ 1 := by
    by_cases hne : M = 1
    · subst hne; have hlt := ZMod.val_lt (1 : ZMod 1); omega
    · have : Fact (1 < M) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne M, hne⟩⟩
      rw [ZMod.val_one]
  unfold torusInfDist
  refine Finset.sup_le fun ν _ ↦ ?_
  let u : ZMod M := x ν
  change torusCoordDist M u (u + if ε ν then 1 else 0) ≤ 1
  unfold torusCoordDist
  cases ε ν
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_self, ZMod.val_zero, min_self,
      zero_le]
  · simp only [↓reduceIte]
    have hsub : u + 1 - u = (1 : ZMod M) := by ring
    exact (min_le_right _ _).trans (by rw [hsub]; exact hval1)

private lemma shiftSite4D_cubeShiftSite_eq_spqv {M : ℕ}
    (x : Site4D (cube4 M)) (ε : Fin 4 → Bool) {μ : Fin 4} (hμ : ε μ = false) :
    shiftSite4D (cubeShiftSite x ε) μ = cubeShiftSite x (Function.update ε μ true) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν; simp [shiftSite4D, cubeShiftSite, hμ]
  · simp [shiftSite4D, cubeShiftSite, hν]

/-- **`SPQV3a` (`separated_cubeQuarticDefect_expect_collar_and_peierls_bound` — zero open
    hypotheses):**
    Replaces coincident-point `plaqQuarticDefectVar` Cauchy–Schwarz on separated insertions by
    `t = 0` `(2 * R + 1)`-ball conditioning + `SCHF3a` Peierls bad-event suppression! -/
theorem separated_cubeQuarticDefect_expect_collar_and_peierls_bound
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (ε₀ β_sc a : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (z : Site4D (cube4 M))
    {Ψ : (Link4D (cube4 M) → G_sc) → ℝ} (hΨ_c : Continuous Ψ)
    (hΨ_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → U₁ e = U₂ e) → Ψ U₁ = Ψ U₂)
    {B_Ψ : ℝ} (hBΨ_nn : 0 ≤ B_Ψ) (hΨ_b : ∀ U, |Ψ U| ≤ B_Ψ)
    {η_qcol : (Link4D (cube4 M) → G_sc) → ℝ}
    (hη_c : Continuous η_qcol) (hη_nn : ∀ W, 0 ≤ η_qcol W)
    (hqcol_b : ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
            (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_sc M R z u_in +
              ballCollarAction F_sc.wilsonPlaq β_sc M R z (fun _ ↦ 1) u_in)
            (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_sc M R z u_in +
              ballCollarAction F_sc.wilsonPlaq β_sc M R z W u_in)
            (fun u_in ↦ cubeQuarticDefectField F_sc L π_G a z
              (patchBallLinks M R z u_in (fun _ ↦ 1)))
            (fun u_in ↦ β_sc *
              (F_sc.wilsonPlaq (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
                F_sc.wilsonPlaq (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q)))
            τ| ≤ η_qcol W) :
    |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ Ψ U *
          (cubeQuarticDefectField F_sc L π_G a z U -
            fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
              (cubeQuarticDefectField F_sc L π_G a)))| ≤
      2 * Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          (fun U ↦ (Ψ U - ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Ψ) ^ 2)) *
        (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
          Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) z).indicator
              (fun W ↦ (η_qcol W) ^ 2)))) +
      8 * B_Ψ * cubeQuarticSupBound F_sc L a *
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) z)ᶜ.indicator fun _ ↦
              (1 : ℝ)) := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_c : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_c : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  let Y : (Link4D (cube4 M) → G_sc) → ℝ := cubeQuarticDefectField F_sc L π_G a z
  have hY_c : Continuous Y := by
    dsimp only [Y]; unfold cubeQuarticDefectField
    refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ ?_)
    exact (continuous_const.mul (continuous_const.sub
      ((hsP_c.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((hsF_c.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
  have hY_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) → Y U₁ = Y U₂ := by
    intro U₁ U₂ hU
    dsimp only [Y]; unfold cubeQuarticDefectField
    congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hhol_eq : plaquetteHolonomy4D U₁ (cubeShiftSite z f.1.1, f.1.2) =
        plaquetteHolonomy4D U₂ (cubeShiftSite z f.1.1, f.1.2) := by
      unfold plaquetteHolonomy4D; dsimp only
      have hy : ballLinkPred M R z (cubeShiftSite z f.1.1, f.1.2.1.1) :=
        (torusInfDist_cubeShiftSite_le_one_spqv z f.1.1).trans hR1
      have hy' : ballLinkPred M R z (cubeShiftSite z f.1.1, f.1.2.1.2) := hy
      have ha : ballLinkPred M R z (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.1, f.1.2.1.2) := by
        change torusInfDist M z (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.1) ≤ R
        rw [shiftSite4D_cubeShiftSite_eq_spqv z f.1.1 f.2.1]
        exact (torusInfDist_cubeShiftSite_le_one_spqv z _).trans hR1
      have hb : ballLinkPred M R z (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.2, f.1.2.1.1) := by
        change torusInfDist M z (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.2) ≤ R
        rw [shiftSite4D_cubeShiftSite_eq_spqv z f.1.1 f.2.2]
        exact (torusInfDist_cubeShiftSite_le_one_spqv z _).trans hR1
      rw [hU _ hy, hU _ ha, hU _ hb, hU _ hy']
    rw [hhol_eq]
  set B_D : ℝ := cubeQuarticSupBound F_sc L a
  have hBD_nn : 0 ≤ B_D := by
    dsimp only [B_D]; unfold cubeQuarticSupBound
    have := killingRatio_pos L; have := F_sc.hc_R_pos
    have := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    positivity
  have hY_b : ∀ U, |Y U| ≤ B_D := fun U ↦ by
    dsimp only [Y]; unfold cubeQuarticDefectField
    rw [abs_mul, abs_neg, abs_div, abs_pow, abs_inv, show |(24 : ℝ)| = 24 by norm_num]
    have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
    have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
    have hkL_pos : 0 < killingRatio L := killingRatio_pos L
    have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
    have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
      (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    set C_term : ℝ := 2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L *
        (F_sc.c_R)⁻¹
    have hsum_le : |∑ f : CubeFace4D,
          ((killingRatio L)⁻¹ *
              (1 - L.carrier.wilsonPlaq
                (π_G (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2))) / (L.repDim : ℝ)) -
            killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ *
              (1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2)) /
                (d_sc : ℝ))))| ≤ 24 * C_term := by
      calc |∑ f : CubeFace4D, _|
          ≤ ∑ f : CubeFace4D, C_term := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
            set u := plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2)
            have hG_abs : |L.carrier.wilsonPlaq (π_G u)| ≤ (L.repDim : ℝ) :=
              abs_charPlaq_le_dim G L.carrier.rep (π_G u)
            have hF_abs : |F_sc.wilsonPlaq u| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1 u
            have hG_div : |1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)| ≤ 2 := by
              have h1 := neg_le_of_abs_le hG_abs; have h2 := le_of_abs_le hG_abs
              have hd1 : -(1 : ℝ) ≤ L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ) := by
                rw [le_div_iff₀ hd_G_pos]; linarith
              have hd2 := (div_le_one hd_G_pos).mpr h2
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hF_div : |1 - F_sc.wilsonPlaq u / (d_sc : ℝ)| ≤ 2 := by
              have h1 := neg_le_of_abs_le hF_abs; have h2 := le_of_abs_le hF_abs
              have hd1 : -(1 : ℝ) ≤ F_sc.wilsonPlaq u / (d_sc : ℝ) := by
                rw [le_div_iff₀ hd_sc_pos]; linarith
              have hd2 := (div_le_one hd_sc_pos).mpr h2
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have htri := abs_sub
              ((killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)))
              (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u /
                  (d_sc : ℝ))))
            rw [abs_mul, abs_of_pos (inv_pos.mpr hkL_pos), abs_mul, abs_of_pos hamp_pos,
              abs_mul, abs_of_pos (inv_pos.mpr hcR_pos)] at htri
            have hm1 := mul_le_mul_of_nonneg_left hG_div (inv_pos.mpr hkL_pos).le
            have hm2 := mul_le_mul_of_nonneg_left hF_div (mul_pos hamp_pos (inv_pos.mpr hcR_pos)).le
            dsimp only [C_term]; linarith
        _ = 24 * C_term := by rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; norm_num
    calc |a|⁻¹ ^ 4 / 24 * |∑ f : CubeFace4D, _|
        ≤ |a|⁻¹ ^ 4 / 24 * (24 * C_term) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B_D := by dsimp only [B_D, C_term]; unfold cubeQuarticSupBound; ring
  -- Shift-invariance of `fieldMean` on `cubeQuarticDefectField`
  have hmY_eq : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Y =
      fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (cubeQuarticDefectField F_sc L π_G a) := by
    unfold fieldMean
    rw [← Aperanton.Peristrophe.ymExpect4D_shiftConfig F_sc.wilsonPlaq β_sc z Y]
    refine congrArg (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)) (funext fun U ↦ ?_)
    dsimp only [Y]; unfold cubeQuarticDefectField
    congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hsite : cubeShiftSite z f.1.1 = cubeShiftSite (0 : Site4D (cube4 M)) f.1.1 + z := by
      rw [← cubeShiftSite_add, zero_add]
    rw [hsite, plaquetteHolonomy4D_shiftConfig]
  -- Mean-zero centering: `E[Ψ * (Y - mY)] = E[(Ψ - mΨ) * (Y - mY)]`
  set mΨ := ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Ψ
  set mY := ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Y
  have hcov_eq : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ Ψ U * (Y U - mY)) =
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ (Ψ U - mΨ) * (Y U - mY)) := by
    have hYm_c : Continuous (fun U ↦ Y U - mY) := hY_c.sub continuous_const
    have hYm_mean0 : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ Y U - mY) = 0 := by
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_c β_sc (cube4 M)
          (F := Y) (F' := fun _ ↦ mY) hY_c continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_c β_sc (cube4 M) mY, sub_self]
    have hpt : (fun U ↦ (Ψ U - mΨ) * (Y U - mY)) =
        fun U ↦ Ψ U * (Y U - mY) - mΨ * (Y U - mY) := by funext U; ring
    have h1_c : Continuous (fun U ↦ Ψ U * (Y U - mY)) := hΨ_c.mul hYm_c
    have h2_c : Continuous (fun U ↦ mΨ * (Y U - mY)) := continuous_const.mul hYm_c
    rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_c β_sc (cube4 M)
      (F := fun U ↦ Ψ U * (Y U - mY)) (F' := fun U ↦ mΨ * (Y U - mY)) h1_c h2_c,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, hYm_mean0, mul_zero, sub_zero]
  rw [← hmY_eq, hcov_eq]
  -- Split `(Ψ - mΨ) * (Y - mY)` onto `G_sp` and `G_spᶜ`
  let p_z : Plaquette4D (cube4 M) := (z, ⟨(0, 1), lt01⟩)
  let G_sp := shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) z
  have hG_meas : MeasurableSet G_sp :=
    ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1 (R + 2) z).2.1
  have hs0_eq : duhamelBridgePlaq F_sc.wilsonPlaq F_sc.wilsonPlaq β_sc β_sc 0 =
      fun u ↦ β_sc * F_sc.wilsonPlaq u := by
    funext u; unfold duhamelBridgePlaq; ring
  -- Relate `ymExpect4D G_sc F_sc.wilsonPlaq β_sc` to `duhamelActionExpect ... 0`
  have hduh0 : ∀ (f : (Link4D (cube4 M) → G_sc) → ℝ),
      duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D F_sc.wilsonPlaq β_sc) (wilsonAction4D F_sc.wilsonPlaq β_sc) f 0 =
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) f := fun f ↦ by
    unfold duhamelActionExpect duhamelActionPartition ymExpect4D wilsonPartition4D wilsonBoltzmann4D
    simp only [sub_zero, one_mul, zero_mul, add_zero]
  have hbulk_eq : ∀ u_in,
      ballBulkAction (duhamelBridgePlaq F_sc.wilsonPlaq F_sc.wilsonPlaq β_sc β_sc 0)
        1 M R p_z.1 u_in =
      ballBulkAction F_sc.wilsonPlaq β_sc M R z u_in := fun u_in ↦ by
    change ballBulkAction (duhamelBridgePlaq F_sc.wilsonPlaq F_sc.wilsonPlaq β_sc β_sc 0)
        1 M R z u_in = _
    rw [hs0_eq]; unfold ballBulkAction; simp only [one_mul, Finset.mul_sum]
  have hcol_eq : ∀ W u_in,
      ballCollarAction (duhamelBridgePlaq F_sc.wilsonPlaq F_sc.wilsonPlaq β_sc β_sc 0)
        1 M R p_z.1 W u_in =
      ballCollarAction F_sc.wilsonPlaq β_sc M R z W u_in := fun W u_in ↦ by
    change ballCollarAction (duhamelBridgePlaq F_sc.wilsonPlaq F_sc.wilsonPlaq β_sc β_sc 0)
        1 M R z W u_in = _
    rw [hs0_eq]; unfold ballCollarAction; simp only [one_mul, Finset.mul_sum]
  have hgood_le := shiftedSpanningCutSet_collar_split_of_le F_sc ε₀ hsF_c hsF_c β_sc β_sc 0
    hR1 le_rfl p_z hΨ_c hY_c hΨ_ext hY_loc hBΨ_nn hBD_nn hΨ_b hY_b hη_c hη_nn
    (fun W hW τ hτ q hq ↦ by
      have hqb := hqcol_b W hW τ hτ q hq
      have hdiff_eq : (fun u_in ↦ 1 *
            (duhamelBridgePlaq F_sc.wilsonPlaq F_sc.wilsonPlaq β_sc β_sc 0
              (plaquetteHolonomy4D (patchBallLinks M R p_z.1 u_in W) q) -
            duhamelBridgePlaq F_sc.wilsonPlaq F_sc.wilsonPlaq β_sc β_sc 0
              (plaquetteHolonomy4D (patchBallLinks M R p_z.1 u_in (fun _ ↦ 1)) q))) =
          fun u_in ↦ β_sc *
            (F_sc.wilsonPlaq (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              F_sc.wilsonPlaq (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦
                  1)) q)) := by
        funext u_in; rw [hs0_eq]; dsimp only [p_z]; ring
      simp_rw [hbulk_eq, hcol_eq, hdiff_eq]
      exact hqb)
  simp_rw [hduh0] at hgood_le
  -- Bound bad-event piece `|E[G_spᶜ.indicator ((Ψ - mΨ) * (Y - mY))]| ≤ 4 * B_Ψ * B_D *
  -- P(G_spᶜ)`
  have hw_sc_pos : ∀ W : Link4D (cube4 M) → G_sc,
      0 < wilsonBoltzmann4D F_sc.wilsonPlaq β_sc W := fun _ ↦ Real.exp_pos _
  have hZ_pos := wilsonPartition4D_pos G_sc hsF_c β_sc (cube4 M)
  have hB_wt := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hsF_c β_sc
  obtain ⟨W_w, _, hWw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_wt.abs.continuousOn
  have hint : ∀ (h : (Link4D (cube4 M) → G_sc) → ℝ),
      AEStronglyMeasurable h (linkHaar4D G_sc (cube4 M)) →
      ∀ {Bh : ℝ}, (∀ W, |h W| ≤ Bh) →
      Integrable (fun W ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_sc W * h W)
        (linkHaar4D G_sc (cube4 M)) := by
    intro h hh_m Bh hh_b
    refine (integrable_const (|wilsonBoltzmann4D F_sc.wilsonPlaq β_sc W_w| * max 0 Bh)).mono'
      (hB_wt.aestronglyMeasurable.mul hh_m) (Eventually.of_forall fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hWw (Set.mem_univ W))
      ((hh_b W).trans (le_max_right 0 Bh)) (abs_nonneg _) (abs_nonneg _)
  have hmΨ_b : |mΨ| ≤ B_Ψ := by
    dsimp only [mΨ]; unfold ymExpect4D; rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hi1 := hint Ψ hΨ_c.aestronglyMeasurable hΨ_b
    have hi2 := hint (fun _ ↦ B_Ψ) aestronglyMeasurable_const
      (Bh := B_Ψ) fun _ ↦ by rw [abs_of_nonneg hBΨ_nn]
    calc |∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc W * Ψ W ∂(linkHaar4D G_sc (cube4 M))|
        ≤ ∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc W *
            B_Ψ ∂(linkHaar4D G_sc (cube4 M)) :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
            (integral_mono hi1.norm hi2 fun W ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_sc_pos W)]
              exact mul_le_mul_of_nonneg_left (hΨ_b W) (hw_sc_pos W).le)
      _ = B_Ψ * wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) := by
          rw [integral_mul_const, mul_comm]; rfl
  have hmY_b : |mY| ≤ B_D := by
    dsimp only [mY]; unfold ymExpect4D; rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hi1 := hint Y hY_c.aestronglyMeasurable hY_b
    have hi2 := hint (fun _ ↦ B_D) aestronglyMeasurable_const
      (Bh := B_D) fun _ ↦ by rw [abs_of_nonneg hBD_nn]
    calc |∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc W * Y W ∂(linkHaar4D G_sc (cube4 M))|
        ≤ ∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc W * B_D ∂(linkHaar4D G_sc (cube4 M)) :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
            (integral_mono hi1.norm hi2 fun W ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_sc_pos W)]
              exact mul_le_mul_of_nonneg_left (hY_b W) (hw_sc_pos W).le)
      _ = B_D * wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) := by
          rw [integral_mul_const, mul_comm]; rfl
  let prod_obs : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦ (Ψ U - mΨ) * (Y U - mY)
  have hprod_c : Continuous prod_obs :=
    (hΨ_c.sub continuous_const).mul (hY_c.sub continuous_const)
  have hprod_b : ∀ U, |prod_obs U| ≤ 4 * B_Ψ * B_D := fun U ↦ by
    dsimp only [prod_obs]; rw [abs_mul]
    have h1 : |Ψ U - mΨ| ≤ 2 * B_Ψ := (abs_sub _ _).trans (by linarith [hΨ_b U])
    have h2 : |Y U - mY| ≤ 2 * B_D := (abs_sub _ _).trans (by linarith [hY_b U])
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hi_g := hint (G_sp.indicator prod_obs)
    (hprod_c.aestronglyMeasurable.indicator hG_meas) (Bh := 4 * B_Ψ * B_D) fun U ↦ by
      by_cases hU : U ∈ G_sp
      · rw [Set.indicator_of_mem hU]; exact hprod_b U
      · rw [Set.indicator_of_notMem hU, abs_zero]; positivity
  have hi_b := hint (G_spᶜ.indicator prod_obs)
    (hprod_c.aestronglyMeasurable.indicator hG_meas.compl) (Bh := 4 * B_Ψ * B_D) fun U ↦ by
      by_cases hU : U ∈ G_spᶜ
      · rw [Set.indicator_of_mem hU]; exact hprod_b U
      · rw [Set.indicator_of_notMem hU, abs_zero]; positivity
  have hi_ind := hint (G_spᶜ.indicator fun _ ↦ (1 : ℝ))
    (aestronglyMeasurable_const.indicator hG_meas.compl) (Bh := 1) fun U ↦ by
      by_cases hU : U ∈ G_spᶜ <;> simp [hU]
  have hsplit_sum : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) prod_obs =
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_sp.indicator prod_obs) +
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_spᶜ.indicator prod_obs) := by
    unfold ymExpect4D
    have hpt_s : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * prod_obs U) =
        fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * G_sp.indicator prod_obs U +
          wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * G_spᶜ.indicator prod_obs U := by
      funext U
      by_cases hU : U ∈ G_sp
      · have hnc : U ∉ G_spᶜ := fun hc ↦ hc hU
        simp [hU, hnc]
      · have hc : U ∈ G_spᶜ := hU
        simp [hU, hc]
    rw [hpt_s, integral_add hi_g hi_b, add_div]
  have hbad_le : |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_spᶜ.indicator prod_obs)| ≤
      4 * B_Ψ * B_D *
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_spᶜ.indicator fun _ ↦
            (1 : ℝ)) := by
    unfold ymExpect4D; rw [abs_div, abs_of_pos hZ_pos]
    have hnum := ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (integral_mono hi_b.norm (hi_ind.const_mul (4 * B_Ψ * B_D)) fun U ↦ by
        change ‖wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * G_spᶜ.indicator prod_obs U‖ ≤
          4 * B_Ψ * B_D * (wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            G_spᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_sc_pos U)]
        by_cases hU : U ∈ G_spᶜ
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, mul_one]
          have hm := mul_le_mul_of_nonneg_left (hprod_b U) (hw_sc_pos U).le
          linarith
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, abs_zero, mul_zero,
            mul_zero])
    have hdiv := div_le_div_of_nonneg_right hnum hZ_pos.le
    rwa [integral_const_mul, mul_div_assoc] at hdiv
  calc |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) prod_obs|
      ≤ |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_sp.indicator prod_obs)| +
          |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_spᶜ.indicator prod_obs)| := by
        rw [hsplit_sum]; exact abs_add_le _ _
    _ ≤ (2 * Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦ (Ψ U - mΨ) ^ 2)) *
          (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              (G_sp.indicator fun W ↦ (η_qcol W) ^ 2))) +
        4 * B_Ψ * B_D *
          ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_spᶜ.indicator fun _ ↦ (1 : ℝ))) +
        4 * B_Ψ * B_D *
          ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (G_spᶜ.indicator fun _ ↦ (1 : ℝ)) :=
        add_le_add hgood_le hbad_le
    _ = _ := by ring

private def collarOnlyCoreAt
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (_hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf ε₀ : ℝ) : Prop :=
    ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ((∃ z : π_G.ker, z ≠ 1) →
        ∃ L_box : ℕ,
          ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
                  twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                      (6 * (L_box : ℝ) ^ 4 *
                        (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                        Real.exp (-(superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m *
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype / 2))))) ∧
      (∃ (ε_col1 ε_near1 : ℕ → ℝ),
        (∀ m : ℕ, 0 ≤ ε_col1 m) ∧ (∀ m : ℕ, 0 ≤ ε_near1 m) ∧
        Tendsto ε_col1 atTop (𝓝 0) ∧ Tendsto ε_near1 atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
            4 ≤ plaqMinSiteDist (twoLoopTorusSide M₁ K m)
              (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p →
            ∃ η_col : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
              Continuous η_col ∧ (∀ W, 0 ≤ η_col W) ∧
              (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                  (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p)) p.1,
                ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m)
                  (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2) p.1,
                  |duhamelActionCovPair
                    (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m)
                      (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                        (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2)
                      p.1)
                    (fun u_in ↦
                      ballBulkAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                              2)
                        p.1 u_in +
                      ballCollarAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                              2)
                        p.1 (fun _ ↦ 1) u_in)
                    (fun u_in ↦
                      ballBulkAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                              2)
                        p.1 u_in +
                      ballCollarAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                              2)
                        p.1 W u_in)
                    (fun u_in ↦
                      @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D
                          (patchBallLinks (twoLoopTorusSide M₁ K m)
                            (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun _ : Fin 1 ↦
                                  (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                                2)
                            p.1 u_in (fun _ ↦ 1)) p))
                    (fun u_in ↦ 1 *
                      (duhamelBridgePlaq F_sc.wilsonPlaq
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (twoLoopBetaSchedule G L β_cross δβ m) t
                        (plaquetteHolonomy4D
                          (patchBallLinks (twoLoopTorusSide M₁ K m)
                            (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun _ : Fin 1 ↦
                                  (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                                2)
                            p.1 u_in W) q) -
                      duhamelBridgePlaq F_sc.wilsonPlaq
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (twoLoopBetaSchedule G L β_cross δβ m) t
                        (plaquetteHolonomy4D
                          (patchBallLinks (twoLoopTorusSide M₁ K m)
                            (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun _ : Fin 1 ↦
                                  (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                                2)
                            p.1 u_in (fun _ ↦ 1)) q))) τ| ≤ η_col W) ∧
              2 * Real.sqrt
                  (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (fun U ↦
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                          plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U -
                        duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                          (wilsonAction4D F_sc.wilsonPlaq
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                          (wilsonAction4D
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m))
                          (fun V ↦ canonicalCubeScale (killingRatio L)
                              (twoLoopSpacing ℓ_conf M₁) m *
                            plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 V) t) ^ 2) t) *
                (768 * ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2 + 2 :
                    ℕ) : ℝ) ^ 3 *
                  Real.sqrt
                    (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                          (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p))
                          p.1).indicator (fun W ↦ (η_col W) ^ 2)) t)) ≤
                ε_col1 m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p +
                        1 : ℕ) :
                    ℝ) ^ 6) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
            plaqMinSiteDist (twoLoopTorusSide M₁ K m)
              (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p < 4 →
            |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
              (wilsonAction4D F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
              (wilsonAction4D
                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule G L β_cross δβ m))
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p))
                  p.1).indicator (fun U ↦
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                    plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U -
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (fun V ↦
                        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                      plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 V) t) *
                (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                    (plaquetteHolonomy4D U p) -
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                      hπG_ker_fin.fintype L.carrier.wilsonPlaq
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D V p)) t))) t| ≤ ε_near1 m)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ (ε_col ε_near ε_qcol : ℕ → ℝ) (M_spec : ℝ),
          (∀ m : ℕ, 0 ≤ ε_col m) ∧ (∀ m : ℕ, 0 ≤ ε_near m) ∧ (∀ m : ℕ, 0 ≤
              ε_qcol m) ∧
          Tendsto ε_col atTop (𝓝 0) ∧ Tendsto ε_near atTop (𝓝 0) ∧
              Tendsto ε_qcol atTop (𝓝 0) ∧
          0 ≤ M_spec ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              4 ≤ plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p →
              ∃ η_col : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_col ∧ (∀ W, 0 ≤ η_col W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p)) p.1,
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1,
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 W u_in)
                      (fun u_in ↦
                        @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m)
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) p))
                      (fun u_in ↦ 1 *
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in W) q) -
                        duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) q))) τ| ≤ η_col W) ∧
                2 * Real.sqrt
                    (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun U ↦
                        ((∏ i : Fin n,
                            aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
                                m)
                              (fieldMean
                                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (superAlphaSchedule
                                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                      hπG_ker_fin.fintype)
                                    (twoLoopSpacing ℓ_conf M₁) m))
                                (twoLoopBetaSchedule G L β_cross δβ m)
                                (cube4 (twoLoopTorusSide M₁ K m))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                              (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                          duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                            (wilsonAction4D F_sc.wilsonPlaq
                              (killingCouplingRatio F_sc L *
                                  twoLoopBetaSchedule G L β_cross δβ m +
                                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                            (wilsonAction4D
                              (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                                L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                                (superAlphaSchedule
                                  (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype)
                                  (twoLoopSpacing ℓ_conf M₁) m))
                              (twoLoopBetaSchedule G L β_cross δβ m))
                            (fun V ↦ ∏ i : Fin n,
                              aff (canonicalCubeScale (killingRatio L)
                                  (twoLoopSpacing ℓ_conf M₁) m)
                                (fieldMean
                                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                    (twoLoopBetaSchedule G L β_cross δβ m)
                                    (superAlphaSchedule
                                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                        hπG_ker_fin.fintype)
                                      (twoLoopSpacing ℓ_conf M₁) m))
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) ^ 2) t) *
                  (768 * ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 +
                            2 : ℕ) : ℝ) ^ 3 *
                    Real.sqrt
                      (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                        (wilsonAction4D F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                        (wilsonAction4D
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m))
                        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                            (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                            p.1).indicator (fun W ↦ (η_col W) ^ 2)) t)) ≤
                  ε_col m /
                    ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p +
                            1 : ℕ) : ℝ) ^ 6) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p < 4 →
              |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                    p.1).indicator (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                        hπG_ker_fin.fintype L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D V p)) t))) t| ≤ ε_near m) ∧
            (∀ j : Fin n,
              |ymExpect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ ∏ i ∈ Finset.univ.erase j,
                  (if i.1 < j.1 then
                    aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U
                   else
                    faithfulRescaledCubeField F_sc
                      (killingAmplitudeRatio F_sc L *
                        canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U))| ≤ M_spec) ∧
            (∀ j : Fin n,
              ∃ η_qcol : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_qcol ∧ (∀ W, 0 ≤ η_qcol W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (2 ^ (m / 2) + 2)
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)),
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)),
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)))
                      (fun u_in ↦
                        ballBulkAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in +
                        ballCollarAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in +
                        ballCollarAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) W u_in)
                      (fun u_in ↦
                        cubeQuarticDefectField F_sc L π_G (twoLoopSpacing ℓ_conf M₁ m)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))
                          (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                            (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in (fun _ ↦ 1)))
                      (fun u_in ↦
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) *
                          (F_sc.wilsonPlaq (plaquetteHolonomy4D
                              (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in W) q) -
                            F_sc.wilsonPlaq (plaquetteHolonomy4D
                              (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))
                                u_in (fun _ ↦ 1)) q))) τ| ≤ η_qcol W) ∧
                2 * Real.sqrt
                    (ymExpect4D G_sc F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (fun U ↦
                        ((∏ i ∈ Finset.univ.erase j,
                            (if i.1 < j.1 then
                              aff (canonicalCubeScale (killingRatio L)
                                  (twoLoopSpacing ℓ_conf M₁) m)
                                (fieldMean
                                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                    (twoLoopBetaSchedule G L β_cross δβ m)
                                    (superAlphaSchedule
                                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                        hπG_ker_fin.fintype)
                                      (twoLoopSpacing ℓ_conf M₁) m))
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U
                             else
                              faithfulRescaledCubeField F_sc
                                (killingAmplitudeRatio F_sc L *
                                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                                (killingCouplingRatio F_sc L *
                                    twoLoopBetaSchedule G L β_cross δβ m +
                                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                (cube4 (twoLoopTorusSide M₁ K m))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)) -
                          ymExpect4D G_sc F_sc.wilsonPlaq
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (fun V ↦ ∏ i ∈ Finset.univ.erase j,
                              (if i.1 < j.1 then
                                aff (canonicalCubeScale (killingRatio L)
                                    (twoLoopSpacing ℓ_conf M₁) m)
                                  (fieldMean
                                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                      hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                      (twoLoopBetaSchedule G L β_cross δβ m)
                                      (superAlphaSchedule
                                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                          hπG_ker_fin.fintype)
                                        (twoLoopSpacing ℓ_conf M₁) m))
                                    (twoLoopBetaSchedule G L β_cross δβ m)
                                    (cube4 (twoLoopTorusSide M₁ K m))
                                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V
                               else
                                faithfulRescaledCubeField F_sc
                                  (killingAmplitudeRatio F_sc L *
                                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                                  (killingCouplingRatio F_sc L *
                                      twoLoopBetaSchedule G L β_cross δβ m +
                                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V))) ^ 2)) *
                  (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
                    Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                          (2 ^ (m / 2) + 2)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))).indicator
                        (fun W ↦ (η_qcol W) ^ 2)))) ≤ ε_qcol m)

/-- **Collar-Only Bridge-II Layer-3A Hypothesis (`CollarOnlyBridgeIIHyp`):**
    Retires **BOTH** coincident-point `plaqQuarticDefectVar → 0` (via `SPQV3a` separated `t = 0`
    `(2 * 2^(m/2) + 1)`-ball collar conditioning + unconditional `SCHF3a` Peierls tail) **AND**
    interpolated `t ∈ [0, 1]` bad-event tail premises `ε_tail1 / ε_tail` (discharged with `0`
    open
    hypotheses by `SPQV2b` at `spqvCutRadius m d = max (d / 2 + 2) (2 ^ (m / 2))` whenever
    `Function.Injective L.carrier.rep.ρ` and `π_G` is a finite central cover, covering all `10`
    central-quotient families!), using `§9CM.6`'s product collar bounds and separated `(n -
    1)`-point
    1st-moment correlation bounds (`0` one-site `L²` clauses). -/
def CollarOnlyBridgeIIHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    collarOnlyCoreAt F_sc L π_G π hπG_cont hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin ℓ_conf
        ε₀

private lemma near_le_div_pow6_spqv {d : ℕ} (hd_lt : d < 4) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ≤ (4096 * ε) / ((d + 1 : ℕ) : ℝ) ^ 6 := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hd_le4 : ((d + 1 : ℕ) : ℝ) ≤ 4 := by
    have hnat : d + 1 ≤ 4 := by omega
    exact_mod_cast hnat
  have hpow_le : ((d + 1 : ℕ) : ℝ) ^ 6 ≤ 4096 := by
    calc ((d + 1 : ℕ) : ℝ) ^ 6 ≤ (4 : ℝ) ^ 6 := pow_le_pow_left₀ hd1_pos.le hd_le4 6
      _ = 4096 := by norm_num
  rw [le_div_iff₀ (pow_pos hd1_pos 6)]
  have hm := mul_le_mul_of_nonneg_left hpow_le hε
  linarith

private lemma abs_aff_plaqCubeCellField_le_two_abs_spqv
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s_wt s : G_sc → ℝ} (hswt : Continuous s_wt) (hs : Continuous s)
    (hs_le1 : ∀ u : G_sc, |s u| ≤ s 1) (hs_1_pos : 0 < s 1)
    (Z β : ℝ) {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc) :
    |aff Z (fieldMean s_wt β (cube4 M) (plaqCubeCellField s)) (plaqCubeCellField s) x U| ≤
      2 * |Z| := by
  have hcell : ∀ (z : Site4D (cube4 M)) (V : Link4D (cube4 M) → G_sc),
      |plaqCubeCellField s z V| ≤ 1 :=
    fun z V ↦ abs_plaqCubeCellField_le s hs_le1 hs_1_pos z V
  have hmean : |fieldMean s_wt β (cube4 M) (plaqCubeCellField s)| ≤ 1 := by
    unfold fieldMean ymExpect4D
    have hZ_pos := wilsonPartition4D_pos G_sc hswt β (cube4 M)
    have hB_w := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hswt β
    have hi1 : Integrable (fun V ↦ wilsonBoltzmann4D s_wt β V * plaqCubeCellField s 0 V)
        (linkHaar4D G_sc (cube4 M)) :=
      (hB_w.mul (continuous_plaqCubeCellField hs 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun V ↦ wilsonBoltzmann4D s_wt β V) (linkHaar4D G_sc (cube4 M)) :=
      hB_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hw_pos : ∀ V : Link4D (cube4 M) → G_sc, 0 < wilsonBoltzmann4D s_wt β V :=
      fun _ ↦ Real.exp_pos _
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    calc |∫ V, wilsonBoltzmann4D s_wt β V *
            plaqCubeCellField s 0 V ∂(linkHaar4D G_sc (cube4 M))|
        ≤ ∫ V, wilsonBoltzmann4D s_wt β V ∂(linkHaar4D G_sc (cube4 M)) :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
            (integral_mono hi1.norm hi2 fun V ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos V)]
              exact mul_le_of_le_one_right (hw_pos V).le (hcell 0 V))
      _ = wilsonPartition4D G_sc s_wt β (cube4 M) := rfl
  unfold aff
  rw [abs_mul]
  calc |Z| * |plaqCubeCellField s x U - fieldMean s_wt β (cube4 M) (plaqCubeCellField s)|
      ≤ |Z| * (|plaqCubeCellField s x U| + |fieldMean s_wt β (cube4 M) (plaqCubeCellField s)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg Z)
    _ ≤ |Z| * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add (hcell x U) hmean) (abs_nonneg Z)
    _ = 2 * |Z| := by ring

private lemma quarticPeierlsTail_tendsto_zero_spqv
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun m : ℕ ↦
      8 * (2 * max |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m|
            |killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m|) ^ (k - 1) *
        cubeQuarticSupBound F_sc L (twoLoopSpacing ℓ_conf M₁ m) *
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
        Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))) atTop (𝓝 0) := by
  let a_lat := twoLoopSpacing ℓ_conf M₁
  set C_peierls : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hCp_pos : 0 < C_peierls := by
    dsimp only [C_peierls]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 100 / 81)
    positivity
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
    (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  let C_Zmax : ℝ := 2 * max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
    (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) + 1
  have hCZmax_pos : 0 < C_Zmax := by
    have hm_nn : 0 ≤ max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
        (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) :=
      le_max_of_le_left (by positivity)
    dsimp only [C_Zmax]; linarith
  let C_Dq : ℝ := (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4 *
    (2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹) + 1
  have hCDq_pos : 0 < C_Dq := by dsimp only [C_Dq]; positivity
  have hstr := stretchedExp_beats_dyadicPow_and_poly_spqv hκ_pos 0 (4 * k)
  let K_qt : ℝ := 8 * C_Zmax ^ (k - 1) * C_Dq * C_peierls
  have hmaj0 : Tendsto (fun m : ℕ ↦
      K_qt * (((m : ℝ) + 1) ^ 0 * ((2 : ℝ) ^ (4 * k)) ^ m *
        Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstr.const_mul K_qt
  let B_spec_sup : ℕ → ℝ := fun m ↦
    (2 * max |canonicalCubeScale (killingRatio L) a_lat m|
      |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m|) ^ (k - 1)
  have hDq_nn : ∀ m : ℕ, 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := fun m ↦ by
    unfold cubeQuarticSupBound; positivity
  refine squeeze_zero (fun m ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg zero_le_two
      (le_max_of_le_left (abs_nonneg _))) _)) (hDq_nn m)) hCp_pos.le) (Real.exp_pos _).le)
    (fun m ↦ ?_) hmaj0
  have ha_eq : a_lat m = (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := by
    dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
    push_cast; field_simp [hM1_pos.ne']
  have hB_le : B_spec_sup m ≤ C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m := by
    have h1 : 2 * max |canonicalCubeScale (killingRatio L) a_lat m|
        |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m| ≤
        C_Zmax * ((2 : ℝ) ^ 4) ^ m := by
      have hg1 : |canonicalCubeScale (killingRatio L) a_lat m| =
          ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4) * ((2 : ℝ) ^ 4) ^ m := by
        unfold canonicalCubeScale
        rw [ha_eq, mul_inv, inv_inv, mul_pow, abs_mul,
          abs_of_pos (inv_pos.mpr hkL_pos),
          abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
          abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul, mul_assoc]
      have hg2 : |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m| =
          (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) *
            ((2 : ℝ) ^ 4) ^ m := by
        unfold canonicalCubeScale
        rw [ha_eq, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos hamp_pos, abs_mul,
          abs_of_pos (inv_pos.mpr hcR_pos),
          abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
          abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul]
        ring
      rw [hg1, hg2, ← max_mul_of_nonneg _ _ (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_Zmax]; linarith) (by positivity)
    dsimp only [B_spec_sup]
    calc _ ≤ (C_Zmax * ((2 : ℝ) ^ 4) ^ m) ^ (k - 1) :=
          pow_le_pow_left₀
            (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) h1 (k - 1)
      _ = C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m := by
          rw [mul_pow]; congr 1
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hD_le : cubeQuarticSupBound F_sc L (a_lat m) ≤ C_Dq * ((2 : ℝ) ^ 4) ^ m := by
    unfold cubeQuarticSupBound
    rw [ha_eq, abs_mul, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
      abs_of_pos (pow_pos two_pos m), mul_inv, inv_inv, mul_pow,
      ← pow_mul, mul_comm m 4, pow_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_Dq]; linarith) (by positivity)
  have hpow_k : ((2 : ℝ) ^ (4 * (k - 1))) ^ m * ((2 : ℝ) ^ 4) ^ m =
      ((2 : ℝ) ^ (4 * k)) ^ m := by
    rw [← mul_pow, ← pow_add]
    congr 2; omega
  have hexp_le : Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))) ≤
      Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : ((2 ^ (m / 2) : ℕ) : ℝ) ≤ ((2 ^ (m / 2) + 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    nlinarith
  have hprod1 := mul_le_mul hB_le hD_le (hDq_nn m)
    (mul_nonneg (pow_nonneg hCZmax_pos.le _) (by positivity))
  dsimp only [K_qt]
  rw [pow_zero, one_mul]
  calc 8 * B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m) *
        C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))
      = (8 * (B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m)) * C_peierls) *
          Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))) := by ring
    _ ≤ (8 * ((C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m) *
          (C_Dq * ((2 : ℝ) ^ 4) ^ m)) * C_peierls) *
          Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
        have hm1 := mul_le_mul_of_nonneg_left hprod1 (by norm_num : (0 : ℝ) ≤ 8)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hCp_pos.le
        exact mul_le_mul hm2 hexp_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg (pow_nonneg hCZmax_pos.le _) (by positivity))
              (mul_nonneg hCDq_pos.le (by positivity)))) hCp_pos.le)
    _ = 8 * C_Zmax ^ (k - 1) * C_Dq * C_peierls *
          ((((2 : ℝ) ^ (4 * (k - 1))) ^ m * ((2 : ℝ) ^ 4) ^ m) *
            Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by ring
    _ = 8 * C_Zmax ^ (k - 1) * C_Dq * C_peierls *
          (((2 : ℝ) ^ (4 * k)) ^ m *
            Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by rw [hpow_k]

private lemma hybrid_prod_telescope_collar_bound_spqv
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    [Fintype π_G.ker]
    {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (ε₀ β_sc β_G α : ℝ) (a_lat : ℕ → ℝ) (m : ℕ)
    (M_spec B_δμ ε_qc B_bad : ℝ)
    (hs_tamed_c : Continuous (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α))
    {k : ℕ} (x_y : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → R + 2 ≤ torusInfDist M (x_y i) (x_y j))
    (hδμ_le : |canonicalCubeScale (killingRatio L) a_lat m *
        (fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
        fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M)
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))| ≤ B_δμ)
    (hspec_b : ∀ k₀ : Fin k,
      |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ ∏ i ∈ Finset.univ.erase k₀,
          (if i.1 < k₀.1 then
            aff (canonicalCubeScale (killingRatio L) a_lat m)
              (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M)
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U
          else
            faithfulRescaledCubeField F_sc
              (killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m)
              β_sc (cube4 M) (x_y i) U))| ≤ M_spec)
    (hqcol_b : ∀ k₀ : Fin k,
      ∃ η_qcol : (Link4D (cube4 M) → G_sc) → ℝ,
        Continuous η_qcol ∧ (∀ W, 0 ≤ η_qcol W) ∧
        (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀),
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∀ q ∈ ballCollarPlaqFinset M R (x_y k₀),
            |duhamelActionCovPair (ballLinkHaar G_sc M R (x_y k₀))
              (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_sc M R (x_y k₀) u_in +
                ballCollarAction F_sc.wilsonPlaq β_sc M R (x_y k₀) (fun _ ↦ 1) u_in)
              (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_sc M R (x_y k₀) u_in +
                ballCollarAction F_sc.wilsonPlaq β_sc M R (x_y k₀) W u_in)
              (fun u_in ↦ cubeQuarticDefectField F_sc L π_G (a_lat m) (x_y k₀)
                (patchBallLinks M R (x_y k₀) u_in (fun _ ↦ 1)))
              (fun u_in ↦ β_sc *
                (F_sc.wilsonPlaq (plaquetteHolonomy4D (patchBallLinks M R (x_y k₀) u_in W) q) -
                F_sc.wilsonPlaq
                  (plaquetteHolonomy4D (patchBallLinks M R (x_y k₀) u_in (fun _ ↦
                      1)) q))) τ| ≤
              η_qcol W) ∧
        2 * Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦
              ((∏ i ∈ Finset.univ.erase k₀,
                  (if i.1 < k₀.1 then
                    aff (canonicalCubeScale (killingRatio L) a_lat m)
                      (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G
                        (cube4 M) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U
                   else
                    faithfulRescaledCubeField F_sc
                      (killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m)
                      β_sc (cube4 M) (x_y i) U)) -
                ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                  (fun V ↦ ∏ i ∈ Finset.univ.erase k₀,
                    (if i.1 < k₀.1 then
                      aff (canonicalCubeScale (killingRatio L) a_lat m)
                        (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G
                          (cube4 M) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) V
                     else
                      faithfulRescaledCubeField F_sc
                        (killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m)
                        β_sc (cube4 M) (x_y i) V))) ^ 2)) *
          (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀)).indicator
                fun W ↦ (η_qcol W) ^ 2))) ≤ ε_qc)
    (hpeierls_0 : ∀ k₀ : Fin k,
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀))ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤ B_bad) :
    |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ ∏ i : Fin k,
          aff (canonicalCubeScale (killingRatio L) a_lat m)
            (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M)
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U) -
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ ∏ i : Fin k,
          faithfulRescaledCubeField F_sc
            (killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m)
            β_sc (cube4 M) (x_y i) U)| ≤
      (k : ℝ) * (M_spec * B_δμ + ε_qc +
        8 * (2 * max |canonicalCubeScale (killingRatio L) a_lat m|
              |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m|) ^ (k - 1) *
          cubeQuarticSupBound F_sc L (a_lat m) * B_bad) := by
  let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
  let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
  let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
  let φ_tamed : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull)) (plaqCubeCellField
        s_pull)
  let φ_sc := faithfulRescaledCubeField F_sc Z_scm β_sc (cube4 M)
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous s_pull := L.carrier.continuous_wilsonPlaq.comp hπG_cont
  let δ_μ : ℝ := Z_Gm * (fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (plaqCubeCellField s_pull) -
    fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull))
  let D_ctr : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun z U ↦ cubeQuarticDefectField F_sc L π_G (a_lat m) z U -
      fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (cubeQuarticDefectField F_sc L π_G (a_lat m))
  have hcent := (cubeQuarticDefectField_centering_and_quartic_bound F_sc L π_G hπG_cont
    π hπ_cont hπ_surj hπ_ker_fin hcompat).2.1 a_lat m β_sc (N := cube4 M)
  have hdiff_pt : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      φ_tamed z U - φ_sc z U = δ_μ + D_ctr z U := by
    intro z U
    have hz := hcent z U
    dsimp only [φ_tamed, φ_sc, δ_μ, D_ctr, Z_Gm, Z_scm, s_pull] at hz ⊢
    unfold aff at hz ⊢
    linarith only [hz]
  have hD_cont : ∀ z : Site4D (cube4 M), Continuous (D_ctr z) := fun z ↦ by
    dsimp only [D_ctr]; unfold cubeQuarticDefectField
    refine (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ ?_)).sub continuous_const
    exact (continuous_const.mul (continuous_const.sub
      ((hsP_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
  have hφt_cont : ∀ z, Continuous (φ_tamed z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsP_cont z).sub continuous_const)
  have hφs_cont : ∀ z, Continuous (φ_sc z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsF_cont z).sub continuous_const)
  have hsP_le1 : ∀ v : G_sc, |s_pull v| ≤ s_pull 1 := fun v ↦ by
    dsimp only [s_pull, Function.comp_apply]; rw [map_one]
    exact abs_wilsonPlaq_le L.carrier (π_G v)
  have hsP_1_pos : 0 < s_pull 1 := by
    dsimp only [s_pull, Function.comp_apply]; rw [map_one]
    exact wilsonPlaq_one_pos L.carrier
  have hsF_le1 : ∀ v : G_sc, |F_sc.wilsonPlaq v| ≤ F_sc.wilsonPlaq 1 := fun v ↦ by
    rw [hlaws.2.2.2.2.1]; exact hlaws.2.2.2.2.2.1 v
  have hsF_1_pos : 0 < F_sc.wilsonPlaq 1 := by
    rw [hlaws.2.2.2.2.1]; exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  let B_spec : ℝ := (2 * max |Z_Gm| |Z_scm|) ^ (k - 1)
  have hBspec_nn : 0 ≤ B_spec :=
    pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _
  have hDq_nn : 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := by
    unfold cubeQuarticSupBound
    have := killingRatio_pos L; have := F_sc.hc_R_pos
    have := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    positivity
  have hpref_nn : 0 ≤ 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) :=
    mul_nonneg (mul_nonneg (by norm_num) hBspec_nn) hDq_nn
  let B_step : ℝ :=
    M_spec * B_δμ + ε_qc + 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_bad
  let stageP : ℕ → (Link4D (cube4 M) → G_sc) → ℝ := fun r U ↦
    ∏ i : Fin k, (if i.1 < r then φ_tamed (x_y i) U else φ_sc (x_y i) U)
  have hrec : ∀ r : ℕ, r ≤ k →
      |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r) -
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP 0)| ≤
        (r : ℝ) * B_step := by
    intro r
    induction r with
    | zero =>
        intro _; rw [sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ r ih =>
        intro hr1
        have hr : r < k := Nat.lt_of_succ_le hr1
        let k₀ : Fin k := ⟨r, hr⟩
        let Spec_r : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
          ∏ i ∈ Finset.univ.erase k₀,
            (if i.1 < r then φ_tamed (x_y i) U else φ_sc (x_y i) U)
        have hSpec_c : Continuous Spec_r :=
          continuous_finsetProd _ fun i _ ↦ by
            split_ifs
            · exact hφt_cont (x_y i)
            · exact hφs_cont (x_y i)
        have hst_diff : ∀ U, stageP (r + 1) U - stageP r U =
            δ_μ * Spec_r U + Spec_r U * D_ctr (x_y k₀) U := fun U ↦ by
          dsimp only [stageP]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
          have hk1 : (if k₀.1 < r + 1 then φ_tamed (x_y k₀) U else φ_sc (x_y k₀) U) =
              φ_tamed (x_y k₀) U := by simp [k₀]
          have hk0 : (if k₀.1 < r then φ_tamed (x_y k₀) U else φ_sc (x_y k₀) U) =
              φ_sc (x_y k₀) U := by simp [k₀]
          have her : (∏ i ∈ Finset.univ.erase k₀,
                (if i.1 < r + 1 then φ_tamed (x_y i) U else φ_sc (x_y i) U)) = Spec_r U := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i.1 ≠ r := fun hv ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hv)
            have hiff : (i.1 < r + 1) ↔ (i.1 < r) := by omega
            by_cases hlt : i.1 < r
            · simp only [hlt, hiff.mpr hlt, ↓reduceIte]
            · have hnl : ¬ i.1 < r + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hnl, ↓reduceIte]
          rw [hk1, hk0, her, ← sub_mul, hdiff_pt (x_y k₀) U]; ring
        have hexp_sub : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)) -
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r) =
            δ_μ * ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Spec_r +
              ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                (fun U ↦ Spec_r U * D_ctr (x_y k₀) U) := by
          have hc1 : Continuous (stageP (r + 1)) :=
            continuous_finsetProd _ fun i _ ↦ by
              split_ifs
              · exact hφt_cont _
              · exact hφs_cont _
          have hc0 : Continuous (stageP r) :=
            continuous_finsetProd _ fun i _ ↦ by
              split_ifs
              · exact hφt_cont _
              · exact hφs_cont _
          have ht1_c : Continuous (fun U ↦ δ_μ * Spec_r U) := continuous_const.mul hSpec_c
          have ht2_c : Continuous (fun U ↦ Spec_r U * D_ctr (x_y k₀) U) :=
            hSpec_c.mul (hD_cont (x_y k₀))
          rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_cont β_sc (cube4 M)
              (F := stageP (r + 1)) (F' := stageP r) hc1 hc0,
            congrArg (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)) (funext hst_diff),
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G_sc hsF_cont β_sc (cube4 M)
              (F := fun U ↦ δ_μ * Spec_r U) (F' := fun U ↦ Spec_r U * D_ctr (x_y k₀) U)
              ht1_c ht2_c,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
        have hsp_abs : |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Spec_r| ≤ M_spec :=
          hspec_b k₀
        have hterm_μ : |δ_μ * ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) Spec_r| ≤
            M_spec * B_δμ := by
          rw [abs_mul]
          exact (mul_le_mul hδμ_le hsp_abs (abs_nonneg _)
            ((abs_nonneg δ_μ).trans hδμ_le)).trans_eq (mul_comm _ _)
        have hSpec_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
            (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R (x_y k₀) e → U₁ e = U₂ e) →
            Spec_r U₁ = Spec_r U₂ := by
          intro U₁ U₂ hU
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi_ne : i ≠ k₀ := Finset.ne_of_mem_erase hi
          have hdist_nat := hsep i k₀ hi_ne
          rw [torusInfDist_symm] at hdist_nat
          have hex_i : ∀ e : Link4D (cube4 M),
              ballLinkPred M 1 (x_y i) e → ¬ ballLinkPred M R (x_y k₀) e := by
            intro e he_in
            unfold ballLinkPred at he_in ⊢
            rw [torusInfDist_symm] at he_in
            have htr := torusInfDist_triangle (x_y k₀) e.1 (x_y i)
            omega
          split_ifs
          · dsimp only [φ_tamed]; unfold aff; congr 2
            exact plaqCubeCellField_congr_ballLinkPred s_pull (le_rfl : 1 ≤ 1) (x_y i)
              fun e he ↦ hU e (hex_i e he)
          · dsimp only [φ_sc]; unfold faithfulRescaledCubeField aff; congr 2
            exact plaqCubeCellField_congr_ballLinkPred F_sc.wilsonPlaq (le_rfl : 1 ≤ 1) (x_y i)
              fun e he ↦ hU e (hex_i e he)
        have hSpec_sup : ∀ U, |Spec_r U| ≤ B_spec := fun U ↦ by
          dsimp only [Spec_r, B_spec]
          rw [Finset.abs_prod]
          have hcard_er : (Finset.univ.erase k₀).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
          calc (∏ i ∈ Finset.univ.erase k₀,
                |if i.1 < r then φ_tamed (x_y i) U else φ_sc (x_y i) U|)
              ≤ ∏ _i ∈ Finset.univ.erase k₀, (2 * max |Z_Gm| |Z_scm|) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
                split_ifs
                · exact (abs_aff_plaqCubeCellField_le_two_abs_spqv hs_tamed_c hsP_cont
                    hsP_le1 hsP_1_pos Z_Gm β_G (x_y i) U).trans
                    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
                · exact (abs_aff_plaqCubeCellField_le_two_abs_spqv hsF_cont hsF_cont
                    hsF_le1 hsF_1_pos Z_scm β_sc (x_y i) U).trans
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
            _ = (2 * max |Z_Gm| |Z_scm|) ^ (k - 1) := by
                rw [Finset.prod_const, hcard_er]
        obtain ⟨η_qc, hηqc_c, hηqc_nn, hqc_pt, hqc_l2⟩ := hqcol_b k₀
        have hsep_bd := separated_cubeQuarticDefect_expect_collar_and_peierls_bound
          F_sc L π_G hπG_cont ε₀ β_sc (a_lat m) hR1 (x_y k₀)
          hSpec_c hSpec_ext hBspec_nn hSpec_sup hηqc_c hηqc_nn hqc_pt
        have hqc_term2 : 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) *
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀))ᶜ.indicator
                fun _ ↦ (1 : ℝ)) ≤
            8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_bad :=
          mul_le_mul_of_nonneg_left (hpeierls_0 k₀) hpref_nn
        have hterm_D : |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              (fun U ↦ Spec_r U * D_ctr (x_y k₀) U)| ≤
            ε_qc + 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_bad :=
          hsep_bd.trans (add_le_add hqc_l2 hqc_term2)
        have hsum_step : M_spec * B_δμ +
            (ε_qc + 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_bad) =
            B_step := by dsimp only [B_step]; ring
        have hstep_le : |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)) -
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r)| ≤ B_step := by
          rw [hexp_sub]
          exact ((abs_add_le _ _).trans (add_le_add hterm_μ hterm_D)).trans_eq hsum_step
        have hprev := ih hr.le
        have hr_eq : B_step + (r : ℝ) * B_step = ((r + 1 : ℕ) : ℝ) * B_step := by
            push_cast; ring
        exact ((abs_sub_le
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)))
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r))
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP 0))).trans
          (add_le_add hstep_le hprev)).trans_eq hr_eq
  have hsk : stageP k = fun U ↦ ∏ i : Fin k, φ_tamed (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  have hs0 : stageP 0 = fun U ↦ ∏ i : Fin k, φ_sc (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp
  rw [← hsk, ← hs0]
  exact hrec k le_rfl

private theorem hlayer3A_transfer_of_collarCore_and_tail
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf ε₀ : ℝ} (hℓ : 0 < ℓ_conf) (hε₀_pos : 0 < ε₀)
    (hcol_all : collarOnlyCoreAt F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf ε₀)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    (htail_gen : ∀ (q_pow : ℕ),
      ∃ ε_tail : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_tail m) ∧
          Tendsto ε_tail atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (d : ℕ)
          (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          4 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ q_pow *
            bridgeIIPlaqSupBound d_sc L.repDim (@Fintype.card π_G.ker hπG_ker_fin.fintype)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) *
            duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
              (wilsonAction4D F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
              (wilsonAction4D
                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule G L β_cross δβ m))
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (spqvCutRadius m d) z)ᶜ.indicator fun _ ↦ (1 : ℝ)) t ≤
            ε_tail m / ((d + 1 : ℕ) : ℝ) ^ 6) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
  let _ : Fintype π_G.ker := iFinKerG
  let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  let δ_Z := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π_G).1
  let a_lat := twoLoopSpacing ℓ_conf M₁
  have ha_props := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := ha_props.1
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := ha_props.2.2.2
  let α_seq := superAlphaSchedule δ_Z a_lat
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
  obtain ⟨hbI_cond,
    ⟨ε_c1, ε_nr1, hc1_nn, hnr1_nn, hc1_z, hnr1_z, h1_ev⟩,
    hn_all⟩ := hcol_all hβc hδ_lo hδ_zero K hK_top hcold_sc
  obtain ⟨ε_tl1, htl1_nn, htl1_z, htl1_ev⟩ := htail_gen 1
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  refine ⟨1, one_pos, fun {k} hk {δ} hδ _hδ1 ↦ ?_⟩
  -- Step 1: Bridge I (`ε₁ → 0`)
  have hBridgeI : ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m)
            (rescaledCubeField L.carrier (canonicalCubeScale (killingRatio L) a_lat m) (β_G m)
              (cube4 (twoLoopTorusSide M₁ K m))) k y -
          siteCorr (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)) (β_G m)
            (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m)
            (aff (canonicalCubeScale (killingRatio L) a_lat m)
              (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m))
                (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) k y| ≤ ε₁ m := by
    by_cases hex : ∃ z : π_G.ker, z ≠ 1
    · obtain ⟨L_box, hcol_bI⟩ := hbI_cond hex
      obtain ⟨ε_col, hε_col0, hcol_ev⟩ := hcol_bI hk hδ
      have hsup_poly :=
        (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat ha_pos).2.2
      let C_mon_k : ℝ := ((killingRatio L)⁻¹) ^ k *
        (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ))
      let ε₁ : ℕ → ℝ := fun m ↦
        48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
          C_mon_k * ((a_lat m) ^ (-((4 * k : ℕ) : ℤ)) * Real.exp (-(α_seq m * (δ_Z / 2))))
      have hε₁_zero : Tendsto ε₁ atTop (𝓝 0) := by
        have hc1 : Tendsto (fun m ↦ 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 *
            ε_col m) atTop (𝓝 0) := by
          simpa only [mul_zero] using hε_col0.const_mul (48 * ((L_box + 1 : ℕ) : ℝ) ^ 3)
        have hc2 : Tendsto (fun m ↦ C_mon_k *
            ((a_lat m) ^ (-((4 * k : ℕ) : ℤ)) * Real.exp (-(α_seq m * (δ_Z / 2)))))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using (hsup_poly (4 * k)).const_mul C_mon_k
        simpa only [add_zero] using hc1.add hc2
      refine ⟨ε₁, hε₁_zero, ?_⟩
      filter_upwards [hcol_ev] with m hm y hy_sh hy_bl
      have hZG_pow : |canonicalCubeScale (killingRatio L) a_lat m| ^ k =
          ((killingRatio L)⁻¹) ^ k * (a_lat m) ^ (-((4 * k : ℕ) : ℤ)) := by
        have hZG_pos : 0 < canonicalCubeScale (killingRatio L) a_lat m :=
          mul_pos (inv_pos.mpr (killingRatio_pos L)) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
        rw [abs_of_pos hZG_pos]; unfold canonicalCubeScale
        rw [mul_pow, _root_.zpow_neg, zpow_natCast, inv_pow, pow_mul, inv_pow, inv_pow]
      exact (hm y hy_sh hy_bl).trans_eq (by dsimp only [ε₁, C_mon_k]; rw [hZG_pow]; ring)
    · have htriv : ∀ z : π_G.ker, z = 1 := fun z ↦ by by_contra hzne; exact hex ⟨z, hzne⟩
      have hzero_bI := (piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero F_sc L π_G
        hπG_cont hπG_haar htriv).2.2
      refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
      have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K
          m).ne'⟩
      have heq := hzero_bI (β_G m) (α_seq m) (canonicalCubeScale (killingRatio L) a_lat m)
        (M := twoLoopTorusSide M₁ K m) (a_lat m) k y
      dsimp only at heq ⊢
      rw [heq, sub_self, abs_zero]
  -- Step 2: Obtain `ε_tail` (`q_pow = k`) & unconditional `SCHF3a` `t = 0` quartic Peierls tail
  obtain ⟨ε_c, ε_nr, ε_qc, M_spec,
    hc_nn, hnr_nn, _hqc_nn, hc_z, hnr_z, hqc_z, _hMspec_nn, hn_ev⟩ := hn_all hk hδ
  obtain ⟨ε_tl, htl_nn, htl_z, htl_ev⟩ := htail_gen k
  -- Unconditional `SCHF3a` `t = 0` Peierls tail at `R = 2 ^ (m / 2)`
  obtain ⟨C_schf, hCschf_pos, hschf⟩ := spanningCutSet_badEvent_expect_le_evenBox F_sc
  have hβG_top : Tendsto β_G atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
  have hrK_pos : 0 < killingCouplingRatio F_sc L := div_pos F_sc.hc_R_pos (killingRatio_pos L)
  have hβsc_top : Tendsto β_sc atTop atTop :=
    (Tendsto.const_mul_atTop hrK_pos hβG_top).atTop_add tendsto_const_nhds
  have hschf_ev : ∀ᶠ m : ℕ in atTop,
      1 ≤ β_sc m ∧
      C_schf * (β_sc m) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
        Real.exp (-(β_sc m * ε₀)) ≤ ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 := by
    let f_lin : ℝ → ℝ := fun x ↦ x * ε₀
    have hp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
      (8 * Module.finrank ℝ F_sc.lieAlg)).comp (Tendsto.atTop_mul_const hε₀_pos hβsc_top)
    let K_c : ℝ := C_schf * (ε₀ ^ (8 * Module.finrank ℝ F_sc.lieAlg))⁻¹
    have hlim0 : Tendsto (fun m : ℕ ↦
        C_schf * (β_sc m) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
          Real.exp (-(β_sc m * ε₀))) atTop (𝓝 0) := by
      have hm := hp0.const_mul K_c
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [hβsc_top.eventually_ge_atTop 1] with m _
      dsimp only [K_c, f_lin, Function.comp_apply]
      have hne : ε₀ ^ (8 * Module.finrank ℝ F_sc.lieAlg) ≠ 0 := (pow_pos hε₀_pos _).ne'
      rw [mul_pow]; field_simp [hne]
    have hu24 : 0 < ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 :=
      pow_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))) 24
    filter_upwards [hβsc_top.eventually_ge_atTop 1, hlim0.eventually (Iic_mem_nhds hu24)]
      with m h1 h2
    exact ⟨h1, h2⟩
  -- Separation `2 ^ (m / 2) + 2 ≤ torusInfDist N_m (x_y j) (x_y i)` on `offDiagShell4D k δ`
  have hIR : Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * a_lat m) atTop atTop := by
    have hprod_eq : ∀ m : ℕ, (twoLoopTorusSide M₁ K m : ℝ) * a_lat m =
        (2 : ℝ) * ℓ_conf * (2 : ℝ) ^ K m := fun m ↦ by
      dsimp only [a_lat]; unfold twoLoopTorusSide twoLoopSpacing dyadicConfBase
      have hM1 : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
      have h2m : ((2 : ℝ) ^ m) ≠ 0 := (pow_pos two_pos m).ne'
      push_cast; field_simp [hM1, h2m]
    simp_rw [hprod_eq]
    exact Tendsto.const_mul_atTop (mul_pos two_pos hℓ)
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hK_top)
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hsep_ev := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    (twoLoopTorusSide M₁ K) (fun _ ↦ 0) a_lat ha_pos ha_zero
    (by simp only [Nat.cast_zero, zero_mul, tendsto_const_nhds]) hIR k hδ
  have hrad_zero : Tendsto (fun m : ℕ ↦ ((2 ^ (m / 2) + 2 : ℕ) : ℝ) *
      a_lat m) atTop (𝓝 0) := by
    have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
    have h1 : Tendsto (fun m : ℕ ↦ ((2 ^ (m / 2) : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
      have hdiv_top : Tendsto (fun m : ℕ ↦ m - m / 2) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
      have hinv0 : Tendsto (fun n : ℕ ↦ (ℓ_conf / (M₁ : ℝ)) *
          ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
            (ℓ_conf / (M₁ : ℝ))
      refine squeeze_zero (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (ha_pos m).le) (fun m ↦ ?_)
        (hinv0.comp hdiv_top)
      dsimp only [a_lat, Function.comp_apply]; unfold twoLoopSpacing dyadicConfBase
      push_cast
      have hm_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ (m - m / 2) := by
        rw [← pow_add]; congr 1; omega
      have h2pos : ((2 : ℝ) ^ (m / 2)) ≠ 0 := (pow_pos two_pos _).ne'
      rw [inv_pow, hm_eq]
      field_simp [hM1_pos.ne', h2pos]
      exact le_rfl
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) * a_lat m) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha_zero.const_mul 2
    have h12 : Tendsto (fun m : ℕ ↦
        ((2 ^ (m / 2) : ℕ) : ℝ) * a_lat m + (2 : ℝ) * a_lat m) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact h12.congr fun m ↦ by push_cast; ring
  have hrad_lt : ∀ᶠ m : ℕ in atTop, ((2 ^ (m / 2) + 2 : ℕ) : ℝ) * a_lat m ≤ δ / 3 :=
    hrad_zero.eventually (Iic_mem_nhds (by linarith))
  -- Build the total `ε_seq → 0`
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  set C_peierls : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  let B_spec_sup : ℕ → ℝ := fun m ↦
    (2 * max |canonicalCubeScale (killingRatio L) a_lat m|
      |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m|) ^ (k - 1)
  let ε_qtail : ℕ → ℝ := fun m ↦
    8 * B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m) *
      C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))
  have hqtail_z : Tendsto ε_qtail atTop (𝓝 0) :=
    quarticPeierlsTail_tendsto_zero_spqv F_sc L hℓ k (by omega)
  let ε_good1 : ℕ → ℝ := fun m ↦ ε_c1 m + 4096 * ε_nr1 m
  let ε_good : ℕ → ℝ := fun m ↦ ε_c m + 4096 * ε_nr m
  let ε₂ : ℕ → ℝ := fun m ↦
    6 * (k : ℝ) * S_inf * (ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m) +
      (k : ℝ) * (M_spec * (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m)) +
        ε_qc m + ε_qtail m)
  have hε₂_zero : Tendsto ε₂ atTop (𝓝 0) := by
    have hg1_z : Tendsto ε_good1 atTop (𝓝 0) := by
      have h2 : Tendsto (fun m ↦ 4096 * ε_nr1 m) atTop (𝓝 0) := by
        simpa only [mul_zero] using hnr1_z.const_mul 4096
      simpa only [add_zero] using hc1_z.add h2
    have hg_z : Tendsto ε_good atTop (𝓝 0) := by
      have h2 : Tendsto (fun m ↦ 4096 * ε_nr m) atTop (𝓝 0) := by
        simpa only [mul_zero] using hnr_z.const_mul 4096
      simpa only [add_zero] using hc_z.add h2
    have htlk_z : Tendsto (fun m ↦ 2 * (2 : ℝ) ^ k * ε_tl m) atTop (𝓝 0) := by
      simpa only [mul_zero] using htl_z.const_mul (2 * (2 : ℝ) ^ k)
    have htl1_2z : Tendsto (fun m ↦ 2 * ε_tl1 m) atTop (𝓝 0) := by
      simpa only [mul_zero] using htl1_z.const_mul 2
    have hg_sum : Tendsto (fun m ↦ ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m) atTop (𝓝 0) := by
      simpa only [add_zero] using hg_z.add htlk_z
    have hduh_n0 : Tendsto (fun m ↦
        6 * (k : ℝ) * S_inf * (ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hg_sum.const_mul (6 * (k : ℝ) * S_inf)
    have hg1_sum : Tendsto (fun m ↦ ε_good1 m + 2 * ε_tl1 m) atTop (𝓝 0) := by
      simpa only [add_zero] using hg1_z.add htl1_2z
    have hop1_0 : Tendsto (fun m ↦
        M_spec * (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hg1_sum.const_mul (6 * S_inf)).const_mul M_spec
    have hop12_0 : Tendsto (fun m ↦
        M_spec * (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m)) + ε_qc m) atTop (𝓝 0) := by
      simpa only [add_zero] using hop1_0.add hqc_z
    have hop_sum : Tendsto (fun m ↦
        M_spec * (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m)) +
          ε_qc m + ε_qtail m) atTop (𝓝 0) := by
      simpa only [add_zero] using hop12_0.add hqtail_z
    have hop_tot : Tendsto (fun m ↦ (k : ℝ) *
        (M_spec * (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m)) +
          ε_qc m + ε_qtail m))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hop_sum.const_mul (k : ℝ)
    simpa only [add_zero] using hduh_n0.add hop_tot
  obtain ⟨ε₁, hε₁_zero, hev₁⟩ := hBridgeI
  refine ⟨fun m ↦ ε₁ m + ε₂ m, by simpa only [add_zero] using hε₁_zero.add hε₂_zero,
      ?_⟩
  have hk_pos : 0 < k := by omega
  filter_upwards [hev₁, h1_ev, htl1_ev, hn_ev, htl_ev, hschf_ev, hsep_ev, hrad_lt]
    with m hm₁ ⟨hcol1_b, hnr1_b⟩ htl1_m hmn htl_m ⟨hβsc_ge1, hschf_m⟩ hsep_m hrad_m
      y hy_sh hy_bl
  let N_m := twoLoopTorusSide M₁ K m
  let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
  let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
  let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  let φ_sc := faithfulRescaledCubeField F_sc Z_scm (β_sc m) (cube4 N_m)
  let x_y : Fin k → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) k y i)
  have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
    (β_G m) (α_seq m) (β_sc m) Z_Gm (M := N_m)
  have hs_tamed_c : Continuous s_tamed := hbds.2.1
  let B_Ym := bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
    (β_G m) (α_seq m) (β_sc m)
  have hBY_nn : 0 ≤ B_Ym := hbds.1
  have hY_diff_c : Continuous
      (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)) := by
    unfold bridgeIIPlaqActionDiff
    exact (continuous_const.mul hs_tamed_c).sub (continuous_const.mul hsF_cont)
  -- Step A: `n = 1` shell bound `≤ (ε_good1 m + 2 * ε_tl1 m) / (d + 1)^6`
  have hcov1_shell : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
      |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
        (wilsonAction4D s_tamed (β_G m))
        (fun U ↦ Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U)
        (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
          (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p)) t| ≤
        (ε_good1 m + 2 * ε_tl1 m) /
          ((plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p +
              1 : ℕ) : ℝ) ^ 6 := by
    intro t ht p
    set d_p := plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p
    let G_1p := shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (spqvCutRadius m d_p) p.1
    have hG1_m : MeasurableSet G_1p :=
      ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1 _ p.1).2.1
    have hsp1 := goodEvent_duhamelActionCovPair_split_le
      (linkHaar4D G_sc (cube4 N_m))
      hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
      hbds.2.2.2.2.2.2.2.2.1 (hbds.2.2.2.2.2.2.2.2.2.2.1 p)
      hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
      hbds.2.2.2.2.2.2.2.2.2.1
      (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
      hG1_m t
    have htl1_p := htl1_m t ht d_p p.1
    rw [pow_one] at htl1_p
    by_cases hd4 : 4 ≤ d_p
    · have hR1 : 1 ≤ d_p / 2 := by omega
      have hR_le : d_p / 2 + 2 ≤ spqvCutRadius m d_p := le_max_left _ _
      have hdist_R : d_p / 2 + 2 ≤ d_p := by omega
      obtain ⟨η_col, hη_c, hη_nn, hcol_pt, hcol_l2⟩ := hcol1_b t ht p hd4
      have hΨ1_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U) :=
        continuous_const.mul (continuous_plaqCubeCellField hsP_cont 0)
      have hYp_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U p)) :=
        hY_diff_c.comp (continuous_plaquetteHolonomy4D G_sc p)
      have hΨ1_ext : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ¬ ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
          Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U₁ =
            Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U₂ := by
        intro U₁ U₂ hU
        have hp1 := prod_plaqCubeCellField_exterior_of_plaqMinSiteDist
          (s := L.carrier.wilsonPlaq ∘ π_G) Z_Gm 0 hdist_R U₁ U₂ hU
        simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, aff,
          sub_zero] using hp1
      have hYp_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₁ p) =
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₂ p) :=
        fun U₁ U₂ hU ↦ congrArg _ ((plaq_holonomy_local_in_ballLinkPred hR1 p).2 U₁ U₂ hU)
      have hsplit := shiftedSpanningCutSet_collar_split_of_le F_sc ε₀ hsF_cont hs_tamed_c
        (β_sc m) (β_G m) t hR1 hR_le p hΨ1_c hYp_c hΨ1_ext hYp_loc (abs_nonneg Z_Gm) hBY_nn
        hbds.2.2.2.2.2.2.2.2.2.1 (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
        hη_c hη_nn hcol_pt
      have hg1_le := hsplit.trans (add_le_add hcol_l2 htl1_p)
      have hnr_nn_d : 0 ≤ (4096 * ε_nr1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (mul_nonneg (by norm_num) (hnr1_nn m)) (by positivity)
      have hdiv_eq : (ε_good1 m + 2 * ε_tl1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 =
          ε_c1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
            (4096 * ε_nr1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
            ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
            ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by dsimp only [ε_good1]; ring
      calc _ ≤ (ε_c1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
              ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6) +
              ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
            hsp1.trans (add_le_add hg1_le htl1_p)
        _ ≤ (ε_good1 m + 2 * ε_tl1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            rw [hdiv_eq]; linarith only [hnr_nn_d]
    · have hd_lt : d_p < 4 := Nat.lt_of_not_ge hd4
      have hnr_le := (hnr1_b t ht p hd_lt).trans (near_le_div_pow6_spqv hd_lt (hnr1_nn m))
      have hc_nn_d : 0 ≤ ε_c1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (hc1_nn m) (by positivity)
      have htl_div_nn : 0 ≤ ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (htl1_nn m) (by positivity)
      have hdiv_eq : (ε_good1 m + 2 * ε_tl1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 =
          ε_c1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
            (4096 * ε_nr1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
            ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
            ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by dsimp only [ε_good1]; ring
      calc _ ≤ (4096 * ε_nr1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
              ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
            hsp1.trans (add_le_add hnr_le htl1_p)
        _ ≤ (ε_good1 m + 2 * ε_tl1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            rw [hdiv_eq]; linarith only [hc_nn_d, htl_div_nn]
  -- Step B: `n = k` action shift via `duhamelCov_shell_of_goodEvent_and_badTail`
  obtain ⟨hcol_b, hnr_b, hspec_b, hqcol_b⟩ := hmn y hy_sh hy_bl
  let G_kn : Plaquette4D (cube4 N_m) → Set (Link4D (cube4 N_m) → G_sc) :=
    fun p ↦ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m
      (spqvCutRadius m (plaqMinSiteDist N_m x_y p)) p.1
  have hGkn_m : ∀ p : Plaquette4D (cube4 N_m), MeasurableSet (G_kn p) := fun p ↦
    ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1 _ p.1).2.1
  have hGkn_bad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
      4 * (2 * |Z_Gm|) ^ k * B_Ym *
        duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
          (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
          ((G_kn p)ᶜ.indicator fun _ ↦ (1 : ℝ)) t ≤
        ((2 : ℝ) ^ k * ε_tl m) / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6 := by
    intro t ht p
    set d_p := plaqMinSiteDist N_m x_y p
    have htl_p := htl_m t ht d_p p.1
    have hmul := mul_le_mul_of_nonneg_left htl_p (pow_nonneg zero_le_two k)
    have hlhs : (2 : ℝ) ^ k * (4 * |Z_Gm| ^ k * B_Ym *
        duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
          (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
          ((G_kn p)ᶜ.indicator fun _ ↦ (1 : ℝ)) t) =
        4 * (2 * |Z_Gm|) ^ k * B_Ym *
          duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            ((G_kn p)ᶜ.indicator fun _ ↦ (1 : ℝ)) t := by
      rw [mul_pow]; ring
    rw [hlhs, mul_div_assoc'] at hmul
    exact hmul
  have hΨ_cont : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
      ∏ i : Fin k, φ_tamed (x_y i) U) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_plaqCubeCellField hsP_cont (x_y i)).sub continuous_const)
  have hGkn_good : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
      |duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
        ((G_kn p).indicator fun U ↦
          ((∏ i : Fin k, φ_tamed (x_y i) U) -
            duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              (fun V ↦ ∏ i : Fin k, φ_tamed (x_y i) V) t) *
          (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
              (plaquetteHolonomy4D U p) -
            duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              (fun V ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
                (β_sc m) (plaquetteHolonomy4D V p)) t)) t| ≤
        (ε_good m + (2 : ℝ) ^ k * ε_tl m) /
          ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6 := by
    intro t ht p
    set d_p := plaqMinSiteDist N_m x_y p
    by_cases hd4 : 4 ≤ d_p
    · have hR1 : 1 ≤ d_p / 2 := by omega
      have hR_le : d_p / 2 + 2 ≤ spqvCutRadius m d_p := le_max_left _ _
      have hdist_R : d_p / 2 + 2 ≤ d_p := by omega
      obtain ⟨η_col, hη_c, hη_nn, hcol_pt, hcol_l2⟩ := hcol_b t ht p hd4
      have hYp_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U p)) :=
        hY_diff_c.comp (continuous_plaquetteHolonomy4D G_sc p)
      have hΨ_ext := prod_plaqCubeCellField_exterior_of_plaqMinSiteDist
        (s := L.carrier.wilsonPlaq ∘ π_G) Z_Gm
        (fieldMean s_tamed (β_G m) (cube4 N_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        hdist_R
      have hYp_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₁ p) =
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₂ p) :=
        fun U₁ U₂ hU ↦ congrArg _ ((plaq_holonomy_local_in_ballLinkPred hR1 p).2 U₁ U₂ hU)
      have hsplit := shiftedSpanningCutSet_collar_split_of_le F_sc ε₀ hsF_cont hs_tamed_c
        (β_sc m) (β_G m) t hR1 hR_le p hΨ_cont hYp_c hΨ_ext hYp_loc (by positivity) hBY_nn
        (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2 (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
        hη_c hη_nn hcol_pt
      have hnr_nn_d : 0 ≤ (4096 * ε_nr m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (mul_nonneg (by norm_num) (hnr_nn m)) (by positivity)
      calc _ ≤ ε_c m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
              ((2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
            hsplit.trans (add_le_add hcol_l2 (hGkn_bad t ht p))
        _ ≤ (ε_good m + (2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good]; rw [add_div, add_div]; linarith
    · have hd_lt : d_p < 4 := Nat.lt_of_not_ge hd4
      have hnr_le := (hnr_b t ht p hd_lt).trans (near_le_div_pow6_spqv hd_lt (hnr_nn m))
      have hc_nn_d : 0 ≤ ε_c m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (hc_nn m) (by positivity)
      have htl_div_nn : 0 ≤ ((2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (mul_nonneg (pow_nonneg zero_le_two k) (htl_nn m)) (by positivity)
      calc _ ≤ (4096 * ε_nr m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := hnr_le
        _ ≤ (ε_good m + (2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good]; rw [add_div, add_div]; linarith
  have hduh_eq := ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
    F_sc π_G hsP_cont (β_G m) (α_seq m) (β_sc m) (M := N_m) hΨ_cont
  have hduh_le : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y| ≤
      6 * (k : ℝ) * S_inf * (ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m) := by
    unfold siteCorr siteCorrSites
    change |ymExpect4D G_sc s_tamed (β_G m) (cube4 N_m) (fun U ↦ ∏ i : Fin k,
        φ_tamed (x_y i) U) -
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (fun U ↦ ∏ i : Fin k, φ_tamed (x_y i) U)| ≤ _
    rw [hduh_eq]
    have hg_nn_m : 0 ≤ ε_good m + (2 : ℝ) ^ k * ε_tl m := by
      dsimp only [ε_good]
      have := hc_nn m; have := hnr_nn m; have := htl_nn m
      positivity
    have ht_nn_m : 0 ≤ (2 : ℝ) ^ k * ε_tl m :=
      mul_nonneg (pow_nonneg zero_le_two k) (htl_nn m)
    exact (duhamelCov_shell_of_goodEvent_and_badTail
      (linkHaar4D G_sc (cube4 N_m))
      hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
      (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).1
      hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
      (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2
      hk_pos x_y
      (fun p U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
        (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p))
      hbds.2.2.2.2.2.2.2.2.2.2.1
      (fun p U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
      G_kn hGkn_m hg_nn_m ht_nn_m hGkn_good hGkn_bad).trans_eq (by ring)
  -- Step C: Separated `k`-fold hybrid telescope (`0` coincident `plaqQuarticDefectVar`!)
  let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
  let δ_μ : ℝ := Z_Gm *
      (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (plaqCubeCellField s_pull) -
    fieldMean s_tamed (β_G m) (cube4 N_m) (plaqCubeCellField s_pull))
  have hε1_tot_nn : 0 ≤ ε_good1 m + 2 * ε_tl1 m := by
    dsimp only [ε_good1]
    have := hc1_nn m; have := hnr1_nn m; have := htl1_nn m
    positivity
  have hδμ_le : |δ_μ| ≤ 6 * S_inf * (ε_good1 m + 2 * ε_tl1 m) := by
    have hΨ1_cont : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
        Z_Gm * plaqCubeCellField s_pull 0 U) :=
      continuous_const.mul (continuous_plaqCubeCellField hsP_cont 0)
    have hduh1 := ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
      F_sc π_G hsP_cont (β_G m) (α_seq m) (β_sc m) (M := N_m) hΨ1_cont
    dsimp only at hduh1
    have hexp_eq : ymExpect4D G_sc s_tamed (β_G m) (cube4 N_m)
          (fun U ↦ Z_Gm * plaqCubeCellField s_pull 0 U) -
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (fun U ↦ Z_Gm * plaqCubeCellField s_pull 0 U) = -δ_μ := by
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
      dsimp only [δ_μ]; unfold fieldMean; ring
    rw [hexp_eq] at hduh1
    have h1_shell := plaqDistShell_card_le_and_duhamelCov_sum_le.2.2
      (linkHaar4D G_sc (cube4 N_m))
      (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
      (wilsonAction4D s_tamed (β_G m))
      (fun U ↦ Z_Gm * plaqCubeCellField s_pull 0 U)
      Nat.one_pos (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m)))
      (fun p U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
        (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p))
      hε1_tot_nn hcov1_shell
    rw [Nat.cast_one, mul_one] at h1_shell
    have habs_eq : |δ_μ| = |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 N_m),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
          (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
          (wilsonAction4D s_tamed (β_G m))
          (fun U ↦ Z_Gm * plaqCubeCellField s_pull 0 U)
          (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
            (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p)) t| := by
      rw [← abs_neg δ_μ]; exact congrArg abs hduh1
    rwa [habs_eq]
  have hM_even : N_m = 2 * (2 ^ K m * dyadicConfBase M₁ m) := by
    dsimp only [N_m]; unfold twoLoopTorusSide; ring
  have hsep_nat : ∀ i j : Fin k, i ≠ j → 2 ^ (m / 2) + 2 ≤
      torusInfDist N_m (x_y i) (x_y j) := by
    intro i j hij
    have hdist_r := (hsep_m y hy_sh hy_bl).2.2 i j hij
    have hmul_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) * a_lat m ≤
        a_lat m * (torusInfDist N_m (x_y i) (x_y j) : ℝ) := hrad_m.trans hdist_r
    have ha_p := ha_pos m
    have hcast_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ≤ (torusInfDist N_m (x_y i) (x_y j) : ℝ) :=
      le_of_mul_le_mul_right (hmul_le.trans_eq (mul_comm _ _)) ha_p
    exact_mod_cast hcast_le
  have hpeierls_k : ∀ k₀ : Fin k,
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (2 ^ (m / 2) + 2) (x_y k₀))ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤
      C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))) := fun k₀ ↦ by
    have hshift_bad := ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split
      F_sc ε₀ (M := N_m)).1 (2 ^ (m / 2) + 2) (x_y k₀)).2.2 F_sc.wilsonPlaq (β_sc m)
    rw [hshift_bad]
    exact hschf hM_even
      (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 (2 ^ (m / 2)))) hβsc_ge1 hschf_m
  set B_step : ℝ :=
    M_spec * (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m)) + ε_qc m + ε_qtail m
  have hop_le : |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤
      (k : ℝ) * B_step := by
    unfold siteCorr siteCorrSites
    have htel := hybrid_prod_telescope_collar_bound_spqv F_sc L π_G hπG_cont π hπ_cont hπ_surj
      hπ_ker_fin hcompat Nat.one_le_two_pow ε₀ (β_sc m) (β_G m) (α_seq m) a_lat m
      M_spec (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m)) (ε_qc m)
      (C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))))
      hs_tamed_c x_y hsep_nat hδμ_le hspec_b hqcol_b hpeierls_k
    have hrhs_eq : (k : ℝ) * (M_spec * (6 * S_inf * (ε_good1 m + 2 * ε_tl1 m)) +
          ε_qc m +
          8 * (2 * max |Z_Gm| |Z_scm|) ^ (k - 1) * cubeQuarticSupBound F_sc L (a_lat m) *
            (C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))))) =
        (k : ℝ) * B_step := by dsimp only [B_step, ε_qtail, B_spec_sup, Z_Gm, Z_scm]; ring
    exact htel.trans_eq hrhs_eq
  have hb₂ : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤ ε₂ m :=
    ((abs_sub_le _ (siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y) _).trans
      (add_le_add hduh_le hop_le)).trans_eq (by dsimp only [ε₂, B_step])
  exact (abs_sub_le _ (siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y) _).trans
    (add_le_add (hm₁ y hy_sh hy_bl) hb₂)

/-- **`SPQV3b` (`hlayer3A_transfer_of_collarOnlyBridgeII`):**
    Discharges `J2`'s exact `hlayer3A_transfer` at
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin` from
    `CollarOnlyBridgeIIHyp` — requiring **zero `plaqQuarticDefectVar` premise** and **zero
    `ε_tail1` / `ε_tail` premises**! -/
theorem hlayer3A_transfer_of_collarOnlyBridgeII
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hcol_only : CollarOnlyBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  obtain ⟨ε₀, hε₀_pos, hcol_all⟩ := hcol_only
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  obtain ⟨_, _, _, _, _, hspqv2b_part2⟩ :=
    duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox F_sc L π_G
      hπG_cont hπG_surj hπG_cent hfaith_G hε₀_pos
  exact hlayer3A_transfer_of_collarCore_and_tail F_sc L π_G π hπG_cont hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hℓ hε₀_pos hcol_all
    hβc hδ_lo hδ_zero K hK_top hcold_sc
    (fun q_pow ↦ hspqv2b_part2 hℓ hβc hδ_lo hδ_zero K
      (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) q_pow)

/-- Welds `SPQV3b` (`CollarOnlyBridgeIIHyp`) directly into `J2`
    (`spanningCutSet_fourLayer_clayComplete4D`) at explicit
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem spanningCutSet_fourLayer_clayComplete4D_of_collarOnlyBridgeII
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 /
                80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hcol_only : CollarOnlyBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span
    (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_collarOnlyBridgeII F_sc L π_G π hπG_cont hπG_surj hπG_cent hπG_haar
        hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ hcol_only
        hβc hδ_lo hδ_zero K hK_top hcold)
    hlayer3B

/-- Welds `SPQV3b` (`CollarOnlyBridgeIIHyp`) directly into `CC4a`
    (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`) at explicit
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem centralCover_clusterFree_clayComplete4D_of_collarOnlyBridgeII
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 /
                80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hcol_only : CollarOnlyBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG
        := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree L_sc F_sc L π_G hπG_ker_fin
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_collarOnlyBridgeII F_sc L π_G π hπG_cont hπG_surj hπG_cent hπG_haar
        hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ hcol_only
        hβc hδ_lo hδ_zero K hK_top hcold)
    hlayer3B_cf

/-- Specialized `Spin(4k)` (`2 ≤ k`) collar-only hypothesis along `π_G = MonoidHom.id
(Spin4kGroup
    k)`: **completely retires coincident-point `plaqQuarticDefectVar → 0`** via `SPQV3a` +
    unconditional `SCHF3a` (`t = 0` Dirac `S_+ ⊕ S_-` Peierls tail), while keeping the `t ∈ [0,
    1]`
    bad-event tail explicit because chiral `S_+` has `z_- ≠ 1` degeneracy at `t = 1`
    (`SPQV2c.2`). -/
def PureSpin4kCollarOnlyHyp (k : ℕ) (hk : 2 ≤ k) (ℓ_conf : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    collarOnlyCoreAt (spin4kDiracFaithfulCarrier k hk)
      (spin4kIsCompactConnectedSimpleLieGroup k hk)
      (MonoidHom.id (Spin4kGroup k))
      (carrierOnto (spin4kIsCompactConnectedSimpleLieGroup k hk))
      continuous_id
      (carrierOntoCont (spin4kIsCompactConnectedSimpleLieGroup k hk))
      (carrierOntoSurj (spin4kIsCompactConnectedSimpleLieGroup k hk))
      (identityKerFin (Spin4kGroup k))
      (carrierOntoKerFin (spin4kIsCompactConnectedSimpleLieGroup k hk))
      ℓ_conf ε₀ ∧
    (∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ},
      2 * oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
      ∀ {δβ : ℕ → ℝ},
      (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (q_pow : ℕ),
        ∃ ε_tail : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_tail m) ∧
            Tendsto ε_tail atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (d : ℕ)
            (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
            4 * |canonicalCubeScale
                  (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (twoLoopSpacing ℓ_conf M₁) m| ^ q_pow *
              bridgeIIPlaqSupBound (2 ^ (2 * k))
                (spin4kIsCompactConnectedSimpleLieGroup k hk).repDim
                (@Fintype.card (MonoidHom.id (Spin4kGroup k)).ker
                  (identityKerFin (Spin4kGroup k)).fintype)
                (twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (superAlphaSchedule
                  (@centralKernelPlaqGap (Spin4kGroup k) (Spin4kGroup k) _ _ _ _ _
                    (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
                    (MonoidHom.id (Spin4kGroup k))
                    (identityKerFin (Spin4kGroup k)).fintype)
                  (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk)) *
              duhamelActionExpect
                (linkHaar4D (Spin4kGroup k) (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk)))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq (Spin4kGroup k) (Spin4kGroup k) _ _ _ (2 ^ (2 * k))
                    (spin4kDiracFaithfulCarrier k hk) (MonoidHom.id (Spin4kGroup k))
                    (identityKerFin (Spin4kGroup k)).fintype
                    (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap (Spin4kGroup k) (Spin4kGroup k) _ _ _ _ _
                        (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
                        (MonoidHom.id (Spin4kGroup k))
                        (identityKerFin (Spin4kGroup k)).fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D (spin4kDiracFaithfulCarrier k hk) ε₀
                    (twoLoopTorusSide M₁ K m) (spqvCutRadius m d) z)ᶜ.indicator
                  fun _ ↦ (1 : ℝ)) t ≤
              ε_tail m / ((d + 1 : ℕ) : ℝ) ^ 6)

/-- Discharges both global `r_UV = ∞` (`∀ δ > 0`) Bridge-II correlator transfer and `J2`'s
    `hlayer3A_transfer` on `Spin4kGroup k` (`2 ≤ k`) from `PureSpin4kCollarOnlyHyp` (**with zero
    `plaqQuarticDefectVar` premise**). -/
theorem hlayer3A_transfer_of_pureSpin4kCollarOnly
    (k : ℕ) (hk : 2 ≤ k) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hpure_col : PureSpin4kCollarOnlyHyp k hk ℓ_conf) :
    (∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ},
      2 * oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
      ∀ {δβ : ℕ → ℝ},
      (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
          (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) *
            twoLoopBetaSchedule (Spin4kGroup k)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
            identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
              (twoLoopBetaSchedule (Spin4kGroup k)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                (canonicalCubeScale
                  (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) n y -
            siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk))
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                    (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk))
                (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) ∧
    (∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ},
      2 * oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
      ∀ {δβ : ℕ → ℝ},
      (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
          (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) *
            twoLoopBetaSchedule (Spin4kGroup k)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
            identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                (twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                  (canonicalCubeScale
                    (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk))
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                  (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                      (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) := by
  obtain ⟨ε₀, hε₀_pos, hcol_all, htail_sp⟩ := hpure_col
  let F_dir := spin4kDiracFaithfulCarrier k hk
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
  have hmain : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D (Spin4kGroup k) L_sp ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k) L_sp ≤
          δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D (Spin4kGroup k) F_dir.wilsonPlaq
          (killingCouplingRatio F_dir L_sp *
            twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
            identityHasenfratzShift F_dir L_sp)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            |siteCorr L_sp.carrier.wilsonPlaq
                (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L_sp.carrier
                  (canonicalCubeScale (killingRatio L_sp) (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr F_dir.wilsonPlaq
                (killingCouplingRatio F_dir L_sp *
                  twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
                  identityHasenfratzShift F_dir L_sp)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_dir
                  (killingAmplitudeRatio F_dir L_sp *
                    canonicalCubeScale F_dir.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio F_dir L_sp *
                    twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
                    identityHasenfratzShift F_dir L_sp)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
    intro M₁ _ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold
    exact hlayer3A_transfer_of_collarCore_and_tail F_dir L_sp
      (MonoidHom.id (Spin4kGroup k)) (carrierOnto L_sp)
      continuous_id Measure.map_id
      (carrierOntoCont L_sp) (carrierOntoSurj L_sp)
      (identityKerFin (Spin4kGroup k)) (carrierOntoKerFin L_sp)
      (fun _ ↦ rfl) hℓ hε₀_pos hcol_all hβc hδ_lo hδ_zero K hK_top hcold
      (fun q_pow ↦ htail_sp hβc hδ_lo hδ_zero K hK_top q_pow)
  refine ⟨fun {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ⦃n⦄ hn {δ}
      hδ ↦ ?_,
    hmain⟩
  have : NeZero M₁ := iM₁
  obtain ⟨r_UV, hr_pos, h3A⟩ := hmain (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold
  by_cases hle : δ ≤ r_UV
  · exact h3A hn hδ hle
  · have hlt : r_UV < δ := lt_of_not_ge hle
    obtain ⟨ε_seq, hε0, hev⟩ := h3A hn hr_pos le_rfl
    refine ⟨ε_seq, hε0, ?_⟩
    filter_upwards [hev] with m hm y hy_sh hy_bl
    have hy_r : y ∈ offDiagShell4D n r_UV := fun i j hij ↦
      (pow_le_pow_left₀ hr_pos.le hlt.le 2).trans (hy_sh i j hij)
    exact hm y hy_r hy_bl

private lemma son_quotientDatum_soOdd_spqv (r : ℕ) (hr : 2 ≤ r) :
    (sonIsCompactConnectedSimpleLieGroup (2 * r + 1) (by omega) (by omega)).quotientDatum =
      (CompactSimpleGaugeFamily.soOdd r hr).toCentralQuotientDatum := by
  have hne3 : 2 * r + 1 ≠ 3 := by omega
  have hnot_ev : ¬Even (2 * r + 1) := by rintro ⟨m, hm⟩; omega
  unfold sonIsCompactConnectedSimpleLieGroup
  rw [dite_eq_right hne3]
  dsimp only
  rw [dite_eq_right hnot_ev]
  have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
  congr 1; simp

private lemma son_quotientDatum_soDodd_spqv (k : ℕ) (hk : 2 ≤ k) :
    (sonIsCompactConnectedSimpleLieGroup (4 * k + 2) (by omega) (by omega)).quotientDatum =
      (CompactSimpleGaugeFamily.soDodd k hk).toCentralQuotientDatum := by
  have hne3 : 4 * k + 2 ≠ 3 := by omega
  have hev : Even (4 * k + 2) := ⟨2 * k + 1, by omega⟩
  have hnot_ev2 : ¬Even ((4 * k + 2) / 2) := by
    have hd : (4 * k + 2) / 2 = 2 * k + 1 := by omega
    rw [hd]; rintro ⟨m, hm⟩; omega
  have hne6 : 4 * k + 2 ≠ 6 := by omega
  unfold sonIsCompactConnectedSimpleLieGroup
  rw [dite_eq_right hne3]
  dsimp only
  rw [dite_eq_left hev, dite_eq_right hnot_ev2, dite_eq_right hne6]
  have hdiv4 : 4 * k / 2 / 2 = k := by omega
  simp [CompactSimpleGaugeFamily.toCentralQuotientDatum, CompactSimpleGaugeFamily.rootType, hdiv4]

private lemma son_quotientDatum_soDeven_spqv (k : ℕ) (hk : 2 ≤ k) :
    (sonIsCompactConnectedSimpleLieGroup (4 * k) (by omega) (by omega)).quotientDatum =
      (CompactSimpleGaugeFamily.soDeven k hk).toCentralQuotientDatum := by
  have hne3 : 4 * k ≠ 3 := by omega
  have hev : Even (4 * k) := ⟨2 * k, by omega⟩
  have hev2 : Even ((4 * k) / 2) := ⟨k, by omega⟩
  unfold sonIsCompactConnectedSimpleLieGroup
  rw [dite_eq_right hne3]
  dsimp only
  rw [dite_eq_left hev, dite_eq_left hev2]
  have hdiv : 4 * k / 4 = k := by omega
  simp [CompactSimpleGaugeFamily.toCentralQuotientDatum, CompactSimpleGaugeFamily.rootType, hdiv]

private lemma continuous_spin4kToSO_spqv {k : ℕ} (hk : 2 ≤
    k) : Continuous (spin4kToSO k hk) := by
  have hv : Continuous
      (fun u : Spin4kGroup k ↦ (u.1.1 : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hvH : Continuous
      (fun u : Spin4kGroup k ↦ (u.1.1 : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ)ᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hv))
  have hmat : Continuous (fun u : Spin4kGroup k ↦ (spin4kToSO k hk u).1.1) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    change Continuous (fun u : Spin4kGroup k ↦
      (((1 / (2 : ℝ) ^ (2 * k)) * frobInner (cliffordGamma k a)
        (u.1.1 * cliffordGamma k b * u.1.1ᴴ) : ℝ) : ℂ))
    have hc_prod : Continuous (fun u : Spin4kGroup k ↦ u.1.1 * cliffordGamma k b * u.1.1ᴴ) :=
      (hv.mul continuous_const).mul hvH
    have hc_frob : Continuous (fun u : Spin4kGroup k ↦
        frobInner (cliffordGamma k a) (u.1.1 * cliffordGamma k b * u.1.1ᴴ)) := by
      simp only [frobInner_apply_sum]
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const.mul ((Complex.continuous_re.comp ((continuous_apply j).comp
          ((continuous_apply i).comp hc_prod))))).add
        (continuous_const.mul ((Complex.continuous_im.comp ((continuous_apply j).comp
          ((continuous_apply i).comp hc_prod)))))
    exact Complex.continuous_ofReal.comp (continuous_const.mul hc_frob)
  exact (hmat.subtype_mk _).subtype_mk _

private lemma spin4kToSO_ker_spec_spqv (k : ℕ) (hk : 2 ≤ k) :
    (spin4kToSO k hk).ker ≤ Subgroup.center (Spin4kGroup k) ∧
    Nat.card (spin4kToSO k hk).ker = 2 := by
  obtain ⟨hsurj, hcent⟩ := spin4kToSO_surjective_and_center k hk
  have hle : (spin4kToSO k hk).ker ≤ Subgroup.center (Spin4kGroup k) := by
    rw [← hcent, ← MonoidHom.comap_bot]; exact Subgroup.comap_mono bot_le
  refine ⟨hle, ?_⟩
  let f : Subgroup.center (Spin4kGroup k) →* SONGroup (4 * k) :=
    { toFun := fun z ↦ spin4kToSO k hk z.1
      map_one' := map_one _
      map_mul' := fun a b ↦ map_mul _ a.1 b.1 }
  have : f.ker.Normal := f.normal_ker
  have hrange : f.range = Subgroup.center (SONGroup (4 * k)) := by
    ext R
    simp only [f, MonoidHom.mem_range, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · rintro ⟨⟨u, huZ⟩, rfl⟩; rw [← hcent] at huZ; exact huZ
    · intro hR; obtain ⟨u, rfl⟩ := hsurj R
      exact ⟨⟨u, by rw [← hcent]; exact hR⟩, rfl⟩
  let ek : f.ker ≃ (spin4kToSO k hk).ker :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun u ↦ ⟨⟨u.1, hle u.2⟩, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eqQ : (Subgroup.center (Spin4kGroup k) ⧸ f.ker) ≃* f.range :=
    QuotientGroup.quotientKerEquivRange f
  have hcard_range : Nat.card f.range = 2 := by
    rw [hrange]; exact son_center_even (4 * k) (by omega) ⟨2 * k, by omega⟩
  have hcZ := spin4k_center_card k hk
  have : Finite (Subgroup.center (Spin4kGroup k)) := Nat.finite_of_card_ne_zero (by omega)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [hcZ, Nat.card_congr eqQ.toEquiv, hcard_range, Nat.card_congr ek] at hlag
  omega

private lemma son_carrier_faithful_spqv (N : ℕ) (hN : 3 ≤ N) (hN4 : N ≠ 4) :
    Function.Injective (sonIsCompactConnectedSimpleLieGroup N hN hN4).carrier.rep.ρ := by
  unfold sonIsCompactConnectedSimpleLieGroup
  by_cases h3 : N = 3
  · subst h3
    rw [dite_eq_left rfl]
    exact (sonFaithfulGaugeCarrier 3 (by decide)).faithful
  · rw [dite_eq_right h3]
    exact (sonFaithfulGaugeCarrier N hN).faithful

private lemma exists_faithful_realization_of_quotient20_spqv
    (F : CompactSimpleGaugeFamily) (hquot : 2 ≤ F.pi1Order) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      ¬ SimplyConnectedSpace G_F ∧
      Function.Injective L_F.carrier.rep.ρ := by
  cases F with
  | suSC _ _ | spinOdd _ _ | sp _ _ | spinDodd _ _ | spinDeven _ _
  | g2 | f4 | e6Sc | e7Sc | e8 =>
      simp [CompactSimpleGaugeFamily.pi1Order] at hquot
  | suQuot r m hr hm2 hmdvd =>
      exact ⟨SUNQuotientGroup r m, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sunQuotIsCompactConnectedSimpleLieGroup r m hr hm2 hmdvd, rfl,
        (sunQuot_simplyConnected_universalCover_and_ymExpect4D r m hr hm2 hmdvd).2.2.1,
        (sunQuotFaithfulGaugeCarrier r m hr hm2 hmdvd).faithful⟩
  | soOdd r hr =>
      have hk := spinOdd_center_and_ker_card r (by omega)
      have hnot_sc : ¬ SimplyConnectedSpace (SONGroup (2 * r + 1)) :=
        not_simplyConnectedSpace_of_nontrivial_centralCover
          (spinOddIsCompactConnectedSimpleLieGroup r hr)
          (spinOddToSO r) (continuous_spinOddToSO r) (surjective_spinOddToSO r (by omega))
          hk.1.le (exists_ne_one_of_ker_card_ge_two_spqv (spinOddToSO r) (by rw [hk.2.2]))
      exact ⟨SONGroup (2 * r + 1), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sonIsCompactConnectedSimpleLieGroup (2 * r + 1) (by omega) (by omega),
        son_quotientDatum_soOdd_spqv r hr, hnot_sc,
        son_carrier_faithful_spqv (2 * r + 1) (by omega) (by omega)⟩
  | psp r hr =>
      have hk := pspCover_ker_spec r hr
      have hnot_sc : ¬ SimplyConnectedSpace (PSpGroup r) :=
        not_simplyConnectedSpace_of_nontrivial_centralCover
          (spIsCompactConnectedSimpleLieGroup r hr)
          (pspCover r) (continuous_pspCover r) (surjective_pspCover r)
          hk.1 (exists_ne_one_of_ker_card_ge_two_spqv (pspCover r) (by rw [hk.2]))
      exact ⟨PSpGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        pspIsCompactConnectedSimpleLieGroup r hr, rfl, hnot_sc,
        (pspFaithfulGaugeCarrier r hr).faithful⟩
  | soDodd k hk =>
      have hk_s := spin4k2ToSO_ker_spec k hk
      have hnot_sc : ¬ SimplyConnectedSpace (SONGroup (4 * k + 2)) :=
        not_simplyConnectedSpace_of_nontrivial_centralCover
          (spin4k2IsCompactConnectedSimpleLieGroup k hk)
          (spin4k2ToSO k hk) (continuous_spin4k2ToSO k hk) (surjective_spin4k2ToSO k hk)
          hk_s.1 (exists_ne_one_of_ker_card_ge_two_spqv (spin4k2ToSO k hk) (by rw [hk_s.2]))
      exact ⟨SONGroup (4 * k + 2), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sonIsCompactConnectedSimpleLieGroup (4 * k + 2) (by omega) (by omega),
        son_quotientDatum_soDodd_spqv k hk, hnot_sc,
        son_carrier_faithful_spqv (4 * k + 2) (by omega) (by omega)⟩
  | psoDodd k hk =>
      have hk_p := psoCover_ker_spec (4 * k + 2) (by omega) ⟨2 * k + 1, by omega⟩
      have hnot_sc : ¬ SimplyConnectedSpace (PSOGroup (4 * k + 2)) :=
        not_simplyConnectedSpace_of_nontrivial_centralCover
          (sonIsCompactConnectedSimpleLieGroup (4 * k + 2) (by omega) (by omega))
          (psoCover (4 * k + 2)) (continuous_psoCover _) (surjective_psoCover _)
          hk_p.1.le (exists_ne_one_of_ker_card_ge_two_spqv (psoCover (4 * k + 2)) (by rw [hk_p.2]))
      exact ⟨PSOGroup (4 * k + 2), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        psoDoddIsCompactConnectedSimpleLieGroup k hk, rfl, hnot_sc,
        (psoDoddFaithfulGaugeCarrier k hk).faithful⟩
  | soDeven k hk =>
      have hk_s := spin4kToSO_ker_spec_spqv k hk
      have hnot_sc : ¬ SimplyConnectedSpace (SONGroup (4 * k)) :=
        not_simplyConnectedSpace_of_nontrivial_centralCover
          (spin4kIsCompactConnectedSimpleLieGroup k hk)
          (spin4kToSO k hk) (continuous_spin4kToSO_spqv hk)
          (spin4kToSO_surjective_and_center k hk).1
          hk_s.1 (exists_ne_one_of_ker_card_ge_two_spqv (spin4kToSO k hk) (by rw [hk_s.2]))
      exact ⟨SONGroup (4 * k), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sonIsCompactConnectedSimpleLieGroup (4 * k) (by omega) (by omega),
        son_quotientDatum_soDeven_spqv k hk, hnot_sc,
        son_carrier_faithful_spqv (4 * k) (by omega) (by omega)⟩
  | ssDeven k hk =>
      have hk_s := semiSpin4kCover_ker_spec k hk
      have hnot_sc : ¬ SimplyConnectedSpace (SemiSpin4kGroup k) :=
        not_simplyConnectedSpace_of_nontrivial_centralCover
          (spin4kIsCompactConnectedSimpleLieGroup k hk)
          (semiSpin4kCover k) (continuous_semiSpin4kCover k) (surjective_semiSpin4kCover k)
          hk_s.1 (exists_ne_one_of_ker_card_ge_two_spqv (semiSpin4kCover k) (by rw [hk_s.2]))
      exact ⟨SemiSpin4kGroup k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        semiSpin4kIsCompactConnectedSimpleLieGroup k hk, rfl, hnot_sc,
        (semiSpin4kFaithfulGaugeCarrier k hk).faithful⟩
  | psoDeven k hk =>
      have hk_p := psoCover_ker_spec (4 * k) (by omega) ⟨2 * k, by omega⟩
      have hnot_sc : ¬ SimplyConnectedSpace (PSOGroup (4 * k)) :=
        not_simplyConnectedSpace_of_nontrivial_centralCover
          (sonIsCompactConnectedSimpleLieGroup (4 * k) (by omega) (by omega))
          (psoCover (4 * k)) (continuous_psoCover _) (surjective_psoCover _)
          hk_p.1.le (exists_ne_one_of_ker_card_ge_two_spqv (psoCover (4 * k)) (by rw [hk_p.2]))
      exact ⟨PSOGroup (4 * k), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        psoDevenIsCompactConnectedSimpleLieGroup k hk, rfl, hnot_sc,
        (psoDevenFaithfulGaugeCarrier k hk).faithful⟩
  | e6Ad =>
      exact ⟨Aperanton.ExceptionalCompactLieGroups4D.E6AdCompactGroup,
        inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        Aperanton.ExceptionalCompactLieGroups4D.e6AdIsCompactConnectedSimpleLieGroup, rfl,
        exceptional_adjoint_not_simplyConnectedSpace.1,
        Aperanton.ExceptionalCompactLieGroups4D.e6AdFaithfulGaugeCarrier.faithful⟩
  | e7Ad =>
      exact ⟨Aperanton.ExceptionalCompactLieGroups4D.E7AdCompactGroup,
        inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        Aperanton.ExceptionalCompactLieGroups4D.e7AdIsCompactConnectedSimpleLieGroup, rfl,
        exceptional_adjoint_not_simplyConnectedSpace.2,
        Aperanton.ExceptionalCompactLieGroups4D.e7AdFaithfulGaugeCarrier.faithful⟩

/-- **`SPQV3c` (`all20_collarOnly_layer3A_master_weld`):**
    Complete `9 + 1 + 10 = 20` Layer-3A synthesis retiring coincident-point `plaqQuarticDefectVar`
    across **all `20`** constructors `F : CompactSimpleGaugeFamily`, and retiring `ε_tail1 /
    ε_tail`
    (`0` open bad-event tail hypotheses!) across **all `10` central-quotient families**:
    1. **All `9` cyclic-center simply-connected families (`isCyclicSCTag20 F.tag = true`):**
       Unconditional (`0` open Layer-3A hypotheses) `J2.hlayer3A_transfer` at `Δβ_1loop = 0`;
    2. **`Spin(4k)` (`F = .spinDeven k hk`, `2 ≤ k`):**
       `r_K = 1 / 2 ≠ 1`, `PureSpin4kCollarOnlyHyp k hk ℓ_conf` (**zero `plaqQuarticDefectVar`
       premise**) implies both global `r_UV = ∞` (`∀ δ > 0`) Bridge-II correlator transfer and
       `J2.hlayer3A_transfer`;
    3. **All `10` non-simply-connected quotient families (`2 ≤ F.pi1Order`):**
       `¬ SimplyConnectedSpace G_F`, `∃ z : π_G.ker, z ≠ 1`, `Function.Injective
       L_F.carrier.rep.ρ`
       proved unconditionally, unconditional `SPQV1c` fixed-`a` `plaqQuarticDefectVar → 0` &
       `SPQV2b` `t ∈ [0, 1]` bad-event tail `ε_tail → 0`, and
       `CollarOnlyBridgeIIHyp → J2.hlayer3A_transfer` at explicit `hasenfratzOneLoopShift`. -/
theorem all20_collarOnly_layer3A_master_weld (F : CompactSimpleGaugeFamily) :
    (isCyclicSCTag20 F.tag = true ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (hfaith : Function.Injective L_F.carrier.rep.ρ),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        identityHasenfratzShift (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 0 ∧
        (∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D G_F (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
              (killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                    4) →
                |siteCorr L_F.carrier.wilsonPlaq (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L_F.carrier
                      (canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) k y -
                  siteCorr (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
                    (killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                      twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith)
                      (killingAmplitudeRatio
                          (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                        canonicalCubeScale (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio
                          (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                        twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
                      (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k), F = .spinDeven k hk ∧
      killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
      (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
        PureSpin4kCollarOnlyHyp k hk ℓ_conf →
        (∀ {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ},
          2 * oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
          ∀ {δβ : ℕ → ℝ},
          (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk))
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                  4) →
              |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                    (canonicalCubeScale
                      (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                    (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                        (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) ∧
        ∀ {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ},
          2 * oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
          ∀ {δβ : ℕ → ℝ},
          (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk))
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                    4) →
                |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                      (canonicalCubeScale
                        (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                      (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                        canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                        twoLoopBetaSchedule (Spin4kGroup k)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                        identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk))
                      (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m)) ∨
    (2 ≤ F.pi1Order ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
        (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
        (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
        (_ : SimplyConnectedSpace G_sc)
        (_L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F)
        (hπG_cont : Continuous π_G)
        (_hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G_F)
        (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
        (hπG_fin : (π_G.ker : Set G_sc).Finite)
        (hπ_fin : (π.ker : Set G_sc).Finite)
        (_hcompat : ∀ u : G_sc, π u = carrierOnto L_F (π_G u)),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        ¬ SimplyConnectedSpace G_F ∧
        Function.Injective L_F.carrier.rep.ρ ∧
        (∃ z : π_G.ker, z ≠ 1) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          CollarOnlyBridgeIIHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj hπG_fin hπ_fin
            ℓ_conf →
          ∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
              ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                  y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) *
                      twoLoopSpacing ℓ_conf M₁ m / 4) →
                  |siteCorr L_F.carrier.wilsonPlaq (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (rescaledCubeField L_F.carrier
                        (canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m)
                        (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y -
                    siteCorr F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc
                        (killingAmplitudeRatio F_sc L_F *
                          canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L_F *
                            twoLoopBetaSchedule G_F L_F β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)) := by
  have hpart := (card_all20_three_way_layer3A_partition.2.2.2.2.2 F).2.2.2.2
  rcases hpart with hcyc | ⟨k, hk, rfl⟩ | hquot
  · refine Or.inl ⟨hcyc, ?_⟩
    obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, _, _, _,
      hq, hrK, hamp, hsh0, h3A⟩ := nineCyclicSC_families_layer3A_unconditional F hcyc
    let _ := i1; let _ := i2; let _ := i3; let _ := i4
    let _ := i5; let _ := i6; let _ := i7; let _ := i8
    have hsh_id : identityHasenfratzShift
        (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 0 := by
      unfold identityHasenfratzShift; exact hsh0
    exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, hq, hrK, hamp, hsh_id, h3A⟩
  · refine Or.inr (Or.inl ⟨k, hk, rfl,
      (spin4k_pureRepChangeBridgeII_and_layer3A_transfer k hk).1,
      fun {_ℓ_c} hℓ hpure_col ↦
          hlayer3A_transfer_of_pureSpin4kCollarOnly k hk hℓ hpure_col⟩)
  · refine Or.inr (Or.inr ⟨hquot, ?_⟩)
    obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, hq, hnot_sc, hfaith_F⟩ :=
      exists_faithful_realization_of_quotient20_spqv F hquot
    let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
    let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
    obtain ⟨G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π_G,
      _, hπG_cont, hπG_surj, hπG_cent, hπG_fin, hπG_haar⟩ :=
      @exists_simplyConnected_universalCover_onto_group G_F iG1 iG2 iG3 iG4 iG5 iG6 iG7 iG8 L_F
    let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
    let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
    obtain ⟨d_sc, ⟨F_sc⟩⟩ := exists_faithfulGaugeCarrier_of_simple G_sc L_sc
    let π : G_sc →* carrierRange L_F := (carrierOnto L_F).comp π_G
    have hπ_cont : Continuous π := (carrierOntoCont L_F).comp hπG_cont
    have hπ_surj : Function.Surjective π := (carrierOntoSurj L_F).comp hπG_surj
    have hπ_cent : π.ker ≤ Subgroup.center G_sc := by
      have hcl : IsClosed (π.ker : Set G_sc) := isClosed_eq hπ_cont continuous_const
      rcases L_sc.hClosedNormal_dichotomy π.ker (MonoidHom.normal_ker π) hcl with htop | hle
      · exfalso
        refine (carrierRangeGaugeCarrier L_F).not_mul_comm fun a b ↦ ?_
        obtain ⟨ua, rfl⟩ := hπ_surj a; obtain ⟨ub, rfl⟩ := hπ_surj b
        have ha1 : π ua = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ua)
        have hb1 : π ub = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ub)
        rw [ha1, hb1]
      · exact hle
    have hπ_fin : (π.ker : Set G_sc).Finite := L_sc.hCenter_finite.subset hπ_cent
    let _ : Fintype π_G.ker := hπG_fin.fintype
    have hex_z : ∃ z : π_G.ker, z ≠ 1 :=
      (nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0} hnot_sc π_G hπG_cont
        hπG_surj).1
    refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, hπG_cont, hπG_haar, hπ_cont, hπ_surj, hπG_fin, hπ_fin, (fun _ ↦ rfl),
      hq, hnot_sc, hfaith_F, hex_z,
      fun {_ℓ_conf} hℓ hcol {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold
          ↦ ?_⟩
    have : NeZero M₁ := iM₁
    exact hlayer3A_transfer_of_collarOnlyBridgeII F_sc L_F π_G π hπG_cont hπG_surj hπG_cent
      hπG_haar hπ_cont hπ_surj hπG_fin hπ_fin (fun _ ↦ rfl) hfaith_F hℓ hcol
      (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold

/-!
## Section 4 (`SPQV4`): Concrete `SU(3)`, `Spin(8)`, and `SU(2) → SO(3)` Instantiations
-/

/-- **`SPQV4a` (`su3_spqv_quarticVar_and_badTail_unconditional` — zero open hypotheses):**
    Concrete `SU(3)` (`SUNGroup 3`) instantiation of `SPQV1` and `SPQV2`:
    1. `SimplyConnectedSpace (SUNGroup 3)` and `killingCouplingRatio = 1`;
    2. Unconditional `O(|a|⁻⁸ (log β_sc)⁴ / β_sc⁴)` bound and fixed-`a` `Tendsto ... 0`
       for
       `plaqQuarticDefectVar` on `cube4 (2 * n)`;
    3. Unconditional uniform `t ∈ [0, 1]` rescaled `(d + 1)⁻⁶` bad-event tail `ε_tail → 0`
       at
       `spqvCutRadius m d` along `(twoLoopBetaSchedule, superAlphaSchedule)` for every
       `q_pow : ℕ`. -/
theorem su3_spqv_quarticVar_and_badTail_unconditional :
    SimplyConnectedSpace (SUNGroup 3) ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 3 (by decide))
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) = 1 ∧
    (∃ C_var : ℝ, 0 < C_var ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β_sc : ℝ}, 2 ≤ β_sc → ∀ (a : ℝ),
        0 ≤ plaqQuarticDefectVar (sunFaithfulGaugeCarrier 3 (by decide))
          (sunIsCompactConnectedSimpleLieGroup 3 (by decide))
          (MonoidHom.id (SUNGroup 3)) β_sc M a ∧
        plaqQuarticDefectVar (sunFaithfulGaugeCarrier 3 (by decide))
          (sunIsCompactConnectedSimpleLieGroup 3 (by decide))
          (MonoidHom.id (SUNGroup 3)) β_sc M a ≤
          C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4) ∧
    (∀ {β_m : ℕ → ℝ}, Tendsto β_m atTop atTop →
      ∀ {M_m n_m : ℕ → ℕ} [∀ m : ℕ, NeZero (M_m m)],
      (∀ m : ℕ, M_m m = 2 * n_m m) → ∀ (a : ℝ),
      Tendsto (fun m : ℕ ↦ plaqQuarticDefectVar (sunFaithfulGaugeCarrier 3 (by decide))
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide))
        (MonoidHom.id (SUNGroup 3)) (β_m m) (M_m m) a) atTop (𝓝 0)) ∧
    (∀ {ε₀ ℓ_conf : ℝ}, 0 < ε₀ → 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁] {β_cross : ℝ},
      2 * oneLoopBetaSlope4D (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) ≤ β_cross →
      ∀ {δβ : ℕ → ℝ},
      (∀ m : ℕ, -oneLoopBetaSlope4D (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ) (Δβ : ℝ) (q_pow : ℕ),
      ∃ ε_tail : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_tail m) ∧
          Tendsto ε_tail atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (d : ℕ)
          (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          4 * |canonicalCubeScale
                (killingRatio (sunIsCompactConnectedSimpleLieGroup 3 (by decide)))
                (twoLoopSpacing ℓ_conf M₁) m| ^ q_pow *
            bridgeIIPlaqSupBound 3
              (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).repDim
              (@Fintype.card (MonoidHom.id (SUNGroup 3)).ker
                (identityKerFin (SUNGroup 3)).fintype)
              (twoLoopBetaSchedule (SUNGroup 3)
                (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap (SUNGroup 3) (SUNGroup 3) _ _ _ _ _ 3
                  (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                  (identityKerFin (SUNGroup 3)).fintype)
                (twoLoopSpacing ℓ_conf M₁) m)
              (killingCouplingRatio (sunFaithfulGaugeCarrier 3 (by decide))
                  (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) *
                twoLoopBetaSchedule (SUNGroup 3)
                  (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) β_cross δβ m + Δβ) *
            duhamelActionExpect (linkHaar4D (SUNGroup 3) (cube4 (twoLoopTorusSide M₁ K m)))
              (wilsonAction4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
                (killingCouplingRatio (sunFaithfulGaugeCarrier 3 (by decide))
                    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) *
                  twoLoopBetaSchedule (SUNGroup 3)
                    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) β_cross δβ m + Δβ))
              (wilsonAction4D
                (@sheetTamedCoverPlaq (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                  (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                  (identityKerFin (SUNGroup 3)).fintype
                  (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq
                  (twoLoopBetaSchedule (SUNGroup 3)
                    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap (SUNGroup 3) (SUNGroup 3) _ _ _ _ _ 3
                      (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                      (identityKerFin (SUNGroup 3)).fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule (SUNGroup 3)
                  (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) β_cross δβ m))
              ((shiftedSpanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) ε₀
                  (twoLoopTorusSide M₁ K m) (spqvCutRadius m d) z)ᶜ.indicator
                fun _ ↦ (1 : ℝ)) t ≤
            ε_tail m / ((d + 1 : ℕ) : ℝ) ^ 6) := by
  let F₃ := sunFaithfulGaugeCarrier 3 (by decide)
  let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
  have hrK : killingCouplingRatio F₃ L₃ = 1 := by
    have hk_pos : 0 < killingRatio L₃ := killingRatio_pos L₃
    have heq : F₃.c_R = killingRatio L₃ := rfl
    unfold killingCouplingRatio; rw [heq]; exact div_self hk_pos.ne'
  have h1b := plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound F₃ L₃
    (MonoidHom.id (SUNGroup 3)) continuous_id (carrierOnto L₃)
    (carrierOntoCont L₃) (carrierOntoSurj L₃) (carrierOntoKerFin L₃) (fun _ ↦ rfl)
  have h1c := plaqQuarticDefectVar_tendsto_zero_evenBox F₃ L₃
    (MonoidHom.id (SUNGroup 3)) continuous_id (carrierOnto L₃)
    (carrierOntoCont L₃) (carrierOntoSurj L₃) (carrierOntoKerFin L₃) (fun _ ↦ rfl)
  refine ⟨inferInstance, hrK, h1b, h1c.2,
      fun {ε₀ ℓ_conf} hε₀ hℓ {M₁} iM₁ {_β_cross} hβc
    {_δβ} hδ_lo hδ_zero K Δβ q_pow ↦ ?_⟩
  have : NeZero M₁ := iM₁
  let _ : Fintype (MonoidHom.id (SUNGroup 3)).ker := (identityKerFin (SUNGroup 3)).fintype
  have hid_cent : (MonoidHom.id (SUNGroup 3)).ker ≤ Subgroup.center (SUNGroup 3) := by
    rw [MonoidHom.ker_id]; exact bot_le
  obtain ⟨_, _, _, _, _,
      hpart2_3⟩ := duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox F₃ L₃
    (MonoidHom.id (SUNGroup 3)) continuous_id Function.surjective_id hid_cent F₃.faithful hε₀
  exact hpart2_3 hℓ hβc hδ_lo hδ_zero K Δβ q_pow

/-- **`SPQV4b` (`spin8_collarOnly_and_tOne_sharpness_weld`):**
    Concrete `Spin(8)` (`Spin4kGroup 2`) instantiation of `SPQV1`–`SPQV3`:
    1. `SimplyConnectedSpace (UnivCover (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))`,
       `killingCouplingRatio = 1 / 2`, and `killingAmplitudeRatio = 1 / 2`;
    2. Unconditional `O(|a|⁻⁸ (log β_sc)⁴ / β_sc⁴)` `plaqQuarticDefectVar` decay
       (`SPQV1b`);
    3. Compiled `t = 1` untamed degeneracy witness `z_minus ≠ 1` (`SPQV2c.2`);
    4. `PureSpin4kCollarOnlyHyp 2 le_rfl ℓ_conf` (**requiring zero `plaqQuarticDefectVar`
       premise!**) implies global `r_UV = ∞` (`∀ δ > 0`) Bridge-II correlator transfer and,
       given
       `[SimplyConnectedSpace (Spin4kGroup 2)]`, welds into `GroundedYangMills4D (Spin4kGroup 2)`
       and `ClayCompleteYangMills4D (Spin4kGroup 2)`. -/
theorem spin8_collarOnly_and_tOne_sharpness_weld :
    SimplyConnectedSpace (UnivCover (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    (∃ C_var : ℝ, 0 < C_var ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β_sc : ℝ}, 2 ≤ β_sc → ∀ (a : ℝ),
        0 ≤ plaqQuarticDefectVar (spin4kDiracFaithfulCarrier 2 le_rfl)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (MonoidHom.id (Spin4kGroup 2)) β_sc M a ∧
        plaqQuarticDefectVar (spin4kDiracFaithfulCarrier 2 le_rfl)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (MonoidHom.id (Spin4kGroup 2)) β_sc M a ≤
          C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4) ∧
    (∃ z_minus : Spin4kGroup 2, z_minus ≠ 1 ∧
      ∀ (β_sc β_G : ℝ),
        duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_sc β_G 1 z_minus
              =
        duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_sc β_G 1 1) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      PureSpin4kCollarOnlyHyp 2 le_rfl ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ},
        2 * oneLoopBetaSlope4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ β_cross →
        ∀ {δβ : ℕ → ℝ},
        (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
            (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
              twoLoopBetaSchedule (Spin4kGroup 2)
                (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
              identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
                (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            |siteCorr (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
                (twoLoopBetaSchedule (Spin4kGroup 2)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier
                  (canonicalCubeScale
                    (killingRatio (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule (Spin4kGroup 2)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
                (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                  twoLoopBetaSchedule (Spin4kGroup 2)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier 2 le_rfl)
                  (killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                    canonicalCubeScale (spin4kDiracFaithfulCarrier 2 le_rfl).c_R
                      (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                    twoLoopBetaSchedule (Spin4kGroup 2)
                      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
                      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
                  (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) ∧
    (∀ [SimplyConnectedSpace (Spin4kGroup 2)] {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
        2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ β_sc₀ →
        ∀ {δβ_sc : ℕ → ℝ},
        (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ δβ_sc m) →
        Tendsto δβ_sc atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₀ δβ_sc m)
            (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤
                δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
                (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₁
                    δβ_sc₁ m)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSpanningCutSetLayer2AHyp (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
              (spin4kDiracFaithfulCarrier 2 le_rfl) ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₁
                  δβ_sc₁)) →
        PureSpin4kCollarOnlyHyp 2 le_rfl ℓ_conf →
        Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
          (iFinKerG := (identityKerFin (Spin4kGroup 2)).fintype)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (spin4kDiracFaithfulCarrier 2 le_rfl)
          (MonoidHom.id (Spin4kGroup 2))
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ℓ_conf
          (identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) →
        Nonempty (GroundedYangMills4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) ∧
        Nonempty (ClayCompleteYangMills4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))) := by
  have hsp := spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl
  let F₈ := spin4kDiracFaithfulCarrier 2 le_rfl
  let L₈ := spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl
  have h1b := plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound F₈ L₈
    (MonoidHom.id (Spin4kGroup 2)) continuous_id (carrierOnto L₈)
    (carrierOntoCont L₈) (carrierOntoSurj L₈) (carrierOntoKerFin L₈) (fun _ ↦ rfl)
  refine ⟨inferInstance, hsp.1, hsp.2.2.1, h1b,
    duhamelBridgePlaq_pureRep_compactSub_and_spin8_tOne_degeneracy.2,
    fun {_ℓ_conf} hℓ hcol ↦ (hlayer3A_transfer_of_pureSpin4kCollarOnly 2 le_rfl hℓ hcol).1,
    fun _ {_ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ_sc₀ {_δβ_sc} hδ_sc_lo hδ_sc_zero hcold
        h2A hcol h3B ↦ ?_⟩
  have hw := spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
    L₈ F₈ L₈ (MonoidHom.id (Spin4kGroup 2)) (identityKerFin (Spin4kGroup 2))
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A
    (identityHasenfratzShift F₈ L₈)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold_m ↦
      (hlayer3A_transfer_of_pureSpin4kCollarOnly 2 le_rfl hℓ hcol).2
        hβc hδ_lo hδ_zero K hK_top hcold_m)
    h3B
  exact ⟨hw.1, hw.2.1⟩

/-- **`SPQV4c` (`su2_so3_collarOnly_and_clayComplete4D_weld`):**
    Concrete `SU(2) → SO(3)` (`SUNGroup 2 →* SONGroup 3`) instantiation of `SPQV1`–`SPQV3`:
    1. `¬ SimplyConnectedSpace (SONGroup 3)`, `killingCouplingRatio = 4`,
       `killingAmplitudeRatio = 32 / 3`, `hasenfratzOneLoopShift = -5 / 8`, and
       `Function.Injective so3IsCompactConnectedSimpleLieGroup.carrier.rep.ρ`;
    2. Unconditional fixed-`a` `plaqQuarticDefectVar → 0` (`SPQV1c.2`) and unconditional uniform
       `t ∈ [0, 1]` rescaled `(d + 1)⁻⁶` bad-event tail `ε_tail → 0` (`SPQV2b.2.2.2`);
    3. `CollarOnlyBridgeIIHyp` (**requiring zero `plaqQuarticDefectVar` premise AND zero
       `ε_tail1 / ε_tail` premises!**) welds into `GroundedYangMills4D (SONGroup 3)` and
       `ClayCompleteYangMills4D (SONGroup 3)` at `-5 / 8`. -/
theorem su2_so3_collarOnly_and_clayComplete4D_weld :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 4 ∧
    killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    Function.Injective so3IsCompactConnectedSimpleLieGroup.carrier.rep.ρ ∧
    (∀ {β_m : ℕ → ℝ}, Tendsto β_m atTop atTop →
      ∀ {M_m n_m : ℕ → ℕ} [∀ m : ℕ, NeZero (M_m m)],
      (∀ m : ℕ, M_m m = 2 * n_m m) → ∀ (a : ℝ),
      Tendsto (fun m : ℕ ↦ plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group (β_m m) (M_m m) a)
        atTop (𝓝 0)) ∧
    (∀ {ε₀ ℓ_conf : ℝ}, 0 < ε₀ → 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁] {β_cross : ℝ},
      2 * oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ β_cross →
      ∀ {δβ : ℕ → ℝ},
      (∀ m : ℕ, -oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤
          δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ) (Δβ : ℝ) (q_pow : ℕ),
      ∃ ε_tail : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_tail m) ∧
          Tendsto ε_tail atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (d : ℕ)
          (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          4 * |canonicalCubeScale (killingRatio so3IsCompactConnectedSimpleLieGroup)
                (twoLoopSpacing ℓ_conf M₁) m| ^ q_pow *
            bridgeIIPlaqSupBound 2 so3IsCompactConnectedSimpleLieGroup.repDim
              (@Fintype.card sun2ToSO3Group.ker sun2ToSO3GroupKerFin.fintype)
              (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap (SUNGroup 2) (SONGroup 3) _ _ _ _ _ 2
                  (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group sun2ToSO3GroupKerFin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m)
              (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
                  so3IsCompactConnectedSimpleLieGroup *
                twoLoopBetaSchedule (SONGroup 3)
                  so3IsCompactConnectedSimpleLieGroup β_cross δβ m + Δβ) *
            duhamelActionExpect (linkHaar4D (SUNGroup 2) (cube4 (twoLoopTorusSide M₁ K m)))
              (wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
                (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
                    so3IsCompactConnectedSimpleLieGroup *
                  twoLoopBetaSchedule (SONGroup 3)
                    so3IsCompactConnectedSimpleLieGroup β_cross δβ m + Δβ))
              (wilsonAction4D
                (@sheetTamedCoverPlaq (SUNGroup 2) (SONGroup 3) _ _ _ 2
                  (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group sun2ToSO3GroupKerFin.fintype
                  so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  (twoLoopBetaSchedule (SONGroup 3)
                    so3IsCompactConnectedSimpleLieGroup β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap (SUNGroup 2) (SONGroup 3) _ _ _ _ _ 2
                      (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group
                      sun2ToSO3GroupKerFin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule (SONGroup 3)
                  so3IsCompactConnectedSimpleLieGroup β_cross δβ m))
              ((shiftedSpanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) ε₀
                  (twoLoopTorusSide M₁ K m) (spqvCutRadius m d) z)ᶜ.indicator
                fun _ ↦ (1 : ℝ)) t ≤
            ε_tail m / ((d + 1 : ℕ) : ℝ) ^ 6) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀ →
        ∀ {δβ_sc : ℕ → ℝ},
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc m) →
        Tendsto δβ_sc atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
            (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤
                δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
                (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁ δβ_sc₁
                    m)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
              (sunFaithfulGaugeCarrier 2 le_rfl) ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁ δβ_sc₁))
                  →
        CollarOnlyBridgeIIHyp (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group sun2ToSO3Carrier
          sun2ToSO3Group_continuous_surjective_compat.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
          sun2ToSO3GroupKerFin sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ℓ_conf →
        Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := sun2ToSO3GroupKerFin.fintype)
          (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group so3IsCompactConnectedSimpleLieGroup
          ℓ_conf
          (hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
            sun2ToSO3Carrier_continuous_surjective_finiteKer.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) →
        Nonempty (GroundedYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup) ∧
        Nonempty (ClayCompleteYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup)) := by
  let _ : Fintype sun2ToSO3Group.ker := sun2ToSO3GroupKerFin.fintype
  have hd := su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hfaith3 : Function.Injective so3IsCompactConnectedSimpleLieGroup.carrier.rep.ρ :=
    (sonFaithfulGaugeCarrier 3 (by decide)).faithful
  have hcentG : sun2ToSO3Group.ker ≤ Subgroup.center (SUNGroup 2) := by
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    have hcl : IsClosed (sun2ToSO3Group.ker : Set (SUNGroup 2)) :=
      isClosed_eq hpG.1 continuous_const
    rcases L₂.hClosedNormal_dichotomy sun2ToSO3Group.ker
      (MonoidHom.normal_ker _) hcl with htop | hle
    · exfalso
      refine so3IsCompactConnectedSimpleLieGroup.carrier.not_mul_comm fun a b ↦ ?_
      obtain ⟨ua, rfl⟩ := hpG.2.1 a; obtain ⟨ub, rfl⟩ := hpG.2.1 b
      have ha1 : sun2ToSO3Group ua = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ua)
      have hb1 : sun2ToSO3Group ub = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ub)
      rw [ha1, hb1]
    · exact hle
  have hhaar : Measure.map sun2ToSO3Group (probHaar (SUNGroup 2)) = probHaar (SONGroup 3) :=
    probHaar_map_of_continuous_surjective sun2ToSO3Group hpG.1 hpG.2.1
  have h1c := plaqQuarticDefectVar_tendsto_zero_evenBox
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Group hpG.1 sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 hpG.2.2
  refine ⟨hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hfaith3, h1c.2,
    fun {ε₀ ℓ_conf} hε₀ hℓ {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K Δβ
        q_pow ↦ ?_,
    fun {_ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ_sc₀ {_δβ_sc} hδ_sc_lo hδ_sc_zero hcold h2A
        hcol h3B ↦ ?_⟩
  · have : NeZero M₁ := iM₁
    obtain ⟨_, _, _, _, _, hpart2_23⟩ := duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Group hpG.1 hpG.2.1 hcentG hfaith3 hε₀
    exact hpart2_23 hℓ hβc hδ_lo hδ_zero K Δβ q_pow
  · have hw := centralCover_clusterFree_clayComplete4D_of_collarOnlyBridgeII
      (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Group sun2ToSO3Carrier hpG.1 hpG.2.1 hcentG hhaar hpC.1 hpC.2.1
      sun2ToSO3GroupKerFin hpC.2.2 hpG.2.2 hfaith3 hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero
      hcold h2A hcol h3B
    exact ⟨hw.1, hw.2.1⟩

end

end Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
