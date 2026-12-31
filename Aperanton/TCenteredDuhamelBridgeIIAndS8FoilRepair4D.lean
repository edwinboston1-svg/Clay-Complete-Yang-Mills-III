/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
import Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D

/-!
# Exact Interpolated-Centering Gibbs Duhamel Bridge II, Quantitative Centering-Shift Divergence
# Foil, and Zero-Shift Dyadic Combes-Thomas Layer-3A Welds

WHAT IT BINDS. Four-dimensional Haar-Wilson expectations, separated-shell lattice correlation
functions, the sheet-tamed and faithful cover actions along the two-loop coupling and super-alpha
schedules, and the four-layer complete Yang-Mills target structures across finite central covers
and chiral spin covers.

WHAT THE MODULE PROVES.

1. Quantitative two-point centering-shift divergence and refutation foil:
   - `uncentered_bridgeII_twoPoint_shift_tendsto_atTop_foil`
   - `poly_meanShift_refutes_separatedShell_and_combesThomas_s8`
   Whenever the cover-versus-tamed cube-cell mean shift decays no faster than an inverse power of
   the two-loop coupling along the dyadic refinement schedule, the fourth-power canonical cube
   scale drives the uncentered two-point intermediate split to positive infinity, refuting the
   vanishing centering-shift conjunct of the separated-shell, growing-near-radius, and
   Combes-Thomas collar bundles.

2. Exact all-arity interpolated-centering Gibbs Duhamel derivative and integral identity:
   - `tCenteredActionField`
   - `tCenteredBridgeCellField`
   - `hasDerivAt_tCenteredActionExpect_prod_and_ftc`
   - `siteCorr_sheetTamed_sub_faithful_eq_tCentered_plaqCov_integral`
   Centering each observable at the interpolated Gibbs expectation along every parameter in the
   unit interval matches the faithful-centered and tamed-centered fields at the two endpoints,
   maintains exact zero mean throughout the interpolation, and yields a closed-form
   Fundamental-Theorem-of-Calculus integral of connected interpolated-centering Duhamel covariances
   with zero centering-shift error and identical vanishing of the leave-one-out subtraction sum at
   arity two.

3. Zero-shift dyadic Combes-Thomas Layer-3A transfers and complete target weld:
   - `hlayer3A_transfer_of_tCentered_dyadic_combesThomas`
   - `spin4k_hlayer3A_transfer_of_tCentered_dyadic_combesThomas`
   - `clayComplete4D_of_tCentered_dyadic_combesThomas`
   Combines the zero-shift interpolated-centering Duhamel integral with dyadic-radius ball
   Combes-Thomas collar decay and unconditional interpolated spanning-cut-set Peierls bad-tail
   suppression to discharge the Layer-3A transfer contract across finite central covers and chiral
   spin groups and weld directly into the complete four-dimensional Yang-Mills target without any
   centering-shift or fixed-radius Cauchy-Schwarz hypothesis.
GRADE AT ENTRY (2026-12-08, the desk; root 964; the text read has the digest
903181975 209157).

WHAT IT BINDS. Wilson's expectation on the cubes of the two-loop torus tower for a simply
connected cover G_sc and a central quotient G, the cell field of the pulled-back plaquette
function with its means under the faithful action of the cover and under the sheet-tamed
action, the rescaled site correlators siteCorr of the two, the interpolated Gibbs weight
between two actions with its mean duhamelActionExpect and covariance duhamelActionCov, the
conditional weight of a ball with its bulk and collar actions, the shifted spanning-cut-set
event, the three collar statements of the quotient line (SeparatedShellCollarBridgeIIHyp,
the finish line's S8; GrowingNearRadiusCollarBridgeIIHyp; CombesThomasGoodEventCollarHyp),
the Layer-3A transfer and the first three finish-line structures of a central quotient.

WHAT IT PROVES.
(1) uncentered_bridgeII_twoPoint_shift_tendsto_atTop_foil,
    poly_meanShift_refutes_separatedShell_and_combesThomas_s8: S8 AS WRITTEN IS FALSE WHEN
    THE TWO MEANS DIFFER BY AN INVERSE POWER OF THE DIAL. The two-point correlator of the
    cell field centred at the mean of ONE action, taken under the OTHER action, differs from
    the properly centred one by the square of the rescaling times the difference of the two
    means. FROM hshift_lb (eventually the difference of the two means is at least
    c_0 / beta^k in absolute value, c_0 > 0) along a cold two-loop schedule: that difference
    of correlators tends to plus infinity, and the three collar statements, S8 among them,
    are false.
(2) tCenteredActionField, tCenteredBridgeCellField,
    hasDerivAt_tCenteredActionExpect_prod_and_ftc,
    siteCorr_sheetTamed_sub_faithful_eq_tCentered_plaqCov_integral: THE CENTRING THAT FOLLOWS
    THE INTERPOLATION. For bounded measurable actions and observables on a probability
    space: the observable centred at its mean under the interpolated weight at t has mean 0
    at every t; the derivative in t of the mean of the product of n such observables is the
    covariance of the product with the difference of the actions minus the sum of the
    leave-one-out terms, the difference between t = 1 and t = 0 is the integral of that
    derivative, and at n = 2 the leave-one-out sum is 0. On the lattice: the difference of
    the correlator of the cover (centred at the cover's mean) and of the sheet-tamed
    correlator (centred at its own mean) is the integral over [0, 1] of the sum over the
    plaquettes of these connected covariances, at every arity and every configuration, with
    no remainder.
(3) hlayer3A_transfer_of_tCentered_dyadic_combesThomas,
    spin4k_hlayer3A_transfer_of_tCentered_dyadic_combesThomas,
    clayComplete4D_of_tCentered_dyadic_combesThomas: THE TRANSFER AND THE WELD FROM A DECAY
    IN A BALL AND TWO BOUNDS OF THE CENTRED COVARIANCES. FROM hct_ball (for every torus,
    every radius R >= 1, EVERY continuous function s_loc on the cover bounded by B_s, EVERY
    real beta_loc, every continuous function of the links next to the centre bounded by B_f,
    every outside configuration in the shifted spanning-cut-set event and every tilt: the
    covariance, under the weight of the ball, of the function at the centre with the change
    of one collar plaquette is at most C_ct B_f (1 + |beta_loc| B_s) e^(-gamma_ct R), with
    ONE pair C_ct, gamma_ct), the Bridge-I statement hbI_cond, and hnr_tcent, hfar_tcent
    (the centred covariances of the product of the fields with the action difference of a
    plaquette at distance below, and at or above, the radius 2^(m/2) + 4 are at most
    eps(m) / (distance + 1)^6 with eps(m) tending to 0): the Layer-3A transfer for a finite
    central cover and for Spin(4k) over its semispin quotient; and with the Layer-2A bundle
    along the cold faithful two-loop schedules and the central-cover Layer-3B statement, the
    structures GroundedYangMills4D, ClayCompleteYangMills4D and
    ClayCompleteFaithfulYangMills4D of the quotient.

HOW IT MEETS THE OTHER ROOTS. It is on the quotient line (S8), beside the count of root 961
(the simply connected groups do not use it). (1) puts S8 on a bed: the statement compares
correlators centred at two different means, and it cannot hold unless the two means agree
faster than every inverse power of the dial; so S8 is to be asked in the centring of (2),
where the identity has no shift term. (2) is that identity, with no hypothesis. (3) names
what replaces S8: hbI_cond, hnr_tcent, hfar_tcent and hct_ball. ON hct_ball (ARGUED, not
compiled): it is asked of every s_loc and every beta_loc with one rate gamma_ct; at the
carrier's own plaquette function and a large beta_loc it is a decay length in lattice
units bounded at every dial value, and the weld reads it only at the functions and dial
values of the schedule, at the radius 2^(m/2) + 4, which is below the scale of the box at
the index m. It is to be put on a bed and restated at the instances that the proof reads
before work is built on it.

ITS STRENGTH. (2) has no hypothesis beyond the ones it names. (1) takes hshift_lb. (3) takes
hct_ball, hbI_cond, hnr_tcent, hfar_tcent (and, for the structures, the Layer-2A bundle and
the central-cover Layer-3B statement); no statement of the module derives them.

THE DOMAIN OF ITS THEOREMS. (1): a compact group G_sc with a faithful carrier, a compact
connected simple Lie group G, a continuous surjection with finite central kernel, cold
two-loop schedules. (2): every probability space with bounded measurable actions and
observables; every cover and quotient as in (1), every cube, every arity. (3): finite
central covers of compact connected simple Lie groups with a faithful carrier of the
quotient; Spin(4k) for k >= 2; simply connected covers for the structures.

THE CONTROL WORKS: the false claim (the field centred along the interpolation, at the scale
Z = 0, equals 1; it is 0 by its definition) is rejected with a type mismatch at the claim,
LEAN_RC=1. Every one of the nine names of the module's header is a declaration of the
module; its probe has nine axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.TCenteredDuhamelBridgeIIAndS8FoilRepair4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix InnerProductSpace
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
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D

noncomputable section

private lemma ymExpect4D_mono_tcdb
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {f g : (Link4D N → G) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ U, f U ≤ g U) :
    ymExpect4D G s β N f ≤ ymExpect4D G s β N g := by
  have hnn := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N
    (F := fun U ↦ g U - f U) (fun U ↦ sub_nonneg.mpr (hfg U))
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (F := g) (F' := f) hg hf] at hnn
  linarith

/-! ## Section 1. Quantitative Two-Point Centering-Shift Divergence & Refutation Foil -/

private lemma canonicalTwoPointShellWitness_mem :
    let y₀ : SpacetimeN 2 := fun i μ ↦ if i = (1 : Fin 2) ∧ μ = (0 : Fin 4) then 1 else 0
    y₀ ∈ offDiagShell4D 2 1 ∧ ∀ {R : ℝ}, 1 ≤ R → y₀ ∈ ballN 2 R := by
  intro y₀
  refine ⟨fun i j hij ↦ ?_, fun {R} hR i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · unfold euclidNormSq4
      rw [Fin.sum_univ_four]
      dsimp only [y₀, Pi.sub_apply]
      norm_num
    · unfold euclidNormSq4
      rw [Fin.sum_univ_four]
      dsimp only [y₀, Pi.sub_apply]
      norm_num
    · exact (hij rfl).elim
  · have hsq1 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
    fin_cases i
    · unfold euclidNormSq4
      rw [Fin.sum_univ_four]
      dsimp only [y₀]
      norm_num; positivity
    · unfold euclidNormSq4
      rw [Fin.sum_univ_four]
      dsimp only [y₀]
      have habs1 : (1 : ℝ) ≤ |R| := le_trans hR (le_abs_self R)
      norm_num
      linarith

private lemma twoLoopBetaSchedule_linear_upper_tcdb
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ᶠ m : ℕ in atTop,
      0 < twoLoopBetaSchedule G L β_cross δβ m ∧
      twoLoopBetaSchedule G L β_cross δβ m ≤ C_G * ((m : ℝ) + 1) := by
  have hc₁_pos : 0 < oneLoopBetaSlope4D G L := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hβ_pos := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos two_pos
    linarith
  set c₁ : ℝ := oneLoopBetaSlope4D G L
  set C_G : ℝ := |β_cross| + c₁ + c₁ * (|β_cross| / c₁ + 1) + 2
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  refine ⟨C_G, hCG_pos, ?_⟩
  filter_upwards [hδ_zero.eventually (Metric.ball_mem_nhds 0 one_pos)] with m hδ_m
  rw [Real.dist_eq, sub_zero] at hδ_m
  refine ⟨hβ_pos m, ?_⟩
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  unfold twoLoopBetaSchedule
  have hb_ge2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁_pos).mpr (by linarith)
  have hmlg : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm_nn hlog2_pos.le
  have harg_gt1 : 1 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by linarith
  have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
      (|β_cross| / c₁ + 1) * ((m : ℝ) + 1) := by
    have hsub := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one harg_gt1)
    have hb_le : β_cross / c₁ ≤ |β_cross| / c₁ :=
      div_le_div_of_nonneg_right (le_abs_self β_cross) hc₁_pos.le
    have hmlg_le : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le1 hm_nn
    have hq : 0 ≤ (|β_cross| / c₁) * (m : ℝ) :=
      mul_nonneg (div_nonneg (abs_nonneg β_cross) hc₁_pos.le) hm_nn
    have hr : (|β_cross| / c₁ + 1) * ((m : ℝ) + 1) =
        |β_cross| / c₁ + (m : ℝ) + (|β_cross| / c₁) * (m : ℝ) + 1 := by ring
    linarith
  have h2l : c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
      c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) := by
    have hlg_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      (Real.log_pos harg_gt1).le
    have h51 : c₁ * (51 / 121 : ℝ) ≤ c₁ := mul_le_of_le_one_right hc₁_pos.le (by norm_num)
    exact (mul_le_mul_of_nonneg_right h51 hlg_nn).trans
      (mul_le_mul_of_nonneg_left hlog_le hc₁_pos.le)
  have hδ_hi : δβ m ≤ 1 := (le_abs_self _).trans hδ_m.le
  have hbc : β_cross ≤ |β_cross| := le_abs_self β_cross
  have hmc : (m : ℝ) * (c₁ * Real.log 2) ≤ c₁ * (m : ℝ) := by
    calc (m : ℝ) * (c₁ * Real.log 2) = c₁ * ((m : ℝ) * Real.log 2) := by ring
      _ ≤ c₁ * ((m : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2_le1 hm_nn) hc₁_pos.le
      _ = c₁ * (m : ℝ) := by ring
  have hbc_m : |β_cross| ≤ |β_cross| * ((m : ℝ) + 1) :=
    le_mul_of_one_le_right (abs_nonneg β_cross) hm1_ge1
  have hr_CG : C_G * ((m : ℝ) + 1) =
      |β_cross| * ((m : ℝ) + 1) + c₁ * (m : ℝ) + c₁ +
        c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) + 2 * (m : ℝ) + 2 := by
    dsimp only [C_G]; ring
  change β_cross + (m : ℝ) * (c₁ * Real.log 2) +
    c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m ≤ _
  linarith

private lemma dyadic_eight_div_poly_tendsto_atTop (k : ℕ) :
    Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ 8) ^ m / ((m : ℝ) + 1) ^ (2 * k)) atTop atTop := by
  set γ : ℝ := 8 * Real.log 2
  have hγ_pos : 0 < γ := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (2 * k + 1) * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k + 1)
  have hlin : Tendsto (fun m : ℕ ↦ γ * ((m : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hγ_pos
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcomp := h0.comp hlin
  have hpos_ev : ∀ᶠ m : ℕ in atTop,
      0 < (γ * ((m : ℝ) + 1)) ^ (2 * k + 1) * Real.exp (-(γ * ((m : ℝ) + 1))) :=
    Eventually.of_forall fun m ↦ by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      positivity
  have hinv_top : Tendsto
      (fun m : ℕ ↦ ((γ * ((m : ℝ) + 1)) ^ (2 * k + 1) *
        Real.exp (-(γ * ((m : ℝ) + 1))))⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hcomp hpos_ev)
  set K_c : ℝ := Real.exp (-γ) * γ ^ (2 * k + 1)
  have hKc_pos : 0 < K_c := by dsimp only [K_c]; positivity
  have hscaled := Tendsto.const_mul_atTop hKc_pos hinv_top
  refine tendsto_atTop_mono (fun m ↦ ?_) hscaled
  dsimp only [Function.comp_apply, K_c]
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hexp_eq : Real.exp (γ * (m : ℝ)) = ((2 : ℝ) ^ 8) ^ m := by
    dsimp only [γ]
    have h28 : (2 : ℝ) ^ 8 = Real.exp (8 * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
      congr 1; push_cast; ring
    rw [h28, ← Real.exp_nat_mul]
    congr 1; ring
  have hrew : Real.exp (-γ) * γ ^ (2 * k + 1) *
      ((γ * ((m : ℝ) + 1)) ^ (2 * k + 1) * Real.exp (-(γ * ((m : ℝ) + 1))))⁻¹ =
      ((2 : ℝ) ^ 8) ^ m / ((m : ℝ) + 1) ^ (2 * k + 1) := by
    rw [mul_pow γ ((m : ℝ) + 1) (2 * k + 1), mul_inv,
      Real.exp_neg (γ * ((m : ℝ) + 1)), inv_inv,
      show γ * ((m : ℝ) + 1) = γ + γ * (m : ℝ) by ring]
    conv_rhs => rw [← hexp_eq]
    rw [Real.exp_add γ (γ * (m : ℝ))]
    have hγp : γ ^ (2 * k + 1) ≠ 0 := (pow_pos hγ_pos _).ne'
    have hmp : ((m : ℝ) + 1) ^ (2 * k + 1) ≠ 0 := (pow_pos hm1_pos _).ne'
    have hexp_ne : Real.exp γ ≠ 0 := (Real.exp_pos γ).ne'
    rw [Real.exp_neg γ]
    field_simp [hγp, hmp, hexp_ne]
  rw [hrew]
  refine div_le_div_of_nonneg_left (by positivity) (pow_pos hm1_pos (2 * k)) ?_
  rw [pow_succ]
  exact le_mul_of_one_le_right (pow_nonneg hm1_pos.le (2 * k)) hm1_ge1

/-- **`TCDB1a` (`uncentered_bridgeII_twoPoint_shift_tendsto_atTop_foil`).**
    Along `twoLoopBetaSchedule`, whenever the cover-versus-tamed cube-cell mean difference decays
    no faster than `c₀ / (twoLoopBetaSchedule G L β_cross δβ m) ^ k` (`0 < c₀`, any `k : ℕ`), the
    uncentered `n = 2` intermediate `siteCorr` difference equals `(Z_Gm * (μ_sc - μ_tamed)) ^ 2`
    at every `y : SpacetimeN 2` and diverges to `+∞`. -/
theorem uncentered_bridgeII_twoPoint_shift_tendsto_atTop_foil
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
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (y_seq : ℕ → SpacetimeN 2)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (k : ℕ)
    (hshift_lb : ∀ᶠ m : ℕ in atTop,
      c₀ / (twoLoopBetaSchedule G L β_cross δβ m) ^ k ≤
        |fieldMean F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
          fieldMean
            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m))
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))|) :
    Tendsto (fun m : ℕ ↦
      have : NeZero (twoLoopTorusSide M₁ K m) :=
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      |siteCorr F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
            (fieldMean
              (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (superAlphaSchedule
                  (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                  (twoLoopSpacing ℓ_conf M₁) m))
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) 2 (y_seq m) -
        siteCorr F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
            (fieldMean F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) 2 (y_seq m)|)
      atTop atTop := by
  have hsF_cont : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  obtain ⟨C_G, hCG_pos, hβ_ev⟩ := twoLoopBetaSchedule_linear_upper_tcdb L hβc hδ_lo hδ_zero
  set A₀ : ℝ := (killingRatio L)⁻¹ * ((M₁ : ℝ) / ℓ_conf) ^ 4
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  set K_lo : ℝ := (A₀ * c₀ / C_G ^ k) ^ 2
  have hKlo_pos : 0 < K_lo := by dsimp only [K_lo]; positivity
  have hbase_top := Tendsto.const_mul_atTop hKlo_pos (dyadic_eight_div_poly_tendsto_atTop k)
  refine tendsto_atTop_mono' atTop ?_ hbase_top
  filter_upwards [hshift_lb, hβ_ev] with m hsh ⟨hβ_pos, hβ_hi⟩
  have iNm : NeZero (twoLoopTorusSide M₁ K m) :=
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let s_tm := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
    (superAlphaSchedule
      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
      (twoLoopSpacing ℓ_conf M₁) m)
  let β_scm := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  let Z_m := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
  have hsq_id := twoPoint_siteCorr_centering_shift_eq_sq (s₁ := s_tm) hsF_cont hsP_cont
    Z_m β_scm (twoLoopBetaSchedule G L β_cross δβ m)
    (M := twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m) (y_seq m)
  dsimp only
  change |siteCorr F_sc.wilsonPlaq β_scm (cube4 (twoLoopTorusSide M₁ K m))
      (twoLoopSpacing ℓ_conf M₁ m)
      (aff Z_m (fieldMean s_tm (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) 2 (y_seq m) -
    siteCorr F_sc.wilsonPlaq β_scm (cube4 (twoLoopTorusSide M₁ K m))
      (twoLoopSpacing ℓ_conf M₁ m)
      (aff Z_m (fieldMean F_sc.wilsonPlaq β_scm
        (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) 2 (y_seq m)| ≥ _
  rw [hsq_id, abs_of_nonneg (sq_nonneg _)]
  have hZ_eq : Z_m = A₀ * ((2 : ℝ) ^ 4) ^ m := by
    dsimp only [Z_m, A₀]
    unfold canonicalCubeScale twoLoopSpacing dyadicConfBase
    have h2m : (2 : ℝ) ^ m ≠ 0 := (pow_pos two_pos m).ne'
    push_cast
    rw [← pow_mul, mul_comm 4 m, pow_mul]
    field_simp [hℓ.ne', hM1_pos.ne', h2m]
  have hZ_pos : 0 < Z_m := by rw [hZ_eq]; positivity
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hβk_le : (twoLoopBetaSchedule G L β_cross δβ m) ^ k ≤
      C_G ^ k * ((m : ℝ) + 1) ^ k :=
    (pow_le_pow_left₀ hβ_pos.le hβ_hi k).trans_eq (mul_pow _ _ _)
  have hdiv_ge : c₀ / (C_G ^ k * ((m : ℝ) + 1) ^ k) ≤
      c₀ / (twoLoopBetaSchedule G L β_cross δβ m) ^ k :=
    div_le_div_of_nonneg_left hc₀.le (pow_pos hβ_pos k) hβk_le
  have hdmu_ge : c₀ / (C_G ^ k * ((m : ℝ) + 1) ^ k) ≤
      |fieldMean F_sc.wilsonPlaq β_scm (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
        fieldMean s_tm (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))| :=
    hdiv_ge.trans hsh
  have hmul_ge : Z_m * (c₀ / (C_G ^ k * ((m : ℝ) + 1) ^ k)) ≤
      |Z_m * (fieldMean F_sc.wilsonPlaq β_scm (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
        fieldMean s_tm (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))| := by
    rw [abs_mul, abs_of_pos hZ_pos]
    exact mul_le_mul_of_nonneg_left hdmu_ge hZ_pos.le
  have hsq_ge := pow_le_pow_left₀ (by positivity) hmul_ge 2
  rw [sq_abs] at hsq_ge
  refine le_trans ?_ hsq_ge
  rw [hZ_eq]
  dsimp only [K_lo]
  have hCGk_ne : C_G ^ k ≠ 0 := (pow_pos hCG_pos k).ne'
  have hmk_ne : ((m : ℝ) + 1) ^ k ≠ 0 := (pow_pos hm1_pos k).ne'
  have hpow8 : (((2 : ℝ) ^ 4) ^ m) ^ 2 = ((2 : ℝ) ^ 8) ^ m := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hpow2k : (((m : ℝ) + 1) ^ k) ^ 2 = ((m : ℝ) + 1) ^ (2 * k) := by
    rw [← pow_mul, mul_comm k 2]
  field_simp [hCGk_ne, hmk_ne]
  rw [hpow8, hpow2k]
  ring_nf
  exact le_rfl

/-- **`TCDB1b` (`poly_meanShift_refutes_separatedShell_and_combesThomas_s8`).**
    Whenever a cold schedule admits an inverse-polynomial `c₀ / β_G(m) ^ k` lower bound on the
    cover-versus-tamed cube-cell mean shift (`0 < c₀`, `Tendsto K atTop atTop`), all three
    uncentered-split Bridge-II collar structures (`SeparatedShellCollarBridgeIIHyp`,
    `GrowingNearRadiusCollarBridgeIIHyp`, and `CombesThomasGoodEventCollarHyp`) are refuted. -/
theorem poly_meanShift_refutes_separatedShell_and_combesThomas_s8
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
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (k : ℕ)
    (hshift_lb : ∀ᶠ m : ℕ in atTop,
      c₀ / (twoLoopBetaSchedule G L β_cross δβ m) ^ k ≤
        |fieldMean F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) -
          fieldMean
            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m))
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))|) :
    ¬ GrowingNearRadiusCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
        hπG_ker_fin hπ_ker_fin ℓ_conf ∧
    ¬ SeparatedShellCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
        hπG_ker_fin hπ_ker_fin ℓ_conf ∧
    ¬ CombesThomasGoodEventCollarHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
        hπG_ker_fin hπ_ker_fin ℓ_conf := by
  have hnot_grow : ¬ GrowingNearRadiusCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf := by
    intro hgrow
    obtain ⟨ε₀, _, hsched⟩ := hgrow
    obtain ⟨_, hn_all⟩ := hsched (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold_sc
    obtain ⟨ε_c, ε_nr, ε_cent, ε_qc, _, _, _, _, _, _, hcent_z, _, hev_cent⟩ :=
      hn_all (le_rfl : 2 ≤ 2) one_pos
    let y₀ : SpacetimeN 2 := fun i μ ↦ if i = (1 : Fin 2) ∧ μ = (0 : Fin 4) then 1 else 0
    have hy₀_mem := canonicalTwoPointShellWitness_mem
    have hIR_q : Tendsto
        (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4)
        atTop atTop := by
      have hM1 : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
      have heq : (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) =
          fun m : ℕ ↦ (ℓ_conf / 2) * (2 : ℝ) ^ (K m) := by
        funext m
        unfold twoLoopTorusSide twoLoopSpacing dyadicConfBase
        have h2m : (2 : ℝ) ^ m ≠ 0 := (pow_pos two_pos m).ne'
        push_cast; field_simp [hM1, h2m]; ring
      rw [heq]
      exact Tendsto.const_mul_atTop (half_pos hℓ)
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK_top)
    have htop := uncentered_bridgeII_twoPoint_shift_tendsto_atTop_foil F_sc L π_G π
      hπG_cont hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hℓ hβc hδ_lo hδ_zero K
      (fun _ ↦ y₀) hc₀ k hshift_lb
    have hev_le1 : ∀ᶠ m : ℕ in atTop, ε_cent m < 1 :=
      hcent_z.eventually (gt_mem_nhds one_pos)
    have hev_gt1 := htop.eventually_gt_atTop (1 : ℝ)
    have hev_R1 := hIR_q.eventually_ge_atTop (1 : ℝ)
    obtain ⟨m, ⟨⟨hm_cent, hm_lt1⟩, hm_gt1⟩, hm_R1⟩ :=
      (((hev_cent.and hev_le1).and hev_gt1).and hev_R1).exists
    have hy_ball : y₀ ∈ ballN 2
        ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) :=
      hy₀_mem.2 hm_R1
    have hle_m := (hm_cent y₀ hy₀_mem.1 hy_ball).2.2.1
    linarith
  refine ⟨hnot_grow, fun hsep ↦ hnot_grow
    (growingNearRadiusCollar_of_separatedShell F_sc L π_G π hπG_cont hπG_surj hπG_cent
      hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hfaith_G hℓ hsep),
    fun hct ↦ hnot_grow
      (growingNearRadiusCollar_of_combesThomas F_sc L π_G π hπG_cont hπG_cent
        hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hℓ hct)⟩


/-! ## Section 2. Exact All-Arity Interpolated-Centering Gibbs Duhamel Derivative & FTC Integral -/

/-- Per-index `t`-centered observable `Z * (φ i ω - duhamelActionExpect μ A₀ A₁ (φ i) t)` along
    the interpolated Gibbs action `(1 - t) * A₀ + t * A₁`. -/
def tCenteredActionField {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ : Ω → ℝ) (Z : ℝ) (φ : ι → Ω → ℝ)
    (i : ι) (t : ℝ) (ω : Ω) : ℝ :=
  Z * (φ i ω - duhamelActionExpect μ A₀ A₁ (φ i) t)

/-- Lattice Bridge-II `t`-centered 24-face cell field on `(G_sc, cube4 M)`: agrees identically
    with `(F_sc.wilsonPlaq, β_sc)`-centered `Φ₀` at `t = 0` and with `(s_tamed, β_G)`-centered
    `φ_tamed` at `t = 1`, while maintaining exact zero `duhamelActionExpect` at all `t ∈ [0, 1]`. -/
def tCenteredBridgeCellField
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (s₀ s₁ s_cell : G_sc → ℝ) (Z β₀ β₁ : ℝ) {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (t : ℝ) (U : Link4D (cube4 M) → G_sc) : ℝ :=
  tCenteredActionField (linkHaar4D G_sc (cube4 M))
    (wilsonAction4D s₀ β₀) (wilsonAction4D s₁ β₁) Z (plaqCubeCellField s_cell) x t U

private lemma duhamelActionExpect_add_tcdb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X Y : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B₀ B₁ B_X B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y) (t : ℝ) :
    duhamelActionExpect μ A₀ A₁ (fun ω ↦ X ω + Y ω) t =
      duhamelActionExpect μ A₀ A₁ X t + duhamelActionExpect μ A₀ A₁ Y t := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans (hA₀_b ω₀)
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hA₁_b ω₀)
  have hint : ∀ {F : Ω → ℝ} {BF : ℝ}, AEStronglyMeasurable F μ → (∀ ω, |F ω| ≤ BF) →
      Integrable (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * F ω) μ := by
    intro F BF hFm hFb
    set C_t : ℝ := Real.exp (B₀ + |t| * (B₁ + B₀)) * max 0 BF
    refine (integrable_const C_t).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t))).mul hFm)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have harg : (1 - t) * A₀ ω + t * A₁ ω ≤ B₀ + |t| * (B₁ + B₀) := by
      have heq : (1 - t) * A₀ ω + t * A₁ ω = A₀ ω + t * (A₁ ω - A₀ ω) := by ring
      rw [heq]
      have h1 : A₀ ω ≤ B₀ := (le_abs_self _).trans (hA₀_b ω)
      have h2 : t * (A₁ ω - A₀ ω) ≤ |t| * (B₁ + B₀) :=
        (le_abs_self _).trans ((abs_mul t _).trans_le
          (mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))) (abs_nonneg t)))
      linarith
    exact mul_le_mul (Real.exp_le_exp.mpr harg) ((hFb ω).trans (le_max_right 0 BF))
      (abs_nonneg _) (Real.exp_pos _).le
  unfold duhamelActionExpect
  have hpt : (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (X ω + Y ω)) =
      fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω +
        Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Y ω := funext fun _ ↦ by ring
  rw [hpt, integral_add (hint hX_m hX_b) (hint hY_m hY_b), add_div]

private lemma duhamelActionExpect_const_mul_tcdb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A₀ A₁ : Ω → ℝ) (c : ℝ) (X : Ω → ℝ) (t : ℝ) :
    duhamelActionExpect μ A₀ A₁ (fun ω ↦ c * X ω) t =
      c * duhamelActionExpect μ A₀ A₁ X t := by
  unfold duhamelActionExpect
  have hpt : (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * (c * X ω)) =
      fun ω ↦ c * (Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω) := funext fun _ ↦ by ring
  rw [hpt, integral_const_mul, mul_div_assoc]

private lemma duhamelActionExpect_const_tcdb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (c t : ℝ) :
    duhamelActionExpect μ A₀ A₁ (fun _ ↦ c) t = c := by
  have hZ_pos := (hasDerivAt_duhamelActionExpect_and_ftc μ (Ψ := fun _ ↦ (1 : ℝ)) hA₀_m hA₁_m
    aestronglyMeasurable_const hA₀_b hA₁_b (B_Ψ := 1) (fun _ ↦ by norm_num)).1 t
  unfold duhamelActionExpect
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ c hZ_pos.ne'

private lemma abs_duhamelActionExpect_le_tcdb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ)
    {B₀ B₁ B_X : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (t : ℝ) :
    |duhamelActionExpect μ A₀ A₁ X t| ≤ B_X := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg _).trans (hX_b ω₀)
  have hZ_pos := (hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m
    hX_m hA₀_b hA₁_b hX_b).1 t
  have hint_Z : Integrable (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω)) μ := by
    set C_t : ℝ := Real.exp (B₀ + |t| * (B₁ + B₀))
    refine (integrable_const C_t).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have heq : (1 - t) * A₀ ω + t * A₁ ω = A₀ ω + t * (A₁ ω - A₀ ω) := by ring
    rw [heq]
    have h1 : A₀ ω ≤ B₀ := (le_abs_self _).trans (hA₀_b ω)
    have h2 : t * (A₁ ω - A₀ ω) ≤ |t| * (B₁ + B₀) :=
      (le_abs_self _).trans ((abs_mul t _).trans_le
        (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))) (abs_nonneg t)))
    linarith
  have hint_X : Integrable (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * |X ω|) μ := by
    refine (hint_Z.mul_const B_X).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t))).mul
        (continuous_abs.comp_aestronglyMeasurable hX_m))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    exact mul_le_mul_of_nonneg_left (hX_b ω) (Real.exp_pos _).le
  unfold duhamelActionExpect
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc |∫ ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω ∂μ|
      ≤ ∫ ω, ‖Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * X ω‖ ∂μ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = ∫ ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * |X ω| ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    _ ≤ ∫ ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * B_X ∂μ :=
        integral_mono hint_X (hint_Z.mul_const B_X) fun ω ↦
          mul_le_mul_of_nonneg_left (hX_b ω) (Real.exp_pos _).le
    _ = B_X * duhamelActionPartition μ A₀ A₁ t := by
        unfold duhamelActionPartition
        rw [integral_mul_const, mul_comm]

private lemma duhamelActionCov_linear_sub_tcdb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X Y : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B₀ B₁ B_X B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y)
    (c t : ℝ) :
    duhamelActionCov μ A₀ A₁ (fun ω ↦ X ω - c * Y ω) t =
      duhamelActionCov μ A₀ A₁ X t - c * duhamelActionCov μ A₀ A₁ Y t := by
  let ΔS : Ω → ℝ := fun ω ↦ A₁ ω - A₀ ω
  let B_Δ : ℝ := B₁ + B₀
  have hΔ_m : AEStronglyMeasurable ΔS μ := hA₁_m.sub hA₀_m
  have hΔ_b : ∀ ω, |ΔS ω| ≤ B_Δ := fun ω ↦
    (abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBΔ_nn : 0 ≤ B_Δ := (abs_nonneg _).trans (hΔ_b ω₀)
  have hm_lin : duhamelActionExpect μ A₀ A₁ (fun ω ↦ X ω - c * Y ω) t =
      duhamelActionExpect μ A₀ A₁ X t - c * duhamelActionExpect μ A₀ A₁ Y t := by
    have hrew : (fun ω ↦ X ω - c * Y ω) = fun ω ↦ X ω + (-c) * Y ω := funext fun _ ↦ by ring
    rw [hrew, duhamelActionExpect_add_tcdb μ hA₀_m hA₁_m hX_m (hY_m.const_mul (-c))
      hA₀_b hA₁_b hX_b (B_Y := |c| * B_Y) (fun ω ↦ by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (hY_b ω) (abs_nonneg c)) t,
      duhamelActionExpect_const_mul_tcdb]
    ring
  unfold duhamelActionCov duhamelActionCovPair
  dsimp only
  rw [hm_lin]
  set mX := duhamelActionExpect μ A₀ A₁ X t
  set mY := duhamelActionExpect μ A₀ A₁ Y t
  set mΔ := duhamelActionExpect μ A₀ A₁ ΔS t
  have hpt : (fun ω ↦ (X ω - c * Y ω - (mX - c * mY)) * (ΔS ω - mΔ)) =
      fun ω ↦ (X ω - mX) * (ΔS ω - mΔ) + (-c) * ((Y ω - mY) * (ΔS ω - mΔ)) :=
    funext fun _ ↦ by ring
  have hCX_b : ∀ ω, |(X ω - mX) * (ΔS ω - mΔ)| ≤ (B_X + |mX|) * (B_Δ + |mΔ|) := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hX_b ω) le_rfl))
      ((abs_sub _ _).trans (add_le_add (hΔ_b ω) le_rfl))
      (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hX_b ω₀)) (abs_nonneg mX))
  have hCY_b : ∀ ω, |(-c) * ((Y ω - mY) * (ΔS ω - mΔ))| ≤
      |c| * ((B_Y + |mY|) * (B_Δ + |mΔ|)) := fun ω ↦ by
    rw [abs_mul, abs_neg, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hY_b ω) le_rfl))
      ((abs_sub _ _).trans (add_le_add (hΔ_b ω) le_rfl))
      (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hY_b ω₀)) (abs_nonneg mY))
  rw [hpt, duhamelActionExpect_add_tcdb μ
    (X := fun ω ↦ (X ω - mX) * (ΔS ω - mΔ))
    (Y := fun ω ↦ (-c) * ((Y ω - mY) * (ΔS ω - mΔ)))
    hA₀_m hA₁_m
    ((hX_m.sub aestronglyMeasurable_const).mul (hΔ_m.sub aestronglyMeasurable_const))
    (((hY_m.sub aestronglyMeasurable_const).mul
      (hΔ_m.sub aestronglyMeasurable_const)).const_mul (-c))
    hA₀_b hA₁_b hCX_b hCY_b t,
    duhamelActionExpect_const_mul_tcdb]
  ring

private lemma hasDerivAt_tCentered_finsetProd_aux {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (Z : ℝ) (φ : ι → Ω → ℝ) (B_φ : ℝ)
    (hφ_m : ∀ i : ι, AEStronglyMeasurable (φ i) μ)
    (hφ_b : ∀ (i : ι) (ω : Ω), |φ i ω| ≤ B_φ)
    (S : Finset ι) :
    ∀ {K : Ω → ℝ} {B_K : ℝ},
      AEStronglyMeasurable K μ → (∀ ω, |K ω| ≤ B_K) →
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ duhamelActionExpect μ A₀ A₁
          (fun ω ↦ K ω * ∏ i ∈ S, tCenteredActionField μ A₀ A₁ Z φ i s ω) s)
        (duhamelActionCov μ A₀ A₁
            (fun ω ↦ K ω * ∏ i ∈ S, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
          ∑ j ∈ S,
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ S.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
            duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) t) ∧
      Continuous (fun s ↦ duhamelActionExpect μ A₀ A₁
        (fun ω ↦ K ω * ∏ i ∈ S, tCenteredActionField μ A₀ A₁ Z φ i s ω) s) ∧
      Continuous (fun t ↦ duhamelActionCov μ A₀ A₁
          (fun ω ↦ K ω * ∏ i ∈ S, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
        ∑ j ∈ S,
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ K ω * ∏ i ∈ S.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
          duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hψ_m : ∀ (i : ι) (t : ℝ), AEStronglyMeasurable (tCenteredActionField μ A₀ A₁ Z φ i t) μ :=
    fun i _ ↦ ((hφ_m i).sub aestronglyMeasurable_const).const_mul Z
  have hψ_b : ∀ (i : ι) (t : ℝ) (ω : Ω),
      |tCenteredActionField μ A₀ A₁ Z φ i t ω| ≤ 2 * |Z| * max 0 B_φ := fun i t ω ↦ by
    unfold tCenteredActionField
    rw [abs_mul]
    have hm_le := abs_duhamelActionExpect_le_tcdb μ hA₀_m hA₁_m (hφ_m i)
      hA₀_b hA₁_b (fun v ↦ (hφ_b i v).trans (le_max_right 0 B_φ)) t
    have h1 := (abs_sub (φ i ω) (duhamelActionExpect μ A₀ A₁ (φ i) t)).trans
      (add_le_add ((hφ_b i ω).trans (le_max_right 0 B_φ)) hm_le)
    calc |Z| * |φ i ω - duhamelActionExpect μ A₀ A₁ (φ i) t|
        ≤ |Z| * (max 0 B_φ + max 0 B_φ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg Z)
      _ = 2 * |Z| * max 0 B_φ := by ring
  induction S using Finset.induction_on with
  | empty =>
    intro K B_K hK_m hK_b
    simp only [Finset.prod_empty, mul_one, Finset.sum_empty, sub_zero]
    have hftc := hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m hK_m hA₀_b hA₁_b hK_b
    exact ⟨hftc.2.1, continuous_iff_continuousAt.mpr fun t ↦ (hftc.2.1 t).continuousAt,
      continuous_iff_continuousAt.mpr fun t ↦ hftc.2.2.1.continuousAt⟩
  | @insert a S' ha ih =>
    intro K B_K hK_m hK_b
    have hBK_nn : 0 ≤ B_K := (abs_nonneg _).trans (hK_b ω₀)
    let K_a : Ω → ℝ := fun ω ↦ K ω * (Z * φ a ω)
    let B_Ka : ℝ := B_K * (|Z| * max 0 B_φ)
    have hKa_m : AEStronglyMeasurable K_a μ := hK_m.mul ((hφ_m a).const_mul Z)
    have hKa_b : ∀ ω, |K_a ω| ≤ B_Ka := fun ω ↦ by
      dsimp only [K_a, B_Ka]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hK_b ω)
        (mul_le_mul_of_nonneg_left ((hφ_b a ω).trans (le_max_right 0 B_φ)) (abs_nonneg Z))
        (mul_nonneg (abs_nonneg Z) (abs_nonneg (φ a ω))) hBK_nn
    let c_a : ℝ → ℝ := fun s ↦ duhamelActionExpect μ A₀ A₁ (fun ω ↦ Z * φ a ω) s
    have hca_ftc := hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m
      ((hφ_m a).const_mul Z) hA₀_b hA₁_b
      (B_Ψ := |Z| * max 0 B_φ) (fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hφ_b a ω).trans (le_max_right 0 B_φ)) (abs_nonneg Z))
    have hca_eq : ∀ s : ℝ, c_a s = Z * duhamelActionExpect μ A₀ A₁ (φ a) s :=
      fun s ↦ duhamelActionExpect_const_mul_tcdb μ A₀ A₁ Z (φ a) s
    have ih1 := ih hKa_m hKa_b
    have ih2 := ih hK_m hK_b
    have hprod_S'_m : ∀ (M_fn : Ω → ℝ), AEStronglyMeasurable M_fn μ → ∀ s : ℝ,
        AEStronglyMeasurable
          (fun ω ↦ M_fn ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i s ω) μ := by
      intro M_fn hMm s
      refine hMm.mul ?_
      have hfin : ∀ T : Finset ι, AEStronglyMeasurable
          (fun ω ↦ ∏ i ∈ T, tCenteredActionField μ A₀ A₁ Z φ i s ω) μ := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact aestronglyMeasurable_const
        | @insert b T' hb ihT =>
          simp_rw [Finset.prod_insert hb]
          exact (hψ_m b s).mul ihT
      exact hfin S'
    have hprod_S'_b : ∀ (T : Finset ι) (s : ℝ) (ω : Ω),
        |∏ i ∈ T, tCenteredActionField μ A₀ A₁ Z φ i s ω| ≤
          (2 * |Z| * max 0 B_φ) ^ T.card := by
      intro T s ω
      rw [Finset.abs_prod]
      calc (∏ i ∈ T, |tCenteredActionField μ A₀ A₁ Z φ i s ω|)
          ≤ ∏ _i ∈ T, (2 * |Z| * max 0 B_φ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hψ_b i s ω
        _ = (2 * |Z| * max 0 B_φ) ^ T.card := by rw [Finset.prod_const]
    have hsplit_fn : ∀ s : ℝ,
        duhamelActionExpect μ A₀ A₁
          (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i s ω) s =
        duhamelActionExpect μ A₀ A₁
          (fun ω ↦ K_a ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i s ω) s -
        c_a s * duhamelActionExpect μ A₀ A₁
          (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i s ω) s := by
      intro s
      have hpt : (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i s ω) =
          fun ω ↦ K_a ω * (∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i s ω) +
            (-c_a s) * (K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i s ω) := by
        funext ω
        rw [Finset.prod_insert ha]
        dsimp only [K_a]
        unfold tCenteredActionField
        rw [hca_eq s]
        ring
      rw [hpt, duhamelActionExpect_add_tcdb μ hA₀_m hA₁_m
        (hprod_S'_m K_a hKa_m s) ((hprod_S'_m K hK_m s).const_mul (-c_a s))
        hA₀_b hA₁_b
        (B_X := B_Ka * (2 * |Z| * max 0 B_φ) ^ S'.card)
        (B_Y := |c_a s| * (B_K * (2 * |Z| * max 0 B_φ) ^ S'.card))
        (fun ω ↦ by
          rw [abs_mul]
          exact mul_le_mul (hKa_b ω) (hprod_S'_b S' s ω) (abs_nonneg _)
            (mul_nonneg hBK_nn (mul_nonneg (abs_nonneg Z) (le_max_left 0 B_φ))))
        (fun ω ↦ by
          rw [abs_mul, abs_neg, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hK_b ω) (hprod_S'_b S' s ω) (abs_nonneg _) hBK_nn) (abs_nonneg _)) s,
        duhamelActionExpect_const_mul_tcdb]
      ring
    have hderiv_recomb : ∀ t : ℝ,
        (duhamelActionCov μ A₀ A₁
            (fun ω ↦ K_a ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
          ∑ j ∈ S',
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
            duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) -
        (duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ a ω) t *
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t +
          c_a t *
            (duhamelActionCov μ A₀ A₁
                (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
              ∑ j ∈ S',
                duhamelActionExpect μ A₀ A₁
                  (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
                duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t)) =
        duhamelActionCov μ A₀ A₁
            (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
          ∑ j ∈ insert a S',
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ (insert a S').erase j,
                tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
            duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t := by
      intro t
      have hcov_comb :
          duhamelActionCov μ A₀ A₁
            (fun ω ↦ K_a ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
          c_a t * duhamelActionCov μ A₀ A₁
            (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t =
          duhamelActionCov μ A₀ A₁
            (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t := by
        rw [← duhamelActionCov_linear_sub_tcdb μ hA₀_m hA₁_m
          (hprod_S'_m K_a hKa_m t) (hprod_S'_m K hK_m t) hA₀_b hA₁_b
          (B_X := B_Ka * (2 * |Z| * max 0 B_φ) ^ S'.card)
          (B_Y := B_K * (2 * |Z| * max 0 B_φ) ^ S'.card)
          (fun ω ↦ by
            rw [abs_mul]
            exact mul_le_mul (hKa_b ω) (hprod_S'_b S' t ω) (abs_nonneg _)
              (mul_nonneg hBK_nn (mul_nonneg (abs_nonneg Z) (le_max_left 0 B_φ))))
          (fun ω ↦ by
            rw [abs_mul]
            exact mul_le_mul (hK_b ω) (hprod_S'_b S' t ω) (abs_nonneg _) hBK_nn)
          (c_a t) t]
        congr 1; funext ω
        rw [Finset.prod_insert ha]
        dsimp only [K_a]; unfold tCenteredActionField; rw [hca_eq t]; ring
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hsum_er :
          (∑ j ∈ S',
            (duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
            c_a t * duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t) *
            duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) =
          ∑ j ∈ S',
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ (insert a S').erase j,
                tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
            duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        have her_eq : (insert a S').erase j = insert a (S'.erase j) :=
          Finset.erase_insert_of_ne hja.symm
        have ha_not : a ∉ S'.erase j := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [her_eq]
        congr 1
        have hlin :
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t +
            (-c_a t) * duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t =
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ insert a (S'.erase j),
                tCenteredActionField μ A₀ A₁ Z φ i t ω) t := by
          have h1m : AEStronglyMeasurable
              (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) μ := by
            refine hKa_m.mul ?_
            have hfin : ∀ T : Finset ι, AEStronglyMeasurable
                (fun ω ↦ ∏ i ∈ T, tCenteredActionField μ A₀ A₁ Z φ i t ω) μ := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp only [Finset.prod_empty]; exact aestronglyMeasurable_const
              | @insert b T' hb ihT =>
                simp_rw [Finset.prod_insert hb]; exact (hψ_m b t).mul ihT
            exact hfin (S'.erase j)
          have h2m : AEStronglyMeasurable
              (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) μ := by
            refine hK_m.mul ?_
            have hfin : ∀ T : Finset ι, AEStronglyMeasurable
                (fun ω ↦ ∏ i ∈ T, tCenteredActionField μ A₀ A₁ Z φ i t ω) μ := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp only [Finset.prod_empty]; exact aestronglyMeasurable_const
              | @insert b T' hb ihT =>
                simp_rw [Finset.prod_insert hb]; exact (hψ_m b t).mul ihT
            exact hfin (S'.erase j)
          rw [← duhamelActionExpect_const_mul_tcdb,
            ← duhamelActionExpect_add_tcdb μ hA₀_m hA₁_m h1m (h2m.const_mul (-c_a t))
              hA₀_b hA₁_b
              (B_X := B_Ka * (2 * |Z| * max 0 B_φ) ^ (S'.erase j).card)
              (B_Y := |c_a t| * (B_K * (2 * |Z| * max 0 B_φ) ^ (S'.erase j).card))
              (fun ω ↦ by
                rw [abs_mul]
                exact mul_le_mul (hKa_b ω) (hprod_S'_b (S'.erase j) t ω) (abs_nonneg _)
                  (mul_nonneg hBK_nn (mul_nonneg (abs_nonneg Z) (le_max_left 0 B_φ))))
              (fun ω ↦ by
                rw [abs_mul, abs_neg, abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hK_b ω) (hprod_S'_b (S'.erase j) t ω) (abs_nonneg _) hBK_nn)
                  (abs_nonneg _)) t]
          congr 1; funext ω
          rw [Finset.prod_insert ha_not]
          dsimp only [K_a]; unfold tCenteredActionField; rw [hca_eq t]; ring
        linarith
      have halg :
          (duhamelActionCov μ A₀ A₁
              (fun ω ↦ K_a ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
            ∑ j ∈ S',
              duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
              duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) -
          (duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ a ω) t *
              duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t +
            c_a t *
              (duhamelActionCov μ A₀ A₁
                  (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
                ∑ j ∈ S',
                  duhamelActionExpect μ A₀ A₁
                    (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
                  duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t)) =
          (duhamelActionCov μ A₀ A₁
              (fun ω ↦ K_a ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
            c_a t * duhamelActionCov μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t) -
          (duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
            duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ a ω) t +
            ∑ j ∈ S',
              (duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
              c_a t * duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t) *
              duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) := by
        have hsum_sub :
            (∑ j ∈ S',
              (duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
              c_a t * duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t) *
              duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) =
            (∑ j ∈ S',
              duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
              duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) -
            c_a t * (∑ j ∈ S',
              duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
              duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_sub]
        ring
      rw [halg, hcov_comb, hsum_er]
    have hderiv_main : ∀ t : ℝ, HasDerivAt
        (fun s ↦ duhamelActionExpect μ A₀ A₁
          (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i s ω) s)
        (duhamelActionCov μ A₀ A₁
            (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
          ∑ j ∈ insert a S',
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ K ω * ∏ i ∈ (insert a S').erase j,
                tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
            duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) t := by
      intro t
      have hd_sub := (ih1.1 t).sub ((hca_ftc.2.1 t).mul (ih2.1 t))
      rw [hderiv_recomb t] at hd_sub
      exact hd_sub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        have hs_eq := hsplit_fn s
        dsimp only [c_a] at hs_eq
        exact hs_eq)
    have hca_cont : Continuous c_a :=
      continuous_iff_continuousAt.mpr fun t ↦ (hca_ftc.2.1 t).continuousAt
    have hcont_fn : Continuous (fun s ↦ duhamelActionExpect μ A₀ A₁
        (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i s ω) s) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hderiv_main t).continuousAt
    have hcont_deriv : Continuous (fun t ↦ duhamelActionCov μ A₀ A₁
          (fun ω ↦ K ω * ∏ i ∈ insert a S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
        ∑ j ∈ insert a S',
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ K ω * ∏ i ∈ (insert a S').erase j,
              tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
          duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) := by
      have hc_lhs : Continuous (fun t ↦
          (duhamelActionCov μ A₀ A₁
              (fun ω ↦ K_a ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
            ∑ j ∈ S',
              duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K_a ω * ∏ i ∈ S'.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
              duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) -
          (duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ a ω) t *
              duhamelActionExpect μ A₀ A₁
                (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t +
            c_a t *
              (duhamelActionCov μ A₀ A₁
                  (fun ω ↦ K ω * ∏ i ∈ S', tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
                ∑ j ∈ S',
                  duhamelActionExpect μ A₀ A₁
                    (fun ω ↦ K ω * ∏ i ∈ S'.erase j,
                      tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
                  duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t))) :=
        ih1.2.2.sub ((hca_ftc.2.2.1.mul ih2.2.1).add (hca_cont.mul ih2.2.2))
      exact hc_lhs.congr hderiv_recomb
    exact ⟨hderiv_main, hcont_fn, hcont_deriv⟩

/-- **`TCDB2a` (`hasDerivAt_tCenteredActionExpect_prod_and_ftc`).**
    Exact all-arity (`∀ n : ℕ`) Gibbs Duhamel calculus for `t`-centered observables
    `tCenteredActionField μ A₀ A₁ Z φ`:
    1. Exact zero mean `duhamelActionExpect μ A₀ A₁ (tCenteredActionField ... i t) t = 0` for all
       `i` and `t : ℝ`;
    2. Exact derivative and `[0, 1]` Fundamental-Theorem-of-Calculus integral identity with zero
       centering-shift remainder;
    3. At `n = 2`, the leave-one-out subtraction sum vanishes identically (`= 0`). -/
theorem hasDerivAt_tCenteredActionExpect_prod_and_ftc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    {B₀ B₁ : ℝ} (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (Z : ℝ) (n : ℕ) (φ : Fin n → Ω → ℝ) (B_φ : ℝ)
    (hφ_m : ∀ i : Fin n, AEStronglyMeasurable (φ i) μ)
    (hφ_b : ∀ (i : Fin n) (ω : Ω), |φ i ω| ≤ B_φ) :
    (∀ (i : Fin n) (t : ℝ),
      duhamelActionExpect μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ i t) t = 0) ∧
    (∀ t : ℝ, HasDerivAt
      (fun s ↦ duhamelActionExpect μ A₀ A₁
        (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i s ω) s)
      (duhamelActionCov μ A₀ A₁
          (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
        ∑ j : Fin n,
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ ∏ i ∈ Finset.univ.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
          duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ j t) t) t) ∧
    duhamelActionExpect μ A₀ A₁
        (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i 1 ω) 1 -
      duhamelActionExpect μ A₀ A₁
        (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i 0 ω) 0 =
      ∫ t in (0 : ℝ)..1,
        (duhamelActionCov μ A₀ A₁
            (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
          ∑ j : Fin n,
            duhamelActionExpect μ A₀ A₁
              (fun ω ↦ ∏ i ∈ Finset.univ.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
            duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ j t) t) ∧
    (n = 2 → ∀ t : ℝ,
      (∑ j : Fin n,
        duhamelActionExpect μ A₀ A₁
          (fun ω ↦ ∏ i ∈ Finset.univ.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
        duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ j t) t) = 0) := by
  have hmean0 : ∀ (i : Fin n) (t : ℝ),
      duhamelActionExpect μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ i t) t = 0 := by
    intro i t
    unfold tCenteredActionField
    rw [duhamelActionExpect_const_mul_tcdb]
    set m_i := duhamelActionExpect μ A₀ A₁ (φ i) t
    have hpt : (fun ω ↦ φ i ω - m_i) = fun ω ↦ φ i ω + (-m_i) := funext fun _ ↦ by ring
    rw [hpt, duhamelActionExpect_add_tcdb μ (X := φ i) (Y := fun _ ↦ -m_i)
      hA₀_m hA₁_m (hφ_m i) aestronglyMeasurable_const
      hA₀_b hA₁_b (hφ_b i) (B_Y := |m_i|) (fun _ ↦ by rw [abs_neg]) t,
      duhamelActionExpect_const_tcdb μ hA₀_m hA₁_m hA₀_b hA₁_b (-m_i) t]
    ring
  have hcov_shift : ∀ (j : Fin n) (t : ℝ),
      duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t =
        duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ j t) t := by
    intro j t
    have hshift := (hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m
      ((hφ_m j).const_mul Z) hA₀_b hA₁_b (B_Ψ := |Z| * max 0 B_φ) (fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hφ_b j ω).trans (le_max_right 0 B_φ))
          (abs_nonneg Z))).2.2.2.1
      (-(Z * duhamelActionExpect μ A₀ A₁ (φ j) t)) t
    have hfn : (fun ω ↦ Z * φ j ω + -(Z * duhamelActionExpect μ A₀ A₁ (φ j) t)) =
        tCenteredActionField μ A₀ A₁ Z φ j t := funext fun ω ↦ by
      unfold tCenteredActionField; ring
    rw [hfn] at hshift
    exact hshift.symm
  have haux := hasDerivAt_tCentered_finsetProd_aux μ hA₀_m hA₁_m hA₀_b hA₁_b Z φ B_φ
    hφ_m hφ_b (Finset.univ : Finset (Fin n))
    (K := fun _ ↦ (1 : ℝ)) (B_K := 1) aestronglyMeasurable_const (fun _ ↦ by norm_num)
  simp only [one_mul] at haux
  have hderiv_eq : ∀ t : ℝ,
      (duhamelActionCov μ A₀ A₁
          (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
        ∑ j : Fin n,
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ ∏ i ∈ Finset.univ.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
          duhamelActionCov μ A₀ A₁ (fun ω ↦ Z * φ j ω) t) =
      duhamelActionCov μ A₀ A₁
          (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
        ∑ j : Fin n,
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ ∏ i ∈ Finset.univ.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
          duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ j t) t := by
    intro t
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcov_shift j t]
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s ↦ duhamelActionExpect μ A₀ A₁
        (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i s ω) s)
      (duhamelActionCov μ A₀ A₁
          (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
        ∑ j : Fin n,
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ ∏ i ∈ Finset.univ.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
          duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ j t) t) t := by
    intro t
    rw [← hderiv_eq t]
    exact haux.1 t
  have hcont_d : Continuous (fun t ↦
      duhamelActionCov μ A₀ A₁
          (fun ω ↦ ∏ i : Fin n, tCenteredActionField μ A₀ A₁ Z φ i t ω) t -
        ∑ j : Fin n,
          duhamelActionExpect μ A₀ A₁
            (fun ω ↦ ∏ i ∈ Finset.univ.erase j, tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
          duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ j t) t) :=
    haux.2.2.congr hderiv_eq
  have hint_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (hcont_d.intervalIntegrable 0 1)
  refine ⟨hmean0, hderiv, hint_ftc.symm, fun hn2 t ↦ ?_⟩
  subst hn2
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  fin_cases j
  · change duhamelActionExpect μ A₀ A₁
      (fun ω ↦ ∏ i ∈ Finset.univ.erase (0 : Fin 2),
        tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
      duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ 0 t) t = 0
    have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [her0]
    simp only [Finset.prod_singleton]
    rw [hmean0 1 t, zero_mul]
  · change duhamelActionExpect μ A₀ A₁
      (fun ω ↦ ∏ i ∈ Finset.univ.erase (1 : Fin 2),
        tCenteredActionField μ A₀ A₁ Z φ i t ω) t *
      duhamelActionCov μ A₀ A₁ (tCenteredActionField μ A₀ A₁ Z φ 1 t) t = 0
    have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [her1]
    simp only [Finset.prod_singleton]
    rw [hmean0 0 t, zero_mul]

private lemma duhamelActionExpect_zero_one_eq_ymExpect4D_tcdb
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (s₀ s₁ : G_sc → ℝ) (β₀ β₁ : ℝ) {M : ℕ} [NeZero M]
    (f : (Link4D (cube4 M) → G_sc) → ℝ) :
    duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D s₀ β₀) (wilsonAction4D s₁ β₁) f 0 =
      ymExpect4D G_sc s₀ β₀ (cube4 M) f ∧
    duhamelActionExpect (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D s₀ β₀) (wilsonAction4D s₁ β₁) f 1 =
      ymExpect4D G_sc s₁ β₁ (cube4 M) f := by
  refine ⟨?_, ?_⟩
  · unfold duhamelActionExpect duhamelActionPartition ymExpect4D wilsonPartition4D
      wilsonBoltzmann4D
    simp only [sub_zero, one_mul, zero_mul, add_zero]
  · unfold duhamelActionExpect duhamelActionPartition ymExpect4D wilsonPartition4D
      wilsonBoltzmann4D
    simp only [sub_self, zero_mul, one_mul, zero_add]

private lemma duhamelActionCov_sum_plaq_bridgeII_tcdb
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    {s : G → ℝ} (hsP : Continuous (s ∘ π_G))
    (β_G α β_sc : ℝ) {M : ℕ} [NeZero M]
    {X : (Link4D (cube4 M) → G_sc) → ℝ} (hX_c : Continuous X) (t : ℝ) :
    duhamelActionCov (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D F_sc.wilsonPlaq β_sc)
        (wilsonAction4D (sheetTamedCoverPlaq F_sc π_G s β_G α) β_G) X t =
      ∑ p : Plaquette4D (cube4 M),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D F_sc.wilsonPlaq β_sc)
          (wilsonAction4D (sheetTamedCoverPlaq F_sc π_G s β_G α) β_G) X
          (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G s β_G α β_sc
            (plaquetteHolonomy4D U p)) t := by
  let μ_M := linkHaar4D G_sc (cube4 M)
  let A₀ : (Link4D (cube4 M) → G_sc) → ℝ := wilsonAction4D F_sc.wilsonPlaq β_sc
  let s_tm : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G s β_G α
  let A₁ : (Link4D (cube4 M) → G_sc) → ℝ := wilsonAction4D s_tm β_G
  have hsF_c : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  have hs_tm_c : Continuous s_tm := by
    unfold s_tm sheetTamedCoverPlaq sheetWeight
    refine hsP.add (continuous_const.mul (Continuous.log ?_ fun u ↦ ?_))
    · refine Continuous.div
        (Real.continuous_exp.comp (continuous_const.mul hsF_c))
        (continuous_finsetSum _ fun z _ ↦ Real.continuous_exp.comp
          (continuous_const.mul (hsF_c.comp (continuous_const.mul continuous_id))))
        fun u ↦ (Finset.sum_pos (fun z _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    · exact (div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun z _ ↦ Real.exp_pos _) Finset.univ_nonempty)).ne'
  have hA₀_c : Continuous A₀ :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hsF_c.comp (continuous_plaquetteHolonomy4D G_sc p))
  have hA₁_c : Continuous A₁ :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_tm_c.comp (continuous_plaquetteHolonomy4D G_sc p))
  obtain ⟨B₀, hB₀⟩ := (isCompact_range hA₀_c).bddAbove
  obtain ⟨B₀', hB₀'⟩ := (isCompact_range hA₀_c.neg).bddAbove
  obtain ⟨B₁, hB₁⟩ := (isCompact_range hA₁_c).bddAbove
  obtain ⟨B₁', hB₁'⟩ := (isCompact_range hA₁_c.neg).bddAbove
  obtain ⟨BX, hBX⟩ := (isCompact_range hX_c.abs).bddAbove
  let C₀ := max |B₀| |B₀'|
  let C₁ := max |B₁| |B₁'|
  have hA₀_b : ∀ U, |A₀ U| ≤ C₀ := fun U ↦ abs_le.mpr
    ⟨by
       have hneg : -A₀ U ≤ B₀' := hB₀' ⟨U, rfl⟩
       have hmax : |B₀'| ≤ C₀ := le_max_right |B₀| |B₀'|
       linarith [le_abs_self B₀'],
     (hB₀ ⟨U, rfl⟩).trans ((le_abs_self B₀).trans (le_max_left _ _))⟩
  have hA₁_b : ∀ U, |A₁ U| ≤ C₁ := fun U ↦ abs_le.mpr
    ⟨by
       have hneg : -A₁ U ≤ B₁' := hB₁' ⟨U, rfl⟩
       have hmax : |B₁'| ≤ C₁ := le_max_right |B₁| |B₁'|
       linarith [le_abs_self B₁'],
     (hB₁ ⟨U, rfl⟩).trans ((le_abs_self B₁).trans (le_max_left _ _))⟩
  have hX_b : ∀ U, |X U| ≤ BX := fun U ↦ hBX ⟨U, rfl⟩
  let Y_p : Plaquette4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ := fun p U ↦
    bridgeIIPlaqActionDiff F_sc π_G s β_G α β_sc (plaquetteHolonomy4D U p)
  have hYp_c : ∀ p, Continuous (Y_p p) := fun p ↦ by
    dsimp only [Y_p]; unfold bridgeIIPlaqActionDiff
    exact ((continuous_const.mul hs_tm_c).sub (continuous_const.mul hsF_c)).comp
      (continuous_plaquetteHolonomy4D G_sc p)
  obtain ⟨BY0, hBY0⟩ := (isCompact_range
    ((continuous_const.mul hs_tm_c).sub (continuous_const.mul hsF_c)).abs).bddAbove
  have hYp_b : ∀ p U, |Y_p p U| ≤ BY0 := fun p U ↦ hBY0 ⟨plaquetteHolonomy4D U p, rfl⟩
  have hact_diff : (fun U ↦ A₁ U - A₀ U) = fun U ↦ ∑ p : Plaquette4D (cube4 M), Y_p p U := by
    funext U
    dsimp only [A₁, A₀, Y_p, s_tm]
    unfold wilsonAction4D bridgeIIPlaqActionDiff
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold duhamelActionCov
  rw [hact_diff]
  -- Expand finite sum inside `duhamelActionCovPair`
  let mX := duhamelActionExpect μ_M A₀ A₁ X t
  have hsum_exp : ∀ (F_p : Plaquette4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ) (BF : ℝ),
      (∀ p, Continuous (F_p p)) → (∀ p U, |F_p p U| ≤ BF) →
      duhamelActionExpect μ_M A₀ A₁ (fun U ↦ ∑ p : Plaquette4D (cube4 M), F_p p U) t =
        ∑ p : Plaquette4D (cube4 M), duhamelActionExpect μ_M A₀ A₁ (F_p p) t := by
    intro F_p BF hFc hFb
    have hfin : ∀ S : Finset (Plaquette4D (cube4 M)),
        duhamelActionExpect μ_M A₀ A₁ (fun U ↦ ∑ p ∈ S, F_p p U) t =
          ∑ p ∈ S, duhamelActionExpect μ_M A₀ A₁ (F_p p) t := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact duhamelActionExpect_const_tcdb μ_M hA₀_c.aestronglyMeasurable
          hA₁_c.aestronglyMeasurable hA₀_b hA₁_b 0 t
      | @insert q S' hq ihS =>
        simp_rw [Finset.sum_insert hq]
        rw [duhamelActionExpect_add_tcdb μ_M hA₀_c.aestronglyMeasurable
          hA₁_c.aestronglyMeasurable (hFc q).aestronglyMeasurable
          (continuous_finsetSum S' fun p _ ↦ hFc p).aestronglyMeasurable
          hA₀_b hA₁_b (hFb q) (B_Y := (S'.card : ℝ) * max 0 BF)
          (fun U ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun p _ ↦ (hFb p U).trans (le_max_right 0 BF)).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul]))) t, ihS]
    exact hfin Finset.univ
  unfold duhamelActionCovPair
  dsimp only
  rw [hsum_exp Y_p BY0 hYp_c hYp_b]
  have hpt : (fun U ↦ (X U - mX) *
        ((∑ p : Plaquette4D (cube4 M), Y_p p U) -
          ∑ p : Plaquette4D (cube4 M), duhamelActionExpect μ_M A₀ A₁ (Y_p p) t)) =
      fun U ↦ ∑ p : Plaquette4D (cube4 M),
        (X U - mX) * (Y_p p U - duhamelActionExpect μ_M A₀ A₁ (Y_p p) t) := by
    funext U; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hpt]
  exact hsum_exp (fun p U ↦ (X U - mX) * (Y_p p U - duhamelActionExpect μ_M A₀ A₁ (Y_p p) t))
    ((max 0 BX + |mX|) * (2 * max 0 BY0))
    (fun p ↦ (hX_c.sub continuous_const).mul ((hYp_c p).sub continuous_const))
    (fun p U ↦ by
      rw [abs_mul]
      have hmY := abs_duhamelActionExpect_le_tcdb μ_M hA₀_c.aestronglyMeasurable
        hA₁_c.aestronglyMeasurable (hYp_c p).aestronglyMeasurable hA₀_b hA₁_b
        (fun V ↦ (hYp_b p V).trans (le_max_right 0 BY0)) t
      have h1 : |X U - mX| ≤ max 0 BX + |mX| :=
        (abs_sub _ _).trans (add_le_add ((hX_b U).trans (le_max_right 0 BX)) le_rfl)
      have h2 : |Y_p p U - duhamelActionExpect μ_M A₀ A₁ (Y_p p) t| ≤ 2 * max 0 BY0 := by
        have h := (abs_sub _ _).trans
          (add_le_add ((hYp_b p U).trans (le_max_right 0 BY0)) hmY)
        linarith
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity))

/-- **`TCDB2b` (`siteCorr_sheetTamed_sub_faithful_eq_tCentered_plaqCov_integral`).**
    Exact `0`-`ε_cent` lattice Bridge-II `siteCorr` integral identity on `(G_sc, cube4 M)`:
    for every `n : ℕ` and configuration `y : SpacetimeN n`, the difference between
    `(s_tamed, β_G)`-centered `siteCorr` and `(F_sc.wilsonPlaq, β_sc)`-centered `siteCorr`
    equals the `[0, 1]` integral of the sum over all plaquettes `p : Plaquette4D (cube4 M)` of
    connected `t`-centered Duhamel covariances (with the leave-one-out subtraction sum vanishing
    identically at `n = 2`). -/
theorem siteCorr_sheetTamed_sub_faithful_eq_tCentered_plaqCov_integral
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (hπG_cont : Continuous π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (Z β_G α β_sc : ℝ) {M : ℕ} [NeZero M] (a : ℝ)
    (n : ℕ) (y : SpacetimeN n) :
    let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
    let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
    let A₀ := wilsonAction4D F_sc.wilsonPlaq β_sc
    let A₁ := wilsonAction4D s_tamed β_G
    let x_y : Fin n → Site4D (cube4 M) := fun i ↦ idxSite (cube4 M) (cellIdx a n y i)
    let φ_t : Fin n → ℝ → (Link4D (cube4 M) → G_sc) → ℝ :=
      fun i t U ↦ tCenteredBridgeCellField F_sc.wilsonPlaq s_tamed s_pull Z β_sc β_G (x_y i) t U
    siteCorr s_tamed β_G (cube4 M) a
        (aff Z (fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull))
          (plaqCubeCellField s_pull)) n y -
      siteCorr F_sc.wilsonPlaq β_sc (cube4 M) a
        (aff Z (fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (plaqCubeCellField s_pull))
          (plaqCubeCellField s_pull)) n y =
      ∫ t in (0 : ℝ)..1,
        ∑ p : Plaquette4D (cube4 M),
          (duhamelActionCovPair (linkHaar4D G_sc (cube4 M)) A₀ A₁
              (fun U ↦ ∏ i : Fin n, φ_t i t U)
              (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
                (plaquetteHolonomy4D U p)) t -
            ∑ j : Fin n,
              duhamelActionExpect (linkHaar4D G_sc (cube4 M)) A₀ A₁
                (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
              duhamelActionCovPair (linkHaar4D G_sc (cube4 M)) A₀ A₁
                (φ_t j t)
                (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
                  (plaquetteHolonomy4D U p)) t) := by
  intro s_pull s_tamed A₀ A₁ x_y φ_t
  have hsP_cont : Continuous s_pull := L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hsP_le1 : ∀ u : G_sc, |s_pull u| ≤ s_pull 1 := fun u ↦ by
    dsimp only [s_pull, Function.comp_apply]; rw [map_one]
    exact abs_wilsonPlaq_le L.carrier (π_G u)
  have hsP_pos1 : 0 < s_pull 1 := by
    dsimp only [s_pull, Function.comp_apply]; rw [map_one]
    exact wilsonPlaq_one_pos L.carrier
  have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
    β_G α β_sc Z (M := M)
  have hst_laws := sheetTamedCoverPlaq_laws F_sc π_G hπG_cent hsP_cont
    (fun g h ↦ charPlaq_conj G L.carrier.rep h g)
    (fun g ↦ charPlaq_inv G L.carrier.rep g)
  have hcell_cont : ∀ i : Fin n, Continuous (plaqCubeCellField s_pull (x_y i)) :=
    fun i ↦ continuous_plaqCubeCellField hsP_cont (x_y i)
  have hcell_bd : ∀ (i : Fin n) (U : Link4D (cube4 M) → G_sc),
      |plaqCubeCellField s_pull (x_y i) U| ≤ 1 :=
    fun i U ↦ abs_plaqCubeCellField_le s_pull hsP_le1 hsP_pos1 (x_y i) U
  have hftc := hasDerivAt_tCenteredActionExpect_prod_and_ftc
    (linkHaar4D G_sc (cube4 M))
    hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
    hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
    Z n (fun i ↦ plaqCubeCellField s_pull (x_y i)) 1
    (fun i ↦ (hcell_cont i).aestronglyMeasurable) hcell_bd
  have h01_prod := duhamelActionExpect_zero_one_eq_ymExpect4D_tcdb
    F_sc.wilsonPlaq s_tamed β_sc β_G (M := M)
  have hend0 : ∀ i : Fin n, φ_t i 0 =
      aff Z (fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (plaqCubeCellField s_pull))
        (plaqCubeCellField s_pull) (x_y i) := by
    intro i; funext U
    dsimp only [φ_t]
    unfold tCenteredBridgeCellField tCenteredActionField aff
    rw [(h01_prod (plaqCubeCellField s_pull (x_y i))).1]
    have hsh : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (plaqCubeCellField s_pull (x_y i)) =
      fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (plaqCubeCellField s_pull) :=
      (mean_site (G := G_sc) β_sc (fun x v W ↦ plaqCubeCellField_shift s_pull x v W) (x_y i))
    rw [hsh]
  have hend1 : ∀ i : Fin n, φ_t i 1 =
      aff Z (fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull))
        (plaqCubeCellField s_pull) (x_y i) := by
    intro i; funext U
    dsimp only [φ_t]
    unfold tCenteredBridgeCellField tCenteredActionField aff
    rw [(h01_prod (plaqCubeCellField s_pull (x_y i))).2]
    have hsh : ymExpect4D G_sc s_tamed β_G (cube4 M)
        (plaqCubeCellField s_pull (x_y i)) =
      fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull) :=
      (mean_site (G := G_sc) β_G (fun x v W ↦ plaqCubeCellField_shift s_pull x v W) (x_y i))
    rw [hsh]
  unfold siteCorr siteCorrSites
  change ymExpect4D G_sc s_tamed β_G (cube4 M)
      (fun U ↦ ∏ i : Fin n,
        aff Z (fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull))
          (plaqCubeCellField s_pull) (x_y i) U) -
    ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
      (fun U ↦ ∏ i : Fin n,
        aff Z (fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (plaqCubeCellField s_pull))
          (plaqCubeCellField s_pull) (x_y i) U) = _
  simp_rw [← hend1, ← hend0]
  rw [← (h01_prod (fun U ↦ ∏ i : Fin n, φ_t i 1 U)).2,
    ← (h01_prod (fun U ↦ ∏ i : Fin n, φ_t i 0 U)).1]
  have hint_eq : ∀ t : ℝ,
      duhamelActionCov (linkHaar4D G_sc (cube4 M)) A₀ A₁
          (fun U ↦ ∏ i : Fin n, φ_t i t U) t -
        (∑ j : Fin n,
          duhamelActionExpect (linkHaar4D G_sc (cube4 M)) A₀ A₁
            (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
          duhamelActionCov (linkHaar4D G_sc (cube4 M)) A₀ A₁ (φ_t j t) t) =
      ∑ p : Plaquette4D (cube4 M),
        (duhamelActionCovPair (linkHaar4D G_sc (cube4 M)) A₀ A₁
            (fun U ↦ ∏ i : Fin n, φ_t i t U)
            (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
              (plaquetteHolonomy4D U p)) t -
          ∑ j : Fin n,
            duhamelActionExpect (linkHaar4D G_sc (cube4 M)) A₀ A₁
              (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
            duhamelActionCovPair (linkHaar4D G_sc (cube4 M)) A₀ A₁
              (φ_t j t)
              (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
                (plaquetteHolonomy4D U p)) t) := by
    intro t
    have hφt_c : ∀ i : Fin n, Continuous (φ_t i t) := fun i ↦
      continuous_const.mul ((hcell_cont i).sub continuous_const)
    rw [duhamelActionCov_sum_plaq_bridgeII_tcdb F_sc π_G hsP_cont β_G α β_sc
      (continuous_finsetProd Finset.univ fun i _ ↦ hφt_c i) t]
    have hper_j : ∀ j : Fin n,
        duhamelActionExpect (linkHaar4D G_sc (cube4 M)) A₀ A₁
          (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
        duhamelActionCov (linkHaar4D G_sc (cube4 M)) A₀ A₁ (φ_t j t) t =
        ∑ p : Plaquette4D (cube4 M),
          duhamelActionExpect (linkHaar4D G_sc (cube4 M)) A₀ A₁
            (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
          duhamelActionCovPair (linkHaar4D G_sc (cube4 M)) A₀ A₁ (φ_t j t)
            (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
              (plaquetteHolonomy4D U p)) t := by
      intro j
      rw [duhamelActionCov_sum_plaq_bridgeII_tcdb F_sc π_G hsP_cont β_G α β_sc (hφt_c j) t,
        Finset.mul_sum]
    simp_rw [hper_j]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact hftc.2.2.1.trans (intervalIntegral.integral_congr fun t _ ↦ hint_eq t)


/-! ## Section 3. Zero-Shift Dyadic Combes-Thomas Layer-3A Transfer & Complete Target Weld -/

private lemma duhamelActionCovPair_good_bad_split_tcdb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X Y : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    {B₀ B₁ B_X B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X) (hY_b : ∀ ω, |Y ω| ≤ B_Y)
    {G_ev : Set Ω} (hG_m : MeasurableSet G_ev) (t : ℝ) :
    |duhamelActionCovPair μ A₀ A₁ X Y t -
      duhamelActionExpect μ A₀ A₁
        (G_ev.indicator fun ω ↦
          (X ω - duhamelActionExpect μ A₀ A₁ X t) *
          (Y ω - duhamelActionExpect μ A₀ A₁ Y t)) t| ≤
      4 * B_X * B_Y * duhamelActionExpect μ A₀ A₁ (G_evᶜ.indicator fun _ ↦ (1 : ℝ)) t := by
  obtain ⟨ω₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg _).trans (hX_b ω₀)
  have hBY_nn : 0 ≤ B_Y := (abs_nonneg _).trans (hY_b ω₀)
  let mX := duhamelActionExpect μ A₀ A₁ X t
  let mY := duhamelActionExpect μ A₀ A₁ Y t
  let F : Ω → ℝ := fun ω ↦ (X ω - mX) * (Y ω - mY)
  have hmX_le : |mX| ≤ B_X :=
    abs_duhamelActionExpect_le_tcdb μ hA₀_m hA₁_m hX_m hA₀_b hA₁_b hX_b t
  have hmY_le : |mY| ≤ B_Y :=
    abs_duhamelActionExpect_le_tcdb μ hA₀_m hA₁_m hY_m hA₀_b hA₁_b hY_b t
  have hF_m : AEStronglyMeasurable F μ :=
    (hX_m.sub aestronglyMeasurable_const).mul (hY_m.sub aestronglyMeasurable_const)
  have hF_b : ∀ ω, |F ω| ≤ 4 * B_X * B_Y := fun ω ↦ by
    dsimp only [F]; rw [abs_mul]
    have h1 : |X ω - mX| ≤ 2 * B_X := by
      have h := (abs_sub _ _).trans (add_le_add (hX_b ω) hmX_le); linarith
    have h2 : |Y ω - mY| ≤ 2 * B_Y := by
      have h := (abs_sub _ _).trans (add_le_add (hY_b ω) hmY_le); linarith
    calc |X ω - mX| * |Y ω - mY| ≤ (2 * B_X) * (2 * B_Y) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 4 * B_X * B_Y := by ring
  have hpt_split : F = fun ω ↦ G_ev.indicator F ω + G_evᶜ.indicator F ω := funext fun ω ↦ by
    by_cases h : ω ∈ G_ev
    · simp [h]
    · simp [h]
  unfold duhamelActionCovPair
  change |duhamelActionExpect μ A₀ A₁ F t -
    duhamelActionExpect μ A₀ A₁ (G_ev.indicator F) t| ≤ _
  have hsplit_exp := duhamelActionExpect_add_tcdb μ hA₀_m hA₁_m
    (hF_m.indicator hG_m) (hF_m.indicator hG_m.compl)
    hA₀_b hA₁_b
    (B_X := 4 * B_X * B_Y) (B_Y := 4 * B_X * B_Y)
    (fun ω ↦ by
      by_cases h : ω ∈ G_ev
      · rw [Set.indicator_of_mem h]; exact hF_b ω
      · rw [Set.indicator_of_notMem h, abs_zero]; positivity)
    (fun ω ↦ by
      by_cases h : ω ∈ G_evᶜ
      · rw [Set.indicator_of_mem h]; exact hF_b ω
      · rw [Set.indicator_of_notMem h, abs_zero]; positivity) t
  rw [← hpt_split] at hsplit_exp
  have hdiff_eq : duhamelActionExpect μ A₀ A₁ F t -
      duhamelActionExpect μ A₀ A₁ (G_ev.indicator F) t =
      duhamelActionExpect μ A₀ A₁ (G_evᶜ.indicator F) t := by linarith
  rw [hdiff_eq]
  have hZ_pos := (hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m hX_m
    hA₀_b hA₁_b hX_b).1 t
  have hint_Z : Integrable (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω)) μ := by
    set C_t : ℝ := Real.exp (B₀ + |t| * (B₁ + B₀))
    refine (integrable_const C_t).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have heq : (1 - t) * A₀ ω + t * A₁ ω = A₀ ω + t * (A₁ ω - A₀ ω) := by ring
    rw [heq]
    have h1 : A₀ ω ≤ B₀ := (le_abs_self _).trans (hA₀_b ω)
    have h2 : t * (A₁ ω - A₀ ω) ≤ |t| * (B₁ + B₀) :=
      (le_abs_self _).trans ((abs_mul t _).trans_le
        (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hA₁_b ω) (hA₀_b ω))) (abs_nonneg t)))
    linarith
  have hint_c : Integrable
      (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) *
        (4 * B_X * B_Y * G_evᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)) μ := by
    refine (hint_Z.mul_const (4 * B_X * B_Y)).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t))).mul
        ((aestronglyMeasurable_const.indicator hG_m.compl).const_mul (4 * B_X * B_Y)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases h : ω ∈ G_evᶜ
    · rw [Set.indicator_of_mem h, mul_one, abs_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem h, mul_zero, abs_zero]; positivity
  have hint_F : Integrable
      (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * |G_evᶜ.indicator F ω|) μ := by
    refine hint_c.mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t))).mul
        (continuous_abs.comp_aestronglyMeasurable (hF_m.indicator hG_m.compl)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases h : ω ∈ G_evᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]; exact hF_b ω
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, abs_zero, mul_zero]
  unfold duhamelActionExpect
  rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  calc |∫ ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * G_evᶜ.indicator F ω ∂μ|
      ≤ ∫ ω, ‖Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * G_evᶜ.indicator F ω‖ ∂μ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = ∫ ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * |G_evᶜ.indicator F ω| ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    _ ≤ ∫ ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) *
          (4 * B_X * B_Y * G_evᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
        integral_mono hint_F hint_c fun ω ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          by_cases h : ω ∈ G_evᶜ
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]; exact hF_b ω
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, abs_zero, mul_zero]
    _ = (4 * B_X * B_Y) *
          ∫ ω, Real.exp ((1 - t) * A₀ ω + t * A₁ ω) *
            G_evᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        have hrew : (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) *
              (4 * B_X * B_Y * G_evᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)) =
            fun ω ↦ (4 * B_X * B_Y) *
              (Real.exp ((1 - t) * A₀ ω + t * A₁ ω) *
                G_evᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) := funext fun _ ↦ by ring
        rw [hrew, integral_const_mul]

private lemma plaq_sum_le_shell_tsum_tcdb
    {k M : ℕ} [NeZero M] (hk : 0 < k)
    (x : Fin k → Site4D (cube4 M))
    (K_p : Plaquette4D (cube4 M) → ℝ)
    {ε_cov : ℝ} (hε_nn : 0 ≤ ε_cov)
    (hper_p : ∀ p : Plaquette4D (cube4 M),
      |K_p p| ≤ ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6) :
    |∑ p : Plaquette4D (cube4 M), K_p p| ≤
      6 * (k : ℝ) *
        (∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
  classical
  have hsum_shell := plaqDistShell_card_le_and_duhamelCov_sum_le.{0}.2.1
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  have hmin_lt : ∀ p : Plaquette4D (cube4 M), plaqMinSiteDist M x p < M + 1 := fun p ↦ by
    unfold plaqMinSiteDist
    simp only [hk, ↓reduceDIte]
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have h0 : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin k ↦ torusInfDist M (x i) p.1) ≤
        torusInfDist M (x ⟨0, hk⟩) p.1 :=
      Finset.inf'_le _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    have hM : torusInfDist M (x ⟨0, hk⟩) p.1 ≤ M := by
      unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      have hlt : (x ⟨0, hk⟩ μ - p.1 μ).val < M := ZMod.val_lt (x ⟨0, hk⟩ μ - p.1 μ)
      exact (min_le_left _ _).trans hlt.le
    omega
  have hbiU : (Finset.univ : Finset (Plaquette4D (cube4 M))) =
      (Finset.range (M + 1)).biUnion (plaqDistShell M x) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, true_iff]
    refine ⟨plaqMinSiteDist M x p, hmin_lt p, ?_⟩
    unfold plaqDistShell
    simp only [hk, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (plaqDistShell M x) := by
    intro d₁ _ d₂ _ hne
    change Disjoint (plaqDistShell M x d₁) (plaqDistShell M x d₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    unfold plaqDistShell at hp₁ hp₂
    simp only [hk, ↓reduceIte, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have h1 : |∑ p : Plaquette4D (cube4 M), K_p p| ≤
      ∑ p : Plaquette4D (cube4 M), |K_p p| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ p : Plaquette4D (cube4 M), |K_p p|) ≤
      ∑ p ∈ Finset.univ, (ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6) :=
    Finset.sum_le_sum fun p _ ↦ hper_p p
  have h3 : (∑ p ∈ Finset.univ, (ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6)) =
      ∑ d ∈ Finset.range (M + 1),
        ((plaqDistShell M x d).card : ℝ) * (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6) := by
    conv_lhs => rw [hbiU]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hcongr : ∀ p ∈ plaqDistShell M x d,
        ε_cov / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6 =
          ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6 := by
      intro p hp
      unfold plaqDistShell at hp
      simp only [hk, ↓reduceIte, Finset.mem_filter] at hp
      rw [hp.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have h4 : (∑ d ∈ Finset.range (M + 1),
        ((plaqDistShell M x d).card : ℝ) * (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6)) ≤
      ∑ d ∈ Finset.range (M + 1),
        6 * (k : ℝ) * (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hc : ((plaqDistShell M x d).card : ℝ) ≤
        6 * (k : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast plaqDistShell_card_le_and_duhamelCov_sum_le.{0}.1 x d
    have hpos : 0 ≤ ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6 := div_nonneg hε_nn (by positivity)
    calc ((plaqDistShell M x d).card : ℝ) * (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6)
        ≤ (6 * (k : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ 4) *
            (ε_cov / ((d + 1 : ℕ) : ℝ) ^ 6) := mul_le_mul_of_nonneg_right hc hpos
      _ = 6 * (k : ℝ) * (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
          ring
  have h5 : (∑ d ∈ Finset.range (M + 1),
        (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6)) ≤ S_inf :=
    hsum_shell.sum_le_tsum (Finset.range (M + 1)) (fun _ _ ↦ by positivity)
  have hsum_factor : (∑ d ∈ Finset.range (M + 1),
        6 * (k : ℝ) * (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov) =
      6 * (k : ℝ) *
        (∑ d ∈ Finset.range (M + 1),
          ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
    have hrew : ∀ d : ℕ,
        6 * (k : ℝ) * (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov =
          (6 * (k : ℝ) * ε_cov) *
            (((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) := fun _ ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum]
    ring
  calc |∑ p : Plaquette4D (cube4 M), K_p p|
      ≤ 6 * (k : ℝ) *
          (∑ d ∈ Finset.range (M + 1),
            ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov :=
        ((h1.trans h2).trans (h3.le.trans h4)).trans_eq hsum_factor
    _ ≤ 6 * (k : ℝ) * S_inf * ε_cov :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by positivity)) hε_nn

private lemma dyadic_stretched_exp_tendsto_zero_tcdb
    {γ : ℝ} (hγ : 0 < γ) (p_deg q_pow : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ p_deg * ((2 : ℝ) ^ q_pow) ^ m *
      Real.exp (-(γ * ((2 ^ (m / 2) : ℕ) : ℝ)))) atTop (𝓝 0) := by
  let N_ord : ℕ := 2 * q_pow + p_deg + 2
  have hfac_pos : (0 : ℝ) < (N_ord.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set K_maj : ℝ := (2 : ℝ) ^ p_deg * (2 : ℝ) ^ q_pow * (N_ord.factorial : ℝ) / γ ^ N_ord
  have hinv0 : Tendsto (fun m : ℕ ↦ K_maj * ((2 : ℝ)⁻¹) ^ (m / 2)) atTop (𝓝 0) := by
    have hdiv_top : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
    have h0_pow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [Function.comp_apply, mul_zero] using (h0_pow.comp hdiv_top).const_mul K_maj
  have hpow_ge : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ r ihr =>
      intro _
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · norm_num
      · have h1 := ihr hr
        have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        calc r + 1 + 1 ≤ 2 ^ r + 2 ^ r := by omega
          _ = 2 ^ (r + 1) := by ring
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hinv0
  dsimp only [Function.comp_apply, K_maj]
  set s := m / 2
  have harg_pos : 0 < γ * ((2 ^ s : ℕ) : ℝ) := by positivity
  have hexp_ge := Real.pow_div_factorial_le_exp (γ * ((2 ^ s : ℕ) : ℝ)) harg_pos.le N_ord
  have hexp_inv : Real.exp (-(γ * ((2 ^ s : ℕ) : ℝ))) ≤
      (N_ord.factorial : ℝ) / (γ * ((2 ^ s : ℕ) : ℝ)) ^ N_ord := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos harg_pos N_ord), inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [(div_le_iff₀ hfac_pos).mp hexp_ge]
  have hm1_le : (m : ℝ) + 1 ≤ 2 * ((2 : ℝ) ^ s) := by
    have hnat2 : m + 1 ≤ 2 * 2 ^ s := by
      rcases Nat.eq_zero_or_pos s with hs0 | hsp
      · have hm1 : m ≤ 1 := by omega
        rw [hs0]; norm_num; omega
      · have hs_pow : s + 1 ≤ 2 ^ s := hpow_ge s hsp
        have hm_le : m + 1 ≤ 2 * (s + 1) := by omega
        omega
    exact_mod_cast hnat2
  have hp_m1 : ((m : ℝ) + 1) ^ p_deg ≤ (2 : ℝ) ^ p_deg * ((2 : ℝ) ^ s) ^ p_deg :=
    (pow_le_pow_left₀ (by positivity) hm1_le p_deg).trans_eq (mul_pow _ _ _)
  have hq_m : ((2 : ℝ) ^ q_pow) ^ m ≤ (2 : ℝ) ^ q_pow * (((2 : ℝ) ^ s) ^ (2 * q_pow)) := by
    have hm_le : q_pow * m ≤ q_pow + 2 * q_pow * s := by
      have : m ≤ 2 * s + 1 := by omega
      nlinarith
    rw [← pow_mul, ← pow_mul, mul_comm s (2 * q_pow), ← pow_add]
    exact pow_le_pow_right₀ one_le_two hm_le
  have hcast_2s : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; rfl
  rw [hcast_2s] at hexp_inv ⊢
  calc ((m : ℝ) + 1) ^ p_deg * ((2 : ℝ) ^ q_pow) ^ m * Real.exp (-(γ * (2 : ℝ) ^ s))
      ≤ ((2 : ℝ) ^ p_deg * ((2 : ℝ) ^ s) ^ p_deg) *
          ((2 : ℝ) ^ q_pow * ((2 : ℝ) ^ s) ^ (2 * q_pow)) *
          ((N_ord.factorial : ℝ) / (γ * (2 : ℝ) ^ s) ^ N_ord) := by
        refine mul_le_mul (mul_le_mul hp_m1 hq_m (by positivity) (by positivity))
          hexp_inv (Real.exp_pos _).le (by positivity)
    _ ≤ ((2 : ℝ) ^ p_deg * (2 : ℝ) ^ q_pow * (N_ord.factorial : ℝ) / γ ^ N_ord) *
          ((2 : ℝ)⁻¹) ^ s := by
        rw [mul_pow γ ((2 : ℝ) ^ s) N_ord]
        have hγN : γ ^ N_ord ≠ 0 := (pow_pos hγ _).ne'
        have h2s_pos : 0 < (2 : ℝ) ^ s := pow_pos two_pos s
        dsimp only [N_ord]
        rw [show 2 * q_pow + p_deg + 2 = p_deg + 2 * q_pow + 1 + 1 by omega,
          pow_add ((2 : ℝ) ^ s) (p_deg + 2 * q_pow + 1) 1,
          pow_add ((2 : ℝ) ^ s) (p_deg + 2 * q_pow) 1,
          pow_add ((2 : ℝ) ^ s) p_deg (2 * q_pow), pow_one, inv_pow]
        have h1 : (2 : ℝ) ^ s ≠ 0 := h2s_pos.ne'
        have h2 : ((2 : ℝ) ^ s) ^ p_deg ≠ 0 := (pow_pos h2s_pos _).ne'
        have h3 : ((2 : ℝ) ^ s) ^ (2 * q_pow) ≠ 0 := (pow_pos h2s_pos _).ne'
        field_simp [hγN, h1, h2, h3]
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ one_le_two
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) p_deg)
          (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) q_pow)) hfac_pos.le]

private lemma quartic_siteCorr_telescope_le_tcdb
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
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ε₀ C_ct γ_ct : ℝ} (hCct : 0 < C_ct)
    (hct_ball : ∀ {M R R_cut : ℕ} [NeZero M], 1 ≤ R → R + 2 ≤ R_cut →
      ∀ (z : Site4D (cube4 M)) {s_loc : G_sc → ℝ}, Continuous s_loc →
      ∀ (β_loc B_f B_s : ℝ), 0 ≤ B_f → 0 ≤ B_s →
      (∀ v : G_sc, |s_loc v| ≤ B_s) →
      ∀ {f_in : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous f_in →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ballLinkPred M 1 z e → U₁ e = U₂ e) → f_in U₁ = f_in U₂) →
      (∀ U : Link4D (cube4 M) → G_sc, |f_in U| ≤ B_f) →
      ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z (fun _ ↦ 1) u_in)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z W u_in)
          (fun u_in ↦ f_in (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β_loc *
            (s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q))) τ| ≤
        C_ct * B_f * (1 + |β_loc| * B_s) * Real.exp (-(γ_ct * (R : ℝ))))
    (a_lat : ℕ → ℝ) (m N_m R_m k : ℕ) [NeZero N_m] (hR1 : 1 ≤ R_m)
    (β_scm B_tail : ℝ) (y : SpacetimeN k)
    (hsep_nat : ∀ i j : Fin k, i ≠ j →
      R_m + 2 ≤ torusInfDist N_m (idxSite (cube4 N_m) (cellIdx (a_lat m) k y i))
        (idxSite (cube4 N_m) (cellIdx (a_lat m) k y j)))
    (hpeierls_k : ∀ k₀ : Fin k,
      ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2)
          (idxSite (cube4 N_m) (cellIdx (a_lat m) k y k₀)))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      B_tail) :
    let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
    let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
    let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
    let Φ₀ := aff (N := cube4 N_m) Z_Gm
      (fieldMean F_sc.wilsonPlaq β_scm (cube4 N_m) (plaqCubeCellField (N := cube4 N_m) s_pull))
      (plaqCubeCellField (N := cube4 N_m) s_pull)
    let φ_sc := faithfulRescaledCubeField F_sc Z_scm β_scm (cube4 N_m)
    let B_spec := (2 * max |Z_Gm| |Z_scm|) ^ (k - 1)
    let c_qcol := C_ct * cubeQuarticSupBound F_sc L (a_lat m) *
      (1 + |β_scm| * (d_sc : ℝ)) * Real.exp (-(γ_ct * (R_m : ℝ)))
    |siteCorr F_sc.wilsonPlaq β_scm (cube4 N_m) (a_lat m) Φ₀ k y -
      siteCorr F_sc.wilsonPlaq β_scm (cube4 N_m) (a_lat m) φ_sc k y| ≤
      (k : ℝ) * (2 * B_spec * (768 * ((R_m + 2 : ℕ) : ℝ) ^ 3 * c_qcol) +
        8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_tail) := by
  let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
  let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
  let Φ₀ := aff (N := cube4 N_m) Z_Gm
    (fieldMean F_sc.wilsonPlaq β_scm (cube4 N_m) (plaqCubeCellField (N := cube4 N_m) s_pull))
    (plaqCubeCellField (N := cube4 N_m) s_pull)
  let φ_sc := faithfulRescaledCubeField F_sc Z_scm β_scm (cube4 N_m)
  let B_spec := (2 * max |Z_Gm| |Z_scm|) ^ (k - 1)
  let c_qcol := C_ct * cubeQuarticSupBound F_sc L (a_lat m) *
    (1 + |β_scm| * (d_sc : ℝ)) * Real.exp (-(γ_ct * (R_m : ℝ)))
  let x_y : Fin k → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) k y i)
  dsimp only
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous s_pull := L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
    (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  have hDq_nn : 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := by
    unfold cubeQuarticSupBound; positivity
  unfold siteCorr siteCorrSites
  let D_ctr : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
    fun z U ↦ cubeQuarticDefectField F_sc L π_G (a_lat m) z U -
      fieldMean F_sc.wilsonPlaq β_scm (cube4 N_m)
        (cubeQuarticDefectField F_sc L π_G (a_lat m))
  have hcent := (cubeQuarticDefectField_centering_and_quartic_bound F_sc L π_G hπG_cont
    π hπ_cont hπ_surj hπ_ker_fin hcompat).2.1 a_lat m β_scm (N := cube4 N_m)
  have hΦ0_cont : ∀ z, Continuous (Φ₀ z) := fun z ↦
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
  have haff_bd : ∀ {s₀ s_c : G_sc → ℝ}, Continuous s₀ → Continuous s_c →
      (∀ v, |s_c v| ≤ s_c 1) → 0 < s_c 1 → ∀ (Z₀ β₀ : ℝ) (z : Site4D (cube4 N_m)) (U),
      |aff Z₀ (fieldMean s₀ β₀ (cube4 N_m) (plaqCubeCellField s_c))
        (plaqCubeCellField s_c) z U| ≤ 2 * |Z₀| := by
    intro s₀ s_c hs₀_c hsc_c hsc_le hsc_pos Z₀ β₀ z U
    unfold aff; rw [abs_mul]
    have h1 := abs_plaqCubeCellField_le s_c hsc_le hsc_pos z U
    have h2 : |fieldMean s₀ β₀ (cube4 N_m) (plaqCubeCellField s_c)| ≤ 1 := by
      unfold fieldMean
      have hhi := (ymExpect4D_mono_tcdb G_sc hs₀_c β₀ (cube4 N_m)
        (continuous_plaqCubeCellField hsc_c 0) continuous_const fun W ↦
          (le_abs_self _).trans (abs_plaqCubeCellField_le s_c hsc_le hsc_pos 0 W)).trans_eq
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs₀_c β₀ (cube4 N_m) 1)
      have hlo := (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs₀_c β₀ (cube4 N_m)
        (-1)).symm.trans_le (ymExpect4D_mono_tcdb G_sc hs₀_c β₀ (cube4 N_m) continuous_const
          (continuous_plaqCubeCellField hsc_c 0) fun W ↦
            neg_le_of_abs_le (abs_plaqCubeCellField_le s_c hsc_le hsc_pos 0 W))
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hsub := (abs_sub _ _).trans (add_le_add h1 h2)
    calc |Z₀| * |plaqCubeCellField s_c z U - fieldMean s₀ β₀ (cube4 N_m) (plaqCubeCellField s_c)|
        ≤ |Z₀| * (1 + 1) := mul_le_mul_of_nonneg_left hsub (abs_nonneg Z₀)
      _ = 2 * |Z₀| := by ring
  let B_step : ℝ :=
    2 * B_spec * (768 * ((R_m + 2 : ℕ) : ℝ) ^ 3 * c_qcol) +
      8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_tail
  let stageP : ℕ → (Link4D (cube4 N_m) → G_sc) → ℝ := fun r U ↦
    ∏ i : Fin k, (if i.1 < r then Φ₀ (x_y i) U else φ_sc (x_y i) U)
  have hrec : ∀ r : ℕ, r ≤ k →
      |ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP r) -
        ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP 0)| ≤
        (r : ℝ) * B_step := by
    intro r
    induction r with
    | zero => intro _; rw [sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ r ih =>
      intro hr1
      have hr : r < k := Nat.lt_of_succ_le hr1
      let k₀ : Fin k := ⟨r, hr⟩
      let Spec0_r : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
        ∏ i ∈ Finset.univ.erase k₀, (if i.1 < r then Φ₀ (x_y i) U else φ_sc (x_y i) U)
      have hSpec_c : Continuous Spec0_r :=
        continuous_finsetProd _ fun i _ ↦ by
          by_cases hlt : i.1 < r
          · simp only [hlt, ↓reduceIte]; exact hΦ0_cont (x_y i)
          · simp only [hlt, ↓reduceIte]; exact hφs_cont (x_y i)
      have hst_diff : ∀ U, stageP (r + 1) U - stageP r U = Spec0_r U * D_ctr (x_y k₀) U :=
        fun U ↦ by
          dsimp only [stageP]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
          have hk1 : (if k₀.1 < r + 1 then Φ₀ (x_y k₀) U else φ_sc (x_y k₀) U) =
              Φ₀ (x_y k₀) U := by
            have : k₀.1 < r + 1 := Nat.lt_succ_self r
            simp only [this, ↓reduceIte]
          have hk0 : (if k₀.1 < r then Φ₀ (x_y k₀) U else φ_sc (x_y k₀) U) =
              φ_sc (x_y k₀) U := by
            have : ¬ k₀.1 < r := Nat.lt_irrefl r
            simp only [this, ↓reduceIte]
          have her : (∏ i ∈ Finset.univ.erase k₀,
                (if i.1 < r + 1 then Φ₀ (x_y i) U else φ_sc (x_y i) U)) = Spec0_r U := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i.1 ≠ r := fun hv ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hv)
            have hiff : (i.1 < r + 1) ↔ (i.1 < r) := by omega
            by_cases hlt : i.1 < r
            · simp only [hlt, hiff.mpr hlt, ↓reduceIte]
            · have hnl : ¬ i.1 < r + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hnl, ↓reduceIte]
          rw [hk1, hk0, her, ← sub_mul, hcent (x_y k₀) U, mul_comm]
      have hexp_sub : ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP (r + 1)) -
          ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP r) =
          ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
            (fun U ↦ Spec0_r U * D_ctr (x_y k₀) U) := by
        have hc1 : Continuous (stageP (r + 1)) :=
          continuous_finsetProd _ fun i _ ↦ by
            by_cases hlt : i.1 < r + 1
            · simp only [hlt, ↓reduceIte]; exact hΦ0_cont _
            · simp only [hlt, ↓reduceIte]; exact hφs_cont _
        have hc0 : Continuous (stageP r) :=
          continuous_finsetProd _ fun i _ ↦ by
            by_cases hlt : i.1 < r
            · simp only [hlt, ↓reduceIte]; exact hΦ0_cont _
            · simp only [hlt, ↓reduceIte]; exact hφs_cont _
        rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_cont β_scm (cube4 N_m)
            (F := stageP (r + 1)) (F' := stageP r) hc1 hc0,
          congrArg (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)) (funext hst_diff)]
      have hSpec_ext : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ¬ ballLinkPred N_m R_m (x_y k₀) e → U₁ e = U₂ e) →
          Spec0_r U₁ = Spec0_r U₂ := by
        intro U₁ U₂ hU
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi_ne : i ≠ k₀ := Finset.ne_of_mem_erase hi
        have hdist_nat := hsep_nat i k₀ hi_ne
        rw [torusInfDist_symm] at hdist_nat
        change R_m + 2 ≤ torusInfDist N_m (x_y k₀) (x_y i) at hdist_nat
        have hex_i : ∀ e : Link4D (cube4 N_m),
            ballLinkPred N_m 1 (x_y i) e → ¬ ballLinkPred N_m R_m (x_y k₀) e := by
          intro e he_in
          unfold ballLinkPred at he_in ⊢
          rw [torusInfDist_symm] at he_in
          have htr := torusInfDist_triangle (x_y k₀) e.1 (x_y i)
          omega
        by_cases hlt : i.1 < r
        · simp only [hlt, ↓reduceIte]; dsimp only [Φ₀]; unfold aff; congr 2
          exact plaqCubeCellField_congr_ballLinkPred s_pull (le_rfl : 1 ≤ 1) (x_y i)
            fun e he ↦ hU e (hex_i e he)
        · simp only [hlt, ↓reduceIte]; dsimp only [φ_sc]; unfold faithfulRescaledCubeField aff
          congr 2
          exact plaqCubeCellField_congr_ballLinkPred F_sc.wilsonPlaq (le_rfl : 1 ≤ 1) (x_y i)
            fun e he ↦ hU e (hex_i e he)
      have hSpec_sup : ∀ U, |Spec0_r U| ≤ B_spec := fun U ↦ by
        dsimp only [Spec0_r, B_spec]
        rw [Finset.abs_prod]
        have hcard_er : (Finset.univ.erase k₀).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
        calc (∏ i ∈ Finset.univ.erase k₀,
              |if i.1 < r then Φ₀ (x_y i) U else φ_sc (x_y i) U|)
            ≤ ∏ _i ∈ Finset.univ.erase k₀, (2 * max |Z_Gm| |Z_scm|) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
              by_cases hlt : i.1 < r
              · simp only [hlt, ↓reduceIte]
                exact (haff_bd hsF_cont hsP_cont hsP_le1 hsP_1_pos Z_Gm β_scm (x_y i) U).trans
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
              · simp only [hlt, ↓reduceIte]
                exact (haff_bd hsF_cont hsF_cont hsF_le1 hsF_1_pos Z_scm β_scm (x_y i) U).trans
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
          _ = (2 * max |Z_Gm| |Z_scm|) ^ (k - 1) := by rw [Finset.prod_const, hcard_er]
      have hD_c : Continuous (cubeQuarticDefectField F_sc L π_G (a_lat m) (x_y k₀)) := by
        unfold cubeQuarticDefectField
        refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ ?_)
        exact (continuous_const.mul (continuous_const.sub
          ((hsP_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
          (continuous_const.mul (continuous_const.mul (continuous_const.sub
            ((hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
      have hD_loc1 : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ballLinkPred N_m 1 (x_y k₀) e → U₁ e = U₂ e) →
          cubeQuarticDefectField F_sc L π_G (a_lat m) (x_y k₀) U₁ =
          cubeQuarticDefectField F_sc L π_G (a_lat m) (x_y k₀) U₂ := by
        intro U₁ U₂ hU
        unfold cubeQuarticDefectField
        congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hcs_b1 : ∀ ε' : Fin 4 → Bool,
            ballLinkPred N_m 1 (x_y k₀) (cubeShiftSite (x_y k₀) ε', f.1.2.1.1) ∧
            ballLinkPred N_m 1 (x_y k₀) (cubeShiftSite (x_y k₀) ε', f.1.2.1.2) := by
          intro ε'
          have h1 : torusInfDist N_m (x_y k₀) (cubeShiftSite (x_y k₀) ε') ≤ 1 := by
            have hval1 : (1 : ZMod N_m).val ≤ 1 := by
              by_cases hne1 : N_m = 1
              · have hlt1 : (1 : ZMod N_m).val < N_m := ZMod.val_lt (1 : ZMod N_m)
                omega
              · have : Fact (1 < N_m) :=
                  ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne N_m, hne1⟩⟩
                rw [ZMod.val_one]
            unfold torusInfDist
            refine Finset.sup_le fun ν _ ↦ ?_
            let u : ZMod N_m := x_y k₀ ν
            change torusCoordDist N_m u (u + if ε' ν then 1 else 0) ≤ 1
            unfold torusCoordDist
            cases ε' ν
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_self, ZMod.val_zero,
                min_self, zero_le]
            · simp only [↓reduceIte]
              have hsub : u + 1 - u = (1 : ZMod N_m) := by ring
              exact (min_le_right _ _).trans (by rw [hsub]; exact hval1)
          exact ⟨h1, h1⟩
        have hsh_eq : ∀ {μ : Fin 4}, f.1.1 μ = false →
            shiftSite4D (cubeShiftSite (x_y k₀) f.1.1) μ =
              cubeShiftSite (x_y k₀) (Function.update f.1.1 μ true) := by
          intro μ hμ; funext ν
          unfold shiftSite4D cubeShiftSite
          by_cases hν : ν = μ
          · subst hν; simp [hμ]
          · simp [hν]
        have hhol : plaquetteHolonomy4D U₁ (cubeShiftSite (x_y k₀) f.1.1, f.1.2) =
            plaquetteHolonomy4D U₂ (cubeShiftSite (x_y k₀) f.1.1, f.1.2) := by
          unfold plaquetteHolonomy4D; dsimp only
          rw [hU _ (hcs_b1 f.1.1).1,
            hU _ (by rw [hsh_eq f.2.1]; exact (hcs_b1 _).2),
            hU _ (by rw [hsh_eq f.2.2]; exact (hcs_b1 _).1),
            hU _ (hcs_b1 f.1.1).2]
        rw [hhol]
      have hD_sup : ∀ U : Link4D (cube4 N_m) → G_sc,
          |cubeQuarticDefectField F_sc L π_G (a_lat m) (x_y k₀) U| ≤
            cubeQuarticSupBound F_sc L (a_lat m) := by
        intro U
        unfold cubeQuarticDefectField
        rw [abs_mul, abs_neg, abs_div, abs_pow, abs_inv, show |(24 : ℝ)| = 24 by norm_num]
        have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
        have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
        set C_term : ℝ := 2 * (killingRatio L)⁻¹ +
          2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹
        have hsum_le : |∑ f : CubeFace4D,
              ((killingRatio L)⁻¹ *
                  (1 - L.carrier.wilsonPlaq
                    (π_G (plaquetteHolonomy4D U (cubeShiftSite (x_y k₀) f.1.1, f.1.2))) /
                      (L.repDim : ℝ)) -
                killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ *
                  (1 - F_sc.wilsonPlaq
                    (plaquetteHolonomy4D U (cubeShiftSite (x_y k₀) f.1.1, f.1.2)) /
                      (d_sc : ℝ))))| ≤ 24 * C_term := by
          calc |∑ f : CubeFace4D, _|
              ≤ ∑ _f : CubeFace4D, C_term := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
                set u := plaquetteHolonomy4D U (cubeShiftSite (x_y k₀) f.1.1, f.1.2)
                have hG_abs : |L.carrier.wilsonPlaq (π_G u)| ≤ (L.repDim : ℝ) :=
                  (abs_wilsonPlaq_le L.carrier (π_G u)).trans_eq
                    (CarrierSmallBallRate4D.charPlaq_one_dim L.carrier.rep)
                have hF_abs : |F_sc.wilsonPlaq u| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1 u
                have hG_div : |1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)| ≤ 2 := by
                  have hhi : L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ) ≤ 1 :=
                    (div_le_one hd_G_pos).mpr (le_of_abs_le hG_abs)
                  have hlo : -(1 : ℝ) ≤ L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ) := by
                    rw [le_div_iff₀ hd_G_pos]; linarith [neg_le_of_abs_le hG_abs]
                  exact abs_le.mpr ⟨by linarith, by linarith⟩
                have hF_div : |1 - F_sc.wilsonPlaq u / (d_sc : ℝ)| ≤ 2 := by
                  have hhi : F_sc.wilsonPlaq u / (d_sc : ℝ) ≤ 1 :=
                    (div_le_one hd_sc_pos).mpr (le_of_abs_le hF_abs)
                  have hlo : -(1 : ℝ) ≤ F_sc.wilsonPlaq u / (d_sc : ℝ) := by
                    rw [le_div_iff₀ hd_sc_pos]; linarith [neg_le_of_abs_le hF_abs]
                  exact abs_le.mpr ⟨by linarith, by linarith⟩
                have htri := abs_sub
                  ((killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)))
                  (killingAmplitudeRatio F_sc L *
                    ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ))))
                rw [abs_mul, abs_of_pos (inv_pos.mpr hkL_pos), abs_mul, abs_of_pos hamp_pos,
                  abs_mul, abs_of_pos (inv_pos.mpr hcR_pos)] at htri
                have hm1 := mul_le_mul_of_nonneg_left hG_div (inv_pos.mpr hkL_pos).le
                have hm2 := mul_le_mul_of_nonneg_left hF_div
                  (mul_pos hamp_pos (inv_pos.mpr hcR_pos)).le
                dsimp only [C_term]; linarith
            _ = 24 * C_term := by
                rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
        calc |a_lat m|⁻¹ ^ 4 / 24 * |∑ f : CubeFace4D, _|
            ≤ |a_lat m|⁻¹ ^ 4 / 24 * (24 * C_term) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = cubeQuarticSupBound F_sc L (a_lat m) := by
              dsimp only [C_term]; unfold cubeQuarticSupBound; ring
      have hBspec_nn : 0 ≤ B_spec :=
        pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _
      have hcq_nn : 0 ≤ c_qcol := by dsimp only [c_qcol]; positivity
      have hqc_pt : ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀),
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∀ q ∈ ballCollarPlaqFinset N_m R_m (x_y k₀),
            |duhamelActionCovPair (ballLinkHaar G_sc N_m R_m (x_y k₀))
              (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_scm N_m R_m (x_y k₀) u_in +
                ballCollarAction F_sc.wilsonPlaq β_scm N_m R_m (x_y k₀) (fun _ ↦ 1) u_in)
              (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_scm N_m R_m (x_y k₀) u_in +
                ballCollarAction F_sc.wilsonPlaq β_scm N_m R_m (x_y k₀) W u_in)
              (fun u_in ↦ cubeQuarticDefectField F_sc L π_G (a_lat m) (x_y k₀)
                (patchBallLinks N_m R_m (x_y k₀) u_in (fun _ ↦ 1)))
              (fun u_in ↦ β_scm *
                (F_sc.wilsonPlaq (plaquetteHolonomy4D
                    (patchBallLinks N_m R_m (x_y k₀) u_in W) q) -
                  F_sc.wilsonPlaq (plaquetteHolonomy4D
                    (patchBallLinks N_m R_m (x_y k₀) u_in (fun _ ↦ 1)) q))) τ| ≤
            c_qcol :=
        fun W hW τ hτ q hq ↦ hct_ball (M := N_m) hR1 le_rfl (x_y k₀)
          hsF_cont β_scm (cubeQuarticSupBound F_sc L (a_lat m)) (d_sc : ℝ)
          hDq_nn (Nat.cast_nonneg d_sc) hlaws.2.2.2.2.2.1
          hD_c hD_loc1 hD_sup W hW τ hτ q hq
      have hsep_bd := separated_cubeQuarticDefect_expect_collar_and_peierls_bound
        F_sc L π_G hπG_cont ε₀ β_scm (a_lat m) hR1 (x_y k₀)
        hSpec_c hSpec_ext hBspec_nn hSpec_sup continuous_const (fun _ ↦ hcq_nn) hqc_pt
      have hvar_tight : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
          (fun U ↦ (Spec0_r U -
            ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) Spec0_r) ^ 2)) ≤
          B_spec := by
        have hvar_le := ymExpect4D_var_le_sq_expect (N := cube4 N_m) hsF_cont β_scm hSpec_c
        have hpt_sq : ∀ U, (Spec0_r U) ^ 2 ≤ B_spec ^ 2 := fun U ↦
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hSpec_sup U) 2)
        have hexp_sq : ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
            (fun U ↦ (Spec0_r U) ^ 2) ≤ B_spec ^ 2 := by
          have hm := ymExpect4D_mono_tcdb G_sc hsF_cont β_scm (cube4 N_m)
            (hSpec_c.pow 2) continuous_const hpt_sq
          rwa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_cont β_scm
            (cube4 N_m) (B_spec ^ 2)] at hm
        exact (Real.sqrt_le_sqrt (hvar_le.2.trans hexp_sq)).trans_eq (Real.sqrt_sq hBspec_nn)
      have hcq_ind : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀)).indicator
            fun _ ↦ c_qcol ^ 2)) ≤ c_qcol := by
        have hG_m : MeasurableSet
            (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀)) :=
          ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split
            F_sc ε₀ (M := N_m)).1 (R_m + 2) (x_y k₀)).2.1
        have hZ_pos := wilsonPartition4D_pos G_sc hsF_cont β_scm (cube4 N_m)
        have hBw := continuous_wilsonBoltzmann4D G_sc (N := cube4 N_m) hsF_cont β_scm
        have hi1 : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_scm U *
            (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀)).indicator
              (fun _ ↦ c_qcol ^ 2) U) (linkHaar4D G_sc (cube4 N_m)) := by
          refine ((hBw.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _) :
            Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_scm U * c_qcol ^ 2)
              _).mono'
            (hBw.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hG_m))
            (Eventually.of_forall fun U ↦ ?_)
          unfold wilsonBoltzmann4D
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          by_cases hU : U ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀)
          · rw [Set.indicator_of_mem hU, abs_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem hU, abs_zero]; positivity
        have hexp_le : ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀)).indicator
              fun _ ↦ c_qcol ^ 2) ≤ c_qcol ^ 2 := by
          have hle_c : ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2)
                (x_y k₀)).indicator fun _ ↦ c_qcol ^ 2) ≤
              ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (fun _ ↦ c_qcol ^ 2) := by
            unfold ymExpect4D
            refine div_le_div_of_nonneg_right ?_ hZ_pos.le
            exact integral_mono hi1
              ((hBw.mul continuous_const).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun U ↦ by
                unfold wilsonBoltzmann4D
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                by_cases hU : U ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀)
                · rw [Set.indicator_of_mem hU]
                · rw [Set.indicator_of_notMem hU]; positivity
          rwa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_cont β_scm
            (cube4 N_m) (c_qcol ^ 2)] at hle_c
        exact (Real.sqrt_le_sqrt hexp_le).trans_eq (Real.sqrt_sq hcq_nn)
      have hqc_l2 : 2 * Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
          (fun U ↦ (Spec0_r U -
            ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) Spec0_r) ^ 2)) *
          (768 * ((R_m + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2)
                (x_y k₀)).indicator fun _ ↦ c_qcol ^ 2))) ≤
          2 * B_spec * (768 * ((R_m + 2 : ℕ) : ℝ) ^ 3 * c_qcol) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvar_tight zero_le_two)
          (mul_le_mul_of_nonneg_left hcq_ind (by positivity))
          (by positivity) (by positivity)
      have hqc_term2 : 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) *
          ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (R_m + 2) (x_y k₀))ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_tail :=
        mul_le_mul_of_nonneg_left (hpeierls_k k₀)
          (mul_nonneg (mul_nonneg (by norm_num) hBspec_nn) hDq_nn)
      have hstep_le : |ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP (r + 1)) -
          ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP r)| ≤ B_step := by
        rw [hexp_sub]
        exact hsep_bd.trans (add_le_add hqc_l2 hqc_term2)
      have hprev := ih hr.le
      have hr_eq : B_step + (r : ℝ) * B_step = ((r + 1 : ℕ) : ℝ) * B_step := by
        push_cast; ring
      exact ((abs_sub_le
        (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP (r + 1)))
        (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP r))
        (ymExpect4D G_sc F_sc.wilsonPlaq β_scm (cube4 N_m) (stageP 0))).trans
        (add_le_add hstep_le hprev)).trans_eq hr_eq
  have hsk : stageP k = fun U ↦ ∏ i : Fin k, Φ₀ (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceIte]
  have hs0 : stageP 0 = fun U ↦ ∏ i : Fin k, φ_sc (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp only [Nat.not_lt_zero, ↓reduceIte]
  rw [← hsk, ← hs0]
  exact hrec k le_rfl

/-- **`TCDB3a` (`hlayer3A_transfer_of_tCentered_dyadic_combesThomas`).**
    Discharges `J2`'s exact `hlayer3A_transfer` across any finite central cover from `m`-uniform
    ball Combes-Thomas exponential decay at dyadic radius `cogsDyadicRadius m = 2 ^ (m / 2) + 4`
    and connected `t`-centered near-zone covariance decay (`d_p < cogsDyadicRadius m`), with zero
    new `...Hyp` definitions, zero `ε_cent` shift, and zero `d_p = 4` Cauchy-Schwarz premise. -/
theorem hlayer3A_transfer_of_tCentered_dyadic_combesThomas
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
    (hπG_cont : Continuous π_G) (_hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (_hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf ε₀ C_ct γ_ct : ℝ} (hℓ : 0 < ℓ_conf)
    (hε₀ : 0 < ε₀) (hCct : 0 < C_ct) (hγct : 0 < γ_ct)
    (hct_ball : ∀ {M R R_cut : ℕ} [NeZero M], 1 ≤ R → R + 2 ≤ R_cut →
      ∀ (z : Site4D (cube4 M)) {s_loc : G_sc → ℝ}, Continuous s_loc →
      ∀ (β_loc B_f B_s : ℝ), 0 ≤ B_f → 0 ≤ B_s →
      (∀ v : G_sc, |s_loc v| ≤ B_s) →
      ∀ {f_in : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous f_in →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ballLinkPred M 1 z e → U₁ e = U₂ e) → f_in U₁ = f_in U₂) →
      (∀ U : Link4D (cube4 M) → G_sc, |f_in U| ≤ B_f) →
      ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z (fun _ ↦ 1) u_in)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z W u_in)
          (fun u_in ↦ f_in (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β_loc *
            (s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q))) τ| ≤
        C_ct * B_f * (1 + |β_loc| * B_s) * Real.exp (-(γ_ct * (R : ℝ))))
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (_hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    (hbI_cond : (∃ z : π_G.ker, z ≠ 1) →
      ∃ L_box : ℕ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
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
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
              48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                  (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                    Real.exp (-(superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m *
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype /
                        2)))))
    (hnr_tcent : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_near : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_near m) ∧ Tendsto ε_near atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          have : NeZero (twoLoopTorusSide M₁ K m) :=
            ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          let N_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
          let β_scm := killingCouplingRatio F_sc L * β_Gm +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
          let s_tm := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
            L.carrier.wilsonPlaq β_Gm
            (superAlphaSchedule
              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
              (twoLoopSpacing ℓ_conf M₁) m)
          let A₀ := wilsonAction4D F_sc.wilsonPlaq β_scm
          let A₁ := wilsonAction4D s_tm β_Gm
          let Z_Gm := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
          let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
          let φ_t : Fin n → ℝ → (Link4D (cube4 N_m) → G_sc) → ℝ := fun i t U ↦
            tCenteredBridgeCellField F_sc.wilsonPlaq s_tm (L.carrier.wilsonPlaq ∘ π_G)
              Z_Gm β_scm β_Gm (x_y i) t U
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
            plaqMinSiteDist N_m x_y p < cogsDyadicRadius m →
            |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                (fun U ↦ ∏ i : Fin n, φ_t i t U)
                (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq β_Gm
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m)
                  β_scm (plaquetteHolonomy4D U p)) t -
              ∑ j : Fin n,
                duhamelActionExpect (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                  (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
                duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                  (φ_t j t)
                  (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq β_Gm
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    β_scm (plaquetteHolonomy4D U p)) t| ≤
              ε_near m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6)
    (hfar_tcent : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_far : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_far m) ∧ Tendsto ε_far atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          have : NeZero (twoLoopTorusSide M₁ K m) :=
            ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          let N_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
          let β_scm := killingCouplingRatio F_sc L * β_Gm +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
          let s_tm := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
            L.carrier.wilsonPlaq β_Gm
            (superAlphaSchedule
              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
              (twoLoopSpacing ℓ_conf M₁) m)
          let A₀ := wilsonAction4D F_sc.wilsonPlaq β_scm
          let A₁ := wilsonAction4D s_tm β_Gm
          let Z_Gm := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
          let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
          let φ_t : Fin n → ℝ → (Link4D (cube4 N_m) → G_sc) → ℝ := fun i t U ↦
            tCenteredBridgeCellField F_sc.wilsonPlaq s_tm (L.carrier.wilsonPlaq ∘ π_G)
              Z_Gm β_scm β_Gm (x_y i) t U
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
            cogsDyadicRadius m ≤ plaqMinSiteDist N_m x_y p →
            |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                (fun U ↦ ∏ i : Fin n, φ_t i t U)
                (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq β_Gm
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m)
                  β_scm (plaquetteHolonomy4D U p)) t -
              ∑ j : Fin n,
                duhamelActionExpect (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                  (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
                duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                  (φ_t j t)
                  (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq β_Gm
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    β_scm (plaquetteHolonomy4D U p)) t| ≤
              ε_far m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6) :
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
  let iFinG : Fintype π_G.ker := hπG_ker_fin.fintype
  have hM₁_pos : 0 < M₁ := NeZero.pos M₁
  have hM1_r : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_pos
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have ha_pos : ∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₁ m := ha_props.1
  have ha_zero : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝 0) := ha_props.2.2.2
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let δ_Z := @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinG
  have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π_G).1
  let α_seq := superAlphaSchedule δ_Z a_lat
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let Δβ := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  refine ⟨1, one_pos, fun {k} hk {δ} hδ _ ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  -- Part A: Bridge I (`L.carrier.wilsonPlaq` on `G` -> `s_tamed` on `G_sc`)
  have hBridgeI : ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m)
            (rescaledCubeField L.carrier (canonicalCubeScale (killingRatio L) a_lat m) (β_G m)
              (cube4 (twoLoopTorusSide M₁ K m))) k y -
          siteCorr (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinG
              L.carrier.wilsonPlaq (β_G m) (α_seq m)) (β_G m)
            (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m)
            (aff (canonicalCubeScale (killingRatio L) a_lat m)
              (fieldMean (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinG
                  L.carrier.wilsonPlaq (β_G m) (α_seq m))
                (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) k y| ≤ ε₁ m := by
    by_cases hex : ∃ z : π_G.ker, z ≠ 1
    · obtain ⟨L_box, hcol_bI⟩ := hbI_cond hex
      obtain ⟨ε_col, hε_col0, hcol_ev⟩ := hcol_bI hk hδ
      have hsup_poly :=
        (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat ha_pos).2.2
      let C_mon_k : ℝ := ((killingRatio L)⁻¹) ^ k *
        (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker iFinG : ℝ))
      let ε₁ : ℕ → ℝ := fun m ↦
        48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
          C_mon_k * ((a_lat m) ^ (-((4 * k : ℕ) : ℤ)) * Real.exp (-(α_seq m * (δ_Z / 2))))
      have hε₁_zero : Tendsto ε₁ atTop (𝓝 0) := by
        have hc1 : Tendsto (fun m ↦ 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m) atTop (𝓝 0) := by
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
      have : NeZero (twoLoopTorusSide M₁ K m) :=
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      have heq := hzero_bI (β_G m) (α_seq m) (canonicalCubeScale (killingRatio L) a_lat m)
        (M := twoLoopTorusSide M₁ K m) (a_lat m) k y
      dsimp only at heq ⊢
      rw [heq, sub_self, abs_zero]
  -- Part B: `0`-`ε_cent` Bridge II (`φ_tamed` at `t = 1` -> `Φ₀` at `t = 0`) via `TCDB2b`
  obtain ⟨ε_nr, hnr_nn, hnr_z, hnr_ev⟩ := hnr_tcent hk hδ
  obtain ⟨ε_fr, hfr_nn, hfr_z, hfr_ev⟩ := hfar_tcent hk hδ
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  let ε_duh : ℕ → ℝ := fun m ↦ 6 * (k : ℝ) * S_inf * (ε_nr m + ε_fr m)
  have hε_duh_z : Tendsto ε_duh atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun m ↦ ε_nr m + ε_fr m) atTop (𝓝 0) := by
      simpa only [add_zero] using hnr_z.add hfr_z
    simpa only [mul_zero] using hsum0.const_mul (6 * (k : ℝ) * S_inf)
  -- Part C: `t = 0` quartic operator match (`Φ₀` -> `φ_sc`) via `hct_ball` at `R = 2 ^ (m / 2)`
  -- Reuse `hlayer3A_transfer_of_combesThomasGoodEventCollar`? Direct `t = 0` telescope via `SPQV3`:
  obtain ⟨C_schf, _, hschf⟩ := spanningCutSet_badEvent_expect_le_evenBox F_sc
  have hβG_top : Tendsto β_G atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
  have hrK_pos : 0 < killingCouplingRatio F_sc L := div_pos F_sc.hc_R_pos (killingRatio_pos L)
  have hβsc_top : Tendsto β_sc atTop atTop :=
    (Tendsto.const_mul_atTop hrK_pos hβG_top).atTop_add tendsto_const_nhds
  have hschf_ev : ∀ᶠ m : ℕ in atTop,
      1 ≤ β_sc m ∧
      C_schf * (β_sc m) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
        Real.exp (-(β_sc m * ε₀)) ≤ ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 := by
    have hp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
      (8 * Module.finrank ℝ F_sc.lieAlg)).comp (Tendsto.atTop_mul_const hε₀ hβsc_top)
    let K_c : ℝ := C_schf * (ε₀ ^ (8 * Module.finrank ℝ F_sc.lieAlg))⁻¹
    have hlim0 : Tendsto (fun m : ℕ ↦
        C_schf * (β_sc m) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
          Real.exp (-(β_sc m * ε₀))) atTop (𝓝 0) := by
      have hm := hp0.const_mul K_c
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [hβsc_top.eventually_ge_atTop 1] with m _
      dsimp only [K_c, Function.comp_apply]
      have hne : ε₀ ^ (8 * Module.finrank ℝ F_sc.lieAlg) ≠ 0 := (pow_pos hε₀ _).ne'
      rw [mul_pow]; field_simp [hne]
    have hu24 : 0 < ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 :=
      pow_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))) 24
    filter_upwards [hβsc_top.eventually_ge_atTop 1, hlim0.eventually (Iic_mem_nhds hu24)]
      with m h1 h2
    exact ⟨h1, h2⟩
  have hIR : Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * a_lat m) atTop atTop := by
    have hprod_eq : ∀ m : ℕ, (twoLoopTorusSide M₁ K m : ℝ) * a_lat m =
        (2 : ℝ) * ℓ_conf * (2 : ℝ) ^ K m := fun m ↦ by
      dsimp only [a_lat]; unfold twoLoopTorusSide twoLoopSpacing dyadicConfBase
      have hM1 : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
      have h2m : ((2 : ℝ) ^ m) ≠ 0 := (pow_pos two_pos m).ne'
      push_cast; field_simp [hM1, h2m]
    simp_rw [hprod_eq]
    exact Tendsto.const_mul_atTop (mul_pos two_pos hℓ)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK_top)
  have iNm_all : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hsep_ev := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    (twoLoopTorusSide M₁ K) (fun _ ↦ 0) a_lat ha_pos ha_zero
    (by simp only [Nat.cast_zero, zero_mul, tendsto_const_nhds]) hIR k hδ
  have hrad_zero : Tendsto (fun m : ℕ ↦ ((2 ^ (m / 2) + 2 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((2 ^ (m / 2) : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
      have hdiv_top : Tendsto (fun m : ℕ ↦ m - m / 2) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
      have hinv0 : Tendsto (fun n : ℕ ↦ (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (ℓ_conf / (M₁ : ℝ))
      refine squeeze_zero (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (ha_pos m).le) (fun m ↦ ?_)
        (hinv0.comp hdiv_top)
      dsimp only [a_lat, Function.comp_apply]; unfold twoLoopSpacing dyadicConfBase
      push_cast
      have hm_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ (m - m / 2) := by
        rw [← pow_add]; congr 1; omega
      have h2pos : ((2 : ℝ) ^ (m / 2)) ≠ 0 := (pow_pos two_pos _).ne'
      rw [inv_pow, hm_eq]; field_simp [hM1_r.ne', h2pos]; exact le_rfl
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) * a_lat m) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha_zero.const_mul 2
    exact (by simpa only [add_zero] using h1.add h2 :
      Tendsto (fun m : ℕ ↦ ((2 ^ (m / 2) : ℕ) : ℝ) * a_lat m + 2 * a_lat m) atTop (𝓝 0)).congr
      fun m ↦ by push_cast; ring
  have hrad_lt : ∀ᶠ m : ℕ in atTop, ((2 ^ (m / 2) + 2 : ℕ) : ℝ) * a_lat m ≤ δ / 3 :=
    hrad_zero.eventually (Iic_mem_nhds (by linarith))
  -- Quartic t = 0 telescope via separated_cubeQuarticDefect_expect_collar_and_peierls_bound:
  let Z_G : ℕ → ℝ := canonicalCubeScale (killingRatio L) a_lat
  let Z_sc : ℕ → ℝ := fun m ↦ killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let B_spec_sup : ℕ → ℝ := fun m ↦ (2 * max |Z_G m| |Z_sc m|) ^ (k - 1)
  let c_qcol : ℕ → ℝ := fun m ↦
    C_ct * cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ)) *
      Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))
  let ε_qcol : ℕ → ℝ := fun m ↦
    2 * B_spec_sup m * (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 * c_qcol m)
  set C_peierls : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  let ε_qtail : ℕ → ℝ := fun m ↦
    8 * B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m) *
      C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))
  have hstretch : ∀ {γ : ℝ}, 0 < γ → ∀ (p_deg q_pow : ℕ),
      Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ p_deg * ((2 : ℝ) ^ q_pow) ^ m *
        Real.exp (-(γ * ((2 ^ (m / 2) : ℕ) : ℝ)))) atTop (𝓝 0) :=
    fun hγ p_deg q_pow ↦ dyadic_stretched_exp_tendsto_zero_tcdb hγ p_deg q_pow
  obtain ⟨C_G, hCG_pos, hβG_lin_ev⟩ := twoLoopBetaSchedule_linear_upper_tcdb L hβc hδ_lo hδ_zero
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
    (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  have ha_eq : ∀ m : ℕ, a_lat m = (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := fun m ↦ by
    dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
    push_cast; field_simp [hM1_r.ne']
  have hZG_eq : ∀ m : ℕ, |Z_G m| =
      ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4) * ((2 : ℝ) ^ 4) ^ m := fun m ↦ by
    dsimp only [Z_G]; unfold canonicalCubeScale
    rw [ha_eq m, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos (inv_pos.mpr hkL_pos),
      abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_r),
      abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul, mul_assoc]
  have hZsc_eq : ∀ m : ℕ, |Z_sc m| =
      (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) *
        ((2 : ℝ) ^ 4) ^ m := fun m ↦ by
    dsimp only [Z_sc]; unfold canonicalCubeScale
    rw [ha_eq m, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos hamp_pos, abs_mul,
      abs_of_pos (inv_pos.mpr hcR_pos),
      abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_r),
      abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul]
    ring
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
  have hB_le : ∀ m : ℕ, B_spec_sup m ≤ C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m := by
    intro m
    have h1 : 2 * max |Z_G m| |Z_sc m| ≤ C_Zmax * ((2 : ℝ) ^ 4) ^ m := by
      rw [hZG_eq m, hZsc_eq m, ← max_mul_of_nonneg _ _ (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_Zmax]; linarith) (by positivity)
    calc B_spec_sup m ≤ (C_Zmax * ((2 : ℝ) ^ 4) ^ m) ^ (k - 1) :=
          pow_le_pow_left₀ (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) h1 (k - 1)
      _ = C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m := by
          rw [mul_pow]; congr 1; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hD_le : ∀ m : ℕ, cubeQuarticSupBound F_sc L (a_lat m) ≤ C_Dq * ((2 : ℝ) ^ 4) ^ m := by
    intro m
    unfold cubeQuarticSupBound
    rw [ha_eq m, abs_mul, abs_inv, abs_of_pos (div_pos hℓ hM1_r),
      abs_of_pos (pow_pos two_pos m), mul_inv, inv_inv, mul_pow,
      ← pow_mul, mul_comm m 4, pow_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_Dq]; linarith) (by positivity)
  have hDq_nn : ∀ m : ℕ, 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := fun m ↦ by
    unfold cubeQuarticSupBound
    have := killingRatio_pos L; have := F_sc.hc_R_pos
    have := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    positivity
  have hqcol_z : Tendsto ε_qcol atTop (𝓝 0) := by
    let C_sc_hi : ℝ := 1 + (killingCouplingRatio F_sc L * C_G + |Δβ|) * (d_sc : ℝ)
    let K_qc : ℝ := 2 * C_Zmax ^ (k - 1) * (768 * 27 * C_ct * C_Dq * C_sc_hi)
    have hmaj := (hstretch hγct 1 (4 * k + 3)).const_mul K_qc
    rw [mul_zero] at hmaj
    refine squeeze_zero' (Eventually.of_forall fun m ↦ by
      dsimp only [ε_qcol, c_qcol, B_spec_sup]; have := hDq_nn m; positivity) ?_ hmaj
    filter_upwards [hβG_lin_ev] with m ⟨hβG_pos, hβG_hi⟩
    have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have hsc_m : 1 + |β_sc m| * (d_sc : ℝ) ≤ C_sc_hi * ((m : ℝ) + 1) ^ 1 := by
      rw [pow_one]
      have htri := abs_add_le (killingCouplingRatio F_sc L * β_G m) Δβ
      rw [abs_mul, abs_of_pos hrK_pos, abs_of_pos hβG_pos] at htri
      have hm1 := mul_le_mul_of_nonneg_left hβG_hi hrK_pos.le
      have hm2 : |Δβ| ≤ |Δβ| * ((m : ℝ) + 1) := le_mul_of_one_le_right (abs_nonneg Δβ) hm1_ge1
      have hβsc_le : |β_sc m| ≤ (killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) := by
        dsimp only [β_sc]; linarith
      have hd_mul := mul_le_mul_of_nonneg_right hβsc_le (Nat.cast_nonneg d_sc)
      dsimp only [C_sc_hi]; linarith
    have hcube_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 ≤ 27 * ((2 : ℝ) ^ 3) ^ m := by
      have h1 : 2 ^ (m / 2) + 2 ≤ 3 * 2 ^ m := by
        have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hp2 : 2 ^ (m / 2) ≤ 2 ^ m :=
          Nat.pow_le_pow_right Nat.zero_lt_two (Nat.div_le_self m 2)
        omega
      have hr : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ m := by exact_mod_cast h1
      calc ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 ≤ (3 * (2 : ℝ) ^ m) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3
        _ = 27 * ((2 : ℝ) ^ 3) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm m 3, pow_mul]; norm_num
    have hp_tot : ((2 : ℝ) ^ (4 * (k - 1))) ^ m * (((2 : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ 4) ^ m) =
        ((2 : ℝ) ^ (4 * k + 3)) ^ m := by
      rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add]; congr 2; omega
    have hprod_in := mul_le_mul hcube_le
      (mul_le_mul (hD_le m) hsc_m (by positivity) (by positivity))
      (mul_nonneg (hDq_nn m) (by positivity)) (by positivity)
    have hprod_all := mul_le_mul (hB_le m) hprod_in
      (mul_nonneg (by positivity) (mul_nonneg (hDq_nn m) (by positivity)))
      (mul_nonneg (pow_nonneg hCZmax_pos.le _) (by positivity))
    have hm_all := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_all (by positivity : 0 ≤ 2 * 768 * C_ct))
      (Real.exp_pos (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))).le
    dsimp only [ε_qcol, c_qcol, K_qc]
    calc 2 * B_spec_sup m *
            (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
              (C_ct * cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ)) *
                Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))))
        = (2 * 768 * C_ct) *
            (B_spec_sup m * (((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
              (cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ))))) *
            Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ))) := by ring
      _ ≤ (2 * 768 * C_ct) *
            ((C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m) *
              ((27 * ((2 : ℝ) ^ 3) ^ m) *
                ((C_Dq * ((2 : ℝ) ^ 4) ^ m) * (C_sc_hi * ((m : ℝ) + 1) ^ 1)))) *
            Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ))) := hm_all
      _ = K_qc * (((m : ℝ) + 1) ^ 1 * ((2 : ℝ) ^ (4 * k + 3)) ^ m *
            Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by
          dsimp only [K_qc]
          calc _ = 2 * C_Zmax ^ (k - 1) * (768 * 27 * C_ct * C_Dq * C_sc_hi) *
                (((m : ℝ) + 1) ^ 1 *
                  (((2 : ℝ) ^ (4 * (k - 1))) ^ m * (((2 : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ 4) ^ m)) *
                  Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by ring
            _ = _ := by rw [hp_tot]
  have hqtail_z : Tendsto ε_qtail atTop (𝓝 0) := by
    have hκ : 0 < kappaBanachUV := by
      unfold kappaBanachUV kappaInf
      have hlog : 0 < Real.log (2 + Real.sqrt 3) :=
        Real.log_pos (by linarith [Real.sqrt_nonneg 3])
      linarith
    have hClf_nn : 0 ≤ C_peierls := by
      dsimp only [C_peierls]
      have hlg : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
      positivity
    let K_qt : ℝ := 8 * C_Zmax ^ (k - 1) * C_Dq * C_peierls
    have hmaj := (hstretch hκ 0 (4 * k)).const_mul K_qt
    rw [mul_zero] at hmaj
    refine squeeze_zero (fun m ↦ by
      dsimp only [ε_qtail, B_spec_sup]; have := hDq_nn m; positivity) (fun m ↦ ?_) hmaj
    dsimp only [ε_qtail, K_qt]
    have hp_tot : ((2 : ℝ) ^ (4 * (k - 1))) ^ m * ((2 : ℝ) ^ 4) ^ m = ((2 : ℝ) ^ (4 * k)) ^ m := by
      rw [← mul_pow, ← pow_add]; congr 2; omega
    have hexp_le : Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))) ≤
        Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ.le))
      exact_mod_cast Nat.le_add_right (2 ^ (m / 2)) 2
    have hprod := mul_le_mul (hB_le m) (hD_le m) (hDq_nn m) (by positivity)
    calc 8 * B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m) *
            C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))
        ≤ 8 * ((C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m) *
            (C_Dq * ((2 : ℝ) ^ 4) ^ m)) * C_peierls *
            Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
          have hm1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 8)) hClf_nn
          have hm2 := mul_le_mul hm1 hexp_le (Real.exp_pos _).le (by positivity)
          linarith
      _ = K_qt * (((m : ℝ) + 1) ^ 0 * ((2 : ℝ) ^ (4 * k)) ^ m *
            Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by
          dsimp only [K_qt]; rw [pow_zero, one_mul, ← hp_tot]; ring
  obtain ⟨ε₁, hε₁_z, hev₁⟩ := hBridgeI
  let ε_tot : ℕ → ℝ := fun m ↦ ε₁ m + ε_duh m + (k : ℝ) * (ε_qcol m + ε_qtail m)
  have hε_tot_z : Tendsto ε_tot atTop (𝓝 0) := by
    have hqt : Tendsto (fun m ↦ (k : ℝ) * (ε_qcol m + ε_qtail m)) atTop (𝓝 0) := by
      have hs : Tendsto (fun m ↦ ε_qcol m + ε_qtail m) atTop (𝓝 0) := by
        simpa only [add_zero] using hqcol_z.add hqtail_z
      simpa only [mul_zero] using hs.const_mul (k : ℝ)
    have h12 : Tendsto (fun m ↦ ε₁ m + ε_duh m) atTop (𝓝 0) := by
      simpa only [add_zero] using hε₁_z.add hε_duh_z
    simpa only [add_zero] using h12.add hqt
  refine ⟨ε_tot, hε_tot_z, ?_⟩
  filter_upwards [hev₁, hnr_ev, hfr_ev, hschf_ev, hsep_ev, hrad_lt]
    with m hm₁ hnr_m hfr_m ⟨hβsc_ge1, hschf_m⟩ hsep_m hrad_m y hy_sh hy_bl
  let N_m := twoLoopTorusSide M₁ K m
  have : NeZero N_m := iNm_all m
  let Z_Gm := Z_G m
  let Z_scm := Z_sc m
  let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinG
    L.carrier.wilsonPlaq (β_G m) (α_seq m)
  let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
  let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m) (plaqCubeCellField s_pull))
      (plaqCubeCellField s_pull)
  let Φ₀ : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (plaqCubeCellField s_pull))
      (plaqCubeCellField s_pull)
  let φ_sc := faithfulRescaledCubeField F_sc Z_scm (β_sc m) (cube4 N_m)
  let x_y : Fin k → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) k y i)
  -- Step 1: `0`-`ε_cent` Bridge-II bound (`φ_tamed` -> `Φ₀`)
  have hduh_le : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) Φ₀ k y| ≤ ε_duh m := by
    have hid := @siteCorr_sheetTamed_sub_faithful_eq_tCentered_plaqCov_integral
      G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d_sc F_sc L π_G iFinG hπG_cont hπG_cent
      Z_Gm (β_G m) (α_seq m) (β_sc m) N_m (this) (a_lat m) k y
    rw [hid]
    let K_p : ℝ → Plaquette4D (cube4 N_m) → ℝ := fun t p ↦
      duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
          (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
          (fun U ↦ ∏ i : Fin k,
            tCenteredBridgeCellField F_sc.wilsonPlaq s_tamed s_pull Z_Gm (β_sc m) (β_G m)
              (x_y i) t U)
          (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinG
            L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p)) t -
        ∑ j : Fin k,
          duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            (fun U ↦ ∏ i ∈ Finset.univ.erase j,
              tCenteredBridgeCellField F_sc.wilsonPlaq s_tamed s_pull Z_Gm (β_sc m) (β_G m)
                (x_y i) t U) t *
          duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            (tCenteredBridgeCellField F_sc.wilsonPlaq s_tamed s_pull Z_Gm (β_sc m) (β_G m)
              (x_y j) t)
            (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinG
              L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p)) t
    have hpt_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |∑ p : Plaquette4D (cube4 N_m), K_p t p| ≤ ε_duh m := by
      intro t ht
      have hper_p : ∀ p : Plaquette4D (cube4 N_m),
          |K_p t p| ≤ (ε_nr m + ε_fr m) / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6 := by
        intro p
        by_cases hdc : cogsDyadicRadius m ≤ plaqMinSiteDist N_m x_y p
        · have hf := hfr_m y hy_sh hy_bl t ht p hdc
          have hnn : 0 ≤ ε_nr m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6 :=
            div_nonneg (hnr_nn m) (by positivity)
          rw [add_div]; linarith
        · have hn := hnr_m y hy_sh hy_bl t ht p (Nat.lt_of_not_ge hdc)
          have hnn : 0 ≤ ε_fr m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6 :=
            div_nonneg (hfr_nn m) (by positivity)
          rw [add_div]; linarith
      exact plaq_sum_le_shell_tsum_tcdb (M := N_m) hk_pos x_y (K_p t)
        (add_nonneg (hnr_nn m) (hfr_nn m)) hper_p
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε_duh m) (f := fun t ↦ ∑ p : Plaquette4D (cube4 N_m), K_p t p) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        exact hpt_t t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint_norm
    exact hint_norm
  -- Step 2: t = 0 quartic operator match via quartic_siteCorr_telescope_le_tcdb
  have hM_even : N_m = 2 * (2 ^ K m * dyadicConfBase M₁ m) := by
    dsimp only [N_m]; unfold twoLoopTorusSide; ring
  have hsep_nat : ∀ i j : Fin k, i ≠ j → 2 ^ (m / 2) + 2 ≤ torusInfDist N_m (x_y i) (x_y j) := by
    intro i j hij
    have hdist_r := (hsep_m y hy_sh hy_bl).2.2 i j hij
    have hmul_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) * a_lat m ≤
        a_lat m * (torusInfDist N_m (x_y i) (x_y j) : ℝ) := hrad_m.trans hdist_r
    have hcast_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ≤ (torusInfDist N_m (x_y i) (x_y j) : ℝ) :=
      le_of_mul_le_mul_right (hmul_le.trans_eq (mul_comm _ _)) (ha_pos m)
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
  have hop_le : |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) Φ₀ k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤
      (k : ℝ) * (ε_qcol m + ε_qtail m) := by
    have hraw := quartic_siteCorr_telescope_le_tcdb F_sc L π_G π hπG_cont
      hπ_cont hπ_surj hπ_ker_fin hcompat hCct hct_ball a_lat m N_m (2 ^ (m / 2)) k
      Nat.one_le_two_pow (β_sc m)
      (C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))))
      y hsep_nat hpeierls_k
    dsimp only at hraw
    exact hraw.trans_eq (by dsimp only [ε_qcol, ε_qtail, B_spec_sup, c_qcol, Z_G, Z_sc]; ring)
  -- Combine Bridge I + `0`-`ε_cent` Bridge II + `t = 0` quartic match
  have hb₂ : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤
      ε_duh m + (k : ℝ) * (ε_qcol m + ε_qtail m) :=
    (abs_sub_le _ (siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) Φ₀ k y) _).trans
      (add_le_add hduh_le hop_le)
  exact ((abs_sub_le _ (siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y) _).trans
    (add_le_add (hm₁ y hy_sh hy_bl) hb₂)).trans_eq (by dsimp only [ε_tot]; ring)

/-- **`TCDB3b` (`spin4k_hlayer3A_transfer_of_tCentered_dyadic_combesThomas`).**
    Routes `Spin(4k)` Dirac-to-chiral Layer-3A transfer through `semiSpin4kCover k` (`COGS1a`) and
    `hlayer3A_transfer_of_tCentered_dyadic_combesThomas`, eliminating `ε_cent` and fixed-`d_p = 4`
    Cauchy-Schwarz on `Spin4kGroup k` (`2 ≤ k`) with zero new `...Hyp` definitions. -/
theorem spin4k_hlayer3A_transfer_of_tCentered_dyadic_combesThomas
    (k : ℕ) (hk : 2 ≤ k)
    {ℓ_conf ε₀ C_ct γ_ct : ℝ} (hℓ : 0 < ℓ_conf)
    (hε₀ : 0 < ε₀) (hCct : 0 < C_ct) (hγct : 0 < γ_ct)
    (hct_ball : ∀ {M R R_cut : ℕ} [NeZero M], 1 ≤ R → R + 2 ≤ R_cut →
      ∀ (z : Site4D (cube4 M)) {s_loc : Spin4kGroup k → ℝ}, Continuous s_loc →
      ∀ (β_loc B_f B_s : ℝ), 0 ≤ B_f → 0 ≤ B_s →
      (∀ v : Spin4kGroup k, |s_loc v| ≤ B_s) →
      ∀ {f_in : (Link4D (cube4 M) → Spin4kGroup k) → ℝ}, Continuous f_in →
      (∀ U₁ U₂ : Link4D (cube4 M) → Spin4kGroup k,
        (∀ e : Link4D (cube4 M), ballLinkPred M 1 z e → U₁ e = U₂ e) → f_in U₁ = f_in U₂) →
      (∀ U : Link4D (cube4 M) → Spin4kGroup k, |f_in U| ≤ B_f) →
      ∀ W ∈ shiftedSpanningCutSetGoodEvent4D (spin4kDiracFaithfulCarrier k hk) ε₀ M R_cut z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar (Spin4kGroup k) M R z)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z (fun _ ↦ 1) u_in)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z W u_in)
          (fun u_in ↦ f_in (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β_loc *
            (s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q))) τ| ≤
        C_ct * B_f * (1 + |β_loc| * B_s) * Real.exp (-(γ_ct * (R : ℝ))))
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D (Spin4kGroup k)
      (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
      (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
        (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) *
          twoLoopBetaSchedule (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
          identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
            (spin4kIsCompactConnectedSimpleLieGroup k hk))
        (dyadicConfBase M₁ m) ≤ 1 / 80)
    (hbI_ss : (∃ z : (semiSpin4kCover k).ker, z ≠ 1) →
      ∃ L_box : ℕ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                (twoLoopBetaSchedule (SemiSpin4kGroup k)
                  (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                  (canonicalCubeScale
                    (killingRatio (semiSpin4kIsCompactConnectedSimpleLieGroup k hk))
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule (SemiSpin4kGroup k)
                    (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr
                (@sheetTamedCoverPlaq (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ (2 ^ (2 * k))
                  (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                  (semiSpin4kCover_ker_finite hk).fintype
                  (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                  (twoLoopBetaSchedule (SemiSpin4kGroup k)
                    (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                      (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                      (semiSpin4kCover_ker_finite hk).fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule (SemiSpin4kGroup k)
                  (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale
                    (killingRatio (semiSpin4kIsCompactConnectedSimpleLieGroup k hk))
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean
                    (@sheetTamedCoverPlaq (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ (2 ^ (2 * k))
                      (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                      (semiSpin4kCover_ker_finite hk).fintype
                      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                      (twoLoopBetaSchedule (SemiSpin4kGroup k)
                        (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                          (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                          (semiSpin4kCover_ker_finite hk).fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule (SemiSpin4kGroup k)
                      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField
                      ((semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq ∘
                        semiSpin4kCover k)))
                  (plaqCubeCellField
                    ((semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq ∘
                      semiSpin4kCover k))) n y| ≤
              48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                |canonicalCubeScale
                    (killingRatio (semiSpin4kIsCompactConnectedSimpleLieGroup k hk))
                    (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                  (6 * (L_box : ℝ) ^ 4 *
                    (@Fintype.card (semiSpin4kCover k).ker
                      (semiSpin4kCover_ker_finite hk).fintype : ℝ) *
                    Real.exp (-(superAlphaSchedule
                      (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                        (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                        (semiSpin4kCover_ker_finite hk).fintype)
                      (twoLoopSpacing ℓ_conf M₁) m *
                      (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                        (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                        (semiSpin4kCover_ker_finite hk).fintype / 2)))))
    (hnr_tcent : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_near : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_near m) ∧ Tendsto ε_near atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          have : NeZero (twoLoopTorusSide M₁ K m) :=
            ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          let N_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
          let hp_ss := semiSpin4kCarrierHom_props k hk
          let β_Gm := twoLoopBetaSchedule (SemiSpin4kGroup k) L_ss β_cross δβ m
          let β_scm := killingCouplingRatio (spin4kDiracFaithfulCarrier k hk) L_ss * β_Gm +
            hasenfratzOneLoopShift (spin4kDiracFaithfulCarrier k hk) L_ss
              (semiSpin4kCarrierHom k hk) hp_ss.1 hp_ss.2.1 hp_ss.2.2.1
          let s_tm := @sheetTamedCoverPlaq (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ (2 ^ (2 * k))
            (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
            (semiSpin4kCover_ker_finite hk).fintype L_ss.carrier.wilsonPlaq β_Gm
            (superAlphaSchedule
              (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                (semiSpin4kCover_ker_finite hk).fintype)
              (twoLoopSpacing ℓ_conf M₁) m)
          let A₀ := wilsonAction4D (spin4kDiracFaithfulCarrier k hk).wilsonPlaq β_scm
          let A₁ := wilsonAction4D s_tm β_Gm
          let Z_Gm := canonicalCubeScale (killingRatio L_ss) (twoLoopSpacing ℓ_conf M₁) m
          let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
          let φ_t : Fin n → ℝ → (Link4D (cube4 N_m) → Spin4kGroup k) → ℝ := fun i t U ↦
            tCenteredBridgeCellField (spin4kDiracFaithfulCarrier k hk).wilsonPlaq s_tm
              (L_ss.carrier.wilsonPlaq ∘ semiSpin4kCover k) Z_Gm β_scm β_Gm (x_y i) t U
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
            plaqMinSiteDist N_m x_y p < cogsDyadicRadius m →
            |duhamelActionCovPair (linkHaar4D (Spin4kGroup k) (cube4 N_m)) A₀ A₁
                (fun U ↦ ∏ i : Fin n, φ_t i t U)
                (fun U ↦ @bridgeIIPlaqActionDiff (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _
                  (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                  (semiSpin4kCover_ker_finite hk).fintype L_ss.carrier.wilsonPlaq β_Gm
                  (superAlphaSchedule
                    (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                      (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                      (semiSpin4kCover_ker_finite hk).fintype)
                    (twoLoopSpacing ℓ_conf M₁) m)
                  β_scm (plaquetteHolonomy4D U p)) t -
              ∑ j : Fin n,
                duhamelActionExpect (linkHaar4D (Spin4kGroup k) (cube4 N_m)) A₀ A₁
                  (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
                duhamelActionCovPair (linkHaar4D (Spin4kGroup k) (cube4 N_m)) A₀ A₁
                  (φ_t j t)
                  (fun U ↦ @bridgeIIPlaqActionDiff (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _
                    (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                    (semiSpin4kCover_ker_finite hk).fintype L_ss.carrier.wilsonPlaq β_Gm
                    (superAlphaSchedule
                      (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                        (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                        (semiSpin4kCover_ker_finite hk).fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    β_scm (plaquetteHolonomy4D U p)) t| ≤
              ε_near m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6)
    (hfar_tcent : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_far : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_far m) ∧ Tendsto ε_far atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          have : NeZero (twoLoopTorusSide M₁ K m) :=
            ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          let N_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
          let hp_ss := semiSpin4kCarrierHom_props k hk
          let β_Gm := twoLoopBetaSchedule (SemiSpin4kGroup k) L_ss β_cross δβ m
          let β_scm := killingCouplingRatio (spin4kDiracFaithfulCarrier k hk) L_ss * β_Gm +
            hasenfratzOneLoopShift (spin4kDiracFaithfulCarrier k hk) L_ss
              (semiSpin4kCarrierHom k hk) hp_ss.1 hp_ss.2.1 hp_ss.2.2.1
          let s_tm := @sheetTamedCoverPlaq (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ (2 ^ (2 * k))
            (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
            (semiSpin4kCover_ker_finite hk).fintype L_ss.carrier.wilsonPlaq β_Gm
            (superAlphaSchedule
              (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                (semiSpin4kCover_ker_finite hk).fintype)
              (twoLoopSpacing ℓ_conf M₁) m)
          let A₀ := wilsonAction4D (spin4kDiracFaithfulCarrier k hk).wilsonPlaq β_scm
          let A₁ := wilsonAction4D s_tm β_Gm
          let Z_Gm := canonicalCubeScale (killingRatio L_ss) (twoLoopSpacing ℓ_conf M₁) m
          let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
          let φ_t : Fin n → ℝ → (Link4D (cube4 N_m) → Spin4kGroup k) → ℝ := fun i t U ↦
            tCenteredBridgeCellField (spin4kDiracFaithfulCarrier k hk).wilsonPlaq s_tm
              (L_ss.carrier.wilsonPlaq ∘ semiSpin4kCover k) Z_Gm β_scm β_Gm (x_y i) t U
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
            cogsDyadicRadius m ≤ plaqMinSiteDist N_m x_y p →
            |duhamelActionCovPair (linkHaar4D (Spin4kGroup k) (cube4 N_m)) A₀ A₁
                (fun U ↦ ∏ i : Fin n, φ_t i t U)
                (fun U ↦ @bridgeIIPlaqActionDiff (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _
                  (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                  (semiSpin4kCover_ker_finite hk).fintype L_ss.carrier.wilsonPlaq β_Gm
                  (superAlphaSchedule
                    (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                      (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                      (semiSpin4kCover_ker_finite hk).fintype)
                    (twoLoopSpacing ℓ_conf M₁) m)
                  β_scm (plaquetteHolonomy4D U p)) t -
              ∑ j : Fin n,
                duhamelActionExpect (linkHaar4D (Spin4kGroup k) (cube4 N_m)) A₀ A₁
                  (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
                duhamelActionCovPair (linkHaar4D (Spin4kGroup k) (cube4 N_m)) A₀ A₁
                  (φ_t j t)
                  (fun U ↦ @bridgeIIPlaqActionDiff (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _
                    (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                    (semiSpin4kCover_ker_finite hk).fintype L_ss.carrier.wilsonPlaq β_Gm
                    (superAlphaSchedule
                      (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                        (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk) (semiSpin4kCover k)
                        (semiSpin4kCover_ker_finite hk).fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    β_scm (plaquetteHolonomy4D U p)) t| ≤
              ε_far m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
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
                (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
  have hinv := spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq k hk
  obtain ⟨_, hfaith_ss, hcent, _, hhaar, _, hkr, hsl, hsch, hrK, hamp, hsh, hcorr⟩ := hinv
  let F_dir := spin4kDiracFaithfulCarrier k hk
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
  let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
  let hp_ss := semiSpin4kCarrierHom_props k hk
  have hβc_ss : 2 * oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ β_cross := by rwa [hsl]
  have hδ_ss : ∀ m : ℕ, -oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ δβ m :=
    fun m ↦ by rw [hsl]; exact hδ_lo m
  have hcold_ss : ∀ m : ℕ,
      swapDefect4D (Spin4kGroup k) F_dir.wilsonPlaq
        (killingCouplingRatio F_dir L_ss *
          twoLoopBetaSchedule (SemiSpin4kGroup k) L_ss β_cross δβ m +
          hasenfratzOneLoopShift F_dir L_ss (semiSpin4kCarrierHom k hk)
            hp_ss.1 hp_ss.2.1 hp_ss.2.2.1)
        (dyadicConfBase M₁ m) ≤ 1 / 80 := fun m ↦ by
    rw [hrK, hsch, hsh]; exact hcold_sc m
  obtain ⟨r_UV, hr_pos, htr_ss⟩ := hlayer3A_transfer_of_tCentered_dyadic_combesThomas
    F_dir L_ss (semiSpin4kCover k) (semiSpin4kCarrierHom k hk)
    (continuous_semiSpin4kCover k) (surjective_semiSpin4kCover k) hcent hhaar
    hp_ss.1 hp_ss.2.1 (semiSpin4kCover_ker_finite hk) hp_ss.2.2.1 hp_ss.2.2.2
    hfaith_ss hℓ hε₀ hCct hγct hct_ball hβc_ss hδ_ss hδ_zero K hK_top hcold_ss
    hbI_ss hnr_tcent hfar_tcent
  refine ⟨r_UV, hr_pos, fun {n} hn {δ} hδ hδr ↦ ?_⟩
  obtain ⟨ε_seq, hε0, hev⟩ := htr_ss hn hδ hδr
  refine ⟨ε_seq, hε0, ?_⟩
  filter_upwards [hev] with m hm y hy_sh hy_bl
  have : NeZero (twoLoopTorusSide M₁ K m) :=
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hc_eq := hcorr (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
    (canonicalCubeScale (killingRatio L_sp) (twoLoopSpacing ℓ_conf M₁) m)
    (twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m) n y
  dsimp only [L_ss, L_sp, F_dir, hp_ss] at hm hc_eq ⊢
  rw [hc_eq]
  simpa only [hkr, hsch, hrK, hamp, hsh] using hm y hy_sh hy_bl

/-- **`TCDB3c` (`clayComplete4D_of_tCentered_dyadic_combesThomas`).**
    Welds `hlayer3A_transfer_of_tCentered_dyadic_combesThomas` directly into `CC4a`
    (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`) and `ACFT2`'s
    `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp` with zero `ε_cent` premise and zero new
    `...Hyp` definitions. -/
theorem clayComplete4D_of_tCentered_dyadic_combesThomas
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
    {ℓ_conf ε₀ C_ct γ_ct : ℝ} (hℓ : 0 < ℓ_conf)
    (hε₀ : 0 < ε₀) (hCct : 0 < C_ct) (hγct : 0 < γ_ct)
    (hct_ball : ∀ {M R R_cut : ℕ} [NeZero M], 1 ≤ R → R + 2 ≤ R_cut →
      ∀ (z : Site4D (cube4 M)) {s_loc : G_sc → ℝ}, Continuous s_loc →
      ∀ (β_loc B_f B_s : ℝ), 0 ≤ B_f → 0 ≤ B_s →
      (∀ v : G_sc, |s_loc v| ≤ B_s) →
      ∀ {f_in : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous f_in →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ballLinkPred M 1 z e → U₁ e = U₂ e) → f_in U₁ = f_in U₂) →
      (∀ U : Link4D (cube4 M) → G_sc, |f_in U| ≤ B_f) →
      ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z (fun _ ↦ 1) u_in)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z W u_in)
          (fun u_in ↦ f_in (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β_loc *
            (s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q))) τ| ≤
        C_ct * B_f * (1 + |β_loc| * B_s) * Real.exp (-(γ_ct * (R : ℝ))))
    {M₀ : ℕ} [NeZero M₀]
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
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hbridge_tcent : ∀ {M₁ : ℕ} [NeZero M₁]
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
        ∃ L_box : ℕ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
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
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (fieldMean
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                  |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                    (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                      Real.exp (-(superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m *
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype /
                          2))))) ∧
      (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_near : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_near m) ∧ Tendsto ε_near atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            have : NeZero (twoLoopTorusSide M₁ K m) :=
              ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
            let N_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
            let β_scm := killingCouplingRatio F_sc L * β_Gm +
              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
            let s_tm := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
              L.carrier.wilsonPlaq β_Gm
              (superAlphaSchedule
                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m)
            let A₀ := wilsonAction4D F_sc.wilsonPlaq β_scm
            let A₁ := wilsonAction4D s_tm β_Gm
            let Z_Gm := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
            let φ_t : Fin n → ℝ → (Link4D (cube4 N_m) → G_sc) → ℝ := fun i t U ↦
              tCenteredBridgeCellField F_sc.wilsonPlaq s_tm (L.carrier.wilsonPlaq ∘ π_G)
                Z_Gm β_scm β_Gm (x_y i) t U
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
              plaqMinSiteDist N_m x_y p < cogsDyadicRadius m →
              |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                  (fun U ↦ ∏ i : Fin n, φ_t i t U)
                  (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq β_Gm
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    β_scm (plaquetteHolonomy4D U p)) t -
                ∑ j : Fin n,
                  duhamelActionExpect (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                    (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
                  duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                    (φ_t j t)
                    (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq β_Gm
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      β_scm (plaquetteHolonomy4D U p)) t| ≤
                ε_near m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6) ∧
      (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_far : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_far m) ∧ Tendsto ε_far atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            have : NeZero (twoLoopTorusSide M₁ K m) :=
              ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
            let N_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
            let β_scm := killingCouplingRatio F_sc L * β_Gm +
              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
            let s_tm := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
              L.carrier.wilsonPlaq β_Gm
              (superAlphaSchedule
                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m)
            let A₀ := wilsonAction4D F_sc.wilsonPlaq β_scm
            let A₁ := wilsonAction4D s_tm β_Gm
            let Z_Gm := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
            let φ_t : Fin n → ℝ → (Link4D (cube4 N_m) → G_sc) → ℝ := fun i t U ↦
              tCenteredBridgeCellField F_sc.wilsonPlaq s_tm (L.carrier.wilsonPlaq ∘ π_G)
                Z_Gm β_scm β_Gm (x_y i) t U
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
              cogsDyadicRadius m ≤ plaqMinSiteDist N_m x_y p →
              |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                  (fun U ↦ ∏ i : Fin n, φ_t i t U)
                  (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq β_Gm
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    β_scm (plaquetteHolonomy4D U p)) t -
                ∑ j : Fin n,
                  duhamelActionExpect (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                    (fun U ↦ ∏ i ∈ Finset.univ.erase j, φ_t i t U) t *
                  duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m)) A₀ A₁
                    (φ_t j t)
                    (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq β_Gm
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      β_scm (plaquetteHolonomy4D U p)) t| ≤
                ε_far m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6))
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree L_sc F_sc L π_G hπG_ker_fin
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      let hbr := hbridge_tcent hβc hδ_lo hδ_zero K hK_top hcold
      hlayer3A_transfer_of_tCentered_dyadic_combesThomas F_sc L π_G π hπG_cont hπG_surj hπG_cent
        hπG_haar hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G
        hℓ hε₀ hCct hγct hct_ball hβc hδ_lo hδ_zero K hK_top hcold
        hbr.1 hbr.2.1 hbr.2.2)
    hlayer3B_cf

end

end Aperanton.TCenteredDuhamelBridgeIIAndS8FoilRepair4D
