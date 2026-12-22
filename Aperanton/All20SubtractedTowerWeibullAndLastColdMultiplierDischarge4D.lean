/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVBareWilsonSubExpMoments4D
import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D

/-!
# All-20-Family Subtracted-Word Sub-Weibull Annulus MGF, Last-Cold Schedule Quintic Ceiling, and
# Zero-Coupling Pseudoscalar Factorization

WHAT IT BINDS. Four-dimensional Haar-Wilson expectations across every faithful matrix gauge carrier
on even four-tori, the recursive mean-subtracted hypercubic renormalization tower of Root 937,
the planar-square good-event Ursell condition and last-cold schedule of the Root 941 scoreboard,
and the dual-plaquette pseudoscalar reflection-pair observable.

WHAT THE MODULE PROVES.

1. Unconditional all-carrier shifted plaquette-deficit moments, subtracted-word sub-Weibull
   annulus exponential moments, and bare-versus-scaled curvature moment dichotomy on even tori:
   - `faithfulCarrier_shifted_plaqDeficit_mgf_and_moments_evenBox`
   - `all20_faithfulCarrier_subtractedPlaqCombo_subWeibull_mgf_evenBox`
   - `all20_faithfulCarrier_dual_and_stress_moment_dichotomy_evenBox`
   Lifts Root 937 from special unitary groups to every faithful matrix gauge carrier across all
   twenty compact simple Lie group families and their covers on every even four-torus at coupling
   at least one, with zero open hypotheses.

2. Elementary log-ratio antitonicity, fourth-cumulant fourth-moment bound, quintic inverse-spacing
   coupling ceiling from the planar-square Ursell floor, and automatic mean-subtracted tower class
   discharge along the dyadic last-cold schedule:
   - `one_add_log_div_antitone_on_Ici_one`
   - `abs_connSiteCumulant4_le_four_fourth_moment`
   - `schedule_quintic_invSpacing_ceiling_of_condPlanarSquare`
   - `dyadicLastColdSchedule_quintic_bound_and_meanSubtractedTower_laws`
   Combines the planar-square Ursell lower bound of Root 933 with the bare-Wilson fourth-moment
   upper bound to prove that any divergent coupling schedule satisfying the scoreboard's
   planar-square condition grows at most as the fifth power of the inverse lattice spacing,
   discharging all three Free-Base-Tower Class laws and cell-reflection invariance of the
   mean-subtracted tuned tower along the clamped dyadic last-cold schedule from the scoreboard's
   existing step and Ursell premises alone.

3. Zero-coupling separated pseudoscalar two-point factorization and reflection-pair vanishing:
   - `zero_beta_pseudoscalar_disjoint_twoPoint_eq_zero`
   - `zero_beta_pseudoscalar_reflPair_eventually_zero`
   At zero coupling, parity oddness and product-Haar link factorization annihilate separated
   dual-pseudoscalar two-point expectations identically, so the reflection-pair Schwinger pairing
   vanishes eventually along any growing torus sequence at zero coupling.
GRADE AT ENTRY (2026-12-08, the desk; root 963; the text read has the digest
2276393327 82765).

WHAT IT BINDS. Wilson's expectation ymExpect4D on even 4D tori for every faithful matrix
carrier, the deficit of a plaquette, root 937's mean-subtracted tuned tower
meanSubtractedTunedTower4D with its subtracted words and the annulus mean annulusCondCentred
of their combinations, the dual pseudoscalar and the stress tensor cell fields, the connected
four-site cumulant, the statement S4 of the scoreboard (root 933's
SpanningCutSetCondPlanarSquareBoxHyp), the last cold schedule with the scoreboard's step row,
the laws of the Free-Base-Tower class (polynomially bounded multipliers, the reflection-wired
package, the trace multiplier), and the reflection-pair Schwinger pairing of the pseudoscalar.

WHAT IT PROVES.
(1) faithfulCarrier_shifted_plaqDeficit_mgf_and_moments_evenBox,
    all20_faithfulCarrier_subtractedPlaqCombo_subWeibull_mgf_evenBox,
    all20_faithfulCarrier_dual_and_stress_moment_dichotomy_evenBox: THE DEFICIT OF A PLAQUETTE
    IS AT THE THERMAL LEVEL UNDER WILSON'S WEIGHT, FOR EVERY CARRIER. For every faithful
    carrier there is A_F >= 1 such that on every even torus, at every beta >= 1 and every
    plaquette p with deficit D_p: the mean of exp(beta max(0, D_p - A_F (1 + log beta) /
    beta)) is at most 2; the mean of exp((beta / (4 A_F (1 + log beta))) D_p) is at most
    2 e^(1/4); and the mean of D_p^q is at most 3 (2 A_F (1 + log beta) / beta)^q q! for
    every q. With them, on the cube of even side: the moments of the subtracted words of
    root 937's tower and of their annulus means, and the six conjuncts of clause 13 of the
    third bundle (the sub-Weibull bound of the separated n-site annulus means, with the good
    set the whole space) in the window ((2n)^k 768 k^k R^(4k) <= c_w (theta beta)^k); and the
    moments of the pseudoscalar and stress fields: of the order ((1 + log beta) / beta)^q q!
    unscaled, bounded by 3 (6 |z_s| A_F / d)^q q! after the scaling z_s beta / (1 + log
    beta).
(2) one_add_log_div_antitone_on_Ici_one, abs_connSiteCumulant4_le_four_fourth_moment,
    schedule_quintic_invSpacing_ceiling_of_condPlanarSquare,
    dyadicLastColdSchedule_quintic_bound_and_meanSubtractedTower_laws: S4 BOUNDS THE RATE OF
    THE SCHEDULE. (1 + log y) / y falls on [1, infinity). The connected four-site cumulant of
    a shift-covariant cell field is at most four times its centred fourth moment at one
    site. FROM S4 along a schedule that tends to infinity, for a compact connected simple Lie
    group whose carrier is faithful: the schedule is at most C_beta times the fifth power of
    the inverse spacing at every index. FROM the step row hstep and S4 along the last cold
    schedule, and multipliers z_diag, z_off polynomially bounded in the inverse spacing with
    z_tr convergent: the last cold schedule has the quintic bound, the clamped schedule
    max(1, last cold) equals it eventually, and root 937's tower along the clamped schedule
    has polynomially bounded multipliers, is a reflection-wired package, has convergent
    trace multiplier, and its word combinations are invariant under the cell reflection.
(3) zero_beta_pseudoscalar_disjoint_twoPoint_eq_zero,
    zero_beta_pseudoscalar_reflPair_eventually_zero: A BED AT THE DIAL 0 FOR CLAUSE 41. At
    beta = 0 the rescaled two-point mean of the pseudoscalar field at two sites with disjoint
    neighbourhoods is 0 (the field is odd and the links are independent), and the
    reflection-pair pairing of a test function supported at positive times vanishes
    eventually along every growing torus sequence.

HOW IT MEETS THE OTHER ROOTS. (1) is the thermal bound of the plaquette deficit under
Wilson's own weight with no hypothesis (the level (1 + log beta) / beta of the proof line's
16.47); it is the bound that part (c) of the rung theorem asks under the weight of the rest
of a rung at a fixed coarse field, where it is not yet in the library. It lifts root 937's
moments and the six conjuncts of its sub-Weibull annulus bound (clause 13 of root 846's
list) from SU(N) to every faithful carrier, in the stated window; the statement S7
(FreeBaseTowerClassLayer3BAtLatticeLimitHyp) stays a hypothesis of root 961. (2) agrees with
the fast-cool bed of root 960 from the other side: a schedule that meets S4 cannot outrun
the fifth power of the inverse spacing; and it discharges the three
class laws of the tower along the last cold schedule FROM the scoreboard's own step row and
S4. (3) shows that clause 41 needs the dial to grow.

ITS STRENGTH. (1), the first two statements of (2) and (3) have no hypothesis beyond the
ones they name, and (1) binds Wilson's weight on every even torus. The ceiling of the
schedule takes S4; the last statement of (2) takes hstep, S4 along the last cold schedule
and the polynomial bounds of the multipliers; no statement of the module derives them.

THE DOMAIN OF ITS THEOREMS. (1): every compact second countable Hausdorff group with a
faithful matrix carrier, every even torus, beta >= 1. (2): reals 1 <= M <= y; every compact
group with a continuous plaquette function and a shift-covariant continuous cell field; every
compact connected simple Lie group whose carrier is faithful, l_conf > 0. (3): every compact
group with a continuous class function s with s(u^(-1)) = s(u), every cube, every growing
torus sequence.

THE CONTROL WORKS: the false claim ((1 + log 1) / 1 <= (1 + log e^2) / e^2, that is
1 <= 3 / e^2; the module proves the reverse inequality) is rejected with a type mismatch at
the claim, LEAN_RC=1, in the control run here with the lemma instantiated at M = 1, y = e^2
before the claim is compared (records in unify/agy/land/ctl_r963; the true direction of the
same instance compiles, LEAN_RC=0). The control as staged at 22:16 (a copy and its record are
kept in the same folder) ends LEAN_RC=1 with a mismatch at the first argument of the lemma
and a failed linarith on its second argument: the claim fixed the lemma's M at e^2 before its
arguments were read. Every one of the nine names of the module's header is a declaration of
the module; its probe has nine axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.All20SubtractedTowerWeibullAndLastColdMultiplierDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVBareWilsonSubExpMoments4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

noncomputable section

private lemma ymExpect4D_mono_aswl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (f g : (Link4D N → G) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ U, f U ≤ g U) :
    ymExpect4D G s β N f ≤ ymExpect4D G s β N g := by
  have hnn := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N
    (F := fun U ↦ g U - f U) (fun U ↦ sub_nonneg.mpr (hfg U))
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (F := g) (F' := f) hg hf] at hnn
  linarith

/-! ## Section 1. All-20-Family Subtracted-Word Sub-Weibull Annulus MGF & Stress Dichotomy -/

/-- **`ASWL1a` (`faithfulCarrier_shifted_plaqDeficit_mgf_and_moments_evenBox`).**
    Unconditionally on 4D Haar-Wilson for **every** `F : FaithfulGaugeCarrier G d` across all 20
    compact simple Lie group families and their covers, there exists `A_F ≥ 1` (independent of
    `N, n, β, p, q`) such that on every even 4-torus `N μ = 2 * n μ` at every `1 ≤ β` and
    plaquette `p : Plaquette4D N` with `D_p U := (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)`:
    1. Shifted exponential MGF:
       `ymExpect4D G F.wilsonPlaq β N (fun U ↦ Real.exp (β * max 0 (D_p U - δ_c))) ≤ 2`
       where `δ_c = A_F * (1 + Real.log β) / β`;
    2. Unshifted log-damped exponential MGF:
       `ymExpect4D G F.wilsonPlaq β N
         (fun U ↦ Real.exp ((β / (4 * A_F * (1 + Real.log β))) * D_p U)) ≤ 2 * Real.exp (1 / 4)`;
    3. All-order factorial moments (`∀ q : ℕ`):
       `ymExpect4D G F.wilsonPlaq β N (fun U ↦ (D_p U) ^ q) ≤
         3 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ)`. -/
theorem faithfulCarrier_shifted_plaqDeficit_mgf_and_moments_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ A_F : ℝ, 1 ≤ A_F ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ p : Plaquette4D N,
        let D_p : (Link4D N → G) → ℝ := fun U ↦
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)
        ymExpect4D G F.wilsonPlaq β N
            (fun U ↦ Real.exp (β * max 0 (D_p U - A_F * (1 + Real.log β) / β))) ≤ 2 ∧
        ymExpect4D G F.wilsonPlaq β N
            (fun U ↦ Real.exp ((β / (4 * A_F * (1 + Real.log β))) * D_p U)) ≤
          2 * Real.exp (1 / 4) ∧
        ∀ q : ℕ,
          ymExpect4D G F.wilsonPlaq β N (fun U ↦ (D_p U) ^ q) ≤
            3 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ) := by
  obtain ⟨⟨C_rate, _, hexp_schf⟩, -⟩ :=
    faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F
  set d_𝔤 := Module.finrank ℝ F.lieAlg
  set A_F : ℝ := max 1 (Real.log (max 1 C_rate) + 8 * (d_𝔤 : ℝ))
  have hAF_ge1 : 1 ≤ A_F := le_max_left 1 _
  have hAF_pos : 0 < A_F := lt_of_lt_of_le zero_lt_one hAF_ge1
  refine ⟨A_F, hAF_ge1, fun {N} _ n hN {β} hβ p ↦ ?_⟩
  intro D_p
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hD_cont : Continuous D_p :=
    continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p))
  have hD_nn : ∀ U, 0 ≤ D_p U := fun U ↦ by
    dsimp only [D_p]
    have hle : F.wilsonPlaq (plaquetteHolonomy4D U p) ≤ (d : ℝ) :=
      (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep _)
    linarith
  set δ_c : ℝ := A_F * (1 + Real.log β) / β
  have hδc_nn : 0 ≤ δ_c := by dsimp [δ_c]; positivity
  set Q_p : (Link4D N → G) → ℝ := fun U ↦ max 0 (D_p U - δ_c)
  have hQ_cont : Continuous Q_p := continuous_const.max (hD_cont.sub continuous_const)
  have hQ_nn : ∀ U, 0 ≤ Q_p U := fun _ ↦ le_max_left 0 _
  have hsingle_exp : ymExpect4D G F.wilsonPlaq β N (fun U ↦ Real.exp (β * D_p U)) ≤
      C_rate * β ^ (8 * d_𝔤) := by
    have h1 := hexp_schf n hN hβ hβ_pos.le le_rfl (plaqTransverseClass p) {p}
      (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
    simpa only [Finset.prod_singleton, Finset.card_singleton, pow_one] using h1
  have hshift_ge : Real.log (max 1 C_rate) + 8 * (d_𝔤 : ℝ) * Real.log β ≤ β * δ_c := by
    have hmul : β * δ_c = A_F * (1 + Real.log β) := by
      dsimp [δ_c]; exact mul_div_cancel₀ _ hβ_pos.ne'
    rw [hmul]
    have hlogC_nn : 0 ≤ Real.log (max 1 C_rate) := Real.log_nonneg (le_max_left 1 C_rate)
    have hdim_nn : (0 : ℝ) ≤ 8 * (d_𝔤 : ℝ) := by positivity
    have h1 : Real.log (max 1 C_rate) ≤ A_F :=
      (le_add_of_nonneg_right hdim_nn).trans (le_max_right 1 _)
    have h2 : 8 * (d_𝔤 : ℝ) ≤ A_F :=
      (le_add_of_nonneg_left hlogC_nn).trans (le_max_right 1 _)
    nlinarith
  have hexp_cancel : Real.exp (-(β * δ_c)) * (C_rate * β ^ (8 * d_𝔤)) ≤ 1 := by
    have hC_le : C_rate ≤ Real.exp (Real.log (max 1 C_rate)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_rate))]
      exact le_max_right 1 C_rate
    have hβ_pow : β ^ (8 * d_𝔤) = Real.exp (8 * (d_𝔤 : ℝ) * Real.log β) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβ_pos]
      congr 1; push_cast; ring
    have hprod_le : C_rate * β ^ (8 * d_𝔤) ≤ Real.exp (β * δ_c) := by
      calc C_rate * β ^ (8 * d_𝔤)
          ≤ Real.exp (Real.log (max 1 C_rate)) * Real.exp (8 * (d_𝔤 : ℝ) * Real.log β) := by
            rw [hβ_pow]; exact mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
        _ = Real.exp (Real.log (max 1 C_rate) + 8 * (d_𝔤 : ℝ) * Real.log β) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (β * δ_c) := Real.exp_le_exp.mpr hshift_ge
    calc Real.exp (-(β * δ_c)) * (C_rate * β ^ (8 * d_𝔤))
        ≤ Real.exp (-(β * δ_c)) * Real.exp (β * δ_c) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpt_exp : ∀ U : Link4D N → G,
      Real.exp (β * Q_p U) ≤ 1 + Real.exp (-(β * δ_c)) * Real.exp (β * D_p U) := fun U ↦ by
    dsimp only [Q_p]
    by_cases hle : D_p U - δ_c ≤ 0
    · rw [max_eq_left hle, mul_zero, Real.exp_zero]
      linarith [mul_pos (Real.exp_pos (-(β * δ_c))) (Real.exp_pos (β * D_p U))]
    · have hgt : 0 < D_p U - δ_c := lt_of_not_ge hle
      rw [max_eq_right hgt.le, ← Real.exp_add]
      have heq : -(β * δ_c) + β * D_p U = β * (D_p U - δ_c) := by ring
      rw [heq]; linarith
  have hmgf_Q : ymExpect4D G F.wilsonPlaq β N (fun U ↦ Real.exp (β * Q_p U)) ≤ 2 := by
    have hmono := ymExpect4D_mono_aswl G hs_cont β N
      (fun U ↦ Real.exp (β * Q_p U))
      (fun U ↦ 1 + Real.exp (-(β * δ_c)) * Real.exp (β * D_p U))
      (Real.continuous_exp.comp (continuous_const.mul hQ_cont))
      (continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul hD_cont)))) hpt_exp
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs_cont β N
        (F := fun _ ↦ (1 : ℝ))
        (F' := fun U ↦ Real.exp (-(β * δ_c)) * Real.exp (β * D_p U))
        continuous_const
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hD_cont))),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont β N 1,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hmono
    have hm := mul_le_mul_of_nonneg_left hsingle_exp (Real.exp_pos (-(β * δ_c))).le
    linarith [hmono, hm.trans hexp_cancel]
  have hD_le_sum : ∀ U, D_p U ≤ δ_c + Q_p U := fun U ↦ by
    dsimp only [Q_p]; linarith [le_max_right (0 : ℝ) (D_p U - δ_c)]
  have hmgf_unshifted : ymExpect4D G F.wilsonPlaq β N
      (fun U ↦ Real.exp ((β / (4 * A_F * (1 + Real.log β))) * D_p U)) ≤
      2 * Real.exp (1 / 4) := by
    have hden_ge4 : 4 ≤ 4 * A_F * (1 + Real.log β) := by nlinarith
    have hθβ_le_β : β / (4 * A_F * (1 + Real.log β)) ≤ β :=
      div_le_self hβ_pos.le (by linarith)
    have hpt_d : ∀ U, Real.exp ((β / (4 * A_F * (1 + Real.log β))) * D_p U) ≤
        Real.exp (1 / 4) * Real.exp (β * Q_p U) := fun U ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (β / (4 * A_F * (1 + Real.log β))) * D_p U ≤
          (β / (4 * A_F * (1 + Real.log β))) * (δ_c + Q_p U) :=
        mul_le_mul_of_nonneg_left (hD_le_sum U) (by positivity)
      have h2 : (β / (4 * A_F * (1 + Real.log β))) * δ_c = 1 / 4 := by
        dsimp only [δ_c]
        have hAF1 : A_F * (1 + Real.log β) ≠ 0 := by positivity
        field_simp [hβ_pos.ne', hAF1]
      have h3 : (β / (4 * A_F * (1 + Real.log β))) * Q_p U ≤ β * Q_p U :=
        mul_le_mul_of_nonneg_right hθβ_le_β (hQ_nn U)
      linarith
    have hmono := ymExpect4D_mono_aswl G hs_cont β N
      (fun U ↦ Real.exp ((β / (4 * A_F * (1 + Real.log β))) * D_p U))
      (fun U ↦ Real.exp (1 / 4) * Real.exp (β * Q_p U))
      (Real.continuous_exp.comp (continuous_const.mul hD_cont))
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hQ_cont))) hpt_d
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hmono
    have hm := mul_le_mul_of_nonneg_left hmgf_Q (Real.exp_pos (1 / 4)).le
    exact hmono.trans (hm.trans_eq (by ring))
  have hQ_mom : ∀ q : ℕ,
      ymExpect4D G F.wilsonPlaq β N (fun U ↦ (Q_p U) ^ q) ≤
        2 * β⁻¹ ^ q * (q.factorial : ℝ) := fun q ↦ by
    have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hpt : ∀ U, (Q_p U) ^ q ≤ ((q.factorial : ℝ) * β⁻¹ ^ q) * Real.exp (β * Q_p U) :=
      fun U ↦ by
        have hex := Real.pow_div_factorial_le_exp (β * Q_p U) (mul_nonneg hβ_pos.le (hQ_nn U)) q
        rw [div_le_iff₀ hfac_pos, mul_pow] at hex
        have hβq_pos : 0 < β ^ q := pow_pos hβ_pos q
        have hm := mul_le_mul_of_nonneg_left hex (inv_nonneg.mpr hβq_pos.le)
        have hcan : (β ^ q)⁻¹ * (β ^ q * (Q_p U) ^ q) = (Q_p U) ^ q := by
          rw [← mul_assoc, inv_mul_cancel₀ hβq_pos.ne', one_mul]
        rw [hcan, ← inv_pow] at hm
        linarith [show β⁻¹ ^ q * (Real.exp (β * Q_p U) * (q.factorial : ℝ)) =
          ((q.factorial : ℝ) * β⁻¹ ^ q) * Real.exp (β * Q_p U) by ring]
    have hmono := ymExpect4D_mono_aswl G hs_cont β N
      (fun U ↦ (Q_p U) ^ q)
      (fun U ↦ ((q.factorial : ℝ) * β⁻¹ ^ q) * Real.exp (β * Q_p U))
      (hQ_cont.pow q)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hQ_cont))) hpt
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hmono
    have hm := mul_le_mul_of_nonneg_left hmgf_Q
      (mul_nonneg hfac_pos.le (pow_nonneg (inv_nonneg.mpr hβ_pos.le) q))
    exact hmono.trans (hm.trans_eq (by ring))
  refine ⟨hmgf_Q, hmgf_unshifted, fun q ↦ ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | _
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont β N 1]
    norm_num
  · have hpt_q : ∀ U : Link4D N → G,
        (D_p U) ^ q ≤ (2 : ℝ) ^ q * δ_c ^ q + (2 : ℝ) ^ q * (Q_p U) ^ q := fun U ↦ by
      have h1 : (D_p U) ^ q ≤ (δ_c + Q_p U) ^ q := pow_le_pow_left₀ (hD_nn U) (hD_le_sum U) q
      have hmax_le : δ_c + Q_p U ≤ 2 * max δ_c (Q_p U) := by
        linarith [le_max_left δ_c (Q_p U), le_max_right δ_c (Q_p U)]
      have h2 : (δ_c + Q_p U) ^ q ≤ (2 * max δ_c (Q_p U)) ^ q :=
        pow_le_pow_left₀ (add_nonneg hδc_nn (hQ_nn U)) hmax_le q
      have hmax_pow : (max δ_c (Q_p U)) ^ q ≤ δ_c ^ q + (Q_p U) ^ q := by
        rcases le_total δ_c (Q_p U) with hle | hle
        · rw [max_eq_right hle]; linarith [pow_nonneg hδc_nn q]
        · rw [max_eq_left hle]; linarith [pow_nonneg (hQ_nn U) q]
      rw [mul_pow] at h2
      have h3 := mul_le_mul_of_nonneg_left hmax_pow (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) q)
      linarith
    have hmono := ymExpect4D_mono_aswl G hs_cont β N
      (fun U ↦ (D_p U) ^ q)
      (fun U ↦ (2 : ℝ) ^ q * δ_c ^ q + (2 : ℝ) ^ q * (Q_p U) ^ q)
      (hD_cont.pow q)
      (continuous_const.add (continuous_const.mul (hQ_cont.pow q))) hpt_q
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs_cont β N
        (F := fun _ ↦ (2 : ℝ) ^ q * δ_c ^ q)
        (F' := fun U ↦ (2 : ℝ) ^ q * (Q_p U) ^ q)
        continuous_const (continuous_const.mul (hQ_cont.pow q)),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont β N ((2 : ℝ) ^ q * δ_c ^ q),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hmono
    have hqm := mul_le_mul_of_nonneg_left (hQ_mom q) (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) q)
    have hfac1 : (1 : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    have hδ1 : (2 : ℝ) ^ q * δ_c ^ q ≤
        (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ) := by
      have heq : (2 : ℝ) ^ q * δ_c ^ q = (2 * A_F * (1 + Real.log β) / β) ^ q := by
        dsimp only [δ_c]; rw [← mul_pow]; congr 1; ring
      rw [heq]
      exact le_mul_of_one_le_right (pow_nonneg (by positivity) q) hfac1
    have hQ_part : (2 : ℝ) ^ q * (2 * β⁻¹ ^ q * (q.factorial : ℝ)) ≤
        2 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ) := by
      have hbase_ge : (2 * β⁻¹) ≤ 2 * A_F * (1 + Real.log β) / β := by
        have h1 : (1 : ℝ) ≤ A_F * (1 + Real.log β) := by nlinarith
        rw [div_eq_mul_inv]
        have hm := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hβ_pos.le)
        linarith
      have hpow_ge := pow_le_pow_left₀ (by positivity) hbase_ge q
      rw [mul_pow] at hpow_ge
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_ge zero_le_two) (by positivity : (0 : ℝ) ≤ q.factorial)
      linarith
    linarith

/-- **`ASWL1b` (`all20_faithfulCarrier_subtractedPlaqCombo_subWeibull_mgf_evenBox`).**
    Unconditional lift of Root 937's `subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf`
    from `SU(N)` to **every** `F : FaithfulGaugeCarrier G d` across all 20 compact simple Lie
    group families on every even 4-torus `cube4 (2 * n_side)` (`1 ≤ n_side`, `1 ≤ β`):
    discharges all-order subtracted-word (`k = w.length ≥ 1`) moments and all six conjuncts of
    Root 846 Clause `#13`'s separated `n`-site sub-Weibull (`L_weib = k`, `p_uv = 4 * k`) annulus
    MGF bound (`G_joint = Set.univ`, `M_mgf = 2 + 8 * Real.exp (1 / 4)`, `C_lf_joint = 0`)
    throughout the log-damped coupling window with zero open hypotheses. -/
theorem all20_faithfulCarrier_subtractedPlaqCombo_subWeibull_mgf_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ A_F : ℝ, 1 ≤ A_F ∧
      ∀ {n_side : ℕ} (_ : 1 ≤ n_side) {β : ℝ} (_ : 1 ≤ β)
        {w : DisplacedPlaqMonomial4D} (_ : 1 ≤ w.length)
        (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
        (ha_pos : ∀ m : ℕ, 0 < a_lat m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
        (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
        (M_lat : ℕ → ℕ) [∀ m, NeZero (M_lat m)]
        (m : ℕ) (_ : β_G m = β) (_ : M_lat m = 2 * n_side),
        have : NeZero (2 * n_side) := ⟨by omega⟩
        let T := meanSubtractedTunedTower4D F.wilsonPlaq M_lat a_lat β_G z_diag z_off z_tr
          ha_pos hβ_pos hzd_pos hzo_pos
        let k := w.length
        let θ_β := (4 * A_F * (1 + Real.log β))⁻¹
        let C_exp := 2 * Real.exp (1 / 4)
        let μ₀ := plaqItemMean4D F.wilsonPlaq β (2 * n_side)
        (∀ (z : Site4D (cube4 (2 * n_side))) {q : ℕ}, 1 ≤ q →
          ymExpect4D G F.wilsonPlaq β (cube4 (2 * n_side))
            (fun U ↦ |∑ g : SignedPerm4,
              (w.map fun it ↦
                F.wilsonPlaq (orientedPlaqHolonomy4D U
                  (z + idxSite (cube4 (2 * n_side)) (actCellPlaqItem g it).1)
                  (actCellPlaqItem g it).2.1 (actCellPlaqItem g it).2.2) - μ₀ it).prod| ^ q) ≤
            (2 * C_exp) * ((384 * (k : ℝ) ^ k) / (θ_β * β) ^ k) ^ q * (q.factorial : ℝ) ^ k ∧
          ∀ {R : ℕ}, 1 ≤ R →
            ymExpect4D G F.wilsonPlaq β (cube4 (2 * n_side))
              (fun U ↦ |annulusCondCentred G F.wilsonPlaq β (2 * n_side) R
                (displacedPlaqCombo F.wilsonPlaq w (T.polyMix w m)) z U| ^ q) ≤
              (2 * C_exp) * ((768 * (k : ℝ) ^ k) / (θ_β * β) ^ k) ^ q * (q.factorial : ℝ) ^ k) ∧
        (∀ {R n : ℕ}, 1 ≤ R → 1 ≤ n → ∀ {c_w : ℝ}, 0 < c_w →
          ((2 * n : ℕ) : ℝ) ^ k * (768 * (k : ℝ) ^ k) * (R : ℝ) ^ (4 * k) ≤
            c_w * (θ_β * β) ^ k →
          ∀ σ : Fin n → Site4D (cube4 (2 * n_side)),
            ∃ (G_joint : Set (Link4D (cube4 (2 * n_side)) → G))
              (Y : Fin n → (Link4D (cube4 (2 * n_side)) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F.wilsonPlaq β (2 * n_side) R
                    (displacedPlaqCombo F.wilsonPlaq w (T.polyMix w m)) (σ i) U| ≤
                  c_w * ((R : ℝ)⁻¹) ^ (4 * k) * (Y i U) ^ k) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 (2 * n_side))) ∧
              ymExpect4D G F.wilsonPlaq β (cube4 (2 * n_side))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  (2 + 4 * C_exp) ^ n ∧
              ymExpect4D G F.wilsonPlaq β (cube4 (2 * n_side))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 0) := by
  obtain ⟨A_F, hAF1, hsh⟩ := faithfulCarrier_shifted_plaqDeficit_mgf_and_moments_evenBox F
  refine ⟨A_F, hAF1,
    fun {n_side} hn_pos {β} hβ1 {w} hw1 a_lat β_G z_diag z_off z_tr
      ha_pos hβ_pos hzd_pos hzo_pos M_lat _ m hβm hMm ↦ ?_⟩
  have iM : NeZero (2 * n_side) := ⟨by omega⟩
  have iCube : ∀ μ : Fin 4, NeZero (cube4 (2 * n_side) μ) := fun _ ↦ iM
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u := charPlaq_conj G F.rep
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := charPlaq_inv G F.rep
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  have habs : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    rw [hs1]; exact abs_charPlaq_le_dim G F.rep u
  have hβ_pos0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hlog_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hθ_pos : 0 < (4 * A_F * (1 + Real.log β))⁻¹ := inv_pos.mpr (by nlinarith)
  have hC1 : 1 ≤ 2 * Real.exp (1 / 4) := by
    have := Real.add_one_le_exp (1 / 4 : ℝ); linarith
  have hexp_p : ∀ p : Plaquette4D (cube4 (2 * n_side)),
      ymExpect4D G F.wilsonPlaq β (cube4 (2 * n_side))
        (fun U ↦ Real.exp ((4 * A_F * (1 + Real.log β))⁻¹ * β *
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      2 * Real.exp (1 / 4) := by
    intro p
    have hp := (hsh (N := cube4 (2 * n_side)) (fun _ ↦ n_side) (fun _ ↦ rfl) hβ1 p).2.1
    have hfn : (fun U ↦ Real.exp ((4 * A_F * (1 + Real.log β))⁻¹ * β *
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))) =
        fun U ↦ Real.exp ((β / (4 * A_F * (1 + Real.log β))) *
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) := by
      funext U; rw [hs1, div_eq_inv_mul]
    rw [hfn]; exact hp
  exact subtractedPlaqCombo_moments_and_annulus_subWeibull_mgf
    hs_cont hs_conj hs_inv habs hθ_pos hβ_pos0 hC1 hexp_p hw1
    a_lat β_G z_diag z_off z_tr ha_pos hβ_pos hzd_pos hzo_pos M_lat m hβm hMm

/-- **`ASWL1c` (`all20_faithfulCarrier_dual_and_stress_moment_dichotomy_evenBox`).**
    Unconditional all-carrier lift of Root 937's `sun_stress_moment_dichotomy_unscaled_vs_tuned`:
    for **every** `F : FaithfulGaugeCarrier G d` on every even 4-torus `N μ = 2 * n μ` (`1 ≤ β`,
    `1 ≤ q`), unscaled bare `plaqDualPseudoscalarField` and `plaqStressTensorField` `L^q` moments
    decay as `O(((1 + Real.log β) / β)^q * q!)`, while `(z_s * β / (1 + Real.log β))`-scaled
    moments stay uniformly bounded by `3 * (6 * |z_s| * A_F / d)^q * q!`. -/
theorem all20_faithfulCarrier_dual_and_stress_moment_dichotomy_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ A_F : ℝ, 1 ≤ A_F ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (x : Site4D N) {q : ℕ}, 1 ≤ q →
        ymExpect4D G F.wilsonPlaq β N
            (fun U ↦ |plaqDualPseudoscalarField F.wilsonPlaq x U| ^ q) ≤
          3 * (4 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ) ∧
        (∀ μ ν : Fin 4,
          ymExpect4D G F.wilsonPlaq β N
              (fun U ↦ |plaqStressTensorField F.wilsonPlaq μ ν x U| ^ q) ≤
            3 * (6 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ)) ∧
        (∀ (z_s : ℝ) (μ ν : Fin 4),
          ymExpect4D G F.wilsonPlaq β N
              (fun U ↦ |(z_s * β / (1 + Real.log β)) *
                plaqStressTensorField F.wilsonPlaq μ ν x U| ^ q) ≤
            3 * (6 * |z_s| * A_F / (d : ℝ)) ^ q * (q.factorial : ℝ)) := by
  obtain ⟨A_F, hAF1, hsingle⟩ := faithfulCarrier_shifted_plaqDeficit_mgf_and_moments_evenBox F
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) F.two_le_dim
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  refine ⟨A_F, hAF1, fun {N} _ n hN {β} hβ x {q} _ ↦ ?_⟩
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hlog_pos : 0 < 1 + Real.log β := by linarith [Real.log_nonneg hβ]
  set F_def : (Link4D N → G) → ℝ := fun U ↦ 1 - plaqCubeCellField F.wilsonPlaq x U
  have hF_cont : Continuous F_def := continuous_const.sub (continuous_plaqCubeCellField hs_cont x)
  have hF_eq : ∀ U : Link4D N → G,
      F_def U = (∑ f : CubeFace4D, ((d : ℝ) -
        F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) /
        (24 * (d : ℝ)) := fun U ↦ by
    dsimp only [F_def]; unfold plaqCubeCellField; rw [hs1]
    have h24d : (24 * (d : ℝ)) ≠ 0 := by positivity
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
    field_simp [h24d]; ring
  have hcube_mom : ymExpect4D G F.wilsonPlaq β N (fun U ↦ (F_def U) ^ q) ≤
      3 * (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ) := by
    have hpt : ∀ U : Link4D N → G,
        (F_def U) ^ q ≤ ((24 : ℝ) * (d : ℝ) ^ q)⁻¹ *
          ∑ f : CubeFace4D, ((d : ℝ) -
            F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ q := fun U ↦ by
      rw [hF_eq U]
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_pow q
      have hw_nn : ∀ _f ∈ (Finset.univ : Finset CubeFace4D), (0 : ℝ) ≤ (24 : ℝ)⁻¹ :=
        fun _ _ ↦ by norm_num
      have hw_sum : ∑ _f ∈ (Finset.univ : Finset CubeFace4D), (24 : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
      have hj := hconv.map_sum_le
        (p := fun f : CubeFace4D ↦
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))
        hw_nn hw_sum fun f _ ↦ Set.mem_Ici.mpr (sub_nonneg.mpr
          ((le_abs_self _).trans (abs_charPlaq_le_dim G F.rep
            (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))))
      simp only [smul_eq_mul] at hj
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
      have hdiv_d := mul_le_mul_of_nonneg_right hj (inv_nonneg.mpr (pow_nonneg hd_pos.le q))
      have hlhs : ((24 : ℝ)⁻¹ * ∑ f : CubeFace4D,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) ^ q *
          ((d : ℝ) ^ q)⁻¹ =
          ((∑ f : CubeFace4D,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) /
            (24 * (d : ℝ))) ^ q := by
        set S_f := ∑ f : CubeFace4D,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        calc ((24 : ℝ)⁻¹ * S_f) ^ q * ((d : ℝ) ^ q)⁻¹
            = ((24 : ℝ)⁻¹ * S_f) ^ q * ((d : ℝ)⁻¹) ^ q := by rw [inv_pow]
          _ = (((24 : ℝ)⁻¹ * S_f) * (d : ℝ)⁻¹) ^ q := (mul_pow _ _ q).symm
          _ = (S_f / (24 * (d : ℝ))) ^ q := by congr 1; field_simp
      have hrhs : ((24 : ℝ)⁻¹ * ∑ f : CubeFace4D,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ q) *
          ((d : ℝ) ^ q)⁻¹ =
          ((24 : ℝ) * (d : ℝ) ^ q)⁻¹ * ∑ f : CubeFace4D,
            ((d : ℝ) -
              F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ q := by
        rw [mul_inv]; ring
      rwa [hlhs, hrhs] at hdiv_d
    have hD_c : ∀ f : CubeFace4D, Continuous (fun U : Link4D N → G ↦
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ q) :=
      fun f ↦ (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G _))).pow q
    have hmono := ymExpect4D_mono_aswl
      G hs_cont β N (fun U ↦ (F_def U) ^ q)
      (fun U ↦ ((24 : ℝ) * (d : ℝ) ^ q)⁻¹ *
        ∑ f : CubeFace4D, ((d : ℝ) -
          F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ q)
      (hF_cont.pow q)
      (continuous_const.mul (continuous_finsetSum _ fun f _ ↦ hD_c f)) hpt
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs_cont β (N := N) Finset.univ
        (fun (f : CubeFace4D) (U : Link4D N → G) ↦
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ q)
        (fun f _ ↦ hD_c f)] at hmono
    have hsum_le : (∑ f : CubeFace4D, ymExpect4D G F.wilsonPlaq β N
        (fun U ↦ ((d : ℝ) -
          F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ q)) ≤
        24 * (3 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ)) := by
      calc _ ≤ ∑ _f : CubeFace4D,
            (3 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ)) :=
            Finset.sum_le_sum fun f _ ↦ (hsingle n hN hβ (cubeShiftSite x f.1.1, f.1.2)).2.2 q
        _ = 24 * (3 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (inv_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (pow_nonneg hd_pos.le q)))
    have hrew : ((24 : ℝ) * (d : ℝ) ^ q)⁻¹ *
        (24 * (3 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ))) =
        3 * (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ) := by
      have hpow_eq : ((d : ℝ) ^ q)⁻¹ * (2 * A_F * (1 + Real.log β) / β) ^ q =
          (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q := by
        rw [← inv_pow, ← mul_pow]
        congr 1
        field_simp [hd_pos.ne', hβ_pos.ne']
      calc ((24 : ℝ) * (d : ℝ) ^ q)⁻¹ *
            (24 * (3 * (2 * A_F * (1 + Real.log β) / β) ^ q * (q.factorial : ℝ)))
          = 3 * (((d : ℝ) ^ q)⁻¹ * (2 * A_F * (1 + Real.log β) / β) ^ q) *
              (q.factorial : ℝ) := by
            rw [mul_inv]
            ring
        _ = 3 * (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ) := by
            rw [hpow_eq]
    exact hmono.trans (hmul.trans_eq hrew)
  have hmaj_pt : ∀ U, |plaqDualPseudoscalarField F.wilsonPlaq x U| ≤ 2 * F_def U ∧
      ∀ μ ν : Fin 4, |plaqStressTensorField F.wilsonPlaq μ ν x U| ≤ 3 * F_def U :=
    fun U ↦ abs_plaqDual_and_plaqStress_le_plaqCubeDeficit hd1 F.rep x U
  have hdual : ymExpect4D G F.wilsonPlaq β N
      (fun U ↦ |plaqDualPseudoscalarField F.wilsonPlaq x U| ^ q) ≤
      3 * (4 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ) := by
    have hpt : ∀ U, |plaqDualPseudoscalarField F.wilsonPlaq x U| ^ q ≤
        (2 : ℝ) ^ q * (F_def U) ^ q := fun U ↦
      (pow_le_pow_left₀ (abs_nonneg _) (hmaj_pt U).1 q).trans_eq (mul_pow _ _ _)
    have hm := ymExpect4D_mono_aswl
      G hs_cont β N (fun U ↦ |plaqDualPseudoscalarField F.wilsonPlaq x U| ^ q)
      (fun U ↦ (2 : ℝ) ^ q * (F_def U) ^ q)
      ((continuous_plaqDualPseudoscalarField hs_cont x).abs.pow q)
      (continuous_const.mul (hF_cont.pow q)) hpt
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hm
    have h1 := mul_le_mul_of_nonneg_left hcube_mom (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) q)
    refine hm.trans (h1.trans_eq ?_)
    have h2 : (2 : ℝ) ^ q *
        (3 * (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ)) =
        3 * ((2 : ℝ) * (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β))) ^ q *
          (q.factorial : ℝ) := by
      rw [mul_pow]; ring
    rw [h2]; congr 2; congr 1; ring
  have hstress : ∀ μ ν : Fin 4, ymExpect4D G F.wilsonPlaq β N
      (fun U ↦ |plaqStressTensorField F.wilsonPlaq μ ν x U| ^ q) ≤
      3 * (6 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ) := by
    intro μ ν
    have hpt : ∀ U, |plaqStressTensorField F.wilsonPlaq μ ν x U| ^ q ≤
        (3 : ℝ) ^ q * (F_def U) ^ q := fun U ↦
      (pow_le_pow_left₀ (abs_nonneg _) ((hmaj_pt U).2 μ ν) q).trans_eq (mul_pow _ _ _)
    have hm := ymExpect4D_mono_aswl
      G hs_cont β N (fun U ↦ |plaqStressTensorField F.wilsonPlaq μ ν x U| ^ q)
      (fun U ↦ (3 : ℝ) ^ q * (F_def U) ^ q)
      ((continuous_plaqStressTensorField hs_cont μ ν x).abs.pow q)
      (continuous_const.mul (hF_cont.pow q)) hpt
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hm
    have h1 := mul_le_mul_of_nonneg_left hcube_mom (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q)
    refine hm.trans (h1.trans_eq ?_)
    have h2 : (3 : ℝ) ^ q *
        (3 * (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ)) =
        3 * ((3 : ℝ) * (2 * A_F * (1 + Real.log β) / ((d : ℝ) * β))) ^ q *
          (q.factorial : ℝ) := by
      rw [mul_pow]; ring
    rw [h2]; congr 2; congr 1; ring
  refine ⟨hdual, hstress, fun z_s μ ν ↦ ?_⟩
  have hfn : (fun U ↦ |(z_s * β / (1 + Real.log β)) *
        plaqStressTensorField F.wilsonPlaq μ ν x U| ^ q) =
      fun U ↦ (|z_s| * β / (1 + Real.log β)) ^ q *
        |plaqStressTensorField F.wilsonPlaq μ ν x U| ^ q := by
    funext U
    rw [abs_mul, mul_pow, abs_div, abs_mul, abs_of_pos hβ_pos, abs_of_pos hlog_pos]
  rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  have hm := mul_le_mul_of_nonneg_left (hstress μ ν)
    (pow_nonneg (by positivity : 0 ≤ |z_s| * β / (1 + Real.log β)) q)
  refine hm.trans_eq ?_
  have h3 : (|z_s| * β / (1 + Real.log β)) ^ q *
      (3 * (6 * A_F * (1 + Real.log β) / ((d : ℝ) * β)) ^ q * (q.factorial : ℝ)) =
      3 * ((|z_s| * β / (1 + Real.log β)) *
        (6 * A_F * (1 + Real.log β) / ((d : ℝ) * β))) ^ q * (q.factorial : ℝ) := by
    rw [mul_pow]; ring
  rw [h3]
  congr 2; congr 1
  field_simp [hd_pos.ne', hβ_pos.ne', hlog_pos.ne']


/-! ## Section 2. Quintic Last-Cold Coupling Ceiling & Automatic Mean-Subtracted Tower Laws -/

/-- **`ASWL2a` (`one_add_log_div_antitone_on_Ici_one`).**
    Elementary calculus-free antitonicity `(1 + Real.log y) / y ≤ (1 + Real.log M) / M` for all
    `1 ≤ M ≤ y`. -/
theorem one_add_log_div_antitone_on_Ici_one {M y : ℝ} (hM : 1 ≤ M) (hMy : M ≤ y) :
    (1 + Real.log y) / y ≤ (1 + Real.log M) / M := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hMy
  set r : ℝ := y / M
  have hr_ge1 : 1 ≤ r := (one_le_div hM_pos).mpr hMy
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hy_eq : y = M * r := by dsimp only [r]; exact (mul_div_cancel₀ y hM_pos.ne').symm
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlogr_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hnum : 1 + Real.log y ≤ (1 + Real.log M) * r := by
    rw [hy_eq, Real.log_mul hM_pos.ne' hr_pos.ne']
    nlinarith
  rw [div_le_div_iff₀ hy_pos hM_pos]
  calc (1 + Real.log y) * M ≤ ((1 + Real.log M) * r) * M :=
        mul_le_mul_of_nonneg_right hnum hM_pos.le
    _ = (1 + Real.log M) * y := by rw [hy_eq]; ring

/-- **`ASWL2b` (`abs_connSiteCumulant4_le_four_fourth_moment`).**
    For every continuous shift-covariant site observable `φ` on `cube4 M`, the connected four-site
    cumulant at any quadruple `σ : Fin 4 → Site4D (cube4 M)` is bounded in absolute value by four
    times the single-site centered fourth moment at the origin. -/
theorem abs_connSiteCumulant4_le_four_fourth_moment
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hφ_cont : ∀ x, Continuous (φ x))
    (hφ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      φ (x + v) (shiftConfig v U) = φ x U)
    (σ : Fin 4 → Site4D (cube4 M)) :
    |connSiteCumulant4 G s β (cube4 M) φ σ| ≤
      4 * ymExpect4D G s β (cube4 M) (fun U ↦ (centred s β (cube4 M) φ 0 U) ^ 4) := by
  let c : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ := centred s β (cube4 M) φ
  have hc_cont : ∀ x, Continuous (c x) := fun x ↦ (hφ_cont x).sub continuous_const
  have hc_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      c (x + v) (shiftConfig v U) = c x U := fun x v U ↦ by
    dsimp only [c]; unfold centred; rw [hφ_shift]
  set m4 : ℝ := ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 4)
  have hm4_site : ∀ x : Site4D (cube4 M),
      ymExpect4D G s β (cube4 M) (fun U ↦ (c x U) ^ 4) = m4 := by
    intro x
    have hsh := mean_site (G := G) (N := cube4 M) (s := s) β
      (φ := fun y U ↦ (c y U) ^ 4)
      (fun y v U ↦ by rw [hc_shift y v U]) x
    unfold fieldMean at hsh
    exact hsh
  have hm2_site : ∀ x : Site4D (cube4 M),
      ymExpect4D G s β (cube4 M) (fun U ↦ (c x U) ^ 2) =
        ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2) := by
    intro x
    have hsh := mean_site (G := G) (N := cube4 M) (s := s) β
      (φ := fun y U ↦ (c y U) ^ 2)
      (fun y v U ↦ by rw [hc_shift y v U]) x
    unfold fieldMean at hsh
    exact hsh
  have h4_le : |ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin 4, c (σ i) U)| ≤ m4 := by
    let Q4 : (Link4D (cube4 M) → G) → ℝ := fun U ↦
      (1 / 4 : ℝ) * ∑ i : Fin 4, (c (σ i) U) ^ 4
    have hpt : ∀ U, -Q4 U ≤ ∏ i : Fin 4, c (σ i) U ∧
        ∏ i : Fin 4, c (σ i) U ≤ Q4 U := fun U ↦ by
      dsimp only [Q4]
      rw [Fin.prod_univ_four, Fin.sum_univ_four]
      set a := c (σ 0) U; set b := c (σ 1) U; set d := c (σ 2) U; set e := c (σ 3) U
      have h1 : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
        rw [abs_mul, ← sq_abs a, ← sq_abs b]; nlinarith [sq_nonneg (|a| - |b|)]
      have h2 : 2 * |d * e| ≤ d ^ 2 + e ^ 2 := by
        rw [abs_mul, ← sq_abs d, ← sq_abs e]; nlinarith [sq_nonneg (|d| - |e|)]
      have hprod_abs : 4 * |(a * b) * (d * e)| ≤ (a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2) := by
        rw [abs_mul]
        have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      have hsq_sum : 2 * ((a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2)) ≤
          2 * (a ^ 4 + b ^ 4 + d ^ 4 + e ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (d ^ 2 - e ^ 2),
          sq_nonneg ((a ^ 2 + b ^ 2) - (d ^ 2 + e ^ 2))]
      have habs4 : |a * b * d * e| ≤ (1 / 4 : ℝ) * (a ^ 4 + b ^ 4 + d ^ 4 + e ^ 4) := by
        have hmul : (a * b) * (d * e) = a * b * d * e := by ring
        rw [← hmul]; linarith
      exact ⟨by linarith [(abs_le.mp habs4).1], (abs_le.mp habs4).2⟩
    have hQ4_c : Continuous Q4 :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ (hc_cont (σ i)).pow 4)
    have hP4_c : Continuous (fun U ↦ ∏ i : Fin 4, c (σ i) U) :=
      continuous_finsetProd Finset.univ fun i _ ↦ hc_cont (σ i)
    have hQ4_exp : ymExpect4D G s β (cube4 M) Q4 = m4 := by
      dsimp only [Q4]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
        Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := cube4 M) Finset.univ
          (fun (i : Fin 4) (U : Link4D (cube4 M) → G) ↦ (c (σ i) U) ^ 4)
          (fun i _ ↦ (hc_cont (σ i)).pow 4)]
      have hsum4 : (∑ i : Fin 4, ymExpect4D G s β (cube4 M) (fun U ↦ (c (σ i) U) ^ 4)) =
          4 * m4 := by
        rw [Finset.sum_congr rfl (fun i _ ↦ hm4_site (σ i)), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hsum4]; ring
    have hhi := (ymExpect4D_mono_aswl G hs β (cube4 M)
      (fun U ↦ ∏ i : Fin 4, c (σ i) U) Q4 hP4_c hQ4_c fun U ↦ (hpt U).2).trans_eq hQ4_exp
    have hlo_raw := ymExpect4D_mono_aswl G hs β (cube4 M)
      (fun U ↦ (-1 : ℝ) * Q4 U) (fun U ↦ ∏ i : Fin 4, c (σ i) U)
      (continuous_const.mul hQ4_c) hP4_c fun U ↦ by linarith [(hpt U).1]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, hQ4_exp] at hlo_raw
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hm2_sq_le_m4 : (ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2)) ^ 2 ≤ m4 := by
    set m2 : ℝ := ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2)
    have hpt : ∀ U, m2 ^ 2 + 2 * m2 * ((c 0 U) ^ 2 - m2) ≤ (c 0 U) ^ 4 := fun U ↦ by
      nlinarith [sq_nonneg ((c 0 U) ^ 2 - m2)]
    have hlin_c : Continuous (fun U ↦ 2 * m2 * ((c 0 U) ^ 2 - m2)) :=
      continuous_const.mul (((hc_cont 0).pow 2).sub continuous_const)
    have hm := ymExpect4D_mono_aswl G hs β (cube4 M)
      (fun U ↦ m2 ^ 2 + 2 * m2 * ((c 0 U) ^ 2 - m2))
      (fun U ↦ (c 0 U) ^ 4)
      (continuous_const.add hlin_c) ((hc_cont 0).pow 4) hpt
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M)
        (F := fun _ ↦ m2 ^ 2) (F' := fun U ↦ 2 * m2 * ((c 0 U) ^ 2 - m2))
        continuous_const hlin_c,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) (m2 ^ 2),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hm
    have hsub0 : ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2 - m2) = 0 := by
      have hrew : (fun U ↦ (c 0 U) ^ 2 - m2) = fun U ↦ (c 0 U) ^ 2 + (-m2) :=
        funext fun _ ↦ by ring
      rw [hrew, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M)
          (F := fun U ↦ (c 0 U) ^ 2) (F' := fun _ ↦ -m2)
          ((hc_cont 0).pow 2) continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) (-m2)]
      dsimp only [m2]; ring
    rw [hsub0, mul_zero, add_zero] at hm
    exact hm
  have hpair_le : ∀ x y : Site4D (cube4 M),
      |ymExpect4D G s β (cube4 M) (fun U ↦ c x U * c y U)| ≤
        ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2) := by
    intro x y
    let Q2 : (Link4D (cube4 M) → G) → ℝ := fun U ↦ (1 / 2 : ℝ) * ((c x U) ^ 2 + (c y U) ^ 2)
    have hQ2_c : Continuous Q2 :=
      continuous_const.mul (((hc_cont x).pow 2).add ((hc_cont y).pow 2))
    have hQ2_exp : ymExpect4D G s β (cube4 M) Q2 =
        ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2) := by
      dsimp only [Q2]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M)
          (F := fun U ↦ (c x U) ^ 2) (F' := fun U ↦ (c y U) ^ 2)
          ((hc_cont x).pow 2) ((hc_cont y).pow 2),
        hm2_site x, hm2_site y]
      ring
    have hhi := (ymExpect4D_mono_aswl G hs β (cube4 M)
      (fun U ↦ c x U * c y U) Q2 ((hc_cont x).mul (hc_cont y)) hQ2_c
      fun U ↦ by dsimp only [Q2]; nlinarith [sq_nonneg (c x U - c y U)]).trans_eq hQ2_exp
    have hlo := ymExpect4D_mono_aswl G hs β (cube4 M)
      (fun U ↦ (-1 : ℝ) * Q2 U) (fun U ↦ c x U * c y U)
      (continuous_const.mul hQ2_c) ((hc_cont x).mul (hc_cont y)) fun U ↦ by
        dsimp only [Q2]; nlinarith [sq_nonneg (c x U + c y U)]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, hQ2_exp] at hlo
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hprod_pair : ∀ r0 r1 r2 r3 : Fin 4,
      |ymExpect4D G s β (cube4 M) (fun U ↦ c (σ r0) U * c (σ r1) U) *
        ymExpect4D G s β (cube4 M) (fun U ↦ c (σ r2) U * c (σ r3) U)| ≤ m4 := by
    intro r0 r1 r2 r3
    rw [abs_mul]
    have hm2_nn : 0 ≤ ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2) :=
      (abs_nonneg _).trans (hpair_le (σ r0) (σ r1))
    calc |ymExpect4D G s β (cube4 M) (fun U ↦ c (σ r0) U * c (σ r1) U)| *
            |ymExpect4D G s β (cube4 M) (fun U ↦ c (σ r2) U * c (σ r3) U)|
        ≤ ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2) *
            ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2) :=
          mul_le_mul (hpair_le (σ r0) (σ r1)) (hpair_le (σ r2) (σ r3)) (abs_nonneg _) hm2_nn
      _ = (ymExpect4D G s β (cube4 M) (fun U ↦ (c 0 U) ^ 2)) ^ 2 := (sq _).symm
      _ ≤ m4 := hm2_sq_le_m4
  unfold connSiteCumulant4
  change |ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin 4, c (σ i) U) -
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 1) U) *
        ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 2) U * c (σ 3) U) -
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 2) U) *
        ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 1) U * c (σ 3) U) -
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 3) U) *
        ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 1) U * c (σ 2) U)| ≤ 4 * m4
  have t1 := abs_sub
    (ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin 4, c (σ i) U) -
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 1) U) *
        ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 2) U * c (σ 3) U) -
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 2) U) *
        ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 1) U * c (σ 3) U))
    (ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 3) U) *
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 1) U * c (σ 2) U))
  have t2 := abs_sub
    (ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin 4, c (σ i) U) -
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 1) U) *
        ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 2) U * c (σ 3) U))
    (ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 2) U) *
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 1) U * c (σ 3) U))
  have t3 := abs_sub
    (ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin 4, c (σ i) U))
    (ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 0) U * c (σ 1) U) *
      ymExpect4D G s β (cube4 M) (fun U ↦ c (σ 2) U * c (σ 3) U))
  linarith [h4_le, hprod_pair 0 1 2 3, hprod_pair 0 2 1 3, hprod_pair 0 3 1 2]

/-- **`ASWL2c` (`schedule_quintic_invSpacing_ceiling_of_condPlanarSquare`).**
    Along any divergent coupling schedule `Tendsto β_sc atTop atTop` (`0 < ℓ_conf`,
    `Tendsto K atTop atTop`), `SpanningCutSetCondPlanarSquareBoxHyp` (Scoreboard `S4`) forces an
    all-rung quintic inverse-spacing upper bound
    `|β_sc m| ≤ C_β * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5` (`0 < C_β`). -/
theorem schedule_quintic_invSpacing_ceiling_of_condPlanarSquare
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hUrs : SpanningCutSetCondPlanarSquareBoxHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₀ K β_sc) :
    ∃ C_β : ℝ, 0 < C_β ∧ ∀ m : ℕ,
      |β_sc m| ≤ C_β * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 := by
  let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have ha_pos : ∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₀ m := ha_props.1
  have ha_zero : Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝 0) := ha_props.2.2.2
  have hX_top : Tendsto (fun m : ℕ ↦ (twoLoopSpacing ℓ_conf M₀ m)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero
        (Eventually.of_forall ha_pos))
  obtain ⟨T₀, δ4, hδ4_pos, hUrs_ev⟩ :=
    hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₀ K hβ_top hUrs
  obtain ⟨A_G, hAG1, hubwm3⟩ := bareWilson_plaqCubeCell_and_centered_subexp_moments_le L
  set F_T₀ : SpacetimeN 4 → ℂ := fun x ↦ (T₀.subProd (Function.Embedding.refl (Fin 4))).1 x
  have hFT₀_int : Integrable F_T₀ := (T₀.subProd (Function.Embedding.refl (Fin 4))).1.integrable
  set I_T₀ : ℝ := max 1 (∫ x : SpacetimeN 4, ‖F_T₀ x‖)
  have hIT₀_pos : 0 < I_T₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  set K_4 : ℝ := I_T₀ * 576 * ((F_sc.c_R)⁻¹ * (2 * A_G / (L.repDim : ℝ))) ^ 4
  have hK4_pos : 0 < K_4 := by dsimp only [K_4]; positivity
  set L_0 : ℝ := max 15 (15 * (K_4 / δ4 + 1))
  have hL0_ge15 : 15 ≤ L_0 := le_max_left 15 _
  have hL0_pos : 0 < L_0 := lt_of_lt_of_le (by norm_num) hL0_ge15
  set C_star : ℝ := Real.exp L_0
  have hCstar_ge1 : 1 ≤ C_star := by
    dsimp only [C_star]; linarith [Real.add_one_le_exp L_0]
  have hCstar_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one hCstar_ge1
  have hratio_small : ((6 + Real.log C_star) / C_star) ^ 4 * K_4 < δ4 := by
    have hlogC : Real.log C_star = L_0 := Real.log_exp L_0
    rw [hlogC]
    have hex2 := Real.pow_div_factorial_le_exp L_0 hL0_pos.le 2
    rw [Nat.factorial_two, Nat.cast_ofNat] at hex2
    have h6L : (6 + L_0) / C_star ≤ 14 / L_0 := by
      rw [div_le_div_iff₀ (Real.exp_pos L_0) hL0_pos]
      nlinarith
    have h14_nn : 0 ≤ (6 + L_0) / C_star := by positivity
    have h14_le1 : 14 / L_0 ≤ 1 := (div_le_one hL0_pos).mpr (by linarith)
    have hpow4_le : ((6 + L_0) / C_star) ^ 4 ≤ 14 / L_0 := by
      have hp1 : ((6 + L_0) / C_star) ^ 4 ≤ (14 / L_0) ^ 4 := pow_le_pow_left₀ h14_nn h6L 4
      have hp3 : (14 / L_0) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h14_le1
      have hp2 : (14 / L_0) ^ 4 ≤ 14 / L_0 := by
        calc (14 / L_0) ^ 4 = (14 / L_0) * (14 / L_0) ^ 3 := by ring
          _ ≤ (14 / L_0) * 1 := mul_le_mul_of_nonneg_left hp3 (by positivity)
          _ = 14 / L_0 := mul_one _
      exact hp1.trans hp2
    have hL_ge_kd : 15 * (K_4 / δ4 + 1) ≤ L_0 := le_max_right 15 _
    have h14_mul : (14 / L_0) * K_4 < δ4 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hL0_pos]
      have hkd : 15 * K_4 + 15 * δ4 ≤ L_0 * δ4 := by
        have hm := mul_le_mul_of_nonneg_right hL_ge_kd hδ4_pos.le
        have hrew : 15 * (K_4 / δ4 + 1) * δ4 = 15 * K_4 + 15 * δ4 := by
          field_simp [hδ4_pos.ne']
        rwa [hrew] at hm
      nlinarith
    exact (mul_le_mul_of_nonneg_right hpow4_le hK4_pos.le).trans_lt h14_mul
  -- Eventual bound `|β_sc m| ≤ C_star * X_m ^ 5`
  have hev_hi : ∀ᶠ m : ℕ in atTop,
      |β_sc m| ≤ C_star * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 := by
    filter_upwards [hUrs_ev, hβ_top.eventually_ge_atTop 1, hX_top.eventually_ge_atTop 1]
      with m hurs_m hβ1 hX1
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hβ1)]
    by_contra hnot_le
    have hgt : C_star * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 < β_sc m := lt_of_not_ge hnot_le
    set N_m := twoLoopTorusSide M₀ K m
    have iNm : NeZero N_m := ⟨(twoLoopTorusSide_pos hM₀ K m).ne'⟩
    set a_m := twoLoopSpacing ℓ_conf M₀ m
    set X_m := a_m⁻¹
    set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m
    set M_ceil := C_star * X_m ^ 5
    have hX_pos : 0 < X_m := lt_of_lt_of_le zero_lt_one hX1
    have hMceil_ge1 : 1 ≤ M_ceil := by
      dsimp only [M_ceil]
      exact one_le_mul_of_one_le_of_one_le hCstar_ge1 (one_le_pow₀ hX1)
    have hMceil_pos : 0 < M_ceil := lt_of_lt_of_le zero_lt_one hMceil_ge1
    have hmono_log := one_add_log_div_antitone_on_Ici_one hMceil_ge1 hgt.le
    have hMceil_bound : (1 + Real.log M_ceil) / M_ceil ≤
        ((6 + Real.log C_star) / C_star) * a_m ^ 4 := by
      have hlogX : Real.log X_m ≤ X_m := by
        linarith [Real.log_le_sub_one_of_pos hX_pos]
      have hlogM : 1 + Real.log M_ceil ≤ (6 + Real.log C_star) * X_m := by
        dsimp only [M_ceil]
        rw [Real.log_mul hCstar_pos.ne' (pow_pos hX_pos 5).ne', Real.log_pow]
        push_cast
        have hlogC_nn : 0 ≤ Real.log C_star := Real.log_nonneg hCstar_ge1
        have h1X : 1 + Real.log C_star ≤ (1 + Real.log C_star) * X_m :=
          le_mul_of_one_le_right (by linarith) hX1
        have h5X : 5 * Real.log X_m ≤ 5 * X_m :=
          mul_le_mul_of_nonneg_left hlogX (by norm_num)
        linarith
      calc (1 + Real.log M_ceil) / M_ceil
          ≤ ((6 + Real.log C_star) * X_m) / (C_star * X_m ^ 5) :=
            div_le_div_of_nonneg_right hlogM hMceil_pos.le
        _ = ((6 + Real.log C_star) / C_star) * a_m ^ 4 := by
            dsimp only [X_m]
            have ha_ne : a_m ≠ 0 := (ha_pos m).ne'
            rw [inv_pow]
            field_simp [hCstar_pos.ne', ha_ne]
    have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
    have hNm_even : ∀ μ : Fin 4, cube4 N_m μ = 2 * (2 ^ K m * dyadicConfBase M₀ m) :=
      fun _ ↦ by dsimp only [N_m, cube4]; unfold twoLoopTorusSide; ring
    have hm4_ub := (hubwm3 (N := cube4 N_m) (fun _ ↦ 2 ^ K m * dyadicConfBase M₀ m)
      hNm_even hβ1 0 (by decide : 1 ≤ 4)).2
    have h4eq : (fun U ↦ |plaqCubeCellField L.carrier.wilsonPlaq 0 U -
          fieldMean L.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
            (plaqCubeCellField L.carrier.wilsonPlaq)| ^ 4) =
        fun U ↦ (centred L.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
          (plaqCubeCellField L.carrier.wilsonPlaq) 0 U) ^ 4 := by
      funext U; unfold centred
      calc |plaqCubeCellField L.carrier.wilsonPlaq 0 U - _| ^ 4
          = (|plaqCubeCellField L.carrier.wilsonPlaq 0 U - _| ^ 2) ^ 2 := by ring
        _ = ((plaqCubeCellField L.carrier.wilsonPlaq 0 U - _) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (plaqCubeCellField L.carrier.wilsonPlaq 0 U - _) ^ 4 := by ring
    rw [h4eq] at hm4_ub
    set B_cum : ℝ := 576 * (2 * A_G * (1 + Real.log (β_sc m)) / ((L.repDim : ℝ) * β_sc m)) ^ 4
    have hBcum_nn : 0 ≤ B_cum := by
      dsimp only [B_cum]
      have : 0 ≤ Real.log (β_sc m) := Real.log_nonneg hβ1
      positivity
    have hcum_pt : ∀ σ : Fin 4 → Site4D (cube4 N_m),
        |connSiteCumulant4 G F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (plaqCubeCellField F_sc.wilsonPlaq) σ| ≤ B_cum := fun σ ↦ by
      change |connSiteCumulant4 G L.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
        (plaqCubeCellField L.carrier.wilsonPlaq) σ| ≤ B_cum
      have h1 := abs_connSiteCumulant4_le_four_fourth_moment hs_cont (β_sc m)
        (fun x ↦ continuous_plaqCubeCellField hs_cont x)
        (plaqCubeCellField_shift L.carrier.wilsonPlaq) σ
      have h2 := mul_le_mul_of_nonneg_left hm4_ub (by norm_num : (0 : ℝ) ≤ 4)
      have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [hfac4] at h2
      exact h1.trans (h2.trans_eq (by dsimp only [B_cum]; ring))
    -- Bound `‖ursellCumulant4‖` via the centered four-site cumulant integral:
    have hurs_eq : ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀ =
        ((Z_m ^ 4 : ℝ) : ℂ) * ∫ x : SpacetimeN 4,
          F_T₀ x * (connSiteCumulant4 G F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
            (plaqCubeCellField F_sc.wilsonPlaq)
            (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)) : ℂ) := by
      have hid := ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4 hs_cont (β_sc m)
        (cube4 N_m) a_m Z_m (plaqCubeCellField F_sc.wilsonPlaq)
        (fun y ↦ continuous_plaqCubeCellField hs_cont y)
        (fun y v U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq y v U) T₀
      push_cast
      exact hid
    let g_int : SpacetimeN 4 → ℂ := fun x ↦
      F_T₀ x * (connSiteCumulant4 G F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        (plaqCubeCellField F_sc.wilsonPlaq)
        (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)) : ℂ)
    have hint_le : ‖∫ x : SpacetimeN 4, g_int x‖ ≤ I_T₀ * B_cum := by
      by_cases hg : Integrable g_int
      · calc ‖∫ x, g_int x‖ ≤ ∫ x, ‖g_int x‖ := norm_integral_le_integral_norm g_int
          _ ≤ ∫ x, ‖F_T₀ x‖ * B_cum :=
              integral_mono hg.norm (hFT₀_int.norm.mul_const B_cum) fun x ↦ by
                dsimp only [g_int]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hcum_pt _) (norm_nonneg _)
          _ = (∫ x, ‖F_T₀ x‖) * B_cum := integral_mul_const B_cum _
          _ ≤ I_T₀ * B_cum := mul_le_mul_of_nonneg_right (le_max_right 1 _) hBcum_nn
      · rw [integral_undef hg, norm_zero]
        exact mul_nonneg hIT₀_pos.le hBcum_nn
    have hZ_pos : 0 < Z_m := by
      dsimp only [Z_m]; unfold canonicalCubeScale
      exact mul_pos (inv_pos.mpr hcR_pos) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
    have hnorm_urs : ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ ≤
        Z_m ^ 4 * (I_T₀ * B_cum) := by
      rw [hurs_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hZ_pos 4)]
      exact mul_le_mul_of_nonneg_left hint_le (pow_pos hZ_pos 4).le
    have hZB_le : Z_m ^ 4 * (I_T₀ * B_cum) ≤ ((6 + Real.log C_star) / C_star) ^ 4 * K_4 := by
      have hlog_step : (1 + Real.log (β_sc m)) / β_sc m ≤
          ((6 + Real.log C_star) / C_star) * a_m ^ 4 := hmono_log.trans hMceil_bound
      have hbase_le : 2 * A_G * (1 + Real.log (β_sc m)) / ((L.repDim : ℝ) * β_sc m) ≤
          (2 * A_G / (L.repDim : ℝ)) * (((6 + Real.log C_star) / C_star) * a_m ^ 4) := by
        have hrew : 2 * A_G * (1 + Real.log (β_sc m)) / ((L.repDim : ℝ) * β_sc m) =
            (2 * A_G / (L.repDim : ℝ)) * ((1 + Real.log (β_sc m)) / β_sc m) := by
          field_simp [hd_pos.ne', (lt_of_lt_of_le zero_lt_one hβ1).ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hlog_step (by positivity)
      have hpow4 := pow_le_pow_left₀ (by
        have : 0 ≤ Real.log (β_sc m) := Real.log_nonneg hβ1; positivity) hbase_le 4
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow4 (by positivity : (0 : ℝ) ≤ I_T₀ * 576))
        (pow_pos hZ_pos 4).le
      have hB_eq : Z_m ^ 4 * (I_T₀ * B_cum) =
          Z_m ^ 4 * ((I_T₀ * 576) *
            (2 * A_G * (1 + Real.log (β_sc m)) / ((L.repDim : ℝ) * β_sc m)) ^ 4) := by
        dsimp only [B_cum]; ring
      have hrhs_eq : Z_m ^ 4 * ((I_T₀ * 576) *
          ((2 * A_G / (L.repDim : ℝ)) * (((6 + Real.log C_star) / C_star) * a_m ^ 4)) ^ 4) =
          ((6 + Real.log C_star) / C_star) ^ 4 * K_4 := by
        dsimp only [Z_m, K_4, a_m]
        unfold canonicalCubeScale
        have ha_ne : twoLoopSpacing ℓ_conf M₀ m ≠ 0 := (ha_pos m).ne'
        rw [mul_pow, mul_pow, mul_pow, inv_pow]
        field_simp [hcR_pos.ne', ha_ne]
      rw [hB_eq]; exact hm.trans_eq hrhs_eq
    linarith [hurs_m.trans hnorm_urs, hZB_le, hratio_small]
  -- Extend eventual `m ≥ m₁` ceiling to all `m : ℕ`
  rw [Filter.eventually_atTop] at hev_hi
  obtain ⟨m₁, hm₁⟩ := hev_hi
  set C_all : ℝ := C_star + ∑ k ∈ Finset.range m₁,
    |β_sc k| / (twoLoopSpacing ℓ_conf M₀ k)⁻¹ ^ 5
  have hCall_pos : 0 < C_all := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m₁,
        |β_sc k| / (twoLoopSpacing ℓ_conf M₀ k)⁻¹ ^ 5 :=
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr (ha_pos k).le) 5)
    dsimp only [C_all]; linarith
  refine ⟨C_all, hCall_pos, fun m ↦ ?_⟩
  have hX5_pos : 0 < (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 :=
    pow_pos (inv_pos.mpr (ha_pos m)) 5
  by_cases hm : m₁ ≤ m
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m₁,
        |β_sc k| / (twoLoopSpacing ℓ_conf M₀ k)⁻¹ ^ 5 :=
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr (ha_pos k).le) 5)
    calc |β_sc m| ≤ C_star * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 := hm₁ m hm
      _ ≤ C_all * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_all]; linarith) hX5_pos.le
  · have hmem : m ∈ Finset.range m₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hm)
    have hterm_le : |β_sc m| / (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 ≤
        ∑ k ∈ Finset.range m₁, |β_sc k| / (twoLoopSpacing ℓ_conf M₀ k)⁻¹ ^ 5 :=
      Finset.single_le_sum
        (fun k _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr (ha_pos k).le) 5)) hmem
    have hdiv_le : |β_sc m| / (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 ≤ C_all := by
      dsimp only [C_all]; linarith
    exact (div_le_iff₀ hX5_pos).mp hdiv_le

/-- **`ASWL2d` (`dyadicLastColdSchedule_quintic_bound_and_meanSubtractedTower_laws`).**
    Under the Root 941 Scoreboard's `(hstep, hUrsHyp)` premises alone (`0` extra hypotheses!),
    `dyadicLastColdSchedule G L M₀` obeys an all-rung quintic `a_m⁻¹ ^ 5` ceiling, and Root 937's
    `meanSubtractedTunedTower4D` along the clamped schedule `fun m ↦ max 1 (dyadicLastColdSchedule
    G L M₀ m)` (which equals `dyadicLastColdSchedule G L M₀` eventually) satisfies all three
    Free-Base-Tower Class laws and exact `cellRefl0` reflection invariance. -/
theorem dyadicLastColdSchedule_quintic_bound_and_meanSubtractedTower_laws
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ} (hM : 0 < M)
    (hstep : ∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75)
    (K : ℕ → ℕ)
    (hUrs : SpanningCutSetCondPlanarSquareBoxHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₀ K
      (dyadicLastColdSchedule G L M₀))
    (z_diag z_off z_tr : ℕ → ℝ)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ q_d)
    (hzo_poly : ∃ (C_o : ℝ) (q_o : ℕ), 0 ≤ C_o ∧ ∀ m : ℕ,
      |z_off m| ≤ C_o * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ q_o) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₀ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₀) K m).ne'⟩
    let β_clamp : ℕ → ℝ := fun m ↦ max 1 (dyadicLastColdSchedule G L M₀ m)
    let hβc_pos : ∀ m : ℕ, 0 < β_clamp m := fun _m ↦
      lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    (∀ᶠ m : ℕ in atTop, β_clamp m = dyadicLastColdSchedule G L M₀ m) ∧
    (∃ C_β : ℝ, 0 < C_β ∧ ∀ m : ℕ,
      |dyadicLastColdSchedule G L M₀ m| ≤ C_β * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5) ∧
    HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₀)
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) β_clamp z_diag z_off z_tr
        (twoLoopSpacing_properties hℓ (NeZero.pos M₀)).1 hβc_pos hzd_pos hzo_pos) ∧
    IsReflWiredRenormPackage4D L.carrier F_faith.rep M₀ K
      (twoLoopSpacing ℓ_conf M₀)
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) β_clamp z_diag z_off z_tr
        (twoLoopSpacing_properties hℓ (NeZero.pos M₀)).1 hβc_pos hzd_pos hzo_pos)
      canonicalReflWiredPUV nonTagBijectiveEmbed ∧
    Tendsto
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) β_clamp z_diag z_off z_tr
        (twoLoopSpacing_properties hℓ (NeZero.pos M₀)).1 hβc_pos hzd_pos hzo_pos).Z_trace_mix
      atTop (𝓝 z_tr₀) ∧
    (∀ (w : DisplacedPlaqMonomial4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₀ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G),
      displacedPlaqCombo L.carrier.wilsonPlaq w
        ((meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₀ K)
          (twoLoopSpacing ℓ_conf M₀) β_clamp z_diag z_off z_tr
          (twoLoopSpacing_properties hℓ (NeZero.pos M₀)).1 hβc_pos hzd_pos hzo_pos).polyMix w m)
          (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqCombo L.carrier.wilsonPlaq w
          ((meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀) β_clamp z_diag z_off z_tr
            (twoLoopSpacing_properties hℓ (NeZero.pos M₀)).1 hβc_pos hzd_pos hzo_pos).polyMix w m)
          x U) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hU := (unboundedCold_iff_frequent_compact_ceiling_step G L hM).mpr hstep
  have hβ_top := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU
  obtain ⟨C_β, hCβ_pos, hβ_hi⟩ :=
    schedule_quintic_invSpacing_ceiling_of_condPlanarSquare L hfaith hℓ K hβ_top hUrs
  have iSide : ∀ m : ℕ, NeZero (twoLoopTorusSide M₀ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₀ K m).ne'⟩
  let β_clamp : ℕ → ℝ := fun m ↦ max 1 (dyadicLastColdSchedule G L M₀ m)
  let hβc_pos : ∀ m : ℕ, 0 < β_clamp m := fun m ↦
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  dsimp only
  have hev_eq : ∀ᶠ m : ℕ in atTop, β_clamp m = dyadicLastColdSchedule G L M₀ m := by
    filter_upwards [hβ_top.eventually_ge_atTop 1] with m hm
    exact max_eq_right hm
  have hclamp_poly : ∃ (C_c : ℝ) (q_c : ℕ), 0 ≤ C_c ∧ ∀ m : ℕ,
      |β_clamp m| ≤ C_c * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ q_c := by
    set C_1 : ℝ := (ℓ_conf / (M₀ : ℝ)) ^ 5
    have hM0_r : 0 < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
    have hC1_pos : 0 < C_1 := by dsimp only [C_1]; positivity
    refine ⟨C_1 + C_β, 5, by positivity, fun m ↦ ?_⟩
    rw [abs_of_pos (hβc_pos m), add_mul]
    have h1_le : (1 : ℝ) ≤ C_1 * (twoLoopSpacing ℓ_conf M₀ m)⁻¹ ^ 5 := by
      dsimp only [C_1]
      unfold twoLoopSpacing dyadicConfBase
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
      push_cast
      have heq : (ℓ_conf / (M₀ : ℝ)) ^ 5 * (ℓ_conf / ((2 : ℝ) ^ m * (M₀ : ℝ)))⁻¹ ^ 5 =
          ((2 : ℝ) ^ m) ^ 5 := by
        rw [← mul_pow]; congr 1
        field_simp [hℓ.ne', hM0_r.ne', h2m.ne']
      rw [heq]
      exact one_le_pow₀ (one_le_pow₀ one_le_two)
    have hmax_le : β_clamp m ≤ 1 + |dyadicLastColdSchedule G L M₀ m| := by
      dsimp only [β_clamp]
      exact max_le (by linarith [abs_nonneg (dyadicLastColdSchedule G L M₀ m)])
        (by linarith [le_abs_self (dyadicLastColdSchedule G L M₀ m)])
    linarith [hβ_hi m]
  have hlaws := meanSubtractedTunedTower4D_classLaws_and_cellRefl0 L F_faith hℓ M₀ K
    β_clamp z_diag z_off z_tr hβc_pos hzd_pos hzo_pos hZ_tr hclamp_poly hzd_poly hzo_poly
  exact ⟨hev_eq, ⟨C_β, hCβ_pos, hβ_hi⟩, hlaws.1, hlaws.2.1, hlaws.2.2.1, hlaws.2.2.2⟩


/-! ## Section 3. Zero-Coupling Separated Pseudoscalar Factorization & Reflection-Pair Vanishing -/

private lemma ymExpect4D_pseudoscalar_zero_all_beta_aswl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (x : Site4D (cube4 M)) :
    ymExpect4D G s β (cube4 M) (plaqDualPseudoscalarField s x) = 0 := by
  have hrefl_inv := ymExpect4D_actConfIso G (reflAxis 0) hs_conj hs_inv β
    (plaqDualPseudoscalarField s x)
  have hpt : (fun U : Link4D (cube4 M) → G ↦
        plaqDualPseudoscalarField s x (actConfIso G (reflAxis 0) U)) =
      fun U ↦ -plaqDualPseudoscalarField s (cellReflAxis 0 x) U := funext fun U ↦ by
    have h := plaqDualPseudoscalarField_reflAxis_neg 0 s hs_conj hs_inv (cellReflAxis 0 x) U
    rwa [cellReflAxis_involutive 0 x] at h
  change ymExpect4D G s β (cube4 M)
      (fun U ↦ plaqDualPseudoscalarField s x (actConfIso G (reflAxis 0) U)) =
    ymExpect4D G s β (cube4 M) (plaqDualPseudoscalarField s x) at hrefl_inv
  rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg] at hrefl_inv
  have hsh := mean_site (G := G) (N := cube4 M) (s := s) β
    (plaqDualPseudoscalarField_shift s) (cellReflAxis 0 x)
  have hsh0 := mean_site (G := G) (N := cube4 M) (s := s) β
    (plaqDualPseudoscalarField_shift s) x
  linarith

private lemma plaqDualPseudoscalarField_congr_siteNear1_aswl
    {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqDualPseudoscalarField s x U = plaqDualPseudoscalarField s x V := by
  have hloop : ∀ (ε : Fin 4 → Bool) (μ ν : Fin 4),
      orientedCornerPlaq U x ε μ ν = orientedCornerPlaq V x ε μ ν := by
    intro ε μ ν
    unfold orientedCornerPlaq rawCornerLoop
    simp only [cubeEdge_local x U V hUV]
  unfold plaqDualPseudoscalarField cornerDualDensity
  simp only [hloop]

/-- **`ASWL3a` (`zero_beta_pseudoscalar_disjoint_twoPoint_eq_zero`).**
    At zero coupling `β = 0` on `cube4 M`, whenever two sites `x, y : Site4D (cube4 M)` have
    disjoint `SiteNear4D (cube4 M) 1` neighborhoods, parity oddness (`E_0[Q(x)] = 0`) and
    product-Haar link factorization (`ymExpect4D_zero_disjoint_link_mul_4D`) annihilate the
    rescaled two-point correlation identically (`= 0`). -/
theorem zero_beta_pseudoscalar_disjoint_twoPoint_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (Z : ℝ) {M : ℕ} [NeZero M] (x y : Site4D (cube4 M))
    (hdisj : ∀ z : Site4D (cube4 M),
      SiteNear4D (cube4 M) 1 x z → ¬ SiteNear4D (cube4 M) 1 y z) :
    ymExpect4D G s 0 (cube4 M)
      (fun U ↦
        centredShiftScale s Z 0 (cube4 M) (plaqDualPseudoscalarField s) x U *
        centredShiftScale s Z 0 (cube4 M) (plaqDualPseudoscalarField s) y U) = 0 := by
  have hfm0 : fieldMean s 0 (cube4 M) (plaqDualPseudoscalarField s) = 0 :=
    ymExpect4D_pseudoscalar_zero_all_beta_aswl hs_conj hs_inv 0 0
  have hcs_eq : ∀ z : Site4D (cube4 M),
      centredShiftScale s Z 0 (cube4 M) (plaqDualPseudoscalarField s) z =
        fun U ↦ Z * plaqDualPseudoscalarField s z U := fun z ↦ by
    funext U; unfold centredShiftScale aff; rw [hfm0, sub_zero]
  rw [hcs_eq x, hcs_eq y]
  let P : Link4D (cube4 M) → Prop := fun e ↦ SiteNear4D (cube4 M) 1 x e.1
  have hfac := ymExpect4D_zero_disjoint_link_mul_4D s P
    (A := fun U ↦ Z * plaqDualPseudoscalarField s x U)
    (B := fun U ↦ Z * plaqDualPseudoscalarField s y U)
    (continuous_const.mul (continuous_plaqDualPseudoscalarField hs x))
    (continuous_const.mul (continuous_plaqDualPseudoscalarField hs y))
    (fun U V h ↦ congrArg (Z * ·) (plaqDualPseudoscalarField_congr_siteNear1_aswl s x U V h))
    (fun U V h ↦ congrArg (Z * ·) (plaqDualPseudoscalarField_congr_siteNear1_aswl s y U V
      fun e he ↦ h e (hdisj e.1 · he)))
  rw [hfac, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    ymExpect4D_pseudoscalar_zero_all_beta_aswl hs_conj hs_inv 0 x, mul_zero, zero_mul]

/-- **`ASWL3b` (`zero_beta_pseudoscalar_reflPair_eventually_zero`).**
    Along any growing dyadic two-loop torus sequence (`0 < ℓ_conf`, `Tendsto K atTop atTop`) and
    any positive-time compactly supported Schwartz test bump (`0 < R_0mp`, `0 < t_0mp`), at zero
    coupling `β = 0` the `0^{-+}` reflection-pair `latticeMixedSchwinger` pairing vanishes
    eventually (`= 0`), demonstrating why all-rung coupling divergence (`Tendsto β_lat atTop
    atTop`, supplied by `hstep` in `SCB2`) is essential for Conjunct `#41` of
    `FreeBaseTowerClassLayer3BAtLatticeLimitHyp`. -/
theorem zero_beta_pseudoscalar_reflPair_eventually_zero
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (Z_seq : ℕ → ℝ)
    {R_0mp t_0mp : ℝ} (hR : 0 < R_0mp) (ht : 0 < t_0mp)
    (f_0mp : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
    (hf_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0) :
    ∀ᶠ m : ℕ in atTop,
      have : NeZero (twoLoopTorusSide M₁ K m) :=
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      latticeMixedSchwinger s 0 (cube4 (twoLoopTorusSide M₁ K m))
        (twoLoopSpacing ℓ_conf M₁ m) 2
        ![centredShiftScale s (Z_seq m) 0 (cube4 (twoLoopTorusSide M₁ K m))
            (plaqDualPseudoscalarField s),
          centredShiftScale s (Z_seq m) 0 (cube4 (twoLoopTorusSide M₁ K m))
            (plaqDualPseudoscalarField s)]
        (reflPairOffDiag R_0mp hR t_0mp ht f_0mp hf_bdd hf_pos).1 = 0 := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have ha_pos : ∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₁ m := ha_props.1
  have ha_zero : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝 0) := ha_props.2.2.2
  have hbox_top : Tendsto
      (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop atTop := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 * ℓ_conf) * (2 : ℝ) ^ (K m)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK_top)
    refine h2_top.congr fun m ↦ ?_
    have h1 := ha_props.2.1 m
    unfold twoLoopTorusSide
    push_cast
    exact (calc (2 : ℝ) * (2 ^ K m * (dyadicConfBase M₁ m : ℝ)) * twoLoopSpacing ℓ_conf M₁ m
        = (2 : ℝ) * 2 ^ K m * ((dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) := by ring
      _ = (2 : ℝ) * 2 ^ K m * ℓ_conf := by rw [h1]
      _ = (2 * ℓ_conf) * (2 : ℝ) ^ K m := by ring).symm
  set P_rf := (reflPairOffDiag R_0mp hR t_0mp ht f_0mp hf_bdd hf_pos).1
  filter_upwards [
    ha_zero.eventually (Iic_mem_nhds (div_pos (mul_pos two_pos ht) (by norm_num : (0 : ℝ) < 6))),
    hbox_top.eventually_ge_atTop (2 * R_0mp + 2 * t_0mp)] with m ha_le hbox_ge
  have iNm : NeZero (twoLoopTorusSide M₁ K m) :=
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  set N_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  let ψ_m := centredShiftScale s (Z_seq m) 0 (cube4 N_m) (plaqDualPseudoscalarField s)
  dsimp only
  change latticeMixedSchwinger s 0 (cube4 N_m) a_m 2 ![ψ_m, ψ_m] P_rf = 0
  rw [latticeMixedSchwinger_apply_siteCorr s 0 (cube4 N_m) a_m 2 ![ψ_m, ψ_m] P_rf]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hPx : P_rf x = 0
  · simp [hPx]
  · have hmul_ne : starRingEnd ℂ (f_0mp (timeReflEquiv4 (x 0))) * f_0mp (x 1) ≠ 0 := by
      dsimp only [P_rf] at hPx; rwa [reflPair_apply] at hPx
    have hf0_ne : f_0mp (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦
      hmul_ne (by rw [h0, map_zero, zero_mul])
    have hf1_ne : f_0mp (x 1) ≠ 0 := right_ne_zero_of_mul hmul_ne
    have hnorm_refl : euclidNormSq4 (timeReflEquiv4 (x 0)) = euclidNormSq4 (x 0) := by
      unfold euclidNormSq4
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hr0 : timeReflEquiv4 (x 0) 0 = -(x 0 0) := rfl
      have hr1 : timeReflEquiv4 (x 0) 1 = x 0 1 := rfl
      have hr2 : timeReflEquiv4 (x 0) 2 = x 0 2 := rfl
      have hr3 : timeReflEquiv4 (x 0) 3 = x 0 3 := rfl
      rw [hr0, hr1, hr2, hr3]; ring
    have hball_x : x ∈ ballN 2 R_0mp := fun i ↦ by
      fin_cases i
      · change euclidNormSq4 (x 0) ≤ R_0mp ^ 2
        rw [← hnorm_refl]; exact hf_bdd _ hf0_ne
      · change euclidNormSq4 (x 1) ≤ R_0mp ^ 2
        exact hf_bdd _ hf1_ne
    have ht0_x0 : t_0mp ≤ -(x 0 0) := hf_pos (timeReflEquiv4 (x 0)) hf0_ne
    have ht0_x1 : t_0mp ≤ x 1 0 := hf_pos (x 1) hf1_ne
    have hshell_x : x ∈ offDiagShell4D 2 (2 * t_0mp) := fun i j hij ↦ by
      have h0_le : ∀ u : Spacetime4, (u 0) ^ 2 ≤ euclidNormSq4 u := fun u ↦
        Finset.single_le_sum (fun ν _ ↦ sq_nonneg (u ν)) (Finset.mem_univ (0 : Fin 4))
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · refine le_trans ?_ (h0_le (x 0 - x 1))
        dsimp only [Pi.sub_apply]
        nlinarith
      · refine le_trans ?_ (h0_le (x 1 - x 0))
        dsimp only [Pi.sub_apply]
        nlinarith
      · exact (hij rfl).elim
    have hsep_6a : 2 * (2 * ((1 : ℕ) : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ m ≤ 2 * t_0mp := by
      push_cast; dsimp only [a_m] at ha_le; linarith
    have hdisj := (siteNear4D_idxSite_cellIdx_disjoint_of_offDiagShell4D (r_loc := 1)
      (M := N_m) (ha_pos m) hR.le hsep_6a hbox_ge ⟨hshell_x, hball_x⟩).2.2
      (0 : Fin 2) (1 : Fin 2) (by decide)
    have hcorr0 : latticeMixedSiteCorr s 0 (cube4 N_m) a_m 2 ![ψ_m, ψ_m] x = 0 := by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      have hprod2 : (fun U ↦ ∏ i : Fin 2, (![ψ_m, ψ_m] : Fin 2 → _) i
          (idxSite (cube4 N_m) (cellIdx a_m 2 x i)) U) =
          fun U ↦ ψ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x 0)) U *
            ψ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x 1)) U := by
        funext U; rw [Fin.prod_univ_two]; rfl
      rw [hprod2]
      exact zero_beta_pseudoscalar_disjoint_twoPoint_eq_zero hs hs_conj hs_inv (Z_seq m)
        (idxSite (cube4 N_m) (cellIdx a_m 2 x 0))
        (idxSite (cube4 N_m) (cellIdx a_m 2 x 1)) hdisj
    simp [hcorr0]

end

end Aperanton.All20SubtractedTowerWeibullAndLastColdMultiplierDischarge4D
