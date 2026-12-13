/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
import Aperanton.UVTwistedStapledTwoLoopIncrement4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Integrated-Slice Two-Loop Stiffness Step, Artifact-Subtracted Invariant, and Two-Ladder Bounds

## What this file proves

1. **Caswell-Jones universal `51 / 121` ratio, `[ε, 1]` two-loop shell integral, and symmetric
   chart-box background-subtracted parity two-loop shift (`IST1`:
   `caswellJones_34_div_3_over_two_11_div_3_sq_eq_51_div_121`,
   `continuum4DShell_twoLoop_coeff_eq_51_div_121_mul_c1_sq`, and
   `boxParity_backgroundSubtracted_freeEnergy_twoLoop_le`)**:
   Proves the group-independent Caswell-Jones cancellation `(34 / 3) / (2 * (11 / 3) ^ 2) =
   51 / 121 = twoLoopRatio4D G L`, evaluates the four-dimensional two-loop momentum-shell integral
   on `ε ≤ k ≤ 1` (`0 < ε ≤ 1`) to `(51 / 121) * (faithfulOneLoopSlope F) ^ 2 * Real.log (1 / ε)`
   (reconciling at `ε = 1 / 2` with `caswellJonesDyadicIncrement`), and applies Root 954's
   `boxProbExpect_parity_twoLoop_logRatio_le` at background `F` and `0` to cancel the vacuum
   constant `c_2(0)` and extract `-((1 / 2) * c_2'' * F ^ 2) / κ` within `O(1 / κ ^ 2)`.

2. **Downward `(d2)` stiffness recursion with summable artifacts, artifact-subtracted Hasenfratz
   step invariant, and shared-torus two-ladder difference (`IST2`:
   `downwardStepInvariantWithArtifacts`, `downwardStiffnessStep_envelope_and_invariant_drift_le`,
   and `twoLadder_sharedBase_stiffness_diff_bounds`)**:
   Proves the linear stiffness envelope and `r`-independent `O(1 / κ_min)` drift bound for
   `downwardStepInvariantWithArtifacts` along any `r`-rung downward `(d2)` stiffness sequence with
   summable artifacts `∑_{j < r} |τ_j| ≤ C_τ`, and proves two-sided product amplification bounds
   for two ladders (`r + 1` rungs vs `r` rungs) sharing the `r` lower torus step maps.

3. **Step-invariant uniqueness of `51 / 121` (Task B2 SWITCH) and periodic twist-ratio lattice
   weld (`IST3`: `stepInvariant_and_twoPointMatch_uniquely_force_51_div_121` and
   `twoLoopIncrement_matches_periodicTwistRatio_on_ymExpect4D`)**:
   Proves from Root 954's `twoLoopMatchWeight_wrongRatio_diverges_foil` that any nonnegative
   second coefficient `κ'` whose two-loop radial model has bounded `twoLoopMatchWeight` discrepancy
   against `twoLoopRatio4D G L` as `r → 0+` satisfies `κ' = 51 / 121`, and binds `ymExpect4D` /
   `periodicTwistRatio` via Root 942's `log_periodicTwistRatio_twoLoop_matched_and_shifted_bounds`.

## Hypotheses and domain

Sections 1 and 2 have zero custom hypothesis wrappers (`0` `...Hyp` inputs) and hold across all
symmetric chart boxes `[-R, R] ^ D`, all rung counts `r : ℕ`, and all compact connected simple Lie
groups `(G, L)` (`F.c_R = killingRatio L`). Section 3's uniqueness theorem holds across all compact
connected simple Lie groups (`c_AF > 0`, `Λ_YM > 0`, `Λ' > 0`, `κ' ≥ 0`), and its twisted-ratio
weld consumes `TwistedStapledTwoLoopExpansionAt` on doubled 4D tori.
GRADE AT ENTRY (2026-12-09, the desk; root 1003; the text read has the digest
1816281522 38164). THE MODULE ENTERS AS TOOLS AND BEDS. IT CARRIES THE FILE NAME THE PLAN
OF THE SEVEN STATEMENTS GIVES TO PART (d2) OF THE RUNG TOOL, AND NO STATEMENT OF IT IS (d2):
THE STEP LAW OF (d2) IS A HYPOTHESIS OF ITS RECURSION LEMMA.

WHAT IT BINDS. The two-loop ratio twoLoopRatio4D and the dyadic increment
caswellJonesDyadicIncrement of a faithful carrier, the one-loop slope faithfulOneLoopSlope,
the two-loop radial model twoLoopModelRadial with its matching weight twoLoopMatchWeight
(roots 942 and 954), the mean on a symmetric chart box boxProbExpect and the box integral
boxIterIntegral, the periodic twist ratio periodicTwistRatio, and the named expansion
TwistedStapledTwoLoopExpansionAt of the module of the twisted stapled two-loop increment.

WHAT IT PROVES.
(1) IST1 (caswellJones_34_div_3_over_two_11_div_3_sq_eq_51_div_121,
    continuum4DShell_twoLoop_coeff_eq_51_div_121_mul_c1_sq,
    boxParity_backgroundSubtracted_freeEnergy_twoLoop_le): the number
    (34/3) / (2 (11/3)^2) is 51/121, the value of twoLoopRatio4D. The two-loop shell
    integral from eps to 1 is (51/121) c_1^2 log(1 / eps), and the dyadic increment at b is
    c_1 log 2 plus the two-loop shell term over b. ON A SYMMETRIC CHART BOX: for two
    potentials H_0 + V_3 / sqrt(kappa) + V_4 / kappa (at a background F and at 0) with H_0
    and V_4 even, V_3 odd, V_3 and V_4 bounded by M_3, M_4 on the box and kappa above a
    threshold in M_3, M_4, FROM the bound C_quart F^4 of the difference of the two two-loop
    numbers (the half mean of V_3^2 minus the mean of V_4) from (1/2) c_2 F^2: the
    difference of the two free energies -log(Z_kappa / Z_0) is -(1/2) c_2 F^2 / kappa within
    C_quart F^4 / kappa + 10 (M_3 + M_4 + 1)^4 exp(M_3 + M_4) / kappa^2.
(2) IST2 (downwardStepInvariantWithArtifacts,
    downwardStiffnessStep_envelope_and_invariant_drift_le,
    twoLadder_sharedBase_stiffness_diff_bounds): FOR A SEQUENCE OF REAL NUMBERS kappa_j,
    FROM the step law of (d2) as a hypothesis (kappa_(j+1) within C_rem / kappa_j^2 of
    kappa_j - c_1 log 2 + tau_j - (51/121) c_1^2 log 2 / kappa_j), a floor kappa_min, a drop
    per step between eta_step and B_step and the sum of |tau_j| at most C_tau: kappa_r is
    within C_tau + r ((51/121) c_1^2 log 2 / kappa_min + C_rem / kappa_min^2) of
    kappa_0 - r c_1 log 2, and the step invariant
    kappa_j / c_1 + j log 2 - (sum of tau_i) / c_1 - (51/121) log(kappa_j / c_1) moves over r
    steps by at most a constant over kappa_min. For two sequences driven by the same step
    maps with slopes between alpha_lo and alpha_hi, the difference after r steps is between
    the products of the slopes times the difference at the start.
(3) IST3 (stepInvariant_and_twoPointMatch_uniquely_force_51_div_121,
    twoLoopIncrement_matches_periodicTwistRatio_on_ymExpect4D): FROM a bound B, near r = 0,
    of the matching weight times the difference of the two-loop radial models at a second
    coefficient kappa' >= 0 and at the two-loop ratio: kappa' is the two-loop ratio, 51/121
    (root 954's foil read as a uniqueness). FROM the named expansion
    TwistedStapledTwoLoopExpansionAt at b and b plus the dyadic increment: the logarithm of
    the ratio of the two periodic twist ratios is at most C_3 / b^2 in absolute value; the
    increment is c_1 log 2 + (51/121) c_1^2 log 2 / b and is above c_1 log 2.

HOW IT MEETS THE OTHER ROOTS. Part (d2) of the rung tool is the step law for the stiffness
of the integrated slices of the lattice. Here the step law is the hypothesis hstep of the
recursion lemma of IST2, which is the consumer of (d2) in Task B3 (the two endpoint bounds):
what a sequence that obeys the law does over r rungs. IST1 holds the arithmetic of the
second coefficient and a statement on a chart box whose input is the quadratic coefficient
c_2 of the background; IST3's first statement is the SWITCH of Task B2 in the form of a
uniqueness, and its second takes the named expansion of the twisted increment as a
hypothesis. The count read from root 961 stays seven; of the four parts of the rung tool,
none is changed by this entry.

ITS STRENGTH. IST1 and IST2 take no named hypothesis; the chart-box statement takes the
coefficient c_2 through its hypothesis hc2_quad, and the recursion takes the step law.
IST3's second statement takes TwistedStapledTwoLoopExpansionAt. No statement is about the
stiffness kappa_j of the lattice's integrated slice at a rung. READ AT THE DESK AT ENTRY:
every statement of the module is read in full.

THE DOMAIN OF THE THEOREMS. Every compact connected simple Lie group with a faithful carrier
whose c_R is the Killing ratio; 0 < eps <= 1; b > 0; every dimension and radius of the box;
every r and every real sequence in IST2; c_AF, Lambda_YM, Lambda' > 0 and kappa' >= 0 in the
uniqueness; every doubled torus and twist in the last statement.

THE CONTROL WORKS: the false claim (the two-loop ratio of SU(2) equal to 0, the value of a
law with the first coefficient alone) is rejected with a type mismatch at the claim, after
the statement with 51/121 is taken from the module's law. The probe's first run (the module
absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceStiffnessTwoLoopStep4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D

noncomputable section

/-! ## Section 1 (`IST1`). Caswell-Jones `51 / 121` shell integral and box parity shift -/

/-- **`IST1` (`caswellJones_34_div_3_over_two_11_div_3_sq_eq_51_div_121`).**
    Group-independent Caswell-Jones arithmetic cancellation: `(34 / 3) / (2 * (11 / 3) ^ 2) =
    51 / 121 = twoLoopRatio4D G L` for every compact connected simple Lie group `(G, L)`. -/
theorem caswellJones_34_div_3_over_two_11_div_3_sq_eq_51_div_121
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (34 / 3 : ℝ) / (2 * (11 / 3 : ℝ) ^ 2) = 51 / 121 ∧
    twoLoopRatio4D G L = 51 / 121 :=
  ⟨by norm_num, twoLoopRatio4D_eq G L⟩

/-- **`IST1` (`continuum4DShell_twoLoop_coeff_eq_51_div_121_mul_c1_sq`).**
    On every four-dimensional momentum shell `ε ≤ k ≤ 1` (`0 < ε ≤ 1`), integrating the two-loop
    background-field Casimir density `(17 / (24 * π ^ 2)) * (killingRatio L) ^ 2` against the 4D
    spherical shell measure `(2 * π ^ 2 / (2 * π) ^ 4) * k⁻¹` yields
    `(51 / 121) * (faithfulOneLoopSlope F) ^ 2 * Real.log (1 / ε)`, matching
    `caswellJonesDyadicIncrement F b` at `ε = 1 / 2`. -/
theorem continuum4DShell_twoLoop_coeff_eq_51_div_121_mul_c1_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : F.c_R = killingRatio L) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ((17 / (24 * Real.pi ^ 2)) * (killingRatio L) ^ 2 *
        (∫ k in ε..(1 : ℝ), (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) =
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log (1 / ε)) ∧
    (∀ {b : ℝ}, 0 < b →
      caswellJonesDyadicIncrement F b =
        faithfulOneLoopSlope F * Real.log 2 +
          ((17 / (24 * Real.pi ^ 2)) * (killingRatio L) ^ 2 *
            (∫ k in (1 / 2 : ℝ)..1, (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹)) / b) := by
  have hint_shell : ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (∫ k in a..(1 : ℝ), (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) =
        Real.log (1 / a) / (8 * Real.pi ^ 2) := fun {a} ha_pos ha_le ↦ by
    have hftc : (∫ k in a..(1 : ℝ), k⁻¹) = Real.log 1 - Real.log a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ ?_)
        (ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ ?_))
      · rw [Set.uIcc_of_le ha_le] at hx
        exact Real.hasDerivAt_log (by linarith [hx.1])
      · rw [Set.uIcc_of_le ha_le] at hx
        exact (by linarith [hx.1] : x ≠ 0)
    rw [intervalIntegral.integral_const_mul, hftc, one_div, Real.log_inv, Real.log_one, zero_sub]
    have hpi : 0 < Real.pi := Real.pi_pos
    field_simp [hpi.ne']
    ring
  have h1 : (17 / (24 * Real.pi ^ 2)) * (killingRatio L) ^ 2 *
        (∫ k in ε..(1 : ℝ), (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) =
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log (1 / ε) := by
    rw [hint_shell hε_pos hε_le]
    unfold faithfulOneLoopSlope
    rw [hcR]
    have hpi : 0 < Real.pi := Real.pi_pos
    field_simp [hpi.ne']
    ring
  refine ⟨h1, fun {b} _hb ↦ ?_⟩
  have hhalf : (17 / (24 * Real.pi ^ 2)) * (killingRatio L) ^ 2 *
        (∫ k in (1 / 2 : ℝ)..1, (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) =
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2 := by
    rw [hint_shell (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hlog : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
    rw [hlog]
    unfold faithfulOneLoopSlope
    rw [hcR]
    have hpi : 0 < Real.pi := Real.pi_pos
    field_simp [hpi.ne']
    ring
  rw [hhalf]
  rfl

/-- **`IST1` (`boxParity_backgroundSubtracted_freeEnergy_twoLoop_le`).**
    Applies Root 954's `boxProbExpect_parity_twoLoop_logRatio_le` on `[-R, R] ^ D` at background
    amplitude `F` and at vacuum `0`: cancels the bulk two-loop constant `c₂_0` and extracts the
    background quadratic two-loop free-energy shift `-((1 / 2) * c₂_quad * F ^ 2) / κ` within
    `C_quart * F ^ 4 / κ + O(1 / κ ^ 2)`. -/
theorem boxParity_backgroundSubtracted_freeEnergy_twoLoop_le
    {D : ℕ} {R M₃ M₄ κ F c₂_quad C_quart : ℝ}
    (hR : 0 < R) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hκ : max 1 (4 * (M₃ + M₄ + 1) ^ 4 * Real.exp (M₃ + M₄)) ≤ κ)
    {H₀_F V₃_F V₄_F H₀_0 V₃_0 V₄_0 : (Fin D → ℝ) → ℝ}
    (hH_F : Continuous H₀_F) (hV3_F : Continuous V₃_F) (hV4_F : Continuous V₄_F)
    (heven0_F : ∀ x : Fin D → ℝ, H₀_F (-x) = H₀_F x)
    (hodd3_F : ∀ x : Fin D → ℝ, V₃_F (-x) = -V₃_F x)
    (heven4_F : ∀ x : Fin D → ℝ, V₄_F (-x) = V₄_F x)
    (hbd3_F : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) → |V₃_F x| ≤ M₃)
    (hbd4_F : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) → |V₄_F x| ≤ M₄)
    (hH_0 : Continuous H₀_0) (hV3_0 : Continuous V₃_0) (hV4_0 : Continuous V₄_0)
    (heven0_0 : ∀ x : Fin D → ℝ, H₀_0 (-x) = H₀_0 x)
    (hodd3_0 : ∀ x : Fin D → ℝ, V₃_0 (-x) = -V₃_0 x)
    (heven4_0 : ∀ x : Fin D → ℝ, V₄_0 (-x) = V₄_0 x)
    (hbd3_0 : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) → |V₃_0 x| ≤ M₃)
    (hbd4_0 : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) → |V₄_0 x| ≤ M₄)
    (hc₂_quad :
      |(((1 / 2 : ℝ) * boxProbExpect D (-R) R H₀_F (fun x ↦ (V₃_F x) ^ 2) -
          boxProbExpect D (-R) R H₀_F V₄_F) -
        ((1 / 2 : ℝ) * boxProbExpect D (-R) R H₀_0 (fun x ↦ (V₃_0 x) ^ 2) -
          boxProbExpect D (-R) R H₀_0 V₄_0)) -
        (1 / 2 : ℝ) * c₂_quad * F ^ 2| ≤ C_quart * F ^ 4) :
    let Z₀_F := boxIterIntegral D (-R) R (fun x ↦ Real.exp (-H₀_F x))
    let Z_κ_F := boxIterIntegral D (-R) R
      (fun x ↦ Real.exp (-(H₀_F x + V₃_F x / Real.sqrt κ + V₄_F x / κ)))
    let Z₀_0 := boxIterIntegral D (-R) R (fun x ↦ Real.exp (-H₀_0 x))
    let Z_κ_0 := boxIterIntegral D (-R) R
      (fun x ↦ Real.exp (-(H₀_0 x + V₃_0 x / Real.sqrt κ + V₄_0 x / κ)))
    |((-Real.log (Z_κ_F / Z₀_F)) - (-Real.log (Z_κ_0 / Z₀_0))) -
        (-((1 / 2 : ℝ) * c₂_quad * F ^ 2)) / κ| ≤
      (C_quart * F ^ 4) / κ +
        (10 * (M₃ + M₄ + 1) ^ 4 * Real.exp (M₃ + M₄)) / κ ^ 2 := by
  intro Z₀_F Z_κ_F Z₀_0 Z_κ_0
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hκ)
  have hF := boxProbExpect_parity_twoLoop_logRatio_le hR hM₃ hM₄ hκ
    hH_F hV3_F hV4_F heven0_F hodd3_F heven4_F hbd3_F hbd4_F
  have h0 := boxProbExpect_parity_twoLoop_logRatio_le hR hM₃ hM₄ hκ
    hH_0 hV3_0 hV4_0 heven0_0 hodd3_0 heven4_0 hbd3_0 hbd4_0
  dsimp only at hF h0
  set c₂_F : ℝ := (1 / 2 : ℝ) * boxProbExpect D (-R) R H₀_F (fun x ↦ (V₃_F x) ^ 2) -
    boxProbExpect D (-R) R H₀_F V₄_F
  set c₂_0 : ℝ := (1 / 2 : ℝ) * boxProbExpect D (-R) R H₀_0 (fun x ↦ (V₃_0 x) ^ 2) -
    boxProbExpect D (-R) R H₀_0 V₄_0
  set R_box : ℝ := (5 * (M₃ + M₄ + 1) ^ 4 * Real.exp (M₃ + M₄)) / κ ^ 2
  have hrew : ((-Real.log (Z_κ_F / Z₀_F)) - (-Real.log (Z_κ_0 / Z₀_0))) -
        (-((1 / 2 : ℝ) * c₂_quad * F ^ 2)) / κ =
      -(Real.log (Z_κ_F / Z₀_F) - c₂_F / κ) +
        (Real.log (Z_κ_0 / Z₀_0) - c₂_0 / κ) -
        ((c₂_F - c₂_0) - (1 / 2 : ℝ) * c₂_quad * F ^ 2) / κ := by
    ring
  rw [hrew]
  have htri1 := abs_sub (-(Real.log (Z_κ_F / Z₀_F) - c₂_F / κ) +
      (Real.log (Z_κ_0 / Z₀_0) - c₂_0 / κ))
    (((c₂_F - c₂_0) - (1 / 2 : ℝ) * c₂_quad * F ^ 2) / κ)
  have htri2 := abs_add_le (-(Real.log (Z_κ_F / Z₀_F) - c₂_F / κ))
    (Real.log (Z_κ_0 / Z₀_0) - c₂_0 / κ)
  rw [abs_neg] at htri2
  have hq_div : |((c₂_F - c₂_0) - (1 / 2 : ℝ) * c₂_quad * F ^ 2) / κ| ≤
      (C_quart * F ^ 4) / κ := by
    rw [abs_div, abs_of_pos hκ_pos]
    exact div_le_div_of_nonneg_right hc₂_quad hκ_pos.le
  have h2R : R_box + R_box = (10 * (M₃ + M₄ + 1) ^ 4 * Real.exp (M₃ + M₄)) / κ ^ 2 := by
    dsimp only [R_box]; ring
  linarith [htri1, htri2, hF, h0, hq_div, h2R]

/-! ## Section 2 (`IST2`). Downward `(d2)` recursion, invariant drift, and two-ladder bounds -/

/-- Artifact-subtracted downward Hasenfratz step invariant
    `κ_j / c₁ + j * log 2 - (∑_{i < j} τ_i) / c₁ - (51 / 121) * log(κ_j / c₁)`. -/
def downwardStepInvariantWithArtifacts (c₁ : ℝ) (τ κ : ℕ → ℝ) (j : ℕ) : ℝ :=
  κ j / c₁ + (j : ℝ) * Real.log 2 - (∑ i ∈ Finset.range j, τ i) / c₁ -
    (51 / 121 : ℝ) * Real.log (κ j / c₁)

private lemma log_ratio_linear_sub_bounds {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    0 ≤ (u₂ - u₁) / u₁ - (Real.log u₂ - Real.log u₁) ∧
    (u₂ - u₁) / u₁ - (Real.log u₂ - Real.log u₁) ≤ (u₂ - u₁) ^ 2 / (u₁ * u₂) := by
  have h1 : Real.log u₂ - Real.log u₁ ≤ (u₂ - u₁) / u₁ := by
    rw [← Real.log_div hu₂.ne' hu₁.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hu₂ hu₁)
    have hrew : u₂ / u₁ - 1 = (u₂ - u₁) / u₁ := by field_simp [hu₁.ne']
    linarith
  have h2 : (u₂ - u₁) / u₂ ≤ Real.log u₂ - Real.log u₁ := by
    have hrev : Real.log u₁ - Real.log u₂ ≤ (u₁ - u₂) / u₂ := by
      rw [← Real.log_div hu₁.ne' hu₂.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hu₁ hu₂)
      have hrew : u₁ / u₂ - 1 = (u₁ - u₂) / u₂ := by field_simp [hu₂.ne']
      linarith
    have hneg : -((u₁ - u₂) / u₂) = (u₂ - u₁) / u₂ := by ring
    linarith
  have hdiff : (u₂ - u₁) / u₁ - (u₂ - u₁) / u₂ = (u₂ - u₁) ^ 2 / (u₁ * u₂) := by
    field_simp [hu₁.ne', hu₂.ne']
  exact ⟨by linarith, by linarith⟩

/-- **`IST2` (`downwardStiffnessStep_envelope_and_invariant_drift_le`).**
    Along an `r`-rung downward `(d2)` stiffness trajectory with summable artifacts
    `∑_{j < r} |τ_j| ≤ C_τ`, floor `κ_min ≤ κ_j`, and per-rung downward step
    `η_step ≤ κ_j - κ_{j + 1} ≤ B_step` (`0 < η_step`, `0 ≤ B_step`):
    1. `|κ_r - (κ_0 - r * c₁ * log 2)|` is bounded by `C_τ + r * (two-loop + remainder)`, and
    2. `|J_inv r - J_inv 0|` obeys an `r`-independent `O(1 / κ_min)` bound via `1 / (κ_j * κ_{j+1})`
       telescoping. -/
theorem downwardStiffnessStep_envelope_and_invariant_drift_le
    {c₁ C_τ C_rem κ_min η_step B_step : ℝ}
    (hc₁ : 0 < c₁) (_hCτ : 0 ≤ C_τ) (hCrem : 0 ≤ C_rem)
    (hκ_min : 0 < κ_min) (hη : 0 < η_step) (_hB : 0 ≤ B_step)
    (r : ℕ) (τ κ : ℕ → ℝ)
    (hτ_sum : (∑ j ∈ Finset.range r, |τ j|) ≤ C_τ)
    (hfloor : ∀ j ≤ r, κ_min ≤ κ j)
    (hdrop : ∀ j < r, η_step ≤ κ j - κ (j + 1) ∧ κ j - κ (j + 1) ≤ B_step)
    (hstep : ∀ j < r,
      |κ (j + 1) - (κ j - c₁ * Real.log 2 + τ j -
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j)| ≤ C_rem / (κ j) ^ 2) :
    let J_inv := downwardStepInvariantWithArtifacts c₁ τ κ
    (|κ r - (κ 0 - (r : ℝ) * (c₁ * Real.log 2))| ≤
      C_τ + (r : ℝ) *
        (((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ_min + C_rem / κ_min ^ 2)) ∧
    (|J_inv r - J_inv 0| ≤
      ((51 / 121 : ℝ) * C_τ +
        ((C_rem / c₁) +
          (51 / 121 : ℝ) *
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 + C_rem / κ_min + B_step ^ 2)) /
          η_step) / κ_min) := by
  intro J_inv
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have htel_κ : ∀ n : ℕ, κ n - (κ 0 - (n : ℝ) * (c₁ * Real.log 2)) =
      ∑ j ∈ Finset.range n, (κ (j + 1) - κ j + c₁ * Real.log 2) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        push_cast; ring
  have henv : |κ r - (κ 0 - (r : ℝ) * (c₁ * Real.log 2))| ≤
      C_τ + (r : ℝ) *
        (((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ_min + C_rem / κ_min ^ 2) := by
    rw [htel_κ r]
    calc |∑ j ∈ Finset.range r, (κ (j + 1) - κ j + c₁ * Real.log 2)|
        ≤ ∑ j ∈ Finset.range r, |κ (j + 1) - κ j + c₁ * Real.log 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range r,
            (|τ j| + (((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ_min + C_rem / κ_min ^ 2)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt := Finset.mem_range.mp hj
          have hκj_ge := hfloor j hj_lt.le
          have hκj_pos : 0 < κ j := lt_of_lt_of_le hκ_min hκj_ge
          set e_j := κ (j + 1) - (κ j - c₁ * Real.log 2 + τ j -
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j)
          have hrew : κ (j + 1) - κ j + c₁ * Real.log 2 =
              τ j - ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j + e_j := by
            dsimp only [e_j]; ring
          rw [hrew]
          have h1 := abs_add_le (τ j - ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j) e_j
          have h2 := abs_sub (τ j) (((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j)
          have h2l_nn : 0 ≤ ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j := by positivity
          rw [abs_of_nonneg h2l_nn] at h2
          have h2l_le : ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j ≤
              ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ_min :=
            div_le_div_of_nonneg_left (by positivity) hκ_min hκj_ge
          have hrem_le : |e_j| ≤ C_rem / κ_min ^ 2 :=
            (hstep j hj_lt).trans
              (div_le_div_of_nonneg_left hCrem (sq_pos_of_pos hκ_min)
                (pow_le_pow_left₀ hκ_min.le hκj_ge 2))
          linarith
      _ = (∑ j ∈ Finset.range r, |τ j|) +
            (r : ℝ) * (((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ_min + C_rem / κ_min ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ C_τ + (r : ℝ) *
            (((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ_min + C_rem / κ_min ^ 2) := by
          linarith [hτ_sum]
  refine ⟨henv, ?_⟩
  set C_num : ℝ := (C_rem / c₁) +
    (51 / 121 : ℝ) * ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 + C_rem / κ_min + B_step ^ 2)
  have hCnum_nn : 0 ≤ C_num := by dsimp only [C_num]; positivity
  have hJ_step : ∀ j < r,
      |J_inv (j + 1) - J_inv j| ≤
        (51 / 121 : ℝ) * |τ j| / κ_min +
          (C_num / η_step) * (1 / κ (j + 1) - 1 / κ j) := by
    intro j hj
    have hκj_ge := hfloor j hj.le
    have hκj1_ge := hfloor (j + 1) hj
    have hκj_pos : 0 < κ j := lt_of_lt_of_le hκ_min hκj_ge
    have hκj1_pos : 0 < κ (j + 1) := lt_of_lt_of_le hκ_min hκj1_ge
    set u₁ : ℝ := κ j / c₁
    set u₂ : ℝ := κ (j + 1) / c₁
    have hu₁_pos : 0 < u₁ := div_pos hκj_pos hc₁
    have hu₂_pos : 0 < u₂ := div_pos hκj1_pos hc₁
    set e_j : ℝ := κ (j + 1) - (κ j - c₁ * Real.log 2 + τ j -
      ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / κ j)
    have he_bd : |e_j| ≤ C_rem / (κ j) ^ 2 := hstep j hj
    have hJ_id : J_inv (j + 1) - J_inv j =
        e_j / c₁ - (51 / 121 : ℝ) * (τ j / κ j) +
          (51 / 121 : ℝ) *
            ((((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / (κ j) ^ 2) - e_j / κ j) +
          (51 / 121 : ℝ) * ((u₂ - u₁) / u₁ - (Real.log u₂ - Real.log u₁)) := by
      dsimp only [J_inv, downwardStepInvariantWithArtifacts]
      rw [Finset.sum_range_succ]
      push_cast
      change (u₂ + ((j : ℝ) + 1) * Real.log 2 - ((∑ i ∈ Finset.range j, τ i) + τ j) / c₁ -
          (51 / 121 : ℝ) * Real.log u₂) -
        (u₁ + (j : ℝ) * Real.log 2 - (∑ i ∈ Finset.range j, τ i) / c₁ -
          (51 / 121 : ℝ) * Real.log u₁) = _
      have hu_diff : u₂ - u₁ =
          -Real.log 2 + τ j / c₁ - ((51 / 121 : ℝ) * c₁ * Real.log 2) / κ j + e_j / c₁ := by
        dsimp only [u₁, u₂, e_j]
        field_simp [hc₁.ne', hκj_pos.ne']
        ring
      have hu_rat : (u₂ - u₁) / u₁ = (κ (j + 1) - κ j) / κ j := by
        dsimp only [u₁, u₂]
        field_simp [hc₁.ne', hκj_pos.ne']
      have hκ_diff : (κ (j + 1) - κ j) / κ j =
          -(c₁ * Real.log 2) / κ j + τ j / κ j -
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / (κ j) ^ 2 + e_j / κ j := by
        dsimp only [e_j]
        field_simp [hκj_pos.ne']
        ring
      have hlog_part :
          (u₂ + ((j : ℝ) + 1) * Real.log 2 - ((∑ i ∈ Finset.range j, τ i) + τ j) / c₁ -
              (51 / 121 : ℝ) * Real.log u₂) -
            (u₁ + (j : ℝ) * Real.log 2 - (∑ i ∈ Finset.range j, τ i) / c₁ -
              (51 / 121 : ℝ) * Real.log u₁) =
          (u₂ - u₁ + Real.log 2 - τ j / c₁) - (51 / 121 : ℝ) * ((u₂ - u₁) / u₁) +
            (51 / 121 : ℝ) * ((u₂ - u₁) / u₁ - (Real.log u₂ - Real.log u₁)) := by
        ring
      rw [hlog_part]
      have hcancel : (u₂ - u₁ + Real.log 2 - τ j / c₁) - (51 / 121 : ℝ) * ((u₂ - u₁) / u₁) =
          e_j / c₁ - (51 / 121 : ℝ) * (τ j / κ j) +
            (51 / 121 : ℝ) *
              ((((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / (κ j) ^ 2) - e_j / κ j) := by
        rw [hu_rat, hκ_diff, hu_diff]
        ring
      rw [hcancel]
    have hκj_le_sq : κ j * κ (j + 1) ≤ (κ j) ^ 2 := by
      have hle : κ (j + 1) ≤ κ j := by linarith [(hdrop j hj).1]
      nlinarith [hκj_pos]
    have hinv_sq_le : 1 / (κ j) ^ 2 ≤ 1 / (κ j * κ (j + 1)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hκj_pos hκj1_pos) hκj_le_sq
    have hinv_prod_le : 1 / (κ j * κ (j + 1)) ≤ (1 / η_step) * (1 / κ (j + 1) - 1 / κ j) := by
      have hdiff_inv : 1 / κ (j + 1) - 1 / κ j = (κ j - κ (j + 1)) / (κ j * κ (j + 1)) := by
        field_simp [hκj_pos.ne', hκj1_pos.ne']
      rw [hdiff_inv]
      have h1 : η_step / (κ j * κ (j + 1)) ≤ (κ j - κ (j + 1)) / (κ j * κ (j + 1)) :=
        div_le_div_of_nonneg_right (hdrop j hj).1 (mul_pos hκj_pos hκj1_pos).le
      have hm := mul_le_mul_of_nonneg_left h1 (div_pos zero_lt_one hη).le
      have h2 : (1 / η_step) * (η_step / (κ j * κ (j + 1))) = 1 / (κ j * κ (j + 1)) := by
        field_simp [hη.ne', hκj_pos.ne', hκj1_pos.ne']
      linarith
    have hlog_b := log_ratio_linear_sub_bounds hu₁_pos hu₂_pos
    have hu_sq_eq : (u₂ - u₁) ^ 2 / (u₁ * u₂) = (κ (j + 1) - κ j) ^ 2 / (κ j * κ (j + 1)) := by
      dsimp only [u₁, u₂]
      field_simp [hc₁.ne', hκj_pos.ne', hκj1_pos.ne']
    have hdrop_sq : (κ (j + 1) - κ j) ^ 2 ≤ B_step ^ 2 := by
      have habs : |κ (j + 1) - κ j| ≤ B_step := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [(hdrop j hj).1, hη])]
        exact (hdrop j hj).2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have ht_tau : |(51 / 121 : ℝ) * (τ j / κ j)| ≤ (51 / 121 : ℝ) * |τ j| / κ_min := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 51 / 121), abs_div, abs_of_pos hκj_pos,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) hκ_min hκj_ge) (by norm_num)
    have ht_ej1 : |e_j / c₁| ≤ (C_rem / c₁) * (1 / (κ j * κ (j + 1))) := by
      rw [abs_div, abs_of_pos hc₁]
      calc |e_j| / c₁ ≤ (C_rem / (κ j) ^ 2) / c₁ := div_le_div_of_nonneg_right he_bd hc₁.le
        _ = (C_rem / c₁) * (1 / (κ j) ^ 2) := by ring
        _ ≤ (C_rem / c₁) * (1 / (κ j * κ (j + 1))) :=
            mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)
    have ht_ej2 : |e_j / κ j| ≤ (C_rem / κ_min) * (1 / (κ j * κ (j + 1))) := by
      rw [abs_div, abs_of_pos hκj_pos]
      have h1 : |e_j| / κ j ≤ |e_j| / κ_min :=
        div_le_div_of_nonneg_left (abs_nonneg _) hκ_min hκj_ge
      calc |e_j| / κ j ≤ |e_j| / κ_min := h1
        _ ≤ (C_rem / (κ j) ^ 2) / κ_min := div_le_div_of_nonneg_right he_bd hκ_min.le
        _ = (C_rem / κ_min) * (1 / (κ j) ^ 2) := by ring
        _ ≤ (C_rem / κ_min) * (1 / (κ j * κ (j + 1))) :=
            mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)
    have ht_2l : |((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / (κ j) ^ 2| ≤
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) * (1 / (κ j * κ (j + 1))) := by
      rw [abs_of_nonneg (by positivity)]
      calc ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / (κ j) ^ 2
          = ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) * (1 / (κ j) ^ 2) := by ring
        _ ≤ ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) * (1 / (κ j * κ (j + 1))) :=
            mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)
    have ht_log : |(51 / 121 : ℝ) * ((u₂ - u₁) / u₁ - (Real.log u₂ - Real.log u₁))| ≤
        ((51 / 121 : ℝ) * B_step ^ 2) * (1 / (κ j * κ (j + 1))) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 51 / 121), abs_of_nonneg hlog_b.1]
      have hsq_le : (u₂ - u₁) ^ 2 / (u₁ * u₂) ≤ B_step ^ 2 * (1 / (κ j * κ (j + 1))) := by
        rw [hu_sq_eq]
        calc (κ (j + 1) - κ j) ^ 2 / (κ j * κ (j + 1))
            ≤ B_step ^ 2 / (κ j * κ (j + 1)) :=
              div_le_div_of_nonneg_right hdrop_sq (mul_pos hκj_pos hκj1_pos).le
          _ = B_step ^ 2 * (1 / (κ j * κ (j + 1))) := by ring
      calc (51 / 121 : ℝ) * ((u₂ - u₁) / u₁ - (Real.log u₂ - Real.log u₁))
          ≤ (51 / 121 : ℝ) * (B_step ^ 2 * (1 / (κ j * κ (j + 1)))) :=
            mul_le_mul_of_nonneg_left (hlog_b.2.trans hsq_le) (by norm_num)
        _ = ((51 / 121 : ℝ) * B_step ^ 2) * (1 / (κ j * κ (j + 1))) := by ring
    rw [hJ_id]
    set A₁ := e_j / c₁
    set A₂ := -(51 / 121 : ℝ) * (τ j / κ j)
    set A₃ := (51 / 121 : ℝ) *
      ((((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / (κ j) ^ 2) - e_j / κ j)
    set A₄ := (51 / 121 : ℝ) * ((u₂ - u₁) / u₁ - (Real.log u₂ - Real.log u₁))
    have hA₂ : |A₂| ≤ (51 / 121 : ℝ) * |τ j| / κ_min := by
      dsimp only [A₂]; rw [neg_mul, abs_neg]; exact ht_tau
    have hA₃ : |A₃| ≤ ((51 / 121 : ℝ) *
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 + C_rem / κ_min)) *
        (1 / (κ j * κ (j + 1))) := by
      dsimp only [A₃]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 51 / 121)]
      have hsub := abs_sub (((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / (κ j) ^ 2) (e_j / κ j)
      linarith [ht_2l, ht_ej2, hsub]
    have htri := (abs_add_le (A₁ + A₂ + A₃) A₄).trans
      (add_le_add ((abs_add_le (A₁ + A₂) A₃).trans
        (add_le_add (abs_add_le A₁ A₂) le_rfl)) le_rfl)
    have hsum_prod : |A₁| + |A₃| + |A₄| ≤ C_num * (1 / (κ j * κ (j + 1))) := by
      dsimp only [C_num]
      linarith [ht_ej1, hA₃, ht_log]
    have hprod_tele : C_num * (1 / (κ j * κ (j + 1))) ≤
        (C_num / η_step) * (1 / κ (j + 1) - 1 / κ j) := by
      calc C_num * (1 / (κ j * κ (j + 1)))
          ≤ C_num * ((1 / η_step) * (1 / κ (j + 1) - 1 / κ j)) :=
            mul_le_mul_of_nonneg_left hinv_prod_le hCnum_nn
        _ = (C_num / η_step) * (1 / κ (j + 1) - 1 / κ j) := by ring
    have heq_sumA : A₁ - (51 / 121 : ℝ) * (τ j / κ j) + A₃ + A₄ = A₁ + A₂ + A₃ + A₄ := by
      dsimp only [A₂]; ring
    rw [heq_sumA]
    linarith [htri, hA₂, hsum_prod, hprod_tele]
  have htel_J : J_inv r - J_inv 0 = ∑ j ∈ Finset.range r, (J_inv (j + 1) - J_inv j) :=
    (Finset.sum_range_sub J_inv r).symm
  have htel_inv : (∑ j ∈ Finset.range r, (1 / κ (j + 1) - 1 / κ j)) = 1 / κ r - 1 / κ 0 :=
    Finset.sum_range_sub (fun j ↦ 1 / κ j) r
  have hκ0_pos : 0 < κ 0 := lt_of_lt_of_le hκ_min (hfloor 0 (Nat.zero_le r))
  have hinv_r : 1 / κ r - 1 / κ 0 ≤ 1 / κ_min := by
    have h1 : 1 / κ r ≤ 1 / κ_min :=
      div_le_div_of_nonneg_left zero_le_one hκ_min (hfloor r le_rfl)
    have h2 : 0 < 1 / κ 0 := div_pos zero_lt_one hκ0_pos
    linarith
  rw [htel_J]
  calc |∑ j ∈ Finset.range r, (J_inv (j + 1) - J_inv j)|
      ≤ ∑ j ∈ Finset.range r, |J_inv (j + 1) - J_inv j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range r,
          ((51 / 121 : ℝ) * |τ j| / κ_min +
            (C_num / η_step) * (1 / κ (j + 1) - 1 / κ j)) :=
        Finset.sum_le_sum fun j hj ↦ hJ_step j (Finset.mem_range.mp hj)
    _ = ((51 / 121 : ℝ) / κ_min) * (∑ j ∈ Finset.range r, |τ j|) +
          (C_num / η_step) * (1 / κ r - 1 / κ 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · rw [← Finset.mul_sum, htel_inv]
    _ ≤ ((51 / 121 : ℝ) / κ_min) * C_τ + (C_num / η_step) * (1 / κ_min) :=
        add_le_add (mul_le_mul_of_nonneg_left hτ_sum (by positivity))
          (mul_le_mul_of_nonneg_left hinv_r (div_nonneg hCnum_nn hη.le))
    _ = ((51 / 121 : ℝ) * C_τ + C_num / η_step) / κ_min := by ring

/-- **`IST2` (`twoLadder_sharedBase_stiffness_diff_bounds`).**
    Two downward ladders sharing the `r` lower torus step maps (`F_j`, `0 ≤ j < r`) with two-sided
    per-rung derivative sandwich `0 ≤ α_lo j ≤ α_hi j` (`α_lo j * (u - v) ≤ F_j u - F_j v ≤
    α_hi j * (u - v)` for `v ≤ u`): preserves the sign of the top-rung matching shift
    `Δ_0 = κ'_0 - κ_0` across all `r` rungs with exact product factors `∏_{j < r} α_lo j` and
    `∏_{j < r} α_hi j` (bounded above by `exp(∑_{j < r} (α_hi j - 1))`). -/
theorem twoLadder_sharedBase_stiffness_diff_bounds
    (r : ℕ) (F_step : ℕ → ℝ → ℝ) (α_lo α_hi κ κ' : ℕ → ℝ)
    (hα_nn : ∀ j < r, 0 ≤ α_lo j)
    (hα_hi1 : ∀ j < r, 1 ≤ α_hi j)
    (hstep_κ : ∀ j < r, κ (j + 1) = F_step j (κ j))
    (hstep_κ' : ∀ j < r, κ' (j + 1) = F_step j (κ' j))
    (hmono : ∀ j < r, ∀ {v u : ℝ}, v ≤ u →
      α_lo j * (u - v) ≤ F_step j u - F_step j v ∧
      F_step j u - F_step j v ≤ α_hi j * (u - v)) :
    (κ 0 ≤ κ' 0 →
      (∏ j ∈ Finset.range r, α_lo j) * (κ' 0 - κ 0) ≤ κ' r - κ r ∧
      κ' r - κ r ≤ (∏ j ∈ Finset.range r, α_hi j) * (κ' 0 - κ 0)) ∧
    (κ' 0 ≤ κ 0 →
      (∏ j ∈ Finset.range r, α_hi j) * (κ' 0 - κ 0) ≤ κ' r - κ r ∧
      κ' r - κ r ≤ (∏ j ∈ Finset.range r, α_lo j) * (κ' 0 - κ 0)) ∧
    (∏ j ∈ Finset.range r, α_hi j) ≤
      Real.exp (∑ j ∈ Finset.range r, (α_hi j - 1)) := by
  have hpos_branch : ∀ {A B : ℕ → ℝ},
      (∀ j < r, A (j + 1) = F_step j (A j)) →
      (∀ j < r, B (j + 1) = F_step j (B j)) →
      A 0 ≤ B 0 →
      (∏ j ∈ Finset.range r, α_lo j) * (B 0 - A 0) ≤ B r - A r ∧
      B r - A r ≤ (∏ j ∈ Finset.range r, α_hi j) * (B 0 - A 0) := by
    intro A B hA hB h0
    have hind : ∀ k ≤ r,
        A k ≤ B k ∧
        (∏ j ∈ Finset.range k, α_lo j) * (B 0 - A 0) ≤ B k - A k ∧
        B k - A k ≤ (∏ j ∈ Finset.range k, α_hi j) * (B 0 - A 0) := by
      intro k
      induction k with
      | zero => intro _; simp [h0]
      | succ m ih =>
          intro hmr
          have hm_lt : m < r := Nat.lt_of_succ_le hmr
          obtain ⟨hAB_m, hlo_m, hhi_m⟩ := ih hm_lt.le
          obtain ⟨hs_lo, hs_hi⟩ := hmono m hm_lt hAB_m
          rw [hA m hm_lt, hB m hm_lt, Finset.prod_range_succ, Finset.prod_range_succ]
          have hAB_next : F_step m (A m) ≤ F_step m (B m) := by
            have hnn : 0 ≤ α_lo m * (B m - A m) :=
              mul_nonneg (hα_nn m hm_lt) (sub_nonneg.mpr hAB_m)
            linarith
          have hlo_next : ((∏ j ∈ Finset.range m, α_lo j) * α_lo m) * (B 0 - A 0) ≤
              F_step m (B m) - F_step m (A m) := by
            calc ((∏ j ∈ Finset.range m, α_lo j) * α_lo m) * (B 0 - A 0)
                = α_lo m * ((∏ j ∈ Finset.range m, α_lo j) * (B 0 - A 0)) := by ring
              _ ≤ α_lo m * (B m - A m) :=
                  mul_le_mul_of_nonneg_left hlo_m (hα_nn m hm_lt)
              _ ≤ F_step m (B m) - F_step m (A m) := hs_lo
          have hhi_next : F_step m (B m) - F_step m (A m) ≤
              ((∏ j ∈ Finset.range m, α_hi j) * α_hi m) * (B 0 - A 0) := by
            have hαhi_nn : 0 ≤ α_hi m := le_trans zero_le_one (hα_hi1 m hm_lt)
            calc F_step m (B m) - F_step m (A m)
                ≤ α_hi m * (B m - A m) := hs_hi
              _ ≤ α_hi m * ((∏ j ∈ Finset.range m, α_hi j) * (B 0 - A 0)) :=
                  mul_le_mul_of_nonneg_left hhi_m hαhi_nn
              _ = ((∏ j ∈ Finset.range m, α_hi j) * α_hi m) * (B 0 - A 0) := by ring
          exact ⟨hAB_next, hlo_next, hhi_next⟩
    exact (hind r le_rfl).2
  have hexp_prod : ∀ k ≤ r,
      (∏ j ∈ Finset.range k, α_hi j) ≤ Real.exp (∑ j ∈ Finset.range k, (α_hi j - 1)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro hmr
        have hm_lt : m < r := Nat.lt_of_succ_le hmr
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        have h1 : α_hi m ≤ Real.exp (α_hi m - 1) := by
          have h := Real.add_one_le_exp (α_hi m - 1)
          linarith
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, α_hi j :=
          Finset.prod_nonneg fun j hj ↦
            le_trans zero_le_one (hα_hi1 j (lt_trans (Finset.mem_range.mp hj) hm_lt))
        exact mul_le_mul (ih hm_lt.le) h1
          (le_trans zero_le_one (hα_hi1 m hm_lt)) (Real.exp_pos _).le
  refine ⟨fun h0 ↦ hpos_branch hstep_κ hstep_κ' h0, fun h0 ↦ ?_, hexp_prod r le_rfl⟩
  have hrev := hpos_branch hstep_κ' hstep_κ h0
  exact ⟨by linarith [hrev.2], by linarith [hrev.1]⟩

/-! ## Section 3 (`IST3`). Task B2 SWITCH uniqueness of `51 / 121` and twisted-ratio weld -/

/-- **`IST3` (`stepInvariant_and_twoPointMatch_uniquely_force_51_div_121`).**
    Plan §5 Task B2 SWITCH theorem: for every compact connected simple Lie group `(G, L)`,
    `c_AF > 0`, `Λ_YM > 0`, `Λ' > 0`, and nonnegative candidate two-loop coefficient `κ' ≥ 0`,
    if the `twoLoopMatchWeight`-scaled discrepancy between `twoLoopModelRadial c_AF κ' Λ'` and
    `twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM` remains eventually bounded as `r → 0+`,
    then `κ' = twoLoopRatio4D G L` and `κ' = 51 / 121`. -/
theorem stepInvariant_and_twoPointMatch_uniquely_force_51_div_121
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {c_AF Λ_YM Λ' κ' B : ℝ}
    (hc : 0 < c_AF) (hΛ : 0 < Λ_YM) (hΛ' : 0 < Λ') (hκ' : 0 ≤ κ')
    (hbd : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM r *
        |twoLoopModelRadial c_AF κ' Λ' r -
          twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r| ≤ B) :
    κ' = twoLoopRatio4D G L ∧ κ' = 51 / 121 := by
  have heq : κ' = twoLoopRatio4D G L := by
    by_contra hne
    have hdiv := twoLoopMatchWeight_wrongRatio_diverges_foil L hc hΛ hΛ' hκ' hne
    have hgt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        B + 1 ≤ twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM r *
          |twoLoopModelRadial c_AF κ' Λ' r -
            twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r| :=
      hdiv.eventually_ge_atTop (B + 1)
    have hne_bot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hfalse : ∀ᶠ _r : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
      filter_upwards [hbd, hgt] with r hr1 hr2
      linarith
    exact hne_bot.ne (eventually_false_iff_eq_bot.mp hfalse)
  exact ⟨heq, heq.trans (twoLoopRatio4D_eq G L)⟩

/-- **`IST3` (`twoLoopIncrement_matches_periodicTwistRatio_on_ymExpect4D`).**
    Welds `(d2)`'s `caswellJonesDyadicIncrement` and
    `continuum4DShell_twoLoop_coeff_eq_51_div_121_mul_c1_sq`
    directly onto `periodicTwistRatio` on doubled 4D tori via Root 942's
    `log_periodicTwistRatio_twoLoop_matched_and_shifted_bounds`. -/
theorem twoLoopIncrement_matches_periodicTwistRatio_on_ymExpect4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : F.c_R = killingRatio L)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a : ℝ) {b : ℝ} (hb : 0 < b) (z : Fin 4 → G) (S_tw : ℝ → ℝ) {C_3 : ℝ} (hC3 : 0 ≤ C_3)
    (hexp : TwistedStapledTwoLoopExpansionAt F (Nf := Nf) (Nc := Nc)
      a (b + caswellJonesDyadicIncrement F b) b z S_tw C_3) :
    |Real.log (periodicTwistRatio G F.wilsonPlaq (b + caswellJonesDyadicIncrement F b) Nf z /
        periodicTwistRatio G F.wilsonPlaq b Nc z)| ≤
      C_3 / b ^ (2 : ℕ) ∧
    caswellJonesDyadicIncrement F b =
      faithfulOneLoopSlope F * Real.log 2 +
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / b ∧
    0 < caswellJonesDyadicIncrement F b - faithfulOneLoopSlope F * Real.log 2 := by
  have htw := (log_periodicTwistRatio_twoLoop_matched_and_shifted_bounds
    F a (b + caswellJonesDyadicIncrement F b) hb z S_tw hC3 hexp).2 rfl
  have hpos := (caswellJonesDyadicIncrement_pos_and_abelian_foil L F hcR hb).2.1
  exact ⟨htw, rfl, sub_pos.mpr hpos⟩

end

end Aperanton.IntegratedSliceStiffnessTwoLoopStep4D
