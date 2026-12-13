/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
import Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
import Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
import Aperanton.BoxCramerRaoWithMeanCurvature4D
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
import Aperanton.FineFibreGaussianShift4D
import Aperanton.OneLoopBackgroundDetShift4D

/-!
# Integrated-Slice Stiffness Dial Share, Exponential Box Face Decay, and Lattice Mixed Responses

## What this file proves

* Section 1 (`ISD1`):
  `wholeExpModeStiffness`, `fineOnlyModeStiffness`, `hasDerivAt_wholeExpModeStiffness`,
  `hasDerivAt_fineOnlyModeStiffness`, and `cellDialShare4D_eq_one_sixteenth_ne_quarter`.
  Establishes the Gaussian block mode-by-mode dial-share beds of Task B1 (`(d3)`) and Task A4
  SWITCH: under a whole-exponent regional dial of share `s_Θ`, the effective mode stiffness has
  exact `λ`-derivative `s_Θ * (a_ker * μ / (μ + a_ker))` (`ε = 0` at every `κ` and `μ`, within
  `|s_Θ| * μ ^ 2 / a_ker` of `s_Θ * μ`), while under a fine-only dial its derivative is
  `s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2 ≤ s_Θ * μ` (universal mode dilution), with four-dimensional
  single-cell share `1 / 2 ^ 4 = 1 / 16` distinct from `1 / 2 ^ 5 = 1 / 32` and `1 / 4`.
* Section 2 (`ISD2`):
  `faceWeight_ratio_le_of_midpoint_convex` and `virialFaceDefect_abs_le_of_midpoint_convex`.
  Proves the dimension-free exponential face-weight and virial face-defect decay bounds
  (`≤ (4 / r) * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2)` and
  `≤ 16 * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2)`) on `[-r, r] ^ (D + 1)` for every
  `κ`-strongly midpoint-convex potential with boundary asymmetry `M_asym`.
* Section 3 (`ISD3`):
  `quadraticBox1D_stiffness_eq_schur_add_faceTerm`,
  `hasDerivAt_wholeExpQuadraticBox1D_stiffness_dialShare`,
  `evenPotential_oddLinear_oddDial_stiffnessResponse_eq_zero`,
  `twoLoopEffectiveStiffness_dialShare_invSq_le`, and `multiRung_dialShare_product_invSq_bounds`.
  Evaluates the exact finite-box `[-r, r]` marginal stiffness via Root 988's exact virial identity,
  differentiates the finite-box stiffness under the whole-exponent dial with explicit exponential
  and `O(1 / κ ^ 2)` error bounds, proves exact parity vanishing of odd cubic dial terms in Root
  984's `dial_stiffness_response`, proves `O(1 / κ ^ 2)` dial-share accuracy of two-loop effective
  stiffnesses (one-loop shift cancelling identically), and bounds multi-rung `(1 / 16) ^ n`
  dial-share products uniformly across all rung counts `n : ℕ`.
* Section 4 (`ISD4`):
  `oneRung_pinnedBlock_eq_softFibreMean`,
  `oneRung_dialShare_coarseLink_first_and_second_response`, and
  `intraBlock_sixteenCells_pinnedBlock_sum_and_flatShare_one_sixteenth`.
  Identifies the 1-rung `pinnedBlock` (Root 981's zero-dial derivative of `Real.log` of
  `dialledCoarseWeight`) with `softFibreMean` on `ymExpect4D`, welds Root 981 with Root 986 and
  Root 987 to give the exact first and second coarse-link variations of the integrated-slice dial
  derivative on `ymExpect4D`, and proves the 16-cell intra-block `pinnedBlock` decomposition and
  exact `1 / 16` cell share on `ymExpect4D`.

## Domain of the theorems

Section 1 and the last two theorems of Section 3 hold on `ℝ` and `ℕ`. Section 2 and the parity
theorem of Section 3 hold on symmetric boxes `[-r, r] ^ D` (`0 < r`) across all dimensions `D`
(with `D = 0`, i.e. `[-r, r]`, for the 1D finite-box virial theorems). Section 4 holds for every
compact second-countable topological group (`IsCompactConnectedSimpleLieGroup` in its carrier range
for the coarse-link curve derivatives) across four-dimensional periodic tori.
GRADE AT ENTRY (2026-12-09, the desk; root 1010; the text read has the digest
2835881079 72534). THE MODULE ENTERS AS TOOLS AND BEDS OF PART (d3) OF THE RUNG TOOL AND OF
TASK A4'S SWITCH (THE OTHER SESSION AGREES, THE OPERATOR'S RELAY OF 2026-12-09). NO STATEMENT
OF IT IS (d3).

WHAT IT BINDS. The dial derivative of the ladder's free energy and the pinned block
(root 981), the block kernel's stiffness and its cumulant responses (roots 984, 987), the
integration by parts on a box with its faces and the virial identity (roots 988, 989), the
two-loop step coefficient of the regional chart, Wilson's expectation ymExpect4D, the
stapled block kernel and the fibre mean softFibreMean.

WHAT IT PROVES.
(1) ISD1, the Gaussian mode beds (wholeExpModeStiffness, fineOnlyModeStiffness,
    hasDerivAt_wholeExpModeStiffness, hasDerivAt_fineOnlyModeStiffness,
    cellDialShare4D_eq_one_sixteenth_ne_quarter): under a dial of the whole exponent with
    the share s the mode stiffness has the dial derivative s a_ker mu / (mu + a_ker), within
    |s| mu^2 / a_ker of s mu; under a dial of the fine form alone the derivative is
    s mu (a_ker / (a_ker + mu))^2, at most s mu; the share of one cell in four dimensions
    is 1/16.
(2) ISD2 (faceWeight_ratio_le_of_midpoint_convex,
    virialFaceDefect_abs_le_of_midpoint_convex): on the box of radius r in every dimension,
    for a potential that is kappa-strongly midpoint convex, FROM a bound M of its asymmetry
    at the two faces: each face weight over the box integral is at most
    (4 / r) exp(M / 2 - (9/32) kappa r^2), and the virial face defect at most 16 times the
    same exponential.
(3) ISD3 (quadraticBox1D_stiffness_eq_schur_add_faceTerm,
    hasDerivAt_wholeExpQuadraticBox1D_stiffness_dialShare,
    evenPotential_oddLinear_oddDial_stiffnessResponse_eq_zero,
    twoLoopEffectiveStiffness_dialShare_invSq_le,
    multiRung_dialShare_product_invSq_bounds): the marginal stiffness of the quadratic
    potential on a finite interval is the Schur value plus a face term; its derivative
    under the dial of the whole exponent with the errors written out; the response of the
    stiffness to an odd dial at an even potential is zero; the dial share of the two-loop
    effective stiffness is the share within a term of the order 1 / kappa^2; the products
    of the shares along the rungs.
(4) ISD4, on Wilson's measure (oneRung_pinnedBlock_eq_softFibreMean,
    oneRung_dialShare_coarseLink_first_and_second_response,
    intraBlock_sixteenCells_pinnedBlock_sum_and_flatShare_one_sixteenth): the one-rung
    pinned block of an observable is its fibre mean under the stapled kernel; the first and
    the second derivative of the dial derivative of the integrated slice along a curve of
    one coarse link, as covariances and a third cumulant of the fibre pair; the pinned block
    of the sum over the sixteen cells of a block is the sum of the sixteen pinned blocks,
    and for a cell field that is covariant under the translations the mean of one cell is
    1/16 of the mean of the sum, under Wilson's expectation and under the pinned block at
    the sharpness zero.

HOW IT MEETS THE OTHER ROOTS. Part (d3) asks the derivative of the stiffness of the next
rung in a regional dial of the fine weight to be the share times 1 + O(kappa^-2), at the
rung's own sharpness. (1) and (3) are that statement on the Gaussian mode and on the
quadratic interval; (4)'s share 1/16 is at the sharpness zero, where the pinned block is
Wilson's expectation. (4)'s second statement is the form of the first two responses on
the lattice (roots 981, 986, 987 welded): it bounds nothing. The count read from root 961
stays seven; R2 is not moved by this entry.

ITS STRENGTH. (1), (3) and (4) are identities and bounds with no named hypothesis; (2)
takes the bound of the boundary asymmetry as a hypothesis. READ AT THE DESK AT ENTRY: the
statements of (1), (2) and (4) in full, (3) at its header and names, the 4 private
declarations at their names.

THE DOMAIN OF THE THEOREMS. (1) and the last two of (3) on the reals and the naturals; (2)
and the parity statement on symmetric boxes in every dimension; the first two of (3) on an
interval; (4) for every compact second countable group on the four-dimensional tori, its
second statement for a compact connected simple Lie group in its carrier range.

THE CONTROL WORKS: the claim (the mean of the cell field of one cell of SU(2) at beta = 2
equal to 1/4 of the mean of the sum over the sixteen cells, where the module's law gives
1/16) is rejected with a type mismatch at the claim, after the statement with 1/16 is
taken from the module's law. The claim is false when the mean of the cell field is not
zero; that the mean is not zero at beta = 2 is not a statement of the module. The probe
takes instances of the module's statements. The probe's first run (the module absent) is
on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceStiffnessDialShare4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.TwistExcessActionThroughThePinnedBlock4D
open Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.BoxCramerRaoWithMeanCurvature4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D

noncomputable section

/-! ## Section 1 (`ISD1`). Gaussian block mode beds and `4D` `1 / 16` cell share -/

/-- **`ISD1` (`wholeExpModeStiffness`).**
    Gaussian mode marginal stiffness under a whole-exponent regional dial `(κ + λ * s_Θ)` tying
    fine stiffness `(κ + λ * s_Θ) * μ` to kernel sharpness `a_ker * (κ + λ * s_Θ)`. -/
def wholeExpModeStiffness (κ lam s_Θ a_ker μ : ℝ) : ℝ :=
  (κ + lam * s_Θ) * (a_ker * μ / (μ + a_ker))

/-- **`ISD1` (`fineOnlyModeStiffness`).**
    Gaussian mode marginal stiffness when the regional dial acts on the fine quadratic form
    `(κ + λ * s_Θ) * μ` alone at fixed kernel sharpness `a_ker * κ`. -/
def fineOnlyModeStiffness (κ lam s_Θ a_ker μ : ℝ) : ℝ :=
  (a_ker * κ) * ((κ + lam * s_Θ) * μ) / ((κ + lam * s_Θ) * μ + a_ker * κ)

/-- **`ISD1` (`hasDerivAt_wholeExpModeStiffness`).**
    Under the whole-exponent dial, `wholeExpModeStiffness` has exact `λ`-derivative
    `s_Θ * (a_ker * μ / (μ + a_ker))` at every `κ` (`ε = 0`), within `|s_Θ| * μ ^ 2 / a_ker` of
    the smooth-mode share `s_Θ * μ` whenever `0 < a_ker` and `0 ≤ μ`. -/
theorem hasDerivAt_wholeExpModeStiffness
    (κ s_Θ a_ker μ : ℝ) (ha : 0 < a_ker) (hμ : 0 ≤ μ) :
    HasDerivAt (fun lam : ℝ ↦ wholeExpModeStiffness κ lam s_Θ a_ker μ)
        (s_Θ * (a_ker * μ / (μ + a_ker))) 0 ∧
      |s_Θ * (a_ker * μ / (μ + a_ker)) - s_Θ * μ| ≤ |s_Θ| * μ ^ 2 / a_ker := by
  refine ⟨?_, ?_⟩
  · unfold wholeExpModeStiffness
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const s_Θ).const_add κ).mul_const
      (a_ker * μ / (μ + a_ker))
    exact h1.congr_deriv (by ring)
  · have hden_pos : 0 < μ + a_ker := by linarith
    have hdiff : s_Θ * (a_ker * μ / (μ + a_ker)) - s_Θ * μ =
        -(s_Θ * μ ^ 2) / (μ + a_ker) := by
      field_simp [hden_pos.ne']
      ring
    rw [hdiff, neg_div, abs_neg, abs_div, abs_mul, abs_of_pos hden_pos,
      abs_of_nonneg (sq_nonneg μ)]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg s_Θ) (sq_nonneg μ)) ha (by linarith)

/-- **`ISD1` (`hasDerivAt_fineOnlyModeStiffness`).**
    Under the fine-only dial (`0 < κ`, `0 < a_ker`, `0 ≤ μ`), `fineOnlyModeStiffness` has exact
    `λ`-derivative `s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2` at `λ = 0`, bounded above by `s_Θ * μ` at
    every mode whenever `0 ≤ s_Θ` and within `2 * s_Θ * μ ^ 2 / a_ker` of `s_Θ * μ`. -/
theorem hasDerivAt_fineOnlyModeStiffness
    {κ s_Θ a_ker μ : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s_Θ) (ha : 0 < a_ker) (hμ : 0 ≤ μ) :
    HasDerivAt (fun lam : ℝ ↦ fineOnlyModeStiffness κ lam s_Θ a_ker μ)
        (s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2) 0 ∧
      s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2 ≤ s_Θ * μ ∧
      |s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2 - s_Θ * μ| ≤ 2 * s_Θ * μ ^ 2 / a_ker := by
  have hden_pos : 0 < a_ker + μ := by linarith
  have hD0_ne : (κ + (0 : ℝ) * s_Θ) * μ + a_ker * κ ≠ 0 := by nlinarith
  have hlin : HasDerivAt (fun lam : ℝ ↦ (κ + lam * s_Θ) * μ) (s_Θ * μ) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const s_Θ).const_add κ).mul_const μ
    exact h1.congr_deriv (by ring)
  have hnum : HasDerivAt (fun lam : ℝ ↦ (a_ker * κ) * ((κ + lam * s_Θ) * μ))
      ((a_ker * κ) * (s_Θ * μ)) 0 := hlin.const_mul (a_ker * κ)
  have hden : HasDerivAt (fun lam : ℝ ↦ (κ + lam * s_Θ) * μ + a_ker * κ) (s_Θ * μ) 0 :=
    hlin.add_const (a_ker * κ)
  have hder : HasDerivAt (fun lam : ℝ ↦ fineOnlyModeStiffness κ lam s_Θ a_ker μ)
      (s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2) 0 := by
    unfold fineOnlyModeStiffness
    refine (hnum.div hden hD0_ne).congr_deriv ?_
    have hμa_ne : μ + a_ker ≠ 0 := by linarith
    field_simp [hκ.ne', hden_pos.ne', hμa_ne, hD0_ne]
    ring
  have hrat_le1 : (a_ker / (a_ker + μ)) ^ 2 ≤ 1 := by
    have h1 : a_ker / (a_ker + μ) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have h0 : 0 ≤ a_ker / (a_ker + μ) := div_nonneg ha.le hden_pos.le
    nlinarith
  have hup : s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2 ≤ s_Θ * μ :=
    (mul_le_mul_of_nonneg_left hrat_le1 (mul_nonneg hs hμ)).trans_eq (mul_one _)
  refine ⟨hder, hup, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hup)]
  have hsub : s_Θ * μ - s_Θ * μ * (a_ker / (a_ker + μ)) ^ 2 =
      (s_Θ * μ ^ 2 * (2 * a_ker + μ)) / (a_ker + μ) ^ 2 := by
    field_simp [hden_pos.ne']
    ring
  rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hden_pos) ha]
  have hquad : (2 * a_ker + μ) * a_ker ≤ 2 * (a_ker + μ) ^ 2 := by
    nlinarith [sq_nonneg μ, mul_nonneg ha.le hμ]
  have hsm_nn : 0 ≤ s_Θ * μ ^ 2 := mul_nonneg hs (sq_nonneg μ)
  calc s_Θ * μ ^ 2 * (2 * a_ker + μ) * a_ker
      = (s_Θ * μ ^ 2) * ((2 * a_ker + μ) * a_ker) := by ring
    _ ≤ (s_Θ * μ ^ 2) * (2 * (a_ker + μ) ^ 2) := mul_le_mul_of_nonneg_left hquad hsm_nn
    _ = 2 * s_Θ * μ ^ 2 * (a_ker + μ) ^ 2 := by ring

/-- **`ISD1` (`cellDialShare4D_eq_one_sixteenth_ne_quarter`).**
    In `4` spacetime dimensions one fine cell is `1 / 2 ^ 4 = 1 / 16` of a `2 ^ 4` block, strictly
    distinct from the `5D` share `1 / 32` and the forged `1 / 4` control share. -/
theorem cellDialShare4D_eq_one_sixteenth_ne_quarter :
    ((1 : ℝ) / (2 : ℝ) ^ (4 : ℕ)) = 1 / 16 ∧
      ((1 : ℝ) / (2 : ℝ) ^ (5 : ℕ)) = 1 / 32 ∧
      ((1 : ℝ) / (2 : ℝ) ^ (4 : ℕ)) ≠ 1 / 4 := by
  norm_num

/-! ## Section 2 (`ISD2`). Exponential smallness of box face weights and face virial defect -/

private lemma subinterval_le_full_integral {a c d b : ℝ}
    (hac : a ≤ c) (_hcd : c ≤ d) (hdb : d ≤ b)
    {F : ℝ → ℝ} (hF : Continuous F) (hnn : ∀ s : ℝ, 0 ≤ F s) :
    (∫ s in c..d, F s) ≤ ∫ s in a..b, F s := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) a c) (hF.intervalIntegrable (μ := volume) c b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) c d) (hF.intervalIntegrable (μ := volume) d b)
  have hnn1 : 0 ≤ ∫ s in a..c, F s := intervalIntegral.integral_nonneg hac fun s _ ↦ hnn s
  have hnn2 : 0 ≤ ∫ s in d..b, F s := intervalIntegral.integral_nonneg hdb fun s _ ↦ hnn s
  linarith

/-- **`ISD2` (`faceWeight_ratio_le_of_midpoint_convex`).**
    Dimension-free exponential smallness of both box face weights (`x₀ = r` and `x₀ = -r`) on
    `[-r, r] ^ (D + 1)` (`0 < r`, `0 < κ`) for any `κ`-strongly midpoint-convex potential `u` with
    boundary asymmetry bound `M_asym`. -/
theorem faceWeight_ratio_le_of_midpoint_convex
    {r κ M_asym : ℝ} (hr : 0 < r) (hκ : 0 < κ) (D : ℕ)
    {u : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u)
    (hsc : ∀ x x' : Fin (D + 1) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, x' i ∈ Set.Icc (-r) r) →
      u (fun i ↦ (x i + x' i) / 2) ≤
        (u x + u x') / 2 - (κ / 8) * ∑ i : Fin (D + 1), (x i - x' i) ^ 2)
    (hasym_pos : ∀ s ∈ Set.Icc (0 : ℝ) (r / 4), ∀ xs : Fin D → ℝ,
      (∀ i, xs i ∈ Set.Icc (-r) r) →
      u (Fin.cons (2 * s - r) xs) ≤ u (Fin.cons r xs) + M_asym)
    (hasym_neg : ∀ s ∈ Set.Icc (-(r / 4)) (0 : ℝ), ∀ xs : Fin D → ℝ,
      (∀ i, xs i ∈ Set.Icc (-r) r) →
      u (Fin.cons (2 * s + r) xs) ≤ u (Fin.cons (-r) xs) + M_asym) :
    faceWeight D (-r) r u r /
        boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) ≤
      (4 / r) * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2) ∧
    faceWeight D (-r) r u (-r) /
        boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) ≤
      (4 / r) * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2) := by
  have hlt : -r < r := by linarith
  have hZ_pos : 0 < boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) :=
    boxPartition_pos hlt hu
  let F_w : ℝ → ℝ := fun s ↦ faceWeight D (-r) r u s
  have hZ_eq : boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) =
      ∫ s in (-r)..r, F_w s := rfl
  have hFw_cont : Continuous F_w :=
    continuous_boxIterIntegral_parameter D (-r) r
      (F := fun (s : ℝ) (xs : Fin D → ℝ) ↦ Real.exp (-u (Fin.cons s xs)))
      (Real.continuous_exp.comp (hu.comp (continuous_cons_pair D)).neg)
  have hFw_nn : ∀ s : ℝ, 0 ≤ F_w s := fun s ↦
    boxIterIntegral_nonneg_on_box hlt.le D
      (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D s)).neg)
      (fun _ _ ↦ (Real.exp_pos _).le)
  let C_exp : ℝ := Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2)
  refine ⟨?_, ?_⟩
  · have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) (r / 4), F_w r ≤ C_exp * F_w s := by
      intro s hs
      have hmono := boxIterIntegral_mono_on_box hlt.le D
        (f := fun xs : Fin D → ℝ ↦ Real.exp (-u (Fin.cons r xs)))
        (g := fun xs : Fin D → ℝ ↦ C_exp * Real.exp (-u (Fin.cons s xs)))
        (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D r)).neg)
        (continuous_const.mul
          (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D s)).neg))
        (fun xs hxs ↦ ?_)
      · rw [boxIterIntegral_const_mul_left D (-r) r C_exp
          (f := fun xs : Fin D → ℝ ↦ Real.exp (-u (Fin.cons s xs)))
          (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D s)).neg)] at hmono
        exact hmono
      · let x : Fin (D + 1) → ℝ := Fin.cons r xs
        let x' : Fin (D + 1) → ℝ := Fin.cons (2 * s - r) xs
        have hx_in : ∀ k : Fin (D + 1), x k ∈ Set.Icc (-r) r := fun k ↦ by
          refine Fin.cases ?_ (fun i ↦ hxs i) k
          simp only [x, Fin.cons_zero]
          exact ⟨by linarith, le_rfl⟩
        have hx'_in : ∀ k : Fin (D + 1), x' k ∈ Set.Icc (-r) r := fun k ↦ by
          refine Fin.cases ?_ (fun i ↦ hxs i) k
          simp only [x', Fin.cons_zero]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hmid_eq : (fun k : Fin (D + 1) ↦ (x k + x' k) / 2) = Fin.cons s xs := by
          funext k
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · simp only [x, x', Fin.cons_zero]; ring
          · simp only [x, x', Fin.cons_succ]; ring
        have hdist_ge : (9 / 4 : ℝ) * r ^ 2 ≤ ∑ k : Fin (D + 1), (x k - x' k) ^ 2 := by
          have h0 : (x 0 - x' 0) ^ 2 ≤ ∑ k : Fin (D + 1), (x k - x' k) ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k - x' k)) (Finset.mem_univ 0)
          have h0_val : x 0 - x' 0 = 2 * (r - s) := by
            simp only [x, x', Fin.cons_zero]; ring
          have hrs : (3 / 4 : ℝ) * r ≤ r - s := by linarith [hs.2]
          have hsq : ((3 / 2 : ℝ) * r) ^ 2 ≤ (2 * (r - s)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          rw [h0_val] at h0
          linarith [show ((3 / 2 : ℝ) * r) ^ 2 = (9 / 4 : ℝ) * r ^ 2 by ring]
        have hm := hsc x x' hx_in hx'_in
        rw [hmid_eq] at hm
        have ha := hasym_pos s hs xs hxs
        have hu_le : -u (Fin.cons r xs) ≤
            (M_asym / 2 - (9 / 32) * κ * r ^ 2) + (-u (Fin.cons s xs)) := by
          have hκd := mul_le_mul_of_nonneg_left hdist_ge (by positivity : (0 : ℝ) ≤ κ / 8)
          dsimp only [x, x'] at hm
          linarith
        dsimp only [C_exp]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hu_le
    have hint_le := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ r / 4)
      (f := fun _ ↦ F_w r) (g := fun s ↦ C_exp * F_w s)
      (intervalIntegrable_const (μ := volume))
      ((continuous_const.mul hFw_cont).intervalIntegrable (μ := volume) 0 (r / 4))
      hpt_s
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hint_le
    have hsub_Z : (∫ s in (0 : ℝ)..(r / 4), F_w s) ≤
        boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) := by
      rw [hZ_eq]
      exact subinterval_le_full_integral (by linarith) (by linarith) (by linarith) hFw_cont hFw_nn
    have hcomb : (r / 4) * F_w r ≤
        C_exp * boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) :=
      hint_le.trans (mul_le_mul_of_nonneg_left hsub_Z (Real.exp_pos _).le)
    rw [div_le_iff₀ hZ_pos]
    have hr_ne : r ≠ 0 := hr.ne'
    have hmul4 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 / r)
    have hcancel : (4 / r) * ((r / 4) * F_w r) = F_w r := by field_simp [hr_ne]
    rw [hcancel] at hmul4
    linarith [show (4 / r) * (C_exp * boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x))) =
      (4 / r) * C_exp * boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) by ring]
  · have hpt_s : ∀ s ∈ Set.Icc (-(r / 4)) (0 : ℝ), F_w (-r) ≤ C_exp * F_w s := by
      intro s hs
      have hmono := boxIterIntegral_mono_on_box hlt.le D
        (f := fun xs : Fin D → ℝ ↦ Real.exp (-u (Fin.cons (-r) xs)))
        (g := fun xs : Fin D → ℝ ↦ C_exp * Real.exp (-u (Fin.cons s xs)))
        (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D (-r))).neg)
        (continuous_const.mul
          (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D s)).neg))
        (fun xs hxs ↦ ?_)
      · rw [boxIterIntegral_const_mul_left D (-r) r C_exp
          (f := fun xs : Fin D → ℝ ↦ Real.exp (-u (Fin.cons s xs)))
          (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D s)).neg)] at hmono
        exact hmono
      · let x : Fin (D + 1) → ℝ := Fin.cons (-r) xs
        let x' : Fin (D + 1) → ℝ := Fin.cons (2 * s + r) xs
        have hx_in : ∀ k : Fin (D + 1), x k ∈ Set.Icc (-r) r := fun k ↦ by
          refine Fin.cases ?_ (fun i ↦ hxs i) k
          simp only [x, Fin.cons_zero]
          exact ⟨le_rfl, by linarith⟩
        have hx'_in : ∀ k : Fin (D + 1), x' k ∈ Set.Icc (-r) r := fun k ↦ by
          refine Fin.cases ?_ (fun i ↦ hxs i) k
          simp only [x', Fin.cons_zero]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hmid_eq : (fun k : Fin (D + 1) ↦ (x k + x' k) / 2) = Fin.cons s xs := by
          funext k
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · simp only [x, x', Fin.cons_zero]; ring
          · simp only [x, x', Fin.cons_succ]; ring
        have hdist_ge : (9 / 4 : ℝ) * r ^ 2 ≤ ∑ k : Fin (D + 1), (x k - x' k) ^ 2 := by
          have h0 : (x 0 - x' 0) ^ 2 ≤ ∑ k : Fin (D + 1), (x k - x' k) ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k - x' k)) (Finset.mem_univ 0)
          have h0_val : x' 0 - x 0 = 2 * (r + s) := by
            simp only [x, x', Fin.cons_zero]; ring
          have hsq_eq : (x 0 - x' 0) ^ 2 = (x' 0 - x 0) ^ 2 := by ring
          have hrs : (3 / 4 : ℝ) * r ≤ r + s := by linarith [hs.1]
          have hsq : ((3 / 2 : ℝ) * r) ^ 2 ≤ (2 * (r + s)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          rw [hsq_eq, h0_val] at h0
          linarith [show ((3 / 2 : ℝ) * r) ^ 2 = (9 / 4 : ℝ) * r ^ 2 by ring]
        have hm := hsc x x' hx_in hx'_in
        rw [hmid_eq] at hm
        have ha := hasym_neg s hs xs hxs
        have hu_le : -u (Fin.cons (-r) xs) ≤
            (M_asym / 2 - (9 / 32) * κ * r ^ 2) + (-u (Fin.cons s xs)) := by
          have hκd := mul_le_mul_of_nonneg_left hdist_ge (by positivity : (0 : ℝ) ≤ κ / 8)
          dsimp only [x, x'] at hm
          linarith
        dsimp only [C_exp]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hu_le
    have hint_le := intervalIntegral.integral_mono_on (by linarith : -(r / 4) ≤ (0 : ℝ))
      (f := fun _ ↦ F_w (-r)) (g := fun s ↦ C_exp * F_w s)
      (intervalIntegrable_const (μ := volume))
      ((continuous_const.mul hFw_cont).intervalIntegrable (μ := volume) (-(r / 4)) 0) hpt_s
    rw [intervalIntegral.integral_const, zero_sub, neg_neg, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hint_le
    have hsub_Z : (∫ s in (-(r / 4))..(0 : ℝ), F_w s) ≤
        boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) := by
      rw [hZ_eq]
      exact subinterval_le_full_integral (by linarith) (by linarith) (by linarith) hFw_cont hFw_nn
    have hcomb : (r / 4) * F_w (-r) ≤
        C_exp * boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) :=
      hint_le.trans (mul_le_mul_of_nonneg_left hsub_Z (Real.exp_pos _).le)
    rw [div_le_iff₀ hZ_pos]
    have hr_ne : r ≠ 0 := hr.ne'
    have hmul4 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 / r)
    have hcancel : (4 / r) * ((r / 4) * F_w (-r)) = F_w (-r) := by field_simp [hr_ne]
    rw [hcancel] at hmul4
    linarith [show (4 / r) * (C_exp * boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x))) =
      (4 / r) * C_exp * boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) by ring]

/-- **`ISD2` (`virialFaceDefect_abs_le_of_midpoint_convex`).**
    Dimension-free and radius-prefactor-free exponential bound
    `≤ 16 * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2)` on the virial face defect of Roots 988,
    989, and 990 under any `κ`-strongly midpoint-convex potential on `[-r, r] ^ (D + 1)`. -/
theorem virialFaceDefect_abs_le_of_midpoint_convex
    {r κ M_asym : ℝ} (hr : 0 < r) (hκ : 0 < κ) (D : ℕ)
    {u : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u)
    (hsc : ∀ x x' : Fin (D + 1) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, x' i ∈ Set.Icc (-r) r) →
      u (fun i ↦ (x i + x' i) / 2) ≤
        (u x + u x') / 2 - (κ / 8) * ∑ i : Fin (D + 1), (x i - x' i) ^ 2)
    (hasym_pos : ∀ s ∈ Set.Icc (0 : ℝ) (r / 4), ∀ xs : Fin D → ℝ,
      (∀ i, xs i ∈ Set.Icc (-r) r) →
      u (Fin.cons (2 * s - r) xs) ≤ u (Fin.cons r xs) + M_asym)
    (hasym_neg : ∀ s ∈ Set.Icc (-(r / 4)) (0 : ℝ), ∀ xs : Fin D → ℝ,
      (∀ i, xs i ∈ Set.Icc (-r) r) →
      u (Fin.cons (2 * s + r) xs) ≤ u (Fin.cons (-r) xs) + M_asym) :
    let m := boxProbExpect (D + 1) (-r) r u (fun x ↦ x 0)
    |((r - m) * faceWeight D (-r) r u r - (-r - m) * faceWeight D (-r) r u (-r)) /
        boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x))| ≤
      16 * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2) := by
  intro m
  have hlt : -r < r := by linarith
  have hZ_pos : 0 < boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x)) :=
    boxPartition_pos hlt hu
  obtain ⟨hfp, hfm⟩ :=
    faceWeight_ratio_le_of_midpoint_convex hr hκ D hu hsc hasym_pos hasym_neg
  have hm_hi : m ≤ r := by
    have h1 : 0 ≤ boxProbExpect (D + 1) (-r) r u (fun x ↦ r - x 0) :=
      boxProbExpect_nonneg hlt hu (continuous_const.sub (continuous_apply 0))
        (fun x hx ↦ sub_nonneg.mpr (hx 0).2)
    rw [boxProbExpect_sub (φ := fun _ ↦ r) (ψ := fun x ↦ x 0) hu continuous_const
      (continuous_apply 0), boxProbExpect_const hlt hu r] at h1
    dsimp only [m]; linarith
  have hm_lo : -r ≤ m := by
    have h1 : 0 ≤ boxProbExpect (D + 1) (-r) r u (fun x ↦ x 0 - (-r)) :=
      boxProbExpect_nonneg hlt hu ((continuous_apply 0).sub continuous_const)
        (fun x hx ↦ sub_nonneg.mpr (hx 0).1)
    rw [boxProbExpect_sub (φ := fun x ↦ x 0) (ψ := fun _ ↦ -r) hu (continuous_apply 0)
      continuous_const, boxProbExpect_const hlt hu (-r)] at h1
    dsimp only [m]; linarith
  have hW_pos_nn : 0 ≤ faceWeight D (-r) r u r :=
    boxIterIntegral_nonneg_on_box hlt.le D
      (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D r)).neg)
      (fun _ _ ↦ (Real.exp_pos _).le)
  have hW_neg_nn : 0 ≤ faceWeight D (-r) r u (-r) :=
    boxIterIntegral_nonneg_on_box hlt.le D
      (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D (-r))).neg)
      (fun _ _ ↦ (Real.exp_pos _).le)
  let Z := boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-u x))
  have hsplit : ((r - m) * faceWeight D (-r) r u r -
        (-r - m) * faceWeight D (-r) r u (-r)) / Z =
      (r - m) * (faceWeight D (-r) r u r / Z) +
        (r + m) * (faceWeight D (-r) r u (-r) / Z) := by
    dsimp only [Z]; field_simp [hZ_pos.ne']; ring
  rw [hsplit]
  have htri := abs_add_le ((r - m) * (faceWeight D (-r) r u r / Z))
    ((r + m) * (faceWeight D (-r) r u (-r) / Z))
  have h1 : |(r - m) * (faceWeight D (-r) r u r / Z)| ≤
      8 * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2) := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (div_nonneg hW_pos_nn hZ_pos.le))]
    calc (r - m) * (faceWeight D (-r) r u r / Z)
        ≤ (2 * r) * ((4 / r) * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2)) :=
          mul_le_mul (by linarith) hfp (div_nonneg hW_pos_nn hZ_pos.le) (by positivity)
      _ = 8 * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2) := by
          field_simp [hr.ne']; ring
  have h2 : |(r + m) * (faceWeight D (-r) r u (-r) / Z)| ≤
      8 * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2) := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (div_nonneg hW_neg_nn hZ_pos.le))]
    calc (r + m) * (faceWeight D (-r) r u (-r) / Z)
        ≤ (2 * r) * ((4 / r) * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2)) :=
          mul_le_mul (by linarith) hfm (div_nonneg hW_neg_nn hZ_pos.le) (by positivity)
      _ = 8 * Real.exp (M_asym / 2 - (9 / 32) * κ * r ^ 2) := by
          field_simp [hr.ne']; ring
  linarith

/-! ## Section 3 (`ISD3`). Finite-box virial stiffness, parity cancellation, and `(d3)` bounds -/

/-- **`ISD3` (`quadraticBox1D_stiffness_eq_schur_add_faceTerm`).**
    Exact finite-box `[-r, r]` marginal stiffness identity at `y = 0` for the quadratic fibre
    potential `u(x) = (β * (μ + a_ker) / 2) * (x 0) ^ 2` via Root 988's exact virial identity,
    together with its exponential finite-box boundary bound. -/
theorem quadraticBox1D_stiffness_eq_schur_add_faceTerm
    {r β μ a_ker : ℝ} (hr : 0 < r) (hβ : 0 < β) (hμ : 0 ≤ μ) (ha : 0 < a_ker) :
    let u : (Fin 1 → ℝ) → ℝ := fun x ↦ (β * (μ + a_ker) / 2) * (x 0) ^ 2
    let Z := boxIterIntegral 1 (-r) r (fun x ↦ Real.exp (-u x))
    (a_ker * β) - (a_ker * β) ^ 2 *
        (boxProbExpect 1 (-r) r u (fun x ↦ (x 0) ^ 2) -
          boxProbExpect 1 (-r) r u (fun x ↦ x 0) ^ 2) =
      β * (a_ker * μ / (μ + a_ker)) +
        (a_ker ^ 2 * β / (μ + a_ker)) *
          ((2 * r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z) ∧
    |(a_ker * β) - (a_ker * β) ^ 2 *
        (boxProbExpect 1 (-r) r u (fun x ↦ (x 0) ^ 2) -
          boxProbExpect 1 (-r) r u (fun x ↦ x 0) ^ 2) -
      β * (a_ker * μ / (μ + a_ker))| ≤
      (16 * a_ker ^ 2 * β / (μ + a_ker)) * Real.exp (-(9 / 32) * (β * (μ + a_ker)) * r ^ 2) := by
  intro u Z
  have hγ_pos : 0 < μ + a_ker := by linarith
  have hβγ_pos : 0 < β * (μ + a_ker) := mul_pos hβ hγ_pos
  have hu_cont : Continuous u := continuous_const.mul ((continuous_apply 0).pow 2)
  have hm0 : boxProbExpect 1 (-r) r u (fun x ↦ x 0) = 0 :=
    boxProbExpect_even_odd_eq_zero r hu_cont (continuous_apply 0)
      (fun x ↦ by dsimp only [u]; simp only [Pi.neg_apply]; ring)
      (fun x ↦ by simp only [Pi.neg_apply])
  let du : (Fin 1 → ℝ) → ℝ := fun x ↦ β * (μ + a_ker) * x 0
  have hdu_cont : Continuous du := continuous_const.mul (continuous_apply 0)
  have hud : ∀ (x₀ : ℝ) (xs : Fin 0 → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀ := by
    intro x₀ xs
    have heq : (fun s : ℝ ↦ u (Fin.cons s xs)) = fun s ↦ (β * (μ + a_ker) / 2) * s ^ 2 := by
      funext s; simp [u]
    rw [heq]
    have hd := ((hasDerivAt_pow 2 x₀).const_mul (β * (μ + a_ker) / 2))
    refine hd.congr_deriv ?_
    simp only [du, Fin.cons_zero]; ring
  have hvir := boxProbExpect_succ_virial_eq (by linarith : -r ≤ r) 0 hu_cont hdu_cont hud 0
  have hlt : -r < r := by linarith
  have hvir_lhs : boxProbExpect 1 (-r) r u (fun x ↦ 1 - (x 0 - 0) * du x) =
      1 - β * (μ + a_ker) * boxProbExpect 1 (-r) r u (fun x ↦ (x 0) ^ 2) := by
    have heq : (fun x : Fin 1 → ℝ ↦ 1 - (x 0 - 0) * du x) =
        fun x ↦ (1 : ℝ) - (β * (μ + a_ker)) * (x 0) ^ 2 := by
      funext x; dsimp only [du]; ring
    rw [heq, boxProbExpect_sub (φ := fun _ ↦ (1 : ℝ))
      (ψ := fun x ↦ (β * (μ + a_ker)) * (x 0) ^ 2) hu_cont continuous_const
      (continuous_const.mul ((continuous_apply 0).pow 2)),
      boxProbExpect_const hlt hu_cont 1,
      boxProbExpect_const_mul (φ := fun x ↦ (x 0) ^ 2) hu_cont ((continuous_apply 0).pow 2)
        (β * (μ + a_ker))]
  have hfw_pos : faceWeight 0 (-r) r u r = Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2)) := by
    unfold faceWeight boxIterIntegral
    simp [u]
  have hfw_neg : faceWeight 0 (-r) r u (-r) = Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2)) := by
    unfold faceWeight boxIterIntegral
    simp [u]
  rw [hvir_lhs, hfw_pos, hfw_neg] at hvir
  have hZ_pos : 0 < Z := boxPartition_pos hlt hu_cont
  have hx2_eq : boxProbExpect 1 (-r) r u (fun x ↦ (x 0) ^ 2) =
      (1 - (2 * r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z) / (β * (μ + a_ker)) := by
    have h1 : β * (μ + a_ker) * boxProbExpect 1 (-r) r u (fun x ↦ (x 0) ^ 2) =
        1 - (2 * r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z := by
      change 1 - β * (μ + a_ker) * boxProbExpect 1 (-r) r u (fun x ↦ (x 0) ^ 2) =
        ((r - 0) * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2)) -
          (-r - 0) * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z at hvir
      have hnum2 : (r - 0) * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2)) -
          (-r - 0) * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2)) =
        2 * r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2)) := by ring
      rw [hnum2] at hvir
      linarith
    rw [← h1, mul_div_cancel_left₀ _ hβγ_pos.ne']
  have hid : (a_ker * β) - (a_ker * β) ^ 2 *
        (boxProbExpect 1 (-r) r u (fun x ↦ (x 0) ^ 2) -
          boxProbExpect 1 (-r) r u (fun x ↦ x 0) ^ 2) =
      β * (a_ker * μ / (μ + a_ker)) +
        (a_ker ^ 2 * β / (μ + a_ker)) *
          ((2 * r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z) := by
    rw [hm0, hx2_eq]
    field_simp [hβ.ne', hγ_pos.ne', hZ_pos.ne']
    ring
  refine ⟨hid, ?_⟩
  rw [hid, add_sub_cancel_left]
  have hsc_u : ∀ x x' : Fin 1 → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, x' i ∈ Set.Icc (-r) r) →
      u (fun i ↦ (x i + x' i) / 2) ≤
        (u x + u x') / 2 - ((β * (μ + a_ker)) / 8) * ∑ i : Fin 1, (x i - x' i) ^ 2 := by
    intro x x' _ _
    simp only [u, Fin.sum_univ_one]
    exact le_of_eq (by ring)
  have hdef := virialFaceDefect_abs_le_of_midpoint_convex hr hβγ_pos (M_asym := 0) 0 hu_cont hsc_u
    (fun s hs xs _ ↦ by
      simp only [u, Fin.cons_zero, add_zero]
      have hsq : (2 * s - r) ^ 2 ≤ r ^ 2 := by nlinarith [hs.1, hs.2]
      exact mul_le_mul_of_nonneg_left hsq (by positivity))
    (fun s hs xs _ ↦ by
      simp only [u, Fin.cons_zero, add_zero]
      have hsq : (2 * s + r) ^ 2 ≤ (-r) ^ 2 := by nlinarith [hs.1, hs.2]
      exact mul_le_mul_of_nonneg_left hsq (by positivity))
  dsimp only at hdef
  rw [hm0, sub_zero, sub_zero, zero_div, zero_sub, hfw_pos, hfw_neg] at hdef
  have hrew : ((r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2)) -
        -r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z) =
      (2 * r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z := by ring
  rw [hrew] at hdef
  rw [abs_mul, abs_of_pos (div_pos (mul_pos (sq_pos_of_pos ha) hβ) hγ_pos)]
  calc (a_ker ^ 2 * β / (μ + a_ker)) *
          |(2 * r * Real.exp (-((β * (μ + a_ker) / 2) * r ^ 2))) / Z|
      ≤ (a_ker ^ 2 * β / (μ + a_ker)) *
          (16 * Real.exp (-((9 / 32) * (β * (μ + a_ker)) * r ^ 2))) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
    _ = (16 * a_ker ^ 2 * β / (μ + a_ker)) *
          Real.exp (-(9 / 32) * (β * (μ + a_ker)) * r ^ 2) := by
        have he : -((9 / 32) * (β * (μ + a_ker)) * r ^ 2) =
            -(9 / 32) * (β * (μ + a_ker)) * r ^ 2 := by ring
        rw [he]; ring

private lemma cube_div_six_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t ^ 3 / 6 ≤ Real.exp t := by
  have h4 := Real.sum_le_exp_of_nonneg ht 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h4
  norm_num [Nat.factorial] at h4
  have hnn : 0 ≤ 1 + t + t ^ 2 / 2 := by positivity
  linarith

/-- **`ISD3` (`hasDerivAt_wholeExpQuadraticBox1D_stiffness_dialShare`).**
    Exact `λ`-differentiation at `λ = 0` of the finite-box `[-r, r]` marginal stiffness under the
    whole-exponent dial `β(λ) = κ + λ * s_Θ` (`0 < r`, `0 < κ`, `0 ≤ μ`, `0 < a_ker`, `0 ≤ s_Θ`),
    proving both an exponential finite-box discrepancy bound and an explicit `O(1 / κ ^ 2)`
    bound. -/
theorem hasDerivAt_wholeExpQuadraticBox1D_stiffness_dialShare
    {r κ s_Θ μ a_ker : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hs : 0 ≤ s_Θ)
    (hμ : 0 ≤ μ) (ha : 0 < a_ker) :
    let u_lam : ℝ → (Fin 1 → ℝ) → ℝ :=
      fun lam x ↦ (((κ + lam * s_Θ) * (μ + a_ker)) / 2) * (x 0) ^ 2
    let S_box : ℝ → ℝ := fun lam ↦
      (a_ker * (κ + lam * s_Θ)) - (a_ker * (κ + lam * s_Θ)) ^ 2 *
        (boxProbExpect 1 (-r) r (u_lam lam) (fun x ↦ (x 0) ^ 2) -
          boxProbExpect 1 (-r) r (u_lam lam) (fun x ↦ x 0) ^ 2)
    ∃ D_box : ℝ,
      HasDerivAt S_box D_box 0 ∧
      |D_box - s_Θ * (a_ker * μ / (μ + a_ker))| ≤
        s_Θ * (8 * a_ker ^ 2 / (μ + a_ker)) *
          (1 + κ * (μ + a_ker) * r ^ 2 / 2) *
          Real.exp (-(9 / 32) * (κ * (μ + a_ker)) * r ^ 2) ∧
      |D_box - s_Θ * (a_ker * μ / (μ + a_ker))| ≤
        s_Θ * ((48 * a_ker ^ 2 / ((9 / 32 : ℝ) ^ 3 * (μ + a_ker) ^ 3 * r ^ 4)) *
          (1 / (κ * (μ + a_ker) * r ^ 2) + 1 / 2)) / κ ^ 2 := by
  intro u_lam S_box
  set γ := μ + a_ker
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hlt : -r < r := by linarith
  let v_β : ℝ → (Fin 1 → ℝ) → ℝ := fun β x ↦ (β * γ / 2) * (x 0) ^ 2
  let Z_β : ℝ → ℝ := fun β ↦ boxIterIntegral 1 (-r) r (fun x ↦ Real.exp (-v_β β x))
  have hZ0_pos : 0 < Z_β κ :=
    boxPartition_pos hlt (continuous_const.mul ((continuous_apply 0).pow 2))
  have hF'_cont : Continuous
      (fun p : ℝ × (Fin 1 → ℝ) ↦ -((γ / 2) * (p.2 0) ^ 2) * Real.exp (-v_β p.1 p.2)) := by
    have hx0 : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0) :=
      (continuous_apply (0 : Fin 1)).comp continuous_snd
    have hv : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ -v_β p.1 p.2) :=
      (((continuous_fst.mul (continuous_const : Continuous fun _ : ℝ × (Fin 1 → ℝ) ↦ γ)).div_const
        2).mul (hx0.pow 2)).neg
    exact (((continuous_const : Continuous fun _ : ℝ × (Fin 1 → ℝ) ↦ γ / 2).mul
      (hx0.pow 2)).neg).mul (Real.continuous_exp.comp hv)
  have hZ_deriv : HasDerivAt Z_β
      (boxIterIntegral 1 (-r) r
        (fun x ↦ -((γ / 2) * (x 0) ^ 2) * Real.exp (-v_β κ x))) κ :=
    hasDerivAt_boxIterIntegral_param_of_continuous hlt.le 1
      (F := fun β x ↦ Real.exp (-v_β β x))
      (F' := fun β x ↦ -((γ / 2) * (x 0) ^ 2) * Real.exp (-v_β β x))
      (fun β ↦ Real.continuous_exp.comp (continuous_const.mul ((continuous_apply 0).pow 2)).neg)
      hF'_cont
      (fun β x ↦ by
        have h1 : HasDerivAt (fun b : ℝ ↦ -((b * γ / 2) * (x 0) ^ 2))
            (-((γ / 2) * (x 0) ^ 2)) β := by
          have hd := ((((hasDerivAt_id β).mul_const γ).div_const 2).mul_const ((x 0) ^ 2)).neg
          exact hd.congr_deriv (by ring)
        exact (Real.hasDerivAt_exp _).comp β h1 |>.congr_deriv (by dsimp only [v_β]; ring))
      κ
  have hZ_deriv_eq : boxIterIntegral 1 (-r) r
        (fun x ↦ -((γ / 2) * (x 0) ^ 2) * Real.exp (-v_β κ x)) =
      -((γ / 2) * boxProbExpect 1 (-r) r (v_β κ) (fun x ↦ (x 0) ^ 2)) * Z_β κ := by
    unfold boxProbExpect
    dsimp only [Z_β]
    have he : (fun x : Fin 1 → ℝ ↦ -((γ / 2) * (x 0) ^ 2) * Real.exp (-v_β κ x)) =
        fun x ↦ (-(γ / 2)) * ((x 0) ^ 2 * Real.exp (-v_β κ x)) := by funext x; ring
    rw [he, boxIterIntegral_const_mul_left 1 (-r) r (-(γ / 2))
      (f := fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 * Real.exp (-v_β κ x))
      (((continuous_apply 0).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_apply 0).pow 2)).neg))]
    have hZ_ne : boxIterIntegral 1 (-r) r (fun x ↦ Real.exp (-v_β κ x)) ≠ 0 := hZ0_pos.ne'
    field_simp [hZ_ne]
  rw [hZ_deriv_eq] at hZ_deriv
  let E_x2 : ℝ := boxProbExpect 1 (-r) r (v_β κ) (fun x ↦ (x 0) ^ 2)
  let W_r : ℝ := Real.exp (-((κ * γ / 2) * r ^ 2))
  let F_β : ℝ → ℝ := fun β ↦
    β * (a_ker * μ / γ) +
      (2 * r * a_ker ^ 2 / γ) * ((β * Real.exp (-((β * γ / 2) * r ^ 2))) / Z_β β)
  have hnum_d : HasDerivAt (fun β : ℝ ↦ β * Real.exp (-((β * γ / 2) * r ^ 2)))
      (W_r * (1 - κ * (γ / 2) * r ^ 2)) κ := by
    have he : HasDerivAt (fun β : ℝ ↦ Real.exp (-((β * γ / 2) * r ^ 2)))
        (W_r * (-((γ / 2) * r ^ 2))) κ := by
      have h1 : HasDerivAt (fun β : ℝ ↦ -((β * γ / 2) * r ^ 2)) (-((γ / 2) * r ^ 2)) κ :=
        (((((hasDerivAt_id κ).mul_const γ).div_const 2).mul_const (r ^ 2)).neg).congr_deriv
          (by ring)
      exact ((Real.hasDerivAt_exp _).comp κ h1).congr_deriv (by dsimp only [W_r])
    exact ((hasDerivAt_id κ).mul he).congr_deriv (by dsimp only [W_r, id]; ring)
  have hquot_d : HasDerivAt (fun β : ℝ ↦ (β * Real.exp (-((β * γ / 2) * r ^ 2))) / Z_β β)
      ((W_r / Z_β κ) * (1 - κ * (γ / 2) * (r ^ 2 - E_x2))) κ := by
    refine (hnum_d.div hZ_deriv hZ0_pos.ne').congr_deriv ?_
    dsimp only [E_x2, W_r]
    have hZ_ne : Z_β κ ≠ 0 := hZ0_pos.ne'
    calc (W_r * (1 - κ * (γ / 2) * r ^ 2) * Z_β κ -
            κ * Real.exp (-((κ * γ / 2) * r ^ 2)) * (-((γ / 2) * E_x2) * Z_β κ)) / (Z_β κ) ^ 2
        = ((W_r * (1 - κ * (γ / 2) * (r ^ 2 - E_x2))) * Z_β κ) / (Z_β κ * Z_β κ) := by
            dsimp only [W_r]; ring
      _ = (W_r / Z_β κ) * (1 - κ * (γ / 2) * (r ^ 2 - E_x2)) := by
            rw [mul_div_mul_right _ _ hZ_ne, div_mul_eq_mul_div, mul_div_assoc]
  have hF_d : HasDerivAt F_β
      ((a_ker * μ / γ) +
        (2 * r * a_ker ^ 2 / γ) * ((W_r / Z_β κ) * (1 - κ * (γ / 2) * (r ^ 2 - E_x2)))) κ := by
    have h1 := (hasDerivAt_id κ).mul_const (a_ker * μ / γ)
    have h2 := hquot_d.const_mul (2 * r * a_ker ^ 2 / γ)
    exact (h1.add h2).congr_deriv (by ring)
  let β_lam : ℝ → ℝ := fun lam ↦ κ + lam * s_Θ
  have hβ_d : HasDerivAt β_lam s_Θ 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const s_Θ).const_add κ
    exact h1.congr_deriv (by ring)
  have hβ0 : β_lam 0 = κ := by simp [β_lam]
  have hcomp_d : HasDerivAt (F_β ∘ β_lam)
      (s_Θ * ((a_ker * μ / γ) +
        (2 * r * a_ker ^ 2 / γ) * ((W_r / Z_β κ) * (1 - κ * (γ / 2) * (r ^ 2 - E_x2))))) 0 := by
    have hc := HasDerivAt.comp (0 : ℝ) (hβ0.symm ▸ hF_d) hβ_d
    exact hc.congr_deriv (by rw [hβ0]; ring)
  -- Near `lam = 0`, `κ + lam * s_Θ > 0`, so `S_box = F_β ∘ β_lam` on a neighborhood of `0`
  have hev_eq : S_box =ᶠ[𝓝 0] (F_β ∘ β_lam) := by
    have hcont_β : Continuous β_lam := continuous_const.add (continuous_id.mul continuous_const)
    have hpos_nhds : ∀ᶠ lam : ℝ in 𝓝 0, 0 < β_lam lam :=
      (hcont_β.tendsto 0).eventually (Ioi_mem_nhds (by simp [β_lam, hκ]))
    filter_upwards [hpos_nhds] with lam hbl
    have hid := (quadraticBox1D_stiffness_eq_schur_add_faceTerm hr hbl hμ ha).1
    dsimp only [S_box, F_β, β_lam, Function.comp_apply, u_lam, Z_β, v_β, γ]
    convert hid using 2; ring
  let D_box : ℝ := s_Θ * ((a_ker * μ / γ) +
    (2 * r * a_ker ^ 2 / γ) * ((W_r / Z_β κ) * (1 - κ * (γ / 2) * (r ^ 2 - E_x2))))
  have hS_d : HasDerivAt S_box D_box 0 := hcomp_d.congr_of_eventuallyEq hev_eq
  -- Bound `E_x2 ∈ [0, r ^ 2]` and `W_r / Z_β κ ≤ (4 / r) * exp(-(9/32) * κ * γ * r^2)`
  have hu0_c : Continuous (v_β κ) := continuous_const.mul ((continuous_apply 0).pow 2)
  have hEx2_nn : 0 ≤ E_x2 :=
    boxProbExpect_nonneg hlt hu0_c ((continuous_apply 0).pow 2) (fun x _ ↦ sq_nonneg (x 0))
  have hEx2_le : E_x2 ≤ r ^ 2 := by
    have h1 : 0 ≤ boxProbExpect 1 (-r) r (v_β κ) (fun x ↦ r ^ 2 - (x 0) ^ 2) :=
      boxProbExpect_nonneg hlt hu0_c (continuous_const.sub ((continuous_apply 0).pow 2))
        (fun x hx ↦ by
          have h0 := hx 0
          nlinarith [h0.1, h0.2])
    rw [boxProbExpect_sub (φ := fun _ ↦ r ^ 2) (ψ := fun x ↦ (x 0) ^ 2) hu0_c continuous_const
      ((continuous_apply 0).pow 2), boxProbExpect_const hlt hu0_c (r ^ 2)] at h1
    dsimp only [E_x2] at h1 ⊢; linarith
  have habs_fac : |1 - κ * (γ / 2) * (r ^ 2 - E_x2)| ≤ 1 + κ * γ * r ^ 2 / 2 := by
    have hdiff_nn : 0 ≤ r ^ 2 - E_x2 := by linarith
    have hdiff_le : r ^ 2 - E_x2 ≤ r ^ 2 := by linarith
    have hterm_nn : 0 ≤ κ * (γ / 2) * (r ^ 2 - E_x2) := by positivity
    have hterm_le : κ * (γ / 2) * (r ^ 2 - E_x2) ≤ κ * γ * r ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hdiff_le (by positivity : (0 : ℝ) ≤ κ * (γ / 2))
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hsc_0 : ∀ x x' : Fin 1 → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, x' i ∈ Set.Icc (-r) r) →
      v_β κ (fun i ↦ (x i + x' i) / 2) ≤
        (v_β κ x + v_β κ x') / 2 - ((κ * γ) / 8) * ∑ i : Fin 1, (x i - x' i) ^ 2 := by
    intro x x' _ _
    simp only [v_β, Fin.sum_univ_one]
    exact le_of_eq (by ring)
  have hfw_le : W_r / Z_β κ ≤ (4 / r) * Real.exp (-(9 / 32) * (κ * γ) * r ^ 2) := by
    have hf := (faceWeight_ratio_le_of_midpoint_convex hr (mul_pos hκ hγ_pos) (M_asym := 0) 0
      hu0_c hsc_0
      (fun s hs1 xs _ ↦ by
        simp only [v_β, Fin.cons_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hs1.1, hs1.2]) (by positivity))
      (fun s hs1 xs _ ↦ by
        simp only [v_β, Fin.cons_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hs1.1, hs1.2]) (by positivity))).1
    have hfw_eq : faceWeight 0 (-r) r (v_β κ) r = W_r := by
      unfold faceWeight boxIterIntegral; simp [v_β, W_r]
    rw [hfw_eq, zero_div, zero_sub] at hf
    have he : -((9 / 32) * (κ * γ) * r ^ 2) = -(9 / 32) * (κ * γ) * r ^ 2 := by ring
    rwa [← he]
  have hexp_bd : |D_box - s_Θ * (a_ker * μ / γ)| ≤
      s_Θ * (8 * a_ker ^ 2 / γ) * (1 + κ * γ * r ^ 2 / 2) *
        Real.exp (-(9 / 32) * (κ * γ) * r ^ 2) := by
    have hsub : D_box - s_Θ * (a_ker * μ / γ) =
        s_Θ * (2 * r * a_ker ^ 2 / γ) * (W_r / Z_β κ) *
          (1 - κ * (γ / 2) * (r ^ 2 - E_x2)) := by dsimp only [D_box]; ring
    have hW_nn : 0 ≤ W_r / Z_β κ := div_nonneg (Real.exp_pos _).le hZ0_pos.le
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    calc s_Θ * (2 * r * a_ker ^ 2 / γ) * (W_r / Z_β κ) *
            |1 - κ * (γ / 2) * (r ^ 2 - E_x2)|
        ≤ s_Θ * (2 * r * a_ker ^ 2 / γ) *
            ((4 / r) * Real.exp (-(9 / 32) * (κ * γ) * r ^ 2)) *
            (1 + κ * γ * r ^ 2 / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hfw_le (by positivity))
            habs_fac (abs_nonneg _) (by positivity)
      _ = s_Θ * (8 * a_ker ^ 2 / γ) * (1 + κ * γ * r ^ 2 / 2) *
            Real.exp (-(9 / 32) * (κ * γ) * r ^ 2) := by
          field_simp [hr.ne', hγ_pos.ne']; ring
  refine ⟨D_box, hS_d, hexp_bd, hexp_bd.trans ?_⟩
  -- Bound `exp(-t) ≤ 6 / t^3` for `t = (9 / 32) * (κ * γ) * r ^ 2 > 0`
  set t : ℝ := (9 / 32) * (κ * γ) * r ^ 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hexp_inv : Real.exp (-(9 / 32) * (κ * γ) * r ^ 2) ≤ 6 / t ^ 3 := by
    have h1 := cube_div_six_le_exp_of_nonneg ht_pos.le
    have h2 : t ^ 3 * Real.exp (-t) ≤ 6 := by
      have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp h1)
        (Real.exp_pos (-t)).le
      have hc : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [show Real.exp t * 6 * Real.exp (-t) = 6 * (Real.exp t * Real.exp (-t)) by ring, hc]
    have hnt : -(9 / 32) * (κ * γ) * r ^ 2 = -t := by dsimp only [t]; ring
    rw [hnt]
    exact (le_div_iff₀' (pow_pos ht_pos 3)).mpr h2
  calc s_Θ * (8 * a_ker ^ 2 / γ) * (1 + κ * γ * r ^ 2 / 2) *
          Real.exp (-(9 / 32) * (κ * γ) * r ^ 2)
      ≤ s_Θ * (8 * a_ker ^ 2 / γ) * (1 + κ * γ * r ^ 2 / 2) * (6 / t ^ 3) :=
        mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = s_Θ * ((48 * a_ker ^ 2 / ((9 / 32 : ℝ) ^ 3 * γ ^ 3 * r ^ 4)) *
          (1 / (κ * γ * r ^ 2) + 1 / 2)) / κ ^ 2 := by
        dsimp only [t]
        have hr_ne : r ≠ 0 := hr.ne'
        have hκ_ne : κ ≠ 0 := hκ.ne'
        have hγ_ne : γ ≠ 0 := hγ_pos.ne'
        have h9_ne : (9 / 32 : ℝ) ≠ 0 := by norm_num
        field_simp [hr_ne, hκ_ne, hγ_ne, h9_ne]
        ring

/-- **`ISD3` (`evenPotential_oddLinear_oddDial_stiffnessResponse_eq_zero`).**
    Exact parity cancellation in Root 984's `dial_stiffness_response` on symmetric boxes
    `[-r, r] ^ D` (`0 < r`): when the base potential `V` is even and both the block variable `h`
    and the dial perturbation `R` (e.g., cubic action terms) are odd, the dial derivative of
    `α * S - α ^ 2 * Var_{V + λ R}(h)` at `λ = 0` vanishes identically (`= 0`). -/
theorem evenPotential_oddLinear_oddDial_stiffnessResponse_eq_zero
    {r : ℝ} (hr : 0 < r) (D : ℕ)
    {V R h : (Fin D → ℝ) → ℝ}
    (hV : Continuous V) (hR : Continuous R) (hh : Continuous h)
    (hV_even : ∀ x, V (-x) = V x)
    (hR_odd : ∀ x, R (-x) = -R x)
    (hh_odd : ∀ x, h (-x) = -h x)
    (α S : ℝ) :
    HasDerivAt
      (fun lam : ℝ ↦ α * S -
        α ^ 2 * (boxProbExpect D (-r) r (fun x ↦ V x + lam * R x) (fun x ↦ h x ^ 2) -
          boxProbExpect D (-r) r (fun x ↦ V x + lam * R x) h ^ 2))
      0 0 := by
  have hd := dial_stiffness_response (by linarith : -r < r) D hV hR hh α S 0
  have hv0 : (fun x : Fin D → ℝ ↦ V x + (0 : ℝ) * R x) = V := by funext x; simp
  have eh : boxProbExpect D (-r) r V h = 0 :=
    boxProbExpect_even_odd_eq_zero r hV hh hV_even hh_odd
  have eR : boxProbExpect D (-r) r V R = 0 :=
    boxProbExpect_even_odd_eq_zero r hV hR hV_even hR_odd
  have eh2R : boxProbExpect D (-r) r V (fun x ↦ h x ^ 2 * R x) = 0 :=
    boxProbExpect_even_odd_eq_zero r hV ((hh.pow 2).mul hR) hV_even
      (fun x ↦ by rw [hh_odd x, hR_odd x]; ring)
  refine hd.congr_deriv ?_
  rw [hv0, eh, eR, eh2R]
  ring

/-- **`ISD3` (`twoLoopEffectiveStiffness_dialShare_invSq_le`).**
    For any two-loop effective stiffness `K_eff(λ) = (κ + λ * s_Θ) * q₀ - c₁ + c₂ / (κ + λ * s_Θ)`
    (`0 < κ`), the coupling-independent one-loop shift `-c₁` vanishes identically under `d / dλ` at
    `λ = 0`, leaving `s_Θ * q₀ - s_Θ * c₂ / κ ^ 2` within `|s_Θ| * |c₂| / κ ^ 2` of `s_Θ * q₀`. -/
theorem twoLoopEffectiveStiffness_dialShare_invSq_le
    {κ : ℝ} (hκ : 0 < κ) (s_Θ q₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun lam : ℝ ↦ (κ + lam * s_Θ) * q₀ - c₁ + c₂ / (κ + lam * s_Θ))
        (s_Θ * q₀ - s_Θ * c₂ / κ ^ 2) 0 ∧
      |(s_Θ * q₀ - s_Θ * c₂ / κ ^ 2) - s_Θ * q₀| = |s_Θ| * |c₂| / κ ^ 2 := by
  have hlin : HasDerivAt (fun lam : ℝ ↦ κ + lam * s_Θ) s_Θ 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const s_Θ).const_add κ
    exact h1.congr_deriv (by ring)
  have h0_ne : κ + (0 : ℝ) * s_Θ ≠ 0 := by simpa using hκ.ne'
  have h1 := (hlin.mul_const q₀).sub_const c₁
  have h2 := (hasDerivAt_const (0 : ℝ) c₂).div hlin h0_ne
  refine ⟨(h1.add h2).congr_deriv ?_, ?_⟩
  · simp only [zero_mul, add_zero]
    field_simp [hκ.ne']
    ring
  · have hsub : (s_Θ * q₀ - s_Θ * c₂ / κ ^ 2) - s_Θ * q₀ = -(s_Θ * c₂ / κ ^ 2) := by ring
    rw [hsub, abs_neg, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hκ)]

private lemma inv_sq_linear_ladder_sum_le
    {κ_base δ_step : ℝ} (hκ : 0 < κ_base) (hδ : 0 < δ_step)
    (κ : ℕ → ℝ) (hlin : ∀ j : ℕ, κ_base + (j : ℝ) * δ_step ≤ κ j) :
    ∀ n : ℕ, (∑ j ∈ Finset.range n, 1 / (κ j) ^ 2) ≤
      1 / κ_base ^ 2 + 1 / (δ_step * κ_base) := by
  intro n
  cases n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
  | succ m =>
      have hsplit : (∑ j ∈ Finset.range (m + 1), 1 / (κ j) ^ 2) =
          1 / (κ 0) ^ 2 + ∑ k ∈ Finset.range m, 1 / (κ (k + 1)) ^ 2 := by
        rw [Finset.sum_range_succ']
        ring
      rw [hsplit]
      have h0_le : 1 / (κ 0) ^ 2 ≤ 1 / κ_base ^ 2 := by
        have hk0 : κ_base ≤ κ 0 := by simpa using hlin 0
        exact one_div_le_one_div_of_le (sq_pos_of_pos hκ) (pow_le_pow_left₀ hκ.le hk0 2)
      have htel_id : ∀ r : ℕ,
          (∑ k ∈ Finset.range r,
            ((1 / δ_step) * (1 / (κ_base + (k : ℝ) * δ_step) -
              1 / (κ_base + ((k + 1 : ℕ) : ℝ) * δ_step)))) =
          (1 / δ_step) * (1 / κ_base - 1 / (κ_base + (r : ℝ) * δ_step)) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
            rw [Finset.sum_range_succ, ih]
            ring
      have hterm_le : ∀ k ∈ Finset.range m,
          1 / (κ (k + 1)) ^ 2 ≤
            (1 / δ_step) * (1 / (κ_base + (k : ℝ) * δ_step) -
              1 / (κ_base + ((k + 1 : ℕ) : ℝ) * δ_step)) := by
        intro k _
        set a_k : ℝ := κ_base + (k : ℝ) * δ_step
        set b_k : ℝ := κ_base + ((k + 1 : ℕ) : ℝ) * δ_step
        have hak_pos : 0 < a_k := by dsimp only [a_k]; positivity
        have hbk_pos : 0 < b_k := by dsimp only [b_k]; positivity
        have hba : b_k - a_k = δ_step := by dsimp only [a_k, b_k]; push_cast; ring
        have hprod_le : a_k * b_k ≤ (κ (k + 1)) ^ 2 := by
          have hab_le : a_k ≤ b_k := by linarith
          have hbk_κ : b_k ≤ κ (k + 1) := hlin (k + 1)
          calc a_k * b_k ≤ b_k * b_k := mul_le_mul_of_nonneg_right hab_le hbk_pos.le
            _ = b_k ^ 2 := (sq b_k).symm
            _ ≤ (κ (k + 1)) ^ 2 := pow_le_pow_left₀ hbk_pos.le hbk_κ 2
        have h1 : 1 / (κ (k + 1)) ^ 2 ≤ 1 / (a_k * b_k) :=
          one_div_le_one_div_of_le (mul_pos hak_pos hbk_pos) hprod_le
        have h2 : 1 / (a_k * b_k) = (1 / δ_step) * (1 / a_k - 1 / b_k) := by
          rw [← hba]
          field_simp [hak_pos.ne', hbk_pos.ne', (show b_k - a_k ≠ 0 by linarith)]
        exact h1.trans_eq h2
      have htail_le : (∑ k ∈ Finset.range m, 1 / (κ (k + 1)) ^ 2) ≤ 1 / (δ_step * κ_base) := by
        calc (∑ k ∈ Finset.range m, 1 / (κ (k + 1)) ^ 2)
            ≤ ∑ k ∈ Finset.range m,
                ((1 / δ_step) * (1 / (κ_base + (k : ℝ) * δ_step) -
                  1 / (κ_base + ((k + 1 : ℕ) : ℝ) * δ_step))) :=
              Finset.sum_le_sum hterm_le
          _ = (1 / δ_step) * (1 / κ_base - 1 / (κ_base + (m : ℝ) * δ_step)) := htel_id m
          _ ≤ (1 / δ_step) * (1 / κ_base) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hnn : 0 ≤ 1 / (κ_base + (m : ℝ) * δ_step) := by positivity
              linarith
          _ = 1 / (δ_step * κ_base) := by ring
      linarith

/-- **`ISD3` (`multiRung_dialShare_product_invSq_bounds`).**
    Uniform two-sided `(1 / 16) ^ n` product bounds across all rung counts `n : ℕ` whenever the
    running stiffness satisfies `κ_base + j * δ_step ≤ κ j` and per-rung dial-share errors satisfy
    `|ε j| ≤ C_d3 / (κ j) ^ 2` with `C_d3 / κ_base ^ 2 ≤ 1 / 2`. -/
theorem multiRung_dialShare_product_invSq_bounds
    {κ_base δ_step C_d3 : ℝ}
    (hκ : 0 < κ_base) (hδ : 0 < δ_step) (hC : 0 ≤ C_d3)
    (hsmall : C_d3 / κ_base ^ 2 ≤ 1 / 2)
    (κ ε : ℕ → ℝ)
    (hlin : ∀ j : ℕ, κ_base + (j : ℝ) * δ_step ≤ κ j)
    (hε : ∀ j : ℕ, |ε j| ≤ C_d3 / (κ j) ^ 2) (n : ℕ) :
    let E_tot := C_d3 * (1 / κ_base ^ 2 + 1 / (δ_step * κ_base))
    (1 / 16 : ℝ) ^ n * Real.exp (-(2 * E_tot)) ≤
        (∏ j ∈ Finset.range n, ((1 / 16 : ℝ) * (1 + ε j))) ∧
      (∏ j ∈ Finset.range n, ((1 / 16 : ℝ) * (1 + ε j))) ≤
        (1 / 16 : ℝ) ^ n * Real.exp E_tot := by
  intro E_tot
  have hsum_le : (∑ j ∈ Finset.range n, C_d3 / (κ j) ^ 2) ≤ E_tot := by
    have h1 := mul_le_mul_of_nonneg_left (inv_sq_linear_ladder_sum_le hκ hδ κ hlin n) hC
    have heq : C_d3 * (∑ j ∈ Finset.range n, 1 / (κ j) ^ 2) =
        ∑ j ∈ Finset.range n, C_d3 / (κ j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [heq] at h1
  have hprod_fac : (∏ j ∈ Finset.range n, ((1 / 16 : ℝ) * (1 + ε j))) =
      (1 / 16 : ℝ) ^ n * (∏ j ∈ Finset.range n, (1 + ε j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod_fac]
  have hu_half : ∀ j : ℕ, C_d3 / (κ j) ^ 2 ≤ 1 / 2 := fun j ↦ by
    have hkj : κ_base ≤ κ j := by
      have := hlin j
      have : (0 : ℝ) ≤ (j : ℝ) * δ_step := by positivity
      linarith
    exact (div_le_div_of_nonneg_left hC (sq_pos_of_pos hκ)
      (pow_le_pow_left₀ hκ.le hkj 2)).trans hsmall
  have hlo_term : ∀ j ∈ Finset.range n,
      Real.exp (-(2 * (C_d3 / (κ j) ^ 2))) ≤ 1 + ε j := by
    intro j _
    set u := C_d3 / (κ j) ^ 2
    have hu0 : 0 ≤ u := by
      dsimp only [u]
      have h1 := hlin j
      have h2 : (0 : ℝ) ≤ (j : ℝ) * δ_step := by positivity
      have hkj : 0 < κ j := lt_of_lt_of_le hκ (by linarith)
      exact div_nonneg hC (sq_pos_of_pos hkj).le
    have hu12 : u ≤ 1 / 2 := hu_half j
    have hquad : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
    have hexp2 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have hinv : Real.exp (-(2 * u)) ≤ 1 - u := by
      rw [Real.exp_neg]
      have h1 : (Real.exp (2 * u))⁻¹ ≤ (1 + 2 * u)⁻¹ :=
        inv_anti₀ (by linarith) hexp2
      have h2 : (1 + 2 * u)⁻¹ ≤ 1 - u := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]
        exact hquad
      exact h1.trans h2
    have hε_lo : -u ≤ ε j := (abs_le.mp (hε j)).1
    linarith
  have hhi_term : ∀ j ∈ Finset.range n,
      1 + ε j ≤ Real.exp (C_d3 / (κ j) ^ 2) := fun j _ ↦ by
    have hε_hi : ε j ≤ C_d3 / (κ j) ^ 2 := (abs_le.mp (hε j)).2
    exact (by linarith : 1 + ε j ≤ (C_d3 / (κ j) ^ 2) + 1).trans (Real.add_one_le_exp _)
  refine ⟨?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc Real.exp (-(2 * E_tot))
        ≤ Real.exp (-(2 * ∑ j ∈ Finset.range n, C_d3 / (κ j) ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ j ∈ Finset.range n, Real.exp (-(2 * (C_d3 / (κ j) ^ 2))) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∏ j ∈ Finset.range n, (1 + ε j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) hlo_term
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (∏ j ∈ Finset.range n, (1 + ε j))
        ≤ ∏ j ∈ Finset.range n, Real.exp (C_d3 / (κ j) ^ 2) :=
          Finset.prod_le_prod₀
            (fun j hj ↦ (Real.exp_pos _).le.trans (hlo_term j hj)) hhi_term
      _ = Real.exp (∑ j ∈ Finset.range n, C_d3 / (κ j) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp E_tot := Real.exp_le_exp.mpr hsum_le

/-! ## Section 4 (`ISD4`). Lattice integrated-slice dial share on `ymExpect4D` -/

private def oneRungLinkToTrajEquiv (Nc : Fin 4 → ℕ) :
    Link4D (scaleBox4D 1 Nc) ≃ TrajLink4D Nc 1 where
  toFun e := ⟨⟨0, Nat.zero_lt_one⟩, e⟩
  invFun q := by
    rcases q with ⟨⟨k, hk⟩, e⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact e
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨⟨k, hk⟩, e⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rfl

/-- **`ISD4` (`oneRung_pinnedBlock_eq_softFibreMean`).**
    For a 1-rung ladder (`r = 1`), `pinnedBlock` (Root 981's `τ = 0` dial derivative of
    `Real.log (dialledCoarseWeight ...)`) equals `softFibreMean` on `ymExpect4D` weighted by
    `stapledBlockKer G s (aSeq 0)`. -/
theorem oneRung_pinnedBlock_eq_softFibreMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (φ : (Link4D (scaleBox4D 1 Nc) → G) → ℝ) (V : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc 1 φ V =
      softFibreMean G s β
        (fun U : Link4D (scaleBox4D 1 Nc) → G ↦
          stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0) U V)
        φ := by
  let eqv := oneRungLinkToTrajEquiv Nc
  let me : (Link4D (scaleBox4D 1 Nc) → G) ≃ᵐ (TrajLink4D Nc 1 → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) eqv
  have hmp : MeasurePreserving me (linkHaar4D G (scaleBox4D 1 Nc)) (trajHaar4D G Nc 1) := by
    unfold linkHaar4D trajHaar4D
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) eqv
  have htop : ∀ U : Link4D (scaleBox4D 1 Nc) → G, trajTopConfig V (me U) = U := fun U ↦ by
    funext e
    change Equiv.piCongrLeft (fun _ ↦ G) eqv U (eqv e) = U e
    exact Equiv.piCongrLeft_apply_apply _ _ _ _
  have hboltz : ∀ U : Link4D (scaleBox4D 1 Nc) → G,
      iterTrajBoltzmann G s aSeq β Nc 1 V (me U) =
        wilsonBoltzmann4D s β U *
          stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0) U V := fun U ↦ by
    unfold iterTrajBoltzmann
    rw [htop U, Fin.prod_univ_one]
    dsimp only [Fin.val_zero]
    have h1 : trajLevelConfig V (me U) 1 (Nat.le_refl 1) = trajTopConfig V (me U) := rfl
    have h0 : trajLevelConfig V (me U) 0 (Nat.zero_le 1) = V := rfl
    rw [h1, h0, htop U]
    rfl
  have hnum := (hmp.integral_comp'
    (fun ω : TrajLink4D Nc 1 → G ↦
      iterTrajBoltzmann G s aSeq β Nc 1 V ω * φ (trajTopConfig V ω))).symm
  have hden := (hmp.integral_comp'
    (fun ω : TrajLink4D Nc 1 → G ↦ iterTrajBoltzmann G s aSeq β Nc 1 V ω)).symm
  unfold pinnedBlock iterTrajExpect iterTrajPartition softFibreMean ymExpect4D
  rw [hnum, hden]
  have hnum_rw : (∫ U : Link4D (scaleBox4D 1 Nc) → G,
        iterTrajBoltzmann G s aSeq β Nc 1 V (me U) * φ (trajTopConfig V (me U))
        ∂(linkHaar4D G (scaleBox4D 1 Nc))) =
      ∫ U : Link4D (scaleBox4D 1 Nc) → G,
        wilsonBoltzmann4D s β U *
          (stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0) U V * φ U)
        ∂(linkHaar4D G (scaleBox4D 1 Nc)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      dsimp only [Function.comp_apply]
      rw [hboltz U, htop U]; ring)
  have hden_rw : (∫ U : Link4D (scaleBox4D 1 Nc) → G,
        iterTrajBoltzmann G s aSeq β Nc 1 V (me U) ∂(linkHaar4D G (scaleBox4D 1 Nc))) =
      ∫ U : Link4D (scaleBox4D 1 Nc) → G,
        wilsonBoltzmann4D s β U *
          stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0) U V
        ∂(linkHaar4D G (scaleBox4D 1 Nc)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      dsimp only [Function.comp_apply]
      exact hboltz U)
  rw [hnum_rw, hden_rw]
  have hZ_ne : wilsonPartition4D G s β (scaleBox4D 1 Nc) ≠ 0 :=
    (wilsonPartition4D_pos G hs β (scaleBox4D 1 Nc)).ne'
  rw [div_div_div_cancel_right₀ hZ_ne]

set_option maxHeartbeats 800000 in
-- 1-rung `pinnedBlock` and `softFibreMean` mixed coarse-link responses
/-- **`ISD4` (`oneRung_dialShare_coarseLink_first_and_second_response`).**
    Welds Root 981 (`hasDerivAt_log_dialledCoarseWeight_zero`),
    `oneRung_pinnedBlock_eq_softFibreMean`, Root 986 (`FMR1`), and Root 987 (`FSR2`) on
    `ymExpect4D` to give the exact `τ = 0` dial derivative and its first and second coarse-link
    variations along `coarseCurve L ℓ₀ V X`. -/
theorem oneRung_dialShare_coarseLink_first_and_second_response
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (aSeq : ℕ → ℝ) (β : ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {φ : (Link4D (scaleBox4D 1 Nc) → carrierRange L) → ℝ}
    (hφ : Continuous φ) {Cφ : ℝ} (hCφ : ∀ U, |φ U| ≤ Cφ) (t : ℝ) :
    let a := aSeq 0
    let κ_t : (Link4D (scaleBox4D 1 Nc) → carrierRange L) → ℝ := fun U ↦
      (1 : ℝ) * stapledBlockKer (carrierRange L) (Nf := scaleBox4D 1 Nc) (Nc := Nc)
        (matrixPlaq L) a U (coarseCurve L ℓ₀ V X t)
    let p₁ := stapledFibrePair L (Nf := scaleBox4D 1 Nc) ℓ₀ V X (X.1 * 1) t
    let p₂ := stapledFibrePair L (Nf := scaleBox4D 1 Nc) ℓ₀ V X (X.1 * (X.1 * 1)) t
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (dialledCoarseWeight (matrixPlaq L) aSeq β Nc 1 φ τ
        (coarseCurve L ℓ₀ V X t)))
      (pinnedBlock (matrixPlaq L) aSeq β Nc 1 φ (coarseCurve L ℓ₀ V X t)) 0 ∧
    HasDerivAt
      (fun σ : ℝ ↦ pinnedBlock (matrixPlaq L) aSeq β Nc 1 φ (coarseCurve L ℓ₀ V X σ))
      (a * (softFibreMean (carrierRange L) (matrixPlaq L) β κ_t (fun U ↦ φ U * p₁ U) -
        softFibreMean (carrierRange L) (matrixPlaq L) β κ_t φ *
          softFibreMean (carrierRange L) (matrixPlaq L) β κ_t p₁)) t ∧
    HasDerivAt
      (fun σ : ℝ ↦
        let κ_s : (Link4D (scaleBox4D 1 Nc) → carrierRange L) → ℝ := fun U ↦
          (1 : ℝ) * stapledBlockKer (carrierRange L) (Nf := scaleBox4D 1 Nc) (Nc := Nc)
            (matrixPlaq L) a U (coarseCurve L ℓ₀ V X σ)
        let p_s := stapledFibrePair L (Nf := scaleBox4D 1 Nc) ℓ₀ V X (X.1 * 1) σ
        a * (softFibreMean (carrierRange L) (matrixPlaq L) β κ_s (fun U ↦ φ U * p_s U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β κ_s φ *
            softFibreMean (carrierRange L) (matrixPlaq L) β κ_s p_s))
      (a * (softFibreMean (carrierRange L) (matrixPlaq L) β κ_t (fun U ↦ φ U * p₂ U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β κ_t φ *
            softFibreMean (carrierRange L) (matrixPlaq L) β κ_t p₂) +
        a ^ 2 * (softFibreMean (carrierRange L) (matrixPlaq L) β κ_t
            (fun U ↦ φ U * p₁ U * p₁ U) -
          2 * softFibreMean (carrierRange L) (matrixPlaq L) β κ_t (fun U ↦ φ U * p₁ U) *
            softFibreMean (carrierRange L) (matrixPlaq L) β κ_t p₁ -
          softFibreMean (carrierRange L) (matrixPlaq L) β κ_t φ *
            softFibreMean (carrierRange L) (matrixPlaq L) β κ_t (fun U ↦ p₁ U * p₁ U) +
          2 * softFibreMean (carrierRange L) (matrixPlaq L) β κ_t φ *
            softFibreMean (carrierRange L) (matrixPlaq L) β κ_t p₁ ^ 2)) t := by
  intro a κ_t p₁ p₂
  have hs := continuous_matrixPlaq L
  have h1 := hasDerivAt_log_dialledCoarseWeight_zero hs aSeq β Nc 1 hφ (coarseCurve L ℓ₀ V X t)
  have hfmr := hasDerivAt_softFibreMean_weighted_stapled_observable L
    (Nf := scaleBox4D 1 Nc) (Nc := Nc) a β
    (ω := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_lt_one) ℓ₀ V X hφ t
  have hpin_eq : (fun σ : ℝ ↦
        pinnedBlock (matrixPlaq L) aSeq β Nc 1 φ (coarseCurve L ℓ₀ V X σ)) =
      fun σ : ℝ ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ (1 : ℝ) * stapledBlockKer (carrierRange L) (Nf := scaleBox4D 1 Nc) (Nc := Nc)
          (matrixPlaq L) a U (coarseCurve L ℓ₀ V X σ)) φ := by
    funext σ
    rw [oneRung_pinnedBlock_eq_softFibreMean hs aSeq β Nc φ (coarseCurve L ℓ₀ V X σ)]
    congr 1; funext U; simp [a]
  rw [hpin_eq]
  have hfsr0 := hasDerivAt_softFibreMean_weighted_stapled_response L
    (Nf := scaleBox4D 1 Nc) (Nc := Nc) a β
    (ω := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_lt_one) ℓ₀ V X hφ hCφ t
  have hcw : ∀ σ : ℝ,
      curveFibreWeight L (Nf := scaleBox4D 1 Nc) a (fun _ ↦ (1 : ℝ)) ℓ₀ V X σ =
        fun U ↦ (1 : ℝ) * stapledBlockKer (carrierRange L) (Nf := scaleBox4D 1 Nc) (Nc := Nc)
          (matrixPlaq L) a U (coarseCurve L ℓ₀ V X σ) :=
    fun σ ↦ curveFibreWeight_eq L (Nf := scaleBox4D 1 Nc) a (fun _ ↦ (1 : ℝ)) ℓ₀ V X σ
  simp only [hcw] at hfsr0
  exact ⟨h1, hfmr, hfsr0⟩

/-- **`ISD4` (`intraBlock_sixteenCells_pinnedBlock_sum_and_flatShare_one_sixteenth`).**
    For any translation-covariant fine-site observable `ψ` on `Nf = scaleBox4D 1 Nc` (such as
    `plaqCubeCellField`), summing `pinnedBlock` across the `16` fine sites `blockSite4D z₀ η`
    (`η : Fin 4 → Bool`) inside block `z₀` equals `pinnedBlock` of the block sum at every coarse
    field `V`, and under `ymExpect4D` (as well as `pinnedBlock` at sharpness `0`) every single
    cell carries exact share `1 / 16` of the block sum. -/
theorem intraBlock_sixteenCells_pinnedBlock_sum_and_flatShare_one_sixteenth
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc)
    {ψ : Site4D (scaleBox4D 1 Nc) → (Link4D (scaleBox4D 1 Nc) → G) → ℝ}
    (hψ_cont : ∀ x, Continuous (ψ x))
    (hψ_shift : ∀ (x u : Site4D (scaleBox4D 1 Nc)) (U : Link4D (scaleBox4D 1 Nc) → G),
      ψ (x + u) (shiftConfig u U) = ψ x U)
    (V : Link4D Nc → G) (ξ : Fin 4 → Bool) :
    pinnedBlock s aSeq β Nc 1
        (fun U ↦ ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) V =
      (∑ η : Fin 4 → Bool,
        pinnedBlock s aSeq β Nc 1 (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η)) V) ∧
    ymExpect4D G s β (scaleBox4D 1 Nc) (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ ξ)) =
      (1 / 16 : ℝ) * ymExpect4D G s β (scaleBox4D 1 Nc)
        (fun U ↦ ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) ∧
    pinnedBlock s (fun _ ↦ 0) β Nc 1 (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ ξ)) V =
      (1 / 16 : ℝ) * pinnedBlock s (fun _ ↦ 0) β Nc 1
        (fun U ↦ ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) V := by
  have hsum_cont : Continuous
      (fun U : Link4D (scaleBox4D 1 Nc) → G ↦
        ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) :=
    continuous_finsetSum _ fun η _ ↦ hψ_cont _
  have hpin_sum : pinnedBlock s aSeq β Nc 1
        (fun U ↦ ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) V =
      ∑ η : Fin 4 → Bool,
        pinnedBlock s aSeq β Nc 1 (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η)) V := by
    have : IsProbabilityMeasure (trajHaar4D G Nc 1) := by unfold trajHaar4D; infer_instance
    have hB := continuous_iterTrajBoltzmann G hs aSeq β Nc 1 V
    have htop := continuous_trajTopConfig G (Nc := Nc) (r := 1) V
    unfold pinnedBlock iterTrajExpect
    rw [← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum Finset.univ fun η _ ↦
      (hB.mul ((hψ_cont _).comp htop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hym_all_eq : ∀ η : Fin 4 → Bool,
      ymExpect4D G s β (scaleBox4D 1 Nc) (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η)) =
        ymExpect4D G s β (scaleBox4D 1 Nc) (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ ξ)) := by
    intro η
    set x := blockSite4D (Nf := scaleBox4D 1 Nc) z₀ ξ
    set y := blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η
    let u : Site4D (scaleBox4D 1 Nc) := y - x
    have hxu : x + u = y := add_sub_cancel x y
    rw [← Peristrophe.ymExpect4D_shiftConfig (G := G) (N := scaleBox4D 1 Nc) s β u (ψ y)]
    congr 1
    funext U
    rw [← hxu, hψ_shift x u U]
  have hym_sum : ymExpect4D G s β (scaleBox4D 1 Nc)
        (fun U ↦ ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) =
      16 * ymExpect4D G s β (scaleBox4D 1 Nc)
        (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ ξ)) := by
    unfold ymExpect4D at hym_all_eq ⊢
    have hW := continuous_wilsonBoltzmann4D G (N := scaleBox4D 1 Nc) hs β
    have hint_sum : (∫ U : Link4D (scaleBox4D 1 Nc) → G,
          wilsonBoltzmann4D s β U *
            (∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U)
          ∂(linkHaar4D G (scaleBox4D 1 Nc))) =
        ∑ η : Fin 4 → Bool,
          ∫ U : Link4D (scaleBox4D 1 Nc) → G,
            wilsonBoltzmann4D s β U * ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U
          ∂(linkHaar4D G (scaleBox4D 1 Nc)) := by
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum Finset.univ fun η _ ↦
        (hW.mul (hψ_cont _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hint_sum, Finset.sum_div]
    simp_rw [hym_all_eq, Finset.sum_const, Finset.card_univ]
    have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
    rw [h16, nsmul_eq_mul]
    norm_num
  have hym_share : ymExpect4D G s β (scaleBox4D 1 Nc)
        (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ ξ)) =
      (1 / 16 : ℝ) * ymExpect4D G s β (scaleBox4D 1 Nc)
        (fun U ↦ ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) := by
    rw [hym_sum]; ring
  have hpin0 : pinnedBlock s (fun _ ↦ 0) β Nc 1
        (ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ ξ)) V =
      (1 / 16 : ℝ) * pinnedBlock s (fun _ ↦ 0) β Nc 1
        (fun U ↦ ∑ η : Fin 4 → Bool, ψ (blockSite4D (Nf := scaleBox4D 1 Nc) z₀ η) U) V := by
    rw [pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc 0 (hψ_cont _) V,
      pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc 0 hsum_cont V,
      hym_share]
  exact ⟨hpin_sum, hym_share, hpin0⟩

end

end Aperanton.IntegratedSliceStiffnessDialShare4D
