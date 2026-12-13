/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
import Aperanton.BoxCramerRaoWithMeanCurvature4D
import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
import Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D
import Aperanton.IntegratedSliceLiftFormulaInEveryDirectionKernelFree4D
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
import Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Integrated-Slice Stiffness Form on Smooth Modes and Multi-Coordinate Cubic Remainder

## What this file proves

1. **Multi-coordinate directional third-cumulant identity, Gaussian-bed cancellation, sub-Gaussian
   fourth-moment ceiling, and `O(kappa)` third-variation bound (`ISFC1`:
   `linObs`, `dirBoxFaceTerm`, `dir_boxProbExpect_centredCube_mul_eq`,
   `dir_boxProbExpect_gaussianBed_anharmonicCov_eq_zero`,
   `dir_boxProbExpect_centredCube_mul_sq_le`,
   `subgaussian_boxProbExpect_fourthMoment_le`, and
   `linearBlockKernel_third_variation_abs_le_kappa`)**:
   Extends Root 992's first-coordinate third-cumulant identity to arbitrary dimension `D`, any
   linear observable `linObs ell x = sum_i ell_i x_i`, and any solver direction `w : Fin D -> R`
   via Root 991's `boxProbExpect_dir_ibp`: `(b - a) * kappa_w * E[(h - m) ^ 3]` equals
   `-(b - a) * Cov((h - m) ^ 2, d_w u - kappa_w * h)` plus the explicit directional face defect
   `Var(h) * S_0(w) - S_2(w)`. On any multi-dimensional quadratic potential (`rho = 0`, the
   Gaussian bed) with `H w = kappa_w * ell`, the anharmonic force is constant and its covariance
   vanishes identically (`= 0`). Combines Cauchy-Schwarz with the gauge-form Maurey sub-Gaussian
   fourth-moment bound `E[(f - E[f]) ^ 4] <= 48 * exp 1 * V_f ^ 2` (`V_f = C_lip / kappa`) to
   bound Root 984's third variation `G'''` at `alpha = a_ker * kappa` by
   `a_ker ^ 3 * (sqrt (48 * exp 1) * C_lip * sqrt V_anh) * kappa` plus the box face term.

2. **Four-dimensional lattice Maxwell smooth-mode `O(k ^ 4)` Schur form comparison (`ISFC2`:
   `latticeMaxwellModeEigenvalue4D`, `schurModeForm4D`,
   `latticeMaxwellModeEigenvalue4D_sub_normSq_le_quartic`,
   `schurModeForm4D_sub_maxwell_and_continuum_le_quartic`, and
   `iterBlockSchurForm4D_gauge_zero_and_twoSided_curl`)**:
   Proves that the `4D` lattice Maxwell mode dispersion `sum_mu (2 * sin(k_mu / 2)) ^ 2` lies in
   `[0, |k| ^ 2]` within `(1 / 12) * |k| ^ 4` of `|k| ^ 2`, that the integrated-slice Schur mode
   form `(a_ker * lam) / (a_ker + lam)` agrees with the lattice Maxwell dispersion within
   `(1 / a_ker) * |k| ^ 4` and with `|k| ^ 2` within `(1 / a_ker + 1 / 12) * |k| ^ 4` (vanishing
   at `k = 0`), and packages `iterBlockSchurForm4D`'s exact coarse gauge-gradient vanishing and
   two-sided coarse-curl equivalence.

3. **Regional chart fourth-moment bound at `kappaStapledChart` and `4D` lattice `ymExpect4D`
   contact stiffness weld (`ISFC3`:
   `regStapledChart_subgaussian_fourthMoment_invBetaSq_le` and
   `twoRung_integratedSlice_contactStiffness_le_on_ymExpect4D`)**:
   Binds Root 852's `regStapledChartNegLogDensity` (`kappaStapledChart L a_ker beta`) to prove the
   `O(1 / beta ^ 2)` fourth centred moment bound for every Lipschitz linear non-tree block
   variable on clean regional chart boxes, and binds `ymExpect4D` and `twoRungCoarseWeight` via
   Root 979's two-rung integrated-slice second-variation contact bound.

## Hypotheses and domain

Every theorem in this file has zero custom hypothesis wrappers (`0` `...Hyp` inputs). Section 1
holds in every dimension `D` on every box `[a, b] ^ D` (`a < b`). Section 2 holds across all
four-dimensional wavevectors `k : Fin 4 -> R`, `a_ker > 0`, and real normed spaces on doubled `4D`
boxes. Section 3 holds for every compact connected simple Lie group `(G, L)` on `4D` periodic tori.
GRADE AT ENTRY (2026-12-09, the desk; root 1011; the text read has the digest
2967469662 60801). THE MODULE ENTERS AS TOOLS AND BEDS OF PART (d1) OF THE RUNG TOOL (THE
OTHER SESSION AGREES, THE OPERATOR'S RELAY OF 2026-12-09). NO STATEMENT OF IT IS (d1): THE
FORM IT COMPARES WITH THE LATTICE MAXWELL FORM IS THE SCHUR FORM OF THE GAUSSIAN BLOCK.

WHAT IT BINDS. The integration by parts on a box in every direction with its faces
(roots 989, 991), the third cumulant of the block variable as a dial response (roots 984,
992), the block kernel's potential blockKernelPotential, the iterated Schur form
iterBlockSchurForm4D, the chart density regStapledChartNegLogDensity with its constant
kappaStapledChart (root 852), the two-rung coarse weight and the contact bound of the
second variation of the integrated slice (root 979), Wilson's expectation ymExpect4D.

WHAT IT PROVES.
(1) ISFC1 (linObs, dirBoxFaceTerm, dir_boxProbExpect_centredCube_mul_eq,
    dir_boxProbExpect_gaussianBed_anharmonicCov_eq_zero,
    dir_boxProbExpect_centredCube_mul_sq_le, subgaussian_boxProbExpect_fourthMoment_le,
    linearBlockKernel_third_variation_abs_le_kappa): on a box in every dimension, for a
    linear observable h and a direction w, (b - a) kappa_w times the third centred moment
    of h is minus (b - a) times the covariance of the centred square with the anharmonic
    force d_w u - kappa_w h, plus a face term; on a quadratic potential that covariance is
    zero; the fourth centred moment of a Lipschitz variable under a strongly midpoint
    convex potential is at most 48 e V^2; THE THIRD VARIATION OF THE BLOCK KERNEL'S FREE
    ENERGY at the sharpness a_ker kappa is at most
    a_ker^3 sqrt(48 e) C_lip sqrt(V_anh) kappa plus the face term, FROM the strong midpoint
    convexity of the block kernel's potential, the Lipschitz bound of the observable in the
    fibre form, and a bound V_anh of the variance of the anharmonic force.
(2) ISFC2 (latticeMaxwellModeEigenvalue4D, schurModeForm4D,
    latticeMaxwellModeEigenvalue4D_sub_normSq_le_quartic,
    schurModeForm4D_sub_maxwell_and_continuum_le_quartic,
    iterBlockSchurForm4D_gauge_zero_and_twoSided_curl): the lattice Maxwell eigenvalue
    lam(k), the sum of (2 sin(k_mu / 2))^2, is in [0, |k|^2] and within |k|^4 / 12 of
    |k|^2; the Schur mode form a_ker lam / (a_ker + lam) is the eigenvalue minus
    lam^2 / (a_ker + lam), within |k|^4 / a_ker of it and within (1 / a_ker + 1/12) |k|^4
    of |k|^2; the iterated Schur form vanishes on the coarse gauge gradients and is
    two-sided in the coarse curl.
(3) ISFC3 (regStapledChart_subgaussian_fourthMoment_invBetaSq_le,
    twoRung_integratedSlice_contactStiffness_le_on_ymExpect4D): on a clean regional chart
    box the fourth centred moment of a Lipschitz variable is of the order 1 / beta^2; on
    Wilson's measure the two-rung coarse weight is an expectation of the first rung's
    weight times the stapled kernel, and the second variation of its free energy along a
    curve of one coarse link is at most a_ker beta entrySum(X X).

HOW IT MEETS THE OTHER ROOTS. Part (d1) asks the quadratic part of the free energy of the
integrated slices within C k^4 of the lattice Maxwell form on smooth modes and the third
derivatives of the rest at most C kappa. (2) is the first clause on the Gaussian block,
with the error lam^2 / (a_ker + lam) of the plan's table as an identity. (1)'s last
statement is the second clause on a chart box FROM its three hypotheses. (3)'s second
statement is root 979's contact bound on the two-rung weight. The lattice's upper side of
(d1) is the line of roots 998, 1004 and 1007 (the co-moving move). The count read from
root 961 stays seven; R2 is not moved by this entry.

ITS STRENGTH. (2) takes no hypothesis beyond 0 < a_ker. (1)'s last statement takes the
three hypotheses named above; (3)'s first takes the smallness of the plaquettes and of the
alignment on the collar. READ AT THE DESK AT ENTRY: the header, the statements of (1)'s
last theorem and of (3) in full, (2) at its header and names, the 5 private declarations
at their names.

THE DOMAIN OF THE THEOREMS. (1) on boxes in every dimension; (2) on the momenta of the
four-dimensional lattice and the iterated Schur form on the doubled tori; (3) for every
compact connected simple Lie group with a_ker in (0, 1 / (10^17 d^2)] on the doubled tori.

THE CONTROL WORKS: the false claim (the Schur mode form at a_ker = 1 equal to the lattice
Maxwell eigenvalue at the momentum (pi, 0, 0, 0); the module's law gives the difference
minus lam^2 / (1 + lam), and lam = 4 there) is rejected with a type mismatch at the
claim, after the identity is taken from the module's law. The probe takes instances of the
module's statements. The probe's first run (the module absent) is on record in the staging
folder.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceStiffnessFormAndCubicRemainder4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.FineFibreGaussianShift4D Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.BoxCramerRaoWithMeanCurvature4D
open Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
open Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D

noncomputable section

/-! ## Section 1 (`ISFC1`). Multi-coordinate directional third-cumulant identity and `O(κ)` bound -/

/-- Linear observable `∑ i : Fin D, ℓ i * x i` on `Fin D → ℝ`. -/
def linObs {D : ℕ} (ℓ x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, ℓ i * x i

/-- Directional boundary face functional of Root 991's `boxProbExpect_dir_ibp`. -/
def dirBoxFaceTerm {D : ℕ} (a b : ℝ) (w : Fin D → ℝ) (u g : (Fin D → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin D, w i *
    ((boxIterIntegral D a b
          (fun x ↦ g (Function.update x i b) * Real.exp (-u (Function.update x i b))) -
        boxIterIntegral D a b
          (fun x ↦ g (Function.update x i a) * Real.exp (-u (Function.update x i a)))) /
      boxIterIntegral D a b (fun x ↦ Real.exp (-u x)))

private lemma continuous_linObs {D : ℕ} (ℓ : Fin D → ℝ) : Continuous (linObs ℓ) := by
  unfold linObs
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma linObs_update {D : ℕ} (ℓ x : Fin D → ℝ) (i : Fin D) (s : ℝ) :
    linObs ℓ (Function.update x i s) = linObs ℓ x + ℓ i * (s - x i) := by
  unfold linObs
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ ℓ k * x k) (Finset.mem_univ i),
    Function.update_self]
  have hrest : ∑ k ∈ Finset.univ.erase i, ℓ k * Function.update x i s k =
      ∑ k ∈ Finset.univ.erase i, ℓ k * x k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest]
  ring

private lemma hasDerivAt_linObs_update {D : ℕ} (ℓ x : Fin D → ℝ) (i : Fin D) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ linObs ℓ (Function.update x i s)) (ℓ i) t := by
  have hfun : (fun s : ℝ ↦ linObs ℓ (Function.update x i s)) =
      fun s : ℝ ↦ linObs ℓ x + ℓ i * (s - x i) := by
    funext s
    exact linObs_update ℓ x i s
  rw [hfun]
  have hd := (((hasDerivAt_id' t).sub_const (x i)).const_mul (ℓ i)).const_add (linObs ℓ x)
  exact hd.congr_deriv (by ring)

/-- **`ISFC1` (`dir_boxProbExpect_centredCube_mul_eq`).**
    Multi-coordinate directional third-cumulant identity on `[a, b] ^ D`: for every linear
    observable `h = linObs ℓ`, every direction `w`, and every number `κ_w`, `(b - a)` times `κ_w`
    times the third centred moment `E[(h - m) ^ 3]` equals `-(b - a)` times the covariance of
    `(h - m) ^ 2` with the anharmonic directional force `(∑_i w_i ∂_i u) - κ_w h`, plus
    `Var(h) * S_0(w) - S_2(w)`. -/
theorem dir_boxProbExpect_centredCube_mul_eq {a b : ℝ} (hlt : a < b) {D : ℕ}
    (ℓ w : Fin D → ℝ) {u : (Fin D → ℝ) → ℝ} {du : Fin D → (Fin D → ℝ) → ℝ}
    (hu : Continuous u) (hdu : ∀ i, Continuous (du i))
    (hud : ∀ (i : Fin D) (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s)) (du i (Function.update x i t)) t)
    (κ_w m : ℝ) (hm : m = boxProbExpect D a b u (linObs ℓ)) :
    (b - a) * (κ_w * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 3)) =
      -(b - a) *
          (boxProbExpect D a b u
              (fun x ↦ (linObs ℓ x - m) ^ 2 * ((∑ i, w i * du i x) - κ_w * linObs ℓ x)) -
            boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
              boxProbExpect D a b u (fun x ↦ (∑ i, w i * du i x) - κ_w * linObs ℓ x)) +
        boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
          dirBoxFaceTerm a b w u (fun _ ↦ 1) -
        dirBoxFaceTerm a b w u (fun x ↦ (linObs ℓ x - m) ^ 2) := by
  have hh : Continuous (linObs ℓ) := continuous_linObs ℓ
  have hcm : Continuous fun x : Fin D → ℝ ↦ linObs ℓ x - m := hh.sub continuous_const
  have hcm2 : Continuous fun x : Fin D → ℝ ↦ (linObs ℓ x - m) ^ 2 := hcm.pow 2
  have hcm3 : Continuous fun x : Fin D → ℝ ↦ (linObs ℓ x - m) ^ 3 := hcm.pow 3
  have hdw : Continuous fun x : Fin D → ℝ ↦ ∑ i : Fin D, w i * du i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdu i)
  have hmean0 : boxProbExpect D a b u (fun x ↦ linObs ℓ x - m) = 0 := by
    rw [boxProbExpect_sub (φ := linObs ℓ) (ψ := fun _ ↦ m) hu hh continuous_const,
      boxProbExpect_const hlt hu m, ← hm, sub_self]
  -- Rung 0: `g = 1` in `boxProbExpect_dir_ibp`
  have hibp0 := boxProbExpect_dir_ibp hlt w hu hdu
    (g := fun _ ↦ (1 : ℝ)) (dg := fun _ _ ↦ (0 : ℝ))
    continuous_const (fun _ ↦ continuous_const) hud
    (fun _ _ t ↦ hasDerivAt_const t (1 : ℝ))
  change (b - a) * boxProbExpect D a b u (fun x ↦ ∑ i, w i * (0 - 1 * du i x)) =
      dirBoxFaceTerm a b w u (fun _ ↦ 1) at hibp0
  have he0 : (fun x : Fin D → ℝ ↦ ∑ i, w i * (0 - 1 * du i x)) =
      fun x ↦ (-1 : ℝ) * ∑ i, w i * du i x := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [he0, boxProbExpect_const_mul (φ := fun x ↦ ∑ i, w i * du i x) hu hdw (-1)] at hibp0
  -- Rung 2: `g = (linObs ℓ x - m) ^ 2` in `boxProbExpect_dir_ibp`
  have hgd2 : ∀ (i : Fin D) (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (linObs ℓ (Function.update x i s) - m) ^ 2)
        ((fun y ↦ 2 * (linObs ℓ y - m) * ℓ i) (Function.update x i t)) t := by
    intro i x t
    have hd1 := (hasDerivAt_linObs_update ℓ x i t).sub_const m
    exact (hd1.pow 2).congr_deriv (by push_cast; ring)
  have hibp2 := boxProbExpect_dir_ibp hlt w hu hdu
    (g := fun x ↦ (linObs ℓ x - m) ^ 2)
    (dg := fun i x ↦ 2 * (linObs ℓ x - m) * ℓ i)
    hcm2 (fun i ↦ ((continuous_const.mul hcm).mul continuous_const)) hud hgd2
  change (b - a) * boxProbExpect D a b u
      (fun x ↦ ∑ i, w i * (2 * (linObs ℓ x - m) * ℓ i - (linObs ℓ x - m) ^ 2 * du i x)) =
    dirBoxFaceTerm a b w u (fun x ↦ (linObs ℓ x - m) ^ 2) at hibp2
  have he2 : (fun x : Fin D → ℝ ↦
        ∑ i, w i * (2 * (linObs ℓ x - m) * ℓ i - (linObs ℓ x - m) ^ 2 * du i x)) =
      fun x ↦ (2 * ∑ i, w i * ℓ i) * (linObs ℓ x - m) -
        (linObs ℓ x - m) ^ 2 * (∑ i, w i * du i x) := by
    funext x
    have h1 : ∑ i : Fin D, w i * (2 * (linObs ℓ x - m) * ℓ i - (linObs ℓ x - m) ^ 2 * du i x) =
        ∑ i : Fin D, ((2 * (w i * ℓ i)) * (linObs ℓ x - m) -
          (linObs ℓ x - m) ^ 2 * (w i * du i x)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [he2,
    boxProbExpect_sub (φ := fun x ↦ (2 * ∑ i, w i * ℓ i) * (linObs ℓ x - m))
      (ψ := fun x ↦ (linObs ℓ x - m) ^ 2 * (∑ i, w i * du i x))
      hu (continuous_const.mul hcm) (hcm2.mul hdw),
    boxProbExpect_const_mul (φ := fun x ↦ linObs ℓ x - m) hu hcm (2 * ∑ i, w i * ℓ i),
    hmean0, mul_zero, zero_sub] at hibp2
  -- Decompose `(linObs ℓ x - m) ^ 2 * (∑_i w_i du_i - κ_w linObs ℓ)` and its mean
  have hC : boxProbExpect D a b u
        (fun x ↦ (linObs ℓ x - m) ^ 2 * ((∑ i, w i * du i x) - κ_w * linObs ℓ x)) =
      boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2 * (∑ i, w i * du i x)) -
        κ_w * (boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 3) +
          m * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2)) := by
    have e : (fun x : Fin D → ℝ ↦
          (linObs ℓ x - m) ^ 2 * ((∑ i, w i * du i x) - κ_w * linObs ℓ x)) =
        fun x ↦ (linObs ℓ x - m) ^ 2 * (∑ i, w i * du i x) -
          κ_w * ((linObs ℓ x - m) ^ 3 + m * (linObs ℓ x - m) ^ 2) := by
      funext x
      ring
    rw [e,
      boxProbExpect_sub (φ := fun x ↦ (linObs ℓ x - m) ^ 2 * (∑ i, w i * du i x))
        (ψ := fun x ↦ κ_w * ((linObs ℓ x - m) ^ 3 + m * (linObs ℓ x - m) ^ 2))
        hu (hcm2.mul hdw) (continuous_const.mul (hcm3.add (continuous_const.mul hcm2))),
      boxProbExpect_const_mul (φ := fun x ↦ (linObs ℓ x - m) ^ 3 + m * (linObs ℓ x - m) ^ 2)
        hu (hcm3.add (continuous_const.mul hcm2)) κ_w,
      boxProbExpect_add (φ := fun x ↦ (linObs ℓ x - m) ^ 3)
        (ψ := fun x ↦ m * (linObs ℓ x - m) ^ 2) hu hcm3 (continuous_const.mul hcm2),
      boxProbExpect_const_mul (φ := fun x ↦ (linObs ℓ x - m) ^ 2) hu hcm2 m]
  have hR : boxProbExpect D a b u (fun x ↦ (∑ i, w i * du i x) - κ_w * linObs ℓ x) =
      boxProbExpect D a b u (fun x ↦ ∑ i, w i * du i x) - κ_w * m := by
    rw [boxProbExpect_sub (φ := fun x ↦ ∑ i, w i * du i x) (ψ := fun x ↦ κ_w * linObs ℓ x)
        hu hdw (continuous_const.mul hh),
      boxProbExpect_const_mul (φ := linObs ℓ) hu hh κ_w, ← hm]
  rw [hC, hR]
  have hm0 := congrArg
    (fun z ↦ boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) * z) hibp0
  linarith [hm0, hibp2]

/-- **`ISFC1` (`dir_boxProbExpect_gaussianBed_anharmonicCov_eq_zero`).**
    Gaussian bed of Task B1 (`ρ ≡ 0`): for any multi-dimensional quadratic potential whose gradient
    is `du i x = ∑_k H i k * x k - f₀ i` and any solver direction `w` with
    `∀ k, ∑_i w i * H i k = κ_w * ℓ k`, the anharmonic directional force is constant in `x`, its
    covariance with `(linObs ℓ x - m) ^ 2` is identically `0`, and the bulk third cumulant vanishes
    up to the boundary face defect. -/
theorem dir_boxProbExpect_gaussianBed_anharmonicCov_eq_zero {a b : ℝ} (hlt : a < b) {D : ℕ}
    (H : Fin D → Fin D → ℝ) (f₀ ℓ w : Fin D → ℝ) (κ_w : ℝ)
    (hw : ∀ k : Fin D, (∑ i : Fin D, w i * H i k) = κ_w * ℓ k)
    {u : (Fin D → ℝ) → ℝ} (hu : Continuous u)
    (hud : ∀ (i : Fin D) (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s))
        ((fun y ↦ (∑ k : Fin D, H i k * y k) - f₀ i) (Function.update x i t)) t)
    (m : ℝ) (hm : m = boxProbExpect D a b u (linObs ℓ)) :
    (∀ x : Fin D → ℝ,
      (∑ i : Fin D, w i * ((∑ k : Fin D, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x =
        -(∑ i : Fin D, w i * f₀ i)) ∧
    boxProbExpect D a b u
        (fun x ↦ (linObs ℓ x - m) ^ 2 *
          ((∑ i, w i * ((∑ k, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x)) -
      boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
        boxProbExpect D a b u
          (fun x ↦ (∑ i, w i * ((∑ k, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x) = 0 ∧
    (b - a) * (κ_w * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 3)) =
      boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
        dirBoxFaceTerm a b w u (fun _ ↦ 1) -
      dirBoxFaceTerm a b w u (fun x ↦ (linObs ℓ x - m) ^ 2) := by
  have hconst : ∀ x : Fin D → ℝ,
      (∑ i : Fin D, w i * ((∑ k : Fin D, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x =
        -(∑ i : Fin D, w i * f₀ i) := by
    intro x
    unfold linObs
    have h1 : ∑ i : Fin D, w i * ((∑ k : Fin D, H i k * x k) - f₀ i) =
        (∑ i : Fin D, ∑ k : Fin D, w i * H i k * x k) - ∑ i : Fin D, w i * f₀ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, Finset.sum_comm]
    have h2 : ∑ k : Fin D, ∑ i : Fin D, w i * H i k * x k =
        ∑ k : Fin D, (κ_w * ℓ k) * x k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, hw k]
    rw [h2, Finset.mul_sum]
    have h3 : ∑ k : Fin D, (κ_w * ℓ k) * x k = ∑ k : Fin D, κ_w * (ℓ k * x k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h3]
    ring
  have hcm2 : Continuous fun x : Fin D → ℝ ↦ (linObs ℓ x - m) ^ 2 :=
    ((continuous_linObs ℓ).sub continuous_const).pow 2
  set C₀ : ℝ := -(∑ i : Fin D, w i * f₀ i)
  have hcov0 : boxProbExpect D a b u
        (fun x ↦ (linObs ℓ x - m) ^ 2 *
          ((∑ i, w i * ((∑ k, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x)) -
      boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
        boxProbExpect D a b u
          (fun x ↦ (∑ i, w i * ((∑ k, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x) = 0 := by
    have e1 : (fun x : Fin D → ℝ ↦ (linObs ℓ x - m) ^ 2 *
          ((∑ i, w i * ((∑ k, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x)) =
        fun x ↦ C₀ * (linObs ℓ x - m) ^ 2 := by
      funext x
      rw [hconst x, mul_comm]
    have e2 : (fun x : Fin D → ℝ ↦
          (∑ i, w i * ((∑ k, H i k * x k) - f₀ i)) - κ_w * linObs ℓ x) =
        fun _ ↦ C₀ := by
      funext x
      exact hconst x
    rw [e1, e2, boxProbExpect_const_mul (φ := fun x ↦ (linObs ℓ x - m) ^ 2) hu hcm2 C₀,
      boxProbExpect_const hlt hu C₀]
    ring
  have hdu : ∀ i : Fin D, Continuous fun x : Fin D → ℝ ↦ (∑ k : Fin D, H i k * x k) - f₀ i :=
    fun i ↦ (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k)).sub
      continuous_const
  have hid := dir_boxProbExpect_centredCube_mul_eq hlt ℓ w hu hdu hud κ_w m hm
  rw [hcov0, mul_zero, zero_add] at hid
  exact ⟨hconst, hcov0, hid⟩

/-- **`ISFC1` (`dir_boxProbExpect_centredCube_mul_sq_le`).**
    Cauchy-Schwarz bound on the face-corrected multi-coordinate third centred moment by the fourth
    centred moment times the variance of the anharmonic directional force. -/
theorem dir_boxProbExpect_centredCube_mul_sq_le {a b : ℝ} (hlt : a < b) {D : ℕ}
    (ℓ w : Fin D → ℝ) {u : (Fin D → ℝ) → ℝ} {du : Fin D → (Fin D → ℝ) → ℝ}
    (hu : Continuous u) (hdu : ∀ i, Continuous (du i))
    (hud : ∀ (i : Fin D) (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s)) (du i (Function.update x i t)) t)
    (κ_w m : ℝ) (hm : m = boxProbExpect D a b u (linObs ℓ)) :
    ((b - a) * (κ_w * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 3)) -
        boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
          dirBoxFaceTerm a b w u (fun _ ↦ 1) +
        dirBoxFaceTerm a b w u (fun x ↦ (linObs ℓ x - m) ^ 2)) ^ 2 ≤
      (b - a) ^ 2 *
        boxProbExpect D a b u (fun x ↦ ((linObs ℓ x - m) ^ 2) ^ 2) *
        boxProbExpect D a b u
          (fun x ↦ (((∑ i, w i * du i x) - κ_w * linObs ℓ x) -
            boxProbExpect D a b u (fun y ↦ (∑ i, w i * du i y) - κ_w * linObs ℓ y)) ^ 2) := by
  let rw_fn : (Fin D → ℝ) → ℝ := fun x ↦ (∑ i, w i * du i x) - κ_w * linObs ℓ x
  set rbar : ℝ := boxProbExpect D a b u rw_fn
  have hcm2 : Continuous fun x : Fin D → ℝ ↦ (linObs ℓ x - m) ^ 2 :=
    ((continuous_linObs ℓ).sub continuous_const).pow 2
  have hrw : Continuous rw_fn :=
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdu i)).sub
      (continuous_const.mul (continuous_linObs ℓ))
  have hrwc : Continuous fun x : Fin D → ℝ ↦ rw_fn x - rbar := hrw.sub continuous_const
  have hid := dir_boxProbExpect_centredCube_mul_eq hlt ℓ w hu hdu hud κ_w m hm
  change (b - a) * (κ_w * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 3)) =
      -(b - a) * (boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2 * rw_fn x) -
          boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) * rbar) +
        boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
          dirBoxFaceTerm a b w u (fun _ ↦ 1) -
        dirBoxFaceTerm a b w u (fun x ↦ (linObs ℓ x - m) ^ 2) at hid
  have hcov : boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2 * (rw_fn x - rbar)) =
      boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2 * rw_fn x) -
        rbar * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) := by
    have e : (fun x : Fin D → ℝ ↦ (linObs ℓ x - m) ^ 2 * (rw_fn x - rbar)) =
        fun x ↦ (linObs ℓ x - m) ^ 2 * rw_fn x - rbar * (linObs ℓ x - m) ^ 2 := by
      funext x
      ring
    rw [e, boxProbExpect_sub (φ := fun x ↦ (linObs ℓ x - m) ^ 2 * rw_fn x)
        (ψ := fun x ↦ rbar * (linObs ℓ x - m) ^ 2) hu (hcm2.mul hrw) (continuous_const.mul hcm2),
      boxProbExpect_const_mul (φ := fun x ↦ (linObs ℓ x - m) ^ 2) hu hcm2 rbar]
  have hcs := boxProbExpect_mul_sq_le hlt hu hcm2 hrwc
  rw [hcov] at hcs
  have hval : (b - a) * (κ_w * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 3)) -
        boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2) *
          dirBoxFaceTerm a b w u (fun _ ↦ 1) +
        dirBoxFaceTerm a b w u (fun x ↦ (linObs ℓ x - m) ^ 2) =
      -(b - a) * (boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2 * rw_fn x) -
        rbar * boxProbExpect D a b u (fun x ↦ (linObs ℓ x - m) ^ 2)) := by
    linarith [hid]
  rw [hval]
  have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (b - a))
  nlinarith [hmul]

private lemma pow_four_le_twentyFour_mul_exp_add_exp (u : ℝ) :
    u ^ (4 : ℕ) ≤ 24 * (Real.exp u + Real.exp (-u)) := by
  have habs_nn : 0 ≤ |u| := abs_nonneg u
  have hsum := Real.sum_le_exp_of_nonneg habs_nn 5
  have hterm4 : |u| ^ (4 : ℕ) / (Nat.factorial 4 : ℝ) ≤
      ∑ k ∈ Finset.range 5, |u| ^ k / (Nat.factorial k : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ |u| ^ k / (Nat.factorial k : ℝ))
      (fun k _ ↦ by positivity) (by decide : (4 : ℕ) ∈ Finset.range 5)
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at hterm4
  have hu4_eq : |u| ^ (4 : ℕ) = u ^ (4 : ℕ) := by
    have h1 : |u| ^ (4 : ℕ) = (|u| ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
    rw [h1, sq_abs]
    ring
  rw [hu4_eq] at hterm4
  have hexp_le : Real.exp |u| ≤ Real.exp u + Real.exp (-u) := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu0]
      linarith [Real.exp_pos u]
  have h24 : u ^ (4 : ℕ) / 24 ≤ Real.exp u + Real.exp (-u) :=
    (hterm4.trans hsum).trans hexp_le
  linarith

/-- **`ISFC1` (`subgaussian_boxProbExpect_fourthMoment_le`).**
    Under Root 864's gauge-form midpoint convexity (`GFSC1a`), every `V_f`-Lipschitz observable `f`
    (`0 ≤ V_f`, `V_f = 0` included) has fourth centred moment at most
    `48 * Real.exp 1 * V_f ^ 2`. -/
theorem subgaussian_boxProbExpect_fourthMoment_le
    (D : ℕ) {a b V_f : ℝ} (hlt : a < b) (hVf : 0 ≤ V_f)
    {q_fib : (Fin D → ℝ) → ℝ} (hq_nn : ∀ d : Fin D → ℝ, 0 ≤ q_fib d)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - q_fib (fun i ↦ x i - y i) / 8)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      (f x - f y) ^ 2 ≤ V_f * q_fib (fun i ↦ x i - y i)) :
    boxProbExpect D a b W (fun x ↦ (f x - boxProbExpect D a b W f) ^ 4) ≤
      48 * Real.exp 1 * V_f ^ 2 := by
  set m : ℝ := boxProbExpect D a b W f
  rcases eq_or_lt_of_le hVf with rfl | hVf_pos
  · -- Degenerate `V_f = 0`: `f` is constant on `[a, b]^D`
    let x₀ : Fin D → ℝ := fun _ ↦ a
    have hx₀_mem : ∀ i : Fin D, x₀ i ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hlt.le⟩
    have hf_eq : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → f x = f x₀ := by
      intro x hx
      have hl := hf_lip x x₀ hx hx₀_mem
      rw [zero_mul] at hl
      have h0 : f x - f x₀ = 0 := sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))
      linarith
    have hm_eq : m = f x₀ := by
      dsimp only [m]
      unfold boxProbExpect
      have hnum : boxIterIntegral D a b (fun x ↦ f x * Real.exp (-W x)) =
          boxIterIntegral D a b (fun x ↦ f x₀ * Real.exp (-W x)) :=
        le_antisymm
          (boxIterIntegral_mono_on_box hlt.le D
            (hf_cont.mul (Real.continuous_exp.comp hW_cont.neg))
            (continuous_const.mul (Real.continuous_exp.comp hW_cont.neg))
            (fun x hx ↦ by rw [hf_eq x hx]))
          (boxIterIntegral_mono_on_box hlt.le D
            (continuous_const.mul (Real.continuous_exp.comp hW_cont.neg))
            (hf_cont.mul (Real.continuous_exp.comp hW_cont.neg))
            (fun x hx ↦ by rw [hf_eq x hx]))
      rw [hnum]
      change boxProbExpect D a b W (fun _ ↦ f x₀) = f x₀
      exact boxProbExpect_const hlt hW_cont (f x₀)
    have h4_zero : boxProbExpect D a b W (fun x ↦ (f x - m) ^ 4) = 0 := by
      unfold boxProbExpect
      have hnum : boxIterIntegral D a b (fun x ↦ (f x - m) ^ 4 * Real.exp (-W x)) =
          boxIterIntegral D a b (fun x ↦ (0 : ℝ) * Real.exp (-W x)) :=
        le_antisymm
          (boxIterIntegral_mono_on_box hlt.le D
            (((hf_cont.sub continuous_const).pow 4).mul (Real.continuous_exp.comp hW_cont.neg))
            (continuous_const.mul (Real.continuous_exp.comp hW_cont.neg))
            (fun x hx ↦ by rw [hf_eq x hx, hm_eq, sub_self]; norm_num))
          (boxIterIntegral_mono_on_box hlt.le D
            (continuous_const.mul (Real.continuous_exp.comp hW_cont.neg))
            (((hf_cont.sub continuous_const).pow 4).mul (Real.continuous_exp.comp hW_cont.neg))
            (fun x hx ↦ by rw [hf_eq x hx, hm_eq, sub_self]; norm_num))
      rw [hnum]
      change boxProbExpect D a b W (fun _ ↦ (0 : ℝ)) = 0
      exact boxProbExpect_const hlt hW_cont 0
    rw [h4_zero]
    norm_num
  · -- Positive `0 < V_f`: apply `maurey_box_gaugeForm_subgaussian_mgf` at `t = ± 1 / √V_f`
    set s : ℝ := Real.sqrt V_f
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hVf_pos
    have hs_sq : s ^ (2 : ℕ) = V_f := Real.sq_sqrt hVf_pos.le
    set t₀ : ℝ := 1 / s
    have hVt2 : V_f * t₀ ^ (2 : ℕ) = 1 := by
      dsimp only [t₀]
      rw [one_div, inv_pow, hs_sq, mul_inv_cancel₀ hVf_pos.ne']
    have hVneg2 : V_f * (-t₀) ^ (2 : ℕ) = 1 := by
      rw [neg_sq, hVt2]
    have hmgf_pos := (maurey_box_gaugeForm_subgaussian_mgf D hlt hVf_pos.le hq_nn hW_cont hf_cont
      hW_sc hf_lip t₀).2
    have hmgf_neg := (maurey_box_gaugeForm_subgaussian_mgf D hlt hVf_pos.le hq_nn hW_cont hf_cont
      hW_sc hf_lip (-t₀)).2
    rw [hVt2] at hmgf_pos
    rw [hVneg2] at hmgf_neg
    have hpt : ∀ x : Fin D → ℝ,
        (f x - m) ^ (4 : ℕ) ≤
          24 * V_f ^ (2 : ℕ) *
            (Real.exp (t₀ * (f x - m)) + Real.exp ((-t₀) * (f x - m))) := by
      intro x
      have hu := pow_four_le_twentyFour_mul_exp_add_exp (t₀ * (f x - m))
      have ht4 : (t₀ * (f x - m)) ^ (4 : ℕ) = (f x - m) ^ (4 : ℕ) / V_f ^ (2 : ℕ) := by
        dsimp only [t₀]
        have hs4 : s ^ (4 : ℕ) = V_f ^ (2 : ℕ) := by
          calc s ^ (4 : ℕ) = (s ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
            _ = V_f ^ (2 : ℕ) := by rw [hs_sq]
        field_simp [hs_pos.ne', hVf_pos.ne']
        rw [hs4]
        ring
      rw [ht4, div_le_iff₀ (sq_pos_of_pos hVf_pos)] at hu
      have hneg_eq : -(t₀ * (f x - m)) = (-t₀) * (f x - m) := by ring
      rw [hneg_eq] at hu
      linarith
    have hc_lhs : Continuous fun x : Fin D → ℝ ↦ (f x - m) ^ (4 : ℕ) :=
      (hf_cont.sub continuous_const).pow 4
    have hc_ep : Continuous fun x : Fin D → ℝ ↦ Real.exp (t₀ * (f x - m)) :=
      Real.continuous_exp.comp (continuous_const.mul (hf_cont.sub continuous_const))
    have hc_em : Continuous fun x : Fin D → ℝ ↦ Real.exp ((-t₀) * (f x - m)) :=
      Real.continuous_exp.comp (continuous_const.mul (hf_cont.sub continuous_const))
    have hmono : boxProbExpect D a b W (fun x ↦ (f x - m) ^ (4 : ℕ)) ≤
        boxProbExpect D a b W
          (fun x ↦ 24 * V_f ^ (2 : ℕ) *
            (Real.exp (t₀ * (f x - m)) + Real.exp ((-t₀) * (f x - m)))) := by
      unfold boxProbExpect
      have hZ : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) := boxPartition_pos hlt hW_cont
      refine div_le_div_of_nonneg_right ?_ hZ.le
      exact boxIterIntegral_mono_on_box hlt.le D
        (hc_lhs.mul (Real.continuous_exp.comp hW_cont.neg))
        ((continuous_const.mul (hc_ep.add hc_em)).mul (Real.continuous_exp.comp hW_cont.neg))
        (fun x _ ↦ mul_le_mul_of_nonneg_right (hpt x) (Real.exp_pos _).le)
    rw [boxProbExpect_const_mul (φ := fun x ↦ Real.exp (t₀ * (f x - m)) +
          Real.exp ((-t₀) * (f x - m))) hW_cont (hc_ep.add hc_em) (24 * V_f ^ (2 : ℕ)),
      boxProbExpect_add (φ := fun x ↦ Real.exp (t₀ * (f x - m)))
        (ψ := fun x ↦ Real.exp ((-t₀) * (f x - m))) hW_cont hc_ep hc_em] at hmono
    have hsum_le : boxProbExpect D a b W (fun x ↦ Real.exp (t₀ * (f x - m))) +
        boxProbExpect D a b W (fun x ↦ Real.exp ((-t₀) * (f x - m))) ≤
        2 * Real.exp 1 := by linarith [hmgf_pos, hmgf_neg]
    have h24_nn : 0 ≤ 24 * V_f ^ (2 : ℕ) := by positivity
    calc boxProbExpect D a b W (fun x ↦ (f x - m) ^ (4 : ℕ))
        ≤ (24 * V_f ^ (2 : ℕ)) * (2 * Real.exp 1) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsum_le h24_nn)
      _ = 48 * Real.exp 1 * V_f ^ (2 : ℕ) := by ring

/-- **`ISFC1` (`linearBlockKernel_third_variation_abs_le_kappa`).**
    Task B1 `(d1)` third-derivative bound at sharpness `α = a_ker * κ` (`0 < κ`, `0 ≤ a_ker`):
    for any linear block map `B_lin j x = ∑_i M j i * x i` (so `blockVariable B_lin c = linObs ℓ`
    with `ℓ i = ∑_j c j * M j i`), when the fibre potential has gauge-form midpoint modulus `q_fib`
    with `(linObs ℓ x - linObs ℓ y) ^ 2 ≤ (C_lip / κ) * q_fib (x - y)` (`0 ≤ C_lip`) and anharmonic
    directional force variance at most `V_anh` (`0 ≤ V_anh`) at `κ_w = κ`, the third derivative of
    the integrated-slice marginal potential along `y + τ c` is bounded by
    `a_ker ^ 3 * (Real.sqrt (48 * Real.exp 1) * C_lip * Real.sqrt V_anh) * κ` plus the box face
    defect. -/
theorem linearBlockKernel_third_variation_abs_le_kappa
    {a b : ℝ} (hlt : a < b) {D m_c : ℕ}
    {W : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (M : Fin m_c → Fin D → ℝ) (y c : Fin m_c → ℝ) (t : ℝ)
    {a_ker κ C_lip V_anh : ℝ} (ha_ker : 0 ≤ a_ker) (hκ : 0 < κ)
    (hClip : 0 ≤ C_lip) (hVanh : 0 ≤ V_anh)
    (w : Fin D → ℝ)
    {du : Fin D → (Fin D → ℝ) → ℝ} (hdu : ∀ i, Continuous (du i))
    (hud : ∀ (i : Fin D) (x : Fin D → ℝ) (s₀ : ℝ),
      HasDerivAt (fun s : ℝ ↦
        blockKernelPotential W (fun j z ↦ ∑ k : Fin D, M j k * z k) (a_ker * κ) y c t
          (Function.update x i s))
        (du i (Function.update x i s₀)) s₀)
    {q_fib : (Fin D → ℝ) → ℝ} (hq_nn : ∀ d : Fin D → ℝ, 0 ≤ q_fib d)
    (hsc : ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W (fun j z ↦ ∑ k : Fin D, M j k * z k) (a_ker * κ) y c t
          (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W (fun j z ↦ ∑ k : Fin D, M j k * z k) (a_ker * κ) y c t x +
          blockKernelPotential W (fun j z ↦ ∑ k : Fin D, M j k * z k) (a_ker * κ) y c t x') / 2 -
          q_fib (fun i ↦ x i - x' i) / 8)
    (hlip : ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      (linObs (fun i ↦ ∑ j : Fin m_c, c j * M j i) x -
        linObs (fun i ↦ ∑ j : Fin m_c, c j * M j i) x') ^ 2 ≤
        (C_lip / κ) * q_fib (fun i ↦ x i - x' i))
    (hanh : boxProbExpect D a b
        (blockKernelPotential W (fun j z ↦ ∑ k : Fin D, M j k * z k) (a_ker * κ) y c t)
        (fun x ↦ (((∑ i, w i * du i x) - κ * linObs (fun i ↦ ∑ j, c j * M j i) x) -
          boxProbExpect D a b
            (blockKernelPotential W (fun j z ↦ ∑ k : Fin D, M j k * z k) (a_ker * κ) y c t)
            (fun z ↦ (∑ i, w i * du i z) - κ * linObs (fun i ↦ ∑ j, c j * M j i) z)) ^ 2) ≤
      V_anh) :
    let B_lin : Fin m_c → (Fin D → ℝ) → ℝ := fun j z ↦ ∑ k : Fin D, M j k * z k
    let u_fib := blockKernelPotential W B_lin (a_ker * κ) y c t
    let ℓ : Fin D → ℝ := fun i ↦ ∑ j : Fin m_c, c j * M j i
    let m_h : ℝ := boxProbExpect D a b u_fib (linObs ℓ)
    let G3 : ℝ := -((a_ker * κ) ^ 3 *
      (boxProbExpect D a b u_fib (fun x ↦ blockVariable B_lin c x ^ 3) -
        3 * boxProbExpect D a b u_fib (fun x ↦ blockVariable B_lin c x ^ 2) *
          boxProbExpect D a b u_fib (blockVariable B_lin c) +
        2 * boxProbExpect D a b u_fib (blockVariable B_lin c) ^ 3))
    HasDerivAt
      (fun τ : ℝ ↦ (a_ker * κ) * ∑ j : Fin m_c, c j ^ 2 -
        (a_ker * κ) ^ 2 *
          (boxProbExpect D a b (blockKernelPotential W B_lin (a_ker * κ) y c τ)
              (fun x ↦ blockVariable B_lin c x ^ 2) -
            boxProbExpect D a b (blockKernelPotential W B_lin (a_ker * κ) y c τ)
              (blockVariable B_lin c) ^ 2)) G3 t ∧
    |G3| ≤ a_ker ^ 3 * (Real.sqrt (48 * Real.exp 1) * C_lip * Real.sqrt V_anh) * κ +
      (a_ker ^ 3 * κ ^ 2 / (b - a)) *
        |boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 2) *
            dirBoxFaceTerm a b w u_fib (fun _ ↦ 1) -
          dirBoxFaceTerm a b w u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 2)| := by
  intro B_lin u_fib ℓ m_h G3
  have hB : ∀ j : Fin m_c, Continuous (B_lin j) := fun j ↦
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k)
  have hder := blockKernel_stiffness_third_variation hlt hW hB (a_ker * κ) y c t
  have hu_fib : Continuous u_fib :=
    continuous_param_slice (blockKernelPotential W B_lin (a_ker * κ) y c)
      (continuous_blockKernelPotential hW hB (a_ker * κ) y c) t
  have hbv_eq : blockVariable B_lin c = linObs ℓ := by
    funext x
    unfold blockVariable linObs
    dsimp only [B_lin, ℓ]
    have h1 : ∑ j : Fin m_c, c j * ∑ k : Fin D, M j k * x k =
        ∑ j : Fin m_c, ∑ k : Fin D, c j * M j k * x k :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
  have hcum_eq : boxProbExpect D a b u_fib (fun x ↦ blockVariable B_lin c x ^ 3) -
      3 * boxProbExpect D a b u_fib (fun x ↦ blockVariable B_lin c x ^ 2) *
        boxProbExpect D a b u_fib (blockVariable B_lin c) +
      2 * boxProbExpect D a b u_fib (blockVariable B_lin c) ^ 3 =
      boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3) := by
    simp only [hbv_eq]
    exact (boxProbExpect_centred_cube hlt hu_fib (continuous_linObs ℓ) m_h rfl).symm
  have h4 := subgaussian_boxProbExpect_fourthMoment_le D hlt
    (div_nonneg hClip hκ.le) hq_nn hu_fib (continuous_linObs ℓ) hsc hlip
  have hsq := dir_boxProbExpect_centredCube_mul_sq_le hlt ℓ w hu_fib hdu hud κ m_h rfl
  have h4_eq : (fun x : Fin D → ℝ ↦ ((linObs ℓ x - m_h) ^ 2) ^ 2) =
      fun x ↦ (linObs ℓ x - m_h) ^ 4 := by
    funext x
    ring
  rw [h4_eq] at hsq
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  set F_face : ℝ := boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 2) *
      dirBoxFaceTerm a b w u_fib (fun _ ↦ 1) -
    dirBoxFaceTerm a b w u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 2)
  set B_bulk : ℝ := (b - a) * (Real.sqrt (48 * Real.exp 1) * (C_lip / κ) * Real.sqrt V_anh)
  have hB_nn : 0 ≤ B_bulk := by
    dsimp only [B_bulk]
    positivity
  have hprod_le : (b - a) ^ 2 *
      boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 4) *
      boxProbExpect D a b u_fib
        (fun x ↦ (((∑ i, w i * du i x) - κ * linObs ℓ x) -
          boxProbExpect D a b u_fib (fun z ↦ (∑ i, w i * du i z) - κ * linObs ℓ z)) ^ 2) ≤
      B_bulk ^ 2 := by
    have hm4_nn : 0 ≤ boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 4) := by
      unfold boxProbExpect
      exact div_nonneg (boxIterIntegral_nonneg_on_box hlt.le D
        ((((continuous_linObs ℓ).sub continuous_const).pow 4).mul
          (Real.continuous_exp.comp hu_fib.neg))
        (fun _ _ ↦ by positivity)) (boxPartition_pos hlt hu_fib).le
    have h1 := mul_le_mul h4 hanh
      (by
        unfold boxProbExpect
        exact div_nonneg (boxIterIntegral_nonneg_on_box hlt.le D
          ((((continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdu i)).sub
            (continuous_const.mul (continuous_linObs ℓ))).sub continuous_const).pow 2 |>.mul
            (Real.continuous_exp.comp hu_fib.neg))
          (fun _ _ ↦ by positivity)) (boxPartition_pos hlt hu_fib).le)
      (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (b - a))
    have hB_sq : B_bulk ^ 2 =
        (b - a) ^ 2 * ((48 * Real.exp 1 * (C_lip / κ) ^ 2) * V_anh) := by
      dsimp only [B_bulk]
      have he48 : (Real.sqrt (48 * Real.exp 1)) ^ 2 = 48 * Real.exp 1 :=
        Real.sq_sqrt (by positivity)
      have hv_sq : (Real.sqrt V_anh) ^ 2 = V_anh := Real.sq_sqrt hVanh
      calc ((b - a) * (Real.sqrt (48 * Real.exp 1) * (C_lip / κ) * Real.sqrt V_anh)) ^ 2
          = (b - a) ^ 2 * ((Real.sqrt (48 * Real.exp 1)) ^ 2 * (C_lip / κ) ^ 2 *
              (Real.sqrt V_anh) ^ 2) := by ring
        _ = (b - a) ^ 2 * ((48 * Real.exp 1 * (C_lip / κ) ^ 2) * V_anh) := by
              rw [he48, hv_sq]
    rw [hB_sq]
    simpa [mul_assoc] using h2
  have habs_diff : |(b - a) * (κ * boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)) -
      F_face| ≤ B_bulk := by
    have hsq_le : ((b - a) * (κ * boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)) -
        F_face) ^ 2 ≤ B_bulk ^ 2 := by
      have heq_f : (b - a) * (κ * boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)) -
          boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 2) *
            dirBoxFaceTerm a b w u_fib (fun _ ↦ 1) +
          dirBoxFaceTerm a b w u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 2) =
        (b - a) * (κ * boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)) - F_face := by
        dsimp only [F_face]; ring
      rw [← heq_f]
      exact hsq.trans hprod_le
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg hB_nn] at habs
  have habs_k3 : (b - a) * κ * |boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)| ≤
      B_bulk + |F_face| := by
    have htri := abs_add_le
      ((b - a) * (κ * boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)) - F_face)
      F_face
    rw [sub_add_cancel] at htri
    have hlhs : |(b - a) * (κ * boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3))| =
        (b - a) * κ * |boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)| := by
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hba_pos hκ)]
    rw [hlhs] at htri
    linarith [htri, habs_diff]
  refine ⟨hder, ?_⟩
  have hG3_abs : |G3| = a_ker ^ 3 * κ ^ 3 *
      |boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)| := by
    dsimp only [G3]
    rw [hcum_eq, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg (mul_nonneg ha_ker hκ.le) 3)]
    ring
  rw [hG3_abs]
  have hscale : a_ker ^ 3 * κ ^ 2 / (b - a) ≥ 0 := by positivity
  have hmul_k := mul_le_mul_of_nonneg_left habs_k3 hscale
  have hlhs_simp : (a_ker ^ 3 * κ ^ 2 / (b - a)) *
      ((b - a) * κ * |boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)|) =
      a_ker ^ 3 * κ ^ 3 * |boxProbExpect D a b u_fib (fun x ↦ (linObs ℓ x - m_h) ^ 3)| := by
    field_simp [hba_pos.ne']
  have hrhs_simp : (a_ker ^ 3 * κ ^ 2 / (b - a)) * (B_bulk + |F_face|) =
      a_ker ^ 3 * (Real.sqrt (48 * Real.exp 1) * C_lip * Real.sqrt V_anh) * κ +
        (a_ker ^ 3 * κ ^ 2 / (b - a)) * |F_face| := by
    dsimp only [B_bulk]
    field_simp [hba_pos.ne', hκ.ne']
  rw [hlhs_simp, hrhs_simp] at hmul_k
  exact hmul_k

/-! ## Section 2 (`ISFC2`). `4D` lattice Maxwell smooth-mode `O(k ^ 4)` Schur comparison -/

/-- `4D` lattice Laplacian / Maxwell mode eigenvalue `∑_{μ : Fin 4} (2 * sin(k_μ / 2)) ^ 2`. -/
def latticeMaxwellModeEigenvalue4D (k : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, (2 * Real.sin (k μ / 2)) ^ 2

/-- Integrated-slice Schur mode stiffness `(a_ker * λ(k)) / (a_ker + λ(k))` on `4D` modes. -/
def schurModeForm4D (a_ker : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  (a_ker * latticeMaxwellModeEigenvalue4D k) / (a_ker + latticeMaxwellModeEigenvalue4D k)

private lemma sin_half_sq_le_and_sub_quartic (u : ℝ) :
    (2 * Real.sin (u / 2)) ^ 2 ≤ u ^ 2 ∧
    0 ≤ u ^ 2 - (2 * Real.sin (u / 2)) ^ 2 ∧
    u ^ 2 - (2 * Real.sin (u / 2)) ^ 2 ≤ (1 / 12 : ℝ) * u ^ 4 := by
  set t : ℝ := |u| / 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hsin_abs : |Real.sin (u / 2)| = Real.sin t ∨ |Real.sin (u / 2)| = -Real.sin t := by
    have h1 : |u / 2| = t := by dsimp only [t]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases le_total 0 (u / 2) with h0 | h0
    · have h2 : u / 2 = t := by rw [← h1, abs_of_nonneg h0]
      rw [h2]
      exact le_total 0 (Real.sin t) |>.imp abs_of_nonneg abs_of_nonpos
    · have h2 : u / 2 = -t := by
        have ha : |u / 2| = -(u / 2) := abs_of_nonpos h0
        linarith [h1, ha]
      rw [h2, Real.sin_neg, abs_neg]
      exact le_total 0 (Real.sin t) |>.imp abs_of_nonneg abs_of_nonpos
  have hsin_sq_eq : (Real.sin (u / 2)) ^ 2 = (Real.sin t) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2))]
    rcases hsin_abs with h | h
    · rw [h]
    · rw [h]; ring
  have hle_t : |Real.sin t| ≤ t := by
    simpa [abs_of_nonneg ht] using Real.abs_sin_le_abs (x := t)
  have hsq_le : (2 * Real.sin (u / 2)) ^ 2 ≤ u ^ 2 := by
    have h1 : (Real.sin t) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (Real.sin t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle_t 2
    have hut : u ^ 2 = 4 * t ^ 2 := by
      dsimp only [t]
      have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
      linarith [show 4 * (|u| / 2) ^ 2 = |u| ^ 2 by ring, h2]
    calc (2 * Real.sin (u / 2)) ^ 2 = 4 * (Real.sin (u / 2)) ^ 2 := by ring
      _ = 4 * (Real.sin t) ^ 2 := by rw [hsin_sq_eq]
      _ ≤ 4 * t ^ 2 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = u ^ 2 := hut.symm
  refine ⟨hsq_le, sub_nonneg.mpr hsq_le, ?_⟩
  have hut2 : u ^ 2 = 4 * t ^ 2 := by
    dsimp only [t]
    have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
    linarith [show 4 * (|u| / 2) ^ 2 = |u| ^ 2 by ring, h2]
  have hut4 : u ^ 4 = 16 * t ^ 4 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (4 * t ^ 2) ^ 2 := by rw [hut2]
      _ = 16 * t ^ 4 := by ring
  by_cases ht_le : t ≤ 2
  · rcases eq_or_lt_of_le ht with h0 | ht_pos
    · have hu0 : t = 0 := h0.symm
      rw [hut2, hut4, show (2 * Real.sin (u / 2)) ^ 2 = 4 * (Real.sin t) ^ 2 by
        rw [← hsin_sq_eq]; ring, hu0, Real.sin_zero]
      norm_num
    · have hsg : t - t ^ 3 / 6 ≤ Real.sin t := (Real.sin_gt_sub_cube ht_pos).le
      have ht2_le : t ^ 2 ≤ 4 := by nlinarith [ht_pos, ht_le]
      have ht3_le : t ^ 3 ≤ 4 * t := by
        calc t ^ 3 = t ^ 2 * t := by ring
          _ ≤ 4 * t := mul_le_mul_of_nonneg_right ht2_le ht_pos.le
      have hnn : 0 ≤ t - t ^ 3 / 6 := by linarith
      have hsq_ge : 4 * (t - t ^ 3 / 6) ^ 2 ≤ 4 * (Real.sin t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hsg 2) (by norm_num)
      have hexp : 4 * (t - t ^ 3 / 6) ^ 2 =
          4 * t ^ 2 - (4 / 3 : ℝ) * t ^ 4 + (1 / 9 : ℝ) * t ^ 6 := by ring
      have h4_eq : (2 * Real.sin (u / 2)) ^ 2 = 4 * (Real.sin t) ^ 2 := by
        rw [← hsin_sq_eq]; ring
      have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht 6
      rw [hut2, hut4, h4_eq]
      linarith
  · have ht_gt : 2 < t := not_le.mp ht_le
    have hsin_nn : 0 ≤ (2 * Real.sin (u / 2)) ^ 2 := sq_nonneg _
    have ht2_gt : 4 < t ^ 2 := by nlinarith [ht_gt]
    have hdiff : (1 / 12 : ℝ) * (16 * t ^ 4) - 4 * t ^ 2 =
        (4 / 3 : ℝ) * t ^ 2 * (t ^ 2 - 3) := by ring
    have hpos_rhs : 0 ≤ (4 / 3 : ℝ) * t ^ 2 * (t ^ 2 - 3) :=
      mul_nonneg (by positivity) (by linarith)
    rw [hut2, hut4]
    linarith

/-- **`ISFC2` (`latticeMaxwellModeEigenvalue4D_sub_normSq_le_quartic`).**
    For every `4D` wavevector `k : Fin 4 → ℝ`, `0 ≤ λ(k) ≤ |k| ^ 2` and
    `|(|k| ^ 2) - λ(k)| ≤ (1 / 12) * (|k| ^ 2) ^ 2`, vanishing at `k = 0`. -/
theorem latticeMaxwellModeEigenvalue4D_sub_normSq_le_quartic (k : Fin 4 → ℝ) :
    0 ≤ latticeMaxwellModeEigenvalue4D k ∧
    latticeMaxwellModeEigenvalue4D k ≤ ∑ μ : Fin 4, (k μ) ^ 2 ∧
    |(∑ μ : Fin 4, (k μ) ^ 2) - latticeMaxwellModeEigenvalue4D k| ≤
      (1 / 12 : ℝ) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 ∧
    latticeMaxwellModeEigenvalue4D 0 = 0 := by
  have hnn : 0 ≤ latticeMaxwellModeEigenvalue4D k :=
    Finset.sum_nonneg fun μ _ ↦ sq_nonneg _
  have hle : latticeMaxwellModeEigenvalue4D k ≤ ∑ μ : Fin 4, (k μ) ^ 2 :=
    Finset.sum_le_sum fun μ _ ↦ (sin_half_sq_le_and_sub_quartic (k μ)).1
  have hzero : latticeMaxwellModeEigenvalue4D 0 = 0 := by
    unfold latticeMaxwellModeEigenvalue4D
    simp
  refine ⟨hnn, hle, ?_, hzero⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  unfold latticeMaxwellModeEigenvalue4D
  rw [← Finset.sum_sub_distrib]
  have hsum4 : (∑ μ : Fin 4, (k μ) ^ 4) ≤ (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 := by
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (k 0 * k 1), sq_nonneg (k 0 * k 2), sq_nonneg (k 0 * k 3),
      sq_nonneg (k 1 * k 2), sq_nonneg (k 1 * k 3), sq_nonneg (k 2 * k 3)]
  calc ∑ x : Fin 4, ((k x) ^ 2 - (2 * Real.sin (k x / 2)) ^ 2)
      ≤ ∑ x : Fin 4, (1 / 12 : ℝ) * (k x) ^ 4 :=
        Finset.sum_le_sum fun μ _ ↦ (sin_half_sq_le_and_sub_quartic (k μ)).2.2
    _ = (1 / 12 : ℝ) * ∑ x : Fin 4, (k x) ^ 4 := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 12 : ℝ) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum4 (by norm_num)

/-- **`ISFC2` (`schurModeForm4D_sub_maxwell_and_continuum_le_quartic`).**
    Task B1 `(d1)` smooth-mode `O(k ^ 4)` comparison: for every `a_ker > 0` and every `4D`
    wavevector `k`, `schurModeForm4D a_ker k` agrees with `latticeMaxwellModeEigenvalue4D k` within
    `(1 / a_ker) * (|k| ^ 2) ^ 2` and with `|k| ^ 2` within
    `(1 / a_ker + 1 / 12) * (|k| ^ 2) ^ 2`, with exact identity
    `schurModeForm4D a_ker k - λ(k) = -(λ(k) ^ 2 / (a_ker + λ(k)))` and
    `schurModeForm4D a_ker 0 = 0`. -/
theorem schurModeForm4D_sub_maxwell_and_continuum_le_quartic
    {a_ker : ℝ} (ha : 0 < a_ker) (k : Fin 4 → ℝ) :
    schurModeForm4D a_ker k - latticeMaxwellModeEigenvalue4D k =
      -((latticeMaxwellModeEigenvalue4D k) ^ 2 / (a_ker + latticeMaxwellModeEigenvalue4D k)) ∧
    |schurModeForm4D a_ker k - latticeMaxwellModeEigenvalue4D k| ≤
      (1 / a_ker) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 ∧
    |schurModeForm4D a_ker k - ∑ μ : Fin 4, (k μ) ^ 2| ≤
      (1 / a_ker + 1 / 12) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 ∧
    schurModeForm4D a_ker 0 = 0 := by
  obtain ⟨hnn, hle, hmax_diff, h0⟩ := latticeMaxwellModeEigenvalue4D_sub_normSq_le_quartic k
  set lam : ℝ := latticeMaxwellModeEigenvalue4D k
  have hden : 0 < a_ker + lam := by linarith
  have hid : schurModeForm4D a_ker k - lam = -(lam ^ 2 / (a_ker + lam)) := by
    change (a_ker * lam) / (a_ker + lam) - lam = -(lam ^ 2 / (a_ker + lam))
    field_simp [hden.ne']
    ring
  have hschur_diff : |schurModeForm4D a_ker k - lam| ≤
      (1 / a_ker) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 := by
    rw [hid, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg lam) hden.le)]
    have h1 : lam ^ 2 / (a_ker + lam) ≤ lam ^ 2 / a_ker :=
      div_le_div_of_nonneg_left (sq_nonneg lam) ha (by linarith)
    have h2 : lam ^ 2 ≤ (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    calc lam ^ 2 / (a_ker + lam) ≤ lam ^ 2 / a_ker := h1
      _ = (1 / a_ker) * lam ^ 2 := by ring
      _ ≤ (1 / a_ker) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have htot_diff : |schurModeForm4D a_ker k - ∑ μ : Fin 4, (k μ) ^ 2| ≤
      (1 / a_ker + 1 / 12) * (∑ μ : Fin 4, (k μ) ^ 2) ^ 2 := by
    have htri := abs_add_le (schurModeForm4D a_ker k - lam)
      (lam - ∑ μ : Fin 4, (k μ) ^ 2)
    rw [sub_add_sub_cancel] at htri
    rw [abs_sub_comm] at hmax_diff
    linarith [htri, hschur_diff, hmax_diff]
  have hz : schurModeForm4D a_ker 0 = 0 := by
    unfold schurModeForm4D
    rw [h0]
    simp
  exact ⟨hid, hschur_diff, htot_diff, hz⟩

/-- **`ISFC2` (`iterBlockSchurForm4D_gauge_zero_and_twoSided_curl`).**
    Packages `MSFC1`'s exact `J`-rung coarse gauge-gradient vanishing and one-step two-sided
    coarse-curl equivalence on doubled `4D` boxes. -/
theorem iterBlockSchurForm4D_gauge_zero_and_twoSided_curl
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (aSeq : ℕ → ℝ) (ha : ∀ k, 0 ≤ aSeq k) (J : ℕ)
    {N0 : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)]
    (g : Site4D (scaleBox4D 1 N0) → E)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (Y : Link4D (scaleBox4D 1 N0) → E) :
    iterBlockSchurForm4D E aSeq J (scaleBox4D 1 N0) (latticeGrad4D g) = 0 ∧
    min (1 / 18444 : ℝ) (a₀ / 72) *
        ∑ P : Plaquette4D (scaleBox4D 1 N0), ‖linPlaqCurl Y P‖ ^ 2 ≤
      blockSchurStepForm4D (Nc := scaleBox4D 1 N0) (Nf := scaleBox4D 1 (scaleBox4D 1 N0))
        (fun _ ↦ rfl) a₀ (fun A ↦ ∑ p, ‖linPlaqCurl A p‖ ^ 2) Y ∧
    blockSchurStepForm4D (Nc := scaleBox4D 1 N0) (Nf := scaleBox4D 1 (scaleBox4D 1 N0))
        (fun _ ↦ rfl) a₀ (fun A ↦ ∑ p, ‖linPlaqCurl A p‖ ^ 2) Y ≤
      (1 + 256 * a₀) * ∑ P : Plaquette4D (scaleBox4D 1 N0), ‖linPlaqCurl Y P‖ ^ 2 := by
  have hg0 := (iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha J
    (scaleBox4D 1 N0)).2.2.2.2.1 g
  have h2s := blockSchurStepForm4D_base_two_sided_curl (E := E) (N0 := N0)
    (Nc := scaleBox4D 1 N0) (Nf := scaleBox4D 1 (scaleBox4D 1 N0))
    (fun _ ↦ rfl) (fun _ ↦ rfl) ha₀ Y
  exact ⟨hg0, h2s.2.1, h2s.2.2⟩

/-! ## Section 3 (`ISFC3`). Regional chart fourth-moment `O(1 / β ^ 2)` and `ymExpect4D` weld -/

set_option maxHeartbeats 800000 in
-- regional chart fourth-moment bound at `kappaStapledChart`
/-- **`ISFC3` (`regStapledChart_subgaussian_fourthMoment_invBetaSq_le`).**
    Binds Root 852's `regStapledChartNegLogDensity` (`kappaStapledChart L a_ker β`): on every clean
    collar regional chart box `[-r_sf, r_sf] ^ D_Λ` (`0 < r_sf`, `0 < β`), every `L_f`-Lipschitz
    observable `f` has fourth centred moment at most
    `48 * Real.exp 1 * (8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) ^ 2 / β ^ 2`. -/
theorem regStapledChart_subgaussian_fourthMoment_invBetaSq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align L_f : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G)
        (f : (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align → 0 ≤ L_f →
        Continuous f →
        (∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (f x - f y) ^ 2 ≤ L_f ^ 2 * ∑ i, (x i - y i) ^ 2) →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
          (fun x ↦ (f x -
            boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V) f) ^ 4) ≤
          48 * Real.exp 1 *
            (8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) ^ 2 / β ^ 2 := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hreg⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align L_f W_bg_Λ W_out V f
    ha_pos ha_max hβ_pos hrsf_pos hrplaq hralign hLf hf_cont hf_lip hrm hplaq halign hcap
  obtain ⟨hκ_pos, hW_cont, hW_sc⟩ := hreg hNf Λ W_bg_Λ W_out V ha_pos ha_max hβ_pos.le
    hrsf_pos.le hrplaq hralign hrm hplaq halign hcap
  let D_Λ := regBlockFibreDim L hNf Λ
  let κ := kappaStapledChart L a_ker β
  have hsc_pos : 0 < sharpNonTreeCoercivityConst a_ker := by
    unfold sharpNonTreeCoercivityConst
    positivity
  have hκ_ge : (β / 8) * sharpNonTreeCoercivityConst a_ker ≤ κ := by
    dsimp only [κ]
    unfold kappaStapledChart
    have hkr : 0 ≤ killingRatio L := (killingRatio_pos L).le
    linarith
  have hlt : -r_sf < r_sf := by linarith
  have h4 := subgaussian_boxProbExpect_fourthMoment_le D_Λ hlt
    (V_f := L_f ^ 2 / κ) (by positivity)
    (q_fib := fun d : Fin D_Λ → ℝ ↦ κ * ∑ i : Fin D_Λ, (d i) ^ 2)
    (fun d ↦ mul_nonneg hκ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    hW_cont hf_cont
    (fun x y hx hy ↦ by
      have hs := hW_sc x y hx hy
      have heq : (κ / 8) * ∑ i : Fin D_Λ, (x i - y i) ^ 2 =
          (κ * ∑ i : Fin D_Λ, (x i - y i) ^ 2) / 8 := by ring
      linarith)
    (fun x y hx hy ↦ by
      have hl := hf_lip x y hx hy
      have heq : (L_f ^ 2 / κ) * (κ * ∑ i : Fin D_Λ, (x i - y i) ^ 2) =
          L_f ^ 2 * ∑ i : Fin D_Λ, (x i - y i) ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ hκ_pos.ne']
      rwa [heq])
  have hVf_le : L_f ^ 2 / κ ≤ (8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) / β := by
    have hlo_pos : 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker := by positivity
    calc L_f ^ 2 / κ ≤ L_f ^ 2 / ((β / 8) * sharpNonTreeCoercivityConst a_ker) :=
          div_le_div_of_nonneg_left (sq_nonneg L_f) hlo_pos hκ_ge
      _ = (8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) / β := by
          field_simp [hβ_pos.ne', hsc_pos.ne']
  have hVf_sq : (L_f ^ 2 / κ) ^ 2 ≤
      (8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) ^ 2 / β ^ 2 := by
    have h1 : (L_f ^ 2 / κ) ^ 2 ≤
        ((8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) / β) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hVf_le 2
    exact h1.trans_eq (div_pow _ _ 2)
  calc boxProbExpect D_Λ (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
          (fun x ↦ (f x -
            boxProbExpect D_Λ (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V) f) ^ 4)
      ≤ 48 * Real.exp 1 * (L_f ^ 2 / κ) ^ 2 := h4
    _ ≤ 48 * Real.exp 1 *
          ((8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) ^ 2 / β ^ 2) :=
        mul_le_mul_of_nonneg_left hVf_sq (by positivity)
    _ = 48 * Real.exp 1 *
          (8 * L_f ^ 2 / sharpNonTreeCoercivityConst a_ker) ^ 2 / β ^ 2 := by ring

/-- **`ISFC3` (`twoRung_integratedSlice_contactStiffness_le_on_ymExpect4D`).**
    Binds `ymExpect4D` and Root 979's two-rung pyramid coarse weight `twoRungCoarseWeight`: at
    sharpnesses `a₁` and `a₀ = a_ker * β` (`0 ≤ a_ker`, `0 ≤ β`), the second variation of the
    two-rung integrated-slice free energy along any coarse-link curve `coarseCurve L ℓ₀ V X` is
    bounded above by `(a_ker * β) * entrySum (X.1 * (X.1 * 1))`. -/
theorem twoRung_integratedSlice_contactStiffness_le_on_ymExpect4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nff : Fin 4 → ℕ) {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nff μ)] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a₁ : ℝ) {a_ker β : ℝ} (ha_ker : 0 ≤ a_ker) (hβ : 0 ≤ β)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ) :
    twoRungCoarseWeight L Nff (Nf := Nf) (Nc := Nc) a₁ (a_ker * β) β V =
      ymExpect4D (carrierRange L) (matrixPlaq L) 0 Nf
        (fun W ↦ firstRungWeight L Nff a₁ β W *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) (a_ker * β)
            W V) ∧
    ∃ D2 : ℝ,
      D2 ≤ (a_ker * β) * entrySum (X.1 * (X.1 * 1)) ∧
      HasDerivAt
        (fun τ : ℝ ↦ -((a_ker * β) *
          softFibreMean (carrierRange L) (matrixPlaq L) 0
            (fun W ↦ firstRungWeight L Nff a₁ β W *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) (a_ker * β)
                W (coarseCurve L ℓ₀ V X τ))
            (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)))
        D2 t := by
  have heq := twoRungCoarseWeight_eq_ymExpect4D L Nff (Nf := Nf) (Nc := Nc) a₁ (a_ker * β) β V
  obtain ⟨D2, hder, hle⟩ := neg_log_twoRungCoarseWeight_second_variation_le L Nff
    (Nf := Nf) (Nc := Nc) a₁ (mul_nonneg ha_ker hβ) β ℓ₀ V X t
  exact ⟨heq, D2, hle, hder⟩

end

end Aperanton.IntegratedSliceStiffnessFormAndCubicRemainder4D
