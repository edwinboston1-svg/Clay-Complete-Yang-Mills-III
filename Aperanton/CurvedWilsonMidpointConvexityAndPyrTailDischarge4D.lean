/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
import Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
import Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

/-!
# Curved Wilson + Haar-Jacobian Midpoint Convexity and Pyramid Tail Discharge
(`Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md` and
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`
(`CWMP1`–`CWMP4`: curved Lie-Haar and interior-forest-gauged Wilson cube midpoint convexity,
unconditional discharge of `BIGS4a`'s convexity and pullback hypotheses across all 20 simple
Lie families, pyramid/free-seam collar weld into `BIGS4b`, and large-angle `-cos` breakdown).

`W = 0` on Duhamel second-difference matrix identities, Leibniz permutation determinant trace
bounds, Barthe–Prékopa–Leindler anisotropic sub-Gamma concentration, and trigonometry.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.

## Summary of Proved Results (`CWMP1`–`CWMP4`)

1. **Curved Haar & Interior-Forest-Gauged Wilson Cube Midpoint Convexity (`CWMP1`):**
   - `negLog_haarExpJacobian_midpoint_convex`: proves via Duhamel midpoint second differences
     of `adIntegral` and Leibniz permutation determinant trace bounds on
     `(M₀⁻¹ * M₊) * (M₀⁻¹ * M₋)` that `-log (haarExpJacobian (chartToLie H hCl x))` is
     strongly midpoint-convex with modulus `killingRatio L / 384 > 0` on `‖x‖ ≤ r_jac(G, L)`.
   - `forestBall_poincare_and_curved_wilson_cube_midpoint_convex`: proves finite-ball
     interior-forest Poincaré (`0` zero modes on `patchNonForestBallLinks` perturbations) and
     proves exact anisotropic midpoint convexity `W((x + y) / 2) ≤ (W x + W y) / 2 -
     (1 / 16) * Q_flat(x - y)` (`= - (1 / 8) * ((1 / 2) * Q_flat(x - y))`) for the full
     curved negative log-density `W(A) = wilsonAction4D - ∑ log haarExpJacobian`, both
     uniformly in `R` when `β * r_sf ≤ c_Haar(G, L)` and at `r_sf = c_0 / √β` for all
     `β ≥ β_0(G, L, R)`.
2. **Hypothesis-Free Small-Field Dirichlet-Ball & Translated Non-Comb Gauge-Fixed Sub-Gamma
   MGF Across All 20 Families (`CWMP2`):**
   Proves interior-gauge orbit invariance of `ballForestGaugeSlice`, pushes `probHaar G` to
   `probHaar (carrierRange L)` via `probHaar_map_carrierOnto`, discharges `hW_sc`, `hpull`, and
   `hu_lip` of `BIGS4a` unconditionally on `ballForestExpCubeEvent` across all `20`
   `CompactSimpleGaugeFamily` tags, and composes `BIGS1` + `BIGS2` + `BIGS3b` directly on the
   non-comb gauge-fixed integral over translated cubes (`CWMP2c`).
3. **Pyramid Laplace MGF, `FSSD` / `SDSD` Collar Weld, & `{2r+1, 2r+2}` Same-Collar Riccati
   Cascade (`CWMP3`):**
   Combines `CWMP2` (eventually unconditional along `β_sc → +∞` at fixed `R₀`), `FSSD`
   (`hcw_shift = 0` decoupling), and `SDSD` (`3750 * R ^ 4` boundary ceiling) with
   `fixedOctave_pyr_subgamma_to_hoffB_weld`, and proves strict `{2r+1, 2r+2}` 8-face collar
   locality and interior-annulus `V r` support for the `RP2` dyadic shell MGF cascade (`CWMP3c`).
4. **Concrete `SU(2)` / `SU(3)` Instantiation & `-cos θ` Large-Angle Foil (`CWMP4`):**
   Specializes `CWMP1`–`CWMP3` to `SU2Group` and `SUNGroup 3`, paired with the explicit foil
   `-cos ((2π/3 + π)/2) = √3 / 2 > 3 / 4 = (-cos (2π/3) - cos π) / 2`.

## What this file does not prove (`Law 51`)

* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` (`hmgf_shell`) are not proved.
* Multiscale pyramid collar concentration on `E_col` and bad-collar `L^k` decay in `CWMP3`,
  as well as free-seam covariance decay in `FSSD`, remain explicit conditional hypotheses;
  `CLAY_STATEMENT_4D` remains `OPEN`; the 4D continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

open Filter Set Topology MeasureTheory Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.LieExpHaarJacobian4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.RegionConditionalExpectation4D Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

noncomputable section

/-!
## Section 1A (`CWMP1a`): Duhamel Midpoint Second Differences, Leibniz `det(1 + U)` Trace
Expansion, and Curved Haar-Jacobian Strong Midpoint Convexity
-/

section HaarJacobianMidpointConvexity

open scoped Matrix.Norms.Frobenius

private lemma adIntegral_neg_right {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (-Y) = -adIntegral X Y := by
  unfold adIntegral adKer
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-X)) * (-Y) * NormedSpace.exp (s • X)) =
      fun s ↦ -(NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X)) := by
    funext s; rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [heq, intervalIntegral.integral_neg]

private lemma adIntegral_smul_right {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (c : ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (c • Y) = c • adIntegral X Y := by
  unfold adIntegral adKer
  have heq : (fun s : ℝ ↦
        NormedSpace.exp (s • (-X)) * (c • Y) * NormedSpace.exp (s • X)) =
      fun s ↦ c • (NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X)) := by
    funext s; rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [heq, intervalIntegral.integral_smul]

private lemma frobNorm_smul_real {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob, norm_smul, Real.norm_eq_abs]

private lemma frobNorm_exp_mul_le_two {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : frobNorm A ≤ 1 / 4) (B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A * B) ≤ 2 * frobNorm B ∧
    frobNorm (B * NormedSpace.exp A) ≤ 2 * frobNorm B := by
  have he1 : frobNorm (NormedSpace.exp A - 1) ≤ 1 / 2 :=
    (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hB0 := frobNorm_nonneg B
  refine ⟨?_, ?_⟩
  · have hid : NormedSpace.exp A * B = B + (NormedSpace.exp A - 1) * B := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (NormedSpace.exp A - 1) B).trans
      (mul_le_mul_of_nonneg_right he1 hB0)
    linarith [frobNorm_add_le B ((NormedSpace.exp A - 1) * B)]
  · have hid : B * NormedSpace.exp A = B + B * (NormedSpace.exp A - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le B (NormedSpace.exp A - 1)).trans
      (mul_le_mul_of_nonneg_left he1 hB0)
    linarith [frobNorm_add_le B (B * (NormedSpace.exp A - 1))]

private lemma frobNorm_adIntegral_sub_self_le {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 10) :
    frobNorm (adIntegral X Y - Y) ≤ 6 * frobNorm X * frobNorm Y := by
  have hsub_eq : adIntegral X Y - Y = ∫ s in (0 : ℝ)..1, (adKer X Y s - Y) := by
    have hY_eq : Y = ∫ _s in (0 : ℝ)..1, Y := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hint := intervalIntegral.integral_sub (μ := volume)
      ((continuous_adKer X Y).intervalIntegrable 0 1)
      ((continuous_const : Continuous fun _ : ℝ ↦ Y).intervalIntegrable 0 1)
    rw [← hY_eq] at hint
    exact hint.symm
  rw [hsub_eq, frobNorm_eq_frob]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - Y‖ ≤ 6 * frobNorm X * frobNorm Y := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_le1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
    rw [← frobNorm_eq_frob]
    unfold adKer
    have hid : NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X) - Y =
        ((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X) +
          Y * (NormedSpace.exp (s • X) - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hid]
    have hsX : frobNorm (s • X) ≤ frobNorm X := by
      rw [frobNorm_smul_real]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have hsnX : frobNorm (s • (-X)) ≤ frobNorm X := by
      rw [frobNorm_smul_real, frobNorm_neg]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have he1 := (frobNorm_exp_sub_one_le (hsnX.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hsnX zero_le_two)
    have he2 := (frobNorm_exp_sub_one_le (hsX.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hsX zero_le_two)
    have hm1 : frobNorm (((NormedSpace.exp (s • (-X)) - 1) * Y) *
          NormedSpace.exp (s • X)) ≤ 4 * frobNorm X * frobNorm Y := by
      have hr := (frobNorm_exp_mul_le_two (hsX.trans (by linarith))
        ((NormedSpace.exp (s • (-X)) - 1) * Y)).2
      have hl := (frobNorm_mul_le _ Y).trans
        (mul_le_mul_of_nonneg_right he1 (frobNorm_nonneg Y))
      linarith
    have hm2 : frobNorm (Y * (NormedSpace.exp (s • X) - 1)) ≤
        2 * frobNorm X * frobNorm Y := by
      have h := (frobNorm_mul_le Y _).trans
        (mul_le_mul_of_nonneg_left he2 (frobNorm_nonneg Y))
      linarith
    linarith [frobNorm_add_le
      (((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X))
      (Y * (NormedSpace.exp (s • X) - 1))]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

/-- Dimension-free Duhamel odd-difference and midpoint second-difference bounds for
    `NormedSpace.exp (M ± H)` whenever `frobNorm M + frobNorm H ≤ r ≤ 1 / 10`. -/
private lemma exp_midpoint_first_and_second_diff_le {d : ℕ}
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hMH : frobNorm M + frobNorm H ≤ r) :
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) ≤
      22 * r * frobNorm H ∧
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) ≤
      94 * r * frobNorm H ^ 2 := by
  have hM_nn := frobNorm_nonneg M
  have hH_nn := frobNorm_nonneg H
  have hM10 : frobNorm M ≤ 1 / 10 := by linarith
  have hH10 : frobNorm H ≤ 1 / 10 := by linarith
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith
  have hexpM_sub1 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hodd_bound : ∀ {A B : Matrix (Fin d) (Fin d) ℂ},
      frobNorm A + frobNorm B ≤ r →
      frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B) ≤
        22 * r * frobNorm B := by
    intro A B hAB
    have hA_nn := frobNorm_nonneg A
    have hB_nn := frobNorm_nonneg B
    have hA10 : frobNorm A ≤ 1 / 10 := by linarith
    have hB10 : frobNorm B ≤ 1 / 10 := by linarith
    have hA4 : frobNorm A ≤ 1 / 4 := by linarith
    have hd_pos := exp_add_sub_first_order_le hA10 hB10
    have hd_neg := exp_add_sub_first_order_le hA10
      (by simpa using hB10 : frobNorm (-B) ≤ 1 / 10)
    rw [frobNorm_neg] at hd_neg
    set R_p := NormedSpace.exp (-A) * NormedSpace.exp (A + B) - 1 - adIntegral A B
    set R_m := NormedSpace.exp (-A) * NormedSpace.exp (A + (-B)) - 1 - adIntegral A (-B)
    have hdiff_id : (1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B =
        NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
          NormedSpace.exp A * (adIntegral A B - B) +
          (NormedSpace.exp A - 1) * B := by
      have hp_eq : NormedSpace.exp (A + B) =
          NormedSpace.exp A * (1 + adIntegral A B + R_p) := by
        have h1 : 1 + adIntegral A B + R_p =
            NormedSpace.exp (-A) * NormedSpace.exp (A + B) := by
          dsimp only [R_p]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      have hm_eq : NormedSpace.exp (A - B) =
          NormedSpace.exp A * (1 - adIntegral A B + R_m) := by
        have h1 : 1 - adIntegral A B + R_m =
            NormedSpace.exp (-A) * NormedSpace.exp (A - B) := by
          dsimp only [R_m]
          rw [adIntegral_neg_right, ← sub_eq_add_neg A B]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      rw [hp_eq, hm_eq]
      have hlin : (1 + adIntegral A B + R_p) - (1 - adIntegral A B + R_m) =
          (2 : ℝ) • adIntegral A B + (R_p - R_m) := by
        rw [two_smul]; abel
      rw [← Matrix.mul_sub, hlin, Matrix.mul_add, smul_add, ← Matrix.mul_smul, smul_smul]
      norm_num
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [hdiff_id]
    have hR_le : frobNorm ((1 / 2 : ℝ) • (R_p - R_m)) ≤ 4 * frobNorm B ^ 2 := by
      rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [frobNorm_sub_le R_p R_m]
    have t1 : frobNorm (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m))) ≤
        8 * r * frobNorm B := by
      have hm := (frobNorm_exp_mul_le_two hA4 _).1.trans
        (mul_le_mul_of_nonneg_left hR_le zero_le_two)
      have hBr : frobNorm B ≤ r := by linarith
      nlinarith
    have t2 : frobNorm (NormedSpace.exp A * (adIntegral A B - B)) ≤
        12 * r * frobNorm B := by
      have hadB : frobNorm (adIntegral A B - B) ≤ 6 * frobNorm A * frobNorm B :=
        frobNorm_adIntegral_sub_self_le hA10
      have hm := (frobNorm_exp_mul_le_two hA4 (adIntegral A B - B)).1.trans
        (mul_le_mul_of_nonneg_left hadB zero_le_two)
      have hAr : frobNorm A ≤ r := by linarith
      nlinarith
    have t3 : frobNorm ((NormedSpace.exp A - 1) * B) ≤ 2 * r * frobNorm B := by
      have heA : frobNorm (NormedSpace.exp A - 1) ≤ 2 * r :=
        (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
      exact (frobNorm_mul_le _ B).trans (mul_le_mul_of_nonneg_right heA hB_nn)
    have htri1 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
        NormedSpace.exp A * (adIntegral A B - B))
      ((NormedSpace.exp A - 1) * B)
    have htri2 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)))
      (NormedSpace.exp A * (adIntegral A B - B))
    linarith
  refine ⟨hodd_bound hMH, ?_⟩
  -- Part 2: Midpoint second difference via `exp_add_sub_first_order_eq` at `±H`
  have hid_duhamel : NormedSpace.exp (-M) *
        ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
          NormedSpace.exp M) =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-M)) * H *
        ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H)))) := by
    have hp := exp_add_sub_first_order_eq M H
    have hm := exp_add_sub_first_order_eq M (-H)
    rw [adIntegral_neg_right, sub_neg_eq_add, ← sub_eq_add_neg M H] at hm
    have hsum : NormedSpace.exp (-M) * (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
          (2 : ℝ) • NormedSpace.exp M) =
        (NormedSpace.exp (-M) * NormedSpace.exp (M + H) - 1 - adIntegral M H) +
          (NormedSpace.exp (-M) * NormedSpace.exp (M - H) - 1 + adIntegral M H) := by
      have hexp_inv : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
        simpa only [neg_neg] using exp_mul_exp_neg (-M)
      rw [two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, hexp_inv]
      abel
    have hsmul : NormedSpace.exp (-M) *
          ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
            NormedSpace.exp M) =
        (1 / 2 : ℝ) • (NormedSpace.exp (-M) *
          (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
            (2 : ℝ) • NormedSpace.exp M)) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
        smul_sub, smul_smul]
      norm_num
    rw [hsmul, hsum, hp, hm]
    have hc1 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M + H)).sub (continuous_exp_smul M))
    have hc2 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * (-H) *
          (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M - H)).sub (continuous_exp_smul M))
    have hi1 := hc1.intervalIntegrable (μ := volume) 0 1
    have hi2 := hc2.intervalIntegrable (μ := volume) 0 1
    have hint_eq := intervalIntegral.integral_add hi1 hi2
    have hsmul_int := intervalIntegral.integral_smul (1 / 2 : ℝ)
      (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
            (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M)) +
          NormedSpace.exp (s • (-M)) * (-H) *
            (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M)))
      (a := 0) (b := 1) (μ := volume)
    rw [← hint_eq, ← hsmul_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul]
    congr 1
    simp only [Matrix.mul_sub]
    abel
  have hH2_int : (1 / 2 : ℝ) • (H ^ 2) = ∫ s in (0 : ℝ)..1, s • (H ^ 2) := by
    have hint : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral.integral_smul_const, hint]
  set Δ₂ := NormedSpace.exp (-M) *
    ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
      NormedSpace.exp M) - (1 / 2 : ℝ) • (H ^ 2)
  have hΔ₂_le : frobNorm Δ₂ ≤ 46 * r * frobNorm H ^ 2 := by
    dsimp only [Δ₂]
    rw [hid_duhamel, hH2_int]
    have hc_l : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
            NormedSpace.exp (s • (M - H))))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        (((continuous_exp_smul (M + H)).sub
          (continuous_exp_smul (M - H))).const_smul (1 / 2 : ℝ))
    have hc_r : Continuous (fun s : ℝ ↦ s • (H ^ 2)) :=
      continuous_id.smul continuous_const
    have hi_l := hc_l.intervalIntegrable (μ := volume) 0 1
    have hi_r := hc_r.intervalIntegrable (μ := volume) 0 1
    rw [← intervalIntegral.integral_sub hi_l hi_r, frobNorm_eq_frob]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖NormedSpace.exp (s • (-M)) * H *
            ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
              NormedSpace.exp (s • (M - H)))) - s • (H ^ 2)‖ ≤
          46 * r * frobNorm H ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
      rw [← frobNorm_eq_frob]
      set W_s := (1 / 2 : ℝ) • (NormedSpace.exp (s • M + s • H) -
        NormedSpace.exp (s • M - s • H))
      have hWs_eq : (1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H))) = W_s := by
        dsimp only [W_s]; rw [smul_add, smul_sub s M H]
      rw [hWs_eq]
      have hsMH : frobNorm (s • M) + frobNorm (s • H) ≤ r := by
        rw [frobNorm_smul_real, frobNorm_smul_real]
        nlinarith
      have hWs_sub : frobNorm (W_s - s • H) ≤ 22 * r * frobNorm H := by
        have hb := hodd_bound hsMH
        have hsH : frobNorm (s • H) ≤ frobNorm H := by
          rw [frobNorm_smul_real]
          exact mul_le_of_le_one_left hH_nn hs_abs
        exact hb.trans (mul_le_mul_of_nonneg_left hsH (by linarith))
      have hid_s : NormedSpace.exp (s • (-M)) * H * W_s - s • (H ^ 2) =
          NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)) +
            (NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)) := by
        have hH_s : H * (s • H) = s • (H ^ 2) := by rw [Matrix.mul_smul, sq]
        rw [Matrix.mul_sub, hH_s, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]
        abel
      rw [hid_s]
      have hsnM4 : frobNorm (s • (-M)) ≤ 1 / 4 := by
        rw [frobNorm_smul_real, frobNorm_neg]; nlinarith
      have hsnM_sub1 : frobNorm (NormedSpace.exp (s • (-M)) - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith)).trans ?_
        rw [frobNorm_smul_real, frobNorm_neg]; nlinarith
      have q1 : frobNorm (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H))) ≤
          44 * r * frobNorm H ^ 2 := by
        have hm := (frobNorm_exp_mul_le_two hsnM4 _).1.trans
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le H _).trans
            (mul_le_mul_of_nonneg_left hWs_sub hH_nn)) zero_le_two)
        linarith [show 2 * (frobNorm H * (22 * r * frobNorm H)) =
          44 * r * frobNorm H ^ 2 by ring]
      have q2 : frobNorm ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2))) ≤
          2 * r * frobNorm H ^ 2 := by
        have hsH2 : frobNorm (s • (H ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real, sq, sq]
          exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs_abs).trans
            (frobNorm_mul_le H H)
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hsnM_sub1 hsH2 (frobNorm_nonneg _)
            (by linarith)).trans_eq (by ring))
      linarith [frobNorm_add_le
        (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)))
        ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)))]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hmul_id : (1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2) =
      NormedSpace.exp M * Δ₂ + (NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)) := by
    dsimp only [Δ₂]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, exp_mul_exp_neg M, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [hmul_id]
  have m1 : frobNorm (NormedSpace.exp M * Δ₂) ≤ 92 * r * frobNorm H ^ 2 := by
    have hm := (frobNorm_exp_mul_le_two hM4 Δ₂).1.trans
      (mul_le_mul_of_nonneg_left hΔ₂_le zero_le_two)
    linarith
  have m2 : frobNorm ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2))) ≤
      2 * r * frobNorm H ^ 2 := by
    have hH2 : frobNorm ((1 / 2 : ℝ) • (H ^ 2)) ≤ frobNorm H ^ 2 := by
      rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      linarith [frobNorm_mul_le H H, frobNorm_nonneg (H * H)]
    exact (frobNorm_mul_le _ _).trans
      ((mul_le_mul hexpM_sub1 hH2 (frobNorm_nonneg _) (by linarith)).trans_eq (by ring))
  linarith [frobNorm_add_le (NormedSpace.exp M * Δ₂)
    ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)))]



private lemma prod_pair_midpoint_and_odd_diff {d : ℕ}
    (Ap Am A0 Bp Bm B0 : Matrix (Fin d) (Fin d) ℂ) :
    (1 / 2 : ℝ) • (Ap * Bp - Am * Bm) =
      (A0 + ((1 / 2 : ℝ) • (Ap + Am) - A0)) * ((1 / 2 : ℝ) • (Bp - Bm)) +
        ((1 / 2 : ℝ) • (Ap - Am)) * (B0 + ((1 / 2 : ℝ) • (Bp + Bm) - B0)) ∧
    (1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - A0 * B0 =
      ((1 / 2 : ℝ) • (Ap + Am) - A0) * B0 +
        A0 * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap + Am) - A0) * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap - Am)) * ((1 / 2 : ℝ) • (Bp - Bm)) := by
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hAp : Ap = (A0 + dA2) + dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hAm : Am = (A0 + dA2) - dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBp : Bp = (B0 + dB2) + dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBm : Bm = (B0 + dB2) - dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  set X_ev := (A0 + dA2) * (B0 + dB2) + dA1 * dB1
  set Y_od := (A0 + dA2) * dB1 + dA1 * (B0 + dB2)
  have hexp_p : ((A0 + dA2) + dA1) * ((B0 + dB2) + dB1) = X_ev + Y_od := by
    dsimp only [X_ev, Y_od]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
  have hexp_m : ((A0 + dA2) - dA1) * ((B0 + dB2) - dB1) = X_ev - Y_od := by
    dsimp only [X_ev, Y_od]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]; abel
  constructor
  · conv_lhs => rw [hAp, hAm, hBp, hBm, hexp_p, hexp_m]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  · conv_lhs => rw [hAp, hAm, hBp, hBm, hexp_p, hexp_m]
    have hsum2 : (1 / 2 : ℝ) • ((X_ev + Y_od) + (X_ev - Y_od)) = X_ev := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hsum2]
    dsimp only [X_ev]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel

private lemma adIntegral_midpoint_first_and_second_diff_le {d : ℕ}
    {M H Y : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hMH : frobNorm M + frobNorm H ≤ r)
    (hY : frobNorm Y ≤ 1) :
    frobNorm ((1 / 2 : ℝ) • (adIntegral (M + H) Y - adIntegral (M - H) Y) -
        (-(1 / 2 : ℝ) • commIter H 1 Y)) ≤
      200 * r * frobNorm H ∧
    frobNorm ((1 / 2 : ℝ) • (adIntegral (M + H) Y + adIntegral (M - H) Y) -
        adIntegral M Y - (1 / 6 : ℝ) • commIter H 2 Y) ≤
      620 * r * frobNorm H ^ 2 := by
  have hM_nn := frobNorm_nonneg M
  have hH_nn := frobNorm_nonneg H
  have hY_nn := frobNorm_nonneg Y
  have hr_nn : 0 ≤ r := (add_nonneg hM_nn hH_nn).trans hMH
  have hH_r : frobNorm H ≤ r := by linarith
  have hM_r : frobNorm M ≤ r := by linarith
  have hint_s : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have hint_s2 : ∫ s in (0 : ℝ)..1, (s ^ 2 / 2 : ℝ) = (1 / 6 : ℝ) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (x ^ 2 / 2) x := fun x ↦
      ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (((continuous_pow 2).div_const 2).intervalIntegrable 0 1)]
    norm_num
  constructor
  · have hint_eq1 : (1 / 2 : ℝ) • (adIntegral (M + H) Y - adIntegral (M - H) Y) -
          (-(1 / 2 : ℝ) • commIter H 1 Y) =
        ∫ s in (0 : ℝ)..1,
          ((1 / 2 : ℝ) • (adKer (M + H) Y s - adKer (M - H) Y s) -
            (-s) • commIter H 1 Y) := by
      have hc1 : (-(1 / 2 : ℝ) • commIter H 1 Y) =
          ∫ s in (0 : ℝ)..1, (-s) • commIter H 1 Y := by
        have hns : (∫ s in (0 : ℝ)..1, -s) = -(1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_neg, hint_s]
        rw [intervalIntegral.integral_smul_const, hns]
      have hi_p := (continuous_adKer (M + H) Y).intervalIntegrable (μ := volume) 0 1
      have hi_m := (continuous_adKer (M - H) Y).intervalIntegrable (μ := volume) 0 1
      have hc_1 : Continuous
          (fun s : ℝ ↦ (1 / 2 : ℝ) • (adKer (M + H) Y s - adKer (M - H) Y s)) :=
        ((continuous_adKer (M + H) Y).sub
          (continuous_adKer (M - H) Y)).const_smul (1 / 2 : ℝ)
      have hi1 := hc_1.intervalIntegrable (μ := volume) 0 1
      have hc_2 : Continuous (fun s : ℝ ↦ (-s) • commIter H 1 Y) :=
        continuous_id.neg.smul continuous_const
      have hi2 := hc_2.intervalIntegrable (μ := volume) 0 1
      symm
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_smul,
        intervalIntegral.integral_sub hi_p hi_m, ← hc1]
      rfl
    rw [hint_eq1, frobNorm_eq_frob]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 / 2 : ℝ) • (adKer (M + H) Y s - adKer (M - H) Y s) -
            (-s) • commIter H 1 Y‖ ≤ 200 * r * frobNorm H := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
      rw [← frobNorm_eq_frob]
      set Ap := NormedSpace.exp ((-s) • M + (-s) • H)
      set Am := NormedSpace.exp ((-s) • M - (-s) • H)
      set A0 := NormedSpace.exp ((-s) • M)
      set Ep := NormedSpace.exp (s • M + s • H)
      set Em := NormedSpace.exp (s • M - s • H)
      set E0 := NormedSpace.exp (s • M)
      have hadp : adKer (M + H) Y s = Ap * (Y * Ep) := by
        unfold adKer; dsimp only [Ap, Ep]
        have he1 : s • (-(M + H)) = (-s) • M + (-s) • H := by
          ext i j; simp [Complex.real_smul]; ring
        rw [he1, smul_add, Matrix.mul_assoc]
      have hadm : adKer (M - H) Y s = Am * (Y * Em) := by
        unfold adKer; dsimp only [Am, Em]
        have he1 : s • (-(M - H)) = (-s) • M - (-s) • H := by
          ext i j; simp [Complex.real_smul]; ring
        rw [he1, smul_sub, Matrix.mul_assoc]
      rw [hadp, hadm, (prod_pair_midpoint_and_odd_diff Ap Am A0 (Y * Ep) (Y * Em) (Y * E0)).1]
      have hsMH_p : frobNorm (s • M) + frobNorm (s • H) ≤ r := by
        rw [frobNorm_smul_real, frobNorm_smul_real]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have hsMH_n : frobNorm ((-s) • M) + frobNorm ((-s) • H) ≤ r := by
        rw [frobNorm_smul_real, frobNorm_smul_real, abs_neg]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      obtain ⟨hdA1, hdA2⟩ := exp_midpoint_first_and_second_diff_le hr_le hsMH_n
      obtain ⟨hdE1, hdE2⟩ := exp_midpoint_first_and_second_diff_le hr_le hsMH_p
      set dA1 := (1 / 2 : ℝ) • (Ap - Am)
      set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
      set dE1 := (1 / 2 : ℝ) • (Ep - Em)
      set dE2 := (1 / 2 : ℝ) • (Ep + Em) - E0
      have hdB1_eq : (1 / 2 : ℝ) • (Y * Ep - Y * Em) = Y * dE1 := by
        dsimp only [dE1]; rw [← Matrix.mul_sub, Matrix.mul_smul]
      have hdB2_eq : (1 / 2 : ℝ) • (Y * Ep + Y * Em) - Y * E0 = Y * dE2 := by
        dsimp only [dE2]; rw [← Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
      rw [hdB1_eq, hdB2_eq]
      have hcomm1 : (-s) • commIter H 1 Y = Y * (s • H) + ((-s) • H) * Y := by
        dsimp only [commIter]
        rw [smul_sub, Matrix.mul_smul, smul_mul_assoc, neg_smul, neg_smul, sub_neg_eq_add,
          add_comm]
      rw [hcomm1]
      have hsplit : (A0 + dA2) * (Y * dE1) + dA1 * (Y * E0 + Y * dE2) -
            (Y * (s • H) + ((-s) • H) * Y) =
          A0 * (Y * (dE1 - s • H)) + (A0 - 1) * (Y * (s • H)) +
            dA2 * (Y * dE1) + (dA1 - (-s) • H) * (Y * E0) +
            ((-s) • H) * (Y * (E0 - 1)) + dA1 * (Y * dE2) := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one]
        abel
      rw [hsplit]
      have hsH : frobNorm (s • H) ≤ frobNorm H := by
        rw [frobNorm_smul_real]; exact mul_le_of_le_one_left hH_nn hs_abs
      have hnsH : frobNorm ((-s) • H) ≤ frobNorm H := by
        rw [frobNorm_smul_real, abs_neg]; exact mul_le_of_le_one_left hH_nn hs_abs
      have hA0_4 : frobNorm ((-s) • M) ≤ 1 / 4 := by
        rw [frobNorm_smul_real, abs_neg]
        nlinarith only [hs_abs, hM_r, hr_le, hM_nn]
      have hE0_4 : frobNorm (s • M) ≤ 1 / 4 := by
        rw [frobNorm_smul_real]
        nlinarith only [hs_abs, hM_r, hr_le, hM_nn]
      have hA0_1 : frobNorm (A0 - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith only [hA0_4])).trans ?_
        rw [frobNorm_smul_real, abs_neg]
        nlinarith only [hs_abs, hM_r, hM_nn]
      have hE0_1 : frobNorm (E0 - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith only [hE0_4])).trans ?_
        rw [frobNorm_smul_real]
        nlinarith only [hs_abs, hM_r, hM_nn]
      have hdE1_b : frobNorm dE1 ≤ 4 * frobNorm H := by
        have h := frobNorm_add_le (dE1 - s • H) (s • H)
        rw [sub_add_cancel] at h
        have h1 : frobNorm (dE1 - s • H) ≤ 22 * r * frobNorm H :=
          hdE1.trans (mul_le_mul_of_nonneg_left hsH (by positivity))
        nlinarith only [h, h1, hsH, hr_le, hH_nn]
      have hdA1_b : frobNorm dA1 ≤ 4 * frobNorm H := by
        have h := frobNorm_add_le (dA1 - (-s) • H) ((-s) • H)
        rw [sub_add_cancel] at h
        have h1 : frobNorm (dA1 - (-s) • H) ≤ 22 * r * frobNorm H :=
          hdA1.trans (mul_le_mul_of_nonneg_left hnsH (by positivity))
        nlinarith only [h, h1, hnsH, hr_le, hH_nn]
      have hdA2_b : frobNorm dA2 ≤ 11 * frobNorm H ^ 2 := by
        have h := frobNorm_add_le (dA2 - (1 / 2 : ℝ) • (((-s) • H) ^ 2))
          ((1 / 2 : ℝ) • (((-s) • H) ^ 2))
        rw [sub_add_cancel] at h
        have h1 : frobNorm (dA2 - (1 / 2 : ℝ) • (((-s) • H) ^ 2)) ≤
            94 * r * frobNorm H ^ 2 :=
          hdA2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (frobNorm_nonneg _) hnsH 2) (by positivity))
        have h2 : frobNorm ((1 / 2 : ℝ) • (((-s) • H) ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
          have hp := (frobNorm_mul_le _ _).trans (mul_le_mul hnsH hnsH
            (frobNorm_nonneg _) hH_nn)
          have hnn := frobNorm_nonneg (((-s) • H) * ((-s) • H))
          linarith only [hp, hnn]
        have hsq_nn : 0 ≤ frobNorm H ^ 2 := sq_nonneg _
        nlinarith only [h, h1, h2, hr_le, hsq_nn]
      have hdE2_b : frobNorm dE2 ≤ 11 * frobNorm H ^ 2 := by
        have h := frobNorm_add_le (dE2 - (1 / 2 : ℝ) • ((s • H) ^ 2))
          ((1 / 2 : ℝ) • ((s • H) ^ 2))
        rw [sub_add_cancel] at h
        have h1 : frobNorm (dE2 - (1 / 2 : ℝ) • ((s • H) ^ 2)) ≤
            94 * r * frobNorm H ^ 2 :=
          hdE2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (frobNorm_nonneg _) hsH 2) (by positivity))
        have h2 : frobNorm ((1 / 2 : ℝ) • ((s • H) ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
          have hp := (frobNorm_mul_le _ _).trans (mul_le_mul hsH hsH
            (frobNorm_nonneg _) hH_nn)
          have hnn := frobNorm_nonneg ((s • H) * (s • H))
          linarith only [hp, hnn]
        have hsq_nn : 0 ≤ frobNorm H ^ 2 := sq_nonneg _
        nlinarith only [h, h1, h2, hr_le, hsq_nn]
      have b1 : frobNorm (A0 * (Y * (dE1 - s • H))) ≤ 44 * r * frobNorm H := by
        have hY_d : frobNorm (Y * (dE1 - s • H)) ≤ frobNorm (dE1 - s • H) :=
          (frobNorm_mul_le Y (dE1 - s • H)).trans
            (mul_le_of_le_one_left (frobNorm_nonneg (dE1 - s • H)) hY)
        have h := (frobNorm_exp_mul_le_two hA0_4 (Y * (dE1 - s • H))).1.trans
          (mul_le_mul_of_nonneg_left hY_d zero_le_two)
        have h1 : frobNorm (dE1 - s • H) ≤ 22 * r * frobNorm H :=
          hdE1.trans (mul_le_mul_of_nonneg_left hsH (by positivity))
        linarith only [h, h1]
      have b2 : frobNorm ((A0 - 1) * (Y * (s • H))) ≤ 2 * r * frobNorm H := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hA0_1
          ((frobNorm_mul_le Y _).trans
            ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans hsH))
          (frobNorm_nonneg _) (by positivity))
        linarith only [h]
      have b3 : frobNorm (dA2 * (Y * dE1)) ≤ 44 * r * frobNorm H := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hdA2_b
          ((frobNorm_mul_le Y _).trans ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans
            hdE1_b)) (frobNorm_nonneg _) (by positivity))
        have hHr2 : frobNorm H ^ 2 * frobNorm H ≤ r * frobNorm H := by
          have h1 : frobNorm H ^ 2 ≤ r := by
            have hle1 : frobNorm H ≤ 1 := by linarith only [hH_r, hr_le]
            nlinarith only [hH_r, hle1, hH_nn]
          exact mul_le_mul_of_nonneg_right h1 hH_nn
        have hm := mul_le_mul_of_nonneg_left hHr2 (by norm_num : (0 : ℝ) ≤ 44)
        have hrw : 11 * frobNorm H ^ 2 * (4 * frobNorm H) =
            44 * (frobNorm H ^ 2 * frobNorm H) := by ring
        linarith only [h, hm, hrw]
      have b4 : frobNorm ((dA1 - (-s) • H) * (Y * E0)) ≤ 44 * r * frobNorm H := by
        have hYE0 : frobNorm (Y * E0) ≤ 2 :=
          (frobNorm_exp_mul_le_two hE0_4 Y).2.trans (by linarith only [hY])
        have h1 : frobNorm (dA1 - (-s) • H) ≤ 22 * r * frobNorm H :=
          hdA1.trans (mul_le_mul_of_nonneg_left hnsH (by positivity))
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul h1 hYE0
          (frobNorm_nonneg _) (by positivity))
        linarith only [h]
      have b5 : frobNorm (((-s) • H) * (Y * (E0 - 1))) ≤ 2 * r * frobNorm H := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hnsH
          ((frobNorm_mul_le Y _).trans (mul_le_of_le_one_left (frobNorm_nonneg _) hY |>.trans
            hE0_1)) (frobNorm_nonneg _) (by positivity))
        have hrw : frobNorm H * (2 * r) = 2 * r * frobNorm H := by ring
        linarith only [h, hrw]
      have b6 : frobNorm (dA1 * (Y * dE2)) ≤ 44 * r * frobNorm H := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hdA1_b
          ((frobNorm_mul_le Y _).trans ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans
            hdE2_b)) (frobNorm_nonneg _) (by positivity))
        have hHr2 : frobNorm H * frobNorm H ^ 2 ≤ r * frobNorm H := by
          have h1 : frobNorm H ^ 2 ≤ r := by
            have hle1 : frobNorm H ≤ 1 := by linarith only [hH_r, hr_le]
            nlinarith only [hH_r, hle1, hH_nn]
          exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right h1 hH_nn)
        have hm := mul_le_mul_of_nonneg_left hHr2 (by norm_num : (0 : ℝ) ≤ 44)
        linarith only [h, hm]
      -- Triangle inequality over the 6 pieces (`44 + 2 + 40 + 44 + 2 + 40 = 172 ≤ 200`)
      have ht1 := frobNorm_add_le
        (A0 * (Y * (dE1 - s • H)) + (A0 - 1) * (Y * (s • H)) +
          dA2 * (Y * dE1) + (dA1 - (-s) • H) * (Y * E0) +
          ((-s) • H) * (Y * (E0 - 1))) (dA1 * (Y * dE2))
      have ht2 := frobNorm_add_le
        (A0 * (Y * (dE1 - s • H)) + (A0 - 1) * (Y * (s • H)) +
          dA2 * (Y * dE1) + (dA1 - (-s) • H) * (Y * E0))
        (((-s) • H) * (Y * (E0 - 1)))
      have ht3 := frobNorm_add_le
        (A0 * (Y * (dE1 - s • H)) + (A0 - 1) * (Y * (s • H)) + dA2 * (Y * dE1))
        ((dA1 - (-s) • H) * (Y * E0))
      have ht4 := frobNorm_add_le
        (A0 * (Y * (dE1 - s • H)) + (A0 - 1) * (Y * (s • H))) (dA2 * (Y * dE1))
      have ht5 := frobNorm_add_le
        (A0 * (Y * (dE1 - s • H))) ((A0 - 1) * (Y * (s • H)))
      have hrH_nn : 0 ≤ r * frobNorm H := mul_nonneg hr_nn hH_nn
      linarith only [ht1, ht2, ht3, ht4, ht5, b1, b2, b3, b4, b5, b6, hrH_nn]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  · -- Part 2: Midpoint second difference of `adIntegral`
    have hint_eq2 : (1 / 2 : ℝ) • (adIntegral (M + H) Y + adIntegral (M - H) Y) -
          adIntegral M Y - (1 / 6 : ℝ) • commIter H 2 Y =
        ∫ s in (0 : ℝ)..1,
          ((1 / 2 : ℝ) • (adKer (M + H) Y s + adKer (M - H) Y s) - adKer M Y s -
            (s ^ 2 / 2 : ℝ) • commIter H 2 Y) := by
      have hc2 : (1 / 6 : ℝ) • commIter H 2 Y =
          ∫ s in (0 : ℝ)..1, (s ^ 2 / 2 : ℝ) • commIter H 2 Y := by
        rw [intervalIntegral.integral_smul_const, hint_s2]
      have hi_p := (continuous_adKer (M + H) Y).intervalIntegrable (μ := volume) 0 1
      have hi_m := (continuous_adKer (M - H) Y).intervalIntegrable (μ := volume) 0 1
      have hi_0 := (continuous_adKer M Y).intervalIntegrable (μ := volume) 0 1
      have hc_avg : Continuous
          (fun s : ℝ ↦ (1 / 2 : ℝ) • (adKer (M + H) Y s + adKer (M - H) Y s)) :=
        ((continuous_adKer (M + H) Y).add
          (continuous_adKer (M - H) Y)).const_smul (1 / 2 : ℝ)
      have hi_avg := hc_avg.intervalIntegrable (μ := volume) 0 1
      have hc_1 : Continuous (fun s : ℝ ↦
          (1 / 2 : ℝ) • (adKer (M + H) Y s + adKer (M - H) Y s) - adKer M Y s) :=
        hc_avg.sub (continuous_adKer M Y)
      have hi1 := hc_1.intervalIntegrable (μ := volume) 0 1
      have hc_2 : Continuous (fun s : ℝ ↦ (s ^ 2 / 2 : ℝ) • commIter H 2 Y) :=
        ((continuous_pow 2).div_const 2).smul continuous_const
      have hi2 := hc_2.intervalIntegrable (μ := volume) 0 1
      symm
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_sub hi_avg hi_0,
        intervalIntegral.integral_smul,
        intervalIntegral.integral_add hi_p hi_m, ← hc2]
      rfl
    rw [hint_eq2, frobNorm_eq_frob]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 / 2 : ℝ) • (adKer (M + H) Y s + adKer (M - H) Y s) - adKer M Y s -
            (s ^ 2 / 2 : ℝ) • commIter H 2 Y‖ ≤ 620 * r * frobNorm H ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
      rw [← frobNorm_eq_frob]
      set Ap := NormedSpace.exp ((-s) • M + (-s) • H)
      set Am := NormedSpace.exp ((-s) • M - (-s) • H)
      set A0 := NormedSpace.exp ((-s) • M)
      set Ep := NormedSpace.exp (s • M + s • H)
      set Em := NormedSpace.exp (s • M - s • H)
      set E0 := NormedSpace.exp (s • M)
      have hadp : adKer (M + H) Y s = Ap * (Y * Ep) := by
        unfold adKer; dsimp only [Ap, Ep]
        have he1 : s • (-(M + H)) = (-s) • M + (-s) • H := by
          ext i j; simp [Complex.real_smul]; ring
        rw [he1, smul_add, Matrix.mul_assoc]
      have hadm : adKer (M - H) Y s = Am * (Y * Em) := by
        unfold adKer; dsimp only [Am, Em]
        have he1 : s • (-(M - H)) = (-s) • M - (-s) • H := by
          ext i j; simp [Complex.real_smul]; ring
        rw [he1, smul_sub, Matrix.mul_assoc]
      have had0 : adKer M Y s = A0 * (Y * E0) := by
        unfold adKer; dsimp only [A0, E0]
        have he1 : s • (-M) = (-s) • M := by
          ext i j; simp [Complex.real_smul]
        rw [he1, Matrix.mul_assoc]
      rw [hadp, hadm, had0,
        (prod_pair_midpoint_and_odd_diff Ap Am A0 (Y * Ep) (Y * Em) (Y * E0)).2]
      have hsMH_p : frobNorm (s • M) + frobNorm (s • H) ≤ r := by
        rw [frobNorm_smul_real, frobNorm_smul_real]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have hsMH_n : frobNorm ((-s) • M) + frobNorm ((-s) • H) ≤ r := by
        rw [frobNorm_smul_real, frobNorm_smul_real, abs_neg]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      obtain ⟨hdA1, hdA2⟩ := exp_midpoint_first_and_second_diff_le hr_le hsMH_n
      obtain ⟨hdE1, hdE2⟩ := exp_midpoint_first_and_second_diff_le hr_le hsMH_p
      set dA1 := (1 / 2 : ℝ) • (Ap - Am)
      set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
      set dE1 := (1 / 2 : ℝ) • (Ep - Em)
      set dE2 := (1 / 2 : ℝ) • (Ep + Em) - E0
      have hdB1_eq : (1 / 2 : ℝ) • (Y * Ep - Y * Em) = Y * dE1 := by
        dsimp only [dE1]; rw [← Matrix.mul_sub, Matrix.mul_smul]
      have hdB2_eq : (1 / 2 : ℝ) • (Y * Ep + Y * Em) - Y * E0 = Y * dE2 := by
        dsimp only [dE2]; rw [← Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
      rw [hdB1_eq, hdB2_eq]
      set qA := (1 / 2 : ℝ) • (((-s) • H) ^ 2)
      set qE := (1 / 2 : ℝ) • ((s • H) ^ 2)
      have hcomm2 : (s ^ 2 / 2 : ℝ) • commIter H 2 Y =
          qA * Y + Y * qE + ((-s) • H) * (Y * (s • H)) := by
        dsimp only [commIter, qA, qE]
        rw [sq ((-s) • H), sq (s • H), smul_mul_smul_comm, smul_mul_smul_comm,
          neg_mul_neg, ← sq s, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
        rw [Matrix.mul_smul Y s H, Matrix.mul_smul ((-s) • H) s (Y * H),
          smul_mul_assoc (-s) H (Y * H), smul_smul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      rw [hcomm2]
      have hsplit : dA2 * (Y * E0) + A0 * (Y * dE2) + dA2 * (Y * dE2) + dA1 * (Y * dE1) -
            (qA * Y + Y * qE + ((-s) • H) * (Y * (s • H))) =
          (dA2 - qA) * (Y * E0) + qA * (Y * (E0 - 1)) +
            A0 * (Y * (dE2 - qE)) + (A0 - 1) * (Y * qE) +
            dA2 * (Y * dE2) + (dA1 - (-s) • H) * (Y * dE1) +
            ((-s) • H) * (Y * (dE1 - s • H)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [hsplit]
      have hsH : frobNorm (s • H) ≤ frobNorm H := by
        rw [frobNorm_smul_real]; exact mul_le_of_le_one_left hH_nn hs_abs
      have hnsH : frobNorm ((-s) • H) ≤ frobNorm H := by
        rw [frobNorm_smul_real, abs_neg]; exact mul_le_of_le_one_left hH_nn hs_abs
      have hA0_4 : frobNorm ((-s) • M) ≤ 1 / 4 := by
        rw [frobNorm_smul_real, abs_neg]
        nlinarith only [hs_abs, hM_r, hr_le, hM_nn]
      have hE0_4 : frobNorm (s • M) ≤ 1 / 4 := by
        rw [frobNorm_smul_real]
        nlinarith only [hs_abs, hM_r, hr_le, hM_nn]
      have hA0_1 : frobNorm (A0 - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith only [hA0_4])).trans ?_
        rw [frobNorm_smul_real, abs_neg]
        nlinarith only [hs_abs, hM_r, hM_nn]
      have hE0_1 : frobNorm (E0 - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith only [hE0_4])).trans ?_
        rw [frobNorm_smul_real]
        nlinarith only [hs_abs, hM_r, hM_nn]
      have hYE0 : frobNorm (Y * E0) ≤ 2 :=
        (frobNorm_exp_mul_le_two hE0_4 Y).2.trans (by linarith only [hY])
      have hqA_b : frobNorm qA ≤ frobNorm H ^ 2 := by
        dsimp only [qA]
        rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
        have hp := (frobNorm_mul_le _ _).trans (mul_le_mul hnsH hnsH
          (frobNorm_nonneg _) hH_nn)
        have hnn := frobNorm_nonneg (((-s) • H) * ((-s) • H))
        linarith only [hp, hnn]
      have hqE_b : frobNorm qE ≤ frobNorm H ^ 2 := by
        dsimp only [qE]
        rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
        have hp := (frobNorm_mul_le _ _).trans (mul_le_mul hsH hsH
          (frobNorm_nonneg _) hH_nn)
        have hnn := frobNorm_nonneg ((s • H) * (s • H))
        linarith only [hp, hnn]
      have hdA2_sub : frobNorm (dA2 - qA) ≤ 94 * r * frobNorm H ^ 2 :=
        hdA2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (frobNorm_nonneg _) hnsH 2) (by positivity))
      have hdE2_sub : frobNorm (dE2 - qE) ≤ 94 * r * frobNorm H ^ 2 :=
        hdE2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (frobNorm_nonneg _) hsH 2) (by positivity))
      have hdA2_b : frobNorm dA2 ≤ 11 * frobNorm H ^ 2 := by
        have h := frobNorm_add_le (dA2 - qA) qA
        rw [sub_add_cancel] at h
        have hsq_nn : 0 ≤ frobNorm H ^ 2 := sq_nonneg _
        nlinarith only [h, hdA2_sub, hqA_b, hr_le, hsq_nn]
      have hdE2_b : frobNorm dE2 ≤ 11 * frobNorm H ^ 2 := by
        have h := frobNorm_add_le (dE2 - qE) qE
        rw [sub_add_cancel] at h
        have hsq_nn : 0 ≤ frobNorm H ^ 2 := sq_nonneg _
        nlinarith only [h, hdE2_sub, hqE_b, hr_le, hsq_nn]
      have hdE1_sub : frobNorm (dE1 - s • H) ≤ 22 * r * frobNorm H :=
        hdE1.trans (mul_le_mul_of_nonneg_left hsH (by positivity))
      have hdA1_sub : frobNorm (dA1 - (-s) • H) ≤ 22 * r * frobNorm H :=
        hdA1.trans (mul_le_mul_of_nonneg_left hnsH (by positivity))
      have hdE1_b : frobNorm dE1 ≤ 4 * frobNorm H := by
        have h := frobNorm_add_le (dE1 - s • H) (s • H)
        rw [sub_add_cancel] at h
        nlinarith only [h, hdE1_sub, hsH, hr_le, hH_nn]
      have c1 : frobNorm ((dA2 - qA) * (Y * E0)) ≤ 188 * r * frobNorm H ^ 2 := by
        have h := (frobNorm_mul_le _ _).trans
          (mul_le_mul hdA2_sub hYE0 (frobNorm_nonneg _) (by positivity))
        linarith only [h]
      have c2 : frobNorm (qA * (Y * (E0 - 1))) ≤ 2 * r * frobNorm H ^ 2 := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hqA_b
          ((frobNorm_mul_le Y _).trans
            ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans hE0_1))
          (frobNorm_nonneg _) (by positivity))
        have hrw : frobNorm H ^ 2 * (2 * r) = 2 * r * frobNorm H ^ 2 := by ring
        linarith only [h, hrw]
      have c3 : frobNorm (A0 * (Y * (dE2 - qE))) ≤ 188 * r * frobNorm H ^ 2 := by
        have h := (frobNorm_exp_mul_le_two hA0_4 _).1.trans
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le Y _).trans
            ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans hdE2_sub)) zero_le_two)
        linarith only [h]
      have c4 : frobNorm ((A0 - 1) * (Y * qE)) ≤ 2 * r * frobNorm H ^ 2 := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hA0_1
          ((frobNorm_mul_le Y _).trans
            ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans hqE_b))
          (frobNorm_nonneg _) (by positivity))
        linarith only [h]
      have c5 : frobNorm (dA2 * (Y * dE2)) ≤ 121 * r * frobNorm H ^ 2 := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hdA2_b
          ((frobNorm_mul_le Y _).trans
            ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans hdE2_b))
          (frobNorm_nonneg _) (by positivity))
        have hHr2 : frobNorm H ^ 2 ≤ r := by
          have h1 : frobNorm H ≤ 1 := by linarith only [hH_r, hr_le]
          nlinarith only [hH_r, h1, hH_nn]
        have hm := mul_le_mul_of_nonneg_right hHr2 (sq_nonneg (frobNorm H))
        have hrw : 11 * frobNorm H ^ 2 * (11 * frobNorm H ^ 2) =
            121 * (frobNorm H ^ 2 * frobNorm H ^ 2) := by ring
        linarith only [h, hm, hrw]
      have c6 : frobNorm ((dA1 - (-s) • H) * (Y * dE1)) ≤ 88 * r * frobNorm H ^ 2 := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hdA1_sub
          ((frobNorm_mul_le Y _).trans
            ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans hdE1_b))
          (frobNorm_nonneg _) (by positivity))
        have hrw : 22 * r * frobNorm H * (4 * frobNorm H) = 88 * r * frobNorm H ^ 2 := by ring
        linarith only [h, hrw]
      have c7 : frobNorm (((-s) • H) * (Y * (dE1 - s • H))) ≤ 22 * r * frobNorm H ^ 2 := by
        have h := (frobNorm_mul_le _ _).trans (mul_le_mul hnsH
          ((frobNorm_mul_le Y _).trans
            ((mul_le_of_le_one_left (frobNorm_nonneg _) hY).trans hdE1_sub))
          (frobNorm_nonneg _) (by positivity))
        have hrw : frobNorm H * (22 * r * frobNorm H) = 22 * r * frobNorm H ^ 2 := by ring
        linarith only [h, hrw]
      have ht1 := frobNorm_add_le
        ((dA2 - qA) * (Y * E0) + qA * (Y * (E0 - 1)) + A0 * (Y * (dE2 - qE)) +
          (A0 - 1) * (Y * qE) + dA2 * (Y * dE2) + (dA1 - (-s) • H) * (Y * dE1))
        (((-s) • H) * (Y * (dE1 - s • H)))
      have ht2 := frobNorm_add_le
        ((dA2 - qA) * (Y * E0) + qA * (Y * (E0 - 1)) + A0 * (Y * (dE2 - qE)) +
          (A0 - 1) * (Y * qE) + dA2 * (Y * dE2)) ((dA1 - (-s) • H) * (Y * dE1))
      have ht3 := frobNorm_add_le
        ((dA2 - qA) * (Y * E0) + qA * (Y * (E0 - 1)) + A0 * (Y * (dE2 - qE)) +
          (A0 - 1) * (Y * qE)) (dA2 * (Y * dE2))
      have ht4 := frobNorm_add_le
        ((dA2 - qA) * (Y * E0) + qA * (Y * (E0 - 1)) + A0 * (Y * (dE2 - qE)))
        ((A0 - 1) * (Y * qE))
      have ht5 := frobNorm_add_le
        ((dA2 - qA) * (Y * E0) + qA * (Y * (E0 - 1))) (A0 * (Y * (dE2 - qE)))
      have ht6 := frobNorm_add_le ((dA2 - qA) * (Y * E0)) (qA * (Y * (E0 - 1)))
      have hH2_nn : 0 ≤ frobNorm H ^ 2 := sq_nonneg (frobNorm H)
      have hrH2_nn : 0 ≤ r * frobNorm H ^ 2 := mul_nonneg hr_nn hH2_nn
      linarith only [ht1, ht2, ht3, ht4, ht5, ht6, c1, c2, c3, c4, c5, c6, c7, hrH2_nn]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma finset_prod_one_add_sub_sum_le {α : Type*} (s : Finset α)
    {a : α → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : ∀ i ∈ s, |a i| ≤ ε) :
    (|∏ i ∈ s, (1 + a i)| ≤ (2 : ℝ) ^ s.card) ∧
    (|(∏ i ∈ s, (1 + a i)) - 1| ≤ (s.card : ℝ) * (2 : ℝ) ^ s.card * ε) ∧
    (|(∏ i ∈ s, (1 + a i)) - (1 + ∑ i ∈ s, a i)| ≤
      (s.card : ℝ) ^ 2 * (2 : ℝ) ^ s.card * ε ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x t hx ih =>
    obtain ⟨hp1, hp2, hp3⟩ := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
    have hax : |a x| ≤ ε := ha x (Finset.mem_insert_self x t)
    have h1ax : |1 + a x| ≤ 2 := by
      have h := abs_add_le (1 : ℝ) (a x)
      rw [abs_one] at h; linarith
    set P := ∏ i ∈ t, (1 + a i)
    set S := ∑ i ∈ t, a i
    set c := t.card
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ c := by positivity
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, pow_succ]
      exact (mul_le_mul h1ax hp1 (abs_nonneg _) zero_le_two).trans_eq (mul_comm _ _)
    · have hid : (1 + a x) * P - 1 = (P - 1) + a x * P := by ring
      rw [hid, pow_succ]
      have ht := abs_add_le (P - 1) (a x * P)
      rw [abs_mul] at ht
      have hm : |a x| * |P| ≤ ε * (2 : ℝ) ^ c :=
        mul_le_mul hax hp1 (abs_nonneg _) hε0
      have hstep : (c : ℝ) * (2 : ℝ) ^ c * ε + ε * (2 : ℝ) ^ c ≤
          ((c : ℝ) + 1) * ((2 : ℝ) ^ c * 2) * ε := by
        have hnn : 0 ≤ ((c : ℝ) + 1) * (2 : ℝ) ^ c * ε := by positivity
        linarith
      linarith
    · have hid : (1 + a x) * P - (1 + (a x + S)) = (P - (1 + S)) + a x * (P - 1) := by ring
      rw [hid, pow_succ (2 : ℝ) c]
      have ht := abs_add_le (P - (1 + S)) (a x * (P - 1))
      rw [abs_mul] at ht
      have hm : |a x| * |P - 1| ≤ ε * ((c : ℝ) * (2 : ℝ) ^ c * ε) :=
        mul_le_mul hax hp2 (abs_nonneg _) hε0
      have hstep : (c : ℝ) ^ 2 * (2 : ℝ) ^ c * ε ^ 2 +
          ε * ((c : ℝ) * (2 : ℝ) ^ c * ε) ≤
          ((c : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ c * 2) * ε ^ 2 := by
        have h1 : (c : ℝ) ^ 2 + (c : ℝ) ≤ 2 * ((c : ℝ) + 1) ^ 2 := by nlinarith
        have hm2 := mul_le_mul_of_nonneg_right h1
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c * ε ^ 2)
        have hrw1 : ((c : ℝ) ^ 2 + (c : ℝ)) * ((2 : ℝ) ^ c * ε ^ 2) =
            (c : ℝ) ^ 2 * (2 : ℝ) ^ c * ε ^ 2 +
              ε * ((c : ℝ) * (2 : ℝ) ^ c * ε) := by ring
        have hrw2 : 2 * ((c : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ c * ε ^ 2) =
            ((c : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ c * 2) * ε ^ 2 := by ring
        linarith only [hm2, hrw1, hrw2]
      exact (ht.trans (add_le_add hp3 hm)).trans hstep

/-- Leibniz permutation determinant expansion around `1`: for any real `m × m` matrix `U`
    with `∀ i j, |U i j| ≤ ε` (`0 ≤ ε ≤ 1`),
    `|(1 + U).det - (1 + U.trace)| ≤ ((m : ℝ)^2 + (m.factorial : ℝ)) * 2^m * ε^2`. -/
private lemma det_one_add_sub_trace_le {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hU : ∀ i j : Fin m, |U i j| ≤ ε) :
    |(1 + U).det - (1 + U.trace)| ≤
      ((m : ℝ) ^ 2 + (m.factorial : ℝ)) * (2 : ℝ) ^ m * ε ^ 2 := by
  rw [Matrix.det_apply]
  have hmem1 : (1 : Equiv.Perm (Fin m)) ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem1]
  have hid_perm : Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) •
      (∏ i : Fin m, (1 + U) ((1 : Equiv.Perm (Fin m)) i) i) =
      ∏ i : Fin m, (1 + U i i) := by
    simp [Matrix.one_apply_eq]
  rw [hid_perm]
  have hdiag := (finset_prod_one_add_sub_sum_le (Finset.univ : Finset (Fin m))
    (a := fun i ↦ U i i) hε0 hε1 (fun i _ ↦ hU i i)).2.2
  rw [Finset.card_univ, Fintype.card_fin] at hdiag
  have htr : (∑ i : Fin m, U i i) = U.trace := rfl
  rw [htr] at hdiag
  have hoff : |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
        Equiv.Perm.sign σ • ∏ i : Fin m, (1 + U) (σ i) i| ≤
      (m.factorial : ℝ) * (2 : ℝ) ^ m * ε ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
        |Equiv.Perm.sign σ • ∏ i : Fin m, (1 + U) (σ i) i| ≤ (2 : ℝ) ^ m * ε ^ 2 := by
      intro σ hσ
      have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hex : ∃ i₁ : Fin m, σ i₁ ≠ i₁ := by
        by_contra hall
        apply hne1
        refine Equiv.ext fun i ↦ ?_
        simp only [Equiv.Perm.one_apply]
        exact Decidable.not_not.mp fun h ↦ hall ⟨i, h⟩
      obtain ⟨i₁, hi₁⟩ := hex
      set i₂ : Fin m := σ i₁
      have hi₂_ne_i₁ : i₂ ≠ i₁ := hi₁
      have hi₂ : σ i₂ ≠ i₂ := fun heq ↦ hi₁ (σ.injective heq)
      have hsign_abs : |Equiv.Perm.sign σ • ∏ i : Fin m, (1 + U) (σ i) i| =
          ∏ i : Fin m, |(1 + U) (σ i) i| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [hs, Finset.abs_prod]
      rw [hsign_abs]
      set R_set := (Finset.univ.erase i₁).erase i₂
      have hsplit1 : (∏ i : Fin m, |(1 + U) (σ i) i|) =
          |(1 + U) (σ i₁) i₁| * (|(1 + U) (σ i₂) i₂| *
            ∏ i ∈ R_set, |(1 + U) (σ i) i|) := by
        have hm1 : i₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₁
        have hm2 : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨hi₂_ne_i₁, Finset.mem_univ i₂⟩
        rw [← Finset.mul_prod_erase _ _ hm1, ← Finset.mul_prod_erase _ _ hm2]
      rw [hsplit1]
      have hv1 : |(1 + U) (σ i₁) i₁| ≤ ε := by
        rw [Matrix.add_apply, Matrix.one_apply_ne hi₁, zero_add]; exact hU _ _
      have hv2 : |(1 + U) (σ i₂) i₂| ≤ ε := by
        rw [Matrix.add_apply, Matrix.one_apply_ne hi₂, zero_add]; exact hU _ _
      have hR_le : (∏ i ∈ R_set, |(1 + U) (σ i) i|) ≤ (2 : ℝ) ^ m := by
        have h2 : ∀ i ∈ R_set, |(1 + U) (σ i) i| ≤ 2 := fun i _ ↦ by
          rw [Matrix.add_apply]
          have h1_le : |(1 : Matrix (Fin m) (Fin m) ℝ) (σ i) i| ≤ 1 := by
            by_cases h : σ i = i
            · rw [h, Matrix.one_apply_eq]; simp
            · rw [Matrix.one_apply_ne h]; simp
          linarith [abs_add_le ((1 : Matrix (Fin m) (Fin m) ℝ) (σ i) i) (U (σ i) i),
            hU (σ i) i]
        have hp : (∏ i ∈ R_set, |(1 + U) (σ i) i|) ≤ (2 : ℝ) ^ R_set.card := by
          calc (∏ i ∈ R_set, |(1 + U) (σ i) i|)
              ≤ ∏ _i ∈ R_set, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) h2
            _ = (2 : ℝ) ^ R_set.card := by rw [Finset.prod_const]
        have hcard_le : R_set.card ≤ m :=
          (Finset.card_le_univ R_set).trans_eq (Fintype.card_fin m)
        exact hp.trans (pow_le_pow_right₀ one_le_two hcard_le)
      have hm_a : |(1 + U) (σ i₂) i₂| * (∏ i ∈ R_set, |(1 + U) (σ i) i|) ≤
          ε * (2 : ℝ) ^ m :=
        mul_le_mul hv2 hR_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hε0
      have hm_b : |(1 + U) (σ i₁) i₁| *
          (|(1 + U) (σ i₂) i₂| * (∏ i ∈ R_set, |(1 + U) (σ i) i|)) ≤
          ε * (ε * (2 : ℝ) ^ m) :=
        mul_le_mul hv1 hm_a (mul_nonneg (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hε0
      linarith [show ε * (ε * (2 : ℝ) ^ m) = (2 : ℝ) ^ m * ε ^ 2 by ring]
    calc ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          |Equiv.Perm.sign σ • ∏ i : Fin m, (1 + U) (σ i) i|
        ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)), (2 : ℝ) ^ m * ε ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase (1 : Equiv.Perm (Fin m))).card : ℝ) *
            ((2 : ℝ) ^ m * ε ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m.factorial : ℝ) * (2 : ℝ) ^ m * ε ^ 2 := by
          have hc : (Finset.univ.erase (1 : Equiv.Perm (Fin m))).card ≤ m.factorial :=
            (Finset.card_le_univ _).trans_eq
              ((Fintype.card_perm).trans (congrArg Nat.factorial (Fintype.card_fin m)))
          have hc_r : ((Finset.univ.erase (1 : Equiv.Perm (Fin m))).card : ℝ) ≤
              (m.factorial : ℝ) := Nat.cast_le.mpr hc
          exact (mul_le_mul_of_nonneg_right hc_r
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m * ε ^ 2)).trans_eq (by ring)
  have hsplit_tot : (∏ i : Fin m, (1 + U i i)) +
        (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          Equiv.Perm.sign σ • ∏ i : Fin m, (1 + U) (σ i) i) - (1 + U.trace) =
      ((∏ i : Fin m, (1 + U i i)) - (1 + U.trace)) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          Equiv.Perm.sign σ • ∏ i : Fin m, (1 + U) (σ i) i := by ring
  rw [hsplit_tot]
  have ht := abs_add_le ((∏ i : Fin m, (1 + U i i)) - (1 + U.trace))
    (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
      Equiv.Perm.sign σ • ∏ i : Fin m, (1 + U) (σ i) i)
  linarith

private lemma jacMat_mulVec_sum_sq_eq {d m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin m → lieTangent H hClosed) (_he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    (X : lieTangent H hClosed) (x v : Fin m → ℝ) (hx : X.1 = linComb e x) :
    ∑ i : Fin m, ((jacMat e x).mulVec v i) ^ 2 =
      frobNorm (adIntegral X.1 (linComb e v)) ^ 2 := by
  have hmem : adIntegral X.1 (linComb e v) ∈ lieTangent H hClosed :=
    adIntegral_mem X.2 (linComb_mem e v)
  have hp := frobInner_parseval hspan hmem (adIntegral X.1 (linComb e v))
  rw [frobInner_self_eq_frobNorm_sq] at hp
  rw [hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx, frobInner_adIntegral_linComb e x v i, sq]

private lemma frobNorm_commIter_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (k : ℕ) (Y : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (commIter X k Y) ≤ (2 * frobNorm X) ^ k * frobNorm Y := by
  intro k
  induction k with
  | zero =>
    intro Y; simp [commIter]
  | succ k ih_k =>
    intro Y
    simp only [commIter]
    have hsub := frobNorm_sub_le (X * commIter X k Y) (commIter X k Y * X)
    have hm1 := frobNorm_mul_le X (commIter X k Y)
    have hm2 := frobNorm_mul_le (commIter X k Y) X
    have ih := ih_k Y
    have hsum : frobNorm (X * commIter X k Y - commIter X k Y * X) ≤
        2 * frobNorm X * frobNorm (commIter X k Y) := by linarith
    calc frobNorm (X * commIter X k Y - commIter X k Y * X)
        ≤ 2 * frobNorm X * frobNorm (commIter X k Y) := hsum
      _ ≤ 2 * frobNorm X * ((2 * frobNorm X) ^ k * frobNorm Y) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg zero_le_two (frobNorm_nonneg X))
      _ = (2 * frobNorm X) ^ (k + 1) * frobNorm Y := by rw [pow_succ']; ring

private lemma commIter_mem_lieTangent {d : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed)
    (hY : Y ∈ lieTangent H hClosed) :
    ∀ k : ℕ, commIter X k Y ∈ lieTangent H hClosed := by
  intro k
  induction k with
  | zero => exact hY
  | succ k ih => exact lieTangent_commutator_mem hX ih

private lemma adMat_transpose_eq_neg {d m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin m → lieTangent H hClosed) {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) :
    (adMat e X)ᵀ = -adMat e X := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, adMat]
  have had := frobInner_commutator_skew hX (e j).1 (e i).1
  rw [frobInner_symm (X * (e j).1 - (e j).1 * X) (e i).1] at had
  linarith

private lemma frobInner_commIter_eq_adMat_pow {d m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin m → lieTangent H hClosed) (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed) :
    ∀ (k : ℕ) (i j : Fin m),
      frobInner (e i).1 (commIter X k (e j).1) = (adMat e X ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [commIter, pow_zero]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, frobInner_self_eq_frobNorm_sq, he.1 i, one_pow]
    · rw [Matrix.one_apply_ne hij]
      exact he.2 i j hij
  | succ k ih_k =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    simp only [commIter]
    set Z := commIter X k (e j).1
    have hZ : Z ∈ lieTangent H hClosed := commIter_mem_lieTangent hX (e j).2 k
    have had := frobInner_commutator_skew (lieTangent_skew hX) (e i).1 Z
    have h1 : frobInner (e i).1 (X * Z - Z * X) =
        -frobInner (X * (e i).1 - (e i).1 * X) Z := by linarith
    rw [h1, frobInner_parseval hspan (lieTangent_commutator_mem hX (e i).2) Z,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have ih := ih_k l j
    change -(frobInner (e l).1 (X * (e i).1 - (e i).1 * X) * frobInner (e l).1 Z) =
      adMat e X i l * (adMat e X ^ k) l j
    rw [ih]
    have hskew := congrFun (congrFun (adMat_transpose_eq_neg e (lieTangent_skew hX)) i) l
    simp only [Matrix.transpose_apply, Matrix.neg_apply, adMat] at hskew ⊢
    rw [hskew, neg_mul, neg_neg]

private lemma abs_frobInner_le_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner A B / frobNorm A ^ 2
    have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner A B -
          (t * frobInner A B - t * (t * frobNorm A ^ 2)) =
        frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
      dsimp [t]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
    have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [sq_abs]
      have hdiv : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) *
            frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      linarith
    nlinarith [abs_nonneg (frobInner A B),
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

private lemma matrix_mul_entry_abs_le {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℝ} {a b : ℝ}
    (_hb : 0 ≤ b) (hP : ∀ i j, |P i j| ≤ a) (hQ : ∀ i j, |Q i j| ≤ b) (i j : Fin m) :
    |(P * Q) i j| ≤ (m : ℝ) * a * b := by
  rw [Matrix.mul_apply]
  have ha : 0 ≤ a := (abs_nonneg (P i j)).trans (hP i j)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l : Fin m, |P i l * Q l j|
      ≤ ∑ _l : Fin m, a * b := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ha
    _ = (m : ℝ) * a * b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma adMat_pow_entry_abs_le {d m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin m → lieTangent H hClosed) (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed)
    (k : ℕ) (i j : Fin m) :
    |(adMat e X ^ k) i j| ≤ (2 * frobNorm X) ^ k := by
  rw [← frobInner_commIter_eq_adMat_pow e he hspan hX k i j]
  refine (abs_frobInner_le_mul _ _).trans ?_
  rw [he.1 i, one_mul]
  have h := frobNorm_commIter_le X k (e j).1
  rwa [he.1 j, mul_one] at h

private lemma inv_jacMat_entry_and_sub_one_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {x₀ : EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))}
    {r : ℝ} (hr10 : r ≤ 1 / 10) (hx₀ : ‖x₀‖ ≤ r) :
    IsUnit (jacMat (lieBasis (carrierRange L) (isClosed_carrierRange L)) x₀.ofLp).det ∧
    (∀ i j : Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)),
      |((jacMat (lieBasis (carrierRange L) (isClosed_carrierRange L)) x₀.ofLp)⁻¹) i j| ≤
        2) ∧
    (∀ i j : Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)),
      |((jacMat (lieBasis (carrierRange L) (isClosed_carrierRange L)) x₀.ofLp)⁻¹ - 1) i j| ≤
        12 * (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) * r) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let e := lieBasis H hCl
  set M₀ := jacMat e x₀.ofLp
  have he := isFrobOrthonormal_lieBasis H hCl
  have hspan := span_lieBasis H hCl
  have hx₀_10 : ‖x₀‖ ≤ 1 / 10 := hx₀.trans hr10
  have hJ_pos : 0 < jacEucl H hCl x₀ :=
    haarExpJacobian_pos (by rw [frobNorm_chartToLie]; exact hx₀_10)
  have hunit : IsUnit M₀.det := by
    rw [isUnit_iff_ne_zero, ← jacEucl_eq_det H hCl x₀]
    exact hJ_pos.ne'
  have hinv_le : ∀ i j : Fin m, |(M₀⁻¹) i j| ≤ 2 := by
    intro i j
    let w_j : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun k : Fin m ↦ if k = j then (1 : ℝ) else 0)
    have hw_norm : ‖w_j‖ = 1 := by
      have hsq : ‖w_j‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        dsimp [w_j]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      nlinarith [norm_nonneg w_j]
    let q := euclLinOfMat M₀⁻¹ w_j
    have hMq : euclLinOfMat M₀ q = w_j := by
      dsimp only [q]
      rw [← ContinuousLinearMap.comp_apply, euclLinOfMat_comp,
        Matrix.mul_nonsing_inv _ hunit]
      ext k; simp [euclLinOfMat]
    have hX₀_10 : frobNorm (chartToLie H hCl x₀).1 ≤ 1 / 10 := by
      rwa [frobNorm_chartToLie]
    have hco := frobNorm_le_two_mul_adSeriesOp hX₀_10 (chartToLie H hCl q)
    rw [frobNorm_chartToLie] at hco
    have hMq_norm : ‖w_j‖ =
        frobNorm (adSeriesOp (chartToLie H hCl x₀) (chartToLie H hCl q)).1 := by
      have hsq : ‖euclLinOfMat M₀ q‖ ^ 2 =
          frobNorm (adIntegral (linComb e x₀.ofLp) (linComb e q.ofLp)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact jacMat_mulVec_sum_sq_eq e he hspan (chartToLie H hCl x₀) x₀.ofLp q.ofLp rfl
      rw [hMq] at hsq
      change ‖w_j‖ = frobNorm (adIntegral (linComb e x₀.ofLp) (linComb e q.ofLp))
      nlinarith [norm_nonneg w_j,
        frobNorm_nonneg (adIntegral (linComb e x₀.ofLp) (linComb e q.ofLp))]
    rw [← hMq_norm, hw_norm, mul_one] at hco
    have hqi : q.ofLp i = (M₀⁻¹) i j := by
      change (M₀⁻¹.mulVec w_j.ofLp) i = (M₀⁻¹) i j
      unfold Matrix.mulVec dotProduct
      dsimp [w_j]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsingle : (q.ofLp i) ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun k : Fin m ↦ (q.ofLp k) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hqi, ← sq_abs] at hsingle
    nlinarith [abs_nonneg ((M₀⁻¹) i j), norm_nonneg q]
  refine ⟨hunit, hinv_le, fun i j ↦ ?_⟩
  have hid : M₀⁻¹ - 1 = M₀⁻¹ * (1 - M₀) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hunit]
  rw [hid]
  have h1sub : ∀ k l : Fin m, |(1 - M₀) k l| ≤ 6 * r := fun k l ↦ by
    have hent : (1 - M₀) k l =
        -frobInner (e k).1 (adIntegral (linComb e x₀.ofLp) (e l).1 - (e l).1) := by
      have hkr : (1 : Matrix (Fin m) (Fin m) ℝ) k l = frobInner (e k).1 (e l).1 := by
        by_cases hkl : k = l
        · subst hkl
          rw [Matrix.one_apply_eq, frobInner_self_eq_frobNorm_sq, he.1 k, one_pow]
        · rw [Matrix.one_apply_ne hkl, he.2 k l hkl]
      change (1 : Matrix (Fin m) (Fin m) ℝ) k l - M₀ k l = _
      dsimp only [M₀, jacMat]
      rw [hkr, frobInner_sub_right]
      ring
    rw [hent, abs_neg]
    refine (abs_frobInner_le_mul (e k).1 _).trans ?_
    rw [he.1 k, one_mul]
    have hX_eq : linComb e x₀.ofLp = (chartToLie H hCl x₀).1 := rfl
    rw [hX_eq]
    have hX_n : frobNorm (chartToLie H hCl x₀).1 = ‖x₀‖ := frobNorm_chartToLie H hCl x₀
    have had := frobNorm_adIntegral_sub_self_le
      (by rw [hX_n]; exact hx₀_10) (Y := (e l).1)
    rw [hX_n, he.1 l, mul_one] at had
    linarith only [had, hx₀]
  have hr_nn : 0 ≤ r := (norm_nonneg x₀).trans hx₀
  exact (matrix_mul_entry_abs_le (by positivity) hinv_le h1sub i j).trans_eq (by ring)

/-- **CWMP1a (`negLog_haarExpJacobian_midpoint_convex`):**
    For every compact connected simple Lie group `(G, L)` (`H := carrierRange L`,
    `hCl := isClosed_carrierRange L`), there exists an explicit small-field chart radius
    `0 < r_jac ≤ haarChartRadius H hCl` on which
    `-Real.log (haarExpJacobian (chartToLie H hCl ·))` is strongly midpoint-convex with
    modulus `killingRatio L / 384 > 0`: for all `x, y` with `‖x‖ ≤ r_jac` and
    `‖y‖ ≤ r_jac`,
    `-log J((x + y)/2) ≤ (-log J(x) - log J(y))/2 - (killingRatio L / 384) * ‖x - y‖^2`. -/
theorem negLog_haarExpJacobian_midpoint_convex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_jac : ℝ, 0 < r_jac ∧
      r_jac ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      ∀ x y : EuclideanSpace ℝ
          (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
        ‖x‖ ≤ r_jac → ‖y‖ ≤ r_jac →
        -Real.log (haarExpJacobian
            (chartToLie (carrierRange L) (isClosed_carrierRange L)
              ((1 / 2 : ℝ) • (x + y)))) ≤
          (-Real.log (haarExpJacobian
              (chartToLie (carrierRange L) (isClosed_carrierRange L) x)) +
            -Real.log (haarExpJacobian
              (chartToLie (carrierRange L) (isClosed_carrierRange L) y))) / 2 -
            (killingRatio L / 384) * ‖x - y‖ ^ 2 := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let e := lieBasis H hCl
  have he := isFrobOrthonormal_lieBasis H hCl
  have hspan := span_lieBasis H hCl
  have hcK_pos : 0 < killingRatio L := killingRatio_pos L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent H hCl)
    omega
  -- Explicit budget constants for `U = (M₀⁻¹ * M₊) * (M₀⁻¹ * M₋) - 1`
  set C_D1 : ℝ := 2 + 402 * (m : ℝ)
  set C_D2 : ℝ := 4 + 1242 * (m : ℝ)
  set C_E1 : ℝ := 12 * (m : ℝ) ^ 2 + 400 * (m : ℝ)
  set C_E2 : ℝ := 12 * (m : ℝ) ^ 2 + 1240 * (m : ℝ)
  set C_rem : ℝ := 2 * C_E2 + (m : ℝ) * (C_D1 + 1) * C_E1 +
    (m : ℝ) * C_D2 ^ 2 + 2 * (m : ℝ) * C_D1 * C_D2
  set C_U : ℝ := 2 * C_D2 + (m : ℝ) * C_D1 ^ 2 + (m : ℝ) * C_D2 ^ 2 +
    2 * (m : ℝ) * C_D1 * C_D2
  set C_det : ℝ := ((m : ℝ) ^ 2 + (m.factorial : ℝ)) * (2 : ℝ) ^ m * C_U ^ 2
  set C_tot : ℝ := (m : ℝ) * C_rem + C_det + 1
  set r_jac : ℝ := min (haarChartRadius H hCl / 2)
    (min (1 / (20 * C_U + 20)) (killingRatio L / (48 * C_tot)))
  have hr_pos : 0 < r_jac := by
    refine lt_min (half_pos (haarChartRadius_pos H hCl)) (lt_min ?_ ?_)
    · positivity
    · exact div_pos hcK_pos (by positivity)
  have hr_chart : r_jac ≤ haarChartRadius H hCl :=
    (min_le_left _ _).trans (half_le_self (haarChartRadius_pos H hCl).le)
  have hr_20 : 2 * r_jac ≤ 1 / 10 := by
    have h10 := haarChartRadius_le_tenth H hCl
    have hle := min_le_left (haarChartRadius H hCl / 2)
      (min (1 / (20 * C_U + 20)) (killingRatio L / (48 * C_tot)))
    change r_jac ≤ haarChartRadius H hCl / 2 at hle
    linarith
  have hr_CU : r_jac ≤ 1 / (20 * C_U + 20) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_K : r_jac ≤ killingRatio L / (48 * C_tot) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r_jac, hr_pos, hr_chart, fun x y hx hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy_ne
  · simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    have hmid : (1 / 2 : ℝ) • (x + x) = x := by
      rw [← two_smul ℝ x, smul_smul]; norm_num
    rw [hmid]; linarith
  · set mid : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • (x + y)
    set h : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • (x - y)
    have hx_eq : x = mid + h := by
      dsimp only [mid, h]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]; norm_num
    have hy_eq : y = mid - h := by
      dsimp only [mid, h]
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ y, smul_smul]; norm_num
    have hmid_le : ‖mid‖ ≤ r_jac := by
      dsimp only [mid]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [norm_add_le x y]
    have hh_le : ‖h‖ ≤ r_jac := by
      dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [norm_sub_le x y]
    have hh_sq : ‖h‖ ^ 2 = (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
      dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
    set r₂ : ℝ := 2 * r_jac
    have hr₂_nn : 0 ≤ r₂ := by dsimp only [r₂]; positivity
    have hr₂_10 : r₂ ≤ 1 / 10 := hr_20
    have hr₂_le1 : r₂ ≤ 1 := by linarith
    set Xm := chartToLie H hCl mid
    set Xh := chartToLie H hCl h
    have hXm_n : frobNorm Xm.1 = ‖mid‖ := frobNorm_chartToLie H hCl mid
    have hXh_n : frobNorm Xh.1 = ‖h‖ := frobNorm_chartToLie H hCl h
    have hMH_r₂ : frobNorm Xm.1 + frobNorm Xh.1 ≤ r₂ := by
      rw [hXm_n, hXh_n]; dsimp only [r₂]; linarith
    have hJx_p : 0 < haarExpJacobian (chartToLie H hCl x) :=
      haarExpJacobian_pos (by rw [frobNorm_chartToLie]; linarith)
    have hJy_p : 0 < haarExpJacobian (chartToLie H hCl y) :=
      haarExpJacobian_pos (by rw [frobNorm_chartToLie]; linarith)
    have hJm_p : 0 < haarExpJacobian Xm :=
      haarExpJacobian_pos (by rw [hXm_n]; linarith)
    set M₀ := jacMat e mid.ofLp
    set Mp := jacMat e x.ofLp
    set Mm := jacMat e y.ofLp
    have hJm_det : haarExpJacobian Xm = M₀.det := jacEucl_eq_det H hCl mid
    have hJx_det : haarExpJacobian (chartToLie H hCl x) = Mp.det :=
      jacEucl_eq_det H hCl x
    have hJy_det : haarExpJacobian (chartToLie H hCl y) = Mm.det :=
      jacEucl_eq_det H hCl y
    obtain ⟨hM₀_unit, hMinv_b, hMinv_sub1⟩ :=
      inv_jacMat_entry_and_sub_one_le L hr₂_10 (hmid_le.trans (by dsimp [r₂]; linarith))
    set δ : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (Mp - Mm)
    set barΔ : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (Mp + Mm) - M₀
    set Ah : Matrix (Fin m) (Fin m) ℝ := adMat e Xh.1
    have hlin_x : linComb e x.ofLp = Xm.1 + Xh.1 := by
      change (chartToLie H hCl x).1 = Xm.1 + Xh.1
      rw [hx_eq, map_add]; rfl
    have hlin_y : linComb e y.ofLp = Xm.1 - Xh.1 := by
      change (chartToLie H hCl y).1 = Xm.1 - Xh.1
      rw [hy_eq, map_sub]; rfl
    have hδ_approx : ∀ i j : Fin m,
        |(δ - (-(1 / 2 : ℝ) • Ah)) i j| ≤ 200 * r₂ * ‖h‖ := fun i j ↦ by
      have hent : (δ - (-(1 / 2 : ℝ) • Ah)) i j =
          frobInner (e i).1
            ((1 / 2 : ℝ) • (adIntegral (Xm.1 + Xh.1) (e j).1 -
              adIntegral (Xm.1 - Xh.1) (e j).1) -
              (-(1 / 2 : ℝ) • commIter Xh.1 1 (e j).1)) := by
        have had_ij : Ah i j = frobInner (e i).1 (commIter Xh.1 1 (e j).1) := by
          have h1 := frobInner_commIter_eq_adMat_pow e he hspan Xh.2 1 i j
          rw [pow_one] at h1; exact h1.symm
        change (1 / 2 : ℝ) * (Mp i j - Mm i j) - (-(1 / 2 : ℝ) * Ah i j) = _
        dsimp only [Mp, Mm, jacMat]
        rw [hlin_x, hlin_y, had_ij, frobInner_sub_right, frobInner_smul_right,
          frobInner_sub_right, frobInner_smul_right]
      rw [hent]
      refine (abs_frobInner_le_mul _ _).trans ?_
      rw [he.1 i, one_mul]
      have hb := (adIntegral_midpoint_first_and_second_diff_le hr₂_10 hMH_r₂
        (by rw [he.1 j])).1
      rwa [hXh_n] at hb
    have hbarΔ_approx : ∀ i j : Fin m,
        |(barΔ - (1 / 6 : ℝ) • (Ah ^ 2)) i j| ≤ 620 * r₂ * ‖h‖ ^ 2 := fun i j ↦ by
      have hent : (barΔ - (1 / 6 : ℝ) • (Ah ^ 2)) i j =
          frobInner (e i).1
            ((1 / 2 : ℝ) • (adIntegral (Xm.1 + Xh.1) (e j).1 +
              adIntegral (Xm.1 - Xh.1) (e j).1) - adIntegral Xm.1 (e j).1 -
              (1 / 6 : ℝ) • commIter Xh.1 2 (e j).1) := by
        have had2_ij : (Ah ^ 2) i j = frobInner (e i).1 (commIter Xh.1 2 (e j).1) :=
          (frobInner_commIter_eq_adMat_pow e he hspan Xh.2 2 i j).symm
        change (1 / 2 : ℝ) * (Mp i j + Mm i j) - M₀ i j -
          (1 / 6 : ℝ) * (Ah ^ 2) i j = _
        dsimp only [Mp, Mm, M₀, jacMat]
        rw [hlin_x, hlin_y, had2_ij, frobInner_sub_right, frobInner_sub_right,
          frobInner_smul_right, frobInner_add_right, frobInner_smul_right]
        rfl
      rw [hent]
      refine (abs_frobInner_le_mul _ _).trans ?_
      rw [he.1 i, one_mul]
      have hb := (adIntegral_midpoint_first_and_second_diff_le hr₂_10 hMH_r₂
        (by rw [he.1 j])).2
      rwa [hXh_n] at hb
    have hAh1_b : ∀ i j : Fin m, |Ah i j| ≤ 2 * ‖h‖ := fun i j ↦ by
      have h1 := adMat_pow_entry_abs_le e he hspan Xh.2 1 i j
      rw [pow_one, hXh_n] at h1; simpa using h1
    have hAh2_b : ∀ i j : Fin m, |(Ah ^ 2) i j| ≤ 4 * ‖h‖ ^ 2 := fun i j ↦ by
      have h2 := adMat_pow_entry_abs_le e he hspan Xh.2 2 i j
      rw [hXh_n] at h2
      linarith [show (2 * ‖h‖) ^ 2 = 4 * ‖h‖ ^ 2 by ring]
    have hδ_b : ∀ i j : Fin m, |δ i j| ≤ 201 * ‖h‖ := fun i j ↦ by
      have hs := hδ_approx i j
      have ha : |(-(1 / 2 : ℝ) • Ah) i j| ≤ ‖h‖ := by
        change |-(1 / 2 : ℝ) * Ah i j| ≤ ‖h‖
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 := hAh1_b i j; linarith only [h1]
      have ht := abs_add_le ((δ - (-(1 / 2 : ℝ) • Ah)) i j) ((-(1 / 2 : ℝ) • Ah) i j)
      have heq : (δ - (-(1 / 2 : ℝ) • Ah)) i j + (-(1 / 2 : ℝ) • Ah) i j = δ i j :=
        sub_add_cancel _ _
      rw [heq] at ht
      have hnn := norm_nonneg h
      nlinarith only [ht, hs, ha, hr₂_le1, hnn]
    have hbarΔ_b : ∀ i j : Fin m, |barΔ i j| ≤ 621 * ‖h‖ ^ 2 := fun i j ↦ by
      have hs := hbarΔ_approx i j
      have ha : |((1 / 6 : ℝ) • (Ah ^ 2)) i j| ≤ ‖h‖ ^ 2 := by
        change |(1 / 6 : ℝ) * (Ah ^ 2) i j| ≤ ‖h‖ ^ 2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        have h2 := hAh2_b i j; linarith only [h2, sq_nonneg ‖h‖]
      have ht := abs_add_le ((barΔ - (1 / 6 : ℝ) • (Ah ^ 2)) i j)
        (((1 / 6 : ℝ) • (Ah ^ 2)) i j)
      have heq : (barΔ - (1 / 6 : ℝ) • (Ah ^ 2)) i j +
          ((1 / 6 : ℝ) • (Ah ^ 2)) i j = barΔ i j := sub_add_cancel _ _
      rw [heq] at ht
      have hnn := sq_nonneg ‖h‖
      nlinarith only [ht, hs, ha, hr₂_le1, hnn]
    set D₁ : Matrix (Fin m) (Fin m) ℝ := M₀⁻¹ * δ
    set D₂ : Matrix (Fin m) (Fin m) ℝ := M₀⁻¹ * barΔ
    set U : Matrix (Fin m) (Fin m) ℝ :=
      2 • D₂ - D₁ ^ 2 + D₂ ^ 2 + (D₁ * D₂ - D₂ * D₁)
    have hprod_U : (M₀⁻¹ * Mp) * (M₀⁻¹ * Mm) = 1 + U := by
      have hMp : Mp = M₀ + barΔ + δ := by
        dsimp only [barΔ, δ]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hMm : Mm = M₀ + barΔ - δ := by
        dsimp only [barΔ, δ]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hZ1 : M₀⁻¹ * Mp = 1 + D₂ + D₁ := by
        rw [hMp, Matrix.mul_add, Matrix.mul_add, Matrix.nonsing_inv_mul _ hM₀_unit]
      have hZ2 : M₀⁻¹ * Mm = 1 + D₂ - D₁ := by
        rw [hMm, Matrix.mul_sub, Matrix.mul_add, Matrix.nonsing_inv_mul _ hM₀_unit]
      rw [hZ1, hZ2]
      dsimp only [U]
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    have hD₁_b : ∀ i j : Fin m, |D₁ i j| ≤ C_D1 * ‖h‖ := fun i j ↦ by
      have hm := matrix_mul_entry_abs_le (mul_nonneg (by positivity) (norm_nonneg h))
        hMinv_b hδ_b i j
      dsimp only [C_D1]
      linarith only [hm, norm_nonneg h]
    have hD₂_b : ∀ i j : Fin m, |D₂ i j| ≤ C_D2 * ‖h‖ ^ 2 := fun i j ↦ by
      have hm := matrix_mul_entry_abs_le (mul_nonneg (by positivity) (sq_nonneg ‖h‖))
        hMinv_b hbarΔ_b i j
      dsimp only [C_D2]
      linarith only [hm, sq_nonneg ‖h‖]
    have hh_le_r₂ : ‖h‖ ≤ r₂ := by dsimp only [r₂]; linarith only [hh_le, hr_pos]
    have hh3_le_h2 : ‖h‖ ^ 3 ≤ r₂ * ‖h‖ ^ 2 := by
      calc ‖h‖ ^ 3 = ‖h‖ * ‖h‖ ^ 2 := by ring
        _ ≤ r₂ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hh_le_r₂ (sq_nonneg _)
    have hh4_le_h2 : ‖h‖ ^ 4 ≤ r₂ * ‖h‖ ^ 2 := by
      calc ‖h‖ ^ 4 = ‖h‖ * ‖h‖ ^ 3 := by ring
        _ ≤ 1 * (r₂ * ‖h‖ ^ 2) := mul_le_mul (hh_le_r₂.trans hr₂_le1) hh3_le_h2
            (by positivity) zero_le_one
        _ = r₂ * ‖h‖ ^ 2 := one_mul _
    have hD₂_sq_b : ∀ i j : Fin m, |(D₂ ^ 2) i j| ≤
        (m : ℝ) * C_D2 ^ 2 * r₂ * ‖h‖ ^ 2 := fun i j ↦ by
      rw [sq]
      have hm := matrix_mul_entry_abs_le (mul_nonneg (by positivity) (sq_nonneg ‖h‖))
        hD₂_b hD₂_b i j
      have hrew : (m : ℝ) * (C_D2 * ‖h‖ ^ 2) * (C_D2 * ‖h‖ ^ 2) =
          (m : ℝ) * C_D2 ^ 2 * ‖h‖ ^ 4 := by ring
      rw [hrew] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_left hh4_le_h2 (by positivity)).trans_eq
        (by ring))
    have hD₁D₂_b : ∀ i j : Fin m, |(D₁ * D₂) i j| ≤
        (m : ℝ) * C_D1 * C_D2 * r₂ * ‖h‖ ^ 2 := fun i j ↦ by
      have hm := matrix_mul_entry_abs_le (mul_nonneg (by positivity) (sq_nonneg ‖h‖))
        hD₁_b hD₂_b i j
      have hrew : (m : ℝ) * (C_D1 * ‖h‖) * (C_D2 * ‖h‖ ^ 2) =
          (m : ℝ) * C_D1 * C_D2 * ‖h‖ ^ 3 := by ring
      rw [hrew] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_left hh3_le_h2 (by positivity)).trans_eq
        (by ring))
    have hD₂D₁_b : ∀ i j : Fin m, |(D₂ * D₁) i j| ≤
        (m : ℝ) * C_D1 * C_D2 * r₂ * ‖h‖ ^ 2 := fun i j ↦ by
      have hm := matrix_mul_entry_abs_le (mul_nonneg (by positivity) (norm_nonneg h))
        hD₂_b hD₁_b i j
      have hrew : (m : ℝ) * (C_D2 * ‖h‖ ^ 2) * (C_D1 * ‖h‖) =
          (m : ℝ) * C_D1 * C_D2 * ‖h‖ ^ 3 := by ring
      rw [hrew] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_left hh3_le_h2 (by positivity)).trans_eq
        (by ring))
    have hU_b : ∀ i j : Fin m, |U i j| ≤ C_U * ‖h‖ ^ 2 := fun i j ↦ by
      have p_d1 : |(D₁ ^ 2) i j| ≤ (m : ℝ) * C_D1 ^ 2 * ‖h‖ ^ 2 := by
        rw [sq]
        exact (matrix_mul_entry_abs_le (mul_nonneg (by positivity) (norm_nonneg h))
          hD₁_b hD₁_b i j).trans_eq (by ring)
      have p_d2 : |(D₂ ^ 2) i j| ≤ (m : ℝ) * C_D2 ^ 2 * ‖h‖ ^ 2 :=
        (hD₂_sq_b i j).trans ((mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (m : ℝ) * C_D2 ^ 2) hr₂_le1)
          (sq_nonneg ‖h‖)))
      have p_c1 : |(D₁ * D₂) i j| ≤ (m : ℝ) * C_D1 * C_D2 * ‖h‖ ^ 2 :=
        (hD₁D₂_b i j).trans ((mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (m : ℝ) * C_D1 * C_D2) hr₂_le1)
          (sq_nonneg ‖h‖)))
      have p_c2 : |(D₂ * D₁) i j| ≤ (m : ℝ) * C_D1 * C_D2 * ‖h‖ ^ 2 :=
        (hD₂D₁_b i j).trans ((mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (m : ℝ) * C_D1 * C_D2) hr₂_le1)
          (sq_nonneg ‖h‖)))
      dsimp only [U, C_U]
      have hd2 := hD₂_b i j
      have happ : (2 • D₂ - D₁ ^ 2 + D₂ ^ 2 + (D₁ * D₂ - D₂ * D₁)) i j =
          2 * D₂ i j - (D₁ ^ 2) i j + (D₂ ^ 2) i j +
            ((D₁ * D₂) i j - (D₂ * D₁) i j) := by
        simp only [Matrix.add_apply, Matrix.sub_apply, two_smul]
        ring
      rw [happ]
      have t1 := abs_add_le
        (2 * D₂ i j - (D₁ ^ 2) i j + (D₂ ^ 2) i j) ((D₁ * D₂) i j - (D₂ * D₁) i j)
      have t2 := abs_add_le (2 * D₂ i j - (D₁ ^ 2) i j) ((D₂ ^ 2) i j)
      have t3 := abs_sub (2 * D₂ i j) ((D₁ ^ 2) i j)
      have t4 := abs_sub ((D₁ * D₂) i j) ((D₂ * D₁) i j)
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at t3
      linarith only [t1, t2, t3, t4, hd2, p_d1, p_d2, p_c1, p_c2]
    have hAh_half : ∀ k l : Fin m, |(-(1 / 2 : ℝ) • Ah) k l| ≤ ‖h‖ := fun k l ↦ by
      change |-(1 / 2 : ℝ) * Ah k l| ≤ ‖h‖
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := hAh1_b k l; linarith only [h1]
    have hD₁_approx : ∀ i j : Fin m,
        |(D₁ - (-(1 / 2 : ℝ) • Ah)) i j| ≤ C_E1 * r₂ * ‖h‖ := fun i j ↦ by
      have hid : D₁ - (-(1 / 2 : ℝ) • Ah) =
          (M₀⁻¹ - 1) * (-(1 / 2 : ℝ) • Ah) +
            M₀⁻¹ * (δ - (-(1 / 2 : ℝ) • Ah)) := by
        dsimp only [D₁]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; abel
      rw [hid]
      have p1 := matrix_mul_entry_abs_le (norm_nonneg h) hMinv_sub1 hAh_half i j
      have p2 := matrix_mul_entry_abs_le
        (mul_nonneg (by positivity) (norm_nonneg h)) hMinv_b hδ_approx i j
      have ht := abs_add_le (((M₀⁻¹ - 1) * (-(1 / 2 : ℝ) • Ah)) i j)
        ((M₀⁻¹ * (δ - (-(1 / 2 : ℝ) • Ah))) i j)
      change |((M₀⁻¹ - 1) * (-(1 / 2 : ℝ) • Ah)) i j +
        (M₀⁻¹ * (δ - (-(1 / 2 : ℝ) • Ah))) i j| ≤ _
      dsimp only [C_E1]
      have hrw : (m : ℝ) * (12 * (m : ℝ) * r₂) * ‖h‖ +
          (m : ℝ) * 2 * (200 * r₂ * ‖h‖) =
          (12 * (m : ℝ) ^ 2 + 400 * (m : ℝ)) * r₂ * ‖h‖ := by ring
      linarith only [ht, p1, p2, hrw]
    have hD₂_approx : ∀ i j : Fin m,
        |(D₂ - (1 / 6 : ℝ) • (Ah ^ 2)) i j| ≤ C_E2 * r₂ * ‖h‖ ^ 2 := fun i j ↦ by
      set Q₀ : Matrix (Fin m) (Fin m) ℝ := (1 / 6 : ℝ) • (Ah ^ 2)
      have hid : D₂ - Q₀ = (M₀⁻¹ - 1) * Q₀ + M₀⁻¹ * (barΔ - Q₀) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
        dsimp only [D₂]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply]
        ring
      rw [hid]
      have hAh_sixth : ∀ k l : Fin m, |Q₀ k l| ≤ ‖h‖ ^ 2 := fun k l ↦ by
        change |(1 / 6 : ℝ) * (Ah ^ 2) k l| ≤ ‖h‖ ^ 2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        have h2 := hAh2_b k l; linarith only [h2, sq_nonneg ‖h‖]
      have p1 := matrix_mul_entry_abs_le (sq_nonneg ‖h‖) hMinv_sub1 hAh_sixth i j
      have p2 := matrix_mul_entry_abs_le
        (mul_nonneg (by positivity) (sq_nonneg ‖h‖)) hMinv_b hbarΔ_approx i j
      have ht := abs_add_le (((M₀⁻¹ - 1) * Q₀) i j) ((M₀⁻¹ * (barΔ - Q₀)) i j)
      change |((M₀⁻¹ - 1) * Q₀) i j + (M₀⁻¹ * (barΔ - Q₀)) i j| ≤ _
      dsimp only [C_E2]
      have hrw : (m : ℝ) * (12 * (m : ℝ) * r₂) * ‖h‖ ^ 2 +
          (m : ℝ) * 2 * (620 * r₂ * ‖h‖ ^ 2) =
          (12 * (m : ℝ) ^ 2 + 1240 * (m : ℝ)) * r₂ * ‖h‖ ^ 2 := by ring
      linarith only [ht, p1, p2, hrw]
    have hD₁_sq_approx : ∀ i j : Fin m,
        |(D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2)) i j| ≤
          (m : ℝ) * (C_D1 + 1) * C_E1 * r₂ * ‖h‖ ^ 2 := fun i j ↦ by
      set P₀ : Matrix (Fin m) (Fin m) ℝ := -(1 / 2 : ℝ) • Ah
      have hP₀_sq : P₀ * P₀ = (1 / 4 : ℝ) • (Ah ^ 2) := by
        dsimp only [P₀]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq Ah]
        norm_num
      have hid : D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2) =
          (D₁ - P₀) * D₁ + P₀ * (D₁ - P₀) := by
        rw [sq, ← hP₀_sq, Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hid]
      have q1 := matrix_mul_entry_abs_le
        (mul_nonneg (by positivity) (norm_nonneg h)) hD₁_approx hD₁_b i j
      have q2 := matrix_mul_entry_abs_le
        (mul_nonneg (mul_nonneg (by positivity) hr₂_nn) (norm_nonneg h))
        hAh_half hD₁_approx i j
      have ht := abs_add_le (((D₁ - P₀) * D₁) i j) ((P₀ * (D₁ - P₀)) i j)
      change |((D₁ - P₀) * D₁) i j + (P₀ * (D₁ - P₀)) i j| ≤ _
      have hrw : (m : ℝ) * (C_E1 * r₂ * ‖h‖) * (C_D1 * ‖h‖) +
          (m : ℝ) * ‖h‖ * (C_E1 * r₂ * ‖h‖) =
          (m : ℝ) * (C_D1 + 1) * C_E1 * r₂ * ‖h‖ ^ 2 := by ring
      linarith only [ht, q1, q2, hrw]
    have hU_approx : ∀ i j : Fin m,
        |(U - (1 / 12 : ℝ) • (Ah ^ 2)) i j| ≤ C_rem * r₂ * ‖h‖ ^ 2 := fun i j ↦ by
      have hid : U - (1 / 12 : ℝ) • (Ah ^ 2) =
          2 • (D₂ - (1 / 6 : ℝ) • (Ah ^ 2)) - (D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2)) +
            D₂ ^ 2 + (D₁ * D₂ - D₂ * D₁) := by
        dsimp only [U]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hid]
      have d2a := hD₂_approx i j
      have d1s := hD₁_sq_approx i j
      have hd2s := hD₂_sq_b i j
      have hc1 := hD₁D₂_b i j
      have hc2 := hD₂D₁_b i j
      dsimp only [C_rem]
      have happ : (2 • (D₂ - (1 / 6 : ℝ) • (Ah ^ 2)) -
            (D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2)) + D₂ ^ 2 + (D₁ * D₂ - D₂ * D₁)) i j =
          2 * (D₂ - (1 / 6 : ℝ) • (Ah ^ 2)) i j -
            (D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2)) i j +
            (D₂ ^ 2) i j + ((D₁ * D₂) i j - (D₂ * D₁) i j) := by
        simp only [Matrix.add_apply, Matrix.sub_apply, two_smul]
        ring
      rw [happ]
      have t1 := abs_add_le (2 * (D₂ - (1 / 6 : ℝ) • (Ah ^ 2)) i j -
          (D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2)) i j + (D₂ ^ 2) i j)
        ((D₁ * D₂) i j - (D₂ * D₁) i j)
      have t2 := abs_add_le (2 * (D₂ - (1 / 6 : ℝ) • (Ah ^ 2)) i j -
          (D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2)) i j) ((D₂ ^ 2) i j)
      have t3 := abs_sub (2 * (D₂ - (1 / 6 : ℝ) • (Ah ^ 2)) i j)
        ((D₁ ^ 2 - (1 / 4 : ℝ) • (Ah ^ 2)) i j)
      have t4 := abs_sub ((D₁ * D₂) i j) ((D₂ * D₁) i j)
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at t3
      linarith only [t1, t2, t3, t4, d2a, d1s, hd2s, hc1, hc2]
    have htr_Ah2 : (Ah ^ 2).trace = -(killingRatio L * ‖h‖ ^ 2) := by
      have hk := killingBilinear_eq_neg_trace_adMat (fun _ hW ↦ lieTangent_skew hW)
        (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB) e hspan Xh.2 (Y := Xh.1)
      have hc := adjointCasimirSq_eq_killingRatio L e hspan Xh.2
      rw [killingBilinear_self_eq_adjointCasimirSq, hc, hXh_n] at hk
      rw [sq]
      dsimp only [Ah]
      linarith only [hk]
    have htr_U_sub : |U.trace - (-(killingRatio L / 12) * ‖h‖ ^ 2)| ≤
        (m : ℝ) * C_rem * r₂ * ‖h‖ ^ 2 := by
      have heq : U.trace - (-(killingRatio L / 12) * ‖h‖ ^ 2) =
          (U - (1 / 12 : ℝ) • (Ah ^ 2)).trace := by
        rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_Ah2]
        ring
      rw [heq]
      unfold Matrix.trace
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin m, |(U - (1 / 12 : ℝ) • (Ah ^ 2)).diag i|
          ≤ ∑ _i : Fin m, C_rem * r₂ * ‖h‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hU_approx i i
        _ = (m : ℝ) * C_rem * r₂ * ‖h‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hε_le1 : C_U * ‖h‖ ^ 2 ≤ 1 := by
      have hh2_le_r : ‖h‖ ^ 2 ≤ r_jac := by
        have hh_le1 : ‖h‖ ≤ 1 := hh_le_r₂.trans hr₂_le1
        rw [sq]
        exact (mul_le_mul hh_le hh_le1 (norm_nonneg h) hr_pos.le).trans_eq (mul_one _)
      have h1 : C_U * r_jac ≤ 1 := by
        have hden : (0 : ℝ) < 20 * C_U + 20 := by positivity
        have hm := (le_div_iff₀ hden).mp hr_CU
        have hCU_nn : (0 : ℝ) ≤ C_U := by positivity
        nlinarith only [hm, hr_pos, hCU_nn]
      exact (mul_le_mul_of_nonneg_left hh2_le_r (by positivity)).trans h1
    have hdet_sub : |(1 + U).det - (1 + U.trace)| ≤ C_det * r₂ * ‖h‖ ^ 2 := by
      have hd := det_one_add_sub_trace_le
        (mul_nonneg (by positivity) (sq_nonneg ‖h‖)) hε_le1 hU_b
      have hrew : ((m : ℝ) ^ 2 + (m.factorial : ℝ)) * (2 : ℝ) ^ m * (C_U * ‖h‖ ^ 2) ^ 2 =
          C_det * ‖h‖ ^ 4 := by dsimp only [C_det]; ring
      rw [hrew] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left hh4_le_h2 (by positivity)).trans_eq
        (by ring))
    have hdet_le : (1 + U).det - 1 ≤ -(killingRatio L / 24) * ‖h‖ ^ 2 := by
      have ht1 := (abs_le.mp hdet_sub).2
      have ht2 := (abs_le.mp htr_U_sub).2
      have hsum : (1 + U).det - 1 ≤
          -(killingRatio L / 12) * ‖h‖ ^ 2 +
            ((m : ℝ) * C_rem + C_det) * r₂ * ‖h‖ ^ 2 := by linarith only [ht1, ht2]
      have hr₂_K : ((m : ℝ) * C_rem + C_det) * r₂ ≤ killingRatio L / 24 := by
        have htot_pos : (0 : ℝ) < 48 * C_tot := by positivity
        have hm := (le_div_iff₀ htot_pos).mp hr_K
        dsimp only [r₂, C_tot] at hm ⊢
        linarith only [hm, hr_pos]
      have hmul := mul_le_mul_of_nonneg_right hr₂_K (sq_nonneg ‖h‖)
      linarith only [hsum, hmul]
    have hdet_eq_ratio : (1 + U).det =
        (haarExpJacobian (chartToLie H hCl x) *
          haarExpJacobian (chartToLie H hCl y)) /
          (haarExpJacobian Xm) ^ 2 := by
      rw [← hprod_U, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_nonsing_inv, hJx_det, hJy_det, hJm_det, Ring.inverse_eq_inv', sq]
      field_simp [hJm_p.ne']
    have hratio_pos : 0 < (haarExpJacobian (chartToLie H hCl x) *
        haarExpJacobian (chartToLie H hCl y)) / (haarExpJacobian Xm) ^ 2 :=
      div_pos (mul_pos hJx_p hJy_p) (sq_pos_of_pos hJm_p)
    have hlog_le := (Real.log_le_sub_one_of_pos hratio_pos).trans
      (hdet_eq_ratio ▸ hdet_le)
    rw [Real.log_div (mul_pos hJx_p hJy_p).ne' (sq_pos_of_pos hJm_p).ne',
      Real.log_mul hJx_p.ne' hJy_p.ne', Real.log_pow, Nat.cast_ofNat] at hlog_le
    rw [hh_sq] at hlog_le
    have hk_sq : 0 ≤ killingRatio L * ‖x - y‖ ^ 2 :=
      mul_nonneg hcK_pos.le (sq_nonneg _)
    linarith only [hlog_le, hk_sq]

end HaarJacobianMidpointConvexity


/-!
## Section 1B (`CWMP1b`): Finite-Ball Interior-Forest Poincaré Inequality and
Curved Wilson + Haar-Jacobian Cube Midpoint Convexity
-/

section ForestBallPoincareAndCurvedWilsonMidpoint

open scoped Matrix.Norms.Frobenius

/-- Number of dynamic (interior, non-forest) links in `ballLinkPred M R z`. -/
def dynBallLinkCount (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) : ℕ :=
  open Classical in
  Fintype.card {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1}

private def dynBallLinkEquiv (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Fin (dynBallLinkCount M R z) ≃
      {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} := by
  classical
  unfold dynBallLinkCount
  exact (Fintype.equivFin _).symm

/-- Explicit `M`-independent Poincaré constant bounding `∑_e ‖V e‖_F^2` by
    `∑_p ‖linPlaqCurl V p‖_F^2` for any tangent field supported on non-forest ball links. -/
def ballForestPoincareConst (R : ℕ) : ℝ :=
  24 * ((2 * R + 1 : ℝ) ^ 4) * ((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) ^ 2 *
    ((2 * R + 3 : ℝ) ^ 4)

/-- Embeds a flattened cube coordinate vector `x : Fin (K * m) → ℝ` as a skew-Hermitian
    matrix link field on `Link4D (cube4 M)`, vanishing on forest and exterior links. -/
def cubeVecToLieField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (x : Fin (dynBallLinkCount M R z *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ)
    (e : Link4D (cube4 M)) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
  if hb : ballLinkPred M R z e then
    if hf : ballAxis0ForestPred M R z e then 0
    else
      (chartToLie (carrierRange L) (isClosed_carrierRange L)
        (WithLp.toLp 2
          (coordBlockSlice x ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩)))).1
  else 0

/-- Exponential group configuration `Link4D (cube4 M) → carrierRange L` patched from a
    cube coordinate vector `x : Fin (K * m) → ℝ`, `1` on `ballAxis0ForestPred`, and
    `W_ext` outside `ballLinkPred`. -/
def cubeVecToGroupField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W_ext : Link4D (cube4 M) → carrierRange L)
    (x : Fin (dynBallLinkCount M R z *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) :
    Link4D (cube4 M) → carrierRange L :=
  patchNonForestBallLinks M R z
    (fun w ↦ expEucl (carrierRange L) (isClosed_carrierRange L)
      (WithLp.toLp 2 (coordBlockSlice x ((dynBallLinkEquiv M R z).symm w))))
    W_ext

/-- Flat Maxwell quadratic curl semi-norm `Q_flat(v) = (β / 2) * ∑_p ‖linPlaqCurl V p‖_F^2`
    on cube coordinate differences `v : Fin (K * m) → ℝ`. -/
def flatMaxwellQuadForm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (M R : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    (v : Fin (dynBallLinkCount M R z *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) : ℝ :=
  (β / 2) * ∑ p : Plaquette4D (cube4 M),
    frobNorm (linPlaqCurl (cubeVecToLieField L M R z v) p) ^ 2

/-- Globally continuous curved negative log-density on `Fin (K * m) → ℝ`, equal to
    `-wilsonAction4D (matrixPlaq L) β (cubeVecToGroupField ...) - ∑_k log haarExpJacobian`
    on every small-field cube `[-r_sf, r_sf]^(K * m)` with `√m * r_sf ≤ 1 / 10`. -/
def curvedBallCubeNegLogDensity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (M R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (W_ext : Link4D (cube4 M) → carrierRange L)
    (x : Fin (dynBallLinkCount M R z *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) : ℝ :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  (-wilsonAction4D (matrixPlaq L) β (cubeVecToGroupField L M R z W_ext x)) -
    ∑ k : Fin (dynBallLinkCount M R z),
      Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))

private def siteCoordCwmp {M : ℕ} (z : Site4D (cube4 M)) (α : Fin 4) : ZMod M :=
  z α

private lemma siteCoordCwmp_unshiftSite4D {M : ℕ} (x : Site4D (cube4 M)) (μ α : Fin 4) :
    siteCoordCwmp (unshiftSite4D x μ) α =
      if α = μ then siteCoordCwmp x μ - 1 else siteCoordCwmp x α := by
  unfold siteCoordCwmp unshiftSite4D
  by_cases h : α = μ
  · subst h; rw [Function.update_self]; simp only [↓reduceIte]; rfl
  · rw [Function.update_of_ne h]; simp only [h, ↓reduceIte]; rfl

private lemma siteCoordCwmp_shiftSite4D {M : ℕ} (x : Site4D (cube4 M)) (μ α : Fin 4) :
    siteCoordCwmp (shiftSite4D x μ) α =
      if α = μ then siteCoordCwmp x μ + 1 else siteCoordCwmp x α := by
  unfold siteCoordCwmp shiftSite4D
  by_cases h : α = μ
  · subst h; rw [Function.update_self]; simp only [↓reduceIte]; rfl
  · rw [Function.update_of_ne h]; simp only [h, ↓reduceIte]; rfl

private lemma siteCoordCwmp_update {M : ℕ} (x : Site4D (cube4 M)) (μ : Fin 4)
    (v : ZMod M) (α : Fin 4) :
    siteCoordCwmp (Function.update x μ v) α = if α = μ then v else siteCoordCwmp x α := by
  unfold siteCoordCwmp Function.update
  by_cases h : α = μ
  · subst h; rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl

private lemma torusCoordDist_le_iff_offset_cwmp {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (c u : ZMod M) :
    torusCoordDist M c u ≤ R ↔ (u - (c - (R : ZMod M))).val ≤ 2 * R := by
  constructor
  · intro hd
    unfold torusCoordDist at hd
    rcases le_total (c - u).val (u - c).val with hle | hle
    · rw [min_eq_left hle] at hd
      set d := (c - u).val
      have hd_le : d ≤ R := hd
      have heq : u - (c - (R : ZMod M)) = ((R - d : ℕ) : ZMod M) := by
        have h1 : ((d : ℕ) : ZMod M) = c - u := ZMod.natCast_zmod_val (c - u)
        rw [Nat.cast_sub hd_le, h1]; ring
      rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [min_eq_right hle] at hd
      set d := (u - c).val
      have hd_le : d ≤ R := hd
      have heq : u - (c - (R : ZMod M)) = ((R + d : ℕ) : ZMod M) := by
        have h1 : ((d : ℕ) : ZMod M) = u - c := ZMod.natCast_zmod_val (u - c)
        rw [Nat.cast_add, h1]; ring
      rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega
  · intro hk
    set k := (u - (c - (R : ZMod M))).val
    have hk_cast : ((k : ℕ) : ZMod M) = u - (c - (R : ZMod M)) := ZMod.natCast_zmod_val _
    unfold torusCoordDist
    rcases le_or_gt R k with hRk | hkR
    · have huc : u - c = ((k - R : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hRk, hk_cast]; ring
      rw [huc]
      exact (min_le_right _ _).trans
        ((ZMod.val_natCast_of_lt (by omega)).le.trans (by omega))
    · have hcu : c - u = ((R - k : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hkR.le, hk_cast]; ring
      rw [hcu]
      exact (min_le_left _ _).trans
        ((ZMod.val_natCast_of_lt (by omega)).le.trans (by omega))

private lemma ballLinkPred_iff_offsets_cwmp {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (z : Site4D (cube4 M)) (e : Link4D (cube4 M)) :
    ballLinkPred M R z e ↔
      ∀ α : Fin 4,
        (siteCoordCwmp e.1 α - (siteCoordCwmp z α - (R : ZMod M))).val ≤ 2 * R := by
  unfold ballLinkPred torusInfDist
  constructor
  · intro h α
    exact (torusCoordDist_le_iff_offset_cwmp hM (siteCoordCwmp z α)
      (siteCoordCwmp e.1 α)).mp
      ((Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (z ν) (e.1 ν))
        (Finset.mem_univ α)).trans h)
  · intro hall
    exact Finset.sup_le fun α _ ↦
      (torusCoordDist_le_iff_offset_cwmp hM (siteCoordCwmp z α)
        (siteCoordCwmp e.1 α)).mpr (hall α)

private lemma neg_one_val_zmod_cwmp {M : ℕ} [NeZero M] (hM1 : 1 ≤ M) :
    ((-1 : ZMod M)).val = M - 1 := by
  have hcast : ((M - 1 : ℕ) : ZMod M) + 1 = 0 := by
    have hc1 : ((M - 1 : ℕ) : ZMod M) + ((1 : ℕ) : ZMod M) = 0 := by
      rw [← Nat.cast_add, show M - 1 + 1 = M by omega, ZMod.natCast_self]
    simpa only [Nat.cast_one] using hc1
  rw [← eq_neg_of_add_eq_zero_left hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma ballInteriorVertexPred_iff_offsets_cwmp {M R : ℕ} [NeZero M]
    (hM : 2 * R + 2 < M) (z x : Site4D (cube4 M)) :
    ballInteriorVertexPred M R z x ↔
      ∀ μ : Fin 4,
        1 ≤ (siteCoordCwmp x μ - (siteCoordCwmp z μ - (R : ZMod M))).val ∧
          (siteCoordCwmp x μ - (siteCoordCwmp z μ - (R : ZMod M))).val ≤ 2 * R := by
  constructor
  · rintro ⟨hfwd, hbwd⟩ μ
    have hk_le : (siteCoordCwmp x μ - (siteCoordCwmp z μ - (R : ZMod M))).val ≤ 2 * R :=
      (ballLinkPred_iff_offsets_cwmp hM z (x, 0)).mp (hfwd 0) μ
    refine ⟨?_, hk_le⟩
    by_contra hk0
    have h0 : (siteCoordCwmp x μ - (siteCoordCwmp z μ - (R : ZMod M))).val = 0 := by
      omega
    have hx_eq : siteCoordCwmp x μ = siteCoordCwmp z μ - (R : ZMod M) :=
      sub_eq_zero.mp (by
        rw [← ZMod.natCast_zmod_val (siteCoordCwmp x μ - _), h0, Nat.cast_zero])
    have hoff := (ballLinkPred_iff_offsets_cwmp hM z (unshiftSite4D x μ, μ)).mp (hbwd μ) μ
    dsimp only at hoff
    rw [siteCoordCwmp_unshiftSite4D] at hoff
    simp only [↓reduceIte] at hoff
    rw [hx_eq, show (siteCoordCwmp z μ - (R : ZMod M) - 1) -
      (siteCoordCwmp z μ - (R : ZMod M)) =
      (-1 : ZMod M) by ring, neg_one_val_zmod_cwmp (by omega)] at hoff
    omega
  · intro hall
    refine ⟨fun μ ↦ (ballLinkPred_iff_offsets_cwmp hM z (x, μ)).mpr fun α ↦ (hall α).2,
      fun μ ↦ (ballLinkPred_iff_offsets_cwmp hM z (unshiftSite4D x μ, μ)).mpr fun α ↦ ?_⟩
    dsimp only
    rw [siteCoordCwmp_unshiftSite4D]
    by_cases hα : α = μ
    · subst hα
      simp only [↓reduceIte]
      obtain ⟨h1, h2⟩ := hall α
      set k := (siteCoordCwmp x α - (siteCoordCwmp z α - (R : ZMod M))).val
      have hsub : (siteCoordCwmp x α - 1) - (siteCoordCwmp z α - (R : ZMod M)) =
          ((k - 1 : ℕ) : ZMod M) := by
        rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]; push_cast; ring
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]; omega
    · simp only [hα, ↓reduceIte]
      exact (hall α).2

private lemma shiftSiteIter4D_apply_cwmp {M : ℕ} (x₀ : Site4D (cube4 M))
    (μ : Fin 4) (t : ℕ) (α : Fin 4) :
    siteCoordCwmp (shiftSiteIter4D x₀ μ t) α =
      if α = μ then siteCoordCwmp x₀ μ + (t : ZMod M) else siteCoordCwmp x₀ α := by
  induction t with
  | zero =>
    by_cases h : α = μ <;> simp [shiftSiteIter4D, h]
  | succ s ih =>
    simp only [shiftSiteIter4D]
    rw [siteCoordCwmp_shiftSite4D]
    by_cases h : α = μ
    · subst h
      simp only [↓reduceIte] at ih ⊢
      rw [ih]; push_cast; ring
    · simp only [h, ↓reduceIte] at ih ⊢
      exact ih

private lemma card_ballLinkSet_le_cwmp {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (z : Site4D (cube4 M)) :
    (Finset.univ.filter (ballLinkPred M R z)).card ≤ 4 * (2 * R + 1) ^ 4 := by
  let emb : (Fin 4 → Fin (2 * R + 1)) × Fin 4 → Link4D (cube4 M) :=
    fun p ↦ (fun α ↦ siteCoordCwmp z α - (R : ZMod M) + ((p.1 α).1 : ZMod M), p.2)
  have hsub : Finset.univ.filter (ballLinkPred M R z) ⊆ Finset.univ.image emb := by
    intro e he
    have hoff := (ballLinkPred_iff_offsets_cwmp hM z e).mp (Finset.mem_filter.mp he).2
    refine Finset.mem_image.mpr
      ⟨(fun α ↦ ⟨(siteCoordCwmp e.1 α - (siteCoordCwmp z α - (R : ZMod M))).val,
        Nat.lt_succ_of_le (hoff α)⟩, e.2), Finset.mem_univ _, ?_⟩
    rcases e with ⟨y, μ⟩
    refine Prod.ext (funext fun α ↦ ?_) rfl
    change siteCoordCwmp z α - (R : ZMod M) +
      (((siteCoordCwmp y α - (siteCoordCwmp z α - (R : ZMod M))).val : ℕ) : ZMod M) =
      siteCoordCwmp y α
    rw [ZMod.natCast_zmod_val]; ring
  calc (Finset.univ.filter (ballLinkPred M R z)).card
      ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin 4 → Fin (2 * R + 1)) × Fin 4)).card :=
        Finset.card_image_le
    _ = 4 * (2 * R + 1) ^ 4 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        ring

private lemma card_nearPlaqSet_le_cwmp {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (z : Site4D (cube4 M)) :
    (Finset.univ.filter (fun p : Plaquette4D (cube4 M) ↦
      torusInfDist M z p.1 ≤ R + 1)).card ≤ 6 * (2 * R + 3) ^ 4 := by
  let emb : (Fin 4 → Fin (2 * R + 3)) × PlaqPlane4D → Plaquette4D (cube4 M) :=
    fun q ↦ (fun α ↦ siteCoordCwmp z α - ((R + 1 : ℕ) : ZMod M) +
      ((q.1 α).1 : ZMod M), q.2)
  have hsub : Finset.univ.filter (fun p : Plaquette4D (cube4 M) ↦
      torusInfDist M z p.1 ≤ R + 1) ⊆ Finset.univ.image emb := by
    intro p hp
    have hd : torusInfDist M z p.1 ≤ R + 1 := (Finset.mem_filter.mp hp).2
    have hoff : ∀ α : Fin 4,
        (siteCoordCwmp p.1 α - (siteCoordCwmp z α - ((R + 1 : ℕ) : ZMod M))).val ≤
        2 * R + 2 := fun α ↦ by
      have hα : torusCoordDist M (siteCoordCwmp z α) (siteCoordCwmp p.1 α) ≤ R + 1 :=
        (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (z ν) (p.1 ν))
          (Finset.mem_univ α)).trans hd
      unfold torusCoordDist at hα
      rcases le_total (siteCoordCwmp z α - siteCoordCwmp p.1 α).val
          (siteCoordCwmp p.1 α - siteCoordCwmp z α).val with hle | hle
      · rw [min_eq_left hle] at hα
        set k := (siteCoordCwmp z α - siteCoordCwmp p.1 α).val
        have heq : siteCoordCwmp p.1 α - (siteCoordCwmp z α - ((R + 1 : ℕ) : ZMod M)) =
            ((R + 1 - k : ℕ) : ZMod M) := by
          have hk : ((k : ℕ) : ZMod M) = siteCoordCwmp z α - siteCoordCwmp p.1 α :=
            ZMod.natCast_zmod_val _
          rw [Nat.cast_sub hα, hk]; push_cast; ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega
      · rw [min_eq_right hle] at hα
        let k := (siteCoordCwmp p.1 α - siteCoordCwmp z α).val
        have heq : siteCoordCwmp p.1 α - (siteCoordCwmp z α - ((R + 1 : ℕ) : ZMod M)) =
            ((R + 1 + k : ℕ) : ZMod M) := by
          dsimp only [k]
          push_cast
          rw [ZMod.natCast_zmod_val]; ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega
    refine Finset.mem_image.mpr
      ⟨(fun α ↦ ⟨(siteCoordCwmp p.1 α -
          (siteCoordCwmp z α - ((R + 1 : ℕ) : ZMod M))).val,
        Nat.lt_succ_of_le (hoff α)⟩, p.2), Finset.mem_univ _, ?_⟩
    rcases p with ⟨y, o⟩
    refine Prod.ext (funext fun α ↦ ?_) rfl
    change siteCoordCwmp z α - ((R + 1 : ℕ) : ZMod M) +
      (((siteCoordCwmp y α -
        (siteCoordCwmp z α - ((R + 1 : ℕ) : ZMod M))).val : ℕ) : ZMod M) =
      siteCoordCwmp y α
    rw [ZMod.natCast_zmod_val]; ring
  have hc6 : Fintype.card PlaqPlane4D = 6 := by decide
  calc (Finset.univ.filter (fun p : Plaquette4D (cube4 M) ↦
        torusInfDist M z p.1 ≤ R + 1)).card
      ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin 4 → Fin (2 * R + 3)) × PlaqPlane4D)).card :=
        Finset.card_image_le
    _ = 6 * (2 * R + 3) ^ 4 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hc6]
        ring

private lemma frobNorm_linOrientedCurl_eq_cwmp {d : ℕ} {N : Fin 4 → ℕ}
    (V : Link4D N → Matrix (Fin d) (Fin d) ℂ) (y : Site4D N) {μ ν : Fin 4}
    (hne : μ ≠ ν) :
    frobNorm (linOrientedCurl V y μ ν) = frobNorm (linPlaqCurl V (plaqOfNe y hne)) := by
  unfold plaqOfNe
  by_cases h : μ < ν
  · simp only [h, ↓reduceDIte]; rfl
  · simp only [h, ↓reduceDIte]
    have hneg : linOrientedCurl V y μ ν =
        -linPlaqCurl V (y, ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩) := by
      unfold linOrientedCurl linPlaqCurl; dsimp only; abel
    rw [hneg, frobNorm_neg]

private lemma torusCoordDist_sub_R_sub_one_le {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (c : ZMod M) :
    torusCoordDist M c (c - (R : ZMod M) - 1) ≤ R + 1 := by
  unfold torusCoordDist
  have hdiff : c - (c - (R : ZMod M) - 1) = ((R + 1 : ℕ) : ZMod M) := by
    push_cast; ring
  rw [hdiff]
  exact (min_le_left _ _).trans ((ZMod.val_natCast_of_lt (by omega)).le)

private lemma nonForest_ball_poincare_le {M R d : ℕ} [NeZero M] (hM : 2 * R + 2 < M)
    (z : Site4D (cube4 M)) (V : Link4D (cube4 M) → Matrix (Fin d) (Fin d) ℂ)
    (h_ext : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → V e = 0)
    (h_for : ∀ e : Link4D (cube4 M), ballAxis0ForestPred M R z e → V e = 0) :
    (∑ e : Link4D (cube4 M), frobNorm (V e) ^ 2) ≤
      ballForestPoincareConst R *
        ∑ p : Plaquette4D (cube4 M), frobNorm (linPlaqCurl V p) ^ 2 := by
  set nearP : Finset (Plaquette4D (cube4 M)) :=
    Finset.univ.filter fun p ↦ torusInfDist M z p.1 ≤ R + 1
  set B : ℝ := ∑ p ∈ nearP, frobNorm (linPlaqCurl V p)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hcurl_le_B : ∀ (w : Site4D (cube4 M)) {μ ν : Fin 4} (hne : μ ≠ ν),
      torusInfDist M z w ≤ R + 1 → frobNorm (linOrientedCurl V w μ ν) ≤ B :=
    fun w {μ ν} hne hw ↦ by
      rw [frobNorm_linOrientedCurl_eq_cwmp V w hne]
      have hp_fst : (plaqOfNe w hne).1 = w := by
        unfold plaqOfNe; by_cases h : μ < ν <;> simp [h]
      have hmem : plaqOfNe w hne ∈ nearP := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hp_fst]; exact hw
      exact Finset.single_le_sum (fun _ _ ↦ frobNorm_nonneg _) hmem
  -- Step 1: Axis-0 links with offset `< 2 * R` have `frobNorm (V (y, 0)) ≤ B`
  have h_case1 : ∀ y : Site4D (cube4 M),
      (siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val < 2 * R →
        frobNorm (V (y, 0)) ≤ B := by
    intro y hy0_lt
    by_cases hb : ballLinkPred M R z (y, 0)
    · by_cases hf : ballAxis0ForestPred M R z (y, 0)
      · rw [h_for (y, 0) hf, frobNorm_zero]; exact hB_nn
      · have hy_off := (ballLinkPred_iff_offsets_cwmp hM z (y, 0)).mp hb
        dsimp only at hy_off
        have hnot_int : ¬ ballInteriorVertexPred M R z (shiftSite4D y 0) :=
          fun hint ↦ hf ⟨rfl, hb, hint⟩
        rw [ballInteriorVertexPred_iff_offsets_cwmp hM] at hnot_int
        have hex_α : ∃ α : Fin 4, α ≠ 0 ∧
            (siteCoordCwmp y α - (siteCoordCwmp z α - (R : ZMod M))).val = 0 := by
          by_contra hall
          apply hnot_int
          intro α
          rw [siteCoordCwmp_shiftSite4D]
          by_cases hα0 : α = 0
          · subst hα0
            simp only [↓reduceIte]
            set k := (siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val
            have h1 : (siteCoordCwmp y 0 + 1) - (siteCoordCwmp z 0 - (R : ZMod M)) =
                ((k + 1 : ℕ) : ZMod M) := by
              have hk : ((k : ℕ) : ZMod M) =
                  siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M)) :=
                ZMod.natCast_zmod_val _
              rw [Nat.cast_add, Nat.cast_one, hk]; ring
            rw [h1, ZMod.val_natCast_of_lt (by omega)]; omega
          · simp only [hα0, ↓reduceIte]
            have hne0 : (siteCoordCwmp y α -
                (siteCoordCwmp z α - (R : ZMod M))).val ≠ 0 :=
              fun h0 ↦ hall ⟨α, hα0, h0⟩
            have hle := hy_off α
            omega
        obtain ⟨α, hα0, hyα0⟩ := hex_α
        have hyα_eq : siteCoordCwmp y α = siteCoordCwmp z α - (R : ZMod M) :=
          sub_eq_zero.mp (by
            rw [← ZMod.natCast_zmod_val (siteCoordCwmp y α - _), hyα0, Nat.cast_zero])
        set w := unshiftSite4D y α
        have hw_shift : shiftSite4D w α = y := by
          funext ρ; unfold w shiftSite4D unshiftSite4D
          by_cases h : ρ = α
          · subst h; simp
          · simp [h]
        have hwα : siteCoordCwmp w α = siteCoordCwmp z α - (R : ZMod M) - 1 := by
          dsimp only [w]
          rw [siteCoordCwmp_unshiftSite4D]
          simp only [↓reduceIte, hyα_eq]
        have hw_not_ball : ∀ μ : Fin 4, ¬ ballLinkPred M R z (w, μ) := fun μ hbw ↦ by
          have hoff := (ballLinkPred_iff_offsets_cwmp hM z (w, μ)).mp hbw α
          dsimp only at hoff
          rw [hwα, show (siteCoordCwmp z α - (R : ZMod M) - 1) -
            (siteCoordCwmp z α - (R : ZMod M)) =
            (-1 : ZMod M) by ring, neg_one_val_zmod_cwmp (by omega)] at hoff
          omega
        have hw0_not_ball : ¬ ballLinkPred M R z (shiftSite4D w 0, α) := fun hbw ↦ by
          have hoff := (ballLinkPred_iff_offsets_cwmp hM z (shiftSite4D w 0, α)).mp hbw α
          dsimp only at hoff
          rw [siteCoordCwmp_shiftSite4D] at hoff
          simp only [hα0, ↓reduceIte] at hoff
          rw [hwα, show (siteCoordCwmp z α - (R : ZMod M) - 1) -
            (siteCoordCwmp z α - (R : ZMod M)) =
            (-1 : ZMod M) by ring, neg_one_val_zmod_cwmp (by omega)] at hoff
          omega
        have hid : V (y, 0) = linOrientedCurl V w α 0 := by
          unfold linOrientedCurl
          rw [hw_shift, h_ext (w, α) (hw_not_ball α), h_ext (w, 0) (hw_not_ball 0),
            h_ext (shiftSite4D w 0, α) hw0_not_ball]
          abel
        have hw_near : torusInfDist M z w ≤ R + 1 := by
          unfold torusInfDist
          refine Finset.sup_le fun ν _ ↦ ?_
          change torusCoordDist M (siteCoordCwmp z ν) (siteCoordCwmp w ν) ≤ R + 1
          by_cases hνα : ν = α
          · subst hνα; rw [hwα]; exact torusCoordDist_sub_R_sub_one_le hM _
          · have hwy : siteCoordCwmp w ν = siteCoordCwmp y ν := by
              dsimp only [w]; rw [siteCoordCwmp_unshiftSite4D]; simp [hνα]
            rw [hwy]
            exact ((torusCoordDist_le_iff_offset_cwmp hM (siteCoordCwmp z ν)
              (siteCoordCwmp y ν)).mpr (hy_off ν)).trans (Nat.le_succ R)
        rw [hid]
        exact hcurl_le_B w hα0 hw_near
    · rw [h_ext (y, 0) hb, frobNorm_zero]; exact hB_nn
  -- Step 2: Transverse links `μ ≠ 0` satisfy `frobNorm (V (y, μ)) ≤ 3 * (2 * R + 1) * B`
  have h_case2 : ∀ (y : Site4D (cube4 M)) {μ : Fin 4}, μ ≠ 0 →
      frobNorm (V (y, μ)) ≤ 3 * (2 * R + 1 : ℝ) * B := by
    intro y μ hμ0
    by_cases hb : ballLinkPred M R z (y, μ)
    · have hy_off := (ballLinkPred_iff_offsets_cwmp hM z (y, μ)).mp hb
      dsimp only at hy_off
      set k := (siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val
      have hk_le : k ≤ 2 * R := hy_off 0
      set x₀ := Function.update y 0 ((siteCoordCwmp z 0 - (R : ZMod M) - 1 : ZMod M))
      have hx₀_not : ¬ ballLinkPred M R z (x₀, μ) := fun hbx ↦ by
        have hoff := (ballLinkPred_iff_offsets_cwmp hM z (x₀, μ)).mp hbx 0
        dsimp only [x₀] at hoff
        rw [siteCoordCwmp_update] at hoff
        simp only [↓reduceIte] at hoff
        rw [show (siteCoordCwmp z 0 - (R : ZMod M) - 1) -
          (siteCoordCwmp z 0 - (R : ZMod M)) =
          (-1 : ZMod M) by ring, neg_one_val_zmod_cwmp (by omega)] at hoff
        omega
      have hstep_ind : ∀ t ≤ k + 1,
          frobNorm (V (shiftSiteIter4D x₀ 0 t, μ)) ≤ 3 * (t : ℝ) * B := by
        intro t
        induction t with
        | zero =>
          intro _
          change frobNorm (V (x₀, μ)) ≤ 3 * ((0 : ℕ) : ℝ) * B
          rw [h_ext (x₀, μ) hx₀_not, frobNorm_zero]; simp
        | succ t ih =>
          intro ht_le
          set u := shiftSiteIter4D x₀ 0 t
          have hrel : V (shiftSite4D u 0, μ) = V (u, μ) +
              linOrientedCurl V u 0 μ - V (u, 0) + V (shiftSite4D u μ, 0) := by
            unfold linOrientedCurl; abel
          have hu_near : torusInfDist M z u ≤ R + 1 := by
            unfold torusInfDist
            refine Finset.sup_le fun ν _ ↦ ?_
            change torusCoordDist M (siteCoordCwmp z ν) (siteCoordCwmp u ν) ≤ R + 1
            dsimp only [u]
            rw [shiftSiteIter4D_apply_cwmp]
            by_cases hν0 : ν = 0
            · subst hν0
              simp only [↓reduceIte]; dsimp only [x₀]; rw [siteCoordCwmp_update]
              simp only [↓reduceIte]
              rcases eq_or_ne t 0 with rfl | ht0
              · simp only [Nat.cast_zero, add_zero]
                exact torusCoordDist_sub_R_sub_one_le hM _
              · have heq : (siteCoordCwmp z 0 - (R : ZMod M) - 1 + (t : ZMod M)) -
                    (siteCoordCwmp z 0 - (R : ZMod M)) = ((t - 1 : ℕ) : ZMod M) := by
                  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ht0)]
                  push_cast; ring
                exact ((torusCoordDist_le_iff_offset_cwmp hM (siteCoordCwmp z 0) _).mpr
                  (by rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega)).trans
                    (Nat.le_succ R)
            · simp only [hν0, ↓reduceIte]; dsimp only [x₀]; rw [siteCoordCwmp_update]
              simp only [hν0, ↓reduceIte]
              exact ((torusCoordDist_le_iff_offset_cwmp hM (siteCoordCwmp z ν)
                (siteCoordCwmp y ν)).mpr (hy_off ν)).trans (Nat.le_succ R)
          have hb_curl : frobNorm (linOrientedCurl V u 0 μ) ≤ B :=
            hcurl_le_B u hμ0.symm hu_near
          have hb_u0 : frobNorm (V (u, 0)) ≤ B ∧
              frobNorm (V (shiftSite4D u μ, 0)) ≤ B := by
            rcases eq_or_ne t 0 with rfl | ht0
            · have hu0_coord : siteCoordCwmp u 0 =
                  siteCoordCwmp z 0 - (R : ZMod M) - 1 := by
                change siteCoordCwmp x₀ 0 = _
                dsimp only [x₀]; rw [siteCoordCwmp_update]; simp
              have h1 : ¬ ballLinkPred M R z (u, 0) := fun hbu ↦ by
                have hoff := (ballLinkPred_iff_offsets_cwmp hM z (u, 0)).mp hbu 0
                dsimp only at hoff
                rw [hu0_coord, show (siteCoordCwmp z 0 - (R : ZMod M) - 1) -
                  (siteCoordCwmp z 0 - (R : ZMod M)) =
                  (-1 : ZMod M) by ring, neg_one_val_zmod_cwmp (by omega)] at hoff
                omega
              have h2 : ¬ ballLinkPred M R z (shiftSite4D u μ, 0) := fun hbu ↦ by
                have hoff := (ballLinkPred_iff_offsets_cwmp hM z
                  (shiftSite4D u μ, 0)).mp hbu 0
                dsimp only at hoff
                rw [siteCoordCwmp_shiftSite4D] at hoff
                simp only [hμ0.symm, ↓reduceIte] at hoff
                rw [hu0_coord, show (siteCoordCwmp z 0 - (R : ZMod M) - 1) -
                  (siteCoordCwmp z 0 - (R : ZMod M)) = (-1 : ZMod M) by ring,
                  neg_one_val_zmod_cwmp (by omega)] at hoff
                omega
              rw [h_ext _ h1, h_ext _ h2, frobNorm_zero]; exact ⟨hB_nn, hB_nn⟩
            · have hu0_lt : (siteCoordCwmp u 0 -
                  (siteCoordCwmp z 0 - (R : ZMod M))).val < 2 * R := by
                dsimp only [u]
                rw [shiftSiteIter4D_apply_cwmp]
                simp only [↓reduceIte]; dsimp only [x₀]; rw [siteCoordCwmp_update]
                simp only [↓reduceIte]
                have heq : (siteCoordCwmp z 0 - (R : ZMod M) - 1 + (t : ZMod M)) -
                    (siteCoordCwmp z 0 - (R : ZMod M)) = ((t - 1 : ℕ) : ZMod M) := by
                  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ht0)]
                  push_cast; ring
                rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega
              have hsu0_lt : (siteCoordCwmp (shiftSite4D u μ) 0 -
                  (siteCoordCwmp z 0 - (R : ZMod M))).val < 2 * R := by
                rw [siteCoordCwmp_shiftSite4D]
                simp only [hμ0.symm, ↓reduceIte]
                exact hu0_lt
              exact ⟨h_case1 u hu0_lt, h_case1 (shiftSite4D u μ) hsu0_lt⟩
          change frobNorm (V (shiftSite4D u 0, μ)) ≤ 3 * ((t + 1 : ℕ) : ℝ) * B
          rw [hrel]
          have ht1 := frobNorm_add_le
            (V (u, μ) + linOrientedCurl V u 0 μ - V (u, 0)) (V (shiftSite4D u μ, 0))
          have ht2 := frobNorm_sub_le (V (u, μ) + linOrientedCurl V u 0 μ) (V (u, 0))
          have ht3 := frobNorm_add_le (V (u, μ)) (linOrientedCurl V u 0 μ)
          have hih := ih (by omega)
          push_cast; linarith [hb_u0.1, hb_u0.2]
      have hiter_eq : shiftSiteIter4D x₀ 0 (k + 1) = y := by
        funext ν
        change siteCoordCwmp (shiftSiteIter4D x₀ 0 (k + 1)) ν = siteCoordCwmp y ν
        rw [shiftSiteIter4D_apply_cwmp]
        by_cases hν0 : ν = 0
        · subst hν0
          simp only [↓reduceIte]; dsimp only [x₀]; rw [siteCoordCwmp_update]
          simp only [↓reduceIte]
          have hk_c : ((k : ℕ) : ZMod M) =
              siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M)) :=
            ZMod.natCast_zmod_val _
          push_cast; rw [hk_c]; ring
        · simp only [hν0, ↓reduceIte]; dsimp only [x₀]; rw [siteCoordCwmp_update]
          simp only [hν0, ↓reduceIte]
      have hb_k := hstep_ind (k + 1) le_rfl
      rw [hiter_eq] at hb_k
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (2 * R + 1 : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    · rw [h_ext (y, μ) hb, frobNorm_zero]; positivity
  -- Step 3: Uniform bound `frobNorm (V e) ≤ (2 * R + 1) * (6 * R + 4) * B` across all links
  have h_all : ∀ e : Link4D (cube4 M),
      frobNorm (V e) ≤ (2 * R + 1 : ℝ) * (6 * R + 4 : ℝ) * B := by
    rintro ⟨y, μ⟩
    by_cases hb : ballLinkPred M R z (y, μ)
    · by_cases hμ0 : μ = 0
      · subst hμ0
        have hy_off := (ballLinkPred_iff_offsets_cwmp hM z (y, 0)).mp hb
        dsimp only at hy_off
        rcases lt_or_eq_of_le (hy_off 0) with hlt | heq_top
        · have h1 := h_case1 y hlt
          have hge1 : (1 : ℝ) ≤ (2 * R + 1 : ℝ) * (6 * R + 4 : ℝ) := by nlinarith
          nlinarith
        · set j := (siteCoordCwmp y 1 - (siteCoordCwmp z 1 - (R : ZMod M))).val
          have hj_le : j ≤ 2 * R := hy_off 1
          set w₀ := Function.update y 1 ((siteCoordCwmp z 1 - (R : ZMod M) - 1 : ZMod M))
          have h10 : (1 : Fin 4) ≠ 0 := by decide
          have hw₀_not : ¬ ballLinkPred M R z (w₀, 0) := fun hbw ↦ by
            have hoff := (ballLinkPred_iff_offsets_cwmp hM z (w₀, 0)).mp hbw 1
            dsimp only [w₀] at hoff
            rw [siteCoordCwmp_update] at hoff
            simp only [↓reduceIte] at hoff
            rw [show (siteCoordCwmp z 1 - (R : ZMod M) - 1) -
              (siteCoordCwmp z 1 - (R : ZMod M)) =
              (-1 : ZMod M) by ring, neg_one_val_zmod_cwmp (by omega)] at hoff
            omega
          have hstep_j : ∀ s ≤ j + 1,
              frobNorm (V (shiftSiteIter4D w₀ 1 s, 0)) ≤
                (s : ℝ) * (6 * R + 4 : ℝ) * B := by
            intro s
            induction s with
            | zero =>
              intro _
              change frobNorm (V (w₀, 0)) ≤ ((0 : ℕ) : ℝ) * (6 * R + 4 : ℝ) * B
              rw [h_ext (w₀, 0) hw₀_not, frobNorm_zero]; simp
            | succ s ih =>
              intro hs_le
              set v := shiftSiteIter4D w₀ 1 s
              have hv0_eq : siteCoordCwmp v 0 = siteCoordCwmp y 0 := by
                dsimp only [v]
                rw [shiftSiteIter4D_apply_cwmp]
                simp only [h10.symm, ↓reduceIte]; dsimp only [w₀]
                rw [siteCoordCwmp_update]; simp only [h10.symm, ↓reduceIte]
              have hv_top_out : ¬ ballLinkPred M R z (shiftSite4D v 0, 1) := fun hbv ↦ by
                have hoff := (ballLinkPred_iff_offsets_cwmp hM z
                  (shiftSite4D v 0, 1)).mp hbv 0
                dsimp only at hoff
                rw [siteCoordCwmp_shiftSite4D] at hoff
                simp only [↓reduceIte, hv0_eq] at hoff
                have h2R1 : (siteCoordCwmp y 0 + 1) -
                    (siteCoordCwmp z 0 - (R : ZMod M)) =
                    ((2 * R + 1 : ℕ) : ZMod M) := by
                  have hy0_c : ((2 * R : ℕ) : ZMod M) =
                      siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M)) := by
                    rw [← heq_top, ZMod.natCast_zmod_val]
                  push_cast at hy0_c ⊢; linear_combination -hy0_c
                rw [h2R1, ZMod.val_natCast_of_lt (by omega)] at hoff
                omega
              have hrel : V (shiftSite4D v 1, 0) = V (v, 0) +
                  linOrientedCurl V v 1 0 - V (v, 1) := by
                unfold linOrientedCurl
                rw [h_ext (shiftSite4D v 0, 1) hv_top_out]
                abel
              have hv_near : torusInfDist M z v ≤ R + 1 := by
                unfold torusInfDist
                refine Finset.sup_le fun ν _ ↦ ?_
                change torusCoordDist M (siteCoordCwmp z ν) (siteCoordCwmp v ν) ≤ R + 1
                dsimp only [v]
                rw [shiftSiteIter4D_apply_cwmp]
                by_cases hν1 : ν = 1
                · subst hν1
                  simp only [↓reduceIte]; dsimp only [w₀]; rw [siteCoordCwmp_update]
                  simp only [↓reduceIte]
                  rcases eq_or_ne s 0 with rfl | hs0
                  · simp only [Nat.cast_zero, add_zero]
                    exact torusCoordDist_sub_R_sub_one_le hM _
                  · have heq : (siteCoordCwmp z 1 - (R : ZMod M) - 1 + (s : ZMod M)) -
                        (siteCoordCwmp z 1 - (R : ZMod M)) = ((s - 1 : ℕ) : ZMod M) := by
                      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hs0)]
                      push_cast; ring
                    exact ((torusCoordDist_le_iff_offset_cwmp hM (siteCoordCwmp z 1) _).mpr
                      (by rw [heq, ZMod.val_natCast_of_lt (by omega)]; omega)).trans
                        (Nat.le_succ R)
                · simp only [hν1, ↓reduceIte]; dsimp only [w₀]; rw [siteCoordCwmp_update]
                  simp only [hν1, ↓reduceIte]
                  exact ((torusCoordDist_le_iff_offset_cwmp hM (siteCoordCwmp z ν)
                    (siteCoordCwmp y ν)).mpr (hy_off ν)).trans (Nat.le_succ R)
              have hb_curl : frobNorm (linOrientedCurl V v 1 0) ≤ B :=
                hcurl_le_B v h10 hv_near
              have hb_v1 : frobNorm (V (v, 1)) ≤ 3 * (2 * R + 1 : ℝ) * B :=
                h_case2 v h10
              change frobNorm (V (shiftSite4D v 1, 0)) ≤
                ((s + 1 : ℕ) : ℝ) * (6 * R + 4 : ℝ) * B
              rw [hrel]
              have ht1 := frobNorm_sub_le (V (v, 0) + linOrientedCurl V v 1 0) (V (v, 1))
              have ht2 := frobNorm_add_le (V (v, 0)) (linOrientedCurl V v 1 0)
              have hih := ih (by omega)
              push_cast; linarith
          have hiter_y : shiftSiteIter4D w₀ 1 (j + 1) = y := by
            funext ν
            change siteCoordCwmp (shiftSiteIter4D w₀ 1 (j + 1)) ν = siteCoordCwmp y ν
            rw [shiftSiteIter4D_apply_cwmp]
            by_cases hν1 : ν = 1
            · subst hν1
              simp only [↓reduceIte]; dsimp only [w₀]; rw [siteCoordCwmp_update]
              simp only [↓reduceIte]
              have hj_c : ((j : ℕ) : ZMod M) =
                  siteCoordCwmp y 1 - (siteCoordCwmp z 1 - (R : ZMod M)) :=
                ZMod.natCast_zmod_val _
              push_cast; rw [hj_c]; ring
            · simp only [hν1, ↓reduceIte]; dsimp only [w₀]; rw [siteCoordCwmp_update]
              simp only [hν1, ↓reduceIte]
          have hb_j := hstep_j (j + 1) le_rfl
          rw [hiter_y] at hb_j
          have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (2 * R + 1 : ℝ) := by
            exact_mod_cast (by omega)
          exact hb_j.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hj1_le (by positivity)) hB_nn)
      · have h2 := h_case2 y hμ0
        have hge : 3 * (2 * R + 1 : ℝ) ≤ (2 * R + 1 : ℝ) * (6 * R + 4 : ℝ) := by
          nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_right hge hB_nn)
    · rw [h_ext (y, μ) hb, frobNorm_zero]; positivity
  -- Step 4: Sum over `ballLinkPred` and apply Cauchy–Schwarz on `nearP`
  have hsum_links : (∑ e : Link4D (cube4 M), frobNorm (V e) ^ 2) ≤
      4 * ((2 * R + 1 : ℝ) ^ 4) *
        (((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) ^ 2 * B ^ 2) := by
    have hsplit : (∑ e : Link4D (cube4 M), frobNorm (V e) ^ 2) =
        ∑ e ∈ Finset.univ.filter (ballLinkPred M R z), frobNorm (V e) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
      have hnb : ¬ ballLinkPred M R z e :=
        fun hb ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hb⟩)
      rw [h_ext e hnb, frobNorm_zero, zero_pow two_ne_zero]
    rw [hsplit]
    calc ∑ e ∈ Finset.univ.filter (ballLinkPred M R z), frobNorm (V e) ^ 2
        ≤ ∑ _e ∈ Finset.univ.filter (ballLinkPred M R z),
            (((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) * B) ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (h_all e) 2
      _ = ((Finset.univ.filter (ballLinkPred M R z)).card : ℝ) *
            (((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) ^ 2 * B ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * ((2 * R + 1 : ℝ) ^ 4) *
            (((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) ^ 2 * B ^ 2) := by
          have hc : ((Finset.univ.filter (ballLinkPred M R z)).card : ℝ) ≤
              4 * (2 * R + 1 : ℝ) ^ 4 := by
            exact_mod_cast card_ballLinkSet_le_cwmp hM z
          exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hB_sq : B ^ 2 ≤ 6 * ((2 * R + 3 : ℝ) ^ 4) *
      ∑ p : Plaquette4D (cube4 M), frobNorm (linPlaqCurl V p) ^ 2 := by
    have hcs : B ^ 2 ≤ (nearP.card : ℝ) *
        ∑ p ∈ nearP, frobNorm (linPlaqCurl V p) ^ 2 := by
      dsimp only [B]
      simpa using sq_sum_le_card_mul_sum_sq (s := nearP)
        (f := fun p ↦ frobNorm (linPlaqCurl V p))
    have hc_near : (nearP.card : ℝ) ≤ 6 * (2 * R + 3 : ℝ) ^ 4 := by
      exact_mod_cast card_nearPlaqSet_le_cwmp hM z
    have hsub_p : (∑ p ∈ nearP, frobNorm (linPlaqCurl V p) ^ 2) ≤
        ∑ p : Plaquette4D (cube4 M), frobNorm (linPlaqCurl V p) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    calc B ^ 2 ≤ (nearP.card : ℝ) * ∑ p ∈ nearP, frobNorm (linPlaqCurl V p) ^ 2 := hcs
      _ ≤ (6 * (2 * R + 3 : ℝ) ^ 4) *
            ∑ p ∈ nearP, frobNorm (linPlaqCurl V p) ^ 2 :=
          mul_le_mul_of_nonneg_right hc_near
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ 6 * ((2 * R + 3 : ℝ) ^ 4) *
            ∑ p : Plaquette4D (cube4 M), frobNorm (linPlaqCurl V p) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub_p (by positivity)
  have hm := mul_le_mul_of_nonneg_left hB_sq
    (by positivity : (0 : ℝ) ≤ 4 * ((2 * R + 1 : ℝ) ^ 4) *
      ((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) ^ 2)
  have hassoc : 4 * ((2 * R + 1 : ℝ) ^ 4) *
        (((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) ^ 2 * B ^ 2) =
      4 * ((2 * R + 1 : ℝ) ^ 4) *
        ((2 * R + 1 : ℝ) * (6 * R + 4 : ℝ)) ^ 2 * B ^ 2 := by ring
  rw [hassoc] at hsum_links
  refine (hsum_links.trans hm).trans_eq ?_
  unfold ballForestPoincareConst; ring

private lemma two_factor_midpoint_diff_le {d : ℕ}
    {Ap Am A0 KA Bp Bm B0 KB : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr20 : r ≤ 1 / 20)
    (hA0 : frobNorm (A0 - 1) ≤ 2 * r) (hB0 : frobNorm (B0 - 1) ≤ 2 * r)
    (hKA : frobNorm KA ≤ r) (hKB : frobNorm KB ≤ r)
    (hdA1 : frobNorm ((1 / 2 : ℝ) • (Ap - Am) - KA) ≤ 22 * r * frobNorm KA)
    (hdB1 : frobNorm ((1 / 2 : ℝ) • (Bp - Bm) - KB) ≤ 22 * r * frobNorm KB)
    (hdA2 : frobNorm ((1 / 2 : ℝ) • (Ap + Am) - A0 - (1 / 2 : ℝ) • (KA ^ 2)) ≤
      94 * r * frobNorm KA ^ 2)
    (hdB2 : frobNorm ((1 / 2 : ℝ) • (Bp + Bm) - B0 - (1 / 2 : ℝ) • (KB ^ 2)) ≤
      94 * r * frobNorm KB ^ 2) :
    frobNorm (A0 * B0 - 1) ≤ 5 * r ∧
    frobNorm ((1 / 2 : ℝ) • (Ap * Bp - Am * Bm) - (KA + KB)) ≤
      60 * r * (frobNorm KA + frobNorm KB) ∧
    frobNorm ((1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - A0 * B0 -
        ((1 / 2 : ℝ) • ((KA + KB) ^ 2) + (1 / 2 : ℝ) • (KA * KB - KB * KA))) ≤
      300 * r * (frobNorm KA ^ 2 + frobNorm KB ^ 2) := by
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hKA_nn := frobNorm_nonneg KA
  have hKB_nn := frobNorm_nonneg KB
  have hL0 : frobNorm (A0 * B0 - 1) ≤ 5 * r := by
    have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) (by positivity))
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    nlinarith
  have hdA1_b : frobNorm dA1 ≤ 3 * frobNorm KA := by
    have h := frobNorm_add_le (dA1 - KA) KA
    rw [sub_add_cancel] at h; nlinarith
  have hdB1_b : frobNorm dB1 ≤ 3 * frobNorm KB := by
    have h := frobNorm_add_le (dB1 - KB) KB
    rw [sub_add_cancel] at h; nlinarith
  have hKA2_b : frobNorm ((1 / 2 : ℝ) • (KA ^ 2)) ≤ frobNorm KA ^ 2 := by
    rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    linarith [frobNorm_mul_le KA KA, frobNorm_nonneg (KA * KA)]
  have hKB2_b : frobNorm ((1 / 2 : ℝ) • (KB ^ 2)) ≤ frobNorm KB ^ 2 := by
    rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    linarith [frobNorm_mul_le KB KB, frobNorm_nonneg (KB * KB)]
  have hdA2_b : frobNorm dA2 ≤ 6 * frobNorm KA ^ 2 := by
    have h := frobNorm_add_le (dA2 - (1 / 2 : ℝ) • (KA ^ 2)) ((1 / 2 : ℝ) • (KA ^ 2))
    rw [sub_add_cancel] at h; nlinarith [sq_nonneg (frobNorm KA)]
  have hdB2_b : frobNorm dB2 ≤ 6 * frobNorm KB ^ 2 := by
    have h := frobNorm_add_le (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) ((1 / 2 : ℝ) • (KB ^ 2))
    rw [sub_add_cancel] at h; nlinarith [sq_nonneg (frobNorm KB)]
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff Ap Am A0 Bp Bm B0
  refine ⟨hL0, ?_, ?_⟩
  · rw [hp1]
    have hid : (A0 + dA2) * dB1 + dA1 * (B0 + dB2) - (KA + KB) =
        (dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 +
          dA1 * (B0 - 1) + dA1 * dB2 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hid]
    have t3 : frobNorm ((A0 - 1) * dB1) ≤ 6 * r * frobNorm KB := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB1_b (frobNorm_nonneg _) (by positivity))
      linarith
    have t4 : frobNorm (dA2 * dB1) ≤ r * frobNorm KB := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hdB1_b (frobNorm_nonneg _) (by positivity))
      have h18 : 18 * frobNorm KA ^ 2 ≤ r := by
        nlinarith [pow_le_pow_left₀ hKA_nn hKA 2, sq_nonneg (frobNorm KA)]
      have hm := mul_le_mul_of_nonneg_right h18 hKB_nn
      linarith only [h, hm]
    have t5 : frobNorm (dA1 * (B0 - 1)) ≤ 6 * r * frobNorm KA := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hB0 (frobNorm_nonneg _) (by positivity))
      linarith
    have t6 : frobNorm (dA1 * dB2) ≤ r * frobNorm KA := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hdB2_b (frobNorm_nonneg _) (by positivity))
      have h18 : 18 * frobNorm KB ^ 2 ≤ r := by
        nlinarith [pow_le_pow_left₀ hKB_nn hKB 2, sq_nonneg (frobNorm KB)]
      have hm := mul_le_mul_of_nonneg_right h18 hKA_nn
      linarith only [h, hm]
    have u1 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 + dA1 * (B0 - 1))
      (dA1 * dB2)
    have u2 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1) (dA1 * (B0 - 1))
    have u3 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1) (dA2 * dB1)
    have u4 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB)) ((A0 - 1) * dB1)
    have u5 := frobNorm_add_le (dA1 - KA) (dB1 - KB)
    have hrK_a : 0 ≤ r * frobNorm KA := mul_nonneg hr_nn hKA_nn
    have hrK_b : 0 ≤ r * frobNorm KB := mul_nonneg hr_nn hKB_nn
    linarith only [u1, u2, u3, u4, u5, hdA1, hdB1, t3, t4, t5, t6, hrK_a, hrK_b]
  · rw [hp2]
    have hq_id : (1 / 2 : ℝ) • ((KA + KB) ^ 2) + (1 / 2 : ℝ) • (KA * KB - KB * KA) =
        (1 / 2 : ℝ) • (KA ^ 2) + (1 / 2 : ℝ) • (KB ^ 2) + KA * KB := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hq_id]
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 -
          ((1 / 2 : ℝ) • (KA ^ 2) + (1 / 2 : ℝ) • (KB ^ 2) + KA * KB) =
        (dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
          (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2 +
          dA2 * dB2 + (dA1 - KA) * dB1 + KA * (dB1 - KB) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hid]
    set S2 : ℝ := frobNorm KA ^ 2 + frobNorm KB ^ 2
    have hprod_le : frobNorm KA * frobNorm KB ≤ S2 := by
      dsimp only [S2]; nlinarith [sq_nonneg (frobNorm KA - frobNorm KB)]
    have s2 : frobNorm (dA2 * (B0 - 1)) ≤ 12 * r * frobNorm KA ^ 2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hB0 (frobNorm_nonneg _) (by positivity))
      linarith
    have s4 : frobNorm ((A0 - 1) * dB2) ≤ 12 * r * frobNorm KB ^ 2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB2_b (frobNorm_nonneg _) (by positivity))
      linarith
    have s5 : frobNorm (dA2 * dB2) ≤ 2 * r * frobNorm KB ^ 2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hdB2_b (frobNorm_nonneg _) (by positivity))
      have h36 : 36 * frobNorm KA ^ 2 ≤ 2 * r := by
        nlinarith [pow_le_pow_left₀ hKA_nn hKA 2, sq_nonneg (frobNorm KA)]
      have hm := mul_le_mul_of_nonneg_right h36 (sq_nonneg (frobNorm KB))
      linarith only [h, hm]
    have s6 : frobNorm ((dA1 - KA) * dB1) ≤ 66 * r * S2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1 hdB1_b (frobNorm_nonneg _) (by positivity))
      have hm := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 66 * r)
      linarith only [h, hm]
    have s7 : frobNorm (KA * (dB1 - KB)) ≤ 22 * r * S2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul (le_refl (frobNorm KA)) hdB1 (frobNorm_nonneg _) hKA_nn)
      have hm := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 22 * r)
      linarith only [h, hm]
    have v1 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KA) * dB1) (KA * (dB1 - KB))
    have v2 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2 + dA2 * dB2)
      ((dA1 - KA) * dB1)
    have v3 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2) (dA2 * dB2)
    have v4 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2))) ((A0 - 1) * dB2)
    have v5 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1))
      (dB2 - (1 / 2 : ℝ) • (KB ^ 2))
    have v6 := frobNorm_add_le (dA2 - (1 / 2 : ℝ) • (KA ^ 2)) (dA2 * (B0 - 1))
    dsimp only [S2] at s6 s7
    have hrA2 : 0 ≤ r * frobNorm KA ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
    have hrB2 : 0 ≤ r * frobNorm KB ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
    linarith only [v1, v2, v3, v4, v5, v6, hdA2, s2, hdB2, s4, s5, s6, s7, hrA2, hrB2]

private lemma four_factor_plaq_midpoint_re_trace_le {d : ℕ}
    {Ep1 Em1 E01 K1 Ep2 Em2 E02 K2 Ep3 Em3 E03 K3 Ep4 Em4 E04 K4 :
      Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr20 : r ≤ 1 / 20)
    (hK1_sk : K1ᴴ = -K1) (hK2_sk : K2ᴴ = -K2)
    (hK3_sk : K3ᴴ = -K3) (hK4_sk : K4ᴴ = -K4)
    (h01 : frobNorm (E01 - 1) ≤ 2 * r) (h02 : frobNorm (E02 - 1) ≤ 2 * r)
    (h03 : frobNorm (E03 - 1) ≤ 2 * r) (h04 : frobNorm (E04 - 1) ≤ 2 * r)
    (hK1 : frobNorm K1 ≤ r) (hK2 : frobNorm K2 ≤ r)
    (hK3 : frobNorm K3 ≤ r) (hK4 : frobNorm K4 ≤ r)
    (hd1_1 : frobNorm ((1 / 2 : ℝ) • (Ep1 - Em1) - K1) ≤ 22 * r * frobNorm K1)
    (hd1_2 : frobNorm ((1 / 2 : ℝ) • (Ep2 - Em2) - K2) ≤ 22 * r * frobNorm K2)
    (hd1_3 : frobNorm ((1 / 2 : ℝ) • (Ep3 - Em3) - K3) ≤ 22 * r * frobNorm K3)
    (hd1_4 : frobNorm ((1 / 2 : ℝ) • (Ep4 - Em4) - K4) ≤ 22 * r * frobNorm K4)
    (hd2_1 : frobNorm ((1 / 2 : ℝ) • (Ep1 + Em1) - E01 - (1 / 2 : ℝ) • (K1 ^ 2)) ≤
      94 * r * frobNorm K1 ^ 2)
    (hd2_2 : frobNorm ((1 / 2 : ℝ) • (Ep2 + Em2) - E02 - (1 / 2 : ℝ) • (K2 ^ 2)) ≤
      94 * r * frobNorm K2 ^ 2)
    (hd2_3 : frobNorm ((1 / 2 : ℝ) • (Ep3 + Em3) - E03 - (1 / 2 : ℝ) • (K3 ^ 2)) ≤
      94 * r * frobNorm K3 ^ 2)
    (hd2_4 : frobNorm ((1 / 2 : ℝ) • (Ep4 + Em4) - E04 - (1 / 2 : ℝ) • (K4 ^ 2)) ≤
      94 * r * frobNorm K4 ^ 2) :
    ((Matrix.trace (Ep1 * Ep2 * Ep3 * Ep4)).re +
        (Matrix.trace (Em1 * Em2 * Em3 * Em4)).re) / 2 -
      (Matrix.trace (E01 * E02 * E03 * E04)).re ≤
      -(1 / 2 : ℝ) * frobNorm (K1 + K2 + K3 + K4) ^ 2 +
        3000 * (d : ℝ) * r *
          (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 + frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
  obtain ⟨hL0, hdL1, hdL2⟩ := two_factor_midpoint_diff_le hr_nn hr20 h01 h02 hK1 hK2
    hd1_1 hd1_2 hd2_1 hd2_2
  obtain ⟨hR0, hdR1, hdR2⟩ := two_factor_midpoint_diff_le hr_nn hr20 h03 h04 hK3 hK4
    hd1_3 hd1_4 hd2_3 hd2_4
  set Lp := Ep1 * Ep2
  set Lm := Em1 * Em2
  set L0 := E01 * E02
  set Rp := Ep3 * Ep4
  set Rm := Em3 * Em4
  set R0 := E03 * E04
  set KL := K1 + K2
  set KR := K3 + K4
  set C := K1 + K2 + K3 + K4
  set S := frobNorm K1 ^ 2 + frobNorm K2 ^ 2 + frobNorm K3 ^ 2 + frobNorm K4 ^ 2
  set dL1 := (1 / 2 : ℝ) • (Lp - Lm)
  set dL2 := (1 / 2 : ℝ) • (Lp + Lm) - L0
  set dR1 := (1 / 2 : ℝ) • (Rp - Rm)
  set dR2 := (1 / 2 : ℝ) • (Rp + Rm) - R0
  set QL := (1 / 2 : ℝ) • (KL ^ 2) + (1 / 2 : ℝ) • (K1 * K2 - K2 * K1)
  set QR := (1 / 2 : ℝ) • (KR ^ 2) + (1 / 2 : ℝ) • (K3 * K4 - K4 * K3)
  set Q_lead := (1 / 2 : ℝ) • (C ^ 2) + (1 / 2 : ℝ) • (K1 * K2 - K2 * K1) +
    (1 / 2 : ℝ) • (K3 * K4 - K4 * K3) + (1 / 2 : ℝ) • (KL * KR - KR * KL)
  have hQ_eq : Q_lead = QL + QR + KL * KR := by
    dsimp only [Q_lead, QL, QR, C]
    have hC : K1 + K2 + K3 + K4 = KL + KR := by dsimp only [KL, KR]; abel
    rw [hC]
    simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hp_assoc : Ep1 * Ep2 * Ep3 * Ep4 = Lp * Rp ∧
      Em1 * Em2 * Em3 * Em4 = Lm * Rm ∧
      E01 * E02 * E03 * E04 = L0 * R0 :=
    ⟨Matrix.mul_assoc _ _ _, Matrix.mul_assoc _ _ _, Matrix.mul_assoc _ _ _⟩
  set dP2 := (1 / 2 : ℝ) • (Lp * Rp + Lm * Rm) - L0 * R0
  have hdP2_eq := (prod_pair_midpoint_and_odd_diff Lp Lm L0 Rp Rm R0).2
  change dP2 = dL2 * R0 + L0 * dR2 + dL2 * dR2 + dL1 * dR1 at hdP2_eq
  -- Bound `frobNorm (dP2 - Q_lead) ≤ 3000 * r * S` without ever using `frobNorm 1`!
  have hKL_b : frobNorm KL ≤ frobNorm K1 + frobNorm K2 := frobNorm_add_le K1 K2
  have hKR_b : frobNorm KR ≤ frobNorm K3 + frobNorm K4 := frobNorm_add_le K3 K4
  have hdL1_b : frobNorm dL1 ≤ 4 * (frobNorm K1 + frobNorm K2) := by
    have h := frobNorm_add_le (dL1 - KL) KL
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dL1 - KL) ≤ 3 * (frobNorm K1 + frobNorm K2) :=
      hdL1.trans (by
        have hnn : 0 ≤ frobNorm K1 + frobNorm K2 :=
          add_nonneg (frobNorm_nonneg K1) (frobNorm_nonneg K2)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hKL_b]
  have hdR1_b : frobNorm dR1 ≤ 4 * (frobNorm K3 + frobNorm K4) := by
    have h := frobNorm_add_le (dR1 - KR) KR
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dR1 - KR) ≤ 3 * (frobNorm K3 + frobNorm K4) :=
      hdR1.trans (by
        have hnn : 0 ≤ frobNorm K3 + frobNorm K4 :=
          add_nonneg (frobNorm_nonneg K3) (frobNorm_nonneg K4)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hKR_b]
  have hQL_b : frobNorm QL ≤ 3 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
    dsimp only [QL]
    have t1 : frobNorm ((1 / 2 : ℝ) • (KL ^ 2)) ≤
        2 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
      rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le KL KL).trans
        (mul_le_mul hKL_b hKL_b (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      nlinarith only [hm, sq_nonneg (frobNorm K1 - frobNorm K2)]
    have t2 : frobNorm ((1 / 2 : ℝ) • (K1 * K2 - K2 * K1)) ≤
        frobNorm K1 ^ 2 + frobNorm K2 ^ 2 := by
      rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (K1 * K2) (K2 * K1)
      have m1 := frobNorm_mul_le K1 K2
      have m2 := frobNorm_mul_le K2 K1
      nlinarith only [hs, m1, m2, sq_nonneg (frobNorm K1 - frobNorm K2)]
    have htri := frobNorm_add_le ((1 / 2 : ℝ) • (KL ^ 2))
      ((1 / 2 : ℝ) • (K1 * K2 - K2 * K1))
    linarith only [htri, t1, t2]
  have hQR_b : frobNorm QR ≤ 3 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
    dsimp only [QR]
    have t1 : frobNorm ((1 / 2 : ℝ) • (KR ^ 2)) ≤
        2 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
      rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le KR KR).trans
        (mul_le_mul hKR_b hKR_b (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      nlinarith only [hm, sq_nonneg (frobNorm K3 - frobNorm K4)]
    have t2 : frobNorm ((1 / 2 : ℝ) • (K3 * K4 - K4 * K3)) ≤
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2 := by
      rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (K3 * K4) (K4 * K3)
      have m1 := frobNorm_mul_le K3 K4
      have m2 := frobNorm_mul_le K4 K3
      nlinarith only [hs, m1, m2, sq_nonneg (frobNorm K3 - frobNorm K4)]
    have htri := frobNorm_add_le ((1 / 2 : ℝ) • (KR ^ 2))
      ((1 / 2 : ℝ) • (K3 * K4 - K4 * K3))
    linarith only [htri, t1, t2]
  have hdL2_b : frobNorm dL2 ≤ 18 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
    have h := frobNorm_add_le (dL2 - QL) QL
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dL2 - QL) ≤ 15 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) :=
      hdL2.trans (by
        have hnn : 0 ≤ frobNorm K1 ^ 2 + frobNorm K2 ^ 2 :=
          add_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hQL_b]
  have hdR2_b : frobNorm dR2 ≤ 18 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
    have h := frobNorm_add_le (dR2 - QR) QR
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dR2 - QR) ≤ 15 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) :=
      hdR2.trans (by
        have hnn : 0 ≤ frobNorm K3 ^ 2 + frobNorm K4 ^ 2 :=
          add_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hQR_b]
  have hrem_norm : frobNorm (dP2 - Q_lead) ≤ 3000 * r * S := by
    rw [hdP2_eq, hQ_eq]
    have hid : dL2 * R0 + L0 * dR2 + dL2 * dR2 + dL1 * dR1 - (QL + QR + KL * KR) =
        (dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2 +
          dL2 * dR2 + (dL1 - KL) * dR1 + KL * (dR1 - KR) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hid]
    have hsum12_34 : (frobNorm K1 + frobNorm K2) * (frobNorm K3 + frobNorm K4) ≤ 2 * S := by
      dsimp only [S]
      nlinarith only [sq_nonneg (frobNorm K1 - frobNorm K3),
        sq_nonneg (frobNorm K1 - frobNorm K4),
        sq_nonneg (frobNorm K2 - frobNorm K3),
        sq_nonneg (frobNorm K2 - frobNorm K4)]
    have p2 : frobNorm (dL2 * (R0 - 1)) ≤ 90 * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdL2_b hR0 (frobNorm_nonneg _) (by positivity))
      linarith only [h]
    have p4 : frobNorm ((L0 - 1) * dR2) ≤ 90 * r * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hL0 hdR2_b (frobNorm_nonneg _) (by positivity))
      linarith only [h]
    have p5 : frobNorm (dL2 * dR2) ≤ 40 * r * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdL2_b hdR2_b (frobNorm_nonneg _) (by positivity))
      have h324 : 18 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) * 18 ≤ 40 * r := by
        have hk1 := pow_le_pow_left₀ (frobNorm_nonneg K1) hK1 2
        have hk2 := pow_le_pow_left₀ (frobNorm_nonneg K2) hK2 2
        have hr2_le : r ^ 2 ≤ (1 / 20 : ℝ) * r := by nlinarith only [hr_nn, hr20]
        linarith only [hk1, hk2, hr2_le, hr_nn]
      have hm := mul_le_mul_of_nonneg_right h324
        (add_nonneg (sq_nonneg (frobNorm K3)) (sq_nonneg (frobNorm K4)))
      linarith only [h, hm]
    have p6 : frobNorm ((dL1 - KL) * dR1) ≤ 480 * r * S := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdL1 hdR1_b (frobNorm_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hr_nn)
            (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))))
      have hm := mul_le_mul_of_nonneg_left hsum12_34 (by positivity : (0 : ℝ) ≤ 240 * r)
      linarith only [h, hm]
    have p7 : frobNorm (KL * (dR1 - KR)) ≤ 120 * r * S := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hKL_b hdR1 (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      have hm := mul_le_mul_of_nonneg_left hsum12_34 (by positivity : (0 : ℝ) ≤ 60 * r)
      linarith only [h, hm]
    have w1 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2 +
        dL2 * dR2 + (dL1 - KL) * dR1) (KL * (dR1 - KR))
    have w2 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2 + dL2 * dR2)
      ((dL1 - KL) * dR1)
    have w3 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2) (dL2 * dR2)
    have w4 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR)) ((L0 - 1) * dR2)
    have w5 := frobNorm_add_le ((dL2 - QL) + dL2 * (R0 - 1)) (dR2 - QR)
    have w6 := frobNorm_add_le (dL2 - QL) (dL2 * (R0 - 1))
    dsimp only [S] at p6 p7 ⊢
    have hr12 : 0 ≤ r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) :=
      mul_nonneg hr_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hr34 : 0 ≤ r * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) :=
      mul_nonneg hr_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [w1, w2, w3, w4, w5, w6, hdL2, p2, hdR2, p4, p5, p6, p7, hr12, hr34]
  -- Evaluate `(Matrix.trace dP2).re`
  have hlhs_eq : ((Matrix.trace (Ep1 * Ep2 * Ep3 * Ep4)).re +
        (Matrix.trace (Em1 * Em2 * Em3 * Em4)).re) / 2 -
      (Matrix.trace (E01 * E02 * E03 * E04)).re = (Matrix.trace dP2).re := by
    rw [hp_assoc.1, hp_assoc.2.1, hp_assoc.2.2]
    dsimp only [dP2]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    ring
  rw [hlhs_eq]
  have hC_skew : Cᴴ = -C := by
    dsimp only [C]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      hK1_sk, hK2_sk, hK3_sk, hK4_sk]
    abel
  have htr_Qlead : (Matrix.trace Q_lead).re = -(1 / 2 : ℝ) * frobNorm C ^ 2 := by
    dsimp only [Q_lead]
    have hcomm_tr : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
        Matrix.trace (A * B - B * A) = 0 := fun A B ↦ by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      hcomm_tr K1 K2, hcomm_tr K3 K4, hcomm_tr KL KR,
      smul_zero, add_zero, add_zero, add_zero]
    have hC2 : C ^ 2 = -(Cᴴ * C) := by
      rw [sq, hC_skew, Matrix.neg_mul, neg_neg]
    rw [hC2, Matrix.trace_neg, trace_conjTranspose_mul_self_eq, frobInner_self_eq_frobNorm_sq]
    rw [smul_neg, Complex.neg_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have htr_rem : |(Matrix.trace (dP2 - Q_lead)).re| ≤
      (d : ℝ) * frobNorm (dP2 - Q_lead) := by
    have hfrob1 : (Matrix.trace (dP2 - Q_lead)).re =
        frobInner (1 : Matrix (Fin d) (Fin d) ℂ) (dP2 - Q_lead) := by
      unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul]
    rw [hfrob1]
    refine (abs_frobInner_le_mul _ _).trans ?_
    have h1_le_d : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ≤ (d : ℝ) := by
      have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
        rw [← frobInner_self_eq_frobNorm_sq]
        have htr1 := congrArg Complex.re
          (trace_conjTranspose_mul_self_eq (1 : Matrix (Fin d) (Fin d) ℂ))
        rw [Complex.ofReal_re, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.trace_one, Fintype.card_fin] at htr1
        simpa using htr1.symm
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [Nat.cast_zero] at hsq ⊢
        rw [sq_eq_zero_iff.mp hsq]
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hsq_le : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [hsq, sq]
          exact le_mul_of_one_le_left (Nat.cast_nonneg d) hd1
        exact (abs_le_of_sq_le_sq' hsq_le (Nat.cast_nonneg d)).2
    exact mul_le_mul_of_nonneg_right h1_le_d (frobNorm_nonneg _)
  have hsplit_tr : (Matrix.trace dP2).re =
      (Matrix.trace Q_lead).re + (Matrix.trace (dP2 - Q_lead)).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, add_sub_cancel]
  rw [hsplit_tr, htr_Qlead]
  have hrem_hi := ((abs_le.mp htr_rem).2).trans
    (mul_le_mul_of_nonneg_left hrem_norm (Nat.cast_nonneg d))
  dsimp only [C, S] at hrem_hi ⊢
  have hrw_d : (d : ℝ) * (3000 * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 +
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2)) =
      3000 * (d : ℝ) * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 +
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by ring
  linarith only [hrem_hi, hrw_d]

private lemma sum_plaq_four_links_le_twentyFour {M : ℕ} [NeZero M]
    (g : Link4D (cube4 M) → ℝ) (hg : ∀ e, 0 ≤ g e) :
    (∑ p : Plaquette4D (cube4 M),
      (g (p.1, p.2.1.1) + g (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        g (shiftSite4D p.1 p.2.1.2, p.2.1.1) + g (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D (cube4 M), g e := by
  have hdir_le : ∀ μ : Fin 4, (∑ x : Site4D (cube4 M), g (x, μ)) ≤
      ∑ e : Link4D (cube4 M), g e := fun μ ↦ by
    rw [Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun x _ ↦ hg (x, ν))
      (Finset.mem_univ μ)
  have hshift_eq : ∀ (μ ν : Fin 4),
      (∑ x : Site4D (cube4 M), g (shiftSite4D x μ, ν)) =
        ∑ y : Site4D (cube4 M), g (y, ν) := fun μ ν ↦ by
    let eqv : Site4D (cube4 M) ≃ Site4D (cube4 M) :=
      { toFun := fun x ↦ shiftSite4D x μ
        invFun := fun y ↦ unshiftSite4D y μ
        left_inv := fun x ↦ by
          funext ρ; unfold unshiftSite4D shiftSite4D
          by_cases h : ρ = μ
          · subst h; simp
          · simp [h]
        right_inv := fun y ↦ by
          funext ρ; unfold shiftSite4D unshiftSite4D
          by_cases h : ρ = μ
          · subst h; simp
          · simp [h] }
    exact Equiv.sum_comp eqv (fun y ↦ g (y, ν))
  rw [Fintype.sum_prod_type]
  have hswap : (∑ x : Site4D (cube4 M), ∑ o : PlaqPlane4D,
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2))) =
      ∑ o : PlaqPlane4D, ∑ x : Site4D (cube4 M),
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2)) := Finset.sum_comm
  rw [hswap]
  have ho_le : ∀ o : PlaqPlane4D,
      (∑ x : Site4D (cube4 M),
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2))) ≤
        4 * ∑ e : Link4D (cube4 M), g e := fun o ↦ by
    simp only [Finset.sum_add_distrib]
    rw [hshift_eq o.1.1 o.1.2, hshift_eq o.1.2 o.1.1]
    linarith [hdir_le o.1.1, hdir_le o.1.2]
  have hc6 : Fintype.card PlaqPlane4D = 6 := by decide
  calc ∑ o : PlaqPlane4D, ∑ x : Site4D (cube4 M),
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2))
      ≤ ∑ _o : PlaqPlane4D, 4 * ∑ e : Link4D (cube4 M), g e :=
        Finset.sum_le_sum fun o _ ↦ ho_le o
    _ = 24 * ∑ e : Link4D (cube4 M), g e := by
        rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring

private lemma cubeVecToLieField_props {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) :
    (∀ (x y : Fin (dynBallLinkCount M R z *
          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ)
        (e : Link4D (cube4 M)),
      cubeVecToLieField L M R z (x + y) e =
        cubeVecToLieField L M R z x e + cubeVecToLieField L M R z y e) ∧
    (∀ (c : ℝ) (x : Fin (dynBallLinkCount M R z *
          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ)
        (e : Link4D (cube4 M)),
      cubeVecToLieField L M R z (c • x) e = c • cubeVecToLieField L M R z x e) ∧
    (∀ (x : Fin (dynBallLinkCount M R z *
          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ)
        (e : Link4D (cube4 M)),
      (cubeVecToLieField L M R z x e)ᴴ = -cubeVecToLieField L M R z x e) ∧
    (∀ (v : Fin (dynBallLinkCount M R z *
          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ),
      (∑ e : Link4D (cube4 M), frobNorm (cubeVecToLieField L M R z v e) ^ 2) =
        ∑ k : Fin (dynBallLinkCount M R z),
          ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let K := dynBallLinkCount M R z
  refine ⟨fun x y e ↦ ?_, fun c x e ↦ ?_, fun x e ↦ ?_, fun v ↦ ?_⟩
  · unfold cubeVecToLieField
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp [hb, hf]
      · simp only [hb, hf, ↓reduceDIte]
        have hsl : WithLp.toLp 2 (coordBlockSlice (x + y)
              ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩)) =
            WithLp.toLp 2 (coordBlockSlice x
              ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩)) +
            WithLp.toLp 2 (coordBlockSlice y
              ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩)) := by
          ext i; rfl
        rw [hsl, map_add]; rfl
    · simp [hb]
  · unfold cubeVecToLieField
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp [hb, hf]
      · simp only [hb, hf, ↓reduceDIte]
        have hsl : WithLp.toLp 2 (coordBlockSlice (c • x)
              ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩)) =
            c • WithLp.toLp 2 (coordBlockSlice x
              ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩)) := by
          ext i; rfl
        rw [hsl, map_smul]; rfl
    · simp [hb]
  · unfold cubeVecToLieField
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp [hb, hf]
      · simp only [hb, hf, ↓reduceDIte]
        exact lieTangent_skew (chartToLie H hCl _).2
    · simp [hb]
  · classical
    let P_dyn : Link4D (cube4 M) → Prop :=
      fun e ↦ ballLinkPred M R z e ∧ ¬ ballAxis0ForestPred M R z e
    have hfilt : (∑ e : Link4D (cube4 M),
          frobNorm (cubeVecToLieField L M R z v e) ^ 2) =
        ∑ e ∈ Finset.univ.filter P_dyn,
          frobNorm (cubeVecToLieField L M R z v e) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
      unfold cubeVecToLieField
      by_cases hb : ballLinkPred M R z e
      · have hf : ballAxis0ForestPred M R z e :=
          Decidable.not_not.mp fun hnf ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hb, hnf⟩)
        simp [hb, hf]
      · simp [hb]
    rw [hfilt]
    let eqv_sub : {e : Link4D (cube4 M) // e ∈ Finset.univ.filter P_dyn} ≃
        Fin K :=
      { toFun := fun u ↦ (dynBallLinkEquiv M R z).symm
          ⟨⟨u.1, (Finset.mem_filter.mp u.2).2.1⟩, (Finset.mem_filter.mp u.2).2.2⟩
        invFun := fun k ↦ ⟨(dynBallLinkEquiv M R z k).1.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (dynBallLinkEquiv M R z k).1.2, (dynBallLinkEquiv M R z k).2⟩⟩
        left_inv := fun u ↦ by
          apply Subtype.ext
          have h := (dynBallLinkEquiv M R z).apply_symm_apply
            ⟨⟨u.1, (Finset.mem_filter.mp u.2).2.1⟩, (Finset.mem_filter.mp u.2).2.2⟩
          exact congrArg (fun w ↦ w.1.1) h
        right_inv := fun k ↦ by
          have h := (dynBallLinkEquiv M R z).symm_apply_apply k
          exact h }
    rw [← Finset.sum_attach, ← Finset.univ_eq_attach, ← Equiv.sum_comp eqv_sub.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set w := dynBallLinkEquiv M R z k
    have heq_w : eqv_sub.symm k =
        ⟨w.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1.2, w.2⟩⟩ := rfl
    rw [heq_w]
    dsimp only
    unfold cubeVecToLieField
    simp only [w.1.2, w.2, ↓reduceDIte]
    have hsymm : (dynBallLinkEquiv M R z).symm ⟨⟨w.1.1, w.1.2⟩, w.2⟩ = k :=
      (dynBallLinkEquiv M R z).symm_apply_apply k
    rw [hsymm, frobNorm_chartToLie]

private lemma continuous_curvedBallCubeNegLogDensity {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (M R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (W_ext : Link4D (cube4 M) → carrierRange L) :
    Continuous (curvedBallCubeNegLogDensity L β M R z W_ext) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let K := dynBallLinkCount M R z
  have hslice_c : ∀ k : Fin K,
      Continuous (fun x : Fin (K * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_c : Continuous (cubeVecToGroupField L M R z W_ext) := by
    refine continuous_pi fun e ↦ ?_
    unfold cubeVecToGroupField patchNonForestBallLinks
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
      · simp only [hb, hf, ↓reduceDIte]
        exact (continuous_expEucl H hCl).comp
          (hslice_c ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩))
    · simp only [hb, ↓reduceDIte]; exact continuous_const
  have hw_c : Continuous (fun x : Fin (K * m) → ℝ ↦
      wilsonAction4D (matrixPlaq L) β (cubeVecToGroupField L M R z W_ext x)) := by
    unfold wilsonAction4D
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))
  have hsum_c : Continuous (fun x : Fin (K * m) → ℝ ↦
      ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) := by
    refine continuous_finsetSum _ fun k _ ↦ ?_
    have hm_c : Continuous (fun x : Fin (K * m) → ℝ ↦ max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))) :=
      continuous_const.max ((continuous_jacEucl H hCl).comp (hslice_c k))
    exact hm_c.log fun _ ↦
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m) (le_max_left _ _)).ne'
  exact hw_c.neg.sub hsum_c

private lemma curvedBallCubeNegLogDensity_eq_on_tenth {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (M R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (W_ext : Link4D (cube4 M) → carrierRange L)
    {r_sf : ℝ} (hr0 : 0 ≤ r_sf)
    (hr10 : Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
      r_sf ≤ 1 / 10)
    {x : Fin (dynBallLinkCount M R z *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) :
    curvedBallCubeNegLogDensity L β M R z W_ext x =
      -wilsonAction4D (matrixPlaq L) β (cubeVecToGroupField L M R z W_ext x) -
        ∑ k : Fin (dynBallLinkCount M R z),
          Real.log (haarExpJacobian
            (chartToLie (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice x k)))) ∧
    Real.exp (-curvedBallCubeNegLogDensity L β M R z W_ext x) =
      wilsonBoltzmann4D (matrixPlaq L) β (cubeVecToGroupField L M R z W_ext x) *
        ∏ k : Fin (dynBallLinkCount M R z),
          haarExpJacobian
            (chartToLie (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice x k))) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  have hnorm_k : ∀ k : Fin (dynBallLinkCount M R z),
      frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1 ≤ 1 / 10 :=
    fun k ↦ by
      rw [frobNorm_chartToLie]
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice x k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice x k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice x k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hxi : coordBlockSlice x k i ∈ Set.Icc (-r_sf) r_sf := hx _
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hxi) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr0)).2.trans hr10
  have hmax_eq : ∀ k : Fin (dynBallLinkCount M R z),
      max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) =
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))) :=
    fun k ↦ max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_k k))
  have heq1 : curvedBallCubeNegLogDensity L β M R z W_ext x =
      -wilsonAction4D (matrixPlaq L) β (cubeVecToGroupField L M R z W_ext x) -
        ∑ k : Fin (dynBallLinkCount M R z),
          Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))) := by
    unfold curvedBallCubeNegLogDensity
    dsimp only
    have hsum_eq : (∑ k : Fin (dynBallLinkCount M R z),
          Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) =
        ∑ k : Fin (dynBallLinkCount M R z),
          Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hmax_eq k]
    rw [hsum_eq]
  refine ⟨heq1, ?_⟩
  rw [heq1, neg_sub, sub_neg_eq_add, add_comm, Real.exp_add]
  unfold wilsonBoltzmann4D
  congr 1
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ ↦
    Real.exp_log (haarExpJacobian_pos (hnorm_k k))

/-- **CWMP1b (`forestBall_poincare_and_curved_wilson_cube_midpoint_convex`):**
    Finite-ball interior-forest Poincaré inequality (`0` zero modes on non-forest ball links,
    with `ballForestPoincareConst R` independent of torus side `M`) and curved Wilson +
    Haar-Jacobian cube midpoint convexity in both:
    1. **`R`-Uniform Haar-Stabilized Regime:** whenever `0 ≤ β`, `√m * r_sf ≤ r_0(G, L)`,
       seam exterior links stay within `r_ext` of `1`, and
       `β * (2 * √m * r_sf + r_ext) ≤ c_Haar(G, L)`, `curvedBallCubeNegLogDensity` satisfies
       `W((x + y) / 2) ≤ (W x + W y) / 2 - (1 / 4) * Q_flat(x - y)` (hence `- (1 / 8)` and
       `- (1 / 16)`) uniformly across **all** `R` and `M`;
    2. **Weak-Coupling `r_sf = c_0 / √β` Regime (`2 * R + 2 < M`):** for all `0 < c_0` and
       `β ≥ β_0(G, L, R, c_0)` (at `W_ext = 1` or any `O(1 / √β)` seam exterior),
       `W((x + y) / 2) ≤ (W x + W y) / 2 - (1 / 16) * Q_flat(x - y)`. -/
theorem forestBall_poincare_and_curved_wilson_cube_midpoint_convex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ {M R : ℕ} [NeZero M], 2 * R + 2 < M → ∀ (z : Site4D (cube4 M))
      (V : Link4D (cube4 M) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      (∀ e, ¬ ballLinkPred M R z e → V e = 0) →
      (∀ e, ballAxis0ForestPred M R z e → V e = 0) →
      (∑ e : Link4D (cube4 M), frobNorm (V e) ^ 2) ≤
        ballForestPoincareConst R *
          ∑ p : Plaquette4D (cube4 M), frobNorm (linPlaqCurl V p) ^ 2) ∧
    (∃ (r_0 c_Haar : ℝ), 0 < r_0 ∧
      r_0 ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      0 < c_Haar ∧
      (∀ {M R : ℕ} [NeZero M] (z : Site4D (cube4 M))
        {β r_sf r_ext : ℝ} (W_ext : Link4D (cube4 M) → carrierRange L),
        0 ≤ β → 0 ≤ r_sf → 0 ≤ r_ext →
        Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
          r_sf ≤ r_0 →
        r_ext ≤ 1 / 40 →
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e →
          frobNorm ((W_ext e).1.1 - 1) ≤ 2 * r_ext) →
        β * (2 * Real.sqrt
            (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
              r_sf + r_ext) ≤ c_Haar →
        ∀ x y : Fin (dynBallLinkCount M R z *
            lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          curvedBallCubeNegLogDensity L β M R z W_ext (fun i ↦ (x i + y i) / 2) ≤
            (curvedBallCubeNegLogDensity L β M R z W_ext x +
              curvedBallCubeNegLogDensity L β M R z W_ext y) / 2 -
              (1 / 4 : ℝ) * flatMaxwellQuadForm L β M R z (x - y)) ∧
      (∀ (R : ℕ) {c_0 : ℝ}, 0 < c_0 →
        ∃ β_0 : ℝ, 0 < β_0 ∧
          ∀ {M : ℕ} [NeZero M], 2 * R + 2 < M → ∀ (z : Site4D (cube4 M))
            {β : ℝ} (W_ext : Link4D (cube4 M) → carrierRange L),
            β_0 ≤ β →
            (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e →
              frobNorm ((W_ext e).1.1 - 1) ≤ 2 * (c_0 / Real.sqrt β)) →
            ∀ x y : Fin (dynBallLinkCount M R z *
                lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
              (∀ i, x i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
              (∀ i, y i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
              curvedBallCubeNegLogDensity L β M R z W_ext (fun i ↦ (x i + y i) / 2) ≤
                (curvedBallCubeNegLogDensity L β M R z W_ext x +
                  curvedBallCubeNegLogDensity L β M R z W_ext y) / 2 -
                  (1 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y))) := by
  refine ⟨fun hM z V h_ext h_for ↦ nonForest_ball_poincare_le hM z V h_ext h_for, ?_⟩
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let d := L.repDim
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min r_jac (1 / 80)
  have hr_0_pos : 0 < r_0 := lt_min hr_jac_pos (by norm_num)
  have hr_0_chart : r_0 ≤ haarChartRadius H hCl := (min_le_left _ _).trans hr_jac_le
  have hr_0_80 : r_0 ≤ 1 / 80 := min_le_right _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two L.hrepDim)
  set c_Haar : ℝ := killingRatio L / (384 * (18000 * (d : ℝ)))
  have hc_Haar_pos : 0 < c_Haar := div_pos (killingRatio_pos L) (by positivity)
  -- Core shared midpoint inequality when `2 * √m * r_sf + r_ext ≤ 1 / 20`
  have hcore_mid : ∀ {M R : ℕ} [NeZero M] (z : Site4D (cube4 M))
      {β r_sf r_ext : ℝ} (W_ext : Link4D (cube4 M) → H),
      0 ≤ β → 0 ≤ r_sf → 0 ≤ r_ext →
      Real.sqrt (m : ℝ) * r_sf ≤ r_0 →
      r_ext ≤ 1 / 40 →
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e →
        frobNorm ((W_ext e).1.1 - 1) ≤ 2 * r_ext) →
      ∀ x y : Fin (dynBallLinkCount M R z * m) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
        curvedBallCubeNegLogDensity L β M R z W_ext (fun i ↦ (x i + y i) / 2) -
          (curvedBallCubeNegLogDensity L β M R z W_ext x +
            curvedBallCubeNegLogDensity L β M R z W_ext y) / 2 ≤
        -(1 / 4 : ℝ) * flatMaxwellQuadForm L β M R z (x - y) +
          (18000 * (d : ℝ) * β * (2 * Real.sqrt (m : ℝ) * r_sf + r_ext) -
            killingRatio L / 384) *
            ∑ e : Link4D (cube4 M),
              frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2 := by
    intro M R _ z β r_sf r_ext W_ext hβ hrsf hrext hrm_le hrext_40 hW_ext x y hx hy
    let K := dynBallLinkCount M R z
    let mid : Fin (K * m) → ℝ := fun i ↦ (x i + y i) / 2
    have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
      ⟨by
          dsimp only [mid]
          linarith only [(Set.mem_Icc.mp (hx i)).1, (Set.mem_Icc.mp (hy i)).1],
        by
          dsimp only [mid]
          linarith only [(Set.mem_Icc.mp (hx i)).2, (Set.mem_Icc.mp (hy i)).2]⟩
    have hr10 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 10 := hrm_le.trans (by linarith only [hr_0_80])
    change curvedBallCubeNegLogDensity L β M R z W_ext mid -
        (curvedBallCubeNegLogDensity L β M R z W_ext x +
          curvedBallCubeNegLogDensity L β M R z W_ext y) / 2 ≤ _
    rw [(curvedBallCubeNegLogDensity_eq_on_tenth L β M R z W_ext hrsf hr10 hmid_in).1,
      (curvedBallCubeNegLogDensity_eq_on_tenth L β M R z W_ext hrsf hr10 hx).1,
      (curvedBallCubeNegLogDensity_eq_on_tenth L β M R z W_ext hrsf hr10 hy).1]
    obtain ⟨hf_add, hf_smul, hf_skew, hf_parseval⟩ := cubeVecToLieField_props L M R z
    -- Bound the Jacobian sum using `hjac_conv`
    have hslice_norm : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
        ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
      fun {v} hv k ↦ by
        have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
            (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
              = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
            _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hvi : coordBlockSlice v k i ∈ Set.Icc (-r_sf) r_sf := hv _
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hvi) 2
            _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
    have hjac_sum : (∑ k : Fin K,
          (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          ∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice y k)))))) / 2 ≤
        -(killingRatio L / 384) *
          ∑ e : Link4D (cube4 M), frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2 := by
      rw [hf_parseval (x - y), ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext i; dsimp [mid, xk, yk, coordBlockSlice]; ring
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) = xk - yk := by
        ext i; rfl
      rw [hmid_k, hsub_k]
      have hjk := hjac_conv xk yk
        ((hslice_norm hx k).trans (hrm_le.trans (min_le_left _ _)))
        ((hslice_norm hy k).trans (hrm_le.trans (min_le_left _ _)))
      linarith only [hjk]
    -- Bound the Wilson action midpoint difference plaquette-by-plaquette
    set r_eff : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf + r_ext
    have hr_eff_nn : 0 ≤ r_eff := by dsimp only [r_eff]; positivity
    have hr_eff_20 : r_eff ≤ 1 / 20 := by
      dsimp only [r_eff]; linarith only [hrm_le, hr_0_80, hrext_40]
    set Xf := cubeVecToLieField L M R z x
    set Yf := cubeVecToLieField L M R z y
    set Mf := cubeVecToLieField L M R z mid
    set Hf : Link4D (cube4 M) → Matrix (Fin d) (Fin d) ℂ :=
      fun e ↦ (1 / 2 : ℝ) • cubeVecToLieField L M R z (x - y) e
    have hMf_H_p : ∀ e, Xf e = Mf e + Hf e := fun e ↦ by
      dsimp only [Xf, Yf, Mf, Hf]
      have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by
        funext i; dsimp [mid]; ring
      rw [← hf_smul, ← hf_add, h1]
    have hMf_H_m : ∀ e, Yf e = Mf e - Hf e := fun e ↦ by
      dsimp only [Xf, Yf, Mf, Hf]
      have h1 : mid - (1 / 2 : ℝ) • (x - y) = y := by
        funext i; dsimp [mid]; ring
      have hsub_e : Mf e - (1 / 2 : ℝ) • cubeVecToLieField L M R z (x - y) e =
          cubeVecToLieField L M R z (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
        rw [hf_add, hf_smul, neg_smul]; abel
      rw [hsub_e]
      congr 2; funext i; dsimp [mid]; ring
    have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_eff := fun e ↦ by
      unfold Mf Hf cubeVecToLieField
      by_cases hb : ballLinkPred M R z e
      · by_cases hf : ballAxis0ForestPred M R z e
        · simp [hb, hf, hr_eff_nn]
        · simp only [hb, hf, ↓reduceDIte]
          set k := (dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩
          rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            frobNorm_chartToLie, frobNorm_chartToLie]
          have hm_n := hslice_norm hmid_in k
          have hsub_eq : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
              WithLp.toLp 2 (coordBlockSlice x k) -
                WithLp.toLp 2 (coordBlockSlice y k) := by ext i; rfl
          rw [hsub_eq]
          have hd_n := (norm_sub_le _ _).trans
            (add_le_add (hslice_norm hx k) (hslice_norm hy k))
          dsimp only [r_eff]; linarith only [hm_n, hd_n, hrext]
      · simp [hb, hr_eff_nn]
    set Up := cubeVecToGroupField L M R z W_ext x
    set Um := cubeVecToGroupField L M R z W_ext y
    set U0 := cubeVecToGroupField L M R z W_ext mid
    -- Link matrix value on `ballLinkPred` equals `NormedSpace.exp (Z e)`
    have hlink_exp : ∀ (v : Fin (K * m) → ℝ) {e : Link4D (cube4 M)},
        ballLinkPred M R z e →
        (cubeVecToGroupField L M R z W_ext v e).1.1 =
          NormedSpace.exp (cubeVecToLieField L M R z v e) ∧
        (((cubeVecToGroupField L M R z W_ext v e)⁻¹).1.1) =
          NormedSpace.exp (-cubeVecToLieField L M R z v e) := fun v {e} hb ↦ by
      unfold cubeVecToGroupField patchNonForestBallLinks cubeVecToLieField
      by_cases hf : ballAxis0ForestPred M R z e
      · simp only [hb, hf, ↓reduceDIte, inv_one, neg_zero, NormedSpace.exp_zero]
        exact ⟨rfl, rfl⟩
      · simp only [hb, hf, ↓reduceDIte]
        set q := WithLp.toLp 2 (coordBlockSlice v
          ((dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩))
        refine ⟨rfl, ?_⟩
        rw [← expEucl_neg H hCl q]
        change NormedSpace.exp (chartToLie H hCl (-q)).1 =
          NormedSpace.exp (-(chartToLie H hCl q).1)
        rw [map_neg]; rfl
    -- Factor bounds for forward and inverse link slots on a seam/interior plaquette
    have hslot_fwd : ∀ e : Link4D (cube4 M),
        frobNorm ((U0 e).1.1 - 1) ≤ 2 * r_eff ∧
        frobNorm (Hf e) ≤ r_eff ∧
        frobNorm ((1 / 2 : ℝ) • ((Up e).1.1 - (Um e).1.1) - Hf e) ≤
          22 * r_eff * frobNorm (Hf e) ∧
        frobNorm ((1 / 2 : ℝ) • ((Up e).1.1 + (Um e).1.1) - (U0 e).1.1 -
            (1 / 2 : ℝ) • (Hf e ^ 2)) ≤ 94 * r_eff * frobNorm (Hf e) ^ 2 := fun e ↦ by
      by_cases hb : ballLinkPred M R z e
      · rw [(hlink_exp x hb).1, (hlink_exp y hb).1, (hlink_exp mid hb).1]
        change frobNorm (NormedSpace.exp (Mf e) - 1) ≤ 2 * r_eff ∧ _ ∧
          frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (Xf e) - NormedSpace.exp (Yf e)) -
            Hf e) ≤ _ ∧
          frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (Xf e) + NormedSpace.exp (Yf e)) -
            NormedSpace.exp (Mf e) - (1 / 2 : ℝ) • (Hf e ^ 2)) ≤ _
        rw [hMf_H_p e, hMf_H_m e]
        have hMH := hMH_norm e
        have hM_le : frobNorm (Mf e) ≤ r_eff := by
          linarith only [hMH, frobNorm_nonneg (Hf e)]
        have hH_le : frobNorm (Hf e) ≤ r_eff := by
          linarith only [hMH, frobNorm_nonneg (Mf e)]
        have he0 : frobNorm (NormedSpace.exp (Mf e) - 1) ≤ 2 * r_eff :=
          (frobNorm_exp_sub_one_le (by linarith only [hM_le, hr_eff_20])).trans
            (by linarith only [hM_le])
        obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le
          (hr_eff_20.trans (by norm_num)) hMH
        exact ⟨he0, hH_le, hd1, hd2⟩
      · have hUp : Up e = W_ext e := by
          unfold Up cubeVecToGroupField patchNonForestBallLinks; simp [hb]
        have hUm : Um e = W_ext e := by
          unfold Um cubeVecToGroupField patchNonForestBallLinks; simp [hb]
        have hU0 : U0 e = W_ext e := by
          unfold U0 cubeVecToGroupField patchNonForestBallLinks; simp [hb]
        have hHf0 : Hf e = 0 := by
          dsimp only [Hf]; unfold cubeVecToLieField; simp [hb]
        rw [hUp, hUm, hU0, hHf0]
        have hnn_m : 0 ≤ Real.sqrt (m : ℝ) * r_sf := mul_nonneg (Real.sqrt_nonneg _) hrsf
        have hr_ge : 2 * r_ext ≤ 2 * r_eff := by dsimp only [r_eff]; linarith only [hnn_m]
        have hw := (hW_ext e hb).trans hr_ge
        have hhalf_add : (1 / 2 : ℝ) • ((W_ext e).1.1 + (W_ext e).1.1) = (W_ext e).1.1 := by
          rw [← two_smul ℝ (W_ext e).1.1, smul_smul]; norm_num
        rw [hhalf_add, sub_self, zero_pow two_ne_zero, smul_zero, sub_zero,
          frobNorm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        exact ⟨hw, hr_eff_nn, le_rfl, le_rfl⟩
    have hslot_inv : ∀ e : Link4D (cube4 M),
        frobNorm (((U0 e)⁻¹).1.1 - 1) ≤ 2 * r_eff ∧
        frobNorm (-Hf e) ≤ r_eff ∧
        frobNorm ((1 / 2 : ℝ) • (((Up e)⁻¹).1.1 - ((Um e)⁻¹).1.1) - (-Hf e)) ≤
          22 * r_eff * frobNorm (-Hf e) ∧
        frobNorm ((1 / 2 : ℝ) • (((Up e)⁻¹).1.1 + ((Um e)⁻¹).1.1) - ((U0 e)⁻¹).1.1 -
            (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤ 94 * r_eff * frobNorm (-Hf e) ^ 2 := fun e ↦ by
      by_cases hb : ballLinkPred M R z e
      · rw [(hlink_exp x hb).2, (hlink_exp y hb).2, (hlink_exp mid hb).2]
        change frobNorm (NormedSpace.exp (-Mf e) - 1) ≤ 2 * r_eff ∧ _ ∧
          frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (-Xf e) - NormedSpace.exp (-Yf e)) -
            (-Hf e)) ≤ _ ∧
          frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (-Xf e) + NormedSpace.exp (-Yf e)) -
            NormedSpace.exp (-Mf e) - (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤ _
        have hnx : -Xf e = (-Mf e) + (-Hf e) := by rw [hMf_H_p e]; abel
        have hny : -Yf e = (-Mf e) - (-Hf e) := by rw [hMf_H_m e]; abel
        rw [hnx, hny]
        have hMH : frobNorm (-Mf e) + frobNorm (-Hf e) ≤ r_eff := by
          rw [frobNorm_neg, frobNorm_neg]; exact hMH_norm e
        have hM_le : frobNorm (-Mf e) ≤ r_eff := by
          linarith only [hMH, frobNorm_nonneg (-Hf e)]
        have hH_le : frobNorm (-Hf e) ≤ r_eff := by
          linarith only [hMH, frobNorm_nonneg (-Mf e)]
        have he0 : frobNorm (NormedSpace.exp (-Mf e) - 1) ≤ 2 * r_eff :=
          (frobNorm_exp_sub_one_le (by linarith only [hM_le, hr_eff_20])).trans
            (by linarith only [hM_le])
        obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le
          (hr_eff_20.trans (by norm_num)) hMH
        exact ⟨he0, hH_le, hd1, hd2⟩
      · have hUp : Up e = W_ext e := by
          unfold Up cubeVecToGroupField patchNonForestBallLinks; simp [hb]
        have hUm : Um e = W_ext e := by
          unfold Um cubeVecToGroupField patchNonForestBallLinks; simp [hb]
        have hU0 : U0 e = W_ext e := by
          unfold U0 cubeVecToGroupField patchNonForestBallLinks; simp [hb]
        have hHf0 : Hf e = 0 := by
          dsimp only [Hf]; unfold cubeVecToLieField; simp [hb]
        rw [hUp, hUm, hU0, hHf0, neg_zero]
        have hinv_diff : frobNorm (((W_ext e)⁻¹).1.1 - 1) =
            frobNorm ((W_ext e).1.1 - 1) := by
          have hmul : (((W_ext e)⁻¹).1.1 - 1) * (W_ext e).1.1 = 1 - (W_ext e).1.1 := by
            rw [Matrix.sub_mul, Matrix.one_mul]
            have hg : (W_ext e)⁻¹ * W_ext e = 1 := inv_mul_cancel (W_ext e)
            have hm : ((W_ext e)⁻¹).1.1 * (W_ext e).1.1 = 1 :=
              congrArg (fun u : H ↦ u.1.1) hg
            rw [hm]
          rw [← frobNorm_unitary_mul_right _ (W_ext e).1, hmul, frobNorm_sub_rev]
        have hnn_m : 0 ≤ Real.sqrt (m : ℝ) * r_sf := mul_nonneg (Real.sqrt_nonneg _) hrsf
        have hr_ge : 2 * r_ext ≤ 2 * r_eff := by dsimp only [r_eff]; linarith only [hnn_m]
        have hw := (hinv_diff ▸ hW_ext e hb).trans hr_ge
        have hhalf_add : (1 / 2 : ℝ) • (((W_ext e)⁻¹).1.1 + ((W_ext e)⁻¹).1.1) =
            ((W_ext e)⁻¹).1.1 := by
          rw [← two_smul ℝ ((W_ext e)⁻¹).1.1, smul_smul]; norm_num
        rw [hhalf_add, sub_self, zero_pow two_ne_zero, smul_zero, sub_zero,
          frobNorm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        exact ⟨hw, hr_eff_nn, le_rfl, le_rfl⟩
    have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
      dsimp only [Hf]
      rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, hf_skew, smul_neg]
    have hnHf_skew : ∀ e, (-Hf e)ᴴ = -(-Hf e) := fun e ↦ by
      rw [Matrix.conjTranspose_neg, hHf_skew, neg_neg]
    have hplaq_pt : ∀ p : Plaquette4D (cube4 M),
        (matrixPlaq L (plaquetteHolonomy4D Up p) +
            matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
          matrixPlaq L (plaquetteHolonomy4D U0 p) ≤
        -(1 / 8 : ℝ) * frobNorm (linPlaqCurl (cubeVecToLieField L M R z (x - y)) p) ^ 2 +
          3000 * (d : ℝ) * r_eff *
            (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
              frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
              frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
              frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := fun p ↦ by
      set e1 : Link4D (cube4 M) := (p.1, p.2.1.1)
      set e2 : Link4D (cube4 M) := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      set e3 : Link4D (cube4 M) := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      set e4 : Link4D (cube4 M) := (p.1, p.2.1.2)
      obtain ⟨b01, bk1, bd11, bd21⟩ := hslot_fwd e1
      obtain ⟨b02, bk2, bd12, bd22⟩ := hslot_fwd e2
      obtain ⟨b03, bk3, bd13, bd23⟩ := hslot_inv e3
      obtain ⟨b04, bk4, bd14, bd24⟩ := hslot_inv e4
      have h4 := four_factor_plaq_midpoint_re_trace_le hr_eff_nn hr_eff_20
        (hHf_skew e1) (hHf_skew e2) (hnHf_skew e3) (hnHf_skew e4)
        b01 b02 b03 b04 bk1 bk2 bk3 bk4 bd11 bd12 bd13 bd14 bd21 bd22 bd23 bd24
      rw [frobNorm_neg, frobNorm_neg] at h4
      have hcurl_H : Hf e1 + Hf e2 + (-Hf e3) + (-Hf e4) =
          (1 / 2 : ℝ) • linPlaqCurl (cubeVecToLieField L M R z (x - y)) p := by
        unfold linPlaqCurl
        dsimp only [e1, e2, e3, e4, Hf]
        simp only [smul_sub, smul_add]
        abel
      have hcurl_sq : -(1 / 2 : ℝ) * frobNorm (Hf e1 + Hf e2 + (-Hf e3) + (-Hf e4)) ^ 2 =
          -(1 / 8 : ℝ) *
            frobNorm (linPlaqCurl (cubeVecToLieField L M R z (x - y)) p) ^ 2 := by
        rw [hcurl_H, frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      rw [hcurl_sq] at h4
      exact h4
    have hact_sum : (-wilsonAction4D (matrixPlaq L) β U0) -
          ((-wilsonAction4D (matrixPlaq L) β Up) +
            (-wilsonAction4D (matrixPlaq L) β Um)) / 2 ≤
        -(1 / 4 : ℝ) * flatMaxwellQuadForm L β M R z (x - y) +
          18000 * (d : ℝ) * β * r_eff *
            ∑ e : Link4D (cube4 M),
              frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2 := by
      have hid_act : (-wilsonAction4D (matrixPlaq L) β U0) -
            ((-wilsonAction4D (matrixPlaq L) β Up) +
              (-wilsonAction4D (matrixPlaq L) β Um)) / 2 =
          β * ∑ p : Plaquette4D (cube4 M),
            ((matrixPlaq L (plaquetteHolonomy4D Up p) +
                matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
              matrixPlaq L (plaquetteHolonomy4D U0 p)) := by
        unfold wilsonAction4D
        have hsum_alg : (∑ p : Plaquette4D (cube4 M),
              ((matrixPlaq L (plaquetteHolonomy4D Up p) +
                  matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
                matrixPlaq L (plaquetteHolonomy4D U0 p))) =
            ((∑ p, matrixPlaq L (plaquetteHolonomy4D Up p)) +
              ∑ p, matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
              ∑ p, matrixPlaq L (plaquetteHolonomy4D U0 p) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
        rw [hsum_alg]; ring
      rw [hid_act]
      have hsum_p := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hplaq_pt p
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_p
      have h24 := sum_plaq_four_links_le_twentyFour (fun e ↦ frobNorm (Hf e) ^ 2)
        (fun _ ↦ sq_nonneg _)
      have hHf_sum : (∑ e : Link4D (cube4 M), frobNorm (Hf e) ^ 2) =
          (1 / 4 : ℝ) * ∑ e : Link4D (cube4 M),
            frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [Hf]
        rw [frobNorm_smul_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      rw [hHf_sum] at h24
      have hm24 := mul_le_mul_of_nonneg_left h24
        (by positivity : (0 : ℝ) ≤ 3000 * (d : ℝ) * r_eff)
      have hcomb_p := hsum_p.trans (add_le_add le_rfl hm24)
      have hm_β := mul_le_mul_of_nonneg_left hcomb_p hβ
      exact hm_β.trans_eq (by unfold flatMaxwellQuadForm; ring)
    -- Combine Wilson action and Haar-Jacobian midpoint inequalities
    have htot_alg : (-wilsonAction4D (matrixPlaq L) β U0 -
          ∑ k : Fin K, Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k))))) -
        ((-wilsonAction4D (matrixPlaq L) β Up -
            ∑ k : Fin K, Real.log (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice x k))))) +
          (-wilsonAction4D (matrixPlaq L) β Um -
            ∑ k : Fin K, Real.log (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice y k)))))) / 2 =
        ((-wilsonAction4D (matrixPlaq L) β U0) -
          ((-wilsonAction4D (matrixPlaq L) β Up) +
            (-wilsonAction4D (matrixPlaq L) β Um)) / 2) +
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
          ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice x k)))))) +
            ∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice y k)))))) / 2) := by
      simp only [Finset.sum_neg_distrib]; ring
    rw [htot_alg]
    exact (add_le_add hact_sum hjac_sum).trans_eq (by ring)
  refine ⟨r_0, c_Haar, hr_0_pos, hr_0_chart, hc_Haar_pos, ?_, ?_⟩
  · -- Regime 1: `R`-Uniform Haar-Stabilized Regime
    intro M R _ z β r_sf r_ext W_ext hβ hrsf hrext hrm_le hrext_40 hW_ext hHaar x y hx hy
    have hc := hcore_mid z W_ext hβ hrsf hrext hrm_le hrext_40 hW_ext x y hx hy
    have hcoef_np : 18000 * (d : ℝ) * β * (2 * Real.sqrt (m : ℝ) * r_sf + r_ext) -
        killingRatio L / 384 ≤ 0 := by
      have hd_p : (0 : ℝ) < 18000 * (d : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hHaar hd_p.le
      have hsimp : 18000 * (d : ℝ) * c_Haar = killingRatio L / 384 := by
        dsimp only [c_Haar]; field_simp [hd_pos.ne']
      linarith only [hm, hsimp]
    have hsum_nn : 0 ≤ ∑ e : Link4D (cube4 M),
        frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hprod_np : (18000 * (d : ℝ) * β * (2 * Real.sqrt (m : ℝ) * r_sf + r_ext) -
          killingRatio L / 384) *
        (∑ e : Link4D (cube4 M),
          frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef_np hsum_nn
    linarith only [hc, hprod_np]
  · -- Regime 2: Weak-Coupling `r_sf = c_0 / √β` Regime via `nonForest_ball_poincare_le`
    intro R c_0 hc_0
    set C_P : ℝ := ballForestPoincareConst R
    have hCP_pos : 0 < C_P := by dsimp only [C_P]; unfold ballForestPoincareConst; positivity
    set A_1 : ℝ := (Real.sqrt (m : ℝ) + 1) * c_0 / r_0
    set A_2 : ℝ := 40 * c_0
    set A_3 : ℝ := 16 * 36000 * (d : ℝ) * (2 * Real.sqrt (m : ℝ) + 1) * c_0 * C_P / 3
    set β_0 : ℝ := max 1 (max (A_1 ^ 2) (max (A_2 ^ 2) (A_3 ^ 2)))
    have hβ0_pos : 0 < β_0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨β_0, hβ0_pos, fun {M} _ hM z {β} W_ext hβ_ge hW_ext ↦ ?_⟩
    intro x y hx hy
    set r_sf := c_0 / Real.sqrt β
    have hβ_pos : 0 < β := lt_of_lt_of_le hβ0_pos hβ_ge
    have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hrsf_nn : 0 ≤ r_sf := div_nonneg hc_0.le hsqβ_pos.le
    have hsq_ge : ∀ {A : ℝ}, 0 ≤ A → A ^ 2 ≤ β → A ≤ Real.sqrt β :=
      fun {A} hA hA2 ↦ by
      rw [← Real.sqrt_sq hA]; exact Real.sqrt_le_sqrt hA2
    have hA1_le : A_1 ≤ Real.sqrt β := hsq_ge (by dsimp only [A_1]; positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hβ_ge)
    have hA2_le : A_2 ≤ Real.sqrt β := hsq_ge (by dsimp only [A_2]; positivity)
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_ge)
    have hA3_le : A_3 ≤ Real.sqrt β := hsq_ge (by dsimp only [A_3]; positivity)
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_ge)
    have hrm_le : Real.sqrt (m : ℝ) * r_sf ≤ r_0 := by
      dsimp only [r_sf]
      rw [← mul_div_assoc, div_le_iff₀ hsqβ_pos]
      have hm := mul_le_mul_of_nonneg_right hA1_le hr_0_pos.le
      have hsimp : A_1 * r_0 = (Real.sqrt (m : ℝ) + 1) * c_0 := by
        dsimp only [A_1]; field_simp [hr_0_pos.ne']
      rw [hsimp] at hm
      linarith only [hm, hc_0]
    have hrext_40 : r_sf ≤ 1 / 40 := by
      dsimp only [r_sf]
      rw [div_le_iff₀ hsqβ_pos]
      dsimp only [A_2] at hA2_le
      linarith only [hA2_le]
    have hc := hcore_mid z W_ext hβ_pos.le hrsf_nn hrsf_nn hrm_le hrext_40 hW_ext x y hx hy
    have hpoinc : (∑ e : Link4D (cube4 M),
          frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2) ≤
        C_P * ∑ p : Plaquette4D (cube4 M),
          frobNorm (linPlaqCurl (cubeVecToLieField L M R z (x - y)) p) ^ 2 :=
      nonForest_ball_poincare_le hM z (cubeVecToLieField L M R z (x - y))
        (fun e hb ↦ by unfold cubeVecToLieField; simp [hb])
        (fun e hf ↦ by
          unfold cubeVecToLieField
          by_cases hb : ballLinkPred M R z e <;> simp [hb, hf])
    have hK_drop : (18000 * (d : ℝ) * β * (2 * Real.sqrt (m : ℝ) * r_sf + r_sf) -
          killingRatio L / 384) *
        (∑ e : Link4D (cube4 M),
          frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2) ≤
        18000 * (d : ℝ) * β * ((2 * Real.sqrt (m : ℝ) + 1) * r_sf) *
          (C_P * ∑ p : Plaquette4D (cube4 M),
            frobNorm (linPlaqCurl (cubeVecToLieField L M R z (x - y)) p) ^ 2) := by
      have h1 : 18000 * (d : ℝ) * β * (2 * Real.sqrt (m : ℝ) * r_sf + r_sf) -
          killingRatio L / 384 ≤
          18000 * (d : ℝ) * β * ((2 * Real.sqrt (m : ℝ) + 1) * r_sf) := by
        linarith only [killingRatio_pos L]
      exact (mul_le_mul_of_nonneg_right h1
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hpoinc (by positivity))
    have hβ_rsf : β * r_sf = Real.sqrt β * c_0 := by
      dsimp only [r_sf]
      have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
      calc β * (c_0 / Real.sqrt β)
          = (Real.sqrt β * Real.sqrt β) * (c_0 / Real.sqrt β) := by rw [hsq]
        _ = Real.sqrt β * c_0 := by field_simp [hsqβ_pos.ne']
    have hpert_le : 18000 * (d : ℝ) * β * ((2 * Real.sqrt (m : ℝ) + 1) * r_sf) *
          (C_P * ∑ p : Plaquette4D (cube4 M),
            frobNorm (linPlaqCurl (cubeVecToLieField L M R z (x - y)) p) ^ 2) ≤
        (3 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y) := by
      unfold flatMaxwellQuadForm
      set S_curl := ∑ p : Plaquette4D (cube4 M),
        frobNorm (linPlaqCurl (cubeVecToLieField L M R z (x - y)) p) ^ 2
      have hS_nn : 0 ≤ S_curl := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hlhs_rew : 18000 * (d : ℝ) * β * ((2 * Real.sqrt (m : ℝ) + 1) * r_sf) *
            (C_P * S_curl) =
          (18000 * (d : ℝ) * (2 * Real.sqrt (m : ℝ) + 1) * c_0 * C_P * Real.sqrt β) *
            S_curl := by
        calc 18000 * (d : ℝ) * β * ((2 * Real.sqrt (m : ℝ) + 1) * r_sf) * (C_P * S_curl)
            = 18000 * (d : ℝ) * (2 * Real.sqrt (m : ℝ) + 1) * (β * r_sf) * C_P * S_curl := by
              ring
          _ = (18000 * (d : ℝ) * (2 * Real.sqrt (m : ℝ) + 1) * c_0 * C_P * Real.sqrt β) *
                S_curl := by rw [hβ_rsf]; ring
      rw [hlhs_rew]
      have hcoef : 18000 * (d : ℝ) * (2 * Real.sqrt (m : ℝ) + 1) * c_0 * C_P *
          Real.sqrt β ≤ (3 / 16 : ℝ) * (β / 2) := by
        have hm := mul_le_mul_of_nonneg_right hA3_le hsqβ_pos.le
        rw [Real.mul_self_sqrt hβ_pos.le] at hm
        dsimp only [A_3] at hm
        linarith only [hm]
      exact (mul_le_mul_of_nonneg_right hcoef hS_nn).trans_eq (mul_assoc _ _ _)
    linarith only [hc, hK_drop, hpert_le]

end ForestBallPoincareAndCurvedWilsonMidpoint


/-!
## Section 2 (`CWMP2`): Interior-Gauge Orbit Invariance of `ballForestGaugeSlice`,
Exact `probHaar_map_carrierOnto` Pullback, and Hypothesis-Free Small-Field
Dirichlet-Ball Sub-Gamma MGF Across All 20 Simple Lie Families
-/

section UnconditionalDirichletBallSubGammaMGF

open scoped Matrix.Norms.Frobenius

/-- Canonical interior-forest gauge-fixed representative of a torus link configuration `U`. -/
def ballForestGaugeSlice {G : Type*} [Group G] (M R : ℕ)
    (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) : Link4D (cube4 M) → G :=
  gaugeTransform4D (ballInteriorForestGauge M R z U) U

/-- Canonical interior-gauge-invariant small-field ball cube event inside
    `Subtype (ballLinkPred M R z) → G`. -/
def ballForestExpCubeEvent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M R : ℕ) (z : Site4D (cube4 M))
    (r_sf : ℝ) : Set (Subtype (ballLinkPred M R z) → G) :=
  {u_in | ∀ w : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1},
    carrierOnto L (ballForestGaugeSlice M R z (patchBallLinks M R z u_in 1) w.1.1) ∈
      expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf}

private lemma polyakovChain4D_gaugeTransform_cwmp {G : Type*} [Group G]
    {N : Fin 4 → ℕ} (γ : Site4D N → G) (U : Link4D N → G)
    (x₀ : Site4D N) (μ : Fin 4) (t : ℕ) :
    polyakovChain4D (gaugeTransform4D γ U) x₀ μ t =
      γ x₀ * polyakovChain4D U x₀ μ t * (γ (shiftSiteIter4D x₀ μ t))⁻¹ := by
  induction t with
  | zero =>
    change (1 : G) = γ x₀ * 1 * (γ x₀)⁻¹
    group
  | succ s ih =>
    change polyakovChain4D (gaugeTransform4D γ U) x₀ μ s *
        gaugeTransform4D γ U (shiftSiteIter4D x₀ μ s, μ) =
      γ x₀ * (polyakovChain4D U x₀ μ s * U (shiftSiteIter4D x₀ μ s, μ)) *
        (γ (shiftSite4D (shiftSiteIter4D x₀ μ s) μ))⁻¹
    rw [ih]
    unfold gaugeTransform4D
    group

private lemma continuous_polyakovChain4D_cwmp {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {N : Fin 4 → ℕ}
    (x₀ : Site4D N) (μ : Fin 4) (t : ℕ) :
    Continuous (fun U : Link4D N → G ↦ polyakovChain4D U x₀ μ t) := by
  induction t with
  | zero => exact continuous_const
  | succ s ih =>
    change Continuous (fun U : Link4D N → G ↦
      polyakovChain4D U x₀ μ s * U (shiftSiteIter4D x₀ μ s, μ))
    exact ih.mul (continuous_apply _)

private lemma ballInteriorForestGauge_gaugeTransform_cwmp {G : Type*} [Group G]
    {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M) (z : Site4D (cube4 M))
    {γ : Site4D (cube4 M) → G}
    (hγ : ∀ x : Site4D (cube4 M), ¬ ballInteriorVertexPred M R z x → γ x = 1)
    (U : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) :
    ballInteriorForestGauge M R z (gaugeTransform4D γ U) x =
      ballInteriorForestGauge M R z U x * (γ x)⁻¹ := by
  unfold ballInteriorForestGauge
  by_cases hx : ballInteriorVertexPred M R z x
  · simp only [hx, ↓reduceIte]
    set x_st := Function.update x 0 (siteCoordCwmp z 0 - (R : ZMod M))
    set k := (siteCoordCwmp x 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val
    have hx_st_not : ¬ ballInteriorVertexPred M R z x_st := fun hst ↦ by
      have hoff := (ballInteriorVertexPred_iff_offsets_cwmp hM z x_st).mp hst 0
      dsimp only [x_st] at hoff
      rw [siteCoordCwmp_update] at hoff
      simp only [↓reduceIte, sub_self, ZMod.val_zero] at hoff
      omega
    have hiter : shiftSiteIter4D x_st 0 k = x := by
      funext α
      change siteCoordCwmp (shiftSiteIter4D x_st 0 k) α = siteCoordCwmp x α
      rw [shiftSiteIter4D_apply_cwmp]
      by_cases hα : α = 0
      · subst hα
        simp only [↓reduceIte]
        dsimp only [x_st]
        rw [siteCoordCwmp_update]
        simp only [↓reduceIte]
        have hk_c : ((k : ℕ) : ZMod M) =
            siteCoordCwmp x 0 - (siteCoordCwmp z 0 - (R : ZMod M)) :=
          ZMod.natCast_zmod_val _
        rw [hk_c]; ring
      · simp only [hα, ↓reduceIte]
        dsimp only [x_st]
        rw [siteCoordCwmp_update]
        simp only [hα, ↓reduceIte]
    change polyakovChain4D (gaugeTransform4D γ U) x_st 0 k =
      polyakovChain4D U x_st 0 k * (γ x)⁻¹
    rw [polyakovChain4D_gaugeTransform_cwmp, hγ x_st hx_st_not, one_mul, hiter]
  · simp only [hx, ↓reduceIte, hγ x hx, inv_one, mul_one]

private lemma ballForestGaugeSlice_gaugeTransform_eq {G : Type*} [Group G]
    {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M) (z : Site4D (cube4 M))
    {γ : Site4D (cube4 M) → G}
    (hγ : ∀ x : Site4D (cube4 M), ¬ ballInteriorVertexPred M R z x → γ x = 1)
    (U : Link4D (cube4 M) → G) :
    ballForestGaugeSlice M R z (gaugeTransform4D γ U) = ballForestGaugeSlice M R z U := by
  funext ⟨y, μ⟩
  change ballInteriorForestGauge M R z (gaugeTransform4D γ U) y *
      (γ y * U (y, μ) * (γ (shiftSite4D y μ))⁻¹) *
      (ballInteriorForestGauge M R z (gaugeTransform4D γ U) (shiftSite4D y μ))⁻¹ =
    ballInteriorForestGauge M R z U y * U (y, μ) *
      (ballInteriorForestGauge M R z U (shiftSite4D y μ))⁻¹
  rw [ballInteriorForestGauge_gaugeTransform_cwmp hM z hγ U y,
    ballInteriorForestGauge_gaugeTransform_cwmp hM z hγ U (shiftSite4D y μ)]
  group

private lemma ballInteriorForestGauge_props_cwmp {G : Type*} [Group G]
    {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M) (z : Site4D (cube4 M)) :
    (∀ (U : Link4D (cube4 M) → G) (x : Site4D (cube4 M)),
      ¬ ballInteriorVertexPred M R z x → ballInteriorForestGauge M R z U x = 1) ∧
    (∀ {U₁ U₂ : Link4D (cube4 M) → G},
      (∀ e : Link4D (cube4 M), ballAxis0ForestPred M R z e → U₁ e = U₂ e) →
      ballInteriorForestGauge M R z U₁ = ballInteriorForestGauge M R z U₂) ∧
    (∀ (U : Link4D (cube4 M) → G) (e : Link4D (cube4 M)),
      ballAxis0ForestPred M R z e →
      ballForestGaugeSlice M R z U e = 1) := by
  refine ⟨fun U x hx ↦ by unfold ballInteriorForestGauge; simp [hx],
    fun {U₁ U₂} hfor ↦ ?_, fun U e he ↦ ?_⟩
  · funext x
    unfold ballInteriorForestGauge
    by_cases hx : ballInteriorVertexPred M R z x
    · simp only [hx, ↓reduceIte]
      have hx_off := (ballInteriorVertexPred_iff_offsets_cwmp hM z x).mp hx
      set k := (siteCoordCwmp x 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val
      set x_st := Function.update x 0 (siteCoordCwmp z 0 - (R : ZMod M))
      have hchain_eq : ∀ t ≤ k,
          polyakovChain4D U₁ x_st 0 t = polyakovChain4D U₂ x_st 0 t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ s ih =>
          intro hsk
          change polyakovChain4D U₁ x_st 0 s * U₁ (shiftSiteIter4D x_st 0 s, 0) =
            polyakovChain4D U₂ x_st 0 s * U₂ (shiftSiteIter4D x_st 0 s, 0)
          rw [ih (by omega)]
          congr 1
          refine hfor (shiftSiteIter4D x_st 0 s, 0) ⟨rfl, ?_, ?_⟩
          · rw [ballLinkPred_iff_offsets_cwmp hM]
            intro α
            dsimp only
            rw [shiftSiteIter4D_apply_cwmp]
            by_cases hα : α = 0
            · subst hα
              simp only [↓reduceIte]
              dsimp only [x_st]
              rw [siteCoordCwmp_update]
              simp only [↓reduceIte, add_sub_cancel_left]
              rw [ZMod.val_natCast_of_lt (by have := (hx_off 0).2; omega)]
              have := (hx_off 0).2; omega
            · simp only [hα, ↓reduceIte]
              dsimp only [x_st]
              rw [siteCoordCwmp_update]
              simp only [hα, ↓reduceIte]
              exact (hx_off α).2
          · rw [ballInteriorVertexPred_iff_offsets_cwmp hM]
            intro α
            rw [siteCoordCwmp_shiftSite4D]
            by_cases hα : α = 0
            · subst hα
              simp only [↓reduceIte]
              rw [shiftSiteIter4D_apply_cwmp]
              simp only [↓reduceIte]
              dsimp only [x_st]
              rw [siteCoordCwmp_update]
              simp only [↓reduceIte]
              have heq_s : (siteCoordCwmp z 0 - (R : ZMod M) + (s : ZMod M) + 1) -
                  (siteCoordCwmp z 0 - (R : ZMod M)) = ((s + 1 : ℕ) : ZMod M) := by
                push_cast; ring
              rw [heq_s, ZMod.val_natCast_of_lt (by have := (hx_off 0).2; omega)]
              have := (hx_off 0).2; omega
            · simp only [hα, ↓reduceIte]
              rw [shiftSiteIter4D_apply_cwmp]
              simp only [hα, ↓reduceIte]
              dsimp only [x_st]
              rw [siteCoordCwmp_update]
              simp only [hα, ↓reduceIte]
              exact hx_off α
      exact hchain_eq k le_rfl
    · simp [hx]
  · rcases e with ⟨y, μ⟩
    obtain ⟨hμ, hy_ball, hx_int⟩ := he
    dsimp only at hμ hx_int
    subst hμ
    set x := shiftSite4D y 0
    have hx_off := (ballInteriorVertexPred_iff_offsets_cwmp hM z x).mp hx_int
    set k := (siteCoordCwmp x 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val
    have hk_bounds : 1 ≤ k ∧ k ≤ 2 * R := hx_off 0
    have hy_off0 : (siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val =
        k - 1 := by
      have hy_le := (ballLinkPred_iff_offsets_cwmp hM z (y, 0)).mp hy_ball 0
      set j := (siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val
      have hx0_eq : siteCoordCwmp x 0 - (siteCoordCwmp z 0 - (R : ZMod M)) =
          ((j + 1 : ℕ) : ZMod M) := by
        dsimp only [x]; rw [siteCoordCwmp_shiftSite4D]
        simp only [↓reduceIte]
        have hj : ((j : ℕ) : ZMod M) =
            siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M)) :=
          ZMod.natCast_zmod_val _
        push_cast; rw [hj]; ring
      have hval_x : k = j + 1 := by
        dsimp only [k]; rw [hx0_eq, ZMod.val_natCast_of_lt (by omega)]
      omega
    have hupd_eq : Function.update x 0 (siteCoordCwmp z 0 - (R : ZMod M)) =
        Function.update y 0 (siteCoordCwmp z 0 - (R : ZMod M)) := by
      funext α
      change siteCoordCwmp (Function.update x 0 (siteCoordCwmp z 0 - (R : ZMod M))) α =
        siteCoordCwmp (Function.update y 0 (siteCoordCwmp z 0 - (R : ZMod M))) α
      rw [siteCoordCwmp_update, siteCoordCwmp_update]
      by_cases hα : α = 0
      · subst hα; simp only [↓reduceIte]
      · simp only [hα, ↓reduceIte]
        dsimp only [x]
        rw [siteCoordCwmp_shiftSite4D]
        simp only [hα, ↓reduceIte]
    set x_st := Function.update y 0 (siteCoordCwmp z 0 - (R : ZMod M))
    have hiter_y : shiftSiteIter4D x_st 0 (k - 1) = y := by
      funext α
      change siteCoordCwmp (shiftSiteIter4D x_st 0 (k - 1)) α = siteCoordCwmp y α
      rw [shiftSiteIter4D_apply_cwmp]
      by_cases hα : α = 0
      · subst hα
        simp only [↓reduceIte]
        dsimp only [x_st]
        rw [siteCoordCwmp_update]
        simp only [↓reduceIte]
        rw [← hy_off0, ZMod.natCast_zmod_val]; ring
      · simp only [hα, ↓reduceIte]
        dsimp only [x_st]
        rw [siteCoordCwmp_update]
        simp only [hα, ↓reduceIte]
    have hgx : ballInteriorForestGauge M R z U x =
        polyakovChain4D U x_st 0 (k - 1) * U (y, 0) := by
      unfold ballInteriorForestGauge
      simp only [hx_int, ↓reduceIte]
      change polyakovChain4D U
        (Function.update x 0 (siteCoordCwmp z 0 - (R : ZMod M))) 0 k = _
      rw [hupd_eq]
      have hk_succ : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_succ]
      change polyakovChain4D U x_st 0 (k - 1) *
        U (shiftSiteIter4D x_st 0 (k - 1), 0) = _
      rw [hiter_y]
    have hgy : ballInteriorForestGauge M R z U y =
        polyakovChain4D U x_st 0 (k - 1) := by
      unfold ballInteriorForestGauge
      by_cases hy_int : ballInteriorVertexPred M R z y
      · simp only [hy_int, ↓reduceIte]
        change polyakovChain4D U x_st 0
          (siteCoordCwmp y 0 - (siteCoordCwmp z 0 - (R : ZMod M))).val = _
        rw [hy_off0]
      · simp only [hy_int, ↓reduceIte]
        have hk1_0 : k - 1 = 0 := by
          by_contra hne0
          apply hy_int
          rw [ballInteriorVertexPred_iff_offsets_cwmp hM]
          intro α
          by_cases hα : α = 0
          · subst hα; omega
          · have hxy_α : siteCoordCwmp y α = siteCoordCwmp x α := by
              dsimp only [x]; rw [siteCoordCwmp_shiftSite4D]; simp [hα]
            rw [hxy_α]; exact hx_off α
        rw [hk1_0]; rfl
    unfold ballForestGaugeSlice gaugeTransform4D
    dsimp only
    change ballInteriorForestGauge M R z U y * U (y, 0) *
      (ballInteriorForestGauge M R z U x)⁻¹ = 1
    rw [hgx, hgy]; group

private lemma ballForestExpCubeEvent_pullback_eq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M R : ℕ} [NeZero M]
    (hM : 2 * R + 2 < M) (z : Site4D (cube4 M)) (W_ext : Link4D (cube4 M) → G)
    {Φ_mat : (Link4D (cube4 M) → carrierRange L) → ℝ} (hΦ_c : Continuous Φ_mat)
    (hΦ_inv : ∀ (γ : Site4D (cube4 M) → carrierRange L)
      (V : Link4D (cube4 M) → carrierRange L),
      Φ_mat (gaugeTransform4D γ V) = Φ_mat V)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
      r_sf < haarChartRadius (carrierRange L) (isClosed_carrierRange L)) :
    MeasurableSet (ballForestExpCubeEvent L M R z r_sf) ∧
    (∫ u_in : Subtype (ballLinkPred M R z) → G,
        (ballForestExpCubeEvent L M R z r_sf).indicator
          (fun u_in ↦ Φ_mat (fun e ↦ carrierOnto L (patchBallLinks M R z u_in W_ext e)))
          u_in ∂(ballLinkHaar G M R z)) =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          (dynBallLinkCount M R z) *
        cubeIterIntegral
          (dynBallLinkCount M R z *
            lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) (-r_sf) r_sf
          (fun x ↦ Φ_mat (cubeVecToGroupField L M R z
              (fun e ↦ carrierOnto L (W_ext e)) x) *
            ∏ k : Fin (dynBallLinkCount M R z),
              haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
                (WithLp.toLp 2 (coordBlockSlice x k)))) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let K := dynBallLinkCount M R z
  obtain ⟨hg_ext, hg_dep, hg_fix⟩ := ballInteriorForestGauge_props_cwmp (G := G) hM z
  -- Step 1: Closedness & measurability of `ballForestExpCubeEvent`
  have hS_closed : IsClosed (expCubeSet H hCl r_sf) := by
    let C_pi : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-r_sf) r_sf
    have hpi_c : IsCompact C_pi := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have himg : {x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf} =
        (EuclideanSpace.equiv (Fin m) ℝ).symm '' C_pi := by
      ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩,
        fun ⟨y, hy, heq⟩ i ↦ heq ▸ hy i (Set.mem_univ i)⟩
    have hC_comp := hpi_c.image (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous
    rw [← himg] at hC_comp
    exact (hC_comp.image (continuous_expEucl H hCl)).isClosed
  have hpatch1_c : Continuous (fun u_in : Subtype (ballLinkPred M R z) → G ↦
      patchBallLinks M R z u_in 1) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases hb : ballLinkPred M R z e
    · simp only [hb, ↓reduceDIte]; exact continuous_apply _
    · simp only [hb, ↓reduceDIte]; exact continuous_const
  have hpatchW_c : Continuous (fun u_in : Subtype (ballLinkPred M R z) → G ↦
      patchBallLinks M R z u_in W_ext) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases hb : ballLinkPred M R z e
    · simp only [hb, ↓reduceDIte]; exact continuous_apply _
    · simp only [hb, ↓reduceDIte]; exact continuous_const
  have hgauge_c : ∀ x : Site4D (cube4 M),
      Continuous (fun U : Link4D (cube4 M) → G ↦ ballInteriorForestGauge M R z U x) :=
    fun x ↦ by
      unfold ballInteriorForestGauge
      by_cases hx : ballInteriorVertexPred M R z x
      · simp only [hx, ↓reduceIte]
        exact continuous_polyakovChain4D_cwmp _ 0 _
      · simp only [hx, ↓reduceIte]; exact continuous_const
  have hslice_c : ∀ e : Link4D (cube4 M),
      Continuous (fun U : Link4D (cube4 M) → G ↦ ballForestGaugeSlice M R z U e) :=
    fun e ↦ by
      unfold ballForestGaugeSlice gaugeTransform4D
      exact ((hgauge_c e.1).mul (continuous_apply e)).mul (hgauge_c _).inv
  have hev_closed : IsClosed (ballForestExpCubeEvent L M R z r_sf) := by
    have heq : ballForestExpCubeEvent L M R z r_sf =
        ⋂ w : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1},
          (fun u_in ↦ carrierOnto L
            (ballForestGaugeSlice M R z (patchBallLinks M R z u_in 1) w.1.1)) ⁻¹'
            expCubeSet H hCl r_sf := by
      ext u_in
      exact ⟨fun h ↦ Set.mem_iInter.mpr fun w ↦ h w,
        fun h w ↦ Set.mem_iInter.mp h w⟩
    rw [heq]
    exact isClosed_iInter fun w ↦
      hS_closed.preimage ((continuous_carrierOnto L).comp ((hslice_c w.1.1).comp hpatch1_c))
  have hev_meas : MeasurableSet (ballForestExpCubeEvent L M R z r_sf) :=
    hev_closed.measurableSet
  refine ⟨hev_meas, ?_⟩
  -- Step 2: Forest/non-forest product Fubini split with Jacobian `1`
  let P_for : Subtype (ballLinkPred M R z) → Prop := fun e ↦ ballAxis0ForestPred M R z e.1
  let DynT := {e : Subtype (ballLinkPred M R z) // ¬ P_for e}
  let μ_tr : Measure (Subtype P_for → G) := Measure.pi fun _ ↦ probHaar G
  let μ_dyn : Measure (DynT → G) := Measure.pi fun _ ↦ probHaar G
  have : IsProbabilityMeasure μ_tr := by unfold μ_tr; infer_instance
  have : IsProbabilityMeasure μ_dyn := by unfold μ_dyn; infer_instance
  let me := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Subtype (ballLinkPred M R z) ↦ G) P_for
  have hmp_split : MeasurePreserving me.symm (μ_tr.prod μ_dyn) (ballLinkHaar G M R z) := by
    unfold ballLinkHaar
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Subtype (ballLinkPred M R z) ↦ probHaar G) P_for).symm
  have hcont_symm : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases hp : P_for e
    · have heq : (fun p : (Subtype P_for → G) × (DynT → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, hp⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
      rw [heq]; exact (continuous_apply (⟨e, hp⟩ : Subtype P_for)).comp continuous_fst
    · have heq : (fun p : (Subtype P_for → G) × (DynT → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, hp⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
      rw [heq]; exact (continuous_apply (⟨e, hp⟩ : DynT)).comp continuous_snd
  let F_in : (Subtype (ballLinkPred M R z) → G) → ℝ := fun u_in ↦
    (ballForestExpCubeEvent L M R z r_sf).indicator
      (fun u_in ↦ Φ_mat (fun e ↦ carrierOnto L (patchBallLinks M R z u_in W_ext e))) u_in
  have honto_patch_c : Continuous (fun u_in : Subtype (ballLinkPred M R z) → G ↦
      Φ_mat (fun e ↦ carrierOnto L (patchBallLinks M R z u_in W_ext e))) :=
    hΦ_c.comp (continuous_pi fun e ↦
      (continuous_carrierOnto L).comp ((continuous_apply e).comp hpatchW_c))
  have hint_prod : Integrable (fun p ↦ F_in (me.symm p)) (μ_tr.prod μ_dyn) := by
    have heq : (fun p ↦ F_in (me.symm p)) =
        (me.symm ⁻¹' ballForestExpCubeEvent L M R z r_sf).indicator
          (fun p ↦ Φ_mat (fun e ↦
            carrierOnto L (patchBallLinks M R z (me.symm p) W_ext e))) := by
      funext p
      dsimp only [F_in]
      by_cases hm : me.symm p ∈ ballForestExpCubeEvent L M R z r_sf
      · have hm' : p ∈ me.symm ⁻¹' ballForestExpCubeEvent L M R z r_sf := hm
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
      · have hm' : p ∉ me.symm ⁻¹' ballForestExpCubeEvent L M R z r_sf := hm
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
    rw [heq]
    exact ((honto_patch_c.comp hcont_symm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator
        (hev_meas.preimage hcont_symm.measurable)
  conv_lhs =>
    rw [← hmp_split.map_eq, me.symm.measurableEmbedding.integral_map]
  change (∫ p, F_in (me.symm p) ∂(μ_tr.prod μ_dyn)) = _
  rw [MeasureTheory.integral_prod _ hint_prod]
  let S_dyn : Set (DynT → G) :=
    {u_dyn | ∀ w : DynT, carrierOnto L (u_dyn w) ∈ expCubeSet H hCl r_sf}
  have hS_dyn_meas : MeasurableSet S_dyn := by
    have heq : S_dyn = Set.univ.pi fun _ : DynT ↦
        (carrierOnto L) ⁻¹' expCubeSet H hCl r_sf := by
      ext u_dyn
      exact ⟨fun h w _ ↦ h w, fun h w ↦ h w (Set.mem_univ w)⟩
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦
      hS_closed.measurableSet.preimage (continuous_carrierOnto L).measurable
  let G_dyn : (DynT → G) → ℝ := fun u_dyn ↦
    S_dyn.indicator (fun u_dyn ↦
      Φ_mat (fun e ↦ carrierOnto L (patchNonForestBallLinks M R z u_dyn W_ext e))) u_dyn
  have hnf_c : Continuous (fun u_dyn : DynT → G ↦
      Φ_mat (fun e ↦ carrierOnto L (patchNonForestBallLinks M R z u_dyn W_ext e))) := by
    refine hΦ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp ?_)
    unfold patchNonForestBallLinks
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
      · simp only [hb, hf, ↓reduceDIte]; exact continuous_apply _
    · simp only [hb, ↓reduceDIte]; exact continuous_const
  have hG_dyn_meas : Measurable G_dyn := hnf_c.measurable.indicator hS_dyn_meas
  have hslice_tr : ∀ u_tr : Subtype P_for → G,
      (∫ u_dyn, F_in (me.symm (u_tr, u_dyn)) ∂μ_dyn) = ∫ u_dyn, G_dyn u_dyn ∂μ_dyn :=
    fun u_tr ↦ by
      let U_tr0 : Link4D (cube4 M) → G :=
        patchBallLinks M R z (me.symm (u_tr, fun _ ↦ 1)) 1
      let γ₀ : Site4D (cube4 M) → G := ballInteriorForestGauge M R z U_tr0
      let φ_dyn : (DynT → G) → (DynT → G) :=
        fun u_dyn w ↦ γ₀ w.1.1.1 * u_dyn w * (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹
      have hφ_mp : MeasurePreserving φ_dyn μ_dyn μ_dyn := by
        have hφ_c : Continuous φ_dyn :=
          continuous_pi fun w ↦ (continuous_const.mul (continuous_apply w)).mul
            continuous_const
        refine ⟨hφ_c.measurable, ?_⟩
        unfold μ_dyn
        symm
        refine Measure.pi_eq fun s_set hs_set ↦ ?_
        rw [Measure.map_apply hφ_c.measurable (MeasurableSet.univ_pi hs_set)]
        have hpre : φ_dyn ⁻¹' (Set.univ.pi s_set) =
            Set.univ.pi (fun w ↦ (fun u : G ↦ γ₀ w.1.1.1 * u *
              (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹) ⁻¹' (s_set w)) := by
          ext u_dyn
          exact ⟨fun h w hw ↦ h w hw, fun h w hw ↦ h w hw⟩
        rw [hpre, Measure.pi_pi]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        exact (measurePreserving_bilateral_mul G (γ₀ w.1.1.1)
          (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹).measure_preimage
            (hs_set w).nullMeasurableSet
      have hγ_eq : ∀ (W : Link4D (cube4 M) → G) (u_dyn : DynT → G),
          ballInteriorForestGauge M R z (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W) =
            γ₀ := fun W u_dyn ↦
        hg_dep fun e he_for ↦ by
          have hb : ballLinkPred M R z e := he_for.2.1
          have hp : P_for ⟨e, hb⟩ := he_for
          unfold U_tr0 patchBallLinks
          simp only [hb, ↓reduceDIte]
          change me.symm (u_tr, u_dyn) ⟨e, hb⟩ = me.symm (u_tr, fun _ ↦ 1) ⟨e, hb⟩
          simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
      have hid_patch : ∀ (W : Link4D (cube4 M) → G) (u_dyn : DynT → G),
          gaugeTransform4D γ₀ (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W) =
            patchNonForestBallLinks M R z (φ_dyn u_dyn) W := fun W u_dyn ↦ by
        funext e
        by_cases hb : ballLinkPred M R z e
        · by_cases hf : ballAxis0ForestPred M R z e
          · have hfix := hg_fix (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W) e hf
            unfold ballForestGaugeSlice at hfix
            rw [hγ_eq W u_dyn] at hfix
            rw [hfix]
            unfold patchNonForestBallLinks; simp [hb, hf]
          · unfold patchNonForestBallLinks gaugeTransform4D patchBallLinks
            simp only [hb, hf, ↓reduceDIte]
            have hnp : ¬ P_for ⟨e, hb⟩ := hf
            have hsymm : me.symm (u_tr, u_dyn) ⟨e, hb⟩ = u_dyn ⟨⟨e, hb⟩, hnp⟩ := by
              simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hnp]
            rw [hsymm]
        · unfold gaugeTransform4D patchBallLinks patchNonForestBallLinks
          simp only [hb, ↓reduceDIte]
          have h1 : γ₀ e.1 = 1 := hg_ext U_tr0 e.1 fun hint ↦ hb (hint.1 e.2)
          have h2 : γ₀ (shiftSite4D e.1 e.2) = 1 := hg_ext U_tr0 _ fun hint ↦ by
            have hbwd := hint.2 e.2
            have hun : unshiftSite4D (shiftSite4D e.1 e.2) e.2 = e.1 := by
              funext ρ; unfold unshiftSite4D shiftSite4D
              by_cases h : ρ = e.2
              · subst h; simp
              · simp [h]
            rw [hun] at hbwd
            exact hb hbwd
          rw [h1, h2]; group
      have hpt_eq : ∀ u_dyn : DynT → G,
          F_in (me.symm (u_tr, u_dyn)) = G_dyn (φ_dyn u_dyn) := fun u_dyn ↦ by
        have hmem_iff : me.symm (u_tr, u_dyn) ∈ ballForestExpCubeEvent L M R z r_sf ↔
            φ_dyn u_dyn ∈ S_dyn := by
          unfold ballForestExpCubeEvent S_dyn
          change (∀ w : DynT, carrierOnto L
              (ballForestGaugeSlice M R z
                (patchBallLinks M R z (me.symm (u_tr, u_dyn)) 1) w.1.1) ∈
              expCubeSet H hCl r_sf) ↔
            ∀ w : DynT, carrierOnto L (φ_dyn u_dyn w) ∈ expCubeSet H hCl r_sf
          refine forall_congr' fun w ↦ ?_
          have hsl : ballForestGaugeSlice M R z
              (patchBallLinks M R z (me.symm (u_tr, u_dyn)) 1) w.1.1 =
              φ_dyn u_dyn w := by
            unfold ballForestGaugeSlice
            rw [hγ_eq 1 u_dyn, congrFun (hid_patch 1 u_dyn) w.1.1]
            unfold patchNonForestBallLinks
            have hw1 : ballLinkPred M R z w.1.1 := w.1.2
            have hw2 : ¬ ballAxis0ForestPred M R z w.1.1 := w.2
            simp only [hw1, hw2, ↓reduceDIte]; rfl
          rw [hsl]
        have hval_eq : Φ_mat (fun e ↦
              carrierOnto L (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext e)) =
            Φ_mat (fun e ↦
              carrierOnto L (patchNonForestBallLinks M R z (φ_dyn u_dyn) W_ext e)) := by
          rw [← hΦ_inv (fun x ↦ carrierOnto L (γ₀ x))]
          congr 1; funext e
          have hgt : gaugeTransform4D (fun x ↦ carrierOnto L (γ₀ x))
              (fun e' ↦ carrierOnto L
                (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext e')) e =
              carrierOnto L (gaugeTransform4D γ₀
                (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext) e) := by
            unfold gaugeTransform4D; simp [map_mul, map_inv]
          rw [hgt, hid_patch W_ext u_dyn]
        by_cases hm : φ_dyn u_dyn ∈ S_dyn
        · dsimp only [F_in, G_dyn]
          rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm, hval_eq]
        · dsimp only [F_in, G_dyn]
          rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), Set.indicator_of_notMem hm]
      simp_rw [hpt_eq]
      have hsm : AEStronglyMeasurable G_dyn (Measure.map φ_dyn μ_dyn) := by
        rw [hφ_mp.map_eq]; exact hG_dyn_meas.aestronglyMeasurable
      have hmap := integral_map hφ_mp.measurable.aemeasurable hsm
      rw [hφ_mp.map_eq] at hmap
      exact hmap.symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hslice_tr)]
  rw [integral_const, probReal_univ, one_smul]
  -- Step 3: Push `μ_dyn` to `Measure.pi (fun _ : Fin K ↦ probHaar H)` via `carrierOnto L`
  let ψ_onto : (DynT → G) → (Fin K → H) :=
    fun u_dyn k ↦ carrierOnto L (u_dyn (dynBallLinkEquiv M R z k))
  have hψ_c : Continuous ψ_onto :=
    continuous_pi fun k ↦
      (continuous_carrierOnto L).comp (continuous_apply (dynBallLinkEquiv M R z k))
  have hψ_mp : MeasurePreserving ψ_onto μ_dyn (Measure.pi fun _ : Fin K ↦ probHaar H) := by
    let ψ_1 : (DynT → G) → (DynT → H) := fun u_dyn w ↦ carrierOnto L (u_dyn w)
    have hmp1 : MeasurePreserving ψ_1 μ_dyn (Measure.pi fun _ : DynT ↦ probHaar H) :=
      MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
    let me_k := MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ H) (dynBallLinkEquiv M R z).symm
    have hmp2 : MeasurePreserving me_k (Measure.pi fun _ : DynT ↦ probHaar H)
        (Measure.pi fun _ : Fin K ↦ probHaar H) :=
      MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin K ↦ probHaar H) (dynBallLinkEquiv M R z).symm
    have hcomp_eq : me_k ∘ ψ_1 = ψ_onto := by
      funext u_dyn k
      change (me_k (ψ_1 u_dyn)) k = carrierOnto L (u_dyn (dynBallLinkEquiv M R z k))
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin K ↦ H)
        (dynBallLinkEquiv M R z).symm (ψ_1 u_dyn) (dynBallLinkEquiv M R z k)
      rwa [(dynBallLinkEquiv M R z).symm_apply_apply] at h
    simpa [hcomp_eq] using hmp2.comp hmp1
  let F_K : (Fin K → H) → ℝ := fun u ↦
    Φ_mat (patchNonForestBallLinks M R z
      (fun w ↦ u ((dynBallLinkEquiv M R z).symm w))
      (fun e ↦ carrierOnto L (W_ext e)))
  have hF_K_c : Continuous F_K := by
    refine hΦ_c.comp (continuous_pi fun e ↦ ?_)
    unfold patchNonForestBallLinks
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
      · simp only [hb, hf, ↓reduceDIte]; exact continuous_apply _
    · simp only [hb, ↓reduceDIte]; exact continuous_const
  let S_K : Set (Fin K → H) :=
    {u : Fin K → H |
      ∀ k : Fin K, u k ∈ (fun g : H ↦ (1 : H) * g) '' expCubeSet H hCl r_sf}
  have hbigs2 := finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K
    (fun _ : Fin K ↦ (1 : H)) hF_K_c hr_pos hr_lt
  have hG_eq_comp : G_dyn = fun u_dyn ↦ S_K.indicator F_K (ψ_onto u_dyn) := by
    funext u_dyn
    have hmem_k : u_dyn ∈ S_dyn ↔ ψ_onto u_dyn ∈ S_K := by
      constructor
      · intro hu k
        exact ⟨_, hu (dynBallLinkEquiv M R z k), one_mul _⟩
      · intro hk w
        obtain ⟨g, hg, heq⟩ := hk ((dynBallLinkEquiv M R z).symm w)
        dsimp only [ψ_onto] at heq
        rw [one_mul, (dynBallLinkEquiv M R z).apply_symm_apply w] at heq
        exact heq ▸ hg
    have hF_eq : Φ_mat (fun e ↦
          carrierOnto L (patchNonForestBallLinks M R z u_dyn W_ext e)) =
        F_K (ψ_onto u_dyn) := by
      dsimp only [F_K, ψ_onto]
      congr 1; funext e
      unfold patchNonForestBallLinks
      by_cases hb : ballLinkPred M R z e
      · by_cases hf : ballAxis0ForestPred M R z e
        · simp [hb, hf]
        · simp only [hb, hf, ↓reduceDIte]
          rw [(dynBallLinkEquiv M R z).apply_symm_apply]
      · simp [hb]
    by_cases hm : ψ_onto u_dyn ∈ S_K
    · dsimp only [G_dyn]
      rw [Set.indicator_of_mem (hmem_k.mpr hm), Set.indicator_of_mem hm, hF_eq]
    · dsimp only [G_dyn]
      rw [Set.indicator_of_notMem (mt hmem_k.mp hm), Set.indicator_of_notMem hm]
  have hSK_aesm : AEStronglyMeasurable (S_K.indicator F_K)
      (Measure.map ψ_onto μ_dyn) := by
    rw [hψ_mp.map_eq]
    exact (hF_K_c.measurable.indicator hbigs2.1).aestronglyMeasurable
  have hψ_int := integral_map hψ_mp.measurable.aemeasurable hSK_aesm
  rw [hψ_mp.map_eq] at hψ_int
  rw [hG_eq_comp, ← hψ_int, integral_indicator hbigs2.1, hbigs2.2]
  congr 2; funext x
  congr 1
  dsimp only [F_K]
  congr 1; funext e
  unfold cubeVecToGroupField patchNonForestBallLinks
  by_cases hb : ballLinkPred M R z e
  · by_cases hf : ballAxis0ForestPred M R z e
    · simp only [hb, hf, ↓reduceDIte]
    · simp only [hb, hf, ↓reduceDIte, one_mul]; rfl
  · simp only [hb, ↓reduceDIte]

private lemma sqrt_sum_sq_sub_le_cwmp {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    |Real.sqrt (∑ i : ι, a i ^ 2) - Real.sqrt (∑ i : ι, b i ^ 2)| ≤
      Real.sqrt (∑ i : ι, (a i - b i) ^ 2) := by
  have hdir : ∀ (u v : ι → ℝ),
      Real.sqrt (∑ i : ι, u i ^ 2) - Real.sqrt (∑ i : ι, v i ^ 2) ≤
        Real.sqrt (∑ i : ι, (u i - v i) ^ 2) := fun u v ↦ by
    set c : ι → ℝ := fun i ↦ u i - v i
    set V := Real.sqrt (∑ i : ι, v i ^ 2)
    set C := Real.sqrt (∑ i : ι, c i ^ 2)
    have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hV_sq : V ^ 2 = ∑ i : ι, v i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hC_sq : C ^ 2 = ∑ i : ι, c i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcs_sq : (∑ i : ι, v i * c i) ^ 2 ≤ V ^ 2 * C ^ 2 := by
      have hlag : 0 ≤ ∑ i : ι, ∑ j : ι, (v i * c j - v j * c i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : (∑ i : ι, ∑ j : ι, (v i * c j - v j * c i) ^ 2) =
          2 * (∑ i : ι, v i ^ 2) * (∑ j : ι, c j ^ 2) -
            2 * (∑ i : ι, v i * c i) ^ 2 := by
        have h1 : ∀ i : ι, (∑ j : ι, (v i * c j - v j * c i) ^ 2) =
            v i ^ 2 * (∑ j : ι, c j ^ 2) -
              2 * (v i * c i) * (∑ j : ι, v j * c j) +
              c i ^ 2 * (∑ j : ι, v j ^ 2) := fun i ↦ by
          have hp : ∀ j : ι, (v i * c j - v j * c i) ^ 2 =
              v i ^ 2 * c j ^ 2 - 2 * (v i * c i) * (v j * c j) +
                c i ^ 2 * v j ^ 2 := fun _ ↦ by ring
          simp_rw [hp]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        have hm : ∀ i : ι, 2 * (v i * c i) = 2 * (v i * c i) := fun _ ↦ rfl
        have h2 : (∑ i : ι, 2 * (v i * c i)) = 2 * ∑ i : ι, v i * c i := by
          rw [← Finset.mul_sum]
        rw [h2]; ring
      rw [hV_sq, hC_sq]
      linarith
    have hcs : ∑ i : ι, v i * c i ≤ V * C := by
      rcases le_or_gt (∑ i : ι, v i * c i) 0 with hle | hgt
      · exact hle.trans (mul_nonneg hV_nn hC_nn)
      · have hsq_vc : (∑ i : ι, v i * c i) ^ 2 ≤ (V * C) ^ 2 := by
          rwa [mul_pow]
        exact (abs_le_of_sq_le_sq' hsq_vc (mul_nonneg hV_nn hC_nn)).2
    have hu_sq : (∑ i : ι, u i ^ 2) ≤ (V + C) ^ 2 := by
      have hid : ∀ i : ι, u i ^ 2 = v i ^ 2 + 2 * (v i * c i) + c i ^ 2 :=
        fun i ↦ by dsimp only [c]; ring
      simp_rw [hid]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← hV_sq, ← hC_sq]
      linarith
    have hle_sum : Real.sqrt (∑ i : ι, u i ^ 2) ≤ V + C := by
      rw [← Real.sqrt_sq (add_nonneg hV_nn hC_nn)]
      exact Real.sqrt_le_sqrt hu_sq
    linarith
  refine abs_sub_le_iff.mpr ⟨hdir a b, ?_⟩
  have hrev : (∑ i : ι, (b i - a i) ^ 2) = ∑ i : ι, (a i - b i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hrev]
  exact hdir b a

private lemma unitary_four_plaq_diff_le_cwmp {d : ℕ}
    (u1 u2 u3 u4 v1 v2 v3 v4 : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((u1 * u2 * u3⁻¹ * u4⁻¹).1 - (v1 * v2 * v3⁻¹ * v4⁻¹).1) ≤
      frobNorm (u1.1 - v1.1) + frobNorm (u2.1 - v2.1) +
        frobNorm (u3.1 - v3.1) + frobNorm (u4.1 - v4.1) := by
  have hinv_eq : ∀ u v : Matrix.unitaryGroup (Fin d) ℂ,
      frobNorm ((u⁻¹).1 - (v⁻¹).1) = frobNorm (u.1 - v.1) := fun u v ↦ by
    have hmul : (u⁻¹).1 * (v.1 - u.1) * (v⁻¹).1 = (u⁻¹).1 - (v⁻¹).1 := by
      have hu : (u⁻¹).1 * u.1 = (1 : Matrix (Fin d) (Fin d) ℂ) :=
        congrArg Subtype.val (inv_mul_cancel u)
      have hv : v.1 * (v⁻¹).1 = (1 : Matrix (Fin d) (Fin d) ℂ) :=
        congrArg Subtype.val (mul_inv_cancel v)
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (u⁻¹).1 v.1 (v⁻¹).1, hv,
        hu, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul, frobNorm_unitary_mul_right _ v⁻¹, frobNorm_unitary_mul_left u⁻¹,
      frobNorm_sub_rev]
  have hid : (u1 * u2 * u3⁻¹ * u4⁻¹).1 - (v1 * v2 * v3⁻¹ * v4⁻¹).1 =
      (u1.1 - v1.1) * (u2 * u3⁻¹ * u4⁻¹).1 +
        v1.1 * ((u2.1 - v2.1) * (u3⁻¹ * u4⁻¹).1) +
        (v1 * v2).1 * (((u3⁻¹).1 - (v3⁻¹).1) * (u4⁻¹).1) +
        (v1 * v2 * v3⁻¹).1 * ((u4⁻¹).1 - (v4⁻¹).1) := by
    change u1.1 * u2.1 * (u3⁻¹).1 * (u4⁻¹).1 - v1.1 * v2.1 * (v3⁻¹).1 * (v4⁻¹).1 =
      (u1.1 - v1.1) * (u2.1 * (u3⁻¹).1 * (u4⁻¹).1) +
        v1.1 * ((u2.1 - v2.1) * ((u3⁻¹).1 * (u4⁻¹).1)) +
        (v1.1 * v2.1) * (((u3⁻¹).1 - (v3⁻¹).1) * (u4⁻¹).1) +
        (v1.1 * v2.1 * (v3⁻¹).1) * ((u4⁻¹).1 - (v4⁻¹).1)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hid]
  have t1 : frobNorm ((u1.1 - v1.1) * (u2 * u3⁻¹ * u4⁻¹).1) = frobNorm (u1.1 - v1.1) :=
    frobNorm_unitary_mul_right _ (u2 * u3⁻¹ * u4⁻¹)
  have t2 : frobNorm (v1.1 * ((u2.1 - v2.1) * (u3⁻¹ * u4⁻¹).1)) = frobNorm (u2.1 - v2.1) := by
    rw [frobNorm_unitary_mul_left v1, frobNorm_unitary_mul_right _ (u3⁻¹ * u4⁻¹)]
  have t3 : frobNorm ((v1 * v2).1 * (((u3⁻¹).1 - (v3⁻¹).1) * (u4⁻¹).1)) =
      frobNorm (u3.1 - v3.1) := by
    rw [frobNorm_unitary_mul_left (v1 * v2), frobNorm_unitary_mul_right _ u4⁻¹, hinv_eq]
  have t4 : frobNorm ((v1 * v2 * v3⁻¹).1 * ((u4⁻¹).1 - (v4⁻¹).1)) =
      frobNorm (u4.1 - v4.1) := by
    rw [frobNorm_unitary_mul_left (v1 * v2 * v3⁻¹), hinv_eq]
  have a1 := frobNorm_add_le
    ((u1.1 - v1.1) * (u2 * u3⁻¹ * u4⁻¹).1 +
      v1.1 * ((u2.1 - v2.1) * (u3⁻¹ * u4⁻¹).1) +
      (v1 * v2).1 * (((u3⁻¹).1 - (v3⁻¹).1) * (u4⁻¹).1))
    ((v1 * v2 * v3⁻¹).1 * ((u4⁻¹).1 - (v4⁻¹).1))
  have a2 := frobNorm_add_le
    ((u1.1 - v1.1) * (u2 * u3⁻¹ * u4⁻¹).1 +
      v1.1 * ((u2.1 - v2.1) * (u3⁻¹ * u4⁻¹).1))
    ((v1 * v2).1 * (((u3⁻¹).1 - (v3⁻¹).1) * (u4⁻¹).1))
  have a3 := frobNorm_add_le
    ((u1.1 - v1.1) * (u2 * u3⁻¹ * u4⁻¹).1)
    (v1.1 * ((u2.1 - v2.1) * (u3⁻¹ * u4⁻¹).1))
  linarith only [t1, t2, t3, t4, a1, a2, a3]

private lemma cellDeficit_lip_of_link_lip_cwmp {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M R : ℕ} [NeZero M]
    (hM2 : 1 < M) (z₀ : Site4D (cube4 M)) {β : ℝ} (hβ : 0 < β) :
    (∀ V : Link4D (cube4 M) → carrierRange L,
      0 ≤ 1 - plaqCubeCellField (matrixPlaq L) z₀ V) ∧
    (∀ (Up Um : Link4D (cube4 M) → carrierRange L)
        (W_diff : Link4D (cube4 M) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
        (Q : ℝ),
      (∀ e : Link4D (cube4 M),
        frobNorm ((Up e).1.1 - (Um e).1.1) ≤ 2 * frobNorm (W_diff e)) →
      (∑ e : Link4D (cube4 M), frobNorm (W_diff e) ^ 2) ≤
        ballForestPoincareConst R * (2 / β) * Q →
      |Real.sqrt (0 ^ 2 +
          ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
            (1 - plaqCubeCellField (matrixPlaq L) z₀ Up)) -
        Real.sqrt (0 ^ 2 +
          ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
            (1 - plaqCubeCellField (matrixPlaq L) z₀ Um))| ≤
        (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) / 2) *
          Real.sqrt ((1 / 2 : ℝ) * Q)) := by
  let H := carrierRange L
  let d := L.repDim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_two L.hrepDim)
  have hs1 : matrixPlaq L 1 = (d : ℝ) := by
    change (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = (d : ℝ)
    rw [Matrix.trace_one, Fintype.card_fin]; simp
  have hc24 : Fintype.card CubeFace4D = 24 := card_cubeFace4D
  have hdef_eq : ∀ V : Link4D (cube4 M) → H,
      1 - plaqCubeCellField (matrixPlaq L) z₀ V =
        (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D,
          frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) -
            (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2)).1.1) ^ 2 := fun V ↦ by
    unfold plaqCubeCellField
    rw [hs1]
    have h24_d : (24 * (d : ℝ)) ≠ 0 := by positivity
    have h1_sub : 1 - (∑ f : CubeFace4D,
          matrixPlaq L (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2))) /
          (24 * (d : ℝ)) =
        (1 / (24 * (d : ℝ))) * ∑ f : CubeFace4D,
          ((d : ℝ) - matrixPlaq L
            (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2))) := by
      have hsum_d : (∑ _f : CubeFace4D, (d : ℝ)) = 24 * (d : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, hc24, nsmul_eq_mul]; ring
      rw [Finset.sum_sub_distrib, hsum_d]
      field_simp [h24_d]
    rw [h1_sub]
    have hterm : ∀ f : CubeFace4D,
        (d : ℝ) - matrixPlaq L (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2)) =
          (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) -
            (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2)).1.1) ^ 2 := fun f ↦ by
      have hud := unitaryDefect_eq_half_norm_sub_sq
        (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2)).1
      rwa [← frobNorm_eq_frob] at hud
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  refine ⟨fun V ↦ by
      rw [hdef_eq]; exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    fun Up Um W_diff Q hlink_lip hpoinc ↦ ?_⟩
  set lam₁ : ℝ := (256 * ballForestPoincareConst R) / ((d : ℝ) * β)
  have hCP_pos : 0 < ballForestPoincareConst R := by
    unfold ballForestPoincareConst; positivity
  have hlam_pos : 0 < lam₁ := div_pos (by positivity) (by positivity)
  let a_f : CubeFace4D → ℝ := fun f ↦
    frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) -
      (plaquetteHolonomy4D Up (cubeShiftSite z₀ f.1.1, f.1.2)).1.1)
  let b_f : CubeFace4D → ℝ := fun f ↦
    frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) -
      (plaquetteHolonomy4D Um (cubeShiftSite z₀ f.1.1, f.1.2)).1.1)
  have hsq_x : Real.sqrt (0 ^ 2 + lam₁ *
        (1 - plaqCubeCellField (matrixPlaq L) z₀ Up)) =
      Real.sqrt (lam₁ / (48 * (d : ℝ))) * Real.sqrt (∑ f : CubeFace4D, a_f f ^ 2) := by
    rw [zero_pow two_ne_zero, zero_add, hdef_eq Up]
    have hrew : lam₁ * ((1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D, a_f f ^ 2) =
        (lam₁ / (48 * (d : ℝ))) * ∑ f : CubeFace4D, a_f f ^ 2 := by ring
    rw [hrew, Real.sqrt_mul (by positivity)]
  have hsq_y : Real.sqrt (0 ^ 2 + lam₁ *
        (1 - plaqCubeCellField (matrixPlaq L) z₀ Um)) =
      Real.sqrt (lam₁ / (48 * (d : ℝ))) * Real.sqrt (∑ f : CubeFace4D, b_f f ^ 2) := by
    rw [zero_pow two_ne_zero, zero_add, hdef_eq Um]
    have hrew : lam₁ * ((1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D, b_f f ^ 2) =
        (lam₁ / (48 * (d : ℝ))) * ∑ f : CubeFace4D, b_f f ^ 2 := by ring
    rw [hrew, Real.sqrt_mul (by positivity)]
  rw [hsq_x, hsq_y, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdiff_ab := sqrt_sum_sq_sub_le_cwmp a_f b_f
  let g_e : Link4D (cube4 M) → ℝ := fun e ↦ frobNorm (W_diff e) ^ 2
  let P_4 : Plaquette4D (cube4 M) → ℝ := fun p ↦
    g_e (p.1, p.2.1.1) + g_e (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      g_e (shiftSite4D p.1 p.2.1.2, p.2.1.1) + g_e (p.1, p.2.1.2)
  let ι : CubeFace4D → Plaquette4D (cube4 M) := fun f ↦ (cubeShiftSite z₀ f.1.1, f.1.2)
  have hι_inj : Function.Injective ι := by
    intro f₁ f₂ h
    dsimp only [ι] at h
    have hp2 : f₁.1.2 = f₂.1.2 := (Prod.mk.inj h).2
    have hp1 : f₁.1.1 = f₂.1.1 := by
      funext ν
      have hν := congrFun (Prod.mk.inj h).1 ν
      simp only [cubeShiftSite_apply, add_right_inj] at hν
      have h10 : (1 : ZMod M) ≠ 0 := by
        have : Fact (1 < M) := ⟨hM2⟩
        exact one_ne_zero
      cases hb1 : f₁.1.1 ν <;> cases hb2 : f₂.1.1 ν
      · rfl
      · rw [hb1, hb2] at hν
        simp only [Bool.false_eq_true, ↓reduceIte] at hν
        exact absurd hν.symm h10
      · rw [hb1, hb2] at hν
        simp only [Bool.false_eq_true, ↓reduceIte] at hν
        exact absurd hν h10
      · rfl
    exact Subtype.ext (Prod.ext hp1 hp2)
  have hface_sq : ∀ f : CubeFace4D, (a_f f - b_f f) ^ 2 ≤ 16 * P_4 (ι f) := fun f ↦ by
    set p : Plaquette4D (cube4 M) := ι f
    set e1 : Link4D (cube4 M) := (p.1, p.2.1.1)
    set e2 : Link4D (cube4 M) := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    set e3 : Link4D (cube4 M) := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    set e4 : Link4D (cube4 M) := (p.1, p.2.1.2)
    have hhol_u : ∀ V : Link4D (cube4 M) → H,
        (plaquetteHolonomy4D V p).1 =
          (V e1).1 * (V e2).1 * ((V e3).1)⁻¹ * ((V e4).1)⁻¹ := fun _ ↦ rfl
    have hrev_tri : |a_f f - b_f f| ≤
        frobNorm ((plaquetteHolonomy4D Up p).1.1 - (plaquetteHolonomy4D Um p).1.1) := by
      dsimp only [a_f, b_f, p, ι]
      rw [frobNorm_eq_frob, frobNorm_eq_frob, frobNorm_eq_frob]
      have hsub : ((1 : Matrix (Fin d) (Fin d) ℂ) - (plaquetteHolonomy4D Up p).1.1) -
            ((1 : Matrix (Fin d) (Fin d) ℂ) - (plaquetteHolonomy4D Um p).1.1) =
          -((plaquetteHolonomy4D Up p).1.1 - (plaquetteHolonomy4D Um p).1.1) := by abel
      have ha := abs_norm_sub_norm_le
        ((1 : Matrix (Fin d) (Fin d) ℂ) - (plaquetteHolonomy4D Up p).1.1)
        ((1 : Matrix (Fin d) (Fin d) ℂ) - (plaquetteHolonomy4D Um p).1.1)
      rwa [hsub, norm_neg] at ha
    rw [hhol_u Up, hhol_u Um] at hrev_tri
    have hu4 := unitary_four_plaq_diff_le_cwmp
      (Up e1).1 (Up e2).1 (Up e3).1 (Up e4).1
      (Um e1).1 (Um e2).1 (Um e3).1 (Um e4).1
    have h4_le : |a_f f - b_f f| ≤
        2 * (frobNorm (W_diff e1) + frobNorm (W_diff e2) +
          frobNorm (W_diff e3) + frobNorm (W_diff e4)) :=
      hrev_tri.trans (hu4.trans (by
        linarith only [hlink_lip e1, hlink_lip e2, hlink_lip e3, hlink_lip e4]))
    have hsq_4 := pow_le_pow_left₀ (abs_nonneg _) h4_le 2
    rw [sq_abs] at hsq_4
    have hn_cs : (2 * (frobNorm (W_diff e1) + frobNorm (W_diff e2) +
          frobNorm (W_diff e3) + frobNorm (W_diff e4))) ^ 2 ≤
        16 * P_4 p := by
      dsimp only [P_4, g_e]
      nlinarith only [sq_nonneg (frobNorm (W_diff e1) - frobNorm (W_diff e2)),
        sq_nonneg (frobNorm (W_diff e1) - frobNorm (W_diff e3)),
        sq_nonneg (frobNorm (W_diff e1) - frobNorm (W_diff e4)),
        sq_nonneg (frobNorm (W_diff e2) - frobNorm (W_diff e3)),
        sq_nonneg (frobNorm (W_diff e2) - frobNorm (W_diff e4)),
        sq_nonneg (frobNorm (W_diff e3) - frobNorm (W_diff e4))]
    exact hsq_4.trans hn_cs
  set S_V : ℝ := ∑ e : Link4D (cube4 M), frobNorm (W_diff e) ^ 2
  have hS_V_nn : 0 ≤ S_V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_P4 : (∑ f : CubeFace4D, P_4 (ι f)) ≤ 24 * S_V := by
    classical
    have himg : (∑ p ∈ Finset.univ.image ι, P_4 p) = ∑ f : CubeFace4D, P_4 (ι f) :=
      Finset.sum_image fun _ _ _ _ h ↦ hι_inj h
    have hsub : (∑ p ∈ Finset.univ.image ι, P_4 p) ≤ ∑ p : Plaquette4D (cube4 M), P_4 p :=
      Finset.sum_le_univ_sum_of_nonneg fun p ↦ by
        dsimp only [P_4, g_e]; positivity
    rw [← himg]
    exact hsub.trans (sum_plaq_four_links_le_twentyFour g_e (fun _ ↦ sq_nonneg _))
  have hsum_24 : (∑ f : CubeFace4D, (a_f f - b_f f) ^ 2) ≤
      768 * ballForestPoincareConst R * (2 / β) * Q := by
    have h384 : (∑ f : CubeFace4D, (a_f f - b_f f) ^ 2) ≤ 384 * S_V := by
      calc (∑ f : CubeFace4D, (a_f f - b_f f) ^ 2)
          ≤ ∑ f : CubeFace4D, 16 * P_4 (ι f) := Finset.sum_le_sum fun f _ ↦ hface_sq f
        _ = 16 * ∑ f : CubeFace4D, P_4 (ι f) := (Finset.mul_sum _ _ _).symm
        _ ≤ 16 * (24 * S_V) := mul_le_mul_of_nonneg_left hsum_P4 (by norm_num)
        _ = 384 * S_V := by ring
    have h768 : 384 * S_V ≤ 768 * S_V := by linarith only [hS_V_nn]
    exact (h384.trans h768).trans
      ((mul_le_mul_of_nonneg_left hpoinc (by norm_num : (0 : ℝ) ≤ 768)).trans_eq (by ring))
  have hsqrt_le := hdiff_ab.trans (Real.sqrt_le_sqrt hsum_24)
  have hmul_le :=
    mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg (lam₁ / (48 * (d : ℝ))))
  refine hmul_le.trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  have hprod_eq :
      (lam₁ / (48 * (d : ℝ))) * (768 * ballForestPoincareConst R * (2 / β) * Q) =
        ((lam₁ / 2) ^ 2) * ((1 / 2 : ℝ) * Q) := by
    dsimp only [lam₁]
    field_simp [hd_pos.ne', hβ.ne']
    ring
  rw [hprod_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma cellDeficit_selfBounding_lip_cwmp {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M R : ℕ} [NeZero M]
    (hM : 2 * R + 2 < M) (z z₀ : Site4D (cube4 M))
    (W_ext : Link4D (cube4 M) → carrierRange L) {β r_sf : ℝ}
    (hβ : 0 < β) (hrsf : 0 ≤ r_sf)
    (hrm4 : Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
      r_sf ≤ 1 / 4) :
    (∀ x : Fin (dynBallLinkCount M R z *
        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
      0 ≤ 1 - plaqCubeCellField (matrixPlaq L) z₀
        (cubeVecToGroupField L M R z W_ext x)) ∧
    (∀ x y : Fin (dynBallLinkCount M R z *
        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |Real.sqrt (0 ^ 2 +
          ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
            (1 - plaqCubeCellField (matrixPlaq L) z₀
              (cubeVecToGroupField L M R z W_ext x))) -
        Real.sqrt (0 ^ 2 +
          ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
            (1 - plaqCubeCellField (matrixPlaq L) z₀
              (cubeVecToGroupField L M R z W_ext y)))| ≤
        (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) / 2) *
          Real.sqrt ((1 / 2 : ℝ) * flatMaxwellQuadForm L β M R z (x - y))) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let K := dynBallLinkCount M R z
  obtain ⟨hnn_def, hlip_base⟩ :=
    cellDeficit_lip_of_link_lip_cwmp (R := R) L (by omega) z₀ hβ
  refine ⟨fun x ↦ hnn_def _, fun x y hx hy ↦ ?_⟩
  have hlink_lip : ∀ e : Link4D (cube4 M),
      frobNorm ((cubeVecToGroupField L M R z W_ext x e).1.1 -
          (cubeVecToGroupField L M R z W_ext y e).1.1) ≤
        2 * frobNorm (cubeVecToLieField L M R z (x - y) e) := fun e ↦ by
    unfold cubeVecToGroupField patchNonForestBallLinks cubeVecToLieField
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp only [hb, hf, ↓reduceDIte, sub_self, frobNorm_zero, mul_zero, le_rfl]
      · simp only [hb, hf, ↓reduceDIte]
        set k := (dynBallLinkEquiv M R z).symm ⟨⟨e, hb⟩, hf⟩
        set Xk := (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1
        set Yk := (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice y k))).1
        have hsub_k : (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice (x - y) k))).1 =
            Xk - Yk := by
          have hsl : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
              WithLp.toLp 2 (coordBlockSlice x k) -
                WithLp.toLp 2 (coordBlockSlice y k) := by ext i; rfl
          rw [hsl, map_sub]; rfl
        rw [hsub_k]
        have hnorm_v : ∀ {v : Fin (K * m) → ℝ},
            (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
            frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤ 1 / 4 :=
          fun {v} hv ↦ by
            rw [frobNorm_chartToLie]
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
                (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
              calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
                  = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
                    Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
                _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    have hvi : coordBlockSlice v k i ∈ Set.Icc (-r_sf) r_sf := hv _
                    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hvi) 2
                _ = (m : ℝ) * r_sf ^ 2 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2.trans hrm4
        exact frobNorm_exp_sub_exp_le (by linarith only [hnorm_v hx, hnorm_v hy])
    · simp only [hb, ↓reduceDIte, sub_self, frobNorm_zero, mul_zero, le_rfl]
  have hpoinc : (∑ e : Link4D (cube4 M),
        frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2) ≤
      ballForestPoincareConst R * (2 / β) *
        flatMaxwellQuadForm L β M R z (x - y) := by
    have hp := nonForest_ball_poincare_le hM z (cubeVecToLieField L M R z (x - y))
      (fun e hb ↦ by unfold cubeVecToLieField; simp only [hb, ↓reduceDIte])
      (fun e hf ↦ by
        unfold cubeVecToLieField
        by_cases hb : ballLinkPred M R z e <;> simp only [hb, hf, ↓reduceDIte])
    unfold flatMaxwellQuadForm
    have hsc : ∀ A : ℝ,
        ballForestPoincareConst R * (2 / β) * ((β / 2) * A) =
          ballForestPoincareConst R * A := fun A ↦ by
      field_simp [hβ.ne']
    rw [hsc]; exact hp
  exact hlip_base _ _ _ _ hlink_lip hpoinc

/-- **CWMP2a (`dirichlet_ball_smallField_subgamma_mgf_unconditional`):**
    For every compact connected simple Lie group `(G, L)`:
    1. `ballForestGaugeSlice` is strictly invariant under all interior gauge transformations;
    2. For every ball radius `2 * r` and `0 < c_0`, above an explicit `0 < β_0(G, L, r, c_0)`
       (`r_sf = c_0 / Real.sqrt β`), `ballForestExpCubeEvent` is measurable with strictly
       positive conditional probability `0 < p_K ≤ 1` and **discharges both `hW_sc` and `hpull`
       of `BIGS4a` unconditionally** (with exact pullback equality) for every carrier-factored
       `Q_flat`-self-bounding observable; and
    3. On the physical plaquette-cell deficit `1 - plaqCubeCellField L.carrier.wilsonPlaq z₀`,
       **all three hypotheses (`hW_sc`, `hpull`, `hu_lip`) are discharged simultaneously** with
       `lam₁ = (256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β) > 0`
       and `τ₀ = 0`,
       yielding hypothesis-free upper Bernstein and lower sub-Gaussian MGF bounds! -/
theorem dirichlet_ball_smallField_subgamma_mgf_unconditional
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ {M R : ℕ} [NeZero M], 2 * R + 2 < M → ∀ (z : Site4D (cube4 M))
      (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      (∀ x, ¬ ballInteriorVertexPred M R z x → γ x = 1) →
      ballForestGaugeSlice M R z (gaugeTransform4D γ U) =
        ballForestGaugeSlice M R z U) ∧
    (∀ (r : ℕ) {c_0 : ℝ}, 0 < c_0 →
      ∃ β_0 : ℝ, 0 < β_0 ∧
        ∀ {M : ℕ} [NeZero M], 2 * (2 * r) + 2 < M →
        ∀ {β : ℝ} (W_ext : Link4D (cube4 M) → G),
          β_0 ≤ β →
          (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e →
            frobNorm ((carrierOnto L (W_ext e)).1.1 - 1) ≤ 2 * (c_0 / Real.sqrt β)) →
          MeasurableSet (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)) ∧
          0 < (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                  (fun u_in ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchBallLinks M (2 * r) 0 u_in W_ext)) u_in
                ∂(ballLinkHaar G M (2 * r) 0)) /
              ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ∧
          (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
              (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                (fun u_in ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
                  (patchBallLinks M (2 * r) 0 u_in W_ext)) u_in
              ∂(ballLinkHaar G M (2 * r) 0)) /
            ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤ 1 ∧
          (∀ {Φ_mat : (Link4D (cube4 M) → carrierRange L) → ℝ} {τ₀ lam₁ : ℝ},
            Continuous Φ_mat →
            (∀ (γ : Site4D (cube4 M) → carrierRange L)
              (V : Link4D (cube4 M) → carrierRange L),
              Φ_mat (gaugeTransform4D γ V) = Φ_mat V) →
            0 ≤ τ₀ → 0 < lam₁ →
            (∀ z_v : Fin (dynBallLinkCount M (2 * r) 0 *
                lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
              (∀ i, z_v i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
              0 ≤ Φ_mat (cubeVecToGroupField L M (2 * r) 0
                (fun e ↦ carrierOnto L (W_ext e)) z_v)) →
            (∀ x y : Fin (dynBallLinkCount M (2 * r) 0 *
                lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
              (∀ i, x i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
              (∀ i, y i ∈ Set.Icc (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)) →
              |Real.sqrt (τ₀ ^ 2 + lam₁ * Φ_mat (cubeVecToGroupField L M (2 * r) 0
                  (fun e ↦ carrierOnto L (W_ext e)) x)) -
                Real.sqrt (τ₀ ^ 2 + lam₁ * Φ_mat (cubeVecToGroupField L M (2 * r) 0
                  (fun e ↦ carrierOnto L (W_ext e)) y))| ≤
                (lam₁ / 2) * Real.sqrt ((1 / 2 : ℝ) *
                  flatMaxwellQuadForm L β M (2 * r) 0 (x - y))) →
            (∀ {t : ℝ}, 0 ≤ t → t * lam₁ < 1 →
              (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                  (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                    (fun u_in ↦
                      wilsonBoltzmann4D L.carrier.wilsonPlaq β
                        (patchBallLinks M (2 * r) 0 u_in W_ext) *
                      Real.exp (t * (Φ_mat (fun e ↦
                          carrierOnto L (patchBallLinks M (2 * r) 0 u_in W_ext e)) -
                        cubeBoltzmannExpect
                          (dynBallLinkCount M (2 * r) 0 *
                            lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                          (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                          (curvedBallCubeNegLogDensity L β M (2 * r) 0
                            (fun e ↦ carrierOnto L (W_ext e)))
                          (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0
                            (fun e ↦ carrierOnto L (W_ext e)) x))))) u_in
                  ∂(ballLinkHaar G M (2 * r) 0)) /
                ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
              Real.exp (t ^ 2 * (τ₀ ^ 2 + lam₁ *
                  cubeBoltzmannExpect
                    (dynBallLinkCount M (2 * r) 0 *
                      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                    (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                    (curvedBallCubeNegLogDensity L β M (2 * r) 0
                      (fun e ↦ carrierOnto L (W_ext e)))
                    (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0
                      (fun e ↦ carrierOnto L (W_ext e)) x))) /
                (1 - t * lam₁))) ∧
            (∀ {s : ℝ}, 0 ≤ s →
              (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                  (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                    (fun u_in ↦
                      wilsonBoltzmann4D L.carrier.wilsonPlaq β
                        (patchBallLinks M (2 * r) 0 u_in W_ext) *
                      Real.exp ((-s) * (Φ_mat (fun e ↦
                          carrierOnto L (patchBallLinks M (2 * r) 0 u_in W_ext e)) -
                        cubeBoltzmannExpect
                          (dynBallLinkCount M (2 * r) 0 *
                            lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                          (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                          (curvedBallCubeNegLogDensity L β M (2 * r) 0
                            (fun e ↦ carrierOnto L (W_ext e)))
                          (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0
                            (fun e ↦ carrierOnto L (W_ext e)) x))))) u_in
                  ∂(ballLinkHaar G M (2 * r) 0)) /
                ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
              Real.exp (s ^ 2 * (τ₀ ^ 2 + lam₁ *
                cubeBoltzmannExpect
                  (dynBallLinkCount M (2 * r) 0 *
                    lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                  (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                  (curvedBallCubeNegLogDensity L β M (2 * r) 0
                    (fun e ↦ carrierOnto L (W_ext e)))
                  (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0
                    (fun e ↦ carrierOnto L (W_ext e)) x)))))) ∧
          (∀ (z₀ : Site4D (cube4 M)) {t : ℝ}, 0 ≤ t →
            t * ((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) < 1 →
            (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                  (fun u_in ↦
                    wilsonBoltzmann4D L.carrier.wilsonPlaq β
                      (patchBallLinks M (2 * r) 0 u_in W_ext) *
                    Real.exp (t * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                        (patchBallLinks M (2 * r) 0 u_in W_ext)) -
                      cubeBoltzmannExpect
                        (dynBallLinkCount M (2 * r) 0 *
                          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                        (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                        (curvedBallCubeNegLogDensity L β M (2 * r) 0
                          (fun e ↦ carrierOnto L (W_ext e)))
                        (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                          (cubeVecToGroupField L M (2 * r) 0
                            (fun e ↦ carrierOnto L (W_ext e)) x))))) u_in
                ∂(ballLinkHaar G M (2 * r) 0)) /
              ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
            Real.exp (t ^ 2 *
              (((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) *
                cubeBoltzmannExpect
                  (dynBallLinkCount M (2 * r) 0 *
                    lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                  (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                  (curvedBallCubeNegLogDensity L β M (2 * r) 0
                    (fun e ↦ carrierOnto L (W_ext e)))
                  (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                    (cubeVecToGroupField L M (2 * r) 0
                      (fun e ↦ carrierOnto L (W_ext e)) x))) /
              (1 - t * ((256 * ballForestPoincareConst (2 * r)) /
                ((L.repDim : ℝ) * β))))) ∧
          (∀ (z₀ : Site4D (cube4 M)) {s : ℝ}, 0 ≤ s →
            (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
                (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                  (fun u_in ↦
                    wilsonBoltzmann4D L.carrier.wilsonPlaq β
                      (patchBallLinks M (2 * r) 0 u_in W_ext) *
                    Real.exp ((-s) * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                        (patchBallLinks M (2 * r) 0 u_in W_ext)) -
                      cubeBoltzmannExpect
                        (dynBallLinkCount M (2 * r) 0 *
                          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                        (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                        (curvedBallCubeNegLogDensity L β M (2 * r) 0
                          (fun e ↦ carrierOnto L (W_ext e)))
                        (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                          (cubeVecToGroupField L M (2 * r) 0
                            (fun e ↦ carrierOnto L (W_ext e)) x))))) u_in
                ∂(ballLinkHaar G M (2 * r) 0)) /
              ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
            Real.exp (s ^ 2 *
              (((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) *
                cubeBoltzmannExpect
                  (dynBallLinkCount M (2 * r) 0 *
                    lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                  (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                  (curvedBallCubeNegLogDensity L β M (2 * r) 0
                    (fun e ↦ carrierOnto L (W_ext e)))
                  (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                    (cubeVecToGroupField L M (2 * r) 0
                      (fun e ↦ carrierOnto L (W_ext e)) x)))))) := by
  refine ⟨fun hM z γ U hγ ↦ ballForestGaugeSlice_gaugeTransform_eq hM z hγ U,
    fun r {c_0} hc_0 ↦ ?_⟩
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  obtain ⟨_, r_0, c_Haar, hr_0_pos, hr_0_chart, _, _, hweak⟩ :=
    forestBall_poincare_and_curved_wilson_cube_midpoint_convex L
  obtain ⟨β_w, hβ_w_pos, hW_mid⟩ := hweak (2 * r) hc_0
  have hrc_pos : 0 < haarChartRadius H hCl := haarChartRadius_pos H hCl
  set B_chart : ℝ := (2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl) ^ 2
  set β_0 : ℝ := max β_w (B_chart + 1)
  have hβ_0_pos : 0 < β_0 := lt_of_lt_of_le hβ_w_pos (le_max_left _ _)
  refine ⟨β_0, hβ_0_pos, fun {M} _ hM {β} W_ext hβ_ge hW_ext ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ_0_pos hβ_ge
  have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  set r_sf : ℝ := c_0 / Real.sqrt β
  have hrsf_pos : 0 < r_sf := div_pos hc_0 hsqβ_pos
  have hr_lt : Real.sqrt (m : ℝ) * r_sf < haarChartRadius H hCl := by
    have hgt : B_chart < β := lt_of_lt_of_le (lt_add_one B_chart) ((le_max_right _ _).trans hβ_ge)
    have hlt_sq : 2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl < Real.sqrt β := by
      rw [← Real.sqrt_sq (by positivity :
        (0 : ℝ) ≤ 2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    dsimp only [r_sf]
    rw [← mul_div_assoc, div_lt_iff₀ hsqβ_pos]
    have hm := mul_lt_mul_of_pos_right hlt_sq hrc_pos
    have hsimp : (2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl) *
        haarChartRadius H hCl = 2 * (Real.sqrt (m : ℝ) + 1) * c_0 := by
      field_simp [hrc_pos.ne']
    rw [hsimp] at hm
    nlinarith only [hm, hc_0, Real.sqrt_nonneg (m : ℝ)]
  have hr10 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 10 :=
    hr_lt.le.trans (haarChartRadius_le_tenth H hCl)
  set D := dynBallLinkCount M (2 * r) 0 * m
  set W_ext_H : Link4D (cube4 M) → H := fun e ↦ carrierOnto L (W_ext e)
  set W_pot := curvedBallCubeNegLogDensity L β M (2 * r) 0 W_ext_H
  have hW_c : Continuous W_pot :=
    continuous_curvedBallCubeNegLogDensity L β M (2 * r) 0 W_ext_H
  have hs_G : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
  have hs_H : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hs_H_conj : ∀ h u : H, matrixPlaq L (h * u * h⁻¹) = matrixPlaq L u :=
    fun h u ↦ charPlaq_conj H (carrierRangeRep L) h u
  have hwB_H_c : Continuous
      (wilsonBoltzmann4D (matrixPlaq L) β : (Link4D (cube4 M) → H) → ℝ) :=
    continuous_wilsonBoltzmann4D H hs_H β
  have hwB_H_inv : ∀ (γ : Site4D (cube4 M) → H) (V : Link4D (cube4 M) → H),
      wilsonBoltzmann4D (matrixPlaq L) β (gaugeTransform4D γ V) =
        wilsonBoltzmann4D (matrixPlaq L) β V :=
    fun γ V ↦ wilsonBoltzmann4D_gauge_invariant (matrixPlaq L) hs_H_conj β γ V
  have hwB_onto : ∀ U : Link4D (cube4 M) → G,
      wilsonBoltzmann4D L.carrier.wilsonPlaq β U =
        wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U e)) := fun U ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_carrierOnto, wilsonPlaq_eq_matrixPlaq]
  -- Pullback at `Φ_mat = wilsonBoltzmann4D` gives `p_K ∈ (0, 1]`
  have hpull_Z := ballForestExpCubeEvent_pullback_eq L hM 0 W_ext hwB_H_c hwB_H_inv hrsf_pos hr_lt
  have hev_meas := hpull_Z.1
  have hZ_ball_pos : 0 < ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext :=
    ballCondPartition_pos G hs_G β M (2 * r) 0 W_ext
  have hcube_congr : ∀ {g : (Fin D → ℝ) → ℝ},
      cubeIterIntegral D (-r_sf) r_sf
        (fun x ↦ g x *
          (wilsonBoltzmann4D (matrixPlaq L) β (cubeVecToGroupField L M (2 * r) 0 W_ext_H x) *
            ∏ k : Fin (dynBallLinkCount M (2 * r) 0),
              haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))) =
      cubeIterIntegral D (-r_sf) r_sf (fun x ↦ g x * Real.exp (-W_pot x)) := by
    intro g
    have hpt : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
        g x * (wilsonBoltzmann4D (matrixPlaq L) β
            (cubeVecToGroupField L M (2 * r) 0 W_ext_H x) *
          ∏ k : Fin (dynBallLinkCount M (2 * r) 0),
            haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) =
        g x * Real.exp (-W_pot x) := fun x hx ↦ by
      rw [(curvedBallCubeNegLogDensity_eq_on_tenth L β M (2 * r) 0 W_ext_H
        hrsf_pos.le hr10 hx).2]
    have hind_congr : ∀ (n : ℕ) {f₁ f₂ : (Fin n → ℝ) → ℝ},
        (∀ x : Fin n → ℝ,
          (∀ i : Fin n, x i ∈ Set.Icc (-r_sf) r_sf) → f₁ x = f₂ x) →
        cubeIterIntegral n (-r_sf) r_sf f₁ = cubeIterIntegral n (-r_sf) r_sf f₂ := by
      intro n
      induction n with
      | zero =>
        intro f₁ f₂ h12
        exact h12 Fin.elim0 fun i ↦ Fin.elim0 i
      | succ k ih =>
        intro f₁ f₂ h12
        dsimp only [cubeIterIntegral]
        refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
        rw [Set.uIcc_of_le (by linarith only [hrsf_pos] : -r_sf ≤ r_sf)] at hx₀
        exact ih fun xs hxs ↦ h12 (Fin.cons x₀ xs) fun i ↦ Fin.cases hx₀ hxs i
    exact hind_congr D hpt
  -- Positivity & upper bound `0 < p_K ≤ 1` on `ballLinkHaar G M (2 * r) 0`
  have : IsProbabilityMeasure (ballLinkHaar G M (2 * r) 0) := by
    unfold ballLinkHaar; infer_instance
  have : (ballLinkHaar G M (2 * r) 0).IsOpenPosMeasure := by
    unfold ballLinkHaar; infer_instance
  have hpatchW_c : Continuous (fun u_in : Subtype (ballLinkPred M (2 * r) 0) → G ↦
      patchBallLinks M (2 * r) 0 u_in W_ext) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases hb : ballLinkPred M (2 * r) 0 e
    · simp only [hb, ↓reduceDIte]; exact continuous_apply _
    · simp only [hb, ↓reduceDIte]; exact continuous_const
  have hwB_in_c : Continuous (fun u_in : Subtype (ballLinkPred M (2 * r) 0) → G ↦
      wilsonBoltzmann4D L.carrier.wilsonPlaq β
        (patchBallLinks M (2 * r) 0 u_in W_ext)) :=
    (continuous_wilsonBoltzmann4D G hs_G β).comp hpatchW_c
  set I_ev : ℝ := ∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
    (ballForestExpCubeEvent L M (2 * r) 0 r_sf).indicator
      (fun u_in ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
        (patchBallLinks M (2 * r) 0 u_in W_ext)) u_in ∂(ballLinkHaar G M (2 * r) 0)
  have hI_ev_eq : I_ev =
      (haarChartConst H hCl) ^ (dynBallLinkCount M (2 * r) 0) *
        cubeIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W_pot x)) := by
    have h1 := hpull_Z.2
    have hlhs : (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
          (ballForestExpCubeEvent L M (2 * r) 0 r_sf).indicator
            (fun u_in ↦ wilsonBoltzmann4D (matrixPlaq L) β
              (fun e ↦ carrierOnto L (patchBallLinks M (2 * r) 0 u_in W_ext e))) u_in
          ∂(ballLinkHaar G M (2 * r) 0)) = I_ev := by
      dsimp only [I_ev]
      congr 1; funext u_in
      by_cases hm : u_in ∈ ballForestExpCubeEvent L M (2 * r) 0 r_sf
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hwB_onto]
      · simp [hm]
    rw [← hlhs, h1]
    congr 1
    have h1_mul := hcube_congr (g := fun _ ↦ (1 : ℝ))
    simpa only [one_mul] using h1_mul
  have hI_ev_pos : 0 < I_ev := by
    have hr_ball_chart : r_sf ≤ haarChartRadius H hCl := by
      have hm_pos : 0 < m :=
        lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
      have hm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hm_pos)
      exact (le_mul_of_one_le_left hrsf_pos.le hm1).trans hr_lt.le
    have hpatch1_c : Continuous (fun u_in : Subtype (ballLinkPred M (2 * r) 0) → G ↦
        patchBallLinks M (2 * r) 0 u_in 1) := by
      refine continuous_pi fun e ↦ ?_
      unfold patchBallLinks
      by_cases hb : ballLinkPred M (2 * r) 0 e
      · simp only [hb, ↓reduceDIte]; exact continuous_apply _
      · simp only [hb, ↓reduceDIte]; exact continuous_const
    have hgauge_c : ∀ x : Site4D (cube4 M),
        Continuous (fun U : Link4D (cube4 M) → G ↦
          ballInteriorForestGauge M (2 * r) 0 U x) := fun x ↦ by
      unfold ballInteriorForestGauge
      by_cases hx : ballInteriorVertexPred M (2 * r) 0 x
      · simp only [hx, ↓reduceIte]; exact continuous_polyakovChain4D_cwmp _ 0 _
      · simp only [hx, ↓reduceIte]; exact continuous_const
    let U_open : Set (Subtype (ballLinkPred M (2 * r) 0) → G) :=
      ⋂ w : {e : Subtype (ballLinkPred M (2 * r) 0) //
          ¬ ballAxis0ForestPred M (2 * r) 0 e.1},
        (fun u_in ↦ carrierOnto L
          (ballForestGaugeSlice M (2 * r) 0
            (patchBallLinks M (2 * r) 0 u_in 1) w.1.1)) ⁻¹' expBall H hCl r_sf
    have hU_open : IsOpen U_open := by
      refine isOpen_iInter_of_finite fun w ↦ (isOpen_expBall H hCl hr_ball_chart).preimage ?_
      unfold ballForestGaugeSlice gaugeTransform4D
      exact (continuous_carrierOnto L).comp
        ((((hgauge_c w.1.1.1).comp hpatch1_c).mul
          ((continuous_apply w.1.1).comp hpatch1_c)).mul
          (((hgauge_c _).comp hpatch1_c).inv))
    have h1_mem_U : (1 : Subtype (ballLinkPred M (2 * r) 0) → G) ∈ U_open := by
      refine Set.mem_iInter.mpr fun w ↦ ?_
      have hp1 : patchBallLinks M (2 * r) 0 1 (1 : Link4D (cube4 M) → G) = 1 := by
        funext e; unfold patchBallLinks
        by_cases hb : ballLinkPred M (2 * r) 0 e <;> simp [hb]
      have hpoly1 : ∀ (x₀ : Site4D (cube4 M)) (t : ℕ),
          polyakovChain4D (1 : Link4D (cube4 M) → G) x₀ 0 t = 1 := fun x₀ t ↦ by
        induction t with
        | zero => rfl
        | succ s ih =>
          change polyakovChain4D 1 x₀ 0 s * (1 : Link4D (cube4 M) → G) _ = 1
          rw [ih]; simp
      have hg1 : ballInteriorForestGauge M (2 * r) 0 (1 : Link4D (cube4 M) → G) = 1 := by
        funext x; unfold ballInteriorForestGauge
        by_cases hx : ballInteriorVertexPred M (2 * r) 0 x
        · simp only [hx, ↓reduceIte]; exact hpoly1 _ _
        · simp [hx]
      have hsl1 : ballForestGaugeSlice M (2 * r) 0 (1 : Link4D (cube4 M) → G) w.1.1 = 1 := by
        unfold ballForestGaugeSlice gaugeTransform4D
        rw [hg1]; simp
      change carrierOnto L (ballForestGaugeSlice M (2 * r) 0
        (patchBallLinks M (2 * r) 0 1 1) w.1.1) ∈ expBall H hCl r_sf
      rw [hp1, hsl1, map_one, ← expEucl_image_ball]
      exact ⟨0, by simpa using hrsf_pos, expEucl_zero H hCl⟩
    have hU_sub : U_open ⊆ ballForestExpCubeEvent L M (2 * r) 0 r_sf := by
      intro u_in hu w
      have hw := Set.mem_iInter.mp hu w
      change carrierOnto L _ ∈ expBall H hCl r_sf at hw
      rw [← expEucl_image_ball] at hw
      obtain ⟨x, hx_b, heq⟩ := hw
      rw [Metric.mem_ball, dist_zero_right] at hx_b
      refine ⟨x, fun i ↦ abs_le.mp ?_, heq⟩
      have hsq : |x.ofLp i| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun k : Fin m ↦ (x.ofLp k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2.trans hx_b.le
    obtain ⟨u_m, _, hu_m⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      hwB_in_c.continuousOn
    set c_min := wilsonBoltzmann4D L.carrier.wilsonPlaq β
      (patchBallLinks M (2 * r) 0 u_m W_ext)
    have hc_min_pos : 0 < c_min := Real.exp_pos _
    have hmeas_pos : 0 < (ballLinkHaar G M (2 * r) 0).real U_open :=
      ENNReal.toReal_pos
        (hU_open.measure_pos (ballLinkHaar G M (2 * r) 0) ⟨1, h1_mem_U⟩).ne'
        (measure_ne_top _ _)
    have hmono := integral_mono
      ((integrable_const c_min : Integrable _
        (ballLinkHaar G M (2 * r) 0)).indicator hU_open.measurableSet)
      ((hwB_in_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hev_meas)
      (fun u_in ↦ by
        by_cases hu : u_in ∈ U_open
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hU_sub hu)]
          exact hu_m (Set.mem_univ u_in)
        · rw [Set.indicator_of_notMem hu]
          exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u_in)
    rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos (hmeas_pos) hc_min_pos) hmono
  have hI_ev_le : I_ev ≤ ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext := by
    unfold ballCondPartition
    exact integral_mono
      ((hwB_in_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hev_meas)
      (hwB_in_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun u_in ↦ by
        by_cases hm : u_in ∈ ballForestExpCubeEvent L M (2 * r) 0 r_sf
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]; exact (Real.exp_pos _).le
  set p_K : ℝ := I_ev / ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext
  have hpK_pos : 0 < p_K := div_pos hI_ev_pos hZ_ball_pos
  have hpK_le1 : p_K ≤ 1 := (div_le_one hZ_ball_pos).mpr hI_ev_le
  have hZw_pos : 0 < cubeIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W_pot x)) := by
    have hc_p : 0 < (haarChartConst H hCl) ^ (dynBallLinkCount M (2 * r) 0) :=
      pow_pos (haarChartConst_pos H hCl) _
    nlinarith only [hc_p, hI_ev_eq, hI_ev_pos]
  -- Core helper applying `BIGS4a` to any `Φ_mat`
  have happly_bigs4a : ∀ {Φ_mat : (Link4D (cube4 M) → H) → ℝ} {τ₀ lam₁ : ℝ},
      Continuous Φ_mat →
      (∀ (γ : Site4D (cube4 M) → H) (V : Link4D (cube4 M) → H),
        Φ_mat (gaugeTransform4D γ V) = Φ_mat V) →
      0 ≤ τ₀ → 0 < lam₁ →
      (∀ z_v : Fin D → ℝ, (∀ i, z_v i ∈ Set.Icc (-r_sf) r_sf) →
        0 ≤ Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H z_v)) →
      (∀ x y : Fin D → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
        |Real.sqrt (τ₀ ^ 2 + lam₁ * Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H x)) -
          Real.sqrt (τ₀ ^ 2 + lam₁ * Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H y))| ≤
          (lam₁ / 2) * Real.sqrt ((1 / 2 : ℝ) *
            flatMaxwellQuadForm L β M (2 * r) 0 (x - y))) →
      (∀ {t : ℝ}, 0 ≤ t → t * lam₁ < 1 →
        (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
            (ballForestExpCubeEvent L M (2 * r) 0 r_sf).indicator
              (fun u_in ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
                  (patchBallLinks M (2 * r) 0 u_in W_ext) *
                Real.exp (t * (Φ_mat (fun e ↦
                    carrierOnto L (patchBallLinks M (2 * r) 0 u_in W_ext e)) -
                  cubeBoltzmannExpect D (-r_sf) r_sf W_pot
                    (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H x))))) u_in
            ∂(ballLinkHaar G M (2 * r) 0)) /
          ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
        Real.exp (t ^ 2 * (τ₀ ^ 2 + lam₁ * cubeBoltzmannExpect D (-r_sf) r_sf W_pot
            (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H x))) /
          (1 - t * lam₁))) ∧
      (∀ {s : ℝ}, 0 ≤ s →
        (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
            (ballForestExpCubeEvent L M (2 * r) 0 r_sf).indicator
              (fun u_in ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
                  (patchBallLinks M (2 * r) 0 u_in W_ext) *
                Real.exp ((-s) * (Φ_mat (fun e ↦
                    carrierOnto L (patchBallLinks M (2 * r) 0 u_in W_ext e)) -
                  cubeBoltzmannExpect D (-r_sf) r_sf W_pot
                    (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H x))))) u_in
            ∂(ballLinkHaar G M (2 * r) 0)) /
          ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
        Real.exp (s ^ 2 * (τ₀ ^ 2 + lam₁ * cubeBoltzmannExpect D (-r_sf) r_sf W_pot
            (fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H x))))) := by
    intro Φ_mat τ₀ lam₁ hΦ_c hΦ_inv hτ₀ hlam₁ hf_nn hu_lip
    let Φ_G : (Link4D (cube4 M) → G) → ℝ := fun U ↦ Φ_mat (fun e ↦ carrierOnto L (U e))
    have hΦ_G_c : Continuous Φ_G :=
      hΦ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
    have hΦ_G_inv : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        Φ_G (gaugeTransform4D γ U) = Φ_G U := fun γ U ↦ by
      dsimp only [Φ_G]
      have hgt : (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
          gaugeTransform4D (fun x ↦ carrierOnto L (γ x))
            (fun e ↦ carrierOnto L (U e)) := by
        funext e; unfold gaugeTransform4D; simp [map_mul, map_inv]
      rw [hgt, hΦ_inv]
    let f_pot : (Fin D → ℝ) → ℝ :=
      fun x ↦ Φ_mat (cubeVecToGroupField L M (2 * r) 0 W_ext_H x)
    have hf_pot_c : Continuous f_pot := by
      refine hΦ_c.comp (continuous_pi fun e ↦ ?_)
      unfold cubeVecToGroupField patchNonForestBallLinks
      by_cases hb : ballLinkPred M (2 * r) 0 e
      · by_cases hf : ballAxis0ForestPred M (2 * r) 0 e
        · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
        · simp only [hb, hf, ↓reduceDIte]
          exact (continuous_expEucl H hCl).comp
            ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _))
      · simp only [hb, ↓reduceDIte]; exact continuous_const
    let Q_half : (Fin D → ℝ) → ℝ :=
      fun v ↦ (1 / 2 : ℝ) * flatMaxwellQuadForm L β M (2 * r) 0 v
    have hQ_nn : ∀ v : Fin D → ℝ, 0 ≤ Q_half v := fun v ↦ by
      dsimp only [Q_half]; unfold flatMaxwellQuadForm
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hW_sc : ∀ x y : Fin D → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
        W_pot (fun i ↦ (x i + y i) / 2) ≤
          (W_pot x + W_pot y) / 2 - (1 / 8 : ℝ) * Q_half (x - y) := by
      intro x y hx hy
      have hm := hW_mid hM 0 W_ext_H ((le_max_left _ _).trans hβ_ge) hW_ext x y hx hy
      dsimp only [Q_half]
      linarith only [hm]
    obtain ⟨_, _, _, _, _, hbigs4⟩ := subThreshold_dirichlet_ball_smallField_subgamma_mgf L
    refine (hbigs4 hM β W_ext hΦ_G_c hΦ_G_inv).2 D hrsf_pos hpK_pos.le hpK_le1 hτ₀ hlam₁
      hQ_nn hW_c hf_pot_c hf_nn hW_sc hu_lip
      (ballForestExpCubeEvent L M (2 * r) 0 r_sf) fun θ ↦ Or.inr ?_
    set μ_f := cubeBoltzmannExpect D (-r_sf) r_sf W_pot f_pot
    let Ψ_θ : (Link4D (cube4 M) → H) → ℝ :=
      fun V ↦ wilsonBoltzmann4D (matrixPlaq L) β V * Real.exp (θ * (Φ_mat V - μ_f))
    have hΨ_c : Continuous Ψ_θ :=
      hwB_H_c.mul (Real.continuous_exp.comp (((hΦ_c.sub continuous_const).const_mul θ)))
    have hΨ_inv : ∀ (γ : Site4D (cube4 M) → H) (V : Link4D (cube4 M) → H),
        Ψ_θ (gaugeTransform4D γ V) = Ψ_θ V := fun γ V ↦ by
      dsimp only [Ψ_θ]; rw [hwB_H_inv, hΦ_inv]
    have hp_θ := (ballForestExpCubeEvent_pullback_eq L hM 0 W_ext hΨ_c hΨ_inv hrsf_pos hr_lt).2
    have hlhs_θ : (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
          (ballForestExpCubeEvent L M (2 * r) 0 r_sf).indicator
            (fun u_in ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (patchBallLinks M (2 * r) 0 u_in W_ext) *
              Real.exp (θ * (Φ_G (patchBallLinks M (2 * r) 0 u_in W_ext) - μ_f))) u_in
          ∂(ballLinkHaar G M (2 * r) 0)) =
        ∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
          (ballForestExpCubeEvent L M (2 * r) 0 r_sf).indicator
            (fun u_in ↦ Ψ_θ (fun e ↦ carrierOnto L (patchBallLinks M (2 * r) 0 u_in W_ext e)))
            u_in ∂(ballLinkHaar G M (2 * r) 0) := by
      congr 1; funext u_in
      by_cases hm : u_in ∈ ballForestExpCubeEvent L M (2 * r) 0 r_sf
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        dsimp only [Ψ_θ, Φ_G]; rw [hwB_onto]
      · simp [hm]
    rw [hlhs_θ, hp_θ]
    have hrhs_cube : cubeIterIntegral D (-r_sf) r_sf
          (fun x ↦ Ψ_θ (cubeVecToGroupField L M (2 * r) 0 W_ext_H x) *
            ∏ k : Fin (dynBallLinkCount M (2 * r) 0),
              haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) =
        cubeIterIntegral D (-r_sf) r_sf
          (fun x ↦ Real.exp (θ * (f_pot x - μ_f)) * Real.exp (-W_pot x)) := by
      have hc := hcube_congr (g := fun x ↦ Real.exp (θ * (f_pot x - μ_f)))
      rw [← hc]
      congr 1; funext x; dsimp only [Ψ_θ, f_pot]; ring
    rw [hrhs_cube]
    refine le_of_eq ?_
    dsimp only [p_K]
    rw [hI_ev_eq]
    unfold cubeBoltzmannExpect
    field_simp [hZ_ball_pos.ne', hZw_pos.ne']
    ring
  refine ⟨hev_meas, hpK_pos, hpK_le1,
    fun {Φ_mat τ₀ lam₁} hΦ_c hΦ_inv hτ₀ hlam₁ hf_nn hu_lip ↦
      happly_bigs4a hΦ_c hΦ_inv hτ₀ hlam₁ hf_nn hu_lip, ?_, ?_⟩
  · -- Hypothesis-free upper Bernstein bound on `1 - plaqCubeCellField`
    intro z₀ t ht0 htp
    let Φ_def : (Link4D (cube4 M) → H) → ℝ :=
      fun V ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀ V
    have hΦ_def_c : Continuous Φ_def :=
      continuous_const.sub (continuous_plaqCubeCellField hs_H z₀)
    have hΦ_def_inv : ∀ (γ : Site4D (cube4 M) → H) (V : Link4D (cube4 M) → H),
        Φ_def (gaugeTransform4D γ V) = Φ_def V := fun γ V ↦ by
      dsimp only [Φ_def]; unfold plaqCubeCellField
      have hsum : (∑ f : CubeFace4D, matrixPlaq L
            (plaquetteHolonomy4D (gaugeTransform4D γ V) (cubeShiftSite z₀ f.1.1, f.1.2))) =
          ∑ f : CubeFace4D, matrixPlaq L
            (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2)) :=
        Finset.sum_congr rfl fun f _ ↦ by
          rw [plaquetteHolonomy4D_gaugeTransform, hs_H_conj]
      rw [hsum]
    have hcell_onto : ∀ U : Link4D (cube4 M) → G,
        1 - plaqCubeCellField L.carrier.wilsonPlaq z₀ U =
          Φ_def (fun e ↦ carrierOnto L (U e)) := fun U ↦ by
      dsimp only [Φ_def]; unfold plaqCubeCellField
      have hs1_eq : L.carrier.wilsonPlaq 1 = matrixPlaq L 1 := by
        rw [wilsonPlaq_eq_matrixPlaq, map_one]
      have hsum : (∑ f : CubeFace4D, L.carrier.wilsonPlaq
            (plaquetteHolonomy4D U (cubeShiftSite z₀ f.1.1, f.1.2))) =
          ∑ f : CubeFace4D, matrixPlaq L
            (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e))
              (cubeShiftSite z₀ f.1.1, f.1.2)) :=
        Finset.sum_congr rfl fun f _ ↦ by
          rw [plaquetteHolonomy4D_carrierOnto, wilsonPlaq_eq_matrixPlaq]
      rw [hs1_eq, hsum]
    have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_two L.hrepDim)
    have hCP_pos : 0 < ballForestPoincareConst (2 * r) := by
      unfold ballForestPoincareConst; positivity
    have hlam_pos : 0 < (256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β) :=
      div_pos (by positivity) (by positivity)
    obtain ⟨hf_nn, hu_lip⟩ := cellDeficit_selfBounding_lip_cwmp L hM 0 z₀ W_ext_H hβ_pos
      hrsf_pos.le (hr10.trans (by norm_num))
    have hb := (happly_bigs4a hΦ_def_c hΦ_def_inv le_rfl hlam_pos
      (fun z_v _ ↦ hf_nn z_v) hu_lip).1 ht0 htp
    simp only [zero_pow two_ne_zero, zero_add] at hb
    simpa only [hcell_onto, Φ_def] using hb
  · -- Hypothesis-free lower sub-Gaussian bound on `1 - plaqCubeCellField`
    intro z₀ s hs0
    let Φ_def : (Link4D (cube4 M) → H) → ℝ :=
      fun V ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀ V
    have hΦ_def_c : Continuous Φ_def :=
      continuous_const.sub (continuous_plaqCubeCellField hs_H z₀)
    have hΦ_def_inv : ∀ (γ : Site4D (cube4 M) → H) (V : Link4D (cube4 M) → H),
        Φ_def (gaugeTransform4D γ V) = Φ_def V := fun γ V ↦ by
      dsimp only [Φ_def]; unfold plaqCubeCellField
      have hsum : (∑ f : CubeFace4D, matrixPlaq L
            (plaquetteHolonomy4D (gaugeTransform4D γ V) (cubeShiftSite z₀ f.1.1, f.1.2))) =
          ∑ f : CubeFace4D, matrixPlaq L
            (plaquetteHolonomy4D V (cubeShiftSite z₀ f.1.1, f.1.2)) :=
        Finset.sum_congr rfl fun f _ ↦ by
          rw [plaquetteHolonomy4D_gaugeTransform, hs_H_conj]
      rw [hsum]
    have hcell_onto : ∀ U : Link4D (cube4 M) → G,
        1 - plaqCubeCellField L.carrier.wilsonPlaq z₀ U =
          Φ_def (fun e ↦ carrierOnto L (U e)) := fun U ↦ by
      dsimp only [Φ_def]; unfold plaqCubeCellField
      have hs1_eq : L.carrier.wilsonPlaq 1 = matrixPlaq L 1 := by
        rw [wilsonPlaq_eq_matrixPlaq, map_one]
      have hsum : (∑ f : CubeFace4D, L.carrier.wilsonPlaq
            (plaquetteHolonomy4D U (cubeShiftSite z₀ f.1.1, f.1.2))) =
          ∑ f : CubeFace4D, matrixPlaq L
            (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e))
              (cubeShiftSite z₀ f.1.1, f.1.2)) :=
        Finset.sum_congr rfl fun f _ ↦ by
          rw [plaquetteHolonomy4D_carrierOnto, wilsonPlaq_eq_matrixPlaq]
      rw [hs1_eq, hsum]
    have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_two L.hrepDim)
    have hCP_pos : 0 < ballForestPoincareConst (2 * r) := by
      unfold ballForestPoincareConst; positivity
    have hlam_pos : 0 < (256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β) :=
      div_pos (by positivity) (by positivity)
    obtain ⟨hf_nn, hu_lip⟩ := cellDeficit_selfBounding_lip_cwmp L hM 0 z₀ W_ext_H hβ_pos
      hrsf_pos.le (hr10.trans (by norm_num))
    have hb := (happly_bigs4a hΦ_def_c hΦ_def_inv le_rfl hlam_pos
      (fun z_v _ ↦ hf_nn z_v) hu_lip).2 hs0
    simp only [zero_pow two_ne_zero, zero_add] at hb
    simpa only [hcell_onto, Φ_def] using hb

/-- **CWMP2b (`all20_dirichlet_ball_smallField_subgamma_mgf`):**
    Instantiation of `CWMP1` and `CWMP2a` across **all `20` compact connected simple Lie
    families** (`CompactSimpleGaugeFamily`), furnishing `(G_F, L_F)` with
    `L_F.quotientDatum = tag.toCentralQuotientDatum`, curved Haar-Jacobian midpoint convexity
    modulus `0 < killingRatio L_F / 384`, and completely hypothesis-free Dirichlet-ball
    small-field sub-Gamma MGF bounds on `1 - plaqCubeCellField`. -/
theorem all20_dirichlet_ball_smallField_subgamma_mgf (tag : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F),
      L_F.quotientDatum = tag.toCentralQuotientDatum ∧
      0 < killingRatio L_F / 384 ∧
      (∀ (r : ℕ) {c_0 : ℝ}, 0 < c_0 →
        ∃ β_0 : ℝ, 0 < β_0 ∧
          ∀ {M : ℕ} [NeZero M], 2 * (2 * r) + 2 < M →
          ∀ {β : ℝ}, β_0 ≤ β →
            0 < (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G_F,
                  (ballForestExpCubeEvent L_F M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                    (fun u_in ↦ wilsonBoltzmann4D L_F.carrier.wilsonPlaq β
                      (patchBallLinks M (2 * r) 0 u_in 1)) u_in
                  ∂(ballLinkHaar G_F M (2 * r) 0)) /
                ballCondPartition G_F L_F.carrier.wilsonPlaq β M (2 * r) 0 1 ∧
            ∀ (z₀ : Site4D (cube4 M)) {t : ℝ}, 0 ≤ t →
              t * ((256 * ballForestPoincareConst (2 * r)) /
                ((L_F.repDim : ℝ) * β)) < 1 →
              (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G_F,
                  (ballForestExpCubeEvent L_F M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                    (fun u_in ↦
                      wilsonBoltzmann4D L_F.carrier.wilsonPlaq β
                        (patchBallLinks M (2 * r) 0 u_in 1) *
                      Real.exp (t * ((1 - plaqCubeCellField L_F.carrier.wilsonPlaq z₀
                          (patchBallLinks M (2 * r) 0 u_in 1)) -
                        cubeBoltzmannExpect
                          (dynBallLinkCount M (2 * r) 0 *
                            lieDimSubgroup (carrierRange L_F)
                              (isClosed_carrierRange L_F))
                          (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                          (curvedBallCubeNegLogDensity L_F β M (2 * r) 0 1)
                          (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L_F) z₀
                            (cubeVecToGroupField L_F M (2 * r) 0 1 x))))) u_in
                  ∂(ballLinkHaar G_F M (2 * r) 0)) /
                ballCondPartition G_F L_F.carrier.wilsonPlaq β M (2 * r) 0 1 ≤
              Real.exp (t ^ 2 *
                (((256 * ballForestPoincareConst (2 * r)) /
                  ((L_F.repDim : ℝ) * β)) *
                  cubeBoltzmannExpect
                    (dynBallLinkCount M (2 * r) 0 *
                      lieDimSubgroup (carrierRange L_F) (isClosed_carrierRange L_F))
                    (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                    (curvedBallCubeNegLogDensity L_F β M (2 * r) 0 1)
                    (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L_F) z₀
                      (cubeVecToGroupField L_F M (2 * r) 0 1 x))) /
                (1 - t * ((256 * ballForestPoincareConst (2 * r)) /
                  ((L_F.repDim : ℝ) * β))))) := by
  obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, _FC_F, _, _, _,
      _, _, _, _, _, _, _, _, hq, _⟩ :=
    all20_ymExpect4D_faithful_closedLoop_gauge_inv tag
  let _ := i1; let _ := i2; let _ := i3; let _ := i4
  let _ := i5; let _ := i6; let _ := i7; let _ := i8
  refine ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hq,
    div_pos (killingRatio_pos L_F) (by norm_num), fun r {c_0} hc_0 ↦ ?_⟩
  obtain ⟨β_0, hβ_0_pos, hcwmp2⟩ :=
    (dirichlet_ball_smallField_subgamma_mgf_unconditional L_F).2 r hc_0
  refine ⟨β_0, hβ_0_pos, fun {M} _ hM {β} hβ_ge ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ_0_pos hβ_ge
  have h1_ext : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e →
      frobNorm ((carrierOnto L_F ((1 : Link4D (cube4 M) → G_F) e)).1.1 - 1) ≤
        2 * (c_0 / Real.sqrt β) := fun _ _ ↦ by
    change frobNorm ((carrierOnto L_F 1).1.1 - 1) ≤ _
    rw [map_one]
    have h0 : ((1 : carrierRange L_F).1.1 - 1) = 0 := sub_self 1
    rw [h0, frobNorm_zero]; positivity
  have h1_onto : (fun e : Link4D (cube4 M) ↦
      carrierOnto L_F ((1 : Link4D (cube4 M) → G_F) e)) = 1 := by
    funext _; exact map_one (carrierOnto L_F)
  obtain ⟨_, hpK_pos, _, _, hup, _⟩ := hcwmp2 hM 1 hβ_ge h1_ext
  rw [h1_onto] at hup
  exact ⟨hpK_pos, hup⟩

/-- Translated exponential group configuration `Link4D (cube4 M) → carrierRange L` around an
    arbitrary non-comb interior background `u_bg` (`1` on `ballAxis0ForestPred`, `W_ext`
    outside `ballLinkPred`). -/
def translatedCubeVecToGroupField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (u_bg : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} →
      carrierRange L)
    (W_ext : Link4D (cube4 M) → carrierRange L)
    (x : Fin (dynBallLinkCount M R z *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) :
    Link4D (cube4 M) → carrierRange L :=
  patchNonForestBallLinks M R z
    (fun w ↦ u_bg w * expEucl (carrierRange L) (isClosed_carrierRange L)
      (WithLp.toLp 2 (coordBlockSlice x ((dynBallLinkEquiv M R z).symm w))))
    W_ext

/-- Globally continuous curved + Haar negative log-density on `Fin (K * m) → ℝ` around a
    non-comb interior background `u_bg` (with `haarExpJacobian` centered at `0` by `BIGS2`). -/
def translatedCurvedBallCubeNegLogDensity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (M R : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    (u_bg : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} →
      carrierRange L)
    (W_ext : Link4D (cube4 M) → carrierRange L)
    (x : Fin (dynBallLinkCount M R z *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) : ℝ :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  (-wilsonAction4D (matrixPlaq L) β
      (translatedCubeVecToGroupField L M R z u_bg W_ext x)) -
    ∑ k : Fin (dynBallLinkCount M R z),
      Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))

/-- Translated small-field cube event on the gauge-fixed non-comb interior links
    `{u_dyn | ∀ w, carrierOnto L (u_dyn w) ∈ (u_bg w * ·) '' expCubeSet H hCl r_sf}`. -/
def translatedNonForestExpCubeEvent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M R : ℕ) (z : Site4D (cube4 M))
    (u_bg : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} →
      carrierRange L)
    (r_sf : ℝ) :
    Set ({e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} → G) :=
  {u_dyn | ∀ w, carrierOnto L (u_dyn w) ∈
    (fun g ↦ u_bg w * g) '' expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf}

private lemma cellDeficit_selfBounding_lip_translated_cwmp {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M R : ℕ} [NeZero M]
    (hM : 2 * R + 2 < M) (z z₀ : Site4D (cube4 M))
    (u_bg : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} →
      carrierRange L)
    (W_ext : Link4D (cube4 M) → carrierRange L) {β r_sf : ℝ}
    (hβ : 0 < β) (hrsf : 0 ≤ r_sf)
    (hrm4 : Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
      r_sf ≤ 1 / 4) :
    (∀ x : Fin (dynBallLinkCount M R z *
        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
      0 ≤ 1 - plaqCubeCellField (matrixPlaq L) z₀
        (translatedCubeVecToGroupField L M R z u_bg W_ext x)) ∧
    (∀ x y : Fin (dynBallLinkCount M R z *
        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |Real.sqrt (0 ^ 2 +
          ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
            (1 - plaqCubeCellField (matrixPlaq L) z₀
              (translatedCubeVecToGroupField L M R z u_bg W_ext x))) -
        Real.sqrt (0 ^ 2 +
          ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
            (1 - plaqCubeCellField (matrixPlaq L) z₀
              (translatedCubeVecToGroupField L M R z u_bg W_ext y)))| ≤
        (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) / 2) *
          Real.sqrt ((1 / 2 : ℝ) * flatMaxwellQuadForm L β M R z (x - y))) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let K := dynBallLinkCount M R z
  obtain ⟨hnn_def, hlip_base⟩ :=
    cellDeficit_lip_of_link_lip_cwmp (R := R) L (by omega) z₀ hβ
  refine ⟨fun x ↦ hnn_def _, fun x y hx hy ↦ ?_⟩
  have hlink_lip : ∀ e : Link4D (cube4 M),
      frobNorm ((translatedCubeVecToGroupField L M R z u_bg W_ext x e).1.1 -
          (translatedCubeVecToGroupField L M R z u_bg W_ext y e).1.1) ≤
        2 * frobNorm (cubeVecToLieField L M R z (x - y) e) := fun e ↦ by
    unfold translatedCubeVecToGroupField patchNonForestBallLinks cubeVecToLieField
    by_cases hb : ballLinkPred M R z e
    · by_cases hf : ballAxis0ForestPred M R z e
      · simp only [hb, hf, ↓reduceDIte, sub_self, frobNorm_zero, mul_zero, le_rfl]
      · simp only [hb, hf, ↓reduceDIte]
        set w : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} :=
          ⟨⟨e, hb⟩, hf⟩
        set k := (dynBallLinkEquiv M R z).symm w
        set Xk := (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1
        set Yk := (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice y k))).1
        have hmul_u : ((u_bg w * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1.1 -
              (u_bg w * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice y k))).1.1) =
            (u_bg w).1.1 * ((expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1.1 -
              (expEucl H hCl (WithLp.toLp 2 (coordBlockSlice y k))).1.1) := by
          change (u_bg w).1.1 * _ - (u_bg w).1.1 * _ = _
          rw [Matrix.mul_sub]
        rw [hmul_u, frobNorm_unitary_mul_left (u_bg w).1]
        have hsub_k : (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice (x - y) k))).1 =
            Xk - Yk := by
          have hsl : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
              WithLp.toLp 2 (coordBlockSlice x k) -
                WithLp.toLp 2 (coordBlockSlice y k) := by ext i; rfl
          rw [hsl, map_sub]; rfl
        rw [hsub_k]
        have hnorm_v : ∀ {v : Fin (K * m) → ℝ},
            (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
            frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤ 1 / 4 :=
          fun {v} hv ↦ by
            rw [frobNorm_chartToLie]
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
                (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
              calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
                  = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
                    Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
                _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    have hvi : coordBlockSlice v k i ∈ Set.Icc (-r_sf) r_sf := hv _
                    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hvi) 2
                _ = (m : ℝ) * r_sf ^ 2 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2.trans hrm4
        exact frobNorm_exp_sub_exp_le (by linarith only [hnorm_v hx, hnorm_v hy])
    · simp only [hb, ↓reduceDIte, sub_self, frobNorm_zero, mul_zero, le_rfl]
  have hpoinc : (∑ e : Link4D (cube4 M),
        frobNorm (cubeVecToLieField L M R z (x - y) e) ^ 2) ≤
      ballForestPoincareConst R * (2 / β) *
        flatMaxwellQuadForm L β M R z (x - y) := by
    have hp := nonForest_ball_poincare_le hM z (cubeVecToLieField L M R z (x - y))
      (fun e hb ↦ by unfold cubeVecToLieField; simp only [hb, ↓reduceDIte])
      (fun e hf ↦ by
        unfold cubeVecToLieField
        by_cases hb : ballLinkPred M R z e <;> simp only [hb, hf, ↓reduceDIte])
    unfold flatMaxwellQuadForm
    have hsc : ∀ A : ℝ,
        ballForestPoincareConst R * (2 / β) * ((β / 2) * A) =
          ballForestPoincareConst R * A := fun A ↦ by
      field_simp [hβ.ne']
    rw [hsc]; exact hp
  exact hlip_base _ _ _ _ hlink_lip hpoinc

private lemma ballCondPartition_eq_nonForest_cwmp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M) (z : Site4D (cube4 M))
    (β : ℝ) (W_ext : Link4D (cube4 M) → G) :
    ballCondPartition G L.carrier.wilsonPlaq β M R z W_ext =
      ∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
            ¬ ballAxis0ForestPred M R z e.1} → G,
        wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (patchNonForestBallLinks M R z u_dyn W_ext)
        ∂(Measure.pi fun _ ↦ probHaar G) := by
      let DynT := {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1}
      let μ_dyn : Measure (DynT → G) := Measure.pi fun _ ↦ probHaar G
      have : IsProbabilityMeasure μ_dyn := by unfold μ_dyn; infer_instance
      have hs_G : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
      have hs_G_conj : ∀ g h : G,
          L.carrier.wilsonPlaq (g * h * g⁻¹) = L.carrier.wilsonPlaq h :=
        fun g h ↦ charPlaq_conj G L.carrier.rep g h
      unfold ballCondPartition
      obtain ⟨hg_ext, hg_dep, hg_fix⟩ := ballInteriorForestGauge_props_cwmp (G := G) hM z
      let P_for : Subtype (ballLinkPred M R z) → Prop :=
        fun e ↦ ballAxis0ForestPred M R z e.1
      let μ_tr : Measure (Subtype P_for → G) := Measure.pi fun _ ↦ probHaar G
      have : IsProbabilityMeasure μ_tr := by unfold μ_tr; infer_instance
      let me := MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Subtype (ballLinkPred M R z) ↦ G) P_for
      have hmp_split : MeasurePreserving me.symm (μ_tr.prod μ_dyn)
          (ballLinkHaar G M R z) := by
        unfold ballLinkHaar
        exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (fun _ : Subtype (ballLinkPred M R z) ↦ probHaar G) P_for).symm
      have hcont_symm : Continuous me.symm := by
        refine continuous_pi fun e ↦ ?_
        by_cases hp : P_for e
        · have heq : (fun p : (Subtype P_for → G) × (DynT → G) ↦ me.symm p e) =
              fun p ↦ p.1 ⟨e, hp⟩ := by
            funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
          rw [heq]; exact (continuous_apply (⟨e, hp⟩ : Subtype P_for)).comp continuous_fst
        · have heq : (fun p : (Subtype P_for → G) × (DynT → G) ↦ me.symm p e) =
              fun p ↦ p.2 ⟨e, hp⟩ := by
            funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
          rw [heq]; exact (continuous_apply (⟨e, hp⟩ : DynT)).comp continuous_snd
      have hpatch_c : Continuous (fun u_in : Subtype (ballLinkPred M R z) → G ↦
          patchBallLinks M R z u_in W_ext) := by
        refine continuous_pi fun e ↦ ?_
        unfold patchBallLinks
        by_cases hb : ballLinkPred M R z e
        · simp only [hb, ↓reduceDIte]; exact continuous_apply _
        · simp only [hb, ↓reduceDIte]; exact continuous_const
      conv_lhs =>
        rw [← hmp_split.map_eq, me.symm.measurableEmbedding.integral_map]
      have hint_prod : Integrable (fun p : (Subtype P_for → G) × (DynT → G) ↦
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (patchBallLinks M R z (me.symm p) W_ext)) (μ_tr.prod μ_dyn) :=
        (((continuous_wilsonBoltzmann4D G hs_G β).comp hpatch_c).comp
          hcont_symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_prod _ hint_prod]
      have hslice : ∀ u_tr : Subtype P_for → G,
          (∫ u_dyn, wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext) ∂μ_dyn) =
            ∫ u_dyn, wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (patchNonForestBallLinks M R z u_dyn W_ext) ∂μ_dyn := fun u_tr ↦ by
        let U_tr0 : Link4D (cube4 M) → G :=
          patchBallLinks M R z (me.symm (u_tr, fun _ ↦ 1)) W_ext
        let γ₀ : Site4D (cube4 M) → G := ballInteriorForestGauge M R z U_tr0
        let φ_dyn : (DynT → G) → (DynT → G) :=
          fun u_dyn w ↦ γ₀ w.1.1.1 * u_dyn w * (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹
        have hφ_mp : MeasurePreserving φ_dyn μ_dyn μ_dyn := by
          have hφ_c : Continuous φ_dyn :=
            continuous_pi fun w ↦ (continuous_const.mul (continuous_apply w)).mul
              continuous_const
          refine ⟨hφ_c.measurable, ?_⟩
          unfold μ_dyn; symm
          refine Measure.pi_eq fun s_set hs_set ↦ ?_
          rw [Measure.map_apply hφ_c.measurable (MeasurableSet.univ_pi hs_set)]
          have hpre : φ_dyn ⁻¹' (Set.univ.pi s_set) =
              Set.univ.pi (fun w ↦ (fun u : G ↦ γ₀ w.1.1.1 * u *
                (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹) ⁻¹' (s_set w)) := by
            ext u_dyn
            exact ⟨fun h w hw ↦ h w hw, fun h w hw ↦ h w hw⟩
          rw [hpre, Measure.pi_pi]
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          exact (measurePreserving_bilateral_mul G (γ₀ w.1.1.1)
            (γ₀ (shiftSite4D w.1.1.1 w.1.1.2))⁻¹).measure_preimage
              (hs_set w).nullMeasurableSet
        have hid_pt : ∀ u_dyn : DynT → G,
            gaugeTransform4D γ₀ (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext) =
              patchNonForestBallLinks M R z (φ_dyn u_dyn) W_ext := fun u_dyn ↦ by
          have hγ_eq : ballInteriorForestGauge M R z
              (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext) = γ₀ :=
            hg_dep fun e he_for ↦ by
              have hb : ballLinkPred M R z e := he_for.2.1
              have hp : P_for ⟨e, hb⟩ := he_for
              unfold U_tr0 patchBallLinks
              simp only [hb, ↓reduceDIte]
              change me.symm (u_tr, u_dyn) ⟨e, hb⟩ = me.symm (u_tr, fun _ ↦ 1) ⟨e, hb⟩
              simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hp]
          funext e
          by_cases hb : ballLinkPred M R z e
          · by_cases hf : ballAxis0ForestPred M R z e
            · have hfix := hg_fix (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext) e hf
              unfold ballForestGaugeSlice at hfix
              rw [hγ_eq] at hfix; rw [hfix]
              unfold patchNonForestBallLinks; simp [hb, hf]
            · unfold patchNonForestBallLinks gaugeTransform4D patchBallLinks
              simp only [hb, hf, ↓reduceDIte]
              have hnp : ¬ P_for ⟨e, hb⟩ := hf
              have hsymm : me.symm (u_tr, u_dyn) ⟨e, hb⟩ = u_dyn ⟨⟨e, hb⟩, hnp⟩ := by
                simp [me, MeasurableEquiv.piEquivPiSubtypeProd, hnp]
              rw [hsymm]
          · unfold gaugeTransform4D patchBallLinks patchNonForestBallLinks
            simp only [hb, ↓reduceDIte]
            have h1 : γ₀ e.1 = 1 := hg_ext U_tr0 e.1 fun hint ↦ hb (hint.1 e.2)
            have h2 : γ₀ (shiftSite4D e.1 e.2) = 1 := hg_ext U_tr0 _ fun hint ↦ by
              have hbwd := hint.2 e.2
              have hun : unshiftSite4D (shiftSite4D e.1 e.2) e.2 = e.1 := by
                funext ρ; unfold unshiftSite4D shiftSite4D
                by_cases h : ρ = e.2
                · subst h; simp
                · simp [h]
              rw [hun] at hbwd; exact hb hbwd
            rw [h1, h2]; group
        have hwB_nf_c : Continuous (fun u_dyn : DynT → G ↦
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (patchNonForestBallLinks M R z u_dyn W_ext)) := by
          refine (continuous_wilsonBoltzmann4D G hs_G β).comp (continuous_pi fun e ↦ ?_)
          unfold patchNonForestBallLinks
          by_cases hb : ballLinkPred M R z e
          · by_cases hf : ballAxis0ForestPred M R z e
            · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
            · simp only [hb, hf, ↓reduceDIte]; exact continuous_apply _
          · simp only [hb, ↓reduceDIte]; exact continuous_const
        have hpt_eq : ∀ u_dyn : DynT → G,
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (patchBallLinks M R z (me.symm (u_tr, u_dyn)) W_ext) =
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (patchNonForestBallLinks M R z (φ_dyn u_dyn) W_ext) := fun u_dyn ↦ by
          rw [← wilsonBoltzmann4D_gauge_invariant L.carrier.wilsonPlaq hs_G_conj β γ₀,
            hid_pt u_dyn]
        simp_rw [hpt_eq]
        have hsm : AEStronglyMeasurable
            (fun u_dyn ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (patchNonForestBallLinks M R z u_dyn W_ext))
            (Measure.map φ_dyn μ_dyn) := by
          rw [hφ_mp.map_eq]; exact hwB_nf_c.aestronglyMeasurable
        have hmap := integral_map hφ_mp.measurable.aemeasurable hsm
        rw [hφ_mp.map_eq] at hmap
        exact hmap.symm
      simp_rw [hslice]
      rw [integral_const, probReal_univ, one_smul]

private lemma nonForest_translatedCube_core_cwmp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M R : ℕ} [NeZero M] (hM : 2 * R + 2 < M) (z : Site4D (cube4 M))
    {β r_sf : ℝ} (hβ_pos : 0 < β) (hrsf_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
      r_sf < haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (u_bg : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} →
      carrierRange L)
    (W_ext : Link4D (cube4 M) → G)
    (hW_mid_bg : ∀ x y : Fin (dynBallLinkCount M R z *
        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      translatedCurvedBallCubeNegLogDensity L β M R z u_bg
          (fun e ↦ carrierOnto L (W_ext e)) (fun i ↦ (x i + y i) / 2) ≤
        (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
            (fun e ↦ carrierOnto L (W_ext e)) x +
          translatedCurvedBallCubeNegLogDensity L β M R z u_bg
            (fun e ↦ carrierOnto L (W_ext e)) y) / 2 -
          (1 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y)) :
    MeasurableSet (translatedNonForestExpCubeEvent L M R z u_bg r_sf) ∧
    ballCondPartition G L.carrier.wilsonPlaq β M R z W_ext =
      (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
            ¬ ballAxis0ForestPred M R z e.1} → G,
        wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (patchNonForestBallLinks M R z u_dyn W_ext)
        ∂(Measure.pi fun _ ↦ probHaar G)) ∧
    (∀ (z₀ : Site4D (cube4 M)) {t : ℝ}, 0 ≤ t →
      t * ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) < 1 →
      (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
            ¬ ballAxis0ForestPred M R z e.1} → G,
          (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
            (fun u_dyn ↦
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (patchNonForestBallLinks M R z u_dyn W_ext) *
              Real.exp (t * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                  (patchNonForestBallLinks M R z u_dyn W_ext)) -
                cubeBoltzmannExpect
                  (dynBallLinkCount M R z *
                    lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                  (-r_sf) r_sf
                  (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
                    (fun e ↦ carrierOnto L (W_ext e)))
                  (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                    (translatedCubeVecToGroupField L M R z u_bg
                      (fun e ↦ carrierOnto L (W_ext e)) x))))) u_dyn
          ∂(Measure.pi fun _ ↦ probHaar G)) /
        (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
              ¬ ballAxis0ForestPred M R z e.1} → G,
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (patchNonForestBallLinks M R z u_dyn W_ext)
          ∂(Measure.pi fun _ ↦ probHaar G)) ≤
      Real.exp (t ^ 2 *
        (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
          cubeBoltzmannExpect
            (dynBallLinkCount M R z *
              lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
            (-r_sf) r_sf
            (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
              (fun e ↦ carrierOnto L (W_ext e)))
            (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
              (translatedCubeVecToGroupField L M R z u_bg
                (fun e ↦ carrierOnto L (W_ext e)) x))) /
        (1 - t * ((256 * ballForestPoincareConst R) /
          ((L.repDim : ℝ) * β))))) ∧
    (∀ (z₀ : Site4D (cube4 M)) {s : ℝ}, 0 ≤ s →
      (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
            ¬ ballAxis0ForestPred M R z e.1} → G,
          (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
            (fun u_dyn ↦
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (patchNonForestBallLinks M R z u_dyn W_ext) *
              Real.exp ((-s) * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                  (patchNonForestBallLinks M R z u_dyn W_ext)) -
                cubeBoltzmannExpect
                  (dynBallLinkCount M R z *
                    lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                  (-r_sf) r_sf
                  (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
                    (fun e ↦ carrierOnto L (W_ext e)))
                  (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                    (translatedCubeVecToGroupField L M R z u_bg
                      (fun e ↦ carrierOnto L (W_ext e)) x))))) u_dyn
          ∂(Measure.pi fun _ ↦ probHaar G)) /
        (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
              ¬ ballAxis0ForestPred M R z e.1} → G,
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (patchNonForestBallLinks M R z u_dyn W_ext)
          ∂(Measure.pi fun _ ↦ probHaar G)) ≤
      Real.exp (s ^ 2 *
        (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
          cubeBoltzmannExpect
            (dynBallLinkCount M R z *
              lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
            (-r_sf) r_sf
            (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
              (fun e ↦ carrierOnto L (W_ext e)))
            (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
              (translatedCubeVecToGroupField L M R z u_bg
                (fun e ↦ carrierOnto L (W_ext e)) x))))) := by
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let m := lieDimSubgroup H hCl
    let K := dynBallLinkCount M R z
    let D := K * m
    let DynT := {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1}
    let μ_dyn : Measure (DynT → G) := Measure.pi fun _ ↦ probHaar G
    have : IsProbabilityMeasure μ_dyn := by unfold μ_dyn; infer_instance
    set W_ext_H : Link4D (cube4 M) → H := fun e ↦ carrierOnto L (W_ext e)
    set W_bg := translatedCurvedBallCubeNegLogDensity L β M R z u_bg W_ext_H
    have hr10 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 10 :=
      hr_lt.le.trans (haarChartRadius_le_tenth H hCl)
    have hs_G : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
    have hs_H : Continuous (matrixPlaq L) := continuous_matrixPlaq L
    have hwB_H_c : Continuous
        (wilsonBoltzmann4D (matrixPlaq L) β : (Link4D (cube4 M) → H) → ℝ) :=
      continuous_wilsonBoltzmann4D H hs_H β
    have hwB_onto : ∀ U : Link4D (cube4 M) → G,
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U =
          wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U e)) := fun U ↦ by
      unfold wilsonBoltzmann4D wilsonAction4D
      congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [plaquetteHolonomy4D_carrierOnto, wilsonPlaq_eq_matrixPlaq]
    have hZ_eq := ballCondPartition_eq_nonForest_cwmp L hM z β W_ext
    set Z_nf : ℝ := ∫ u_dyn : DynT → G,
      wilsonBoltzmann4D L.carrier.wilsonPlaq β
        (patchNonForestBallLinks M R z u_dyn W_ext) ∂μ_dyn
    have hZ_nf_pos : 0 < Z_nf := by
      rw [← hZ_eq]; exact ballCondPartition_pos G hs_G β M R z W_ext
    -- Step 2: Measurability of `translatedNonForestExpCubeEvent` & `BIGS2` pullback
    have hS_closed : IsClosed (expCubeSet H hCl r_sf) := by
      let C_pi : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-r_sf) r_sf
      have hpi_c : IsCompact C_pi := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have himg : {x : EuclideanSpace ℝ (Fin m) |
            ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf} =
          (EuclideanSpace.equiv (Fin m) ℝ).symm '' C_pi := by
        ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩,
          fun ⟨y, hy, heq⟩ i ↦ heq ▸ hy i (Set.mem_univ i)⟩
      have hC_comp := hpi_c.image (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous
      rw [← himg] at hC_comp
      exact (hC_comp.image (continuous_expEucl H hCl)).isClosed
    have hev_meas : MeasurableSet (translatedNonForestExpCubeEvent L M R z u_bg r_sf) := by
      have heq : translatedNonForestExpCubeEvent L M R z u_bg r_sf =
          Set.univ.pi fun w : DynT ↦ (carrierOnto L) ⁻¹'
            ((fun g : H ↦ u_bg w * g) '' expCubeSet H hCl r_sf) := by
        ext u_dyn
        exact ⟨fun h w _ ↦ h w, fun h w ↦ h w (Set.mem_univ w)⟩
      rw [heq]
      refine MeasurableSet.univ_pi fun w ↦ ?_
      have hmul_cl : IsClosed ((fun g : H ↦ u_bg w * g) '' expCubeSet H hCl r_sf) :=
        (hS_closed.isCompact.image (continuous_const.mul continuous_id)).isClosed
      exact hmul_cl.measurableSet.preimage (continuous_carrierOnto L).measurable
    have hW_bg_c : Continuous W_bg := by
      dsimp only [W_bg]; unfold translatedCurvedBallCubeNegLogDensity
      have hgrp_c : Continuous (translatedCubeVecToGroupField L M R z u_bg W_ext_H) := by
        refine continuous_pi fun e ↦ ?_
        unfold translatedCubeVecToGroupField patchNonForestBallLinks
        by_cases hb : ballLinkPred M R z e
        · by_cases hf : ballAxis0ForestPred M R z e
          · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
          · simp only [hb, hf, ↓reduceDIte]
            exact continuous_const.mul ((continuous_expEucl H hCl).comp
              ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
                (continuous_pi fun _ ↦ continuous_apply _)))
        · simp only [hb, ↓reduceDIte]; exact continuous_const
      have hw_c : Continuous (fun x : Fin D → ℝ ↦
          wilsonAction4D (matrixPlaq L) β
            (translatedCubeVecToGroupField L M R z u_bg W_ext_H x)) := by
        unfold wilsonAction4D
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
          hs_H.comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))
      have hsum_c : Continuous (fun x : Fin D → ℝ ↦ ∑ k : Fin K,
          Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice x k)))))) := by
        refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
        have hj_c : Continuous (fun x : Fin D → ℝ ↦
            haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) :=
          (continuous_jacEucl H hCl).comp
            ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _))
        exact (continuous_const.max hj_c).log fun _ ↦
          (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne'
      exact hw_c.neg.sub hsum_c
    have hW_bg_eq : ∀ {x : Fin D → ℝ}, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
        Real.exp (-W_bg x) =
          wilsonBoltzmann4D (matrixPlaq L) β
            (translatedCubeVecToGroupField L M R z u_bg W_ext_H x) *
          ∏ k : Fin K,
            haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))) := by
      intro x hx
      have hnorm_k : ∀ k : Fin K,
          frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1 ≤ 1 / 10 :=
        fun k ↦ by
          rw [frobNorm_chartToLie]
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice x k)‖ ^ 2 ≤
              (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            calc ∑ i : Fin m, (coordBlockSlice x k i) ^ 2
                = ∑ i : Fin m, |coordBlockSlice x k i| ^ 2 :=
                  Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
              _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have hxi : coordBlockSlice x k i ∈ Set.Icc (-r_sf) r_sf := hx _
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hxi) 2
              _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          exact (abs_le_of_sq_le_sq' hsq
            (mul_nonneg (Real.sqrt_nonneg _) hrsf_pos.le)).2.trans hr10
      have hsum_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) =
          ∑ k : Fin K, Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_k k))]
      dsimp only [W_bg]; unfold translatedCurvedBallCubeNegLogDensity wilsonBoltzmann4D
      dsimp only
      rw [hsum_eq, neg_sub, sub_neg_eq_add, add_comm, Real.exp_add, Real.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun k _ ↦
        Real.exp_log (haarExpJacobian_pos (hnorm_k k))
    let ψ_onto : (DynT → G) → (Fin K → H) :=
      fun u_dyn k ↦ carrierOnto L (u_dyn (dynBallLinkEquiv M R z k))
    have hψ_mp : MeasurePreserving ψ_onto μ_dyn (Measure.pi fun _ : Fin K ↦ probHaar H) := by
      let ψ_1 : (DynT → G) → (DynT → H) := fun u_dyn w ↦ carrierOnto L (u_dyn w)
      have hmp1 : MeasurePreserving ψ_1 μ_dyn (Measure.pi fun _ : DynT ↦ probHaar H) :=
        MeasureTheory.measurePreserving_pi _ _ fun _ ↦
          ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
      let me_k := MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ H) (dynBallLinkEquiv M R z).symm
      have hmp2 : MeasurePreserving me_k (Measure.pi fun _ : DynT ↦ probHaar H)
          (Measure.pi fun _ : Fin K ↦ probHaar H) :=
        MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : Fin K ↦ probHaar H) (dynBallLinkEquiv M R z).symm
      have hcomp_eq : me_k ∘ ψ_1 = ψ_onto := by
        funext u_dyn k
        change (me_k (ψ_1 u_dyn)) k = carrierOnto L (u_dyn (dynBallLinkEquiv M R z k))
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin K ↦ H)
          (dynBallLinkEquiv M R z).symm (ψ_1 u_dyn) (dynBallLinkEquiv M R z k)
        rwa [(dynBallLinkEquiv M R z).symm_apply_apply] at h
      simpa [hcomp_eq] using hmp2.comp hmp1
    have hpull_bg : ∀ {Ψ_mat : (Link4D (cube4 M) → H) → ℝ}, Continuous Ψ_mat →
        (∫ u_dyn : DynT → G,
            (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
              (fun u_dyn ↦ Ψ_mat (fun e ↦
                carrierOnto L (patchNonForestBallLinks M R z u_dyn W_ext e))) u_dyn
            ∂μ_dyn) =
          (haarChartConst H hCl) ^ K *
            cubeIterIntegral D (-r_sf) r_sf
              (fun x ↦ Ψ_mat (translatedCubeVecToGroupField L M R z u_bg W_ext_H x) *
                ∏ k : Fin K,
                  haarExpJacobian (chartToLie H hCl
                    (WithLp.toLp 2 (coordBlockSlice x k)))) := by
      intro Ψ_mat hΨ_c
      let F_K : (Fin K → H) → ℝ := fun u ↦
        Ψ_mat (patchNonForestBallLinks M R z
          (fun w ↦ u ((dynBallLinkEquiv M R z).symm w)) W_ext_H)
      have hF_K_c : Continuous F_K := by
        refine hΨ_c.comp (continuous_pi fun e ↦ ?_)
        unfold patchNonForestBallLinks
        by_cases hb : ballLinkPred M R z e
        · by_cases hf : ballAxis0ForestPred M R z e
          · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
          · simp only [hb, hf, ↓reduceDIte]; exact continuous_apply _
        · simp only [hb, ↓reduceDIte]; exact continuous_const
      let S_K : Set (Fin K → H) :=
        {u : Fin K → H | ∀ k : Fin K,
          u k ∈ (fun g : H ↦ u_bg (dynBallLinkEquiv M R z k) * g) '' expCubeSet H hCl r_sf}
      have hbigs2 := finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K
        (fun k : Fin K ↦ u_bg (dynBallLinkEquiv M R z k)) hF_K_c hrsf_pos hr_lt
      have hind_eq : (fun u_dyn : DynT → G ↦
            (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
              (fun u_dyn ↦ Ψ_mat (fun e ↦
                carrierOnto L (patchNonForestBallLinks M R z u_dyn W_ext e))) u_dyn) =
          fun u_dyn ↦ S_K.indicator F_K (ψ_onto u_dyn) := by
        funext u_dyn
        have hmem_k : u_dyn ∈ translatedNonForestExpCubeEvent L M R z u_bg r_sf ↔
            ψ_onto u_dyn ∈ S_K := by
          constructor
          · intro hu k; exact hu (dynBallLinkEquiv M R z k)
          · intro hk w
            have hw := hk ((dynBallLinkEquiv M R z).symm w)
            change carrierOnto L (u_dyn _) ∈
              (fun g ↦ u_bg _ * g) '' expCubeSet H hCl r_sf at hw
            rwa [(dynBallLinkEquiv M R z).apply_symm_apply] at hw
        have hF_eq : Ψ_mat (fun e ↦
              carrierOnto L (patchNonForestBallLinks M R z u_dyn W_ext e)) =
            F_K (ψ_onto u_dyn) := by
          dsimp only [F_K, ψ_onto]
          congr 1; funext e
          unfold patchNonForestBallLinks
          by_cases hb : ballLinkPred M R z e
          · by_cases hf : ballAxis0ForestPred M R z e
            · simp [hb, hf]
            · simp only [hb, hf, ↓reduceDIte]
              rw [(dynBallLinkEquiv M R z).apply_symm_apply]
          · simp [hb, W_ext_H]
        by_cases hm : ψ_onto u_dyn ∈ S_K
        · rw [Set.indicator_of_mem (hmem_k.mpr hm), Set.indicator_of_mem hm, hF_eq]
        · rw [Set.indicator_of_notMem (mt hmem_k.mp hm), Set.indicator_of_notMem hm]
      have hSK_aesm : AEStronglyMeasurable (S_K.indicator F_K)
          (Measure.map ψ_onto μ_dyn) := by
        rw [hψ_mp.map_eq]
        exact (hF_K_c.measurable.indicator hbigs2.1).aestronglyMeasurable
      have hψ_int := integral_map hψ_mp.measurable.aemeasurable hSK_aesm
      rw [hψ_mp.map_eq] at hψ_int
      rw [hind_eq, ← hψ_int, integral_indicator hbigs2.1, hbigs2.2]
      congr 2; funext x; congr 1
      dsimp only [F_K]
      congr 1; funext e
      unfold translatedCubeVecToGroupField patchNonForestBallLinks
      by_cases hb : ballLinkPred M R z e
      · by_cases hf : ballAxis0ForestPred M R z e
        · simp [hb, hf]
        · simp only [hb, hf, ↓reduceDIte]
          rw [(dynBallLinkEquiv M R z).apply_symm_apply]
      · simp [hb]
    have hcube_congr : ∀ {g : (Fin D → ℝ) → ℝ},
        cubeIterIntegral D (-r_sf) r_sf
          (fun x ↦ g x *
            (wilsonBoltzmann4D (matrixPlaq L) β
                (translatedCubeVecToGroupField L M R z u_bg W_ext_H x) *
              ∏ k : Fin K,
                haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))) =
        cubeIterIntegral D (-r_sf) r_sf (fun x ↦ g x * Real.exp (-W_bg x)) := by
      intro g
      have hind_congr : ∀ (n : ℕ) {f₁ f₂ : (Fin n → ℝ) → ℝ},
          (∀ x : Fin n → ℝ,
            (∀ i : Fin n, x i ∈ Set.Icc (-r_sf) r_sf) → f₁ x = f₂ x) →
          cubeIterIntegral n (-r_sf) r_sf f₁ = cubeIterIntegral n (-r_sf) r_sf f₂ := by
        intro n
        induction n with
        | zero => intro f₁ f₂ h12; exact h12 Fin.elim0 fun i ↦ Fin.elim0 i
        | succ k ih =>
          intro f₁ f₂ h12
          dsimp only [cubeIterIntegral]
          refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
          rw [Set.uIcc_of_le (by linarith only [hrsf_pos] : -r_sf ≤ r_sf)] at hx₀
          exact ih fun xs hxs ↦ h12 (Fin.cons x₀ xs) fun i ↦ Fin.cases hx₀ hxs i
      exact hind_congr D fun x hx ↦ by rw [hW_bg_eq hx]
    -- Probability weight `0 ≤ p_bg ≤ 1` and positivity of `Zw_bg`
    set I_bg : ℝ := ∫ u_dyn : DynT → G,
      (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
        (fun u_dyn ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (patchNonForestBallLinks M R z u_dyn W_ext)) u_dyn ∂μ_dyn
    have hI_bg_eq : I_bg =
        (haarChartConst H hCl) ^ K *
          cubeIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W_bg x)) := by
      have hp0 := hpull_bg hwB_H_c
      have hlhs : (∫ u_dyn : DynT → G,
            (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
              (fun u_dyn ↦ wilsonBoltzmann4D (matrixPlaq L) β
                (fun e ↦ carrierOnto L (patchNonForestBallLinks M R z u_dyn W_ext e)))
              u_dyn ∂μ_dyn) = I_bg := by
        dsimp only [I_bg]; congr 1; funext u_dyn
        by_cases hm : u_dyn ∈ translatedNonForestExpCubeEvent L M R z u_bg r_sf
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hwB_onto]
        · simp [hm]
      rw [← hlhs, hp0]
      congr 1
      simpa only [one_mul] using (hcube_congr (g := fun _ ↦ (1 : ℝ)))
    have hI_bg_nn : 0 ≤ I_bg :=
      integral_nonneg fun u_dyn ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u_dyn
    have hwB_nf_c : Continuous (fun u_dyn : DynT → G ↦
        wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (patchNonForestBallLinks M R z u_dyn W_ext)) := by
      refine (continuous_wilsonBoltzmann4D G hs_G β).comp (continuous_pi fun e ↦ ?_)
      unfold patchNonForestBallLinks
      by_cases hb : ballLinkPred M R z e
      · by_cases hf : ballAxis0ForestPred M R z e
        · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
        · simp only [hb, hf, ↓reduceDIte]; exact continuous_apply _
      · simp only [hb, ↓reduceDIte]; exact continuous_const
    have hI_bg_le : I_bg ≤ Z_nf := by
      refine integral_mono
        ((hwB_nf_c.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hev_meas)
        (hwB_nf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun u_dyn ↦ ?_
      by_cases hm : u_dyn ∈ translatedNonForestExpCubeEvent L M R z u_bg r_sf
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact (Real.exp_pos _).le
    set p_bg : ℝ := I_bg / Z_nf
    have hp_bg_nn : 0 ≤ p_bg := div_nonneg hI_bg_nn hZ_nf_pos.le
    have hp_bg_le1 : p_bg ≤ 1 := (div_le_one hZ_nf_pos).mpr hI_bg_le
    have hZw_pos : 0 < cubeIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W_bg x)) := by
      have hind_pos : ∀ (n : ℕ) {f : (Fin n → ℝ) → ℝ}, Continuous f →
          (∀ x : Fin n → ℝ, 0 < f x) → 0 < cubeIterIntegral n (-r_sf) r_sf f := by
        intro n
        induction n with
        | zero => intro f _ hpos; exact hpos Fin.elim0
        | succ k ih =>
          intro f hf hpos
          dsimp only [cubeIterIntegral]
          have hpar_c : ∀ (j : ℕ) {X : Type} [TopologicalSpace X]
              {g : X × (Fin j → ℝ) → ℝ}, Continuous g →
              Continuous (fun p : X ↦ cubeIterIntegral j (-r_sf) r_sf
                (fun xs ↦ g (p, xs))) := by
            intro j
            induction j with
            | zero =>
              intro X _ g hg
              exact hg.comp (continuous_id.prodMk continuous_const)
            | succ l ihl =>
              intro X _ g hg
              dsimp only [cubeIterIntegral]
              have h2 : Continuous (fun q : (X × ℝ) × (Fin l → ℝ) ↦
                  g (q.1.1, Fin.cons q.1.2 q.2)) :=
                hg.comp ((continuous_fst.comp continuous_fst).prodMk
                  (continuous_pi fun i ↦ Fin.cases (continuous_snd.comp continuous_fst)
                    (fun r ↦ (continuous_apply r).comp continuous_snd) i))
              have h3 : Continuous (Function.uncurry fun (p : X) (x₀ : ℝ) ↦
                  cubeIterIntegral l (-r_sf) r_sf
                    (fun xs ↦ g (p, Fin.cons x₀ xs))) := ihl h2
              exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                h3 (-r_sf) r_sf
          have hc_f : Continuous (fun q : ℝ × (Fin k → ℝ) ↦ f (Fin.cons q.1 q.2)) :=
            hf.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
              (fun r ↦ (continuous_apply r).comp continuous_snd) i)
          exact intervalIntegral.integral_pos (by linarith only [hrsf_pos])
            (hpar_c k hc_f).continuousOn
            (fun x₀ _ ↦ (ih (hf.comp (continuous_pi fun i ↦ Fin.cases continuous_const
              (fun r ↦ continuous_apply r) i)) (fun xs ↦ hpos (Fin.cons x₀ xs))).le)
            ⟨0, ⟨by linarith only [hrsf_pos], by linarith only [hrsf_pos]⟩,
              ih (hf.comp (continuous_pi fun i ↦ Fin.cases continuous_const
                (fun r ↦ continuous_apply r) i)) (fun xs ↦ hpos (Fin.cons 0 xs))⟩
      exact hind_pos D (Real.continuous_exp.comp hW_bg_c.neg) fun _ ↦ Real.exp_pos _
    -- Apply `BIGS3b` (`anisotropic_selfBounding_cube_subgamma_mgf`) for any `z₀`
    have hcell_bound : ∀ (z₀ : Site4D (cube4 M)),
        let lam₁ := (256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)
        let f_bg := fun x : Fin D → ℝ ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
          (translatedCubeVecToGroupField L M R z u_bg W_ext_H x)
        let μ_bg := cubeBoltzmannExpect D (-r_sf) r_sf W_bg f_bg
        (∀ {t : ℝ}, 0 ≤ t → t * lam₁ < 1 →
          (∫ u_dyn : DynT → G,
              (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
                (fun u_dyn ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                     (patchNonForestBallLinks M R z u_dyn W_ext) *
                  Real.exp (t * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                      (patchNonForestBallLinks M R z u_dyn W_ext)) - μ_bg))) u_dyn
              ∂μ_dyn) / Z_nf ≤
            Real.exp (t ^ 2 * (lam₁ * μ_bg) / (1 - t * lam₁))) ∧
        (∀ {s : ℝ}, 0 ≤ s →
          (∫ u_dyn : DynT → G,
              (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
                (fun u_dyn ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchNonForestBallLinks M R z u_dyn W_ext) *
                  Real.exp ((-s) * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                      (patchNonForestBallLinks M R z u_dyn W_ext)) - μ_bg))) u_dyn
              ∂μ_dyn) / Z_nf ≤
            Real.exp (s ^ 2 * (lam₁ * μ_bg))) := by
      intro z₀
      set lam₁ : ℝ := (256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)
      let f_bg : (Fin D → ℝ) → ℝ := fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
        (translatedCubeVecToGroupField L M R z u_bg W_ext_H x)
      set μ_bg : ℝ := cubeBoltzmannExpect D (-r_sf) r_sf W_bg f_bg
      have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le zero_lt_two L.hrepDim)
      have hCP_pos : 0 < ballForestPoincareConst R := by
        unfold ballForestPoincareConst; positivity
      have hlam_pos : 0 < lam₁ := div_pos (by positivity) (by positivity)
      have hf_bg_c : Continuous f_bg := by
        refine (continuous_const.sub (continuous_plaqCubeCellField hs_H z₀)).comp
          (continuous_pi fun e ↦ ?_)
        unfold translatedCubeVecToGroupField patchNonForestBallLinks
        by_cases hb : ballLinkPred M R z e
        · by_cases hf : ballAxis0ForestPred M R z e
          · simp only [hb, hf, ↓reduceDIte]; exact continuous_const
          · simp only [hb, hf, ↓reduceDIte]
            exact continuous_const.mul ((continuous_expEucl H hCl).comp
              ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
                (continuous_pi fun _ ↦ continuous_apply _)))
        · simp only [hb, ↓reduceDIte]; exact continuous_const
      let Q_half : (Fin D → ℝ) → ℝ :=
        fun v ↦ (1 / 2 : ℝ) * flatMaxwellQuadForm L β M R z v
      have hQ_nn : ∀ v : Fin D → ℝ, 0 ≤ Q_half v := fun v ↦ by
        dsimp only [Q_half]; unfold flatMaxwellQuadForm
        exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hW_sc : ∀ x y : Fin D → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          W_bg (fun i ↦ (x i + y i) / 2) ≤
            (W_bg x + W_bg y) / 2 - (1 / 8 : ℝ) * Q_half (x - y) := by
        intro x y hx hy
        have hm := hW_mid_bg x y hx hy
        dsimp only [Q_half]; linarith only [hm]
      obtain ⟨hf_nn, hu_lip⟩ := cellDeficit_selfBounding_lip_translated_cwmp
        L hM z z₀ u_bg W_ext_H hβ_pos hrsf_pos.le (hr10.trans (by norm_num))
      have hbigs3 := anisotropic_selfBounding_cube_subgamma_mgf D
        (by linarith only [hrsf_pos] : -r_sf < r_sf) (le_rfl : (0 : ℝ) ≤ 0) hlam_pos
        hQ_nn hW_bg_c hf_bg_c (fun zv _ ↦ hf_nn zv) hW_sc hu_lip
      have hratio_le : ∀ θ : ℝ,
          (∫ u_dyn : DynT → G,
              (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
                (fun u_dyn ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchNonForestBallLinks M R z u_dyn W_ext) *
                  Real.exp (θ * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                      (patchNonForestBallLinks M R z u_dyn W_ext)) - μ_bg))) u_dyn
              ∂μ_dyn) / Z_nf ≤
            cubeBoltzmannExpect D (-r_sf) r_sf W_bg
              (fun x ↦ Real.exp (θ * (f_bg x - μ_bg))) := fun θ ↦ by
        let Ψ_θ : (Link4D (cube4 M) → H) → ℝ := fun V ↦
          wilsonBoltzmann4D (matrixPlaq L) β V *
            Real.exp (θ * ((1 - plaqCubeCellField (matrixPlaq L) z₀ V) - μ_bg))
        have hΨ_c : Continuous Ψ_θ :=
          hwB_H_c.mul (Real.continuous_exp.comp
            ((((continuous_const.sub (continuous_plaqCubeCellField hs_H z₀)).sub
              continuous_const).const_mul θ)))
        have hcell_onto : ∀ U : Link4D (cube4 M) → G,
            1 - plaqCubeCellField L.carrier.wilsonPlaq z₀ U =
              1 - plaqCubeCellField (matrixPlaq L) z₀ (fun e ↦ carrierOnto L (U e)) :=
          fun U ↦ by
            unfold plaqCubeCellField
            have hs1_eq : L.carrier.wilsonPlaq 1 = matrixPlaq L 1 := by
              rw [wilsonPlaq_eq_matrixPlaq, map_one]
            have hsum : (∑ f : CubeFace4D, L.carrier.wilsonPlaq
                  (plaquetteHolonomy4D U (cubeShiftSite z₀ f.1.1, f.1.2))) =
                ∑ f : CubeFace4D, matrixPlaq L
                  (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e))
                    (cubeShiftSite z₀ f.1.1, f.1.2)) :=
              Finset.sum_congr rfl fun f _ ↦ by
                rw [plaquetteHolonomy4D_carrierOnto, wilsonPlaq_eq_matrixPlaq]
            rw [hs1_eq, hsum]
        have hlhs_θ : (∫ u_dyn : DynT → G,
              (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
                (fun u_dyn ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchNonForestBallLinks M R z u_dyn W_ext) *
                  Real.exp (θ * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                      (patchNonForestBallLinks M R z u_dyn W_ext)) - μ_bg))) u_dyn
              ∂μ_dyn) =
            ∫ u_dyn : DynT → G,
              (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
                (fun u_dyn ↦ Ψ_θ (fun e ↦ carrierOnto L
                  (patchNonForestBallLinks M R z u_dyn W_ext e))) u_dyn ∂μ_dyn := by
          congr 1; funext u_dyn
          by_cases hm : u_dyn ∈ translatedNonForestExpCubeEvent L M R z u_bg r_sf
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
            dsimp only [Ψ_θ]; rw [hwB_onto, hcell_onto]
          · simp [hm]
        rw [hlhs_θ, hpull_bg hΨ_c]
        have hrhs_cube : cubeIterIntegral D (-r_sf) r_sf
              (fun x ↦ Ψ_θ (translatedCubeVecToGroupField L M R z u_bg W_ext_H x) *
                ∏ k : Fin K, haarExpJacobian (chartToLie H hCl
                  (WithLp.toLp 2 (coordBlockSlice x k)))) =
            cubeIterIntegral D (-r_sf) r_sf
              (fun x ↦ Real.exp (θ * (f_bg x - μ_bg)) * Real.exp (-W_bg x)) := by
          rw [← hcube_congr (g := fun x ↦ Real.exp (θ * (f_bg x - μ_bg)))]
          congr 1; funext x; dsimp only [Ψ_θ, f_bg]; ring
        rw [hrhs_cube]
        have heq_p : ((haarChartConst H hCl) ^ K *
              cubeIterIntegral D (-r_sf) r_sf
                (fun x ↦ Real.exp (θ * (f_bg x - μ_bg)) * Real.exp (-W_bg x))) / Z_nf =
            p_bg * cubeBoltzmannExpect D (-r_sf) r_sf W_bg
              (fun x ↦ Real.exp (θ * (f_bg x - μ_bg))) := by
          dsimp only [p_bg]; rw [hI_bg_eq]; unfold cubeBoltzmannExpect
          field_simp [hZ_nf_pos.ne', hZw_pos.ne']
        rw [heq_p]
        have hexp_nn : 0 ≤ cubeBoltzmannExpect D (-r_sf) r_sf W_bg
            (fun x ↦ Real.exp (θ * (f_bg x - μ_bg))) := by
          unfold cubeBoltzmannExpect
          have hc_nn : ∀ (n : ℕ) {f : (Fin n → ℝ) → ℝ}, Continuous f →
              (∀ x, 0 ≤ f x) → 0 ≤ cubeIterIntegral n (-r_sf) r_sf f := by
            intro n
            induction n with
            | zero => intro f _ hp; exact hp Fin.elim0
            | succ k ih =>
              intro f hf hp; dsimp only [cubeIterIntegral]
              exact intervalIntegral.integral_nonneg (by linarith only [hrsf_pos]) fun x₀ _ ↦
                ih (hf.comp (continuous_pi fun i ↦ Fin.cases continuous_const
                  (fun r ↦ continuous_apply r) i)) fun xs ↦ hp (Fin.cons x₀ xs)
          exact div_nonneg (hc_nn D
            ((Real.continuous_exp.comp (((hf_bg_c.sub continuous_const).const_mul θ))).mul
              (Real.continuous_exp.comp hW_bg_c.neg))
            fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hZw_pos.le
        exact mul_le_of_le_one_left hexp_nn hp_bg_le1
      refine ⟨fun {t} ht0 htp ↦ (hratio_le t).trans ?_,
        fun {s} hs0 ↦ (hratio_le (-s)).trans ?_⟩
      · have hb := hbigs3.1 ht0 htp
        simpa only [zero_pow two_ne_zero, zero_add] using hb
      · have hb := hbigs3.2 hs0
        simpa only [zero_pow two_ne_zero, zero_add] using hb
    exact ⟨hev_meas, hZ_eq, fun z₀ {t} ht0 htp ↦ (hcell_bound z₀).1 ht0 htp,
      fun z₀ {s} hs0 ↦ (hcell_bound z₀).2 hs0⟩

/-- **CWMP2c (`nonForest_translatedCube_gaugeFixed_subgamma_mgf`):**
    End-to-end composition of `BIGS1` + `BIGS2` + `BIGS3b` + `CWMP1a` directly on the
    **non-comb gauge-fixed Haar integral**:
    1. For any background `u_bg` on the non-comb interior links and `√m * r_sf ≤ r_0(G, L)`,
       assuming **only** midpoint convexity of `-wilsonAction4D` in exponential coordinates
       around `u_bg` (curved Haar-Jacobian midpoint convexity is supplied unconditionally by
       `CWMP1a`), the gauge-fixed integral ratio over `translatedNonForestExpCubeEvent`
       satisfies `BIGS3b`'s upper Bernstein (`0 ≤ t`, `t * lam₁ < 1`) and pole-free lower
       sub-Gaussian (`0 ≤ s`) bounds on `1 - plaqCubeCellField` with
       `lam₁ = (256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)` and `τ₀ = 0`;
    2. At `u_bg = 1`, `r_sf = c_0 / √β` (`β ≥ β_0`), `CWMP1b` discharges even the
       Wilson-action midpoint hypothesis unconditionally! -/
theorem nonForest_translatedCube_gaugeFixed_subgamma_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      (∀ {M R : ℕ} [NeZero M], 2 * R + 2 < M → ∀ (z : Site4D (cube4 M))
        {β r_sf : ℝ}, 0 < β → 0 < r_sf →
        Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) *
          r_sf ≤ r_0 →
        ∀ (u_bg : {e : Subtype (ballLinkPred M R z) // ¬ ballAxis0ForestPred M R z e.1} →
            carrierRange L)
          (W_ext : Link4D (cube4 M) → G),
          (∀ x y : Fin (dynBallLinkCount M R z *
              lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
            (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            (-wilsonAction4D (matrixPlaq L) β
                (translatedCubeVecToGroupField L M R z u_bg
                  (fun e ↦ carrierOnto L (W_ext e)) (fun i ↦ (x i + y i) / 2))) ≤
              ((-wilsonAction4D (matrixPlaq L) β
                  (translatedCubeVecToGroupField L M R z u_bg
                    (fun e ↦ carrierOnto L (W_ext e)) x)) +
                (-wilsonAction4D (matrixPlaq L) β
                  (translatedCubeVecToGroupField L M R z u_bg
                    (fun e ↦ carrierOnto L (W_ext e)) y))) / 2 -
                (1 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y)) →
          MeasurableSet (translatedNonForestExpCubeEvent L M R z u_bg r_sf) ∧
          ballCondPartition G L.carrier.wilsonPlaq β M R z W_ext =
            (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
                  ¬ ballAxis0ForestPred M R z e.1} → G,
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (patchNonForestBallLinks M R z u_dyn W_ext)
              ∂(Measure.pi fun _ ↦ probHaar G)) ∧
          (∀ (z₀ : Site4D (cube4 M)) {t : ℝ}, 0 ≤ t →
            t * ((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) < 1 →
            (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
                  ¬ ballAxis0ForestPred M R z e.1} → G,
                (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
                  (fun u_dyn ↦
                    wilsonBoltzmann4D L.carrier.wilsonPlaq β
                      (patchNonForestBallLinks M R z u_dyn W_ext) *
                    Real.exp (t * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                        (patchNonForestBallLinks M R z u_dyn W_ext)) -
                      cubeBoltzmannExpect
                        (dynBallLinkCount M R z *
                          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                        (-r_sf) r_sf
                        (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
                          (fun e ↦ carrierOnto L (W_ext e)))
                        (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                          (translatedCubeVecToGroupField L M R z u_bg
                            (fun e ↦ carrierOnto L (W_ext e)) x))))) u_dyn
                ∂(Measure.pi fun _ ↦ probHaar G)) /
              (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
                    ¬ ballAxis0ForestPred M R z e.1} → G,
                wilsonBoltzmann4D L.carrier.wilsonPlaq β
                  (patchNonForestBallLinks M R z u_dyn W_ext)
                ∂(Measure.pi fun _ ↦ probHaar G)) ≤
            Real.exp (t ^ 2 *
              (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
                cubeBoltzmannExpect
                  (dynBallLinkCount M R z *
                    lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                  (-r_sf) r_sf
                  (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
                    (fun e ↦ carrierOnto L (W_ext e)))
                  (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                    (translatedCubeVecToGroupField L M R z u_bg
                      (fun e ↦ carrierOnto L (W_ext e)) x))) /
              (1 - t * ((256 * ballForestPoincareConst R) /
                ((L.repDim : ℝ) * β))))) ∧
          (∀ (z₀ : Site4D (cube4 M)) {s : ℝ}, 0 ≤ s →
            (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
                  ¬ ballAxis0ForestPred M R z e.1} → G,
                (translatedNonForestExpCubeEvent L M R z u_bg r_sf).indicator
                  (fun u_dyn ↦
                    wilsonBoltzmann4D L.carrier.wilsonPlaq β
                      (patchNonForestBallLinks M R z u_dyn W_ext) *
                    Real.exp ((-s) * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                        (patchNonForestBallLinks M R z u_dyn W_ext)) -
                      cubeBoltzmannExpect
                        (dynBallLinkCount M R z *
                          lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                        (-r_sf) r_sf
                        (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
                          (fun e ↦ carrierOnto L (W_ext e)))
                        (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                          (translatedCubeVecToGroupField L M R z u_bg
                            (fun e ↦ carrierOnto L (W_ext e)) x))))) u_dyn
                ∂(Measure.pi fun _ ↦ probHaar G)) /
              (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
                    ¬ ballAxis0ForestPred M R z e.1} → G,
                wilsonBoltzmann4D L.carrier.wilsonPlaq β
                  (patchNonForestBallLinks M R z u_dyn W_ext)
                ∂(Measure.pi fun _ ↦ probHaar G)) ≤
            Real.exp (s ^ 2 *
              (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
                cubeBoltzmannExpect
                  (dynBallLinkCount M R z *
                    lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                  (-r_sf) r_sf
                  (translatedCurvedBallCubeNegLogDensity L β M R z u_bg
                    (fun e ↦ carrierOnto L (W_ext e)))
                  (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                    (translatedCubeVecToGroupField L M R z u_bg
                      (fun e ↦ carrierOnto L (W_ext e)) x)))))) ∧
      (∀ (R : ℕ) {c_0 : ℝ}, 0 < c_0 →
        ∃ β_0 : ℝ, 0 < β_0 ∧
          ∀ {M : ℕ} [NeZero M], 2 * R + 2 < M → ∀ (z : Site4D (cube4 M))
            {β : ℝ} (W_ext : Link4D (cube4 M) → G),
            β_0 ≤ β →
            (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e →
              frobNorm ((carrierOnto L (W_ext e)).1.1 - 1) ≤
                2 * (c_0 / Real.sqrt β)) →
            ∀ (z₀ : Site4D (cube4 M)) {s : ℝ}, 0 ≤ s →
              (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
                    ¬ ballAxis0ForestPred M R z e.1} → G,
                  (translatedNonForestExpCubeEvent L M R z 1
                    (c_0 / Real.sqrt β)).indicator
                    (fun u_dyn ↦
                      wilsonBoltzmann4D L.carrier.wilsonPlaq β
                        (patchNonForestBallLinks M R z u_dyn W_ext) *
                      Real.exp ((-s) * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                          (patchNonForestBallLinks M R z u_dyn W_ext)) -
                        cubeBoltzmannExpect
                          (dynBallLinkCount M R z *
                            lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                          (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                          (curvedBallCubeNegLogDensity L β M R z
                            (fun e ↦ carrierOnto L (W_ext e)))
                          (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                            (cubeVecToGroupField L M R z
                              (fun e ↦ carrierOnto L (W_ext e)) x))))) u_dyn
                  ∂(Measure.pi fun _ ↦ probHaar G)) /
                (∫ u_dyn : {e : Subtype (ballLinkPred M R z) //
                      ¬ ballAxis0ForestPred M R z e.1} → G,
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchNonForestBallLinks M R z u_dyn W_ext)
                  ∂(Measure.pi fun _ ↦ probHaar G)) ≤
              Real.exp (s ^ 2 *
                (((256 * ballForestPoincareConst R) / ((L.repDim : ℝ) * β)) *
                   cubeBoltzmannExpect
                    (dynBallLinkCount M R z *
                      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                    (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                    (curvedBallCubeNegLogDensity L β M R z
                      (fun e ↦ carrierOnto L (W_ext e)))
                    (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                      (cubeVecToGroupField L M R z
                        (fun e ↦ carrierOnto L (W_ext e)) x))))) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := r_jac / 2
  have hr_0_pos : 0 < r_0 := half_pos hr_jac_pos
  have hr_0_lt : r_0 < haarChartRadius H hCl :=
    (half_lt_self hr_jac_pos).trans_le hr_jac_le
  refine ⟨r_0, hr_0_pos, hr_0_lt, ?_, ?_⟩
  · -- Part 1: General `u_bg` from Wilson-action midpoint inequality + `CWMP1a` Haar convexity
    intro M R _ hM z β r_sf hβ_pos hrsf_pos hrm_le u_bg W_ext hact_mid
    have hr_lt : Real.sqrt (m : ℝ) * r_sf < haarChartRadius H hCl :=
      hrm_le.trans_lt hr_0_lt
    have hr_jac : Real.sqrt (m : ℝ) * r_sf ≤ r_jac :=
      hrm_le.trans (half_lt_self hr_jac_pos).le
    have hr10 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 10 :=
      hr_lt.le.trans (haarChartRadius_le_tenth H hCl)
    refine nonForest_translatedCube_core_cwmp L hM z hβ_pos hrsf_pos hr_lt u_bg W_ext
      fun x y hx hy ↦ ?_
    let K := dynBallLinkCount M R z
    let W_ext_H : Link4D (cube4 M) → H := fun e ↦ carrierOnto L (W_ext e)
    let mid : Fin (K * m) → ℝ := fun i ↦ (x i + y i) / 2
    have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
      ⟨by
          dsimp only [mid]
          linarith only [(Set.mem_Icc.mp (hx i)).1, (Set.mem_Icc.mp (hy i)).1],
        by
          dsimp only [mid]
          linarith only [(Set.mem_Icc.mp (hx i)).2, (Set.mem_Icc.mp (hy i)).2]⟩
    have hslice_n : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
        ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
      fun {v} hv k ↦ by
        have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
            (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
              = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
            _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hvi : coordBlockSlice v k i ∈ Set.Icc (-r_sf) r_sf := hv _
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hvi) 2
            _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf_pos.le)).2
    have hmax_v : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
        translatedCurvedBallCubeNegLogDensity L β M R z u_bg W_ext_H v =
          (-wilsonAction4D (matrixPlaq L) β
              (translatedCubeVecToGroupField L M R z u_bg W_ext_H v)) -
            ∑ k : Fin K, Real.log (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice v k)))) := fun {v} hv ↦ by
      unfold translatedCurvedBallCubeNegLogDensity
      dsimp only
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤
          1 / 10 := by
        rw [frobNorm_chartToLie]; exact (hslice_n hv k).trans hr10
      rw [max_eq_right (inv_two_pow_le_haarExpJacobian hn)]
    change translatedCurvedBallCubeNegLogDensity L β M R z u_bg W_ext_H mid ≤
      (translatedCurvedBallCubeNegLogDensity L β M R z u_bg W_ext_H x +
        translatedCurvedBallCubeNegLogDensity L β M R z u_bg W_ext_H y) / 2 -
        (1 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y)
    rw [hmax_v hmid_in, hmax_v hx, hmax_v hy]
    have hjac_sum : (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) ≤
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          ∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice y k)))))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext i; dsimp [mid, xk, yk, coordBlockSlice]; ring
      rw [hmid_k]
      have hjk := hjac_conv xk yk ((hslice_n hx k).trans hr_jac)
        ((hslice_n hy k).trans hr_jac)
      have hkn : 0 ≤ (killingRatio L / 384) * ‖xk - yk‖ ^ 2 :=
        mul_nonneg (div_pos (killingRatio_pos L) (by norm_num)).le (sq_nonneg _)
      linarith only [hjk, hkn]
    simp only [Finset.sum_neg_distrib] at hjac_sum
    have hact := hact_mid x y hx hy
    change (-wilsonAction4D (matrixPlaq L) β
          (translatedCubeVecToGroupField L M R z u_bg W_ext_H mid)) ≤
        ((-wilsonAction4D (matrixPlaq L) β
            (translatedCubeVecToGroupField L M R z u_bg W_ext_H x)) +
          (-wilsonAction4D (matrixPlaq L) β
            (translatedCubeVecToGroupField L M R z u_bg W_ext_H y))) / 2 -
          (1 / 16 : ℝ) * flatMaxwellQuadForm L β M R z (x - y) at hact
    linarith only [hjac_sum, hact]
  · -- Part 2: Unconditional `u_bg = 1`, `r_sf = c_0 / √β` discharge via `CWMP1b`
    intro R c_0 hc_0
    obtain ⟨_, _, _, _, _, _, _, hweak⟩ :=
      forestBall_poincare_and_curved_wilson_cube_midpoint_convex L
    obtain ⟨β_w, hβ_w_pos, hW_mid1⟩ := hweak R hc_0
    have hrc_pos : 0 < haarChartRadius H hCl := haarChartRadius_pos H hCl
    set B_chart : ℝ := (2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl) ^ 2
    set β_0 : ℝ := max β_w (B_chart + 1)
    have hβ_0_pos : 0 < β_0 := lt_of_lt_of_le hβ_w_pos (le_max_left _ _)
    refine ⟨β_0, hβ_0_pos, fun {M} _ hM z {β} W_ext hβ_ge hW_ext z₀ {s} hs0 ↦ ?_⟩
    have hβ_pos : 0 < β := lt_of_lt_of_le hβ_0_pos hβ_ge
    have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    set r_sf : ℝ := c_0 / Real.sqrt β
    have hrsf_pos : 0 < r_sf := div_pos hc_0 hsqβ_pos
    have hr_lt : Real.sqrt (m : ℝ) * r_sf < haarChartRadius H hCl := by
      have hgt : B_chart < β :=
        lt_of_lt_of_le (lt_add_one B_chart) ((le_max_right _ _).trans hβ_ge)
      have hlt_sq : 2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl <
          Real.sqrt β := by
        rw [← Real.sqrt_sq (by positivity :
          (0 : ℝ) ≤ 2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
      dsimp only [r_sf]
      rw [← mul_div_assoc, div_lt_iff₀ hsqβ_pos]
      have hm := mul_lt_mul_of_pos_right hlt_sq hrc_pos
      have hsimp : (2 * (Real.sqrt (m : ℝ) + 1) * c_0 / haarChartRadius H hCl) *
          haarChartRadius H hCl = 2 * (Real.sqrt (m : ℝ) + 1) * c_0 :=
        div_mul_cancel₀ _ hrc_pos.ne'
      rw [hsimp] at hm
      nlinarith only [hm, hc_0, Real.sqrt_nonneg (m : ℝ)]
    have h1_grp : ∀ W_H : Link4D (cube4 M) → H,
        translatedCubeVecToGroupField L M R z 1 W_H =
          cubeVecToGroupField L M R z W_H := fun W_H ↦ by
      funext x e; unfold translatedCubeVecToGroupField cubeVecToGroupField
      unfold patchNonForestBallLinks
      by_cases hb : ballLinkPred M R z e
      · by_cases hf : ballAxis0ForestPred M R z e
        · simp only [hb, hf, ↓reduceDIte]
        · simp only [hb, hf, ↓reduceDIte, Pi.one_apply, one_mul]
      · simp only [hb, ↓reduceDIte]
    have h1_pot : ∀ W_H : Link4D (cube4 M) → H,
        translatedCurvedBallCubeNegLogDensity L β M R z 1 W_H =
          curvedBallCubeNegLogDensity L β M R z W_H := fun W_H ↦ by
      funext x
      unfold translatedCurvedBallCubeNegLogDensity curvedBallCubeNegLogDensity
      rw [h1_grp]
    have hc_1 := nonForest_translatedCube_core_cwmp L hM z hβ_pos hrsf_pos hr_lt 1 W_ext
      fun x y hx hy ↦ by
        rw [h1_pot]
        exact hW_mid1 hM z (fun e ↦ carrierOnto L (W_ext e))
          ((le_max_left _ _).trans hβ_ge) hW_ext x y hx hy
    have hb := hc_1.2.2.2 z₀ hs0
    rw [h1_grp, h1_pot] at hb
    exact hb

end UnconditionalDirichletBallSubGammaMGF


/-!
## Section 3 (`CWMP3`): Pyramid Laplace MGF, `FSSD` Free-Seam Decoupling, and `SDSD`
Boundary Ceiling Weld into `BIGS4b` Across All 20 Simple Lie Families
-/

section PyramidAndFreeSeamMasterWeld

/-- **CWMP3a (`pyr_collar_freeSeam_and_stopping_hoffB_master_weld`):**
    Along any two-loop continuum schedule `(twoLoopSpacing ℓ_conf M₁, twoLoopTorusSide M₁ K,
    β_sc)` with `Tendsto K atTop atTop` and `Tendsto β_sc atTop atTop`, for any fixed pyramid
    radius `1 ≤ R₀` and `0 < c_0`:
    1. Eventually in `m`, `curvedBallCubeNegLogDensity` on `B(0, 2 * R₀)` is **unconditionally**
       strongly midpoint-convex (`- (1 / 16) * flatMaxwellQuadForm`) on
       `[-c_0 / √(β_sc m), c_0 / √(β_sc m)]^D`, and `1 - plaqCubeCellField` satisfies
       hypothesis-free upper Bernstein and lower sub-Gaussian MGF bounds;
    2. Every stopping domain `B_{R-1}(0) ⊆ D ⊆ B_{2R-1}(0)` (`2 ≤ R`, `4 * R + 4 ≤ M_m`)
       satisfies `(domBdryPlaqs M_m D).card ≤ 3750 * R ^ 4` (`SDSD1`),
       `(domSeamPlaqs M_m D).card ≤ 3750 * R ^ 4` (`FSSD1`), and exact `t = 0` free-seam
       decoupling (`hcw_shift = 0`);
    3. Under `BIGS4b`'s pyramid Laplace + bad-collar `L^k` hypothesis (`0 < η₀`), both
       linear-`k!` and `(k!)^2` quarter-box physical-shell `hoffB` bounds hold! -/
theorem pyr_collar_freeSeam_and_stopping_hoffB_master_weld
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf c_0 : ℝ} (hℓ : 0 < ℓ_conf) (hc_0 : 0 < c_0)
    {M₁ : ℕ} [NeZero M₁] {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀) :
    (∀ᶠ m : ℕ in atTop,
      2 * (2 * R₀) + 2 < twoLoopTorusSide M₁ K m ∧
      0 < β_sc m ∧
      (∀ x y : Fin (dynBallLinkCount (twoLoopTorusSide M₁ K m) (2 * R₀) 0 *
          lieDimSubgroup (carrierRange L_sc) (isClosed_carrierRange L_sc)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-(c_0 / Real.sqrt (β_sc m))) (c_0 / Real.sqrt (β_sc m))) →
        (∀ i, y i ∈ Set.Icc (-(c_0 / Real.sqrt (β_sc m))) (c_0 / Real.sqrt (β_sc m))) →
        curvedBallCubeNegLogDensity L_sc (β_sc m) (twoLoopTorusSide M₁ K m)
            (2 * R₀) 0 1 (fun i ↦ (x i + y i) / 2) ≤
          (curvedBallCubeNegLogDensity L_sc (β_sc m) (twoLoopTorusSide M₁ K m)
              (2 * R₀) 0 1 x +
            curvedBallCubeNegLogDensity L_sc (β_sc m) (twoLoopTorusSide M₁ K m)
              (2 * R₀) 0 1 y) / 2 -
            (1 / 16 : ℝ) * flatMaxwellQuadForm L_sc (β_sc m)
              (twoLoopTorusSide M₁ K m) (2 * R₀) 0 (x - y)) ∧
      (∀ {s : ℝ}, 0 ≤ s →
        (∫ u_in : Subtype (ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R₀) 0) → G_sc,
            (ballForestExpCubeEvent L_sc (twoLoopTorusSide M₁ K m) (2 * R₀) 0
              (c_0 / Real.sqrt (β_sc m))).indicator
              (fun u_in ↦
                wilsonBoltzmann4D L_sc.carrier.wilsonPlaq (β_sc m)
                  (patchBallLinks (twoLoopTorusSide M₁ K m) (2 * R₀) 0 u_in 1) *
                Real.exp ((-s) * ((1 - plaqCubeCellField L_sc.carrier.wilsonPlaq 0
                    (patchBallLinks (twoLoopTorusSide M₁ K m) (2 * R₀) 0 u_in 1)) -
                  cubeBoltzmannExpect
                    (dynBallLinkCount (twoLoopTorusSide M₁ K m) (2 * R₀) 0 *
                      lieDimSubgroup (carrierRange L_sc) (isClosed_carrierRange L_sc))
                    (-(c_0 / Real.sqrt (β_sc m))) (c_0 / Real.sqrt (β_sc m))
                    (curvedBallCubeNegLogDensity L_sc (β_sc m)
                      (twoLoopTorusSide M₁ K m) (2 * R₀) 0 1)
                    (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L_sc) 0
                      (cubeVecToGroupField L_sc (twoLoopTorusSide M₁ K m)
                        (2 * R₀) 0 1 x))))) u_in
            ∂(ballLinkHaar G_sc (twoLoopTorusSide M₁ K m) (2 * R₀) 0)) /
          ballCondPartition G_sc L_sc.carrier.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m) (2 * R₀) 0 1 ≤
        Real.exp (s ^ 2 *
          (((256 * ballForestPoincareConst (2 * R₀)) /
            ((L_sc.repDim : ℝ) * β_sc m)) *
            cubeBoltzmannExpect
              (dynBallLinkCount (twoLoopTorusSide M₁ K m) (2 * R₀) 0 *
                lieDimSubgroup (carrierRange L_sc) (isClosed_carrierRange L_sc))
              (-(c_0 / Real.sqrt (β_sc m))) (c_0 / Real.sqrt (β_sc m))
              (curvedBallCubeNegLogDensity L_sc (β_sc m)
                (twoLoopTorusSide M₁ K m) (2 * R₀) 0 1)
              (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L_sc) 0
                (cubeVecToGroupField L_sc (twoLoopTorusSide M₁ K m)
                  (2 * R₀) 0 1 x)))))) ∧
    (∀ (m R : ℕ), 2 ≤ R → 4 * R + 4 ≤ twoLoopTorusSide M₁ K m →
      ∀ (D : Finset (Site4D (cube4 (twoLoopTorusSide M₁ K m)))),
        (∀ v ∈ D, torusInfDist (twoLoopTorusSide M₁ K m) 0 v < 2 * R) →
        (∀ u : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          torusInfDist (twoLoopTorusSide M₁ K m) 0 u < R → u ∈ D) →
      (domBdryPlaqs (twoLoopTorusSide M₁ K m) D).card ≤ 3750 * R ^ 4 ∧
      (domSeamPlaqs (twoLoopTorusSide M₁ K m) D).card ≤ 3750 * R ^ 4 ∧
      ∀ (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
        domSeamCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) D 0
          (plaqCubeCellField F_sc.wilsonPlaq 0) W =
        fullSeamInterpExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) D 0
          (plaqCubeCellField F_sc.wilsonPlaq 0)) ∧
    (∀ {η₀ M_pyr : ℝ} (aSeq : ℕ → ℕ → ℝ),
      0 < η₀ → 0 ≤ M_pyr →
      (∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
        ∀ y : Site4D (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))),
          ∃ E_col : Set ((Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
              (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc)),
            MeasurableSet E_col ∧
            (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
                  (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc),
                E_col.indicator (fun p ↦
                  iterTrajBoltzmann G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                      (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                    Real.exp ((η₀ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4) *
                      |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                        (uvCoarseSide M₁ K s m) (m - s) R₀ (coarseProjSite (m - s) y)
                        (fun U ↦ faithfulRescaledCubeField F_sc
                          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                          (β_sc m)
                          (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                        p.1 p.2|)) p
                ∂((linkHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m))).prod
                  (trajHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m)
                (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤ M_pyr ∧
            (∫ p : (Link4D (cube4 (uvCoarseSide M₁ K s m)) → G_sc) ×
                  (TrajLink4D (cube4 (uvCoarseSide M₁ K s m)) (m - s) → G_sc),
                E_colᶜ.indicator (fun p ↦
                  iterTrajBoltzmann G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                      (cube4 (uvCoarseSide M₁ K s m)) (m - s) p.1 p.2 *
                    |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                      (uvCoarseSide M₁ K s m) (m - s) R₀ (coarseProjSite (m - s) y)
                      (fun U ↦ faithfulRescaledCubeField F_sc
                        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                        (β_sc m)
                        (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U)
                      p.1 p.2| ^ k) p
                ∂((linkHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m))).prod
                  (trajHaar4D G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m)
                (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) ≤
              (η₀⁻¹ * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k *
                (k.factorial : ℝ)) →
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
          ∀ x ∈ offDiagShell4D k δ,
            x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) *
                twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
              C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ∧
            |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
              C₀ ^ k * ((k.factorial : ℝ)) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  refine ⟨?_, ?_, fun {η₀ M_pyr} aSeq hη₀ hM_pyr hpyr ↦
    fixedOctave_pyr_subgamma_to_hoffB_weld F_sc hℓ β_sc K hK_top hR₀ hη₀ hM_pyr aSeq hpyr⟩
  · -- Part 1: Eventual curved midpoint convexity + hypothesis-free sub-Gamma MGF along `β_sc`
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨_, _, _, _, _, _, _, hweak⟩ :=
      forestBall_poincare_and_curved_wilson_cube_midpoint_convex L_sc
    obtain ⟨β_w, hβ_w_pos, hW_mid⟩ := hweak (2 * R₀) hc_0
    obtain ⟨β_2, hβ_2_pos, hcwmp2⟩ :=
      (dirichlet_ball_smallField_subgamma_mgf_unconditional L_sc).2 R₀ hc_0
    set β_max := max β_w β_2
    have hM_ev : ∀ᶠ m : ℕ in atTop, 2 * (2 * R₀) + 2 < twoLoopTorusSide M₁ K m := by
      have hK_ev := hK_top.eventually_gt_atTop (2 * (2 * R₀) + 2)
      filter_upwards [hK_ev] with m hm
      unfold twoLoopTorusSide
      have h2k : K m < 2 ^ K m := Nat.lt_two_pow_self
      have hd : 1 ≤ dyadicConfBase M₁ m :=
        dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) m
      nlinarith only [hm, h2k, hd]
    have hβ_ev : ∀ᶠ m : ℕ in atTop, β_max ≤ β_sc m :=
      hβ_top.eventually_ge_atTop β_max
    filter_upwards [hM_ev, hβ_ev] with m hm_M hm_β
    have hβ_pos : 0 < β_sc m :=
      lt_of_lt_of_le hβ_w_pos ((le_max_left _ _).trans hm_β)
    have h1_H : ∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        ¬ ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R₀) 0 e →
        frobNorm (((1 : Link4D (cube4 (twoLoopTorusSide M₁ K m)) →
          carrierRange L_sc) e).1.1 - 1) ≤
          2 * (c_0 / Real.sqrt (β_sc m)) := fun _ _ ↦ by
      change frobNorm ((1 : carrierRange L_sc).1.1 - 1) ≤ _
      have h0 : ((1 : carrierRange L_sc).1.1 - 1) = 0 := sub_self 1
      rw [h0, frobNorm_zero]; positivity
    have h1_G : ∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        ¬ ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R₀) 0 e →
        frobNorm ((carrierOnto L_sc
          ((1 : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) e)).1.1 - 1) ≤
          2 * (c_0 / Real.sqrt (β_sc m)) := fun _ _ ↦ by
      change frobNorm ((carrierOnto L_sc 1).1.1 - 1) ≤ _
      rw [map_one]
      have h0 : ((1 : carrierRange L_sc).1.1 - 1) = 0 := sub_self 1
      rw [h0, frobNorm_zero]; positivity
    have h1_onto : (fun e : Link4D (cube4 (twoLoopTorusSide M₁ K m)) ↦
        carrierOnto L_sc
          ((1 : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) e)) = 1 := by
      funext _; exact map_one (carrierOnto L_sc)
    have hm_w := hW_mid hm_M 0 1 ((le_max_left _ _).trans hm_β) h1_H
    obtain ⟨_, _, _, _, _, hlo⟩ := hcwmp2 hm_M 1 ((le_max_right _ _).trans hm_β) h1_G
    rw [h1_onto] at hlo
    exact ⟨hm_M, hβ_pos, hm_w, fun {s} hs0 ↦ hlo 0 hs0⟩
  · -- Part 2: `SDSD1` + `FSSD1` stopping/seam card bounds and `t = 0` free-seam decoupling
    intro m R hR2 hM4 D houter hinner
    have hR1 : 1 ≤ R := by omega
    have hb_card :=
      ((card_domBdryPlaqs_le_of_subset_ball.{0} hR1 hM4 D).1 houter).2.2
    have hs_split := card_domSeamPlaqs_and_wilsonAction_threeWay_split
      (G := G_sc) hR1 hM4 D
    have hs_card := (hs_split.1 houter).2.2
    have hΦ_int := (hs_split.2.1 hR2 hinner).2 F_sc.wilsonPlaq
    have hs_c : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    have hΦ_c := continuous_plaqCubeCellField hs_c (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    refine ⟨hb_card, hs_card, fun W ↦ ?_⟩
    exact (freeSeam_zero_decoupling_and_exact_ftc_diff hs_c (β_sc m) D hΦ_c W hΦ_int).2.2.1

/-- **CWMP3b (`all20_cwmp_pyr_and_freeSeam_hoffB_weld`):**
    All-20-family (`CompactSimpleGaugeFamily`) synthesis furnishing `(G_F, L_F, FC_F)`
    with `L_F.quotientDatum = tag.toCentralQuotientDatum`, eventual curved Wilson + Haar
    midpoint convexity on `B(0, 2 * R₀)`, exact `t = 0` free-seam decoupling (`hcw_shift = 0`),
    and direct `BIGS4b` pyramid-collar weld to quarter-box `hoffB`! -/
theorem all20_cwmp_pyr_and_freeSeam_hoffB_weld (tag : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (FC_F : FaithfulGaugeCarrier G_F tag.faithfulRepDim),
      L_F.quotientDatum = tag.toCentralQuotientDatum ∧
      0 < killingRatio L_F / 384 ∧
      ∀ {ℓ_conf c_0 : ℝ} {M₁ R₀ : ℕ} [NeZero M₁]
        {β_sc : ℕ → ℝ} {K : ℕ → ℕ},
        0 < ℓ_conf → 0 < c_0 → 1 ≤ R₀ →
        Tendsto β_sc atTop atTop → Tendsto K atTop atTop →
        (∀ᶠ m : ℕ in atTop,
          2 * (2 * R₀) + 2 < twoLoopTorusSide M₁ K m ∧
          ∀ x y : Fin (dynBallLinkCount (twoLoopTorusSide M₁ K m) (2 * R₀) 0 *
              lieDimSubgroup (carrierRange L_F) (isClosed_carrierRange L_F)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-(c_0 / Real.sqrt (β_sc m)))
              (c_0 / Real.sqrt (β_sc m))) →
            (∀ i, y i ∈ Set.Icc (-(c_0 / Real.sqrt (β_sc m)))
              (c_0 / Real.sqrt (β_sc m))) →
            curvedBallCubeNegLogDensity L_F (β_sc m) (twoLoopTorusSide M₁ K m)
                (2 * R₀) 0 1 (fun i ↦ (x i + y i) / 2) ≤
              (curvedBallCubeNegLogDensity L_F (β_sc m) (twoLoopTorusSide M₁ K m)
                  (2 * R₀) 0 1 x +
                curvedBallCubeNegLogDensity L_F (β_sc m) (twoLoopTorusSide M₁ K m)
                  (2 * R₀) 0 1 y) / 2 -
                (1 / 16 : ℝ) * flatMaxwellQuadForm L_F (β_sc m)
                  (twoLoopTorusSide M₁ K m) (2 * R₀) 0 (x - y)) ∧
        (∀ (M R : ℕ) [NeZero M], 2 ≤ R → 4 * R + 4 ≤ M →
          ∀ (D : Finset (Site4D (cube4 M))),
            (∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D) →
          ∀ (β : ℝ) (W : Link4D (cube4 M) → G_F),
            domSeamCondExpect G_F FC_F.wilsonPlaq β M D 0
                (plaqCubeCellField FC_F.wilsonPlaq 0) W =
              fullSeamInterpExpect G_F FC_F.wilsonPlaq β M D 0
                (plaqCubeCellField FC_F.wilsonPlaq 0)) := by
  obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F, hq, hdec, _⟩ :=
    all20_freeSeam_decoupling_and_hcwFree_hoffB tag
  let _ := i1; let _ := i2; let _ := i3; let _ := i4
  let _ := i5; let _ := i6; let _ := i7; let _ := i8
  refine ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F, hq,
    div_pos (killingRatio_pos L_F) (by norm_num),
    fun {ℓ_conf c_0} {M₁ R₀} _ {β_sc K} hℓ hc_0 hR₀ hβ_top hK_top ↦ ⟨?_, hdec⟩⟩
  have hm := (pyr_collar_freeSeam_and_stopping_hoffB_master_weld
    (M₁ := M₁) L_F FC_F hℓ hc_0 hβ_top hK_top hR₀).1
  filter_upwards [hm] with m h
  exact ⟨h.1, h.2.2.1⟩

/-- Link predicate for the two-layer collar `m + 1 ≤ torusInfDist M z e.1 ≤ m + 2`
    around `B_m(z)` on `cube4 M`. -/
def twoLayerCollarLinkPred (M m : ℕ) (z : Site4D (cube4 M)) (e : Link4D (cube4 M)) : Prop :=
  ¬ ballLinkPred M m z e ∧ ballLinkPred M (m + 2) z e

/-- Decidability of `twoLayerCollarLinkPred M m z`. -/
instance instDecidablePredTwoLayerCollarLink (M m : ℕ) (z : Site4D (cube4 M)) :
    DecidablePred (twoLayerCollarLinkPred M m z) :=
  fun e ↦ inferInstanceAs (Decidable (¬ ballLinkPred M m z e ∧ ballLinkPred M (m + 2) z e))

/-- All plaquettes on `cube4 M` whose four links lie in `twoLayerCollarLinkPred M m z`
    (covering all `8` axial collar faces `±(m + 1) e_μ`, `μ : Fin 4`). -/
def twoLayerCollarPlaqs (M m : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter fun p ↦
    twoLayerCollarLinkPred M m z (p.1, p.2.1.1) ∧
    twoLayerCollarLinkPred M m z (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∧
    twoLayerCollarLinkPred M m z (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∧
    twoLayerCollarLinkPred M m z (p.1, p.2.1.2)

/-- Canonical perpendicular coordinate plane `(α, ν)` (`α < ν`, `α ≠ μ`, `ν ≠ μ`)
    to axis `μ`. -/
def axialPerpPlane4D (μ : Fin 4) : {q : Fin 4 × Fin 4 // q.1 < q.2} :=
  if μ = 0 then ⟨(1, 2), by decide⟩
  else if μ = 1 then ⟨(0, 2), by decide⟩
  else ⟨(0, 1), by decide⟩

/-- Base site `z ± (m + 1) e_μ` on the `8` axial collar faces around `z` (`b = true` for `+`,
    `b = false` for `-`). -/
def axialCollarSite4D {M : ℕ} (m : ℕ) (z : Site4D (cube4 M)) (μ : Fin 4) (b : Bool) :
    Site4D (cube4 M) :=
  fun ρ ↦
    if ρ = μ then
      if b then siteCoordCwmp z μ + ((m + 1 : ℕ) : ZMod M)
      else siteCoordCwmp z μ - ((m + 1 : ℕ) : ZMod M)
    else siteCoordCwmp z ρ

private lemma siteCoordCwmp_axialCollarSite4D {M : ℕ} (m : ℕ) (z : Site4D (cube4 M))
    (μ : Fin 4) (b : Bool) (ρ : Fin 4) :
    siteCoordCwmp (axialCollarSite4D m z μ b) ρ =
      if ρ = μ then
        if b then siteCoordCwmp z μ + ((m + 1 : ℕ) : ZMod M)
        else siteCoordCwmp z μ - ((m + 1 : ℕ) : ZMod M)
      else siteCoordCwmp z ρ :=
  rfl

/-- Tangential collar plaquette `(axialCollarSite4D m z μ b, axialPerpPlane4D μ)` on each of
    the `8` axial faces `±(m + 1) e_μ` (`μ : Fin 4`, `b : Bool`). -/
def axialCollarPlaq4D {M : ℕ} (m : ℕ) (z : Site4D (cube4 M)) (μ : Fin 4) (b : Bool) :
    Plaquette4D (cube4 M) :=
  (axialCollarSite4D m z μ b, axialPerpPlane4D μ)

/-- Scale-smoothed plaquette deficit across all plaquettes of `twoLayerCollarPlaqs M m z`. -/
def twoLayerCollarDeficit4D {G : Type*} [Group G] (s : G → ℝ) (M m : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) : ℝ :=
  ((twoLayerCollarPlaqs M m z).card : ℝ)⁻¹ *
    ∑ p ∈ twoLayerCollarPlaqs M m z, (s 1 - s (plaquetteHolonomy4D U p))

/-- Same-collar good event `{U | twoLayerCollarDeficit4D s M m z U < δ_col}`. -/
def twoLayerCollarGoodEvent4D {G : Type*} [Group G] (s : G → ℝ) (δ_col : ℝ)
    (M m : ℕ) [NeZero M] (z : Site4D (cube4 M)) : Set (Link4D (cube4 M) → G) :=
  {U | twoLayerCollarDeficit4D s M m z U < δ_col}

/-- Same-collar Riccati potential (`0` for `r ≤ R`, and
    `C_pot * (R / r)^4 * twoLayerCollarDeficit4D s M r z U` for `R < r`):
    for `R < r` (`1 ≤ R`), `r + 2 ≤ 2 * r` places `V r` strictly inside `B_{2r}(z) \ B_r(z)`,
    while `V (2 * r)` reads the exact `{2r + 1, 2r + 2}` collar of `B_{2r}(z)`. -/
def sameCollarRiccatiPot4D {G : Type*} [Group G] (s : G → ℝ) (C_pot : ℝ)
    (M R r : ℕ) [NeZero M] (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) : ℝ :=
  if r ≤ R then 0
  else C_pot * ((R : ℝ) / (r : ℝ)) ^ 4 * twoLayerCollarDeficit4D s M r z U

private lemma torusCoordDist_add_and_sub_natCast_cwmp {M k : ℕ} [NeZero M]
    (h2k : 2 * k < M) (c : ZMod M) :
    torusCoordDist M c (c + (k : ZMod M)) = k ∧
    torusCoordDist M c (c - (k : ZMod M)) = k := by
  have hkM : k < M := by omega
  have hval : ((k : ZMod M)).val = k := ZMod.val_natCast_of_lt hkM
  have hmin_k : min (-(k : ZMod M)).val (k : ZMod M).val = k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hcast : ((M - k : ℕ) : ZMod M) + (k : ZMod M) = 0 := by
        rw [← Nat.cast_add, show M - k + k = M by omega, ZMod.natCast_self]
      have hneg : (-(k : ZMod M)).val = M - k := by
        rw [← eq_neg_of_add_eq_zero_left hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [hval, hneg]; omega
  refine ⟨?_, ?_⟩
  · unfold torusCoordDist
    rw [show c - (c + (k : ZMod M)) = -(k : ZMod M) by ring,
      show (c + (k : ZMod M)) - c = (k : ZMod M) by ring]
    exact hmin_k
  · unfold torusCoordDist
    rw [show c - (c - (k : ZMod M)) = (k : ZMod M) by ring,
      show (c - (k : ZMod M)) - c = -(k : ZMod M) by ring, min_comm]
    exact hmin_k

/-- **CWMP3c (`sameCollar_twoLayer_riccati_locality_and_cascade`):**
    All-direction `{2r + 1, 2r + 2}` same-collar Riccati potential and good-event locality
    eliminating outer `5r` cages (`§9CG.7`):
    1. **All-8-Face Non-Vacuity:** Whenever `1 ≤ m` and `2 * m + 5 ≤ M`, all `8` axial collar
       plaquettes `axialCollarPlaq4D m z μ b` (`μ : Fin 4`, `b : Bool`) belong to
       `twoLayerCollarPlaqs M m z` and `8 ≤ (twoLayerCollarPlaqs M m z).card`;
    2. **Exact `{2r + 1, 2r + 2}` Collar Locality & Outer-Cutoff Immunity:** For every `r : ℕ`,
       `twoLayerCollarGoodEvent4D s δ_col M (2 * r) z` is open, Borel-measurable, and
       gauge-invariant, `sameCollarRiccatiPot4D s C_pot M R (2 * R) z W =
       (C_pot / 16) * twoLayerCollarDeficit4D s M (2 * R) z W`, and any `W₁, W₂` agreeing on
       `{2r + 1, 2r + 2}` collar links satisfy both `V (2 * r) W₁ = V (2 * r) W₂` and
       `(W₁ ∈ E_sh r ↔ W₂ ∈ E_sh r)`;
    3. **Strict Interior Annulus Support Inside `B_{2r}(z)`:** For every `r ≥ R`,
       `sameCollarRiccatiPot4D s C_pot M R r z` depends **only** on interior annulus links
       `¬ ballLinkPred M r z e ∧ ballLinkPred M (2 * r) z e` and vanishes identically on the
       trivial interior fibre `patchBallLinks M (2 * r) z 1 W` for **every** exterior `W`;
    4. **`RP2` `256 / 255` Dyadic Shell MGF Cascade (`ymExpect4D`):** Wires
       `sameCollarRiccatiPot4D` and `twoLayerCollarGoodEvent4D` directly into
       `ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff`. -/
theorem sameCollar_twoLayer_riccati_locality_and_cascade
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g h : G, s (g * h * g⁻¹) = s h)
    (β C_pot δ_col : ℝ) {M R R_cut : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) :
    (∀ {m : ℕ}, 1 ≤ m → 2 * m + 5 ≤ M →
      (∀ (μ : Fin 4) (b : Bool),
        axialCollarPlaq4D m z μ b ∈ twoLayerCollarPlaqs M m z) ∧
      8 ≤ (twoLayerCollarPlaqs M m z).card) ∧
    ((∀ W : Link4D (cube4 M) → G,
        sameCollarRiccatiPot4D s C_pot M R (2 * R) z W =
          (C_pot / 16) * twoLayerCollarDeficit4D s M (2 * R) z W) ∧
      ∀ r : ℕ,
        IsOpen (twoLayerCollarGoodEvent4D s δ_col M (2 * r) z) ∧
        MeasurableSet (twoLayerCollarGoodEvent4D s δ_col M (2 * r) z) ∧
        (∀ (γ : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G),
          gaugeTransform4D γ W ∈ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z ↔
            W ∈ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z) ∧
        (∀ W₁ W₂ : Link4D (cube4 M) → G,
          (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e →
            ballLinkPred M (2 * r + 2) z e → W₁ e = W₂ e) →
          sameCollarRiccatiPot4D s C_pot M R (2 * r) z W₁ =
            sameCollarRiccatiPot4D s C_pot M R (2 * r) z W₂ ∧
          (W₁ ∈ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z ↔
            W₂ ∈ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z))) ∧
    (∀ {r : ℕ}, R ≤ r →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M),
          ¬ ballLinkPred M r z e → ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        sameCollarRiccatiPot4D s C_pot M R r z U₁ =
          sameCollarRiccatiPot4D s C_pot M R r z U₂) ∧
      (∀ W : Link4D (cube4 M) → G,
        sameCollarRiccatiPot4D s C_pot M R r z (patchBallLinks M (2 * r) z 1 W) = 0)) ∧
    (∀ {Φ : (Link4D (cube4 M) → G) → ℝ}, Continuous Φ →
      ∀ (c C_sh t : ℝ),
        (∀ r : ℕ, R ≤ r → r < R_cut →
          ∀ W ∈ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z,
            ballCondExpect G s β M (2 * r) z
              (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U +
                sameCollarRiccatiPot4D s C_pot M R r z U)) W ≤
              Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                sameCollarRiccatiPot4D s C_pot M R (2 * r) z W)) →
        ymExpect4D G s β (cube4 M)
            ((⋂ j ∈ Finset.range (dyadicStepsTo R hR R_cut),
                twoLayerCollarGoodEvent4D s δ_col M (2 * (2 ^ j * R)) z).indicator
              (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c)))) ≤
          Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
            ymExpect4D G s β (cube4 M)
              (fun U ↦ Real.exp (t * (ballCondExpect G s β M
                  (2 ^ (dyadicStepsTo R hR R_cut) * R) z Φ U - c) +
                sameCollarRiccatiPot4D s C_pot M R
                  (2 ^ (dyadicStepsTo R hR R_cut) * R) z U))) := by
  have hdef_c : ∀ m : ℕ, Continuous (twoLayerCollarDeficit4D s M m z) := fun m ↦ by
    unfold twoLayerCollarDeficit4D
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
  have hdef_congr : ∀ (m : ℕ) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M),
        ¬ ballLinkPred M m z e → ballLinkPred M (m + 2) z e → U₁ e = U₂ e) →
      twoLayerCollarDeficit4D s M m z U₁ = twoLayerCollarDeficit4D s M m z U₂ :=
    fun m U₁ U₂ hU ↦ by
      unfold twoLayerCollarDeficit4D
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [twoLayerCollarPlaqs, Finset.mem_filter] at hp
      obtain ⟨_, h1, h2, h3, h4⟩ := hp
      unfold plaquetteHolonomy4D; dsimp only
      rw [hU _ h1.1 h1.2, hU _ h2.1 h2.2, hU _ h3.1 h3.2, hU _ h4.1 h4.2]
  have hdef_inv : ∀ (m : ℕ) (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
       twoLayerCollarDeficit4D s M m z (gaugeTransform4D γ U) =
        twoLayerCollarDeficit4D s M m z U := fun m γ U ↦ by
    unfold twoLayerCollarDeficit4D
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: All 8 axial faces belong to `twoLayerCollarPlaqs M m z` and `card ≥ 8`
    intro m hm1 hM5
    have hperp_ne : ∀ μ : Fin 4,
        (axialPerpPlane4D μ).1.1 ≠ μ ∧ (axialPerpPlane4D μ).1.2 ≠ μ :=
      fun μ ↦ by fin_cases μ <;> decide
    have hdist_base : ∀ (μ : Fin 4) (b : Bool),
        torusInfDist M z (axialCollarSite4D m z μ b) = m + 1 := fun μ b ↦ by
      have hc_μ : torusCoordDist M (siteCoordCwmp z μ)
          (siteCoordCwmp (axialCollarSite4D m z μ b) μ) = m + 1 := by
        rw [siteCoordCwmp_axialCollarSite4D]
        simp only [↓reduceIte]
        have hd := torusCoordDist_add_and_sub_natCast_cwmp (M := M) (k := m + 1)
          (by omega) (siteCoordCwmp z μ)
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hd.2
        · exact hd.1
      apply le_antisymm
      · unfold torusInfDist
        refine Finset.sup_le fun ρ _ ↦ ?_
        change torusCoordDist M (siteCoordCwmp z ρ)
          (siteCoordCwmp (axialCollarSite4D m z μ b) ρ) ≤ m + 1
        by_cases hρ : ρ = μ
        · subst hρ; exact hc_μ.le
        · rw [siteCoordCwmp_axialCollarSite4D]
          simp only [hρ, ↓reduceIte, torusCoordDist, sub_self, ZMod.val_zero, min_self]
          omega
      · rw [← hc_μ]
        unfold torusInfDist
        exact Finset.le_sup (f := fun ν : Fin 4 ↦
          torusCoordDist M (z ν) (axialCollarSite4D m z μ b ν)) (Finset.mem_univ μ)
    have hdist_shift : ∀ (μ α : Fin 4) (b : Bool), α ≠ μ →
        torusInfDist M z (shiftSite4D (axialCollarSite4D m z μ b) α) = m + 1 :=
      fun μ α b hαμ ↦ by
        have hc_μ : torusCoordDist M (siteCoordCwmp z μ)
            (siteCoordCwmp (shiftSite4D (axialCollarSite4D m z μ b) α) μ) = m + 1 := by
          rw [siteCoordCwmp_shiftSite4D]
          simp only [hαμ.symm, ↓reduceIte]
          rw [siteCoordCwmp_axialCollarSite4D]
          simp only [↓reduceIte]
          have hd := torusCoordDist_add_and_sub_natCast_cwmp (M := M) (k := m + 1)
            (by omega) (siteCoordCwmp z μ)
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hd.2
          · exact hd.1
        apply le_antisymm
        · unfold torusInfDist
          refine Finset.sup_le fun ρ _ ↦ ?_
          change torusCoordDist M (siteCoordCwmp z ρ)
            (siteCoordCwmp (shiftSite4D (axialCollarSite4D m z μ b) α) ρ) ≤ m + 1
          rw [siteCoordCwmp_shiftSite4D]
          by_cases hρα : ρ = α
          · subst hρα
            simp only [↓reduceIte]
            rw [siteCoordCwmp_axialCollarSite4D]
            simp only [hαμ, ↓reduceIte]
            have hd1 := (torusCoordDist_add_and_sub_natCast_cwmp (M := M) (k := 1)
              (by omega) (siteCoordCwmp z ρ)).1
            simpa only [Nat.cast_one] using hd1.le.trans (by omega)
          · simp only [hρα, ↓reduceIte]
            by_cases hρμ : ρ = μ
            · subst hρμ
              rw [siteCoordCwmp_axialCollarSite4D]
              simp only [↓reduceIte]
              have hd := torusCoordDist_add_and_sub_natCast_cwmp (M := M) (k := m + 1)
                (by omega) (siteCoordCwmp z ρ)
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact hd.2.le
              · exact hd.1.le
            · rw [siteCoordCwmp_axialCollarSite4D]
              simp only [hρμ, ↓reduceIte, torusCoordDist, sub_self, ZMod.val_zero, min_self]
              omega
        · rw [← hc_μ]
          unfold torusInfDist
          exact Finset.le_sup (f := fun ν : Fin 4 ↦
            torusCoordDist M (z ν) (shiftSite4D (axialCollarSite4D m z μ b) α ν))
            (Finset.mem_univ μ)
    have hmem_all : ∀ (μ : Fin 4) (b : Bool),
        axialCollarPlaq4D m z μ b ∈ twoLayerCollarPlaqs M m z := fun μ b ↦ by
      rw [twoLayerCollarPlaqs, Finset.mem_filter]
      obtain ⟨hne1, hne2⟩ := hperp_ne μ
      have hb0 := hdist_base μ b
      have hb1 := hdist_shift μ (axialPerpPlane4D μ).1.1 b hne1
      have hb2 := hdist_shift μ (axialPerpPlane4D μ).1.2 b hne2
      have hpred : ∀ {x : Site4D (cube4 M)} (ν : Fin 4),
          torusInfDist M z x = m + 1 → twoLayerCollarLinkPred M m z (x, ν) :=
        fun {x} ν hx ↦ ⟨by change ¬ (torusInfDist M z x ≤ m); omega,
          by change torusInfDist M z x ≤ m + 2; omega⟩
      exact ⟨Finset.mem_univ _, hpred _ hb0, hpred _ hb1, hpred _ hb2, hpred _ hb0⟩
    refine ⟨hmem_all, ?_⟩
    let f_ax : Fin 4 × Bool → Plaquette4D (cube4 M) :=
      fun q ↦ axialCollarPlaq4D m z q.1 q.2
    have hinj : Function.Injective f_ax := by
      rintro ⟨μ₁, b₁⟩ ⟨μ₂, b₂⟩ heq
      have hsite : axialCollarSite4D m z μ₁ b₁ = axialCollarSite4D m z μ₂ b₂ :=
        congrArg Prod.fst heq
      have hμ_eq : μ₁ = μ₂ := by
        by_contra hne
        have hd_lhs : torusCoordDist M (siteCoordCwmp z μ₁)
            (siteCoordCwmp (axialCollarSite4D m z μ₁ b₁) μ₁) = m + 1 := by
          rw [siteCoordCwmp_axialCollarSite4D]; simp only [↓reduceIte]
          have hd := torusCoordDist_add_and_sub_natCast_cwmp (M := M) (k := m + 1)
            (by omega) (siteCoordCwmp z μ₁)
          cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hd.2
          · exact hd.1
        have hd_rhs : torusCoordDist M (siteCoordCwmp z μ₁)
            (siteCoordCwmp (axialCollarSite4D m z μ₂ b₂) μ₁) = 0 := by
          rw [siteCoordCwmp_axialCollarSite4D]
          simp only [hne, ↓reduceIte, torusCoordDist, sub_self, ZMod.val_zero, min_self]
        rw [hsite] at hd_lhs
        omega
      subst hμ_eq
      have hb_eq : b₁ = b₂ := by
        by_contra hb_ne
        have hc_eq : siteCoordCwmp (axialCollarSite4D m z μ₁ b₁) μ₁ =
            siteCoordCwmp (axialCollarSite4D m z μ₁ b₂) μ₁ :=
          congrArg (fun x ↦ siteCoordCwmp x μ₁) hsite
        rw [siteCoordCwmp_axialCollarSite4D, siteCoordCwmp_axialCollarSite4D] at hc_eq
        simp only [↓reduceIte] at hc_eq
        have h2m2 : ((2 * m + 2 : ℕ) : ZMod M) = 0 := by
          cases b₁ <;> cases b₂
          · exact (hb_ne rfl).elim
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc_eq
            push_cast at hc_eq ⊢; linear_combination -hc_eq
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc_eq
            push_cast at hc_eq ⊢; linear_combination hc_eq
          · exact (hb_ne rfl).elim
        have hval := congrArg ZMod.val h2m2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
      subst hb_eq; rfl
    have hsub : Finset.univ.image f_ax ⊆ twoLayerCollarPlaqs M m z := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact hmem_all q.1 q.2
    have hcard_img : (Finset.univ.image f_ax).card = 8 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      decide
    exact hcard_img ▸ Finset.card_le_card hsub
  · -- Part 2: Exact `{2r + 1, 2r + 2}` collar locality & `(C_pot / 16)` scaling at `2 * R`
    refine ⟨fun W ↦ ?_, fun r ↦ ?_⟩
    · unfold sameCollarRiccatiPot4D
      have hnot : ¬ (2 * R ≤ R) := by omega
      simp only [hnot, ↓reduceIte]
      have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
      have hdiv : ((R : ℝ) / ((2 * R : ℕ) : ℝ)) ^ 4 = 1 / 16 := by
        push_cast; field_simp [hR_ne]; ring
      rw [hdiv]; ring
    · have hop : IsOpen (twoLayerCollarGoodEvent4D s δ_col M (2 * r) z) :=
        isOpen_lt (hdef_c (2 * r)) continuous_const
      refine ⟨hop, hop.measurableSet, fun γ W ↦ ?_, fun W₁ W₂ hW ↦ ?_⟩
      · change twoLayerCollarDeficit4D s M (2 * r) z (gaugeTransform4D γ W) < δ_col ↔
          twoLayerCollarDeficit4D s M (2 * r) z W < δ_col
        rw [hdef_inv]
      · have heq := hdef_congr (2 * r) W₁ W₂ hW
        refine ⟨?_, ?_⟩
        · unfold sameCollarRiccatiPot4D
          by_cases hr : 2 * r ≤ R
          · simp [hr]
          · simp only [hr, ↓reduceIte, heq]
        · change twoLayerCollarDeficit4D s M (2 * r) z W₁ < δ_col ↔
            twoLayerCollarDeficit4D s M (2 * r) z W₂ < δ_col
          rw [heq]
  · -- Part 3: Strict interior annulus locality inside `B_{2r}(z)` for `R ≤ r`
    intro r hrR
    have hann_congr : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M),
          ¬ ballLinkPred M r z e → ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        sameCollarRiccatiPot4D s C_pot M R r z U₁ =
          sameCollarRiccatiPot4D s C_pot M R r z U₂ := fun U₁ U₂ hU ↦ by
      unfold sameCollarRiccatiPot4D
      by_cases hle : r ≤ R
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        have hr2 : 2 ≤ r := by omega
        have heq := hdef_congr r U₁ U₂ fun e hnot hle2 ↦
          hU e hnot (by
            unfold ballLinkPred at hle2 ⊢; omega)
        rw [heq]
    refine ⟨hann_congr, fun W ↦ ?_⟩
    have h1_eq := hann_congr (patchBallLinks M (2 * r) z 1 W) 1 fun e _ hb2 ↦ by
      unfold patchBallLinks; simp [hb2]
    rw [h1_eq]
    unfold sameCollarRiccatiPot4D
    by_cases hle : r ≤ R
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hdef1 : twoLayerCollarDeficit4D s M r z (1 : Link4D (cube4 M) → G) = 0 := by
        unfold twoLayerCollarDeficit4D
        have hsum0 : (∑ p ∈ twoLayerCollarPlaqs M r z,
            (s 1 - s (plaquetteHolonomy4D (1 : Link4D (cube4 M) → G) p))) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            unfold plaquetteHolonomy4D; simp
        rw [hsum0, mul_zero]
      rw [hdef1, mul_zero]
  · -- Part 4: Direct `RP2` `256 / 255` dyadic shell MGF cascade
    intro Φ hΦ c C_sh t hshell
    have hV_cont : ∀ r : ℕ, R ≤ r →
        Continuous (sameCollarRiccatiPot4D s C_pot M R r z) := fun r _ ↦ by
      unfold sameCollarRiccatiPot4D
      by_cases hle : r ≤ R
      · simp only [hle, ↓reduceIte]; exact continuous_const
      · simp only [hle, ↓reduceIte]; exact continuous_const.mul (hdef_c r)
    have hV_init : ∀ U : Link4D (cube4 M) → G,
        sameCollarRiccatiPot4D s C_pot M R R z U = 0 := fun _ ↦ by
      unfold sameCollarRiccatiPot4D; simp
    have hE_meas : ∀ r : ℕ, R ≤ r → r < R_cut →
        MeasurableSet (twoLayerCollarGoodEvent4D s δ_col M (2 * r) z) :=
      fun r _ _ ↦ (isOpen_lt (hdef_c (2 * r)) continuous_const).measurableSet
    have hE_ext : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
          (U₁ ∈ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z ↔
            U₂ ∈ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z) :=
      fun r _ _ U₁ U₂ hU ↦ by
        have heq := hdef_congr (2 * r) U₁ U₂ fun e hnot _ ↦ hU e hnot
        change twoLayerCollarDeficit4D s M (2 * r) z U₁ < δ_col ↔
          twoLayerCollarDeficit4D s M (2 * r) z U₂ < δ_col
        rw [heq]
    exact ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs β hR z hΦ c C_sh t
      (fun r ↦ sameCollarRiccatiPot4D s C_pot M R r z) hV_cont hV_init
      (fun r ↦ twoLayerCollarGoodEvent4D s δ_col M (2 * r) z) hE_meas hE_ext hshell

end PyramidAndFreeSeamMasterWeld


/-!
## Section 4 (`CWMP4`): Rule 15.6 Concrete `SU(2)` & `SU(3)` Instantiation and
Explicit `-Real.cos θ` Large-Angle Midpoint-Convexity Breakdown Foil
-/

section ConcreteSU2SU3AndCosineBreakdownFoil

private lemma cwmp_dirichlet_r1_at_one_ext
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ β_0 : ℝ, 0 < β_0 ∧
      ∀ {M : ℕ} [NeZero M], 6 < M → ∀ {β s : ℝ}, β_0 ≤ β → 0 ≤ s →
        (∫ u_in : Subtype (ballLinkPred M 2 0) → G,
            (ballForestExpCubeEvent L M 2 0 (1 / Real.sqrt β)).indicator
              (fun u_in ↦
                wilsonBoltzmann4D L.carrier.wilsonPlaq β
                  (patchBallLinks M 2 0 u_in 1) *
                Real.exp ((-s) *
                  ((1 - plaqCubeCellField L.carrier.wilsonPlaq 0
                      (patchBallLinks M 2 0 u_in 1)) -
                    cubeBoltzmannExpect
                      (dynBallLinkCount M 2 0 *
                        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                      (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
                      (curvedBallCubeNegLogDensity L β M 2 0 1)
                      (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) 0
                        (cubeVecToGroupField L M 2 0 1 x))))) u_in
            ∂(ballLinkHaar G M 2 0)) /
          ballCondPartition G L.carrier.wilsonPlaq β M 2 0 1 ≤
        Real.exp (s ^ 2 *
          (((256 * ballForestPoincareConst 2) / ((L.repDim : ℝ) * β)) *
            cubeBoltzmannExpect
              (dynBallLinkCount M 2 0 *
                lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
              (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
              (curvedBallCubeNegLogDensity L β M 2 0 1)
              (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) 0
                (cubeVecToGroupField L M 2 0 1 x)))) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨β_0, hβ0_pos, hm⟩ :=
    (dirichlet_ball_smallField_subgamma_mgf_unconditional L).2 1 zero_lt_one
  have h21 : (2 * 1 : ℕ) = 2 := rfl
  rw [h21] at hm
  refine ⟨β_0, hβ0_pos, fun {M} _ hM6 {β s} hβ hs ↦ ?_⟩
  have h1_ext : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M 2 0 e →
      frobNorm ((carrierOnto L ((1 : Link4D (cube4 M) → G) e)).1.1 - 1) ≤
        2 * (1 / Real.sqrt β) := fun _ _ ↦ by
    change frobNorm ((carrierOnto L 1).1.1 - 1) ≤ _
    rw [map_one]
    have h0 : ((1 : carrierRange L).1.1 - 1) = 0 := sub_self 1
    rw [h0, frobNorm_zero]; positivity
  have h1_onto : (fun e : Link4D (cube4 M) ↦
      carrierOnto L ((1 : Link4D (cube4 M) → G) e)) = 1 := by
    funext _; exact map_one _
  have hM_eq : 2 * 2 + 2 < M := by omega
  have hlo := (hm hM_eq 1 hβ h1_ext).2.2.2.2.2 0 hs
  simpa only [h1_onto] using hlo

/-- **CWMP4 (`su2_su3_cwmp_concrete_and_largeAngle_cosine_foil`):**
    Zero-hypothesis concrete verification combining:
    1. Curved Haar-Jacobian strong midpoint convexity (`0 < killingRatio / 384`) and
       hypothesis-free Dirichlet-ball small-field sub-Gamma MGF on both `SU2Group` and
       `SU3Group` (`SUNGroup 3`);
    2. Concrete `SU(2)` and `SU(3)` coupling-radii 8-face collar MGF bounds (`≤ exp 50`
       and `≤ exp 225` under `ymExpect4D`);
    3. Explicit large-angle foil proving `w(θ) := -Real.cos θ` strictly violates midpoint
       convexity on `[2 * Real.pi / 3, Real.pi]`:
       `((-Real.cos (2 * Real.pi / 3)) + (-Real.cos Real.pi)) / 2 = 3 / 4 <
        Real.sqrt 3 / 2 = -Real.cos ((2 * Real.pi / 3 + Real.pi) / 2)`. -/
theorem su2_su3_cwmp_concrete_and_largeAngle_cosine_foil :
    0 < killingRatio su2IsCompactConnectedSimpleLieGroup / 384 ∧
    0 < killingRatio su3IsCompactConnectedSimpleLieGroup / 384 ∧
    (∃ β_su2 : ℝ, 0 < β_su2 ∧
      ∀ {M : ℕ} [NeZero M], 6 < M → ∀ {β s : ℝ}, β_su2 ≤ β → 0 ≤ s →
        (∫ u_in : Subtype (ballLinkPred M 2 0) → SU2Group,
            (ballForestExpCubeEvent su2IsCompactConnectedSimpleLieGroup M 2 0
              (1 / Real.sqrt β)).indicator
              (fun u_in ↦
                wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (patchBallLinks M 2 0 u_in 1) *
                Real.exp ((-s) *
                  ((1 - plaqCubeCellField
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
                      (patchBallLinks M 2 0 u_in 1)) -
                    cubeBoltzmannExpect
                      (dynBallLinkCount M 2 0 *
                        lieDimSubgroup (carrierRange su2IsCompactConnectedSimpleLieGroup)
                          (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
                      (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
                      (curvedBallCubeNegLogDensity su2IsCompactConnectedSimpleLieGroup
                        β M 2 0 1)
                      (fun x ↦ 1 - plaqCubeCellField
                        (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 0
                        (cubeVecToGroupField su2IsCompactConnectedSimpleLieGroup
                          M 2 0 1 x))))) u_in
            ∂(ballLinkHaar SU2Group M 2 0)) /
          ballCondPartition SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β M 2 0 1 ≤
        Real.exp (s ^ 2 *
          (((256 * ballForestPoincareConst 2) /
              ((su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β)) *
            cubeBoltzmannExpect
              (dynBallLinkCount M 2 0 *
                lieDimSubgroup (carrierRange su2IsCompactConnectedSimpleLieGroup)
                  (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
              (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
              (curvedBallCubeNegLogDensity su2IsCompactConnectedSimpleLieGroup β M 2 0 1)
              (fun x ↦ 1 - plaqCubeCellField
                (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 0
                (cubeVecToGroupField su2IsCompactConnectedSimpleLieGroup M 2 0 1 x))))) ∧
    (∃ β_su3 : ℝ, 0 < β_su3 ∧
      ∀ {M : ℕ} [NeZero M], 6 < M → ∀ {β s : ℝ}, β_su3 ≤ β → 0 ≤ s →
        (∫ u_in : Subtype (ballLinkPred M 2 0) → SU3Group,
            (ballForestExpCubeEvent su3IsCompactConnectedSimpleLieGroup
              M 2 0 (1 / Real.sqrt β)).indicator
              (fun u_in ↦
                wilsonBoltzmann4D
                  su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (patchBallLinks M 2 0 u_in 1) *
                Real.exp ((-s) *
                  ((1 - plaqCubeCellField
                      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
                      (patchBallLinks M 2 0 u_in 1)) -
                    cubeBoltzmannExpect
                      (dynBallLinkCount M 2 0 *
                        lieDimSubgroup (carrierRange su3IsCompactConnectedSimpleLieGroup)
                          (isClosed_carrierRange su3IsCompactConnectedSimpleLieGroup))
                      (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
                      (curvedBallCubeNegLogDensity
                        su3IsCompactConnectedSimpleLieGroup β M 2 0 1)
                      (fun x ↦ 1 - plaqCubeCellField
                        (matrixPlaq su3IsCompactConnectedSimpleLieGroup) 0
                        (cubeVecToGroupField
                          su3IsCompactConnectedSimpleLieGroup M 2 0 1 x)))))
              u_in
            ∂(ballLinkHaar SU3Group M 2 0)) /
          ballCondPartition SU3Group
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β M 2 0 1 ≤
        Real.exp (s ^ 2 *
          (((256 * ballForestPoincareConst 2) /
              ((su3IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β)) *
            cubeBoltzmannExpect
              (dynBallLinkCount M 2 0 *
                lieDimSubgroup (carrierRange su3IsCompactConnectedSimpleLieGroup)
                  (isClosed_carrierRange su3IsCompactConnectedSimpleLieGroup))
              (-(1 / Real.sqrt β)) (1 / Real.sqrt β)
              (curvedBallCubeNegLogDensity
                su3IsCompactConnectedSimpleLieGroup β M 2 0 1)
              (fun x ↦ 1 - plaqCubeCellField
                (matrixPlaq su3IsCompactConnectedSimpleLieGroup) 0
                (cubeVecToGroupField
                  su3IsCompactConnectedSimpleLieGroup M 2 0 1 x))))) ∧
    (∀ {m R : ℕ} [NeZero (2 * m)], 2 ≤ m →
      ∀ {β c_tilt : ℝ}, 0 < β → 0 ≤ c_tilt → 48 * c_tilt * (R : ℝ) ^ 4 ≤ β →
        ymExpect4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq β (cube4 (2 * m))
          (fun W ↦ Real.exp (c_tilt *
            eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R W)) ≤ Real.exp 50 ∧
        ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
          β (cube4 (2 * m))
          (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D
            (sunFaithfulGaugeCarrier 3 (by decide)) (2 * m) R W)) ≤ Real.exp 225) ∧
    (-Real.cos ((2 * Real.pi / 3 + Real.pi) / 2) = Real.sqrt 3 / 2 ∧
      ((-Real.cos (2 * Real.pi / 3)) + (-Real.cos Real.pi)) / 2 = 3 / 4 ∧
      ((-Real.cos (2 * Real.pi / 3)) + (-Real.cos Real.pi)) / 2 <
        -Real.cos ((2 * Real.pi / 3 + Real.pi) / 2)) := by
  refine ⟨div_pos (killingRatio_pos su2IsCompactConnectedSimpleLieGroup) (by norm_num),
    div_pos (killingRatio_pos su3IsCompactConnectedSimpleLieGroup) (by norm_num),
    cwmp_dirichlet_r1_at_one_ext su2IsCompactConnectedSimpleLieGroup,
    cwmp_dirichlet_r1_at_one_ext su3IsCompactConnectedSimpleLieGroup,
    su2_su3_freeSeam_decoupling_and_eightFace_checks.2.1, ?_⟩
  have hmid_eq : (2 * Real.pi / 3 + Real.pi) / 2 = Real.pi - Real.pi / 6 := by ring
  have h23_eq : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  have hcos_mid : -Real.cos ((2 * Real.pi / 3 + Real.pi) / 2) = Real.sqrt 3 / 2 := by
    rw [hmid_eq, Real.cos_pi_sub, neg_neg, Real.cos_pi_div_six]
  have hcos_avg : ((-Real.cos (2 * Real.pi / 3)) + (-Real.cos Real.pi)) / 2 = 3 / 4 := by
    rw [h23_eq, Real.cos_pi_sub, neg_neg, Real.cos_pi_div_three, Real.cos_pi]
    norm_num
  refine ⟨hcos_mid, hcos_avg, ?_⟩
  rw [hcos_mid, hcos_avg]
  have hsq_lt : (3 / 4 : ℝ) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  nlinarith only [hsq_lt, Real.sqrt_nonneg 3]

end ConcreteSU2SU3AndCosineBreakdownFoil

end

end Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
