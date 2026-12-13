/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
import Aperanton.SharpnessFreeGaugeFixedFibreIdentity4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-!
# Two-Level Tower Joint Midpoint Coercivity and First-Level Schur Marginal Sub-Gaussian MGF in 4D
# (`TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D`)

## What this file proves

This module formalizes the first two-level (`N0 ← Nc ← Nf`) realization of the inductive ladder
step `MidpointCoercive` / `LSMC3` (`Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D`,
Root 851), proving **with zero open analytic, moment, Herbst, or log-Sobolev premises**:

1. **`TLJM1` (`midpointCoercive_boxMarginal_of_joint_penalty_step`,
   `midpointCoercive_boxMarginal_recovers_lsmc3`,
   `coarseBox_subgaussian_mgf_of_midpointCoercive`):**
   - Extends Root 851's `LSMC3` (`midpointCoercive_boxMarginal_of_ladder_step`) to a **joint**
     fine-and-coarse fibre penalty `P : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ` with
     joint midpoint
     defect `qP dx dy` and `y`-Lipschitz force `G_P * N₂ dy`, concluding
     `MidpointCoercive (boxMarginalNegLog D₁ a b (fun x y ↦ Ψ (φ x y) + P x y)) S qS
     (G'_Ψ + G_P) N₂` and recovering `LSMC3` identically when `P` is independent of `y`
     (`G_P = 0`);
   - Bridges `MidpointCoercive` on `[a_c, b_c]^{D₂}` (`κ * ∑_j (dy_j)^2 ≤ qS dy`, `0 < κ`,
     allowing distinct fine and coarse box radii!) directly to `boxProbExpect D₂ a_c b_c`
     centered sub-Gaussian MGF bounds `≤ Real.exp (L_lip ^ 2 * t ^ 2 / κ)`.

2. **`TLJM2` (`unitary_re_trace_sub_eq_and_abs_le`, `wilsonAction4D_canonicalCoarseBg_eq`,
   `linkL1EuclNorm`, `wilsonChartNegAction_firstDiff_force_le`,
   `wilsonChartNegAction_midpointCoercive`):**
   - **Exact zero-remainder unitary force identity (`PoC-22` `K1`)**: for all
     `A, B : Matrix.unitaryGroup (Fin d) ℂ`,
     `2 * ((Matrix.trace B.1).re - (Matrix.trace A.1).re) =
       frobNorm (A.1 - 1) ^ 2 - frobNorm (B.1 - 1) ^ 2`
     and `|(Matrix.trace B.1).re - (Matrix.trace A.1).re| ≤
       ((frobNorm (A.1 - 1) + frobNorm (B.1 - 1)) / 2) * frobNorm (B.1 - A.1)`;
   - **Exact 4-fold coarse Wilson action on `canonicalCoarseBg`**:
     `wilsonAction4D (matrixPlaq L) β (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) =
       4 * wilsonAction4D L.carrier.wilsonPlaq β V +
         72 * ((∏ μ, Nc μ : ℕ) : ℝ) * β * (L.repDim : ℝ)`;
   - **Base-level `T_0` (`MidpointCoercive` for `wilsonChartNegAction`)**: in the volume-free
     self-similar link-`ℓ¹` / Lie-`ℓ²` norm `linkL1EuclNorm L Nc Nf`, proves both the
     `|Nf|`-free force bound `36 * β * (2 * r_plaq + 6 * r_b)` around any `2 * r_plaq`-small-plaq
     background and full `MidpointCoercive` around any `2 * r_bg`-small-link background `V_bg`
     with defect `wilsonChartDefect` (which can be negative along zero-curl gauge modes, as
     designed in Root 851).

3. **`TLJM3` (`canonicalCoarseGroupBg`, `twoLevelCanonicalChartMap`,
   `twoLevelCanonicalChartMap_zero_right`, `twoLevelCanonicalChartMap_groupField_eq`,
   `bchLogVec_midpoint_sub_le`, `bchLogVec_diff_sub_add_le`,
   `twoLevelCanonicalChartMap_midpoint_l1_le`, `twoLevelCanonicalChartMap_y_diff_l1_le`):**
   - Constructs the explicit two-level non-tree chart map `φ = twoLevelCanonicalChartMap` across
     `N0 ← Nc ← Nf`, proving `φ x 0 = x`, exact group-field equivalence with
     `canonicalCoarseGroupBg hNf (V_1(y)) * exp(x)`, the dimension-free Duhamel/bi-Lipschitz BCH
     midpoint bound `40 * (‖dx_w‖^2 + ‖dy_ℓ‖^2)` (`PoC-22` `K2`, yielding `LSMC3`
     input `(i)`
     with **zero lattice-volume factor** in `linkL1EuclNorm`!), linear displacement comparison,
     and the `24 * linkL1EuclNorm` `y`-difference bound (`LSMC3` input `(iv)`).

4. **`TLJM4` (`canonicalEuclLift`, `twoLevel_linear_plaq_stapled_coercive`,
   `kappaTwoLevelCoarse`, `kappaTwoLevelCoarse_pos_and_zero_foil`,
   `twoLevelSoftBlockLadder_midpointCoercive_and_marginal_mgf`):**
   - Proves the volume-uniform two-level (`N0 ← Nc ← Nf`) `2 × 2` block coercivity inequality
     (`LSMC3` input `(iii)`) bounding **both** `∑_{w₁} ‖W₁ w₁‖^2` and
     `∑_{w₀} ‖X w₀‖^2` in
     terms of fine `linPlaqCurl (X_ext + lift Y)`, level-0 `linStapledAvg X_ext`, and level-1
     `linStapledAvg Y`;
   - Welds `(i)`–`(iv)` through `TLJM1` to prove `MidpointCoercive` (in the self-similar norm
     `linkL1EuclNorm L N0 Nc`) and centered sub-Gaussian coarse-dipole MGF bounds for the level-1
     marginal effective potential under the two-level soft-block + Haar-Jacobian fibre penalty.

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hmgf` and `hoffB` are NOT PROVED.
- `TLJM2`'s `wilsonChartNegAction_midpointCoercive` asks `2 * r_bg`-link smallness of the
  background `V_bg` (whereas `wilsonChartNegAction_firstDiff_force_le` asks only `2 * r_plaq`
  plaquette smallness), and `TLJM4`'s concrete weld uses the soft-block quadratic Lie penalty
  `(β / 2) * a * ∑ ‖…‖^2` + Haar Jacobians at levels `0` and `1` (the curved
  `-log stapledBlockKer`
  two-level penalty transfer, Root 850's free-sharpness `b` gauge-averaged kernel convexity, the
  many-cell chessboard polymer sum, and the Brascamp–Lieb Hessian constant-loss step across
  `j ≫ √β` levels are not proved here).
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.
GRADE AT ENTRY (2026-12-07, the desk; root 862). (UNB) is not proved; (A) is not proved; hmgf and
hoffB are not proved.

WHAT IT HOLDS, WITH NO ANALYTIC PREMISE: A TOOL. IT BINDS NO LATTICE MEASURE.
(1) TLJM1: root 851's ladder step LSMC3 with a penalty that depends on the fine and the coarse
    variable jointly (midpointCoercive_boxMarginal_of_joint_penalty_step); its known answer (a
    penalty free of the coarse variable returns LSMC3); and the passage from MidpointCoercive
    with a modulus kappa on a coarse box to the centred moment bound exp(L^2 t^2 / kappa) of
    boxProbExpect (coarseBox_subgaussian_mgf_of_midpointCoercive).
(2) TLJM2: an exact identity for the real traces of two unitary matrices; the Wilson action of
    the canonical coarse background is 4 times the coarse action plus a constant; T_0: the
    Wilson action in the chart around a background with SMALL LINKS is MidpointCoercive in a
    norm free of the volume (wilsonChartNegAction_midpointCoercive), and its first differences
    are bounded around a background with small plaquettes.
(3) TLJM3: the chart map of two levels N0 <- Nc <- Nf (twoLevelCanonicalChartMap), its midpoint
    error 40 (|dx|^2 + |dy|^2) and its coarse difference bound, with no volume factor.
(4) TLJM4: a linear coercivity inequality of two levels
    (twoLevel_linear_plaq_stapled_coercive) and the weld: for the density
    [Wilson action in the chart + quadratic block penalty of sharpness a_0 + Haar Jacobians]
    the marginal over the fine box is MidpointCoercive at the level 1, and with the level-1
    penalty of sharpness a_1 it is midpoint strongly convex with the modulus
    kappa = beta_0 a_1 / 2048 + killingRatio / 48; hence a centred moment bound of
    boxProbExpect for Lipschitz functions of the coarse chart (that last conjunct takes the
    continuity of the marginal as a hypothesis).

WHAT IT IS NOT.
- The penalty is the QUADRATIC block penalty in the chart (fibreSoftHaarPenalty), not the
  tower's kernel stapledBlockKer. The statements are about boxProbExpect of an explicit
  density; no theorem of the module names iterTowerExpect4D, condFluctExpect or ymExpect4D.
- The background of the level 1 has small LINKS (frobNorm (V - 1) <= 2 r_bg on every link),
  not small plaquettes.
- ONE step, with scalar constants: the curl defect of the level 1 carries the factor
  min (1/73776, a_0/144) and the modulus the factor a_1 / 2048, with a_1 <= 1e-6 and
  1000 a_1 <= a_0. A factor per level is the loss the note of 19:35 EST names (section 10 (a)
  of the proof line): this step is not a rung that can be repeated beta times.
- Radii: sqrt(m) (r_f + r_c) + r_bg <= a_1 / (64e12 d), at most 7.9e-21 (d >= 2).

THE FORGED CONTROL fails on its claim (linarith cannot prove kappa <= 0 at a_1 = 0, where
kappa = killingRatio / 48 > 0).
-/

set_option autoImplicit false

namespace Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D

noncomputable section

/-!
## Section 1 (`TLJM1`): Joint-Penalty Ladder Step
   (`midpointCoercive_boxMarginal_of_joint_penalty_step`)
   and Coarse-Box Sub-Gaussian MGF Bridge (`coarseBox_subgaussian_mgf_of_midpointCoercive`)
-/

/-- **`TLJM1a` (`midpointCoercive_boxMarginal_of_joint_penalty_step`).**
    Joint-`(x, y)`-penalty generalization of Root 851's `LSMC3`: if `Ψ` satisfies
    `MidpointCoercive Ψ C qΨ G N`, the chart map `φ x y` is affine up to `r dx dy / 8` in `N`,
    the joint fibre penalty `P x y` has joint midpoint defect `qP dx dy` and `y`-first-difference
    bound `G_P * N₂ dy`, and block coercivity
    `qS dy ≤ qΨ dφ + qP dx dy - G * r dx dy` holds,
    then `boxMarginalNegLog D₁ a b (fun x y ↦ Ψ (φ x y) + P x y)` satisfies
    `MidpointCoercive _ S qS (G'_Ψ + G_P) N₂`. -/
theorem midpointCoercive_boxMarginal_of_joint_penalty_step
    {a b : ℝ} (hlt : a < b) (D₁ D₂ n : ℕ)
    {Ψ : (Fin n → ℝ) → ℝ} {C : Set (Fin n → ℝ)}
    {qΨ : (Fin n → ℝ) → ℝ} {G : ℝ}
    (hG : 0 ≤ G) {N : (Fin n → ℝ) → ℝ} (hT : MidpointCoercive Ψ C qΨ G N)
    {φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → (Fin n → ℝ)}
    {P qP r : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ}
    {qS : (Fin D₂ → ℝ) → ℝ} {S : Set (Fin D₂ → ℝ)}
    {G'_Ψ G_P : ℝ} {N₂ : (Fin D₂ → ℝ) → ℝ}
    (hc : ∀ y : Fin D₂ → ℝ, Continuous fun x ↦ Ψ (φ x y) + P x y)
    (hφC : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, φ x y ∈ C)
    (hφmid : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        (fun k ↦ (φ x y k + φ x' y' k) / 2) ∈ C ∧
        φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ∈ C ∧
        N (fun k ↦ φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) k -
            (φ x y k + φ x' y' k) / 2) ≤
          r (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) / 8)
    (hPmid : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        P (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
          (P x y + P x' y') / 2 - qP (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) / 8)
    (hcoer : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        qS (fun j ↦ y j - y' j) ≤
          qΨ (fun k ↦ φ x y k - φ x' y' k) +
            qP (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) -
            G * r (fun i ↦ x i - x' i) (fun j ↦ y j - y' j))
    (hlipΨ : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, ∀ y' ∈ S,
      |Ψ (φ x y) - Ψ (φ x y')| ≤ G'_Ψ * N₂ (fun j ↦ y j - y' j))
    (hlipP : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, ∀ y' ∈ S,
      |P x y - P x y'| ≤ G_P * N₂ (fun j ↦ y j - y' j)) :
    MidpointCoercive (boxMarginalNegLog D₁ a b (fun x y ↦ Ψ (φ x y) + P x y))
      S qS (G'_Ψ + G_P) N₂ := by
  refine ⟨fun y hy y' hy' _ ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · have h := boxMarginalNegLog_midpoint_le hlt D₁
      (Φ := fun x y ↦ Ψ (φ x y) + P x y) (hc y) (hc y') (hc fun j ↦ (y j + y' j) / 2)
      (qS (fun j ↦ y j - y' j) / 8) (fun x x' hx hx' ↦ by
        obtain ⟨hmC, hφmC, hN⟩ := hφmid x x' hx hx' y hy y' hy'
        have h1 : Ψ (fun k ↦ (φ x y k + φ x' y' k) / 2) ≤
            (Ψ (φ x y) + Ψ (φ x' y')) / 2 - qΨ (fun k ↦ φ x y k - φ x' y' k) / 8 :=
          hT.mid (φ x y) (hφC x hx y hy) (φ x' y') (hφC x' hx' y' hy') hmC
        have h2 : Ψ (φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2)) -
            Ψ (fun k ↦ (φ x y k + φ x' y' k) / 2) ≤
            G * N (fun k ↦ φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) k -
              (φ x y k + φ x' y' k) / 2) :=
          (abs_le.mp (hT.lip _ hφmC _ hmC)).2
        have h3 := hPmid x x' hx hx' y hy y' hy'
        have h4 := hcoer x x' hx hx' y hy y' hy'
        have h5 := mul_le_mul_of_nonneg_left hN hG
        linarith)
    linarith
  · set L_bd : ℝ := (G'_Ψ + G_P) * N₂ (fun j ↦ y j - y' j)
    have hA := boxMarginalNegLog_sub_le hlt D₁
      (Φ := fun x y ↦ Ψ (φ x y) + P x y) (hc y) (hc y') (L := L_bd) (fun x hx ↦ by
        have h1 := (abs_le.mp (hlipΨ x hx y hy y' hy')).1
        have h2 := (abs_le.mp (hlipP x hx y hy y' hy')).1
        dsimp only [L_bd]
        change Ψ (φ x y') + P x y' ≤
          Ψ (φ x y) + P x y + (G'_Ψ + G_P) * N₂ (fun j ↦ y j - y' j)
        linarith)
    have hB := boxMarginalNegLog_sub_le hlt D₁
      (Φ := fun x y ↦ Ψ (φ x y) + P x y) (hc y') (hc y) (L := L_bd) (fun x hx ↦ by
        have h1 := (abs_le.mp (hlipΨ x hx y hy y' hy')).2
        have h2 := (abs_le.mp (hlipP x hx y hy y' hy')).2
        dsimp only [L_bd]
        change Ψ (φ x y) + P x y ≤
          Ψ (φ x y') + P x y' + (G'_Ψ + G_P) * N₂ (fun j ↦ y j - y' j)
        linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Degenerate `y`-independent penalty recovery (`2026-11-28` rule): when `P x y = P₀ x`,
    `TLJM1a` recovers Root 851's `LSMC3` (`midpointCoercive_boxMarginal_of_ladder_step`). -/
theorem midpointCoercive_boxMarginal_recovers_lsmc3
    {a b : ℝ} (hlt : a < b) (D₁ D₂ n : ℕ)
    {Ψ : (Fin n → ℝ) → ℝ} {C : Set (Fin n → ℝ)}
    {qΨ : (Fin n → ℝ) → ℝ} {G : ℝ}
    (hG : 0 ≤ G) {N : (Fin n → ℝ) → ℝ} (hT : MidpointCoercive Ψ C qΨ G N)
    {φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → (Fin n → ℝ)}
    {P₀ qP₀ : (Fin D₁ → ℝ) → ℝ}
    {r : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ} {qS : (Fin D₂ → ℝ) → ℝ}
    {S : Set (Fin D₂ → ℝ)} {G' : ℝ} {N₂ : (Fin D₂ → ℝ) → ℝ}
    (hc : ∀ y : Fin D₂ → ℝ, Continuous fun x ↦ Ψ (φ x y) + P₀ x)
    (hφC : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, φ x y ∈ C)
    (hφmid : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        (fun k ↦ (φ x y k + φ x' y' k) / 2) ∈ C ∧
        φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ∈ C ∧
        N (fun k ↦ φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) k -
            (φ x y k + φ x' y' k) / 2) ≤
          r (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) / 8)
    (hP : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      P₀ (fun i ↦ (x i + x' i) / 2) ≤
        (P₀ x + P₀ x') / 2 - qP₀ (fun i ↦ x i - x' i) / 8)
    (hcoer : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        qS (fun j ↦ y j - y' j) ≤
          qΨ (fun k ↦ φ x y k - φ x' y' k) + qP₀ (fun i ↦ x i - x' i) -
            G * r (fun i ↦ x i - x' i) (fun j ↦ y j - y' j))
    (hlipΨ : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, ∀ y' ∈ S,
      |Ψ (φ x y) - Ψ (φ x y')| ≤ G' * N₂ (fun j ↦ y j - y' j)) :
    MidpointCoercive (boxMarginalNegLog D₁ a b (fun x y ↦ Ψ (φ x y) + P₀ x))
      S qS G' N₂ := by
  have h := midpointCoercive_boxMarginal_of_joint_penalty_step hlt D₁ D₂ n hG hT
    (P := fun x _ ↦ P₀ x) (qP := fun dx _ ↦ qP₀ dx) (G'_Ψ := G') (G_P := 0)
    hc hφC hφmid (fun x x' hx hx' _ _ _ _ ↦ hP x x' hx hx') hcoer hlipΨ
    (fun _ _ _ _ _ _ ↦ by simp)
  simpa only [add_zero] using h

/-- **`TLJM1b` (`coarseBox_subgaussian_mgf_of_midpointCoercive`).**
    Any coarse effective potential `Ψ_eff` satisfying `MidpointCoercive` on `[a_c, b_c]^{D₂}`
    with quadratic defect lower bound `κ * ∑_j (dy_j)^2 ≤ qS dy` (`0 < κ`, allowing
    `[a_c, b_c]`
    distinct from the fine box `[a_f, b_f]`) yields the centered sub-Gaussian MGF bound
    `≤ Real.exp (L_lip ^ 2 * t ^ 2 / κ)` for every `L_lip`-Lipschitz observable on
    `[a_c, b_c]^{D₂}`. -/
theorem coarseBox_subgaussian_mgf_of_midpointCoercive
    (D₂ : ℕ) {a_c b_c κ G_eff L_lip : ℝ} (hlt : a_c < b_c) (hκ : 0 < κ) (hL : 0 ≤ L_lip)
    {Ψ_eff : (Fin D₂ → ℝ) → ℝ} (hΨ_cont : Continuous Ψ_eff)
    {qS N₂ : (Fin D₂ → ℝ) → ℝ}
    (hMC : MidpointCoercive Ψ_eff {y : Fin D₂ → ℝ | ∀ j, y j ∈ Set.Icc a_c b_c}
      qS G_eff N₂)
    (hqS : ∀ dy : Fin D₂ → ℝ, κ * (∑ j : Fin D₂, (dy j) ^ 2) ≤ qS dy)
    {f : (Fin D₂ → ℝ) → ℝ} (hf : Continuous f)
    (hf_lip : ∀ y y' : Fin D₂ → ℝ,
      (∀ j, y j ∈ Set.Icc a_c b_c) → (∀ j, y' j ∈ Set.Icc a_c b_c) →
      |f y - f y'| ≤ L_lip * Real.sqrt (∑ j : Fin D₂, (y j - y' j) ^ 2))
    (t : ℝ) :
    boxProbExpect D₂ a_c b_c Ψ_eff
        (fun y ↦ Real.exp (t * (f y - boxProbExpect D₂ a_c b_c Ψ_eff f))) ≤
      Real.exp (L_lip ^ 2 * t ^ 2 / κ) := by
  have hsc : ∀ y y' : Fin D₂ → ℝ,
      (∀ j, y j ∈ Set.Icc a_c b_c) → (∀ j, y' j ∈ Set.Icc a_c b_c) →
      Ψ_eff (fun j ↦ (y j + y' j) / 2) ≤
        (Ψ_eff y + Ψ_eff y') / 2 - (κ / 8) * ∑ j : Fin D₂, (y j - y' j) ^ 2 := by
    intro y y' hy hy'
    have hmid_in : ∀ j : Fin D₂, (y j + y' j) / 2 ∈ Set.Icc a_c b_c := fun j ↦
      ⟨by linarith [(hy j).1, (hy' j).1], by linarith [(hy j).2, (hy' j).2]⟩
    have hm := hMC.mid y hy y' hy' hmid_in
    have hq := hqS (fun j ↦ y j - y' j)
    linarith
  exact (maurey_box_strong_midpoint_convex_subgaussian_mgf D₂ hlt hκ hL hΨ_cont hf hsc
    hf_lip t).2

/-!
## Section 2 (`TLJM2`): Unitary Force Identity, `canonicalCoarseBg` 4-Fold Wilson Action, and
   Base-Level `MidpointCoercive` (`T_0`) for `-wilsonAction4D` in the Non-Tree Chart
-/

private lemma abs_frobInner_le_mul_tljm {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : A = 0
  · subst hA0; simp [frobInner, frobNorm_zero]
  · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner A B / frobNorm A ^ 2
    have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
      rw [frobInner_self_eq_norm_sq]; positivity
    have hexp : frobInner (B - t • A) (B - t • A) =
        frobNorm B ^ 2 - 2 * t * frobInner A B + t ^ 2 * frobNorm A ^ 2 := by
      rw [frobNorm_eq_frob B, frobNorm_eq_frob A, ← frobInner_self_eq_norm_sq B,
        ← frobInner_self_eq_norm_sq A]
      simp only [frobInner_apply_sum]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp] at hnn
    have hsimp : frobNorm B ^ 2 - 2 * t * frobInner A B + t ^ 2 * frobNorm A ^ 2 =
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
      linarith only [hmul, hdiv]
    nlinarith only [hsq, abs_nonneg (frobInner A B),
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

/-- **`TLJM2a` (`unitary_re_trace_sub_eq_and_abs_le` — `PoC-22` `K1`):**
    Exact zero-Taylor-remainder unitary trace-difference identity and Cauchy–Schwarz force bound:
    for all `A, B : Matrix.unitaryGroup (Fin d) ℂ`,
    1. `2 * ((Matrix.trace B.1).re - (Matrix.trace A.1).re) =
         frobNorm (A.1 - 1) ^ 2 - frobNorm (B.1 - 1) ^ 2`;
    2. `|(Matrix.trace B.1).re - (Matrix.trace A.1).re| ≤
         ((frobNorm (A.1 - 1) + frobNorm (B.1 - 1)) / 2) * frobNorm (B.1 - A.1)`. -/
theorem unitary_re_trace_sub_eq_and_abs_le {d : ℕ}
    (A B : Matrix.unitaryGroup (Fin d) ℂ) :
    2 * ((Matrix.trace B.1).re - (Matrix.trace A.1).re) =
      frobNorm (A.1 - 1) ^ 2 - frobNorm (B.1 - 1) ^ 2 ∧
    |(Matrix.trace B.1).re - (Matrix.trace A.1).re| ≤
      ((frobNorm (A.1 - 1) + frobNorm (B.1 - 1)) / 2) * frobNorm (B.1 - A.1) := by
  have hA := unitaryDefect_eq_half_norm_sub_sq A
  have hB := unitaryDefect_eq_half_norm_sub_sq B
  unfold unitaryDefect at hA hB
  rw [← frobNorm_eq_frob, frobNorm_sub_rev] at hA hB
  have hid : 2 * ((Matrix.trace B.1).re - (Matrix.trace A.1).re) =
      frobNorm (A.1 - 1) ^ 2 - frobNorm (B.1 - 1) ^ 2 := by linarith
  refine ⟨hid, ?_⟩
  have hfrob_diff : frobNorm (A.1 - 1) ^ 2 - frobNorm (B.1 - 1) ^ 2 =
      frobInner ((A.1 - 1) + (B.1 - 1)) (A.1 - B.1) := by
    rw [frobNorm_eq_frob, frobNorm_eq_frob, ← frobInner_self_eq_norm_sq,
      ← frobInner_self_eq_norm_sq, frobInner_apply_sum, frobInner_apply_sum,
      frobInner_apply_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h2abs : 2 * |(Matrix.trace B.1).re - (Matrix.trace A.1).re| =
      |frobInner ((A.1 - 1) + (B.1 - 1)) (A.1 - B.1)| := by
    rw [← hfrob_diff, ← hid, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  have hcs := (abs_frobInner_le_mul_tljm ((A.1 - 1) + (B.1 - 1)) (A.1 - B.1)).trans
    (mul_le_mul_of_nonneg_right (frobNorm_add_le (A.1 - 1) (B.1 - 1))
      (frobNorm_nonneg (A.1 - B.1)))
  rw [frobNorm_sub_rev A.1 B.1] at hcs
  linarith

private abbrev PlaqPlane4D : Type := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- **`TLJM2b` (`wilsonAction4D_canonicalCoarseBg_eq`):**
    Exact `4`-fold coarse Wilson action identity on `canonicalCoarseBg`: among the `96 |Nc|` fine
    plaquettes of `Nf = 2 * Nc`, the `24 |Nc|` corner-crossing plaquettes carry four copies of
    each coarse plaquette holonomy while the remaining `72 |Nc|` fine plaquettes equal `1`. -/
theorem wilsonAction4D_canonicalCoarseBg_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (V : Link4D Nc → G) :
    wilsonAction4D (matrixPlaq L) β (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) =
      4 * wilsonAction4D L.carrier.wilsonPlaq β V +
        72 * ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * β * (L.repDim : ℝ) := by
  let V_bg := nonTreeBgToGroupField L (canonicalCoarseBg hNf V)
  have hpt : ∀ p : Plaquette4D Nf,
      matrixPlaq L (plaquetteHolonomy4D V_bg p) =
        let q := (blockSiteEquiv hNf).symm p.1
        if q.2 p.2.1.1 = true ∧ q.2 p.2.1.2 = true then
          L.carrier.wilsonPlaq (plaquetteHolonomy4D V (q.1, p.2))
        else (L.repDim : ℝ) := fun p ↦ by
    have hc := canonicalCoarseBg_plaquetteHolonomy4D_cases L hNf V p
    dsimp only [V_bg] at hc ⊢
    rw [hc]
    split_ifs
    · exact (wilsonPlaq_eq_matrixPlaq L _).symm
    · change (Matrix.trace (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)).re = _
      rw [Matrix.trace_one, Fintype.card_fin]
      exact Complex.natCast_re L.repDim
  dsimp only [V_bg] at hpt
  unfold wilsonAction4D
  simp_rw [hpt]
  let eqvP : (Site4D Nc × (Fin 4 → Bool)) × PlaqPlane4D ≃ Plaquette4D Nf :=
    (blockSiteEquiv hNf).prodCongr (Equiv.refl PlaqPlane4D)
  rw [← Equiv.sum_comp eqvP]
  have hsimpl : ∀ x : (Site4D Nc × (Fin 4 → Bool)) × PlaqPlane4D,
      (let q := (blockSiteEquiv hNf).symm (eqvP x).1
       if q.2 (eqvP x).2.1.1 = true ∧ q.2 (eqvP x).2.1.2 = true then
         L.carrier.wilsonPlaq (plaquetteHolonomy4D V (q.1, (eqvP x).2))
       else (L.repDim : ℝ)) =
      if x.1.2 x.2.1.1 = true ∧ x.1.2 x.2.1.2 = true then
        L.carrier.wilsonPlaq (plaquetteHolonomy4D V (x.1.1, x.2))
      else (L.repDim : ℝ) := fun ⟨⟨z, ξ⟩, pq⟩ ↦ by
    change (let q := (blockSiteEquiv hNf).symm (blockSiteEquiv hNf (z, ξ))
      if q.2 pq.1.1 = true ∧ q.2 pq.1.2 = true then
        L.carrier.wilsonPlaq (plaquetteHolonomy4D V (q.1, pq))
      else (L.repDim : ℝ)) = _
    rw [(blockSiteEquiv hNf).symm_apply_apply]
  simp_rw [hsimpl, Fintype.sum_prod_type]
  have hξ_counts : ∀ pq : PlaqPlane4D,
      (Finset.univ.filter fun ξ : Fin 4 → Bool ↦
        ξ pq.1.1 = true ∧ ξ pq.1.2 = true).card = 4 ∧
      (Finset.univ.filter fun ξ : Fin 4 → Bool ↦
        ¬(ξ pq.1.1 = true ∧ ξ pq.1.2 = true)).card = 12 := by
    rintro ⟨⟨μ, ν⟩, hlt⟩
    fin_cases μ <;> fin_cases ν <;> first | omega | decide +revert
  have hinner : ∀ (z : Site4D Nc) (pq : PlaqPlane4D),
      (∑ ξ : Fin 4 → Bool,
        if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
          L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq))
        else (L.repDim : ℝ)) =
      4 * L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq)) +
        12 * (L.repDim : ℝ) := fun z pq ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ξ : Fin 4 → Bool ↦ ξ pq.1.1 = true ∧ ξ pq.1.2 = true)]
    have h1 : (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin 4 → Bool ↦
          ξ pq.1.1 = true ∧ ξ pq.1.2 = true),
        if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
          L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq))
        else (L.repDim : ℝ)) =
        4 * L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq)) := by
      trans (∑ _ξ ∈ Finset.univ.filter (fun ξ : Fin 4 → Bool ↦
          ξ pq.1.1 = true ∧ ξ pq.1.2 = true),
        L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq)))
      · refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
        have hc := (Finset.mem_filter.mp hξ).2
        simp only [hc.1, hc.2, and_self, ↓reduceIte]
      · rw [Finset.sum_const, (hξ_counts pq).1, nsmul_eq_mul]; norm_num
    have h2 : (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin 4 → Bool ↦
          ¬(ξ pq.1.1 = true ∧ ξ pq.1.2 = true)),
        if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
          L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq))
        else (L.repDim : ℝ)) = 12 * (L.repDim : ℝ) := by
      trans (∑ _ξ ∈ Finset.univ.filter (fun ξ : Fin 4 → Bool ↦
          ¬(ξ pq.1.1 = true ∧ ξ pq.1.2 = true)), (L.repDim : ℝ))
      · refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
        have hc := (Finset.mem_filter.mp hξ).2
        by_cases h : ξ pq.1.1 = true ∧ ξ pq.1.2 = true
        · exact absurd h hc
        · simp only [h, ↓reduceIte]
      · rw [Finset.sum_const, (hξ_counts pq).2, nsmul_eq_mul]; norm_num
    rw [h1, h2]
  have hswap2 : (∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : PlaqPlane4D,
        if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
          L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq))
        else (L.repDim : ℝ)) =
      ∑ z : Site4D Nc, ∑ pq : PlaqPlane4D,
        (4 * L.carrier.wilsonPlaq (plaquetteHolonomy4D V (z, pq)) +
          12 * (L.repDim : ℝ)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun pq _ ↦ hinner z pq
  rw [hswap2]
  have hc_pq : Fintype.card PlaqPlane4D = 6 := by decide
  have hc_site : (Fintype.card (Site4D Nc) : ℝ) = ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) := by
    rw [Fintype.card_pi]
    simp [ZMod.card]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    hc_pq, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hc_site]
  ring

/-- Volume-free self-similar link-`ℓ¹` / Lie-`ℓ²` norm on non-tree chart vectors:
    `linkL1EuclNorm L Nc Nf u = ∑_w ‖nonTreeVecToEucl L Nc Nf u w‖`. -/
def linkL1EuclNorm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (u : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  ∑ w : NonTreeLink4D Nc Nf, ‖nonTreeVecToEucl L Nc Nf u w‖

/-- Non-tree chart negative Wilson action `-wilsonAction4D (matrixPlaq L) β (V_bg * exp(Z u))`. -/
def wilsonChartNegAction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (β : ℝ) (V_bg : Link4D Nf → carrierRange L)
    (u : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  -wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg u)

/-- Midpoint defect `qΨ` of `wilsonChartNegAction`: positive `β * ∑_p ‖linPlaqCurl(du) p‖^2`
    transverse stiffness minus `144000 * d * β * r_eff * ‖du‖_2^2` curved-chart remainder
    (which may be negative along zero-curl gauge rotations, matching Root 851). -/
def wilsonChartDefect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (β r_eff : ℝ) (du : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  β * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (blockFibreEuclField L Nc Nf du) p‖ ^ 2) -
    144000 * (L.repDim : ℝ) * β * r_eff *
      (∑ i : Fin (blockFibreDim L Nc Nf), (du i) ^ 2)

/-- Link-wise Euclidean ball domain `{u | ∀ w, ‖nonTreeVecToEucl L Nc Nf u w‖ ≤ r_b}`. -/
def linkEuclBallSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (r_b : ℝ) :
    Set (Fin (blockFibreDim L Nc Nf) → ℝ) :=
  {u | ∀ w : NonTreeLink4D Nc Nf, ‖nonTreeVecToEucl L Nc Nf u w‖ ≤ r_b}

private lemma unitary_inv_sub_frobNorm {d : ℕ}
    (a b : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((a⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 -
      (b⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1) = frobNorm (a.1 - b.1) := by
  have hid : a.1 * (((a⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 -
      (b⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1) * b.1) = b.1 - a.1 := by
    have ha : a.1 * (a⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel a)
    have hb : (b⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * b.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel b)
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ha, Matrix.one_mul, hb,
      Matrix.mul_one]
  rw [← frobNorm_unitary_mul_left a, ← frobNorm_unitary_mul_right _ b,
    Matrix.mul_assoc, hid, frobNorm_sub_rev]

private lemma unitary_mul_sub_frobNorm_le {d : ℕ}
    (a₁ a₂ b₁ b₂ : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((a₁ * b₁).1 - (a₂ * b₂).1) ≤
      frobNorm (a₁.1 - a₂.1) + frobNorm (b₁.1 - b₂.1) := by
  have hid : (a₁ * b₁).1 - (a₂ * b₂).1 =
      (a₁.1 - a₂.1) * b₁.1 + a₂.1 * (b₁.1 - b₂.1) := by
    change a₁.1 * b₁.1 - a₂.1 * b₂.1 = _
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hid]
  have h := frobNorm_add_le ((a₁.1 - a₂.1) * b₁.1) (a₂.1 * (b₁.1 - b₂.1))
  rwa [frobNorm_unitary_mul_right _ b₁, frobNorm_unitary_mul_left a₂] at h

private lemma coe_unitary_eq_val_tljm {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    (u : Matrix (Fin d) (Fin d) ℂ) = u.1 := rfl

private lemma subgroup_mul_sub_one_frobNorm_le_tljm {d : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} (a b : H) :
    frobNorm (((a * b).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤
      frobNorm ((a.1 : Matrix (Fin d) (Fin d) ℂ) - 1) +
        frobNorm ((b.1 : Matrix (Fin d) (Fin d) ℂ) - 1) := by
  have h := unitary_mul_sub_frobNorm_le a.1 1 b.1 1
  have h1 : ((1 : Matrix.unitaryGroup (Fin d) ℂ) * 1).1 =
      (1 : Matrix (Fin d) (Fin d) ℂ) := by rw [one_mul]; rfl
  rw [h1] at h
  exact h

private lemma subgroup_mul_sub_mul_frobNorm_le_tljm {d : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} (a₁ a₂ b₁ b₂ : H) :
    frobNorm (((a₁ * b₁).1 : Matrix (Fin d) (Fin d) ℂ) -
        ((a₂ * b₂).1 : Matrix (Fin d) (Fin d) ℂ)) ≤
      frobNorm ((a₁.1 : Matrix (Fin d) (Fin d) ℂ) - (a₂.1 : Matrix (Fin d) (Fin d) ℂ)) +
        frobNorm ((b₁.1 : Matrix (Fin d) (Fin d) ℂ) - (b₂.1 : Matrix (Fin d) (Fin d) ℂ)) :=
  unitary_mul_sub_frobNorm_le a₁.1 a₂.1 b₁.1 b₂.1

private lemma plaquetteHolonomy4D_unitary_sub_le {d : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} {Nf : Fin 4 → ℕ}
    (U U' : Link4D Nf → H) (p : Plaquette4D Nf) :
    frobNorm ((plaquetteHolonomy4D U p).1.1 - (plaquetteHolonomy4D U' p).1.1) ≤
      frobNorm ((U (p.1, p.2.1.1)).1.1 - (U' (p.1, p.2.1.1)).1.1) +
        frobNorm ((U (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1 -
          (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1) +
        frobNorm ((U (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1 -
          (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1) +
        frobNorm ((U (p.1, p.2.1.2)).1.1 - (U' (p.1, p.2.1.2)).1.1) := by
  unfold plaquetteHolonomy4D
  set e1 : Link4D Nf := (p.1, p.2.1.1)
  set e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  set e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  set e4 : Link4D Nf := (p.1, p.2.1.2)
  have h123_4 := unitary_mul_sub_frobNorm_le
    (((U e1).1 * (U e2).1) * (U e3).1⁻¹) (((U' e1).1 * (U' e2).1) * (U' e3).1⁻¹)
    (U e4).1⁻¹ (U' e4).1⁻¹
  have h12_3 := unitary_mul_sub_frobNorm_le
    ((U e1).1 * (U e2).1) ((U' e1).1 * (U' e2).1)
    (U e3).1⁻¹ (U' e3).1⁻¹
  have h1_2 := unitary_mul_sub_frobNorm_le (U e1).1 (U' e1).1 (U e2).1 (U' e2).1
  rw [unitary_inv_sub_frobNorm (U e4).1 (U' e4).1] at h123_4
  rw [unitary_inv_sub_frobNorm (U e3).1 (U' e3).1] at h12_3
  change frobNorm (((((U e1).1 * (U e2).1) * (U e3).1⁻¹) * (U e4).1⁻¹).1 -
    ((((U' e1).1 * (U' e2).1) * (U' e3).1⁻¹) * (U' e4).1⁻¹).1) ≤ _
  linarith

private lemma sum_plaq_four_links_le_24_tljm {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (g : Link4D Nf → ℝ) (hg : ∀ e, 0 ≤ g e) :
    (∑ p : Plaquette4D Nf,
      (g (p.1, p.2.1.1) + g (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        g (shiftSite4D p.1 p.2.1.2, p.2.1.1) + g (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D Nf, g e := by
  have hdir_le : ∀ μ : Fin 4, (∑ x : Site4D Nf, g (x, μ)) ≤
      ∑ e : Link4D Nf, g e := fun μ ↦ by
    rw [Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun x _ ↦ hg (x, ν))
      (Finset.mem_univ μ)
  have hshift_eq : ∀ (μ ν : Fin 4),
      (∑ x : Site4D Nf, g (shiftSite4D x μ, ν)) =
        ∑ y : Site4D Nf, g (y, ν) := fun μ ν ↦ by
    let eqv : Site4D Nf ≃ Site4D Nf :=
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
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have ho_le : ∀ o : PlaqPlane4D,
      (∑ x : Site4D Nf,
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2))) ≤
        4 * ∑ e : Link4D Nf, g e := fun o ↦ by
    simp only [Finset.sum_add_distrib]
    rw [hshift_eq o.1.1 o.1.2, hshift_eq o.1.2 o.1.1]
    linarith [hdir_le o.1.1, hdir_le o.1.2]
  have hc6 : Fintype.card PlaqPlane4D = 6 := by decide
  calc ∑ o : PlaqPlane4D, ∑ x : Site4D Nf,
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2))
      ≤ ∑ _o : PlaqPlane4D, 4 * ∑ e : Link4D Nf, g e :=
        Finset.sum_le_sum fun o _ ↦ ho_le o
    _ = 24 * ∑ e : Link4D Nf, g e := by
        rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring

private lemma sum_extendTreeZero_norm_eq_tljm
    {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (W : NonTreeLink4D Nc Nf → E) :
    (∑ e : Link4D Nf, ‖extendTreeZero W e‖) =
      ∑ w : NonTreeLink4D Nc Nf, ‖W w‖ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : Link4D Nf ↦ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))]
  have hzero : (∑ e ∈ Finset.univ.filter
        (fun e : Link4D Nf ↦ ¬(e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))),
      ‖extendTreeZero W e‖) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hmem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
      not_not.mp (Finset.mem_filter.mp he).2
    unfold extendTreeZero
    rw [dite_eq_right (not_not.mpr hmem), norm_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : NonTreeLink4D Nc Nf))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun w _ ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
    (fun e he ↦ ?_)
  unfold extendTreeZero
  rw [dite_eq_left (Finset.mem_filter.mp he).2]

/-- **`TLJM2c` (`wilsonChartNegAction_firstDiff_force_le`):**
    Volume-uniform (`|Nf|`-free!) `MidpointCoercive.lip` force bound for `-wilsonAction4D` in the
    non-tree Lie chart around **any** background `V_bg` with `2 * r_plaq`-small plaquettes:
    for `0 ≤ β`, `0 ≤ r_plaq`, and `0 ≤ r_b ≤ 1 / 10`,
    `|Ψ_W u - Ψ_W u'| ≤ (36 * β * (2 * r_plaq + 6 * r_b)) * linkL1EuclNorm L Nc Nf (u - u')`
    for all `u, u' ∈ linkEuclBallSet L Nc Nf r_b`. -/
theorem wilsonChartNegAction_firstDiff_force_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {β r_plaq r_b : ℝ} (hβ : 0 ≤ β) (hrp : 0 ≤ r_plaq) (hrb : 0 ≤ r_b)
    (hrb10 : r_b ≤ 1 / 10)
    (V_bg : Link4D Nf → carrierRange L)
    (hplaq_bg : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    {u u' : Fin (blockFibreDim L Nc Nf) → ℝ}
    (hu : u ∈ linkEuclBallSet L Nc Nf r_b)
    (hu' : u' ∈ linkEuclBallSet L Nc Nf r_b) :
    |wilsonChartNegAction L Nc Nf β V_bg u - wilsonChartNegAction L Nc Nf β V_bg u'| ≤
      (36 * β * (2 * r_plaq + 6 * r_b)) *
        linkL1EuclNorm L Nc Nf (fun i ↦ u i - u' i) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  set U := blockFibreGroupField L Nc Nf V_bg u
  set U' := blockFibreGroupField L Nc Nf V_bg u'
  set Z := blockFibreEuclField L Nc Nf u
  set Z' := blockFibreEuclField L Nc Nf u'
  set dZ := blockFibreEuclField L Nc Nf (fun i ↦ u i - u' i)
  have hZ_norm : ∀ e : Link4D Nf, ‖Z e‖ ≤ r_b := fun e ↦ by
    unfold Z blockFibreEuclField extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he]; exact hu ⟨e, he⟩
    · rw [dite_eq_right he, norm_zero]; exact hrb
  have hZ'_norm : ∀ e : Link4D Nf, ‖Z' e‖ ≤ r_b := fun e ↦ by
    unfold Z' blockFibreEuclField extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he]; exact hu' ⟨e, he⟩
    · rw [dite_eq_right he, norm_zero]; exact hrb
  have hdZ_eq : ∀ e : Link4D Nf, Z e - Z' e = dZ e := fun e ↦ by
    unfold Z Z' dZ blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]; ext j; rfl
    · simp [he]
  have hlink_diff : ∀ e : Link4D Nf,
      frobNorm ((U e).1.1 - (U' e).1.1) ≤ (3 / 2 : ℝ) * ‖dZ e‖ := fun e ↦ by
    dsimp only [U, U']
    unfold blockFibreGroupField
    change frobNorm ((V_bg e).1.1 * (expEucl H hCl (Z e)).1.1 -
      (V_bg e).1.1 * (expEucl H hCl (Z' e)).1.1) ≤ _
    rw [← Matrix.mul_sub, frobNorm_unitary_mul_left (V_bg e).1, ← hdZ_eq e]
    exact (expEucl_biLipschitz_tenth H hCl
      ((hZ_norm e).trans hrb10) ((hZ'_norm e).trans hrb10)).2
  have hlink_bg : ∀ (v : Fin (blockFibreDim L Nc Nf) → ℝ),
      v ∈ linkEuclBallSet L Nc Nf r_b →
      ∀ e : Link4D Nf,
        frobNorm ((blockFibreGroupField L Nc Nf V_bg v e).1.1 - (V_bg e).1.1) ≤
          (3 / 2 : ℝ) * r_b := fun v hv e ↦ by
    unfold blockFibreGroupField
    have hid : (V_bg e).1.1 * (expEucl H hCl (blockFibreEuclField L Nc Nf v e)).1.1 -
        (V_bg e).1.1 =
      (V_bg e).1.1 * ((expEucl H hCl (blockFibreEuclField L Nc Nf v e)).1.1 - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one]
    change frobNorm ((V_bg e).1.1 * (expEucl H hCl (blockFibreEuclField L Nc Nf v e)).1.1 -
      (V_bg e).1.1) ≤ _
    rw [hid, frobNorm_unitary_mul_left (V_bg e).1]
    have hvn : ‖blockFibreEuclField L Nc Nf v e‖ ≤ r_b := by
      unfold blockFibreEuclField extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he]; exact hv ⟨e, he⟩
      · rw [dite_eq_right he, norm_zero]; exact hrb
    exact (expEucl_sub_one_le H hCl (hvn.trans hrb10)).trans
      (mul_le_mul_of_nonneg_left hvn (by norm_num))
  have hplaq_rad : ∀ (v : Fin (blockFibreDim L Nc Nf) → ℝ),
      v ∈ linkEuclBallSet L Nc Nf r_b →
      ∀ p : Plaquette4D Nf,
        frobNorm ((plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg v) p).1.1 - 1) ≤
          2 * r_plaq + 6 * r_b := fun v hv p ↦ by
    have hid_p : (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg v) p).1.1 - 1 =
        ((plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg v) p).1.1 -
          (plaquetteHolonomy4D V_bg p).1.1) +
        ((plaquetteHolonomy4D V_bg p).1.1 - 1) := by abel
    rw [hid_p]
    have h1 := frobNorm_add_le
      ((plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg v) p).1.1 -
        (plaquetteHolonomy4D V_bg p).1.1)
      ((plaquetteHolonomy4D V_bg p).1.1 - 1)
    have h2 := plaquetteHolonomy4D_unitary_sub_le
      (blockFibreGroupField L Nc Nf V_bg v) V_bg p
    linarith [hplaq_bg p, hlink_bg v hv (p.1, p.2.1.1),
      hlink_bg v hv (shiftSite4D p.1 p.2.1.1, p.2.1.2),
      hlink_bg v hv (shiftSite4D p.1 p.2.1.2, p.2.1.1),
      hlink_bg v hv (p.1, p.2.1.2)]
  have hpt_p : ∀ p : Plaquette4D Nf,
      |matrixPlaq L (plaquetteHolonomy4D U' p) - matrixPlaq L (plaquetteHolonomy4D U p)| ≤
        ((3 / 2 : ℝ) * (2 * r_plaq + 6 * r_b)) *
          (‖dZ (p.1, p.2.1.1)‖ + ‖dZ (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ +
            ‖dZ (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ + ‖dZ (p.1, p.2.1.2)‖) := fun p ↦ by
    have htr := (unitary_re_trace_sub_eq_and_abs_le
      (plaquetteHolonomy4D U p).1 (plaquetteHolonomy4D U' p).1).2
    have hrad_sum : (frobNorm ((plaquetteHolonomy4D U p).1.1 - 1) +
        frobNorm ((plaquetteHolonomy4D U' p).1.1 - 1)) / 2 ≤ 2 * r_plaq + 6 * r_b := by
      linarith [hplaq_rad u hu p, hplaq_rad u' hu' p]
    have hp_diff : frobNorm ((plaquetteHolonomy4D U' p).1.1 -
        (plaquetteHolonomy4D U p).1.1) ≤
        (3 / 2 : ℝ) * (‖dZ (p.1, p.2.1.1)‖ + ‖dZ (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ +
          ‖dZ (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ + ‖dZ (p.1, p.2.1.2)‖) := by
      rw [frobNorm_sub_rev]
      have h4 := plaquetteHolonomy4D_unitary_sub_le U U' p
      linarith [hlink_diff (p.1, p.2.1.1),
        hlink_diff (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        hlink_diff (shiftSite4D p.1 p.2.1.2, p.2.1.1),
        hlink_diff (p.1, p.2.1.2)]
    have hm := mul_le_mul hrad_sum hp_diff (frobNorm_nonneg _) (by positivity)
    exact htr.trans (hm.trans_eq (by ring))
  unfold wilsonChartNegAction wilsonAction4D
  change |-(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U p)) -
    -(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U' p))| ≤ _
  have hrew2 : -(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U p)) -
      -(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U' p)) =
      β * ∑ p : Plaquette4D Nf,
        (matrixPlaq L (plaquetteHolonomy4D U' p) -
          matrixPlaq L (plaquetteHolonomy4D U p)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew2, abs_mul, abs_of_nonneg hβ]
  have hsum_le : |∑ p : Plaquette4D Nf,
        (matrixPlaq L (plaquetteHolonomy4D U' p) -
          matrixPlaq L (plaquetteHolonomy4D U p))| ≤
      ((3 / 2 : ℝ) * (2 * r_plaq + 6 * r_b)) *
        (24 * ∑ e : Link4D Nf, ‖dZ e‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine ((Finset.sum_le_sum fun p _ ↦ hpt_p p).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_plaq_four_links_le_24_tljm (fun e ↦ ‖dZ e‖) (fun _ ↦ norm_nonneg _))
      (by positivity)
  have hdZ_sum : (∑ e : Link4D Nf, ‖dZ e‖) =
      linkL1EuclNorm L Nc Nf (fun i ↦ u i - u' i) :=
    sum_extendTreeZero_norm_eq_tljm _
  rw [hdZ_sum] at hsum_le
  exact (mul_le_mul_of_nonneg_left hsum_le hβ).trans_eq (by ring)

section WilsonMidpointCoerciveHelpers

private lemma frobNorm_smul_real_tljm {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hsq : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
    rw [mul_pow, sq_abs, frobNorm_eq_frob, frobNorm_eq_frob, ← frobInner_self_eq_norm_sq,
      ← frobInner_self_eq_norm_sq, frobInner_apply_sum, frobInner_apply_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (abs_nonneg _) (frobNorm_nonneg _))).mp hsq

private lemma frobNorm_exp_mul_le_two_tljm {d : ℕ}
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 4)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp X * B) ≤ 2 * frobNorm B ∧
    frobNorm (B * NormedSpace.exp X) ≤ 2 * frobNorm B := by
  have he : frobNorm (NormedSpace.exp X - 1) ≤ 1 :=
    (frobNorm_exp_sub_one_le (by linarith only [hX])).trans (by linarith only [hX])
  refine ⟨?_, ?_⟩
  · have hid : NormedSpace.exp X * B = (NormedSpace.exp X - 1) * B + B := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    rw [hid]
    have hm := (frobNorm_mul_le (NormedSpace.exp X - 1) B).trans
      (mul_le_mul_of_nonneg_right he (frobNorm_nonneg B))
    linarith only [hm, frobNorm_add_le ((NormedSpace.exp X - 1) * B) B]
  · have hid : B * NormedSpace.exp X = B * (NormedSpace.exp X - 1) + B := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
    rw [hid]
    have hm := (frobNorm_mul_le B (NormedSpace.exp X - 1)).trans
      (mul_le_mul_of_nonneg_left he (frobNorm_nonneg B))
    linarith only [hm, frobNorm_add_le (B * (NormedSpace.exp X - 1)) B]

private lemma adIntegral_neg_right_tljm {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (-Y) = -adIntegral X Y := by
  have h : (-Y) = (-1 : ℝ) • Y := (neg_one_smul ℝ Y).symm
  rw [h, adIntegral_smul, neg_one_smul]

private lemma exp_midpoint_first_and_second_diff_le_tljm {d : ℕ}
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hMH : frobNorm M + frobNorm H ≤ r) :
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) ≤
      22 * r * frobNorm H ∧
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) ≤
      94 * r * frobNorm H ^ 2 := by
  have hM_nn := frobNorm_nonneg M
  have hH_nn := frobNorm_nonneg H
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
    have hnegB10 : frobNorm (-B) ≤ 1 / 10 := by rw [frobNorm_neg]; exact hB10
    have hd_neg := exp_add_sub_first_order_le hA10 hnegB10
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
          rw [adIntegral_neg_right_tljm, ← sub_eq_add_neg A B]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      rw [hp_eq, hm_eq]
      have hlin : (1 + adIntegral A B + R_p) - (1 - adIntegral A B + R_m) =
          (2 : ℝ) • adIntegral A B + (R_p - R_m) := by
        rw [two_smul]; abel
      rw [← Matrix.mul_sub, hlin, Matrix.mul_add, smul_add, ← Matrix.mul_smul, smul_smul]
      norm_num
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hdiff_id]
    have hR_le : frobNorm ((1 / 2 : ℝ) • (R_p - R_m)) ≤ 4 * frobNorm B ^ 2 := by
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [frobNorm_sub_le R_p R_m]
    have t1 : frobNorm (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m))) ≤
        8 * r * frobNorm B := by
      have hm := (frobNorm_exp_mul_le_two_tljm hA4 _).1.trans
        (mul_le_mul_of_nonneg_left hR_le zero_le_two)
      have hBr : frobNorm B ≤ r := by linarith
      nlinarith
    have t2 : frobNorm (NormedSpace.exp A * (adIntegral A B - B)) ≤
        12 * r * frobNorm B := by
      have hadB := frobNorm_adIntegral_sub_le (Y := B) hA10
      have hm := (frobNorm_exp_mul_le_two_tljm hA4 (adIntegral A B - B)).1.trans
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
  have hid_duhamel : NormedSpace.exp (-M) *
        ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
          NormedSpace.exp M) =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-M)) * H *
        ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H)))) := by
    have hp := exp_add_sub_first_order_eq M H
    have hm := exp_add_sub_first_order_eq M (-H)
    rw [adIntegral_neg_right_tljm, sub_neg_eq_add, ← sub_eq_add_neg M H] at hm
    have hsum : NormedSpace.exp (-M) * (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
          (2 : ℝ) • NormedSpace.exp M) =
        (NormedSpace.exp (-M) * NormedSpace.exp (M + H) - 1 - adIntegral M H) +
          (NormedSpace.exp (-M) * NormedSpace.exp (M - H) - 1 + adIntegral M H) := by
      have hexp_inv : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
        have h := exp_mul_exp_neg (-M); rwa [neg_neg] at h
      rw [two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, hexp_inv]; abel
    have hsmul : NormedSpace.exp (-M) *
          ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
            NormedSpace.exp M) =
        (1 / 2 : ℝ) • (NormedSpace.exp (-M) *
          (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
            (2 : ℝ) • NormedSpace.exp M)) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
        smul_sub, smul_smul]; norm_num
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
    have hint_eq := intervalIntegral.integral_add
      (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)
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
    congr 1; simp only [Matrix.mul_sub]; abel
  have hH2_int : (1 / 2 : ℝ) • (H ^ 2) = ∫ s in (0 : ℝ)..1, s • (H ^ 2) := by
    have hint : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (continuous_id.intervalIntegrable 0 1)]; norm_num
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
    rw [← intervalIntegral.integral_sub (hc_l.intervalIntegrable (μ := volume) 0 1)
      (hc_r.intervalIntegrable (μ := volume) 0 1), frobNorm_eq_frob]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖NormedSpace.exp (s • (-M)) * H *
            ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
              NormedSpace.exp (s • (M - H)))) - s • (H ^ 2)‖ ≤
          46 * r * frobNorm H ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs.2
      rw [← frobNorm_eq_frob]
      set W_s := (1 / 2 : ℝ) • (NormedSpace.exp (s • M + s • H) -
        NormedSpace.exp (s • M - s • H))
      have hWs_eq : (1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H))) = W_s := by
        dsimp only [W_s]; rw [smul_add, smul_sub s M H]
      rw [hWs_eq]
      have hsMH : frobNorm (s • M) + frobNorm (s • H) ≤ r := by
        rw [frobNorm_smul_real_tljm, frobNorm_smul_real_tljm]; nlinarith
      have hWs_sub : frobNorm (W_s - s • H) ≤ 22 * r * frobNorm H := by
        have hb := hodd_bound hsMH
        have hsH : frobNorm (s • H) ≤ frobNorm H := by
          rw [frobNorm_smul_real_tljm]
          exact mul_le_of_le_one_left hH_nn hs_abs
        exact hb.trans (mul_le_mul_of_nonneg_left hsH (by linarith))
      have hid_s : NormedSpace.exp (s • (-M)) * H * W_s - s • (H ^ 2) =
          NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)) +
            (NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)) := by
        have hH_s : H * (s • H) = s • (H ^ 2) := by rw [Matrix.mul_smul, sq]
        rw [Matrix.mul_sub, hH_s, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]; abel
      rw [hid_s]
      have hsnM4 : frobNorm (s • (-M)) ≤ 1 / 4 := by
        rw [frobNorm_smul_real_tljm, frobNorm_neg]; nlinarith
      have hsnM_sub1 : frobNorm (NormedSpace.exp (s • (-M)) - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith)).trans ?_
        rw [frobNorm_smul_real_tljm, frobNorm_neg]; nlinarith
      have q1 : frobNorm (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H))) ≤
          44 * r * frobNorm H ^ 2 := by
        have hm := (frobNorm_exp_mul_le_two_tljm hsnM4 _).1.trans
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le H _).trans
            (mul_le_mul_of_nonneg_left hWs_sub hH_nn)) zero_le_two)
        linarith [show 2 * (frobNorm H * (22 * r * frobNorm H)) =
          44 * r * frobNorm H ^ 2 by ring]
      have q2 : frobNorm ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2))) ≤
          2 * r * frobNorm H ^ 2 := by
        have hsH2 : frobNorm (s • (H ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real_tljm, sq, sq]
          exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs_abs).trans
            (frobNorm_mul_le H H)
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hsnM_sub1 hsH2 (frobNorm_nonneg _)
            (by linarith)).trans_eq (by ring))
      linarith [frobNorm_add_le
        (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)))
        ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)))]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [sub_zero, abs_one, mul_one] at hn
  have hmul_id : (1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2) =
      NormedSpace.exp M * Δ₂ + (NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)) := by
    dsimp only [Δ₂]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, exp_mul_exp_neg M, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul]; abel
  rw [hmul_id]
  have m1 : frobNorm (NormedSpace.exp M * Δ₂) ≤ 92 * r * frobNorm H ^ 2 := by
    have hm := (frobNorm_exp_mul_le_two_tljm hM4 Δ₂).1.trans
      (mul_le_mul_of_nonneg_left hΔ₂_le zero_le_two)
    linarith
  have m2 : frobNorm ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2))) ≤
      2 * r * frobNorm H ^ 2 := by
    have hH2 : frobNorm ((1 / 2 : ℝ) • (H ^ 2)) ≤ frobNorm H ^ 2 := by
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      linarith [frobNorm_mul_le H H, frobNorm_nonneg (H * H)]
    exact (frobNorm_mul_le _ _).trans
      ((mul_le_mul hexpM_sub1 hH2 (frobNorm_nonneg _) (by linarith)).trans_eq (by ring))
  linarith [frobNorm_add_le (NormedSpace.exp M * Δ₂)
    ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)))]

private lemma prod_pair_midpoint_and_odd_diff_tljm {d : ℕ}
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
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  · conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring

private lemma two_factor_midpoint_diff_le_tljm {d : ℕ}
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
  have hdA2_b : frobNorm dA2 ≤ 6 * frobNorm KA ^ 2 := by
    have hKA2 : frobNorm ((1 / 2 : ℝ) • (KA ^ 2)) ≤ frobNorm KA ^ 2 := by
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      linarith [frobNorm_mul_le KA KA, frobNorm_nonneg (KA * KA)]
    have h := frobNorm_add_le (dA2 - (1 / 2 : ℝ) • (KA ^ 2)) ((1 / 2 : ℝ) • (KA ^ 2))
    rw [sub_add_cancel] at h; nlinarith [sq_nonneg (frobNorm KA)]
  have hdB2_b : frobNorm dB2 ≤ 6 * frobNorm KB ^ 2 := by
    have hKB2 : frobNorm ((1 / 2 : ℝ) • (KB ^ 2)) ≤ frobNorm KB ^ 2 := by
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      linarith [frobNorm_mul_le KB KB, frobNorm_nonneg (KB * KB)]
    have h := frobNorm_add_le (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) ((1 / 2 : ℝ) • (KB ^ 2))
    rw [sub_add_cancel] at h; nlinarith [sq_nonneg (frobNorm KB)]
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_tljm Ap Am A0 Bp Bm B0
  refine ⟨hL0, ?_, ?_⟩
  · rw [hp1]
    have hid : (A0 + dA2) * dB1 + dA1 * (B0 + dB2) - (KA + KB) =
        (dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 +
          dA1 * (B0 - 1) + dA1 * dB2 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel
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
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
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

private lemma four_factor_plaq_midpoint_re_trace_le_tljm {d : ℕ}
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
  obtain ⟨hL0, hdL1, hdL2⟩ := two_factor_midpoint_diff_le_tljm hr_nn hr20 h01 h02 hK1 hK2
    hd1_1 hd1_2 hd2_1 hd2_2
  obtain ⟨hR0, hdR1, hdR2⟩ := two_factor_midpoint_diff_le_tljm hr_nn hr20 h03 h04 hK3 hK4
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
  have hdP2_eq := (prod_pair_midpoint_and_odd_diff_tljm Lp Lm L0 Rp Rm R0).2
  change dP2 = dL2 * R0 + L0 * dR2 + dL2 * dR2 + dL1 * dR1 at hdP2_eq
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
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le KL KL).trans
        (mul_le_mul hKL_b hKL_b (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      nlinarith only [hm, sq_nonneg (frobNorm K1 - frobNorm K2)]
    have t2 : frobNorm ((1 / 2 : ℝ) • (K1 * K2 - K2 * K1)) ≤
        frobNorm K1 ^ 2 + frobNorm K2 ^ 2 := by
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (K1 * K2) (K2 * K1)
      have m1 := frobNorm_mul_le K1 K2
      have m2 := frobNorm_mul_le K2 K1
      nlinarith only [hs, m1, m2, sq_nonneg (frobNorm K1 - frobNorm K2)]
    linarith only [frobNorm_add_le ((1 / 2 : ℝ) • (KL ^ 2))
      ((1 / 2 : ℝ) • (K1 * K2 - K2 * K1)), t1, t2]
  have hQR_b : frobNorm QR ≤ 3 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
    dsimp only [QR]
    have t1 : frobNorm ((1 / 2 : ℝ) • (KR ^ 2)) ≤
        2 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le KR KR).trans
        (mul_le_mul hKR_b hKR_b (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      nlinarith only [hm, sq_nonneg (frobNorm K3 - frobNorm K4)]
    have t2 : frobNorm ((1 / 2 : ℝ) • (K3 * K4 - K4 * K3)) ≤
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2 := by
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (K3 * K4) (K4 * K3)
      have m1 := frobNorm_mul_le K3 K4
      have m2 := frobNorm_mul_le K4 K3
      nlinarith only [hs, m1, m2, sq_nonneg (frobNorm K3 - frobNorm K4)]
    linarith only [frobNorm_add_le ((1 / 2 : ℝ) • (KR ^ 2))
      ((1 / 2 : ℝ) • (K3 * K4 - K4 * K3)), t1, t2]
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
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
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
  have hlhs_eq : ((Matrix.trace (Ep1 * Ep2 * Ep3 * Ep4)).re +
        (Matrix.trace (Em1 * Em2 * Em3 * Em4)).re) / 2 -
      (Matrix.trace (E01 * E02 * E03 * E04)).re = (Matrix.trace dP2).re := by
    rw [hp_assoc.1, hp_assoc.2.1, hp_assoc.2.2]
    dsimp only [dP2]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
  rw [hlhs_eq]
  have hC_skew : Cᴴ = -C := by
    dsimp only [C]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      hK1_sk, hK2_sk, hK3_sk, hK4_sk]; abel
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
    have htr_frob : (Matrix.trace (Cᴴ * C)).re = frobNorm C ^ 2 := by
      change frobInner C C = frobNorm C ^ 2
      rw [frobInner_self_eq_norm_sq, frobNorm_eq_frob]
    rw [hC2, Matrix.trace_neg, smul_neg, Complex.neg_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      htr_frob]
    ring
  have htr_rem : |(Matrix.trace (dP2 - Q_lead)).re| ≤
      (d : ℝ) * frobNorm (dP2 - Q_lead) := by
    have hfrob1 : (Matrix.trace (dP2 - Q_lead)).re =
        frobInner (1 : Matrix (Fin d) (Fin d) ℂ) (dP2 - Q_lead) := by
      unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
    rw [hfrob1]
    exact (abs_frobInner_le_mul_tljm _ _).trans
      (mul_le_mul_of_nonneg_right frobNorm_one_le_dim (frobNorm_nonneg _))
  have hsplit_tr : (Matrix.trace dP2).re =
      (Matrix.trace Q_lead).re + (Matrix.trace (dP2 - Q_lead)).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, add_sub_cancel]
  rw [hsplit_tr, htr_Qlead]
  have hrem_hi := ((abs_le.mp htr_rem).2).trans
    (mul_le_mul_of_nonneg_left hrem_norm (Nat.cast_nonneg d))
  dsimp only [C, S] at hrem_hi ⊢
  linarith [hrem_hi, show (d : ℝ) * (3000 * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 +
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2)) =
      3000 * (d : ℝ) * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 +
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2) by ring]

private def blockCoordPairEquiv_tljm (K : ℕ) {m : ℕ} (hm : 0 < m) :
    Fin K × Fin m ≃ Fin (K * m) where
  toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
    have hk : p.1.1 + 1 ≤ K := p.1.2
    have hj : p.2.1 < m := p.2.2
    have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
    nlinarith⟩
  invFun := fun idx ↦
    (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩,
     ⟨idx.1 % m, Nat.mod_lt idx.1 hm⟩)
  left_inv := fun ⟨k, j⟩ ↦ by
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      have h1 : k.1 * m + j.1 = j.1 + k.1 * m := Nat.add_comm _ _
      rw [h1, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, Nat.zero_add]
    · apply Fin.ext
      dsimp only
      have h1 : k.1 * m + j.1 = j.1 + k.1 * m := Nat.add_comm _ _
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  right_inv := fun idx ↦ by
    apply Fin.ext
    dsimp only
    have h1 : (idx.1 / m) * m + idx.1 % m = m * (idx.1 / m) + idx.1 % m := by
      rw [Nat.mul_comm]
    rw [h1, Nat.div_add_mod]

private lemma sum_coordBlockSlice_norm_sq_tljm (K : ℕ) {m : ℕ} (hm : 0 < m)
    (v : Fin (K * m) → ℝ) :
    (∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2) =
      ∑ idx : Fin (K * m), (v idx) ^ 2 := by
  have hpt : ∀ k : Fin K,
      ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 =
        ∑ j : Fin m, (coordBlockSlice v k j) ^ 2 :=
    fun k ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (coordBlockSlice v k))
  simp_rw [hpt, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (blockCoordPairEquiv_tljm K hm) (fun idx ↦ (v idx) ^ 2)

private lemma sum_nonTreeVecToEucl_norm_sq_tljm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (∑ w : NonTreeLink4D Nc Nf, ‖nonTreeVecToEucl L Nc Nf v w‖ ^ 2) =
      ∑ idx : Fin (blockFibreDim L Nc Nf), (v idx) ^ 2 := by
  have hm_pos : 0 < blockFibreLieDim L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  unfold nonTreeVecToEucl
  rw [Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
    (fun k ↦ ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2)]
  exact sum_coordBlockSlice_norm_sq_tljm _ hm_pos v

end WilsonMidpointCoerciveHelpers

/-- **`TLJM2d` (`wilsonChartNegAction_midpointCoercive`):**
    Base-level (`T_0`) `MidpointCoercive` theorem for `-wilsonAction4D` in the non-tree Lie chart
    around any unitary background `V_bg` with `frobNorm ((V_bg e).1.1 - 1) ≤ 2 * r_bg`
    (`0 ≤ β`, `0 ≤ r_b`, `0 ≤ r_bg`, `2 * r_b + r_bg ≤ 1 / 20`). -/
theorem wilsonChartNegAction_midpointCoercive
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {β r_b r_bg : ℝ} (hβ : 0 ≤ β) (hrb : 0 ≤ r_b) (hrbg : 0 ≤ r_bg)
    (hr20 : 2 * r_b + r_bg ≤ 1 / 20)
    (V_bg : Link4D Nf → carrierRange L)
    (hV_bg : ∀ e : Link4D Nf, frobNorm ((V_bg e).1.1 - 1) ≤ 2 * r_bg) :
    MidpointCoercive (wilsonChartNegAction L Nc Nf β V_bg)
      (linkEuclBallSet L Nc Nf r_b)
      (wilsonChartDefect L Nc Nf β (2 * r_b + r_bg))
      (36 * β * (8 * r_bg + 6 * r_b))
      (linkL1EuclNorm L Nc Nf) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let d := L.repDim
  have hrb10 : r_b ≤ 1 / 10 := by linarith
  have hplaq_bg : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * (4 * r_bg) := fun p ↦ by
    have h4 := plaquetteHolonomy4D_unitary_sub_le V_bg (fun _ ↦ 1) p
    have h1 : plaquetteHolonomy4D (fun _ : Link4D Nf ↦ (1 : H)) p = 1 := by
      unfold plaquetteHolonomy4D; group
    rw [h1] at h4
    have h1_coe : ((1 : H).1.1 : Matrix (Fin d) (Fin d) ℂ) = 1 := rfl
    simp only [h1_coe] at h4
    linarith [h4, hV_bg (p.1, p.2.1.1), hV_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2),
      hV_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1), hV_bg (p.1, p.2.1.2)]
  refine ⟨fun u hu u' hu' _ ↦ ?_, fun u hu u' hu' ↦ ?_⟩
  · set mid : Fin (blockFibreDim L Nc Nf) → ℝ := fun i ↦ (u i + u' i) / 2
    set du : Fin (blockFibreDim L Nc Nf) → ℝ := fun i ↦ u i - u' i
    set r_eff : ℝ := 2 * r_b + r_bg
    have hr_eff_nn : 0 ≤ r_eff := by dsimp [r_eff]; linarith
    have hr_2b_10 : 2 * r_b ≤ 1 / 10 := by linarith
    have he_lin : ∀ (a b : Fin (blockFibreDim L Nc Nf) → ℝ) (c₁ c₂ : ℝ) (e : Link4D Nf),
        blockFibreEuclField L Nc Nf (fun i ↦ c₁ * a i + c₂ * b i) e =
          c₁ • blockFibreEuclField L Nc Nf a e +
            c₂ • blockFibreEuclField L Nc Nf b e := fun a b c₁ c₂ e ↦ by
      unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]; ext j; rfl
      · simp [he]
    set Xf := blockFibreLieField L Nc Nf u
    set Yf := blockFibreLieField L Nc Nf u'
    set Mf := blockFibreLieField L Nc Nf mid
    set Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
      fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf du e
    have hMf_H_p : ∀ e, Xf e = Mf e + Hf e := fun e ↦ by
      dsimp only [Xf, Mf, Hf, blockFibreLieField]
      have h1 : u = fun i ↦ 1 * mid i + (1 / 2 : ℝ) * du i := by
        funext i; dsimp [mid, du]; ring
      conv_lhs => rw [h1]
      rw [he_lin, map_add, one_smul, map_smul]; rfl
    have hMf_H_m : ∀ e, Yf e = Mf e - Hf e := fun e ↦ by
      dsimp only [Yf, Mf, Hf, blockFibreLieField]
      have h1 : u' = fun i ↦ 1 * mid i + (-1 / 2 : ℝ) * du i := by
        funext i; dsimp [mid, du]; ring
      conv_lhs => rw [h1]
      rw [he_lin, map_add, one_smul, map_smul]
      change (chartToLie H hCl (blockFibreEuclField L Nc Nf mid e)).1 +
        (-1 / 2 : ℝ) • (chartToLie H hCl (blockFibreEuclField L Nc Nf du e)).1 = _
      rw [neg_div, neg_smul, ← sub_eq_add_neg]
    have hMH_norm : ∀ e : Link4D Nf, frobNorm (Mf e) + frobNorm (Hf e) ≤ 2 * r_b := fun e ↦ by
      dsimp only [Mf, Hf, blockFibreLieField]
      rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      unfold blockFibreEuclField extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he]
        have hmid_e : nonTreeVecToEucl L Nc Nf mid ⟨e, he⟩ =
            (1 / 2 : ℝ) • nonTreeVecToEucl L Nc Nf u ⟨e, he⟩ +
              (1 / 2 : ℝ) • nonTreeVecToEucl L Nc Nf u' ⟨e, he⟩ := by
          ext j; dsimp [mid, nonTreeVecToEucl, coordBlockSlice]; ring
        have hdu_e : nonTreeVecToEucl L Nc Nf du ⟨e, he⟩ =
            nonTreeVecToEucl L Nc Nf u ⟨e, he⟩ -
              nonTreeVecToEucl L Nc Nf u' ⟨e, he⟩ := by
          ext j; rfl
        rw [hmid_e, hdu_e]
        have n1 := (norm_add_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hu ⟨e, he⟩] :
            ‖(1 / 2 : ℝ) • nonTreeVecToEucl L Nc Nf u ⟨e, he⟩‖ ≤ r_b / 2)
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hu' ⟨e, he⟩] :
            ‖(1 / 2 : ℝ) • nonTreeVecToEucl L Nc Nf u' ⟨e, he⟩‖ ≤ r_b / 2))
        have n2 := (norm_sub_le _ _).trans (add_le_add (hu ⟨e, he⟩) (hu' ⟨e, he⟩))
        linarith
      · simp [he, hrb]
    have hHf_skew : ∀ e : Link4D Nf, (Hf e)ᴴ = -Hf e := fun e ↦ by
      dsimp only [Hf, blockFibreLieField]
      have hsk := lieTangent_skew
        (chartToLie H hCl (blockFibreEuclField L Nc Nf du e)).2
      ext i j
      have hij := congrFun (congrFun hsk i) j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal] at hij ⊢
      rw [hij]; ring
    set Up := blockFibreGroupField L Nc Nf V_bg u
    set Um := blockFibreGroupField L Nc Nf V_bg u'
    set U0 := blockFibreGroupField L Nc Nf V_bg mid
    have hlink_val : ∀ (v : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf),
        (blockFibreGroupField L Nc Nf V_bg v e).1.1 =
          (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf v e) ∧
        (((blockFibreGroupField L Nc Nf V_bg v e)⁻¹).1.1) =
          NormedSpace.exp (-blockFibreLieField L Nc Nf v e) * ((V_bg e)⁻¹).1.1 :=
      fun v e ↦ by
        refine ⟨rfl, ?_⟩
        have hinv_g : (blockFibreGroupField L Nc Nf V_bg v e)⁻¹ =
            (expEucl H hCl (blockFibreEuclField L Nc Nf v e))⁻¹ * (V_bg e)⁻¹ := by
          unfold blockFibreGroupField; exact mul_inv_rev _ _
        rw [hinv_g, ← expEucl_neg H hCl]
        change NormedSpace.exp (chartToLie H hCl (-blockFibreEuclField L Nc Nf v e)).1 *
          ((V_bg e)⁻¹).1.1 = _
        rw [map_neg]; rfl
    have hV_inv_diff : ∀ e : Link4D Nf,
        frobNorm (((V_bg e)⁻¹).1.1 - 1) ≤ 2 * r_bg := fun e ↦ by
      have hu_inv := unitary_inv_sub_frobNorm (V_bg e).1 1
      simpa using hu_inv.trans_le (hV_bg e)
    have hslot_fwd : ∀ e : Link4D Nf,
        frobNorm ((U0 e).1.1 - 1) ≤ 2 * r_eff ∧
        frobNorm (Hf e) ≤ r_eff ∧
        frobNorm ((1 / 2 : ℝ) • ((Up e).1.1 - (Um e).1.1) - Hf e) ≤
          22 * r_eff * frobNorm (Hf e) ∧
        frobNorm ((1 / 2 : ℝ) • ((Up e).1.1 + (Um e).1.1) - (U0 e).1.1 -
            (1 / 2 : ℝ) • (Hf e ^ 2)) ≤ 94 * r_eff * frobNorm (Hf e) ^ 2 := fun e ↦ by
      rw [(hlink_val mid e).1, (hlink_val u e).1, (hlink_val u' e).1]
      change frobNorm ((V_bg e).1.1 * NormedSpace.exp (Mf e) - 1) ≤ _ ∧ _ ∧
        frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Xf e) -
          (V_bg e).1.1 * NormedSpace.exp (Yf e)) - Hf e) ≤ _ ∧
        frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Xf e) +
          (V_bg e).1.1 * NormedSpace.exp (Yf e)) -
          (V_bg e).1.1 * NormedSpace.exp (Mf e) - (1 / 2 : ℝ) • (Hf e ^ 2)) ≤ _
      rw [hMf_H_p e, hMf_H_m e]
      have hMH := hMH_norm e
      have he0 : frobNorm (NormedSpace.exp (Mf e) - 1) ≤ 2 * (2 * r_b) :=
        (frobNorm_exp_sub_one_le (by linarith [frobNorm_nonneg (Hf e)])).trans
          (by linarith [frobNorm_nonneg (Hf e)])
      obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le_tljm hr_2b_10 hMH
      have hb0 : frobNorm ((V_bg e).1.1 * NormedSpace.exp (Mf e) - 1) ≤ 2 * r_eff := by
        have hid : (V_bg e).1.1 * NormedSpace.exp (Mf e) - 1 =
            ((V_bg e).1.1 - 1) + (V_bg e).1.1 * (NormedSpace.exp (Mf e) - 1) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hid]
        have ht := frobNorm_add_le ((V_bg e).1.1 - 1)
          ((V_bg e).1.1 * (NormedSpace.exp (Mf e) - 1))
        rw [frobNorm_unitary_mul_left (V_bg e).1] at ht
        dsimp only [r_eff]; linarith [hV_bg e]
      have hbd1 : frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) -
            (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) - Hf e) ≤
          22 * r_eff * frobNorm (Hf e) := by
        have hid : (1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) -
              (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) - Hf e =
            (V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) -
              NormedSpace.exp (Mf e - Hf e)) - Hf e) +
            ((V_bg e).1.1 - 1) * Hf e := by
          set E_d := NormedSpace.exp (Mf e + Hf e) - NormedSpace.exp (Mf e - Hf e)
          rw [← Matrix.mul_sub, Matrix.mul_sub (V_bg e).1.1 ((1 / 2 : ℝ) • E_d) (Hf e),
            Matrix.mul_smul (V_bg e).1.1 (1 / 2 : ℝ) E_d,
            Matrix.sub_mul, Matrix.one_mul]; abel
        rw [hid]
        have ht := frobNorm_add_le
          ((V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) -
            NormedSpace.exp (Mf e - Hf e)) - Hf e))
          (((V_bg e).1.1 - 1) * Hf e)
        rw [frobNorm_unitary_mul_left (V_bg e).1] at ht
        have hm2 := (frobNorm_mul_le ((V_bg e).1.1 - 1) (Hf e)).trans
          (mul_le_mul_of_nonneg_right (hV_bg e) (frobNorm_nonneg (Hf e)))
        have h20 : 0 ≤ 20 * r_bg * frobNorm (Hf e) :=
          mul_nonneg (by positivity) (frobNorm_nonneg (Hf e))
        dsimp only [r_eff]; linarith
      have hbd2 : frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) +
            (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) -
            (V_bg e).1.1 * NormedSpace.exp (Mf e) - (1 / 2 : ℝ) • (Hf e ^ 2)) ≤
          94 * r_eff * frobNorm (Hf e) ^ 2 := by
        have hid : (1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) +
              (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) -
              (V_bg e).1.1 * NormedSpace.exp (Mf e) - (1 / 2 : ℝ) • (Hf e ^ 2) =
            (V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) +
              NormedSpace.exp (Mf e - Hf e)) - NormedSpace.exp (Mf e) -
              (1 / 2 : ℝ) • (Hf e ^ 2)) +
            ((V_bg e).1.1 - 1) * ((1 / 2 : ℝ) • (Hf e ^ 2)) := by
          set E_s := NormedSpace.exp (Mf e + Hf e) + NormedSpace.exp (Mf e - Hf e)
          rw [← Matrix.mul_add, Matrix.mul_sub (V_bg e).1.1 _ ((1 / 2 : ℝ) • (Hf e ^ 2)),
            Matrix.mul_sub (V_bg e).1.1 ((1 / 2 : ℝ) • E_s) (NormedSpace.exp (Mf e)),
            Matrix.mul_smul (V_bg e).1.1 (1 / 2 : ℝ) E_s,
            Matrix.sub_mul, Matrix.one_mul]; abel
        rw [hid]
        have ht := frobNorm_add_le
          ((V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) +
            NormedSpace.exp (Mf e - Hf e)) - NormedSpace.exp (Mf e) -
            (1 / 2 : ℝ) • (Hf e ^ 2)))
          (((V_bg e).1.1 - 1) * ((1 / 2 : ℝ) • (Hf e ^ 2)))
        rw [frobNorm_unitary_mul_left (V_bg e).1] at ht
        have hH2 : frobNorm ((1 / 2 : ℝ) • (Hf e ^ 2)) ≤
            (1 / 2 : ℝ) * frobNorm (Hf e) ^ 2 := by
          rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            sq (Hf e), sq (frobNorm (Hf e))]
          exact mul_le_mul_of_nonneg_left (frobNorm_mul_le (Hf e) (Hf e)) (by norm_num)
        have hm2 : frobNorm (((V_bg e).1.1 - 1) * ((1 / 2 : ℝ) • (Hf e ^ 2))) ≤
            r_bg * frobNorm (Hf e) ^ 2 := by
          have h1 := (frobNorm_mul_le _ _).trans
            (mul_le_mul (hV_bg e) hH2 (frobNorm_nonneg _) (by positivity))
          linarith
        have h93 : 0 ≤ 93 * r_bg * frobNorm (Hf e) ^ 2 := by positivity
        dsimp only [r_eff]; linarith
      exact ⟨hb0, by dsimp [r_eff]; linarith [frobNorm_nonneg (Mf e)], hbd1, hbd2⟩
    have hslot_inv : ∀ e : Link4D Nf,
        frobNorm (((U0 e)⁻¹).1.1 - 1) ≤ 2 * r_eff ∧
        frobNorm (-Hf e) ≤ r_eff ∧
        frobNorm ((1 / 2 : ℝ) • (((Up e)⁻¹).1.1 - ((Um e)⁻¹).1.1) - (-Hf e)) ≤
          22 * r_eff * frobNorm (-Hf e) ∧
        frobNorm ((1 / 2 : ℝ) • (((Up e)⁻¹).1.1 + ((Um e)⁻¹).1.1) - ((U0 e)⁻¹).1.1 -
            (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤ 94 * r_eff * frobNorm (-Hf e) ^ 2 := fun e ↦ by
      rw [(hlink_val mid e).2, (hlink_val u e).2, (hlink_val u' e).2]
      change frobNorm (NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 - 1) ≤ _ ∧ _ ∧
        frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (-Xf e) * ((V_bg e)⁻¹).1.1 -
          NormedSpace.exp (-Yf e) * ((V_bg e)⁻¹).1.1) - (-Hf e)) ≤ _ ∧
        frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (-Xf e) * ((V_bg e)⁻¹).1.1 +
          NormedSpace.exp (-Yf e) * ((V_bg e)⁻¹).1.1) -
          NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 -
          (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤ _
      have hnx : -Xf e = (-Mf e) + (-Hf e) := by rw [hMf_H_p e]; abel
      have hny : -Yf e = (-Mf e) - (-Hf e) := by rw [hMf_H_m e]; abel
      rw [hnx, hny]
      have hMH : frobNorm (-Mf e) + frobNorm (-Hf e) ≤ 2 * r_b := by
        rw [frobNorm_neg, frobNorm_neg]; exact hMH_norm e
      have he0 : frobNorm (NormedSpace.exp (-Mf e) - 1) ≤ 2 * (2 * r_b) :=
        (frobNorm_exp_sub_one_le (by linarith [frobNorm_nonneg (-Hf e)])).trans
          (by linarith [frobNorm_nonneg (-Hf e)])
      obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le_tljm hr_2b_10 hMH
      have hVi := hV_inv_diff e
      have hb0 : frobNorm (NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 - 1) ≤ 2 * r_eff := by
        have hid : NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 - 1 =
            (NormedSpace.exp (-Mf e) - 1) * ((V_bg e)⁻¹).1.1 + (((V_bg e)⁻¹).1.1 - 1) := by
          rw [Matrix.sub_mul, Matrix.one_mul]; abel
        rw [hid]
        have ht := frobNorm_add_le ((NormedSpace.exp (-Mf e) - 1) * ((V_bg e)⁻¹).1.1)
          (((V_bg e)⁻¹).1.1 - 1)
        rw [frobNorm_unitary_mul_right _ ((V_bg e)⁻¹).1] at ht
        dsimp only [r_eff]; linarith
      have hbd1 : frobNorm ((1 / 2 : ℝ) •
            (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 -
              NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) - (-Hf e)) ≤
          22 * r_eff * frobNorm (-Hf e) := by
        have hid : (1 / 2 : ℝ) •
              (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 -
                NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) - (-Hf e) =
            ((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) -
              NormedSpace.exp ((-Mf e) - (-Hf e))) - (-Hf e)) * ((V_bg e)⁻¹).1.1 +
            (-Hf e) * (((V_bg e)⁻¹).1.1 - 1) := by
          set E_d := NormedSpace.exp ((-Mf e) + (-Hf e)) -
            NormedSpace.exp ((-Mf e) - (-Hf e))
          rw [← Matrix.sub_mul,
            Matrix.sub_mul ((1 / 2 : ℝ) • E_d) (-Hf e) ((V_bg e)⁻¹).1.1,
            Matrix.smul_mul (1 / 2 : ℝ) E_d ((V_bg e)⁻¹).1.1,
            Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hid]
        have ht := frobNorm_add_le
          (((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) -
            NormedSpace.exp ((-Mf e) - (-Hf e))) - (-Hf e)) * ((V_bg e)⁻¹).1.1)
          ((-Hf e) * (((V_bg e)⁻¹).1.1 - 1))
        rw [frobNorm_unitary_mul_right _ ((V_bg e)⁻¹).1] at ht
        have hm2 := (frobNorm_mul_le (-Hf e) (((V_bg e)⁻¹).1.1 - 1)).trans
          (mul_le_mul_of_nonneg_left hVi (frobNorm_nonneg (-Hf e)))
        have h20 : 0 ≤ 20 * r_bg * frobNorm (-Hf e) :=
          mul_nonneg (by positivity) (frobNorm_nonneg (-Hf e))
        dsimp only [r_eff]; linarith
      have hbd2 : frobNorm ((1 / 2 : ℝ) •
            (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 +
              NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) -
            NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 -
            (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤
          94 * r_eff * frobNorm (-Hf e) ^ 2 := by
        have hid : (1 / 2 : ℝ) •
              (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 +
                NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) -
              NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 -
              (1 / 2 : ℝ) • ((-Hf e) ^ 2) =
            ((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) +
              NormedSpace.exp ((-Mf e) - (-Hf e))) - NormedSpace.exp (-Mf e) -
              (1 / 2 : ℝ) • ((-Hf e) ^ 2)) * ((V_bg e)⁻¹).1.1 +
            ((1 / 2 : ℝ) • ((-Hf e) ^ 2)) * (((V_bg e)⁻¹).1.1 - 1) := by
          set E_s := NormedSpace.exp ((-Mf e) + (-Hf e)) +
            NormedSpace.exp ((-Mf e) - (-Hf e))
          rw [← Matrix.add_mul, Matrix.sub_mul _ ((1 / 2 : ℝ) • ((-Hf e) ^ 2))
              ((V_bg e)⁻¹).1.1,
            Matrix.sub_mul ((1 / 2 : ℝ) • E_s) (NormedSpace.exp (-Mf e)) ((V_bg e)⁻¹).1.1,
            Matrix.smul_mul (1 / 2 : ℝ) E_s ((V_bg e)⁻¹).1.1,
            Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hid]
        have ht := frobNorm_add_le
          (((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) +
            NormedSpace.exp ((-Mf e) - (-Hf e))) - NormedSpace.exp (-Mf e) -
            (1 / 2 : ℝ) • ((-Hf e) ^ 2)) * ((V_bg e)⁻¹).1.1)
          (((1 / 2 : ℝ) • ((-Hf e) ^ 2)) * (((V_bg e)⁻¹).1.1 - 1))
        rw [frobNorm_unitary_mul_right _ ((V_bg e)⁻¹).1] at ht
        have hH2 : frobNorm ((1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤
            (1 / 2 : ℝ) * frobNorm (-Hf e) ^ 2 := by
          rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            sq (-Hf e), sq (frobNorm (-Hf e))]
          exact mul_le_mul_of_nonneg_left (frobNorm_mul_le (-Hf e) (-Hf e)) (by norm_num)
        have hm2 : frobNorm (((1 / 2 : ℝ) • ((-Hf e) ^ 2)) * (((V_bg e)⁻¹).1.1 - 1)) ≤
            r_bg * frobNorm (-Hf e) ^ 2 := by
          have h1 := (frobNorm_mul_le _ _).trans
            (mul_le_mul hH2 hVi (frobNorm_nonneg _) (by positivity))
          linarith
        have h93 : 0 ≤ 93 * r_bg * frobNorm (-Hf e) ^ 2 := by positivity
        dsimp only [r_eff]; linarith
      exact ⟨hb0, by dsimp [r_eff]; linarith [frobNorm_nonneg (-Mf e)], hbd1, hbd2⟩
    have hplaq_pt : ∀ p : Plaquette4D Nf,
        (matrixPlaq L (plaquetteHolonomy4D Up p) +
          matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
        matrixPlaq L (plaquetteHolonomy4D U0 p) ≤
        -(1 / 8 : ℝ) * ‖linPlaqCurl (blockFibreEuclField L Nc Nf du) p‖ ^ 2 +
          750 * (d : ℝ) * r_eff *
            (‖blockFibreEuclField L Nc Nf du (p.1, p.2.1.1)‖ ^ 2 +
              ‖blockFibreEuclField L Nc Nf du (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
              ‖blockFibreEuclField L Nc Nf du (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 +
              ‖blockFibreEuclField L Nc Nf du (p.1, p.2.1.2)‖ ^ 2) := fun p ↦ by
      set e1 : Link4D Nf := (p.1, p.2.1.1)
      set e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      set e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      set e4 : Link4D Nf := (p.1, p.2.1.2)
      obtain ⟨h01, hk1, hd11, hd21⟩ := hslot_fwd e1
      obtain ⟨h02, hk2, hd12, hd22⟩ := hslot_fwd e2
      obtain ⟨h03, hk3, hd13, hd23⟩ := hslot_inv e3
      obtain ⟨h04, hk4, hd14, hd24⟩ := hslot_inv e4
      have hsk3 : (-Hf e3)ᴴ = -(-Hf e3) := by rw [Matrix.conjTranspose_neg, hHf_skew e3]
      have hsk4 : (-Hf e4)ᴴ = -(-Hf e4) := by rw [Matrix.conjTranspose_neg, hHf_skew e4]
      have h4f := four_factor_plaq_midpoint_re_trace_le_tljm hr_eff_nn hr20
        (hHf_skew e1) (hHf_skew e2) hsk3 hsk4 h01 h02 h03 h04 hk1 hk2 hk3 hk4
        hd11 hd12 hd13 hd14 hd21 hd22 hd23 hd24
      have hcurl_norm : frobNorm (Hf e1 + Hf e2 + (-Hf e3) + (-Hf e4)) ^ 2 =
          (1 / 4 : ℝ) * ‖linPlaqCurl (blockFibreEuclField L Nc Nf du) p‖ ^ 2 := by
        have hmat : Hf e1 + Hf e2 + (-Hf e3) + (-Hf e4) =
            (1 / 2 : ℝ) • (chartToLie H hCl
              (linPlaqCurl (blockFibreEuclField L Nc Nf du) p)).1 := by
          dsimp only [Hf, blockFibreLieField, linPlaqCurl, e1, e2, e3, e4]
          rw [map_sub, map_sub, map_add, Submodule.coe_sub, Submodule.coe_sub,
            Submodule.coe_add, smul_sub, smul_sub, smul_add]
          abel
        rw [hmat, frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          frobNorm_chartToLie]
        ring
      have hnorm_e : ∀ e : Link4D Nf,
          frobNorm (Hf e) ^ 2 = (1 / 4 : ℝ) * ‖blockFibreEuclField L Nc Nf du e‖ ^ 2 :=
        fun e ↦ by
          dsimp only [Hf, blockFibreLieField]
          rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            frobNorm_chartToLie]
          ring
      rw [frobNorm_neg (Hf e3), frobNorm_neg (Hf e4), hcurl_norm,
        hnorm_e e1, hnorm_e e2, hnorm_e e3, hnorm_e e4] at h4f
      change ((Matrix.trace ((Up e1).1.1 * (Up e2).1.1 * ((Up e3)⁻¹).1.1 *
            ((Up e4)⁻¹).1.1)).re +
          (Matrix.trace ((Um e1).1.1 * (Um e2).1.1 * ((Um e3)⁻¹).1.1 *
            ((Um e4)⁻¹).1.1)).re) / 2 -
        (Matrix.trace ((U0 e1).1.1 * (U0 e2).1.1 * ((U0 e3)⁻¹).1.1 *
          ((U0 e4)⁻¹).1.1)).re ≤ _
      linarith
    have hsum_p := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hplaq_pt p
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsum_p
    have h24 := sum_plaq_four_links_le_24_tljm
      (fun e ↦ ‖blockFibreEuclField L Nc Nf du e‖ ^ 2) (fun _ ↦ sq_nonneg _)
    have hdu_sq : (∑ e : Link4D Nf, ‖blockFibreEuclField L Nc Nf du e‖ ^ 2) =
        ∑ i : Fin (blockFibreDim L Nc Nf), (du i) ^ 2 := by
      unfold blockFibreEuclField
      rw [sum_norm_sq_extendTreeZero]
      exact sum_nonTreeVecToEucl_norm_sq_tljm L Nc Nf du
    rw [hdu_sq] at h24
    have hmul_24 := mul_le_mul_of_nonneg_left h24
      (by positivity : 0 ≤ 750 * (d : ℝ) * r_eff)
    simp only [Finset.sum_add_distrib] at hmul_24
    have hsum_24 :
        (∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D Up p) +
          ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
          ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U0 p) ≤
        -(1 / 8 : ℝ) * (∑ p : Plaquette4D Nf,
            ‖linPlaqCurl (blockFibreEuclField L Nc Nf du) p‖ ^ 2) +
          750 * (d : ℝ) * r_eff *
            (24 * ∑ i : Fin (blockFibreDim L Nc Nf), (du i) ^ 2) := by
      linarith
    have htot := mul_le_mul_of_nonneg_left hsum_24 hβ
    unfold wilsonChartNegAction wilsonChartDefect wilsonAction4D
    change -(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U0 p)) ≤
      (-(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D Up p)) +
        -(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D Um p))) / 2 - _
    dsimp only [r_eff, d] at htot
    linarith
  · exact (wilsonChartNegAction_firstDiff_force_le L hβ (by positivity) hrb hrb10
      V_bg hplaq_bg hu hu').trans_eq (by ring)

/-!
## Section 3 (`TLJM3`): Two-Level Canonical Chart Map `twoLevelCanonicalChartMap`, Quadratic BCH
   Midpoint Bound (`LSMC3` Input `(i)`), and Coarse Force Propagation (`LSMC3` Input `(iv)`)
-/

/-- Flattens `NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)` into
    `Fin (blockFibreDim L Nc Nf) → ℝ` (two-sided inverse to `nonTreeVecToEucl`). -/
def euclToNonTreeVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (W : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    Fin (blockFibreDim L Nc Nf) → ℝ :=
  fun idx ↦
    have hm : 0 < blockFibreLieDim L :=
      lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
    (W ((nonTreeIndexEquiv Nc Nf).symm
      ⟨idx.1 / blockFibreLieDim L, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩)).ofLp
      ⟨idx.1 % blockFibreLieDim L, Nat.mod_lt idx.1 hm⟩

@[simp]
theorem nonTreeVecToEucl_euclToNonTreeVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (W : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    nonTreeVecToEucl L Nc Nf (euclToNonTreeVec L Nc Nf W) = W := by
  have hm : 0 < blockFibreLieDim L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  funext w
  ext j
  unfold nonTreeVecToEucl euclToNonTreeVec coordBlockSlice
  dsimp only
  set k := nonTreeIndexEquiv Nc Nf w
  have hk_div : (k.1 * blockFibreLieDim L + j.1) / blockFibreLieDim L = k.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have hk_mod : (k.1 * blockFibreLieDim L + j.1) % blockFibreLieDim L = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hlt_kj : k.1 * blockFibreLieDim L + j.1 <
      Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L := by
    have hk2 := k.2
    have hj2 : j.1 < blockFibreLieDim L := j.2
    nlinarith
  have hfin1 : (⟨(k.1 * blockFibreLieDim L + j.1) / blockFibreLieDim L,
      (Nat.div_lt_iff_lt_mul hm).mpr hlt_kj⟩ :
      Fin (Fintype.card (NonTreeLink4D Nc Nf))) = k :=
    Fin.ext hk_div
  have hfin2 : (⟨(k.1 * blockFibreLieDim L + j.1) % blockFibreLieDim L,
      Nat.mod_lt _ hm⟩ : Fin (blockFibreLieDim L)) = j :=
    Fin.ext hk_mod
  change (W ((nonTreeIndexEquiv Nc Nf).symm
      ⟨(k.1 * blockFibreLieDim L + j.1) / blockFibreLieDim L,
        (Nat.div_lt_iff_lt_mul hm).mpr hlt_kj⟩)).ofLp
      ⟨(k.1 * blockFibreLieDim L + j.1) % blockFibreLieDim L,
        Nat.mod_lt _ hm⟩ = (W w).ofLp j
  rw [hfin1, hfin2, (nonTreeIndexEquiv Nc Nf).symm_apply_apply]

@[simp]
theorem euclToNonTreeVec_nonTreeVecToEucl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (u : Fin (blockFibreDim L Nc Nf) → ℝ) :
    euclToNonTreeVec L Nc Nf (nonTreeVecToEucl L Nc Nf u) = u := by
  funext idx
  unfold euclToNonTreeVec nonTreeVecToEucl coordBlockSlice
  dsimp only
  rw [(nonTreeIndexEquiv Nc Nf).apply_symm_apply]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.mul_comm (idx.1 / blockFibreLieDim L), Nat.div_add_mod]

/-- Canonical unitary group background on `Nf = 2 * Nc` induced by a coarse unitary field
    `V_1 : Link4D Nc → carrierRange L`: places `1` on tree and intra-cell links (`ξ μ = false`)
    and `V_1 (z, μ)` on all `32 |Nc|` cell-crossing links (`ξ μ = true`). -/
def canonicalCoarseGroupBg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_1 : Link4D Nc → carrierRange L) : Link4D Nf → carrierRange L :=
  extendTreeOne (canonicalCoarseBg hNf V_1)

theorem canonicalCoarseGroupBg_blockSite4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_1 : Link4D Nc → carrierRange L) (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    canonicalCoarseGroupBg L hNf V_1 (blockSite4D (Nf := Nf) z ξ, μ) =
      bif ξ μ then V_1 (z, μ) else 1 := by
  have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
    (blockSiteEquiv hNf).symm_apply_apply (z, ξ)
  unfold canonicalCoarseGroupBg extendTreeOne
  cases hξ : ξ μ
  · by_cases hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hnot]
      unfold canonicalCoarseBg; dsimp only; rw [hsymm]; simp [hξ]
    · rw [dite_eq_right hnot]; rfl
  · have hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
      not_mem_treeLinkFinset_of_exit hNf z hξ
    rw [dite_eq_left hnot]
    unfold canonicalCoarseBg; dsimp only; rw [hsymm]; simp [hξ]

/-- Two-level canonical non-tree chart map `φ(x, y)` across `N0 ← Nc ← Nf`:
    leaves the `17 |Nc|` intra-cell fine coordinates linear (`x_w`) and maps the `32 |Nc|`
    cell-crossing fine coordinates to `logVec (expEucl (Y_ℓ) * expEucl (x_w))`, where
    `Y = blockFibreEuclField L N0 Nc y`. -/
def twoLevelCanonicalChartMap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (_hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (y : Fin (blockFibreDim L N0 Nc) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let X_nt := nonTreeVecToEucl L Nc Nf x
  let Y_f := blockFibreEuclField L N0 Nc y
  euclToNonTreeVec L Nc Nf fun w ↦
    let p := (blockSiteEquiv hNf).symm w.1.1
    bif p.2 w.1.2 then
      logVec H hCl (expEucl H hCl (Y_f (p.1, w.1.2)) * expEucl H hCl (X_nt w))
    else
      X_nt w

/-- Degenerate `y = 0` check (`2026-11-28` rule): on `‖x_w‖ ≤ 1 / 10`, `φ(x, 0) = x`. -/
theorem twoLevelCanonicalChartMap_zero_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {x : Fin (blockFibreDim L Nc Nf) → ℝ}
    (hx : x ∈ linkEuclBallSet L Nc Nf (1 / 10)) :
    twoLevelCanonicalChartMap L hNc hNf x 0 = x := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hY0 : ∀ ℓ : Link4D Nc, blockFibreEuclField L N0 Nc 0 ℓ = 0 := fun ℓ ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases hℓ : ℓ ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
    · rw [dite_eq_left hℓ]; ext j; rfl
    · rw [dite_eq_right hℓ]
  have hexp0 : expEucl H hCl 0 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    exact expEucl_zero_mat H hCl
  unfold twoLevelCanonicalChartMap
  dsimp only
  have hfn : (fun w : NonTreeLink4D Nc Nf ↦
      let p := (blockSiteEquiv hNf).symm w.1.1
      bif p.2 w.1.2 then
        logVec H hCl (expEucl H hCl (blockFibreEuclField L N0 Nc 0 (p.1, w.1.2)) *
          expEucl H hCl (nonTreeVecToEucl L Nc Nf x w))
      else nonTreeVecToEucl L Nc Nf x w) = nonTreeVecToEucl L Nc Nf x := by
    funext w
    dsimp only
    rw [hY0, hexp0, one_mul, logVec_expEucl H hCl (hx w)]
    cases ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2 <;> rfl
  rw [hfn, euclToNonTreeVec_nonTreeVecToEucl]

/-- **`TLJM3a` (`twoLevelCanonicalChartMap_groupField_eq`):**
    Exact group-field equivalence & ball inclusion: whenever `‖x_w‖ ≤ r_x`,
    `‖y_{w₁}‖ ≤ r_y`,
    and `(3 / 2) * (r_x + r_y) < frobLogRadius H hCl`, `twoLevelCanonicalChartMap` lands inside
    `linkEuclBallSet L Nc Nf (3 * (r_x + r_y))` and reconstructs the exact two-level unitary
    field `canonicalCoarseGroupBg L hNf (blockFibreGroupField L N0 Nc V_bg_1 y) * exp(x)`. -/
theorem twoLevelCanonicalChartMap_groupField_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg_1 : Link4D Nc → carrierRange L)
    {r_x r_y : ℝ} (hrx : 0 ≤ r_x) (hry : 0 ≤ r_y)
    (hrad : (3 / 2 : ℝ) * (r_x + r_y) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    {x : Fin (blockFibreDim L Nc Nf) → ℝ}
    {y : Fin (blockFibreDim L N0 Nc) → ℝ}
    (hx : x ∈ linkEuclBallSet L Nc Nf r_x)
    (hy : y ∈ linkEuclBallSet L N0 Nc r_y) :
    twoLevelCanonicalChartMap L hNc hNf x y ∈ linkEuclBallSet L Nc Nf (3 * (r_x + r_y)) ∧
    ∀ e : Link4D Nf,
      blockFibreGroupField L Nc Nf (canonicalCoarseGroupBg L hNf V_bg_1)
          (twoLevelCanonicalChartMap L hNc hNf x y) e =
        canonicalCoarseGroupBg L hNf (blockFibreGroupField L N0 Nc V_bg_1 y) e *
          expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf x e) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hfrob20 : frobLogRadius H hCl ≤ 1 / 20 := min_le_right _ _
  have hrx10 : r_x ≤ 1 / 10 := by linarith
  have hry10 : r_y ≤ 1 / 10 := by linarith
  set X_nt := nonTreeVecToEucl L Nc Nf x
  set Y_f := blockFibreEuclField L N0 Nc y
  have hY_norm : ∀ ℓ : Link4D Nc, ‖Y_f ℓ‖ ≤ r_y := fun ℓ ↦ by
    unfold Y_f blockFibreEuclField extendTreeZero
    by_cases hℓ : ℓ ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
    · rw [dite_eq_left hℓ]; exact hy ⟨ℓ, hℓ⟩
    · rw [dite_eq_right hℓ, norm_zero]; exact hry
  have hprod_log : ∀ (ℓ : Link4D Nc) (w : NonTreeLink4D Nc Nf),
      ‖logVec H hCl (expEucl H hCl (Y_f ℓ) * expEucl H hCl (X_nt w))‖ ≤ 3 * (r_x + r_y) ∧
      expEucl H hCl (logVec H hCl (expEucl H hCl (Y_f ℓ) * expEucl H hCl (X_nt w))) =
        expEucl H hCl (Y_f ℓ) * expEucl H hCl (X_nt w) := fun ℓ w ↦ by
    have h1 := subgroup_mul_sub_one_frobNorm_le_tljm
      (expEucl H hCl (Y_f ℓ)) (expEucl H hCl (X_nt w))
    have hy1 := (expEucl_sub_one_le H hCl ((hY_norm ℓ).trans hry10)).trans
      (mul_le_mul_of_nonneg_left (hY_norm ℓ) (by norm_num))
    have hx1 := (expEucl_sub_one_le H hCl ((hx w).trans hrx10)).trans
      (mul_le_mul_of_nonneg_left (hx w) (by norm_num))
    have hfrob_le : frobNorm (((expEucl H hCl (Y_f ℓ) * expEucl H hCl (X_nt w)).1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ≤ (3 / 2 : ℝ) * (r_x + r_y) := by
      linarith
    obtain ⟨hlog2, _, hexp_eq⟩ := expEucl_logVec_of_lt_frobLogRadius H hCl
      (lt_of_le_of_lt hfrob_le hrad)
    exact ⟨hlog2.trans (by linarith), hexp_eq⟩
  refine ⟨fun w ↦ ?_, fun e ↦ ?_⟩
  · unfold twoLevelCanonicalChartMap
    rw [nonTreeVecToEucl_euclToNonTreeVec]
    dsimp only
    cases ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2
    · dsimp only [Bool.cond_false]; linarith [hx w]
    · dsimp only [Bool.cond_true]; exact (hprod_log _ w).1
  · let q := (blockSiteEquiv hNf).symm e.1
    have he1 : e = (blockSite4D (Nf := Nf) q.1 q.2, e.2) :=
      Prod.ext ((blockSiteEquiv hNf).apply_symm_apply e.1).symm rfl
    rw [he1]
    change canonicalCoarseGroupBg L hNf V_bg_1 (blockSite4D (Nf := Nf) q.1 q.2, e.2) *
        expEucl H hCl (blockFibreEuclField L Nc Nf
          (twoLevelCanonicalChartMap L hNc hNf x y) (blockSite4D (Nf := Nf) q.1 q.2, e.2)) =
      canonicalCoarseGroupBg L hNf (blockFibreGroupField L N0 Nc V_bg_1 y)
          (blockSite4D (Nf := Nf) q.1 q.2, e.2) *
        expEucl H hCl (blockFibreEuclField L Nc Nf x (blockSite4D (Nf := Nf) q.1 q.2, e.2))
    rw [canonicalCoarseGroupBg_blockSite4D L hNf V_bg_1 q.1 q.2 e.2,
      canonicalCoarseGroupBg_blockSite4D L hNf (blockFibreGroupField L N0 Nc V_bg_1 y)
        q.1 q.2 e.2]
    have hsymm_q : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) q.1 q.2) = q :=
      (blockSiteEquiv hNf).symm_apply_apply q
    cases hq : q.2 e.2
    · dsimp only [Bool.cond_false]
      unfold blockFibreEuclField extendTreeZero
      by_cases hnot : (blockSite4D (Nf := Nf) q.1 q.2, e.2) ∉
          treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left hnot, dite_eq_left hnot]
        unfold twoLevelCanonicalChartMap
        rw [nonTreeVecToEucl_euclToNonTreeVec]
        dsimp only
        rw [hsymm_q, hq]
        rfl
      · rw [dite_eq_right hnot, dite_eq_right hnot]
    · dsimp only [Bool.cond_true]
      have hnot : (blockSite4D (Nf := Nf) q.1 q.2, e.2) ∉
          treeLinkFinset (Nc := Nc) (Nf := Nf) :=
        not_mem_treeLinkFinset_of_exit hNf q.1 hq
      unfold blockFibreEuclField extendTreeZero
      rw [dite_eq_left hnot, dite_eq_left hnot]
      unfold twoLevelCanonicalChartMap
      rw [nonTreeVecToEucl_euclToNonTreeVec]
      dsimp only
      rw [hsymm_q, hq]
      dsimp only [Bool.cond_true]
      rw [(hprod_log (q.1, e.2) ⟨(blockSite4D (Nf := Nf) q.1 q.2, e.2), hnot⟩).2]
      unfold blockFibreGroupField
      rw [mul_assoc]

private lemma matrix_bch_midpoint_alg_tljm {d : ℕ}
    (Za Ay Ay' Aym Bx Bx' Bxm : Matrix (Fin d) (Fin d) ℂ) :
    Za - Aym * Bxm =
      (Za - (1 / 2 : ℝ) • (Ay * Bx + Ay' * Bx')) +
        (1 / 4 : ℝ) • ((Ay - Ay') * (Bx - Bx')) +
        ((1 / 2 : ℝ) • (Ay + Ay') - Aym) * Bxm +
        Aym * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm) +
        ((1 / 2 : ℝ) • (Ay + Ay') - Aym) * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- **`TLJM3b` (`bchLogVec_midpoint_sub_le` & `bchLogVec_diff_sub_add_le` — `PoC-22` `K2`):**
    Dimension-free Duhamel + unitary bi-Lipschitz BCH midpoint and linear-displacement bounds on
    any closed matrix subgroup `H ≤ U(d)` (requiring **zero** `logVec` differentiation and
    carrying **zero** `√d` factor!): whenever `6 * r₀ < frobLogRadius H hCl` and
    `‖x‖, ‖x'‖, ‖y‖, ‖y'‖ ≤ r₀`,
    1. `‖logVec (expEucl y_m * expEucl x_m) -
          (1 / 2) • (logVec (expEucl y * expEucl x) + logVec (expEucl y' * expEucl x'))‖ ≤
          40 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)`;
    2. `‖(logVec (expEucl y * expEucl x) - logVec (expEucl y' * expEucl x')) -
          ((x - x') + (y - y'))‖ ≤ 500 * r₀ * (‖x - x'‖ + ‖y - y'‖)`. -/
theorem bchLogVec_midpoint_and_diff_le {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {r₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hrad : 6 * r₀ < frobLogRadius H hCl)
    {x x' y y' : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))}
    (hx : ‖x‖ ≤ r₀) (hx' : ‖x'‖ ≤ r₀)
    (hy : ‖y‖ ≤ r₀) (hy' : ‖y'‖ ≤ r₀) :
    let xm := (1 / 2 : ℝ) • (x + x')
    let ym := (1 / 2 : ℝ) • (y + y')
    let z := logVec H hCl (expEucl H hCl y * expEucl H hCl x)
    let z' := logVec H hCl (expEucl H hCl y' * expEucl H hCl x')
    let zm := logVec H hCl (expEucl H hCl ym * expEucl H hCl xm)
    ‖zm - (1 / 2 : ℝ) • (z + z')‖ ≤ 40 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) ∧
    ‖(z - z') - ((x - x') + (y - y'))‖ ≤ 500 * r₀ * (‖x - x'‖ + ‖y - y'‖) := by
  intro xm ym z z' zm
  have hfrob20 : frobLogRadius H hCl ≤ 1 / 20 := min_le_right _ _
  have hr₀_10 : r₀ ≤ 1 / 10 := by linarith
  have hxm : ‖xm‖ ≤ r₀ := by
    dsimp only [xm]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le x x']
  have hym : ‖ym‖ ≤ r₀ := by
    dsimp only [ym]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le y y']
  have hlog_pair : ∀ {u v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))},
      ‖u‖ ≤ r₀ → ‖v‖ ≤ r₀ →
      ‖logVec H hCl (expEucl H hCl v * expEucl H hCl u)‖ ≤ 6 * r₀ ∧
      ‖logVec H hCl (expEucl H hCl v * expEucl H hCl u)‖ ≤ 1 / 10 ∧
      expEucl H hCl (logVec H hCl (expEucl H hCl v * expEucl H hCl u)) =
        expEucl H hCl v * expEucl H hCl u := fun {u v} hu hv ↦ by
    have h1 := subgroup_mul_sub_one_frobNorm_le_tljm
      (expEucl H hCl v) (expEucl H hCl u)
    have hv1 := (expEucl_sub_one_le H hCl (hv.trans hr₀_10)).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))
    have hu1 := (expEucl_sub_one_le H hCl (hu.trans hr₀_10)).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))
    have hfb : frobNorm (((expEucl H hCl v * expEucl H hCl u).1 :
        Matrix (Fin d) (Fin d) ℂ) - 1) ≤ 3 * r₀ := by linarith
    have hf : frobNorm (((expEucl H hCl v * expEucl H hCl u).1 :
        Matrix (Fin d) (Fin d) ℂ) - 1) < frobLogRadius H hCl :=
      lt_of_le_of_lt hfb (by linarith)
    obtain ⟨hl2, hl10, hexp⟩ := expEucl_logVec_of_lt_frobLogRadius H hCl hf
    exact ⟨hl2.trans (by linarith), hl10, hexp⟩
  obtain ⟨hz_6r, hz_10, hz_exp⟩ := hlog_pair hx hy
  obtain ⟨hz'_6r, hz'_10, hz'_exp⟩ := hlog_pair hx' hy'
  obtain ⟨_, hzm_10, hzm_exp⟩ := hlog_pair hxm hym
  set za := (1 / 2 : ℝ) • (z + z')
  have hza_6r : ‖za‖ ≤ 6 * r₀ := by
    dsimp only [za]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le z z']
  have hza_10 : ‖za‖ ≤ 1 / 10 := by linarith
  -- Universal unitary matrix exponential midpoint helper on `‖u‖, ‖u'‖ ≤ 1 / 10`:
  have h6r_10 : 6 * r₀ ≤ 1 / 10 := by linarith
  have hexp_mid_sq : ∀ {u u' : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))},
      ‖u‖ ≤ 6 * r₀ → ‖u'‖ ≤ 6 * r₀ →
      frobNorm ((1 / 2 : ℝ) • ((expEucl H hCl u).1.1 + (expEucl H hCl u').1.1) -
        (expEucl H hCl ((1 / 2 : ℝ) • (u + u'))).1.1) ≤ ‖u - u'‖ ^ 2 :=
    fun {u u'} hu hu' ↦ by
      set um := (1 / 2 : ℝ) • (u + u')
      set M := (chartToLie H hCl um).1
      set K := (chartToLie H hCl ((1 / 2 : ℝ) • (u - u'))).1
      have hK_norm : frobNorm K = (1 / 2 : ℝ) * ‖u - u'‖ := by
        dsimp only [K]; rw [frobNorm_chartToLie, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
      have hu_eq : (chartToLie H hCl u).1 = M + K := by
        dsimp only [M, K, um]
        rw [← Submodule.coe_add, ← map_add]
        congr 2
        ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hu'_eq : (chartToLie H hCl u').1 = M - K := by
        dsimp only [M, K, um]
        rw [← Submodule.coe_sub, ← map_sub]
        congr 2
        ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      change frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (chartToLie H hCl u).1 +
        NormedSpace.exp (chartToLie H hCl u').1) - NormedSpace.exp M) ≤ _
      rw [hu_eq, hu'_eq]
      have hnegM_eq : (expEucl H hCl (-um)).1.1 = NormedSpace.exp (-M) := by
        change NormedSpace.exp (chartToLie H hCl (-um)).1 = _
        rw [map_neg, Submodule.coe_neg]
      rw [← frobNorm_unitary_mul_left (expEucl H hCl (-um)).1, hnegM_eq]
      have hp := exp_add_sub_first_order_eq M K
      have hm := exp_add_sub_first_order_eq M (-K)
      rw [adIntegral_neg_right_tljm, sub_neg_eq_add, ← sub_eq_add_neg M K] at hm
      have hid_d : NormedSpace.exp (-M) *
            ((1 / 2 : ℝ) • (NormedSpace.exp (M + K) + NormedSpace.exp (M - K)) -
              NormedSpace.exp M) =
          ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-M)) * K *
            ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + K)) -
              NormedSpace.exp (s • (M - K)))) := by
        have hsum : NormedSpace.exp (-M) *
              (NormedSpace.exp (M + K) + NormedSpace.exp (M - K) -
                (2 : ℝ) • NormedSpace.exp M) =
            (NormedSpace.exp (-M) * NormedSpace.exp (M + K) - 1 - adIntegral M K) +
              (NormedSpace.exp (-M) * NormedSpace.exp (M - K) - 1 + adIntegral M K) := by
          have hexp_inv : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
            have h := exp_mul_exp_neg (-M); rwa [neg_neg] at h
          rw [two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, hexp_inv]; abel
        have hsm : NormedSpace.exp (-M) *
              ((1 / 2 : ℝ) • (NormedSpace.exp (M + K) + NormedSpace.exp (M - K)) -
                NormedSpace.exp M) =
            (1 / 2 : ℝ) • (NormedSpace.exp (-M) *
              (NormedSpace.exp (M + K) + NormedSpace.exp (M - K) -
                (2 : ℝ) • NormedSpace.exp M)) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
            smul_sub, smul_smul]; norm_num
        rw [hsm, hsum, hp, hm]
        have hc1 : Continuous (fun s : ℝ ↦
            NormedSpace.exp (s • (-M)) * K *
              (NormedSpace.exp (s • (M + K)) - NormedSpace.exp (s • M))) :=
          ((continuous_exp_smul (-M)).mul continuous_const).mul
            ((continuous_exp_smul (M + K)).sub (continuous_exp_smul M))
        have hc2 : Continuous (fun s : ℝ ↦
            NormedSpace.exp (s • (-M)) * (-K) *
              (NormedSpace.exp (s • (M - K)) - NormedSpace.exp (s • M))) :=
          ((continuous_exp_smul (-M)).mul continuous_const).mul
            ((continuous_exp_smul (M - K)).sub (continuous_exp_smul M))
        have hint_eq := intervalIntegral.integral_add
          (hc1.intervalIntegrable (μ := volume) 0 1)
          (hc2.intervalIntegrable (μ := volume) 0 1)
        have hsmul_int := intervalIntegral.integral_smul (1 / 2 : ℝ)
          (fun s : ℝ ↦
            NormedSpace.exp (s • (-M)) * K *
                (NormedSpace.exp (s • (M + K)) - NormedSpace.exp (s • M)) +
              NormedSpace.exp (s • (-M)) * (-K) *
                (NormedSpace.exp (s • (M - K)) - NormedSpace.exp (s • M)))
          (a := 0) (b := 1) (μ := volume)
        rw [← hint_eq, ← hsmul_int]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul]
        congr 1; simp only [Matrix.mul_sub]; abel
      rw [hid_d, frobNorm_eq_frob]
      have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖NormedSpace.exp (s • (-M)) * K *
              ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + K)) -
                NormedSpace.exp (s • (M - K))))‖ ≤ ‖u - u'‖ ^ 2 := by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs0 : 0 ≤ s := hs.1.le
        have hs1 : s ≤ 1 := hs.2
        rw [← frobNorm_eq_frob, Matrix.mul_assoc]
        have hsM_u : NormedSpace.exp (s • (-M)) = (expEucl H hCl ((-s) • um)).1.1 := by
          change _ = NormedSpace.exp (chartToLie H hCl ((-s) • um)).1
          rw [map_smul, Submodule.coe_smul, neg_smul, smul_neg]
        rw [hsM_u, frobNorm_unitary_mul_left (expEucl H hCl ((-s) • um)).1]
        have hsu : NormedSpace.exp (s • (M + K)) = (expEucl H hCl (s • u)).1.1 := by
          rw [← hu_eq]; change _ = NormedSpace.exp (chartToLie H hCl (s • u)).1
          rw [map_smul, Submodule.coe_smul]
        have hsu' : NormedSpace.exp (s • (M - K)) = (expEucl H hCl (s • u')).1.1 := by
          rw [← hu'_eq]; change _ = NormedSpace.exp (chartToLie H hCl (s • u')).1
          rw [map_smul, Submodule.coe_smul]
        rw [hsu, hsu']
        have hsu_10 : ‖s • u‖ ≤ 1 / 10 := by
          rw [norm_smul, Real.norm_of_nonneg hs0]
          exact (mul_le_of_le_one_left (norm_nonneg u) hs1).trans (hu.trans h6r_10)
        have hsu'_10 : ‖s • u'‖ ≤ 1 / 10 := by
          rw [norm_smul, Real.norm_of_nonneg hs0]
          exact (mul_le_of_le_one_left (norm_nonneg u') hs1).trans (hu'.trans h6r_10)
        have hbi_s := (expEucl_biLipschitz_tenth H hCl hsu_10 hsu'_10).2
        rw [coe_unitary_eq_val_tljm, coe_unitary_eq_val_tljm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg hs0] at hbi_s
        have hbi_le : frobNorm ((1 / 2 : ℝ) • ((expEucl H hCl (s • u)).1.1 -
            (expEucl H hCl (s • u')).1.1)) ≤ (3 / 4 : ℝ) * ‖u - u'‖ := by
          rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hs_le := mul_le_of_le_one_left (norm_nonneg (u - u')) hs1
          linarith
        have hkm := (frobNorm_mul_le K _).trans
          (mul_le_mul_of_nonneg_left hbi_le (frobNorm_nonneg K))
        rw [hK_norm] at hkm
        nlinarith only [hkm, sq_nonneg ‖u - u'‖]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u - u'‖ ^ 2) hpt
      simpa using hbd
  -- 1. Midpoint quadratic bound:
  have hdz_le : ‖z - z'‖ ≤ 3 * (‖x - x'‖ + ‖y - y'‖) := by
    have hbi := (expEucl_biLipschitz_tenth H hCl hz_10 hz'_10).1
    rw [hz_exp, hz'_exp] at hbi
    have hmul := subgroup_mul_sub_mul_frobNorm_le_tljm
      (expEucl H hCl y) (expEucl H hCl y')
      (expEucl H hCl x) (expEucl H hCl x')
    have hy_lip := (expEucl_biLipschitz_tenth H hCl (hy.trans hr₀_10) (hy'.trans hr₀_10)).2
    have hx_lip := (expEucl_biLipschitz_tenth H hCl (hx.trans hr₀_10) (hx'.trans hr₀_10)).2
    dsimp only [z, z']
    linarith
  have h1_z := hexp_mid_sq hz_6r hz'_6r
  have h1_x := hexp_mid_sq (by linarith : ‖x‖ ≤ 6 * r₀)
    (by linarith : ‖x'‖ ≤ 6 * r₀)
  have h1_y := hexp_mid_sq (by linarith : ‖y‖ ≤ 6 * r₀)
    (by linarith : ‖y'‖ ≤ 6 * r₀)
  set Ay := (expEucl H hCl y).1.1
  set Ay' := (expEucl H hCl y').1.1
  set Aym := (expEucl H hCl ym).1.1
  set Bx := (expEucl H hCl x).1.1
  set Bx' := (expEucl H hCl x').1.1
  set Bxm := (expEucl H hCl xm).1.1
  have hmid_alg : (expEucl H hCl za).1.1 - (expEucl H hCl zm).1.1 =
      ((expEucl H hCl za).1.1 - (1 / 2 : ℝ) • (Ay * Bx + Ay' * Bx')) +
        (1 / 4 : ℝ) • ((Ay - Ay') * (Bx - Bx')) +
        ((1 / 2 : ℝ) • (Ay + Ay') - Aym) * Bxm +
        Aym * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm) +
        ((1 / 2 : ℝ) • (Ay + Ay') - Aym) * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm) := by
    have hzm_m : (expEucl H hCl zm).1.1 = Aym * Bxm := by rw [hzm_exp]; rfl
    rw [hzm_m]
    exact matrix_bch_midpoint_alg_tljm (expEucl H hCl za).1.1 Ay Ay' Aym Bx Bx' Bxm
  have hf1 : frobNorm ((expEucl H hCl za).1.1 - (1 / 2 : ℝ) • (Ay * Bx + Ay' * Bx')) ≤
      18 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
    have hz_m : (expEucl H hCl z).1.1 = Ay * Bx := by rw [hz_exp]; rfl
    have hz'_m : (expEucl H hCl z').1.1 = Ay' * Bx' := by rw [hz'_exp]; rfl
    rw [frobNorm_sub_rev, ← hz_m, ← hz'_m]
    have hdz_sq : ‖z - z'‖ ^ 2 ≤ 18 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hdz_le 2
      nlinarith only [hp, sq_nonneg (‖x - x'‖ - ‖y - y'‖)]
    exact h1_z.trans hdz_sq
  have hf2 : frobNorm ((1 / 4 : ℝ) • ((Ay - Ay') * (Bx - Bx'))) ≤
      (9 / 32 : ℝ) * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
    rw [frobNorm_smul_real_tljm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hy_l := (expEucl_biLipschitz_tenth H hCl (hy.trans hr₀_10) (hy'.trans hr₀_10)).2
    rw [coe_unitary_eq_val_tljm, coe_unitary_eq_val_tljm] at hy_l
    have hx_l := (expEucl_biLipschitz_tenth H hCl (hx.trans hr₀_10) (hx'.trans hr₀_10)).2
    rw [coe_unitary_eq_val_tljm, coe_unitary_eq_val_tljm] at hx_l
    have hm := (frobNorm_mul_le (Ay - Ay') (Bx - Bx')).trans
      (mul_le_mul hy_l hx_l (frobNorm_nonneg _) (by positivity))
    nlinarith only [hm, sq_nonneg (‖x - x'‖ - ‖y - y'‖)]
  have hf3 : frobNorm (((1 / 2 : ℝ) • (Ay + Ay') - Aym) * Bxm) ≤ ‖y - y'‖ ^ 2 := by
    rw [frobNorm_unitary_mul_right _ (expEucl H hCl xm).1]; exact h1_y
  have hf4 : frobNorm (Aym * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm)) ≤ ‖x - x'‖ ^ 2 := by
    rw [frobNorm_unitary_mul_left (expEucl H hCl ym).1]; exact h1_x
  have hf5 : frobNorm (((1 / 2 : ℝ) • (Ay + Ay') - Aym) *
      ((1 / 2 : ℝ) • (Bx + Bx') - Bxm)) ≤ (1 / 25 : ℝ) * ‖x - x'‖ ^ 2 := by
    have hm := (frobNorm_mul_le _ _).trans
      (mul_le_mul h1_y h1_x (frobNorm_nonneg _) (sq_nonneg _))
    have hy2 : ‖y - y'‖ ^ 2 ≤ 1 / 25 := by
      have hn : ‖y - y'‖ ≤ 1 / 5 :=
        (norm_sub_le y y').trans (by linarith only [hy, hy', hr₀_10])
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by norm_num)
    exact hm.trans (mul_le_mul_of_nonneg_right hy2 (sq_nonneg _))
  have hmid_frob : frobNorm ((expEucl H hCl zm).1.1 - (expEucl H hCl za).1.1) ≤
      20 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
    rw [frobNorm_sub_rev, hmid_alg]
    have t1 := frobNorm_add_le
      (((expEucl H hCl za).1.1 - (1 / 2 : ℝ) • (Ay * Bx + Ay' * Bx')) +
        (1 / 4 : ℝ) • ((Ay - Ay') * (Bx - Bx')) +
        ((1 / 2 : ℝ) • (Ay + Ay') - Aym) * Bxm +
        Aym * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm))
      (((1 / 2 : ℝ) • (Ay + Ay') - Aym) * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm))
    have t2 := frobNorm_add_le
      (((expEucl H hCl za).1.1 - (1 / 2 : ℝ) • (Ay * Bx + Ay' * Bx')) +
        (1 / 4 : ℝ) • ((Ay - Ay') * (Bx - Bx')) +
        ((1 / 2 : ℝ) • (Ay + Ay') - Aym) * Bxm)
      (Aym * ((1 / 2 : ℝ) • (Bx + Bx') - Bxm))
    have t3 := frobNorm_add_le
      (((expEucl H hCl za).1.1 - (1 / 2 : ℝ) • (Ay * Bx + Ay' * Bx')) +
        (1 / 4 : ℝ) • ((Ay - Ay') * (Bx - Bx')))
      (((1 / 2 : ℝ) • (Ay + Ay') - Aym) * Bxm)
    have t4 := frobNorm_add_le
      ((expEucl H hCl za).1.1 - (1 / 2 : ℝ) • (Ay * Bx + Ay' * Bx'))
      ((1 / 4 : ℝ) • ((Ay - Ay') * (Bx - Bx')))
    linarith only [t1, t2, t3, t4, hf1, hf2, hf3, hf4, hf5,
      sq_nonneg ‖x - x'‖, sq_nonneg ‖y - y'‖]
  have hbi_mid := (expEucl_biLipschitz_tenth H hCl hzm_10 hza_10).1
  rw [coe_unitary_eq_val_tljm, coe_unitary_eq_val_tljm] at hbi_mid
  refine ⟨by linarith only [hbi_mid, hmid_frob], ?_⟩
  -- 2. Linear displacement bound `≤ 500 * r₀ * (‖dx‖ + ‖dy‖)`:
  have hexp_odd : ∀ {u u' : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))} {r_u : ℝ},
      0 ≤ r_u → r_u ≤ 1 / 10 → ‖u‖ ≤ r_u → ‖u'‖ ≤ r_u →
      frobNorm (((expEucl H hCl u).1.1 - (expEucl H hCl u').1.1) -
        (chartToLie H hCl (u - u')).1) ≤ 12 * r_u * ‖u - u'‖ :=
    fun {u u' r_u} hr_u_nn hru10 hu hu' ↦ by
      set um := (1 / 2 : ℝ) • (u + u')
      set M := (chartToLie H hCl um).1
      set K := (chartToLie H hCl ((1 / 2 : ℝ) • (u - u'))).1
      have hum_ru : ‖um‖ ≤ r_u := by
        dsimp only [um]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_add_le u u']
      have hM_ru : frobNorm M ≤ r_u := by
        dsimp only [M]; rw [frobNorm_chartToLie]; exact hum_ru
      have hKn : frobNorm K = (1 / 2 : ℝ) * ‖u - u'‖ := by
        dsimp only [K]; rw [frobNorm_chartToLie, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
      have hK_ru : frobNorm K ≤ r_u := by
        rw [hKn]; linarith [norm_sub_le u u']
      have hM10 : frobNorm M ≤ 1 / 10 := hM_ru.trans hru10
      have hK10 : frobNorm K ≤ 1 / 10 := hK_ru.trans hru10
      have hd_pos := exp_add_sub_first_order_le hM10 hK10
      have hnegK10 : frobNorm (-K) ≤ 1 / 10 := by rw [frobNorm_neg]; exact hK10
      have hd_neg := exp_add_sub_first_order_le hM10 hnegK10
      rw [frobNorm_neg] at hd_neg
      set R_p := NormedSpace.exp (-M) * NormedSpace.exp (M + K) - 1 - adIntegral M K
      set R_m := NormedSpace.exp (-M) * NormedSpace.exp (M + (-K)) - 1 - adIntegral M (-K)
      have hu_eq : (chartToLie H hCl u).1 = M + K := by
        dsimp only [M, K, um]; rw [← Submodule.coe_add, ← map_add]; congr 2
        ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hu'_eq : (chartToLie H hCl u').1 = M - K := by
        dsimp only [M, K, um]; rw [← Submodule.coe_sub, ← map_sub]; congr 2
        ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h2K : (2 : ℝ) • K = (chartToLie H hCl (u - u')).1 := by
        dsimp only [K]; rw [← Submodule.coe_smul, ← map_smul, smul_smul]; norm_num
      have hdiff_id : ((expEucl H hCl u).1.1 - (expEucl H hCl u').1.1) -
          (chartToLie H hCl (u - u')).1 =
          (expEucl H hCl um).1.1 * (R_p - R_m) +
            (expEucl H hCl um).1.1 * ((2 : ℝ) • (adIntegral M K - K)) +
            ((expEucl H hCl um).1.1 - 1) * ((2 : ℝ) • K) := by
        change (NormedSpace.exp (chartToLie H hCl u).1 -
            NormedSpace.exp (chartToLie H hCl u').1) -
          (chartToLie H hCl (u - u')).1 =
          NormedSpace.exp M * (R_p - R_m) +
            NormedSpace.exp M * ((2 : ℝ) • (adIntegral M K - K)) +
            (NormedSpace.exp M - 1) * ((2 : ℝ) • K)
        rw [hu_eq, hu'_eq, ← h2K]
        have hp_eq : NormedSpace.exp (M + K) =
            NormedSpace.exp M * (1 + adIntegral M K + R_p) := by
          have h1 : 1 + adIntegral M K + R_p =
              NormedSpace.exp (-M) * NormedSpace.exp (M + K) := by
            dsimp only [R_p]; abel
          rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg M, Matrix.one_mul]
        have hm_eq : NormedSpace.exp (M - K) =
            NormedSpace.exp M * (1 - adIntegral M K + R_m) := by
          have h1 : 1 - adIntegral M K + R_m =
              NormedSpace.exp (-M) * NormedSpace.exp (M - K) := by
            dsimp only [R_m]
            rw [adIntegral_neg_right_tljm, ← sub_eq_add_neg M K]; abel
          rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg M, Matrix.one_mul]
        rw [hp_eq, hm_eq]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, Matrix.one_mul, smul_sub, two_smul]
        abel
      rw [hdiff_id]
      have t1 : frobNorm ((expEucl H hCl um).1.1 * (R_p - R_m)) ≤ 4 * r_u * ‖u - u'‖ := by
        rw [frobNorm_unitary_mul_left (expEucl H hCl um).1]
        have hr : frobNorm (R_p - R_m) ≤ 8 * frobNorm K ^ 2 := by
          linarith only [frobNorm_sub_le R_p R_m, hd_pos, hd_neg]
        have hK_nn := frobNorm_nonneg K
        have hm := hr.trans (by nlinarith only [hK_ru, hK_nn] :
          8 * frobNorm K ^ 2 ≤ 8 * r_u * frobNorm K)
        rw [hKn] at hm
        nlinarith only [hm, hr_u_nn, norm_nonneg (u - u')]
      have t2 : frobNorm ((expEucl H hCl um).1.1 * ((2 : ℝ) • (adIntegral M K - K))) ≤
          6 * r_u * ‖u - u'‖ := by
        rw [frobNorm_unitary_mul_left (expEucl H hCl um).1, frobNorm_smul_real_tljm,
          abs_of_pos zero_lt_two]
        have had := frobNorm_adIntegral_sub_le (Y := K) hM10
        have hm := had.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_ru (by norm_num)) (frobNorm_nonneg K))
        rw [hKn] at hm
        nlinarith only [hm, hr_u_nn, norm_nonneg (u - u')]
      have t3 : frobNorm (((expEucl H hCl um).1.1 - 1) * ((2 : ℝ) • K)) ≤
          2 * r_u * ‖u - u'‖ := by
        have heM := (expEucl_sub_one_le H hCl (hum_ru.trans hru10)).trans
          (mul_le_mul_of_nonneg_left hum_ru (by norm_num))
        rw [coe_unitary_eq_val_tljm] at heM
        have h2Kn : frobNorm ((2 : ℝ) • K) = ‖u - u'‖ := by
          rw [frobNorm_smul_real_tljm, abs_of_pos zero_lt_two, hKn]; ring
        have hm := (frobNorm_mul_le ((expEucl H hCl um).1.1 - 1) ((2 : ℝ) • K)).trans
          (mul_le_mul_of_nonneg_right heM (frobNorm_nonneg _))
        rw [h2Kn] at hm
        nlinarith only [hm, hr_u_nn, norm_nonneg (u - u')]
      have u1 := frobNorm_add_le
        ((expEucl H hCl um).1.1 * (R_p - R_m) +
          (expEucl H hCl um).1.1 * ((2 : ℝ) • (adIntegral M K - K)))
        (((expEucl H hCl um).1.1 - 1) * ((2 : ℝ) • K))
      have u2 := frobNorm_add_le
        ((expEucl H hCl um).1.1 * (R_p - R_m))
        ((expEucl H hCl um).1.1 * ((2 : ℝ) • (adIntegral M K - K)))
      linarith only [u1, u2, t1, t2, t3]
  have hodd_z := hexp_odd (by positivity : 0 ≤ 6 * r₀) h6r_10 hz_6r hz'_6r
  have hodd_x := hexp_odd hr₀_nn hr₀_10 hx hx'
  have hodd_y := hexp_odd hr₀_nn hr₀_10 hy hy'
  rw [← frobNorm_chartToLie H hCl ((z - z') - ((x - x') + (y - y'))),
    map_sub, map_add, Submodule.coe_sub, Submodule.coe_add]
  set dZ_m := (chartToLie H hCl (z - z')).1
  set dX_m := (chartToLie H hCl (x - x')).1
  set dY_m := (chartToLie H hCl (y - y')).1
  have hz_m : (expEucl H hCl z).1.1 = Ay * Bx := by rw [hz_exp]; rfl
  have hz'_m : (expEucl H hCl z').1.1 = Ay' * Bx' := by rw [hz'_exp]; rfl
  have hid_lin : dZ_m - (dX_m + dY_m) =
      -(Ay * Bx - Ay' * Bx' - dZ_m) +
        ((Ay - Ay' - dY_m) * Bx) +
        (dY_m * (Bx - 1)) +
        (Ay' * (Bx - Bx' - dX_m)) +
        ((Ay' - 1) * dX_m) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  rw [hid_lin]
  rw [hz_m, hz'_m] at hodd_z
  have g1 : frobNorm (-(Ay * Bx - Ay' * Bx' - dZ_m)) ≤
      216 * r₀ * (‖x - x'‖ + ‖y - y'‖) := by
    rw [frobNorm_neg]
    have hm := mul_le_mul_of_nonneg_left hdz_le (by positivity : 0 ≤ 12 * (6 * r₀))
    exact hodd_z.trans (hm.trans_eq (by ring))
  have g2 : frobNorm ((Ay - Ay' - dY_m) * Bx) ≤ 12 * r₀ * ‖y - y'‖ := by
    rw [frobNorm_unitary_mul_right _ (expEucl H hCl x).1]; exact hodd_y
  have g3 : frobNorm (dY_m * (Bx - 1)) ≤ 2 * r₀ * ‖y - y'‖ := by
    have hBx1 := (expEucl_sub_one_le H hCl (hx.trans hr₀_10)).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))
    rw [coe_unitary_eq_val_tljm] at hBx1
    have hdY : frobNorm dY_m = ‖y - y'‖ := frobNorm_chartToLie H hCl (y - y')
    have hm := (frobNorm_mul_le dY_m (Bx - 1)).trans
      (mul_le_mul_of_nonneg_left hBx1 (frobNorm_nonneg dY_m))
    rw [hdY] at hm
    nlinarith only [hm, hr₀_nn, norm_nonneg (y - y')]
  have g4 : frobNorm (Ay' * (Bx - Bx' - dX_m)) ≤ 12 * r₀ * ‖x - x'‖ := by
    rw [frobNorm_unitary_mul_left (expEucl H hCl y').1]; exact hodd_x
  have g5 : frobNorm ((Ay' - 1) * dX_m) ≤ 2 * r₀ * ‖x - x'‖ := by
    have hAy1 := (expEucl_sub_one_le H hCl (hy'.trans hr₀_10)).trans
      (mul_le_mul_of_nonneg_left hy' (by norm_num))
    rw [coe_unitary_eq_val_tljm] at hAy1
    have hdX : frobNorm dX_m = ‖x - x'‖ := frobNorm_chartToLie H hCl (x - x')
    have hm := (frobNorm_mul_le (Ay' - 1) dX_m).trans
      (mul_le_mul_of_nonneg_right hAy1 (frobNorm_nonneg dX_m))
    rw [hdX] at hm
    nlinarith only [hm, hr₀_nn, norm_nonneg (x - x')]
  have u1 := frobNorm_add_le
    (-(Ay * Bx - Ay' * Bx' - dZ_m) + ((Ay - Ay' - dY_m) * Bx) +
      (dY_m * (Bx - 1)) + (Ay' * (Bx - Bx' - dX_m)))
    ((Ay' - 1) * dX_m)
  have u2 := frobNorm_add_le
    (-(Ay * Bx - Ay' * Bx' - dZ_m) + ((Ay - Ay' - dY_m) * Bx) + (dY_m * (Bx - 1)))
    (Ay' * (Bx - Bx' - dX_m))
  have u3 := frobNorm_add_le
    (-(Ay * Bx - Ay' * Bx' - dZ_m) + ((Ay - Ay' - dY_m) * Bx))
    (dY_m * (Bx - 1))
  have u4 := frobNorm_add_le
    (-(Ay * Bx - Ay' * Bx' - dZ_m)) ((Ay - Ay' - dY_m) * Bx)
  have hr_dx : 0 ≤ r₀ * ‖x - x'‖ := mul_nonneg hr₀_nn (norm_nonneg _)
  have hr_dy : 0 ≤ r₀ * ‖y - y'‖ := mul_nonneg hr₀_nn (norm_nonneg _)
  nlinarith only [u1, u2, u3, u4, g1, g2, g3, g4, g5, hr_dx, hr_dy]

private lemma sum_crossing_links_eq_eight_mul_tljm
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Link4D Nc → ℝ) :
    (∑ w : NonTreeLink4D Nc Nf,
      (let p := (blockSiteEquiv hNf).symm w.1.1
       bif p.2 w.1.2 then g (p.1, w.1.2) else 0)) =
      8 * ∑ ℓ : Link4D Nc, g ℓ := by
  let f_all : Link4D Nf → ℝ := fun e ↦
    let p := (blockSiteEquiv hNf).symm e.1
    bif p.2 e.2 then g (p.1, e.2) else 0
  have htree_zero : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), f_all e = 0 := fun e he ↦ by
    let p := (blockSiteEquiv hNf).symm e.1
    change (bif p.2 e.2 then g (p.1, e.2) else 0) = 0
    cases hp : p.2 e.2
    · rfl
    · exfalso
      have he_eq : e = (blockSite4D (Nf := Nf) p.1 p.2, e.2) :=
        Prod.ext ((blockSiteEquiv hNf).apply_symm_apply e.1).symm rfl
      rw [he_eq] at he
      exact not_mem_treeLinkFinset_of_exit hNf p.1 hp he
  have hall_eq : (∑ w : NonTreeLink4D Nc Nf, f_all w.1) = ∑ e : Link4D Nf, f_all e := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : Link4D Nf ↦ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))]
    have hz : (∑ e ∈ Finset.univ.filter
          (fun e : Link4D Nf ↦ ¬(e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))),
        f_all e) = 0 :=
      Finset.sum_eq_zero fun e he ↦
        htree_zero e (not_not.mp (Finset.mem_filter.mp he).2)
    rw [hz, add_zero]
    exact Finset.sum_bij (fun w _ ↦ w.1)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  change (∑ w : NonTreeLink4D Nc Nf, f_all w.1) = _
  rw [hall_eq]
  let eqvL : (Site4D Nc × (Fin 4 → Bool)) × Fin 4 ≃ Link4D Nf :=
    (blockSiteEquiv hNf).prodCongr (Equiv.refl (Fin 4))
  rw [← Equiv.sum_comp eqvL]
  have hsimpl : ∀ q : (Site4D Nc × (Fin 4 → Bool)) × Fin 4,
      f_all (eqvL q) = bif q.1.2 q.2 then g (q.1.1, q.2) else 0 := fun ⟨⟨z, ξ⟩, μ⟩ ↦ by
    change f_all (blockSiteEquiv hNf (z, ξ), μ) = bif ξ μ then g (z, μ) else 0
    dsimp only [f_all]
    rw [(blockSiteEquiv hNf).symm_apply_apply]
  simp_rw [hsimpl, Fintype.sum_prod_type]
  have hξ8 : ∀ μ : Fin 4,
      (Finset.univ.filter fun ξ : Fin 4 → Bool ↦ ξ μ = true).card = 8 := by
    intro μ; fin_cases μ <;> decide
  have hinner : ∀ (z : Site4D Nc) (μ : Fin 4),
      (∑ ξ : Fin 4 → Bool, (bif ξ μ then g (z, μ) else 0)) = 8 * g (z, μ) :=
    fun z μ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ξ : Fin 4 → Bool ↦ ξ μ = true)]
    have h1 : (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin 4 → Bool ↦ ξ μ = true),
        (bif ξ μ then g (z, μ) else 0)) = 8 * g (z, μ) := by
      trans (∑ _ξ ∈ Finset.univ.filter (fun ξ : Fin 4 → Bool ↦ ξ μ = true), g (z, μ))
      · refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
        rw [(Finset.mem_filter.mp hξ).2]; rfl
      · rw [Finset.sum_const, hξ8 μ, nsmul_eq_mul]; norm_num
    have h2 : (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin 4 → Bool ↦ ¬(ξ μ = true)),
        (bif ξ μ then g (z, μ) else 0)) = 0 :=
      Finset.sum_eq_zero fun ξ hξ ↦ by
        have hf : ξ μ = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hξ).2
        rw [hf]; rfl
    rw [h1, h2, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ hinner z μ

/-- **`TLJM3c` (`twoLevelCanonicalChartMap_midpoint_l1_le` &
    `twoLevelCanonicalChartMap_y_diff_l1_le` — `LSMC3` Inputs `(i)` & `(iv)`):**
    Volume-uniform (`|Nc|`-free!) BCH affine-midpoint and coarse `y`-difference bounds in the
    self-similar `linkL1EuclNorm`: whenever `0 ≤ r₀`, `6 * r₀ < frobLogRadius H hCl`,
    `x, x' ∈ linkEuclBallSet L Nc Nf r₀`, and `y, y' ∈ linkEuclBallSet L N0 Nc r₀`:
    1. `linkL1EuclNorm L Nc Nf (φ(mid) - (φ(x,y) + φ(x',y')) / 2) ≤
         40 * (∑_i (dx i)^2 + 8 * ∑_j (dy j)^2)`;
    2. `linkL1EuclNorm L Nc Nf (φ x y - φ x y') ≤
         24 * linkL1EuclNorm L N0 Nc (y - y')`. -/
theorem twoLevelCanonicalChartMap_midpoint_and_y_diff_l1_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {r₀ : ℝ} (hr₀_nn : 0 ≤ r₀)
    (hrad : 6 * r₀ < frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    {x x' : Fin (blockFibreDim L Nc Nf) → ℝ}
    {y y' : Fin (blockFibreDim L N0 Nc) → ℝ}
    (hx : x ∈ linkEuclBallSet L Nc Nf r₀)
    (hx' : x' ∈ linkEuclBallSet L Nc Nf r₀)
    (hy : y ∈ linkEuclBallSet L N0 Nc r₀)
    (hy' : y' ∈ linkEuclBallSet L N0 Nc r₀) :
    let φ := twoLevelCanonicalChartMap L hNc hNf
    let xm : Fin (blockFibreDim L Nc Nf) → ℝ := fun i ↦ (x i + x' i) / 2
    let ym : Fin (blockFibreDim L N0 Nc) → ℝ := fun j ↦ (y j + y' j) / 2
    linkL1EuclNorm L Nc Nf (fun k ↦ φ xm ym k - (φ x y k + φ x' y' k) / 2) ≤
      40 * ((∑ i : Fin (blockFibreDim L Nc Nf), (x i - x' i) ^ 2) +
        8 * (∑ j : Fin (blockFibreDim L N0 Nc), (y j - y' j) ^ 2)) ∧
    linkL1EuclNorm L Nc Nf (fun k ↦ φ x y k - φ x y' k) ≤
      24 * linkL1EuclNorm L N0 Nc (fun j ↦ y j - y' j) := by
  intro φ xm ym
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hfrob20 : frobLogRadius H hCl ≤ 1 / 20 := min_le_right _ _
  have hr₀_10 : r₀ ≤ 1 / 10 := by linarith
  have hY_b : ∀ {v : Fin (blockFibreDim L N0 Nc) → ℝ},
      v ∈ linkEuclBallSet L N0 Nc r₀ → ∀ ℓ : Link4D Nc,
        ‖blockFibreEuclField L N0 Nc v ℓ‖ ≤ r₀ := fun {v} hv ℓ ↦ by
    unfold blockFibreEuclField extendTreeZero
    by_cases hℓ : ℓ ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
    · rw [dite_eq_left hℓ]; exact hv ⟨ℓ, hℓ⟩
    · rw [dite_eq_right hℓ, norm_zero]; exact hr₀_nn
  refine ⟨?_, ?_⟩
  · unfold linkL1EuclNorm
    have hpt : ∀ w : NonTreeLink4D Nc Nf,
        ‖nonTreeVecToEucl L Nc Nf (fun k ↦ φ xm ym k - (φ x y k + φ x' y' k) / 2) w‖ ≤
          40 * ‖nonTreeVecToEucl L Nc Nf (fun i ↦ x i - x' i) w‖ ^ 2 +
            (let p := (blockSiteEquiv hNf).symm w.1.1
             bif p.2 w.1.2 then
               40 * ‖blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) (p.1, w.1.2)‖ ^ 2
             else 0) := fun w ↦ by
      have hvec : nonTreeVecToEucl L Nc Nf (fun k ↦ φ xm ym k - (φ x y k + φ x' y' k) / 2) w =
          nonTreeVecToEucl L Nc Nf (φ xm ym) w -
            (1 / 2 : ℝ) • (nonTreeVecToEucl L Nc Nf (φ x y) w +
              nonTreeVecToEucl L Nc Nf (φ x' y') w) := by
        ext j; dsimp [nonTreeVecToEucl, coordBlockSlice]; ring
      rw [hvec]
      dsimp only [φ]
      unfold twoLevelCanonicalChartMap
      rw [nonTreeVecToEucl_euclToNonTreeVec, nonTreeVecToEucl_euclToNonTreeVec,
        nonTreeVecToEucl_euclToNonTreeVec]
      dsimp only
      let p := (blockSiteEquiv hNf).symm w.1.1
      have hdx_w : nonTreeVecToEucl L Nc Nf x w - nonTreeVecToEucl L Nc Nf x' w =
          nonTreeVecToEucl L Nc Nf (fun i ↦ x i - x' i) w := by ext j; rfl
      cases hp : p.2 w.1.2
      · dsimp only [Bool.cond_false]
        have hxm_w : nonTreeVecToEucl L Nc Nf xm w =
            (1 / 2 : ℝ) • (nonTreeVecToEucl L Nc Nf x w +
              nonTreeVecToEucl L Nc Nf x' w) := by
          ext j; dsimp [xm, nonTreeVecToEucl, coordBlockSlice]; ring
        rw [hxm_w, sub_self, norm_zero, add_zero]
        positivity
      · dsimp only [Bool.cond_true]
        have hxm_w : nonTreeVecToEucl L Nc Nf xm w =
            (1 / 2 : ℝ) • (nonTreeVecToEucl L Nc Nf x w +
              nonTreeVecToEucl L Nc Nf x' w) := by
          ext j; dsimp [xm, nonTreeVecToEucl, coordBlockSlice]; ring
        have hym_ℓ : blockFibreEuclField L N0 Nc ym (p.1, w.1.2) =
            (1 / 2 : ℝ) • (blockFibreEuclField L N0 Nc y (p.1, w.1.2) +
              blockFibreEuclField L N0 Nc y' (p.1, w.1.2)) := by
          unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          by_cases hℓ : (p.1, w.1.2) ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
          · rw [dite_eq_left hℓ, dite_eq_left hℓ, dite_eq_left hℓ]
            ext j; dsimp [ym, coordBlockSlice]; ring
          · simp [hℓ]
        have hdy_ℓ : blockFibreEuclField L N0 Nc y (p.1, w.1.2) -
            blockFibreEuclField L N0 Nc y' (p.1, w.1.2) =
            blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) (p.1, w.1.2) := by
          unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          by_cases hℓ : (p.1, w.1.2) ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
          · rw [dite_eq_left hℓ, dite_eq_left hℓ, dite_eq_left hℓ]; ext j; rfl
          · simp [hℓ]
        rw [hxm_w, hym_ℓ]
        have hbch := (bchLogVec_midpoint_and_diff_le H hCl hr₀_nn hrad
          (hx w) (hx' w) (hY_b hy (p.1, w.1.2)) (hY_b hy' (p.1, w.1.2))).1
        rw [hdx_w, hdy_ℓ] at hbch
        linarith
    refine (Finset.sum_le_sum fun w _ ↦ hpt w).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_nonTreeVecToEucl_norm_sq_tljm L Nc Nf (fun i ↦ x i - x' i),
      sum_crossing_links_eq_eight_mul_tljm hNf
        (fun ℓ ↦ 40 * ‖blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) ℓ‖ ^ 2),
      ← Finset.mul_sum]
    have hdy_sq : (∑ ℓ : Link4D Nc,
          ‖blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) ℓ‖ ^ 2) =
        ∑ j : Fin (blockFibreDim L N0 Nc), (y j - y' j) ^ 2 := by
      unfold blockFibreEuclField
      rw [sum_norm_sq_extendTreeZero]
      exact sum_nonTreeVecToEucl_norm_sq_tljm L N0 Nc (fun j ↦ y j - y' j)
    rw [hdy_sq]; linarith
  · unfold linkL1EuclNorm
    have hpt : ∀ w : NonTreeLink4D Nc Nf,
        ‖nonTreeVecToEucl L Nc Nf (fun k ↦ φ x y k - φ x y' k) w‖ ≤
          (let p := (blockSiteEquiv hNf).symm w.1.1
           bif p.2 w.1.2 then
             3 * ‖blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) (p.1, w.1.2)‖
           else 0) := fun w ↦ by
      have hvec : nonTreeVecToEucl L Nc Nf (fun k ↦ φ x y k - φ x y' k) w =
          nonTreeVecToEucl L Nc Nf (φ x y) w - nonTreeVecToEucl L Nc Nf (φ x y') w := by
        ext j; rfl
      rw [hvec]
      dsimp only [φ]
      unfold twoLevelCanonicalChartMap
      rw [nonTreeVecToEucl_euclToNonTreeVec, nonTreeVecToEucl_euclToNonTreeVec]
      dsimp only
      let p := (blockSiteEquiv hNf).symm w.1.1
      cases hp : p.2 w.1.2
      · dsimp only [Bool.cond_false]; rw [sub_self, norm_zero]
      · dsimp only [Bool.cond_true]
        set y1 := blockFibreEuclField L N0 Nc y (p.1, w.1.2)
        set y2 := blockFibreEuclField L N0 Nc y' (p.1, w.1.2)
        set xw := nonTreeVecToEucl L Nc Nf x w
        have hlog : ∀ u : EuclideanSpace ℝ (Fin (blockFibreLieDim L)), ‖u‖ ≤ r₀ →
            ‖logVec H hCl (expEucl H hCl u * expEucl H hCl xw)‖ ≤ 1 / 10 ∧
            expEucl H hCl (logVec H hCl (expEucl H hCl u * expEucl H hCl xw)) =
              expEucl H hCl u * expEucl H hCl xw := fun u hu ↦ by
          have h1 := subgroup_mul_sub_one_frobNorm_le_tljm
            (expEucl H hCl u) (expEucl H hCl xw)
          have hu1 := (expEucl_sub_one_le H hCl (hu.trans hr₀_10)).trans
            (mul_le_mul_of_nonneg_left hu (by norm_num))
          have hxw1 := (expEucl_sub_one_le H hCl ((hx w).trans hr₀_10)).trans
            (mul_le_mul_of_nonneg_left (hx w) (by norm_num))
          have hf : frobNorm (((expEucl H hCl u * expEucl H hCl xw).1 :
              Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) < frobLogRadius H hCl := by
            linarith
          obtain ⟨_, h10, hexp⟩ := expEucl_logVec_of_lt_frobLogRadius H hCl hf
          exact ⟨h10, hexp⟩
        obtain ⟨h1_10, h1_e⟩ := hlog y1 (hY_b hy (p.1, w.1.2))
        obtain ⟨h2_10, h2_e⟩ := hlog y2 (hY_b hy' (p.1, w.1.2))
        have hbi := (expEucl_biLipschitz_tenth H hCl h1_10 h2_10).1
        rw [h1_e, h2_e, coe_unitary_eq_val_tljm, coe_unitary_eq_val_tljm] at hbi
        have hmul_eq : frobNorm ((expEucl H hCl y1 * expEucl H hCl xw).1.1 -
            (expEucl H hCl y2 * expEucl H hCl xw).1.1) =
            frobNorm ((expEucl H hCl y1).1.1 - (expEucl H hCl y2).1.1) := by
          change frobNorm ((expEucl H hCl y1).1.1 * (expEucl H hCl xw).1.1 -
            (expEucl H hCl y2).1.1 * (expEucl H hCl xw).1.1) = _
          rw [← Matrix.sub_mul, frobNorm_unitary_mul_right _ (expEucl H hCl xw).1]
        rw [hmul_eq] at hbi
        have hyl := (expEucl_biLipschitz_tenth H hCl
          ((hY_b hy (p.1, w.1.2)).trans hr₀_10)
          ((hY_b hy' (p.1, w.1.2)).trans hr₀_10)).2
        rw [coe_unitary_eq_val_tljm, coe_unitary_eq_val_tljm] at hyl
        have hdy_eq : y1 - y2 =
            blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) (p.1, w.1.2) := by
          dsimp only [y1, y2]
          unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          by_cases hℓ : (p.1, w.1.2) ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
          · rw [dite_eq_left hℓ, dite_eq_left hℓ, dite_eq_left hℓ]; ext j; rfl
          · simp [hℓ]
        rw [hdy_eq] at hyl
        linarith
    refine (Finset.sum_le_sum fun w _ ↦ hpt w).trans ?_
    rw [sum_crossing_links_eq_eight_mul_tljm hNf
      (fun ℓ ↦ 3 * ‖blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) ℓ‖),
      ← Finset.mul_sum]
    have hdy_l1 : (∑ ℓ : Link4D Nc,
          ‖blockFibreEuclField L N0 Nc (fun j ↦ y j - y' j) ℓ‖) =
        ∑ w_1 : NonTreeLink4D N0 Nc,
          ‖nonTreeVecToEucl L N0 Nc (fun j ↦ y j - y' j) w_1‖ :=
      sum_extendTreeZero_norm_eq_tljm _
    rw [hdy_l1]; linarith

/-!
## Section 4 (`TLJM4`): Two-Level (`N0 ← Nc ← Nf`) `2 × 2` Block Coercivity
   (`LSMC3` Input `(iii)`),
   First-Level Inductive `T_0 ⟹ T_1` Step, and Coarse Marginal Sub-Gaussian MGF
-/

/-- Canonical linear coarse lift `canonicalEuclLift hNf Y : NonTreeLink4D Nc Nf → E` placing `0`
    on intra-cell non-tree links and `Y(z, μ)` on the `8` fine cell-crossing links of `(z, μ)`. -/
def canonicalEuclLift {E : Type*} [Zero E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) : NonTreeLink4D Nc Nf → E :=
  fun w ↦
    let p := (blockSiteEquiv hNf).symm w.1.1
    bif p.2 w.1.2 then Y (p.1, w.1.2) else 0

section TwoLevelLinearCoercivityHelpers

private lemma extendTreeZero_canonicalEuclLift_blockSite4D
    {E : Type*} [Zero E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    extendTreeZero (canonicalEuclLift hNf Y) (blockSite4D (Nf := Nf) z ξ, μ) =
      bif ξ μ then Y (z, μ) else 0 := by
  have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
    (blockSiteEquiv hNf).symm_apply_apply (z, ξ)
  unfold extendTreeZero
  cases hξ : ξ μ
  · by_cases hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hnot]; unfold canonicalEuclLift; dsimp only; rw [hsymm]; simp [hξ]
    · rw [dite_eq_right hnot]; rfl
  · have hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
      not_mem_treeLinkFinset_of_exit hNf z hξ
    rw [dite_eq_left hnot]; unfold canonicalEuclLift; dsimp only; rw [hsymm]; simp [hξ]

private lemma shiftSite4D_blockSite4D_false_tljm {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma shiftSite4D_blockSite4D_true_tljm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = true) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) (shiftSite4D z ν) (Function.update ξ ν false) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp only [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep, hξ, Bool.cond_true,
      Function.update_self, Bool.cond_false, Pi.add_apply, Nat.cast_zero, add_zero]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, blockSite4D, fineOffset, dblSite4D, h]

private lemma condStepSite_blockSite4D_false_tljm {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hξ : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ξ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp [condStepSite]
  · simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_tljm z (hξ rfl)

private lemma condStepSite_four_from_dbl_tljm {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite
      (condStepSite
        (condStepSite
          (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)))
      (σ 3) (η (σ 3)) = blockSite4D (Nf := Nf) x η := by
  have hcs : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
    cases b
    · simp [condStepSite, boolStep]
    · funext ρ
      by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · simp [condStepSite, shiftSite4D, boolStep, h]
  simp only [hcs]
  have hsum : (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
    rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
    funext ρ
    simp only [Finset.sum_apply, fineOffset]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
    · intro h; exact absurd (Finset.mem_univ ρ) h
  unfold blockSite4D
  rw [← hsum, Fin.sum_univ_four]
  abel

private lemma shift2_dblSite4D_eq_tljm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  have h0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x (fun _ ↦ false) :=
    (blockSite4D_zeroParity x).symm
  rw [h0, shiftSite4D_blockSite4D_false_tljm x rfl,
    shiftSite4D_blockSite4D_true_tljm hNf x (by simp)]
  have hclr : Function.update (Function.update (fun _ : Fin 4 ↦ false) μ true) μ false =
      fun _ ↦ false := by
    funext ρ; by_cases h : ρ = μ <;> simp [h]
  rw [hclr, blockSite4D_zeroParity]

private lemma linStapledAvg_canonicalEuclLift_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) (ℓ : Link4D Nc) :
    linStapledAvg (extendTreeZero (canonicalEuclLift hNf Y)) ℓ = Y ℓ := by
  set Z_Y := extendTreeZero (canonicalEuclLift hNf Y)
  have hfwd0 : ∀ (w : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans Z_Y (dblSite4D (Nf := Nf) w) η σ = 0 := fun w η σ ↦ by
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ζ : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ1, ζ0, hne]
    have h2_ζ : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ2, ζ1, ζ0, hne21, hne20]
    have h3_ζ : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
      have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
    have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
      (blockSite4D_zeroParity w).symm
    have hs0 := condStepSite_blockSite4D_false_tljm (Nf := Nf) w (ξ := ζ0) (ν := σ 0)
      (η (σ 0)) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_tljm (Nf := Nf) w (ξ := ζ1) (ν := σ 1)
      (η (σ 1)) h1_ζ
    have hs2 := condStepSite_blockSite4D_false_tljm (Nf := Nf) w (ξ := ζ2) (ν := σ 2)
      (η (σ 2)) h2_ζ
    have hstep0 : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        (b = true → ζ ν = false) →
        linCondStep Z_Y (blockSite4D (Nf := Nf) w ζ) ν b = 0 := fun ζ ν b hb ↦ by
      cases b
      · rfl
      · dsimp only [linCondStep, Bool.cond_true, Z_Y]
        rw [extendTreeZero_canonicalEuclLift_blockSite4D hNf Y w ζ ν, hb rfl]
        rfl
    unfold linFwdTrans; dsimp only
    rw [hy0]
    have c0 := hstep0 ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
    rw [hs0]
    have c1 := hstep0 ζ1 (σ 1) (η (σ 1)) h1_ζ
    rw [hs1]
    have c2 := hstep0 ζ2 (σ 2) (η (σ 2)) h2_ζ
    rw [hs2]
    have c3 := hstep0 ζ3 (σ 3) (η (σ 3)) h3_ζ
    rw [c0, c1, c2, c3]; abel
  have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      linStapledPath Z_Y ℓ η σ = Y ℓ := fun η hη σ ↦ by
    have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    unfold linStapledPath linLongTwoStep
    rw [hfwd0 ℓ.1 η σ, hfwd0 (shiftSite4D ℓ.1 ℓ.2) η σ,
      shiftSite4D_blockSite4D_false_tljm ℓ.1 hημ]
    dsimp only [Z_Y]
    rw [extendTreeZero_canonicalEuclLift_blockSite4D hNf Y ℓ.1 η ℓ.2,
      extendTreeZero_canonicalEuclLift_blockSite4D hNf Y ℓ.1
        (Function.update η ℓ.2 true) ℓ.2, hημ, Function.update_self]
    dsimp only [Bool.cond_false, Bool.cond_true]; abel
  unfold linStapledAvg
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hcard_face_all : ∀ ν : Fin 4, (faceOffsets4D ν).card = 8 :=
    fun ν ↦ by fin_cases ν <;> decide
  have hcard_face : (faceOffsets4D ℓ.2).card = 8 := hcard_face_all ℓ.2
  have hsum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      linStapledPath Z_Y ℓ η σ) =
      (192 : ℝ) • Y ℓ := by
    rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hpath η hη σ]
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul]; norm_num
  rw [hsum, smul_smul]; norm_num

private lemma linStapledAvg_add_tljm
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (A₁ A₂ : Link4D Nf → E) (ℓ : Link4D Nc) :
    linStapledAvg (A₁ + A₂) ℓ = linStapledAvg A₁ ℓ + linStapledAvg A₂ ℓ := by
  have hc : ∀ z ρ b, linCondStep (A₁ + A₂) z ρ b =
      linCondStep A₁ z ρ b + linCondStep A₂ z ρ b := fun z ρ b ↦ by
    cases b <;> simp [linCondStep]
  have hf : ∀ z η σ, linFwdTrans (A₁ + A₂) z η σ =
      linFwdTrans A₁ z η σ + linFwdTrans A₂ z η σ := fun z η σ ↦ by
    unfold linFwdTrans; simp only [hc]; abel
  have hl : ∀ z μ, linLongTwoStep (A₁ + A₂) z μ =
      linLongTwoStep A₁ z μ + linLongTwoStep A₂ z μ := fun z μ ↦ by
    unfold linLongTwoStep; dsimp only [Pi.add_apply]; abel
  have hp : ∀ η σ, linStapledPath (A₁ + A₂) ℓ η σ =
      linStapledPath A₁ ℓ η σ + linStapledPath A₂ ℓ η σ := fun η σ ↦ by
    unfold linStapledPath; rw [hf, hl, hf]; abel
  unfold linStapledAvg
  simp_rw [hp, Finset.sum_add_distrib, smul_add]

private lemma sum_linStapledAvg_sub_corner_sq_le_tljm
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ ℓ : Link4D Nc, ‖linStapledAvg A ℓ -
        linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) ≤
      256 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have hnorm_pt : ∀ (x : Site4D Nc) {p : Plaquette4D Nf},
      p ∈ blockPlaqFinset hNf x →
      ‖linPlaqCurl A p‖ ≤
        Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) :=
    fun x {p} hp ↦ Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖linPlaqCurl A q‖) hp)
  have hrib : ∀ (x : Site4D Nc) {ζ : Fin 4 → Bool} {μ ν : Fin 4} (b : Bool),
      ζ μ = false → (b = true → ν ≠ μ) → (b = true → ζ ν = false) →
      let y := blockSite4D (Nf := Nf) x ζ
      let y' := condStepSite y ν b
      let z := shiftSite4D (shiftSite4D y μ) μ
      (Function.update ζ ν (b || ζ ν)) μ = false ∧
      y' = blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) ∧
      condStepSite z ν b = shiftSite4D (shiftSite4D y' μ) μ ∧
      ‖(linCondStep A y ν b + linLongTwoStep A y' μ - linCondStep A z ν b) -
          linLongTwoStep A y μ‖ ≤
        2 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) := by
    intro x ζ μ ν b hζμ hb_ne hb_ζ y y' z
    have hup_μ : (Function.update ζ ν (b || ζ ν)) μ = false := by
      cases b
      · simp [hζμ]
      · simp [(hb_ne rfl).symm, hζμ]
    have hy'_eq : y' = blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) :=
      condStepSite_blockSite4D_false_tljm x b hb_ζ
    refine ⟨hup_μ, hy'_eq, ?_, ?_⟩
    · cases b
      · rfl
      · have hne : μ ≠ ν := (hb_ne rfl).symm
        dsimp only [y', z, condStepSite, Bool.cond_true]
        rw [shiftSite4D_comm (shiftSite4D y μ) hne, shiftSite4D_comm y hne]
    · cases b
      · dsimp only [y', z, condStepSite, linCondStep, Bool.cond_false]
        have hz0 : (0 : E) + linLongTwoStep A y μ - 0 - linLongTwoStep A y μ = 0 := by abel
        rw [hz0, norm_zero]; positivity
      · have hne : μ ≠ ν := (hb_ne rfl).symm
        dsimp only [y', z, condStepSite, linCondStep, Bool.cond_true, linLongTwoStep]
        have hc1 : shiftSite4D (shiftSite4D y ν) μ = shiftSite4D (shiftSite4D y μ) ν :=
          shiftSite4D_comm y hne.symm
        let o1 := A (y, μ) + A (shiftSite4D y μ, ν) - A (shiftSite4D y ν, μ) - A (y, ν)
        let o2 := A (shiftSite4D y μ, μ) + A (shiftSite4D (shiftSite4D y μ) μ, ν) -
          A (shiftSite4D (shiftSite4D y μ) ν, μ) - A (shiftSite4D y μ, ν)
        have hid : (A (y, ν) +
              (A (shiftSite4D y ν, μ) + A (shiftSite4D (shiftSite4D y ν) μ, μ)) -
              A (shiftSite4D (shiftSite4D y μ) μ, ν)) -
            (A (y, μ) + A (shiftSite4D y μ, μ)) = -(o1 + o2) := by
          dsimp only [o1, o2]; rw [hc1]; abel
        rw [hid, norm_neg]
        have ho_bd : ∀ (ξ_s : Fin 4 → Bool),
            ‖A (blockSite4D (Nf := Nf) x ξ_s, μ) +
                A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) μ, ν) -
                A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) ν, μ) -
                A (blockSite4D (Nf := Nf) x ξ_s, ν)‖ ≤
              Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) :=
          fun ξ_s ↦ by
            by_cases hlt : μ < ν
            · let p : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ_s, ⟨(μ, ν), hlt⟩)
              have hp : p ∈ blockPlaqFinset hNf x := by
                unfold blockPlaqFinset; rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _,
                  congrArg Prod.fst ((blockSiteEquiv hNf).symm_apply_apply (x, ξ_s))⟩
              exact hnorm_pt x hp
            · have hgt : ν < μ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
              let p : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ_s, ⟨(ν, μ), hgt⟩)
              have hp : p ∈ blockPlaqFinset hNf x := by
                unfold blockPlaqFinset; rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _,
                  congrArg Prod.fst ((blockSiteEquiv hNf).symm_apply_apply (x, ξ_s))⟩
              have hneg : A (blockSite4D (Nf := Nf) x ξ_s, μ) +
                  A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) μ, ν) -
                  A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) ν, μ) -
                  A (blockSite4D (Nf := Nf) x ξ_s, ν) = -linPlaqCurl A p := by
                unfold linPlaqCurl; dsimp only [p]; abel
              rw [hneg, norm_neg]; exact hnorm_pt x hp
        have hy_s : shiftSite4D y μ = blockSite4D (Nf := Nf) x (Function.update ζ μ true) :=
          shiftSite4D_blockSite4D_false_tljm x hζμ
        have ho1 := ho_bd ζ
        have ho2 := ho_bd (Function.update ζ μ true)
        rw [← hy_s] at ho2
        linarith [norm_add_le o1 o2]
  have hpath_le : ∀ (x : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool},
      η ∈ faceOffsets4D μ → ∀ σ : Equiv.Perm (Fin 4),
      ‖linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ≤
        8 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) := by
    intro x μ η hη σ
    have hημ : η μ = false := (Finset.mem_filter.mp hη).2
    have hb_ne : ∀ i : Fin 4, η (σ i) = true → σ i ≠ μ := fun i hi heq ↦ by
      rw [heq, hημ] at hi; exact Bool.false_ne_true hi
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ζ : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ1, ζ0, hne]
    have h2_ζ : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ2, ζ1, ζ0, hne21, hne20]
    have h3_ζ : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
      have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
    obtain ⟨hζ1μ, hy1, hz1, hd0⟩ := hrib x (ζ := ζ0) (μ := μ) (ν := σ 0) (η (σ 0))
      rfl (hb_ne 0) (fun _ ↦ rfl)
    obtain ⟨hζ2μ, hy2, hz2, hd1⟩ := hrib x (ζ := ζ1) (μ := μ) (ν := σ 1) (η (σ 1))
      hζ1μ (hb_ne 1) h1_ζ
    obtain ⟨hζ3μ, hy3, hz3, hd2⟩ := hrib x (ζ := ζ2) (μ := μ) (ν := σ 2) (η (σ 2))
      hζ2μ (hb_ne 2) h2_ζ
    obtain ⟨_, hy4, _, hd3⟩ := hrib x (ζ := ζ3) (μ := μ) (ν := σ 3) (η (σ 3))
      hζ3μ (hb_ne 3) h3_ζ
    let y0 := dblSite4D (Nf := Nf) x
    let y1 := condStepSite y0 (σ 0) (η (σ 0))
    let y2 := condStepSite y1 (σ 1) (η (σ 1))
    let y3 := condStepSite y2 (σ 2) (η (σ 2))
    let y4 := condStepSite y3 (σ 3) (η (σ 3))
    let z0 := dblSite4D (Nf := Nf) (shiftSite4D x μ)
    let z1 := condStepSite z0 (σ 0) (η (σ 0))
    let z2 := condStepSite z1 (σ 1) (η (σ 1))
    let z3 := condStepSite z2 (σ 2) (η (σ 2))
    have hy0_eq : blockSite4D (Nf := Nf) x ζ0 = y0 :=
      blockSite4D_zeroParity x
    have hy1_eq : blockSite4D (Nf := Nf) x ζ1 = y1 := by
      dsimp [y1]; rw [← hy0_eq]; exact hy1.symm
    have hy2_eq : blockSite4D (Nf := Nf) x ζ2 = y2 := by
      dsimp [y2]; rw [← hy1_eq]; exact hy2.symm
    have hy3_eq : blockSite4D (Nf := Nf) x ζ3 = y3 := by
      dsimp [y3]; rw [← hy2_eq]; exact hy3.symm
    have hy4_end : y4 = blockSite4D (Nf := Nf) x η := condStepSite_four_from_dbl_tljm x η σ
    have hz0_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ0) μ) μ = z0 := by
      rw [hy0_eq]; exact shift2_dblSite4D_eq_tljm hNf x μ
    have hz1_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ1) μ) μ = z1 := by
      dsimp [z1]; rw [← hz0_eq, hz1, hy1]
    have hz2_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ2) μ) μ = z2 := by
      dsimp [z2]; rw [← hz1_eq, hz2, hy2]
    have hz3_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ3) μ) μ = z3 := by
      dsimp [z3]; rw [← hz2_eq, hz3, hy3]
    have hy4_step : condStepSite (blockSite4D (Nf := Nf) x ζ3) (σ 3) (η (σ 3)) = y4 := by
      dsimp [y4]; rw [hy3_eq]
    rw [hz0_eq, hy1, hy0_eq, hy1_eq] at hd0
    rw [hz1_eq, hy2, hy1_eq, hy2_eq] at hd1
    rw [hz2_eq, hy3, hy2_eq, hy3_eq] at hd2
    rw [hz3_eq, hy4_step, hy3_eq, hy4_end] at hd3
    have htel : linStapledPath A (x, μ) η σ - linLongTwoStep A y0 μ =
        ((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
            linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ) +
        ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
            linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ) +
        ((linCondStep A y2 (σ 2) (η (σ 2)) + linLongTwoStep A y3 μ -
            linCondStep A z2 (σ 2) (η (σ 2))) - linLongTwoStep A y2 μ) +
        ((linCondStep A y3 (σ 3) (η (σ 3)) +
            linLongTwoStep A (blockSite4D (Nf := Nf) x η) μ -
            linCondStep A z3 (σ 3) (η (σ 3))) - linLongTwoStep A y3 μ) := by
      unfold linStapledPath linFwdTrans; dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]; abel
    rw [htel]
    have t1 := norm_add_le
      (((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
          linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ) +
        ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
          linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ) +
        ((linCondStep A y2 (σ 2) (η (σ 2)) + linLongTwoStep A y3 μ -
          linCondStep A z2 (σ 2) (η (σ 2))) - linLongTwoStep A y2 μ))
      ((linCondStep A y3 (σ 3) (η (σ 3)) +
          linLongTwoStep A (blockSite4D (Nf := Nf) x η) μ -
          linCondStep A z3 (σ 3) (η (σ 3))) - linLongTwoStep A y3 μ)
    have t2 := norm_add_le
      (((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
          linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ) +
        ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
          linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ))
      ((linCondStep A y2 (σ 2) (η (σ 2)) + linLongTwoStep A y3 μ -
          linCondStep A z2 (σ 2) (η (σ 2))) - linLongTwoStep A y2 μ)
    have t3 := norm_add_le
      ((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
          linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ)
      ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
          linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ)
    linarith
  have havg_le : ∀ ℓ : Link4D Nc,
      ‖linStapledAvg A ℓ - linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 ≤
        64 * ∑ q ∈ blockPlaqFinset hNf ℓ.1, ‖linPlaqCurl A q‖ ^ 2 :=
    fun ⟨x, μ⟩ ↦ by
    have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hcard_face : (faceOffsets4D μ).card = 8 := by fin_cases μ <;> decide
    set c := linLongTwoStep A (dblSite4D (Nf := Nf) x) μ
    set B := 8 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2)
    have hc192 : (1 / 192 : ℝ) •
        (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c) = c := by
      simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face,
        ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_smul, smul_smul]; norm_num
    have hdiff : linStapledAvg A (x, μ) - c =
        (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (linStapledPath A (x, μ) η σ - c) := by
      unfold linStapledAvg
      simp only [Finset.sum_sub_distrib, smul_sub, hc192]
    have hnorm : ‖linStapledAvg A (x, μ) - c‖ ≤ B := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
      have h1 : ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            (linStapledPath A (x, μ) η σ - c)‖ ≤ 192 * B := by
        refine (norm_sum_le _ _).trans ?_
        refine ((Finset.sum_le_sum fun η hη ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ hpath_le x μ hη σ)).trans ?_)
        simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face, nsmul_eq_mul]
        push_cast; dsimp only [B]; linarith
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hB_sq : B ^ 2 = 64 * ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2 := by
      dsimp only [B]
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)]
      norm_num
    rwa [hB_sq] at hsq
  have hpart : (∑ x : Site4D Nc, ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) =
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
    let eqvP : (Site4D Nc × (Fin 4 → Bool)) × PlaqPlane4D ≃ Plaquette4D Nf :=
      (blockSiteEquiv hNf).prodCongr (Equiv.refl PlaqPlane4D)
    have hblock : ∀ x : Site4D Nc,
        (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) =
          ∑ ξ : Fin 4 → Bool, ∑ pq : PlaqPlane4D,
            ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2 := fun x ↦ by
      rw [← Fintype.sum_prod_type']
      symm
      refine Finset.sum_bij
        (fun (r : (Fin 4 → Bool) × PlaqPlane4D) _ ↦ (blockSite4D (Nf := Nf) x r.1, r.2))
        (fun r _ ↦ by
          unfold blockPlaqFinset; rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _,
            congrArg Prod.fst ((blockSiteEquiv hNf).symm_apply_apply (x, r.1))⟩)
        (fun r₁ _ r₂ _ h ↦ by
          have h1 : blockSiteEquiv hNf (x, r₁.1) = blockSiteEquiv hNf (x, r₂.1) :=
            (Prod.mk.inj h).1
          exact Prod.ext (congrArg Prod.snd ((blockSiteEquiv hNf).injective h1))
            (Prod.mk.inj h).2)
        (fun q hq ↦ by
          have hqx : ((blockSiteEquiv hNf).symm q.1).1 = x := (Finset.mem_filter.mp hq).2
          refine ⟨(((blockSiteEquiv hNf).symm q.1).2, q.2), Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSiteEquiv hNf (x, ((blockSiteEquiv hNf).symm q.1).2) = q.1
            have hp : (x, ((blockSiteEquiv hNf).symm q.1).2) =
                (blockSiteEquiv hNf).symm q.1 := Prod.ext hqx.symm rfl
            rw [hp, (blockSiteEquiv hNf).apply_symm_apply]
          · rfl)
        (fun _ _ ↦ rfl)
    simp_rw [hblock]
    rw [← Equiv.sum_comp eqvP (fun p ↦ ‖linPlaqCurl A p‖ ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  calc (∑ ℓ : Link4D Nc, ‖linStapledAvg A ℓ -
          linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2)
      ≤ ∑ ℓ : Link4D Nc,
          64 * ∑ q ∈ blockPlaqFinset hNf ℓ.1, ‖linPlaqCurl A q‖ ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ havg_le ℓ
    _ = 256 * ∑ x : Site4D Nc, ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ = 256 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by rw [hpart]

private lemma sum_coarsePlaqCurl_linLongTwoStep_sq_le_four_tljm
    {E : Type*} [SeminormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ P : Plaquette4D Nc,
        ‖linPlaqCurl (fun ℓ : Link4D Nc ↦
          linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) P‖ ^ 2) ≤
      4 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have hpt : ∀ P : Plaquette4D Nc,
      ‖linPlaqCurl (fun ℓ : Link4D Nc ↦
          linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) P‖ ^ 2 ≤
        4 * ∑ ξ : Fin 4 → Bool,
          ‖linPlaqCurl A (blockSite4D (Nf := Nf) P.1 ξ, P.2)‖ ^ 2 :=
    fun ⟨z, ⟨⟨μ, ν⟩, hlt⟩⟩ ↦ by
    have hne : μ ≠ ν := ne_of_lt hlt
    let ξ00 : Fin 4 → Bool := fun _ ↦ false
    let ξ10 : Fin 4 → Bool := Function.update ξ00 μ true
    let ξ01 : Fin 4 → Bool := Function.update ξ00 ν true
    let ξ11 : Fin 4 → Bool := Function.update ξ10 ν true
    have hy00 : blockSite4D (Nf := Nf) z ξ00 = dblSite4D (Nf := Nf) z :=
      blockSite4D_zeroParity z
    have hy10 : blockSite4D (Nf := Nf) z ξ10 = shiftSite4D (dblSite4D (Nf := Nf) z) μ := by
      rw [← hy00, shiftSite4D_blockSite4D_false_tljm z rfl]
    have hy01 : blockSite4D (Nf := Nf) z ξ01 = shiftSite4D (dblSite4D (Nf := Nf) z) ν := by
      rw [← hy00, shiftSite4D_blockSite4D_false_tljm z rfl]
    have hy11 : blockSite4D (Nf := Nf) z ξ11 =
        shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) ν := by
      rw [← hy10, shiftSite4D_blockSite4D_false_tljm z (by simp [ξ10, ξ00, hne.symm])]
    have h2x2 : linPlaqCurl (fun ℓ : Link4D Nc ↦
          linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) (z, ⟨(μ, ν), hlt⟩) =
        linPlaqCurl A (blockSite4D (Nf := Nf) z ξ00, ⟨(μ, ν), hlt⟩) +
          linPlaqCurl A (blockSite4D (Nf := Nf) z ξ10, ⟨(μ, ν), hlt⟩) +
          linPlaqCurl A (blockSite4D (Nf := Nf) z ξ01, ⟨(μ, ν), hlt⟩) +
          linPlaqCurl A (blockSite4D (Nf := Nf) z ξ11, ⟨(μ, ν), hlt⟩) := by
      rw [hy00, hy10, hy01, hy11]
      unfold linPlaqCurl linLongTwoStep
      dsimp only
      rw [← shift2_dblSite4D_eq_tljm hNf z μ, ← shift2_dblSite4D_eq_tljm hNf z ν,
        shiftSite4D_comm (shiftSite4D (dblSite4D (Nf := Nf) z) μ) hne,
        shiftSite4D_comm (dblSite4D (Nf := Nf) z) hne,
        shiftSite4D_comm (shiftSite4D (dblSite4D (Nf := Nf) z) ν) hne.symm]
      abel
    rw [h2x2]
    let f : (Fin 4 → Bool) → ℝ := fun ξ ↦
      ‖linPlaqCurl A (blockSite4D (Nf := Nf) z ξ, ⟨(μ, ν), hlt⟩)‖
    have hhn : ‖linPlaqCurl A (blockSite4D (Nf := Nf) z ξ00, ⟨(μ, ν), hlt⟩) +
        linPlaqCurl A (blockSite4D (Nf := Nf) z ξ10, ⟨(μ, ν), hlt⟩) +
        linPlaqCurl A (blockSite4D (Nf := Nf) z ξ01, ⟨(μ, ν), hlt⟩) +
        linPlaqCurl A (blockSite4D (Nf := Nf) z ξ11, ⟨(μ, ν), hlt⟩)‖ ≤
        f ξ00 + f ξ10 + f ξ01 + f ξ11 := by
      have t1 := norm_add_le
        (linPlaqCurl A (blockSite4D (Nf := Nf) z ξ00, ⟨(μ, ν), hlt⟩) +
          linPlaqCurl A (blockSite4D (Nf := Nf) z ξ10, ⟨(μ, ν), hlt⟩) +
          linPlaqCurl A (blockSite4D (Nf := Nf) z ξ01, ⟨(μ, ν), hlt⟩))
        (linPlaqCurl A (blockSite4D (Nf := Nf) z ξ11, ⟨(μ, ν), hlt⟩))
      have t2 := norm_add_le
        (linPlaqCurl A (blockSite4D (Nf := Nf) z ξ00, ⟨(μ, ν), hlt⟩) +
          linPlaqCurl A (blockSite4D (Nf := Nf) z ξ10, ⟨(μ, ν), hlt⟩))
        (linPlaqCurl A (blockSite4D (Nf := Nf) z ξ01, ⟨(μ, ν), hlt⟩))
      have t3 := norm_add_le
        (linPlaqCurl A (blockSite4D (Nf := Nf) z ξ00, ⟨(μ, ν), hlt⟩))
        (linPlaqCurl A (blockSite4D (Nf := Nf) z ξ10, ⟨(μ, ν), hlt⟩))
      dsimp only [f]; linarith
    have hsq4 : (f ξ00 + f ξ10 + f ξ01 + f ξ11) ^ 2 ≤
        4 * (f ξ00 ^ 2 + f ξ10 ^ 2 + f ξ01 ^ 2 + f ξ11 ^ 2) := by
      nlinarith [sq_nonneg (f ξ00 - f ξ10), sq_nonneg (f ξ00 - f ξ01),
        sq_nonneg (f ξ00 - f ξ11), sq_nonneg (f ξ10 - f ξ01),
        sq_nonneg (f ξ10 - f ξ11), sq_nonneg (f ξ01 - f ξ11)]
    have hne_10_00 : ξ10 ≠ ξ00 := fun h ↦ by
      have := congrFun h μ; simp [ξ10, ξ00] at this
    have hne_01_00 : ξ01 ≠ ξ00 := fun h ↦ by
      have := congrFun h ν; simp [ξ01, ξ00] at this
    have hne_01_10 : ξ01 ≠ ξ10 := fun h ↦ by
      have := congrFun h μ; simp [ξ01, ξ10, ξ00, hne] at this
    have hne_11_00 : ξ11 ≠ ξ00 := fun h ↦ by
      have := congrFun h ν; simp [ξ11, ξ00] at this
    have hne_11_10 : ξ11 ≠ ξ10 := fun h ↦ by
      have := congrFun h ν; simp [ξ11, ξ10, ξ00, hne.symm] at this
    have hne_11_01 : ξ11 ≠ ξ01 := fun h ↦ by
      have := congrFun h μ; simp [ξ11, ξ01, ξ10, ξ00, hne] at this
    let S4 : Finset (Fin 4 → Bool) := {ξ00, ξ10, ξ01, ξ11}
    have hS4_sum : (∑ ξ ∈ S4, f ξ ^ 2) =
        f ξ00 ^ 2 + f ξ10 ^ 2 + f ξ01 ^ 2 + f ξ11 ^ 2 := by
      dsimp only [S4]
      rw [Finset.sum_insert (by simp [hne_10_00.symm, hne_01_00.symm, hne_11_00.symm]),
        Finset.sum_insert (by simp [hne_01_10.symm, hne_11_10.symm]),
        Finset.sum_insert (by simp [hne_11_01.symm]), Finset.sum_singleton]
      ring
    have hsub : (∑ ξ ∈ S4, f ξ ^ 2) ≤ ∑ ξ : Fin 4 → Bool, f ξ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact (pow_le_pow_left₀ (norm_nonneg _) hhn 2).trans
      (hsq4.trans (by rw [← hS4_sum]; exact mul_le_mul_of_nonneg_left hsub (by norm_num)))
  calc (∑ P : Plaquette4D Nc,
          ‖linPlaqCurl (fun ℓ : Link4D Nc ↦
            linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) P‖ ^ 2)
      ≤ ∑ P : Plaquette4D Nc,
          4 * ∑ ξ : Fin 4 → Bool,
            ‖linPlaqCurl A (blockSite4D (Nf := Nf) P.1 ξ, P.2)‖ ^ 2 :=
        Finset.sum_le_sum fun P _ ↦ hpt P
    _ = 4 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        let eqvP : (Site4D Nc × (Fin 4 → Bool)) × PlaqPlane4D ≃ Plaquette4D Nf :=
          (blockSiteEquiv hNf).prodCongr (Equiv.refl PlaqPlane4D)
        rw [← Equiv.sum_comp eqvP (fun p ↦ ‖linPlaqCurl A p‖ ^ 2),
          Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun (z : Site4D Nc) _ ↦ ?_
        rw [Finset.sum_comm]
        rfl

end TwoLevelLinearCoercivityHelpers

/-- **`TLJM4a` (`twoLevel_linear_plaq_stapled_coercive` — `LSMC3` Input `(iii)` Linear Algebra):**
    Volume-uniform two-level (`N0 ← Nc ← Nf`) `2 × 2` block coercivity: for **every**
    normed space `E`, every fine non-tree field `X : NonTreeLink4D Nc Nf → E`, and every level-1
    non-tree field `W₁ : NonTreeLink4D N0 Nc → E` (`Y := extendTreeZero W₁`,
    `Z := extendTreeZero (X + canonicalEuclLift hNf Y)`):
    1. Coarse plaquette curls are controlled solely by fine curls of `Z` and level-0 stapled
       averages of `X`:
       `∑_{P : Plaquette4D Nc} ‖linPlaqCurl Y P‖ ^ 2 ≤ 18444 * S_P0 + 72 * S_W0`;
    2. Fine fluctuations are controlled relative to `‖W₁‖^2` solely by `S_P0` and `S_W0`:
       `∑_w ‖X w‖ ^ 2 ≤ 728 * S_P0 + 256 * S_W0 + 272 * ∑_{w₁} ‖W₁ w₁‖ ^ 2`;
    3. Both `∑_{w₁} ‖W₁ w₁‖^2` and `∑_w ‖X w‖^2` are bounded unconditionally by
       `(S_P0, S_W0, S_W1)` with `|N0|`-free constants. -/
theorem twoLevel_linear_plaq_stapled_coercive
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (X : NonTreeLink4D Nc Nf → E)
    (W₁ : NonTreeLink4D N0 Nc → E) :
    let Y := extendTreeZero W₁
    let Z := extendTreeZero (X + canonicalEuclLift hNf Y)
    let S_P0 := ∑ p : Plaquette4D Nf, ‖linPlaqCurl Z p‖ ^ 2
    let S_W0 := ∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero X) ℓ‖ ^ 2
    let S_W1 := ∑ ℓ₀ : Link4D N0, ‖linStapledAvg Y ℓ₀‖ ^ 2
    (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ≤ 18444 * S_P0 + 72 * S_W0 ∧
    (∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2) ≤
      728 * S_P0 + 256 * S_W0 + 272 * (∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2) ∧
    (∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2) ≤
      64 * S_W1 + 26208 * S_W0 + 6713616 * S_P0 := by
  intro Y Z S_P0 S_W0 S_W1
  have hZ_add : Z = extendTreeZero X + extendTreeZero (canonicalEuclLift hNf Y) := by
    funext e
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) <;> simp [Z, extendTreeZero, he]
  have hstap_Z : ∀ ℓ : Link4D Nc,
      linStapledAvg Z ℓ = linStapledAvg (extendTreeZero X) ℓ + Y ℓ := fun ℓ ↦ by
    rw [hZ_add, linStapledAvg_add_tljm, linStapledAvg_canonicalEuclLift_eq hNf Y ℓ]
  -- 1. Bound `∑_P ‖linPlaqCurl Y P‖^2`:
  set L_c : Link4D Nc → E := fun ℓ ↦ linLongTwoStep Z (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
  set D_c : Link4D Nc → E := fun ℓ ↦ linStapledAvg Z ℓ - L_c ℓ
  set A_x : Link4D Nc → E := fun ℓ ↦ linStapledAvg (extendTreeZero X) ℓ
  have hY_decomp : ∀ P : Plaquette4D Nc,
      linPlaqCurl Y P = linPlaqCurl L_c P + linPlaqCurl D_c P - linPlaqCurl A_x P := fun P ↦ by
    have hY_ℓ : ∀ ℓ : Link4D Nc, Y ℓ = L_c ℓ + D_c ℓ - A_x ℓ := fun ℓ ↦ by
      dsimp only [L_c, D_c, A_x]; rw [hstap_Z ℓ]; abel
    unfold linPlaqCurl; dsimp only
    rw [hY_ℓ, hY_ℓ, hY_ℓ, hY_ℓ]; abel
  have hpt3 : ∀ P : Plaquette4D Nc,
      ‖linPlaqCurl Y P‖ ^ 2 ≤
        3 * ‖linPlaqCurl L_c P‖ ^ 2 + 3 * ‖linPlaqCurl D_c P‖ ^ 2 +
          3 * ‖linPlaqCurl A_x P‖ ^ 2 := fun P ↦ by
    rw [hY_decomp P]
    have hn : ‖linPlaqCurl L_c P + linPlaqCurl D_c P - linPlaqCurl A_x P‖ ≤
        ‖linPlaqCurl L_c P‖ + ‖linPlaqCurl D_c P‖ + ‖linPlaqCurl A_x P‖ := by
      linarith [norm_sub_le (linPlaqCurl L_c P + linPlaqCurl D_c P) (linPlaqCurl A_x P),
        norm_add_le (linPlaqCurl L_c P) (linPlaqCurl D_c P)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖linPlaqCurl L_c P‖ - ‖linPlaqCurl D_c P‖),
      sq_nonneg (‖linPlaqCurl L_c P‖ - ‖linPlaqCurl A_x P‖),
      sq_nonneg (‖linPlaqCurl D_c P‖ - ‖linPlaqCurl A_x P‖)]
  have hL_c_le := sum_coarsePlaqCurl_linLongTwoStep_sq_le_four_tljm hNf Z
  have hD_c_le := (plaqCurl_sum_sq_le_24 D_c).trans
    (mul_le_mul_of_nonneg_left (sum_linStapledAvg_sub_corner_sq_le_tljm hNf Z) (by norm_num))
  have hA_x_le := plaqCurl_sum_sq_le_24 A_x
  have hcurl_Y : (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ≤
      18444 * S_P0 + 72 * S_W0 := by
    have hs := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) ↦ hpt3 P
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    dsimp only [S_P0, S_W0, L_c, D_c, A_x] at hL_c_le hD_c_le hA_x_le hs ⊢
    linarith
  -- 2. Bound `∑_w ‖X w‖^2` relative to `∑_{w₁} ‖W₁ w₁‖^2`:
  have hY_sq : (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) =
      ∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2 :=
    sum_norm_sq_extendTreeZero W₁
  have hlift_sq : (∑ w : NonTreeLink4D Nc Nf, ‖canonicalEuclLift hNf Y w‖ ^ 2) =
      8 * ∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2 := by
    rw [← hY_sq, ← sum_crossing_links_eq_eight_mul_tljm hNf (fun ℓ ↦ ‖Y ℓ‖ ^ 2)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    unfold canonicalEuclLift; dsimp only
    cases ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2 <;> simp
  have hU_le := sharpNonTree_plaq_stapled_sum_le hNf (X + canonicalEuclLift hNf Y)
  have hstap_U : (∑ ℓ : Link4D Nc, ‖linStapledAvg Z ℓ‖ ^ 2) ≤
      2 * S_W0 + 2 * ∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2 := by
    rw [← hY_sq]
    have hp : ∀ ℓ : Link4D Nc, ‖linStapledAvg Z ℓ‖ ^ 2 ≤
        2 * ‖linStapledAvg (extendTreeZero X) ℓ‖ ^ 2 + 2 * ‖Y ℓ‖ ^ 2 := fun ℓ ↦ by
      rw [hstap_Z ℓ]
      have hn := norm_add_le (linStapledAvg (extendTreeZero X) ℓ) (Y ℓ)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖linStapledAvg (extendTreeZero X) ℓ‖ - ‖Y ℓ‖)]
    refine (Finset.sum_le_sum fun ℓ _ ↦ hp ℓ).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hX_from_U : (∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2) ≤
      2 * (∑ w : NonTreeLink4D Nc Nf, ‖(X + canonicalEuclLift hNf Y) w‖ ^ 2) +
        2 * (∑ w : NonTreeLink4D Nc Nf, ‖canonicalEuclLift hNf Y w‖ ^ 2) := by
    have hp : ∀ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2 ≤
        2 * ‖(X + canonicalEuclLift hNf Y) w‖ ^ 2 + 2 * ‖canonicalEuclLift hNf Y w‖ ^ 2 :=
      fun w ↦ by
        have hid : X w = (X + canonicalEuclLift hNf Y) w - canonicalEuclLift hNf Y w := by
          dsimp; abel
        have hn : ‖X w‖ ≤
            ‖(X + canonicalEuclLift hNf Y) w‖ + ‖canonicalEuclLift hNf Y w‖ := by
          conv_lhs => rw [hid]
          exact norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg
          (‖(X + canonicalEuclLift hNf Y) w‖ - ‖canonicalEuclLift hNf Y w‖)]
    refine (Finset.sum_le_sum fun w _ ↦ hp w).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hX_rel : (∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2) ≤
      728 * S_P0 + 256 * S_W0 + 272 * (∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2) := by
    dsimp only [Z, S_P0] at hU_le hstap_U ⊢
    linarith [hX_from_U, hU_le, hstap_U, hlift_sq]
  -- 3. Bound `∑_{w₁} ‖W₁ w₁‖^2`:
  have hW1_le := sharpNonTree_plaq_stapled_sum_le hNc W₁
  refine ⟨hcurl_Y, hX_rel, ?_⟩
  dsimp only [Y, S_W1] at hW1_le ⊢
  linarith [hW1_le, hcurl_Y]

/-- Two-level coarse Schur strong-convexity modulus
    `kappaTwoLevelCoarse L a_1 β₀ = (β₀ / 32) * sharpNonTreeCoercivityConst a_1 +
      killingRatio L / 48`. -/
def kappaTwoLevelCoarse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a_1 β₀ : ℝ) : ℝ :=
  (β₀ / 32) * sharpNonTreeCoercivityConst a_1 + killingRatio L / 48

/-- **`TLJM4b` (`kappaTwoLevelCoarse_pos_and_zero_foil`):**
    1. For `0 < a_1` and `0 ≤ β₀`, `0 < kappaTwoLevelCoarse L a_1 β₀` and
       `killingRatio L / 48 ≤ kappaTwoLevelCoarse L a_1 β₀`;
    2. Degenerate `a_1 = 0` check: `sharpNonTreeCoercivityConst 0 = 0` and
       `kappaTwoLevelCoarse L 0 β₀ = killingRatio L / 48 > 0`. -/
theorem kappaTwoLevelCoarse_pos_and_zero_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ {a_1 β₀ : ℝ}, 0 < a_1 → 0 ≤ β₀ →
      0 < kappaTwoLevelCoarse L a_1 β₀ ∧
      killingRatio L / 48 ≤ kappaTwoLevelCoarse L a_1 β₀) ∧
    (sharpNonTreeCoercivityConst 0 = 0 ∧
      ∀ β₀ : ℝ, kappaTwoLevelCoarse L 0 β₀ = killingRatio L / 48) := by
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  refine ⟨fun {a_1 β₀} ha hβ ↦ ?_, ?_⟩
  · have hc_pos : 0 < sharpNonTreeCoercivityConst a_1 :=
      lt_min (by norm_num) (div_pos ha (by norm_num))
    have hm_nn : 0 ≤ (β₀ / 32) * sharpNonTreeCoercivityConst a_1 :=
      mul_nonneg (by linarith) hc_pos.le
    unfold kappaTwoLevelCoarse
    exact ⟨by linarith, by linarith⟩
  · have hc0 : sharpNonTreeCoercivityConst 0 = 0 := by
      unfold sharpNonTreeCoercivityConst; norm_num
    refine ⟨hc0, fun β₀ ↦ ?_⟩
    unfold kappaTwoLevelCoarse
    rw [hc0, mul_zero, zero_add]

/-- Single-level soft-block + Haar-Jacobian fibre penalty on `[-r_f, r_f]^{D_f}`:
    `(β / 2) * a * ∑ ‖B_c ℓ - linStapledAvg (Z x) ℓ‖^2 - ∑ log max (2^(-m)) J(x_k)`. -/
def fibreSoftHaarPenalty
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ)
    (B_c : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  (β / 2) * a *
      (∑ ℓ : Link4D Nc, ‖B_c ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2) -
    ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
      (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))

private lemma fibreSoftHaarPenalty_continuous_tljm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Na Nb : Fin 4 → ℕ) [∀ μ, NeZero (Na μ)] [∀ μ, NeZero (Nb μ)]
    (a_p β₀ : ℝ)
    (B_p : Link4D Na → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    Continuous (fibreSoftHaarPenalty L Na Nb a_p β₀ B_p) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K_p := Fintype.card (NonTreeLink4D Na Nb)
  have hsl : ∀ k : Fin K_p,
      Continuous (fun v : Fin (K_p * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice v k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have heu : ∀ e : Link4D Nb,
      Continuous (fun v : Fin (K_p * m) → ℝ ↦ blockFibreEuclField L Na Nb v e) :=
    fun e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Na) (Nf := Nb)
    · simp only [he]; exact hsl (nonTreeIndexEquiv Na Nb ⟨e, he⟩)
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hpc : ∀ (ℓ : Link4D Na) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun v : Fin (K_p * m) → ℝ ↦
        linStapledPath (blockFibreEuclField L Na Nb v) ℓ η σ) := fun _ η σ ↦ by
    unfold linStapledPath linFwdTrans linCondStep linLongTwoStep
    have hcc : ∀ (z : Site4D Nb) (ρ : Fin 4) (b : Bool),
        Continuous (fun v : Fin (K_p * m) → ℝ ↦
          bif b then blockFibreEuclField L Na Nb v (z, ρ) else 0) := fun z ρ b ↦ by
      cases b
      · exact continuous_const
      · exact heu (z, ρ)
    exact ((((((hcc _ _ _).add (hcc _ _ _)).add (hcc _ _ _)).add (hcc _ _ _)).add
      ((heu _).add (heu _))).sub
      ((((hcc _ _ _).add (hcc _ _ _)).add (hcc _ _ _)).add (hcc _ _ _)))
  have hst : Continuous (fun v : Fin (K_p * m) → ℝ ↦
      (β₀ / 2) * a_p * ∑ ℓ : Link4D Na,
        ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb v) ℓ‖ ^ 2) := by
    refine continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦ ?_)
    have havg : Continuous (fun v : Fin (K_p * m) → ℝ ↦
        linStapledAvg (blockFibreEuclField L Na Nb v) ℓ) :=
      (continuous_const : Continuous fun _ : Fin (K_p * m) → ℝ ↦ (1 / 192 : ℝ)).smul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ hpc ℓ η σ)
    exact ((continuous_const.sub havg).norm).pow 2
  have hja : Continuous (fun v : Fin (K_p * m) → ℝ ↦
      ∑ k : Fin K_p, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
    continuous_finsetSum _ fun k _ ↦
      (continuous_const.max ((continuous_jacEucl H hCl).comp (hsl k))).log
        (fun _ ↦ (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)
          (le_max_left _ _)).ne')
  exact hst.sub hja

private lemma fibreSoftHaarPenalty_midpoint_le_tljm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Na Nb : Fin 4 → ℕ) [∀ μ, NeZero (Na μ)] [∀ μ, NeZero (Nb μ)]
    {a_p β₀ r_p r_jac : ℝ} (hr_p : 0 ≤ r_p)
    (hr_jac_le : r_jac ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hjac_conv : ∀ x y : EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L)
        (isClosed_carrierRange L))),
      ‖x‖ ≤ r_jac → ‖y‖ ≤ r_jac →
      -Real.log (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
          ((1 / 2 : ℝ) • (x + y)))) ≤
        (-Real.log (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L) x)) +
          -Real.log (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L) y))) /
            2 -
          (killingRatio L / 384) * ‖x - y‖ ^ 2)
    (hrm_jac : Real.sqrt (blockFibreLieDim L : ℝ) * r_p ≤ r_jac)
    (B_p : Link4D Na → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (u u' : Fin (blockFibreDim L Na Nb) → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (-r_p) r_p) (hu' : ∀ i, u' i ∈ Set.Icc (-r_p) r_p) :
    fibreSoftHaarPenalty L Na Nb a_p β₀ B_p (fun i ↦ (u i + u' i) / 2) ≤
      (fibreSoftHaarPenalty L Na Nb a_p β₀ B_p u +
        fibreSoftHaarPenalty L Na Nb a_p β₀ B_p u') / 2 -
      (β₀ * a_p * (∑ ℓ : Link4D Na,
          ‖linStapledAvg (blockFibreEuclField L Na Nb (fun i ↦ u i - u' i)) ℓ‖ ^ 2) +
        (killingRatio L / 48) * (∑ i : Fin (blockFibreDim L Na Nb), (u i - u' i) ^ 2)) / 8 := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K_p := Fintype.card (NonTreeLink4D Na Nb)
  set um : Fin (blockFibreDim L Na Nb) → ℝ := fun i ↦ (u i + u' i) / 2
  have hum : ∀ i, um i ∈ Set.Icc (-r_p) r_p := fun i ↦
    ⟨by dsimp [um]; linarith [(hu i).1, (hu' i).1],
     by dsimp [um]; linarith [(hu i).2, (hu' i).2]⟩
  have hsl_n : ∀ {v : Fin (blockFibreDim L Na Nb) → ℝ},
      (∀ i, v i ∈ Set.Icc (-r_p) r_p) →
      ∀ k : Fin K_p, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_p :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_p) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ j : Fin m, (coordBlockSlice v k j) ^ 2
            = ∑ j : Fin m, |coordBlockSlice v k j| ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
          _ ≤ ∑ _j : Fin m, r_p ^ 2 := Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_p ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hr_jac_10 : r_jac ≤ 1 / 10 := hr_jac_le.trans (haarChartRadius_le_tenth H hCl)
  have hsum_drop : ∀ {v : Fin (blockFibreDim L Na Nb) → ℝ},
      (∀ i, v i ∈ Set.Icc (-r_p) r_p) →
      (∑ k : Fin K_p, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) =
        ∑ k : Fin K_p, Real.log
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))) :=
    fun {v} hv ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [max_eq_right (inv_two_pow_le_haarExpJacobian (by
        rw [frobNorm_chartToLie]
        exact (hsl_n hv k).trans (hrm_jac.trans hr_jac_10)))]
  unfold fibreSoftHaarPenalty
  dsimp only
  change (β₀ / 2) * a_p * (∑ ℓ : Link4D Na,
        ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb um) ℓ‖ ^ 2) -
      (∑ k : Fin K_p, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice um k)))))) ≤
    (((β₀ / 2) * a_p * (∑ ℓ : Link4D Na,
          ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb u) ℓ‖ ^ 2) -
        (∑ k : Fin K_p, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice u k))))))) +
      ((β₀ / 2) * a_p * (∑ ℓ : Link4D Na,
          ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb u') ℓ‖ ^ 2) -
        (∑ k : Fin K_p, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice u' k)))))))) / 2 - _
  rw [hsum_drop hum, hsum_drop hu, hsum_drop hu']
  have hquad : ∀ ℓ : Link4D Na,
      ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb um) ℓ‖ ^ 2 =
        (‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb u) ℓ‖ ^ 2 +
          ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb u') ℓ‖ ^ 2) / 2 -
        (1 / 4 : ℝ) *
          ‖linStapledAvg (blockFibreEuclField L Na Nb (fun i ↦ u i - u' i)) ℓ‖ ^ 2 :=
    fun ℓ ↦ by
      set au := linStapledAvg (blockFibreEuclField L Na Nb u) ℓ
      set au' := linStapledAvg (blockFibreEuclField L Na Nb u') ℓ
      have hlin_m : linStapledAvg (blockFibreEuclField L Na Nb um) ℓ =
          (1 / 2 : ℝ) • (au + au') := by
        have he : blockFibreEuclField L Na Nb um =
            (1 / 2 : ℝ) • blockFibreEuclField L Na Nb u +
              (1 / 2 : ℝ) • blockFibreEuclField L Na Nb u' := by
          funext e
          simp only [Pi.add_apply, Pi.smul_apply]
          unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          by_cases he' : e ∉ treeLinkFinset (Nc := Na) (Nf := Nb)
          · rw [dite_eq_left he', dite_eq_left he', dite_eq_left he']
            ext j; dsimp [um, coordBlockSlice]; ring
          · rw [dite_eq_right he', dite_eq_right he', dite_eq_right he']; simp
        have hsm : ∀ (c : ℝ) (F : Link4D Nb → EuclideanSpace ℝ (Fin m)),
            linStapledAvg (c • F) ℓ = c • linStapledAvg F ℓ := fun c F ↦ by
          have hc : ∀ z ρ b, linCondStep (c • F) z ρ b = c • linCondStep F z ρ b :=
            fun z ρ b ↦ by cases b <;> simp [linCondStep]
          have hf : ∀ z η σ, linFwdTrans (c • F) z η σ = c • linFwdTrans F z η σ :=
            fun z η σ ↦ by unfold linFwdTrans; simp only [hc, smul_add]
          have hl : ∀ z μ, linLongTwoStep (c • F) z μ = c • linLongTwoStep F z μ :=
            fun z μ ↦ by unfold linLongTwoStep; dsimp; rw [smul_add]
          have hp : ∀ η σ,
              linStapledPath (c • F) ℓ η σ = c • linStapledPath F ℓ η σ :=
            fun η σ ↦ by unfold linStapledPath; rw [hf, hl, hf, smul_sub, smul_add]
          unfold linStapledAvg
          simp_rw [hp, ← Finset.smul_sum, smul_comm (1 / 192 : ℝ) c]
        rw [he, linStapledAvg_add_tljm, hsm, hsm, smul_add]
      have hlin_d : linStapledAvg (blockFibreEuclField L Na Nb (fun i ↦ u i - u' i)) ℓ =
          au - au' := by
        have he : blockFibreEuclField L Na Nb u =
            blockFibreEuclField L Na Nb (fun i ↦ u i - u' i) +
              blockFibreEuclField L Na Nb u' := by
          funext e
          simp only [Pi.add_apply]
          unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          by_cases he' : e ∉ treeLinkFinset (Nc := Na) (Nf := Nb)
          · rw [dite_eq_left he', dite_eq_left he', dite_eq_left he']
            ext j; dsimp [coordBlockSlice]; ring
          · rw [dite_eq_right he', dite_eq_right he', dite_eq_right he']; simp
        have h1 : au = linStapledAvg (blockFibreEuclField L Na Nb (fun i ↦ u i - u' i)) ℓ +
            au' := by dsimp only [au, au']; rw [he, linStapledAvg_add_tljm]
        rw [h1]; abel
      rw [hlin_m, hlin_d]
      simp only [EuclideanSpace.real_norm_sq_eq]
      have hpt_j : ∀ j : Fin m,
          ((B_p ℓ - (1 / 2 : ℝ) • (au + au')) j) ^ 2 =
            (((B_p ℓ - au) j) ^ 2 + ((B_p ℓ - au') j) ^ 2) / 2 -
              (1 / 4 : ℝ) * ((au - au') j) ^ 2 := fun j ↦ by
        change (B_p ℓ j - (1 / 2 : ℝ) * (au j + au' j)) ^ 2 =
          ((B_p ℓ j - au j) ^ 2 + (B_p ℓ j - au' j) ^ 2) / 2 -
            (1 / 4 : ℝ) * (au j - au' j) ^ 2
        ring
      simp_rw [hpt_j, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum]
  have hm_pos : 0 < m :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hjac : (∑ k : Fin K_p,
        (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice um k)))))) ≤
      ((∑ k : Fin K_p, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice u k)))))) +
        (∑ k : Fin K_p, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice u' k))))))) / 2 -
      (killingRatio L / 384) * ∑ i : Fin (K_p * m), (u i - u' i) ^ 2 := by
    have hpar := (sum_coordBlockSlice_norm_sq_tljm K_p hm_pos (fun i ↦ u i - u' i)).symm
    rw [hpar, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set uk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice u k)
    set u'k : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice u' k)
    have hum_k : WithLp.toLp 2 (coordBlockSlice um k) = (1 / 2 : ℝ) • (uk + u'k) := by
      ext j; dsimp [um, uk, u'k, coordBlockSlice]; ring
    have hsub_k : WithLp.toLp 2 (coordBlockSlice (fun i ↦ u i - u' i) k) = uk - u'k := by
      ext j; rfl
    rw [hum_k, hsub_k]
    exact hjac_conv uk u'k
      ((hsl_n hu k).trans hrm_jac) ((hsl_n hu' k).trans hrm_jac)
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hjac
  have hst_eq : (β₀ / 2) * a_p *
        (∑ ℓ : Link4D Na,
          ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb um) ℓ‖ ^ 2) =
      ((β₀ / 2) * a_p *
          (∑ ℓ : Link4D Na,
            ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb u) ℓ‖ ^ 2) +
        (β₀ / 2) * a_p *
          (∑ ℓ : Link4D Na,
            ‖B_p ℓ - linStapledAvg (blockFibreEuclField L Na Nb u') ℓ‖ ^ 2)) /
        2 -
      (β₀ * a_p *
        (∑ ℓ : Link4D Na,
          ‖linStapledAvg (blockFibreEuclField L Na Nb
            (fun i ↦ u i - u' i)) ℓ‖ ^ 2)) / 8 := by
    simp_rw [hquad, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [hst_eq]
  linarith only [hjac]

private lemma twoLevel_linear_defect_budget_tljm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a_0 a_1 β₀ r_m r_bg : ℝ}
    (ha1_pos : 0 < a_1) (ha1_max : a_1 ≤ 1 / 10 ^ 6)
    (ha1_a0 : 1000 * a_1 ≤ a_0) (_ha0_le1 : a_0 ≤ 1)
    (hβ₀ : 0 ≤ β₀) (hr_m_nn : 0 ≤ r_m) (hrbg : 0 ≤ r_bg)
    (hrm_100 : r_m ≤ 1 / 100)
    (hr_cap : r_m + r_bg ≤ sharpNonTreeCoercivityConst a_1 / (10 ^ 12 * (L.repDim : ℝ)))
    (dx dφ : Fin (blockFibreDim L Nc Nf) → ℝ)
    (dy : Fin (blockFibreDim L N0 Nc) → ℝ)
    (hE_sum : (∑ w : NonTreeLink4D Nc Nf,
        ‖(nonTreeVecToEucl L Nc Nf dφ -
          (nonTreeVecToEucl L Nc Nf dx +
            canonicalEuclLift hNf (blockFibreEuclField L N0 Nc dy))) w‖ ^ 2) ≤
      500000 * r_m ^ 2 *
        ((∑ i : Fin (blockFibreDim L Nc Nf), (dx i) ^ 2) +
          8 * (∑ j : Fin (blockFibreDim L N0 Nc), (dy j) ^ 2))) :
    let r_b := 6 * r_m
    let G_0 := 36 * β₀ * (8 * r_bg + 6 * r_b)
    min (1 / 73776 : ℝ) (a_0 / 144) * β₀ *
        (∑ P : Plaquette4D Nc, ‖linPlaqCurl (blockFibreEuclField L N0 Nc dy) P‖ ^ 2) -
      (31 / 32 : ℝ) * β₀ * sharpNonTreeCoercivityConst a_1 *
        (∑ j : Fin (blockFibreDim L N0 Nc), (dy j) ^ 2) ≤
      wilsonChartDefect L Nc Nf β₀ (2 * r_b + r_bg) dφ +
        (β₀ * a_0 * (∑ ℓ : Link4D Nc,
            ‖linStapledAvg (blockFibreEuclField L Nc Nf dx) ℓ‖ ^ 2) +
          (killingRatio L / 48) * (∑ i : Fin (blockFibreDim L Nc Nf), (dx i) ^ 2)) -
        G_0 * (320 * ((∑ i : Fin (blockFibreDim L Nc Nf), (dx i) ^ 2) +
          8 * (∑ j : Fin (blockFibreDim L N0 Nc), (dy j) ^ 2))) := by
  intro r_b G_0
  let D_f := blockFibreDim L Nc Nf
  let D_c := blockFibreDim L N0 Nc
  let d := L.repDim
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have ha0_pos : 0 < a_0 := by linarith
  have hc_a1_eq : sharpNonTreeCoercivityConst a_1 = a_1 / 64 := by
    unfold sharpNonTreeCoercivityConst; exact min_eq_right (by linarith)
  have hc_a1_pos : 0 < sharpNonTreeCoercivityConst a_1 := by rw [hc_a1_eq]; positivity
  set dX := nonTreeVecToEucl L Nc Nf dx
  set W₁ := nonTreeVecToEucl L N0 Nc dy
  set dY := blockFibreEuclField L N0 Nc dy
  set U_lin := dX + canonicalEuclLift hNf dY
  set E_φ := nonTreeVecToEucl L Nc Nf dφ - U_lin
  have hdx_sq : (∑ w : NonTreeLink4D Nc Nf, ‖dX w‖ ^ 2) = ∑ i : Fin D_f, (dx i) ^ 2 :=
    sum_nonTreeVecToEucl_norm_sq_tljm L Nc Nf dx
  have hdy_sq : (∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2) =
      ∑ j : Fin D_c, (dy j) ^ 2 :=
    sum_nonTreeVecToEucl_norm_sq_tljm L N0 Nc dy
  have hdφ_sq : (∑ k : Fin D_f, (dφ k) ^ 2) ≤
      4 * (∑ i : Fin D_f, (dx i) ^ 2) + 32 * (∑ j : Fin D_c, (dy j) ^ 2) +
        2 * (∑ w : NonTreeLink4D Nc Nf, ‖E_φ w‖ ^ 2) := by
    rw [← sum_nonTreeVecToEucl_norm_sq_tljm L Nc Nf dφ]
    have h1 : ∀ w : NonTreeLink4D Nc Nf,
        ‖nonTreeVecToEucl L Nc Nf dφ w‖ ^ 2 ≤
          4 * ‖dX w‖ ^ 2 + 4 * ‖canonicalEuclLift hNf dY w‖ ^ 2 +
            2 * ‖E_φ w‖ ^ 2 := fun w ↦ by
      have hid : nonTreeVecToEucl L Nc Nf dφ w =
          (dX w + canonicalEuclLift hNf dY w) + E_φ w := by
        simp only [E_φ, U_lin, Pi.sub_apply, Pi.add_apply]; abel
      have hn1 : ‖nonTreeVecToEucl L Nc Nf dφ w‖ ≤
          ‖dX w‖ + ‖canonicalEuclLift hNf dY w‖ + ‖E_φ w‖ := by
        rw [hid]
        linarith only [norm_add_le (dX w + canonicalEuclLift hNf dY w) (E_φ w),
          norm_add_le (dX w) (canonicalEuclLift hNf dY w)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn1 2
      nlinarith only [hsq, sq_nonneg (‖dX w‖ - ‖canonicalEuclLift hNf dY w‖),
        sq_nonneg (‖dX w‖ + ‖canonicalEuclLift hNf dY w‖ - ‖E_φ w‖)]
    refine (Finset.sum_le_sum fun w _ ↦ h1 w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlift_sq : (∑ w : NonTreeLink4D Nc Nf, ‖canonicalEuclLift hNf dY w‖ ^ 2) =
        8 * ∑ j : Fin D_c, (dy j) ^ 2 := by
      have hdY_all : (∑ ℓ : Link4D Nc, ‖dY ℓ‖ ^ 2) = ∑ j : Fin D_c, (dy j) ^ 2 := by
        dsimp only [dY]; unfold blockFibreEuclField
        rw [sum_norm_sq_extendTreeZero]; exact hdy_sq
      rw [← hdY_all,
        ← sum_crossing_links_eq_eight_mul_tljm hNf (fun ℓ ↦ ‖dY ℓ‖ ^ 2)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      unfold canonicalEuclLift; dsimp only
      cases ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2 <;> simp
    rw [hdx_sq, hlift_sq]; linarith
  have hcurl_dφ : (1 / 2 : ℝ) *
        (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero U_lin) p‖ ^ 2) -
        24 * (∑ w : NonTreeLink4D Nc Nf, ‖E_φ w‖ ^ 2) ≤
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl (blockFibreEuclField L Nc Nf dφ) p‖ ^ 2 := by
    have hp : ∀ p : Plaquette4D Nf,
        (1 / 2 : ℝ) * ‖linPlaqCurl (extendTreeZero U_lin) p‖ ^ 2 -
            ‖linPlaqCurl (extendTreeZero E_φ) p‖ ^ 2 ≤
          ‖linPlaqCurl (blockFibreEuclField L Nc Nf dφ) p‖ ^ 2 := fun p ↦ by
      have hid : linPlaqCurl (extendTreeZero U_lin) p =
          linPlaqCurl (blockFibreEuclField L Nc Nf dφ) p -
            linPlaqCurl (extendTreeZero E_φ) p := by
        have he : ∀ e : Link4D Nf, extendTreeZero U_lin e =
            blockFibreEuclField L Nc Nf dφ e - extendTreeZero E_φ e := fun e ↦ by
          unfold blockFibreEuclField extendTreeZero
          by_cases he' : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · rw [dite_eq_left he', dite_eq_left he', dite_eq_left he']
            simp only [E_φ, Pi.sub_apply]; abel
          · simp [he']
        unfold linPlaqCurl; dsimp only; rw [he, he, he, he]; abel
      have hn : ‖linPlaqCurl (extendTreeZero U_lin) p‖ ≤
          ‖linPlaqCurl (blockFibreEuclField L Nc Nf dφ) p‖ +
            ‖linPlaqCurl (extendTreeZero E_φ) p‖ := by
        rw [hid]; exact norm_sub_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith only [hsq, sq_nonneg (‖linPlaqCurl (blockFibreEuclField L Nc Nf dφ) p‖ -
        ‖linPlaqCurl (extendTreeZero E_φ) p‖)]
    have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hp p
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    have h24 := plaqCurl_sum_sq_le_24 (extendTreeZero E_φ)
    rw [sum_norm_sq_extendTreeZero] at h24
    linarith only [hs, h24]
  obtain ⟨hcurl_Y, hX_rel, -⟩ := twoLevel_linear_plaq_stapled_coercive hNc hNf dX W₁
  have hdY_eq : extendTreeZero W₁ = dY := rfl
  have hdX_eq : extendTreeZero dX = blockFibreEuclField L Nc Nf dx := rfl
  rw [hdY_eq, hdX_eq] at hcurl_Y hX_rel
  rw [hdx_sq, hdy_sq] at hX_rel
  set S_P0_lin := ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero U_lin) p‖ ^ 2
  set S_W0_dx := ∑ ℓ : Link4D Nc, ‖linStapledAvg (blockFibreEuclField L Nc Nf dx) ℓ‖ ^ 2
  have hS_P0_nn : 0 ≤ S_P0_lin := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_W0_nn : 0 ≤ S_W0_dx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set ρ_s : ℝ := r_m + r_bg
  have hρ_nn : 0 ≤ ρ_s := add_nonneg hr_m_nn hrbg
  have hρ_le : ρ_s ≤ sharpNonTreeCoercivityConst a_1 / (10 ^ 12 * (d : ℝ)) := hr_cap
  have h2rb_bg : 2 * r_b + r_bg ≤ 12 * ρ_s := by dsimp [r_b, ρ_s]; linarith only [hr_m_nn, hrbg]
  have h8bg_6rb : 8 * r_bg + 6 * r_b ≤ 36 * ρ_s := by
    dsimp [r_b, ρ_s]; linarith only [hr_m_nn, hrbg]
  have hrm_sq : r_m ^ 2 ≤ (1 / 100 : ℝ) * ρ_s := by
    have hrm_ρ : r_m ≤ ρ_s := le_add_of_nonneg_right hrbg
    nlinarith only [hr_m_nn, hrm_100, hrm_ρ]
  have hgain_Y : min (1 / 73776 : ℝ) (a_0 / 144) * β₀ *
        (∑ P : Plaquette4D Nc, ‖linPlaqCurl dY P‖ ^ 2) ≤
      (1 / 4 : ℝ) * β₀ * S_P0_lin + (1 / 2 : ℝ) * β₀ * a_0 * S_W0_dx := by
    set γ := min (1 / 73776 : ℝ) (a_0 / 144)
    have hγ_nn : 0 ≤ γ := le_min (by norm_num) (by positivity)
    have hγ1 : 18444 * γ ≤ 1 / 4 := by
      have h := min_le_left (1 / 73776 : ℝ) (a_0 / 144); dsimp [γ]; linarith only [h]
    have hγ2 : 72 * γ ≤ a_0 / 2 := by
      have h := min_le_right (1 / 73776 : ℝ) (a_0 / 144); dsimp [γ]; linarith only [h]
    have hm1 := mul_le_mul_of_nonneg_left hcurl_Y (mul_nonneg hγ_nn hβ₀)
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ1 hβ₀) hS_P0_nn
    have hm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ2 hβ₀) hS_W0_nn
    linarith only [hm1, hm2, hm3]
  have hdx_nn : 0 ≤ ∑ i : Fin D_f, (dx i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdy_nn : 0 ≤ ∑ j : Fin D_c, (dy j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set Q_xy : ℝ := (∑ i : Fin D_f, (dx i) ^ 2) + 8 * (∑ j : Fin D_c, (dy j) ^ 2)
  have hQ_nn : 0 ≤ Q_xy := by dsimp [Q_xy]; positivity
  have hE_ρ : (∑ w : NonTreeLink4D Nc Nf, ‖E_φ w‖ ^ 2) ≤ 5000 * ρ_s * Q_xy :=
    hE_sum.trans (by
      have hm := mul_le_mul_of_nonneg_right hrm_sq hQ_nn
      linarith only [hm])
  have hE_le_Q : (∑ w : NonTreeLink4D Nc Nf, ‖E_φ w‖ ^ 2) ≤ Q_xy := by
    have hρ_small : 5000 * ρ_s ≤ 1 := by
      have h1 : sharpNonTreeCoercivityConst a_1 / (10 ^ 12 * (d : ℝ)) ≤ 1 / 10 ^ 12 := by
        rw [hc_a1_eq]
        have hden : (0 : ℝ) < 10 ^ 12 * (d : ℝ) := by positivity
        rw [div_le_iff₀ hden]; nlinarith only [ha1_max, hd_ge2]
      linarith only [hρ_le, h1]
    exact hE_ρ.trans (mul_le_of_le_one_left hQ_nn hρ_small)
  have hdφ_le_6Q : (∑ k : Fin D_f, (dφ k) ^ 2) ≤ 6 * Q_xy := by
    dsimp [Q_xy] at hdφ_sq hE_le_Q ⊢; linarith only [hdφ_sq, hE_le_Q]
  unfold wilsonChartDefect
  have hprod_nn : 0 ≤ β₀ * ρ_s * Q_xy := mul_nonneg (mul_nonneg hβ₀ hρ_nn) hQ_nn
  have herr_tot :
      144000 * (d : ℝ) * β₀ * (2 * r_b + r_bg) * (∑ k : Fin D_f, (dφ k) ^ 2) +
        24 * β₀ * (∑ w : NonTreeLink4D Nc Nf, ‖E_φ w‖ ^ 2) +
        G_0 * (320 * Q_xy) ≤
      12000000 * (d : ℝ) * β₀ * ρ_s * Q_xy := by
    have t1 : 144000 * (d : ℝ) * β₀ * (2 * r_b + r_bg) * (∑ k : Fin D_f, (dφ k) ^ 2) ≤
        10368000 * (d : ℝ) * β₀ * ρ_s * Q_xy := by
      have p1 : (2 * r_b + r_bg) * (∑ k : Fin D_f, (dφ k) ^ 2) ≤ 72 * ρ_s * Q_xy := by
        have u1 := mul_le_mul h2rb_bg hdφ_le_6Q (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)
        linarith only [u1]
      have u2 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 144000 * (d : ℝ) * β₀)
      linarith only [u2]
    have t2 : 24 * β₀ * (∑ w : NonTreeLink4D Nc Nf, ‖E_φ w‖ ^ 2) ≤
        120000 * (d : ℝ) * β₀ * ρ_s * Q_xy := by
      have u1 := mul_le_mul_of_nonneg_left hE_ρ (by positivity : 0 ≤ 24 * β₀)
      have u2 : 120000 * β₀ * ρ_s * Q_xy ≤ 120000 * (d : ℝ) * β₀ * ρ_s * Q_xy := by
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hd_ge2] : (1 : ℝ) ≤ (d : ℝ))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 120000) hprod_nn)
        linarith only [hm]
      linarith only [u1, u2]
    have t3 : G_0 * (320 * Q_xy) ≤ 500000 * (d : ℝ) * β₀ * ρ_s * Q_xy := by
      dsimp only [G_0]
      have u1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h8bg_6rb (by positivity : 0 ≤ 36 * β₀))
        (by positivity : 0 ≤ 320 * Q_xy)
      have u2 : 414720 * β₀ * ρ_s * Q_xy ≤ 500000 * (d : ℝ) * β₀ * ρ_s * Q_xy := by
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hd_ge2] : (1 : ℝ) ≤ (d : ℝ))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 500000) hprod_nn)
        linarith only [hm, hprod_nn]
      linarith only [u1, u2]
    have hd_prod_nn : 0 ≤ (d : ℝ) * β₀ * ρ_s * Q_xy :=
      mul_nonneg (mul_nonneg (mul_nonneg hd_pos.le hβ₀) hρ_nn) hQ_nn
    linarith only [t1, t2, t3, hd_prod_nn]
  have h12M_ρ : 12000000 * (d : ℝ) * ρ_s ≤
      (12 / 10 ^ 6 : ℝ) * sharpNonTreeCoercivityConst a_1 := by
    have hm := mul_le_mul_of_nonneg_left hρ_le (by positivity : 0 ≤ 12000000 * (d : ℝ))
    have hsimpl : 12000000 * (d : ℝ) *
        (sharpNonTreeCoercivityConst a_1 / (10 ^ 12 * (d : ℝ))) =
        (12 / 10 ^ 6 : ℝ) * sharpNonTreeCoercivityConst a_1 := by
      field_simp [hd_pos.ne']; ring
    rwa [hsimpl] at hm
  have herr_abs : 12000000 * (d : ℝ) * β₀ * ρ_s * Q_xy ≤
      (1 / 4 : ℝ) * β₀ * S_P0_lin + (1 / 2 : ℝ) * β₀ * a_0 * S_W0_dx +
        (31 / 32 : ℝ) * β₀ * sharpNonTreeCoercivityConst a_1 *
          (∑ j : Fin D_c, (dy j) ^ 2) := by
    have hu1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h12M_ρ hβ₀) hQ_nn
    set c1 := sharpNonTreeCoercivityConst a_1
    have hc1_le_a0 : c1 ≤ a_0 / 64000 := by rw [hc_a1_eq]; linarith only [ha1_a0]
    have hc1_le_1 : c1 ≤ 1 / (64 * 10 ^ 6) := by rw [hc_a1_eq]; linarith only [ha1_max]
    have hQ_rel : Q_xy ≤ 728 * S_P0_lin + 256 * S_W0_dx +
        280 * (∑ j : Fin D_c, (dy j) ^ 2) := by
      dsimp only [Q_xy, U_lin, S_P0_lin, S_W0_dx] at hX_rel ⊢
      linarith only [hX_rel]
    have hu2 := mul_le_mul_of_nonneg_left hQ_rel
      (by positivity : 0 ≤ (12 / 10 ^ 6 : ℝ) * c1 * β₀)
    have k1 : (12 / 10 ^ 6 : ℝ) * c1 * 728 ≤ 1 / 4 := by linarith only [hc1_le_1]
    have k2 : (12 / 10 ^ 6 : ℝ) * c1 * 256 ≤ (1 / 2 : ℝ) * a_0 := by
      linarith only [hc1_le_a0, ha0_pos]
    have k3 : (12 / 10 ^ 6 : ℝ) * 280 ≤ (31 / 32 : ℝ) := by norm_num
    have m1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 hβ₀) hS_P0_nn
    have m2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 hβ₀) hS_W0_nn
    have m3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k3 hc_a1_pos.le) hβ₀) hdy_nn
    linarith only [hu1, hu2, m1, m2, m3]
  have hcurl_β := mul_le_mul_of_nonneg_left hcurl_dφ hβ₀
  have hk_nn : 0 ≤ (killingRatio L / 48) * (∑ i : Fin D_f, (dx i) ^ 2) :=
    mul_nonneg (div_nonneg (killingRatio_pos L).le (by norm_num)) hdx_nn
  dsimp only [dY, S_P0_lin, S_W0_dx, Q_xy] at hgain_Y herr_tot herr_abs hcurl_β ⊢
  linarith only [hgain_Y, herr_tot, herr_abs, hcurl_β, hk_nn]

/-- **`TLJM4c` (`twoLevelSoftBlockLadder_midpointCoercive_and_marginal_mgf` — First-Level
    `T_0 ⟹ T_1` Ladder Step & Coarse Sub-Gaussian MGF):**
    For every compact connected simple Lie group `(G, L)`, there exists `0 < r_0 ≤ 1 / 100`
    (`r_0 < frobLogRadius H hCl`) such that across every two-level doubled 4D torus tower
    `N0 ← Nc ← Nf` (`Nc = 2 * N0`, `Nf = 2 * Nc`), for every hierarchical sharpness pair
    `0 < a_1 ≤ 1 / 10 ^ 6` with `1000 * a_1 ≤ a_0 ≤ 1`, `0 ≤ β₀`, every level-1 unitary
    background `V_bg_1` with `frobNorm ((V_bg_1 ℓ).1.1 - 1) ≤ 2 * r_bg`, and every box pair
    `0 < r_f`, `0 < r_c` satisfying the small-field cap:
    1. **Inductive step `T_0 ⟹ T_1` via Root 851's `LSMC3`**: integrating out level-0 coordinates
       `x ∈ [-r_f, r_f]^{D_f}` maps `MidpointCoercive` of `wilsonChartNegAction` (`T_0`) to
       `MidpointCoercive` of the level-1 effective potential `Ψ_1(y)` in the self-similar norm
       `linkL1EuclNorm L N0 Nc` with coarse curl defect
       `min (1 / 73776) (a_0 / 144) * β₀ * ∑ ‖linPlaqCurl dy P‖^2 - E_1 * ‖dy‖^2` and
       force
       `24 * G_0`;
    2. **Coarse Schur strong convexity & sub-Gaussian MGF**: adding level-1's soft-block + Haar
       penalty `fibreSoftHaarPenalty L N0 Nc a_1 β₀ B_2` gives
       `(kappaTwoLevelCoarse L a_1 β₀)` strong midpoint convexity on `[-r_c, r_c]^{D_c}`
       and MGF `≤ Real.exp (L_lip ^ 2 * t ^ 2 / kappaTwoLevelCoarse L a_1 β₀)` for all
       `L_lip`-Lipschitz
       coarse observable. -/
theorem twoLevelSoftBlockLadder_midpointCoercive_and_marginal_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < frobLogRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
        [∀ μ, NeZero (Nf μ)]
        (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a_0 a_1 β₀ r_f r_c r_bg : ℝ}
        (V_bg_1 : Link4D Nc → carrierRange L)
        (B_2 : Link4D N0 → EuclideanSpace ℝ (Fin (blockFibreLieDim L))),
        0 < a_1 → a_1 ≤ 1 / 10 ^ 6 → 1000 * a_1 ≤ a_0 → a_0 ≤ 1 →
        0 ≤ β₀ → 0 < r_f → 0 < r_c → 0 ≤ r_bg →
        Real.sqrt (blockFibreLieDim L : ℝ) * (r_f + r_c) ≤ r_0 →
        (∀ ℓ : Link4D Nc, frobNorm ((V_bg_1 ℓ).1.1 - 1) ≤ 2 * r_bg) →
        Real.sqrt (blockFibreLieDim L : ℝ) * (r_f + r_c) + r_bg ≤
          sharpNonTreeCoercivityConst a_1 / (10 ^ 12 * (L.repDim : ℝ)) →
        let D_f := blockFibreDim L Nc Nf
        let D_c := blockFibreDim L N0 Nc
        let V_bg_0 := canonicalCoarseGroupBg L hNf V_bg_1
        let φ := twoLevelCanonicalChartMap L hNc hNf
        let Ψ_0 := wilsonChartNegAction L Nc Nf β₀ V_bg_0
        let P_0 := fibreSoftHaarPenalty L Nc Nf a_0 β₀ 0
        let P_1 := fibreSoftHaarPenalty L N0 Nc a_1 β₀ B_2
        let Ψ_1 := boxMarginalNegLog D_f (-r_f) r_f (fun x y ↦ Ψ_0 (φ x y) + P_0 x)
        let r_b := 6 * Real.sqrt (blockFibreLieDim L : ℝ) * (r_f + r_c)
        let G_0 := 36 * β₀ * (8 * r_bg + 6 * r_b)
        let qΨ_1 : (Fin D_c → ℝ) → ℝ := fun dy ↦
          min (1 / 73776 : ℝ) (a_0 / 144) * β₀ *
              (∑ P : Plaquette4D Nc, ‖linPlaqCurl (blockFibreEuclField L N0 Nc dy) P‖ ^ 2) -
            (31 / 32 : ℝ) * β₀ * sharpNonTreeCoercivityConst a_1 *
              (∑ j : Fin D_c, (dy j) ^ 2)
        MidpointCoercive Ψ_1 {y : Fin D_c → ℝ | ∀ j, y j ∈ Set.Icc (-r_c) r_c}
          qΨ_1 (24 * G_0) (linkL1EuclNorm L N0 Nc) ∧
        (∀ y y' : Fin D_c → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_c) r_c) → (∀ j, y' j ∈ Set.Icc (-r_c) r_c) →
          (Ψ_1 (fun j ↦ (y j + y' j) / 2) + P_1 (fun j ↦ (y j + y' j) / 2)) ≤
            ((Ψ_1 y + P_1 y) + (Ψ_1 y' + P_1 y')) / 2 -
              (kappaTwoLevelCoarse L a_1 β₀ / 8) * ∑ j : Fin D_c, (y j - y' j) ^ 2) ∧
        (Continuous Ψ_1 →
          ∀ {f : (Fin D_c → ℝ) → ℝ} {L_lip : ℝ},
            0 ≤ L_lip → Continuous f →
            (∀ y y' : Fin D_c → ℝ,
              (∀ j, y j ∈ Set.Icc (-r_c) r_c) → (∀ j, y' j ∈ Set.Icc (-r_c) r_c) →
              |f y - f y'| ≤ L_lip * Real.sqrt (∑ j : Fin D_c, (y j - y' j) ^ 2)) →
            ∀ t : ℝ,
              boxProbExpect D_c (-r_c) r_c (fun y ↦ Ψ_1 y + P_1 y)
                  (fun y ↦ Real.exp (t * (f y -
                    boxProbExpect D_c (-r_c) r_c (fun y ↦ Ψ_1 y + P_1 y) f))) ≤
                Real.exp (L_lip ^ 2 * t ^ 2 / kappaTwoLevelCoarse L a_1 β₀)) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let d := L.repDim
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ := negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min (min (r_jac / 2) (frobLogRadius H hCl / 12)) (1 / 100)
  have hr_0_pos : 0 < r_0 :=
    lt_min (lt_min (half_pos hr_jac_pos) (div_pos (frobLogRadius_pos H hCl) (by norm_num)))
      (by norm_num)
  have hr_0_frob : r_0 < frobLogRadius H hCl :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
      (div_lt_self (frobLogRadius_pos H hCl) (by norm_num))
  have hr_0_100 : r_0 ≤ 1 / 100 := min_le_right _ _
  refine ⟨r_0, hr_0_pos, hr_0_frob, hr_0_100, ?_⟩
  intro N0 Nc Nf _ _ _ hNc hNf a_0 a_1 β₀ r_f r_c r_bg V_bg_1 B_2
    ha1_pos ha1_max ha1_a0 ha0_le1 hβ₀ hrf_pos hrc_pos hrbg hrm_le hV_bg_1 hr_cap
    D_f D_c V_bg_0 φ Ψ_0 P_0 P_1 Ψ_1 r_b G_0 qΨ_1
  set r_m := Real.sqrt (m : ℝ) * (r_f + r_c)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
  have ha0_pos : 0 < a_0 := by linarith
  have hc_a1_eq : sharpNonTreeCoercivityConst a_1 = a_1 / 64 := by
    unfold sharpNonTreeCoercivityConst
    exact min_eq_right (by linarith)
  have hc_a1_pos : 0 < sharpNonTreeCoercivityConst a_1 := by rw [hc_a1_eq]; positivity
  have hr_m_nn : 0 ≤ r_m := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hr_b_nn : 0 ≤ r_b := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (by linarith)
  have h6rm_frob : 6 * r_m < frobLogRadius H hCl := by
    have hle12 : r_0 ≤ frobLogRadius H hCl / 12 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hfp := frobLogRadius_pos H hCl
    linarith
  have hr20 : 2 * r_b + r_bg ≤ 1 / 20 := by
    have hcap_tiny : sharpNonTreeCoercivityConst a_1 / (10 ^ 12 * (d : ℝ)) ≤ 1 / 1000 := by
      rw [hc_a1_eq]
      have hden : (0 : ℝ) < 10 ^ 12 * (d : ℝ) := by positivity
      rw [div_le_iff₀ hden]
      nlinarith
    have h1 : r_m + r_bg ≤ 1 / 1000 := hr_cap.trans hcap_tiny
    have hrb_eq : r_b = 6 * r_m := by dsimp [r_b, r_m]; ring
    rw [hrb_eq]
    linarith
  have hV_bg_0 : ∀ e : Link4D Nf, frobNorm ((V_bg_0 e).1.1 - 1) ≤ 2 * r_bg := fun e ↦ by
    let q := (blockSiteEquiv hNf).symm e.1
    have he1 : e = (blockSite4D (Nf := Nf) q.1 q.2, e.2) :=
      Prod.ext ((blockSiteEquiv hNf).apply_symm_apply e.1).symm rfl
    rw [he1]
    dsimp only [V_bg_0]
    rw [canonicalCoarseGroupBg_blockSite4D L hNf V_bg_1 q.1 q.2 e.2]
    cases q.2 e.2
    · dsimp only [Bool.cond_false]
      change frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ _
      rw [sub_self, frobNorm_zero]; positivity
    · dsimp only [Bool.cond_true]; exact hV_bg_1 (q.1, e.2)
  have hT0 := wilsonChartNegAction_midpointCoercive L (Nc := Nc) (Nf := Nf)
    hβ₀ hr_b_nn hrbg hr20 V_bg_0 hV_bg_0
  -- Box-to-link-ball embeddings:
  have hbox_f_ball : ∀ x : Fin D_f → ℝ, (∀ i, x i ∈ Set.Icc (-r_f) r_f) →
      x ∈ linkEuclBallSet L Nc Nf r_m := fun x hx w ↦ by
    have hsq : ‖nonTreeVecToEucl L Nc Nf x w‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_f) ^ 2 := by
      unfold nonTreeVecToEucl
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      calc ∑ i : Fin m, (coordBlockSlice x (nonTreeIndexEquiv Nc Nf w) i) ^ 2
          = ∑ i : Fin m, |coordBlockSlice x (nonTreeIndexEquiv Nc Nf w) i| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ _i : Fin m, r_f ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx _)) 2
        _ = (m : ℝ) * r_f ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hle := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hadd : Real.sqrt (m : ℝ) * r_f ≤ r_m :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    exact hle.trans hadd
  have hbox_c_ball : ∀ y : Fin D_c → ℝ, (∀ j, y j ∈ Set.Icc (-r_c) r_c) →
      y ∈ linkEuclBallSet L N0 Nc r_m := fun y hy w₁ ↦ by
    have hsq : ‖nonTreeVecToEucl L N0 Nc y w₁‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_c) ^ 2 := by
      unfold nonTreeVecToEucl
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      calc ∑ i : Fin m, (coordBlockSlice y (nonTreeIndexEquiv N0 Nc w₁) i) ^ 2
          = ∑ i : Fin m, |coordBlockSlice y (nonTreeIndexEquiv N0 Nc w₁) i| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ _i : Fin m, r_c ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hy _)) 2
        _ = (m : ℝ) * r_c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hle := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hadd : Real.sqrt (m : ℝ) * r_c ≤ r_m :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    exact hle.trans hadd
  -- Clamp `ℝ^{D_f}` to `[-r_f, r_f]^{D_f}` so the integrand is continuous on all `ℝ^{D_f}`:
  set clampF : (Fin D_f → ℝ) → (Fin D_f → ℝ) :=
    fun x i ↦ max (-r_f) (min r_f (x i))
  have hclamp_cont : Continuous clampF :=
    continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i))
  have hclamp_id : ∀ x : Fin D_f → ℝ, (∀ i, x i ∈ Set.Icc (-r_f) r_f) → clampF x = x :=
    fun x hx ↦ funext fun i ↦ by
      dsimp only [clampF]
      rw [min_eq_right (hx i).2, max_eq_right (hx i).1]
  have hclamp_in : ∀ x : Fin D_f → ℝ, ∀ i, clampF x i ∈ Set.Icc (-r_f) r_f :=
    fun x i ↦ by
    dsimp only [clampF]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hrm_f_jac : Real.sqrt (m : ℝ) * r_f ≤ r_jac := by
    have h1 : Real.sqrt (m : ℝ) * r_f ≤ r_m :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have h2 : r_0 ≤ r_jac / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hrm_c_jac : Real.sqrt (m : ℝ) * r_c ≤ r_jac := by
    have h1 : Real.sqrt (m : ℝ) * r_c ≤ r_m :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have h2 : r_0 ≤ r_jac / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  -- Continuity of `x ↦ Ψ_0 (φ (clampF x) y) + P_0 x` on `ℝ^{D_f}` for `y ∈ S_c`:
  set S_c : Set (Fin D_c → ℝ) := {y : Fin D_c → ℝ | ∀ j, y j ∈ Set.Icc (-r_c) r_c}
  have hslice_cont : ∀ y ∈ S_c,
      Continuous (fun x : Fin D_f → ℝ ↦ Ψ_0 (φ (clampF x) y) + P_0 x) :=
    fun y hy ↦ by
      have hgrp_eq : ∀ x : Fin D_f → ℝ,
          blockFibreGroupField L Nc Nf V_bg_0 (φ (clampF x) y) =
            fun e ↦ canonicalCoarseGroupBg L hNf (blockFibreGroupField L N0 Nc V_bg_1 y) e *
              expEucl H hCl (blockFibreEuclField L Nc Nf (clampF x) e) := fun x ↦ by
        funext e
        exact (twoLevelCanonicalChartMap_groupField_eq L hNc hNf V_bg_1 hr_m_nn hr_m_nn
          (by linarith) (hbox_f_ball _ (hclamp_in x)) (hbox_c_ball y hy)).2 e
      have hΨ_eq : (fun x : Fin D_f → ℝ ↦ Ψ_0 (φ (clampF x) y) + P_0 x) =
          fun x ↦ wilsonChartNegAction L Nc Nf β₀
            (canonicalCoarseGroupBg L hNf (blockFibreGroupField L N0 Nc V_bg_1 y))
            (clampF x) + P_0 x := by
        funext x; dsimp only [Ψ_0]; unfold wilsonChartNegAction
        rw [hgrp_eq x]; rfl
      rw [hΨ_eq]
      have hgrp_c : Continuous (blockFibreGroupField L Nc Nf
          (canonicalCoarseGroupBg L hNf (blockFibreGroupField L N0 Nc V_bg_1 y))) := by
        refine continuous_pi fun e ↦ ?_
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp_rw [dite_eq_left he]
          have hsl : Continuous (fun v : Fin D_f → ℝ ↦
              WithLp.toLp 2 (coordBlockSlice v (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))) :=
            (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)
          exact continuous_const.mul ((continuous_expEucl H hCl).comp hsl)
        · simp_rw [dite_eq_right he]; exact continuous_const
      have hw_c : Continuous (wilsonChartNegAction L Nc Nf β₀
          (canonicalCoarseGroupBg L hNf (blockFibreGroupField L N0 Nc V_bg_1 y))) := by
        unfold wilsonChartNegAction wilsonAction4D
        exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
          (continuous_matrixPlaq L).comp
            ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))).neg
      have h1 := hw_c.comp hclamp_cont
      exact h1.add (fibreSoftHaarPenalty_continuous_tljm L Nc Nf a_0 β₀ 0)
  have hbox_congr : ∀ {f g : (Fin D_f → ℝ) → ℝ},
      (∀ x : Fin D_f → ℝ, (∀ i, x i ∈ Set.Icc (-r_f) r_f) → f x = g x) →
      boxIterIntegral D_f (-r_f) r_f f = boxIterIntegral D_f (-r_f) r_f g := by
    intro f g hfg
    have hrec : ∀ (n : ℕ) (f₁ g₁ : (Fin n → ℝ) → ℝ),
        (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (-r_f) r_f) → f₁ x = g₁ x) →
        boxIterIntegral n (-r_f) r_f f₁ = boxIterIntegral n (-r_f) r_f g₁ := by
      intro n
      induction n with
      | zero => intro f₁ g₁ h; exact h Fin.elim0 fun i ↦ Fin.elim0 i
      | succ k ih =>
          intro f₁ g₁ h
          dsimp only [boxIterIntegral]
          refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
          rw [Set.uIcc_of_le (by linarith : -r_f ≤ r_f)] at hx₀
          exact ih _ _ fun xs hxs ↦ h (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i)
    exact hrec D_f f g hfg
  have hΨ1_eq_clamp : ∀ y : Fin D_c → ℝ,
      Ψ_1 y = boxMarginalNegLog D_f (-r_f) r_f
        (fun x y' ↦ Ψ_0 (φ (clampF x) y') + P_0 x) y := fun y ↦ by
    dsimp only [Ψ_1]
    unfold boxMarginalNegLog
    have hint : boxIterIntegral D_f (-r_f) r_f (fun x ↦ Real.exp (-(Ψ_0 (φ x y) + P_0 x))) =
        boxIterIntegral D_f (-r_f) r_f (fun x ↦ Real.exp (-(Ψ_0 (φ (clampF x) y) + P_0 x))) :=
      hbox_congr fun x hx ↦ by rw [hclamp_id x hx]
    rw [hint]
  have hlt_f : -r_f < r_f := by linarith
  have hlt_c : -r_c < r_c := by linarith
  have hrb_eq_6rm : r_b = 6 * r_m := by dsimp [r_b, r_m]; ring
  have hcoer_pt : ∀ (x x' : Fin D_f → ℝ),
      (∀ i, x i ∈ Set.Icc (-r_f) r_f) → (∀ i, x' i ∈ Set.Icc (-r_f) r_f) →
      ∀ y ∈ S_c, ∀ y' ∈ S_c,
        qΨ_1 (fun j ↦ y j - y' j) ≤
          wilsonChartDefect L Nc Nf β₀ (2 * r_b + r_bg) (fun k ↦ φ x y k - φ x' y' k) +
            (β₀ * a_0 * (∑ ℓ : Link4D Nc,
                ‖linStapledAvg (blockFibreEuclField L Nc Nf (fun i ↦ x i - x' i)) ℓ‖ ^ 2) +
              (killingRatio L / 48) * (∑ i : Fin D_f, (x i - x' i) ^ 2)) -
            G_0 * (320 * ((∑ i : Fin D_f, (x i - x' i) ^ 2) +
              8 * (∑ j : Fin D_c, (y j - y' j) ^ 2))) := by
    intro x x' hx hx' y hy y' hy'
    let dx : Fin D_f → ℝ := fun i ↦ x i - x' i
    let dy : Fin D_c → ℝ := fun j ↦ y j - y' j
    let dφ : Fin D_f → ℝ := fun k ↦ φ x y k - φ x' y' k
    let dX := nonTreeVecToEucl L Nc Nf dx
    let dY := blockFibreEuclField L N0 Nc dy
    have hE_pt : ∀ w : NonTreeLink4D Nc Nf,
        ‖(nonTreeVecToEucl L Nc Nf dφ - (dX + canonicalEuclLift hNf dY)) w‖ ^ 2 ≤
          500000 * r_m ^ 2 * ‖dX w‖ ^ 2 +
            (let p := (blockSiteEquiv hNf).symm w.1.1
             bif p.2 w.1.2 then 500000 * r_m ^ 2 * ‖dY (p.1, w.1.2)‖ ^ 2 else 0) := fun w ↦ by
      have hE_eq : (nonTreeVecToEucl L Nc Nf dφ - (dX + canonicalEuclLift hNf dY)) w =
          (nonTreeVecToEucl L Nc Nf (φ x y) w -
            nonTreeVecToEucl L Nc Nf (φ x' y') w) -
            (dX w + canonicalEuclLift hNf dY w) := by ext j; rfl
      rw [hE_eq]
      dsimp only [φ]
      unfold twoLevelCanonicalChartMap canonicalEuclLift
      rw [nonTreeVecToEucl_euclToNonTreeVec, nonTreeVecToEucl_euclToNonTreeVec]
      dsimp only
      let p := (blockSiteEquiv hNf).symm w.1.1
      have hdX_w : nonTreeVecToEucl L Nc Nf x w - nonTreeVecToEucl L Nc Nf x' w = dX w := by
        ext j; rfl
      cases hp : p.2 w.1.2
      · dsimp only [Bool.cond_false]
        rw [add_zero, hdX_w, sub_self, norm_zero, zero_pow (by decide), add_zero]
        positivity
      · dsimp only [Bool.cond_true]
        have hY_b : ∀ {v : Fin D_c → ℝ}, v ∈ linkEuclBallSet L N0 Nc r_m →
            ‖blockFibreEuclField L N0 Nc v (p.1, w.1.2)‖ ≤ r_m := fun {v} hv ↦ by
          unfold blockFibreEuclField extendTreeZero
          by_cases hℓ : (p.1, w.1.2) ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
          · rw [dite_eq_left hℓ]; exact hv ⟨(p.1, w.1.2), hℓ⟩
          · rw [dite_eq_right hℓ, norm_zero]; exact hr_m_nn
        have hdY_ℓ : blockFibreEuclField L N0 Nc y (p.1, w.1.2) -
            blockFibreEuclField L N0 Nc y' (p.1, w.1.2) = dY (p.1, w.1.2) := by
          dsimp only [dY]; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          by_cases hℓ : (p.1, w.1.2) ∉ treeLinkFinset (Nc := N0) (Nf := Nc)
          · rw [dite_eq_left hℓ, dite_eq_left hℓ, dite_eq_left hℓ]; ext j; rfl
          · simp [hℓ]
        have hlin := (bchLogVec_midpoint_and_diff_le H hCl hr_m_nn h6rm_frob
          (hbox_f_ball x hx w) (hbox_f_ball x' hx' w)
          (hY_b (hbox_c_ball y hy)) (hY_b (hbox_c_ball y' hy'))).2
        rw [hdX_w, hdY_ℓ] at hlin
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
        nlinarith [sq_nonneg (r_m * (‖dX w‖ - ‖dY (p.1, w.1.2)‖))]
    have hE_sum : (∑ w : NonTreeLink4D Nc Nf,
          ‖(nonTreeVecToEucl L Nc Nf dφ - (dX + canonicalEuclLift hNf dY)) w‖ ^ 2) ≤
        500000 * r_m ^ 2 * ((∑ i : Fin D_f, (dx i) ^ 2) +
          8 * (∑ j : Fin D_c, (dy j) ^ 2)) := by
      refine (Finset.sum_le_sum fun w _ ↦ hE_pt w).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_nonTreeVecToEucl_norm_sq_tljm L Nc Nf dx,
        sum_crossing_links_eq_eight_mul_tljm hNf (fun ℓ ↦ 500000 * r_m ^ 2 * ‖dY ℓ‖ ^ 2),
        ← Finset.mul_sum]
      have hdY_all : (∑ ℓ : Link4D Nc, ‖dY ℓ‖ ^ 2) = ∑ j : Fin D_c, (dy j) ^ 2 := by
        dsimp only [dY]; unfold blockFibreEuclField
        rw [sum_norm_sq_extendTreeZero]
        exact sum_nonTreeVecToEucl_norm_sq_tljm L N0 Nc dy
      rw [hdY_all]; linarith
    have hbud := twoLevel_linear_defect_budget_tljm L hNc hNf ha1_pos ha1_max ha1_a0 ha0_le1
      hβ₀ hr_m_nn hrbg (hrm_le.trans hr_0_100) hr_cap dx dφ dy hE_sum
    dsimp only [qΨ_1, G_0]
    rw [hrb_eq_6rm]
    exact hbud
  -- Conclude `MidpointCoercive` of `Ψ_1` on `S_c` directly from `SMSC2` & `LSMC2`:
  have hMC_Ψ1 : MidpointCoercive Ψ_1 S_c qΨ_1 (24 * G_0) (linkL1EuclNorm L N0 Nc) := by
    refine ⟨fun y hy y' hy' hym ↦ ?_, fun y hy y' hy' ↦ ?_⟩
    · rw [hΨ1_eq_clamp (fun j ↦ (y j + y' j) / 2), hΨ1_eq_clamp y, hΨ1_eq_clamp y']
      have h := boxMarginalNegLog_midpoint_le hlt_f D_f
        (Φ := fun x y' ↦ Ψ_0 (φ (clampF x) y') + P_0 x)
        (hslice_cont y hy) (hslice_cont y' hy') (hslice_cont _ hym)
        (qΨ_1 (fun j ↦ y j - y' j) / 8) (fun x x' hx hx' ↦ by
          have hxm : ∀ i, (x i + x' i) / 2 ∈ Set.Icc (-r_f) r_f := fun i ↦
            ⟨by linarith [(hx i).1, (hx' i).1], by linarith [(hx i).2, (hx' i).2]⟩
          rw [hclamp_id _ hxm, hclamp_id x hx, hclamp_id x' hx']
          have hφ_xy : φ x y ∈ linkEuclBallSet L Nc Nf r_b := by
            have hb := (twoLevelCanonicalChartMap_groupField_eq L hNc hNf V_bg_1
              hr_m_nn hr_m_nn (by linarith) (hbox_f_ball x hx) (hbox_c_ball y hy)).1
            intro w; dsimp [r_b, r_m] at hb ⊢; linarith [hb w]
          have hφ_x'y' : φ x' y' ∈ linkEuclBallSet L Nc Nf r_b := by
            have hb := (twoLevelCanonicalChartMap_groupField_eq L hNc hNf V_bg_1
              hr_m_nn hr_m_nn (by linarith) (hbox_f_ball x' hx') (hbox_c_ball y' hy')).1
            intro w; dsimp [r_b, r_m] at hb ⊢; linarith [hb w]
          have hφ_m : φ (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ∈
              linkEuclBallSet L Nc Nf r_b := by
            have hb := (twoLevelCanonicalChartMap_groupField_eq L hNc hNf V_bg_1
              hr_m_nn hr_m_nn (by linarith) (hbox_f_ball _ hxm) (hbox_c_ball _ hym)).1
            intro w; dsimp [r_b, r_m] at hb ⊢; linarith [hb w]
          have hφ_avg : (fun k ↦ (φ x y k + φ x' y' k) / 2) ∈
              linkEuclBallSet L Nc Nf r_b := fun w ↦ by
            have hvec : nonTreeVecToEucl L Nc Nf (fun k ↦ (φ x y k + φ x' y' k) / 2) w =
                (1 / 2 : ℝ) • (nonTreeVecToEucl L Nc Nf (φ x y) w +
                  nonTreeVecToEucl L Nc Nf (φ x' y') w) := by
              ext j; dsimp [nonTreeVecToEucl, coordBlockSlice]; ring
            rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [norm_add_le (nonTreeVecToEucl L Nc Nf (φ x y) w)
              (nonTreeVecToEucl L Nc Nf (φ x' y') w), hφ_xy w, hφ_x'y' w]
          have h1 := hT0.mid (φ x y) hφ_xy (φ x' y') hφ_x'y' hφ_avg
          have h2 := (abs_le.mp (hT0.lip _ hφ_m _ hφ_avg)).2
          have hN := (twoLevelCanonicalChartMap_midpoint_and_y_diff_l1_le L hNc hNf
            hr_m_nn h6rm_frob (hbox_f_ball x hx) (hbox_f_ball x' hx')
            (hbox_c_ball y hy) (hbox_c_ball y' hy')).1
          have h3 := fibreSoftHaarPenalty_midpoint_le_tljm L Nc Nf (a_p := a_0) (β₀ := β₀)
            hrf_pos.le hr_jac_le hjac_conv hrm_f_jac 0 x x' hx hx'
          have h4 := hcoer_pt x x' hx hx' y hy y' hy'
          have hG0_nn : 0 ≤ G_0 := by dsimp [G_0]; positivity
          have h5 := mul_le_mul_of_nonneg_left hN hG0_nn
          linarith)
      linarith
    · rw [hΨ1_eq_clamp y, hΨ1_eq_clamp y']
      set L_bd : ℝ := 24 * G_0 * linkL1EuclNorm L N0 Nc (fun j ↦ y j - y' j)
      have hlip_pt : ∀ x : Fin D_f → ℝ, (∀ i, x i ∈ Set.Icc (-r_f) r_f) →
          |Ψ_0 (φ x y) - Ψ_0 (φ x y')| ≤ L_bd := fun x hx ↦ by
        have hφ_xy : φ x y ∈ linkEuclBallSet L Nc Nf r_b := by
          have hb := (twoLevelCanonicalChartMap_groupField_eq L hNc hNf V_bg_1
            hr_m_nn hr_m_nn (by linarith) (hbox_f_ball x hx) (hbox_c_ball y hy)).1
          intro w; dsimp [r_b, r_m] at hb ⊢; linarith [hb w]
        have hφ_xy' : φ x y' ∈ linkEuclBallSet L Nc Nf r_b := by
          have hb := (twoLevelCanonicalChartMap_groupField_eq L hNc hNf V_bg_1
            hr_m_nn hr_m_nn (by linarith) (hbox_f_ball x hx) (hbox_c_ball y' hy')).1
          intro w; dsimp [r_b, r_m] at hb ⊢; linarith [hb w]
        have h1 := hT0.lip (φ x y) hφ_xy (φ x y') hφ_xy'
        have h2 := (twoLevelCanonicalChartMap_midpoint_and_y_diff_l1_le L hNc hNf
          hr_m_nn h6rm_frob (hbox_f_ball x hx) (hbox_f_ball x hx)
          (hbox_c_ball y hy) (hbox_c_ball y' hy')).2
        have hG0_nn : 0 ≤ G_0 := by dsimp [G_0]; positivity
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hG0_nn).trans_eq (by dsimp [L_bd]; ring))
      have hA := boxMarginalNegLog_sub_le hlt_f D_f
        (Φ := fun x y_p ↦ Ψ_0 (φ (clampF x) y_p) + P_0 x)
        (hslice_cont y hy) (hslice_cont y' hy') (L := L_bd) (fun x hx ↦ by
          rw [hclamp_id x hx]
          have h := (abs_le.mp (hlip_pt x hx)).1
          linarith)
      have hB := boxMarginalNegLog_sub_le hlt_f D_f
        (Φ := fun x y_p ↦ Ψ_0 (φ (clampF x) y_p) + P_0 x)
        (hslice_cont y' hy') (hslice_cont y hy) (L := L_bd) (fun x hx ↦ by
          rw [hclamp_id x hx]
          have h := (abs_le.mp (hlip_pt x hx)).2
          linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Level-1 Schur strong convexity of `Ψ_1 + P_1` on `[-r_c, r_c]^{D_c}`:
  have hsc_tot : ∀ y y' : Fin D_c → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_c) r_c) → (∀ j, y' j ∈ Set.Icc (-r_c) r_c) →
      (Ψ_1 (fun j ↦ (y j + y' j) / 2) + P_1 (fun j ↦ (y j + y' j) / 2)) ≤
        ((Ψ_1 y + P_1 y) + (Ψ_1 y' + P_1 y')) / 2 -
          (kappaTwoLevelCoarse L a_1 β₀ / 8) * ∑ j : Fin D_c, (y j - y' j) ^ 2 := by
    intro y y' hy hy'
    have hym : ∀ j, (y j + y' j) / 2 ∈ Set.Icc (-r_c) r_c := fun j ↦
      ⟨by linarith [(hy j).1, (hy' j).1], by linarith [(hy j).2, (hy' j).2]⟩
    have hm1 := hMC_Ψ1.mid y hy y' hy' hym
    have hm2 := fibreSoftHaarPenalty_midpoint_le_tljm L N0 Nc (a_p := a_1) (β₀ := β₀)
      hrc_pos.le hr_jac_le hjac_conv hrm_c_jac B_2 y y' hy hy'
    set dy : Fin D_c → ℝ := fun j ↦ y j - y' j
    have hco1 := sharpNonTree_plaq_stapled_sum_le hNc (nonTreeVecToEucl L N0 Nc dy)
    rw [sum_nonTreeVecToEucl_norm_sq_tljm L N0 Nc dy] at hco1
    have hdy_fld : extendTreeZero (nonTreeVecToEucl L N0 Nc dy) =
        blockFibreEuclField L N0 Nc dy := rfl
    rw [hdy_fld] at hco1
    have hc1_364 : 364 * sharpNonTreeCoercivityConst a_1 ≤ min (1 / 73776 : ℝ) (a_0 / 144) := by
      rw [hc_a1_eq]
      refine le_min (by linarith) (by linarith)
    have hc1_64 : 64 * sharpNonTreeCoercivityConst a_1 ≤ a_1 := by
      rw [hc_a1_eq]; linarith
    have hsum_curl_nn : 0 ≤
        ∑ P : Plaquette4D Nc, ‖linPlaqCurl (blockFibreEuclField L N0 Nc dy) P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_stap_nn : 0 ≤
        ∑ ℓ₀ : Link4D N0, ‖linStapledAvg (blockFibreEuclField L N0 Nc dy) ℓ₀‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hd1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc1_364 hβ₀) hsum_curl_nn
    have hd2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc1_64 hβ₀) hsum_stap_nn
    have hd3 := mul_le_mul_of_nonneg_left hco1 (mul_nonneg hβ₀ hc_a1_pos.le)
    dsimp only [P_1, qΨ_1, dy] at hm1 hm2 hd1 hd2 hd3 hco1 ⊢
    unfold kappaTwoLevelCoarse
    linarith only [hm1, hm2, hd1, hd2, hd3]
  refine ⟨hMC_Ψ1, hsc_tot, fun hΨ1_cont {f L_lip} hL hf hf_lip t ↦ ?_⟩
  have hκ_pos := (kappaTwoLevelCoarse_pos_and_zero_foil L).1 ha1_pos hβ₀ |>.1
  exact (maurey_box_strong_midpoint_convex_subgaussian_mgf D_c hlt_c hκ_pos hL
    (hΨ1_cont.add (fibreSoftHaarPenalty_continuous_tljm L N0 Nc a_1 β₀ B_2)) hf hsc_tot
    hf_lip t).2

end

end Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D
