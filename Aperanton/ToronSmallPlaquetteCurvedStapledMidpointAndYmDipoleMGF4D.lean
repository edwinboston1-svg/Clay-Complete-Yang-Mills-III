/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
import Aperanton.SharpNonTreeCombesThomas4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Curved `stapledChartNegLogDensity` Midpoint Strong Convexity and Conditional `condFluctExpect`
  Plaquette-Dipole MGF Around Non-Flat Toron / Small-Plaquette Backgrounds
  (`Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D`, `TSCM1`–`TSCM3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §24
(`2026-12-07 04:27 EST`, empirically pre-checked in `micro/poc19.out`, `POC19_RC=0`), answering
Section 14 (lines 335–337, sub-step `(ii)`) of
`STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md`.

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
`W = 0`: unitary prefix-conjugation midpoint expansion, non-abelian `2 × 1` surface-lasso
telescoping of `stapledLinkNorm` under corner-wire `probHaar H` left-translation, `UVD5a`
non-abelian intra-block tree-plaquette confinement, cellwise `SNTCT3` covariant shared-rung
cancellation, `SBCL2b` exact conditional chart factorization, and `PLHJ2` Maurey concentration.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, and zero direct
`Mathlib.*` imports.

## What this file proves

1. **`TSCM1` (`orientedPlaqHol4D`, `lasso_two_step_wire_ratio_eq`,
   `log_stapledLinkNorm_midpoint_diff_le`):**
   - Proves the exact non-abelian `2 × 1` surface-lasso group identity expressing the ratio
     `W_B(U)⁻¹ * W_A(U)` of two adjacent 2-step block wires in any compact group as the product
     of two conjugated oriented plaquette holonomies
     `(U(y + e_μ, μ)⁻¹ * P_2 * U(y + e_μ, μ)) *
       ((U(y, μ) * U(y + e_μ, μ))⁻¹ * P_1 * ...)`, and
     telescopes `stapledPathHolonomy U (x, μ) η σ⁻¹ * longTwoStep U (dblSite4D x) μ` into `4`
     conjugated lasso steps supported purely on `blockPlaqFinset hNf x`;
   - Translates `probHaar H` in `stapledLinkNorm H (matrixPlaq L) α U_x ℓ` by the corner wire
     `longTwoStep U_x (dblSite4D ℓ.1) ℓ.2 ∈ H`, proving via elementary `L²` AM-GM
     Cauchy–Schwarz that for all `α ≥ 0` and any non-tree background `W_bg` with small fine
     plaquettes `r_plaq` (and **zero** small-link assumption on `W_bg`!), the midpoint excess of
     `∑_ℓ log (stapledLinkNorm ...)` is bounded by `O(α √d)` times covariant plaquette curls
     plus `O(α √d · δ⁻¹)` on curls and `O(α √d · δ)` on `∑ ‖H_e‖²`.
2. **`TSCM2` (`kappaStapledChart`, `stapledChartNegLogDensity_toron_midpoint_strong_convex`):**
   - Proves across every compact connected simple Lie group `(G, L)` (`H = carrierRange L`,
     `m = blockFibreLieDim L`, `d = L.repDim`), every doubled 4D torus `Nf = 2 * Nc`, **every**
     non-tree background `W_bg : NonTreeLink4D Nc Nf → G` (`V_bg = nonTreeBgToGroupField L W_bg`,
     equal to `1` on `treeLinkFinset` and **unrestricted** on the `32 |Nc|` cell-crossing links!),
     and **every** coarse configuration `V : Link4D Nc → G`:
     whenever fine plaquette holonomies satisfy
     `‖plaquetteHolonomy4D V_bg p - 1‖_F ≤ 2 * r_plaq` and coarse wires align within
     `‖(stapledPathHolonomy V_bg ℓ η σ)⁻¹ * V_H ℓ - 1‖_F ≤ 2 * r_align`,
     there exist explicit positive thresholds `a_ker_max = 1 / (10 ^ 17 * d ^ 2)`
     and `r_cap` such that for every `0 < a_ker ≤ a_ker_max` and every `0 ≤ β`, Module 20's
     **exact** curved `stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V` (no quadratic
     proxy!) is `(kappaStapledChart L a_ker β)`-strongly midpoint-convex on `[-r_sf, r_sf]^D` with
     `kappaStapledChart L a_ker β = (β / 8) * sharpNonTreeCoercivityConst a_ker +
       killingRatio L / 48 > 0`.
3. **`TSCM3` (`condFluctExpect_toron_chartEvent_plaqDipole_subgaussian_mgf`,
   `condFluctExpect_toron_chartEvent_tent_allRadius_mgf`,
   `su2AntipodalToronBg`, `su2AntipodalToronCoarse`,
   `su2_antipodal_toron_flat_aligned_and_large_link`):**
   - Combines `TSCM2` + Module 20 `SBCL2b` + `PLHJ2` + Root 841 `SBFM2a`/`SBFM3` to prove
     **unconditionally** (zero Herbst, log-Sobolev, or moment premise!) across all `0 < β`, all
     `0 < a_ker ≤ a_ker_max`, and all `(r_plaq, r_align)`-aligned `(W_bg, V)`:
     - Exact conditional sub-Gaussian plaquette-dipole MGF bound under
       `condFluctExpect G L.carrier.wilsonPlaq (a_ker * β) β` on
       `nonTreeChartEvent4D L hNf W_bg r_sf` with variance proxy
       `6144 * (∑_p (W_p p)²) / (β * sharpNonTreeCoercivityConst a_ker)`;
     - All-radius (`1 ≤ R`) `torusRmsTentPlaqProfile` `O(R⁻⁴ / β)` sub-Gaussian MGF and
       `≤ 2` quadratic Hubbard–Stratonovich MGF bound under `condFluctExpect`;
     - Explicit **antipodal `SU(2)` center-toron witness** (`su2NegOne` on axis-`0` exit and coarse
       links): proves `r_plaq = 0` and `r_align = 0` identically while
       `2 < ‖(V_bg e_exit) - 1‖_F` (`= 2√2`), strictly separating `TSCM2`–`TSCM3` from
       Root 841's near-identity link regime.

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- **Exact background hypotheses, statements on `condFluctExpect`, and box size in numbers
  for `SU(2)` (`HANDOFF` §15 grading lines 400–402):**
  - *Norm, links, and constants:* `V_bg = nonTreeBgToGroupField L W_bg` equals `1` on the
    `15 |Nc|` intra-block tree links `treeLinkFinset`, has **zero** linkwise distance
    restriction on the `49 |Nc|` non-tree links (including the `32 |Nc|` cell-crossing
    links, where `su2AntipodalToronBg` has `frobNorm (V_bg e - 1) = 2√2`), and assumes in
    Frobenius norm `frobNorm` on `carrierRange L` only
    `frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq` on all fine plaquettes
    `p` and
    `frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1) - 1)
    ≤ 2 * r_align` across all `192` block wires of each coarse link `ℓ`, under
    `0 < a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)` and
    `2 * √m * r_sf + r_plaq + r_align ≤
    sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * L.repDim)`.
  - *Measure bound:* `TSCM3a` and `TSCM3b` are proved directly on
    `condFluctExpect G L.carrier.wilsonPlaq (a_ker * β) β` (not merely `boxProbExpect`),
    and lift to `ymExpect4D` on `nonTreeChartEvent4D` via `SBCL1a`.
  - *Box size in numbers for `SU(2)`:* with `d = 2`, `m = 3`, and
    `a_ker = 1 / (4 * 10 ^ 17)`, `sharpNonTreeCoercivityConst a_ker = a_ker / 56 ≈
    4.46 * 10 ^ (-20)`, so the analytical chart half-side cap is
    `r_sf ≤ c_a / (4 * √3 * 10 ^ 12) ≈ 6.44 * 10 ^ (-33)` (holding typical fluctuations
    only at `β` of order `10 ^ 64` and more).
- This module proves sub-step `(ii)` of `HANDOFF_TO_f0b73852.md` §14 (lines 335-337) for ONE
  block step: removing Root 841's quadratic kernel proxy and near-identity link hypothesis
  `‖V_bg e - 1‖_F ≤ 2 * r_bg` on the torus in favor of gauge-invariant small plaquettes
  `r_plaq` and coarse-wire alignment `r_align` directly on Module 20's
  `stapledChartNegLogDensity` and `condFluctExpect`.
- Sub-steps `(iii)` and `(iv)` of `HANDOFF_TO_f0b73852.md` §14 remain open:
  - `(iii)` composing the single-step conditional chart concentration across `K` dyadic RG scales;
  - `(iv)` controlling the complementary large-field / misaligned-wire event
    `(nonTreeChartEvent4D ...)ᶜ` (and enlarging the analytical triangle-inequality box threshold
    toward the empirical `r_sf ~ 0.35` convex radius observed on `SU(2)` in `PoC-19`).
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section and ONE OPTION LINE WITH ITS COMMENT before the main
theorem (`set_option maxHeartbeats 800000 in`): under the library's module name Lake's build of the
unchanged text ended in a heartbeat timeout at `whnf` in that theorem, where the scratch
compile did not (record `unify/agy/land/land10.try1.out`). GRADE: UNCONDITIONAL, on
`condFluctExpect` (the
lattice's conditional law of one block step). No moment, Herbst or log-Sobolev premise. WHAT
IT IS: for ONE block step with the kernel's sharpness tied to the coupling (`a = a_ker * β`),
around a non-tree background whose fine plaquettes are within `2 * r_plaq` of the identity
and a coarse field within `2 * r_align` of every stapled path of the background, the exact
density of root 842 is midpoint strongly convex on the chart box with the modulus
`(β / 8) * c_a + killingRatio / 48`; hence, on the chart event, the conditional moment bound
of a plaquette dipole with the square norm of the weights. No link of the background is asked
to be near the identity. THE SIZE, READ AT THE HYPOTHESES: `a_ker ≤ 1 / (10 ^ 17 * d ^ 2)` and
`2 * √m * r_sf + r_plaq + r_align ≤ c_a / (10 ^ 12 * d)` with `c_a = a_ker / 64`. For SU(2)
that is a half side of the box, a plaquette deviation and a misalignment of at most about
`5.6e-33` (the header's `a_ker / 56` and `6.44e-33` are off by the factor 64/56), and the
constant `6144 / (β * c_a)` of the variance proxy is about `1.6e23 / β`. So the theorem speaks
of a coarse field flat to that accuracy, and its box holds typical fluctuations only at
couplings of the order `1e64` and more. WHAT IT IS NOT: a bound of the probability of the
chart event or of the aligned coarse fields; a statement at the intermediate scales, where
the density is the effective weight's and not this one; the composition over the scales. The
first forged control of this module failed on a limit of the elaborator (the recursion depth)
and had not tested its claim; the control of record fails on its claim (`-1 • 1 = 1`), and
`unify/agy/ready.sh` now refuses a control whose record fails on such a limit.
-/

set_option autoImplicit false

namespace Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D

noncomputable section

/-!
## Section 1 (`TSCM1`): Inductive Unitary Prefix-Conjugation Midpoint Algebra, Non-Abelian `2 × 1`
   Surface-Lasso Telescoping, and `stapledLinkNorm` Midpoint Bound
-/

/-- Single-block-step curved stapled chart midpoint strong-convexity modulus
    `(β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48`. -/
def kappaStapledChart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a_ker β : ℝ) : ℝ :=
  (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48

/-- Oriented `1 × 1` plaquette holonomy
    `U(y, μ) * U(y + e_μ, ν) * U(y + e_ν, μ)⁻¹ * U(y, ν)⁻¹`
    for any distinct axes `μ ≠ ν` (equals `plaquetteHolonomy4D U (y, (μ, ν))`
    when `μ < ν`, and `(plaquetteHolonomy4D U (y, (ν, μ)))⁻¹` when `ν < μ`). -/
def orientedPlaqHol4D {H_grp : Type*} [Group H_grp] {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → H_grp) (y : Site4D Nf) (μ ν : Fin 4) : H_grp :=
  U (y, μ) * U (shiftSite4D y μ, ν) * (U (shiftSite4D y ν, μ))⁻¹ * (U (y, ν))⁻¹

private lemma ite_true_tscm {α : Type*} (P : Prop) [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_false_tscm {α : Type*} (P : Prop) [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

/-- **`TSCM1a` (`lasso_two_step_wire_ratio_eq`):**
    Exact non-abelian `2 × 1` surface-lasso group identity: in **every** group `H_grp` and on
    **every** 4D lattice `Nf`, for any site `y : Site4D Nf`, axes `μ ≠ ν`, and step `b : Bool`,
    let `W_A := longTwoStep U y μ` and
    `W_B := condStepHol U y ν b * longTwoStep U (condStepSite y ν b) μ *
      (condStepHol U (shiftSite4D (shiftSite4D y μ) μ) ν b)⁻¹`.
    When `b = false`, `W_B⁻¹ * W_A = 1`; when `b = true`,
    `W_B⁻¹ * W_A =
      (U(y + e_μ, μ)⁻¹ * orientedPlaqHol4D U (y + e_μ) μ ν * U(y + e_μ, μ)) *
      (W_A⁻¹ * orientedPlaqHol4D U y μ ν * W_A)`. -/
theorem lasso_two_step_wire_ratio_eq {H_grp : Type*} [Group H_grp] {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → H_grp) (y : Site4D Nf) {μ ν : Fin 4} (b : Bool)
    (hb_ne : b = true → ν ≠ μ) :
    let y' := condStepSite y ν b
    let z := shiftSite4D (shiftSite4D y μ) μ
    let W_A := longTwoStep U y μ
    let W_B := condStepHol U y ν b * longTwoStep U y' μ * (condStepHol U z ν b)⁻¹
    W_B⁻¹ * W_A =
      if b = true then
        ((U (shiftSite4D y μ, μ))⁻¹ * orientedPlaqHol4D U (shiftSite4D y μ) μ ν *
            U (shiftSite4D y μ, μ)) *
          (W_A⁻¹ * orientedPlaqHol4D U y μ ν * W_A)
      else 1 := by
  intro y' z W_A W_B
  cases b
  · simp [y', z, W_A, W_B, condStepSite, condStepHol]
  · simp only [↓reduceIte]
    have hne : μ ≠ ν := (hb_ne rfl).symm
    have hc1 : shiftSite4D (shiftSite4D y μ) ν = shiftSite4D (shiftSite4D y ν) μ :=
      shiftSite4D_comm y hne
    dsimp only [y', z, W_A, W_B, condStepSite, condStepHol, Bool.cond_true]
    unfold longTwoStep orientedPlaqHol4D
    rw [hc1]
    group

section MatrixMidpointHelpers

private lemma frobNorm_smul_real_tscm {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hsq : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_smul_left, frobInner_smul_right,
      frobInner_self_eq_frobNorm_sq, mul_pow, sq_abs]; ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (abs_nonneg _) (frobNorm_nonneg _))).mp hsq

private lemma abs_frobInner_le_mul_tscm {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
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
      linarith only [hmul, hdiv]
    nlinarith only [hsq, abs_nonneg (frobInner A B),
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

private lemma abs_re_trace_mul_unitary_le_tscm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (u : unitaryGroup (Fin d) ℂ) :
    |(Matrix.trace (A * u.1)).re| ≤ Real.sqrt (d : ℝ) * frobNorm A := by
  have hfrob : (Matrix.trace (A * u.1)).re =
      frobInner (1 : Matrix (Fin d) (Fin d) ℂ) (A * u.1) := by
    unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hfrob]
  have hcs := abs_frobInner_le_mul_tscm (1 : Matrix (Fin d) (Fin d) ℂ) (A * u.1)
  have h1 : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt (d : ℝ) := by
    have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
      rw [← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
      exact Complex.natCast_re d
    rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
  rw [h1, frobNorm_unitary_mul_right A u] at hcs
  exact hcs

private lemma frobNorm_exp_mul_le_two_tscm {d : ℕ}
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

private lemma adIntegral_neg_right_tscm {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (-Y) = -adIntegral X Y := by
  unfold adIntegral adKer
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-X)) * (-Y) * NormedSpace.exp (s • X)) =
      fun s ↦ -(NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X)) := by
    funext s; rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [heq, intervalIntegral.integral_neg]

private lemma frobNorm_adIntegral_sub_self_le_tscm {d : ℕ}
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
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hsX : frobNorm (s • X) ≤ frobNorm X := by
      rw [frobNorm_smul_real_tscm]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have hsnX : frobNorm (s • (-X)) ≤ frobNorm X := by
      rw [frobNorm_smul_real_tscm, frobNorm_neg]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have he1 := (frobNorm_exp_sub_one_le (hsnX.trans (by linarith only [hX]))).trans
      (mul_le_mul_of_nonneg_left hsnX zero_le_two)
    have he2 := (frobNorm_exp_sub_one_le (hsX.trans (by linarith only [hX]))).trans
      (mul_le_mul_of_nonneg_left hsX zero_le_two)
    have hm1 : frobNorm (((NormedSpace.exp (s • (-X)) - 1) * Y) *
          NormedSpace.exp (s • X)) ≤ 4 * frobNorm X * frobNorm Y := by
      have hr := (frobNorm_exp_mul_le_two_tscm (hsX.trans (by linarith only [hX]))
        ((NormedSpace.exp (s • (-X)) - 1) * Y)).2
      have hl := (frobNorm_mul_le _ Y).trans
        (mul_le_mul_of_nonneg_right he1 (frobNorm_nonneg Y))
      linarith only [hr, hl]
    have hm2 : frobNorm (Y * (NormedSpace.exp (s • X) - 1)) ≤
        2 * frobNorm X * frobNorm Y := by
      have h := (frobNorm_mul_le Y _).trans
        (mul_le_mul_of_nonneg_left he2 (frobNorm_nonneg Y))
      linarith only [h]
    linarith only [hm1, hm2, frobNorm_add_le
      (((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X))
      (Y * (NormedSpace.exp (s • X) - 1))]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [sub_zero, abs_one, mul_one] at hn

private lemma exp_midpoint_first_and_second_diff_le_tscm {d : ℕ}
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hMH : frobNorm M + frobNorm H ≤ r) :
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) ≤
      22 * r * frobNorm H ∧
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) ≤
      94 * r * frobNorm H ^ 2 := by
  have hM_nn := frobNorm_nonneg M
  have hH_nn := frobNorm_nonneg H
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith only [hr_le, hMH, hH_nn]
  have hexpM_sub1 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith only [hM4])).trans
      (by linarith only [hMH, hH_nn])
  have hodd_bound : ∀ {A B : Matrix (Fin d) (Fin d) ℂ},
      frobNorm A + frobNorm B ≤ r →
      frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B) ≤
        22 * r * frobNorm B := by
    intro A B hAB
    have hA_nn := frobNorm_nonneg A
    have hB_nn := frobNorm_nonneg B
    have hA10 : frobNorm A ≤ 1 / 10 := by linarith only [hr_le, hAB, hB_nn]
    have hB10 : frobNorm B ≤ 1 / 10 := by linarith only [hr_le, hAB, hA_nn]
    have hA4 : frobNorm A ≤ 1 / 4 := by linarith only [hA10]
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
          rw [adIntegral_neg_right_tscm, ← sub_eq_add_neg A B]; abel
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
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [hd_pos, hd_neg, frobNorm_sub_le R_p R_m]
    have t1 : frobNorm (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m))) ≤
        8 * r * frobNorm B := by
      have hm := (frobNorm_exp_mul_le_two_tscm hA4 _).1.trans
        (mul_le_mul_of_nonneg_left hR_le zero_le_two)
      have hBr : frobNorm B ≤ r := by linarith only [hAB, hA_nn]
      nlinarith only [hm, hBr, hB_nn]
    have t2 : frobNorm (NormedSpace.exp A * (adIntegral A B - B)) ≤
        12 * r * frobNorm B := by
      have hadB := frobNorm_adIntegral_sub_self_le_tscm (Y := B) hA10
      have hm := (frobNorm_exp_mul_le_two_tscm hA4 (adIntegral A B - B)).1.trans
        (mul_le_mul_of_nonneg_left hadB zero_le_two)
      have hAr : frobNorm A ≤ r := by linarith only [hAB, hB_nn]
      nlinarith only [hm, hAr, hB_nn]
    have t3 : frobNorm ((NormedSpace.exp A - 1) * B) ≤ 2 * r * frobNorm B := by
      have heA : frobNorm (NormedSpace.exp A - 1) ≤ 2 * r :=
        (frobNorm_exp_sub_one_le (by linarith only [hA4])).trans
          (by linarith only [hAB, hB_nn])
      exact (frobNorm_mul_le _ B).trans (mul_le_mul_of_nonneg_right heA hB_nn)
    have htri1 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
        NormedSpace.exp A * (adIntegral A B - B))
      ((NormedSpace.exp A - 1) * B)
    have htri2 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)))
      (NormedSpace.exp A * (adIntegral A B - B))
    linarith only [t1, t2, t3, htri1, htri2]
  refine ⟨hodd_bound hMH, ?_⟩
  have hid_duhamel : NormedSpace.exp (-M) *
        ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
          NormedSpace.exp M) =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-M)) * H *
        ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H)))) := by
    have hp := exp_add_sub_first_order_eq M H
    have hm := exp_add_sub_first_order_eq M (-H)
    rw [adIntegral_neg_right_tscm, sub_neg_eq_add, ← sub_eq_add_neg M H] at hm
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
        rw [frobNorm_smul_real_tscm, frobNorm_smul_real_tscm]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have hWs_sub : frobNorm (W_s - s • H) ≤ 22 * r * frobNorm H := by
        have hb := hodd_bound hsMH
        have hsH : frobNorm (s • H) ≤ frobNorm H := by
          rw [frobNorm_smul_real_tscm]
          exact mul_le_of_le_one_left hH_nn hs_abs
        have hr_nn : 0 ≤ 22 * r := by linarith only [hMH, hM_nn, hH_nn]
        exact hb.trans (mul_le_mul_of_nonneg_left hsH hr_nn)
      have hid_s : NormedSpace.exp (s • (-M)) * H * W_s - s • (H ^ 2) =
          NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)) +
            (NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)) := by
        have hH_s : H * (s • H) = s • (H ^ 2) := by rw [Matrix.mul_smul, sq]
        rw [Matrix.mul_sub, hH_s, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]; abel
      rw [hid_s]
      have hsnM4 : frobNorm (s • (-M)) ≤ 1 / 4 := by
        rw [frobNorm_smul_real_tscm, frobNorm_neg]
        nlinarith only [hs_abs, hM4, hM_nn]
      have hsnM_sub1 : frobNorm (NormedSpace.exp (s • (-M)) - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith only [hsnM4])).trans ?_
        rw [frobNorm_smul_real_tscm, frobNorm_neg]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have q1 : frobNorm (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H))) ≤
          44 * r * frobNorm H ^ 2 := by
        have hm := (frobNorm_exp_mul_le_two_tscm hsnM4 _).1.trans
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le H _).trans
            (mul_le_mul_of_nonneg_left hWs_sub hH_nn)) zero_le_two)
        exact hm.trans_eq (by ring)
      have q2 : frobNorm ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2))) ≤
          2 * r * frobNorm H ^ 2 := by
        have hsH2 : frobNorm (s • (H ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real_tscm, sq, sq]
          exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs_abs).trans
            (frobNorm_mul_le H H)
        have h2r_nn : 0 ≤ 2 * r := by linarith only [hMH, hM_nn, hH_nn]
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hsnM_sub1 hsH2 (frobNorm_nonneg _) h2r_nn).trans_eq (by ring))
      linarith only [q1, q2, frobNorm_add_le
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
  have m1 : frobNorm (NormedSpace.exp M * Δ₂) ≤ 92 * r * frobNorm H ^ 2 :=
    ((frobNorm_exp_mul_le_two_tscm hM4 Δ₂).1.trans
      (mul_le_mul_of_nonneg_left hΔ₂_le zero_le_two)).trans_eq (by ring)
  have m2 : frobNorm ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2))) ≤
      2 * r * frobNorm H ^ 2 := by
    have hH2 : frobNorm ((1 / 2 : ℝ) • (H ^ 2)) ≤ frobNorm H ^ 2 := by
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := frobNorm_mul_le H H
      have hnn := frobNorm_nonneg (H * H)
      have heq : frobNorm H * frobNorm H = frobNorm H ^ 2 := (sq _).symm
      linarith only [hm, hnn, heq]
    have h2r_nn : 0 ≤ 2 * r := by linarith only [hMH, hM_nn, hH_nn]
    exact (frobNorm_mul_le _ _).trans
      ((mul_le_mul hexpM_sub1 hH2 (frobNorm_nonneg _) h2r_nn).trans_eq (by ring))
  linarith only [m1, m2, frobNorm_add_le (NormedSpace.exp M * Δ₂)
    ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)))]

private lemma prod_pair_midpoint_and_odd_diff_tscm {d : ℕ}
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
  refine ⟨?_, ?_⟩ <;>
  · conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring

end MatrixMidpointHelpers

section PrefixConjAndLassoBounds

private lemma frobNorm_conjTranspose_tscm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (Aᴴ) = frobNorm A := by
  have hsq : frobNorm (Aᴴ) ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

private lemma unitary_inv_val_eq_star {d : ℕ} (u : unitaryGroup (Fin d) ℂ) :
    ((u⁻¹ : unitaryGroup (Fin d) ℂ).1 : Matrix (Fin d) (Fin d) ℂ) = (u.1)ᴴ := rfl

private lemma frobNorm_unitary_conj_tscm {d : ℕ}
    (u : unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (u.1 * A * ((u⁻¹ : unitaryGroup (Fin d) ℂ).1)) = frobNorm A := by
  rw [frobNorm_unitary_mul_right (u.1 * A) u⁻¹, frobNorm_unitary_mul_left u A]

private lemma frobNorm_unitary_inv_sub_one_tscm {d : ℕ} (u : unitaryGroup (Fin d) ℂ) :
    frobNorm (((u⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1) = frobNorm (u.1 - 1) := by
  have h : ((u⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1 = (u.1 - 1)ᴴ := by
    rw [unitary_inv_val_eq_star, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [h, frobNorm_conjTranspose_tscm]

/-- Inductive normalized midpoint tuple tracking `(Ep, Em, E0, K)` around `1` together with a
    traceless commutator accumulator `Z` (`trace Z = 0`, `‖Z‖_F ≤ cz * B²`). -/
private def NormMidTuple {d : ℕ} (r c0 c1 c2 cz B : ℝ)
    (Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Kᴴ = -K ∧
  frobNorm K ≤ B ∧
  frobNorm (E0 - 1) ≤ c0 * r ∧
  frobNorm ((1 / 2 : ℝ) • (Ep - Em) - K) ≤ c1 * r * B ∧
  ∃ Z : Matrix (Fin d) (Fin d) ℂ,
    Matrix.trace Z = 0 ∧
    frobNorm Z ≤ cz * B ^ 2 ∧
    frobNorm ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (K ^ 2) + Z)) ≤
      c2 * r * B ^ 2

private lemma normMidTuple_one {d : ℕ} {r c0 c1 c2 cz : ℝ} (hc0r : 0 ≤ c0 * r) :
    NormMidTuple (d := d) r c0 c1 c2 cz 0 1 1 1 0 := by
  refine ⟨by rw [Matrix.conjTranspose_zero, neg_zero],
    by rw [frobNorm_zero],
    by rw [sub_self, frobNorm_zero]; exact hc0r,
    by simp [frobNorm_zero],
    0, Matrix.trace_zero (Fin d) ℂ, by simp [frobNorm_zero], ?_⟩
  have h0 : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) - 1 -
      ((1 / 2 : ℝ) • ((0 : Matrix (Fin d) (Fin d) ℂ) ^ 2) + 0) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      sq, Matrix.mul_zero, Complex.real_smul]
    push_cast; ring
  rw [h0, frobNorm_zero]; simp

private lemma normMidTuple_single_fwd {d : ℕ}
    (P V : unitaryGroup (Fin d) ℂ)
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hH_sk : Hᴴ = -H) (hMH : frobNorm M + frobNorm H ≤ r) :
    let P' : unitaryGroup (Fin d) ℂ := P * V
    let c := fun A : Matrix (Fin d) (Fin d) ℂ ↦
      P'.1 * A * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1)
    P.1 * (V.1 * NormedSpace.exp (M + H)) = c (NormedSpace.exp (M + H)) * P'.1 ∧
    P.1 * (V.1 * NormedSpace.exp (M - H)) = c (NormedSpace.exp (M - H)) * P'.1 ∧
    P.1 * (V.1 * NormedSpace.exp M) = c (NormedSpace.exp M) * P'.1 ∧
    NormMidTuple r 2 22 94 0 (frobNorm H)
      (c (NormedSpace.exp (M + H))) (c (NormedSpace.exp (M - H)))
      (c (NormedSpace.exp M)) (c H) := by
  intro P' c
  have hmul_id : ∀ A : Matrix (Fin d) (Fin d) ℂ, P.1 * (V.1 * A) = c A * P'.1 := fun A ↦ by
    dsimp only [c, P']
    have hinv : ((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1 * (P * V).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (P * V))
    calc P.1 * (V.1 * A)
        = (P * V).1 * A * 1 := by rw [Matrix.mul_one, ← Matrix.mul_assoc]; rfl
      _ = (P * V).1 * A * (((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1 * (P * V).1) := by rw [hinv]
      _ = ((P * V).1 * A * ((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1) * (P * V).1 := by
          simp only [Matrix.mul_assoc]
  obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le_tscm hr_le hMH
  have hH_nn := frobNorm_nonneg H
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith only [hr_le, hMH, hH_nn]
  have he0 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith only [hM4])).trans (by linarith only [hMH, hH_nn])
  refine ⟨hmul_id _, hmul_id _, hmul_id _, ?_⟩
  have hK_sk : (c H)ᴴ = -c H := by
    dsimp only [c]
    rw [unitary_inv_val_eq_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH_sk]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hK_norm : frobNorm (c H) ≤ frobNorm H := (frobNorm_unitary_conj_tscm P' H).le
  have hc_sub1 : c (NormedSpace.exp M) - 1 = c (NormedSpace.exp M - 1) := by
    dsimp only [c]
    have h1 : P'.1 * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
      congrArg Subtype.val (mul_inv_cancel P')
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  have hc_d1 : (1 / 2 : ℝ) • (c (NormedSpace.exp (M + H)) - c (NormedSpace.exp (M - H))) - c H =
      c ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) := by
    dsimp only [c]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hc_K2 : (c H) ^ 2 = c (H ^ 2) := by
    dsimp only [c]
    have hinv : ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) * P'.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel P')
    calc (P'.1 * H * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1)) ^ 2
        = P'.1 * H * (((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) * P'.1) * H *
            ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [sq]; simp only [Matrix.mul_assoc]
      _ = P'.1 * (H ^ 2) * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [hinv, Matrix.mul_one, sq, Matrix.mul_assoc P'.1 H H]
  have hc_d2 : (1 / 2 : ℝ) • (c (NormedSpace.exp (M + H)) + c (NormedSpace.exp (M - H))) -
        c (NormedSpace.exp M) - ((1 / 2 : ℝ) • ((c H) ^ 2) + 0) =
      c ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) := by
    rw [add_zero, hc_K2]
    dsimp only [c]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hK_sk, hK_norm, ?_, ?_, 0, Matrix.trace_zero (Fin d) ℂ, by simp [frobNorm_zero], ?_⟩
  · rw [hc_sub1, frobNorm_unitary_conj_tscm]; exact he0
  · rw [hc_d1, frobNorm_unitary_conj_tscm]; exact hd1
  · rw [hc_d2, frobNorm_unitary_conj_tscm]; exact hd2

private lemma normMidTuple_single_inv {d : ℕ}
    (P V : unitaryGroup (Fin d) ℂ)
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hH_sk : Hᴴ = -H) (hMH : frobNorm M + frobNorm H ≤ r) :
    let P' : unitaryGroup (Fin d) ℂ := P * V⁻¹
    let c := fun A : Matrix (Fin d) (Fin d) ℂ ↦
      P.1 * A * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1)
    P.1 * (NormedSpace.exp (-(M + H)) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp ((-M) + (-H))) * P'.1 ∧
    P.1 * (NormedSpace.exp (-(M - H)) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp ((-M) - (-H))) * P'.1 ∧
    P.1 * (NormedSpace.exp (-M) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp (-M)) * P'.1 ∧
    NormMidTuple r 2 22 94 0 (frobNorm H)
      (c (NormedSpace.exp ((-M) + (-H)))) (c (NormedSpace.exp ((-M) - (-H))))
      (c (NormedSpace.exp (-M))) (c (-H)) := by
  intro P' c
  have hmul_id : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      P.1 * (A * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) = c A * P'.1 := fun A ↦ by
    dsimp only [c, P']
    have hinv : ((P⁻¹ : unitaryGroup (Fin d) ℂ).1) * P.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel P)
    calc P.1 * (A * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1))
        = P.1 * A * 1 * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [Matrix.mul_one, Matrix.mul_assoc]
      _ = P.1 * A * (((P⁻¹ : unitaryGroup (Fin d) ℂ).1) * P.1) *
            ((V⁻¹ : unitaryGroup (Fin d) ℂ).1) := by rw [hinv]
      _ = (P.1 * A * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1)) * (P * V⁻¹).1 := by
            simp only [Matrix.mul_assoc]; rfl
  have hnH_sk : (-H)ᴴ = -(-H) := by rw [Matrix.conjTranspose_neg, hH_sk]
  have hnMH : frobNorm (-M) + frobNorm (-H) ≤ r := by
    rwa [frobNorm_neg, frobNorm_neg]
  have hfwd := normMidTuple_single_fwd P 1 hr_le hnH_sk hnMH
  have hP1 : P * (1 : unitaryGroup (Fin d) ℂ) = P := mul_one P
  have hp1 : -(M + H) = (-M) + (-H) := by abel
  have hm1 : -(M - H) = (-M) - (-H) := by abel
  refine ⟨by rw [hp1]; exact hmul_id _, by rw [hm1]; exact hmul_id _, hmul_id _, ?_⟩
  have hnt := hfwd.2.2.2
  rw [frobNorm_neg] at hnt
  simpa only [hP1] using hnt

private lemma normMidTuple_mul {d : ℕ}
    {r c0 c1 c2 cz BA BB : ℝ}
    {Ap Am A0 KA Bp Bm B0 KB : Matrix (Fin d) (Fin d) ℂ}
    (hr_nn : 0 ≤ r) (hr1 : r ≤ 1)
    (hBA_nn : 0 ≤ BA) (hBB_nn : 0 ≤ BB) (hB_sum : BA + BB ≤ r)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2) (hcz : 0 ≤ cz)
    (hcap : (c0 + c1 + c2 + cz) * r ≤ 1)
    (hA : NormMidTuple r c0 c1 c2 cz BA Ap Am A0 KA)
    (hB : NormMidTuple r c0 c1 c2 cz BB Bp Bm B0 KB) :
    NormMidTuple r (3 * c0) (c1 + 2 * c0 + 2 * cz + 4)
      (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) (cz + 1) (BA + BB)
      (Ap * Bp) (Am * Bm) (A0 * B0) (KA + KB) := by
  rcases hA with ⟨hKA_sk, hKA_le, hA0, hdA1, ZA, hZA_tr, hZA_le, hdA2⟩
  rcases hB with ⟨hKB_sk, hKB_le, hB0, hdB1, ZB, hZB_tr, hZB_le, hdB2⟩
  have hc0r_le1 : c0 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hc1r_le1 : c1 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hc2r_le1 : c2 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hcz2_nn : 0 ≤ cz + 2 := by linarith only [hcz]
  have hBA_le_r : BA ≤ r := by linarith only [hBB_nn, hB_sum]
  have hBB_le_r : BB ≤ r := by linarith only [hBA_nn, hB_sum]
  have hBA_le1 : BA ≤ 1 := hBA_le_r.trans hr1
  have hBB_le1 : BB ≤ 1 := hBB_le_r.trans hr1
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hdA1_b : frobNorm dA1 ≤ 2 * BA := by
    have h := frobNorm_add_le (dA1 - KA) KA
    rw [sub_add_cancel] at h
    have h1 : c1 * r * BA ≤ BA := mul_le_of_le_one_left hBA_nn hc1r_le1
    linarith only [h, hdA1, hKA_le, h1]
  have hdB1_b : frobNorm dB1 ≤ 2 * BB := by
    have h := frobNorm_add_le (dB1 - KB) KB
    rw [sub_add_cancel] at h
    have h1 : c1 * r * BB ≤ BB := mul_le_of_le_one_left hBB_nn hc1r_le1
    linarith only [h, hdB1, hKB_le, h1]
  have hKA2_le : frobNorm ((1 / 2 : ℝ) • (KA ^ 2)) ≤ BA ^ 2 := by
    rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KA KA).trans
      (mul_le_mul hKA_le hKA_le (frobNorm_nonneg _) hBA_nn)).trans_eq (sq BA).symm
    have hnn := frobNorm_nonneg (KA * KA)
    linarith only [hm, hnn]
  have hKB2_le : frobNorm ((1 / 2 : ℝ) • (KB ^ 2)) ≤ BB ^ 2 := by
    rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KB KB).trans
      (mul_le_mul hKB_le hKB_le (frobNorm_nonneg _) hBB_nn)).trans_eq (sq BB).symm
    have hnn := frobNorm_nonneg (KB * KB)
    linarith only [hm, hnn]
  have hdA2_b : frobNorm dA2 ≤ (cz + 2) * BA ^ 2 := by
    have h1 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA))
      ((1 / 2 : ℝ) • (KA ^ 2) + ZA)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KA ^ 2)) ZA
    have h3 : c2 * r * BA ^ 2 ≤ BA ^ 2 := mul_le_of_le_one_left (sq_nonneg BA) hc2r_le1
    linarith only [h1, h2, hdA2, hKA2_le, hZA_le, h3]
  have hdB2_b : frobNorm dB2 ≤ (cz + 2) * BB ^ 2 := by
    have h1 := frobNorm_add_le (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))
      ((1 / 2 : ℝ) • (KB ^ 2) + ZB)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KB ^ 2)) ZB
    have h3 : c2 * r * BB ^ 2 ≤ BB ^ 2 := mul_le_of_le_one_left (sq_nonneg BB) hc2r_le1
    linarith only [h1, h2, hdB2, hKB2_le, hZB_le, h3]
  have hdA2_r : frobNorm dA2 ≤ (cz + 2) * r := by
    have hsq : BA ^ 2 ≤ r := by
      calc BA ^ 2 = BA * BA := sq BA
        _ ≤ 1 * r := mul_le_mul hBA_le1 hBA_le_r hBA_nn zero_le_one
        _ = r := one_mul r
    exact hdA2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hdB2_r : frobNorm dB2 ≤ (cz + 2) * r := by
    have hsq : BB ^ 2 ≤ r := by
      calc BB ^ 2 = BB * BB := sq BB
        _ ≤ 1 * r := mul_le_mul hBB_le1 hBB_le_r hBB_nn zero_le_one
        _ = r := one_mul r
    exact hdB2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hA0B0 : frobNorm (A0 * B0 - 1) ≤ (3 * c0) * r := by
    have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))
    have hcr2 : (c0 * r) * (c0 * r) ≤ c0 * r :=
      mul_le_of_le_one_left (mul_nonneg hc0 hr_nn) hc0r_le1
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    linarith only [hm, hcr2, ht1, ht2, hA0, hB0]
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_tscm Ap Am A0 Bp Bm B0
  refine ⟨by rw [Matrix.conjTranspose_add, hKA_sk, hKB_sk]; abel,
    (frobNorm_add_le KA KB).trans (add_le_add hKA_le hKB_le),
    hA0B0, ?_, ?_⟩
  · rw [hp1]
    have hid : (A0 + dA2) * dB1 + dA1 * (B0 + dB2) - (KA + KB) =
        (dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 +
          dA1 * (B0 - 1) + dA1 * dB2 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have t3 : frobNorm ((A0 - 1) * dB1) ≤ 2 * c0 * r * BB :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB1_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
    have t4 : frobNorm (dA2 * dB1) ≤ (2 * cz + 4) * r * BB :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_r hdB1_b (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)
    have t5 : frobNorm (dA1 * (B0 - 1)) ≤ 2 * c0 * r * BA :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hB0 (frobNorm_nonneg _)
          (mul_nonneg zero_le_two hBA_nn))).trans_eq (by ring)
    have t6 : frobNorm (dA1 * dB2) ≤ (2 * cz + 4) * r * BA :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hdB2_r (frobNorm_nonneg _)
          (mul_nonneg zero_le_two hBA_nn))).trans_eq (by ring)
    have u1 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 + dA1 * (B0 - 1))
      (dA1 * dB2)
    have u2 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1) (dA1 * (B0 - 1))
    have u3 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1) (dA2 * dB1)
    have u4 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB)) ((A0 - 1) * dB1)
    have u5 := frobNorm_add_le (dA1 - KA) (dB1 - KB)
    have hc_coef : 0 ≤ 2 * c0 + 2 * cz + 4 := by linarith only [hc0, hcz]
    have hrA : 0 ≤ (2 * c0 + 2 * cz + 4) * r * BA :=
      mul_nonneg (mul_nonneg hc_coef hr_nn) hBA_nn
    have hrB : 0 ≤ (2 * c0 + 2 * cz + 4) * r * BB :=
      mul_nonneg (mul_nonneg hc_coef hr_nn) hBB_nn
    have hsum_alg : (c1 + 2 * c0 + 2 * cz + 4) * r * (BA + BB) =
        c1 * r * BA + c1 * r * BB + (2 * c0 + 2 * cz + 4) * r * BA +
          (2 * c0 + 2 * cz + 4) * r * BB := by ring
    rw [hsum_alg]
    linarith only [u1, u2, u3, u4, u5, hdA1, hdB1, t3, t4, t5, t6, hrA, hrB]
  · set Z_AB := ZA + ZB + (1 / 2 : ℝ) • (KA * KB - KB * KA)
    have hZ_tr : Matrix.trace Z_AB = 0 := by
      dsimp only [Z_AB]
      rw [Matrix.trace_add, Matrix.trace_add, hZA_tr, hZB_tr, zero_add, zero_add,
        Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
    have hcomm_le : frobNorm ((1 / 2 : ℝ) • (KA * KB - KB * KA)) ≤ 2 * BA * BB := by
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (KA * KB) (KB * KA)
      have m1 := (frobNorm_mul_le KA KB).trans
        (mul_le_mul hKA_le hKB_le (frobNorm_nonneg _) hBA_nn)
      have m2 : frobNorm (KB * KA) ≤ BA * BB :=
        ((frobNorm_mul_le KB KA).trans
          (mul_le_mul hKB_le hKA_le (frobNorm_nonneg _) hBB_nn)).trans_eq (mul_comm BB BA)
      have hprod_nn := mul_nonneg hBA_nn hBB_nn
      linarith only [hs, m1, m2, hprod_nn]
    have hZ_le : frobNorm Z_AB ≤ (cz + 1) * (BA + BB) ^ 2 := by
      dsimp only [Z_AB]
      have h1 := frobNorm_add_le (ZA + ZB) ((1 / 2 : ℝ) • (KA * KB - KB * KA))
      have h2 := frobNorm_add_le ZA ZB
      have hcross : 0 ≤ cz * (2 * BA * BB) :=
        mul_nonneg hcz (mul_nonneg (mul_nonneg zero_le_two hBA_nn) hBB_nn)
      nlinarith only [h1, h2, hZA_le, hZB_le, hcomm_le, hcross, sq_nonneg BA, sq_nonneg BB]
    refine ⟨Z_AB, hZ_tr, hZ_le, ?_⟩
    rw [hp2]
    have hq_id : (1 / 2 : ℝ) • ((KA + KB) ^ 2) + Z_AB =
        ((1 / 2 : ℝ) • (KA ^ 2) + ZA) + ((1 / 2 : ℝ) • (KB ^ 2) + ZB) + KA * KB := by
      dsimp only [Z_AB]
      simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hq_id]
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 -
          (((1 / 2 : ℝ) • (KA ^ 2) + ZA) + ((1 / 2 : ℝ) • (KB ^ 2) + ZB) + KA * KB) =
        (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
          (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 +
          dA2 * dB2 + (dA1 - KA) * dB1 + KA * (dB1 - KB) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    set B2 := (BA + BB) ^ 2
    have hB2_le : BB ^ 2 ≤ B2 := by dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn]
    have hAB_le : BA * BB ≤ B2 := by
      dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn, sq_nonneg BA, sq_nonneg BB]
    have hsum_sq_le : BA ^ 2 + BB ^ 2 ≤ B2 := by
      dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn]
    have s13 : frobNorm (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) +
        frobNorm (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) ≤ c2 * r * B2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_sq_le (mul_nonneg _hc2 hr_nn)
      linarith only [hdA2, hdB2, hm]
    have s2 : frobNorm (dA2 * (B0 - 1)) ≤ (cz + 2) * c0 * r * BA ^ 2 :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hB0 (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn (sq_nonneg BA)))).trans_eq (by ring)
    have s4 : frobNorm ((A0 - 1) * dB2) ≤ (cz + 2) * c0 * r * BB ^ 2 :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB2_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
    have s24 : frobNorm (dA2 * (B0 - 1)) + frobNorm ((A0 - 1) * dB2) ≤
        (cz + 2) * c0 * r * B2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_sq_le
        (mul_nonneg (mul_nonneg hcz2_nn hc0) hr_nn)
      linarith only [s2, s4, hm]
    have s5 : frobNorm (dA2 * dB2) ≤ (cz + 2) ^ 2 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_r hdB2_b (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hB2_le (mul_nonneg (sq_nonneg (cz + 2)) hr_nn))
    have s6 : frobNorm ((dA1 - KA) * dB1) ≤ 2 * c1 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1 hdB1_b (frobNorm_nonneg _)
          (mul_nonneg (mul_nonneg hc1 hr_nn) hBA_nn))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg (mul_nonneg zero_le_two hc1) hr_nn))
    have s7 : frobNorm (KA * (dB1 - KB)) ≤ c1 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hKA_le hdB1 (frobNorm_nonneg _) hBA_nn)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg hc1 hr_nn))
    have v1 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KA) * dB1) (KA * (dB1 - KB))
    have v2 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 + dA2 * dB2)
      ((dA1 - KA) * dB1)
    have v3 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2) (dA2 * dB2)
    have v4 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))) ((A0 - 1) * dB2)
    have v5 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1))
      (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))
    have v6 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) (dA2 * (B0 - 1))
    have halg : (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * B2 =
        c2 * r * B2 + (cz + 2) * c0 * r * B2 + (cz + 2) ^ 2 * r * B2 +
          2 * c1 * r * B2 + c1 * r * B2 := by ring
    rw [halg]
    linarith only [v1, v2, v3, v4, v5, v6, s13, s24, s5, s6, s7]

private lemma re_trace_of_normMidTuple_mul_near_one {d : ℕ}
    {r r_loop c0 c1 c2 cz B : ℝ}
    {Ep Em E0 C_K : Matrix (Fin d) (Fin d) ℂ}
    (P_bg : unitaryGroup (Fin d) ℂ)
    (hB_nn : 0 ≤ B) (_hr_nn : 0 ≤ r) (_hc2 : 0 ≤ c2) (hc2r_le1 : c2 * r ≤ 1)
    (hP_bg : frobNorm (P_bg.1 - 1) ≤ 2 * r_loop)
    (hnt : NormMidTuple r c0 c1 c2 cz B Ep Em E0 C_K) :
    ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
        (Matrix.trace (E0 * P_bg.1)).re ≤
      -(1 / 2 : ℝ) * frobNorm C_K ^ 2 +
        (c2 * (d : ℝ) * r + 2 * (cz + 2) * r_loop) * B ^ 2 := by
  rcases hnt with ⟨hCK_sk, hCK_le, _, _, Z, hZ_tr, hZ_le, hd2⟩
  set dP2 := (1 / 2 : ℝ) • (Ep + Em) - E0
  have hlhs : ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
      (Matrix.trace (E0 * P_bg.1)).re =
      (Matrix.trace dP2).re + (Matrix.trace (dP2 * (P_bg.1 - 1))).re := by
    have h1 : dP2 * P_bg.1 = (1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1 := by
      dsimp only [dP2]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
    have h2 : dP2 * P_bg.1 = dP2 + dP2 * (P_bg.1 - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    have htr1 : (Matrix.trace (dP2 * P_bg.1)).re =
        ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
          (Matrix.trace (E0 * P_bg.1)).re := by
      rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
    rw [← htr1, h2, Matrix.trace_add, Complex.add_re]
  rw [hlhs]
  set Q_lead := (1 / 2 : ℝ) • (C_K ^ 2) + Z
  have htr_Q : (Matrix.trace Q_lead).re = -(1 / 2 : ℝ) * frobNorm C_K ^ 2 := by
    dsimp only [Q_lead]
    rw [Matrix.trace_add, hZ_tr, add_zero, Matrix.trace_smul]
    have hCK2 : C_K ^ 2 = -(C_Kᴴ * C_K) := by rw [sq, hCK_sk, Matrix.neg_mul, neg_neg]
    have htr_self : (Matrix.trace (C_Kᴴ * C_K)).re = frobNorm C_K ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq]; rfl
    rw [hCK2, Matrix.trace_neg, smul_neg, Complex.neg_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr_self]
    ring
  have htr_rem1 : |(Matrix.trace (dP2 - Q_lead)).re| ≤ (d : ℝ) * (c2 * r * B ^ 2) := by
    have hrw : dP2 - Q_lead = (dP2 - Q_lead) * (1 : unitaryGroup (Fin d) ℂ).1 := by
      change _ = (dP2 - Q_lead) * 1; rw [Matrix.mul_one]
    have hle := abs_re_trace_mul_unitary_le_tscm (dP2 - Q_lead) 1
    rw [← hrw] at hle
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d), sq]
          exact le_mul_of_one_le_left (Nat.cast_nonneg d) hd1
        exact (abs_le_of_sq_le_sq' hsq (Nat.cast_nonneg d)).2
    exact hle.trans ((mul_le_mul hsqrt_le hd2 (frobNorm_nonneg _) (Nat.cast_nonneg d)).trans_eq
      (by ring))
  have hdP2_norm : frobNorm dP2 ≤ (cz + 2) * B ^ 2 := by
    have hCK2_le : frobNorm ((1 / 2 : ℝ) • (C_K ^ 2)) ≤ B ^ 2 := by
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le C_K C_K).trans
        (mul_le_mul hCK_le hCK_le (frobNorm_nonneg _) hB_nn)
      linarith [frobNorm_nonneg (C_K * C_K), show B * B = B ^ 2 by ring]
    have h1 := frobNorm_add_le (dP2 - Q_lead) Q_lead
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (C_K ^ 2)) Z
    have h3 : c2 * r * B ^ 2 ≤ B ^ 2 := mul_le_of_le_one_left (sq_nonneg B) hc2r_le1
    linarith
  have htr_rem2 : |(Matrix.trace (dP2 * (P_bg.1 - 1))).re| ≤
      2 * (cz + 2) * r_loop * B ^ 2 := by
    have hfrob : (Matrix.trace (dP2 * (P_bg.1 - 1))).re = frobInner (dP2ᴴ) (P_bg.1 - 1) := by
      unfold frobInner; rw [Matrix.conjTranspose_conjTranspose]
    rw [hfrob]
    have hcs := abs_frobInner_le_mul_tscm (dP2ᴴ) (P_bg.1 - 1)
    rw [frobNorm_conjTranspose_tscm] at hcs
    have hcz_nn : 0 ≤ (cz + 2) * B ^ 2 :=
      (frobNorm_nonneg dP2).trans hdP2_norm
    exact hcs.trans ((mul_le_mul hdP2_norm hP_bg (frobNorm_nonneg _) hcz_nn).trans_eq (by ring))
  have hsplit : (Matrix.trace dP2).re =
      (Matrix.trace Q_lead).re + (Matrix.trace (dP2 - Q_lead)).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, add_sub_cancel]
  rw [hsplit, htr_Q]
  have hb1 := (abs_le.mp htr_rem1).2
  have hb2 := (abs_le.mp htr_rem2).2
  have halg : (d : ℝ) * (c2 * r * B ^ 2) + 2 * (cz + 2) * r_loop * B ^ 2 =
      (c2 * (d : ℝ) * r + 2 * (cz + 2) * r_loop) * B ^ 2 := by ring
  linarith

/-- Scalar-norm midpoint bound triple `(r0, B1, B2)` for `stapledLinkNorm` lasso factors. -/
private def MidpointBounded {d : ℕ} (r0 B1 B2 : ℝ)
    (Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  frobNorm (M0 - 1) ≤ r0 ∧
  frobNorm ((1 / 2 : ℝ) • (Mp - Mm)) ≤ B1 ∧
  frobNorm ((1 / 2 : ℝ) • (Mp + Mm) - M0) ≤ B2

private lemma midpointBounded_one {d : ℕ} :
    MidpointBounded (d := d) 0 0 0 1 1 1 := by
  refine ⟨by rw [sub_self, frobNorm_zero], by rw [sub_self, smul_zero, frobNorm_zero], ?_⟩
  have h0 : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) - 1 = 0 := by
    rw [← two_smul ℝ (1 : Matrix (Fin d) (Fin d) ℂ), smul_smul]; norm_num
  rw [h0, frobNorm_zero]

private lemma midpointBounded_unitary_inv {d : ℕ} {r0 B1 B2 : ℝ}
    (Up Um U0 : unitaryGroup (Fin d) ℂ)
    (h : MidpointBounded r0 B1 B2 Up.1 Um.1 U0.1) :
    MidpointBounded r0 B1 B2
      ((Up⁻¹ : unitaryGroup (Fin d) ℂ).1)
      ((Um⁻¹ : unitaryGroup (Fin d) ℂ).1)
      ((U0⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
  rcases h with ⟨h0, h1, h2⟩
  refine ⟨by rwa [frobNorm_unitary_inv_sub_one_tscm], ?_, ?_⟩
  · have hid : (1 / 2 : ℝ) • (((Up⁻¹ : unitaryGroup (Fin d) ℂ).1) -
        ((Um⁻¹ : unitaryGroup (Fin d) ℂ).1)) = ((1 / 2 : ℝ) • (Up.1 - Um.1))ᴴ := by
      simp only [unitary_inv_val_eq_star, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_sub]
    rw [hid, frobNorm_conjTranspose_tscm]; exact h1
  · have hid : (1 / 2 : ℝ) • (((Up⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((Um⁻¹ : unitaryGroup (Fin d) ℂ).1)) - ((U0⁻¹ : unitaryGroup (Fin d) ℂ).1) =
        ((1 / 2 : ℝ) • (Up.1 + Um.1) - U0.1)ᴴ := by
      simp only [unitary_inv_val_eq_star, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add]
    rw [hid, frobNorm_conjTranspose_tscm]; exact h2

private lemma midpointBounded_mul {d : ℕ}
    {rA B1A B2A rB B1B B2B : ℝ}
    {Ap Am A0 Bp Bm B0 : Matrix (Fin d) (Fin d) ℂ}
    (hrA1 : rA ≤ 1) (hB2A1 : B2A ≤ 1) (hrB1 : rB ≤ 1) (hB2B1 : B2B ≤ 1)
    (hA : MidpointBounded rA B1A B2A Ap Am A0)
    (hB : MidpointBounded rB B1B B2B Bp Bm B0) :
    MidpointBounded (2 * (rA + rB)) (3 * (B1A + B1B))
      (3 * (B2A + B2B) + B1A * B1B) (Ap * Bp) (Am * Bm) (A0 * B0) := by
  rcases hA with ⟨hA0, hdA1, hdA2⟩
  rcases hB with ⟨hB0, hdB1, hdB2⟩
  have hrA_nn : 0 ≤ rA := (frobNorm_nonneg _).trans hA0
  have hrB_nn : 0 ≤ rB := (frobNorm_nonneg _).trans hB0
  have hB1A_nn : 0 ≤ B1A := (frobNorm_nonneg _).trans hdA1
  have hB2A_nn : 0 ≤ B2A := (frobNorm_nonneg _).trans hdA2
  have hB2B_nn : 0 ≤ B2B := (frobNorm_nonneg _).trans hdB2
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_tscm Ap Am A0 Bp Bm B0
  refine ⟨?_, ?_, ?_⟩
  · have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) hrA_nn)
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    nlinarith
  · rw [hp1]
    set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
    set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
    have h1 : (A0 + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)) =
        (1 / 2 : ℝ) • (Bp - Bm) + ((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]; abel
    have h2 : ((1 / 2 : ℝ) • (Ap - Am)) * (B0 + dB2) =
        (1 / 2 : ℝ) • (Ap - Am) + ((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]; abel
    rw [h1, h2]
    have hnA : frobNorm ((A0 - 1) + dA2) ≤ 2 :=
      (frobNorm_add_le _ _).trans (by linarith)
    have hnB : frobNorm ((B0 - 1) + dB2) ≤ 2 :=
      (frobNorm_add_le _ _).trans (by linarith)
    have m1 := (frobNorm_mul_le ((A0 - 1) + dA2) ((1 / 2 : ℝ) • (Bp - Bm))).trans
      (mul_le_mul hnA hdB1 (frobNorm_nonneg _) zero_le_two)
    have m2 := (frobNorm_mul_le ((1 / 2 : ℝ) • (Ap - Am)) ((B0 - 1) + dB2)).trans
      (mul_le_mul hdA1 hnB (frobNorm_nonneg _) hB1A_nn)
    have t1 := frobNorm_add_le
      ((1 / 2 : ℝ) • (Bp - Bm) + ((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)))
      ((1 / 2 : ℝ) • (Ap - Am) + ((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2))
    have t2 := frobNorm_add_le ((1 / 2 : ℝ) • (Bp - Bm))
      (((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)))
    have t3 := frobNorm_add_le ((1 / 2 : ℝ) • (Ap - Am))
      (((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2))
    linarith
  · rw [hp2]
    set dA1 := (1 / 2 : ℝ) • (Ap - Am)
    set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
    set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
    set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 =
        dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2 + dA2 * dB2 + dA1 * dB1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hid]
    have m1 := (frobNorm_mul_le dA2 (B0 - 1)).trans
      (mul_le_mul hdA2 (hB0.trans hrB1) (frobNorm_nonneg _) hB2A_nn)
    have m2 := (frobNorm_mul_le (A0 - 1) dB2).trans
      (mul_le_mul (hA0.trans hrA1) hdB2 (frobNorm_nonneg _) zero_le_one)
    have m3 := (frobNorm_mul_le dA2 dB2).trans
      (mul_le_mul hdA2 (hdB2.trans hB2B1) (frobNorm_nonneg _) hB2A_nn)
    have m4 := (frobNorm_mul_le dA1 dB1).trans
      (mul_le_mul hdA1 hdB1 (frobNorm_nonneg _) hB1A_nn)
    have u1 := frobNorm_add_le
      (dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2 + dA2 * dB2) (dA1 * dB1)
    have u2 := frobNorm_add_le (dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2) (dA2 * dB2)
    have u3 := frobNorm_add_le (dA2 + dA2 * (B0 - 1) + dB2) ((A0 - 1) * dB2)
    have u4 := frobNorm_add_le (dA2 + dA2 * (B0 - 1)) dB2
    have u5 := frobNorm_add_le dA2 (dA2 * (B0 - 1))
    linarith

private lemma midpointBounded_unitary_conj {d : ℕ}
    {rP B1P B2P B1G B2G : ℝ}
    (Pp Pm P0 Gp Gm G0 : unitaryGroup (Fin d) ℂ)
    (hB2G1 : B2G ≤ 1)
    (hP : MidpointBounded rP B1P B2P Pp.1 Pm.1 P0.1)
    (hG1 : frobNorm ((1 / 2 : ℝ) • (Gp.1 - Gm.1)) ≤ B1G)
    (hG2 : frobNorm ((1 / 2 : ℝ) • (Gp.1 + Gm.1) - G0.1) ≤ B2G) :
    MidpointBounded rP (B1P + 2 * (rP + B1P + B2P) * B1G)
      (2 * B2P + 4 * B1G * B1P + (5 * B2G + 2 * B1G ^ 2) * (rP + B1P + B2P))
      ((Gp⁻¹ * Pp * Gp).1) ((Gm⁻¹ * Pm * Gm).1) ((G0⁻¹ * P0 * G0).1) := by
  rcases hP with ⟨hP0, hdP1, hdP2⟩
  have hrP_nn : 0 ≤ rP := (frobNorm_nonneg _).trans hP0
  have hB1P_nn : 0 ≤ B1P := (frobNorm_nonneg _).trans hdP1
  have hB2P_nn : 0 ≤ B2P := (frobNorm_nonneg _).trans hdP2
  have hB1G_nn : 0 ≤ B1G := (frobNorm_nonneg _).trans hG1
  have hB2G_nn : 0 ≤ B2G := (frobNorm_nonneg _).trans hG2
  set Ap := Pp.1 - 1
  set Am := Pm.1 - 1
  set A0 := P0.1 - 1
  have hconj_sub1 : ∀ (g p : unitaryGroup (Fin d) ℂ),
      (g⁻¹ * p * g).1 - 1 = ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * (p.1 - 1) * g.1 :=
    fun g p ↦ by
      have hg : ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * g.1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel g)
      change ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * p.1 * g.1 - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hg]
  have h0 : frobNorm ((G0⁻¹ * P0 * G0).1 - 1) ≤ rP := by
    rw [hconj_sub1 G0 P0, frobNorm_unitary_mul_right _ G0,
      frobNorm_unitary_mul_left G0⁻¹ (P0.1 - 1)]
    exact hP0
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  have hdA1_eq : dA1 = (1 / 2 : ℝ) • (Pp.1 - Pm.1) := by
    dsimp only [dA1, Ap, Am]; congr 1; abel
  have hdA2_eq : dA2 = (1 / 2 : ℝ) • (Pp.1 + Pm.1) - P0.1 := by
    dsimp only [dA2, Ap, Am, A0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hdA1_le : frobNorm dA1 ≤ B1P := by rwa [hdA1_eq]
  have hdA2_le : frobNorm dA2 ≤ B2P := by rwa [hdA2_eq]
  have hAp_le : frobNorm Ap ≤ rP + B1P + B2P := by
    have hid : Ap = A0 + dA2 + dA1 := by
      ext i j; dsimp only [dA1, dA2]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hid]
    have t1 := frobNorm_add_le (A0 + dA2) dA1
    have t2 := frobNorm_add_le A0 dA2
    linarith
  have hAm_le : frobNorm Am ≤ rP + B1P + B2P := by
    have hid : Am = A0 + dA2 - dA1 := by
      ext i j; dsimp only [dA1, dA2]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hid]
    have t1 := frobNorm_sub_le (A0 + dA2) dA1
    have t2 := frobNorm_add_le A0 dA2
    linarith
  set Gp_i := ((Gp⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set Gm_i := ((Gm⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set G0_i := ((G0⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set dG1 := (1 / 2 : ℝ) • (Gp.1 - Gm.1)
  set dG2 := (1 / 2 : ℝ) • (Gp.1 + Gm.1) - G0.1
  set dGi1 := (1 / 2 : ℝ) • (Gp_i - Gm_i)
  set dGi2 := (1 / 2 : ℝ) • (Gp_i + Gm_i) - G0_i
  have hdGi1_le : frobNorm dGi1 ≤ B1G := by
    have hid : dGi1 = dG1ᴴ := by
      dsimp only [dGi1, dG1, Gp_i, Gm_i]
      simp only [unitary_inv_val_eq_star, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_sub]
    rw [hid, frobNorm_conjTranspose_tscm]; exact hG1
  have hdGi2_le : frobNorm dGi2 ≤ B2G := by
    have hid : dGi2 = dG2ᴴ := by
      dsimp only [dGi2, dG2, Gp_i, Gm_i, G0_i]
      simp only [unitary_inv_val_eq_star, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add]
    rw [hid, frobNorm_conjTranspose_tscm]; exact hG2
  have hdiff_id : (1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1) =
      dGi1 * Ap * Gp.1 + Gm_i * dA1 * Gp.1 + Gm_i * Am * dG1 := by
    have h1 : (Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1 =
        ((Gp⁻¹ * Pp * Gp).1 - 1) - ((Gm⁻¹ * Pm * Gm).1 - 1) := by abel
    rw [h1, hconj_sub1 Gp Pp, hconj_sub1 Gm Pm]
    dsimp only [Gp_i, Gm_i, Ap, Am, dGi1, dA1, dG1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have h1_bd : frobNorm ((1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1)) ≤
      B1P + 2 * (rP + B1P + B2P) * B1G := by
    rw [hdiff_id]
    have n1 : frobNorm (dGi1 * Ap * Gp.1) ≤ (rP + B1P + B2P) * B1G := by
      rw [frobNorm_unitary_mul_right _ Gp]
      exact (frobNorm_mul_le dGi1 Ap).trans
        ((mul_le_mul hdGi1_le hAp_le (frobNorm_nonneg _) hB1G_nn).trans_eq (by ring))
    have n2 : frobNorm (Gm_i * dA1 * Gp.1) ≤ B1P := by
      rw [frobNorm_unitary_mul_right _ Gp, frobNorm_unitary_mul_left Gm⁻¹ dA1]
      exact hdA1_le
    have n3 : frobNorm (Gm_i * Am * dG1) ≤ (rP + B1P + B2P) * B1G := by
      rw [Matrix.mul_assoc, frobNorm_unitary_mul_left Gm⁻¹ (Am * dG1)]
      exact (frobNorm_mul_le Am dG1).trans
        (mul_le_mul hAm_le hG1 (frobNorm_nonneg _) (by linarith))
    have t1 := frobNorm_add_le (dGi1 * Ap * Gp.1 + Gm_i * dA1 * Gp.1) (Gm_i * Am * dG1)
    have t2 := frobNorm_add_le (dGi1 * Ap * Gp.1) (Gm_i * dA1 * Gp.1)
    linarith
  refine ⟨h0, h1_bd, ?_⟩
  have hmid_id : (1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 + (Gm⁻¹ * Pm * Gm).1) -
        (G0⁻¹ * P0 * G0).1 =
      (1 / 2 : ℝ) • ((Gp_i * Ap) * Gp.1 + (Gm_i * Am) * Gm.1) - (G0_i * A0) * G0.1 := by
    have heq : ∀ (g p : unitaryGroup (Fin d) ℂ),
        (g⁻¹ * p * g).1 = 1 + (((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * (p.1 - 1)) * g.1 :=
      fun g p ↦ by rw [← hconj_sub1 g p, add_sub_cancel]
    rw [heq Gp Pp, heq Gm Pm, heq G0 P0]
    dsimp only [Gp_i, Gm_i, G0_i, Ap, Am, A0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hmid_id]
  obtain ⟨hL1, hL2⟩ := prod_pair_midpoint_and_odd_diff_tscm Gp_i Gm_i G0_i Ap Am A0
  obtain ⟨_, hR2⟩ := prod_pair_midpoint_and_odd_diff_tscm
    (Gp_i * Ap) (Gm_i * Am) (G0_i * A0) Gp.1 Gm.1 G0.1
  rw [hR2]
  set dL1 := (1 / 2 : ℝ) • (Gp_i * Ap - Gm_i * Am)
  set dL2 := (1 / 2 : ℝ) • (Gp_i * Ap + Gm_i * Am) - G0_i * A0
  set S_P := rP + B1P + B2P
  have hSP_nn : 0 ≤ S_P := by dsimp only [S_P]; linarith
  have hdL1_le : frobNorm dL1 ≤ 2 * B1P + 2 * B1G * S_P := by
    rw [hL1]
    have p1 : frobNorm ((G0_i + dGi2) * dA1) ≤ 2 * B1P := by
      rw [Matrix.add_mul]
      have h1 := frobNorm_add_le (G0_i * dA1) (dGi2 * dA1)
      rw [frobNorm_unitary_mul_left G0⁻¹ dA1] at h1
      have h2 := (frobNorm_mul_le dGi2 dA1).trans
        (mul_le_mul (hdGi2_le.trans hB2G1) hdA1_le (frobNorm_nonneg _) zero_le_one)
      linarith only [h1, h2, hdA1_le]
    have p2 : frobNorm (dGi1 * (A0 + dA2)) ≤ 2 * B1G * S_P := by
      have hn : frobNorm (A0 + dA2) ≤ 2 * S_P := by
        have h := frobNorm_add_le A0 dA2; dsimp only [S_P]
        linarith only [h, hP0, hdA2_le, hrP_nn, hB1P_nn, hB2P_nn]
      exact (frobNorm_mul_le dGi1 (A0 + dA2)).trans
        ((mul_le_mul hdGi1_le hn (frobNorm_nonneg _) hB1G_nn).trans_eq (by ring))
    exact (frobNorm_add_le _ _).trans (add_le_add p1 p2)
  have hdL2_le : frobNorm dL2 ≤ B2P + B1G * B1P + 2 * B2G * S_P := by
    rw [hL2]
    have q1 : frobNorm (dGi2 * A0) ≤ B2G * S_P :=
      (frobNorm_mul_le dGi2 A0).trans
        (mul_le_mul hdGi2_le (by dsimp only [S_P]; linarith only [hP0, hB1P_nn, hB2P_nn])
          (frobNorm_nonneg _) hB2G_nn)
    have q2 : frobNorm (G0_i * dA2) ≤ B2P := by
      rw [frobNorm_unitary_mul_left G0⁻¹ dA2]; exact hdA2_le
    have q3 : frobNorm (dGi2 * dA2) ≤ B2G * S_P :=
      (frobNorm_mul_le dGi2 dA2).trans
        (mul_le_mul hdGi2_le (by dsimp only [S_P]; linarith only [hdA2_le, hrP_nn, hB1P_nn])
          (frobNorm_nonneg _) hB2G_nn)
    have q4 : frobNorm (dGi1 * dA1) ≤ B1G * B1P :=
      (frobNorm_mul_le dGi1 dA1).trans
        (mul_le_mul hdGi1_le hdA1_le (frobNorm_nonneg _) hB1G_nn)
    have u1 := frobNorm_add_le (dGi2 * A0 + G0_i * dA2 + dGi2 * dA2) (dGi1 * dA1)
    have u2 := frobNorm_add_le (dGi2 * A0 + G0_i * dA2) (dGi2 * dA2)
    have u3 := frobNorm_add_le (dGi2 * A0) (G0_i * dA2)
    linarith only [u1, u2, u3, q1, q2, q3, q4]
  have r1 : frobNorm (dL2 * G0.1) ≤ B2P + B1G * B1P + 2 * B2G * S_P := by
    rw [frobNorm_unitary_mul_right dL2 G0]; exact hdL2_le
  have r2 : frobNorm ((G0_i * A0) * dG2) ≤ B2G * S_P := by
    rw [Matrix.mul_assoc, frobNorm_unitary_mul_left G0⁻¹ (A0 * dG2)]
    exact (frobNorm_mul_le A0 dG2).trans
      ((mul_le_mul (by dsimp only [S_P]; linarith only [hP0, hB1P_nn, hB2P_nn]) hG2
        (frobNorm_nonneg _) hSP_nn).trans_eq (by ring))
  have r3 : frobNorm (dL2 * dG2) ≤ B2P + B1G * B1P + 2 * B2G * S_P :=
    (frobNorm_mul_le dL2 dG2).trans
      ((mul_le_mul hdL2_le (hG2.trans hB2G1) (frobNorm_nonneg _)
        (add_nonneg (add_nonneg hB2P_nn (mul_nonneg hB1G_nn hB1P_nn))
          (mul_nonneg (mul_nonneg zero_le_two hB2G_nn) hSP_nn))).trans_eq (mul_one _))
  have r4 : frobNorm (dL1 * dG1) ≤ 2 * B1G * B1P + 2 * B1G ^ 2 * S_P :=
    (frobNorm_mul_le dL1 dG1).trans
      ((mul_le_mul hdL1_le hG1 (frobNorm_nonneg _)
        (add_nonneg (mul_nonneg zero_le_two hB1P_nn)
          (mul_nonneg (mul_nonneg zero_le_two hB1G_nn) hSP_nn))).trans_eq (by ring))
  have v1 := frobNorm_add_le
    (dL2 * G0.1 + (G0_i * A0) * dG2 + dL2 * dG2) (dL1 * dG1)
  have v2 := frobNorm_add_le (dL2 * G0.1 + (G0_i * A0) * dG2) (dL2 * dG2)
  have v3 := frobNorm_add_le (dL2 * G0.1) ((G0_i * A0) * dG2)
  dsimp only [S_P] at r1 r2 r3 r4
  linarith only [v1, v2, v3, r1, r2, r3, r4]

private lemma normMidTuple_weaken {d : ℕ}
    {r c0 c1 c2 cz B c0' c1' c2' cz' B' : ℝ}
    {Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ}
    (hr : 0 ≤ r) (hc0 : c0 ≤ c0') (hc1 : c1 ≤ c1') (hc2 : c2 ≤ c2')
    (hcz : cz ≤ cz') (hc1'_nn : 0 ≤ c1') (hc2'_nn : 0 ≤ c2') (hcz'_nn : 0 ≤ cz')
    (hB : B ≤ B') (h : NormMidTuple r c0 c1 c2 cz B Ep Em E0 K) :
    NormMidTuple r c0' c1' c2' cz' B' Ep Em E0 K := by
  rcases h with ⟨hK_sk, hK_le, h0, hd1, Z, hZ_tr, hZ_le, hd2⟩
  have hB_nn : 0 ≤ B := (frobNorm_nonneg K).trans hK_le
  have hB2 : B ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ hB_nn hB 2
  refine ⟨hK_sk, hK_le.trans hB,
    h0.trans (mul_le_mul_of_nonneg_right hc0 hr),
    hd1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hr) hB_nn).trans
      (mul_le_mul_of_nonneg_left hB (mul_nonneg hc1'_nn hr))),
    Z, hZ_tr,
    hZ_le.trans ((mul_le_mul_of_nonneg_right hcz (sq_nonneg B)).trans
      (mul_le_mul_of_nonneg_left hB2 hcz'_nn)),
    hd2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hr)
      (sq_nonneg B)).trans (mul_le_mul_of_nonneg_left hB2 (mul_nonneg hc2'_nn hr)))⟩

private lemma midpointBounded_weaken {d : ℕ}
    {r0 B1 B2 r0' B1' B2' : ℝ} {Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ}
    (hr : r0 ≤ r0') (h1 : B1 ≤ B1') (h2 : B2 ≤ B2')
    (h : MidpointBounded r0 B1 B2 Mp Mm M0) :
    MidpointBounded r0' B1' B2' Mp Mm M0 :=
  ⟨h.1.trans hr, h.2.1.trans h1, h.2.2.trans h2⟩

private lemma prod_pair_d2_norm_le {d : ℕ}
    {r c0 c1 c2 cz BP BQ : ℝ}
    {Pp Pm P0 KP ZP Qp Qm Q0 KQ ZQ : Matrix (Fin d) (Fin d) ℂ}
    (hr_nn : 0 ≤ r) (hr1 : r ≤ 1)
    (hBP_nn : 0 ≤ BP) (hBQ_nn : 0 ≤ BQ) (hBPQ : BP + BQ ≤ r)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hcz : 0 ≤ cz)
    (hcap : (c0 + c1 + c2 + cz) * r ≤ 1)
    (hKP : frobNorm KP ≤ BP) (hP0 : frobNorm (P0 - 1) ≤ c0 * r)
    (hdP1 : frobNorm ((1 / 2 : ℝ) • (Pp - Pm) - KP) ≤ c1 * r * BP)
    (hZP : frobNorm ZP ≤ cz * BP ^ 2)
    (hdP2 : frobNorm ((1 / 2 : ℝ) • (Pp + Pm) - P0 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) ≤
      c2 * r * BP ^ 2)
    (hKQ : frobNorm KQ ≤ BQ) (hQ0 : frobNorm (Q0 - 1) ≤ c0 * r)
    (hdQ1 : frobNorm ((1 / 2 : ℝ) • (Qp - Qm) - KQ) ≤ c1 * r * BQ)
    (hZQ : frobNorm ZQ ≤ cz * BQ ^ 2)
    (hdQ2 : frobNorm ((1 / 2 : ℝ) • (Qp + Qm) - Q0 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) ≤
      c2 * r * BQ ^ 2) :
    frobNorm ((1 / 2 : ℝ) • (Pp * Qp + Pm * Qm) - P0 * Q0 -
        ((1 / 2 : ℝ) • ((KP + KQ) ^ 2) +
          (ZP + ZQ + (1 / 2 : ℝ) • (KP * KQ - KQ * KP)))) ≤
      (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * (BP + BQ) ^ 2 := by
  obtain ⟨_, hp2⟩ := prod_pair_midpoint_and_odd_diff_tscm Pp Pm P0 Qp Qm Q0
  rw [hp2]
  set dA1 := (1 / 2 : ℝ) • (Pp - Pm)
  set dA2 := (1 / 2 : ℝ) • (Pp + Pm) - P0
  set dB1 := (1 / 2 : ℝ) • (Qp - Qm)
  set dB2 := (1 / 2 : ℝ) • (Qp + Qm) - Q0
  have hc1r : c1 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, hc2, hcz, hcap]
  have hc2r : c2 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, hc2, hcz, hcap]
  have hcz2_nn : 0 ≤ cz + 2 := by linarith only [hcz]
  have hdA1_b : frobNorm dA1 ≤ 2 * BP := by
    have h := frobNorm_add_le (dA1 - KP) KP; rw [sub_add_cancel] at h
    have h1 := mul_le_of_le_one_left hBP_nn hc1r
    linarith only [h, hdP1, hKP, h1]
  have hdB1_b : frobNorm dB1 ≤ 2 * BQ := by
    have h := frobNorm_add_le (dB1 - KQ) KQ; rw [sub_add_cancel] at h
    have h1 := mul_le_of_le_one_left hBQ_nn hc1r
    linarith only [h, hdQ1, hKQ, h1]
  have hKP2 : frobNorm ((1 / 2 : ℝ) • (KP ^ 2)) ≤ BP ^ 2 := by
    rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KP KP).trans
      (mul_le_mul hKP hKP (frobNorm_nonneg _) hBP_nn)).trans_eq (sq BP).symm
    have hnn := frobNorm_nonneg (KP * KP)
    linarith only [hm, hnn]
  have hKQ2 : frobNorm ((1 / 2 : ℝ) • (KQ ^ 2)) ≤ BQ ^ 2 := by
    rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KQ KQ).trans
      (mul_le_mul hKQ hKQ (frobNorm_nonneg _) hBQ_nn)).trans_eq (sq BQ).symm
    have hnn := frobNorm_nonneg (KQ * KQ)
    linarith only [hm, hnn]
  have hdA2_b : frobNorm dA2 ≤ (cz + 2) * BP ^ 2 := by
    have h1 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP))
      ((1 / 2 : ℝ) • (KP ^ 2) + ZP)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KP ^ 2)) ZP
    have h3 := mul_le_of_le_one_left (sq_nonneg BP) hc2r
    linarith only [h1, h2, hdP2, hKP2, hZP, h3]
  have hdB2_b : frobNorm dB2 ≤ (cz + 2) * BQ ^ 2 := by
    have h1 := frobNorm_add_le (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))
      ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KQ ^ 2)) ZQ
    have h3 := mul_le_of_le_one_left (sq_nonneg BQ) hc2r
    linarith only [h1, h2, hdQ2, hKQ2, hZQ, h3]
  have hdA2_r : frobNorm dA2 ≤ (cz + 2) * r := by
    have hBPr : BP ≤ r := by linarith only [hBQ_nn, hBPQ]
    have hBP1 : BP ≤ 1 := hBPr.trans hr1
    have hsq : BP ^ 2 ≤ r := by
      calc BP ^ 2 = BP * BP := sq BP
        _ ≤ 1 * r := mul_le_mul hBP1 hBPr hBP_nn zero_le_one
        _ = r := one_mul r
    exact hdA2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hq_id : (1 / 2 : ℝ) • ((KP + KQ) ^ 2) +
        (ZP + ZQ + (1 / 2 : ℝ) • (KP * KQ - KQ * KP)) =
      ((1 / 2 : ℝ) • (KP ^ 2) + ZP) + ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ) + KP * KQ := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hq_id]
  have hid : dA2 * Q0 + P0 * dB2 + dA2 * dB2 + dA1 * dB1 -
        (((1 / 2 : ℝ) • (KP ^ 2) + ZP) + ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ) + KP * KQ) =
      (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KP) * dB1 + KP * (dB1 - KQ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  rw [hid]
  set B2s := (BP + BQ) ^ 2
  have hB2_le : BQ ^ 2 ≤ B2s := by dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn]
  have hAB_le : BP * BQ ≤ B2s := by
    dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn, sq_nonneg BP, sq_nonneg BQ]
  have hsum_sq : BP ^ 2 + BQ ^ 2 ≤ B2s := by dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn]
  have s13 : frobNorm (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) +
      frobNorm (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) ≤ c2 * r * B2s := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg hc2 hr_nn)
    linarith only [hdP2, hdQ2, hm]
  have s2 : frobNorm (dA2 * (Q0 - 1)) ≤ (cz + 2) * c0 * r * BP ^ 2 :=
    ((frobNorm_mul_le _ _).trans
      (mul_le_mul hdA2_b hQ0 (frobNorm_nonneg _)
        (mul_nonneg hcz2_nn (sq_nonneg BP)))).trans_eq (by ring)
  have s4 : frobNorm ((P0 - 1) * dB2) ≤ (cz + 2) * c0 * r * BQ ^ 2 :=
    ((frobNorm_mul_le _ _).trans
      (mul_le_mul hP0 hdB2_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
  have s24 : frobNorm (dA2 * (Q0 - 1)) + frobNorm ((P0 - 1) * dB2) ≤
      (cz + 2) * c0 * r * B2s := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg (mul_nonneg hcz2_nn hc0) hr_nn)
    linarith only [s2, s4, hm]
  have s5 : frobNorm (dA2 * dB2) ≤ (cz + 2) ^ 2 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hdA2_r hdB2_b (frobNorm_nonneg _)
        (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hB2_le (mul_nonneg (sq_nonneg (cz + 2)) hr_nn))
  have s6 : frobNorm ((dA1 - KP) * dB1) ≤ 2 * c1 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hdP1 hdB1_b (frobNorm_nonneg _)
        (mul_nonneg (mul_nonneg hc1 hr_nn) hBP_nn))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg (mul_nonneg zero_le_two hc1) hr_nn))
  have s7 : frobNorm (KP * (dB1 - KQ)) ≤ c1 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hKP hdQ1 (frobNorm_nonneg _) hBP_nn)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg hc1 hr_nn))
  have v1 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 +
      dA2 * dB2 + (dA1 - KP) * dB1) (KP * (dB1 - KQ))
  have v2 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 + dA2 * dB2)
    ((dA1 - KP) * dB1)
  have v3 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2) (dA2 * dB2)
  have v4 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))) ((P0 - 1) * dB2)
  have v5 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1))
    (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))
  have v6 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) (dA2 * (Q0 - 1))
  have halg : (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * B2s =
      c2 * r * B2s + (cz + 2) * c0 * r * B2s + (cz + 2) ^ 2 * r * B2s +
        2 * c1 * r * B2s + c1 * r * B2s := by ring
  rw [halg]
  linarith only [v1, v2, v3, v4, v5, v6, s13, s24, s5, s6, s7]

/-- Sharp 4-factor `MidpointBounded` bound for an oriented plaquette `(E1 * E2) * (E3 * E4) * P_bg`
    whose 2nd and 4th factors are intra-cell transverse rails: exploits the cancellation
    `[K1 + K2, K3 + K4] = [K1 + K2, C_K]` (`C_K = K1 + K2 + K3 + K4`) so `B2` contains **zero**
    unpaired `‖K1‖²` or `‖K3‖²` exit-exit commutator term! -/
private lemma four_factor_rails_midpointBounded {d : ℕ}
    {r r_loop B1 B2 B3 B4 : ℝ}
    {Ep1 Em1 E01 K1 Ep2 Em2 E02 K2 Ep3 Em3 E03 K3 Ep4 Em4 E04 K4 : Matrix (Fin d) (Fin d) ℂ}
    (P_bg : unitaryGroup (Fin d) ℂ)
    (hr_nn : 0 ≤ r) (hr_small : 400 * r ≤ 1)
    (hB_sum : B1 + B2 + B3 + B4 ≤ r)
    (hP_bg : frobNorm (P_bg.1 - 1) ≤ 2 * r_loop)
    (h1 : NormMidTuple r 2 22 94 0 B1 Ep1 Em1 E01 K1)
    (h2 : NormMidTuple r 2 22 94 0 B2 Ep2 Em2 E02 K2)
    (h3 : NormMidTuple r 2 22 94 0 B3 Ep3 Em3 E03 K3)
    (h4 : NormMidTuple r 2 22 94 0 B4 Ep4 Em4 E04 K4) :
    let B := B1 + B2 + B3 + B4
    let C_K := (K1 + K2) + (K3 + K4)
    NormMidTuple r 18 48 285 2 B
      (((Ep1 * Ep2) * (Ep3 * Ep4))) (((Em1 * Em2) * (Em3 * Em4)))
      (((E01 * E02) * (E03 * E04))) C_K ∧
    MidpointBounded (18 * r + 2 * r_loop) (frobNorm C_K + 48 * r * B)
      ((1 / 2 : ℝ) * frobNorm C_K ^ 2 + B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) +
        285 * r * B ^ 2)
      ((((Ep1 * Ep2) * (Ep3 * Ep4)) * P_bg.1))
      ((((Em1 * Em2) * (Em3 * Em4)) * P_bg.1))
      ((((E01 * E02) * (E03 * E04)) * P_bg.1)) := by
  have hB1_nn : 0 ≤ B1 := (frobNorm_nonneg K1).trans h1.2.1
  have hB2_nn : 0 ≤ B2 := (frobNorm_nonneg K2).trans h2.2.1
  have hB3_nn : 0 ≤ B3 := (frobNorm_nonneg K3).trans h3.2.1
  have hB4_nn : 0 ≤ B4 := (frobNorm_nonneg K4).trans h4.2.1
  have hr1 : r ≤ 1 := by linarith only [hr_nn, hr_small]
  have h12 : NormMidTuple r 6 30 168 1 (B1 + B2)
      (Ep1 * Ep2) (Em1 * Em2) (E01 * E02) (K1 + K2) := by
    have h := normMidTuple_mul hr_nn hr1 hB1_nn hB2_nn
      (by linarith only [hB_sum, hB3_nn, hB4_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h1 h2
    norm_num at h; exact h
  have h34 : NormMidTuple r 6 30 168 1 (B3 + B4)
      (Ep3 * Ep4) (Em3 * Em4) (E03 * E04) (K3 + K4) := by
    have h := normMidTuple_mul hr_nn hr1 hB3_nn hB4_nn
      (by linarith only [hB_sum, hB1_nn, hB2_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h3 h4
    norm_num at h; exact h
  have h1234 : NormMidTuple r 18 48 285 2 ((B1 + B2) + (B3 + B4))
      ((Ep1 * Ep2) * (Ep3 * Ep4)) ((Em1 * Em2) * (Em3 * Em4))
      ((E01 * E02) * (E03 * E04)) ((K1 + K2) + (K3 + K4)) := by
    have h := normMidTuple_mul hr_nn hr1 (add_nonneg hB1_nn hB2_nn) (add_nonneg hB3_nn hB4_nn)
      (by linarith only [hB_sum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h12 h34
    norm_num at h; exact h
  have hB_eq : (B1 + B2) + (B3 + B4) = B1 + B2 + B3 + B4 := by ring
  rw [hB_eq] at h1234
  refine ⟨h1234, ?_⟩
  set B := B1 + B2 + B3 + B4
  set C_K := (K1 + K2) + (K3 + K4)
  set Ep := (Ep1 * Ep2) * (Ep3 * Ep4)
  set Em := (Em1 * Em2) * (Em3 * Em4)
  set E0 := (E01 * E02) * (E03 * E04)
  have hm0 : frobNorm (E0 * P_bg.1 - 1) ≤ 18 * r + 2 * r_loop := by
    have hid : E0 * P_bg.1 - 1 = (E0 - 1) * P_bg.1 + (P_bg.1 - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have ht := frobNorm_add_le ((E0 - 1) * P_bg.1) (P_bg.1 - 1)
    rw [frobNorm_unitary_mul_right (E0 - 1) P_bg] at ht
    have he0 := h1234.2.2.1
    linarith only [ht, he0, hP_bg]
  have hm1 : frobNorm ((1 / 2 : ℝ) • (Ep * P_bg.1 - Em * P_bg.1)) ≤
      frobNorm C_K + 48 * r * B := by
    have hid : (1 / 2 : ℝ) • (Ep * P_bg.1 - Em * P_bg.1) =
        ((1 / 2 : ℝ) • (Ep - Em)) * P_bg.1 := by
      rw [← Matrix.sub_mul, Matrix.smul_mul]
    rw [hid, frobNorm_unitary_mul_right _ P_bg]
    have ht := frobNorm_add_le ((1 / 2 : ℝ) • (Ep - Em) - C_K) C_K
    rw [sub_add_cancel] at ht
    have hd1 := h1234.2.2.2.1
    linarith only [ht, hd1]
  rcases h1 with ⟨_, hK1_le, hE01, hd11, Z1, _, hZ1_le, hd21⟩
  rcases h2 with ⟨_, hK2_le, hE02, hd12, Z2, _, hZ2_le, hd22⟩
  rcases h3 with ⟨_, hK3_le, hE03, hd13, Z3, _, hZ3_le, hd23⟩
  rcases h4 with ⟨_, hK4_le, hE04, hd14, Z4, _, hZ4_le, hd24⟩
  have hZ0 : ∀ {Z : Matrix (Fin d) (Fin d) ℂ} {Bv : ℝ},
      frobNorm Z ≤ 0 * Bv ^ 2 → Z = 0 := fun {Z Bv} h ↦ by
    rw [zero_mul, frobNorm_eq_frob] at h
    exact norm_le_zero_iff.mp h
  rw [hZ0 hZ1_le, add_zero] at hd21
  rw [hZ0 hZ2_le, add_zero] at hd22
  rw [hZ0 hZ3_le, add_zero] at hd23
  rw [hZ0 hZ4_le, add_zero] at hd24
  set ZA := (1 / 2 : ℝ) • (K1 * K2 - K2 * K1)
  have hZA_norm : frobNorm ZA ≤ 2 * B1 * B2 := by
    dsimp only [ZA]
    rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs := frobNorm_sub_le (K1 * K2) (K2 * K1)
    have m1 := (frobNorm_mul_le K1 K2).trans
      (mul_le_mul hK1_le hK2_le (frobNorm_nonneg _) hB1_nn)
    have m2 : frobNorm (K2 * K1) ≤ B1 * B2 :=
      ((frobNorm_mul_le K2 K1).trans
        (mul_le_mul hK2_le hK1_le (frobNorm_nonneg _) hB2_nn)).trans_eq (mul_comm B2 B1)
    have hprod_nn := mul_nonneg hB1_nn hB2_nn
    linarith only [hs, m1, m2, hprod_nn]
  set ZB := (1 / 2 : ℝ) • (K3 * K4 - K4 * K3)
  have hZB_norm : frobNorm ZB ≤ 2 * B3 * B4 := by
    dsimp only [ZB]
    rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs := frobNorm_sub_le (K3 * K4) (K4 * K3)
    have m1 := (frobNorm_mul_le K3 K4).trans
      (mul_le_mul hK3_le hK4_le (frobNorm_nonneg _) hB3_nn)
    have m2 : frobNorm (K4 * K3) ≤ B3 * B4 :=
      ((frobNorm_mul_le K4 K3).trans
        (mul_le_mul hK4_le hK3_le (frobNorm_nonneg _) hB4_nn)).trans_eq (mul_comm B4 B3)
    have hprod_nn := mul_nonneg hB3_nn hB4_nn
    linarith only [hs, m1, m2, hprod_nn]
  have hd2_A : frobNorm ((1 / 2 : ℝ) • (Ep1 * Ep2 + Em1 * Em2) - E01 * E02 -
      ((1 / 2 : ℝ) • ((K1 + K2) ^ 2) + ZA)) ≤ 168 * r * (B1 + B2) ^ 2 := by
    have h := prod_pair_d2_norm_le (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0) (ZP := 0) (ZQ := 0)
      hr_nn hr1 hB1_nn hB2_nn (by linarith only [hB_sum, hB3_nn, hB4_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      hK1_le hE01 hd11 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd21)
      hK2_le hE02 hd12 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd22)
    have hm0 : (0 : Matrix (Fin d) (Fin d) ℂ) + 0 + ZA = ZA := by rw [add_zero, zero_add]
    have hc_eq : (94 + (0 + 2) * 2 + 3 * 22 + (0 + 2) ^ 2 : ℝ) = 168 := by norm_num
    rw [hm0, hc_eq] at h
    exact h
  have hd2_B : frobNorm ((1 / 2 : ℝ) • (Ep3 * Ep4 + Em3 * Em4) - E03 * E04 -
      ((1 / 2 : ℝ) • ((K3 + K4) ^ 2) + ZB)) ≤ 168 * r * (B3 + B4) ^ 2 := by
    have h := prod_pair_d2_norm_le (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0) (ZP := 0) (ZQ := 0)
      hr_nn hr1 hB3_nn hB4_nn (by linarith only [hB_sum, hB1_nn, hB2_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      hK3_le hE03 hd13 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd23)
      hK4_le hE04 hd14 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd24)
    have hm0 : (0 : Matrix (Fin d) (Fin d) ℂ) + 0 + ZB = ZB := by rw [add_zero, zero_add]
    have hc_eq : (94 + (0 + 2) * 2 + 3 * 22 + (0 + 2) ^ 2 : ℝ) = 168 := by norm_num
    rw [hm0, hc_eq] at h
    exact h
  set Z_tot := ZA + ZB + (1 / 2 : ℝ) • ((K1 + K2) * (K3 + K4) - (K3 + K4) * (K1 + K2))
  have hZA_le_sq : frobNorm ZA ≤ 1 * (B1 + B2) ^ 2 := by
    nlinarith only [hZA_norm, sq_nonneg (B1 - B2)]
  have hZB_le_sq : frobNorm ZB ≤ 1 * (B3 + B4) ^ 2 := by
    nlinarith only [hZB_norm, sq_nonneg (B3 - B4)]
  have hd2_tot : frobNorm ((1 / 2 : ℝ) • (Ep + Em) - E0 -
      ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot)) ≤ 285 * r * B ^ 2 := by
    have h := prod_pair_d2_norm_le (c0 := 6) (c1 := 30) (c2 := 168) (cz := 1) (ZP := ZA) (ZQ := ZB)
      hr_nn hr1 (add_nonneg hB1_nn hB2_nn) (add_nonneg hB3_nn hB4_nn) (by linarith only [hB_sum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      h12.2.1 h12.2.2.1 h12.2.2.2.1 hZA_le_sq hd2_A
      h34.2.1 h34.2.2.1 h34.2.2.2.1 hZB_le_sq hd2_B
    simpa only [hB_eq,
      show (168 + (1 + 2) * 6 + 3 * 30 + (1 + 2) ^ 2 : ℝ) = 285 by norm_num] using h
  have hcomm_CK : (K1 + K2) * (K3 + K4) - (K3 + K4) * (K1 + K2) =
      (K1 + K2) * C_K - C_K * (K1 + K2) := by
    dsimp only [C_K]
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  have hZ_tot_norm : frobNorm Z_tot ≤ B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) := by
    dsimp only [Z_tot]
    rw [hcomm_CK]
    have hc_le : frobNorm ((1 / 2 : ℝ) • ((K1 + K2) * C_K - C_K * (K1 + K2))) ≤
        2 * (B1 + B2) * frobNorm C_K := by
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le ((K1 + K2) * C_K) (C_K * (K1 + K2))
      have h12_k := h12.2.1
      have m1 := (frobNorm_mul_le (K1 + K2) C_K).trans
        (mul_le_mul_of_nonneg_right h12_k (frobNorm_nonneg C_K))
      have m2 : frobNorm (C_K * (K1 + K2)) ≤ (B1 + B2) * frobNorm C_K :=
        ((frobNorm_mul_le C_K (K1 + K2)).trans
          (mul_le_mul_of_nonneg_left h12_k (frobNorm_nonneg C_K))).trans_eq (mul_comm _ _)
      have hprod_nn := mul_nonneg (add_nonneg hB1_nn hB2_nn) (frobNorm_nonneg C_K)
      linarith only [hs, m1, m2, hprod_nn]
    have t1 := frobNorm_add_le (ZA + ZB) ((1 / 2 : ℝ) • ((K1 + K2) * C_K - C_K * (K1 + K2)))
    have t2 := frobNorm_add_le ZA ZB
    have hCK_nn := frobNorm_nonneg C_K
    dsimp only [B]
    nlinarith only [t1, t2, hZA_norm, hZB_norm, hc_le, hB1_nn, hB2_nn, hB3_nn, hB4_nn, hCK_nn]
  have hm2 : frobNorm ((1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1) ≤
      (1 / 2 : ℝ) * frobNorm C_K ^ 2 + B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) +
        285 * r * B ^ 2 := by
    have hid : (1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1 =
        ((1 / 2 : ℝ) • (Ep + Em) - E0) * P_bg.1 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
    rw [hid, frobNorm_unitary_mul_right _ P_bg]
    have hCK2_le : frobNorm ((1 / 2 : ℝ) • (C_K ^ 2)) ≤ (1 / 2 : ℝ) * frobNorm C_K ^ 2 := by
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        sq C_K, sq (frobNorm C_K)]
      exact mul_le_mul_of_nonneg_left (frobNorm_mul_le C_K C_K) (by norm_num)
    have u1 := frobNorm_add_le
      ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot))
      ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot)
    rw [sub_add_cancel] at u1
    have u2 := frobNorm_add_le ((1 / 2 : ℝ) • (C_K ^ 2)) Z_tot
    linarith only [u1, u2, hd2_tot, hCK2_le, hZ_tot_norm]
  exact ⟨hm0, hm1, hm2⟩

/-- Elementary AM-GM Cauchy–Schwarz log-convexity inequality on any compact probability space:
    if `A0(w) - (Ap(w) + Am(w)) / 2 ≤ M` for all `w`, then
    `(log ∫ exp(Ap) + log ∫ exp(Am)) / 2 - log ∫ exp(A0) ≥ -M`. -/
private lemma log_prob_integral_midpoint_ge_neg_sup
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Ap Am A0 : Ω → ℝ} {M : ℝ}
    (hAp_c : Continuous Ap) (hAm_c : Continuous Am) (hA0_c : Continuous A0)
    (hpt : ∀ w : Ω, A0 w - (Ap w + Am w) / 2 ≤ M) :
    (Real.log (∫ w : Ω, Real.exp (Ap w) ∂μ) +
        Real.log (∫ w : Ω, Real.exp (Am w) ∂μ)) / 2 -
      Real.log (∫ w : Ω, Real.exp (A0 w) ∂μ) ≥ -M := by
  have hint : ∀ {g : Ω → ℝ}, Continuous g → Integrable (fun w ↦ Real.exp (g w)) μ :=
    fun {g} hg ↦ (Real.continuous_exp.comp hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set Ip := ∫ w : Ω, Real.exp (Ap w) ∂μ
  set Im := ∫ w : Ω, Real.exp (Am w) ∂μ
  set I0 := ∫ w : Ω, Real.exp (A0 w) ∂μ
  have hIp : 0 < Ip := integral_exp_pos (hint hAp_c)
  have hIm : 0 < Im := integral_exp_pos (hint hAm_c)
  have hI0 : 0 < I0 := integral_exp_pos (hint hA0_c)
  set c : ℝ := Real.sqrt (Im / Ip)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hIm hIp)
  have hc_sq : c ^ 2 = Im / Ip := Real.sq_sqrt (div_nonneg hIm.le hIp.le)
  have hgm_int : Integrable (fun w : Ω ↦ Real.exp ((Ap w + Am w) / 2)) μ :=
    hint ((hAp_c.add hAm_c).div_const 2)
  have hcs_pt : ∀ w : Ω,
      Real.exp ((Ap w + Am w) / 2) ≤
        (c / 2) * Real.exp (Ap w) + (1 / (2 * c)) * Real.exp (Am w) := fun w ↦ by
    set fp := Real.exp (Ap w / 2)
    set fm := Real.exp (Am w / 2)
    have hprod : Real.exp ((Ap w + Am w) / 2) = fp * fm := by
      dsimp only [fp, fm]; rw [← Real.exp_add]; congr 1; ring
    have hfp2 : Real.exp (Ap w) = fp ^ 2 := by
      dsimp only [fp]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hfm2 : Real.exp (Am w) = fm ^ 2 := by
      dsimp only [fm]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hprod, hfp2, hfm2]
    have hsq_nn : 0 ≤ (c * fp - fm) ^ 2 := sq_nonneg _
    have hdiv := div_nonneg hsq_nn (mul_pos zero_lt_two hc_pos).le
    have halg : ((c * fp - fm) ^ 2) / (2 * c) =
        (c / 2) * fp ^ 2 + (1 / (2 * c)) * fm ^ 2 - fp * fm := by
      field_simp [hc_pos.ne']; ring
    linarith
  have hrhs_int : Integrable
      (fun w : Ω ↦ (c / 2) * Real.exp (Ap w) + (1 / (2 * c)) * Real.exp (Am w)) μ :=
    ((hint hAp_c).const_mul (c / 2)).add ((hint hAm_c).const_mul (1 / (2 * c)))
  have hcs_int := integral_mono hgm_int hrhs_int hcs_pt
  rw [integral_add ((hint hAp_c).const_mul _) ((hint hAm_c).const_mul _),
    integral_const_mul, integral_const_mul] at hcs_int
  have hgm_eval : (c / 2) * Ip + (1 / (2 * c)) * Im = Real.sqrt (Ip * Im) := by
    have h1 : (c / 2) * Ip + (1 / (2 * c)) * Im = ((c ^ 2 * Ip + Im) / (2 * c)) := by
      field_simp [hc_pos.ne']
    rw [h1, hc_sq]
    have h2 : (Im / Ip * Ip + Im) / (2 * c) = Im / c := by
      field_simp [hIp.ne', hc_pos.ne']; ring
    rw [h2]
    have hsq_eq : (Im / c) ^ 2 = Ip * Im := by
      rw [div_pow, hc_sq]; field_simp [hIp.ne', hIm.ne']
    rw [← hsq_eq, Real.sqrt_sq (div_pos hIm hc_pos).le]
  rw [hgm_eval] at hcs_int
  have hI0_le : I0 ≤ Real.exp M * Real.sqrt (Ip * Im) := by
    have hpt0 : ∀ w : Ω, Real.exp (A0 w) ≤ Real.exp M * Real.exp ((Ap w + Am w) / 2) :=
      fun w ↦ by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hpt w])
    exact (integral_mono (hint hA0_c) (hgm_int.const_mul (Real.exp M)) hpt0).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcs_int (Real.exp_pos M).le)
  have hlog_le := Real.log_le_log hI0 hI0_le
  rw [Real.log_mul (Real.exp_pos M).ne' (Real.sqrt_pos.mpr (mul_pos hIp hIm)).ne',
    Real.log_exp, Real.log_sqrt (mul_pos hIp hIm).le,
    Real.log_mul hIp.ne' hIm.ne'] at hlog_le
  linarith

end PrefixConjAndLassoBounds

section CovariantPlaqAndStapledNorm

private lemma extendTreeOne_mem_tree_tscm {G_grp : Type*} [One G_grp]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G_grp) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    extendTreeOne W e = 1 := by
  unfold extendTreeOne
  rw [dite_eq_right (not_not.mpr he)]

private def pqPairOfNe_tscm {μ ν : Fin 4} (hne : μ ≠ ν) :
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private lemma shiftSite4D_blockSite4D_false_tscm {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ =
      blockSite4D (Nf := Nf) x (Function.update ξ μ true) := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, hρ]

private lemma shift2_dblSite4D_tscm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    let s : ℕ := (x ν).val + 1
    have hval_add : (x ν + 1).val = s % Nc ν := by
      rcases eq_or_ne (Nc ν) 1 with h1 | hne1
      · have hx10 : (x ν + 1).val = 0 := by
          have := ZMod.val_lt (x ν + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
        have : Fact (1 < Nc ν) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ν + Nc ν * (s / Nc ν) = s := Nat.mod_add_div s (Nc ν)
    have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
      rw [hNf ν]
      have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) =
          2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private lemma shiftSite4D_blockSite4D_true_tscm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) (Function.update ξ μ false) := by
  let ξ0 := Function.update ξ μ false
  have h0 : ξ0 μ = false := Function.update_self μ false ξ
  have hup : Function.update ξ0 μ true = ξ := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp [ξ0, hξ]
    · simp [ξ0, h]
  have h1 : blockSite4D (Nf := Nf) x ξ = shiftSite4D (blockSite4D (Nf := Nf) x ξ0) μ := by
    rw [shiftSite4D_blockSite4D_false_tscm x h0, hup]
  rw [h1]
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add, shift2_dblSite4D_tscm hNf x μ]

private lemma condStepSite_blockSite4D_false_tscm {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    congr 1; funext ρ
    by_cases h : ρ = ν
    · subst h; simp
    · simp [h]
  · simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_tscm x (hb rfl)

private lemma condStepSite_four_from_dbl_tscm {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite
      (condStepSite
        (condStepSite
          (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)))
      (σ 3) (η (σ 3)) = blockSite4D (Nf := Nf) x η := by
  have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
    cases b
    · simp [condStepSite, boolStep]
    · funext ρ
      by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · simp [condStepSite, shiftSite4D, Function.update_of_ne h, Pi.single_eq_of_ne h]
  simp only [hstep]
  have hsum : (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
    rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
    funext ρ
    simp only [Finset.sum_apply, fineOffset]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
    · intro h; exact absurd (Finset.mem_univ ρ) h
  rw [Fin.sum_univ_four] at hsum
  unfold blockSite4D
  rw [← hsum]; abel

private lemma mem_blockPlaqFinset_tscm {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ((blockSite4D (Nf := Nf) x ξ, pq) : Plaquette4D Nf) ∈ blockPlaqFinset hNf x := by
  unfold blockPlaqFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← heq, Equiv.symm_apply_apply]

private lemma mem_blockLinkFinset_tscm {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    ((blockSite4D (Nf := Nf) x ξ, μ) : Link4D Nf) ∈ blockLinkFinset hNf x := by
  unfold blockLinkFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← heq, Equiv.symm_apply_apply]

/-- Prefix-conjugated covariant oriented plaquette curl of a Lie-algebra matrix fluctuation `Hf`
    around any unitary link background `V_u : Link4D Nf → unitaryGroup (Fin d) ℂ`. -/
private def covOrientedCurl {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  let e1 : Link4D Nf := (y, μ)
  let e2 : Link4D Nf := (shiftSite4D y μ, ν)
  let e3 : Link4D Nf := (shiftSite4D y ν, μ)
  let e4 : Link4D Nf := (y, ν)
  let P1 : unitaryGroup (Fin d) ℂ := 1 * V_u e1
  let P2 : unitaryGroup (Fin d) ℂ := P1 * V_u e2
  let P3 : unitaryGroup (Fin d) ℂ := P2 * (V_u e3)⁻¹
  (P1.1 * Hf e1 * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
      P2.1 * Hf e2 * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
    (P2.1 * (-Hf e3) * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) +
      P3.1 * (-Hf e4) * ((P3⁻¹ : unitaryGroup (Fin d) ℂ).1))

/-- Canonical-orientation covariant plaquette curl on `Plaquette4D Nf`. -/
private def covPlaqCurl {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D Nf) : Matrix (Fin d) (Fin d) ℂ :=
  covOrientedCurl V_u Hf p.1 p.2.1.1 p.2.1.2

private lemma frobNorm_covOrientedCurl_eq_tscm {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) {μ ν : Fin 4} (hne : μ ≠ ν) :
    frobNorm (covOrientedCurl V_u Hf y μ ν) =
      frobNorm (covPlaqCurl V_u Hf (y, pqPairOfNe_tscm hne)) := by
  unfold pqPairOfNe_tscm
  by_cases h : μ < ν
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]
    unfold covPlaqCurl covOrientedCurl
    dsimp only
    set V1 := V_u (y, μ)
    set V2 := V_u (shiftSite4D y μ, ν)
    set V3 := V_u (shiftSite4D y ν, μ)
    set V4 := V_u (y, ν)
    set Q : unitaryGroup (Fin d) ℂ := V4 * V3 * V2⁻¹ * V1⁻¹
    have hconj_mul : ∀ (g u : unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ),
        g.1 * (u.1 * A * ((u⁻¹ : unitaryGroup (Fin d) ℂ).1)) *
          ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) =
        (g * u).1 * A * (((g * u)⁻¹ : unitaryGroup (Fin d) ℂ).1) := fun g u A ↦ by
      have hi : ((g * u)⁻¹ : unitaryGroup (Fin d) ℂ).1 =
          ((u⁻¹ : unitaryGroup (Fin d) ℂ).1) * ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) :=
        congrArg Subtype.val (_root_.mul_inv_rev g u)
      rw [hi]; simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    have g1 : Q * (1 * V1) = ((1 * V4) * V3) * V2⁻¹ := by dsimp only [Q]; group
    have g2 : Q * ((1 * V1) * V2) = (1 * V4) * V3 := by dsimp only [Q]; group
    have g3 : Q * (((1 * V1) * V2) * V3⁻¹) = 1 * V4 := by dsimp only [Q]; group
    set L_mat := ((1 * V1).1 * Hf (y, μ) * (((1 * V1)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((1 * V1) * V2).1 * Hf (shiftSite4D y μ, ν) *
          ((((1 * V1) * V2)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
      (((1 * V1) * V2).1 * (-Hf (shiftSite4D y ν, μ)) *
          ((((1 * V1) * V2)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (((1 * V1) * V2) * V3⁻¹).1 * (-Hf (y, ν)) *
          (((((1 * V1) * V2) * V3⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
    set R_mat := ((1 * V4).1 * Hf (y, ν) * (((1 * V4)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((1 * V4) * V3).1 * Hf (shiftSite4D y ν, μ) *
          ((((1 * V4) * V3)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
      (((1 * V4) * V3).1 * (-Hf (shiftSite4D y μ, ν)) *
          ((((1 * V4) * V3)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (((1 * V4) * V3) * V2⁻¹).1 * (-Hf (y, μ)) *
          (((((1 * V4) * V3) * V2⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
    have hrel : R_mat = -(Q.1 * L_mat * ((Q⁻¹ : unitaryGroup (Fin d) ℂ).1)) := by
      dsimp only [L_mat, R_mat]
      simp only [Matrix.mul_add, Matrix.add_mul, hconj_mul, g1, g2, g3,
        Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [hrel, frobNorm_neg, frobNorm_unitary_conj_tscm]

/-- Exact zero-error intra-cell bound for covariant plaquette curls: when both `V_u = 1` and
    `Hf = 0` on `treeLinkFinset`, the `32` intra-cell links (`ξ μ = false`) in cell `x` satisfy
    `∑_{ξ, μ : ξ μ = false} frobNorm (Hf (blockSite4D x ξ, μ)) ^ 2 ≤
      224 * ∑_{q ∈ blockPlaqFinset hNf x} frobNorm (covPlaqCurl V_u Hf q) ^ 2`
    with **zero** `r_plaq` dependence! -/
private lemma intraNonTree_sum_sq_le_covPlaq {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (x : Site4D Nc) :
    (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0) ≤
      224 * (∑ q ∈ blockPlaqFinset hNf x, frobNorm (covPlaqCurl V_u Hf q) ^ 2) := by
  set S_blk : ℝ := ∑ q ∈ blockPlaqFinset hNf x, frobNorm (covPlaqCurl V_u Hf q) ^ 2
  have hS_nn : 0 ≤ S_blk := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set sS : ℝ := Real.sqrt S_blk
  have hsS_sq : sS ^ 2 = S_blk := Real.sq_sqrt hS_nn
  have hstep : ∀ {ξ : Fin 4 → Bool} {μ ν : Fin 4},
      ξ μ = false → μ < ν → (∀ ρ : Fin 4, ν < ρ → ξ ρ = false) →
      let ξ' := Function.update ξ ν false
      (ξ' μ = false ∧ ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false) ∧
      frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ) -
          Hf (blockSite4D (Nf := Nf) x ξ', μ)) ≤ sS := by
    intro ξ μ ν hξμ hμν habove ξ'
    have hne : μ ≠ ν := ne_of_lt hμν
    have hξ'μ : ξ' μ = false := by simp [ξ', hne, hξμ]
    have htail' : ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false := fun ρ hνρ ↦ by
      rcases eq_or_lt_of_le hνρ with rfl | hlt
      · simp [ξ']
      · simp [ξ', ne_of_gt hlt, habove ρ hlt]
    refine ⟨⟨hξ'μ, htail'⟩, ?_⟩
    by_cases hξν : ξ ν = true
    · set q : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ', ⟨(μ, ν), hμν⟩)
      have hq_mem : q ∈ blockPlaqFinset hNf x :=
        mem_blockPlaqFinset_tscm hNf x ξ' ⟨(μ, ν), hμν⟩
      have he4_tr : (blockSite4D (Nf := Nf) x ξ', ν) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
        mem_treeLinkFinset_of_tail_false x htail'
      have hsh_μ : shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ =
          blockSite4D (Nf := Nf) x (Function.update ξ' μ true) :=
        shiftSite4D_blockSite4D_false_tscm x hξ'μ
      have he2_tr : (shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ, ν) ∈
          treeLinkFinset (Nc := Nc) (Nf := Nf) := by
        rw [hsh_μ]
        refine mem_treeLinkFinset_of_tail_false x fun ρ hνρ ↦ ?_
        have hρμ : ρ ≠ μ := ne_of_gt (lt_of_lt_of_le hμν hνρ)
        simp [hρμ, htail' ρ hνρ]
      have hsh_ν : shiftSite4D (blockSite4D (Nf := Nf) x ξ') ν =
          blockSite4D (Nf := Nf) x ξ := by
        rw [shiftSite4D_blockSite4D_false_tscm x (by simp [ξ'])]
        congr 1; funext ρ
        by_cases h : ρ = ν
        · subst h; simp [ξ', hξν]
        · simp [ξ', h]
      have hcurl_eq : frobNorm (covPlaqCurl V_u Hf q) =
          frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ) -
            Hf (blockSite4D (Nf := Nf) x ξ', μ)) := by
        unfold covPlaqCurl covOrientedCurl
        dsimp only [q]
        rw [hV_tr _ he2_tr, hH_tr _ he2_tr, hH_tr _ he4_tr, hsh_ν, mul_one, one_mul]
        set V1 := V_u (blockSite4D (Nf := Nf) x ξ', μ)
        have h0a : V1.1 * (0 : Matrix (Fin d) (Fin d) ℂ) *
            ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) = 0 := by
          rw [Matrix.mul_zero, Matrix.zero_mul]
        have h0b : (V1 * (V_u (blockSite4D (Nf := Nf) x ξ, μ))⁻¹).1 *
            (-0 : Matrix (Fin d) (Fin d) ℂ) *
            (((V1 * (V_u (blockSite4D (Nf := Nf) x ξ, μ))⁻¹)⁻¹ :
              unitaryGroup (Fin d) ℂ).1) = 0 := by
          rw [neg_zero, Matrix.mul_zero, Matrix.zero_mul]
        rw [h0a, h0b, add_zero, add_zero]
        have hsub : V1.1 * Hf (blockSite4D (Nf := Nf) x ξ', μ) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
            V1.1 * (-Hf (blockSite4D (Nf := Nf) x ξ, μ)) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) =
            V1.1 * (-(Hf (blockSite4D (Nf := Nf) x ξ, μ) -
              Hf (blockSite4D (Nf := Nf) x ξ', μ))) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hsub, frobNorm_unitary_conj_tscm, frobNorm_neg]
      rw [← hcurl_eq]
      dsimp only [sS, S_blk]
      exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun p : Plaquette4D Nf ↦ frobNorm (covPlaqCurl V_u Hf p) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hq_mem)
    · have hξν_f : ξ ν = false := Bool.eq_false_iff.mpr hξν
      have hξ'_eq : ξ' = ξ := by
        funext ρ
        by_cases h : ρ = ν
        · subst h; simp only [ξ', Function.update_self, hξν_f]
        · simp only [ξ', Function.update_of_ne h]
      rw [hξ'_eq, sub_self, frobNorm_zero]
      exact Real.sqrt_nonneg S_blk
  have hpt_ξ : ∀ ξ : Fin 4 → Bool,
      (∑ μ : Fin 4,
          if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0) ≤
        14 * S_blk := fun ξ ↦ by
    have h3 : (if ξ 3 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 3)) ^ 2 else 0) =
        0 := by
      by_cases h : ξ 3 = false
      · rw [ite_true_tscm _ h]
        have hz : Hf (blockSite4D (Nf := Nf) x ξ, 3) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · exact h)
        rw [hz, frobNorm_zero, zero_pow two_ne_zero]
      · exact ite_false_tscm _ h _ _
    have h2 : (if ξ 2 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 2)) ^ 2 else 0) ≤
        S_blk := by
      by_cases h : ξ 2 = false
      · rw [ite_true_tscm _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 2) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · exact h3μ
            · exact h3t 3 le_rfl)
        rw [hz, sub_zero] at hb3
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hb3 2).trans_eq hsS_sq
      · rw [ite_false_tscm _ h]; exact hS_nn
    have h1 : (if ξ 1 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 1)) ^ 2 else 0) ≤
        4 * S_blk := by
      by_cases h : ξ 1 = false
      · rw [ite_true_tscm _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        let ξ3 := Function.update ξ 3 false
        obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := hstep (ξ := ξ3) h3μ (ν := 2) (by decide)
          (fun ρ hρ ↦ h3t ρ (by omega))
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ3 2 false), 1) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ
            · exact absurd hρ (by decide)
            · exact h2μ
            · exact h2t 2 le_rfl
            · exact h2t 3 (by decide))
        rw [hz, sub_zero] at hb2
        have hn : frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 1)) ≤ 2 * sS := by
          have ht := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ, 1) - Hf (blockSite4D (Nf := Nf) x ξ3, 1))
            (Hf (blockSite4D (Nf := Nf) x ξ3, 1))
          rw [sub_add_cancel] at ht
          linarith only [ht, hb3, hb2]
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hn 2).trans_eq
          (by rw [mul_pow, hsS_sq]; ring)
      · rw [ite_false_tscm _ h]; exact mul_nonneg (by norm_num) hS_nn
    have h0 : (if ξ 0 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 0)) ^ 2 else 0) ≤
        9 * S_blk := by
      by_cases h : ξ 0 = false
      · rw [ite_true_tscm _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        let ξ3 := Function.update ξ 3 false
        obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := hstep (ξ := ξ3) h3μ (ν := 2) (by decide)
          (fun ρ hρ ↦ h3t ρ (by omega))
        let ξ2 := Function.update ξ3 2 false
        obtain ⟨⟨h1μ, h1t⟩, hb1⟩ := hstep (ξ := ξ2) h2μ (ν := 1) (by decide)
          (fun ρ hρ ↦ h2t ρ (by omega))
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ2 1 false), 0) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ _ ↦ by
            fin_cases ρ
            · exact h1μ
            · exact h1t 1 le_rfl
            · exact h1t 2 (by decide)
            · exact h1t 3 (by decide))
        rw [hz, sub_zero] at hb1
        have hn : frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 0)) ≤ 3 * sS := by
          have t1 := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ, 0) - Hf (blockSite4D (Nf := Nf) x ξ3, 0))
            (Hf (blockSite4D (Nf := Nf) x ξ3, 0))
          rw [sub_add_cancel] at t1
          have t2 := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ3, 0) - Hf (blockSite4D (Nf := Nf) x ξ2, 0))
            (Hf (blockSite4D (Nf := Nf) x ξ2, 0))
          rw [sub_add_cancel] at t2
          linarith only [t1, t2, hb3, hb2, hb1]
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hn 2).trans_eq
          (by rw [mul_pow, hsS_sq]; ring)
      · rw [ite_false_tscm _ h]; exact mul_nonneg (by norm_num) hS_nn
    rw [Fin.sum_univ_four]
    linarith only [h0, h1, h2, h3]
  have hcard16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  calc (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0)
      ≤ ∑ _ξ : Fin 4 → Bool, 14 * S_blk := Finset.sum_le_sum fun ξ _ ↦ hpt_ξ ξ
    _ = 224 * S_blk := by
        simp only [Finset.sum_const, Finset.card_univ, hcard16, nsmul_eq_mul]; ring

private def twoCellPlaqRms {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt ((∑ q ∈ blockPlaqFinset hNf ℓ.1, frobNorm (covPlaqCurl V_u Hf q) ^ 2) +
    (∑ q ∈ blockPlaqFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (covPlaqCurl V_u Hf q) ^ 2))

private def twoCellLinkRms {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt ((∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2) +
    (∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (Hf e) ^ 2))

private lemma twoCellRms_sum_sq_eq {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) :
    (∑ ℓ : Link4D Nc, (twoCellPlaqRms hNf V_u Hf ℓ) ^ 2) =
      8 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2) ∧
    (∑ ℓ : Link4D Nc, (twoCellLinkRms hNf Hf ℓ) ^ 2) =
      8 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
  have hshift_bij : ∀ (μ : Fin 4) (f : Site4D Nc → ℝ),
      (∑ z : Site4D Nc, f (shiftSite4D z μ)) = ∑ z : Site4D Nc, f z := fun μ f ↦ by
    let eqv : Site4D Nc ≃ Site4D Nc :=
      { toFun := fun z ↦ shiftSite4D z μ
        invFun := fun z ↦ Function.update z μ (z μ - 1)
        left_inv := fun z ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun z ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp eqv f
  have hc4 : Fintype.card (Fin 4) = 4 := by decide
  have hplaq_part : (∑ z : Site4D Nc,
        ∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl V_u Hf q) ^ 2) =
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2 := by
    unfold blockPlaqFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ frobNorm (covPlaqCurl V_u Hf p) ^ 2)
  have hlink_part : (∑ z : Site4D Nc,
        ∑ e ∈ blockLinkFinset hNf z, frobNorm (Hf e) ^ 2) =
      ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 := by
    unfold blockLinkFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun e : Link4D Nf ↦ ((blockSiteEquiv hNf).symm e.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun e ↦ frobNorm (Hf e) ^ 2)
  refine ⟨?_, ?_⟩
  · have hpt : ∀ ℓ : Link4D Nc, (twoCellPlaqRms hNf V_u Hf ℓ) ^ 2 =
        (∑ q ∈ blockPlaqFinset hNf ℓ.1, frobNorm (covPlaqCurl V_u Hf q) ^ 2) +
          (∑ q ∈ blockPlaqFinset hNf (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (covPlaqCurl V_u Hf q) ^ 2) := fun ℓ ↦
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hpt]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    simp_rw [Finset.sum_add_distrib,
      hshift_bij _ (fun z ↦ ∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl V_u Hf q) ^ 2),
      hplaq_part]
    simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]
    ring
  · have hpt : ∀ ℓ : Link4D Nc, (twoCellLinkRms hNf Hf ℓ) ^ 2 =
        (∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2) +
          (∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (Hf e) ^ 2) := fun ℓ ↦
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hpt]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    simp_rw [Finset.sum_add_distrib,
      hshift_bij _ (fun z ↦ ∑ e ∈ blockLinkFinset hNf z, frobNorm (Hf e) ^ 2),
      hlink_part]
    simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]
    ring

private lemma blockFibreFields_basic
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    let m := blockFibreLieDim L
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    (∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (x + y) e =
        blockFibreLieField L Nc Nf x e + blockFibreLieField L Nc Nf y e) ∧
    (∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (c • x) e = c • blockFibreLieField L Nc Nf x e) ∧
    (∀ (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      (blockFibreLieField L Nc Nf x e)ᴴ = -blockFibreLieField L Nc Nf x e) ∧
    (∀ (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → blockFibreLieField L Nc Nf x e = 0) ∧
    (∀ (v : Fin (K * m) → ℝ),
      (∑ e : Link4D Nf, frobNorm (blockFibreLieField L Nc Nf v e) ^ 2) =
        ∑ idx : Fin (K * m), (v idx) ^ 2) := by
  intro m K
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent H hCl); omega
  have he_add : ∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (x + y) e =
        blockFibreEuclField L Nc Nf x e + blockFibreEuclField L Nc Nf y e := fun x y e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  have he_smul : ∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (c • x) e =
        c • blockFibreEuclField L Nc Nf x e := fun c x e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  refine ⟨fun x y e ↦ by unfold blockFibreLieField; rw [he_add, map_add]; rfl,
    fun c x e ↦ by unfold blockFibreLieField; rw [he_smul, map_smul]; rfl,
    fun x e ↦ lieTangent_skew (chartToLie H hCl _).2,
    fun x e he ↦ by
      unfold blockFibreLieField blockFibreEuclField
      rw [extendTreeZero_mem_tree _ he, map_zero]; rfl,
    fun v ↦ ?_⟩
  have hpt : ∀ e : Link4D Nf,
      frobNorm (blockFibreLieField L Nc Nf v e) = ‖blockFibreEuclField L Nc Nf v e‖ :=
    fun e ↦ frobNorm_chartToLie H hCl _
  simp_rw [hpt]
  unfold blockFibreEuclField
  rw [sum_norm_sq_extendTreeZero]
  unfold nonTreeVecToEucl
  rw [Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
    (fun k ↦ ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2)]
  have hpt_k : ∀ k : Fin K,
      ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 = ∑ j : Fin m, (coordBlockSlice v k j) ^ 2 :=
    fun k ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (coordBlockSlice v k))
  simp_rw [hpt_k, ← Fintype.sum_prod_type']
  let pairEqv : Fin K × Fin m ≃ Fin (K * m) :=
    { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
        have hk : p.1.1 + 1 ≤ K := p.1.2
        have hj : p.2.1 < m := p.2.2
        have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
        nlinarith⟩
      invFun := fun idx ↦
        (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
         ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
      left_inv := fun ⟨k, j⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt j.2, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
  exact Equiv.sum_comp pairEqv (fun idx ↦ (v idx) ^ 2)

private lemma link_normMidTuple_fwd_inv_opaque {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ)) {Nf : Fin 4 → ℕ}
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (∀ (P : unitaryGroup (Fin d) ℂ) (e : Link4D Nf),
      ∃ Ep Em E0 : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (Up e).1.1 = Ep * (P * V_u e).1 ∧
        P.1 * (Um e).1.1 = Em * (P * V_u e).1 ∧
        P.1 * (U0 e).1.1 = E0 * (P * V_u e).1 ∧
        NormMidTuple r 2 22 94 0 (frobNorm (Hf e)) Ep Em E0
          ((P * V_u e).1 * Hf e * (((P * V_u e)⁻¹ : unitaryGroup (Fin d) ℂ).1))) ∧
    (∀ (P : unitaryGroup (Fin d) ℂ) (e : Link4D Nf),
      ∃ Ep Em E0 : Matrix (Fin d) (Fin d) ℂ,
        P.1 * ((Up e)⁻¹).1.1 = Ep * (P * (V_u e)⁻¹).1 ∧
        P.1 * ((Um e)⁻¹).1.1 = Em * (P * (V_u e)⁻¹).1 ∧
        P.1 * ((U0 e)⁻¹).1.1 = E0 * (P * (V_u e)⁻¹).1 ∧
        NormMidTuple r 2 22 94 0 (frobNorm (Hf e)) Ep Em E0
          (P.1 * (-Hf e) * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1))) := by
  intro V_u r
  have hr10 : r ≤ 1 / 10 := by dsimp only [r]; linarith only [hr_le]
  refine ⟨fun P e ↦ ?_, fun P e ↦ ?_⟩
  · have hMH : frobNorm (Mf e) + frobNorm (Hf e) ≤ r :=
      (hMH_norm e).trans (by dsimp only [r]; linarith only [hr_sf_m_nn])
    obtain ⟨hp, hm, h0, hnt⟩ := normMidTuple_single_fwd P (V_u e) hr10 (hHf_skew e) hMH
    refine ⟨_, _, _, ?_, ?_, ?_, hnt⟩
    · rw [(hUp_val e).1]; exact hp
    · rw [(hUm_val e).1]; exact hm
    · rw [(hU0_val e).1]; exact h0
  · have hMH : frobNorm (Mf e) + frobNorm (Hf e) ≤ r :=
      (hMH_norm e).trans (by dsimp only [r]; linarith only [hr_sf_m_nn])
    obtain ⟨hp, hm, h0, hnt⟩ := normMidTuple_single_inv P (V_u e) hr10 (hHf_skew e) hMH
    refine ⟨_, _, _, ?_, ?_, ?_, hnt⟩
    · rw [(hUp_val e).2]; exact hp
    · rw [(hUm_val e).2]; exact hm
    · rw [(hU0_val e).2]; exact h0

private lemma lassoPlaq_midpointBounded_opaque {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m r_plaq : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hplaq_bg : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    let K_ℓ := twoCellPlaqRms hNf V_u Hf ℓ
    let H_ℓ := twoCellLinkRms hNf Hf ℓ
    10 * H_ℓ ≤ r ∧
    K_ℓ ≤ r ∧
    (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ) ∧
    (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ) ∧
    (∀ (P : unitaryGroup (Fin d) ℂ) (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
          Ep * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
          Em * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
          E0 * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        NormMidTuple r 2 22 94 0 H_ℓ Ep Em E0 K_s) ∧
    (∀ (Gp Gm G0 : H) (G_bg : unitaryGroup (Fin d) ℂ),
      (∃ Ep Em E0 KG : Matrix (Fin d) (Fin d) ℂ,
        Gp.1.1 = Ep * G_bg.1 ∧ Gm.1.1 = Em * G_bg.1 ∧ G0.1.1 = E0 * G_bg.1 ∧
        NormMidTuple r 54 92 517 3 (5 * H_ℓ) Ep Em E0 KG) →
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ ∧
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2) ∧
    (∀ (ξ' : Fin 4 → Bool) {ν : Fin 4}, ℓ.2 ≠ ν → ξ' ν = false →
      let y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      MidpointBounded (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
        ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
        ((orientedPlaqHol4D Up y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D Um y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D U0 y' ℓ.2 ν).1.1)) := by
  intro V_u r K_ℓ H_ℓ
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    have hm := hMH_norm e
    have hnn := frobNorm_nonneg (Mf e)
    linarith only [hm, hnn]
  obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
    link_normMidTuple_fwd_inv_opaque H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
  have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
  have hH_link_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ := fun ξ ν ↦ by
    dsimp only [H_ℓ, twoCellLinkRms]
    apply Real.le_sqrt_of_sq_le
    refine le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_blockLinkFinset_tscm hNf ℓ.1 ξ ν))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hH_link_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ :=
    fun ξ ν ↦ by
    dsimp only [H_ℓ, twoCellLinkRms]
    apply Real.le_sqrt_of_sq_le
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (mem_blockLinkFinset_tscm hNf (shiftSite4D ℓ.1 ℓ.2) ξ ν))
  have hH_intra_z : ∀ (ξ : Fin 4 → Bool) {ν : Fin 4}, ξ ν = false →
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ 15 * K_ℓ := fun ξ {ν} hξν ↦ by
    have h1 := intraNonTree_sum_sq_le_covPlaq hNf hV_tree hH_tree ℓ.1
    have hpt : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤
        ∑ ζ : Fin 4 → Bool, ∑ ρ : Fin 4,
          if ζ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ζ, ρ)) ^ 2 else 0 := by
      have ha1 : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤
          ∑ ρ : Fin 4,
            if ξ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ρ)) ^ 2
            else 0 := by
        have h := Finset.single_le_sum
          (f := fun ρ : Fin 4 ↦
            if ξ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ρ)) ^ 2 else 0)
          (fun ρ _ ↦ by
            split_ifs
            · exact sq_nonneg _
            · exact le_rfl) (Finset.mem_univ ν)
        rwa [ite_true_tscm _ hξν] at h
      exact ha1.trans (Finset.single_le_sum
        (f := fun ζ : Fin 4 → Bool ↦ ∑ ρ : Fin 4,
          if ζ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ζ, ρ)) ^ 2 else 0)
        (fun ζ _ ↦ Finset.sum_nonneg fun ρ _ ↦ by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl)
        (Finset.mem_univ ξ))
    have hK_sq : (∑ q ∈ blockPlaqFinset hNf ℓ.1, frobNorm (covPlaqCurl V_u Hf q) ^ 2) ≤
        K_ℓ ^ 2 := by
      dsimp only [K_ℓ, twoCellPlaqRms]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h225 : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤ (15 * K_ℓ) ^ 2 := by
      nlinarith only [hpt, h1, hK_sq, sq_nonneg K_ℓ]
    exact (abs_le_of_sq_le_sq' h225 (mul_nonneg (by norm_num) hK_nn)).2
  have hH_intra_z1 : ∀ (ξ : Fin 4 → Bool) {ν : Fin 4}, ξ ν = false →
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ 15 * K_ℓ :=
    fun ξ {ν} hξν ↦ by
      have h1 := intraNonTree_sum_sq_le_covPlaq hNf hV_tree hH_tree (shiftSite4D ℓ.1 ℓ.2)
      have hpt : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
          ∑ ζ : Fin 4 → Bool, ∑ ρ : Fin 4,
            if ζ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ, ρ)) ^ 2
            else 0 := by
        have ha1 : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
            ∑ ρ : Fin 4,
              if ξ ρ = false then
                frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ρ)) ^ 2
              else 0 := by
          have h := Finset.single_le_sum
            (f := fun ρ : Fin 4 ↦
              if ξ ρ = false then
                frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ρ)) ^ 2
              else 0)
            (fun ρ _ ↦ by
              split_ifs
              · exact sq_nonneg _
              · exact le_rfl) (Finset.mem_univ ν)
          rwa [ite_true_tscm _ hξν] at h
        exact ha1.trans (Finset.single_le_sum
          (f := fun ζ : Fin 4 → Bool ↦ ∑ ρ : Fin 4,
            if ζ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ, ρ)) ^ 2
            else 0)
          (fun ζ _ ↦ Finset.sum_nonneg fun ρ _ ↦ by
            split_ifs
            · exact sq_nonneg _
            · exact le_rfl)
          (Finset.mem_univ ξ))
      have hK_sq : (∑ q ∈ blockPlaqFinset hNf (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (covPlaqCurl V_u Hf q) ^ 2) ≤ K_ℓ ^ 2 := by
        dsimp only [K_ℓ, twoCellPlaqRms]
        rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) le_rfl
      have h225 : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
          (15 * K_ℓ) ^ 2 := by nlinarith only [hpt, h1, hK_sq, sq_nonneg K_ℓ]
      exact (abs_le_of_sq_le_sq' h225 (mul_nonneg (by norm_num) hK_nn)).2
  have h10H_le_r : 10 * H_ℓ ≤ r := by
    have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
      let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
        fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
      have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
        have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
          Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
          rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
        · rfl
      have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
    have hsum_w : ∀ w : Site4D Nc,
        (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * r_sf_m ^ 2 := fun w ↦ by
      calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
          ≤ ∑ _e ∈ blockLinkFinset hNf w, r_sf_m ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hHf_le_r e) 2
        _ = ((blockLinkFinset hNf w).card : ℝ) * r_sf_m ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 64 * r_sf_m ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
    have hsq : (10 * H_ℓ) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow]
      dsimp only [H_ℓ, twoCellLinkRms]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      dsimp only [r]
      nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
    exact (abs_le_of_sq_le_sq' hsq hr_nn).2
  have hK_ℓ_le_r : K_ℓ ≤ r := by
    have hcov_le : ∀ q : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf q) ≤ 4 * r_sf_m :=
      fun q ↦ by
        unfold covPlaqCurl covOrientedCurl
        dsimp only
        have t1 := frobNorm_add_le
          ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
              (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1) +
            ((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
              Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
              ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
                unitaryGroup (Fin d) ℂ).1))
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
              (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
              ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
                unitaryGroup (Fin d) ℂ).1) +
            (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
                (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
              (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
                (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
        have t2 := frobNorm_add_le
          ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
            (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1))
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1))
        have t3 := frobNorm_add_le
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1))
          ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
            (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
        simp only [frobNorm_unitary_conj_tscm, frobNorm_neg] at t2 t3
        have b1 := hHf_le_r (q.1, q.2.1.1)
        have b2 := hHf_le_r (shiftSite4D q.1 q.2.1.1, q.2.1.2)
        have b3 := hHf_le_r (shiftSite4D q.1 q.2.1.2, q.2.1.1)
        have b4 := hHf_le_r (q.1, q.2.1.2)
        linarith only [t1, t2, t3, b1, b2, b3, b4]
    have hcard_pl : ∀ w : Site4D Nc, (blockPlaqFinset hNf w).card ≤ 96 := fun w ↦ by
      let f : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → Plaquette4D Nf :=
        fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
      have hsub : blockPlaqFinset hNf w ⊆ Finset.univ.image f := fun q hq ↦ by
        have hw : ((blockSiteEquiv hNf).symm q.1).1 = w := (Finset.mem_filter.mp hq).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm q.1).2, q.2),
          Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm q.1).2 = q.1
          rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply q.1
        · rfl
      have hc : Fintype.card ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) = 96 :=
        by decide
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
    have hsum_w : ∀ w : Site4D Nc,
        (∑ q ∈ blockPlaqFinset hNf w, frobNorm (covPlaqCurl V_u Hf q) ^ 2) ≤
          96 * (4 * r_sf_m) ^ 2 := fun w ↦ by
      calc (∑ q ∈ blockPlaqFinset hNf w, frobNorm (covPlaqCurl V_u Hf q) ^ 2)
          ≤ ∑ _q ∈ blockPlaqFinset hNf w, (4 * r_sf_m) ^ 2 :=
            Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hcov_le q) 2
        _ = ((blockPlaqFinset hNf w).card : ℝ) * (4 * r_sf_m) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 96 * (4 * r_sf_m) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pl w) (sq_nonneg _)
    have hsq : K_ℓ ^ 2 ≤ r ^ 2 := by
      dsimp only [K_ℓ, twoCellPlaqRms]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      dsimp only [r]
      nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
    exact (abs_le_of_sq_le_sq' hsq hr_nn).2
  have hcond_inv : ∀ (P : unitaryGroup (Fin d) ℂ) (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
          Ep * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
          Em * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
          E0 * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        NormMidTuple r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
    fun P y_s ν b hb_le ↦ by
      cases b
      · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hH_nn
            (normMidTuple_one (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
              (mul_nonneg zero_le_two hr_nn))⟩ <;>
        · simp [condStepHol]
      · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_inv P (y_s, ν)
        exact ⟨Ep, Em, E0, _, hp, hm, h0,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
  have hG5_bounds : ∀ (Gp Gm G0 : H) (G_bg : unitaryGroup (Fin d) ℂ),
      (∃ Ep Em E0 KG : Matrix (Fin d) (Fin d) ℂ,
        Gp.1.1 = Ep * G_bg.1 ∧ Gm.1.1 = Em * G_bg.1 ∧ G0.1.1 = E0 * G_bg.1 ∧
        NormMidTuple r 54 92 517 3 (5 * H_ℓ) Ep Em E0 KG) →
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ ∧
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2 :=
    fun Gp Gm G0 G_bg ⟨Ep, Em, E0, KG, hgp, hgm, hg0, hnt⟩ ↦ by
      rcases hnt with ⟨_, hKG, _, hd1, ZG, _, hZG, hd2⟩
      have h1 : (1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1) = ((1 / 2 : ℝ) • (Ep - Em)) * G_bg.1 := by
        rw [hgp, hgm, ← Matrix.sub_mul, Matrix.smul_mul]
      have h2 : (1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1 =
          ((1 / 2 : ℝ) • (Ep + Em) - E0) * G_bg.1 := by
        rw [hgp, hgm, hg0, ← Matrix.add_mul, ← Matrix.smul_mul, ← Matrix.sub_mul]
      rw [h1, h2, frobNorm_unitary_mul_right _ G_bg, frobNorm_unitary_mul_right _ G_bg]
      have h5H_nn : 0 ≤ 5 * H_ℓ := mul_nonneg (by norm_num) hH_nn
      refine ⟨?_, ?_⟩
      · have ht := frobNorm_add_le ((1 / 2 : ℝ) • (Ep - Em) - KG) KG
        rw [sub_add_cancel] at ht
        have h92 : 92 * r * (5 * H_ℓ) ≤ 5 * H_ℓ :=
          mul_le_of_le_one_left h5H_nn (by dsimp only [r] at *; linarith only [hr_le])
        linarith only [ht, hd1, hKG, h92]
      · have hKG2 : frobNorm ((1 / 2 : ℝ) • (KG ^ 2)) ≤ (5 * H_ℓ) ^ 2 := by
          rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
          have hm := ((frobNorm_mul_le KG KG).trans
            (mul_le_mul hKG hKG (frobNorm_nonneg _) h5H_nn)).trans_eq
              (by ring : (5 * H_ℓ) * (5 * H_ℓ) = (5 * H_ℓ) ^ 2)
          have hnn := frobNorm_nonneg (KG * KG)
          linarith only [hm, hnn]
        have u1 := frobNorm_add_le
          ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (KG ^ 2) + ZG))
          ((1 / 2 : ℝ) • (KG ^ 2) + ZG)
        rw [sub_add_cancel] at u1
        have u2 := frobNorm_add_le ((1 / 2 : ℝ) • (KG ^ 2)) ZG
        have h517 : 517 * r * (5 * H_ℓ) ^ 2 ≤ (5 * H_ℓ) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (by dsimp only [r] at *; linarith only [hr_le])
        nlinarith only [u1, u2, hd2, hKG2, hZG, h517, sq_nonneg H_ℓ]
  have hlasso_plaq_mb :
      ∀ (ξ' : Fin 4 → Bool) {ν : Fin 4} (hne : ℓ.2 ≠ ν) (hξ'ν : ξ' ν = false),
      let y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      MidpointBounded (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
        ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
        ((orientedPlaqHol4D Up y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D Um y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D U0 y' ℓ.2 ν).1.1) :=
    fun ξ' {ν} hne hξ'ν ↦ by
      set μ := ℓ.2
      set y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      set e1 : Link4D Nf := (y', μ)
      set e2 : Link4D Nf := (shiftSite4D y' μ, ν)
      set e3 : Link4D Nf := (shiftSite4D y' ν, μ)
      set e4 : Link4D Nf := (y', ν)
      obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e1
      set P1 : unitaryGroup (Fin d) ℂ := 1 * V_u e1
      obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e2
      set P2 : unitaryGroup (Fin d) ℂ := P1 * V_u e2
      obtain ⟨Ep3, Em3, E03, hp3, hm3, h03, hnt3⟩ := hsingle_inv P2 e3
      set P3 : unitaryGroup (Fin d) ℂ := P2 * (V_u e3)⁻¹
      obtain ⟨Ep4, Em4, E04, hp4, hm4, h04, hnt4⟩ := hsingle_inv P3 e4
      set P_bg : unitaryGroup (Fin d) ℂ := P3 * (V_u e4)⁻¹
      have hprod_eq : ∀ (Uv : Link4D Nf → H) (E1v E2v E3v E4v : Matrix (Fin d) (Fin d) ℂ),
          (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e1).1.1 = E1v * P1.1 →
          P1.1 * (Uv e2).1.1 = E2v * P2.1 →
          P2.1 * ((Uv e3)⁻¹).1.1 = E3v * P3.1 →
          P3.1 * ((Uv e4)⁻¹).1.1 = E4v * P_bg.1 →
          (orientedPlaqHol4D Uv y' μ ν).1.1 = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 :=
        fun Uv E1v E2v E3v E4v g1 g2 g3 g4 ↦ by
          change (1 : Matrix (Fin d) (Fin d) ℂ) * (Uv e1).1.1 = E1v * P1.1 at g1
          rw [Matrix.one_mul] at g1
          change (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 = _
          calc (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1
              = ((E1v * (P1.1 * (Uv e2).1.1)) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 := by
                  rw [g1, Matrix.mul_assoc E1v P1.1]
            _ = ((E1v * E2v) * (P2.1 * ((Uv e3)⁻¹).1.1)) * ((Uv e4)⁻¹).1.1 := by
                  rw [g2]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * E3v) * (P3.1 * ((Uv e4)⁻¹).1.1) := by
                  rw [g3]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 := by
                  rw [g4]; simp only [Matrix.mul_assoc]
      have hP_bg_eq : P_bg = (orientedPlaqHol4D V_bg y' μ ν).1 := by
        dsimp only [P_bg, P3, P2, P1, orientedPlaqHol4D, V_u, e1, e2, e3, e4]
        rw [one_mul]; rfl
      have hP_bg_norm : frobNorm (P_bg.1 - 1) ≤ 2 * r_plaq := by
        rw [hP_bg_eq]
        by_cases hlt : μ < ν
        · exact hplaq_bg (y', ⟨(μ, ν), hlt⟩)
        · have hgt : ν < μ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          have hinv : orientedPlaqHol4D V_bg y' μ ν =
              (plaquetteHolonomy4D V_bg (y', ⟨(ν, μ), hgt⟩))⁻¹ := by
            unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only; group
          rw [hinv]
          change frobNorm ((((plaquetteHolonomy4D V_bg (y', ⟨(ν, μ), hgt⟩)).1)⁻¹ :
            unitaryGroup (Fin d) ℂ).1 - 1) ≤ 2 * r_plaq
          rw [frobNorm_unitary_inv_sub_one_tscm]
          exact hplaq_bg (y', ⟨(ν, μ), hgt⟩)
      have hB_sum : frobNorm (Hf e1) + frobNorm (Hf e2) +
          frobNorm (Hf e3) + frobNorm (Hf e4) ≤ r := by
        dsimp only [r]
        have b1 := hHf_le_r e1
        have b2 := hHf_le_r e2
        have b3 := hHf_le_r e3
        have b4 := hHf_le_r e4
        linarith only [b1, b2, b3, b4, hr_sf_m_nn]
      obtain ⟨_, hmb⟩ := four_factor_rails_midpointBounded P_bg hr_nn
        (by dsimp only [r]; linarith only [hr_le]) hB_sum hP_bg_norm hnt1 hnt2 hnt3 hnt4
      rw [← hprod_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
        ← hprod_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
        ← hprod_eq U0 _ _ _ _ h01 h02 h03 h04] at hmb
      have hCK_le : frobNorm (covOrientedCurl V_u Hf y' μ ν) ≤ K_ℓ := by
        rw [frobNorm_covOrientedCurl_eq_tscm V_u Hf y' hne]
        dsimp only [K_ℓ, twoCellPlaqRms]
        apply Real.le_sqrt_of_sq_le
        refine le_add_of_le_of_nonneg
          (Finset.single_le_sum
            (f := fun q : Plaquette4D Nf ↦ frobNorm (covPlaqCurl V_u Hf q) ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            (mem_blockPlaqFinset_tscm hNf ℓ.1 ξ' (pqPairOfNe_tscm hne)))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hb1 : frobNorm (Hf e1) ≤ H_ℓ := hH_link_z ξ' μ
      have hb4 : frobNorm (Hf e4) ≤ H_ℓ := hH_link_z ξ' ν
      have hb4_K : frobNorm (Hf e4) ≤ 15 * K_ℓ := hH_intra_z ξ' hξ'ν
      have hb3 : frobNorm (Hf e3) ≤ H_ℓ := by
        dsimp only [e3, y']
        rw [shiftSite4D_blockSite4D_false_tscm ℓ.1 hξ'ν]
        exact hH_link_z _ μ
      have hb2_both : frobNorm (Hf e2) ≤ H_ℓ ∧ frobNorm (Hf e2) ≤ 15 * K_ℓ := by
        dsimp only [e2, y']
        cases hξμ : ξ' μ
        · rw [shiftSite4D_blockSite4D_false_tscm ℓ.1 hξμ]
          exact ⟨hH_link_z _ ν, hH_intra_z _ (by simp [hne.symm, hξ'ν])⟩
        · rw [shiftSite4D_blockSite4D_true_tscm hNf ℓ.1 hξμ]
          exact ⟨hH_link_z1 _ ν, hH_intra_z1 _ (by simp [hne.symm, hξ'ν])⟩
      set B_p := frobNorm (Hf e1) + frobNorm (Hf e2) + frobNorm (Hf e3) + frobNorm (Hf e4)
      have hBp_nn : 0 ≤ B_p := by
        dsimp only [B_p]
        linarith only [frobNorm_nonneg (Hf e1), frobNorm_nonneg (Hf e2),
          frobNorm_nonneg (Hf e3), frobNorm_nonneg (Hf e4)]
      have hb2_H := hb2_both.1
      have hb2_K := hb2_both.2
      have hBp_le : B_p ≤ 4 * H_ℓ := by dsimp only [B_p]; linarith only [hb1, hb2_H, hb3, hb4]
      have hBp_sq : B_p ^ 2 ≤ 16 * H_ℓ ^ 2 :=
        (pow_le_pow_left₀ hBp_nn hBp_le 2).trans_eq (by ring)
      refine midpointBounded_weaken le_rfl ?_ ?_ hmb
      · change frobNorm (covOrientedCurl V_u Hf y' μ ν) + 48 * r * B_p ≤
          K_ℓ + 192 * r * H_ℓ
        nlinarith only [hCK_le, hBp_le, hr_nn]
      · change (1 / 2 : ℝ) * frobNorm (covOrientedCurl V_u Hf y' μ ν) ^ 2 +
            B_p * (2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
              2 * frobNorm (covOrientedCurl V_u Hf y' μ ν)) +
            285 * r * B_p ^ 2 ≤
          (1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2
        have hCK2 : frobNorm (covOrientedCurl V_u Hf y' μ ν) ^ 2 ≤ K_ℓ ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hCK_le 2
        have hrail : 2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
            2 * frobNorm (covOrientedCurl V_u Hf y' μ ν) ≤ 62 * K_ℓ := by
          linarith only [hb2_K, hb4_K, hCK_le]
        have hrail_nn : 0 ≤ 2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
            2 * frobNorm (covOrientedCurl V_u Hf y' μ ν) := by
          linarith only [frobNorm_nonneg (Hf e2), frobNorm_nonneg (Hf e4),
            frobNorm_nonneg (covOrientedCurl V_u Hf y' μ ν)]
        have hm_rail := mul_le_mul hBp_le hrail hrail_nn (mul_nonneg (by norm_num) hH_nn)
        nlinarith only [hCK2, hm_rail, hBp_sq, hr_nn]
  exact ⟨h10H_le_r, hK_ℓ_le_r, hH_link_z, hH_link_z1, hcond_inv, hG5_bounds, hlasso_plaq_mb⟩

private lemma stapledRibbon_midpointBounded_opaque {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m r_plaq : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hrplaq : 0 ≤ r_plaq)
    (hρ_le : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 1000)
    (hplaq_bg : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let K_ℓ := twoCellPlaqRms hNf V_u Hf ℓ
    let H_ℓ := twoCellLinkRms hNf Hf ℓ
    let ρ := 120000 * r_sf_m + 10 * r_plaq
    MidpointBounded (64 * ρ) (216 * K_ℓ + 4536 * ρ * H_ℓ)
      (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
      (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
        longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
      (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
        longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
      (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
        longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) := by
  intro V_u K_ℓ H_ℓ ρ
  set r : ℝ := 120 * r_sf_m
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hρ_eq : ρ = 1000 * r + 10 * r_plaq := by dsimp only [ρ, r]; ring
  have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
  have hr_le : r ≤ 1 / 1000000 := by linarith only [hρ_eq, hρ_le, hrplaq]
  have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
  have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
  obtain ⟨hsingle_fwd, _⟩ :=
    link_normMidTuple_fwd_inv_opaque H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  obtain ⟨h10H_le_r, hK_ℓ_le_r, hH_link_z, hH_link_z1,
      hcond_inv, hG5_bounds, hlasso_plaq_mb⟩ :=
    lassoPlaq_midpointBounded_opaque H hNf V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hplaq_bg hV_tree hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hb_ne : ∀ k : Fin 4, η (σ k) = true → σ k ≠ ℓ.2 := fun k hk h_eq ↦ by
    rw [h_eq, hημ] at hk; exact Bool.false_ne_true hk
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have hζ0_μ : ζ0 ℓ.2 = false := rfl
  have hζ1_μ : ζ1 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 0
    · cases h : η (σ 0)
      · simp [ζ1, ζ0, heq, h]
      · exact absurd heq.symm (hb_ne 0 h)
    · simp [ζ1, ζ0, Function.update_of_ne heq]
  have hζ2_μ : ζ2 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 1
    · cases h : η (σ 1)
      · rw [heq]; simp only [ζ2, Function.update_self, h, Bool.false_or]; rwa [← heq]
      · exact absurd heq.symm (hb_ne 1 h)
    · simp only [ζ2, Function.update_of_ne heq, hζ1_μ]
  have hζ3_μ : ζ3 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 2
    · cases h : η (σ 2)
      · rw [heq]; simp only [ζ3, Function.update_self, h, Bool.false_or]; rwa [← heq]
      · exact absurd heq.symm (hb_ne 2 h)
    · simp only [ζ3, Function.update_of_ne heq, hζ2_μ]
  have h0_ν : η (σ 0) = true → ζ0 (σ 0) = false := fun _ ↦ rfl
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
  set y0 := dblSite4D (Nf := Nf) ℓ.1
  set y1 := condStepSite y0 (σ 0) (η (σ 0))
  set y2 := condStepSite y1 (σ 1) (η (σ 1))
  set y3 := condStepSite y2 (σ 2) (η (σ 2))
  set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  set z1 := condStepSite z0 (σ 0) (η (σ 0))
  set z2 := condStepSite z1 (σ 1) (η (σ 1))
  set z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
  have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
    dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_tscm ℓ.1 _ h0_ν
  have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
    dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_tscm ℓ.1 _ h1_ν
  have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
    dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_tscm ℓ.1 _ h2_ν
  have hz0_b : z0 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ0 :=
    (blockSite4D_zeroParity _).symm
  have hz1_b : z1 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ1 := by
    dsimp only [z1]; rw [hz0_b]; exact condStepSite_blockSite4D_false_tscm _ _ h0_ν
  have hz2_b : z2 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ2 := by
    dsimp only [z2]; rw [hz1_b]; exact condStepSite_blockSite4D_false_tscm _ _ h1_ν
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_tscm hNf ℓ.1 ℓ.2).symm
  have hz_sh : ∀ {ya za : Site4D Nf} (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) → za = shiftSite4D (shiftSite4D ya ℓ.2) ℓ.2 →
      condStepSite za ν b = shiftSite4D (shiftSite4D (condStepSite ya ν b) ℓ.2) ℓ.2 :=
    fun {ya za} ν b hb hza ↦ by
      cases b
      · simp [condStepSite, hza]
      · simp only [condStepSite, Bool.cond_true, hza]
        have hne_μν : ℓ.2 ≠ ν := (hb rfl).symm
        rw [shiftSite4D_comm (shiftSite4D ya ℓ.2) hne_μν, shiftSite4D_comm ya hne_μν]
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 :=
    hz_sh (σ 0) (η (σ 0)) (hb_ne 0) hz0
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 :=
    hz_sh (σ 1) (η (σ 1)) (hb_ne 1) hz1
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 :=
    hz_sh (σ 2) (η (σ 2)) (hb_ne 2) hz2
  let Ft : (Link4D Nf → H) → Fin 4 → H := fun Uv k ↦
    if k = 0 then 1
    else if k = 1 then condStepHol Uv z0 (σ 0) (η (σ 0))
    else if k = 2 then condStepHol Uv z0 (σ 0) (η (σ 0)) * condStepHol Uv z1 (σ 1) (η (σ 1))
    else condStepHol Uv z0 (σ 0) (η (σ 0)) * condStepHol Uv z1 (σ 1) (η (σ 1)) *
      condStepHol Uv z2 (σ 2) (η (σ 2))
  let Ft_u : Fin 4 → unitaryGroup (Fin d) ℂ := fun k ↦
    if k = 0 then 1
    else if k = 1 then condStepHol V_u z0 (σ 0) (η (σ 0))
    else if k = 2 then condStepHol V_u z0 (σ 0) (η (σ 0)) * condStepHol V_u z1 (σ 1) (η (σ 1))
    else condStepHol V_u z0 (σ 0) (η (σ 0)) * condStepHol V_u z1 (σ 1) (η (σ 1)) *
      condStepHol V_u z2 (σ 2) (η (σ 2))
  have hFt_inv_nt : ∀ (k : Fin 4) (P : unitaryGroup (Fin d) ℂ),
      ∃ Ep Em E0 K_ft : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((Ft Up k)⁻¹ : H).1.1) = Ep * (P * (Ft_u k)⁻¹).1 ∧
        P.1 * (((Ft Um k)⁻¹ : H).1.1) = Em * (P * (Ft_u k)⁻¹).1 ∧
        P.1 * (((Ft U0 k)⁻¹ : H).1.1) = E0 * (P * (Ft_u k)⁻¹).1 ∧
        NormMidTuple r 18 48 285 2 (3 * H_ℓ) Ep Em E0 K_ft := fun k P ↦ by
    have hz0_le : η (σ 0) = true → frobNorm (Hf (z0, σ 0)) ≤ H_ℓ := fun _ ↦ by
      rw [hz0_b]; exact hH_link_z1 ζ0 (σ 0)
    have hz1_le : η (σ 1) = true → frobNorm (Hf (z1, σ 1)) ≤ H_ℓ := fun _ ↦ by
      rw [hz1_b]; exact hH_link_z1 ζ1 (σ 1)
    have hz2_le : η (σ 2) = true → frobNorm (Hf (z2, σ 2)) ≤ H_ℓ := fun _ ↦ by
      rw [hz2_b]; exact hH_link_z1 ζ2 (σ 2)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> decide) with
      rfl | rfl | rfl | rfl
    · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
        normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) hH_nn)
          (normMidTuple_one (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
            (mul_nonneg zero_le_two hr_nn))⟩ <;>
      · simp [Ft, Ft_u]
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨Ep, Em, E0, Ks, hp, hm, h0, hnt⟩ := hcond_inv P z0 (σ 0) (η (σ 0)) hz0_le
      exact ⟨Ep, Em, E0, Ks, hp, hm, h0,
        normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) hnt⟩
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨EpA, EmA, E0A, KA, hpA, hmA, h0A, hntA⟩ :=
        hcond_inv P z1 (σ 1) (η (σ 1)) hz1_le
      set PA := P * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
      obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ :=
        hcond_inv PA z0 (σ 0) (η (σ 0)) hz0_le
      have h12 := normMidTuple_mul hr_nn (by linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) hntA hntB
      have hmul_eq : ∀ (Uv : Link4D Nf → H) (EA EB : Matrix (Fin d) (Fin d) ℂ),
          P.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = EA * PA.1 →
          PA.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
            EB * (PA * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
          P.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) =
            (EA * EB) * (P * (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹).1 :=
        fun Uv EA EB gA gB ↦ by
          have hinv_ft : (condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ =
              (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ := _root_.mul_inv_rev _ _
          have hinv_u : (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ =
              (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹ := _root_.mul_inv_rev _ _
          rw [hinv_ft, hinv_u]
          change P.1 * ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
            (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) = _
          rw [← Matrix.mul_assoc, gA, Matrix.mul_assoc EA PA.1, gB]
          simp only [PA, Submonoid.coe_mul, Matrix.mul_assoc]
      exact ⟨EpA * EpB, EmA * EmB, E0A * E0B, KA + KB,
        hmul_eq Up _ _ hpA hpB, hmul_eq Um _ _ hmA hmB, hmul_eq U0 _ _ h0A h0B,
        normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h12⟩
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
        hcond_inv P z2 (σ 2) (η (σ 2)) hz2_le
      set P1 := P * (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹
      obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
        hcond_inv P1 z1 (σ 1) (η (σ 1)) hz1_le
      set P2 := P1 * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
      obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
        hcond_inv P2 z0 (σ 0) (η (σ 0)) hz0_le
      have h12 := normMidTuple_mul hr_nn (by linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) hnt1 hnt2
      have h12w := normMidTuple_weaken hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl h12
      have h3w := normMidTuple_weaken hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl hnt3
      have h123 := normMidTuple_mul hr_nn (by linarith only [hr_le]) (add_nonneg hH_nn hH_nn) hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) h12w h3w
      have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 : Matrix (Fin d) (Fin d) ℂ),
          P.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) = E1 * P1.1 →
          P1.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = E2 * P2.1 →
          P2.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
            E3 * (P2 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
          P.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)) *
              condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) =
            ((E1 * E2) * E3) * (P * (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)) *
              condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹).1 :=
        fun Uv E1 E2 E3 g1 g2 g3 ↦ by
          have hinv_ft : (condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)) *
              condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ =
              (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ *
                ((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹) := by group
          have hinv_u : (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)) *
              condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ =
              (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ *
                ((condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹) := by group
          rw [hinv_ft, hinv_u]
          change P.1 * ((((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) *
            ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
              (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) = _
          calc P.1 * ((((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) *
                  ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                    (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)))
              = E1 * ((P1.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1)) *
                  (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) := by
                  simp only [← Matrix.mul_assoc]; rw [g1]
            _ = ((E1 * E2) * E3) * (P2 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 := by
                  rw [g2, Matrix.mul_assoc E2 P2.1, g3]; simp only [Matrix.mul_assoc]
            _ = _ := by
                  dsimp only [P2, P1]
                  simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      exact ⟨(Ep1 * Ep2) * Ep3, (Em1 * Em2) * Em3, (E01 * E02) * E03, (K1 + K2) + K3,
        hmul_eq Up _ _ _ hp1 hp2 hp3, hmul_eq Um _ _ _ hm1 hm2 hm3,
        hmul_eq U0 _ _ _ h01 h02 h03,
        normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h123⟩
  have hstep_mb : ∀ (k : Fin 4) (ζk : Fin 4 → Bool) (yk zk : Site4D Nf),
      ζk ℓ.2 = false →
      (η (σ k) = true → ζk (σ k) = false) →
      yk = blockSite4D (Nf := Nf) ℓ.1 ζk →
      zk = shiftSite4D (shiftSite4D yk ℓ.2) ℓ.2 →
      let Lk := fun Uv : Link4D Nf → H ↦
        Ft Uv k *
          ((condStepHol Uv yk (σ k) (η (σ k)) *
              longTwoStep Uv (condStepSite yk (σ k) (η (σ k))) ℓ.2 *
              (condStepHol Uv zk (σ k) (η (σ k)))⁻¹)⁻¹ *
            longTwoStep Uv yk ℓ.2) *
          (Ft Uv k)⁻¹
      MidpointBounded (4 * ρ) (6 * K_ℓ + 126 * ρ * H_ℓ)
        (8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2)
        ((Lk Up).1.1) ((Lk Um).1.1) ((Lk U0).1.1) :=
    fun k ζk yk zk hζk_μ hζk_ν hyk hzk ↦ by
      intro Lk
      have h4ρ : 0 ≤ 4 * ρ := mul_nonneg (by norm_num) hρ_nn
      have hB1_1 : 0 ≤ 6 * K_ℓ + 126 * ρ * H_ℓ :=
        add_nonneg (mul_nonneg (by norm_num) hK_nn)
          (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) hH_nn)
      have hB2_1 : 0 ≤ 8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2 :=
        add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_ℓ))
            (mul_nonneg (mul_nonneg (by norm_num) hK_nn) hH_nn))
          (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) (sq_nonneg H_ℓ))
      cases hflag : η (σ k)
      · have hLk1 : ∀ Uv : Link4D Nf → H, Lk Uv = 1 := fun Uv ↦ by
          dsimp only [Lk]
          have hl := lasso_two_step_wire_ratio_eq Uv yk (μ := ℓ.2) (ν := σ k) false
            (fun h ↦ Bool.noConfusion h)
          simp only [Bool.false_eq_true, ↓reduceIte] at hl
          rw [hzk, hflag, hl]; group
        rw [hLk1 Up, hLk1 Um, hLk1 U0]
        exact midpointBounded_weaken h4ρ hB1_1 hB2_1 midpointBounded_one
      · have hne_μ : ℓ.2 ≠ σ k := (hb_ne k hflag).symm
        have hLk_eq : ∀ Uv : Link4D Nf → H,
            Lk Uv =
              ((Uv (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Uv k)⁻¹)⁻¹ *
                orientedPlaqHol4D Uv (shiftSite4D yk ℓ.2) ℓ.2 (σ k) *
                (Uv (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Uv k)⁻¹)) *
              ((longTwoStep Uv yk ℓ.2 * (Ft Uv k)⁻¹)⁻¹ *
                orientedPlaqHol4D Uv yk ℓ.2 (σ k) *
                (longTwoStep Uv yk ℓ.2 * (Ft Uv k)⁻¹)) := fun Uv ↦ by
          dsimp only [Lk]
          have hl := lasso_two_step_wire_ratio_eq Uv yk (μ := ℓ.2) (ν := σ k) true
            (fun _ ↦ hne_μ.symm)
          simp only [↓reduceIte] at hl
          rw [hzk, hflag, hl]; group
        rw [hLk_eq Up, hLk_eq Um, hLk_eq U0]
        have hyk_sh : shiftSite4D yk ℓ.2 =
            blockSite4D (Nf := Nf) ℓ.1 (Function.update ζk ℓ.2 true) := by
          rw [hyk]; exact shiftSite4D_blockSite4D_false_tscm ℓ.1 hζk_μ
        have hmb_P1 : MidpointBounded (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
            ((orientedPlaqHol4D Up yk ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D Um yk ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D U0 yk ℓ.2 (σ k)).1.1) := by
          rw [hyk]; exact hlasso_plaq_mb ζk hne_μ (hζk_ν hflag)
        have hmb_P2 : MidpointBounded (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
            ((orientedPlaqHol4D Up (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D Um (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D U0 (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1) := by
          rw [hyk_sh]
          exact hlasso_plaq_mb _ hne_μ (by simp [hne_μ.symm, hζk_ν hflag])
        have he_sh_le : frobNorm (Hf (shiftSite4D yk ℓ.2, ℓ.2)) ≤ H_ℓ := by
          rw [hyk_sh]; exact hH_link_z _ ℓ.2
        have he_yk_le : frobNorm (Hf (yk, ℓ.2)) ≤ H_ℓ := by
          rw [hyk]; exact hH_link_z _ ℓ.2
        obtain ⟨hG2_1, hG2_2⟩ :
            frobNorm ((1 / 2 : ℝ) •
              ((Up (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Up k)⁻¹).1.1 -
                (Um (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Um k)⁻¹).1.1)) ≤ 10 * H_ℓ ∧
            frobNorm ((1 / 2 : ℝ) •
              ((Up (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Up k)⁻¹).1.1 +
                (Um (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Um k)⁻¹).1.1) -
              (U0 (shiftSite4D yk ℓ.2, ℓ.2) * (Ft U0 k)⁻¹).1.1) ≤ 150 * H_ℓ ^ 2 := by
          obtain ⟨EpA, EmA, E0A, hpA, hmA, h0A, hntA⟩ :=
            hsingle_fwd 1 (shiftSite4D yk ℓ.2, ℓ.2)
          set PA := (1 : unitaryGroup (Fin d) ℂ) * V_u (shiftSite4D yk ℓ.2, ℓ.2)
          obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ := hFt_inv_nt k PA
          have hAw := normMidTuple_weaken hr_nn (c0' := 18) (c1' := 48) (c2' := 285)
            (cz' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) he_sh_le hntA
          have hAB := normMidTuple_mul hr_nn (by linarith only [hr_le]) hH_nn
            (mul_nonneg (by norm_num) hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) hAw hntB
          refine hG5_bounds _ _ _ (PA * (Ft_u k)⁻¹)
            ⟨EpA * EpB, EmA * EmB, E0A * E0B, _, ?_, ?_, ?_,
              normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) hAB⟩
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hpA
            rw [Matrix.one_mul] at hpA
            change (Up (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft Up k)⁻¹ : H).1.1) = _
            rw [hpA, Matrix.mul_assoc EpA PA.1, hpB]; simp only [Matrix.mul_assoc]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hmA
            rw [Matrix.one_mul] at hmA
            change (Um (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft Um k)⁻¹ : H).1.1) = _
            rw [hmA, Matrix.mul_assoc EmA PA.1, hmB]; simp only [Matrix.mul_assoc]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at h0A
            rw [Matrix.one_mul] at h0A
            change (U0 (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft U0 k)⁻¹ : H).1.1) = _
            rw [h0A, Matrix.mul_assoc E0A PA.1, h0B]; simp only [Matrix.mul_assoc]
        obtain ⟨hG1_1, hG1_2⟩ :
            frobNorm ((1 / 2 : ℝ) •
              ((longTwoStep Up yk ℓ.2 * (Ft Up k)⁻¹).1.1 -
                (longTwoStep Um yk ℓ.2 * (Ft Um k)⁻¹).1.1)) ≤ 10 * H_ℓ ∧
            frobNorm ((1 / 2 : ℝ) •
              ((longTwoStep Up yk ℓ.2 * (Ft Up k)⁻¹).1.1 +
                (longTwoStep Um yk ℓ.2 * (Ft Um k)⁻¹).1.1) -
              (longTwoStep U0 yk ℓ.2 * (Ft U0 k)⁻¹).1.1) ≤ 150 * H_ℓ ^ 2 := by
          obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 (yk, ℓ.2)
          set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u (yk, ℓ.2)
          obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ :=
            hsingle_fwd P1 (shiftSite4D yk ℓ.2, ℓ.2)
          set P2 := P1 * V_u (shiftSite4D yk ℓ.2, ℓ.2)
          obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ := hFt_inv_nt k P2
          have h1w := normMidTuple_weaken hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
            le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_yk_le hnt1
          have h2w := normMidTuple_weaken hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
            le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_sh_le hnt2
          have h12 := normMidTuple_mul hr_nn (by linarith only [hr_le]) hH_nn hH_nn
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) h1w h2w
          have h12w := normMidTuple_weaken hr_nn (c0' := 18) (c1' := 48) (c2' := 285)
            (cz' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn])
            (B' := 2 * H_ℓ) h12
          have h12B := normMidTuple_mul hr_nn (by linarith only [hr_le])
            (mul_nonneg zero_le_two hH_nn) (mul_nonneg (by norm_num) hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) h12w hntB
          refine hG5_bounds _ _ _ (P2 * (Ft_u k)⁻¹)
            ⟨(Ep1 * Ep2) * EpB, (Em1 * Em2) * EmB, (E01 * E02) * E0B, _, ?_, ?_, ?_,
              normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h12B⟩
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hp1
            rw [Matrix.one_mul] at hp1
            change ((Up (yk, ℓ.2)).1.1 * (Up (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft Up k)⁻¹ : H).1.1) = _
            rw [hp1, Matrix.mul_assoc Ep1 P1.1, hp2]
            simp only [Matrix.mul_assoc]; rw [hpB]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hm1
            rw [Matrix.one_mul] at hm1
            change ((Um (yk, ℓ.2)).1.1 * (Um (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft Um k)⁻¹ : H).1.1) = _
            rw [hm1, Matrix.mul_assoc Em1 P1.1, hm2]
            simp only [Matrix.mul_assoc]; rw [hmB]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at h01
            rw [Matrix.one_mul] at h01
            change ((U0 (yk, ℓ.2)).1.1 * (U0 (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft U0 k)⁻¹ : H).1.1) = _
            rw [h01, Matrix.mul_assoc E01 P1.1, h02]
            simp only [Matrix.mul_assoc]; rw [h0B]
        have hH_le_r : H_ℓ ≤ r := by linarith only [h10H_le_r, hH_nn]
        have h150_le1 : 150 * H_ℓ ^ 2 ≤ 1 := by
          nlinarith only [hH_le_r, hr_le, hH_nn]
        have hrH_le_r : r * H_ℓ ≤ r := mul_le_of_le_one_right hr_nn (hH_le_r.trans
          (by linarith only [hr_le]))
        have hKH_le_r : K_ℓ * H_ℓ ≤ r := by
          have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
          nlinarith only [hK1, hH_le_r, hK_nn, hH_nn]
        have hK2_le_r : K_ℓ ^ 2 ≤ r := by
          have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
          nlinarith only [hK1, hK_ℓ_le_r, hK_nn]
        have h4560_rH2 : 4560 * r * H_ℓ ^ 2 ≤ r := by
          have hH2 : 4560 * H_ℓ ^ 2 ≤ 1 := by nlinarith only [hH_le_r, hr_le, hH_nn]
          nlinarith only [hH2, hr_nn]
        have hSP_le_ρ : (18 * r + 2 * r_plaq) + (K_ℓ + 192 * r * H_ℓ) +
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ +
              4560 * r * H_ℓ ^ 2) ≤ ρ := by
          rw [hρ_eq]
          linarith only [hK_ℓ_le_r, hrH_le_r, hKH_le_r, hK2_le_r, h4560_rH2, hr_nn, hrplaq]
        have hconj_weaken : ∀ {Pp Pm P0 Gp Gm G0 : H},
            MidpointBounded (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
              ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
              Pp.1.1 Pm.1.1 P0.1.1 →
            frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ →
            frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2 →
            MidpointBounded ρ (K_ℓ + 21 * ρ * H_ℓ)
              (K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2)
              ((Gp⁻¹ * Pp * Gp).1.1) ((Gm⁻¹ * Pm * Gm).1.1) ((G0⁻¹ * P0 * G0).1.1) :=
          fun {Pp Pm P0 Gp Gm G0} hP hG1 hG2 ↦ by
            have hc := midpointBounded_unitary_conj Pp.1 Pm.1 P0.1 Gp.1 Gm.1 G0.1
              h150_le1 hP hG1 hG2
            refine midpointBounded_weaken
              (by rw [hρ_eq]; linarith only [hr_nn, hrplaq]) ?_ ?_ hc
            · have h192 : 192 * r ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
              nlinarith only [hSP_le_ρ, h192, hH_nn]
            · have h5_nn : 0 ≤ 5 * (150 * H_ℓ ^ 2) + 2 * (10 * H_ℓ) ^ 2 := by
                nlinarith only [sq_nonneg H_ℓ]
              have hm_sp := mul_le_mul_of_nonneg_left hSP_le_ρ h5_nn
              have hr_ρH : 16800 * (r * H_ℓ ^ 2) ≤ 17 * (ρ * H_ℓ ^ 2) := by
                have hr_ρ : 16800 * r ≤ 17 * ρ := by
                  rw [hρ_eq]; linarith only [hr_nn, hrplaq]
                have hm := mul_le_mul_of_nonneg_right hr_ρ (sq_nonneg H_ℓ)
                have e1 : (16800 * r) * H_ℓ ^ 2 = 16800 * (r * H_ℓ ^ 2) := by ring
                have e2 : (17 * ρ) * H_ℓ ^ 2 = 17 * (ρ * H_ℓ ^ 2) := by ring
                rw [e1, e2] at hm
                exact hm
              have halg1 :
                  2 * ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2) +
                    4 * (10 * H_ℓ) * (K_ℓ + 192 * r * H_ℓ) =
                    K_ℓ ^ 2 + 536 * (K_ℓ * H_ℓ) + 16800 * (r * H_ℓ ^ 2) := by ring
              have halg2 : (5 * (150 * H_ℓ ^ 2) + 2 * (10 * H_ℓ) ^ 2) * ρ =
                  950 * (ρ * H_ℓ ^ 2) := by ring
              have halg3 : K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2 =
                  K_ℓ ^ 2 + 536 * (K_ℓ * H_ℓ) + 1000 * (ρ * H_ℓ ^ 2) := by ring
              have hρH2_nn : 0 ≤ ρ * H_ℓ ^ 2 := mul_nonneg hρ_nn (sq_nonneg H_ℓ)
              linarith only [hm_sp, hr_ρH, halg1, halg2, halg3, hρH2_nn]
        have hc2 := hconj_weaken hmb_P2 hG2_1 hG2_2
        have hc1 := hconj_weaken hmb_P1 hG1_1 hG1_2
        have hB2_0_le1 : K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2 ≤ 1 := by
          have hρH2 : ρ * H_ℓ ^ 2 ≤ r := by
            have hH2 : H_ℓ ^ 2 ≤ r := by
              have hH1 : H_ℓ ≤ 1 := hH_le_r.trans (by linarith only [hr_le])
              nlinarith only [hH1, hH_le_r, hH_nn]
            nlinarith only [hρ_le, hH2, hρ_nn, sq_nonneg H_ℓ]
          linarith only [hK2_le_r, hKH_le_r, hρH2, hr_le]
        have hm12 := midpointBounded_mul (by linarith only [hρ_le]) hB2_0_le1
          (by linarith only [hρ_le]) hB2_0_le1 hc2 hc1
        refine midpointBounded_weaken (by linarith only [hρ_nn])
          (by linarith only [hK_nn, hρ_nn, hH_nn]) ?_ hm12
        nlinarith only [hρ_le, hρ_nn, sq_nonneg K_ℓ, sq_nonneg H_ℓ,
          mul_nonneg hK_nn hH_nn]
  have hL0 := hstep_mb 0 ζ0 y0 z0 hζ0_μ h0_ν hy0 hz0
  have hL1 := hstep_mb 1 ζ1 y1 z1 hζ1_μ h1_ν hy1 hz1
  have hL2 := hstep_mb 2 ζ2 y2 z2 hζ2_μ h2_ν hy2 hz2
  have hL3 := hstep_mb 3 ζ3 y3 z3 hζ3_μ h3_ν hy3 hz3
  have hH_le_r : H_ℓ ≤ r := by linarith only [h10H_le_r, hH_nn]
  have hK2_le_r : K_ℓ ^ 2 ≤ r := by
    have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
    nlinarith only [hK1, hK_ℓ_le_r, hK_nn]
  have hKH_le_r : K_ℓ * H_ℓ ≤ r := by
    have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
    nlinarith only [hK1, hH_le_r, hK_nn, hH_nn]
  have hρH2_le_r : ρ * H_ℓ ^ 2 ≤ r := by
    have hH2 : H_ℓ ^ 2 ≤ r := by
      have hH1 : H_ℓ ≤ 1 := hH_le_r.trans (by linarith only [hr_le])
      nlinarith only [hH1, hH_le_r, hH_nn]
    nlinarith only [hρ_le, hH2, hρ_nn, sq_nonneg H_ℓ]
  have hB2_1_le1 : 8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2 ≤ 1 := by
    linarith only [hK2_le_r, hKH_le_r, hρH2_le_r, hr_le]
  have h32_raw := midpointBounded_mul (by linarith only [hρ_le]) hB2_1_le1
    (by linarith only [hρ_le]) hB2_1_le1 hL3 hL2
  have h10_raw := midpointBounded_mul (by linarith only [hρ_le]) hB2_1_le1
    (by linarith only [hρ_le]) hB2_1_le1 hL1 hL0
  have hw2 : ∀ {Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ},
      MidpointBounded (2 * (4 * ρ + 4 * ρ))
        (3 * ((6 * K_ℓ + 126 * ρ * H_ℓ) + (6 * K_ℓ + 126 * ρ * H_ℓ)))
        (3 * ((8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2) +
            (8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2)) +
          (6 * K_ℓ + 126 * ρ * H_ℓ) * (6 * K_ℓ + 126 * ρ * H_ℓ)) Mp Mm M0 →
      MidpointBounded (16 * ρ) (36 * K_ℓ + 756 * ρ * H_ℓ)
        (85 * K_ℓ ^ 2 + 19340 * K_ℓ * H_ℓ + 44000 * ρ * H_ℓ ^ 2) Mp Mm M0 :=
    fun h ↦ midpointBounded_weaken (by linarith only [hρ_nn])
      (by linarith only [hK_nn, hρ_nn, hH_nn])
      (by nlinarith only [hρ_le, hρ_nn, sq_nonneg K_ℓ, sq_nonneg H_ℓ,
        mul_nonneg hK_nn hH_nn]) h
  have h32 := hw2 h32_raw
  have h10 := hw2 h10_raw
  have hB2_2_le1 : 85 * K_ℓ ^ 2 + 19340 * K_ℓ * H_ℓ + 44000 * ρ * H_ℓ ^ 2 ≤ 1 := by
    linarith only [hK2_le_r, hKH_le_r, hρH2_le_r, hr_le]
  have h3210_raw := midpointBounded_mul (by linarith only [hρ_le]) hB2_2_le1
    (by linarith only [hρ_le]) hB2_2_le1 h32 h10
  have hρKH : ρ * (K_ℓ * H_ℓ) ≤ (1 / 1000 : ℝ) * (K_ℓ * H_ℓ) :=
    mul_le_mul_of_nonneg_right hρ_le (mul_nonneg hK_nn hH_nn)
  have hρ2H2 : ρ * (ρ * H_ℓ ^ 2) ≤ (1 / 1000 : ℝ) * (ρ * H_ℓ ^ 2) :=
    mul_le_mul_of_nonneg_right hρ_le (mul_nonneg hρ_nn (sq_nonneg H_ℓ))
  have h3210 := midpointBounded_weaken (r0' := 64 * ρ) (B1' := 216 * K_ℓ + 4536 * ρ * H_ℓ)
    (B2' := 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
    (by linarith only [hρ_nn]) (by linarith only [hK_nn, hρ_nn, hH_nn])
    (by
      have hKH_nn := mul_nonneg hK_nn hH_nn
      have hρH2_nn := mul_nonneg hρ_nn (sq_nonneg H_ℓ)
      nlinarith only [hρKH, hρ2H2, sq_nonneg K_ℓ, hKH_nn, hρH2_nn])
    h3210_raw
  have htel_grp : ∀ Uv : Link4D Nf → H,
      (stapledPathHolonomy Uv ℓ η σ)⁻¹ * longTwoStep Uv y0 ℓ.2 =
        ((Ft Uv 3 *
            ((condStepHol Uv y3 (σ 3) (η (σ 3)) *
                longTwoStep Uv (condStepSite y3 (σ 3) (η (σ 3))) ℓ.2 *
                (condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹)⁻¹ *
              longTwoStep Uv y3 ℓ.2) * (Ft Uv 3)⁻¹) *
          (Ft Uv 2 *
            ((condStepHol Uv y2 (σ 2) (η (σ 2)) *
                longTwoStep Uv (condStepSite y2 (σ 2) (η (σ 2))) ℓ.2 *
                (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹)⁻¹ *
              longTwoStep Uv y2 ℓ.2) * (Ft Uv 2)⁻¹)) *
        ((Ft Uv 1 *
            ((condStepHol Uv y1 (σ 1) (η (σ 1)) *
                longTwoStep Uv (condStepSite y1 (σ 1) (η (σ 1))) ℓ.2 *
                (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹)⁻¹ *
              longTwoStep Uv y1 ℓ.2) * (Ft Uv 1)⁻¹) *
          (Ft Uv 0 *
            ((condStepHol Uv y0 (σ 0) (η (σ 0)) *
                longTwoStep Uv (condStepSite y0 (σ 0) (η (σ 0))) ℓ.2 *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹)⁻¹ *
              longTwoStep Uv y0 ℓ.2) * (Ft Uv 0)⁻¹)) := fun Uv ↦ by
    have hy4 : condStepSite y3 (σ 3) (η (σ 3)) = blockSite4D (Nf := Nf) ℓ.1 η :=
      condStepSite_four_from_dbl_tscm ℓ.1 η σ
    unfold stapledPathHolonomy fwdTransPath
    simp only [Ft, Fin.reduceEq, ↓reduceIte]
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3] at hy4 ⊢
    rw [hy4]
    group
  have hmat_eq : ∀ Uv : Link4D Nf → H,
      (((stapledPathHolonomy Uv ℓ η σ)⁻¹ * longTwoStep Uv y0 ℓ.2).1.1) =
        (((Ft Uv 3 *
            ((condStepHol Uv y3 (σ 3) (η (σ 3)) *
                longTwoStep Uv (condStepSite y3 (σ 3) (η (σ 3))) ℓ.2 *
                (condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹)⁻¹ *
              longTwoStep Uv y3 ℓ.2) * (Ft Uv 3)⁻¹).1.1 *
          (Ft Uv 2 *
            ((condStepHol Uv y2 (σ 2) (η (σ 2)) *
                longTwoStep Uv (condStepSite y2 (σ 2) (η (σ 2))) ℓ.2 *
                (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹)⁻¹ *
              longTwoStep Uv y2 ℓ.2) * (Ft Uv 2)⁻¹).1.1) *
        ((Ft Uv 1 *
            ((condStepHol Uv y1 (σ 1) (η (σ 1)) *
                longTwoStep Uv (condStepSite y1 (σ 1) (η (σ 1))) ℓ.2 *
                (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹)⁻¹ *
              longTwoStep Uv y1 ℓ.2) * (Ft Uv 1)⁻¹).1.1 *
          (Ft Uv 0 *
            ((condStepHol Uv y0 (σ 0) (η (σ 0)) *
                longTwoStep Uv (condStepSite y0 (σ 0) (η (σ 0))) ℓ.2 *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹)⁻¹ *
              longTwoStep Uv y0 ℓ.2) * (Ft Uv 0)⁻¹).1.1)) := fun Uv ↦
    congrArg (fun g : H ↦ g.1.1) (htel_grp Uv)
  rwa [← hmat_eq Up, ← hmat_eq Um, ← hmat_eq U0] at h3210

/-- **`TSCM1b` (`log_stapledLinkNorm_midpoint_diff_le`):**
    Exact midpoint log-convexity remainder bound for `stapledLinkNorm` around **any** non-tree
    background `W_bg` with small fine plaquettes (`‖plaquetteHolonomy4D V_bg p - 1‖_F ≤
    2 * r_plaq`, **zero** small-link assumption on `W_bg`!): translating `probHaar H` by the corner
    2-step wire `longTwoStep U_v (dblSite4D ℓ.1) ℓ.2 ∈ H` and telescoping each closed cell
    ribbon via `TSCM1a` (`lasso_two_step_wire_ratio_eq`) into `4` conjugated lasso steps bounds the
    midpoint deficit of `+Real.log (stapledLinkNorm H (matrixPlaq L) a U_v ℓ)` from below for all
    `a ≥ 0`. -/
theorem log_stapledLinkNorm_midpoint_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G)
    {a r_sf r_plaq : ℝ} (ha : 0 ≤ a) (hrsf : 0 ≤ r_sf) (_hrplaq : 0 ≤ r_plaq)
    (hplaq_bg : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤ 2 * r_plaq)
    (hr_small : 240000 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 10 * r_plaq ≤ 1 / 1000)
    (x y : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf)
    (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf)
    (ℓ : Link4D Nc) :
    let H := carrierRange L
    let d := L.repDim
    let V_bg := nonTreeBgToGroupField L W_bg
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let mid : Fin (blockFibreDim L Nc Nf) → ℝ := fun i ↦ (x i + y i) / 2
    let Up := blockFibreGroupField L Nc Nf V_bg x
    let Um := blockFibreGroupField L Nc Nf V_bg y
    let U0 := blockFibreGroupField L Nc Nf V_bg mid
    let Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
      fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
    let K_ℓ := twoCellPlaqRms hNf V_u Hf ℓ
    let H_ℓ := twoCellLinkRms hNf Hf ℓ
    let ρ := 240000 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 10 * r_plaq
    (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) +
        Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) / 2 -
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ) ≥
      -(a * Real.sqrt (d : ℝ) *
        (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)) := by
  intro H d V_bg V_u mid Up Um U0 Hf K_ℓ H_ℓ ρ
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, _⟩ := blockFibreFields_basic L Nc Nf
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1 := fun e he ↦ by
    dsimp only [V_bg]; unfold nonTreeBgToGroupField
    rw [extendTreeOne_mem_tree_tscm _ he]; rfl
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0 := fun e he ↦ by
    dsimp only [Hf]; rw [hf_tree (x - y) e he, smul_zero]
  set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
  have hr_sf_m_nn : 0 ≤ r_sf_m :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hρ_eq : 120000 * r_sf_m + 10 * r_plaq = ρ := by dsimp only [ρ, r_sf_m]; ring
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  have hslice_norm : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  set Mf := blockFibreLieField L Nc Nf mid
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    rw [← hf_smul, ← hf_add, h1]
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
        blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
      rw [hf_add, hf_smul, neg_smul]; abel
    rw [h2, h1]
  have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      have hm_n := hslice_norm hmid_in k
      have hsub_eq : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
          WithLp.toLp 2 (coordBlockSlice x k) - WithLp.toLp 2 (coordBlockSlice y k) := by
        ext j; rfl
      rw [hsub_eq]
      have hd_n := (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k) (hslice_norm hy k))
      dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
    · have hMf0 : Mf e = 0 := hf_tree mid e (not_not.mp he)
      have hHf0 : Hf e = 0 := hH_tree e (not_not.mp he)
      rw [hMf0, hHf0, frobNorm_zero, add_zero]
      exact hr_sf_m_nn
  have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
    dsimp only [Hf]
    rw [Matrix.conjTranspose_smul, star_trivial, hf_skew, smul_neg]
  have hlink_val : ∀ (v : Fin (K * m) → ℝ) (e : Link4D Nf),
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
  have hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXp e]; exact hlink_val x e
  have hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXm e]; exact hlink_val y e
  have hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ hlink_val mid e
  have hR_mb :
      ∀ {η : Fin 4 → Bool} (_hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)),
      MidpointBounded (64 * ρ) (216 * K_ℓ + 4536 * ρ * H_ℓ)
        (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
        (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
          longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
          longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) :=
    fun {η} hη σ ↦ by
      have hmb := stapledRibbon_midpointBounded_opaque H hNf V_bg Up Um U0 Mf Hf
        hr_sf_m_nn _hrplaq (by rwa [hρ_eq]) hplaq_bg hV_tree hH_tree hMH_norm hHf_skew
        hUp_val hUm_val hU0_val ℓ hη σ
      dsimp only at hmb
      rwa [hρ_eq] at hmb
  have hnorm_shift : ∀ Uv : Link4D Nf → H,
      stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
        ∫ w : H, Real.exp ((a / 192) *
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Uv ℓ η σ)⁻¹ *
              longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) ∂(probHaar H) :=
    fun Uv ↦ by
      unfold stapledLinkNorm
      set g0 : H := longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
      have hmp := probHaar_mul_left H g0
      have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
      have hf_c :
          Continuous (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v)) := by
        simp_rw [stapledLinkAct_def]
        exact Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
            hH_c.comp (continuous_const.mul continuous_id)))
      have hsm : AEStronglyMeasurable
          (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v))
          (Measure.map (fun w : H ↦ g0 * w) (probHaar H)) := by
        rw [hmp]; exact hf_c.measurable.aestronglyMeasurable
      have him := integral_map (measurable_const_mul g0).aemeasurable hsm
      rw [hmp] at him
      rw [him]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp only [stapledLinkAct_def, mul_assoc]
  rw [hnorm_shift Up, hnorm_shift Um, hnorm_shift U0]
  have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hA_cont : ∀ Uv : Link4D Nf → H, Continuous (fun w : H ↦ (a / 192) *
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy Uv ℓ η σ)⁻¹ *
          longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) :=
    fun Uv ↦ continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ hH_c.comp (continuous_const.mul continuous_id))
  refine log_prob_integral_midpoint_ge_neg_sup (probHaar H) (hA_cont Up) (hA_cont Um) (hA_cont U0)
    (fun w ↦ ?_)
  set B2_max : ℝ := 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2
  have hpt_path : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
        (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2 ≤
        Real.sqrt (d : ℝ) * B2_max := fun η hη σ ↦ by
    set Rp := ((stapledPathHolonomy Up ℓ η σ)⁻¹ *
      longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    set Rm := ((stapledPathHolonomy Um ℓ η σ)⁻¹ *
      longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    set R0 := ((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
      longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    have hdiff : matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
        (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2 =
        -(Matrix.trace (((1 / 2 : ℝ) • (Rp + Rm) - R0) * w.1.1)).re := by
      change (Matrix.trace (R0 * w.1.1)).re -
          ((Matrix.trace (Rp * w.1.1)).re + (Matrix.trace (Rm * w.1.1)).re) / 2 = _
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
    rw [hdiff]
    have htr := abs_re_trace_mul_unitary_le_tscm ((1 / 2 : ℝ) • (Rp + Rm) - R0) w.1
    have hb2 := (hR_mb hη σ).2.2
    exact (neg_le_abs _).trans
      (htr.trans (mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg _)))
  have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
  have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hsum_diff : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
      ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
        (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 ≤
      192 * (Real.sqrt (d : ℝ) * B2_max) := by
    have hlhs : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
            longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
        ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
              longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
              longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 =
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
              longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
            (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
                longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
              matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
                longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2) := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    rw [hlhs]
    exact (Finset.sum_le_sum fun η hη ↦
      Finset.sum_le_sum fun σ _ ↦ hpt_path η hη σ).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, hcard_p, hcard_f, nsmul_eq_mul]; ring)
  have hrew : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
      ((a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 =
      (a / 192) * ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
            longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
        ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
              longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
              longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2) := by ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hsum_diff (div_nonneg ha (by norm_num))).trans_eq (by ring)

end CovariantPlaqAndStapledNorm

/-!
## Section 2 (`TSCM2`): Exact Curved `stapledChartNegLogDensity` Strong Midpoint Convexity Around
   Small-Plaquette / Aligned Non-Tree Toron Backgrounds
-/

section ToronStapledMidpointConvexity

private lemma sum_plaq_four_links_le_twentyFour_tscm {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (f : Link4D Nf → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (∑ p : Plaquette4D Nf,
        (f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
          f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D Nf, f e := by
  have hshift_sum : ∀ (μ ν : Fin 4),
      (∑ y : Site4D Nf, f (shiftSite4D y μ, ν)) = ∑ y : Site4D Nf, f (y, ν) :=
    fun μ ν ↦ by
    let eqv : Site4D Nf ≃ Site4D Nf :=
      { toFun := fun y ↦ shiftSite4D y μ
        invFun := fun y ↦ Function.update y μ (y μ - 1)
        left_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp eqv (fun y ↦ f (y, ν))
  have hsingle_ax : ∀ (μ : Fin 4),
      (∑ y : Site4D Nf, f (y, μ)) ≤ ∑ e : Link4D Nf, f e := fun μ ↦ by
    rw [Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun y _ ↦ hf (y, ν))
      (Finset.mem_univ μ)
  rw [Fintype.sum_prod_type_right]
  have hplane : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2))) ≤
        4 * ∑ e : Link4D Nf, f e := fun pq ↦ by
    simp only [Finset.sum_add_distrib, hshift_sum]
    linarith [hsingle_ax pq.1.1, hsingle_ax pq.1.2]
  have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2)))
      ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, 4 * ∑ e : Link4D Nf, f e :=
        Finset.sum_le_sum fun pq _ ↦ hplane pq
    _ = 24 * ∑ e : Link4D Nf, f e := by
        simp only [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring

private lemma re_trace_inv_mul_eq_mul_inv {d : ℕ} (g v : unitaryGroup (Fin d) ℂ) :
    (Matrix.trace ((g⁻¹ * v).1)).re =
      (Matrix.trace (g.1 * ((v⁻¹ : unitaryGroup (Fin d) ℂ).1))).re := by
  have h1 : ((g⁻¹ * v)⁻¹ : unitaryGroup (Fin d) ℂ) = v⁻¹ * g := by group
  have h2 : (Matrix.trace (((g⁻¹ * v)⁻¹ : unitaryGroup (Fin d) ℂ).1)).re =
      (Matrix.trace ((g⁻¹ * v).1)).re := by
    rw [unitary_inv_val_eq_star, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [← h2, h1]
  change (Matrix.trace (((v⁻¹ : unitaryGroup (Fin d) ℂ).1) * g.1)).re = _
  rw [Matrix.trace_mul_comm]

private def wire1Curl {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  let e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
  let e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
  let P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
  let P2 := P1 * V_u e_ex
  P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
    P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)

private lemma fwdTransPath_one_of_tree_one {H_grp : Type*} [Group H_grp]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Uv : Link4D Nf → H_grp}
    (htr_one : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Uv e = 1)
    (w : Site4D Nc) (η : Fin 4 → Bool) :
    fwdTransPath Uv (dblSite4D (Nf := Nf) w) η 1 = 1 := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 0 (η 0 || ζ0 0)
  let ζ2 : Fin 4 → Bool := Function.update ζ1 1 (η 1 || ζ1 1)
  let ζ3 : Fin 4 → Bool := Function.update ζ2 2 (η 2 || ζ2 2)
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
    (blockSite4D_zeroParity w).symm
  have hs0 : condStepSite (blockSite4D (Nf := Nf) w ζ0) 0 (η 0) =
      blockSite4D (Nf := Nf) w ζ1 :=
    condStepSite_blockSite4D_false_tscm w (η 0) (fun _ ↦ rfl)
  have hs1 : condStepSite (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) =
      blockSite4D (Nf := Nf) w ζ2 :=
    condStepSite_blockSite4D_false_tscm w (η 1)
      (fun _ ↦ Function.update_of_ne (by decide) _ _)
  have hs2 : condStepSite (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) =
      blockSite4D (Nf := Nf) w ζ3 :=
    condStepSite_blockSite4D_false_tscm w (η 2) (fun _ ↦ by
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)])
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [hy0, hs0, hs1, hs2]
  have c0 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ0) 0 (η 0) = 1 := by
    cases η 0
    · rfl
    · exact htr_one _ (mem_treeLinkFinset_of_tail_false w fun _ _ ↦ rfl)
  have c1 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) = 1 := by
    cases η 1
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      exact Function.update_of_ne (ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 1) hρ))
        _ _
  have c2 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) = 1 := by
    cases η 2
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      have hr1 : ρ ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 2) hρ)
      have hr0 : ρ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 2) hρ)
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr1, Function.update_of_ne hr0]
  have c3 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ3) 3 (η 3) = 1 := by
    cases η 3
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      have hr2 : ρ ≠ 2 := ne_of_gt (lt_of_lt_of_le (by decide : (2 : Fin 4) < 3) hρ)
      have hr1 : ρ ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 3) hρ)
      have hr0 : ρ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 3) hρ)
      dsimp [ζ3, ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr2, Function.update_of_ne hr1, Function.update_of_ne hr0]
  rw [c0, c1, c2, c3]; group

private lemma wilsonAction4D_toron_midpoint_opaque {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {β r_sf_m r_plaq : ℝ} (hβ : 0 ≤ β) (hr_sf_m_nn : 0 ≤ r_sf_m) (hrplaq : 0 ≤ r_plaq)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hplaq_bg : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-wilsonAction4D pl β U0) ≤
      ((-wilsonAction4D pl β Up) + (-wilsonAction4D pl β Um)) / 2 -
        (β / 2) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2) +
        96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
  intro pl V_u r
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    have hm := hMH_norm e
    have hnn := frobNorm_nonneg (Mf e)
    linarith only [hm, hnn]
  obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
    link_normMidTuple_fwd_inv_opaque H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hplaq_pt : ∀ p : Plaquette4D Nf,
      (pl (plaquetteHolonomy4D Up p) + pl (plaquetteHolonomy4D Um p)) / 2 -
        pl (plaquetteHolonomy4D U0 p) ≤
      -(1 / 2 : ℝ) * frobNorm (covPlaqCurl V_u Hf p) ^ 2 +
        4 * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
            frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := fun p ↦ by
    set e1 : Link4D Nf := (p.1, p.2.1.1)
    set e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    set e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    set e4 : Link4D Nf := (p.1, p.2.1.2)
    obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e1
    set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e1
    obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e2
    set P2 := P1 * V_u e2
    obtain ⟨Ep3, Em3, E03, hp3, hm3, h03, hnt3⟩ := hsingle_inv P2 e3
    set P3 := P2 * (V_u e3)⁻¹
    obtain ⟨Ep4, Em4, E04, hp4, hm4, h04, hnt4⟩ := hsingle_inv P3 e4
    set P_bg : unitaryGroup (Fin d) ℂ := P3 * (V_u e4)⁻¹
    have hP_bg_eq : P_bg = (plaquetteHolonomy4D V_bg p).1 := by
      dsimp only [P_bg, P3, P2, P1, plaquetteHolonomy4D, V_u, e1, e2, e3, e4]
      rw [one_mul]; rfl
    have hB_sum : frobNorm (Hf e1) + frobNorm (Hf e2) +
        frobNorm (Hf e3) + frobNorm (Hf e4) ≤ r := by
      dsimp only [r]
      have b1 := hHf_le_r e1
      have b2 := hHf_le_r e2
      have b3 := hHf_le_r e3
      have b4 := hHf_le_r e4
      linarith only [b1, b2, b3, b4, hr_sf_m_nn]
    obtain ⟨h1234, _⟩ := four_factor_rails_midpointBounded P_bg hr_nn
      (by dsimp only [r]; linarith only [hr_le]) hB_sum (by rw [hP_bg_eq]; exact hplaq_bg p)
      hnt1 hnt2 hnt3 hnt4
    have hprod_eq : ∀ (Uv : Link4D Nf → H) (E1v E2v E3v E4v : Matrix (Fin d) (Fin d) ℂ),
        (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e1).1.1 = E1v * P1.1 →
        P1.1 * (Uv e2).1.1 = E2v * P2.1 →
        P2.1 * ((Uv e3)⁻¹).1.1 = E3v * P3.1 →
        P3.1 * ((Uv e4)⁻¹).1.1 = E4v * P_bg.1 →
        (plaquetteHolonomy4D Uv p).1.1 = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 :=
      fun Uv E1v E2v E3v E4v g1 g2 g3 g4 ↦ by
        change (1 : Matrix (Fin d) (Fin d) ℂ) * (Uv e1).1.1 = E1v * P1.1 at g1
        rw [Matrix.one_mul] at g1
        change (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 = _
        calc (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1
            = ((E1v * (P1.1 * (Uv e2).1.1)) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 := by
                rw [g1, Matrix.mul_assoc E1v P1.1]
          _ = ((E1v * E2v) * (P2.1 * ((Uv e3)⁻¹).1.1)) * ((Uv e4)⁻¹).1.1 := by
                rw [g2]; simp only [Matrix.mul_assoc]
          _ = ((E1v * E2v) * E3v) * (P3.1 * ((Uv e4)⁻¹).1.1) := by
                rw [g3]; simp only [Matrix.mul_assoc]
          _ = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 := by
                rw [g4]; simp only [Matrix.mul_assoc]
    have htr := re_trace_of_normMidTuple_mul_near_one P_bg
      (by linarith only [frobNorm_nonneg (Hf e1), frobNorm_nonneg (Hf e2),
        frobNorm_nonneg (Hf e3), frobNorm_nonneg (Hf e4)])
      hr_nn (by norm_num) (by dsimp only [r]; linarith only [hr_le])
      (by rw [hP_bg_eq]; exact hplaq_bg p) h1234
    rw [← hprod_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
      ← hprod_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
      ← hprod_eq U0 _ _ _ _ h01 h02 h03 h04] at htr
    set a1 := frobNorm (Hf e1)
    set a2 := frobNorm (Hf e2)
    set a3 := frobNorm (Hf e3)
    set a4 := frobNorm (Hf e4)
    have hcs4 : (a1 + a2 + a3 + a4) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
      nlinarith only [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
        sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
    have hc_nn : 0 ≤ 285 * (d : ℝ) * r + 2 * (2 + 2) * r_plaq :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_nn) hr_nn)
        (mul_nonneg (by norm_num) hrplaq)
    have hm_cs := mul_le_mul_of_nonneg_left hcs4 hc_nn
    dsimp only [pl]
    change _ ≤ -(1 / 2 : ℝ) * frobNorm (covPlaqCurl V_u Hf p) ^ 2 + _ at htr
    linarith only [htr, hm_cs]
  have hsum_pl := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hplaq_pt p
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at hsum_pl
  have h24 := sum_plaq_four_links_le_twentyFour_tscm (fun e ↦ frobNorm (Hf e) ^ 2)
    (fun _ ↦ sq_nonneg _)
  have hc4_nn : 0 ≤ 4 * (285 * (d : ℝ) * r + 8 * r_plaq) :=
    mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_nn) hr_nn)
        (mul_nonneg (by norm_num) hrplaq))
  have hm24 := mul_le_mul_of_nonneg_left h24 hc4_nn
  simp only [Finset.sum_add_distrib] at hm24
  have hm24_alg : 4 * (285 * (d : ℝ) * r + 8 * r_plaq) *
      (24 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      96 * (285 * (d : ℝ) * r + 8 * r_plaq) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by ring
  rw [hm24_alg] at hm24
  have hcomb : (∑ p : Plaquette4D Nf, pl (plaquetteHolonomy4D Up p) +
        ∑ p : Plaquette4D Nf, pl (plaquetteHolonomy4D Um p)) / 2 -
      ∑ p : Plaquette4D Nf, pl (plaquetteHolonomy4D U0 p) ≤
      -(1 / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2) +
        96 * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by linarith only [hsum_pl, hm24]
  have hmβ := mul_le_mul_of_nonneg_left hcomb hβ
  unfold wilsonAction4D
  linarith only [hmβ]

private lemma stapledLinkAct_toron_midpoint_opaque {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → H) (VH : Link4D Nc → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {a r_sf_m r_align : ℝ} (ha_nn : 0 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hUm_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Um e = 1)
    (hU0_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U0 e = 1)
    (halign_bg : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ 2 * r_align)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-stapledLinkAct pl a U0 ℓ (VH ℓ)) ≤
      ((-stapledLinkAct pl a Up ℓ (VH ℓ)) +
        (-stapledLinkAct pl a Um ℓ (VH ℓ))) / 2 -
      (a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) +
      100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms hNf Hf ℓ) ^ 2 := by
  intro pl V_u r
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    have hm := hMH_norm e
    have hnn := frobNorm_nonneg (Mf e)
    linarith only [hm, hnn]
  obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
    link_normMidTuple_fwd_inv_opaque H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  set H_ℓ := twoCellLinkRms hNf Hf ℓ
  have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
  have hcond_fwd_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
      (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * ((condStepHol Up y_s ν b).1.1) = Ep * (P * condStepHol V_u y_s ν b).1 ∧
        P.1 * ((condStepHol Um y_s ν b).1.1) = Em * (P * condStepHol V_u y_s ν b).1 ∧
        P.1 * ((condStepHol U0 y_s ν b).1.1) = E0 * (P * condStepHol V_u y_s ν b).1 ∧
        NormMidTuple r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
    fun P y_s ν b hb_le ↦ by
      cases b
      · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hH_nn
            (normMidTuple_one (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
              (mul_nonneg zero_le_two hr_nn))⟩ <;>
        · simp [condStepHol]
      · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_fwd P (y_s, ν)
        exact ⟨Ep, Em, E0, _, hp, hm, h0,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
  have hcond_inv_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
      (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
          Ep * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
        P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
          Em * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
        P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
          E0 * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
        NormMidTuple r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
    fun P y_s ν b hb_le ↦ by
      cases b
      · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hH_nn
            (normMidTuple_one (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
              (mul_nonneg zero_le_two hr_nn))⟩ <;>
        · simp [condStepHol]
      · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_inv P (y_s, ν)
        exact ⟨Ep, Em, E0, _, hp, hm, h0,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
  have hH_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ := fun ξ ν ↦ by
    dsimp only [H_ℓ, twoCellLinkRms]
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_blockLinkFinset_tscm hNf ℓ.1 ξ ν))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hH_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ :=
    fun ξ ν ↦ by
      dsimp only [H_ℓ, twoCellLinkRms]
      apply Real.le_sqrt_of_sq_le
      exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
          (fun _ _ ↦ sq_nonneg _)
          (mem_blockLinkFinset_tscm hNf (shiftSite4D ℓ.1 ℓ.2) ξ ν))
  have h10H_le_r : 10 * H_ℓ ≤ r := by
    have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
      let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
        fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
      have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
        have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
          Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
          rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
        · rfl
      have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
    have hsum_w : ∀ w : Site4D Nc,
        (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * r_sf_m ^ 2 :=
      fun w ↦ by
      calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
          ≤ ∑ _e ∈ blockLinkFinset hNf w, r_sf_m ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hHf_le_r e) 2
        _ = ((blockLinkFinset hNf w).card : ℝ) * r_sf_m ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 64 * r_sf_m ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
    have hsq : (10 * H_ℓ) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow]
      dsimp only [H_ℓ, twoCellLinkRms]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      dsimp only [r]
      nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
    exact (abs_le_of_sq_le_sq' hsq hr_nn).2
  have hpt_ησ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      (pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
          pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
        pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ) ≤
      (if σ = 1 then -(1 / 2 : ℝ) * frobNorm (wire1Curl V_u Hf ℓ η) ^ 2 else 0) +
        100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := fun η hη σ ↦ by
    have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have htr_eq : ∀ Uv : Link4D Nf → H,
        pl ((stapledPathHolonomy Uv ℓ η σ)⁻¹ * VH ℓ) =
          (Matrix.trace ((stapledPathHolonomy Uv ℓ η σ).1.1 *
            (((VH ℓ)⁻¹ : H).1.1))).re :=
      fun Uv ↦ re_trace_inv_mul_eq_mul_inv (stapledPathHolonomy Uv ℓ η σ).1 (VH ℓ).1
    rw [htr_eq Up, htr_eq Um, htr_eq U0]
    set P_bg : unitaryGroup (Fin d) ℂ :=
      (stapledPathHolonomy V_bg ℓ η σ).1 * ((VH ℓ)⁻¹).1
    have hP_bg_norm : frobNorm (P_bg.1 - 1) ≤ 2 * r_align := by
      set W_u : unitaryGroup (Fin d) ℂ := (VH ℓ).1
      have hgrp : W_u⁻¹ * P_bg⁻¹ * (W_u⁻¹)⁻¹ =
          ((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1 := by
        dsimp only [P_bg, W_u]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        group
      have hconj_id : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
            (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1) *
            (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
          (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1 := by
        have hw1 : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
            (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
          congrArg Subtype.val (mul_inv_cancel (W_u⁻¹))
        have hwm : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
            (P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1 *
            (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
            (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) := by
          rw [← hgrp]; rfl
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hwm, hw1]
      rw [← frobNorm_unitary_inv_sub_one_tscm P_bg,
        ← frobNorm_unitary_conj_tscm (W_u⁻¹) (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1),
        hconj_id]
      exact halign_bg ℓ η hη σ
    by_cases hσ1 : σ = 1
    · subst hσ1
      rw [ite_true_tscm _ rfl]
      have hpath_up : stapledPathHolonomy Up ℓ η 1 =
          longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
        unfold stapledPathHolonomy
        rw [fwdTransPath_one_of_tree_one hUp_tr1 ℓ.1 η,
          fwdTransPath_one_of_tree_one hUp_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
      have hpath_um : stapledPathHolonomy Um ℓ η 1 =
          longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
        unfold stapledPathHolonomy
        rw [fwdTransPath_one_of_tree_one hUm_tr1 ℓ.1 η,
          fwdTransPath_one_of_tree_one hUm_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
      have hpath_u0 : stapledPathHolonomy U0 ℓ η 1 =
          longTwoStep U0 (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
        unfold stapledPathHolonomy
        rw [fwdTransPath_one_of_tree_one hU0_tr1 ℓ.1 η,
          fwdTransPath_one_of_tree_one hU0_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
      have hpath_bg : stapledPathHolonomy V_bg ℓ η 1 =
          longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
        unfold stapledPathHolonomy
        rw [fwdTransPath_one_of_tree_one hV_tr1 ℓ.1 η,
          fwdTransPath_one_of_tree_one hV_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
      rw [hpath_up, hpath_um, hpath_u0]
      set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
      set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
      obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e_in
      set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
      obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
      have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
      have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
        dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_tscm ℓ.1 hημ]
        exact hH_z _ ℓ.2
      have h1w := normMidTuple_weaken hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
        le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
      have h2w := normMidTuple_weaken hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
        le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
      have h12 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by dsimp only [r]; linarith only [hr_le]) h1w h2w
      have h12w := normMidTuple_weaken hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
        (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
        (by linarith only [hH_nn]) h12
      have htr := re_trace_of_normMidTuple_mul_near_one P_bg (mul_nonneg (by norm_num) hH_nn) hr_nn
        (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm h12w
      have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 : Matrix (Fin d) (Fin d) ℂ),
          (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e_in).1.1 = E1 * P1.1 →
          P1.1 * (Uv e_ex).1.1 = E2 * (P1 * V_u e_ex).1 →
          (longTwoStep Uv (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 *
              (((VH ℓ)⁻¹ : H).1.1) = (E1 * E2) * P_bg.1 :=
        fun Uv E1 E2 g1 g2 ↦ by
          change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at g1
          rw [Matrix.one_mul] at g1
          change ((Uv e_in).1.1 * (Uv e_ex).1.1) * (((VH ℓ)⁻¹ : H).1.1) = _
          rw [g1, Matrix.mul_assoc E1 P1.1, g2]
          dsimp only [P_bg]; rw [hpath_bg]
          dsimp only [P1, V_u, longTwoStep, e_in, e_ex]
          rw [one_mul]; simp only [Matrix.mul_assoc]; rfl
      rw [← hmul_eq Up _ _ hp1 hp2, ← hmul_eq Um _ _ hm1 hm2,
        ← hmul_eq U0 _ _ h01 h02] at htr
      exact htr.trans_eq (by dsimp only [wire1Curl, P1, e_in, e_ex]; ring)
    · rw [ite_false_tscm _ hσ1, zero_add]
      let ζ0 : Fin 4 → Bool := fun _ ↦ false
      let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
      let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
      let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
      have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
        have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ1, ζ0, hne]
      have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
        have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
        have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ2, ζ1, ζ0, hne21, hne20]
      have hf4_fwd : ∀ (P : unitaryGroup (Fin d) ℂ),
          ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
            P.1 * (fwdTransPath Up (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
              Ep * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
            P.1 * (fwdTransPath Um (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
              Em * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
            P.1 * (fwdTransPath U0 (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
              E0 * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
            NormMidTuple r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf := fun P ↦ by
        set y0 := dblSite4D (Nf := Nf) ℓ.1
        set y1 := condStepSite y0 (σ 0) (η (σ 0))
        set y2 := condStepSite y1 (σ 1) (η (σ 1))
        set y3 := condStepSite y2 (σ 2) (η (σ 2))
        have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
        have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
          dsimp only [y1]; rw [hy0]
          exact condStepSite_blockSite4D_false_tscm ℓ.1 _ (fun _ ↦ rfl)
        have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
          dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_tscm ℓ.1 _ h1_ν
        have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
          dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_tscm ℓ.1 _ h2_ν
        obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
          hcond_fwd_ℓ P y0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hy0]; exact hH_z ζ0 _)
        set P1 := P * condStepHol V_u y0 (σ 0) (η (σ 0))
        obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
          hcond_fwd_ℓ P1 y1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hy1]; exact hH_z ζ1 _)
        set P2 := P1 * condStepHol V_u y1 (σ 1) (η (σ 1))
        obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
          hcond_fwd_ℓ P2 y2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hy2]; exact hH_z ζ2 _)
        set P3 := P2 * condStepHol V_u y2 (σ 2) (η (σ 2))
        obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4⟩ :=
          hcond_fwd_ℓ P3 y3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hy3]; exact hH_z ζ3 _)
        have h12 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le]) hH_nn hH_nn
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
        have h34 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le]) hH_nn hH_nn
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
        have h1234 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le])
          (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h12 h34
        have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
            P.1 * (condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 = E1 * P1.1 →
            P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1 = E2 * P2.1 →
            P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1 = E3 * P3.1 →
            P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 =
              E4 * (P3 * condStepHol V_u y3 (σ 3) (η (σ 3))).1 →
            P.1 * (fwdTransPath Uv y0 η σ).1.1 =
              ((E1 * E2) * (E3 * E4)) * (P * (fwdTransPath V_bg y0 η σ).1).1 :=
          fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
            have hbg_u : (fwdTransPath V_bg y0 η σ).1 =
                condStepHol V_u y0 (σ 0) (η (σ 0)) *
                  condStepHol V_u y1 (σ 1) (η (σ 1)) *
                  condStepHol V_u y2 (σ 2) (η (σ 2)) *
                  condStepHol V_u y3 (σ 3) (η (σ 3)) := by
              unfold fwdTransPath
              have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                  (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                cases b <;> rfl
              change (condStepHol V_bg y0 (σ 0) (η (σ 0))).1 *
                (condStepHol V_bg y1 (σ 1) (η (σ 1))).1 *
                (condStepHol V_bg y2 (σ 2) (η (σ 2))).1 *
                (condStepHol V_bg y3 (σ 3) (η (σ 3))).1 = _
              rw [hc, hc, hc, hc]
            rw [hbg_u]
            change P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
              (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
              (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
              (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) = _
            calc P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
                    (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
                    (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                    (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1)
                = ((E1 * (P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1)) *
                    (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                    (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                    simp only [← Matrix.mul_assoc]; rw [g1]
              _ = ((E1 * E2) * (P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1)) *
                    (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                    rw [g2]; simp only [Matrix.mul_assoc]
              _ = ((E1 * E2) * E3) * (P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) := by
                    rw [g3]; simp only [Matrix.mul_assoc]
              _ = _ := by
                    rw [g4]; dsimp only [P3, P2, P1]
                    simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
          (E01 * E02) * (E03 * E04), _,
          hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
          hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
          hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h1234⟩
      have hf4_inv : ∀ (P : unitaryGroup (Fin d) ℂ),
          ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
            P.1 * (((fwdTransPath Up (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ)⁻¹ : H).1.1) =
              Ep * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ).1)⁻¹).1 ∧
            P.1 * (((fwdTransPath Um (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ)⁻¹ : H).1.1) =
              Em * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ).1)⁻¹).1 ∧
            P.1 * (((fwdTransPath U0 (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ)⁻¹ : H).1.1) =
              E0 * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ).1)⁻¹).1 ∧
            NormMidTuple r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf := fun P ↦ by
        set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
        set z1 := condStepSite z0 (σ 0) (η (σ 0))
        set z2 := condStepSite z1 (σ 1) (η (σ 1))
        set z3 := condStepSite z2 (σ 2) (η (σ 2))
        have hz0 : z0 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ0 :=
          (blockSite4D_zeroParity _).symm
        have hz1 : z1 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ1 := by
          dsimp only [z1]; rw [hz0]
          exact condStepSite_blockSite4D_false_tscm _ _ (fun _ ↦ rfl)
        have hz2 : z2 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ2 := by
          dsimp only [z2]; rw [hz1]; exact condStepSite_blockSite4D_false_tscm _ _ h1_ν
        have hz3 : z3 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ3 := by
          dsimp only [z3]; rw [hz2]; exact condStepSite_blockSite4D_false_tscm _ _ h2_ν
        obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
          hcond_inv_ℓ P z3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hz3]; exact hH_z1 ζ3 _)
        set P1 := P * (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹
        obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
          hcond_inv_ℓ P1 z2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hz2]; exact hH_z1 ζ2 _)
        set P2 := P1 * (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹
        obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
          hcond_inv_ℓ P2 z1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hz1]; exact hH_z1 ζ1 _)
        set P3 := P2 * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
        obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4⟩ :=
          hcond_inv_ℓ P3 z0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hz0]; exact hH_z1 ζ0 _)
        have h12 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le]) hH_nn hH_nn
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
        have h34 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le]) hH_nn hH_nn
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
        have h1234 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le])
          (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h12 h34
        have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
            P.1 * (((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) = E1 * P1.1 →
            P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) = E2 * P2.1 →
            P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = E3 * P3.1 →
            P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
              E4 * (P3 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
            P.1 * (((fwdTransPath Uv z0 η σ)⁻¹ : H).1.1) =
              ((E1 * E2) * (E3 * E4)) * (P * ((fwdTransPath V_bg z0 η σ).1)⁻¹).1 :=
          fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
            have hinv_uv : (fwdTransPath Uv z0 η σ)⁻¹ =
                ((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ *
                  (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹) *
                ((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹) := by
              unfold fwdTransPath; dsimp only [z0, z1, z2, z3]; group
            have hinv_u : ((fwdTransPath V_bg z0 η σ).1)⁻¹ =
                (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹ *
                  (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ *
                  (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹ := by
              have hbg_u : (fwdTransPath V_bg z0 η σ).1 =
                  condStepHol V_u z0 (σ 0) (η (σ 0)) *
                    condStepHol V_u z1 (σ 1) (η (σ 1)) *
                    condStepHol V_u z2 (σ 2) (η (σ 2)) *
                    condStepHol V_u z3 (σ 3) (η (σ 3)) := by
                unfold fwdTransPath
                have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                    (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                  cases b <;> rfl
                change (condStepHol V_bg z0 (σ 0) (η (σ 0))).1 *
                  (condStepHol V_bg z1 (σ 1) (η (σ 1))).1 *
                  (condStepHol V_bg z2 (σ 2) (η (σ 2))).1 *
                  (condStepHol V_bg z3 (σ 3) (η (σ 3))).1 = _
                rw [hc, hc, hc, hc]
              rw [hbg_u]; group
            rw [hinv_uv, hinv_u]
            change P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
              (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
              ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) = _
            calc P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
                    (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
                    ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                      (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)))
                = (E1 * (P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1))) *
                    ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                      (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) := by
                    simp only [← Matrix.mul_assoc]; rw [g1]
              _ = ((E1 * E2) *
                    (P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1))) *
                    (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) := by
                    rw [g2]; simp only [Matrix.mul_assoc]
              _ = (((E1 * E2) * E3) *
                    (P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) := by
                    rw [g3]; simp only [Matrix.mul_assoc]
              _ = _ := by
                    rw [g4]; dsimp only [P3, P2, P1]
                    simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
          (E01 * E02) * (E03 * E04), _,
          hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
          hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
          hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
          normMidTuple_weaken hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h1234⟩
      obtain ⟨EpF, EmF, E0F, KF, hpF, hmF, h0F, hntF⟩ := hf4_fwd 1
      set PF := (1 : unitaryGroup (Fin d) ℂ) *
        (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1
      set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
      set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
      obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd PF e_in
      set P1 := PF * V_u e_in
      obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
      set PL := P1 * V_u e_ex
      obtain ⟨EpR, EmR, E0R, KR, hpR, hmR, h0R, hntR⟩ := hf4_inv PL
      have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
      have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
        dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_tscm ℓ.1 hημ]
        exact hH_z _ ℓ.2
      have h1w := normMidTuple_weaken hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
        le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
      have h2w := normMidTuple_weaken hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
        le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
      have hL2 := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by dsimp only [r]; linarith only [hr_le]) h1w h2w
      have hLw := normMidTuple_weaken hr_nn (c0' := 18) (c1' := 48) (c2' := 285) (cz' := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl hL2
      have hFL := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le])
        (mul_nonneg (by norm_num) hH_nn) (add_nonneg hH_nn hH_nn)
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by dsimp only [r]; linarith only [hr_le]) hntF hLw
      have hFLw := normMidTuple_weaken hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl hFL
      have hRw := normMidTuple_weaken hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl hntR
      have hFLR := normMidTuple_mul hr_nn (by dsimp only [r]; linarith only [hr_le])
        (by linarith only [hH_nn]) (mul_nonneg (by norm_num) hH_nn)
        (by linarith only [h10H_le_r])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by dsimp only [r]; linarith only [hr_le]) hFLw hRw
      have hFLRw := normMidTuple_weaken hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
        (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
        (by linarith only [hH_nn]) hFLR
      have htr := re_trace_of_normMidTuple_mul_near_one P_bg (mul_nonneg (by norm_num) hH_nn) hr_nn
        (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm hFLRw
      have hmul_tot : ∀ (Uv : Link4D Nf → H)
          (EF E1 E2 ER : Matrix (Fin d) (Fin d) ℂ),
          (1 : unitaryGroup (Fin d) ℂ).1 *
            (fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 = EF * PF.1 →
          PF.1 * (Uv e_in).1.1 = E1 * P1.1 →
          P1.1 * (Uv e_ex).1.1 = E2 * PL.1 →
          PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
            η σ)⁻¹ : H).1.1) =
            ER * (PL * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ).1)⁻¹).1 →
          (stapledPathHolonomy Uv ℓ η σ).1.1 * (((VH ℓ)⁻¹ : H).1.1) =
            ((EF * (E1 * E2)) * ER) * P_bg.1 :=
        fun Uv EF E1 E2 ER gF g1 g2 gR ↦ by
          change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at gF
          rw [Matrix.one_mul] at gF
          change (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
            ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
            (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) = _
          calc (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
                  ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
                  (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                    η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1)
              = ((EF * ((PF.1 * (Uv e_in).1.1) * (Uv e_ex).1.1)) *
                  (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                    η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) := by
                  rw [gF]; simp only [Matrix.mul_assoc]
            _ = ((EF * (E1 * E2)) *
                  (PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                    η σ)⁻¹ : H).1.1))) * (((VH ℓ)⁻¹ : H).1.1) := by
                  rw [g1, Matrix.mul_assoc E1 P1.1, g2]; simp only [Matrix.mul_assoc]
            _ = _ := by
                  rw [gR]
                  dsimp only [P_bg, PL, P1, PF, V_u, e_in, e_ex]
                  unfold stapledPathHolonomy longTwoStep
                  simp only [one_mul, Subgroup.coe_mul, InvMemClass.coe_inv,
                    Submonoid.coe_mul, Matrix.mul_assoc]
      rw [← hmul_tot Up _ _ _ _ hpF hp1 hp2 hpR,
        ← hmul_tot Um _ _ _ _ hmF hm1 hm2 hmR,
        ← hmul_tot U0 _ _ _ _ h0F h01 h02 h0R] at htr
      have hCK_nn : 0 ≤ frobNorm ((KF + (((PF * V_u e_in).1 * Hf e_in *
          (((PF * V_u e_in)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
          ((P1 * V_u e_ex).1 * Hf e_ex *
            (((P1 * V_u e_ex)⁻¹ : unitaryGroup (Fin d) ℂ).1)))) + KR) ^ 2 := sq_nonneg _
      have hrew_tr : (1088 * (d : ℝ) * r + 2 * (4 + 2) * r_align) * (10 * H_ℓ) ^ 2 =
          100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
      rw [hrew_tr] at htr
      linarith only [htr, hCK_nn]
  have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
  have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hsum_192 : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
          pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) ≤
      -(1 / 2 : ℝ) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) +
        192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
    calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
              pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
              pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)))
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ((if σ = 1 then -(1 / 2 : ℝ) * frobNorm (wire1Curl V_u Hf ℓ η) ^ 2 else 0) +
              100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) :=
          Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpt_ησ η hη σ
      _ = -(1 / 2 : ℝ) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) +
            192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard_p, hcard_f,
            nsmul_eq_mul]
          ring
  have hm_a :=
    mul_le_mul_of_nonneg_left hsum_192 (div_nonneg ha_nn (by norm_num : (0 : ℝ) ≤ 192))
  simp only [stapledLinkAct_def]
  have hlhs_alg : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
          pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) =
      ((a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ)) +
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ))) / 2 -
      (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  have hrhs_alg : (a / 192) *
      (-(1 / 2 : ℝ) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) +
        192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2)) =
      -(a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) +
        100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
  rw [hlhs_alg, hrhs_alg] at hm_a
  dsimp only [H_ℓ] at hm_a
  linarith only [hm_a]

private lemma faceOffsets4D_sum_update_true_eq_opaque
    (μ : Fin 4) (f : (Fin 4 → Bool) → ℝ) :
    (∑ ξ : Fin 4 → Bool, f ξ) =
      (∑ ξ : Fin 4 → Bool, if ξ μ = false then f ξ else 0) +
        ∑ η ∈ faceOffsets4D μ, f (Function.update η μ true) := by
  have hs_t : (∑ ξ : Fin 4 → Bool, if ξ μ = true then f ξ else 0) =
      ∑ η ∈ faceOffsets4D μ, f (Function.update η μ true) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij
      (fun (η : Fin 4 → Bool) _ ↦ Function.update η μ true)
      (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self μ true η⟩)
      (fun η₁ h₁ η₂ h₂ heq ↦ by
        have h₁f : η₁ μ = false := (Finset.mem_filter.mp h₁).2
        have h₂f : η₂ μ = false := (Finset.mem_filter.mp h₂).2
        funext ρ
        by_cases h : ρ = μ
        · subst h; rw [h₁f, h₂f]
        · have hr := congrFun heq ρ
          simpa [h] using hr)
      (fun ξ hξ ↦ by
        have hξt : ξ μ = true := (Finset.mem_filter.mp hξ).2
        refine ⟨Function.update ξ μ false,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self μ false ξ⟩, ?_⟩
        funext ρ
        by_cases h : ρ = μ
        · subst h; simp [hξt]
        · simp [h])
      (fun _ _ ↦ rfl)).symm
  rw [← hs_t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  cases ξ μ <;> simp

private lemma exit_link_wire1_sq_le_opaque {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (z : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D μ) :
    frobNorm (Hf (blockSite4D (Nf := Nf) z (Function.update η μ true), μ)) ^ 2 ≤
      (3 / 2 : ℝ) * frobNorm (wire1Curl V_u Hf (z, μ) η) ^ 2 +
        3 * frobNorm (Hf (blockSite4D (Nf := Nf) z η, μ)) ^ 2 := by
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  set e_in : Link4D Nf := (blockSite4D (Nf := Nf) z η, μ)
  set e_ex : Link4D Nf := (blockSite4D (Nf := Nf) z (Function.update η μ true), μ)
  have hsh : shiftSite4D (blockSite4D (Nf := Nf) z η) μ =
      blockSite4D (Nf := Nf) z (Function.update η μ true) :=
    shiftSite4D_blockSite4D_false_tscm z hημ
  set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
  set P2 := P1 * V_u e_ex
  have hwire_eq : wire1Curl V_u Hf (z, μ) η =
      P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
    dsimp only [wire1Curl, P1, P2, e_in, e_ex]; rw [hsh]
  have hn_ex : frobNorm (Hf e_ex) ≤
      frobNorm (wire1Curl V_u Hf (z, μ) η) + frobNorm (Hf e_in) := by
    have h1 : frobNorm (Hf e_ex) =
        frobNorm (P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)) :=
      (frobNorm_unitary_conj_tscm P2 (Hf e_ex)).symm
    have h2 : frobNorm (Hf e_in) =
        frobNorm (P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1)) :=
      (frobNorm_unitary_conj_tscm P1 (Hf e_in)).symm
    have h3 : P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) =
        wire1Curl V_u Hf (z, μ) η -
          P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
      rw [hwire_eq]; abel
    rw [h1, h2, h3]
    exact frobNorm_sub_le _ _
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hn_ex 2
  nlinarith only [hsq, sq_nonneg (frobNorm (wire1Curl V_u Hf (z, μ) η) - 2 * frobNorm (Hf e_in))]

private lemma cell_nonTree_covPlaq_wire1_le_opaque {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (z : Site4D Nc) :
    (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2) ≤
      896 * (∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl V_u Hf q) ^ 2) +
        (3 / 2 : ℝ) * (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ,
          frobNorm (wire1Curl V_u Hf (z, μ) η) ^ 2) := by
  let g : Fin 4 → (Fin 4 → Bool) → ℝ := fun μ ξ ↦
    frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2
  have hcomm_all : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, g μ ξ) =
      ∑ μ : Fin 4, ∑ ξ : Fin 4 → Bool, g μ ξ := Finset.sum_comm
  have hcomm_in :
      (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) =
        ∑ μ : Fin 4, ∑ ξ : Fin 4 → Bool, if ξ μ = false then g μ ξ else 0 :=
    Finset.sum_comm
  have hsplit : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, g μ ξ) =
      (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) +
        (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) := by
    rw [hcomm_all, hcomm_in, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ faceOffsets4D_sum_update_true_eq_opaque μ (g μ)
  have hex_sum :
      (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) ≤
      (3 / 2 : ℝ) * (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ,
          frobNorm (wire1Curl V_u Hf (z, μ) η) ^ 2) +
        3 * (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) := by
    have hle := Finset.sum_le_sum fun (μ : Fin 4) (_ : μ ∈ Finset.univ) ↦
      Finset.sum_le_sum fun η hη ↦ exit_link_wire1_sq_le_opaque V_u Hf z μ hη
    have hfilt : (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ η) =
        ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0 := by
      rw [hcomm_in]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      unfold faceOffsets4D; rw [Finset.sum_filter]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    dsimp only [g] at hfilt ⊢
    rw [hfilt] at hle
    exact hle
  have hintra := intraNonTree_sum_sq_le_covPlaq hNf hV_tree hH_tree z
  dsimp only [g] at hsplit hex_sum
  linarith only [hsplit, hex_sum, hintra]

private lemma nonTree_covPlaq_wire1_coercive_opaque {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0) :
    (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      896 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2) +
        (3 / 2 : ℝ) * (∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2,
          frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) := by
  let linkBlkEqv : (Site4D Nc × (Fin 4 → Bool) × Fin 4) ≃ Link4D Nf :=
    { toFun := fun q ↦ (blockSite4D (Nf := Nf) q.1 q.2.1, q.2.2)
      invFun := fun e ↦
        (((blockSiteEquiv hNf).symm e.1).1, ((blockSiteEquiv hNf).symm e.1).2, e.2)
      left_inv := fun ⟨z, ξ, μ⟩ ↦ by
        have h : (blockSiteEquiv hNf) (z, ξ) = blockSite4D (Nf := Nf) z ξ := rfl
        simp [← h]
      right_inv := fun ⟨y_s, μ⟩ ↦ Prod.ext ((blockSiteEquiv hNf).right_inv y_s) rfl }
  have hlink_blk : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2 := by
    rw [← Equiv.sum_comp linkBlkEqv (fun e ↦ frobNorm (Hf e) ^ 2)]
    simp only [Fintype.sum_prod_type]; rfl
  have hplaq_blk : (∑ z : Site4D Nc,
        ∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl V_u Hf q) ^ 2) =
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2 := by
    unfold blockPlaqFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ frobNorm (covPlaqCurl V_u Hf p) ^ 2)
  rw [hlink_blk]
  have hsum_z := Finset.sum_le_sum fun (z : Site4D Nc) (_ : z ∈ Finset.univ) ↦
    cell_nonTree_covPlaq_wire1_le_opaque hNf hV_tree hH_tree z
  refine hsum_z.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hplaq_blk]
  congr 2
  exact (Fintype.sum_prod_type
    (fun ℓ : Site4D Nc × Fin 4 ↦
      ∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2)).symm

set_option maxHeartbeats 800000 in
-- Under the library module name Lake ended this proof in a heartbeat timeout at `whnf` at the
-- default limit of 200,000 (record `unify/agy/land/land10.try1.out`, 2026-12-07); the scratch
-- compile of the same text passed at the default. The limit is raised fourfold, not counted.
/-- **`TSCM2` (`stapledChartNegLogDensity_toron_midpoint_strong_convex`):**
    Exact curved single-block-step chart strong midpoint convexity around **arbitrary** non-tree
    torus backgrounds `W_bg : NonTreeLink4D Nc Nf → G` with small fine plaquettes `r_plaq` and
    coarse-wire alignment `r_align` (**zero** small-link assumption
    `‖V_bg e - 1‖_F ≤ 2 * r_bg`!): for every compact connected simple Lie group `(G, L)`,
    every doubled 4D torus `Nf = 2 * Nc`, every
    `0 < a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)`, and every `0 ≤ β`, Module 20's exact
    `stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V` is `(kappaStapledChart L a_ker β)`-
    strongly midpoint-convex on `[-r_sf, r_sf]^D` with
    `kappaStapledChart L a_ker β = (β / 8) * sharpNonTreeCoercivityConst a_ker +
      killingRatio L / 48 > 0`. -/
theorem stapledChartNegLogDensity_toron_midpoint_strong_convex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        0 < kappaStapledChart L a_ker β ∧
        Continuous (stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V) ∧
        ∀ x y : Fin (blockFibreDim L Nc Nf) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V
              (fun i ↦ (x i + y i) / 2) ≤
            (stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V x +
              stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V y) / 2 -
              (kappaStapledChart L a_ker β / 8) *
                ∑ i : Fin (blockFibreDim L Nc Nf), (x i - y i) ^ 2 := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let d := L.repDim
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min (r_jac / 2) (1 / 100)
  have hr_0_pos : 0 < r_0 := lt_min (half_pos hr_jac_pos) (by norm_num)
  have hr_0_lt_chart : r_0 < haarChartRadius H hCl :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hr_jac_pos) hr_jac_le)
  have hr_0_100 : r_0 ≤ 1 / 100 := min_le_right _ _
  refine ⟨r_0, hr_0_pos, hr_0_lt_chart, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf a_ker β r_sf r_plaq r_align W_bg V
    ha_pos ha_max hβ hrsf hrplaq hralign hrm_le hplaq_bg halign_bg hr_cap
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set D := blockFibreDim L Nc Nf
  set a := a_ker * β
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have ha_le1 : a_ker ≤ 1 / (4 * 10 ^ 17) := by
    have h1 : (4 : ℝ) * 10 ^ 17 ≤ 10 ^ 17 * (d : ℝ) ^ 2 := by nlinarith
    exact ha_max.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have hc_a_eq : sharpNonTreeCoercivityConst a_ker = a_ker / 64 := by
    unfold sharpNonTreeCoercivityConst
    exact min_eq_right (by linarith)
  have hκ_pos : 0 < kappaStapledChart L a_ker β := by
    unfold kappaStapledChart
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg hβ (by norm_num)) hc_a_pos.le)
      (div_pos (killingRatio_pos L) (by norm_num))
  -- Continuity of `stapledChartNegLogDensity`:
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  set V_bg := nonTreeBgToGroupField L W_bg
  have hslice_c : ∀ k : Fin K,
      Continuous (fun v : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice v k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        (hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hW_cont : Continuous (stapledChartNegLogDensity L Nc Nf a β W_bg V) := by
    unfold stapledChartNegLogDensity
    have hw_c : Continuous (fun v : Fin D → ℝ ↦
        -wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v)) := by
      unfold wilsonAction4D
      exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        hH_cont.comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))).neg
    have hker_c : Continuous (fun v : Fin D → ℝ ↦
        Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg v) (fun ℓ ↦ carrierOnto L (V ℓ)))) :=
      ((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
        (fun ℓ ↦ carrierOnto L (V ℓ))).comp hgrp_c).log
        (fun _ ↦ (stapledBlockKer_pos H hH_cont a _ _).ne')
    have hjac_c : Continuous (fun v : Fin D → ℝ ↦
        ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
      continuous_finsetSum _ fun k _ ↦
        (continuous_const.max ((continuous_jacEucl H hCl).comp (hslice_c k))).log
          (fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)
            (le_max_left _ _)).ne')
    exact (hw_c.sub hker_c).sub hjac_c
  refine ⟨hκ_pos, hW_cont, fun x y hx hy ↦ ?_⟩
  let mid : Fin D → ℝ := fun i ↦ (x i + y i) / 2
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  have hslice_norm : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  -- Expand `stapledChartNegLogDensity` on `[-r_sf, r_sf]^D`:
  set VH : Link4D Nc → H := fun ℓ ↦ carrierOnto L (V ℓ)
  have hW_expand : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      stapledChartNegLogDensity L Nc Nf a β W_bg V v =
        (-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v)) +
          (∑ ℓ : Link4D Nc,
            (-stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ) +
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg v) ℓ))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
    fun {v} hv ↦ by
      unfold stapledChartNegLogDensity
      dsimp only
      have hlog_ker : Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg v) VH) =
          ∑ ℓ : Link4D Nc,
            (stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg v) ℓ)) := by
        unfold stapledBlockKer
        rw [Real.log_prod (fun ℓ _ ↦ (stapledLinkKer_pos H hH_cont a _ ℓ _).ne')]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_cont a _ ℓ).ne',
          Real.log_exp]
      have hjac_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) =
          ∑ k : Fin K, Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤
            1 / 10 := by
          rw [frobNorm_chartToLie]
          exact (hslice_norm hv k).trans (hrm_le.trans (by linarith only [hr_0_100]))
        rw [max_eq_right (inv_two_pow_le_haarExpJacobian hn)]
      rw [hlog_ker, hjac_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
  rw [hW_expand hmid_in, hW_expand hx, hW_expand hy]
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, hf_parseval⟩ := blockFibreFields_basic L Nc Nf
  -- 1. Haar-Jacobian Ricci floor `(killingRatio L / 384) * ∑ i, (x i - y i)^2`:
  have hjac_sum : (∑ k : Fin K,
        (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice mid k)))))) ≤
      ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x k)))))) +
        (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 -
      (killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hm_pos : 0 < m := by
      have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
      change 0 < Module.finrank ℝ (lieTangent H hCl); omega
    let pairEqv : Fin K × Fin m ≃ Fin D :=
      { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
          have hk : p.1.1 + 1 ≤ K := p.1.2
          have hj : p.2.1 < m := p.2.2
          have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          change p.1.1 * m + p.2.1 < K * m; nlinarith⟩
        invFun := fun idx ↦
          (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
           ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
        left_inv := fun ⟨k, j⟩ ↦ by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
              Nat.div_eq_of_lt j.2, Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun idx ↦ by
          apply Fin.ext; dsimp only
          rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
    have hpar : (∑ i : Fin D, (x i - y i) ^ 2) =
        ∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 := by
      have hpt : ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 =
          ∑ j : Fin m, (coordBlockSlice (x - y) k j) ^ 2 :=
        fun k ↦ EuclideanSpace.real_norm_sq_eq _
      simp_rw [hpt, ← Fintype.sum_prod_type']
      exact (Equiv.sum_comp pairEqv (fun i : Fin D ↦ ((x - y) i) ^ 2)).symm
    have hdiff_le : (∑ k : Fin K,
          (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 ≤
        -(killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
      rw [hpar, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext j; dsimp [mid, xk, yk, coordBlockSlice]; ring
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) = xk - yk := by ext j; rfl
      rw [hmid_k, hsub_k]
      have hjk := hjac_conv xk yk
        ((hslice_norm hx k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
        ((hslice_norm hy k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
      linarith
    linarith
  -- Set up link midpoint variables and cap thresholds:
  set V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
  set Up := blockFibreGroupField L Nc Nf V_bg x
  set Um := blockFibreGroupField L Nc Nf V_bg y
  set U0 := blockFibreGroupField L Nc Nf V_bg mid
  set Mf := blockFibreLieField L Nc Nf mid
  set Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
    fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
  have hHf_parseval : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      (1 / 4 : ℝ) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hpt : ∀ e : Link4D Nf, frobNorm (Hf e) ^ 2 =
        (1 / 4 : ℝ) * frobNorm (blockFibreLieField L Nc Nf (x - y) e) ^ 2 := fun e ↦ by
      dsimp only [Hf]
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [hf_parseval (x - y)]
    rfl
  set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
  set r : ℝ := 120 * r_sf_m
  set ρ : ℝ := 240000 * Real.sqrt (m : ℝ) * r_sf + 10 * r_plaq
  have hr_sf_m_nn : 0 ≤ r_sf_m :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hρ_eq : ρ = 1000 * r + 10 * r_plaq := by dsimp only [ρ, r, r_sf_m]; ring
  have hc_a_small : sharpNonTreeCoercivityConst a_ker ≤ 1 / (2 * 10 ^ 19) := by
    rw [hc_a_eq]; linarith only [ha_le1]
  have hcap_sum : r_sf_m + r_plaq + r_align ≤
      sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) := hr_cap
  have hd_cap : sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) ≤
      sharpNonTreeCoercivityConst a_ker / (2 * 10 ^ 12) :=
    div_le_div_of_nonneg_left hc_a_pos.le (by norm_num) (by linarith only [hd_ge2])
  have hρ_small : ρ ≤ 1 / 1000 := by
    have h1 : ρ ≤ 120000 * (r_sf_m + r_plaq + r_align) := by
      dsimp only [ρ, r_sf_m]; linarith only [hr_sf_m_nn, hrplaq, hralign]
    have h2 := (hcap_sum.trans hd_cap).trans
      (div_le_div_of_nonneg_right hc_a_small (by norm_num))
    linarith only [h1, h2]
  have hr_le : r ≤ 1 / 1000000 := by linarith only [hρ_eq, hρ_small, hrplaq]
  have hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1 := fun e he ↦
    extendTreeOne_mem_tree_tscm _ he
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1 := fun e he ↦ by
    dsimp only [V_u]; rw [hV_tr1 e he]; rfl
  have hUv_tree : ∀ (v : Fin D → ℝ), ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf),
      blockFibreGroupField L Nc Nf V_bg v e = 1 := fun v e he ↦ by
    unfold blockFibreGroupField blockFibreEuclField
    rw [hV_tr1 e he, extendTreeZero_mem_tree _ he, expEucl_zero, one_mul]
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0 := fun e he ↦ by
    dsimp only [Hf]; rw [hf_tree (x - y) e he, smul_zero]
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    rw [← hf_smul, ← hf_add, h1]
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
        blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
      rw [hf_add, hf_smul, neg_smul]; abel
    rw [h2, h1]
  have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      rw [frobNorm_smul_real_tscm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      have hm_n := hslice_norm hmid_in k
      have hsub_eq : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
          WithLp.toLp 2 (coordBlockSlice x k) - WithLp.toLp 2 (coordBlockSlice y k) := by
        ext j; rfl
      rw [hsub_eq]
      have hd_n := (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k) (hslice_norm hy k))
      dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
    · have hMf0 : Mf e = 0 := hf_tree mid e (not_not.mp he)
      have hHf0 : Hf e = 0 := hH_tree e (not_not.mp he)
      rw [hMf0, hHf0, frobNorm_zero, add_zero]
      exact hr_sf_m_nn
  have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
    dsimp only [Hf]
    rw [Matrix.conjTranspose_smul, star_trivial, hf_skew, smul_neg]
  have hlink_val : ∀ (v : Fin D → ℝ) (e : Link4D Nf),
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
  have hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXp e]; exact hlink_val x e
  have hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXm e]; exact hlink_val y e
  have hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ hlink_val mid e
  -- 2. Wilson action midpoint convexity around arbitrary unitary links (`r_plaq` holonomies):
  have hwil_mid : (-wilsonAction4D (matrixPlaq L) β U0) ≤
      ((-wilsonAction4D (matrixPlaq L) β Up) + (-wilsonAction4D (matrixPlaq L) β Um)) / 2 -
        (β / 2) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2) +
        96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) :=
    wilsonAction4D_toron_midpoint_opaque H V_bg Up Um U0 Mf Hf hβ hr_sf_m_nn hrplaq
      hr_le hplaq_bg hMH_norm hHf_skew hUp_val hUm_val hU0_val
  -- 3. `-stapledLinkAct` midpoint convexity + `σ = 1` wire coercivity on exit links:
  have hact_pt : ∀ ℓ : Link4D Nc,
      (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ)) ≤
        ((-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ)) +
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ))) / 2 -
        (a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) +
        100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms hNf Hf ℓ) ^ 2 :=
    fun ℓ ↦
      stapledLinkAct_toron_midpoint_opaque H hNf V_bg Up Um U0 VH Mf Hf ha_nn hr_sf_m_nn
        hr_le hV_tr1 (hUv_tree x) (hUv_tree y) (hUv_tree mid) halign_bg
        hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ
  -- 4. Exact non-tree coercivity from `covPlaqCurl` + `wire1Curl` (zero `r_plaq` error!):
  have hcoercive : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      896 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2) +
        (3 / 2 : ℝ) * (∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2,
          frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) :=
    nonTree_covPlaq_wire1_coercive_opaque hNf hV_tree hH_tree
  -- 5. Combine `+log stapledLinkNorm` (`TSCM1b`) with `-stapledLinkAct` and `-wilsonAction4D`:
  obtain ⟨hK_rms_sum, hH_rms_sum⟩ := twoCellRms_sum_sq_eq hNf V_u Hf
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hd_pos.le, sq]; nlinarith only [hd_ge2]
    exact (abs_le_of_sq_le_sq' hsq hd_pos.le).2
  have hnorm_pt : ∀ ℓ : Link4D Nc,
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ) ≤
        (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) +
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) / 2 +
        β * ((1810 * a_ker * (d : ℝ) + 1 / 64) * (twoCellPlaqRms hNf V_u Hf ℓ) ^ 2 +
          (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) *
            (twoCellLinkRms hNf Hf ℓ) ^ 2) := fun ℓ ↦ by
    have h1 := log_stapledLinkNorm_midpoint_diff_le L hNf W_bg ha_nn hrsf hrplaq hplaq_bg
      hρ_small x y hx hy ℓ
    set K_ℓ := twoCellPlaqRms hNf V_u Hf ℓ
    set H_ℓ := twoCellLinkRms hNf Hf ℓ
    have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
    have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
    have hd_mono : a * Real.sqrt (d : ℝ) *
          (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2) ≤
        β * a_ker * (d : ℝ) *
          (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2) := by
      have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
      have hb_nn : 0 ≤ 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2 := by
        nlinarith only [sq_nonneg K_ℓ, sq_nonneg H_ℓ, mul_nonneg hK_nn hH_nn,
          mul_nonneg hρ_nn (sq_nonneg H_ℓ)]
      dsimp only [a]
      have hm := mul_le_mul_of_nonneg_left hsqrt_le_d ha_nn
      exact (mul_le_mul_of_nonneg_right hm hb_nn).trans_eq (by ring)
    have hyoung : a_ker * (d : ℝ) * (116100 * K_ℓ * H_ℓ) ≤
        (1 / 64 : ℝ) * K_ℓ ^ 2 + 3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 * H_ℓ ^ 2 := by
      have hsq : 0 ≤ ((1 / 8 : ℝ) * K_ℓ - 464400 * (d : ℝ) * a_ker * H_ℓ) ^ 2 :=
        sq_nonneg _
      nlinarith only [hsq, sq_nonneg ((d : ℝ) * a_ker * H_ℓ)]
    have hβ_young := mul_le_mul_of_nonneg_left hyoung hβ
    linarith only [h1, hd_mono, hβ_young]
  have hker_sum : (∑ ℓ : Link4D Nc,
        (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ) +
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ))) ≤
      ((∑ ℓ : Link4D Nc,
          (-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ))) +
        (∑ ℓ : Link4D Nc,
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)))) / 2 -
      (a / 384) *
        (∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2,
          frobNorm (wire1Curl V_u Hf ℓ η) ^ 2) +
      8 * β * (1810 * a_ker * (d : ℝ) + 1 / 64) *
        (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2) +
      8 * β * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
        3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
    have hs := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
      add_le_add (hact_pt ℓ) (hnorm_pt ℓ)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum] at hs
    rw [hK_rms_sum, hH_rms_sum] at hs
    simp only [Finset.sum_add_distrib]
    exact hs.trans_eq (by dsimp only [a]; ring)
  set S_P : ℝ := ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl V_u Hf p) ^ 2
  set S_W : ℝ :=
    ∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl V_u Hf ℓ η) ^ 2
  set S_H : ℝ := ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2
  have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSH_nn : 0 ≤ S_H := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set c_a := sharpNonTreeCoercivityConst a_ker
  have hco_β : (3 * c_a / 32) * β * S_H ≤
      (1 / 4 : ℝ) * β * S_P + (a / 384) * S_W := by
    have hc1 : c_a ≤ 1 / 364 := min_le_left _ _
    have hc2 : c_a ≤ a_ker / 64 := min_le_right _ _
    have hp_coef : (3 * c_a / 32) * 896 ≤ 1 / 4 := by linarith only [hc1]
    have hw_coef : (3 * c_a / 32) * (3 / 2 : ℝ) ≤ a_ker / 384 := by linarith only [hc2, ha_pos]
    have hca_β_nn : 0 ≤ (3 * c_a / 32) * β :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hc_a_pos.le) (by norm_num)) hβ
    have hm1 := mul_le_mul_of_nonneg_left hcoercive hca_β_nn
    have hm1_eq : ((3 * c_a / 32) * β) * (896 * S_P + (3 / 2 : ℝ) * S_W) =
        ((3 * c_a / 32) * 896 * β) * S_P + ((3 * c_a / 32) * (3 / 2 : ℝ) * β) * S_W := by ring
    rw [hm1_eq] at hm1
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_coef hβ) hSP_nn
    have hm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_coef hβ) hSW_nn
    have hm3_eq : (a_ker / 384 * β) * S_W = (a / 384) * S_W := by dsimp only [a]; ring
    rw [hm3_eq] at hm3
    linarith only [hm1, hm2, hm3]
  have hpl_rem : 8 * (1810 * a_ker * (d : ℝ) + 1 / 64) ≤ 1 / 4 := by
    have had : a_ker * (d : ℝ) ≤ 1 / (2 * 10 ^ 17) := by
      have h2 := mul_le_mul_of_nonneg_right ha_max hd_pos.le
      have h3 : (d : ℝ) / (10 ^ 17 * (d : ℝ) ^ 2) ≤ 1 / (2 * 10 ^ 17) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hd_pos 2)) (by norm_num)]
        nlinarith only [hd_ge2]
      have heq :
          1 / (10 ^ 17 * (d : ℝ) ^ 2) * (d : ℝ) = (d : ℝ) / (10 ^ 17 * (d : ℝ) ^ 2) :=
        one_div_mul_eq_div _ _
      rw [heq] at h2
      exact h2.trans h3
    linarith only [had]
  have hpl_β :
      8 * β * (1810 * a_ker * (d : ℝ) + 1 / 64) * S_P ≤ (1 / 4 : ℝ) * β * S_P := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpl_rem hβ) hSP_nn
    linarith only [hm]
  have hlink_rem : 96 * (285 * (d : ℝ) * r + 8 * r_plaq) +
        8 * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
          3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) ≤
      c_a / 32 := by
    have ha_ms : a_ker ≤ 1 / 1000 := by linarith only [ha_le1]
    have hd_sum : (d : ℝ) * (r_sf_m + r_plaq + r_align) ≤ c_a / 10 ^ 12 := by
      have hm := mul_le_mul_of_nonneg_left hcap_sum hd_pos.le
      have heq : (d : ℝ) * (c_a / (10 ^ 12 * (d : ℝ))) = c_a / 10 ^ 12 := by
        field_simp [hd_pos.ne']
      rwa [heq] at hm
    have hsq_term : 8 * (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2) ≤ c_a / 64 := by
      rw [hc_a_eq]
      have hm := mul_le_mul_of_nonneg_left ha_max (mul_nonneg ha_pos.le (sq_nonneg (d : ℝ)))
      have heq : a_ker * (d : ℝ) ^ 2 * (1 / (10 ^ 17 * (d : ℝ) ^ 2)) = a_ker / 10 ^ 17 := by
        field_simp [hd_pos.ne']
      rw [heq] at hm
      nlinarith only [hm, ha_pos]
    have hlin_term : 96 * (285 * (d : ℝ) * r + 8 * r_plaq) +
          8 * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
            300000 * a_ker * (d : ℝ) * ρ) ≤
        c_a / 64 := by
      have h1 : 0 ≤ (d : ℝ) * r_sf_m := mul_nonneg hd_pos.le hr_sf_m_nn
      have h2 : 0 ≤ (d : ℝ) * r_plaq := mul_nonneg hd_pos.le hrplaq
      have h3 : 0 ≤ (d : ℝ) * r_align := mul_nonneg hd_pos.le hralign
      have ha_r : a_ker * ((d : ℝ) * r) ≤ (1 / 1000 : ℝ) * ((d : ℝ) * r) :=
        mul_le_mul_of_nonneg_right ha_ms (mul_nonneg hd_pos.le hr_nn)
      have ha_al : a_ker * r_align ≤ (d : ℝ) * r_align := by
        nlinarith only [ha_ms, hd_ge2, hralign]
      have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
      have ha_ρ : a_ker * (d : ℝ) * ρ ≤ (1 / 1000 : ℝ) * ((d : ℝ) * ρ) := by
        have h := mul_le_mul_of_nonneg_right ha_ms (mul_nonneg hd_pos.le hρ_nn)
        linarith only [h]
      have hplaq_d : r_plaq ≤ (d : ℝ) * r_plaq := by nlinarith only [hd_ge2, hrplaq]
      have hd_r : (d : ℝ) * r = 120 * ((d : ℝ) * r_sf_m) := by dsimp only [r]; ring
      have hd_ρ : (d : ℝ) * ρ = 120000 * ((d : ℝ) * r_sf_m) + 10 * ((d : ℝ) * r_plaq) := by
        calc (d : ℝ) * ρ
            = 1000 * ((d : ℝ) * r) + 10 * ((d : ℝ) * r_plaq) := by rw [hρ_eq]; ring
          _ = 120000 * ((d : ℝ) * r_sf_m) + 10 * ((d : ℝ) * r_plaq) := by rw [hd_r]; ring
      have hds_split : (d : ℝ) * r_sf_m + (d : ℝ) * r_plaq + (d : ℝ) * r_align ≤
          c_a / 10 ^ 12 := by linarith only [hd_sum]
      linarith only [ha_r, ha_al, ha_ρ, hplaq_d, hd_r, hd_ρ, hds_split, h1, h2, h3]
    linarith only [hsq_term, hlin_term]
  have hlink_β : (96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) +
        8 * β * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
          3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ)) * S_H ≤
      (c_a / 32) * β * S_H := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlink_rem hβ) hSH_nn
    linarith only [hm]
  have hκ_expand : (kappaStapledChart L a_ker β / 8) * (∑ i : Fin D, (x i - y i) ^ 2) =
      (c_a / 16) * β * S_H + (killingRatio L / 384) * (∑ i : Fin D, (x i - y i) ^ 2) := by
    unfold kappaStapledChart
    rw [hHf_parseval]
    dsimp only [c_a]
    ring
  rw [hκ_expand]
  dsimp only [S_P, S_W, S_H] at hco_β hpl_β hlink_β
  linarith only [hjac_sum, hwil_mid, hker_sum, hco_β, hpl_β, hlink_β]

end ToronStapledMidpointConvexity

/-!
## Section 3 (`TSCM3`): Conditional `condFluctExpect` Sub-Gaussian Plaquette-Dipole & All-Radius
   Tent MGF Around Non-Flat Torons, and the Antipodal `SU(2)` Center-Toron Witness
-/

section ConditionalToronDipoleMGF

private lemma latticeCurvedPlaqDipole_pullback_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (W_bg : NonTreeLink4D Nc Nf → G)
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_conj : ∀ (p : Plaquette4D Nf) (h u : carrierRange L), φ p (h * u * h⁻¹) = φ p u)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) :
    Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)) ∧
    (∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      (∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) p)) =
        ∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p)) ∧
    (∀ U : Link4D Nf → G,
      (∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p)) =
        latticeCurvedPlaqDipole4D L W_p φ U) ∧
    (∀ x : Fin (blockFibreDim L Nc Nf) → ℝ,
      (∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x) p)) =
        curvedBlockFibrePlaqDipole L Nc Nf (nonTreeBgToGroupField L W_bg) W_p φ x) := by
  let H := carrierRange L
  have hφ_c : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hop : IsOpen {u : H | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      have hc_fn : Continuous (fun u : H ↦ frobNorm (u.1.1 - u₀.1.1)) := by
        simp_rw [frobNorm_eq_frob]
        exact continuous_norm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
      exact isOpen_lt hc_fn continuous_const
    have hm0 : u₀ ∈ {u : H | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      change frobNorm (u₀.1.1 - u₀.1.1) < ε; rw [sub_self, frobNorm_zero]; exact hε
    filter_upwards [hop.mem_nhds hm0] with u hu
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hφ_lip p u u₀) hu
  have hF_c : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)) :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((hφ_c p).comp (continuous_plaquetteHolonomy4D H p))
  have hF_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      (∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) p)) =
        ∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p) := fun g U ↦ by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    let g_H : Site4D Nf → H := fun s ↦ carrierOnto L (g s)
    let U_H : Link4D Nf → H := fun e ↦ carrierOnto L (U e)
    have hgt : (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) = gaugeTransform4D g_H U_H := by
      funext e; unfold gaugeTransform4D; simp [g_H, U_H]
    have hpl_gt : plaquetteHolonomy4D (gaugeTransform4D g_H U_H) p =
        g_H p.1 * plaquetteHolonomy4D U_H p * (g_H p.1)⁻¹ := by
      unfold plaquetteHolonomy4D gaugeTransform4D
      dsimp only
      rw [shiftSite4D_comm p.1 (ne_of_lt p.2.2)]
      group
    rw [hgt, hpl_gt]
    exact hφ_conj p (g_H p.1) (plaquetteHolonomy4D U_H p)
  exact ⟨hF_c, hF_inv, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **`TSCM3a` (`condFluctExpect_toron_chartEvent_plaqDipole_subgaussian_mgf`):**
    Exact conditional `condFluctExpect` sub-Gaussian plaquette-dipole MGF bound on
    `nonTreeChartEvent4D L hNf W_bg r_sf` across **every** compact connected simple Lie group
    `(G, L)`, **every** doubled 4D torus `Nf = 2 * Nc`, **every**
    `0 < a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)`, **every** `0 ≤ β`, and **every**
    `(r_plaq, r_align)`-aligned `(W_bg, V)` (with **zero** small-link restriction on `W_bg` and
    **zero** Herbst / log-Sobolev / moment premise!):
    1. `E_cond` equals the exact conditional expectation of `latticeCurvedPlaqDipole4D L W_p φ`
       under `condFluctExpect G L.carrier.wilsonPlaq (a_ker * β) β` conditioned on `G_chart`;
    2. `condFluctExpect ... (G_chart.indicator fun U ↦ exp(t * (X U - E_cond))) V ≤
         P_chart(V) * exp((384 * ∑_p (W_p p)^2 / kappaStapledChart L a_ker β) * t^2)`;
    3. For `0 < β`, `≤ exp(((6144 * ∑_p (W_p p)^2 /
         (β * sharpNonTreeCoercivityConst a_ker)) / 2) * t^2)`. -/
theorem condFluctExpect_toron_chartEvent_plaqDipole_subgaussian_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
        (W_p : Plaquette4D Nf → ℝ)
        (φ : Plaquette4D Nf → carrierRange L → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ (p : Plaquette4D Nf) (h u : carrierRange L), φ p (h * u * h⁻¹) = φ p u) →
        (∀ (p : Plaquette4D Nf) (u v : carrierRange L),
          |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
        let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
        let D := blockFibreDim L Nc Nf
        let W_s := stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V
        let E_cond := boxProbExpect D (-r_sf) r_sf W_s
          (curvedBlockFibrePlaqDipole L Nc Nf (nonTreeBgToGroupField L W_bg) W_p φ)
        E_cond =
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator (latticeCurvedPlaqDipole4D L W_p φ)) V /
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator fun _ ↦ (1 : ℝ)) V ∧
        (∀ t : ℝ,
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_cond))) V ≤
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
              Real.exp ((384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) /
                kappaStapledChart L a_ker β) * t ^ 2)) ∧
        (0 < β → ∀ t : ℝ,
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_cond))) V ≤
            Real.exp (((6144 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) /
              (β * sharpNonTreeCoercivityConst a_ker)) / 2) * t ^ 2)) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    stapledChartNegLogDensity_toron_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf a_ker β r_sf r_plaq r_align W_bg V W_p φ
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hplaq_bg halign_bg hr_cap hφ_conj hφ_lip
  set G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
  set D := blockFibreDim L Nc Nf
  set V_bg := nonTreeBgToGroupField L W_bg
  set W_s := stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V
  set X_box := curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ
  set E_cond := boxProbExpect D (-r_sf) r_sf W_s X_box
  obtain ⟨hκ_pos, hWs_cont, hWs_sc⟩ :=
    hconv_thm hNf W_bg V ha_pos ha_max hβ hrsf_pos.le hrplaq hralign
      hrm_le hplaq_bg halign_bg hr_cap
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨_, _, hP_bds, hfact⟩ :=
    condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf (a_ker * β) β W_bg
      hrsf_pos hr_lt_chart
  obtain ⟨hFdip_c, hFdip_inv, hFdip_lat, hFdip_box⟩ :=
    latticeCurvedPlaqDipole_pullback_props L W_bg W_p φ hφ_conj hφ_lip
  -- 1. Exact conditional mean formula:
  have hmean_fact := (hfact hFdip_c (fun g _ U ↦ hFdip_inv g U)).1 V
  simp only [hFdip_lat, hFdip_box] at hmean_fact
  have hPV_pos := (hP_bds V).1
  have hPV_le1 := (hP_bds V).2
  have hE_eq : E_cond =
      condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (G_chart.indicator (latticeCurvedPlaqDipole4D L W_p φ)) V /
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V := by
    rw [hmean_fact, mul_div_cancel_left₀ _ hPV_pos.ne']
  -- 2. Box Maurey sub-Gaussian MGF bound (`PLHJ2`):
  have hr44 : Real.sqrt
      (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) * r_sf ≤ 1 / 44 :=
    hrm_le.trans (hr_0_100.trans (by norm_num))
  obtain ⟨hX_cont, hX_lip⟩ :=
    curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_p φ hφ_lip hrsf_pos.le hr44
  set S_W : ℝ := ∑ p : Plaquette4D Nf, (W_p p) ^ 2
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL_sq : (Real.sqrt (384 * S_W)) ^ 2 = 384 * S_W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hSW_nn)
  have hlt : -r_sf < r_sf := by linarith
  have hbox_mgf : ∀ t : ℝ,
      boxProbExpect D (-r_sf) r_sf W_s (fun x ↦ Real.exp (t * (X_box x - E_cond))) ≤
        Real.exp ((384 * S_W / kappaStapledChart L a_ker β) * t ^ 2) := fun t ↦ by
    have hm := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ_pos
      (Real.sqrt_nonneg _) hWs_cont hX_cont hWs_sc hX_lip t).2
    rw [hL_sq] at hm
    have heq : 384 * S_W * t ^ 2 / kappaStapledChart L a_ker β =
        (384 * S_W / kappaStapledChart L a_ker β) * t ^ 2 := by ring
    rwa [heq] at hm
  have hcond_mgf : ∀ t : ℝ,
      condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (G_chart.indicator fun U ↦
            Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_cond))) V ≤
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
          Real.exp ((384 * S_W / kappaStapledChart L a_ker β) * t ^ 2) := fun t ↦ by
    let F_exp : (Link4D Nf → carrierRange L) → ℝ := fun U_H ↦
      Real.exp (t * ((∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)) - E_cond))
    have hFe_c : Continuous F_exp :=
      Real.continuous_exp.comp (continuous_const.mul (hFdip_c.sub continuous_const))
    have hFe_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_exp (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_exp (fun e ↦ carrierOnto L (U e)) := fun g _ U ↦ by
      dsimp only [F_exp]; rw [hFdip_inv g U]
    have hcf := (hfact hFe_c hFe_inv).1 V
    dsimp only [F_exp] at hcf
    simp only [hFdip_lat, hFdip_box] at hcf
    rw [hcf]
    exact mul_le_mul_of_nonneg_left (hbox_mgf t) hPV_pos.le
  refine ⟨hE_eq, hcond_mgf, fun hβ_pos t ↦ ?_⟩
  have h1 := (hcond_mgf t).trans (mul_le_of_le_one_left (Real.exp_pos _).le hPV_le1)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hc_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hκ_ge : (β / 8) * sharpNonTreeCoercivityConst a_ker ≤ kappaStapledChart L a_ker β := by
    unfold kappaStapledChart; linarith [killingRatio_pos L]
  have hden_pos : 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker :=
    mul_pos (div_pos hβ_pos (by norm_num)) hc_pos
  have hdiv : 384 * S_W / kappaStapledChart L a_ker β ≤
      384 * S_W / ((β / 8) * sharpNonTreeCoercivityConst a_ker) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hSW_nn) hden_pos hκ_ge
  have hrew : 384 * S_W / ((β / 8) * sharpNonTreeCoercivityConst a_ker) * t ^ 2 =
      ((6144 * S_W / (β * sharpNonTreeCoercivityConst a_ker)) / 2) * t ^ 2 := by
    have hden : (β / 8) * sharpNonTreeCoercivityConst a_ker =
        (β * sharpNonTreeCoercivityConst a_ker) / 8 := by ring
    rw [hden, div_div_eq_mul_div]; ring
  rw [← hrew]
  exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg t)

/-- **`TSCM3b` (`condFluctExpect_toron_chartEvent_tent_allRadius_mgf`):**
    All-radius (`1 ≤ R`) linear `O(R⁻⁴ / β)` and quadratic Hubbard–Stratonovich (`≤ 2`)
    sub-Gaussian MGF bounds under `condFluctExpect G L.carrier.wilsonPlaq (a_ker * β) β` on
    `nonTreeChartEvent4D` around any `(r_plaq, r_align)`-aligned `(W_bg, V)` across all
    `0 ≤ β_min ≤ β` (including `β_min = 0`). -/
theorem condFluctExpect_toron_chartEvent_tent_allRadius_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a_ker β_min β r_sf r_plaq r_align C_W : ℝ} {R : ℕ}
        (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
        (W_tent : SiteZ4 → ℝ) (W_p : Plaquette4D Nf → ℝ)
        (φ : Plaquette4D Nf → carrierRange L → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β_min → β_min ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        0 < C_W → 1 ≤ R →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ z ∈ boxZ4 (2 * R + 1), |W_tent z| ≤ C_W / ((R : ℝ) ^ 4)) →
        (∑ p : Plaquette4D Nf, (W_p p) ^ 2) ≤
          6 * ∑ z ∈ boxZ4 (2 * R + 1), (W_tent z) ^ 2 →
        (∀ (p : Plaquette4D Nf) (h u : carrierRange L), φ p (h * u * h⁻¹) = φ p u) →
        (∀ (p : Plaquette4D Nf) (u v : carrierRange L),
          |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
        let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
        let D := blockFibreDim L Nc Nf
        let W_s := stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V
        let E_cond := boxProbExpect D (-r_sf) r_sf W_s
          (curvedBlockFibrePlaqDipole L Nc Nf (nonTreeBgToGroupField L W_bg) W_p φ)
        let c_dip := 11063808 * C_W ^ 2 / kappaStapledChart L a_ker β_min
        0 < c_dip ∧
        (∀ t : ℝ,
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (G_chart.indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_cond))) V ≤
            Real.exp (((c_dip * ((R : ℝ) ^ 4)⁻¹) / 2) * t ^ 2)) ∧
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (G_chart.indicator fun U ↦
              Real.exp ((4 * (c_dip * ((R : ℝ) ^ 4)⁻¹))⁻¹ *
                (latticeCurvedPlaqDipole4D L W_p φ U - E_cond) ^ 2)) V ≤ 2 := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    stapledChartNegLogDensity_toron_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf a_ker β_min β r_sf r_plaq r_align C_W R W_bg V W_tent W_p φ
    ha_pos ha_max hβmin_nn hβ_ge hrsf_pos hrplaq hralign hCW hR1
    hrm_le hplaq_bg halign_bg hr_cap hW_tent hWp_le hφ_conj hφ_lip
  set G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
  set D := blockFibreDim L Nc Nf
  set V_bg := nonTreeBgToGroupField L W_bg
  set W_s := stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V
  set X_box := curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ
  set E_cond := boxProbExpect D (-r_sf) r_sf W_s X_box
  set c_dip := 11063808 * C_W ^ 2 / kappaStapledChart L a_ker β_min
  have hβ_nn : 0 ≤ β := hβmin_nn.trans hβ_ge
  obtain ⟨hκ_pos, hWs_cont, hWs_sc⟩ :=
    hconv_thm hNf W_bg V ha_pos ha_max hβ_nn hrsf_pos.le hrplaq hralign
      hrm_le hplaq_bg halign_bg hr_cap
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hκ_min_pos : 0 < kappaStapledChart L a_ker β_min := by
    unfold kappaStapledChart
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg hβmin_nn (by norm_num)) hc_a_pos.le)
      (div_pos (killingRatio_pos L) (by norm_num))
  have hκ_mono : kappaStapledChart L a_ker β_min ≤ kappaStapledChart L a_ker β := by
    unfold kappaStapledChart; nlinarith
  have hcdip_pos : 0 < c_dip :=
    div_pos (mul_pos (by norm_num) (pow_pos hCW 2)) hκ_min_pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hR1)
  have hR1_r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  -- Bound `∑_p (W_p p)^2 ≤ 14406 * C_W^2 / R^4` (`|boxZ4 (2*R+1)| ≤ (7*R)^4 = 2401*R^4`):
  have hcard_box : ((boxZ4 (2 * R + 1)).card : ℝ) ≤ 2401 * (R : ℝ) ^ 4 := by
    have hc : (boxZ4 (2 * R + 1)).card = (2 * (2 * R + 1) + 1) ^ 4 := by
      unfold boxZ4
      have h1 : (Finset.Icc (-((2 * R + 1 : ℕ) : ℤ)) ((2 * R + 1 : ℕ) : ℤ)).card =
          2 * (2 * R + 1) + 1 := by
        rw [Int.card_Icc]; omega
      simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, h1]
    rw [hc]; push_cast
    have h7 : (2 * (2 * (R : ℝ) + 1) + 1) ≤ 7 * (R : ℝ) := by linarith
    exact (pow_le_pow_left₀ (by linarith only [hR_pos]) h7 4).trans_eq (by ring)
  have hWp_bound : (∑ p : Plaquette4D Nf, (W_p p) ^ 2) ≤
      14406 * C_W ^ 2 * ((R : ℝ) ^ 4)⁻¹ := by
    have htent_sum : (∑ z ∈ boxZ4 (2 * R + 1), (W_tent z) ^ 2) ≤
        2401 * C_W ^ 2 * ((R : ℝ) ^ 4)⁻¹ := by
      calc (∑ z ∈ boxZ4 (2 * R + 1), (W_tent z) ^ 2)
          = ∑ z ∈ boxZ4 (2 * R + 1), |W_tent z| ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
        _ ≤ ∑ _z ∈ boxZ4 (2 * R + 1), (C_W / ((R : ℝ) ^ 4)) ^ 2 :=
            Finset.sum_le_sum fun z hz ↦ pow_le_pow_left₀ (abs_nonneg _) (hW_tent z hz) 2
        _ = ((boxZ4 (2 * R + 1)).card : ℝ) * (C_W / ((R : ℝ) ^ 4)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2401 * (R : ℝ) ^ 4) * (C_W / ((R : ℝ) ^ 4)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_box (sq_nonneg _)
        _ = 2401 * C_W ^ 2 * ((R : ℝ) ^ 4)⁻¹ := by
            field_simp [hR_pos.ne']
    linarith only [hWp_le, htent_sum]
  have hr44 : Real.sqrt
      (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) * r_sf ≤ 1 / 44 :=
    hrm_le.trans (hr_0_100.trans (by norm_num))
  obtain ⟨hX_cont, hX_lip⟩ :=
    curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_p φ hφ_lip hrsf_pos.le hr44
  set σ_sq : ℝ := c_dip * ((R : ℝ) ^ 4)⁻¹
  have hσ_pos : 0 < σ_sq := mul_pos hcdip_pos (inv_pos.mpr (pow_pos hR_pos 4))
  have hlt : -r_sf < r_sf := by linarith
  have hbox_lin : ∀ t : ℝ,
      boxProbExpect D (-r_sf) r_sf W_s (fun x ↦ Real.exp (t * (X_box x - E_cond))) ≤
        Real.exp ((σ_sq / 2) * t ^ 2) := fun t ↦ by
    set S_W : ℝ := ∑ p : Plaquette4D Nf, (W_p p) ^ 2
    have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ_pos
      (Real.sqrt_nonneg _) hWs_cont hX_cont hWs_sc hX_lip t).2
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) hSW_nn)] at hm
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    have h1 : 384 * S_W / kappaStapledChart L a_ker β ≤
        384 * (14406 * C_W ^ 2 * ((R : ℝ) ^ 4)⁻¹) / kappaStapledChart L a_ker β_min := by
      have ha1 := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 384) hSW_nn) hκ_min_pos hκ_mono
      have ha2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWp_bound (by norm_num : (0 : ℝ) ≤ 384)) hκ_min_pos.le
      exact ha1.trans ha2
    have h2 : 384 * (14406 * C_W ^ 2 * ((R : ℝ) ^ 4)⁻¹) / kappaStapledChart L a_ker β_min =
        σ_sq / 2 := by
      dsimp only [σ_sq, c_dip]; ring
    rw [h2] at h1
    have heq : 384 * S_W * t ^ 2 / kappaStapledChart L a_ker β =
        (384 * S_W / kappaStapledChart L a_ker β) * t ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
  have hbox_quad : boxProbExpect D (-r_sf) r_sf W_s
      (fun x ↦ Real.exp ((4 * σ_sq)⁻¹ * (X_box x - E_cond) ^ 2)) ≤ 2 :=
    boxProbExpect_exp_sq_le_two_of_linear_subGaussian D hlt hσ_pos hWs_cont
      (hX_cont.sub continuous_const) hbox_lin
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨_, _, hP_bds, hfact⟩ :=
    condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf (a_ker * β) β W_bg
      hrsf_pos hr_lt_chart
  obtain ⟨hFdip_c, hFdip_inv, hFdip_lat, hFdip_box⟩ :=
    latticeCurvedPlaqDipole_pullback_props L W_bg W_p φ hφ_conj hφ_lip
  have hPV_pos := (hP_bds V).1
  have hPV_le1 := (hP_bds V).2
  refine ⟨hcdip_pos, fun t ↦ ?_, ?_⟩
  · let F_lin : (Link4D Nf → carrierRange L) → ℝ := fun U_H ↦
      Real.exp (t * ((∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)) - E_cond))
    have hFl_c : Continuous F_lin :=
      Real.continuous_exp.comp (continuous_const.mul (hFdip_c.sub continuous_const))
    have hFl_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_lin (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_lin (fun e ↦ carrierOnto L (U e)) := fun g _ U ↦ by
      dsimp only [F_lin]; rw [hFdip_inv g U]
    have hcf := (hfact hFl_c hFl_inv).1 V
    dsimp only [F_lin] at hcf
    simp only [hFdip_lat, hFdip_box] at hcf
    rw [hcf]
    exact (mul_le_mul_of_nonneg_left (hbox_lin t) hPV_pos.le).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le hPV_le1)
  · let F_quad : (Link4D Nf → carrierRange L) → ℝ := fun U_H ↦
      Real.exp ((4 * σ_sq)⁻¹ *
        ((∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)) - E_cond) ^ 2)
    have hFq_c : Continuous F_quad :=
      Real.continuous_exp.comp (continuous_const.mul ((hFdip_c.sub continuous_const).pow 2))
    have hFq_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_quad (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_quad (fun e ↦ carrierOnto L (U e)) := fun g _ U ↦ by
      dsimp only [F_quad]; rw [hFdip_inv g U]
    have hcf := (hfact hFq_c hFq_inv).1 V
    dsimp only [F_quad] at hcf
    simp only [hFdip_lat, hFdip_box] at hcf
    rw [hcf]
    exact (mul_le_mul_of_nonneg_left hbox_quad hPV_pos.le).trans
      (mul_le_of_le_one_left zero_le_two hPV_le1)

private lemma antipodalToron_props_of_negOne
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (z_c : G)
    (hmat : (carrierOnto L z_c).1.1 =
      ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    let W_bg : NonTreeLink4D Nc Nf → G :=
      fun w ↦ if w.1.2 = 0 ∧ (w.1.1 0).val % 2 = 1 then z_c else 1
    let V : Link4D Nc → G := fun ℓ ↦ if ℓ.2 = 0 then z_c else 1
    let V_bg := nonTreeBgToGroupField L W_bg
    (∀ p : Plaquette4D Nf, plaquetteHolonomy4D V_bg p = 1) ∧
    (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        (stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ) = 1) ∧
    (∃ e_exit : Link4D Nf, 2 < frobNorm ((V_bg e_exit).1.1 - 1)) := by
  intro W_bg V V_bg
  have hval_blk : ∀ (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4),
      (blockSite4D (Nf := Nf) z ξ μ).val = 2 * (z μ).val + boolStep (ξ μ) := fun z ξ μ ↦ by
    have hlt_z : (z μ).val < Nc μ := ZMod.val_lt (z μ)
    have hb_le : boolStep (ξ μ) ≤ 1 := by cases ξ μ <;> decide
    have hlt_f : 2 * (z μ).val + boolStep (ξ μ) < Nf μ := by have := hNf μ; omega
    have hcast : blockSite4D (Nf := Nf) z ξ μ =
        ((2 * (z μ).val + boolStep (ξ μ) : ℕ) : ZMod (Nf μ)) := by
      simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_f]
  have hV_bg_eval : ∀ e : Link4D Nf,
      V_bg e = if e.2 = 0 ∧ (e.1 0).val % 2 = 1 then carrierOnto L z_c else 1 := fun e ↦ by
    dsimp only [V_bg]; unfold nonTreeBgToGroupField extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he]
      dsimp only [W_bg]
      split_ifs with hc
      · rfl
      · exact map_one (carrierOnto L)
    · rw [dite_eq_right he]
      have hnot : ¬(e.2 = 0 ∧ (e.1 0).val % 2 = 1) := by
        rintro ⟨he2, hmod⟩
        have he_mem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := not_not.mp he
        let p := (blockSiteEquiv hNf).symm e.1
        have hp_eq : blockSite4D (Nf := Nf) p.1 p.2 = e.1 :=
          (blockSiteEquiv hNf).apply_symm_apply e.1
        have hval0 := hval_blk p.1 p.2 0
        rw [hp_eq] at hval0
        have hp2_true : p.2 0 = true := by
          cases h0 : p.2 0
          · simp only [h0, boolStep, Bool.cond_false, add_zero] at hval0; omega
          · rfl
        have he_rew : e = (blockSite4D (Nf := Nf) p.1 p.2, 0) :=
          Prod.ext hp_eq.symm he2
        rw [he_rew] at he_mem
        exact not_mem_treeLinkFinset_of_exit hNf p.1 hp2_true he_mem
      rw [ite_false_tscm _ hnot]
  have hflat : ∀ p : Plaquette4D Nf, plaquetteHolonomy4D V_bg p = 1 := fun p ↦ by
    have hlt : p.2.1.1 < p.2.1.2 := p.2.2
    have hν_ne0 : p.2.1.2 ≠ 0 := by
      intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
    have h2 : V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2) = 1 := by
      rw [hV_bg_eval]; exact ite_false_tscm _ (fun h ↦ hν_ne0 h.1) _ _
    have h4 : V_bg (p.1, p.2.1.2) = 1 := by
      rw [hV_bg_eval]; exact ite_false_tscm _ (fun h ↦ hν_ne0 h.1) _ _
    have h13 : V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1) = V_bg (p.1, p.2.1.1) := by
      rw [hV_bg_eval, hV_bg_eval]
      have hsh0 : shiftSite4D p.1 p.2.1.2 0 = p.1 0 :=
        Function.update_of_ne hν_ne0.symm _ _
      simp only [hsh0]
    unfold plaquetteHolonomy4D; dsimp only
    rw [h2, h4, h13]; group
  have hfwd_one : ∀ (w : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fwdTransPath V_bg (dblSite4D (Nf := Nf) w) η σ = 1 := fun w η σ ↦ by
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp only [ζ1, ζ0, Function.update_of_ne hne]
    have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp only [ζ2, ζ1, ζ0, Function.update_of_ne hne21, Function.update_of_ne hne20]
    have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
      have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp only [ζ3, ζ2, ζ1, ζ0, Function.update_of_ne hne32,
        Function.update_of_ne hne31, Function.update_of_ne hne30]
    have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
      (blockSite4D_zeroParity w).symm
    have hs0 := condStepSite_blockSite4D_false_tscm (Nf := Nf) w
      (ζ := ζ0) (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_tscm (Nf := Nf) w
      (ζ := ζ1) (ν := σ 1) (η (σ 1)) h1_ν
    have hs2 := condStepSite_blockSite4D_false_tscm (Nf := Nf) w
      (ζ := ζ2) (ν := σ 2) (η (σ 2)) h2_ν
    have hstep1 : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        (b = true → ζ ν = false) →
        condStepHol V_bg (blockSite4D (Nf := Nf) w ζ) ν b = 1 := fun ζ ν b hb ↦ by
      cases b
      · rfl
      · dsimp only [condStepHol, Bool.cond_true]
        rw [hV_bg_eval]
        by_cases hν0 : ν = 0
        · subst hν0
          have hζ0 : ζ 0 = false := hb rfl
          have hv0 := hval_blk w ζ 0
          simp only [hζ0, boolStep, Bool.cond_false, add_zero] at hv0
          exact ite_false_tscm _ (fun h ↦ by have hm := h.2; rw [hv0] at hm; omega) _ _
        · exact ite_false_tscm _ (fun h ↦ hν0 h.1) _ _
    unfold fwdTransPath; dsimp only
    rw [hy0]
    have c0 := hstep1 ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
    rw [hs0]
    have c1 := hstep1 ζ1 (σ 1) (η (σ 1)) h1_ν
    rw [hs1]
    have c2 := hstep1 ζ2 (σ 2) (η (σ 2)) h2_ν
    rw [hs2]
    have c3 := hstep1 ζ3 (σ 3) (η (σ 3)) h3_ν
    rw [c0, c1, c2, c3]; group
  have haligned : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        (stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ) = 1 :=
    fun ℓ η hη σ ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      unfold stapledPathHolonomy
      rw [hfwd_one ℓ.1 η σ, hfwd_one (shiftSite4D ℓ.1 ℓ.2) η σ, one_mul, inv_one, mul_one]
      unfold longTwoStep
      rw [shiftSite4D_blockSite4D_false_tscm ℓ.1 hημ, hV_bg_eval, hV_bg_eval]
      dsimp only [V]
      by_cases hμ0 : ℓ.2 = 0
      · rw [ite_true_tscm _ hμ0]
        have hv1 := hval_blk ℓ.1 η 0
        have hη0 : η 0 = false := hμ0 ▸ hημ
        simp only [hη0, boolStep, Bool.cond_false, add_zero] at hv1
        have hv2 := hval_blk ℓ.1 (Function.update η ℓ.2 true) 0
        rw [hμ0, Function.update_self] at hv2
        simp only [boolStep, Bool.cond_true] at hv2
        have hn1 : ¬(ℓ.2 = 0 ∧ (blockSite4D (Nf := Nf) ℓ.1 η 0).val % 2 = 1) := by
          intro h; have hm := h.2; rw [hv1] at hm; omega
        have hp2 : ℓ.2 = 0 ∧
            (blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true) 0).val % 2 = 1 := by
          refine ⟨hμ0, ?_⟩
          rw [hμ0, hv2]; omega
        rw [ite_false_tscm _ hn1, ite_true_tscm _ hp2, one_mul, inv_mul_cancel]
      · rw [ite_false_tscm _ hμ0, map_one (carrierOnto L),
          ite_false_tscm _ (fun h ↦ hμ0 h.1), ite_false_tscm _ (fun h ↦ hμ0 h.1)]
        group
  refine ⟨hflat, haligned, ?_⟩
  let z_zero : Site4D Nc := 0
  let ξ_ex : Fin 4 → Bool := Function.update (fun _ ↦ false) 0 true
  let e_exit : Link4D Nf := (blockSite4D (Nc := Nc) (Nf := Nf) z_zero ξ_ex, 0)
  refine ⟨e_exit, ?_⟩
  have hev := hV_bg_eval e_exit
  have hv_ex : (e_exit.1 0).val % 2 = 1 := by
    have hv := hval_blk z_zero ξ_ex 0
    change (e_exit.1 0).val = 2 * (z_zero 0).val + boolStep (ξ_ex 0) at hv
    simp only [ξ_ex, Function.update_self, boolStep, Bool.cond_true] at hv
    rw [hv]; omega
  have he2 : e_exit.2 = 0 := rfl
  rw [hev, ite_true_tscm _ ⟨he2, hv_ex⟩]
  have hdiff_mat : (carrierOnto L z_c).1.1 - 1 =
      (-2 : ℝ) • (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
    rw [hmat]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have h1_sq : frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ^ 2 = (L.repDim : ℝ) := by
    rw [← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    exact Complex.natCast_re L.repDim
  have hd_ge2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hge8 : (8 : ℝ) ≤ frobNorm ((carrierOnto L z_c).1.1 - 1) ^ 2 := by
    rw [hdiff_mat, frobNorm_smul_real_tscm, mul_pow, h1_sq]
    norm_num; linarith only [hd_ge2]
  nlinarith only [hge8, frobNorm_nonneg ((carrierOnto L z_c).1.1 - 1)]

/-- Antipodal `SU(2)` center-toron non-tree background on a doubled 4D torus `Nf = 2 * Nc`: places
    `-1 ∈ Z(SU(2))` (`su2NegOne`) on every axis-`0` cell-exit link (`(y 0).val % 2 = 1`) and `1`
    on all other non-tree links. -/
def su2AntipodalToronBg {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    NonTreeLink4D Nc Nf → SU2Group :=
  fun w ↦ if w.1.2 = 0 ∧ (w.1.1 0).val % 2 = 1 then su2NegOne else 1

/-- Coarse `SU(2)` configuration paired with `su2AntipodalToronBg`: `-1 ∈ Z(SU(2))` (`su2NegOne`)
    on all coarse axis-`0` links and `1` on axes `1, 2, 3`. -/
def su2AntipodalToronCoarse {Nc : Fin 4 → ℕ} : Link4D Nc → SU2Group :=
  fun ℓ ↦ if ℓ.2 = 0 then su2NegOne else 1

/-- **`TSCM3c` (`su2_antipodal_toron_flat_aligned_and_large_link`):**
    Strict separation from Root 841's near-identity link regime (`‖V_bg e - 1‖_F ≤ 2 * r_bg`):
    on every doubled 4D torus `Nf = 2 * Nc`, the antipodal `SU(2)` center-toron pair
    `(su2AntipodalToronBg, su2AntipodalToronCoarse)` has:
    1. **Exact flatness (`r_plaq = 0`)**: every fine plaquette holonomy equals `1`;
    2. **Exact coarse-wire alignment (`r_align = 0`)**: every `192`-path stapled wire equals the
       coarse link `carrierOnto L (V ℓ)`;
    3. **Large link distance (`= 2√2 > 2`)**: there exists an exit link `e_exit` with
       `2 < frobNorm ((V_bg e_exit).1.1 - 1)`. -/
theorem su2_antipodal_toron_flat_aligned_and_large_link
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let W_bg : NonTreeLink4D Nc Nf → SU2Group := su2AntipodalToronBg
    let V : Link4D Nc → SU2Group := su2AntipodalToronCoarse
    let V_bg := nonTreeBgToGroupField L W_bg
    (∀ p : Plaquette4D Nf, plaquetteHolonomy4D V_bg p = 1) ∧
    (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        (stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ) = 1) ∧
    (∃ e_exit : Link4D Nf, 2 < frobNorm ((V_bg e_exit).1.1 - 1)) :=
  antipodalToron_props_of_negOne su2IsCompactConnectedSimpleLieGroup su2NegOne
    su2FundRep_ρ_negOne hNf

end ConditionalToronDipoleMGF

end

end Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
