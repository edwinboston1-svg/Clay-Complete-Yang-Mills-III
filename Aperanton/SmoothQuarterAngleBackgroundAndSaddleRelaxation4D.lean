import Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D

set_option linter.style.header false

/-!
# Smooth Quarter-Angle Background, `4 * S(V) → 1 * S(V)` Curvature Relaxation,
# and Shifted-Chart Local Cutoff Nesting (`SQBS1`–`SQBS4`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 63 (`a39362d748`), strictly before creating any file in `LEAN/`.
`W = 0` on classical Lie-exponential Taylor bounds, non-Abelian `2 × 2` plaquette quarter-root
subdivision, `S₄`-covariant zero-drift discrete exterior derivatives on `2⁴` hypercubes, and
intra-block tree gauge invariance.

Directly resolves `Reading Log §62.8` (`CBBC1`'s `4 * S(V)` step-background offset vs. the smooth
`16`-plaquette quarter-angle `1 * S(V)` background) while preserving `LCPP` (`UNB §61`) local `Λᶜ`
cutoff saturation and volume-free multi-cell non-chart bounds.

## Contents

1. **`SQBS1`:** Canonical Lie-algebra quarter-root `quarterRoot F u` (`(quarterRoot F u) ^ 4 = u`),
   dimension-free factor-16 deficit reduction `|16 * D(quarterRoot F u) - D(u)| ≤ 2 * D(u) ^ 2`
   via 3-step skew-Hermitian FTC (`Re Tr(X^3) = 0`, zero `√d` factor), and exact non-Abelian
   `2 × 2` plaquette subdivision producing `(Q, Q, Q, Q)` with zero BCH error.
2. **`SQBS2`:** `S₄`-covariant zero-drift 4D smooth quarter-angle shift `smoothQuarterLinShift`
   (`quarterCoeff`), exact zero mean coarse-link drift on arbitrary `F_c`, exact `1 * S_W` Wilson
   and `8 * S_W` Symanzik linearized actions on constant-curvature backgrounds (`∇ F_c = 0`), and
   general dimension-6 coarse-gradient decomposition `smoothQuarterLinPlaq = (1/4) • F_c + Δ_grad`.
3. **`SQBS3`:** Nonlinear group lift `smoothQuarterFineConfig` and intra-block tree-gauge-fixed
   `smoothQuarterNonTree`, exact `≤ (3 / 2) * √(2 * δ_V)` link shift bound, exact intra-block
   gauge invariance (`wilsonAction4D`, `symanzikRectAction4D`, `stapledBlockKer`), and shifted-chart
   nesting into `nonTreeChartRegion` + local `Λᶜ` `fineCellSmallCutoff = 1` saturation.
4. **`SQBS4`:** Exact `+3 * S_W(V)` `CBBC1` step-background excess contrast and direct weld of a
   bare smooth-background saddle sandwich (`CBBC4`) with `LCPP2b`/`LCPP4a` volume-free non-chart
   Peierls bounds.

## From which hypotheses

Each statement takes the hypotheses it names.  The Gaussian integral around
`smoothQuarterNonTree` with the nonlinear curved Hessian, and the relaxation of a coarse
curvature that is not constant, are not among the statements of this file.  In `SQBS4` the
two-sided bound of the saddle integral `(1 ± ε_sad) * zV * B_c` and the bounds of the three-zone
bootstrap are hypotheses.

## Origin

A text of the working directory of 2026-11-26, the thirteenth of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`SmoothQuarterAngleBackgroundAndSaddleRelaxation4D.lean`.  As found it did not compile (46
errors on the repaired texts below it).  The repairs of 2026-12-14 (the scripts
`chain_generic3.cjs` to `chain_generic5.cjs`, `chain_warnfix.cjs`, `chain13_fix1.cjs` to
`chain13_fix8.cjs`, folder `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): the
Frobenius norm instances of the library opened (`open scoped Matrix.Norms.Frobenius`; as found
the norm of a matrix was not determined); in proof bodies: the Cauchy-Schwarz bound and the
gauge covariance of the rectangle by the lemmas of the library, the measure named in two
interval bounds, the majorants' integrability with their functions written out, the fourth
power through the carrier by `ρ_mul`, the bit of a parity read at its axis with its
parentheses, and the repairs that recur.  Statements: the private `repUnitary_sqbs` is a
definition; in one private lemma a hypothesis that the proof does not use has a name that
starts with an underscore; every other statement is as found.
-/

set_option autoImplicit false

namespace Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D

open scoped Matrix.Norms.Frobenius

noncomputable section

/-! ## Section 1 (`SQBS1`): Canonical Lie-Algebra `quarterRoot` & Exact Non-Abelian `2 × 2` Split -/

section SQBS1

/-- Canonical Lie-algebra quarter-root `quarterRoot F u ∈ G` defined on the exponential chart
    by scaling `logVec (faithfulOnto F u)` by `1 / 4`. -/
def quarterRoot
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (u : G) : G :=
  (faithfulHomeomorph F).symm
    (expEucl (faithfulRange F) (isClosed_faithfulRange F)
      ((1 / 4 : ℝ) • logVec (faithfulRange F) (isClosed_faithfulRange F) (faithfulOnto F u)))

private lemma frobInner_skew_cube_eq_zero_sqbs {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hskew : Xᴴ = -X) :
    frobInner X (X * X) = 0 := by
  have hre : frobInner X (X * X) = -frobInner X (X * X) := by
    unfold frobInner
    have hconj : (Xᴴ * (X * X))ᴴ = -(Xᴴ * (X * X)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hskew]
      simp [Matrix.mul_assoc]
    have htr : Matrix.trace (Xᴴ * (X * X)) = -(star (Matrix.trace (Xᴴ * (X * X)))) := by
      have h1 : Matrix.trace ((Xᴴ * (X * X))ᴴ) = star (Matrix.trace (Xᴴ * (X * X))) :=
        Matrix.trace_conjTranspose _
      rw [hconj, Matrix.trace_neg] at h1
      calc Matrix.trace (Xᴴ * (X * X))
          = -(-Matrix.trace (Xᴴ * (X * X))) := (neg_neg _).symm
        _ = -(star (Matrix.trace (Xᴴ * (X * X)))) := by rw [h1]
    have hre1 := congrArg Complex.re htr
    simpa [Complex.neg_re, Complex.star_def, Complex.conj_re] using hre1
  linarith

private lemma skew_exp_frobNorm_sq_taylor_sqbs {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hskew : Xᴴ = -X) :
    |frobNorm (NormedSpace.exp X - 1) ^ 2 - frobNorm X ^ 2| ≤ (7 / 12 : ℝ) * frobNorm X ^ 4 := by
  have hX0 := frobNorm_nonneg X
  have hskew_smul : ∀ s : ℝ, (s • X)ᴴ = -(s • X) := fun s ↦ by
    change ((s : ℂ) • X)ᴴ = -((s : ℂ) • X)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew, smul_neg]
  have hunit_mul : ∀ s : ℝ, frobNorm (X * NormedSpace.exp (s • X)) = frobNorm X := fun s ↦
    frobNorm_unitary_mul_right X (expUnitary (s • X) (hskew_smul s))
  -- Step 1: `g₁(t) = exp(t • X) - 1`, `‖g₁ t‖ ≤ t * ‖X‖` for `t ≥ 0`.
  let g₁ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ NormedSpace.exp (t • X) - 1
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (X * NormedSpace.exp (s • X)) s := fun s ↦ by
    exact (hasDerivAt_exp_smul_const' X s).sub_const (1 : Matrix (Fin d) (Fin d) ℂ)
  have hg₁_cont : Continuous g₁ := (continuous_exp_smul X).sub continuous_const
  have hg₁_bd : ∀ t : ℝ, 0 ≤ t → frobNorm (g₁ t) ≤ t * frobNorm X := fun t ht ↦ by
    have hftc : ∫ s in (0 : ℝ)..t, X * NormedSpace.exp (s • X) = g₁ t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g₁) (f' := fun s ↦ X * NormedSpace.exp (s • X)) (a := 0) (b := t)
        (fun s _ ↦ hg₁_deriv s)
        ((continuous_const.mul (continuous_exp_smul X)).intervalIntegrable 0 t)
      have hg0 : g₁ 0 = 0 := by simp [g₁, NormedSpace.exp_zero]
      rw [hg0, sub_zero] at h
      exact h
    rw [← hftc, frobNorm_eq_frob]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := frobNorm X) fun s _ ↦ by
        rw [← frobNorm_eq_frob, hunit_mul s]
    have hle' : ‖∫ s in (0 : ℝ)..t, X * NormedSpace.exp (s • X)‖ ≤ frobNorm X * t := by
      simpa [sub_zero, abs_of_nonneg ht] using hle
    exact hle'.trans_eq (mul_comm _ _)
  -- Step 2: `g₂(t) = exp(t • X) - 1 - t • X`, `‖g₂ t‖ ≤ (t ^ 2 / 2) * ‖X‖ ^ 2` for `t ≥ 0`.
  let g₂ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ NormedSpace.exp (t • X) - 1 - t • X
  have hg₂_deriv : ∀ s : ℝ, HasDerivAt g₂ (X * g₁ s) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • X) ((1 : ℝ) • X) s := (hasDerivAt_id s).smul_const X
    have hsub := (hg₁_deriv s).sub hlin
    have hval : X * NormedSpace.exp (s • X) - (1 : ℝ) • X = X * g₁ s := by
      simp [g₁, Matrix.mul_sub]
    exact hsub.congr_deriv hval
  have hg₂_cont : Continuous g₂ := hg₁_cont.sub (continuous_id.smul continuous_const)
  have hg₂_bd : ∀ t : ℝ, 0 ≤ t → frobNorm (g₂ t) ≤ (t ^ 2 / 2) * frobNorm X ^ 2 := fun t ht ↦ by
    have hftc : ∫ s in (0 : ℝ)..t, X * g₁ s = g₂ t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g₂) (f' := fun s ↦ X * g₁ s) (a := 0) (b := t)
        (fun s _ ↦ hg₂_deriv s)
        ((continuous_const.mul hg₁_cont).intervalIntegrable 0 t)
      have hg0 : g₂ 0 = 0 := by simp [g₂, NormedSpace.exp_zero]
      rw [hg0, sub_zero] at h
      exact h
    rw [← hftc, frobNorm_eq_frob]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := t)
      (f := fun s ↦ X * g₁ s) ht
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ s * frobNorm X ^ 2) volume 0 t :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 t
    have h2 := intervalIntegral.integral_mono_on ht
      ((continuous_const.mul hg₁_cont).norm.intervalIntegrable 0 t) hint_g
      fun s hs ↦ by
        rw [← frobNorm_eq_frob]
        calc frobNorm (X * g₁ s) ≤ frobNorm X * frobNorm (g₁ s) := frobNorm_mul_le X (g₁ s)
          _ ≤ frobNorm X * (s * frobNorm X) := mul_le_mul_of_nonneg_left (hg₁_bd s hs.1) hX0
          _ = s * frobNorm X ^ 2 := by ring
    have h3 : ∫ s in (0 : ℝ)..t, s * frobNorm X ^ 2 = (t ^ 2 / 2) * frobNorm X ^ 2 := by
      rw [intervalIntegral.integral_mul_const]
      have hid : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by simp
      rw [hid]
    exact h1.trans (h2.trans_eq h3)
  -- Step 3: `g₃(t) = g₂(t) - (t ^ 2 / 2) • (X * X)`, `‖g₃ 1‖ ≤ (1 / 6) * ‖X‖ ^ 3`.
  let g₃ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ g₂ t - (t ^ 2 / 2) • (X * X)
  have hg₃_deriv : ∀ s : ℝ, HasDerivAt g₃ (X * g₂ s) s := fun s ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) • (X * X)) (s • (X * X)) s :=
      (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).smul_const (X * X)
    have hsub := (hg₂_deriv s).sub hq
    have hval : X * g₁ s - s • (X * X) = X * g₂ s := by
      dsimp only [g₁, g₂]
      rw [Matrix.mul_sub X (NormedSpace.exp (s • X) - 1) (s • X), Matrix.mul_smul]
    exact hsub.congr_deriv hval
  have hg₃_bd : frobNorm (g₃ 1) ≤ (1 / 6 : ℝ) * frobNorm X ^ 3 := by
    have hftc : ∫ s in (0 : ℝ)..1, X * g₂ s = g₃ 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g₃) (f' := fun s ↦ X * g₂ s) (a := 0) (b := 1)
        (fun s _ ↦ hg₃_deriv s)
        ((continuous_const.mul hg₂_cont).intervalIntegrable 0 1)
      have hg0 : g₃ 0 = 0 := by simp [g₃, g₂, NormedSpace.exp_zero]
      rw [hg0, sub_zero] at h
      exact h
    rw [← hftc, frobNorm_eq_frob]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ X * g₂ s) zero_le_one
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2 / 2) * frobNorm X ^ 3) volume 0 1 :=
      (((continuous_pow 2).div_const 2).mul continuous_const).intervalIntegrable 0 1
    have h2 := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hg₂_cont).norm.intervalIntegrable 0 1) hint_g
      fun s hs ↦ by
        rw [← frobNorm_eq_frob]
        calc frobNorm (X * g₂ s) ≤ frobNorm X * frobNorm (g₂ s) := frobNorm_mul_le X (g₂ s)
          _ ≤ frobNorm X * ((s ^ 2 / 2) * frobNorm X ^ 2) :=
              mul_le_mul_of_nonneg_left (hg₂_bd s hs.1) hX0
          _ = (s ^ 2 / 2) * frobNorm X ^ 3 := by ring
    have h3 : ∫ s in (0 : ℝ)..1, (s ^ 2 / 2) * frobNorm X ^ 3 = (1 / 6 : ℝ) * frobNorm X ^ 3 := by
      rw [intervalIntegral.integral_mul_const]
      have hcub : ∫ s in (0 : ℝ)..1, s ^ 2 / 2 = 1 / 6 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ s ^ 3 / 6) (f' := fun s : ℝ ↦ s ^ 2 / 2) (a := 0) (b := 1)
          (fun s _ ↦ ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring))
          (((continuous_pow 2).div_const 2).intervalIntegrable 0 1)
        rw [h]; norm_num
      rw [hcub]
    exact h1.trans (h2.trans_eq h3)
  -- Step 4: Expand `‖X + g₂ 1‖_F^2 = ‖X‖_F^2 + 2 ⟨X, g₃ 1⟩_F + ‖g₂ 1‖_F^2` using `⟨X, X²⟩_F = 0`.
  have hsplit : NormedSpace.exp X - 1 = X + g₂ 1 := by
    dsimp only [g₂]; simp [one_smul]
  have hg2_split : g₂ 1 = (1 / 2 : ℝ) • (X * X) + g₃ 1 := by
    dsimp only [g₃]; norm_num
  have hsq_exp : frobNorm (NormedSpace.exp X - 1) ^ 2 =
      frobNorm X ^ 2 + 2 * frobInner X (g₂ 1) + frobNorm (g₂ 1) ^ 2 := by
    rw [hsplit, ← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
      ← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
      frobInner_add_right, frobInner_symm (g₂ 1) X]
    ring
  have hinner_eq : frobInner X (g₂ 1) = frobInner X (g₃ 1) := by
    rw [hg2_split, frobInner_add_right, frobInner_smul_right,
      frobInner_skew_cube_eq_zero_sqbs hskew, mul_zero, zero_add]
  have hcs : |frobInner X (g₃ 1)| ≤ frobNorm X * frobNorm (g₃ 1) :=
    Aperanton.PlaquetteBCHSymanzikExpansion4D.abs_frobInner_le_frobNorm_mul X (g₃ 1)
  have hinner_bd : |frobInner X (g₃ 1)| ≤ (1 / 6 : ℝ) * frobNorm X ^ 4 := by
    calc |frobInner X (g₃ 1)| ≤ frobNorm X * frobNorm (g₃ 1) := hcs
      _ ≤ frobNorm X * ((1 / 6 : ℝ) * frobNorm X ^ 3) :=
          mul_le_mul_of_nonneg_left hg₃_bd hX0
      _ = (1 / 6 : ℝ) * frobNorm X ^ 4 := by ring
  have hg2_sq : frobNorm (g₂ 1) ^ 2 ≤ (1 / 4 : ℝ) * frobNorm X ^ 4 := by
    have h1 := hg₂_bd 1 zero_le_one
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
    nlinarith
  rw [hsq_exp, hinner_eq]
  have hdiff : frobNorm X ^ 2 + 2 * frobInner X (g₃ 1) + frobNorm (g₂ 1) ^ 2 - frobNorm X ^ 2 =
      2 * frobInner X (g₃ 1) + frobNorm (g₂ 1) ^ 2 := by ring
  rw [hdiff]
  have habs_le := abs_le.mp hinner_bd
  have hnn : 0 ≤ frobNorm (g₂ 1) ^ 2 := sq_nonneg _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **`SQBS1a` (`quarterRoot_pow4_and_deficit_factor16`):**
    For every compact group `G`, faithful carrier `F : FaithfulGaugeCarrier G d`, and `u ∈ G`
    whose image lies in `expBall (faithfulRange F) (isClosed_faithfulRange F) r_0`
    (`0 < r_0 ≤ 1 / 10`):
    1. `(quarterRoot F u) ^ 4 = u` identically in `G`;
    2. Dimension-free factor-16 Wilson deficit reduction (zero `√d` factor):
       `|16 * ((d : ℝ) - F.wilsonPlaq (quarterRoot F u)) - ((d : ℝ) - F.wilsonPlaq u)| ≤
       2 * ((d : ℝ) - F.wilsonPlaq u) ^ 2`. -/
theorem quarterRoot_pow4_and_deficit_factor16
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r_0 : ℝ} (_hr0_pos : 0 < r_0) (hr0_10 : r_0 ≤ 1 / 10)
    {u : G}
    (hu : faithfulOnto F u ∈ expBall (faithfulRange F) (isClosed_faithfulRange F) r_0) :
    (quarterRoot F u) ^ 4 = u ∧
    |16 * ((d : ℝ) - F.wilsonPlaq (quarterRoot F u)) - ((d : ℝ) - F.wilsonPlaq u)| ≤
      2 * ((d : ℝ) - F.wilsonPlaq u) ^ 2 := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  rcases hu with ⟨X_lie, hX_ball, hX_eq⟩
  let x := (chartToLie H hCl).symm X_lie
  have hx_norm : ‖x‖ < r_0 := by
    have h := frobNorm_chartToLie H hCl x
    rw [(chartToLie H hCl).apply_symm_apply] at h
    rw [← h]
    exact hX_ball
  have hx_10 : ‖x‖ ≤ 1 / 10 := hx_norm.le.trans hr0_10
  have hexp_x : expEucl H hCl x = faithfulOnto F u := by
    unfold expEucl
    rw [(chartToLie H hCl).apply_symm_apply]
    exact hX_eq
  have hlog : logVec H hCl (faithfulOnto F u) = x := by
    rw [← hexp_x, logVec_expEucl H hCl hx_10]
  set X : Matrix (Fin d) (Fin d) ℂ := (chartToLie H hCl x).1
  have hX_skew : Xᴴ = -X := (chartToLie H hCl x).2.1
  have hX_norm : frobNorm X = ‖x‖ := frobNorm_chartToLie H hCl x
  have hX_10 : frobNorm X ≤ 1 / 10 := by rw [hX_norm]; exact hx_10
  have hX_nn : 0 ≤ frobNorm X := frobNorm_nonneg X
  have hrep_u : F.rep.ρ u = NormedSpace.exp X := by
    have h1 : (faithfulOnto F u).1.1 = (expEucl H hCl x).1.1 :=
      congrArg (fun h : H ↦ h.1.1) hexp_x.symm
    exact h1
  have hrep_q : F.rep.ρ (quarterRoot F u) = NormedSpace.exp ((1 / 4 : ℝ) • X) := by
    unfold quarterRoot
    rw [hlog]
    have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl ((1 / 4 : ℝ) • x))
    have hval := congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    change F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl ((1 / 4 : ℝ) • x))) =
      NormedSpace.exp ((1 / 4 : ℝ) • X)
    have hrep_eq : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl ((1 / 4 : ℝ) • x))) =
        ((expEucl H hCl ((1 / 4 : ℝ) • x)).1 : Matrix (Fin d) (Fin d) ℂ) := hval
    rw [hrep_eq]
    change NormedSpace.exp (chartToLie H hCl ((1 / 4 : ℝ) • x)).1 =
      NormedSpace.exp ((1 / 4 : ℝ) • X)
    rw [map_smul]
    rfl
  constructor
  · apply F.faithful
    have hpow4 : F.rep.ρ (quarterRoot F u ^ 4) = F.rep.ρ (quarterRoot F u) ^ 4 := by
      simp only [pow_succ, pow_zero, one_mul, F.rep.ρ_mul]
    rw [hpow4, hrep_q, hrep_u]
    have hcomm : Commute ((1 / 4 : ℝ) • X) ((1 / 4 : ℝ) • X) := Commute.refl _
    have h2 : NormedSpace.exp ((1 / 4 : ℝ) • X) * NormedSpace.exp ((1 / 4 : ℝ) • X) =
        NormedSpace.exp ((1 / 2 : ℝ) • X) := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
      norm_num
    have hcomm2 : Commute ((1 / 2 : ℝ) • X) ((1 / 2 : ℝ) • X) := Commute.refl _
    have h4 : NormedSpace.exp ((1 / 2 : ℝ) • X) * NormedSpace.exp ((1 / 2 : ℝ) • X) =
        NormedSpace.exp X := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm2, ← add_smul]
      norm_num
    calc NormedSpace.exp ((1 / 4 : ℝ) • X) ^ 4
        = (NormedSpace.exp ((1 / 4 : ℝ) • X) * NormedSpace.exp ((1 / 4 : ℝ) • X)) *
            (NormedSpace.exp ((1 / 4 : ℝ) • X) * NormedSpace.exp ((1 / 4 : ℝ) • X)) := by
            simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      _ = NormedSpace.exp ((1 / 2 : ℝ) • X) * NormedSpace.exp ((1 / 2 : ℝ) • X) := by rw [h2]
      _ = NormedSpace.exp X := h4
  · have hDu : (d : ℝ) - F.wilsonPlaq u = (1 / 2 : ℝ) * frobNorm (NormedSpace.exp X - 1) ^ 2 := by
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F u
      rw [hs1, hrep_u] at hid
      exact hid
    have hDq : (d : ℝ) - F.wilsonPlaq (quarterRoot F u) =
        (1 / 2 : ℝ) * frobNorm (NormedSpace.exp ((1 / 4 : ℝ) • X) - 1) ^ 2 := by
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (quarterRoot F u)
      rw [hs1, hrep_q] at hid
      exact hid
    have htu := skew_exp_frobNorm_sq_taylor_sqbs hX_skew
    have hq_skew : ((1 / 4 : ℝ) • X)ᴴ = -((1 / 4 : ℝ) • X) := by
      change (((1 / 4 : ℝ) : ℂ) • X)ᴴ = -(((1 / 4 : ℝ) : ℂ) • X)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX_skew, smul_neg]
    have htq := skew_exp_frobNorm_sq_taylor_sqbs hq_skew
    have hq_norm : frobNorm ((1 / 4 : ℝ) • X) = (1 / 4 : ℝ) * frobNorm X := by
      rw [frobNorm_smul]; norm_num
    rw [hq_norm] at htq
    have htu_lr := abs_le.mp htu
    have htq_lr := abs_le.mp htq
    -- Lower bound `(2 / 5) * ‖X‖² ≤ D(u)` for `‖X‖ ≤ 1 / 10`.
    have hX2_le : frobNorm X ^ 2 ≤ (1 / 100 : ℝ) := by
      have hsq := pow_le_pow_left₀ hX_nn hX_10 2
      norm_num at hsq; exact hsq
    have hX4_le : frobNorm X ^ 4 ≤ (1 / 100 : ℝ) * frobNorm X ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hX2_le (sq_nonneg (frobNorm X))
      nlinarith
    have hDu_lb : (2 / 5 : ℝ) * frobNorm X ^ 2 ≤ (d : ℝ) - F.wilsonPlaq u := by
      rw [hDu]; linarith
    have hDu_sq_lb : (4 / 25 : ℝ) * frobNorm X ^ 4 ≤ ((d : ℝ) - F.wilsonPlaq u) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hDu_lb 2
      nlinarith
    have hcomb_lo : -((119 / 384 : ℝ) * frobNorm X ^ 4) ≤
        16 * ((d : ℝ) - F.wilsonPlaq (quarterRoot F u)) - ((d : ℝ) - F.wilsonPlaq u) := by
      rw [hDu, hDq]; linarith
    have hcomb_hi :
        16 * ((d : ℝ) - F.wilsonPlaq (quarterRoot F u)) - ((d : ℝ) - F.wilsonPlaq u) ≤
          (119 / 384 : ℝ) * frobNorm X ^ 4 := by
      rw [hDu, hDq]; linarith
    have hcoeff : (119 / 384 : ℝ) * frobNorm X ^ 4 ≤ 2 * ((d : ℝ) - F.wilsonPlaq u) ^ 2 := by
      have h4_nn : 0 ≤ frobNorm X ^ 4 := by positivity
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **`SQBS1b` (`nonAbelian_plaq2x2_quarterRoot_exact`):**
    Exact non-Abelian `2 × 2` plaquette subdivision in ANY group `G` (zero BCH commutator error!):
    given coarse boundary links `A, B, C, D : G` with `V_p = A * B * C⁻¹ * D⁻¹` and any exact
    fourth root `Q : G` (`Q ^ 4 = V_p`), the explicit `2 × 2` assignment
    (`h00 = 1, h10 = A, v00 = 1, v01 = D, h01 = Q⁻¹, v10 = 1, h11 = Q⁻¹ * A, v11 = Q ^ 2 * D`,
    boundary `v20 = 1, v21 = B, h02 = 1, h12 = C`) produces `(Q, Q, Q, Q)` on ALL FOUR fine
    plaquettes identically. For `Q = quarterRoot F V_p` (`V_p ∈ expBall r_0`, `r_0 ≤ 1 / 10`), the
    `16`-plaquette deficit drops from `4 * D(V_p)` to `16 * D(Q) = D(V_p) ± 2 * D(V_p)²`. -/
theorem nonAbelian_plaq2x2_quarterRoot_exact
    {G : Type*} [Group G] (A B C D Q : G)
    (hQ4 : Q ^ 4 = A * B * C⁻¹ * D⁻¹) :
    let h00 : G := 1
    let h10 : G := A
    let v00 : G := 1
    let v01 : G := D
    let h01 : G := Q⁻¹
    let v10 : G := 1
    let h11 : G := Q⁻¹ * A
    let v11 : G := Q ^ 2 * D
    let v20 : G := 1
    let v21 : G := B
    let h02 : G := 1
    let h12 : G := C
    h00 * v10 * h01⁻¹ * v00⁻¹ = Q ∧
    h10 * v20 * h11⁻¹ * v10⁻¹ = Q ∧
    h01 * v11 * h02⁻¹ * v01⁻¹ = Q ∧
    h11 * v21 * h12⁻¹ * v11⁻¹ = Q ∧
    h00 * h10 = A ∧ v00 * v01 = D := by
  dsimp only
  refine ⟨by group, by group, ?_, ?_, by group, by group⟩
  · have hq2 : Q⁻¹ * (Q ^ 2 * D) * 1⁻¹ * D⁻¹ = Q⁻¹ * (Q * Q) * (D * D⁻¹) := by
      rw [sq]; group
    rw [hq2, mul_inv_cancel, mul_one]; group
  · have h4 : Q ^ 4 = Q * Q * Q * Q := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have h4' : A * B * C⁻¹ * D⁻¹ = Q * Q * Q * Q := hQ4.symm.trans h4
    calc Q⁻¹ * A * B * C⁻¹ * (Q ^ 2 * D)⁻¹
        = Q⁻¹ * (A * B * C⁻¹ * D⁻¹) * (Q * Q)⁻¹ := by rw [sq]; group
      _ = Q⁻¹ * (Q * Q * Q * Q) * (Q * Q)⁻¹ := by rw [h4']
      _ = Q := by group

end SQBS1

/-! ## Section 2 (`SQBS2`): `S₄`-Covariant Zero-Drift 4D Smooth Quarter-Angle Linear Shift -/

section SQBS2

/-- Exact `S₄`-covariant quarter-angle shift coefficients on a `2 × 2` face `(η μ, η ν)`:
    `(0, 0) ↦ 1/8`, `(1, 0) ↦ 1/8`, `(0, 1) ↦ 0`, `(1, 1) ↦ -1/4`. -/
def quarterCoeff (a b : Bool) : ℝ :=
  match a, b with
  | false, false => 1 / 8
  | true, false => 1 / 8
  | false, true => 0
  | true, true => -(1 / 4)

/-- `S₄`-covariant zero-drift 4D smooth quarter-angle Lie-algebra shift on a `2⁴` fine block
    for any antisymmetric coarse curvature field `F_c : Site4D Nc → Fin 4 → Fin 4 → E`. -/
def smoothQuarterLinShift {Nc : Fin 4 → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F_c : Site4D Nc → Fin 4 → Fin 4 → E) (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) : E :=
  ∑ ν : Fin 4, quarterCoeff (η μ) (η ν) • F_c x μ ν

/-- Linearized fine plaquette curvature of `U_bg + smoothQuarterLinShift F_c` at fine site
    `blockSite4D x η` in plane `(μ, ν)`. -/
def smoothQuarterLinPlaq {Nc : Fin 4 → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F_c : Site4D Nc → Fin 4 → Fin 4 → E) (x : Site4D Nc) (η : Fin 4 → Bool) (μ ν : Fin 4) : E :=
  let step : Site4D Nc → (Fin 4 → Bool) → Fin 4 → Site4D Nc × (Fin 4 → Bool) := fun z ζ α ↦
    if ζ α then (shiftSite4D z α, Function.update ζ α false)
    else (z, Function.update ζ α true)
  let sμ := step x η μ
  let sν := step x η ν
  (if η μ && η ν then F_c x μ ν else 0) +
    smoothQuarterLinShift F_c x η μ +
    smoothQuarterLinShift F_c sμ.1 sμ.2 ν -
    smoothQuarterLinShift F_c sν.1 sν.2 μ -
    smoothQuarterLinShift F_c x η ν

/-- **`SQBS2a` (`smoothQuarterLinShift_zero_coarse_drift`):**
    Exact zero mean coarse-link drift: for EVERY coarse cell `x`, EVERY direction `μ : Fin 4`,
    and EVERY (even arbitrarily non-constant!) coarse curvature field `F_c`, the sum of the
    `2`-step longitudinal shifts `A(x, η, μ) + A(x, update η μ true, μ)` over all `8` parallel
    transverse faces `η ∈ faceOffsets4D μ` is **identically `0`**. -/
theorem smoothQuarterLinShift_zero_coarse_drift
    {Nc : Fin 4 → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F_c : Site4D Nc → Fin 4 → Fin 4 → E) (hdiag : ∀ x μ, F_c x μ μ = 0)
    (x : Site4D Nc) (μ : Fin 4) :
    ∑ η ∈ faceOffsets4D μ,
      (smoothQuarterLinShift F_c x η μ +
        smoothQuarterLinShift F_c x (Function.update η μ true) μ) = 0 := by
  unfold smoothQuarterLinShift
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  by_cases hμν : ν = μ
  · subst hμν
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    simp [hdiag x ν]
  · have hterm : ∀ η ∈ faceOffsets4D μ,
        quarterCoeff (η μ) (η ν) • F_c x μ ν +
          quarterCoeff (Function.update η μ true μ) (Function.update η μ true ν) • F_c x μ ν =
        (if η ν then (-(1 / 4) : ℝ) else (1 / 4 : ℝ)) • F_c x μ ν := fun η hη ↦ by
      have hημ : η μ = false := (Finset.mem_filter.mp hη).2
      rw [hημ, Function.update_self, Function.update_of_ne hμν, ← add_smul]
      cases η ν <;> simp only [quarterCoeff] <;> norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hsum0 : (∑ η ∈ faceOffsets4D μ, if η ν then (-(1 / 4) : ℝ) else (1 / 4 : ℝ)) = 0 := by
      have hc1 : ((faceOffsets4D μ).filter fun η ↦ η ν = true).card = 4 := by
        fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν | decide
      have hc2 : ((faceOffsets4D μ).filter fun η ↦ ¬ η ν = true).card = 4 := by
        fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν | decide
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        hc1, hc2]
      norm_num
    rw [hsum0, zero_smul]

private lemma quarterCoeff_plaq_identity_sqbs (a b : Bool) :
    (if a && b then (1 : ℝ) else 0) +
      quarterCoeff a b - quarterCoeff b (!a) - quarterCoeff a (!b) + quarterCoeff b a = 1 / 4 := by
  cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num

private lemma smoothQuarterLinPlaq_decomp_exact_sqbs
    {Nc : Fin 4 → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F_c : Site4D Nc → Fin 4 → Fin 4 → E)
    (hanti : ∀ x α β, F_c x β α = -F_c x α β)
    (hdiag : ∀ x α, F_c x α α = 0)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν) :
    smoothQuarterLinPlaq F_c x η μ ν =
      (1 / 4 : ℝ) • F_c x μ ν +
      (if η μ then
        ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
          (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
      else 0) -
      (if η ν then
        ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
          (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
      else 0) := by
  unfold smoothQuarterLinPlaq smoothQuarterLinShift
  dsimp only
  -- Split off the constant-cell `F_c x` part from the shifted-cell gradient differences.
  have hshift_μ :
      (∑ ρ : Fin 4,
        quarterCoeff ((if η μ then Function.update η μ false else Function.update η μ true) ν)
          ((if η μ then Function.update η μ false else Function.update η μ true) ρ) •
          F_c (if η μ then shiftSite4D x μ else x) ν ρ) =
      (∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) +
      (if η μ then
        ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
          (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
      else 0) := by
    cases hημ : η μ
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Function.update_of_ne hne.symm]
      by_cases hρ : ρ = μ
      · subst hρ; simp
      · simp [hρ]
    · simp only [↓reduceIte, Bool.not_true]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Function.update_of_ne hne.symm, ← smul_add, add_sub_cancel]
      by_cases hρ : ρ = μ
      · subst hρ; simp
      · simp [hρ]
  have hshift_ν :
      (∑ ρ : Fin 4,
        quarterCoeff ((if η ν then Function.update η ν false else Function.update η ν true) μ)
          ((if η ν then Function.update η ν false else Function.update η ν true) ρ) •
          F_c (if η ν then shiftSite4D x ν else x) μ ρ) =
      (∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ) +
      (if η ν then
        ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
          (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
      else 0) := by
    cases hην : η ν
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Function.update_of_ne hne]
      by_cases hρ : ρ = ν
      · subst hρ; simp
      · simp [hρ]
    · simp only [↓reduceIte, Bool.not_true]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Function.update_of_ne hne, ← smul_add, add_sub_cancel]
      by_cases hρ : ρ = ν
      · subst hρ; simp
      · simp [hρ]
  have hconst_cancel :
      (if η μ && η ν then F_c x μ ν else 0) +
        (∑ ρ : Fin 4, quarterCoeff (η μ) (η ρ) • F_c x μ ρ) +
        (∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) -
        (∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ) -
        (∑ ρ : Fin 4, quarterCoeff (η ν) (η ρ) • F_c x ν ρ) =
      (1 / 4 : ℝ) • F_c x μ ν := by
    have hdiff_μ :
        (∑ ρ : Fin 4, quarterCoeff (η μ) (η ρ) • F_c x μ ρ) -
        (∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ) =
        (quarterCoeff (η μ) (η ν) - quarterCoeff (η μ) (!η ν)) • F_c x μ ν := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
      · simp [sub_smul]
      · intro ρ _ hρ; simp [hρ]
      · intro hnot; exact absurd (Finset.mem_univ ν) hnot
    have hdiff_ν :
        (∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) -
        (∑ ρ : Fin 4, quarterCoeff (η ν) (η ρ) • F_c x ν ρ) =
        (quarterCoeff (η ν) (η μ) - quarterCoeff (η ν) (!η μ)) • F_c x μ ν := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single μ]
      · simp only [↓reduceIte, ← sub_smul, hanti x μ ν, smul_neg, ← neg_smul]
        congr 1
        ring
      · intro ρ _ hρ; simp [hρ]
      · intro hnot; exact absurd (Finset.mem_univ μ) hnot
    have hrearr :
        (if η μ && η ν then F_c x μ ν else 0) +
          (∑ ρ : Fin 4, quarterCoeff (η μ) (η ρ) • F_c x μ ρ) +
          (∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) -
          (∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ) -
          (∑ ρ : Fin 4, quarterCoeff (η ν) (η ρ) • F_c x ν ρ) =
        (if η μ && η ν then (1 : ℝ) else 0) • F_c x μ ν +
          ((∑ ρ : Fin 4, quarterCoeff (η μ) (η ρ) • F_c x μ ρ) -
            (∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ)) +
          ((∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) -
            (∑ ρ : Fin 4, quarterCoeff (η ν) (η ρ) • F_c x ν ρ)) := by
      have hite : (if η μ && η ν then F_c x μ ν else 0) =
          (if η μ && η ν then (1 : ℝ) else 0) • F_c x μ ν := by
        cases η μ && η ν <;> simp
      rw [hite]; abel
    rw [hrearr, hdiff_μ, hdiff_ν, ← add_smul, ← add_smul]
    have hc := quarterCoeff_plaq_identity_sqbs (η μ) (η ν)
    have hc' : (if η μ && η ν then (1 : ℝ) else 0) +
        (quarterCoeff (η μ) (η ν) - quarterCoeff (η μ) (!η ν)) +
        (quarterCoeff (η ν) (η μ) - quarterCoeff (η ν) (!η μ)) = 1 / 4 := by linarith
    rw [hc']
  -- Assemble the `if η μ` / `if η ν` evaluations.
  have heq1 :
      smoothQuarterLinShift F_c (if η μ then shiftSite4D x μ else x)
        (if η μ then Function.update η μ false else Function.update η μ true) ν =
      (∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) +
      (if η μ then
        ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
          (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
      else 0) := by
    unfold smoothQuarterLinShift
    cases hημ : η μ <;> simpa [hημ] using hshift_μ
  have heq2 :
      smoothQuarterLinShift F_c (if η ν then shiftSite4D x ν else x)
        (if η ν then Function.update η ν false else Function.update η ν true) μ =
      (∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ) +
      (if η ν then
        ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
          (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
      else 0) := by
    unfold smoothQuarterLinShift
    cases hην : η ν <;> simpa [hην] using hshift_ν
  have hlhs :
      (if η μ && η ν then F_c x μ ν else 0) +
        (∑ ρ : Fin 4, quarterCoeff (η μ) (η ρ) • F_c x μ ρ) +
        (∑ ρ : Fin 4,
          quarterCoeff ((if η μ then Function.update η μ false else Function.update η μ true) ν)
            ((if η μ then Function.update η μ false else Function.update η μ true) ρ) •
            F_c (if η μ then shiftSite4D x μ else x) ν ρ) -
        (∑ ρ : Fin 4,
          quarterCoeff ((if η ν then Function.update η ν false else Function.update η ν true) μ)
            ((if η ν then Function.update η ν false else Function.update η ν true) ρ) •
            F_c (if η ν then shiftSite4D x ν else x) μ ρ) -
        (∑ ρ : Fin 4, quarterCoeff (η ν) (η ρ) • F_c x ν ρ) =
      (1 / 4 : ℝ) • F_c x μ ν +
        (if η μ then
          ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
            (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
        else 0) -
        (if η ν then
          ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
            (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
        else 0) := by
    have _ := hdiag x μ
    rw [hshift_μ, hshift_ν]
    calc (if η μ && η ν then F_c x μ ν else 0) +
            (∑ ρ : Fin 4, quarterCoeff (η μ) (η ρ) • F_c x μ ρ) +
            ((∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) +
              (if η μ then
                ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
                  (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
              else 0)) -
            ((∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ) +
              (if η ν then
                ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
                  (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
              else 0)) -
            (∑ ρ : Fin 4, quarterCoeff (η ν) (η ρ) • F_c x ν ρ)
        = ((if η μ && η ν then F_c x μ ν else 0) +
            (∑ ρ : Fin 4, quarterCoeff (η μ) (η ρ) • F_c x μ ρ) +
            (∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) • F_c x ν ρ) -
            (∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) • F_c x μ ρ) -
            (∑ ρ : Fin 4, quarterCoeff (η ν) (η ρ) • F_c x ν ρ)) +
          (if η μ then
            ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
              (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
          else 0) -
          (if η ν then
            ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
              (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
          else 0) := by abel
      _ = _ := by rw [hconst_cancel]
  cases hημ : η μ <;> cases hην : η ν <;>
    simpa [hημ, hην] using hlhs

/-- **`SQBS2b` (`smoothQuarterLinPlaq_constant_curv_and_action_eq`):**
    On EVERY constant antisymmetric curvature field `F_c` (`∀ x y μ ν, F_c x μ ν = F_c y μ ν`,
    covering every twisted-torus Maxwell minimum of `Reading Log §62.2`):
    1. All `16` fine plaquettes in every cell `x` and every plane `μ ≠ ν` satisfy
       `smoothQuarterLinPlaq F_c x η μ ν = (1 / 4 : ℝ) • F_c x μ ν` identically;
    2. The linearized fine Wilson action `∑ x, ∑ η, ∑ pq, (1 / 2) * ‖smoothQuarterLinPlaq‖ ^ 2`
       equals **exact `1 * ∑ x, ∑ pq, (1 / 2) * ‖F_c x pq.1.1 pq.1.2‖ ^ 2`** (4× drop from
       `CBBC1`'s `4 * S_W`);
    3. The linearized fine `1 × 2` Symanzik rectangle action (summing adjacent pairs of `1 / 4`
       plaquettes `= (1 / 2) • F_c`) equals **exact `8 * ∑ x, ∑ pq, (1 / 2) * ‖F_c‖ ^ 2`**
       (exact continuum ratio, 2× lower than `CBBC2`'s `16 * S_W`). -/
theorem smoothQuarterLinPlaq_constant_curv_and_action_eq
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F_c : Site4D Nc → Fin 4 → Fin 4 → E)
    (hanti : ∀ x α β, F_c x β α = -F_c x α β)
    (hdiag : ∀ x α, F_c x α α = 0)
    (hconst : ∀ x y α β, F_c x α β = F_c y α β) :
    (∀ (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4}, μ ≠ ν →
      smoothQuarterLinPlaq F_c x η μ ν = (1 / 4 : ℝ) • F_c x μ ν) ∧
    (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (1 / 2 : ℝ) * ‖smoothQuarterLinPlaq F_c x η pq.1.1 pq.1.2‖ ^ 2) =
      ∑ x : Site4D Nc, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (1 / 2 : ℝ) * ‖F_c x pq.1.1 pq.1.2‖ ^ 2 ∧
    (∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      (1 / 2 : ℝ) *
        ‖smoothQuarterLinPlaq F_c x η μ ν +
          smoothQuarterLinPlaq F_c x (Function.update η μ (!η μ)) μ ν‖ ^ 2) =
      8 * ∑ x : Site4D Nc, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (1 / 2 : ℝ) * ‖F_c x pq.1.1 pq.1.2‖ ^ 2 := by
  have hpt : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4}, μ ≠ ν →
      smoothQuarterLinPlaq F_c x η μ ν = (1 / 4 : ℝ) • F_c x μ ν := fun x η μ ν hne ↦ by
    rw [smoothQuarterLinPlaq_decomp_exact_sqbs F_c hanti hdiag x η hne]
    have h1 : ∀ ρ, F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ = 0 := fun ρ ↦ by
      rw [hconst (shiftSite4D x μ) x ν ρ, sub_self]
    have h2 : ∀ ρ, F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ = 0 := fun ρ ↦ by
      rw [hconst (shiftSite4D x ν) x μ ρ, sub_self]
    simp [h1, h2]
  have hcard16 : (Fintype.card (Fin 4 → Bool) : ℝ) = 16 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  refine ⟨hpt, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    have hterm : ∀ η : Fin 4 → Bool,
        (1 / 2 : ℝ) * ‖smoothQuarterLinPlaq F_c x η pq.1.1 pq.1.2‖ ^ 2 =
          (1 / 16 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x pq.1.1 pq.1.2‖ ^ 2) := fun η ↦ by
      rw [hpt x η (ne_of_lt pq.2), norm_smul]
      norm_num; ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard16]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner : ∀ η : Fin 4 → Bool,
        (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (1 / 2 : ℝ) *
            ‖smoothQuarterLinPlaq F_c x η μ ν +
              smoothQuarterLinPlaq F_c x (Function.update η μ (!η μ)) μ ν‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (1 / 2 : ℝ) * ‖F_c x pq.1.1 pq.1.2‖ ^ 2 := fun η ↦ by
      have hterm : ∀ (μ : Fin 4) (ν : Fin 4), ν ∈ Finset.univ.erase μ →
          (1 / 2 : ℝ) *
            ‖smoothQuarterLinPlaq F_c x η μ ν +
              smoothQuarterLinPlaq F_c x (Function.update η μ (!η μ)) μ ν‖ ^ 2 =
          if hlt : μ < ν then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x μ ν‖ ^ 2)
          else if hgt : ν < μ then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x ν μ‖ ^ 2)
          else 0 := fun μ ν hν ↦ by
        have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
        rw [hpt x η hne, hpt x (Function.update η μ (!η μ)) hne, ← add_smul]
        have hhalf : ((1 / 4 : ℝ) + 1 / 4) • F_c x μ ν = (1 / 2 : ℝ) • F_c x μ ν := by
          congr 1; norm_num
        rw [hhalf, norm_smul]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp only [hlt, ↓reduceDIte]; norm_num; ring
        · have hnot : ¬ μ < ν := not_lt.mpr hgt.le
          simp only [hnot, hgt, ↓reduceDIte]
          rw [hanti x ν μ, norm_neg]
          norm_num; ring
      have hsum_er :
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            (1 / 2 : ℝ) *
              ‖smoothQuarterLinPlaq F_c x η μ ν +
                smoothQuarterLinPlaq F_c x (Function.update η μ (!η μ)) μ ν‖ ^ 2) =
          ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            (if hlt : μ < ν then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x μ ν‖ ^ 2)
             else if hgt : ν < μ then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x ν μ‖ ^ 2)
             else 0) :=
        Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν hν ↦ hterm μ ν hν
      rw [hsum_er]
      -- Expand explicitly over `Fin 4` pairs.
      have hfin : ∀ g : Fin 4 → Fin 4 → ℝ,
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            (if μ < ν then g μ ν else if ν < μ then g ν μ else 0)) =
          2 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq.1.1 pq.1.2 := fun g ↦ by
        have hsub : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq.1.1 pq.1.2) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then g μ ν else 0 := by
          rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
          exact (Finset.sum_subtype (p := fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
            (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) (fun p ↦ by simp)
            (fun p ↦ g p.1 p.2)).symm
        have hlt_eq : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, if μ < ν then g μ ν else 0) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then g μ ν else 0 := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          simp
        have hgt_eq : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, if ν < μ then g ν μ else 0) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then g μ ν else 0 := by
          have h1 : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, if ν < μ then g ν μ else 0) =
              ∑ μ : Fin 4, ∑ ν : Fin 4, if ν < μ then g ν μ else 0 := by
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
            simp
          rw [h1, Finset.sum_comm]
        have hsplit : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            (if μ < ν then g μ ν else if ν < μ then g ν μ else 0)) =
            (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, if μ < ν then g μ ν else 0) +
            (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, if ν < μ then g ν μ else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          by_cases h1 : μ < ν
          · have h2 : ¬ ν < μ := not_lt.mpr h1.le
            simp [h1, h2]
          · by_cases h2 : ν < μ
            · simp [h1, h2]
            · simp [h1, h2]
        rw [hsplit, hlt_eq, hgt_eq, hsub]; ring
      have hfin_app := hfin (fun μ ν ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x μ ν‖ ^ 2))
      have heq_dite : ∀ (μ ν : Fin 4),
          (if hlt : μ < ν then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x μ ν‖ ^ 2)
           else if hgt : ν < μ then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x ν μ‖ ^ 2) else 0) =
          (if μ < ν then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x μ ν‖ ^ 2)
           else if ν < μ then (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖F_c x ν μ‖ ^ 2) else 0) :=
        fun _ _ ↦ rfl
      simp_rw [heq_dite]
      rw [hfin_app, ← Finset.mul_sum]
      ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard16]
    ring

/-- **`SQBS2c` (`smoothQuarterLinPlaq_general_grad_decomp`):**
    For EVERY general (non-constant!) antisymmetric coarse curvature field `F_c` on ANY 4-torus
    `Nc`, every fine plaquette `(blockSite4D x η, (μ, ν))` (`μ ≠ ν`) deviates from `(1 / 4) • F_c`
    purely by a dimension-6 coarse curvature gradient `Δ_grad`:
    `‖smoothQuarterLinPlaq F_c x η μ ν - (1 / 4) • F_c x μ ν‖ ≤
    (1 / 4) * (∑ ρ, ‖F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ‖ +
    ∑ ρ, ‖F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ‖)`. -/
theorem smoothQuarterLinPlaq_general_grad_decomp
    {Nc : Fin 4 → ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F_c : Site4D Nc → Fin 4 → Fin 4 → E)
    (hanti : ∀ x α β, F_c x β α = -F_c x α β)
    (hdiag : ∀ x α, F_c x α α = 0)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν) :
    ‖smoothQuarterLinPlaq F_c x η μ ν - (1 / 4 : ℝ) • F_c x μ ν‖ ≤
      (1 / 4 : ℝ) *
        ((∑ ρ : Fin 4, ‖F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ‖) +
         (∑ ρ : Fin 4, ‖F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ‖)) := by
  have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
    cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
  rw [smoothQuarterLinPlaq_decomp_exact_sqbs F_c hanti hdiag x η hne]
  have hsub : (1 / 4 : ℝ) • F_c x μ ν +
      (if η μ then
        ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
          (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
      else 0) -
      (if η ν then
        ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
          (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
      else 0) - (1 / 4 : ℝ) • F_c x μ ν =
      (if η μ then
        ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
          (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
      else 0) -
      (if η ν then
        ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
          (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
      else 0) := by abel
  rw [hsub]
  have hbd1 : ‖if η μ then
        ∑ ρ : Fin 4, quarterCoeff (η ν) (if ρ = μ then false else η ρ) •
          (F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ)
      else 0‖ ≤ (1 / 4 : ℝ) * ∑ ρ : Fin 4, ‖F_c (shiftSite4D x μ) ν ρ - F_c x ν ρ‖ := by
    cases η μ
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    · simp only [↓reduceIte]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hqc_le _ _) (norm_nonneg _)
  have hbd2 : ‖if η ν then
        ∑ ρ : Fin 4, quarterCoeff (η μ) (if ρ = ν then false else η ρ) •
          (F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ)
      else 0‖ ≤ (1 / 4 : ℝ) * ∑ ρ : Fin 4, ‖F_c (shiftSite4D x ν) μ ρ - F_c x μ ρ‖ := by
    cases η ν
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    · simp only [↓reduceIte]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hqc_le _ _) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith)

end SQBS2

/-! ## Section 3 (`SQBS3`): Nonlinear Group Lift, Tree-Gauge Invariance, & Chart Nesting -/

section SQBS3

/-- Antisymmetric coarse Lie-algebra curvature field `coarseCurvVec F V x μ ν ∈ E` extracted via
    `logVec` on `plaquetteHolonomy4D V (x, (μ, ν))`. -/
def coarseCurvVec
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (V : Link4D Nc → G) (x : Site4D Nc) (μ ν : Fin 4) :
    EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :=
  if hlt : μ < ν then
    logVec (faithfulRange F) (isClosed_faithfulRange F)
      (faithfulOnto F (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)))
  else if hgt : ν < μ then
    -(logVec (faithfulRange F) (isClosed_faithfulRange F)
      (faithfulOnto F (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))))
  else 0

/-- Nonlinear group lift of `smoothQuarterLinShift (coarseCurvVec F V)` around `coarseBlockBg`:
    multiplies every fine link `e = (blockSite4D x η, μ)` of `extendTreeOne (coarseBlockBg V)` by
    `expEucl (smoothQuarterLinShift (coarseCurvVec F V) x η μ)`. -/
def smoothQuarterFineConfig
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) : Link4D Nf → G := fun e ↦
  let p := (blockSiteEquiv hNf).symm e.1
  extendTreeOne (coarseBlockBg hNf V) e *
    (faithfulHomeomorph F).symm
      (expEucl (faithfulRange F) (isClosed_faithfulRange F)
        (smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 e.2))

/-- Intra-block tree-gauge-fixed non-tree image `smoothQuarterNonTree F hNf V` of
    `smoothQuarterFineConfig F hNf V`. Its tree-extended configuration `extendTreeOne` is
    gauge-equivalent to `smoothQuarterFineConfig` via `intraBlockTreeGauge`. -/
def smoothQuarterNonTree
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) : NonTreeLink4D Nc Nf → G := fun w ↦
  let U := smoothQuarterFineConfig F hNf V
  gaugeTransform4D (intraBlockTreeGauge hNf U) U w.1

private def repUnitary_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private lemma rep_inv_eq_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma frobNorm_rep_mul_left_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_sqbs F g) A

private lemma frobNorm_rep_mul_right_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_sqbs F g)

private lemma frobNorm_rep_sub_one_inv_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, (rep_inv_eq_sqbs F g).1]
  rw [← frobNorm_rep_mul_left_sqbs F g (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_conj_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    frobNorm (F.rep.ρ (h * g * h⁻¹) - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ (h * g * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ g - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, mul_sub, sub_mul, mul_one, (rep_inv_eq_sqbs F h).1]
  rw [heq, frobNorm_rep_mul_right_sqbs F _ h⁻¹, frobNorm_rep_mul_left_sqbs F h _]

private lemma frobNorm_rep_sub_one_mul_le_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (a b : G) :
    frobNorm (F.rep.ρ (a * b) - 1) ≤
      frobNorm (F.rep.ρ a - 1) + frobNorm (F.rep.ρ b - 1) := by
  have heq : F.rep.ρ (a * b) - 1 = (F.rep.ρ a - 1) * F.rep.ρ b + (F.rep.ρ b - 1) := by
    rw [F.rep.ρ_mul, sub_mul, one_mul]; abel
  rw [heq]
  have h1 := frobNorm_add_le ((F.rep.ρ a - 1) * F.rep.ρ b) (F.rep.ρ b - 1)
  rwa [frobNorm_rep_mul_right_sqbs F _ b] at h1

private lemma frobNorm_rep_sub_eq_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ g - F.rep.ρ h) = frobNorm (F.rep.ρ (h⁻¹ * g) - 1) := by
  have heq : F.rep.ρ h⁻¹ * (F.rep.ρ g - F.rep.ρ h) = F.rep.ρ (h⁻¹ * g) - 1 := by
    rw [mul_sub, ← F.rep.ρ_mul, (rep_inv_eq_sqbs F h).2]
  rw [← frobNorm_rep_mul_left_sqbs F h⁻¹ (F.rep.ρ g - F.rep.ρ h), heq]

private lemma frobNorm_prod4_diff_le_sqbs
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (v0 v1 v2 v3 w0 w1 w2 w3 : G) :
    frobNorm (F.rep.ρ (v0 * v1 * v2⁻¹ * v3⁻¹) - F.rep.ρ (w0 * w1 * w2⁻¹ * w3⁻¹)) ≤
      frobNorm (F.rep.ρ (w0⁻¹ * v0) - 1) + frobNorm (F.rep.ρ (w1⁻¹ * v1) - 1) +
        frobNorm (F.rep.ρ (w2⁻¹ * v2) - 1) + frobNorm (F.rep.ρ (w3⁻¹ * v3) - 1) := by
  have hstep : ∀ (a b c e : G),
      frobNorm (F.rep.ρ (a * b) - F.rep.ρ (c * e)) ≤
        frobNorm (F.rep.ρ a - F.rep.ρ c) + frobNorm (F.rep.ρ b - F.rep.ρ e) := by
    intro a b c e
    have heq : F.rep.ρ (a * b) - F.rep.ρ (c * e) =
        (F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b + F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e) := by
      rw [F.rep.ρ_mul, F.rep.ρ_mul, sub_mul, mul_sub]; abel
    rw [heq]
    have h1 := frobNorm_add_le ((F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b)
      (F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e))
    rw [frobNorm_rep_mul_right_sqbs F _ b, frobNorm_rep_mul_left_sqbs F c _] at h1
    exact h1
  have hinv_diff : ∀ (v w : G),
      frobNorm (F.rep.ρ v⁻¹ - F.rep.ρ w⁻¹) = frobNorm (F.rep.ρ (w⁻¹ * v) - 1) := by
    intro v w
    rw [frobNorm_rep_sub_eq_sqbs F v⁻¹ w⁻¹, inv_inv]
    have hconj : w * v⁻¹ = w * (w⁻¹ * v)⁻¹ * w⁻¹ := by group
    rw [hconj, frobNorm_rep_sub_one_conj_sqbs F, frobNorm_rep_sub_one_inv_sqbs F]
  have h1 := hstep (v0 * v1 * v2⁻¹) v3⁻¹ (w0 * w1 * w2⁻¹) w3⁻¹
  have h2 := hstep (v0 * v1) v2⁻¹ (w0 * w1) w2⁻¹
  have h3 := hstep v0 v1 w0 w1
  rw [frobNorm_rep_sub_eq_sqbs F v0 w0, frobNorm_rep_sub_eq_sqbs F v1 w1] at h3
  rw [hinv_diff v2 w2] at h2
  rw [hinv_diff v3 w3] at h1
  linarith

private lemma wilsonPlaq_conj_sqbs {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, one_mul]

private lemma mem_expBall_of_frobNorm_lt_half_sqbs
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r_w : ℝ} (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    {g : G} (hfn : frobNorm (F.rep.ρ g - 1) < (1 / 2 : ℝ) * r_w) :
    faithfulOnto F g ∈ expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := by
  by_contra hout
  have hfloor := (faithfulChartExtRadius_spec F).2.2 hrw_pos hrw_le g hout
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  rw [hs1] at hid
  have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 < ((1 / 2 : ℝ) * r_w) ^ 2 := by
    have hnn := frobNorm_nonneg (F.rep.ρ g - 1)
    nlinarith
  linarith

private lemma logVec_norm_le_two_frobNorm_sqbs
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {g : G} (hfn : frobNorm (F.rep.ρ g - 1) < (1 / 2 : ℝ) * faithfulChartExtRadius F) :
    ‖logVec (faithfulRange F) (isClosed_faithfulRange F) (faithfulOnto F g)‖ ≤
      2 * frobNorm (F.rep.ρ g - 1) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hspec := faithfulChartExtRadius_spec F
  have hmem := mem_expBall_of_frobNorm_lt_half_sqbs F hspec.1 le_rfl hfn
  rcases hmem with ⟨X_lie, hX_ball, hX_eq⟩
  let x := (chartToLie H hCl).symm X_lie
  have hx_lt : ‖x‖ < faithfulChartExtRadius F := by
    have h := frobNorm_chartToLie H hCl x
    rw [(chartToLie H hCl).apply_symm_apply] at h
    rw [← h]; exact hX_ball
  have hx_10 : ‖x‖ ≤ 1 / 10 :=
    hx_lt.le.trans (hspec.2.1.trans (haarChartRadius_le_tenth H hCl))
  have hexp_x : expEucl H hCl x = faithfulOnto F g := by
    unfold expEucl; rw [(chartToLie H hCl).apply_symm_apply]; exact hX_eq
  have hlog : logVec H hCl (faithfulOnto F g) = x := by
    rw [← hexp_x, logVec_expEucl H hCl hx_10]
  rw [hlog]
  have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
    rw [norm_zero]; norm_num
  have hbilip := (expEucl_biLipschitz_tenth H hCl (x₁ := x) (x₂ := 0) hx_10 h0_10).1
  rw [sub_zero, expEucl_zero_mat H hCl] at hbilip
  have hmat : ((expEucl H hCl x).1 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ g :=
    congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) hexp_x
  rw [hmat] at hbilip
  linarith

private lemma extendTreeOne_smoothQuarterNonTree_eq_gaugeTransform_sqbs
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    extendTreeOne (smoothQuarterNonTree F hNf V) =
      gaugeTransform4D (intraBlockTreeGauge hNf (smoothQuarterFineConfig F hNf V))
        (smoothQuarterFineConfig F hNf V) := by
  funext e
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]
    rfl
  · simp only [he, ↓reduceDIte]
    have hmem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := not_not.mp he
    rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
    exact (intraBlockTreeGauge_fixes_tree hNf (smoothQuarterFineConfig F hNf V) t).symm

/-- **`SQBS3a` (`smoothQuarterFineConfig_norm_and_treeGauge_inv`):**
    1. Local Frobenius shift bound: whenever `∀ p_c ∈ coarseCellPlaqFinset Nc x, D(V_{p_c}) ≤ δ_V`
       with `2 * √(2 * δ_V) < faithfulChartExtRadius F`, every fine link shift in cell `x` obeys
       `‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ (3 / 2) * √(2 * δ_V)`;
    2. Exact intra-block gauge invariance: `extendTreeOne (smoothQuarterNonTree F hNf V)` yields
       IDENTICAL `F.wilsonPlaq` on every fine plaquette, IDENTICAL `wilsonAction4D`, IDENTICAL
       `symanzikRectAction4D`, and IDENTICAL `stapledBlockKer` weights as
       `smoothQuarterFineConfig F hNf V`. -/
theorem smoothQuarterFineConfig_norm_and_treeGauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    (∀ (x : Site4D Nc) {δ_V : ℝ}, 0 ≤ δ_V →
      2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F →
      (∀ p_c ∈ coarseCellPlaqFinset Nc x,
        (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) →
      ∀ (η : Fin 4 → Bool) (μ : Fin 4),
        ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤
          (3 / 2 : ℝ) * Real.sqrt (2 * δ_V)) ∧
    (∀ p_f : Plaquette4D Nf,
      F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne (smoothQuarterNonTree F hNf V)) p_f) =
        F.wilsonPlaq (plaquetteHolonomy4D (smoothQuarterFineConfig F hNf V) p_f)) ∧
    (∀ β : ℝ,
      wilsonAction4D F.wilsonPlaq β (extendTreeOne (smoothQuarterNonTree F hNf V)) =
        wilsonAction4D F.wilsonPlaq β (smoothQuarterFineConfig F hNf V)) ∧
    (symanzikRectAction4D F.wilsonPlaq (extendTreeOne (smoothQuarterNonTree F hNf V)) =
      symanzikRectAction4D F.wilsonPlaq (smoothQuarterFineConfig F hNf V)) ∧
    (∀ a₀ : ℝ,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (extendTreeOne (smoothQuarterNonTree F hNf V)) V =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (smoothQuarterFineConfig F hNf V) V) := by
  have hs := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have heq_gt := extendTreeOne_smoothQuarterNonTree_eq_gaugeTransform_sqbs F hNf V
  have hplaq_eq : ∀ p_f : Plaquette4D Nf,
      F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne (smoothQuarterNonTree F hNf V)) p_f) =
        F.wilsonPlaq (plaquetteHolonomy4D (smoothQuarterFineConfig F hNf V) p_f) := fun p_f ↦ by
    rw [heq_gt, plaquetteHolonomy4D_gaugeTransform]
    exact wilsonPlaq_conj_sqbs F _ _
  refine ⟨fun x δ_V _hδ_nn hrad hVx η μ ↦ ?_, hplaq_eq, fun β ↦ ?_, ?_, fun a₀ ↦ ?_⟩
  · have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
      cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
    have hcurv_le : ∀ ν : Fin 4, ν ≠ μ →
        ‖coarseCurvVec F V x μ ν‖ ≤ 2 * Real.sqrt (2 * δ_V) := fun ν hne ↦ by
      have hplaq_fn : ∀ (α β : Fin 4) (hlt : α < β),
          ‖logVec (faithfulRange F) (isClosed_faithfulRange F)
            (faithfulOnto F (plaquetteHolonomy4D V (x, ⟨(α, β), hlt⟩)))‖ ≤
            2 * Real.sqrt (2 * δ_V) := fun α β hlt ↦ by
        have hmem : (x, ⟨(α, β), hlt⟩) ∈ coarseCellPlaqFinset Nc x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hD := hVx (x, ⟨(α, β), hlt⟩) hmem
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          (plaquetteHolonomy4D V (x, ⟨(α, β), hlt⟩))
        rw [hs1] at hid
        have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(α, β), hlt⟩)) - 1) ≤
            Real.sqrt (2 * δ_V) := by
          have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(α, β), hlt⟩)) - 1) ^ 2 ≤
              2 * δ_V := by linarith
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
        have hfn_lt : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(α, β), hlt⟩)) - 1) <
            (1 / 2 : ℝ) * faithfulChartExtRadius F := by linarith
        exact (logVec_norm_le_two_frobNorm_sqbs F hfn_lt).trans (by linarith)
      unfold coarseCurvVec
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · simp only [hlt, ↓reduceDIte]
        exact hplaq_fn μ ν hlt
      · have hnot : ¬ μ < ν := not_lt.mpr hgt.le
        simp only [hnot, hgt, ↓reduceDIte, norm_neg]
        exact hplaq_fn ν μ hgt
    unfold smoothQuarterLinShift
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
    have hdiag0 : coarseCurvVec F V x μ μ = 0 := by
      unfold coarseCurvVec
      simp
    rw [hdiag0, smul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ ν ∈ Finset.univ.erase μ, ‖quarterCoeff (η μ) (η ν) • coarseCurvVec F V x μ ν‖)
        ≤ ∑ _ν ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * (2 * Real.sqrt (2 * δ_V))) := by
          refine Finset.sum_le_sum fun ν hν ↦ ?_
          have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hqc_le _ _) (hcurv_le ν hne) (norm_nonneg _) (by norm_num)
      _ = ((Finset.univ.erase μ).card : ℝ) * ((1 / 4 : ℝ) * (2 * Real.sqrt (2 * δ_V))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
          have hcard : (Finset.univ.erase μ).card = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
          rw [hcard]; norm_num; ring
  · unfold wilsonAction4D
    congr 1
    refine Finset.sum_congr rfl fun p_f _ ↦ hplaq_eq p_f
  · unfold symanzikRectAction4D
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [heq_gt]
    set g := intraBlockTreeGauge hNf (smoothQuarterFineConfig F hNf V)
    set U := smoothQuarterFineConfig F hNf V
    have hrect_conj : rect1x2Holonomy4D (gaugeTransform4D g U) y μ ν =
        g y * rect1x2Holonomy4D U y μ ν * (g y)⁻¹ :=
      Aperanton.CoupledSchurExitAndDressedHeatBath4D.rect1x2Holonomy4D_gaugeTransform_conj
        g U y μ ν
    rw [hrect_conj, wilsonPlaq_conj_sqbs F]
  · rw [heq_gt]
    exact stapledBlockKer_intraBlock_gauge_inv G hNf hs (wilsonPlaq_conj_sqbs F) a₀
      (coarseGaugeOf_intraBlockTreeGauge hNf (smoothQuarterFineConfig F hNf V))
      (smoothQuarterFineConfig F hNf V) V

private lemma frobNorm_intraBlockTreeGauge_le_sqbs
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (z : Site4D Nc) {δ_V : ℝ} (_hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hVz : ∀ p_c ∈ coarseCellPlaqFinset Nc z,
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (η : Fin 4 → Bool) :
    frobNorm (F.rep.ρ (intraBlockTreeGauge hNf (smoothQuarterFineConfig F hNf V)
        (blockSite4D (Nf := Nf) z η)) - 1) ≤ 12 * Real.sqrt (2 * δ_V) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hspec := faithfulChartExtRadius_spec F
  have hrad_10 : faithfulChartExtRadius F ≤ 1 / 10 :=
    hspec.2.1.trans (haarChartRadius_le_tenth H hCl)
  have hshift_bd : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) z ζ μ‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) :=
    fun ζ μ ↦ by
      have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
        cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
      have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
      have hcurv_le : ∀ ν : Fin 4, ν ≠ μ →
          ‖coarseCurvVec F V z μ ν‖ ≤ 2 * Real.sqrt (2 * δ_V) := fun ν hne ↦ by
        have hplaq_fn : ∀ (α β : Fin 4) (hlt : α < β),
            ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(α, β), hlt⟩)))‖ ≤
              2 * Real.sqrt (2 * δ_V) := fun α β hlt ↦ by
          have hmem : (z, ⟨(α, β), hlt⟩) ∈ coarseCellPlaqFinset Nc z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hD := hVz (z, ⟨(α, β), hlt⟩) hmem
          have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
            (plaquetteHolonomy4D V (z, ⟨(α, β), hlt⟩))
          rw [hs1] at hid
          have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(α, β), hlt⟩)) - 1) ≤
              Real.sqrt (2 * δ_V) := by
            have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(α, β), hlt⟩)) - 1) ^ 2 ≤
                2 * δ_V := by linarith
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
          exact (logVec_norm_le_two_frobNorm_sqbs F (by linarith)).trans (by linarith)
        unfold coarseCurvVec
        rcases lt_or_gt_of_ne hne.symm with hlt | hgt
        · simp only [hlt, ↓reduceDIte]; exact hplaq_fn μ ν hlt
        · have hnot : ¬ μ < ν := not_lt.mpr hgt.le
          simp only [hnot, hgt, ↓reduceDIte, norm_neg]; exact hplaq_fn ν μ hgt
      unfold smoothQuarterLinShift
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have hdiag0 : coarseCurvVec F V z μ μ = 0 := by unfold coarseCurvVec; simp
      rw [hdiag0, smul_zero, zero_add]
      refine (norm_sum_le _ _).trans ?_
      calc (∑ ν ∈ Finset.univ.erase μ, ‖quarterCoeff (ζ μ) (ζ ν) • coarseCurvVec F V z μ ν‖)
          ≤ ∑ _ν ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * (2 * Real.sqrt (2 * δ_V))) := by
            refine Finset.sum_le_sum fun ν hν ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hqc_le _ _) (hcurv_le ν (Finset.mem_erase.mp hν).1) (norm_nonneg _)
              (by norm_num)
        _ = (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ μ),
              Finset.card_univ, Fintype.card_fin]
            norm_num; ring
  have htree_step : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4), ζ μ = false →
      frobNorm (F.rep.ρ (smoothQuarterFineConfig F hNf V (blockSite4D (Nf := Nf) z ζ, μ)) - 1) ≤
        3 * Real.sqrt (2 * δ_V) := fun ζ μ hζ ↦ by
    unfold smoothQuarterFineConfig
    have hinv : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ) = (z, ζ) :=
      (blockSiteEquiv hNf).left_inv (z, ζ)
    have hbg1 : extendTreeOne (coarseBlockBg hNf V) (blockSite4D (Nf := Nf) z ζ, μ) = 1 := by
      unfold extendTreeOne
      by_cases he : (blockSite4D (Nf := Nf) z ζ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he]
        unfold coarseBlockBg
        simp [hinv, hζ]
      · simp only [he, ↓reduceDIte]
    rw [hbg1, one_mul, hinv]
    set v := smoothQuarterLinShift (coarseCurvVec F V) z ζ μ
    have hv_le : ‖v‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := hshift_bd ζ μ
    have hv_10 : ‖v‖ ≤ 1 / 10 := by linarith
    have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
      rw [norm_zero]; norm_num
    have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
    rw [sub_zero, expEucl_zero_mat H hCl] at hlip
    have hrep : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
        ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    rw [hrep]
    linarith [Real.sqrt_nonneg (2 * δ_V)]
  have hcond_step : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4) (b : Bool), ζ μ = false →
      frobNorm (F.rep.ρ (condStepHol (smoothQuarterFineConfig F hNf V)
        (blockSite4D (Nf := Nf) z ζ) μ b) - 1) ≤ 3 * Real.sqrt (2 * δ_V) := fun ζ μ b hζ ↦ by
    cases b
    · simp only [condStepHol, Bool.cond_false, F.rep.ρ_one, sub_self, frobNorm_zero]
      positivity
    · exact htree_step ζ μ hζ
  -- Express `intraBlockTreeGauge` as product of `4` tree steps inside cell `z`.
  unfold intraBlockTreeGauge
  have hinv : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z η) = (z, η) :=
    (blockSiteEquiv hNf).left_inv (z, η)
  rw [hinv]
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  have hw0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
    (blockSite4D_zeroParity z).symm
  have hcs_upd : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4) (b : Bool), ζ μ = false →
      condStepSite (blockSite4D (Nf := Nf) z ζ) μ b =
        blockSite4D (Nf := Nf) z (Function.update ζ μ b) := fun ζ μ b hζ ↦ by
    cases b
    · have hupd : Function.update ζ μ false = ζ := by rw [← hζ, Function.update_eq_self]
      simp [condStepSite, hupd]
    · simp only [condStepSite, Bool.cond_true]
      funext ν
      by_cases h : ν = μ
      · subst h; simp [shiftSite4D, blockSite4D, fineOffset, hζ, boolStep]
      · simp [shiftSite4D, h, blockSite4D, fineOffset]
  have hw1 : condStepSite (dblSite4D (Nf := Nf) z) 0 (η 0) =
      blockSite4D z ![η 0, false, false, false] := by
    rw [hw0, hcs_upd _ 0 (η 0) rfl]
    congr 1; funext i; fin_cases i <;> simp
  have hw2 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, false, false, false]) 1 (η 1) =
      blockSite4D z ![η 0, η 1, false, false] := by
    rw [hcs_upd _ 1 (η 1) rfl]
    congr 1; funext i; fin_cases i <;> simp
  have hw3 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, η 1, false, false]) 2 (η 2) =
      blockSite4D z ![η 0, η 1, η 2, false] := by
    rw [hcs_upd _ 2 (η 2) rfl]
    congr 1; funext i; fin_cases i <;> simp
  rw [hw1, hw2, hw3, hw0]
  have h1 := frobNorm_rep_sub_one_mul_le_sqbs F
    (condStepHol (smoothQuarterFineConfig F hNf V) (blockSite4D z (fun _ ↦ false)) 0 (η 0) *
      condStepHol (smoothQuarterFineConfig F hNf V)
        (blockSite4D z ![η 0, false, false, false]) 1 (η 1) *
      condStepHol (smoothQuarterFineConfig F hNf V)
        (blockSite4D z ![η 0, η 1, false, false]) 2 (η 2))
    (condStepHol (smoothQuarterFineConfig F hNf V)
      (blockSite4D z ![η 0, η 1, η 2, false]) 3 (η 3))
  have h2 := frobNorm_rep_sub_one_mul_le_sqbs F
    (condStepHol (smoothQuarterFineConfig F hNf V) (blockSite4D z (fun _ ↦ false)) 0 (η 0) *
      condStepHol (smoothQuarterFineConfig F hNf V)
        (blockSite4D z ![η 0, false, false, false]) 1 (η 1))
    (condStepHol (smoothQuarterFineConfig F hNf V)
      (blockSite4D z ![η 0, η 1, false, false]) 2 (η 2))
  have h3 := frobNorm_rep_sub_one_mul_le_sqbs F
    (condStepHol (smoothQuarterFineConfig F hNf V) (blockSite4D z (fun _ ↦ false)) 0 (η 0))
    (condStepHol (smoothQuarterFineConfig F hNf V)
      (blockSite4D z ![η 0, false, false, false]) 1 (η 1))
  have hb0 := hcond_step (fun _ ↦ false) 0 (η 0) rfl
  have hb1 := hcond_step ![η 0, false, false, false] 1 (η 1) rfl
  have hb2 := hcond_step ![η 0, η 1, false, false] 2 (η 2) rfl
  have hb3 := hcond_step ![η 0, η 1, η 2, false] 3 (η 3) rfl
  linarith

private lemma shiftSite4D_blockSite4D_cell_mem_nbr_sqbs {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    ((blockSiteEquiv hNf).symm (shiftSite4D (blockSite4D (Nf := Nf) x η) μ)).1 ∈
      cellShiftNbr x := by
  have hsh : ∃ (z : Site4D Nc) (η' : Fin 4 → Bool),
      z ∈ cellShiftNbr x ∧ shiftSite4D (blockSite4D (Nf := Nf) x η) μ = blockSite4D z η' := by
    cases hη : η μ
    · refine ⟨x, Function.update η μ true, Finset.mem_insert_self x _, ?_⟩
      funext ν
      by_cases h : ν = μ
      · subst h; simp [shiftSite4D, blockSite4D, fineOffset, hη, boolStep]
      · simp [shiftSite4D, h, blockSite4D, fineOffset]
    · refine ⟨shiftSite4D x μ, Function.update η μ false,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨μ, Finset.mem_univ μ, rfl⟩), ?_⟩
      funext ν
      by_cases h : ν = μ
      · subst h
        have hstep : ((2 * (x ν).val + 1 : ℕ) : ZMod (Nf ν)) + 1 =
            ((2 * ((x ν + 1 : ZMod (Nc ν)).val) : ℕ) : ZMod (Nf ν)) := by
          have hnc_pos : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
          have hval : (x ν).val < Nc ν := ZMod.val_lt (x ν)
          by_cases hwrap : (x ν).val + 1 = Nc ν
          · have hx1 : x ν + 1 = 0 := by
              have hcast : ((x ν).val + 1 : ZMod (Nc ν)) = (Nc ν : ZMod (Nc ν)) := by
                have hc := congrArg (Nat.cast : ℕ → ZMod (Nc ν)) hwrap
                push_cast at hc
                exact hc
              rw [ZMod.natCast_zmod_val] at hcast
              simpa using hcast
            rw [hx1, ZMod.val_zero, mul_zero, Nat.cast_zero]
            have h2 : 2 * (x ν).val + 1 + 1 = Nf ν := by rw [hNf ν]; omega
            have hcast : ((2 * (x ν).val + 1 : ℕ) : ZMod (Nf ν)) + 1 = (Nf ν : ZMod (Nf ν)) := by
              rw [← h2]; push_cast; ring
            rw [hcast, ZMod.natCast_self]
          · have hlt : (x ν).val + 1 < Nc ν := by omega
            have hx1 : (x ν + 1 : ZMod (Nc ν)).val = (x ν).val + 1 := by
              have heq : (x ν + 1 : ZMod (Nc ν)) = (((x ν).val + 1 : ℕ) : ZMod (Nc ν)) := by
                push_cast; rw [ZMod.natCast_zmod_val]
              rw [heq, ZMod.val_natCast_of_lt hlt]
            rw [hx1]; push_cast; ring
        have hl : shiftSite4D (blockSite4D (Nf := Nf) x η) ν ν =
            ((2 * (x ν).val + 1 : ℕ) : ZMod (Nf ν)) + 1 := by
          simp only [shiftSite4D, Function.update_self, blockSite4D, dblSite4D, fineOffset,
            Pi.add_apply, hη, boolStep, Bool.cond_true]
          push_cast
          ring
        have hr : blockSite4D (Nf := Nf) (shiftSite4D x ν) (Function.update η ν false) ν =
            ((2 * ((x ν + 1 : ZMod (Nc ν)).val) : ℕ) : ZMod (Nf ν)) := by
          simp only [blockSite4D, dblSite4D, fineOffset, Pi.add_apply, shiftSite4D,
            Function.update_self, boolStep, Bool.cond_false, Nat.cast_zero, add_zero]
        rw [hl, hr]; exact hstep
      · simp [shiftSite4D, h, blockSite4D, dblSite4D, fineOffset]
  rcases hsh with ⟨z, η', hz, heq⟩
  rw [heq]
  have h1 : ((blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z η')).1 = z :=
    congrArg Prod.fst ((blockSiteEquiv hNf).left_inv (z, η'))
  rwa [h1]

/-- **`SQBS3b` (`smoothQuarterNonTree_chart_nesting_and_local_cutoff_one`):**
    **Shifted-Chart Nesting & Local `Λᶜ` Saturation** around `smoothQuarterNonTree F hNf V`:
    for every coarse configuration `V`, every coarse cell `x : Site4D Nc`, and every shifted
    non-tree fluctuation `ζ` (`∀ z ∈ cellShiftNbr x, ∀ j, ‖ζ (z, j)‖ < r_w / 8`), assuming the
    purely local `2`-step neighborhood bound
    `∀ z ∈ (cellShiftNbr x).biUnion cellShiftNbr, ∀ p_c ∈ coarseCellPlaqFinset Nc z, D ≤ δ_V`
    (`0 ≤ δ_V`, `0 < δ_f`, `0 < r_w ≤ faithfulChartExtRadius F`,
    `120 * √(2 * δ_V) ≤ r_w`, `2 * δ_V + 64 * r_w ^ 2 ≤ δ_f`):
    let `W_ζ w := smoothQuarterNonTree F hNf V w * expEucl (ζ ((nonTreeCellEquiv hNf).symm w))`.
    Then:
    1. Cell `x` lies strictly inside the local chart ball around `coarseBlockBg hNf V`:
       `cellInChart F hNf r_w V W_ζ x` (and hence if the hypothesis holds globally on `V` and `ζ`,
       `W_ζ ∈ nonTreeChartRegion F hNf r_w V`);
    2. Local fine-cutoff saturation holds identically on cell `x` (zero global assumption on `V`!):
       `fineCellSmallCutoff hNf F.wilsonPlaq δ_f (extendTreeOne W_ζ) x = 1`. -/
theorem smoothQuarterNonTree_chart_nesting_and_local_cutoff_one
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (x : Site4D Nc)
    {δ_V δ_f r_w : ℝ} (hδV_nn : 0 ≤ δ_V) (hδf : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep_sm : 120 * Real.sqrt (2 * δ_V) ≤ r_w)
    (hsat : 2 * δ_V + 64 * r_w ^ 2 ≤ δ_f)
    (hVx2 : ∀ z ∈ (cellShiftNbr x).biUnion cellShiftNbr,
      ∀ p_c ∈ coarseCellPlaqFinset Nc z,
        (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (ζ : (Site4D Nc × CellNonTreeIdx) →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (hζx : ∀ z ∈ cellShiftNbr x, ∀ j : CellNonTreeIdx, ‖ζ (z, j)‖ < r_w / 8) :
    let W_ζ : NonTreeLink4D Nc Nf → G := fun w ↦
      smoothQuarterNonTree F hNf V w *
        (faithfulHomeomorph F).symm
          (expEucl (faithfulRange F) (isClosed_faithfulRange F)
            (ζ ((nonTreeCellEquiv hNf).symm w)))
    cellInChart F hNf r_w V W_ζ x ∧
    fineCellSmallCutoff hNf F.wilsonPlaq δ_f (extendTreeOne W_ζ) x = 1 := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hspec := faithfulChartExtRadius_spec F
  have hrw_10 : r_w ≤ 1 / 10 := hrw_le.trans (hspec.2.1.trans (haarChartRadius_le_tenth H hCl))
  have hrad_2 : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F := by
    have hrt_nn : 0 ≤ Real.sqrt (2 * δ_V) := Real.sqrt_nonneg _
    linarith
  let U_bg : Link4D Nf → G := extendTreeOne (coarseBlockBg hNf V)
  let U_sm : Link4D Nf → G := smoothQuarterFineConfig F hNf V
  let g_tr : Site4D Nf → G := intraBlockTreeGauge hNf U_sm
  let W_ζ : NonTreeLink4D Nc Nf → G := fun w ↦
    smoothQuarterNonTree F hNf V w *
      (faithfulHomeomorph F).symm (expEucl H hCl (ζ ((nonTreeCellEquiv hNf).symm w)))
  have hnbr_sub : ∀ z ∈ cellShiftNbr x, z ∈ (cellShiftNbr x).biUnion cellShiftNbr := fun z hz ↦
    Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_insert_self z _⟩
  -- Local bound on `frobNorm (ρ((U_bg e)⁻¹ * extendTreeOne W_ζ e) - 1) < (1 / 2) * r_w`
  -- for every fine link `e` based in `cellShiftNbr x`.
  have hlink_close : ∀ e : Link4D Nf,
      ((blockSiteEquiv hNf).symm e.1).1 ∈ cellShiftNbr x →
      frobNorm (F.rep.ρ ((U_bg e)⁻¹ * extendTreeOne W_ζ e) - 1) < (1 / 2 : ℝ) * r_w := by
    intro e he_nbr
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he]
      set p := (blockSiteEquiv hNf).symm e.1
      have hp1_nbr : p.1 ∈ cellShiftNbr x := he_nbr
      have hp1_nbr2 : p.1 ∈ (cellShiftNbr x).biUnion cellShiftNbr := hnbr_sub p.1 hp1_nbr
      have he1_eq : e.1 = blockSite4D (Nf := Nf) p.1 p.2 :=
        ((blockSiteEquiv hNf).right_inv e.1).symm
      set q := (blockSiteEquiv hNf).symm (shiftSite4D e.1 e.2)
      have hq1_nbr2 : q.1 ∈ (cellShiftNbr x).biUnion cellShiftNbr := by
        refine Finset.mem_biUnion.mpr ⟨p.1, hp1_nbr, ?_⟩
        change ((blockSiteEquiv hNf).symm (shiftSite4D e.1 e.2)).1 ∈ cellShiftNbr p.1
        rw [he1_eq]
        exact shiftSite4D_blockSite4D_cell_mem_nbr_sqbs hNf p.1 p.2 e.2
      have hq_eq : shiftSite4D e.1 e.2 = blockSite4D (Nf := Nf) q.1 q.2 :=
        ((blockSiteEquiv hNf).right_inv (shiftSite4D e.1 e.2)).symm
      have hg1 : frobNorm (F.rep.ρ (g_tr e.1) - 1) ≤ 12 * Real.sqrt (2 * δ_V) := by
        rw [he1_eq]
        exact frobNorm_intraBlockTreeGauge_le_sqbs F hNf V p.1 hδV_nn hrad_2 (hVx2 p.1 hp1_nbr2)
          p.2
      have hg2 : frobNorm (F.rep.ρ (g_tr (shiftSite4D e.1 e.2)) - 1) ≤
          12 * Real.sqrt (2 * δ_V) := by
        rw [hq_eq]
        exact frobNorm_intraBlockTreeGauge_le_sqbs F hNf V q.1 hδV_nn hrad_2 (hVx2 q.1 hq1_nbr2)
          q.2
      -- Bound `U_bg e⁻¹ * U_sm e = expEucl (smoothQuarterLinShift ...)`
      have hsm_diff : frobNorm (F.rep.ρ ((U_bg e)⁻¹ * U_sm e) - 1) ≤
          3 * Real.sqrt (2 * δ_V) := by
        have hcancel : (U_bg e)⁻¹ * U_sm e =
            (faithfulHomeomorph F).symm
              (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 e.2)) := by
          dsimp only [U_bg, U_sm, smoothQuarterFineConfig]
          group
          rfl
        rw [hcancel]
        set v := smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 e.2
        have hv_bd : ‖v‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
          have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
            cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
          have hcurv_le : ∀ ν : Fin 4, ν ≠ e.2 →
              ‖coarseCurvVec F V p.1 e.2 ν‖ ≤ 2 * Real.sqrt (2 * δ_V) := fun ν hne ↦ by
            have hplaq_fn : ∀ (α β : Fin 4) (hlt : α < β),
                ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩)))‖ ≤
                  2 * Real.sqrt (2 * δ_V) := fun α β hlt ↦ by
              have hmem : (p.1, ⟨(α, β), hlt⟩) ∈ coarseCellPlaqFinset Nc p.1 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              have hD := hVx2 p.1 hp1_nbr2 (p.1, ⟨(α, β), hlt⟩) hmem
              have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
                (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩))
              rw [hs1] at hid
              have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩)) - 1) ≤
                  Real.sqrt (2 * δ_V) := by
                have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩)) - 1) ^ 2 ≤
                    2 * δ_V := by linarith
                have hrt := Real.sqrt_le_sqrt hsq
                rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
              exact (logVec_norm_le_two_frobNorm_sqbs F (by linarith)).trans (by linarith)
            unfold coarseCurvVec
            rcases lt_or_gt_of_ne hne.symm with hlt | hgt
            · simp only [hlt, ↓reduceDIte]; exact hplaq_fn e.2 ν hlt
            · have hnot : ¬ e.2 < ν := not_lt.mpr hgt.le
              simp only [hnot, hgt, ↓reduceDIte, norm_neg]; exact hplaq_fn ν e.2 hgt
          dsimp only [v]
          unfold smoothQuarterLinShift
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.2)]
          have hdiag0 : coarseCurvVec F V p.1 e.2 e.2 = 0 := by unfold coarseCurvVec; simp
          rw [hdiag0, smul_zero, zero_add]
          refine (norm_sum_le _ _).trans ?_
          calc (∑ ν ∈ Finset.univ.erase e.2,
                  ‖quarterCoeff (p.2 e.2) (p.2 ν) • coarseCurvVec F V p.1 e.2 ν‖)
              ≤ ∑ _ν ∈ Finset.univ.erase e.2, ((1 / 4 : ℝ) * (2 * Real.sqrt (2 * δ_V))) := by
                refine Finset.sum_le_sum fun ν hν ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hqc_le _ _) (hcurv_le ν (Finset.mem_erase.mp hν).1)
                  (norm_nonneg _) (by norm_num)
            _ = (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ e.2),
                  Finset.card_univ, Fintype.card_fin]
                norm_num; ring
        have hv_10 : ‖v‖ ≤ 1 / 10 := by linarith
        have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
          rw [norm_zero]; norm_num
        have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
        rw [sub_zero, expEucl_zero_mat H hCl] at hlip
        have hrep : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
            ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
          have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
          exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        rw [hrep]
        linarith [Real.sqrt_nonneg (2 * δ_V)]
      -- Bound `expEucl (ζ idx)`.
      set idx := (nonTreeCellEquiv hNf).symm ⟨e, he⟩
      have hidx1 : idx.1 = p.1 := rfl
      have hζ_lt : ‖ζ idx‖ < r_w / 8 := by
        have hm : idx.1 ∈ cellShiftNbr x := by rw [hidx1]; exact hp1_nbr
        exact hζx idx.1 hm idx.2
      have hζ_10 : ‖ζ idx‖ ≤ 1 / 10 := by linarith
      have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
        rw [norm_zero]; norm_num
      have hζ_bd : frobNorm (F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (ζ idx))) - 1) <
          (1 / 4 : ℝ) * r_w := by
        have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := ζ idx) (x₂ := 0) hζ_10 h0_10).2
        rw [sub_zero, expEucl_zero_mat H hCl] at hlip
        have hrep : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (ζ idx))) =
            ((expEucl H hCl (ζ idx)).1 : Matrix (Fin d) (Fin d) ℂ) := by
          have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (ζ idx))
          exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        rw [hrep]; linarith
      -- Combine `(U_bg e)⁻¹ * W_ζ ⟨e, he⟩ = ((U_bg e)⁻¹ * g_tr e.1 * U_bg e) *
      --   ((U_bg e)⁻¹ * U_sm e) * (g_tr (e.1 + e.2))⁻¹ * expEucl (ζ idx)`.
      have hbg_w : U_bg e = coarseBlockBg hNf V ⟨e, he⟩ := by
        dsimp only [U_bg]; unfold extendTreeOne; simp [he]
      have hfac : (U_bg e)⁻¹ * W_ζ ⟨e, he⟩ =
          ((U_bg e)⁻¹ * g_tr e.1 * U_bg e) * ((U_bg e)⁻¹ * U_sm e) *
            (g_tr (shiftSite4D e.1 e.2))⁻¹ *
            (faithfulHomeomorph F).symm (expEucl H hCl (ζ idx)) := by
        dsimp only [W_ζ, smoothQuarterNonTree, gaugeTransform4D, U_sm, g_tr, idx]
        group
      rw [hfac]
      have ht1 := frobNorm_rep_sub_one_mul_le_sqbs F
        (((U_bg e)⁻¹ * g_tr e.1 * U_bg e) * ((U_bg e)⁻¹ * U_sm e) *
          (g_tr (shiftSite4D e.1 e.2))⁻¹)
        ((faithfulHomeomorph F).symm (expEucl H hCl (ζ idx)))
      have ht2 := frobNorm_rep_sub_one_mul_le_sqbs F
        (((U_bg e)⁻¹ * g_tr e.1 * U_bg e) * ((U_bg e)⁻¹ * U_sm e))
        (g_tr (shiftSite4D e.1 e.2))⁻¹
      have ht3 := frobNorm_rep_sub_one_mul_le_sqbs F
        ((U_bg e)⁻¹ * g_tr e.1 * U_bg e) ((U_bg e)⁻¹ * U_sm e)
      have hconj_g1 : frobNorm (F.rep.ρ ((U_bg e)⁻¹ * g_tr e.1 * U_bg e) - 1) =
          frobNorm (F.rep.ρ (g_tr e.1) - 1) := by
        have h : (U_bg e)⁻¹ * g_tr e.1 * U_bg e = (U_bg e)⁻¹ * g_tr e.1 * ((U_bg e)⁻¹)⁻¹ := by group
        rw [h, frobNorm_rep_sub_one_conj_sqbs F]
      rw [hconj_g1] at ht3
      rw [frobNorm_rep_sub_one_inv_sqbs F] at ht2
      have hrt_nn : 0 ≤ Real.sqrt (2 * δ_V) := Real.sqrt_nonneg _
      linarith
    · simp only [he, ↓reduceDIte]
      have hbg1 : U_bg e = 1 := by dsimp only [U_bg]; unfold extendTreeOne; simp [he]
      rw [hbg1, inv_one, mul_one, F.rep.ρ_one, sub_self, frobNorm_zero]
      linarith
  constructor
  · -- Part 1: `cellInChart F hNf r_w V W_ζ x`.
    intro j
    set w := nonTreeCellEquiv hNf (x, j)
    have hw_cell : ((blockSiteEquiv hNf).symm w.1.1).1 = x := by
      have hleft : ((nonTreeCellEquiv hNf).symm (nonTreeCellEquiv hNf (x, j))).1 = x :=
        congrArg Prod.fst ((nonTreeCellEquiv hNf).left_inv (x, j))
      exact hleft
    have hcl := hlink_close w.1 (by rw [hw_cell]; exact Finset.mem_insert_self x _)
    have hbg_w : U_bg w.1 = coarseBlockBg hNf V w := by
      dsimp only [U_bg]; unfold extendTreeOne; simp [w.2]
    have hW_w : extendTreeOne W_ζ w.1 = W_ζ w := by
      unfold extendTreeOne; simp [w.2]
    rw [hbg_w, hW_w] at hcl
    exact mem_expBall_of_frobNorm_lt_half_sqbs F hrw_pos hrw_le hcl
  · -- Part 2: `fineCellSmallCutoff hNf F.wilsonPlaq δ_f (extendTreeOne W_ζ) x = 1`.
    unfold fineCellSmallCutoff
    refine Finset.prod_eq_one fun p_f hp_f ↦ ?_
    have hx_eq : ((blockSiteEquiv hNf).symm p_f.1).1 = x := (Finset.mem_filter.mp hp_f).2
    rcases p_f with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    dsimp only at hx_eq
    set p := (blockSiteEquiv hNf).symm y
    have hp1 : p.1 = x := hx_eq
    have hy : y = blockSite4D (Nf := Nf) x p.2 := by
      rw [← hp1]; exact ((blockSiteEquiv hNf).right_inv y).symm
    have hbg_plaq : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩)) - 1) ≤
        Real.sqrt (2 * δ_V) := by
      rw [hy]
      dsimp only [U_bg]
      rw [coarseBlockBg_plaquetteHolonomy_eq hNf V x p.2 hlt]
      cases p.2 μ && p.2 ν
      · simp only [Bool.false_eq_true, ↓reduceIte, F.rep.ρ_one, sub_self, frobNorm_zero]
        exact Real.sqrt_nonneg _
      · simp only [↓reduceIte]
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
        rw [hs1] at hid
        have hmem_c : (x, ⟨(μ, ν), hlt⟩) ∈ coarseCellPlaqFinset Nc x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hbd := hVx2 x (hnbr_sub x (Finset.mem_insert_self x _)) (x, ⟨(μ, ν), hlt⟩) hmem_c
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
    have hdiff : frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) -
        F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩))) ≤ 2 * r_w := by
      unfold plaquetteHolonomy4D
      dsimp only
      have h4 := frobNorm_prod4_diff_le_sqbs F
        (extendTreeOne W_ζ (y, μ)) (extendTreeOne W_ζ (shiftSite4D y μ, ν))
        (extendTreeOne W_ζ (shiftSite4D y ν, μ)) (extendTreeOne W_ζ (y, ν))
        (U_bg (y, μ)) (U_bg (shiftSite4D y μ, ν)) (U_bg (shiftSite4D y ν, μ)) (U_bg (y, ν))
      have hm_y : ((blockSiteEquiv hNf).symm y).1 ∈ cellShiftNbr x := by
        change p.1 ∈ cellShiftNbr x; rw [hp1]; exact Finset.mem_insert_self x _
      have hm_μ : ((blockSiteEquiv hNf).symm (shiftSite4D y μ)).1 ∈ cellShiftNbr x := by
        rw [hy]; exact shiftSite4D_blockSite4D_cell_mem_nbr_sqbs hNf x p.2 μ
      have hm_ν : ((blockSiteEquiv hNf).symm (shiftSite4D y ν)).1 ∈ cellShiftNbr x := by
        rw [hy]; exact shiftSite4D_blockSite4D_cell_mem_nbr_sqbs hNf x p.2 ν
      linarith [(hlink_close (y, μ) hm_y).le, (hlink_close (shiftSite4D y μ, ν) hm_μ).le,
        (hlink_close (shiftSite4D y ν, μ) hm_ν).le, (hlink_close (y, ν) hm_y).le]
    have htri : frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) -
        1) ≤ Real.sqrt (2 * δ_V) + 2 * r_w := by
      have heq : F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) - 1 =
          (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) -
            F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩))) +
          (F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩)) - 1) := by abel
      rw [heq]
      exact (frobNorm_add_le _ _).trans (by linarith)
    have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) -
        1) ^ 2 ≤ (Real.sqrt (2 * δ_V) + 2 * r_w) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    have hsq2 : (Real.sqrt (2 * δ_V) + 2 * r_w) ^ 2 ≤
        2 * (Real.sqrt (2 * δ_V)) ^ 2 + 2 * (2 * r_w) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (2 * δ_V) - 2 * r_w)]
    have hrt_sq : (Real.sqrt (2 * δ_V)) ^ 2 = 2 * δ_V := Real.sq_sqrt (by positivity)
    have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
      (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩))
    have hle_δf : F.wilsonPlaq 1 -
        F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) ≤ δ_f := by
      have hrw2 : 0 ≤ r_w ^ 2 := sq_nonneg r_w
      nlinarith [hsq, hsq2, hrt_sq, hid, hsat]
    have hq : (F.wilsonPlaq 1 -
        F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩))) / δ_f ≤ 1 :=
      (div_le_one hδf).mpr hle_δf
    rw [min_eq_left (by linarith)]
    exact max_eq_right zero_le_one

end SQBS3

/-! ## Section 4 (`SQBS4`): Exact `+3 * S_W(V)` Step-Background Excess & Shifted-Saddle Weld -/

section SQBS4

/-- **`SQBS4` (`stepBg_excess_contrast_and_shiftedSaddle_weld`):**
    Two-sided quantitative contrast & weld directly addressing `Reading Log §62.8`:
    1. **Exact `+3 * S_W(V)` step-background excess contrast:** for EVERY coarse configuration `V`,
       `(∑ p_f, D((extendTreeOne (coarseBlockBg hNf V))_{p_f})) - (∑ p_c, D(V_{p_c})) =
       3 * ∑ p_c, D(V_{p_c})` (strictly positive on every non-flat `V`, showing why expanding
       directly around `coarseBlockBg` carries an `O(1)`-relative `+3 S_W(V)` offset);
    2. **Shifted-saddle + volume-free multi-cell non-chart weld:** combines `CBBC4`'s bare
       two-sided Euclidean saddle sandwich (anchored on `smoothQuarterNonTree` inside
       `nonTreeChartRegion` via `SQBS3b`) with `LCPP2b`'s volume-free multi-cell non-chart Peierls
       bound `(4 * (haarBumpMass (r_w / 12))⁻¹ * exp(-(a₀ * r_w ^ 2 / 40))) ^ Ω.card` and
       `LCPP4a`'s local-region marginal bound `|R| * q_nc` (zero global torus volume factor). -/
theorem stepBg_excess_contrast_and_shiftedSaddle_weld
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f δ_c δ_in δ_mid r_w zV ε_sad δ_ann ε_mis ε_nc : ℝ}
    (ha₀ : 0 ≤ a₀) (hδ_f : 0 < δ_f) (hδ_c : 0 < δ_c)
    (hδ_c_in : δ_c ≤ δ_in) (hδ_in_le : δ_in ≤ δ_mid)
    (hrw_pos : 0 < r_w) (hrw_ext : r_w ≤ faithfulChartExtRadius F)
    (hsep : 144 * Real.sqrt δ_f ≤ r_w)
    (hsat : 4 * δ_in + 64 * r_w ^ 2 ≤ δ_f)
    (hzV : 0 < zV) (hε_sad : 0 ≤ ε_sad) (hεm_nn : 0 ≤ ε_mis) (hεn_nn : 0 ≤ ε_nc)
    (hε_lt1 : ε_mis + ε_nc < 1)
    {B_f : (Link4D Nf → G) → ℝ} (hBf_cont : Continuous B_f) (hBf_nn : ∀ U, 0 ≤ B_f U)
    (hBf_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), B_f (gaugeTransform4D g U) = B_f U)
    {B_c : (Link4D Nc → G) → ℝ} (hBc_cont : Continuous B_c) (hBc_nn : ∀ V, 0 ≤ B_c V)
    (hsad_lo : ∀ V : Link4D Nc → G,
      (∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ 2 * δ_in) →
      (1 - ε_sad) * (zV * B_c V) ≤ stepStapledChartPart G F hNf a₀ B_f r_w V)
    (hsad_hi : ∀ V : Link4D Nc → G,
      (∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ 2 * δ_mid) →
      stepStapledChartPart G F hNf a₀ B_f r_w V ≤ (1 + ε_sad) * (zV * B_c V))
    (hann_l1 :
      let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
      ∫ V : Link4D Nc → G, (χ_m V - χ_c V) * B_c V ∂(linkHaar4D G Nc) ≤
        δ_ann * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc))
    (hmis_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      ∫ V : Link4D Nc → G,
        (1 - χ_m V) * stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (fun U ↦ χ_f U * B_f U) V ∂(linkHaar4D G Nc) ≤
        ε_mis * ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf))
    (hnc_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      ∫ V : Link4D Nc → G,
        stepStapledNonChartTail G F hNf a₀ (fun U ↦ χ_f U * B_f U) r_w V
          ∂(linkHaar4D G Nc) ≤
        ε_nc * ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf)) :
    let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
    let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
    let W_cut : (Link4D Nf → G) → ℝ := fun U ↦ χ_f U * B_f U
    let W_st := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ W_cut
    let ΔE : (Link4D Nc → G) → ℝ := fun V ↦ W_st V - zV * (χ_c V * B_c V)
    (∀ V : Link4D Nc → G,
      (∑ p_f : Plaquette4D Nf,
          ((d : ℝ) -
            F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne (coarseBlockBg hNf V)) p_f))) -
        (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))) =
        3 * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))) ∧
    (∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc) ≤
      ((ε_sad + (2 + 2 * ε_sad) * δ_ann + ε_mis + ε_nc) / (1 - ε_mis - ε_nc)) *
        (zV * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc))) ∧
    (∀ Ω : Finset (Site4D Nc),
      ∫ V : Link4D Nc → G,
          stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w Ω V ∂(linkHaar4D G Nc) ≤
        (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))) ^ Ω.card *
          ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf)) ∧
    (∀ R : Finset (Site4D Nc),
      ∫ V : Link4D Nc → G,
          stepStapledRegionNonChartTail G F hNf a₀ W_cut r_w R V ∂(linkHaar4D G Nc) ≤
        (R.card : ℝ) * (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))) *
          ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf)) := by
  dsimp only
  have hs := F.continuous_wilsonPlaq
  have hrw_chart : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
    hrw_ext.trans (faithfulChartExtRadius_spec F).2.1
  obtain ⟨hχf_cont, hχf_gi, hχf_01, _, hχf_zero, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nf) hs (wilsonPlaq_conj_sqbs F) hδ_f
  let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
  let W_cut : (Link4D Nf → G) → ℝ := fun U ↦ χ_f U * B_f U
  have hWcut_cont : Continuous W_cut := hχf_cont.mul hBf_cont
  have hWcut_nn : ∀ U, 0 ≤ W_cut U := fun U ↦ mul_nonneg (hχf_01 U).1 (hBf_nn U)
  have hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U := fun g U ↦ by
    dsimp only [W_cut, χ_f]; rw [hχf_gi g U, hBf_gi g U]
  have hWcut_supp : ∀ U : Link4D Nf → G, W_cut U ≠ 0 →
      ∀ p_f : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f := fun U hne p_f ↦ by
    have hχne : χ_f U ≠ 0 := left_ne_zero_of_mul hne
    by_contra hgt
    exact hχne (hχf_zero U ⟨p_f, (lt_of_not_ge hgt).le⟩)
  have hcbbc := chartSaddle_sandwich_to_threeZone_l1 G F hNf hδ_f hδ_c hδ_c_in hδ_in_le hrw_pos
    hrw_chart hsat hzV hε_sad hεm_nn hεn_nn hε_lt1 hBf_cont hBf_nn hBf_gi hBc_cont hBc_nn
    hsad_lo hsad_hi hann_l1 hmis_l1 hnc_l1
  refine ⟨fun V ↦ ?_, hcbbc.2.2, fun Ω ↦ ?_, fun R ↦ ?_⟩
  · have h4 := coarseBlockBg_wilsonDeficit_eq F hNf V
    linarith
  · exact stepStapledMultiCellNonChartTail_l1_le G F hNf ha₀ hδ_f hrw_pos hrw_ext hsep hWcut_cont
      hWcut_nn hWcut_gi hWcut_supp Ω
  · exact stepStapledRegionNonChartTail_l1_le G F hNf ha₀ hδ_f hrw_pos hrw_ext hsep hWcut_cont
      hWcut_nn hWcut_gi hWcut_supp R

end SQBS4

end
end Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
