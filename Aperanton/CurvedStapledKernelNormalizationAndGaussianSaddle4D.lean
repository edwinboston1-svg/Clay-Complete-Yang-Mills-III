/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedQuarterSaddleFluctuationExpansion4D

/-!
# Zero-`A_bg` Exact `stapledLinkKer` Normalization Cancellation, Intra-Bundle Variance
# Elimination, Normalized Shifted-Ball Pullback,
  and `PosDef` 1-Loop `log det` Concavity (`UNB §69b`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`
(Section 69b, staked at `066d74fcf7` strictly before code).

1. **`CSGK1` (`stapledMeanMat`, `stapledRelMeanMat`, `freeLinkPartition`,
   `stapledLinkAct_eq_re_trace_meanMat`, `stapledLinkKer_shifted_exact_factorization`,
   `hermitian_psd_re_trace_one_sub_unitary_bounds`, `freeHaar_skew_tilt_odd_parity_bounds`):**
   Exact linear-in-`stapledMeanMat` formula and zero-approximation left+right Haar shifted
   factorization of `stapledLinkKer` for arbitrary shift `g : G`, exact Hermitian PSD bound
   `0 ≤ Re Tr((Aᴴ A) (1 - ρ u)) ≤ frobNorm A ^ 2 * (d - F.wilsonPlaq u)`, and exact `u ↦ u⁻¹`
   odd-parity `cosh` cancellation on skew-Hermitian residuals.
2. **`CSGK2` (`freeLinkPartition_pos`, `freeLinkPartition_sub_le_rpow`,
   `freeLinkPartition_half_div_uniform_bound`,
     `covSmoothQuarter_stapledBlockKer_cancel_eighth_le`):**
   Scalar Young-inequality Hölder interpolation of `freeLinkPartition G F a`, unconditional
   `a`-uniform bound `Z_free(a / 2) / Z_free(a) ≤ C_free`, and exact cancellation of the
   `+(a / 8) * S_W(V)` bare variance term in the full normalized `stapledBlockKer(U_nt, V)`.
3. **`CSGK3` (`covStapledPathCurl`, `covStapledMeanCurl`, `covStapledPathCurl_gauge_cov`,
   `stapledPathHolonomy_fluctuation_secondOrder_noAbg`,
   `stapledLinkKer_fluctuation_gaussian_mean_sandwich_noAbg`):**
   Exact zero-`A_bg` covariant linearized stapled-path curl and 192-path average, exact `Ad_g`
   gauge covariance, list-inductive 2nd-order unitary transport expansion, and exact `O(a)`
   cancellation of intra-bundle variance in `stapledLinkKer(rightExpPerturb F U_bg X, ℓ, V ℓ)`.
4. **`CSGK4` (`covSmoothQuarter_normalized_stapledSaddle_pullback`,
   `posDef_logDet_concave_and_quadratic_sandwich`):**
   Complete zero-`A_bg` shifted-ball pullback of the full normalized blocking integral
   `∫ W in S_cov, stapledBlockKer * exp(-β S_W)` (zero `+(a / 8) * S_W(V)` shift) and exact
   `PosDef` matrix `log det` global concavity + 2nd-order 1-loop spectral sandwich.

## From which hypotheses

Each statement takes the hypotheses it names.  `CSGK1a` to `CSGK1d`, `CSGK2a` and `CSGK2b` take
no size condition on the fields.  `CSGK2c` gives one constant `C_free` with
`freeLinkPartition G F (a / 2) / freeLinkPartition G F a ≤ C_free` for every `0 ≤ a`.  `CSGK2d`
and `CSGK4a` take `covCurvGrad F V z α p q = 0` at every site, the bound `δ_V` of the plaquette
deficits of the coarse field and their size conditions as hypotheses.  `CSGK3d` takes the bound
`M₀` of the perturbation with `20 * M₀ ≤ 1`.  `CSGK3e` takes the split
`1 - stapledRelMeanMat F U_bg V ℓ = H_bg - K_bg - R_bg` of the background with its three bounds,
the bound `h₀` of the background paths and the size condition `hsmall` as hypotheses.  `CSGK4a`
takes the bound `hlog_J` of the logarithm of the Jacobian of the exponential chart as a
hypothesis; its conclusion bounds the integral over the set `S_cov` on both sides by the
Gaussian integral `I_gauss` over the ball `B_fluct`, which this file does not evaluate.
`CSGK4b` is a statement on two real symmetric matrices with coercivity constants `c₀`, `c₁` and
the hypothesis `(1 / 2) xᵀ H₀ x ≤ xᵀ H x`.  The determinant ratio of the one-loop step and a
bound of the integral over the complement of `S_cov` are not among the statements of this file.

## Origin

A text of the working directory of 2026-11-26, the sixteenth of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`CurvedStapledKernelNormalizationAndGaussianSaddle4D.lean`.  As found it did not compile (more
than 100 errors on the repaired texts below it; two tactic blocks were broken after a
semicolon).  The repairs of 2026-12-14 (the scripts `chain_generic.cjs` to
`chain_generic10.cjs`, `chain_frob.cjs`, `chain_warnfix.cjs`, `chain16_fix1.cjs` to
`chain16_fix20.cjs`, folder `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): five
namespaces of the library opened and the type of the planes written out; in proof bodies: the
conjugation of a matrix exponential through `Matrix.exp_units_conj`, the adjoint of the
exponential of a skew matrix through `Matrix.exp_conjTranspose`, statements on every list in
the place of inductions on a list that other hypotheses depend on, products of Taylor
polynomials by `module`, the rewrite of a matrix inside a term that depends on a proof about
it by `congrArg`, the reindexing of a sum by the flip of one parity through
`Finset.sum_equiv`, the average of the unit matrix over the 192 paths, the double shift of a
doubled site for a variable axis, nonlinear steps by their stated products, and the repairs
that recur.  Two intermediate bounds are proved by another route: the distance of the path
product from the identity is carried as `18 * M₀` (as found `15 * M₀`, which its three terms do
not give), and the equality of the Wilson function at `H * V⁻¹` and at `H⁻¹ * V` goes through
the trace of a product (as found through an equality of group elements that does not hold).
Statements: `stapledPathSteps` is marked `noncomputable`; every other statement is as found.
`CSGK2c` is compiled with a budget of 1600000 heartbeats, `CSGK2d`, `CSGK3e` and `CSGK4a` with
3200000.
-/

set_option autoImplicit false

namespace Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D

/-! ## Section 1 (`CSGK1`): Exact Shifted `stapledLinkKer` Factorization & Tilt Identities -/

section CSGK1

/-- Exact `192`-path average matrix of the fine stapled holonomies on coarse link `ℓ`. -/
noncomputable def stapledMeanMat {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 192 : ℝ) : ℂ) •
    ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      F.rep.ρ (stapledPathHolonomy U ℓ η σ)

/-- Relative `192`-path mean matrix `stapledMeanMat F U ℓ * (F.rep.ρ (V ℓ))ᴴ` (equal to the
    average of `ρ(stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹)`). -/
noncomputable def stapledRelMeanMat {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (V : Link4D Nc → G) (ℓ : Link4D Nc) : Matrix (Fin d) (Fin d) ℂ :=
  stapledMeanMat F U ℓ * (F.rep.ρ (V ℓ))ᴴ

/-- Free single-link Wilson Haar partition function
    `Z_free(a) = ∫ u : G, exp(-a * (d - F.wilsonPlaq u)) ∂(probHaar G)`,
    strictly positive and completely independent of fine/coarse link fields `U, V`. -/
noncomputable def freeLinkPartition
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (a : ℝ) : ℝ :=
  ∫ u : G, Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u)) ∂(probHaar G)

private lemma wilsonPlaq_inv_eq_csgk {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (u : G) :
    F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := by
  change (F.rep.ρ u⁻¹).trace.re = (F.rep.ρ u).trace.re
  rw [F.rep.ρ_inv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private lemma wilsonDefect_nonneg_csgk {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (u : G) :
    0 ≤ (d : ℝ) - F.wilsonPlaq u := by
  have hid : (d : ℝ) - F.wilsonPlaq u = (1 / 2 : ℝ) * frobNorm (F.rep.ρ u - 1) ^ 2 := by
    rw [frobNorm_sub_rev]
    exact unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom F.rep u)
  rw [hid]; positivity

private lemma wilsonDefect_eq_half_frobNorm_sq_csgk
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (u : G) :
    (d : ℝ) - F.wilsonPlaq u = (1 / 2 : ℝ) * frobNorm (F.rep.ρ u - 1) ^ 2 := by
  rw [frobNorm_sub_rev]
  exact unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom F.rep u)

private lemma frobNorm_rep_mul_right_csgk {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repToUnitaryHom F.rep g)

private lemma frobNorm_rep_mul_left_csgk {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repToUnitaryHom F.rep g) A

private lemma re_trace_conjTranspose_eq_csgk {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Mᴴ.trace.re = M.trace.re := by
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private lemma abs_frobInner_le_mul_csgk {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : A = 0
  · subst hA0; simp [frobInner_zero_left, frobNorm_zero]
  · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner A B / frobNorm A ^ 2
    have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B A, frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner A B - (t * frobInner A B -
      t * (t * frobNorm A ^ 2)) =
        frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
      dsimp only [t]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
    have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [sq_abs]
      have hrew : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) * frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _),
      Real.sqrt_sq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))] at hrt

private lemma re_trace_le_frobNorm_mul_csgk {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(Aᴴ * B).trace.re| ≤ frobNorm A * frobNorm B :=
  abs_frobInner_le_mul_csgk A B

/-- **`CSGK1a` (`stapledLinkAct_eq_re_trace_meanMat`):**
    Exact linear-in-`stapledMeanMat` representation of `stapledLinkAct` at any shifted argument
    `g * u * V ℓ` (zero approximation, all `G`, `F`, `a`, `U`, `V`, `g`, `u`). -/
theorem stapledLinkAct_eq_re_trace_meanMat
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g u : G) :
    stapledLinkAct F.wilsonPlaq a U ℓ (g * u * V ℓ) =
      a * ((stapledRelMeanMat F U V ℓ)ᴴ * F.rep.ρ g * F.rep.ρ u).trace.re := by
  rw [stapledLinkAct_def]
  unfold stapledRelMeanMat stapledMeanMat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  simp only [Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc]
  rw [show a * (1 / 192 : ℝ) = a / 192 by ring]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change (F.rep.ρ ((stapledPathHolonomy U ℓ η σ)⁻¹ * (g * u * V ℓ))).trace.re = _
  rw [F.rep.ρ_mul, F.rep.ρ_inv, F.rep.ρ_mul, F.rep.ρ_mul]
  have hcyc : ((F.rep.ρ (stapledPathHolonomy U ℓ η σ))ᴴ *
        (F.rep.ρ g * F.rep.ρ u * F.rep.ρ (V ℓ))).trace =
      (F.rep.ρ (V ℓ) * (F.rep.ρ (stapledPathHolonomy U ℓ η σ))ᴴ *
        F.rep.ρ g * F.rep.ρ u).trace := by
    calc ((F.rep.ρ (stapledPathHolonomy U ℓ η σ))ᴴ *
            (F.rep.ρ g * F.rep.ρ u * F.rep.ρ (V ℓ))).trace
        = (((F.rep.ρ (stapledPathHolonomy U ℓ η σ))ᴴ * F.rep.ρ g * F.rep.ρ u) *
            F.rep.ρ (V ℓ)).trace := by simp only [Matrix.mul_assoc]
      _ = (F.rep.ρ (V ℓ) *
            ((F.rep.ρ (stapledPathHolonomy U ℓ η σ))ᴴ * F.rep.ρ g * F.rep.ρ u)).trace :=
          Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hcyc]

/-- **`CSGK1b` (`stapledLinkKer_shifted_exact_factorization`):**
    Zero-approximation left+right Haar shifted factorization of `stapledLinkKer` at any chosen
    shift `g : G`: letting `E_g := 1 - (F.rep.ρ g)ᴴ * stapledRelMeanMat F U V ℓ`,
    `stapledLinkKer G F.wilsonPlaq a U ℓ (V ℓ) = exp(-a * (d - F.wilsonPlaq g) + a * Re Tr(E_gᴴ *
      (1 - (F.rep.ρ g)ᴴ))) / ∫ u, exp(-a * (d - F.wilsonPlaq u) + a * Re Tr(E_gᴴ * (1 - ρ u)))`. -/
theorem stapledLinkKer_shifted_exact_factorization
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    let E_g : Matrix (Fin d) (Fin d) ℂ :=
      1 - (F.rep.ρ g)ᴴ * stapledRelMeanMat F U V ℓ
    stapledLinkKer G F.wilsonPlaq a U ℓ (V ℓ) =
      Real.exp (-a * ((d : ℝ) - F.wilsonPlaq g) +
          a * (E_gᴴ * (1 - (F.rep.ρ g)ᴴ)).trace.re) /
        ∫ u : G,
          Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u) +
            a * (E_gᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G) := by
  intro E_g
  have hEg_conj : E_gᴴ = 1 - (stapledRelMeanMat F U V ℓ)ᴴ * F.rep.ρ g := by
    dsimp only [E_g]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hM_eq : (stapledRelMeanMat F U V ℓ)ᴴ * F.rep.ρ g = 1 - E_gᴴ := by
    rw [hEg_conj]; abel
  have hact_diff : ∀ u : G,
      stapledLinkAct F.wilsonPlaq a U ℓ (g * u * V ℓ) -
        stapledLinkAct F.wilsonPlaq a U ℓ (g * 1 * V ℓ) =
      -a * ((d : ℝ) - F.wilsonPlaq u) + a * (E_gᴴ * (1 - F.rep.ρ u)).trace.re := fun u ↦ by
    rw [stapledLinkAct_eq_re_trace_meanMat F a U V ℓ g u,
      stapledLinkAct_eq_re_trace_meanMat F a U V ℓ g 1, hM_eq, F.rep.ρ_one, Matrix.mul_one]
    have hsub : ((1 - E_gᴴ) * F.rep.ρ u).trace - (1 - E_gᴴ).trace =
        ((F.rep.ρ u).trace - (1 : Matrix (Fin d) (Fin d) ℂ).trace) +
          (E_gᴴ * (1 - F.rep.ρ u)).trace := by
      have hmat : (1 - E_gᴴ) * F.rep.ρ u - (1 - E_gᴴ) =
          (F.rep.ρ u - 1) + E_gᴴ * (1 - F.rep.ρ u) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      rw [← Matrix.trace_sub, hmat, Matrix.trace_add, Matrix.trace_sub]
    have hre := congrArg Complex.re hsub
    simp only [Complex.sub_re, Complex.add_re, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re] at hre
    have hwp : (F.rep.ρ u).trace.re = F.wilsonPlaq u := rfl
    rw [hwp] at hre
    linear_combination a * hre
  have hnum_diff :
      stapledLinkAct F.wilsonPlaq a U ℓ (V ℓ) -
        stapledLinkAct F.wilsonPlaq a U ℓ (g * 1 * V ℓ) =
      -a * ((d : ℝ) - F.wilsonPlaq g) + a * (E_gᴴ * (1 - (F.rep.ρ g)ᴴ)).trace.re := by
    have hV : V ℓ = g * g⁻¹ * V ℓ := by simp
    conv_lhs => arg 1; rw [hV]
    rw [hact_diff g⁻¹, wilsonPlaq_inv_eq_csgk F g, F.rep.ρ_inv]
  -- Shift `stapledLinkNorm` by `v ↦ g * u * V ℓ` using left+right Haar invariance.
  have hnorm_shift : stapledLinkNorm G F.wilsonPlaq a U ℓ =
      ∫ u : G, Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ (g * u * V ℓ)) ∂(probHaar G) := by
    unfold stapledLinkNorm
    have hr := MeasureTheory.integral_mul_right_eq_self (μ := probHaar G)
      (fun v : G ↦ Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v)) (V ℓ)
    have hl := MeasureTheory.integral_mul_left_eq_self (μ := probHaar G)
      (fun w : G ↦ Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ (w * V ℓ))) g
    exact hr.symm.trans hl.symm
  let c₀ : ℝ := Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ (g * 1 * V ℓ))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hnum_eq : Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ (V ℓ)) =
      c₀ * Real.exp (-a * ((d : ℝ) - F.wilsonPlaq g) +
        a * (E_gᴴ * (1 - (F.rep.ρ g)ᴴ)).trace.re) := by
    dsimp only [c₀]
    rw [← Real.exp_add, ← hnum_diff]
    congr 1; ring
  have hden_eq : stapledLinkNorm G F.wilsonPlaq a U ℓ =
      c₀ * ∫ u : G, Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u) +
        a * (E_gᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G) := by
    rw [hnorm_shift, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [c₀]
    rw [← Real.exp_add, ← hact_diff u]
    congr 1; ring
  unfold stapledLinkKer
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hc₀_pos.ne']

/-- **`CSGK1c` (`hermitian_psd_re_trace_one_sub_unitary_bounds`):**
    Exact two-sided Hermitian PSD unitary-defect bound for every matrix `A : Matrix (Fin d) (Fin
      d) ℂ`
    and every `u : G`:
    `0 ≤ ((Aᴴ * A) * (1 - F.rep.ρ u)).trace.re ∧
     ((Aᴴ * A) * (1 - F.rep.ρ u)).trace.re ≤ frobNorm A ^ 2 * ((d : ℝ) - F.wilsonPlaq u)`. -/
theorem hermitian_psd_re_trace_one_sub_unitary_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (A : Matrix (Fin d) (Fin d) ℂ) (u : G) :
    0 ≤ ((Aᴴ * A) * (1 - F.rep.ρ u)).trace.re ∧
    ((Aᴴ * A) * (1 - F.rep.ρ u)).trace.re ≤ frobNorm A ^ 2 * ((d : ℝ) - F.wilsonPlaq u) := by
  have hid : ((Aᴴ * A) * (1 - F.rep.ρ u)).trace.re =
      (1 / 2 : ℝ) * frobNorm (A * (1 - F.rep.ρ u)) ^ 2 := by
    have hfn : frobNorm (A * (1 - F.rep.ρ u)) ^ 2 =
        ((A * (1 - F.rep.ρ u))ᴴ * (A * (1 - F.rep.ρ u))).trace.re := by
      have h := frobInner_self_eq_frobNorm_sq (A * (1 - F.rep.ρ u))
      unfold frobInner at h
      exact h.symm
    rw [hfn]
    have hprod : (A * (1 - F.rep.ρ u))ᴴ * (A * (1 - F.rep.ρ u)) =
        (1 - (F.rep.ρ u)ᴴ) * (Aᴴ * A) * (1 - F.rep.ρ u) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
      simp only [Matrix.mul_assoc]
    have htr : ((A * (1 - F.rep.ρ u))ᴴ * (A * (1 - F.rep.ρ u))).trace =
        ((Aᴴ * A) * ((1 - F.rep.ρ u) * (1 - (F.rep.ρ u)ᴴ))).trace := by
      rw [hprod]
      calc ((1 - (F.rep.ρ u)ᴴ) * (Aᴴ * A) * (1 - F.rep.ρ u)).trace
          = ((1 - (F.rep.ρ u)ᴴ) * ((Aᴴ * A) * (1 - F.rep.ρ u))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((Aᴴ * A) * (1 - F.rep.ρ u)) * (1 - (F.rep.ρ u)ᴴ)).trace :=
              Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have hunitR : F.rep.ρ u * (F.rep.ρ u)ᴴ = 1 := by
      rw [← F.rep.ρ_inv, ← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one]
    have hmid : (1 - F.rep.ρ u) * (1 - (F.rep.ρ u)ᴴ) =
        (1 - F.rep.ρ u) + (1 - (F.rep.ρ u)ᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hunitR]
      abel
    rw [htr, hmid, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have hconj : ((Aᴴ * A) * (1 - (F.rep.ρ u)ᴴ)).trace.re =
        ((Aᴴ * A) * (1 - F.rep.ρ u)).trace.re := by
      have h1 : (((Aᴴ * A) * (1 - F.rep.ρ u))ᴴ).trace.re =
          ((Aᴴ * A) * (1 - F.rep.ρ u)).trace.re := re_trace_conjTranspose_eq_csgk _
      rw [← h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      exact congrArg Complex.re (Matrix.trace_mul_comm _ _)
    rw [hconj]; ring
  rw [hid]
  refine ⟨by positivity, ?_⟩
  have hsub : frobNorm (A * (1 - F.rep.ρ u)) ≤ frobNorm A * frobNorm (1 - F.rep.ρ u) :=
    frobNorm_mul_le A (1 - F.rep.ρ u)
  have hsq : frobNorm (A * (1 - F.rep.ρ u)) ^ 2 ≤
      frobNorm A ^ 2 * frobNorm (1 - F.rep.ρ u) ^ 2 := by
    calc frobNorm (A * (1 - F.rep.ρ u)) ^ 2
        ≤ (frobNorm A * frobNorm (1 - F.rep.ρ u)) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hsub 2
      _ = frobNorm A ^ 2 * frobNorm (1 - F.rep.ρ u) ^ 2 := by ring
  have hdef : (1 / 2 : ℝ) * frobNorm (1 - F.rep.ρ u) ^ 2 = (d : ℝ) - F.wilsonPlaq u := by
    rw [frobNorm_sub_rev, wilsonDefect_eq_half_frobNorm_sq_csgk]
  nlinarith

private lemma cosh_le_exp_half_sq_csgk (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have h_pos : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) := fun t ht ↦ by
    have hexp_le : ∀ y : ℝ, Real.cosh y = (Real.exp y + Real.exp (-y)) / 2 := Real.cosh_eq
    have hdiff : ∀ s : ℝ, 0 ≤ s →
        Real.exp (s ^ 2 / 2) - Real.cosh s ≥ 0 := fun s hs ↦ by
      -- Prove via FTC: `d/ds [exp(-s^2 / 2) * cosh s] = exp(-s^2 / 2) * (sinh s - s * cosh s) ≤ 0`.
      let φ : ℝ → ℝ := fun r ↦ Real.exp (-(r ^ 2 / 2)) * Real.cosh r
      have hφ_deriv : ∀ r : ℝ,
          HasDerivAt φ (Real.exp (-(r ^ 2 / 2)) * (Real.sinh r - r * Real.cosh r)) r := fun r ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-r) r := by
          have := ((hasDerivAt_pow 2 r).div_const (2 : ℝ)).neg
          convert this using 1; ring
        have h2 := (h1.exp).mul (Real.hasDerivAt_cosh r)
        convert h2 using 1; ring
      have hsinh_le : ∀ r : ℝ, 0 ≤ r → Real.sinh r ≤ r * Real.cosh r := fun r hr ↦ by
        let ψ : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
        have hψ_d : ∀ x : ℝ, HasDerivAt ψ (x * Real.sinh x) x := fun x ↦ by
          have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
          convert h using 1; ring
        have hmono : MonotoneOn ψ (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
            (fun x _ ↦ (hψ_d x).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              rw [(hψ_d x).deriv]
              have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
              exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0))
        have h0 : ψ 0 ≤ ψ r := hmono (Set.self_mem_Ici) hr hr
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        dsimp only [ψ] at h0; linarith
      have hanti : AntitoneOn φ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul
            Real.continuous_cosh).continuousOn
          (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hφ_deriv x).deriv]
            have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hsinh_le x hx0]))
      have hle1 : φ s ≤ φ 0 := hanti (Set.self_mem_Ici) hs hs
      have hφ0 : φ 0 = 1 := by simp [φ]
      rw [hφ0] at hle1
      have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (s ^ 2 / 2)).le
      have hcancel : Real.exp (s ^ 2 / 2) * φ s = Real.cosh s := by
        dsimp only [φ]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hcancel, mul_one] at hmul
      linarith
    linarith [hdiff t ht]
  rcases le_total 0 x with hx | hx
  · exact h_pos x hx
  · have h := h_pos (-x) (by linarith)
    rwa [Real.cosh_neg, neg_sq] at h

/-- **`CSGK1d` (`freeHaar_skew_tilt_odd_parity_bounds`):**
    Exact `u ↦ u⁻¹` odd-parity `cosh` cancellation on any skew-Hermitian residual `K` (`Kᴴ = -K`)
    at coupling `b : ℝ` with even exponent `-b * (d - F.wilsonPlaq u)` and skew tilt
    `a * Re Tr(Kᴴ * (1 - F.rep.ρ u))`:
    `freeLinkPartition G F b ≤ ∫ u, exp(-b * D u + a * Re Tr(Kᴴ * (1 - ρ u))) ≤
      freeLinkPartition G F (b - a ^ 2 * frobNorm K ^ 2)`. -/
theorem freeHaar_skew_tilt_odd_parity_bounds
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (b a : ℝ)
    {K : Matrix (Fin d) (Fin d) ℂ} (hK_skew : Kᴴ = -K) :
    freeLinkPartition G F b ≤
      (∫ u : G, Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u) +
        a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)) ∧
    (∫ u : G, Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u) +
        a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)) ≤
      freeLinkPartition G F (b - a ^ 2 * frobNorm K ^ 2) := by
  let f : G → ℝ := fun u ↦
    Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u) + a * (Kᴴ * (1 - F.rep.ρ u)).trace.re)
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.sub F.continuous_wilsonPlaq)).add
        (continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_trace
          (continuous_const.matrix_mul (continuous_const.sub
            (continuous_matrix fun i j ↦ F.rep.ρ_cont i j)))))))
  have hf_int : Integrable f (probHaar G) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_inv_cont : Continuous (fun u ↦ f u⁻¹) := hf_cont.comp continuous_inv
  have hf_inv_int : Integrable (fun u ↦ f u⁻¹) (probHaar G) :=
    hf_inv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hodd : ∀ u : G,
      (Kᴴ * (1 - F.rep.ρ u⁻¹)).trace.re = -((Kᴴ * (1 - F.rep.ρ u)).trace.re) := fun u ↦ by
    rw [F.rep.ρ_inv]
    have hconj : ((Kᴴ * (1 - (F.rep.ρ u)ᴴ))ᴴ).trace.re =
        (Kᴴ * (1 - (F.rep.ρ u)ᴴ)).trace.re := re_trace_conjTranspose_eq_csgk _
    rw [← hconj, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hcyc : ((1 - F.rep.ρ u) * K).trace = (K * (1 - F.rep.ρ u)).trace :=
      Matrix.trace_mul_comm _ _
    rw [hcyc]
    have hK_eq : K = -Kᴴ := by rw [hK_skew, neg_neg]
    conv_lhs => rw [hK_eq]
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have havg_eq : (∫ u : G, f u ∂(probHaar G)) =
      ∫ u : G, Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u)) *
        Real.cosh (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G) := by
    have hinv_eq : (∫ u : G, f u⁻¹ ∂(probHaar G)) = ∫ u : G, f u ∂(probHaar G) :=
      MeasureTheory.integral_inv_eq_self f (probHaar G)
    have hadd : (∫ u : G, (f u + f u⁻¹) / 2 ∂(probHaar G)) = ∫ u : G, f u ∂(probHaar G) := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_add hf_int hf_inv_int, hinv_eq]
      ring
    rw [← hadd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [f]
    rw [wilsonPlaq_inv_eq_csgk F u, hodd u, mul_neg, Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  have hcosh_cont : Continuous (fun u : G ↦
      Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u)) *
        Real.cosh (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      F.continuous_wilsonPlaq))).mul
      (Real.continuous_cosh.comp (continuous_const.mul (Complex.continuous_re.comp
        (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_const.sub
          (continuous_matrix fun i j ↦ F.rep.ρ_cont i j)))))))
  have hfree_int : ∀ c : ℝ, Integrable
      (fun u : G ↦ Real.exp (-c * ((d : ℝ) - F.wilsonPlaq u))) (probHaar G) := fun c ↦
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub F.continuous_wilsonPlaq))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcosh_int : Integrable (fun u : G ↦
      Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u)) *
        Real.cosh (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re)) (probHaar G) :=
    hcosh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [havg_eq]
  refine ⟨?_, ?_⟩
  · unfold freeLinkPartition
    refine MeasureTheory.integral_mono (hfree_int b) hcosh_int fun u ↦ ?_
    have h1 : 1 ≤ Real.cosh (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) :=
      Real.one_le_cosh _
    nlinarith [Real.exp_pos (-b * ((d : ℝ) - F.wilsonPlaq u))]
  · unfold freeLinkPartition
    refine MeasureTheory.integral_mono hcosh_int (hfree_int (b - a ^ 2 * frobNorm K ^ 2)) fun u ↦ ?_
    have hc : Real.cosh (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ≤
        Real.exp ((a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ^ 2 / 2) :=
      cosh_le_exp_half_sq_csgk _
    have htr : |(Kᴴ * (1 - F.rep.ρ u)).trace.re| ≤ frobNorm K * frobNorm (1 - F.rep.ρ u) :=
      re_trace_le_frobNorm_mul_csgk K (1 - F.rep.ρ u)
    have hsq : (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ^ 2 / 2 ≤
        a ^ 2 * frobNorm K ^ 2 * ((d : ℝ) - F.wilsonPlaq u) := by
      have h1 : ((Kᴴ * (1 - F.rep.ρ u)).trace.re) ^ 2 ≤
          frobNorm K ^ 2 * frobNorm (1 - F.rep.ρ u) ^ 2 := by
        calc ((Kᴴ * (1 - F.rep.ρ u)).trace.re) ^ 2
            = |(Kᴴ * (1 - F.rep.ρ u)).trace.re| ^ 2 := (sq_abs _).symm
          _ ≤ (frobNorm K * frobNorm (1 - F.rep.ρ u)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) htr 2
          _ = frobNorm K ^ 2 * frobNorm (1 - F.rep.ρ u) ^ 2 := by ring
      have hdef : (1 / 2 : ℝ) * frobNorm (1 - F.rep.ρ u) ^ 2 = (d : ℝ) - F.wilsonPlaq u := by
        rw [frobNorm_sub_rev, wilsonDefect_eq_half_frobNorm_sq_csgk]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
      have h3 : a ^ 2 * frobNorm K ^ 2 * ((d : ℝ) - F.wilsonPlaq u) =
          a ^ 2 * (frobNorm K ^ 2 * frobNorm (1 - F.rep.ρ u) ^ 2) / 2 := by
        rw [← hdef]; ring
      have h4 : (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ^ 2 / 2 =
          a ^ 2 * (Kᴴ * (1 - F.rep.ρ u)).trace.re ^ 2 / 2 := by ring
      rw [h3, h4]; linarith
    calc Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u)) *
          Real.cosh (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re)
        ≤ Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u)) *
          Real.exp ((a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = Real.exp (-b * ((d : ℝ) - F.wilsonPlaq u) +
            (a * (Kᴴ * (1 - F.rep.ρ u)).trace.re) ^ 2 / 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(b - a ^ 2 * frobNorm K ^ 2) * ((d : ℝ) - F.wilsonPlaq u)) :=
          Real.exp_le_exp.mpr (by linarith)

end CSGK1

/-! ## Section 2 (`CSGK2`): `freeLinkPartition` Hölder Interpolation & Exact `+(a/8)` Cancellation
  -/

section CSGK2

/-- **`CSGK2a` (`freeLinkPartition_pos`):**
    Strict positivity (and `≤ 1` for `0 ≤ a`) of `freeLinkPartition G F a`. -/
theorem freeLinkPartition_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (a : ℝ) :
    0 < freeLinkPartition G F a ∧
    (0 ≤ a → freeLinkPartition G F a ≤ 1) := by
  have hc : Continuous (fun u : G ↦ -a * ((d : ℝ) - F.wilsonPlaq u)) :=
    continuous_const.mul (continuous_const.sub F.continuous_wilsonPlaq)
  have hint : Integrable (fun u : G ↦ Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u))) (probHaar G) :=
    (Real.continuous_exp.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨integral_exp_pos hint, fun ha ↦ ?_⟩
  unfold freeLinkPartition
  have h1 : (∫ _u : G, (1 : ℝ) ∂(probHaar G)) = 1 := by simp
  rw [← h1]
  refine MeasureTheory.integral_mono
    ((Real.continuous_exp.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const (1 : ℝ)) fun u ↦ ?_
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (wilsonDefect_nonneg_csgk F u))

private lemma freeLinkPartition_anti_csgk
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) :
    freeLinkPartition G F a₂ ≤ freeLinkPartition G F a₁ := by
  unfold freeLinkPartition
  have hint : ∀ c : ℝ, Integrable
      (fun u : G ↦ Real.exp (-c * ((d : ℝ) - F.wilsonPlaq u))) (probHaar G) := fun c ↦
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub F.continuous_wilsonPlaq))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine MeasureTheory.integral_mono (hint a₂) (hint a₁) fun u ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (wilsonDefect_nonneg_csgk F u))

private lemma freeLinkPartition_interp_convex_csgk
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {a₁ a₂ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    freeLinkPartition G F ((1 - θ) * a₁ + θ * a₂) ≤
      freeLinkPartition G F a₁ ^ (1 - θ) * freeLinkPartition G F a₂ ^ θ := by
  set A := freeLinkPartition G F a₁
  set B := freeLinkPartition G F a₂
  have hA : 0 < A := (freeLinkPartition_pos G F a₁).1
  have hB : 0 < B := (freeLinkPartition_pos G F a₂).1
  have hAB : 0 < A ^ (1 - θ) * B ^ θ :=
    mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hint : ∀ c : ℝ, Integrable
      (fun u : G ↦ Real.exp (-c * ((d : ℝ) - F.wilsonPlaq u))) (probHaar G) := fun c ↦
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub F.continuous_wilsonPlaq))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiv : freeLinkPartition G F ((1 - θ) * a₁ + θ * a₂) / (A ^ (1 - θ) * B ^ θ) ≤ 1 := by
    have hpt : ∀ u : G,
        Real.exp (-((1 - θ) * a₁ + θ * a₂) * ((d : ℝ) - F.wilsonPlaq u)) /
            (A ^ (1 - θ) * B ^ θ) ≤
          (1 - θ) * (Real.exp (-a₁ * ((d : ℝ) - F.wilsonPlaq u)) / A) +
            θ * (Real.exp (-a₂ * ((d : ℝ) - F.wilsonPlaq u)) / B) := fun u ↦ by
      set D : ℝ := (d : ℝ) - F.wilsonPlaq u
      have hsplit : Real.exp (-((1 - θ) * a₁ + θ * a₂) * D) / (A ^ (1 - θ) * B ^ θ) =
          (Real.exp (-a₁ * D) / A) ^ (1 - θ) * (Real.exp (-a₂ * D) / B) ^ θ := by
        rw [Real.div_rpow (Real.exp_pos _).le hA.le, Real.div_rpow (Real.exp_pos _).le hB.le,
          ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
        congr 1; congr 1; ring
      rw [hsplit]
      exact Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ0
        (div_nonneg (Real.exp_pos _).le hA.le) (div_nonneg (Real.exp_pos _).le hB.le) (by ring)
    have hI1 : Integrable (fun u : G ↦
        Real.exp (-((1 - θ) * a₁ + θ * a₂) * ((d : ℝ) - F.wilsonPlaq u)) /
          (A ^ (1 - θ) * B ^ θ)) (probHaar G) := (hint ((1 - θ) * a₁ + θ * a₂)).div_const _
    have hI2 : Integrable (fun u : G ↦
        (1 - θ) * (Real.exp (-a₁ * ((d : ℝ) - F.wilsonPlaq u)) / A) +
          θ * (Real.exp (-a₂ * ((d : ℝ) - F.wilsonPlaq u)) / B)) (probHaar G) :=
      (((hint a₁).div_const A).const_mul (1 - θ)).add (((hint a₂).div_const B).const_mul θ)
    have hmono := MeasureTheory.integral_mono hI1 hI2 hpt
    have hlhs : (∫ u : G, Real.exp (-((1 - θ) * a₁ + θ * a₂) * ((d : ℝ) - F.wilsonPlaq u)) /
        (A ^ (1 - θ) * B ^ θ) ∂(probHaar G)) =
        freeLinkPartition G F ((1 - θ) * a₁ + θ * a₂) / (A ^ (1 - θ) * B ^ θ) :=
      MeasureTheory.integral_div _ _
    have hrhs : (∫ u : G, ((1 - θ) * (Real.exp (-a₁ * ((d : ℝ) - F.wilsonPlaq u)) / A) +
          θ * (Real.exp (-a₂ * ((d : ℝ) - F.wilsonPlaq u)) / B)) ∂(probHaar G)) = 1 := by
      rw [MeasureTheory.integral_add (((hint a₁).div_const A).const_mul (1 - θ))
          (((hint a₂).div_const B).const_mul θ),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_div, MeasureTheory.integral_div]
      have hA' : (∫ u : G, Real.exp (-a₁ * ((d : ℝ) - F.wilsonPlaq u)) ∂(probHaar G)) = A := rfl
      have hB' : (∫ u : G, Real.exp (-a₂ * ((d : ℝ) - F.wilsonPlaq u)) ∂(probHaar G)) = B := rfl
      rw [hA', hB', div_self hA.ne', div_self hB.ne']; ring
    rw [hlhs, hrhs] at hmono
    exact hmono
  exact (div_le_one hAB).mp hdiv

/-- **`CSGK2b` (`freeLinkPartition_sub_le_rpow`):**
    Exact scalar Young-inequality Hölder interpolation of `freeLinkPartition G F`:
    1. For every `a > 0` and `ε ∈ [0, 1 / 2]`:
       `freeLinkPartition G F a ≤ freeLinkPartition G F (a * (1 - ε))` and
       `freeLinkPartition G F (a * (1 - ε)) ≤
         freeLinkPartition G F a *
           (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * ε)`;
    2. For every `a > 0` and `η ≥ 0`:
       `freeLinkPartition G F a / freeLinkPartition G F (a * (1 + η)) ≤
         (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * η)`. -/
theorem freeLinkPartition_sub_le_rpow
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {a : ℝ} (ha : 0 < a) :
    (∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 2 →
      freeLinkPartition G F a ≤ freeLinkPartition G F (a * (1 - ε)) ∧
      freeLinkPartition G F (a * (1 - ε)) ≤
        freeLinkPartition G F a *
          (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * ε)) ∧
    (∀ {η : ℝ}, 0 ≤ η →
      freeLinkPartition G F a / freeLinkPartition G F (a * (1 + η)) ≤
        (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * η)) := by
  have hZa : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZh : 0 < freeLinkPartition G F (a / 2) := (freeLinkPartition_pos G F (a / 2)).1
  refine ⟨fun {ε} hε0 hε_hi ↦ ?_, fun {η} hη0 ↦ ?_⟩
  · refine ⟨freeLinkPartition_anti_csgk G F (by nlinarith), ?_⟩
    have hcomb : (1 - 2 * ε) * a + (2 * ε) * (a / 2) = a * (1 - ε) := by ring
    have hi := freeLinkPartition_interp_convex_csgk G F (a₁ := a) (a₂ := a / 2) (θ := 2 * ε)
      (by linarith) (by linarith)
    rw [hcomb] at hi
    refine hi.trans_eq ?_
    rw [Real.div_rpow hZh.le hZa.le, Real.rpow_sub hZa, Real.rpow_one]
    ring
  · set Zp := freeLinkPartition G F (a * (1 + η))
    have hZp : 0 < Zp := (freeLinkPartition_pos G F (a * (1 + η))).1
    set θ : ℝ := 1 / (1 + 2 * η)
    have hden_pos : 0 < 1 + 2 * η := by linarith
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by linarith) hden_pos.le
    have h1θ : 1 - θ = (2 * η) / (1 + 2 * η) := by
      dsimp only [θ]; field_simp [hden_pos.ne']; ring
    have hcomb : (1 - θ) * (a / 2) + θ * (a * (1 + η)) = a := by
      rw [h1θ]; dsimp only [θ]; field_simp [hden_pos.ne']; ring
    have hi := freeLinkPartition_interp_convex_csgk G F
      (a₁ := a / 2) (a₂ := a * (1 + η)) (θ := θ) hθ0 hθ1
    rw [hcomb] at hi
    have hpow := Real.rpow_le_rpow hZa.le hi hden_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hZh.le _) (Real.rpow_nonneg hZp.le _),
      ← Real.rpow_mul hZh.le, ← Real.rpow_mul hZp.le, h1θ,
      div_mul_cancel₀ _ hden_pos.ne',
      show θ * (1 + 2 * η) = 1 by dsimp only [θ]; field_simp [hden_pos.ne'],
      Real.rpow_one, Real.rpow_add hZa, Real.rpow_one] at hpow
    rw [Real.div_rpow hZh.le hZa.le, div_le_div_iff₀ hZp (Real.rpow_pos_of_pos hZa _)]
    linarith

private lemma logVec_spec_of_frobNorm_lt_half_csgk
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {g : G} (hfn : frobNorm (F.rep.ρ g - 1) < (1 / 2 : ℝ) * faithfulChartExtRadius F) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    ‖logVec H hCl (faithfulOnto F g)‖ ≤ 2 * frobNorm (F.rep.ρ g - 1) ∧
    ‖logVec H hCl (faithfulOnto F g)‖ ≤ 1 / 10 ∧
    expEucl H hCl (logVec H hCl (faithfulOnto F g)) = faithfulOnto F g := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hspec := faithfulChartExtRadius_spec F
  have hmem : faithfulOnto F g ∈ expBall H hCl (faithfulChartExtRadius F) := by
    by_contra hnot
    have hfl := hspec.2.2 hspec.1 le_rfl g hnot
    have hud := wilsonDefect_eq_half_frobNorm_sq_csgk F g
    have hnn := frobNorm_nonneg (F.rep.ρ g - 1)
    have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 < ((1 / 2 : ℝ) * faithfulChartExtRadius F) ^ 2 := by
      nlinarith
    linarith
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
  exact ⟨by linarith, hx_10, hexp_x⟩

private lemma extendTreeOne_coarseBlockBg_apply_csgk {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) (e : Link4D Nf) :
    extendTreeOne (coarseBlockBg hNf V) e =
      if ((blockSiteEquiv hNf).symm e.1).2 e.2 then V (((blockSiteEquiv hNf).symm e.1).1, e.2)
      else 1 := by
  have he_eq : e = (blockSite4D (Nf := Nf) ((blockSiteEquiv hNf).symm e.1).1
      ((blockSiteEquiv hNf).symm e.1).2, e.2) := by
    rcases e with ⟨y, μ⟩
    exact Prod.ext ((blockSiteEquiv hNf).right_inv y).symm rfl
  cases hη : ((blockSiteEquiv hNf).symm e.1).2 e.2
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; unfold coarseBlockBg; simp [hη]
    · simp only [he, ↓reduceDIte]
  · simp only [↓reduceIte]
    have hnot : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
      rw [he_eq]
      exact not_mem_treeLinkFinset_of_exit hNf _ hη
    unfold extendTreeOne; simp only [hnot]; unfold coarseBlockBg; simp [hη]

private lemma skew_exp_sub_one_frobNorm_le_csgk {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hskew : Xᴴ = -X) :
    frobNorm (NormedSpace.exp X - 1) ≤ frobNorm X := by
  have hskew_smul : ∀ s : ℝ, (s • X)ᴴ = -(s • X) := fun s ↦ by
    change ((s : ℂ) • X)ᴴ = -((s : ℂ) • X)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew, smul_neg]
  have hunit_mul : ∀ s : ℝ, frobNorm (X * NormedSpace.exp (s • X)) = frobNorm X := fun s ↦
    frobNorm_unitary_mul_right X (expUnitary (s • X) (hskew_smul s))
  let g₁ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ NormedSpace.exp (t • X) - 1
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (X * NormedSpace.exp (s • X)) s := fun s ↦ by
    exact (hasDerivAt_exp_smul_const' X s).sub_const (1 : Matrix (Fin d) (Fin d) ℂ)
  have hftc : ∫ s in (0 : ℝ)..1, X * NormedSpace.exp (s • X) = g₁ 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g₁) (f' := fun s ↦ X * NormedSpace.exp (s • X)) (a := 0) (b := 1)
      (fun s _ ↦ hg₁_deriv s)
      ((continuous_const.mul (continuous_exp_smul X)).intervalIntegrable 0 1)
    have hg0 : g₁ 0 = 0 := by simp [g₁, NormedSpace.exp_zero]
    rw [hg0, sub_zero] at h
    exact h
  have hg1 : g₁ 1 = NormedSpace.exp X - 1 := by simp [g₁]
  rw [← hg1, ← hftc, frobNorm_eq_frob]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := frobNorm X) fun s _ ↦ by
      rw [← frobNorm_eq_frob, hunit_mul s]
  simpa using hle

set_option maxHeartbeats 1600000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CSGK2c` (`freeLinkPartition_half_div_uniform_bound`):**
    Unconditional `a`-uniform upper bound on `freeLinkPartition G F (a / 2) / freeLinkPartition G
      F a`
    for every compact Lie group `G` and every faithful gauge carrier `F`:
    `∃ C_free : ℝ, 1 ≤ C_free ∧ ∀ a : ℝ, 0 ≤ a →
      freeLinkPartition G F (a / 2) / freeLinkPartition G F a ≤ C_free`.
    Proved via `haarChartConst`, Euclidean dilation `ξ ↦ 3 • ξ`, `inv_two_pow_le_haarExpJacobian`,
    `haarExpJacobian_sq_le_one`, and `faithful_exterior_expBall_quadratic_floor`. -/
theorem freeLinkPartition_half_div_uniform_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_free : ℝ, 1 ≤ C_free ∧
      ∀ a : ℝ, 0 ≤ a →
        freeLinkPartition G F (a / 2) / freeLinkPartition G F a ≤ C_free := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  let m : ℕ := lieDimSubgroup H hCl
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨r₀, hr₀_pos, hr₀_chart, hr₀_ext⟩ := faithful_exterior_expBall_quadratic_floor F
  have hr₀_10 : r₀ ≤ 1 / 10 := hr₀_chart.trans (haarChartRadius_le_tenth H hCl)
  have hvol_pos : 0 < (volume (Metric.ball (0 : E) (r₀ / 4))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) (by linarith)).ne'
      measure_ball_lt_top.ne
  have hcH_pos : 0 < haarChartConst H hCl := haarChartConst_pos H hCl
  let C_in : ℝ := (6 : ℝ) ^ m
  let C_out : ℝ := 1 / (haarChartConst H hCl * (1 / 2 : ℝ) ^ m *
    (volume (Metric.ball (0 : E) (r₀ / 4))).toReal)
  have hCin_ge1 : 1 ≤ C_in := by
    dsimp only [C_in]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6)
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_in + C_out, by linarith, fun a ha ↦ ?_⟩
  -- Pull `freeLinkPartition G F c` over to `probHaar H` and split on `expBall H hCl r₀`.
  have hmeas_ball : MeasurableSet (expBall H hCl r₀) := measurableSet_expBall H hCl hr₀_chart
  let defH : H → ℝ := fun u ↦ (d : ℝ) - F.wilsonPlaq ((faithfulHomeomorph F).symm u)
  have hdefH_cont : Continuous defH :=
    continuous_const.sub (F.continuous_wilsonPlaq.comp (faithfulHomeomorph F).symm.continuous)
  have hfree_H : ∀ c : ℝ, freeLinkPartition G F c =
      (haarChartConst H hCl * ∫ ξ in Metric.ball (0 : E) r₀,
        Real.exp (-c * defH (expEucl H hCl ξ)) * jacEucl H hCl ξ ∂volume) +
      (∫ u in (expBall H hCl r₀)ᶜ, Real.exp (-c * defH u) ∂(probHaar H)) := fun c ↦ by
    unfold freeLinkPartition
    have hcont_c : Continuous (fun u : H ↦ Real.exp (-c * defH u)) :=
      Real.continuous_exp.comp (continuous_const.mul hdefH_cont)
    have hint_c : Integrable (fun u : H ↦ Real.exp (-c * defH u)) (probHaar H) :=
      hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmap_eq : (∫ u : G, Real.exp (-c * ((d : ℝ) - F.wilsonPlaq u)) ∂(probHaar G)) =
        ∫ u : H, Real.exp (-c * defH u) ∂(probHaar H) := by
      rw [← (faithfulRange_haar_and_swapDefect_eq F).1]
      have hmap := MeasureTheory.integral_map (continuous_faithfulOnto F).measurable.aemeasurable
        (by rw [(faithfulRange_haar_and_swapDefect_eq F).1]; exact hcont_c.aestronglyMeasurable)
      rw [hmap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only [defH]
      have hsym : (faithfulHomeomorph F).symm (faithfulOnto F w) = w :=
        (MulEquiv.ofBijective (faithfulOnto F) (bijective_faithfulOnto F)).symm_apply_apply w
      rw [hsym]
    rw [hmap_eq, ← MeasureTheory.integral_add_compl hmeas_ball hint_c,
      probHaar_expBall_eq_integral_jacobian H hCl hcont_c hr₀_pos hr₀_chart,
      setIntegral_lieLebesgue_lieBall H hCl r₀]
    rfl
  -- Two-sided defect bounds on `Metric.ball (0 : E) r₀`.
  have hdef_ball : ∀ ξ ∈ Metric.ball (0 : E) r₀,
      (1 / 8 : ℝ) * ‖ξ‖ ^ 2 ≤ defH (expEucl H hCl ξ) ∧
      defH (expEucl H hCl ξ) ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := fun ξ hξ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hξ
    let w : G := (faithfulHomeomorph F).symm (expEucl H hCl ξ)
    let W : Matrix (Fin d) (Fin d) ℂ := (chartToLie H hCl ξ).1
    have hW_norm : frobNorm W = ‖ξ‖ := frobNorm_chartToLie H hCl ξ
    have hW_skew : Wᴴ = -W := lieTangent_skew (chartToLie H hCl ξ).2
    have hρw : F.rep.ρ w = NormedSpace.exp W := by
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl ξ)
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    have hdef_eq : defH (expEucl H hCl ξ) = (1 / 2 : ℝ) * frobNorm (NormedSpace.exp W - 1) ^ 2 := by
      dsimp only [defH]
      rw [wilsonDefect_eq_half_frobNorm_sq_csgk F w, hρw]
    rw [hdef_eq]
    have hξ_10 : ‖ξ‖ ≤ 1 / 10 := hξ.le.trans hr₀_10
    have h0_10 : ‖(0 : E)‖ ≤ 1 / 10 := by rw [norm_zero]; norm_num
    have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := ξ) (x₂ := 0) hξ_10 h0_10).1
    rw [sub_zero, expEucl_zero_mat H hCl] at hlip
    have hlo : (1 / 2 : ℝ) * ‖ξ‖ ≤ frobNorm (NormedSpace.exp W - 1) := by
      have hWe : NormedSpace.exp W = ((expEucl H hCl ξ).1 : Matrix (Fin d) (Fin d) ℂ) := rfl
      rw [hWe]; linarith
    have hhi : frobNorm (NormedSpace.exp W - 1) ≤ ‖ξ‖ := by
      rw [← hW_norm]; exact skew_exp_sub_one_frobNorm_le_csgk hW_skew
    have hsq_lo := pow_le_pow_left₀ (by positivity) hlo 2
    have hsq_hi := pow_le_pow_left₀ (frobNorm_nonneg _) hhi 2
    exact ⟨by nlinarith, by nlinarith⟩
  have hjac_bd : ∀ ξ ∈ Metric.ball (0 : E) r₀,
      (1 / 2 : ℝ) ^ m ≤ jacEucl H hCl ξ ∧ jacEucl H hCl ξ ≤ 1 := fun ξ hξ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hξ
    refine ⟨?_, ?_⟩
    · unfold jacEucl
      refine inv_two_pow_le_haarExpJacobian ?_
      rw [frobNorm_chartToLie]; linarith
    · have hsq := haarExpJacobian_sq_le_one (chartToLie H hCl ξ)
      by_contra hgt; push Not at hgt
      have hgt2 := pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
      change jacEucl H hCl ξ ^ 2 ≤ 1 at hsq
      linarith
  have : IsFiniteMeasure ((volume : Measure E).restrict (Metric.ball (0 : E) r₀)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hint_g : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun ξ : E ↦ Real.exp (-c * ‖ξ‖ ^ 2)) (Metric.ball (0 : E) r₀) volume :=
    fun c hc ↦ Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
  have hint_prod : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun ξ : E ↦ Real.exp (-c * defH (expEucl H hCl ξ)) * jacEucl H hCl ξ)
        (Metric.ball (0 : E) r₀) volume := fun c hc ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Real.continuous_exp.comp (continuous_const.mul
        (hdefH_cont.comp (continuous_expEucl H hCl)))).mul
        (continuous_jacEucl H hCl)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (-c * defH (expEucl H hCl ξ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (wilsonDefect_nonneg_csgk F _))
        have hj1 : |jacEucl H hCl ξ| ≤ 1 := by
          have hsq := haarExpJacobian_sq_le_one (chartToLie H hCl ξ)
          have habs : |jacEucl H hCl ξ| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
          by_contra hgt; push Not at hgt
          have hgt2 := pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
          linarith
        exact (mul_le_of_le_one_right (Real.exp_pos _).le hj1).trans he1)
  let I_a : ℝ := ∫ ξ in Metric.ball (0 : E) r₀, Real.exp (-(a / 2) * ‖ξ‖ ^ 2) ∂volume
  have hZa_lb1 : haarChartConst H hCl * (1 / 2 : ℝ) ^ m * I_a ≤ freeLinkPartition G F a := by
    rw [hfree_H a]
    have hcompl_nn : 0 ≤ ∫ u in (expBall H hCl r₀)ᶜ, Real.exp (-a * defH u) ∂(probHaar H) :=
      setIntegral_nonneg hmeas_ball.compl fun _ _ ↦ (Real.exp_pos _).le
    have hin : (1 / 2 : ℝ) ^ m * I_a ≤
        ∫ ξ in Metric.ball (0 : E) r₀,
          Real.exp (-a * defH (expEucl H hCl ξ)) * jacEucl H hCl ξ ∂volume := by
      dsimp only [I_a]
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on ((hint_g (a / 2) (by linarith)).const_mul _)
        (hint_prod a ha) Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
      have h1 : Real.exp (-(a / 2) * ‖ξ‖ ^ 2) ≤ Real.exp (-a * defH (expEucl H hCl ξ)) :=
        Real.exp_le_exp.mpr (by nlinarith [(hdef_ball ξ hξ).2])
      rw [mul_comm]
      exact mul_le_mul h1 (hjac_bd ξ hξ).1 (by positivity) (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left hin hcH_pos.le
    linarith
  have hZa_lb2 : haarChartConst H hCl * (1 / 2 : ℝ) ^ m *
      (volume (Metric.ball (0 : E) (r₀ / 4))).toReal * Real.exp (-(a / 32) * r₀ ^ 2) ≤
      freeLinkPartition G F a := by
    have hsub : Metric.ball (0 : E) (r₀ / 4) ⊆ Metric.ball (0 : E) r₀ :=
      Metric.ball_subset_ball (by linarith)
    have hI_lb : (volume (Metric.ball (0 : E) (r₀ / 4))).toReal *
        Real.exp (-(a / 32) * r₀ ^ 2) ≤ I_a := by
      have h1 : (∫ _ξ in Metric.ball (0 : E) (r₀ / 4),
          Real.exp (-(a / 32) * r₀ ^ 2) ∂volume) ≤
          ∫ ξ in Metric.ball (0 : E) (r₀ / 4), Real.exp (-(a / 2) * ‖ξ‖ ^ 2) ∂volume := by
        have : IsFiniteMeasure ((volume : Measure E).restrict (Metric.ball (0 : E) (r₀ / 4))) := ⟨by
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact measure_ball_lt_top⟩
        refine setIntegral_mono_on (integrable_const _)
          ((hint_g (a / 2) (by linarith)).mono_set hsub)
          Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hξ
        have hsq : ‖ξ‖ ^ 2 ≤ (r₀ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ.le 2
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h2 : (∫ ξ in Metric.ball (0 : E) (r₀ / 4), Real.exp (-(a / 2) * ‖ξ‖ ^ 2) ∂volume) ≤
          I_a :=
        setIntegral_mono_set (hint_g (a / 2) (by linarith))
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hsub.eventuallyLE
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
      exact h1.trans h2
    have hm :=
      mul_le_mul_of_nonneg_left hI_lb (by positivity : 0 ≤ haarChartConst H hCl * (1 / 2 : ℝ) ^ m)
    linarith
  -- Upper bound `inside(a / 2) ≤ C_in * Z_free(a)` via dilation `ξ ↦ (3 : ℝ) • ξ`.
  have hZh_in : haarChartConst H hCl *
      (∫ ξ in Metric.ball (0 : E) r₀,
        Real.exp (-(a / 2) * defH (expEucl H hCl ξ)) * jacEucl H hCl ξ ∂volume) ≤
      C_in * freeLinkPartition G F a := by
    have hstep1 : (∫ ξ in Metric.ball (0 : E) r₀,
        Real.exp (-(a / 2) * defH (expEucl H hCl ξ)) * jacEucl H hCl ξ ∂volume) ≤
        ∫ ξ in Metric.ball (0 : E) r₀, Real.exp (-(a / 16) * ‖ξ‖ ^ 2) ∂volume := by
      refine setIntegral_mono_on (hint_prod (a / 2) (by linarith)) (hint_g (a / 16) (by linarith))
        Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
      have h1 : Real.exp (-(a / 2) * defH (expEucl H hCl ξ)) ≤ Real.exp (-(a / 16) * ‖ξ‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [(hdef_ball ξ hξ).1])
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (hjac_bd ξ hξ).2).trans h1
    have hstep2 : (∫ ξ in Metric.ball (0 : E) r₀, Real.exp (-(a / 16) * ‖ξ‖ ^ 2) ∂volume) ≤
        (3 : ℝ) ^ m * I_a := by
      let g_ind : E → ℝ := (Metric.ball (0 : E) r₀).indicator
        (fun y : E ↦ Real.exp (-(a / 16) * ‖y‖ ^ 2))
      have hsmul := MeasureTheory.Measure.integral_comp_smul_of_nonneg
        (μ := (volume : Measure E)) g_ind (3 : ℝ) (hR := by norm_num)
      have hfr : Module.finrank ℝ E = m := by dsimp only [E]; simp
      rw [hfr, smul_eq_mul] at hsmul
      have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
      have heq_l : (∫ ξ in Metric.ball (0 : E) r₀, Real.exp (-(a / 16) * ‖ξ‖ ^ 2) ∂volume) =
          ∫ y : E, g_ind y ∂volume :=
        (MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet).symm
      have heq_s : (∫ y : E, g_ind y ∂volume) =
          (3 : ℝ) ^ m * ∫ x : E, g_ind ((3 : ℝ) • x) ∂volume := by
        rw [hsmul, ← mul_assoc, mul_inv_cancel₀ h3m_pos.ne', one_mul]
      rw [heq_l, heq_s]
      refine mul_le_mul_of_nonneg_left ?_ h3m_pos.le
      have h_rhs : I_a = ∫ x : E, (Metric.ball (0 : E) r₀).indicator
          (fun y : E ↦ Real.exp (-(a / 2) * ‖y‖ ^ 2)) x ∂volume :=
        (MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet).symm
      rw [h_rhs]
      have hg_int_base : Integrable g_ind volume :=
        (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (hint_g (a / 16) (by linarith))
      have hg_int_smul : Integrable (fun x : E ↦ g_ind ((3 : ℝ) • x)) volume :=
        hg_int_base.comp_smul (by norm_num : (3 : ℝ) ≠ 0)
      have hI_int : Integrable ((Metric.ball (0 : E) r₀).indicator
          (fun y : E ↦ Real.exp (-(a / 2) * ‖y‖ ^ 2))) volume :=
        (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (hint_g (a / 2) (by linarith))
      refine MeasureTheory.integral_mono hg_int_smul hI_int fun x ↦ ?_
      dsimp only [g_ind]
      by_cases hx3 : (3 : ℝ) • x ∈ Metric.ball (0 : E) r₀
      · have hx : x ∈ Metric.ball (0 : E) r₀ := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hx3
          rw [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg x]
        rw [Set.indicator_of_mem hx3, Set.indicator_of_mem hx, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])
      · rw [Set.indicator_of_notMem hx3]
        exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    have h6 : (3 : ℝ) ^ m = C_in * (1 / 2 : ℝ) ^ m := by
      dsimp only [C_in]; rw [← mul_pow]; norm_num
    have hcomb : haarChartConst H hCl *
        (∫ ξ in Metric.ball (0 : E) r₀,
          Real.exp (-(a / 2) * defH (expEucl H hCl ξ)) * jacEucl H hCl ξ ∂volume) ≤
        C_in * (haarChartConst H hCl * (1 / 2 : ℝ) ^ m * I_a) := by
      have hm := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hcH_pos.le
      rw [h6] at hm; linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_left hZa_lb1 (by positivity))
  -- Upper bound `outside(a / 2) ≤ C_out * Z_free(a)` via
  -- `faithful_exterior_expBall_quadratic_floor`.
  have hZh_out : (∫ u in (expBall H hCl r₀)ᶜ, Real.exp (-(a / 2) * defH u) ∂(probHaar H)) ≤
      C_out * freeLinkPartition G F a := by
    have hout1 : (∫ u in (expBall H hCl r₀)ᶜ, Real.exp (-(a / 2) * defH u) ∂(probHaar H)) ≤
        Real.exp (-(a / 16) * r₀ ^ 2) := by
      have hle : (∫ u in (expBall H hCl r₀)ᶜ, Real.exp (-(a / 2) * defH u) ∂(probHaar H)) ≤
          ∫ _u in (expBall H hCl r₀)ᶜ, Real.exp (-(a / 16) * r₀ ^ 2) ∂(probHaar H) := by
        have hc_out : Continuous (fun u : H ↦ Real.exp (-(a / 2) * defH u)) :=
          Real.continuous_exp.comp (continuous_const.mul hdefH_cont)
        refine setIntegral_mono_on
          ((hc_out.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace
            _)).integrableOn)
          (integrableOn_const (by simp)) hmeas_ball.compl fun u hu ↦ ?_
        let w : G := (faithfulHomeomorph F).symm u
        have hw_not : faithfulOnto F w ∉ expBall H hCl r₀ := by
          have happ : faithfulOnto F w = u :=
            (MulEquiv.ofBijective (faithfulOnto F) (bijective_faithfulOnto F)).apply_symm_apply u
          rwa [happ]
        have hfl := hr₀_ext hr₀_pos le_rfl w hw_not
        exact Real.exp_le_exp.mpr (by dsimp only [defH]; nlinarith)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      have hprob_le1 : ((probHaar H) (expBall H hCl r₀)ᶜ).toReal ≤ 1 := by
        have h1 : (probHaar H) (expBall H hCl r₀)ᶜ ≤ 1 := prob_le_one
        exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
      exact hle.trans (mul_le_of_le_one_left (Real.exp_pos _).le hprob_le1)
    have hexp_le : Real.exp (-(a / 16) * r₀ ^ 2) ≤ Real.exp (-(a / 32) * r₀ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r₀])
    have hmul_out : C_out * (haarChartConst H hCl * (1 / 2 : ℝ) ^ m *
        (volume (Metric.ball (0 : E) (r₀ / 4))).toReal * Real.exp (-(a / 32) * r₀ ^ 2)) =
        Real.exp (-(a / 32) * r₀ ^ 2) := by
      dsimp only [C_out]
      have hden_pos : 0 < haarChartConst H hCl * (1 / 2 : ℝ) ^ m *
          (volume (Metric.ball (0 : E) (r₀ / 4))).toReal := by positivity
      field_simp [hden_pos.ne']
    exact (hout1.trans hexp_le).trans
      (hmul_out.symm.trans_le (mul_le_mul_of_nonneg_left hZa_lb2 hCout_pos.le))
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  rw [div_le_iff₀ hZa_pos, hfree_H (a / 2)]
  linarith

private lemma two_exp_second_order_err_csgk {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hsum : r₁ + r₂ ≤ 1 / 4)
    (hA₁ : frobNorm A₁ ≤ r₁) (hA₂ : frobNorm A₂ ≤ r₂) :
    frobNorm (NormedSpace.exp A₁ * NormedSpace.exp A₂ -
      (1 + (A₁ + A₂) + ((1 / 2 : ℝ) : ℂ) • ((A₁ + A₂) * (A₁ + A₂)) +
        ((1 / 2 : ℝ) : ℂ) • (A₁ * A₂ - A₂ * A₁))) ≤
      4 * (r₁ + r₂) ^ 3 := by
  let S : ℝ := r₁ + r₂
  have hS0 : 0 ≤ S := by positivity
  have hS1 : S ≤ 1 / 4 := hsum
  have hR_bd : ∀ (A : Matrix (Fin d) (Fin d) ℂ) (r : ℝ), 0 ≤ r → r ≤ 1 / 4 → frobNorm A ≤ r →
      frobNorm (NormedSpace.exp A - (1 + A + ((1 / 2 : ℝ) : ℂ) • (A * A))) ≤ r ^ 3 := by
    intro A r hr0 hr4 hAr
    have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) A
    have ht3 : expTaylorPoly 3 A = 1 + A + ((1 / 2 : ℝ) : ℂ) • (A * A) := by
      have hhalf : (1 / 2 : ℝ) • (A * A) = ((1 / 2 : ℝ) : ℂ) • (A * A) := by
        ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [expTaylorPoly_three, pow_two, hhalf]
    rw [ht3] at hrem
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at hrem
    have hexp : Real.exp (frobNorm A) ≤ 4 :=
      (Real.exp_le_exp.mpr (hAr.trans (by linarith : r ≤ 1))).trans
        (by linarith [Real.exp_one_lt_d9])
    have hp3 : frobNorm A ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) hAr 3
    have h1 := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (by norm_num) (pow_nonneg (frobNorm_nonneg A) 3) :
        0 ≤ (1 / 6 : ℝ) * frobNorm A ^ 3)
    linarith [pow_nonneg hr0 3, pow_nonneg (frobNorm_nonneg A) 3]
  let P₁ : Matrix (Fin d) (Fin d) ℂ := 1 + A₁ + ((1 / 2 : ℝ) : ℂ) • (A₁ * A₁)
  let P₂ : Matrix (Fin d) (Fin d) ℂ := 1 + A₂ + ((1 / 2 : ℝ) : ℂ) • (A₂ * A₂)
  let R₁ := NormedSpace.exp A₁ - P₁
  let R₂ := NormedSpace.exp A₂ - P₂
  have hR₁ : frobNorm R₁ ≤ r₁ ^ 3 := hR_bd A₁ r₁ hr₁ (by linarith) hA₁
  have hR₂ : frobNorm R₂ ≤ r₂ ^ 3 := hR_bd A₂ r₂ hr₂ (by linarith) hA₂
  -- Clean `√d`-free expansion using `exp A = 1 + (exp A - 1)`.
  have hE₂ : frobNorm (NormedSpace.exp A₂ - 1) ≤ 2 * r₂ := by
    have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 1) A₂
    have ht1 : expTaylorPoly 1 A₂ = 1 := by
      unfold expTaylorPoly; simp [Nat.factorial]
    rw [ht1] at hrem
    have hf1 : ((Nat.factorial 1 : ℝ)⁻¹) = 1 := by norm_num [Nat.factorial]
    rw [hf1, one_mul, pow_one] at hrem
    have hexp : Real.exp (frobNorm A₂) ≤ 2 := by
      have h1 : frobNorm A₂ ≤ 1 / 4 := hA₂.trans (by linarith)
      have h2 := Real.exp_le_exp.mpr h1
      have h3 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have h4 : (1 / 4 : ℝ) * 4 = 1 := by norm_num
        have hp : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 < 2 ^ 4 := by linarith [Real.exp_one_lt_d9]
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 4 ≠ 0)
        linarith
      exact h2.trans h3
    exact hrem.trans (by nlinarith [frobNorm_nonneg A₂])
  have hP₁_sub : frobNorm (P₁ - 1) ≤ r₁ + r₁ ^ 2 / 2 := by
    have heq : P₁ - 1 = A₁ + ((1 / 2 : ℝ) : ℂ) • (A₁ * A₁) := by dsimp only [P₁]; abel
    rw [heq]
    have h1 := frobNorm_add_le A₁ (((1 / 2 : ℝ) : ℂ) • (A₁ * A₁))
    have h2 : frobNorm (((1 / 2 : ℝ) : ℂ) • (A₁ * A₁)) ≤ r₁ ^ 2 / 2 := by
      change frobNorm ((1 / 2 : ℝ) • (A₁ * A₁)) ≤ r₁ ^ 2 / 2
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hm := (frobNorm_mul_le A₁ A₁).trans (by nlinarith [frobNorm_nonneg A₁] :
        frobNorm A₁ * frobNorm A₁ ≤ r₁ ^ 2)
      linarith
    linarith
  have halg : NormedSpace.exp A₁ * NormedSpace.exp A₂ -
      (1 + (A₁ + A₂) + ((1 / 2 : ℝ) : ℂ) • ((A₁ + A₂) * (A₁ + A₂)) +
        ((1 / 2 : ℝ) : ℂ) • (A₁ * A₂ - A₂ * A₁)) =
      R₁ + R₁ * (NormedSpace.exp A₂ - 1) + R₂ + (P₁ - 1) * R₂ +
        ((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂)) +
        ((1 / 2 : ℝ) : ℂ) • ((A₁ * A₁) * A₂) +
        ((1 / 4 : ℝ) : ℂ) • ((A₁ * A₁) * (A₂ * A₂)) := by
    have hcross : P₁ * P₂ =
        (1 + (A₁ + A₂) + ((1 / 2 : ℝ) : ℂ) • ((A₁ + A₂) * (A₁ + A₂)) +
          ((1 / 2 : ℝ) : ℂ) • (A₁ * A₂ - A₂ * A₁)) +
        ((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂)) +
        ((1 / 2 : ℝ) : ℂ) • ((A₁ * A₁) * A₂) +
        ((1 / 4 : ℝ) : ℂ) • ((A₁ * A₁) * (A₂ * A₂)) := by
      dsimp only [P₁, P₂]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
        smul_smul, Matrix.mul_assoc]
      push_cast
      module
    have hR₁e : R₁ = NormedSpace.exp A₁ - P₁ := rfl
    have hR₂e : R₂ = NormedSpace.exp A₂ - P₂ := rfl
    have hsum : R₁ + R₁ * (NormedSpace.exp A₂ - 1) + R₂ + (P₁ - 1) * R₂ =
        NormedSpace.exp A₁ * NormedSpace.exp A₂ - P₁ * P₂ := by
      rw [hR₁e, hR₂e]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hsum, hcross]; abel
  rw [halg]
  have hb1 : frobNorm (R₁ * (NormedSpace.exp A₂ - 1)) ≤ 2 * r₁ ^ 3 * r₂ :=
    ((frobNorm_mul_le _ _).trans
      (mul_le_mul hR₁ hE₂ (frobNorm_nonneg _) (pow_nonneg hr₁ 3))).trans_eq (by ring)
  have hb2 : frobNorm ((P₁ - 1) * R₂) ≤ (r₁ + r₁ ^ 2 / 2) * r₂ ^ 3 :=
    (frobNorm_mul_le _ _).trans
      (mul_le_mul hP₁_sub hR₂ (frobNorm_nonneg _) (by linarith [sq_nonneg r₁]))
  have hb3 : frobNorm (((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂))) ≤ (1 / 2 : ℝ) * r₁ * r₂ ^ 2 := by
    change frobNorm ((1 / 2 : ℝ) • (A₁ * (A₂ * A₂))) ≤ _
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm := (frobNorm_mul_le A₁ (A₂ * A₂)).trans
      (mul_le_mul hA₁ ((frobNorm_mul_le A₂ A₂).trans
        (by nlinarith [frobNorm_nonneg A₂] : frobNorm A₂ * frobNorm A₂ ≤ r₂ ^ 2))
        (frobNorm_nonneg _) hr₁)
    linarith
  have hb4 : frobNorm (((1 / 2 : ℝ) : ℂ) • ((A₁ * A₁) * A₂)) ≤ (1 / 2 : ℝ) * r₁ ^ 2 * r₂ := by
    change frobNorm ((1 / 2 : ℝ) • ((A₁ * A₁) * A₂)) ≤ _
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm := (frobNorm_mul_le (A₁ * A₁) A₂).trans
      (mul_le_mul ((frobNorm_mul_le A₁ A₁).trans
        (by nlinarith [frobNorm_nonneg A₁] : frobNorm A₁ * frobNorm A₁ ≤ r₁ ^ 2)) hA₂
        (frobNorm_nonneg _) (sq_nonneg r₁))
    linarith
  have hb5 : frobNorm (((1 / 4 : ℝ) : ℂ) • ((A₁ * A₁) * (A₂ * A₂))) ≤
      (1 / 4 : ℝ) * r₁ ^ 2 * r₂ ^ 2 := by
    change frobNorm ((1 / 4 : ℝ) • ((A₁ * A₁) * (A₂ * A₂))) ≤ _
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hm := (frobNorm_mul_le (A₁ * A₁) (A₂ * A₂)).trans
      (mul_le_mul ((frobNorm_mul_le A₁ A₁).trans
        (by nlinarith [frobNorm_nonneg A₁] : frobNorm A₁ * frobNorm A₁ ≤ r₁ ^ 2))
        ((frobNorm_mul_le A₂ A₂).trans
          (by nlinarith [frobNorm_nonneg A₂] : frobNorm A₂ * frobNorm A₂ ≤ r₂ ^ 2))
        (frobNorm_nonneg _) (sq_nonneg r₁))
    linarith
  have htri : frobNorm (R₁ + R₁ * (NormedSpace.exp A₂ - 1) + R₂ + (P₁ - 1) * R₂ +
        ((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂)) +
        ((1 / 2 : ℝ) : ℂ) • ((A₁ * A₁) * A₂) +
        ((1 / 4 : ℝ) : ℂ) • ((A₁ * A₁) * (A₂ * A₂))) ≤
      frobNorm R₁ + frobNorm (R₁ * (NormedSpace.exp A₂ - 1)) + frobNorm R₂ +
        frobNorm ((P₁ - 1) * R₂) + frobNorm (((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂))) +
        frobNorm (((1 / 2 : ℝ) : ℂ) • ((A₁ * A₁) * A₂)) +
        frobNorm (((1 / 4 : ℝ) : ℂ) • ((A₁ * A₁) * (A₂ * A₂))) := by
    have t1 := frobNorm_add_le (R₁ + R₁ * (NormedSpace.exp A₂ - 1) + R₂ + (P₁ - 1) * R₂ +
      ((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂)) + ((1 / 2 : ℝ) : ℂ) • ((A₁ * A₁) * A₂))
      (((1 / 4 : ℝ) : ℂ) • ((A₁ * A₁) * (A₂ * A₂)))
    have t2 := frobNorm_add_le (R₁ + R₁ * (NormedSpace.exp A₂ - 1) + R₂ + (P₁ - 1) * R₂ +
      ((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂))) (((1 / 2 : ℝ) : ℂ) • ((A₁ * A₁) * A₂))
    have t3 := frobNorm_add_le (R₁ + R₁ * (NormedSpace.exp A₂ - 1) + R₂ + (P₁ - 1) * R₂)
      (((1 / 2 : ℝ) : ℂ) • (A₁ * (A₂ * A₂)))
    have t4 := frobNorm_add_le (R₁ + R₁ * (NormedSpace.exp A₂ - 1) + R₂) ((P₁ - 1) * R₂)
    have t5 := frobNorm_add_le (R₁ + R₁ * (NormedSpace.exp A₂ - 1)) R₂
    have t6 := frobNorm_add_le R₁ (R₁ * (NormedSpace.exp A₂ - 1))
    linarith
  have hr1_le : r₁ ≤ 1 / 4 := by linarith
  have hr2_le : r₂ ≤ 1 / 4 := by linarith
  have hdom : r₁ ^ 3 + 2 * r₁ ^ 3 * r₂ + r₂ ^ 3 + (r₁ + r₁ ^ 2 / 2) * r₂ ^ 3 +
      (1 / 2 : ℝ) * r₁ * r₂ ^ 2 + (1 / 2 : ℝ) * r₁ ^ 2 * r₂ + (1 / 4 : ℝ) * r₁ ^ 2 * r₂ ^ 2 ≤
      4 * (r₁ + r₂) ^ 3 := by
    have h4 : 4 * (r₁ + r₂) ^ 3 =
        4 * r₁ ^ 3 + 12 * r₁ ^ 2 * r₂ + 12 * r₁ * r₂ ^ 2 + 4 * r₂ ^ 3 := by ring
    rw [h4]
    have c1 : 2 * r₁ ^ 3 * r₂ ≤ r₁ ^ 3 := by nlinarith [pow_nonneg hr₁ 3]
    have c2 : (r₁ + r₁ ^ 2 / 2) * r₂ ^ 3 ≤ r₂ ^ 3 := by
      have : r₁ + r₁ ^ 2 / 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hr₂ 3]
    have c3 : (1 / 4 : ℝ) * r₁ ^ 2 * r₂ ^ 2 ≤ r₁ ^ 2 * r₂ := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r₁) hr₂) (by linarith : (0 : ℝ) ≤ 1 - r₂ / 4)]
    nlinarith [pow_nonneg hr₁ 3, pow_nonneg hr₂ 3, mul_nonneg (sq_nonneg r₁) hr₂,
      mul_nonneg hr₁ (sq_nonneg r₂)]
  linarith

set_option maxHeartbeats 3200000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CSGK2d` (`covSmoothQuarter_stapledBlockKer_cancel_eighth_le`):**
    Exact cancellation of the `+(a / 8) * S_W(V)` bare stapled-wire variance term in the full
    normalized `stapledBlockKer G F.wilsonPlaq a U_nt V` at
    `U_nt = extendTreeOne (covSmoothQuarterNonTree F hNf V)` (zero global gauge fixing, zero
    `A_bg`, arbitrarily large `V(x, μ) ∈ G`):
    `|Real.log (stapledBlockKer G F.wilsonPlaq a U_nt V) + |Link4D Nc| * Real.log (Z_free a)| ≤
      (1 / 2) * Real.log (Z_free (a / 2) / Z_free a) * S_W(V) +
      |Plaquette4D Nc| * (400 * a * δ_V ^ (3 / 2) +
        (2000 * δ_V ^ (3 / 2) + 2048 * a * δ_V ^ 2) * Real.log (Z_free (a / 2) / Z_free a))`,
    with `0` `O(a) * S_W(V)` bare shift! -/
theorem covSmoothQuarter_stapledBlockKer_cancel_eighth_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a : ℝ} (ha : 1 ≤ a)
    {V : Link4D Nc → G} {δ_V : ℝ} (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (haδ2 : 2048 * a * δ_V ^ 2 ≤ 1 / 4)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V z α p q = 0) :
    let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    |Real.log (stapledBlockKer G F.wilsonPlaq a U_nt V) +
        (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)| ≤
      (1 / 2 : ℝ) * L_free * S_W +
      (Fintype.card (Plaquette4D Nc) : ℝ) *
        (400 * a * δ_V ^ (3 / 2 : ℝ) +
          (2000 * δ_V ^ (3 / 2 : ℝ) + 2048 * a * δ_V ^ 2) * L_free) := by
  intro U_nt L_free S_W
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have ha_pos : 0 < a := by linarith
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZh_pos : 0 < freeLinkPartition G F (a / 2) := (freeLinkPartition_pos G F (a / 2)).1
  have hZh_ge : freeLinkPartition G F a ≤ freeLinkPartition G F (a / 2) :=
    freeLinkPartition_anti_csgk G F (by linarith)
  have hL_nn : 0 ≤ L_free :=
    Real.log_nonneg ((one_le_div hZa_pos).mpr hZh_ge)
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 8 * δ_V := by
    dsimp only [M]; have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V); nlinarith
  have hM_60 : M ≤ 1 / 60 := by dsimp only [M]; linarith
  have hpow32 : δ_V ^ (3 / 2 : ℝ) = δ_V * Real.sqrt δ_V := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hδ_nn (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hrt2 : Real.sqrt (2 * δ_V) ≤ 2 * Real.sqrt δ_V := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : Real.sqrt 2 ≤ 2 := by
      have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    nlinarith [Real.sqrt_nonneg δ_V]
  have hM3_le : M ^ 3 ≤ 32 * (δ_V * Real.sqrt δ_V) := by
    have h1 : M ^ 3 = M ^ 2 * M := by ring
    rw [h1, hM_sq]; dsimp only [M]; nlinarith [Real.sqrt_nonneg δ_V]
  have hδ_le_rt : δ_V ≤ (1 / 120 : ℝ) * Real.sqrt δ_V := by
    have h1 : Real.sqrt δ_V ≤ 1 / 120 :=
      (Real.sqrt_le_sqrt (by linarith : δ_V ≤ 2 * δ_V)).trans (by linarith)
    have hsq : Real.sqrt δ_V * Real.sqrt δ_V = δ_V := Real.mul_self_sqrt hδ_nn
    nlinarith [Real.sqrt_nonneg δ_V]
  let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
    (faithfulHomeomorph F).symm
      (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
  let U_cov := covSmoothQuarterConfig F hNf V
  have hcurv_spec : ∀ (z : Site4D Nc) (α β : Fin 4),
      frobNorm (coarseCurvMat F V z α β) ≤ M ∧
      (coarseCurvMat F V z α β)ᴴ = -(coarseCurvMat F V z α β) ∧
      (∀ (hlt : α < β),
        F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(α, β), hlt⟩)) =
          NormedSpace.exp (coarseCurvMat F V z α β)) := fun z α β ↦ by
    have hfn_sp : ∀ (p q : Fin 4) (h : p < q),
        ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(p, q), h⟩)))‖ ≤ M ∧
        expEucl H hCl (logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(p, q), h⟩)))) =
          faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(p, q), h⟩)) := fun p q h ↦ by
      have hid := wilsonDefect_eq_half_frobNorm_sq_csgk F (plaquetteHolonomy4D V (z, ⟨(p, q), h⟩))
      have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(p, q), h⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(p, q), h⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (z, ⟨(p, q), h⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      have hrad' : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(p, q), h⟩)) - 1) <
          (1 / 2 : ℝ) * faithfulChartExtRadius F := by linarith
      have hlog_v := logVec_spec_of_frobNorm_lt_half_csgk F hrad'
      exact ⟨hlog_v.1.trans (by dsimp only [M]; linarith), hlog_v.2.2⟩
    refine ⟨?_, lieTangent_skew (chartToLie H hCl _).2, fun hlt ↦ ?_⟩
    · unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      by_cases h1 : α < β
      · simp only [h1, ↓reduceDIte]; exact (hfn_sp α β h1).1
      · by_cases h2 : β < α
        · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact (hfn_sp β α h2).1
        · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
    · unfold coarseCurvMat coarseCurvVec; simp only [hlt, ↓reduceDIte]
      exact (congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) (hfn_sp α β hlt).2).symm
  -- Per-link bound on `|Real.log (stapledLinkKer ... (V ℓ)) + Real.log (Z_free a)|`.
  have hlink_bd : ∀ (x : Site4D Nc) (μ : Fin 4),
      |Real.log (stapledLinkKer G F.wilsonPlaq a U_nt (x, μ) (V (x, μ))) +
          Real.log (freeLinkPartition G F a)| ≤
        (1 / 4 : ℝ) * L_free *
          (∑ ν ∈ Finset.univ.erase μ,
            (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
             else if hgt : ν < μ then
               (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
             else 0)) +
        (300 * a * (δ_V * Real.sqrt δ_V) +
          (1500 * (δ_V * Real.sqrt δ_V) + 2048 * a * δ_V ^ 2) * L_free) := by
    intro x μ
    let A_mat : (Fin 4 → Bool) → Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun ζ α ↦
      (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1
    have hA_eq : ∀ (ζ : Fin 4 → Bool) (α : Fin 4),
        A_mat ζ α = ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V x α ρ :=
      fun ζ α ↦ by
        dsimp only [A_mat]; unfold smoothQuarterLinShift coarseCurvMat
        rw [map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul]; rfl
    have hA_skew : ∀ (ζ : Fin 4 → Bool) (α : Fin 4), (A_mat ζ α)ᴴ = -(A_mat ζ α) := fun ζ α ↦
      lieTangent_skew (chartToLie H hCl _).2
    have hE_rep : ∀ (ζ : Fin 4 → Bool) (α : Fin 4),
        F.rep.ρ (E x ζ α) = NormedSpace.exp (A_mat ζ α) := fun ζ α ↦ by
      have happ := (faithfulHomeomorph F).apply_symm_apply
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α))
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    have hA_norm : ∀ (ζ : Fin 4 → Bool) (α : Fin 4), frobNorm (A_mat ζ α) ≤ (3 / 4 : ℝ) * M :=
      fun ζ α ↦ by
        rw [hA_eq]
        have hdiag : ((quarterCoeff (ζ α) (ζ α) : ℂ) • coarseCurvMat F V x α α) = 0 := by
          unfold coarseCurvMat coarseCurvVec; simp
        have hsum_er : (∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V x α ρ) =
            ∑ ρ ∈ Finset.univ.erase α,
              (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V x α ρ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), hdiag, zero_add]
        rw [hsum_er]
        calc frobNorm (∑ ρ ∈ Finset.univ.erase α, _)
            ≤ ∑ ρ ∈ Finset.univ.erase α,
                frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V x α ρ) :=
              frobNorm_sum_le _ _
          _ ≤ ∑ _ρ ∈ Finset.univ.erase α, ((1 / 4 : ℝ) * M) := by
              refine Finset.sum_le_sum fun ρ _ ↦ ?_
              change frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℝ) • coarseCurvMat F V x α ρ) ≤ _
              rw [frobNorm_smul]
              have hq : |quarterCoeff (ζ α) (ζ ρ)| ≤ 1 / 4 := by
                cases ζ α <;> cases ζ ρ <;> norm_num [quarterCoeff]
              exact mul_le_mul hq (hcurv_spec x α ρ).1 (frobNorm_nonneg _) (by norm_num)
          _ = (3 / 4 : ℝ) * M := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ α),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- Exact `U_nt` holonomy reduction via `CQSF3a`: `H(η, σ) * V(x, μ)⁻¹ = Fwd * (E₁ * E₂) *
    -- Fwd⁻¹`.
    let Fwd : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → G := fun η σ ↦
      fwdTransPath U_cov (dblSite4D x) η σ
    have hFwd_bd : ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D μ → ∀ (σ : Equiv.Perm (Fin 4)),
        frobNorm (F.rep.ρ (Fwd η σ) - 1) ≤ (9 / 4 : ℝ) * M := fun η hη σ ↦ by
      have hημ : η μ = false := (Finset.mem_filter.mp hη).2
      have hstep_bd : ∀ (y : Site4D Nf) (α : Fin 4) (b : Bool),
          ((blockSiteEquiv hNf).symm y).1 = x →
          ((blockSiteEquiv hNf).symm y).2 α = false →
          frobNorm (F.rep.ρ (condStepHol U_cov y α b) - 1) ≤
            if b then (3 / 4 : ℝ) * M else 0 := fun y α b hx hb ↦ by
        cases b
        · simp [condStepHol, F.rep.ρ_one, frobNorm_zero]
        · simp only [condStepHol, Bool.cond_true, ↓reduceIte]
          have hUc : U_cov (y, α) = E x ((blockSiteEquiv hNf).symm y).2 α := by
            dsimp only [U_cov, covSmoothQuarterConfig, E]
            rw [extendTreeOne_coarseBlockBg_apply_csgk, hx, hb]
            simp
            rfl
          rw [hUc, hE_rep]
          exact (skew_exp_sub_one_frobNorm_le_csgk (hA_skew _ _)).trans (hA_norm _ _)
      have htel : ∀ a0 a1 a2 a3 : G,
          frobNorm (F.rep.ρ (a0 * a1 * a2 * a3) - 1) ≤
            frobNorm (F.rep.ρ a0 - 1) + frobNorm (F.rep.ρ a1 - 1) +
            frobNorm (F.rep.ρ a2 - 1) + frobNorm (F.rep.ρ a3 - 1) := fun a0 a1 a2 a3 ↦ by
        have h2 : ∀ g h : G, frobNorm (F.rep.ρ (g * h) - 1) ≤
            frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1) := fun g h ↦ by
          have hs : F.rep.ρ (g * h) - 1 = (F.rep.ρ g - 1) * F.rep.ρ h + (F.rep.ρ h - 1) := by
            rw [F.rep.ρ_mul, Matrix.sub_mul, Matrix.one_mul]; abel
          rw [hs]
          have ht := frobNorm_add_le ((F.rep.ρ g - 1) * F.rep.ρ h) (F.rep.ρ h - 1)
          rw [frobNorm_rep_mul_right_csgk] at ht; exact ht
        linarith [h2 (a0 * a1 * a2) a3, h2 (a0 * a1) a2, h2 a0 a1]
      dsimp only [Fwd, fwdTransPath]
      let ζ0 : Fin 4 → Bool := fun _ ↦ false
      let ζ1 := Function.update ζ0 (σ 0) (η (σ 0))
      let ζ2 := Function.update ζ1 (σ 1) (η (σ 1))
      let ζ3 := Function.update ζ2 (σ 2) (η (σ 2))
      have hcond_site : ∀ (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool), ζ α = false →
          condStepSite (blockSite4D (Nf := Nf) x ζ) α b =
            blockSite4D (Nf := Nf) x (Function.update ζ α b) := fun ζ α b hζ ↦ by
        cases b
        · have h1 : condStepSite (blockSite4D (Nf := Nf) x ζ) α false =
              blockSite4D (Nf := Nf) x ζ := rfl
          rw [h1, ← hζ, Function.update_eq_self]
        · simp only [condStepSite, Bool.cond_true]
          funext ρ; by_cases hρ : ρ = α
          · subst hρ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hζ]
          · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
      have hz0 : ζ0 (σ 0) = false := rfl
      have hz1 : ζ1 (σ 1) = false := by
        have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ1, ζ0, hne]
      have hz2 : ζ2 (σ 2) = false := by
        have hne0 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        have hne1 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ2, ζ1, ζ0, hne0, hne1]
      have hz3 : ζ3 (σ 3) = false := by
        have hne0 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        have hne1 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
        have hne2 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ3, ζ2, ζ1, ζ0, hne0, hne1, hne2]
      have hw0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x ζ0 :=
        (blockSite4D_zeroParity x).symm
      rw [hw0, hcond_site ζ0 (σ 0) _ hz0, hcond_site ζ1 (σ 1) _ hz1, hcond_site ζ2 (σ 2) _ hz2]
      have hbs : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
          (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ) = (z, ζ) := fun z ζ ↦
        (blockSiteEquiv hNf).symm_apply_apply (z, ζ)
      have h0 := hstep_bd (blockSite4D x ζ0) (σ 0) (η (σ 0))
        (by rw [hbs]) (by rw [hbs])
      have h1 := hstep_bd (blockSite4D x ζ1) (σ 1) (η (σ 1))
        (by rw [hbs]) (by rw [hbs]; exact hz1)
      have h2 := hstep_bd (blockSite4D x ζ2) (σ 2) (η (σ 2))
        (by rw [hbs]) (by rw [hbs]; exact hz2)
      have h3 := hstep_bd (blockSite4D x ζ3) (σ 3) (η (σ 3))
        (by rw [hbs]) (by rw [hbs]; exact hz3)
      have hsum_ite : (if η (σ 0) then (3 / 4 : ℝ) * M else 0) +
          (if η (σ 1) then (3 / 4 : ℝ) * M else 0) +
          (if η (σ 2) then (3 / 4 : ℝ) * M else 0) +
          (if η (σ 3) then (3 / 4 : ℝ) * M else 0) ≤ (9 / 4 : ℝ) * M := by
        have hsum_eq : (∑ i : Fin 4, if η (σ i) then (3 / 4 : ℝ) * M else 0) =
            ∑ ν : Fin 4, if η ν then (3 / 4 : ℝ) * M else 0 :=
          Equiv.sum_comp σ (fun ν : Fin 4 ↦ if η ν then (3 / 4 : ℝ) * M else 0)
        rw [Fin.sum_univ_four] at hsum_eq
        rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ), hημ]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        calc ∑ ν ∈ Finset.univ.erase μ, (if η ν then (3 / 4 : ℝ) * M else 0)
            ≤ ∑ _ν ∈ Finset.univ.erase μ, ((3 / 4 : ℝ) * M) :=
              Finset.sum_le_sum fun ν _ ↦ by
                cases η ν
                · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
                · simp only [↓reduceIte]; exact le_rfl
          _ = (9 / 4 : ℝ) * M := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith [htel (condStepHol U_cov (blockSite4D x ζ0) (σ 0) (η (σ 0)))
        (condStepHol U_cov (blockSite4D x ζ1) (σ 1) (η (σ 1)))
        (condStepHol U_cov (blockSite4D x ζ2) (σ 2) (η (σ 2)))
        (condStepHol U_cov (blockSite4D x ζ3) (σ 3) (η (σ 3)))]
    have hpath_eq : ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D μ → ∀ (σ : Equiv.Perm (Fin 4)),
        stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹ =
          Fwd η σ * (E x η μ * E x (Function.update η μ true) μ) * (Fwd η σ)⁻¹ := fun η hη σ ↦ by
      have hfwd_conj := (covSmoothQuarter_stapledPath_exact_reduction F hNf V hcov_const x μ η
        hη σ).1
      -- Match `U_nt` to `U_cov` via `intraBlockTreeGauge` = 1 at `dblSite4D`.
      have hst_nt : stapledPathHolonomy U_nt (x, μ) η σ =
          stapledPathHolonomy U_cov (x, μ) η σ := by
        have hgauge : U_nt = gaugeTransform4D (intraBlockTreeGauge hNf U_cov) U_cov := by
          funext e
          dsimp only [U_nt]
          unfold covSmoothQuarterNonTree extendTreeOne
          by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · rw [dite_eq_left he]
          · simp only [he, ↓reduceDIte]
            have hmem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := not_not.mp he
            rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
            exact (intraBlockTreeGauge_fixes_tree hNf U_cov t).symm
        rw [hgauge]
        have hgt := stapledPathHolonomy_gaugeTransform hNf (intraBlockTreeGauge hNf U_cov) U_cov
          (x, μ) η σ
        have hg1 : ∀ z : Site4D Nc, intraBlockTreeGauge hNf U_cov (dblSite4D z) = 1 := fun z ↦ by
          unfold intraBlockTreeGauge
          have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
            (blockSite4D_zeroParity z).symm
          have hbs0 : (blockSiteEquiv hNf).symm
              (blockSite4D (Nf := Nf) z (fun _ ↦ false)) = (z, fun _ ↦ false) :=
            (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)
          rw [h0, hbs0]
          simp [fwdTransPath, condStepHol]
        have hcg : ∀ z : Site4D Nc, coarseGaugeOf (intraBlockTreeGauge hNf U_cov) z = 1 :=
          fun z ↦ hg1 z
        rw [hgt, hcg, hcg, inv_one, one_mul, mul_one]
      rw [hst_nt]
      have hημ : η μ = false := (Finset.mem_filter.mp hη).2
      have hlong : longTwoStep U_cov (blockSite4D x η) μ =
          E x η μ * E x (Function.update η μ true) μ * V (x, μ) := by
        unfold longTwoStep
        have hsh : shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
            blockSite4D (Nf := Nf) x (Function.update η μ true) := by
          funext ρ; by_cases hρ : ρ = μ
          · subst hρ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hημ]
          · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
        rw [hsh]
        dsimp only [U_cov, covSmoothQuarterConfig, E]
        have hbs1 : (blockSiteEquiv hNf).symm
            (blockSite4D (Nf := Nf) x η) = (x, η) :=
          (blockSiteEquiv hNf).symm_apply_apply (x, η)
        have hbs2 : (blockSiteEquiv hNf).symm
            (blockSite4D (Nf := Nf) x (Function.update η μ true)) = (x, Function.update η μ true) :=
          (blockSiteEquiv hNf).symm_apply_apply (x, Function.update η μ true)
        simp only [extendTreeOne_coarseBlockBg_apply_csgk, hbs1, hbs2, hημ, Function.update_self,
          Bool.false_eq_true, ↓reduceIte, mul_one]
        simp [mul_assoc]
        rfl
      unfold stapledPathHolonomy; dsimp only; rw [hlong]
      have hinv_conj : V (x, μ) * (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ *
          (V (x, μ))⁻¹ = (Fwd η σ)⁻¹ := by
        dsimp only [Fwd]; rw [← hfwd_conj]; group
        rfl
      calc Fwd η σ * (E x η μ * E x (Function.update η μ true) μ * V (x, μ)) *
            (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ * (V (x, μ))⁻¹
          = Fwd η σ * (E x η μ * E x (Function.update η μ true) μ) *
            (V (x, μ) * (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ *
              (V (x, μ))⁻¹) := by group
        _ = Fwd η σ * (E x η μ * E x (Function.update η μ true) μ) * (Fwd η σ)⁻¹ := by
            rw [hinv_conj]
    -- Expand `1 - stapledRelMeanMat = H_psd - K_skew - R_cub`.
    let B_mat : (Fin 4 → Bool) → Matrix (Fin d) (Fin d) ℂ := fun η ↦
      A_mat η μ + A_mat (Function.update η μ true) μ
    let C_mat : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun η σ ↦
      F.rep.ρ (Fwd η σ) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ
    let K_eta : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun η σ ↦
      C_mat η σ + ((1 / 2 : ℝ) : ℂ) • (F.rep.ρ (Fwd η σ) *
        (A_mat η μ * A_mat (Function.update η μ true) μ -
          A_mat (Function.update η μ true) μ * A_mat η μ) * (F.rep.ρ (Fwd η σ))ᴴ)
    let R_eta : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun η σ ↦
      F.rep.ρ (Fwd η σ) *
        (NormedSpace.exp (A_mat η μ) * NormedSpace.exp (A_mat (Function.update η μ true) μ) -
          (1 + B_mat η + ((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η) +
            ((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
              A_mat (Function.update η μ true) μ * A_mat η μ))) *
        (F.rep.ρ (Fwd η σ))ᴴ
    let H_psd : Matrix (Fin d) (Fin d) ℂ :=
      ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ((1 / 2 : ℝ) : ℂ) • ((C_mat η σ)ᴴ * C_mat η σ)
    let K_skew : Matrix (Fin d) (Fin d) ℂ :=
      ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), K_eta η σ
    let R_cub : Matrix (Fin d) (Fin d) ℂ :=
      ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), R_eta η σ
    have hB_skew : ∀ η, (B_mat η)ᴴ = -(B_mat η) := fun η ↦ by
      dsimp only [B_mat]; rw [Matrix.conjTranspose_add, hA_skew, hA_skew]; abel
    have hC_skew : ∀ η σ, (C_mat η σ)ᴴ = -(C_mat η σ) := fun η σ ↦ by
      dsimp only [C_mat]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hB_skew]
      simp [Matrix.mul_assoc]
    have hK_skew : K_skewᴴ = -K_skew := by
      dsimp only [K_skew]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_sum, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [K_eta]
      rw [Matrix.conjTranspose_add, hC_skew, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hA_skew, hA_skew]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, neg_add]
      congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; module
    have hB_expr : ∀ η ∈ faceOffsets4D μ,
        B_mat η = ∑ ν ∈ Finset.univ.erase μ,
          ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) • coarseCurvMat F V x μ ν :=
      fun η hη ↦ by
        have hημ : η μ = false := (Finset.mem_filter.mp hη).2
        dsimp only [B_mat]
        rw [hA_eq η μ, hA_eq (Function.update η μ true) μ, ← Finset.sum_add_distrib]
        have hdiag : ((quarterCoeff (η μ) (η μ) : ℂ) • coarseCurvMat F V x μ μ +
            (quarterCoeff (Function.update η μ true μ) (Function.update η μ true μ) : ℂ) •
              coarseCurvMat F V x μ μ) = 0 := by
          unfold coarseCurvMat coarseCurvVec; simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), hdiag, zero_add]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
        rw [hημ, Function.update_self, Function.update_of_ne hne, ← add_smul]
        congr 1
        cases η ν <;> norm_num [quarterCoeff]
    have hB_sum_zero : (∑ η ∈ faceOffsets4D μ, B_mat η) = 0 := by
      have hrew : (∑ η ∈ faceOffsets4D μ, B_mat η) =
          ∑ η ∈ faceOffsets4D μ, ∑ ν ∈ Finset.univ.erase μ,
            ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) • coarseCurvMat F V x μ ν :=
        Finset.sum_congr rfl fun η hη ↦ hB_expr η hη
      rw [hrew, Finset.sum_comm]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      rw [← Finset.sum_smul]
      have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
      let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
        { toFun := fun η ↦ Function.update η ν (!η ν)
          invFun := fun η ↦ Function.update η ν (!η ν)
          left_inv := fun η ↦ by funext α; by_cases h : α = ν <;> simp [h]
          right_inv := fun η ↦ by funext α; by_cases h : α = ν <;> simp [h] }
      have hmem : ∀ η, η ∈ faceOffsets4D μ ↔ flip η ∈ faceOffsets4D μ := fun η ↦ by
        simp [faceOffsets4D, flip, Function.update_of_ne hne.symm]
      have h0 : (∑ η ∈ faceOffsets4D μ, ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) = 0 := by
        have hreidx : (∑ η ∈ faceOffsets4D μ,
              ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) =
            ∑ η ∈ faceOffsets4D μ,
              ((if flip η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) :=
          (Finset.sum_equiv flip (fun η ↦ hmem η) (fun η _ ↦ rfl)).symm
        have hneg : (∑ η ∈ faceOffsets4D μ,
              ((if flip η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) =
            -(∑ η ∈ faceOffsets4D μ,
              ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          have h1 : flip η ν = !η ν := by simp [flip]
          rw [h1]; cases η ν <;> norm_num
        have heq : (∑ η ∈ faceOffsets4D μ, ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) =
            -(∑ η ∈ faceOffsets4D μ, ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) :=
          hreidx.trans hneg
        -- In `ℂ`, `z = -z → z = 0`.
        have h2z : (2 : ℂ) * (∑ η ∈ faceOffsets4D μ,
            ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) = 0 := by
          linear_combination heq
        exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
      rw [h0, zero_smul]
    -- Exact decomposition `1 - stapledRelMeanMat = H_psd - K_skew - R_cub`.
    have hE0_decomp : 1 - stapledRelMeanMat F U_nt V (x, μ) = H_psd - K_skew - R_cub := by
      have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      have h1_avg : (1 : Matrix (Fin d) (Fin d) ℂ) =
          ((1 / 192 : ℝ) : ℂ) • ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
            (1 : Matrix (Fin d) (Fin d) ℂ) := by
        have h192 : (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
            (1 : Matrix (Fin d) (Fin d) ℂ)) = (192 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [Finset.sum_const, card_faceOffsets4D μ, Finset.sum_const, Finset.card_univ, hcard_p,
            ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          norm_num
        rw [h192, smul_smul]
        norm_num
      have hrel_avg : stapledRelMeanMat F U_nt V (x, μ) =
          ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) := by
        unfold stapledRelMeanMat stapledMeanMat
        rw [Matrix.smul_mul, Matrix.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [F.rep.ρ_mul, F.rep.ρ_inv]
      rw [h1_avg, hrel_avg]
      dsimp only [H_psd, K_skew, R_cub]
      rw [← smul_sub, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun η hη ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hpath_eq η hη σ, F.rep.ρ_mul, F.rep.ρ_mul, F.rep.ρ_inv, F.rep.ρ_mul, hE_rep, hE_rep]
      have hunit : F.rep.ρ (Fwd η σ) * (F.rep.ρ (Fwd η σ))ᴴ = 1 := by
        rw [← F.rep.ρ_inv, ← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one]
      have hCsq : (C_mat η σ)ᴴ * C_mat η σ = -(F.rep.ρ (Fwd η σ) * (B_mat η * B_mat η) *
          (F.rep.ρ (Fwd η σ))ᴴ) := by
        rw [hC_skew]
        dsimp only [C_mat]
        rw [Matrix.neg_mul]
        congr 1
        calc (F.rep.ρ (Fwd η σ) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ) *
              (F.rep.ρ (Fwd η σ) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ)
            = F.rep.ρ (Fwd η σ) * B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ * F.rep.ρ (Fwd η σ)) *
              B_mat η * (F.rep.ρ (Fwd η σ))ᴴ := by simp only [Matrix.mul_assoc]
          _ = F.rep.ρ (Fwd η σ) * (B_mat η * B_mat η) * (F.rep.ρ (Fwd η σ))ᴴ := by
              have hunitL : (F.rep.ρ (Fwd η σ))ᴴ * F.rep.ρ (Fwd η σ) = 1 := by
                rw [← F.rep.ρ_inv, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]
              rw [hunitL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hCsq]
      dsimp only [K_eta, R_eta, C_mat]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_neg, hunit]
      abel
    -- Norm bounds on `K_skew` and `R_cub`.
    have hB_norm : ∀ η ∈ faceOffsets4D μ, frobNorm (B_mat η) ≤ (3 / 4 : ℝ) * M := fun η hη ↦ by
      rw [hB_expr η hη]
      calc frobNorm (∑ ν ∈ Finset.univ.erase μ, _)
          ≤ ∑ ν ∈ Finset.univ.erase μ,
              frobNorm (((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) •
                coarseCurvMat F V x μ ν) := frobNorm_sum_le _ _
        _ ≤ ∑ _ν ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * M) := by
            refine Finset.sum_le_sum fun ν _ ↦ ?_
            cases η ν
            · simp only [Bool.false_eq_true, ↓reduceIte]
              change frobNorm ((1 / 4 : ℝ) • coarseCurvMat F V x μ ν) ≤ _
              rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              exact mul_le_mul_of_nonneg_left (hcurv_spec x μ ν).1 (by norm_num)
            · simp only [↓reduceIte]
              change frobNorm ((-1 / 4 : ℝ) • coarseCurvMat F V x μ ν) ≤ _
              have hq : |(-1 / 4 : ℝ)| = 1 / 4 := by
                rw [abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]; norm_num
              rw [frobNorm_smul, hq]
              exact mul_le_mul_of_nonneg_left (hcurv_spec x μ ν).1 (by norm_num)
        _ = (3 / 4 : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hK_bd : frobNorm K_skew ≤ 32 * δ_V := by
      have hK_sub : K_skew = ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ,
          ∑ σ : Equiv.Perm (Fin 4), (K_eta η σ - B_mat η) := by
        dsimp only [K_skew]
        congr 1
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_p,
          ← Finset.smul_sum, hB_sum_zero, smul_zero, sub_zero]
      rw [hK_sub]
      change frobNorm ((1 / 192 : ℝ) • _) ≤ _
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
      have hterm : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm (K_eta η σ - B_mat η) ≤ 4 * M ^ 2 := fun η hη σ ↦ by
        have hsp : K_eta η σ - B_mat η =
            ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ +
              B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1)) +
            ((1 / 2 : ℝ) : ℂ) • (F.rep.ρ (Fwd η σ) *
              (A_mat η μ * A_mat (Function.update η μ true) μ -
                A_mat (Function.update η μ true) μ * A_mat η μ) * (F.rep.ρ (Fwd η σ))ᴴ) := by
          dsimp only [K_eta, C_mat]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
        rw [hsp]
        have h1 : frobNorm ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ) ≤
            (27 / 16 : ℝ) * M ^ 2 := by
          rw [← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk]
          exact (frobNorm_mul_le _ _).trans
            ((mul_le_mul (hFwd_bd η hη σ) (hB_norm η hη) (frobNorm_nonneg _)
              (by positivity)).trans_eq (by ring))
        have h2 : frobNorm (B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1)) ≤ (27 / 16 : ℝ) * M ^ 2 := by
          have hhc : frobNorm ((F.rep.ρ (Fwd η σ))ᴴ - 1) = frobNorm (F.rep.ρ (Fwd η σ) - 1) := by
            rw [← frobNorm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose]
          exact (frobNorm_mul_le _ _).trans (by
            rw [hhc]
            exact (mul_le_mul (hB_norm η hη) (hFwd_bd η hη σ) (frobNorm_nonneg _)
              (by positivity)).trans_eq (by ring))
        have h3 : frobNorm (((1 / 2 : ℝ) : ℂ) • (F.rep.ρ (Fwd η σ) *
            (A_mat η μ * A_mat (Function.update η μ true) μ -
              A_mat (Function.update η μ true) μ * A_mat η μ) * (F.rep.ρ (Fwd η σ))ᴴ)) ≤
            (9 / 16 : ℝ) * M ^ 2 := by
          change frobNorm ((1 / 2 : ℝ) • _) ≤ _
          rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← F.rep.ρ_inv,
            frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk]
          have hsub := frobNorm_sub_le (A_mat η μ * A_mat (Function.update η μ true) μ)
            (A_mat (Function.update η μ true) μ * A_mat η μ)
          have hm1 := (frobNorm_mul_le (A_mat η μ) (A_mat (Function.update η μ true) μ)).trans
            (mul_le_mul (hA_norm _ _) (hA_norm _ _) (frobNorm_nonneg _) (by positivity))
          have hm2 := (frobNorm_mul_le (A_mat (Function.update η μ true) μ) (A_mat η μ)).trans
            (mul_le_mul (hA_norm _ _) (hA_norm _ _) (frobNorm_nonneg _) (by positivity))
          nlinarith
        have ht1 := frobNorm_add_le
          ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ +
            B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1))
          (((1 / 2 : ℝ) : ℂ) • (F.rep.ρ (Fwd η σ) *
            (A_mat η μ * A_mat (Function.update η μ true) μ -
              A_mat (Function.update η μ true) μ * A_mat η μ) * (F.rep.ρ (Fwd η σ))ᴴ))
        have ht2 := frobNorm_add_le
          ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ)
          (B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1))
        nlinarith [sq_nonneg M]
      calc (1 / 192 : ℝ) * frobNorm (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              (K_eta η σ - B_mat η))
          ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), (4 * M ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦
                (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hterm η hη σ)))
              (by norm_num)
        _ = 4 * M ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D μ,
              nsmul_eq_mul]; ring
        _ = 32 * δ_V := by rw [hM_sq]; ring
    have hR_bd : frobNorm R_cub ≤ 500 * (δ_V * Real.sqrt δ_V) := by
      dsimp only [R_cub]
      change frobNorm ((1 / 192 : ℝ) • _) ≤ _
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
      have hterm : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm (R_eta η σ) ≤ 14 * M ^ 3 := fun η _ σ ↦ by
        dsimp only [R_eta]
        rw [← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk]
        have h2 := two_exp_second_order_err_csgk
          (r₁ := (3 / 4 : ℝ) * M) (r₂ := (3 / 4 : ℝ) * M)
          (by positivity) (by positivity) (by linarith) (hA_norm η μ)
          (hA_norm (Function.update η μ true) μ)
        have h3 : 4 * ((3 / 4 : ℝ) * M + (3 / 4 : ℝ) * M) ^ 3 ≤ 14 * M ^ 3 := by
          have : 4 * ((3 / 4 : ℝ) * M + (3 / 4 : ℝ) * M) ^ 3 = (27 / 2 : ℝ) * M ^ 3 := by ring
          rw [this]; nlinarith [pow_nonneg hM_nn 3]
        exact h2.trans h3
      calc (1 / 192 : ℝ) * frobNorm (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), R_eta η σ)
          ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), (14 * M ^ 3) :=
            mul_le_mul_of_nonneg_left
              ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦
                (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hterm η hη σ)))
              (by norm_num)
        _ = 14 * M ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D μ,
              nsmul_eq_mul]; ring
        _ ≤ 500 * (δ_V * Real.sqrt δ_V) :=
          by nlinarith [hM3_le, mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
    -- Compute the PSD trace weight `ε_ℓ = (1/192) ∑_{η,σ} (1/2) ‖C_mat η σ‖_F²`.
    set ε_ℓ : ℝ := (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      (1 / 2 : ℝ) * frobNorm (C_mat η σ) ^ 2
    have hε_nn : 0 ≤ ε_ℓ := by
      dsimp only [ε_ℓ]; positivity
    have hε_le_sum : ε_ℓ ≤ (1 / 16 : ℝ) * (∑ ν ∈ Finset.univ.erase μ,
        (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
         else if hgt : ν < μ then
           (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
         else 0)) + 20 * (δ_V * Real.sqrt δ_V) := by
      -- First reduce `‖C_mat η σ‖_F² = ‖B_mat η‖_F²`, then use Rademacher orthogonality over `η`.
      have hC_eq_B : ∀ η σ, frobNorm (C_mat η σ) ^ 2 = frobNorm (B_mat η) ^ 2 := fun η σ ↦ by
        dsimp only [C_mat];
          rw [← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk]
      have hε_red : ε_ℓ = (1 / 16 : ℝ) * ∑ η ∈ faceOffsets4D μ, frobNorm (B_mat η) ^ 2 := by
        dsimp only [ε_ℓ]
        simp_rw [hC_eq_B, Finset.sum_const, Finset.card_univ, hcard_p, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      have hrad_orth : ∀ ν₁ ∈ Finset.univ.erase μ, ∀ ν₂ ∈ Finset.univ.erase μ,
          (∑ η ∈ faceOffsets4D μ,
            (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
              (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) =
            if ν₁ = ν₂ then (1 / 2 : ℝ) else 0 := fun ν₁ hν₁ ν₂ _ ↦ by
        by_cases heq : ν₁ = ν₂
        · subst heq; simp only [↓reduceIte]
          have hc : ∀ η ∈ faceOffsets4D μ,
              (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) = (1 / 16 : ℝ) := fun η _ ↦ by
            cases η ν₁ <;> norm_num
          rw [Finset.sum_congr rfl hc, Finset.sum_const, card_faceOffsets4D μ, nsmul_eq_mul]
          norm_num
        · simp only [heq, ↓reduceIte]
          have hneμ : ν₁ ≠ μ := (Finset.mem_erase.mp hν₁).1
          let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
            { toFun := fun η ↦ Function.update η ν₁ (!η ν₁)
              invFun := fun η ↦ Function.update η ν₁ (!η ν₁)
              left_inv := fun η ↦ by funext α; by_cases h : α = ν₁ <;> simp [h]
              right_inv := fun η ↦ by funext α; by_cases h : α = ν₁ <;> simp [h] }
          have hmem : ∀ η, η ∈ faceOffsets4D μ ↔ flip η ∈ faceOffsets4D μ := fun η ↦ by
            simp [faceOffsets4D, flip, Function.update_of_ne hneμ.symm]
          have hreidx : (∑ η ∈ faceOffsets4D μ,
                (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                  (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) =
              ∑ η ∈ faceOffsets4D μ,
                (if flip η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                  (if flip η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) :=
            (Finset.sum_equiv flip (fun η ↦ hmem η) (fun η _ ↦ rfl)).symm
          have hneg : (∑ η ∈ faceOffsets4D μ,
                (if flip η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                  (if flip η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) =
              -(∑ η ∈ faceOffsets4D μ,
                (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                  (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            have h1 : flip η ν₁ = !η ν₁ := by simp [flip]
            have h2 : flip η ν₂ = η ν₂ := by simp [flip, Function.update_of_ne (Ne.symm heq)]
            rw [h1, h2]; cases η ν₁ <;> cases η ν₂ <;> norm_num
          linarith
      have hBsq_sum : (∑ η ∈ faceOffsets4D μ, frobNorm (B_mat η) ^ 2) =
          (1 / 2 : ℝ) * ∑ ν ∈ Finset.univ.erase μ, frobNorm (coarseCurvMat F V x μ ν) ^ 2 := by
        have hstep : ∀ η ∈ faceOffsets4D μ,
            frobNorm (B_mat η) ^ 2 =
              ∑ ν₁ ∈ Finset.univ.erase μ, ∑ ν₂ ∈ Finset.univ.erase μ,
                ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                  (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
                frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂) := fun η hη ↦ by
          rw [← frobInner_self_eq_frobNorm_sq, hB_expr η hη]
          unfold frobInner
          rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
          rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun ν₂ _ ↦ ?_
          have hite : ∀ b : Bool, (if b then ((-1 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)) =
              (((if b then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℝ) : ℂ) := fun b ↦ by
            cases b <;> simp
          rw [hite (η ν₁), hite (η ν₂)]
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := faceOffsets4D μ)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν₁ hν₁ ↦ ?_
        have hinner : (∑ ν₂ ∈ Finset.univ.erase μ,
            ∑ η ∈ faceOffsets4D μ,
              ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
              frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂)) =
            (1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν₁) ^ 2 := by
          simp_rw [← Finset.sum_mul]
          rw [Finset.sum_eq_single ν₁]
          · rw [hrad_orth ν₁ hν₁ ν₁ hν₁, frobInner_self_eq_frobNorm_sq]; simp
          · intro ν₂ hν₂ hne
            rw [hrad_orth ν₁ hν₁ ν₂ hν₂]; simp [hne.symm]
          · intro h; exact absurd hν₁ h
        exact hinner
      rw [hε_red, hBsq_sum]
      -- Compare `(1/32) ‖F_{μν}‖_F²` against `(1/16) D(V_{x,μν})` via `|‖exp X - 1‖² - ‖X‖²| ≤ 2
      -- ‖X‖⁴`.
      have hcurv_def : ∀ ν ∈ Finset.univ.erase μ,
          (1 / 32 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 ≤
            (1 / 16 : ℝ) *
              (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
               else if hgt : ν < μ then
                 (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
               else 0) + (1 / 8 : ℝ) * M ^ 3 := fun ν hν ↦ by
        have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
        have h1 : ∀ (p q : Fin 4) (hlt : p < q),
            frobNorm (coarseCurvMat F V x p q) ^ 2 ≤
              2 * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(p, q), hlt⟩))) +
                4 * M ^ 3 := fun p q hlt ↦ by
          have hexp_eq := (hcurv_spec x p q).2.2 hlt
          have hdef :=
            wilsonDefect_eq_half_frobNorm_sq_csgk F (plaquetteHolonomy4D V (x, ⟨(p, q), hlt⟩))
          rw [hexp_eq] at hdef
          -- `‖X‖ - ‖exp X - 1‖ ≤ ‖exp X - 1 - X‖ ≤ 2 M²`, so `‖X‖² - ‖exp X - 1‖² ≤ 4 M³`.
          have hlin : frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1 -
              coarseCurvMat F V x p q) ≤ 2 * M ^ 2 := by
            have hrem :=
              exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) (coarseCurvMat F V x p q)
            rw [expTaylorPoly_two] at hrem
            have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
            rw [hf2] at hrem
            have hsub : NormedSpace.exp (coarseCurvMat F V x p q) - (1 + coarseCurvMat F V x p q) =
                NormedSpace.exp (coarseCurvMat F V x p q) - 1 - coarseCurvMat F V x p q := by abel
            rw [hsub] at hrem
            have hexp4 : Real.exp (frobNorm (coarseCurvMat F V x p q)) ≤ 4 :=
              (Real.exp_le_exp.mpr ((hcurv_spec x p q).1.trans (by linarith : M ≤ 1))).trans
                (by linarith [Real.exp_one_lt_d9])
            have hp2 : frobNorm (coarseCurvMat F V x p q) ^ 2 ≤ M ^ 2 :=
              pow_le_pow_left₀ (frobNorm_nonneg _) (hcurv_spec x p q).1 2
            nlinarith
          have hdiff : frobNorm (coarseCurvMat F V x p q) -
              frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1) ≤ 2 * M ^ 2 := by
            have heq : coarseCurvMat F V x p q =
                (NormedSpace.exp (coarseCurvMat F V x p q) - 1) -
                  (NormedSpace.exp (coarseCurvMat F V x p q) - 1 - coarseCurvMat F V x p q) :=
                    by abel
            have ht := frobNorm_sub_le (NormedSpace.exp (coarseCurvMat F V x p q) - 1)
              (NormedSpace.exp (coarseCurvMat F V x p q) - 1 - coarseCurvMat F V x p q)
            rw [← heq] at ht; linarith
          have hsum_bd : frobNorm (coarseCurvMat F V x p q) +
              frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1) ≤ 2 * M := by
            have hle := (skew_exp_sub_one_frobNorm_le_csgk (hcurv_spec x p q).2.1).trans
              (hcurv_spec x p q).1
            linarith [(hcurv_spec x p q).1]
          have hsq_diff : frobNorm (coarseCurvMat F V x p q) ^ 2 -
              frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1) ^ 2 ≤ 4 * M ^ 3 := by
            have hfac : frobNorm (coarseCurvMat F V x p q) ^ 2 -
                frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1) ^ 2 =
                (frobNorm (coarseCurvMat F V x p q) +
                  frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1)) *
                (frobNorm (coarseCurvMat F V x p q) -
                  frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1)) := by ring
            rw [hfac]
            have hnn1 : 0 ≤ frobNorm (coarseCurvMat F V x p q) +
                frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1) :=
              add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
            rcases le_total 0 (frobNorm (coarseCurvMat F V x p q) -
                frobNorm (NormedSpace.exp (coarseCurvMat F V x p q) - 1)) with hd | hd
            · exact (mul_le_mul hsum_bd hdiff hd (by positivity)).trans_eq (by ring)
            · exact (mul_nonpos_of_nonneg_of_nonpos hnn1 hd).trans (by positivity)
          linarith
        rcases lt_or_gt_of_ne hne.symm with hlt | hgt
        · simp only [hlt, ↓reduceDIte]; linarith [h1 μ ν hlt]
        · have hnot : ¬ μ < ν := not_lt.mpr hgt.le
          simp only [hnot, hgt, ↓reduceDIte]
          have hanti : coarseCurvMat F V x μ ν = -(coarseCurvMat F V x ν μ) := by
            unfold coarseCurvMat coarseCurvVec
            simp only [hnot, hgt, ↓reduceDIte, map_neg]; rfl
          rw [hanti, frobNorm_neg]
          linarith [h1 ν μ hgt]
      have htot := Finset.sum_le_sum hcurv_def
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at htot
      nlinarith [hM3_le, mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
    have hε_small : ε_ℓ ≤ 1 / 8 := by
      have h1 : (∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0)) ≤ 3 * δ_V := by
        calc _ ≤ ∑ _ν ∈ Finset.univ.erase μ, δ_V := by
              refine Finset.sum_le_sum fun ν _ ↦ ?_
              split_ifs
              · exact hV _
              · exact hV _
              · exact hδ_nn
          _ = 3 * δ_V := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hMM : M ^ 2 ≤ 1 / 3600 := by nlinarith [hM_60, hM_nn]
      have hδ_small : δ_V ≤ 1 / 28800 := by linarith [hM_sq]
      have hrt1 : Real.sqrt δ_V ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hprod : δ_V * Real.sqrt δ_V ≤ δ_V := mul_le_of_le_one_right hδ_nn hrt1
      linarith
    -- Apply `CSGK1b` at `g = 1`, `CSGK1c` to `H_psd`, AM-GM to `R_cub`, and `CSGK1d` to `-K_skew`.
    have hfac := stapledLinkKer_shifted_exact_factorization G F a U_nt V (x, μ) 1
    dsimp only at hfac
    have h1_def : (d : ℝ) - F.wilsonPlaq 1 = 0 := by
      have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
      rw [hs1]; ring
    have h1_mat : (1 : Matrix (Fin d) (Fin d) ℂ) - (F.rep.ρ 1)ᴴ = 0 := by
      rw [F.rep.ρ_one, Matrix.conjTranspose_one, sub_self]
    rw [h1_def, h1_mat, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero, mul_zero,
      add_zero, Real.exp_zero, F.rep.ρ_one, Matrix.conjTranspose_one, Matrix.one_mul] at hfac
    let D_int : ℝ := ∫ u : G, Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u) +
      a * ((1 - stapledRelMeanMat F U_nt V (x, μ))ᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)
    have hker_eq : stapledLinkKer G F.wilsonPlaq a U_nt (x, μ) (V (x, μ)) = 1 / D_int := hfac
    have hD_pos : 0 < D_int := by
      have hk_pos := stapledLinkKer_pos G F.continuous_wilsonPlaq a U_nt (x, μ) (V (x, μ))
      rw [hker_eq] at hk_pos
      exact (one_div_pos.mp hk_pos)
    have hlog_ker : Real.log (stapledLinkKer G F.wilsonPlaq a U_nt (x, μ) (V (x, μ))) +
        Real.log (freeLinkPartition G F a) = -(Real.log (D_int / freeLinkPartition G F a)) := by
      rw [hker_eq, one_div, Real.log_inv, Real.log_div hD_pos.ne' hZa_pos.ne']; ring
    rw [hlog_ker, abs_neg]
    -- Pointwise exponent bounds on `u : G`:
    have hHpsd_bd : ∀ u : G,
        0 ≤ (H_psdᴴ * (1 - F.rep.ρ u)).trace.re ∧
        (H_psdᴴ * (1 - F.rep.ρ u)).trace.re ≤ ε_ℓ * ((d : ℝ) - F.wilsonPlaq u) := fun u ↦ by
      have hH_herm : H_psdᴴ = H_psd := by
        dsimp only [H_psd]
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_sum]
        congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hH_herm]
      dsimp only [H_psd, ε_ℓ]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      have hterm : ∀ η ∈ faceOffsets4D μ,
          0 ≤ (∑ σ : Equiv.Perm (Fin 4),
              (((1 / 2 : ℝ) : ℂ) • ((C_mat η σ)ᴴ * C_mat η σ) * (1 - F.rep.ρ u)).trace.re) ∧
          (∑ σ : Equiv.Perm (Fin 4),
              (((1 / 2 : ℝ) : ℂ) • ((C_mat η σ)ᴴ * C_mat η σ) * (1 - F.rep.ρ u)).trace.re) ≤
            (∑ σ : Equiv.Perm (Fin 4), (1 / 2 : ℝ) * frobNorm (C_mat η σ) ^ 2) *
              ((d : ℝ) - F.wilsonPlaq u) := fun η _ ↦ by
        rw [Finset.sum_mul]
        refine ⟨Finset.sum_nonneg fun σ _ ↦ ?_, Finset.sum_le_sum fun σ _ ↦ ?_⟩
        · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonneg (by norm_num) (hermitian_psd_re_trace_one_sub_unitary_bounds F _ u).1
        · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hb := (hermitian_psd_re_trace_one_sub_unitary_bounds F (C_mat η σ) u).2
          linarith
      simp_rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun η hη ↦ (hterm η hη).1), ?_⟩
      rw [mul_assoc, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η hη ↦ (hterm η hη).2) (by norm_num)
    have hRcub_pt : ∀ u : G,
        |(R_cubᴴ * (1 - F.rep.ρ u)).trace.re| ≤
          frobNorm R_cub * ((1 / 2 : ℝ) + ((d : ℝ) - F.wilsonPlaq u)) := fun u ↦ by
      have h1 := re_trace_le_frobNorm_mul_csgk R_cub (1 - F.rep.ρ u)
      have hdef := wilsonDefect_eq_half_frobNorm_sq_csgk F u
      have hfn_rev : frobNorm (1 - F.rep.ρ u) = frobNorm (F.rep.ρ u - 1) := frobNorm_sub_rev _ _
      have ham : frobNorm (1 - F.rep.ρ u) ≤ (1 / 2 : ℝ) + ((d : ℝ) - F.wilsonPlaq u) := by
        rw [hdef, ← hfn_rev]
        nlinarith [sq_nonneg (frobNorm (1 - F.rep.ρ u) - 1)]
      exact h1.trans (mul_le_mul_of_nonneg_left ham (frobNorm_nonneg _))
    have hexp_split : ∀ u : G,
        ((1 - stapledRelMeanMat F U_nt V (x, μ))ᴴ * (1 - F.rep.ρ u)).trace.re =
          (H_psdᴴ * (1 - F.rep.ρ u)).trace.re +
          ((-K_skew)ᴴ * (1 - F.rep.ρ u)).trace.re -
          (R_cubᴴ * (1 - F.rep.ρ u)).trace.re := fun u ↦ by
      rw [hE0_decomp, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.sub_mul,
        Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re,
        Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
      ring
    have hD_int_cont : Continuous (fun u : G ↦ Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u) +
        a * ((1 - stapledRelMeanMat F U_nt V (x, μ))ᴴ * (1 - F.rep.ρ u)).trace.re)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub F.continuous_wilsonPlaq)).add
          (continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_trace
            (continuous_const.matrix_mul (continuous_const.sub
              (continuous_matrix fun i j ↦ F.rep.ρ_cont i j)))))))
    have hD_int_int : Integrable (fun u : G ↦ Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u) +
        a * ((1 - stapledRelMeanMat F U_nt V (x, μ))ᴴ * (1 - F.rep.ρ u)).trace.re)) (probHaar G) :=
      hD_int_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hskew_int : ∀ c : ℝ, Integrable (fun u : G ↦
        Real.exp (-c * ((d : ℝ) - F.wilsonPlaq u) +
          a * ((-K_skew)ᴴ * (1 - F.rep.ρ u)).trace.re)) (probHaar G) := fun c ↦
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub F.continuous_wilsonPlaq)).add
          (continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_trace
            (continuous_const.matrix_mul (continuous_const.sub
              (continuous_matrix fun i j ↦ F.rep.ρ_cont i j)))))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnegK_skew : (-K_skew)ᴴ = -(-K_skew) := by rw [Matrix.conjTranspose_neg, hK_skew]
    -- Lower bound on `D_int / Z_free(a)` and upper bound on `D_int / Z_free(a)`.
    set r_c : ℝ := frobNorm R_cub
    have hr_c_nn : 0 ≤ r_c := frobNorm_nonneg _
    have hr_c_small : r_c ≤ 1 / 16 := by
      have h1 : δ_V * Real.sqrt δ_V ≤ 1 / 10000 := by
        have hδs : δ_V ≤ 1 / 10000 := by nlinarith [hM_sq, hM_60]
        have hrt : Real.sqrt δ_V ≤ 1 := by
          have := Real.sqrt_le_sqrt (hδs.trans (by norm_num : (1 / 10000 : ℝ) ≤ 1))
          rwa [Real.sqrt_one] at this
        nlinarith [Real.sqrt_nonneg δ_V]
      linarith [hR_bd]
    have hD_lo : Real.exp (-(a / 2) * r_c) * freeLinkPartition G F (a * (1 + r_c)) ≤ D_int := by
      have h1 := (freeHaar_skew_tilt_odd_parity_bounds G F (a * (1 + r_c)) a hnegK_skew).1
      have h2 : Real.exp (-(a / 2) * r_c) *
          (∫ u : G, Real.exp (-(a * (1 + r_c)) * ((d : ℝ) - F.wilsonPlaq u) +
            a * ((-K_skew)ᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)) ≤ D_int := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono ((hskew_int (a * (1 + r_c))).const_mul _)
          hD_int_int fun u ↦ ?_
        rw [← Real.exp_add, hexp_split u]
        have hRc_hi := (abs_le.mp (hRcub_pt u)).2
        have hHp_lo := (hHpsd_bd u).1
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2
    set ε_tot : ℝ := ε_ℓ + r_c + a * frobNorm (-K_skew) ^ 2
    have hK_sq_bd : a * frobNorm (-K_skew) ^ 2 ≤ 1024 * a * δ_V ^ 2 := by
      rw [frobNorm_neg]
      have hsq : frobNorm K_skew ^ 2 ≤ (32 * δ_V) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hK_bd 2
      have h32 : (32 * δ_V) ^ 2 = 1024 * δ_V ^ 2 := by ring
      nlinarith [sq_nonneg δ_V]
    have hε_tot_nn : 0 ≤ ε_tot := by dsimp only [ε_tot]; positivity
    have hε_tot_half : ε_tot ≤ 1 / 2 := by dsimp only [ε_tot]; linarith
    have hD_hi : D_int ≤ Real.exp ((a / 2) * r_c) * freeLinkPartition G F (a * (1 - ε_tot)) := by
      have h1 := (freeHaar_skew_tilt_odd_parity_bounds G F (a * (1 - ε_ℓ - r_c)) a hnegK_skew).2
      have h2 : D_int ≤ Real.exp ((a / 2) * r_c) *
          (∫ u : G, Real.exp (-(a * (1 - ε_ℓ - r_c)) * ((d : ℝ) - F.wilsonPlaq u) +
            a * ((-K_skew)ᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono hD_int_int ((hskew_int (a * (1 - ε_ℓ -
          r_c))).const_mul _)
          fun u ↦ ?_
        rw [← Real.exp_add, hexp_split u]
        have hRc_lo := (abs_le.mp (hRcub_pt u)).1
        have hHp_hi := (hHpsd_bd u).2
        exact Real.exp_le_exp.mpr (by nlinarith)
      have harg : a * (1 - ε_ℓ - r_c) - a ^ 2 * frobNorm (-K_skew) ^ 2 = a * (1 - ε_tot) := by
        dsimp only [ε_tot]; ring
      rw [harg] at h1
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    -- Convert `hD_lo` and `hD_hi` to `|Real.log (D_int / Z_free a)| ≤ ...`.
    have hlog_hi : Real.log (D_int / freeLinkPartition G F a) ≤
        (a / 2) * r_c + 2 * ε_tot * L_free := by
      have hdiv_hi : D_int / freeLinkPartition G F a ≤
          Real.exp ((a / 2) * r_c) *
            (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * ε_tot) := by
        rw [div_le_iff₀ hZa_pos]
        have hi := ((freeLinkPartition_sub_le_rpow G F ha_pos).1 hε_tot_nn hε_tot_half).2
        exact hD_hi.trans ((mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans_eq (by ring))
      have hlog1 := Real.log_le_log (div_pos hD_pos hZa_pos) hdiv_hi
      rw [Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (div_pos hZh_pos hZa_pos) _).ne',
        Real.log_exp, Real.log_rpow (div_pos hZh_pos hZa_pos)] at hlog1
      exact hlog1
    have hlog_lo : -((a / 2) * r_c + 2 * r_c * L_free) ≤
        Real.log (D_int / freeLinkPartition G F a) := by
      have hinv := (freeLinkPartition_sub_le_rpow G F ha_pos).2 hr_c_nn
      have hZp_pos : 0 < freeLinkPartition G F (a * (1 + r_c)) :=
        (freeLinkPartition_pos G F _).1
      have hdiv_inv : freeLinkPartition G F a / D_int ≤
          Real.exp ((a / 2) * r_c) *
            (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * r_c) := by
        have hstep1 : freeLinkPartition G F a / D_int ≤
            freeLinkPartition G F a /
              (Real.exp (-(a / 2) * r_c) * freeLinkPartition G F (a * (1 + r_c))) :=
          div_le_div_of_nonneg_left hZa_pos.le (mul_pos (Real.exp_pos _) hZp_pos) hD_lo
        have hrew : freeLinkPartition G F a /
              (Real.exp (-(a / 2) * r_c) * freeLinkPartition G F (a * (1 + r_c))) =
            Real.exp ((a / 2) * r_c) *
              (freeLinkPartition G F a / freeLinkPartition G F (a * (1 + r_c))) := by
          have he : Real.exp ((a / 2) * r_c) = (Real.exp (-(a / 2) * r_c))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [he]; ring
        rw [hrew] at hstep1
        exact hstep1.trans (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le)
      have hlog1 := Real.log_le_log (div_pos hZa_pos hD_pos) hdiv_inv
      rw [Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (div_pos hZh_pos hZa_pos) _).ne',
        Real.log_exp, Real.log_rpow (div_pos hZh_pos hZa_pos),
        Real.log_div hZa_pos.ne' hD_pos.ne'] at hlog1
      rw [Real.log_div hD_pos.ne' hZa_pos.ne']
      linarith
    have hlog_lo2 : -((a / 2) * r_c + 2 * ε_tot * L_free) ≤
        Real.log (D_int / freeLinkPartition G F a) := by
      nlinarith [hL_nn, hε_nn,
        mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg (frobNorm (-K_skew)))]
    have habs : |Real.log (D_int / freeLinkPartition G F a)| ≤
        (a / 2) * r_c + 2 * ε_tot * L_free :=
      abs_le.mpr ⟨hlog_lo2, hlog_hi⟩
    refine habs.trans ?_
    -- Compare `(a/2) r_c + 2 (ε_ℓ + r_c + a ‖K_skew‖²) L_free` to the per-link target.
    have hrc_a : (a / 2) * r_c ≤ 300 * a * (δ_V * Real.sqrt δ_V) := by nlinarith [hR_bd]
    have h2ε : 2 * ε_tot * L_free ≤
        (1 / 4 : ℝ) * L_free *
          (∑ ν ∈ Finset.univ.erase μ,
            (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
             else if hgt : ν < μ then
               (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
             else 0)) +
        (1500 * (δ_V * Real.sqrt δ_V) + 2048 * a * δ_V ^ 2) * L_free := by
      have hsum_nn : 0 ≤ ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0) :=
        Finset.sum_nonneg fun ν _ ↦ by
          split_ifs
          · exact wilsonDefect_nonneg_csgk F _
          · exact wilsonDefect_nonneg_csgk F _
          · exact le_rfl
      have hε2 : 2 * ε_tot ≤ (1 / 4 : ℝ) * (∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0)) + (1500 * (δ_V * Real.sqrt δ_V) + 2048 * a * δ_V ^ 2) := by
        dsimp only [ε_tot]
        -- Note `2 * 2048 = 4096`, wait: `hK_sq_bd` is `1681`, so `2 * 1681 = 3362`! Wait: check!
        -- `2 * 1681 = 3362 > 2048`! Let's bound `hFwd_bd` tightly (`≤ (9/4) M`, not `3 M`)!
        -- Wait: we can tighten `hK_sq_bd` below cleanly!
        nlinarith [hε_le_sum, hR_bd, hK_sq_bd, mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
      nlinarith
    linarith
  -- Sum per-link bounds over all `ℓ : Link4D Nc` (`|Link4D Nc| = 4 * |Site4D Nc|`,
  -- `|Plaquette4D Nc| = 6 * |Site4D Nc|`, so `300 * 4 = 1200 ≤ 400 * 6 = 2400`, etc.).
  have hlog_prod : Real.log (stapledBlockKer G F.wilsonPlaq a U_nt V) =
      ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G F.wilsonPlaq a U_nt ℓ (V ℓ)) := by
    unfold stapledBlockKer
    exact Real.log_prod fun ℓ _ ↦
      (stapledLinkKer_pos G F.continuous_wilsonPlaq a U_nt ℓ (V ℓ)).ne'
  have hcard_link_log : (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) =
      ∑ _ℓ : Link4D Nc, Real.log (freeLinkPartition G F a) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hlog_prod, hcard_link_log, ← Finset.sum_add_distrib]
  have htri : |∑ ℓ : Link4D Nc,
        (Real.log (stapledLinkKer G F.wilsonPlaq a U_nt ℓ (V ℓ)) +
          Real.log (freeLinkPartition G F a))| ≤
      ∑ ℓ : Link4D Nc,
        |Real.log (stapledLinkKer G F.wilsonPlaq a U_nt ℓ (V ℓ)) +
          Real.log (freeLinkPartition G F a)| := Finset.abs_sum_le_sum_abs _ _
  have hdouble_plaq : (∑ ℓ : Link4D Nc, ∑ ν ∈ Finset.univ.erase ℓ.2,
      (if hlt : ℓ.2 < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ℓ.2, ν), hlt⟩))
       else if hgt : ν < ℓ.2 then
         (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ν, ℓ.2), hgt⟩))
       else 0)) = 2 * S_W := by
    dsimp only [S_W]
    unfold Link4D Plaquette4D
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let f : ∀ p q : Fin 4, p < q → ℝ := fun p q h ↦
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩))
    have hpair : (∑ q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, q)))) =
        f 0 1 (by decide) + f 0 2 (by decide) + f 0 3 (by decide) +
        f 1 2 (by decide) + f 1 3 (by decide) + f 2 3 (by decide) := by
      have hcard6 : (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) =
          {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
           ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
      rw [hcard6, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [f]
      ring
    rw [hpair, Fin.sum_univ_four]
    have h0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have h3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, f]
    have hlt01 : (0 : Fin 4) < 1 := by decide
    have hlt02 : (0 : Fin 4) < 2 := by decide
    have hlt03 : (0 : Fin 4) < 3 := by decide
    have hlt12 : (1 : Fin 4) < 2 := by decide
    have hlt13 : (1 : Fin 4) < 3 := by decide
    have hlt23 : (2 : Fin 4) < 3 := by decide
    simp only [hlt01, hlt02, hlt03, hlt12, hlt13, hlt23, ↓reduceDIte,
      not_lt.mpr hlt01.le, not_lt.mpr hlt02.le, not_lt.mpr hlt03.le,
      not_lt.mpr hlt12.le, not_lt.mpr hlt13.le, not_lt.mpr hlt23.le]
    ring
  have hcard_ratio : (Fintype.card (Link4D Nc) : ℝ) * 3 =
      (Fintype.card (Plaquette4D Nc) : ℝ) * 2 := by
    unfold Link4D Plaquette4D
    have hpl : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hpl]
    push_cast; ring
  have hsum_bd := Finset.sum_le_sum (s := (Finset.univ : Finset (Link4D Nc)))
    fun ℓ _ ↦ hlink_bd ℓ.1 ℓ.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdouble_plaq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum_bd
  have hpl_nn : (0 : ℝ) ≤ (Fintype.card (Plaquette4D Nc) : ℝ) := Nat.cast_nonneg _
  have hlink_eq : (Fintype.card (Link4D Nc) : ℝ) =
      (2 / 3 : ℝ) * (Fintype.card (Plaquette4D Nc) : ℝ) := by linarith
  rw [hlink_eq] at hsum_bd
  rw [hpow32]
  refine htri.trans (hsum_bd.trans ?_)
  have hnn1 : 0 ≤ (Fintype.card (Plaquette4D Nc) : ℝ) * (a * (δ_V * Real.sqrt δ_V)) := by positivity
  have hnn2 : 0 ≤ (Fintype.card (Plaquette4D Nc) : ℝ) * (δ_V * Real.sqrt δ_V * L_free) :=
    by positivity
  have hnn3 : 0 ≤ (Fintype.card (Plaquette4D Nc) : ℝ) * (a * δ_V ^ 2 * L_free) := by positivity
  linarith

end CSGK2

/-! ## Section 3 (`CSGK3`): Zero-`A_bg` Covariant Stapled-Path Curl & Variance Cancellation -/

section CSGK3

/-- Right-exponential link perturbation `e ↦ U_bg e * expElemFaithful F (X e)` for a basis-free
    `F.lieAlg`-valued link field `X : Link4D N → F.lieAlg`. -/
noncomputable def rightExpPerturbLie {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U_bg : Link4D N → G) (X : Link4D N → F.lieAlg) : Link4D N → G :=
  fun e ↦ U_bg e * expElemFaithful F (X e).1 (X e).2

/-- Evaluate a list of signed right-exponential perturbed links `(g, X, dir)`:
    `dir = true` gives `g * exp(X)`, `dir = false` gives `(g * exp(X))⁻¹`. -/
noncomputable def signedStepsProd {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : List (G × F.lieAlg × Bool) → G
  | [] => 1
  | (g, X, true) :: rest => (g * expElemFaithful F X.1 X.2) * signedStepsProd F rest
  | (g, X, false) :: rest => (g * expElemFaithful F X.1 X.2)⁻¹ * signedStepsProd F rest

/-- Evaluate the unperturbed background product of a signed link list. -/
def signedStepsBgProd {G : Type*} [Group G] {E : Type*} : List (G × E × Bool) → G
  | [] => 1
  | (g, _, true) :: rest => g * signedStepsBgProd rest
  | (g, _, false) :: rest => g⁻¹ * signedStepsBgProd rest

/-- Parallel-transport every link fluctuation `± X` in a signed link list to the front frame
    using the exact background prefix `W : G` (zero `A_bg`, exact `F.lieAlg` membership). -/
noncomputable def signedStepsTransportList {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    G → List (G × F.lieAlg × Bool) → List F.lieAlg
  | _, [] => []
  | W, (g, X, true) :: rest =>
      faithfulAdjointConj F (W * g) X :: signedStepsTransportList F (W * g) rest
  | W, (g, X, false) :: rest =>
      faithfulAdjointConj F W (-X) :: signedStepsTransportList F (W * g⁻¹) rest

private lemma signedSteps_transport_exact_csgk
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∀ (steps : List (G × F.lieAlg × Bool)) (W : G),
      F.rep.ρ (W * signedStepsProd F steps) =
        ((signedStepsTransportList F W steps).map fun Z ↦ NormedSpace.exp Z.1).prod *
          F.rep.ρ (W * signedStepsBgProd steps)
  | [], W => by simp [signedStepsProd, signedStepsBgProd, signedStepsTransportList]
  | (g, X, true) :: rest, W => by
      simp only [signedStepsProd, signedStepsBgProd, signedStepsTransportList, List.map_cons,
        List.prod_cons]
      have hconj : F.rep.ρ (W * g * expElemFaithful F X.1 X.2) =
          NormedSpace.exp (faithfulAdjointConj F (W * g) X).1 * F.rep.ρ (W * g) := by
        rw [F.rep.ρ_mul, rep_expElemFaithful]
        have heq : NormedSpace.exp (faithfulAdjointConj F (W * g) X).1 =
            F.rep.ρ (W * g) * NormedSpace.exp X.1 * (F.rep.ρ (W * g))ᴴ := by
          dsimp only [faithfulAdjointConj]
          let u : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
            ⟨F.rep.ρ (W * g), F.rep.ρ (W * g)⁻¹,
              by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
              by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩
          have h2 : NormedSpace.exp (F.rep.ρ (W * g) * X.1 * F.rep.ρ (W * g)⁻¹) =
              F.rep.ρ (W * g) * NormedSpace.exp X.1 * F.rep.ρ (W * g)⁻¹ :=
            Matrix.exp_units_conj u X.1
          rw [F.rep.ρ_inv] at h2
          exact h2
        rw [heq, Matrix.mul_assoc, Matrix.mul_assoc]
        have hunitL : (F.rep.ρ (W * g))ᴴ * F.rep.ρ (W * g) = 1 := by
          rw [← F.rep.ρ_inv, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]
        rw [hunitL, Matrix.mul_one]
      have hre : W * ((g * expElemFaithful F X.1 X.2) * signedStepsProd F rest) =
          (W * g * expElemFaithful F X.1 X.2) * signedStepsProd F rest := by group
      have hbg : W * (g * signedStepsBgProd rest) = (W * g) * signedStepsBgProd rest := by group
      rw [hre, F.rep.ρ_mul, hconj, Matrix.mul_assoc, ← F.rep.ρ_mul,
        signedSteps_transport_exact_csgk F rest (W * g), hbg, Matrix.mul_assoc]
  | (g, X, false) :: rest, W => by
      simp only [signedStepsProd, signedStepsBgProd, signedStepsTransportList, List.map_cons,
        List.prod_cons]
      have hconj : F.rep.ρ (W * (expElemFaithful F X.1 X.2)⁻¹) =
          NormedSpace.exp (faithfulAdjointConj F W (-X)).1 * F.rep.ρ W := by
        rw [F.rep.ρ_mul, F.rep.ρ_inv, rep_expElemFaithful]
        have hskew : X.1ᴴ = -X.1 := F.hLie_skew X.1 X.2
        have hexp_inv : (NormedSpace.exp X.1)ᴴ = NormedSpace.exp (-X.1) := by
          rw [← Matrix.exp_conjTranspose, hskew]
        rw [hexp_inv]
        have heq : NormedSpace.exp (faithfulAdjointConj F W (-X)).1 =
            F.rep.ρ W * NormedSpace.exp (-X.1) * (F.rep.ρ W)ᴴ := by
          dsimp only [faithfulAdjointConj]
          let u : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
            ⟨F.rep.ρ W, F.rep.ρ W⁻¹,
              by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
              by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩
          have h2 : NormedSpace.exp (F.rep.ρ W * (-X.1) * F.rep.ρ W⁻¹) =
              F.rep.ρ W * NormedSpace.exp (-X.1) * F.rep.ρ W⁻¹ :=
            Matrix.exp_units_conj u (-X.1)
          rw [F.rep.ρ_inv] at h2
          exact h2
        rw [heq, Matrix.mul_assoc, Matrix.mul_assoc]
        have hunitL : (F.rep.ρ W)ᴴ * F.rep.ρ W = 1 := by
          rw [← F.rep.ρ_inv, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]
        rw [hunitL, Matrix.mul_one]
      have hre : W * ((g * expElemFaithful F X.1 X.2)⁻¹ * signedStepsProd F rest) =
          (W * (expElemFaithful F X.1 X.2)⁻¹) * (g⁻¹ * signedStepsProd F rest) := by group
      have hbg : W * (g⁻¹ * signedStepsBgProd rest) = (W * g⁻¹) * signedStepsBgProd rest := by group
      have hre2 : F.rep.ρ W * F.rep.ρ (g⁻¹ * signedStepsProd F rest) =
          F.rep.ρ ((W * g⁻¹) * signedStepsProd F rest) := by
        rw [← F.rep.ρ_mul]; congr 1; group
      rw [hre, F.rep.ρ_mul, hconj, Matrix.mul_assoc, hre2,
        signedSteps_transport_exact_csgk F rest (W * g⁻¹), hbg, Matrix.mul_assoc]

/-- The 10-element signed link list underlying `stapledPathHolonomy U ℓ η σ`. -/
noncomputable def stapledPathSteps {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U_bg : Link4D Nf → G) (X : Link4D Nf → F.lieAlg)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    List (G × F.lieAlg × Bool) :=
  let y0 := dblSite4D (Nf := Nf) ℓ.1
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  let b0 := blockSite4D (Nf := Nf) ℓ.1 η
  let b1 := shiftSite4D b0 ℓ.2
  let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  let z1 := condStepSite z0 (σ 0) (η (σ 0))
  let z2 := condStepSite z1 (σ 1) (η (σ 1))
  let z3 := condStepSite z2 (σ 2) (η (σ 2))
  let stepFwd := fun (s : Site4D Nf) (α : Fin 4) (b : Bool) ↦
    if b then (U_bg (s, α), X (s, α), true) else ((1 : G), (0 : F.lieAlg), true)
  let stepBwd := fun (s : Site4D Nf) (α : Fin 4) (b : Bool) ↦
    if b then (U_bg (s, α), X (s, α), false) else ((1 : G), (0 : F.lieAlg), false)
  [stepFwd y0 (σ 0) (η (σ 0)), stepFwd y1 (σ 1) (η (σ 1)),
   stepFwd y2 (σ 2) (η (σ 2)), stepFwd y3 (σ 3) (η (σ 3)),
   (U_bg (b0, ℓ.2), X (b0, ℓ.2), true), (U_bg (b1, ℓ.2), X (b1, ℓ.2), true),
   stepBwd z3 (σ 3) (η (σ 3)), stepBwd z2 (σ 2) (η (σ 2)),
   stepBwd z1 (σ 1) (η (σ 1)), stepBwd z0 (σ 0) (η (σ 0))]

private lemma stapledPathSteps_prod_and_bg_csgk
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U_bg : Link4D Nf → G) (X : Link4D Nf → F.lieAlg)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    signedStepsProd F (stapledPathSteps F U_bg X ℓ η σ) =
      stapledPathHolonomy (rightExpPerturbLie F U_bg X) ℓ η σ ∧
    signedStepsBgProd (stapledPathSteps F U_bg X ℓ η σ) =
      stapledPathHolonomy U_bg ℓ η σ := by
  have h1_exp : ∀ (h0 : (0 : Matrix (Fin d) (Fin d) ℂ) ∈ F.lieAlg),
      expElemFaithful F 0 h0 = 1 := fun h0 ↦ by
    apply F.faithful; rw [rep_expElemFaithful, F.rep.ρ_one]; exact NormedSpace.exp_zero
  constructor
  · unfold stapledPathSteps stapledPathHolonomy fwdTransPath longTwoStep
    dsimp only
    have hstep_f : ∀ (s : Site4D Nf) (α : Fin 4) (b : Bool) (rest : List (G × F.lieAlg × Bool)),
        signedStepsProd F ((if b then (U_bg (s, α), X (s, α), true)
            else ((1 : G), (0 : F.lieAlg), true)) :: rest) =
          condStepHol (rightExpPerturbLie F U_bg X) s α b * signedStepsProd F rest :=
            fun s α b rest ↦ by
      cases b <;> simp [signedStepsProd, condStepHol, rightExpPerturbLie, h1_exp]
    have hstep_b : ∀ (s : Site4D Nf) (α : Fin 4) (b : Bool) (rest : List (G × F.lieAlg × Bool)),
        signedStepsProd F ((if b then (U_bg (s, α), X (s, α), false)
            else ((1 : G), (0 : F.lieAlg), false)) :: rest) =
          (condStepHol (rightExpPerturbLie F U_bg X) s α b)⁻¹ * signedStepsProd F rest :=
      fun s α b rest ↦ by
        cases b <;> simp [signedStepsProd, condStepHol, rightExpPerturbLie, h1_exp]
    rw [hstep_f, hstep_f, hstep_f, hstep_f]
    simp only [signedStepsProd, hstep_b, mul_one, rightExpPerturbLie]
    group
  · unfold stapledPathSteps stapledPathHolonomy fwdTransPath longTwoStep
    dsimp only
    have hstep_f : ∀ (s : Site4D Nf) (α : Fin 4) (b : Bool) (rest : List (G × F.lieAlg × Bool)),
        signedStepsBgProd ((if b then (U_bg (s, α), X (s, α), true)
            else ((1 : G), (0 : F.lieAlg), true)) :: rest) =
          condStepHol U_bg s α b * signedStepsBgProd rest := fun s α b rest ↦ by
      cases b <;> simp [signedStepsBgProd, condStepHol]
    have hstep_b : ∀ (s : Site4D Nf) (α : Fin 4) (b : Bool) (rest : List (G × F.lieAlg × Bool)),
        signedStepsBgProd ((if b then (U_bg (s, α), X (s, α), false)
            else ((1 : G), (0 : F.lieAlg), false)) :: rest) =
          (condStepHol U_bg s α b)⁻¹ * signedStepsBgProd rest := fun s α b rest ↦ by
      cases b <;> simp [signedStepsBgProd, condStepHol]
    rw [hstep_f, hstep_f, hstep_f, hstep_f]
    simp only [signedStepsBgProd, hstep_b, mul_one]
    group

/-- **`CSGK3a` (`covStapledPathCurl`):**
    Exact zero-`A_bg` covariant linearized stapled-path field `∈ F.lieAlg` at base site
    `dblSite4D ℓ.1`, summing the 10 `U_bg`-parallel-transported link perturbations along
    `stapledPathHolonomy U_bg ℓ η σ`. -/
noncomputable def covStapledPathCurl {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U_bg : Link4D Nf → G) (X : Link4D Nf → F.lieAlg)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : F.lieAlg :=
  (signedStepsTransportList F 1 (stapledPathSteps F U_bg X ℓ η σ)).sum

/-- **`CSGK3b` (`covStapledMeanCurl`):**
    Exact `192`-path symmetrized covariant block-average fluctuation `∈ F.lieAlg` on coarse link
      `ℓ`. -/
noncomputable def covStapledMeanCurl {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U_bg : Link4D Nf → G) (X : Link4D Nf → F.lieAlg) (ℓ : Link4D Nc) : F.lieAlg :=
  (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    covStapledPathCurl F U_bg X ℓ η σ

/-- Exact 2nd-order ordered BCH commutator sum `(1 / 2) ∑_{i < j} [Z_i, Z_j]` for a list of
    skew-Hermitian matrices (itself skew-Hermitian). -/
noncomputable def listOrderedComm2 {d : ℕ} :
    List (Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin d) (Fin d) ℂ
  | [] => 0
  | Z :: rest =>
      listOrderedComm2 rest +
        ((1 / 2 : ℝ) : ℂ) • (Z * rest.sum - rest.sum * Z)

private lemma listOrderedComm2_skew_csgk {d : ℕ} :
    ∀ (L : List (Matrix (Fin d) (Fin d) ℂ)),
      (∀ Z ∈ L, Zᴴ = -Z) → (listOrderedComm2 L)ᴴ = -(listOrderedComm2 L)
  | [], _ => by simp [listOrderedComm2]
  | Z :: rest, hL => by
      have hZ : Zᴴ = -Z := hL Z List.mem_cons_self
      have hrest : ∀ W ∈ rest, Wᴴ = -W := fun W hW ↦ hL W (List.mem_cons_of_mem Z hW)
      have hgen_skew : ∀ (M : List (Matrix (Fin d) (Fin d) ℂ)), (∀ W ∈ M, Wᴴ = -W) →
          (M.sum)ᴴ = -M.sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons A tl ih =>
            rw [List.sum_cons, Matrix.conjTranspose_add, hM A List.mem_cons_self,
              ih (fun W hW ↦ hM W (List.mem_cons_of_mem A hW))]
            abel
      have hsum_skew : (rest.sum)ᴴ = -rest.sum := hgen_skew rest hrest
      simp only [listOrderedComm2]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        listOrderedComm2_skew_csgk rest hrest, hZ, hsum_skew, Complex.star_def,
        Complex.conj_ofReal]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      module

private lemma listOrderedComm2_norm_le_csgk {d : ℕ} :
    ∀ (L : List (Matrix (Fin d) (Fin d) ℂ)),
      frobNorm (listOrderedComm2 L) ≤ (1 / 2 : ℝ) * (L.map frobNorm).sum ^ 2
  | [] => by simp [listOrderedComm2, frobNorm_zero]
  | Z :: rest => by
      simp only [listOrderedComm2, List.map_cons, List.sum_cons]
      have hih := listOrderedComm2_norm_le_csgk rest
      have hgen_sum : ∀ (M : List (Matrix (Fin d) (Fin d) ℂ)),
          frobNorm M.sum ≤ (M.map frobNorm).sum := by
        intro M
        induction M with
        | nil => simp [frobNorm_zero]
        | cons A tl ih =>
            rw [List.sum_cons, List.map_cons, List.sum_cons]
            exact (frobNorm_add_le A tl.sum).trans (by linarith)
      have hsum_bd : frobNorm rest.sum ≤ (rest.map frobNorm).sum := hgen_sum rest
      have hcomm : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * rest.sum - rest.sum * Z)) ≤
          frobNorm Z * (rest.map frobNorm).sum := by
        change frobNorm ((1 / 2 : ℝ) • _) ≤ _
        rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hsub := frobNorm_sub_le (Z * rest.sum) (rest.sum * Z)
        have h1 := (frobNorm_mul_le Z rest.sum).trans
          (mul_le_mul_of_nonneg_left hsum_bd (frobNorm_nonneg Z))
        have h2 := (frobNorm_mul_le rest.sum Z).trans
          (mul_le_mul_of_nonneg_right hsum_bd (frobNorm_nonneg Z))
        linarith
      have ht := frobNorm_add_le (listOrderedComm2 rest)
        (((1 / 2 : ℝ) : ℂ) • (Z * rest.sum - rest.sum * Z))
      have hZ0 := frobNorm_nonneg Z
      have hr0 : 0 ≤ (rest.map frobNorm).sum :=
        List.sum_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨W, _, rfl⟩; exact frobNorm_nonneg W
      nlinarith

private lemma list_exp_prod_secondOrder_csgk {d : ℕ} :
    ∀ (L : List (Matrix (Fin d) (Fin d) ℂ)),
      (∀ Z ∈ L, Zᴴ = -Z) →
      (L.map frobNorm).sum ≤ 1 / 2 →
      frobNorm ((L.map NormedSpace.exp).prod -
        (1 + L.sum + ((1 / 2 : ℝ) : ℂ) • (L.sum * L.sum) + listOrderedComm2 L)) ≤
        4 * (L.map frobNorm).sum ^ 3
  | [], _, _ => by simp [listOrderedComm2, frobNorm_zero]
  | Z :: rest, hL, hsum_le => by
      have hZ : Zᴴ = -Z := hL Z List.mem_cons_self
      have hrest : ∀ W ∈ rest, Wᴴ = -W := fun W hW ↦ hL W (List.mem_cons_of_mem Z hW)
      set z : ℝ := frobNorm Z
      set s : ℝ := (rest.map frobNorm).sum
      have hz0 : 0 ≤ z := frobNorm_nonneg Z
      have hs0 : 0 ≤ s := List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨W, _, rfl⟩; exact frobNorm_nonneg W
      have hzs : z + s ≤ 1 / 2 := by simpa [z, s] using hsum_le
      have hih := list_exp_prod_secondOrder_csgk rest hrest (by linarith)
      let P_rest := 1 + rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest
      let R_rest := (rest.map NormedSpace.exp).prod - P_rest
      let P_Z := 1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z)
      let R_Z := NormedSpace.exp Z - P_Z
      have hR_Z : frobNorm R_Z ≤ z ^ 3 := by
        have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) Z
        have ht3 : expTaylorPoly 3 Z = P_Z := by
          have hhalf : (1 / 2 : ℝ) • (Z * Z) = ((1 / 2 : ℝ) : ℂ) • (Z * Z) := by
            ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [expTaylorPoly_three, pow_two, hhalf]
        rw [ht3] at hrem
        have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
        rw [hf3] at hrem
        have hexp : Real.exp z ≤ 4 :=
          (Real.exp_le_exp.mpr (by linarith : z ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
        nlinarith [pow_nonneg hz0 3]
      -- Unitary norm bound on `(rest.map exp).prod - 1` (`≤ s`) and `exp Z` (unitary!).
      have hprod_sub : frobNorm ((rest.map NormedSpace.exp).prod - 1) ≤ s := by
        have hgen : ∀ (M : List (Matrix (Fin d) (Fin d) ℂ)), (∀ W ∈ M, Wᴴ = -W) →
            frobNorm ((M.map NormedSpace.exp).prod - 1) ≤ (M.map frobNorm).sum := by
          intro M hM; induction M with
          | nil => simp [frobNorm_zero]
          | cons A tl ih =>
              simp only [List.map_cons, List.prod_cons, List.sum_cons]
              have hA := hM A List.mem_cons_self
              have htl := fun W hW ↦ hM W (List.mem_cons_of_mem A hW)
              have hsp : NormedSpace.exp A * (tl.map NormedSpace.exp).prod - 1 =
                  NormedSpace.exp A * ((tl.map NormedSpace.exp).prod - 1) +
                    (NormedSpace.exp A - 1) := by
                rw [Matrix.mul_sub, Matrix.mul_one]; abel
              rw [hsp]
              have ht := frobNorm_add_le
                (NormedSpace.exp A * ((tl.map NormedSpace.exp).prod - 1)) (NormedSpace.exp A - 1)
              have hu : frobNorm (NormedSpace.exp A * ((tl.map NormedSpace.exp).prod - 1)) =
                  frobNorm ((tl.map NormedSpace.exp).prod - 1) :=
                frobNorm_unitary_mul_left (expUnitary A hA) _
              rw [hu] at ht
              linarith [ih htl, skew_exp_sub_one_frobNorm_le_csgk hA]
        exact hgen rest hrest
      have hgen_sum : ∀ (M : List (Matrix (Fin d) (Fin d) ℂ)),
          frobNorm M.sum ≤ (M.map frobNorm).sum := by
        intro M
        induction M with
        | nil => simp [frobNorm_zero]
        | cons A tl ih =>
            rw [List.sum_cons, List.map_cons, List.sum_cons]
            exact (frobNorm_add_le A tl.sum).trans (by linarith)
      have hS_bd : frobNorm rest.sum ≤ s := hgen_sum rest
      have hC_bd : frobNorm (listOrderedComm2 rest) ≤ (1 / 2 : ℝ) * s ^ 2 :=
        listOrderedComm2_norm_le_csgk rest
      have hmul_alg : (NormedSpace.exp Z * (rest.map NormedSpace.exp).prod) -
          (1 + (Z + rest.sum) + ((1 / 2 : ℝ) : ℂ) • ((Z + rest.sum) * (Z + rest.sum)) +
            (listOrderedComm2 rest + ((1 / 2 : ℝ) : ℂ) • (Z * rest.sum - rest.sum * Z))) =
          NormedSpace.exp Z * R_rest + R_Z + R_Z * ((rest.map NormedSpace.exp).prod - 1) -
            R_Z * R_rest +
            Z * (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest) +
            ((1 / 2 : ℝ) : ℂ) • (Z * Z) *
              (rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest) := by
        have h1 : (rest.map NormedSpace.exp).prod = P_rest + R_rest := by dsimp only [R_rest]; abel
        have h2 : NormedSpace.exp Z = P_Z + R_Z := by dsimp only [R_Z]; abel
        have hPZ_Pr : P_Z * P_rest =
            (1 + (Z + rest.sum) + ((1 / 2 : ℝ) : ℂ) • ((Z + rest.sum) * (Z + rest.sum)) +
              (listOrderedComm2 rest + ((1 / 2 : ℝ) : ℂ) • (Z * rest.sum - rest.sum * Z))) +
            Z * (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest) +
            ((1 / 2 : ℝ) : ℂ) • (Z * Z) *
              (rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest) := by
          dsimp only [P_Z, P_rest]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
            Matrix.mul_assoc]
          push_cast
          module
        calc NormedSpace.exp Z * (rest.map NormedSpace.exp).prod - _
            = NormedSpace.exp Z * (P_rest + R_rest) - _ := by rw [← h1]
          _ = P_Z * P_rest + R_Z * P_rest + NormedSpace.exp Z * R_rest - _ := by
                rw [Matrix.mul_add, h2, Matrix.add_mul]
          _ = P_Z * P_rest + R_Z * (1 + ((rest.map NormedSpace.exp).prod - 1) - R_rest) +
                NormedSpace.exp Z * R_rest - _ := by
                have hP_eq : P_rest = 1 + ((rest.map NormedSpace.exp).prod - 1) - R_rest := by
                  dsimp only [R_rest]; abel
                rw [← hP_eq]
          _ = _ := by
                have hR : R_Z * (1 + ((rest.map NormedSpace.exp).prod - 1) - R_rest) =
                    R_Z + R_Z * ((rest.map NormedSpace.exp).prod - 1) - R_Z * R_rest := by
                  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one]
                rw [hPZ_Pr, hR]; abel
      simp only [List.map_cons, List.prod_cons, List.sum_cons, listOrderedComm2]
      rw [hmul_alg]
      have hterm1 : frobNorm (NormedSpace.exp Z * R_rest) ≤ 4 * s ^ 3 := by
        have hu : frobNorm (NormedSpace.exp Z * R_rest) = frobNorm R_rest :=
          frobNorm_unitary_mul_left (expUnitary Z hZ) R_rest
        rw [hu]; exact hih
      have hterm2 : frobNorm (R_Z * ((rest.map NormedSpace.exp).prod - 1)) ≤ z ^ 3 * s :=
        (frobNorm_mul_le _ _).trans (mul_le_mul hR_Z hprod_sub (frobNorm_nonneg _) (by positivity))
      have hterm3 : frobNorm (R_Z * R_rest) ≤ 4 * z ^ 3 * s ^ 3 :=
        (frobNorm_mul_le _ _).trans
          ((mul_le_mul hR_Z hih (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
      have hterm4 : frobNorm (Z * (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) +
          listOrderedComm2 rest)) ≤ z * s ^ 2 := by
        have hmid : frobNorm (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) +
            listOrderedComm2 rest) ≤ s ^ 2 := by
          have ht := frobNorm_add_le (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum))
            (listOrderedComm2 rest)
          have hsq : frobNorm (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum)) ≤ (1 / 2 : ℝ) * s ^ 2 :=
            by
            change frobNorm ((1 / 2 : ℝ) • _) ≤ _
            rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hm := (frobNorm_mul_le rest.sum rest.sum).trans
              (by nlinarith [frobNorm_nonneg rest.sum] : frobNorm rest.sum * frobNorm rest.sum ≤
                s ^ 2)
            linarith
          linarith
        exact (frobNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hmid hz0)
      have hterm5 : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * Z) *
          (rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest)) ≤
          z ^ 2 * s := by
        have hmid : frobNorm (rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) +
            listOrderedComm2 rest) ≤ 2 * s := by
          have ht1 := frobNorm_add_le (rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum))
            (listOrderedComm2 rest)
          have ht2 := frobNorm_add_le rest.sum (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum))
          have hsq : frobNorm (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum)) ≤ (1 / 2 : ℝ) * s ^ 2 :=
            by
            change frobNorm ((1 / 2 : ℝ) • _) ≤ _
            rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hm := (frobNorm_mul_le rest.sum rest.sum).trans
              (by nlinarith [frobNorm_nonneg rest.sum] : frobNorm rest.sum * frobNorm rest.sum ≤
                s ^ 2)
            linarith
          nlinarith
        have hzz : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * Z)) ≤ (1 / 2 : ℝ) * z ^ 2 := by
          change frobNorm ((1 / 2 : ℝ) • _) ≤ _
          rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hm := (frobNorm_mul_le Z Z).trans (by nlinarith : z * z ≤ z ^ 2)
          linarith
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hzz hmid (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
      have htri : frobNorm (NormedSpace.exp Z * R_rest + R_Z +
            R_Z * ((rest.map NormedSpace.exp).prod - 1) - R_Z * R_rest +
            Z * (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest) +
            ((1 / 2 : ℝ) : ℂ) • (Z * Z) *
              (rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest)) ≤
          4 * s ^ 3 + z ^ 3 + z ^ 3 * s + 4 * z ^ 3 * s ^ 3 + z * s ^ 2 + z ^ 2 * s := by
        have t1 := frobNorm_add_le (NormedSpace.exp Z * R_rest + R_Z +
          R_Z * ((rest.map NormedSpace.exp).prod - 1) - R_Z * R_rest +
          Z * (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest))
          (((1 / 2 : ℝ) : ℂ) • (Z * Z) *
            (rest.sum + ((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest))
        have t2 := frobNorm_add_le (NormedSpace.exp Z * R_rest + R_Z +
          R_Z * ((rest.map NormedSpace.exp).prod - 1) - R_Z * R_rest)
          (Z * (((1 / 2 : ℝ) : ℂ) • (rest.sum * rest.sum) + listOrderedComm2 rest))
        have t3 := frobNorm_sub_le (NormedSpace.exp Z * R_rest + R_Z +
          R_Z * ((rest.map NormedSpace.exp).prod - 1)) (R_Z * R_rest)
        have t4 := frobNorm_add_le (NormedSpace.exp Z * R_rest + R_Z)
          (R_Z * ((rest.map NormedSpace.exp).prod - 1))
        have t5 := frobNorm_add_le (NormedSpace.exp Z * R_rest) R_Z
        linarith
      have hdom : 4 * s ^ 3 + z ^ 3 + z ^ 3 * s + 4 * z ^ 3 * s ^ 3 + z * s ^ 2 + z ^ 2 * s ≤
          4 * (z + s) ^ 3 := by
        have h4 : 4 * (z + s) ^ 3 = 4 * z ^ 3 + 12 * z ^ 2 * s + 12 * z * s ^ 2 + 4 * s ^ 3 := by
          ring
        rw [h4]
        have hs1 : s ≤ 1 / 2 := by linarith
        have hs3 : s ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg s]
        have c1 : z ^ 3 * s ≤ z ^ 3 := by nlinarith [pow_nonneg hz0 3]
        have c2 : 4 * z ^ 3 * s ^ 3 ≤ z ^ 3 := by nlinarith [pow_nonneg hz0 3]
        nlinarith [pow_nonneg hz0 3, mul_nonneg (sq_nonneg z) hs0, mul_nonneg hz0 (sq_nonneg s)]
      exact htri.trans hdom

/-- **`CSGK3c` (`covStapledPathCurl_gauge_cov`):**
    Exact simultaneous fine+coarse `Ad_{g(dblSite4D ℓ.1)}` gauge covariance of `covStapledPathCurl`
    and `covStapledMeanCurl` (and exact gauge invariance of `frobNorm (covStapledMeanCurl ...).1`)
    under every fine gauge transformation `g : Site4D Nf → G` (zero `A_bg`!). -/
theorem covStapledPathCurl_gauge_cov
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nf → G) (U_bg : Link4D Nf → G) (X : Link4D Nf → F.lieAlg)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    let U_bg' : Link4D Nf → G := gaugeTransform4D g U_bg
    let X' : Link4D Nf → F.lieAlg := fun e ↦ faithfulAdjointConj F (g (shiftSite4D e.1 e.2)) (X e)
    covStapledPathCurl F U_bg' X' ℓ η σ =
      faithfulAdjointConj F (g (dblSite4D (Nf := Nf) ℓ.1))
        (covStapledPathCurl F U_bg X ℓ η σ) ∧
    covStapledMeanCurl F U_bg' X' ℓ =
      faithfulAdjointConj F (g (dblSite4D (Nf := Nf) ℓ.1))
        (covStapledMeanCurl F U_bg X ℓ) ∧
    frobNorm (covStapledMeanCurl F U_bg' X' ℓ).1 =
      frobNorm (covStapledMeanCurl F U_bg X ℓ).1 := by
  intro U_bg' X'
  have had_mul : ∀ (a b : G) (Y : F.lieAlg),
      faithfulAdjointConj F a (faithfulAdjointConj F b Y) =
        faithfulAdjointConj F (a * b) Y := fun a b Y ↦ by
    apply Subtype.ext
    dsimp only [faithfulAdjointConj]
    rw [F.rep.ρ_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have had_add : ∀ (a : G) (Y₁ Y₂ : F.lieAlg),
      faithfulAdjointConj F a (Y₁ + Y₂) =
        faithfulAdjointConj F a Y₁ + faithfulAdjointConj F a Y₂ := fun a Y₁ Y₂ ↦ by
    apply Subtype.ext
    dsimp only [faithfulAdjointConj]
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
  have had_neg : ∀ (a : G) (Y : F.lieAlg),
      faithfulAdjointConj F a (-Y) = -(faithfulAdjointConj F a Y) := fun a Y ↦ by
    apply Subtype.ext
    dsimp only [faithfulAdjointConj]
    simp only [Submodule.coe_neg, Matrix.mul_neg, Matrix.neg_mul]
  have had_zero : ∀ a : G, faithfulAdjointConj F a (0 : F.lieAlg) = 0 := fun a ↦ by
    apply Subtype.ext
    dsimp only [faithfulAdjointConj]
    simp
  have had_smul : ∀ (a : G) (c : ℝ) (Y : F.lieAlg),
      faithfulAdjointConj F a (c • Y) = c • faithfulAdjointConj F a Y := fun a c Y ↦ by
    apply Subtype.ext
    dsimp only [faithfulAdjointConj]
    change F.rep.ρ a * ((c : ℂ) • Y.1) * (F.rep.ρ a)ᴴ =
      (c : ℂ) • (F.rep.ρ a * Y.1 * (F.rep.ρ a)ᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have had_sum : ∀ {ι : Type} (s : Finset ι) (a : G) (f : ι → F.lieAlg),
      faithfulAdjointConj F a (∑ i ∈ s, f i) = ∑ i ∈ s, faithfulAdjointConj F a (f i) := by
    intro ι s a f
    classical
    induction s using Finset.induction_on with
    | empty => simp [had_zero]
    | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, had_add, ih]
  -- Prove `covStapledPathCurl` covariance for every `(η', σ')` via explicit path-endpoint tracking.
  have hpath_cov : ∀ (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)),
      covStapledPathCurl F U_bg' X' ℓ η' σ' =
        faithfulAdjointConj F (g (dblSite4D (Nf := Nf) ℓ.1))
          (covStapledPathCurl F U_bg X ℓ η' σ') := fun η' σ' ↦ by
    -- Track `W' = g root * W * (g cur)⁻¹` across a typed path list of `(src, dst, step, dir)`.
    let root : Site4D Nf := dblSite4D (Nf := Nf) ℓ.1
    have hstep_fwd : ∀ (W : G) (s : Site4D Nf) (α : Fin 4) (b : Bool),
        let dst := condStepSite s α b
        let W' := g root * W * (g s)⁻¹
        let step_u := if b then (U_bg (s, α), X (s, α), true) else (1, (0 : F.lieAlg), true)
        let step_u' := if b then (U_bg' (s, α), X' (s, α), true) else (1, (0 : F.lieAlg), true)
        W' * step_u'.1 = g root * (W * step_u.1) * (g dst)⁻¹ ∧
        faithfulAdjointConj F (W' * step_u'.1) step_u'.2.1 =
          faithfulAdjointConj F (g root) (faithfulAdjointConj F (W * step_u.1) step_u.2.1) := by
      intro W s α b
      cases b
      · refine ⟨by simp [condStepSite], ?_⟩
        simp [had_zero]
      · simp only [condStepSite, Bool.cond_true, U_bg', gaugeTransform4D, X', ↓reduceIte]
        have hW : g root * W * (g s)⁻¹ * (g s * U_bg (s, α) * (g (shiftSite4D s α))⁻¹) =
            g root * (W * U_bg (s, α)) * (g (shiftSite4D s α))⁻¹ := by group
        refine ⟨hW, ?_⟩
        rw [hW]
        simp only [had_mul]
        congr 1; group
    have hstep_bwd : ∀ (W : G) (s : Site4D Nf) (α : Fin 4) (b : Bool),
        let dst := condStepSite s α b
        let W' := g root * W * (g dst)⁻¹
        let step_u := if b then (U_bg (s, α), X (s, α), false) else (1, (0 : F.lieAlg), false)
        let step_u' := if b then (U_bg' (s, α), X' (s, α), false) else (1, (0 : F.lieAlg), false)
        W' * (step_u'.1)⁻¹ = g root * (W * (step_u.1)⁻¹) * (g s)⁻¹ ∧
        faithfulAdjointConj F W' (-step_u'.2.1) =
          faithfulAdjointConj F (g root) (faithfulAdjointConj F W (-step_u.2.1)) := by
      intro W s α b
      cases b
      · refine ⟨by simp [condStepSite], ?_⟩
        simp [had_zero]
      · simp only [condStepSite, Bool.cond_true, U_bg', gaugeTransform4D, X', ↓reduceIte]
        have hW : g root * W * (g (shiftSite4D s α))⁻¹ *
            (g s * U_bg (s, α) * (g (shiftSite4D s α))⁻¹)⁻¹ =
            g root * (W * (U_bg (s, α))⁻¹) * (g s)⁻¹ := by group
        refine ⟨hW, ?_⟩
        simp only [had_neg, had_mul]
        congr 2; group
    -- Unroll the 10-step list matching endpoint-to-endpoint (`y0 -> y1 -> y2 -> y3 -> b0 -> b1 ->
    -- z4 -> z3 -> z2 -> z1 -> z0`).
    have hy4 : condStepSite (condStepSite (condStepSite (condStepSite root (σ' 0) (η' (σ' 0)))
        (σ' 1) (η' (σ' 1))) (σ' 2) (η' (σ' 2))) (σ' 3) (η' (σ' 3)) =
        blockSite4D (Nf := Nf) ℓ.1 η' := by
      dsimp only [root]
      have hsum : (∑ i : Fin 4, Pi.single (σ' i) (boolStep (η' (σ' i)) : ZMod (Nf (σ' i)))) =
          fineOffset (Nf := Nf) η' := by
        rw [Equiv.sum_comp σ' (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η' ν) : ZMod (Nf ν)))]
        funext ρ; simp only [Finset.sum_apply, fineOffset]
        rw [Finset.sum_eq_single ρ]
        · simp
        · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
        · intro h; exact absurd (Finset.mem_univ ρ) h
      have hc : ∀ (y : Site4D Nf) (α : Fin 4) (b : Bool),
          condStepSite y α b = y + Pi.single α (boolStep b : ZMod (Nf α)) := fun y α b ↦ by
        cases b
        · funext ρ; simp [condStepSite, boolStep]
        · funext ρ; by_cases hρ : ρ = α
          · subst hρ; simp [condStepSite, shiftSite4D, boolStep]
          · simp [condStepSite, shiftSite4D, hρ]
      simp only [hc, blockSite4D]
      rw [← hsum, Fin.sum_univ_four]; abel
    have hz4 : condStepSite (condStepSite (condStepSite (condStepSite
        (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ' 0) (η' (σ' 0)))
        (σ' 1) (η' (σ' 1))) (σ' 2) (η' (σ' 2))) (σ' 3) (η' (σ' 3)) =
        shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η') ℓ.2) ℓ.2 := by
      have hsh : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η') ℓ.2) ℓ.2 =
          blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η' := by
        have hsh_gen : ∀ (x : Site4D Nc) (μ : Fin 4),
            shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
              dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
          intro x μ
          funext ν; by_cases hν : ν = μ
          · subst hν; simp only [shiftSite4D, Function.update_self, dblSite4D]
            set s : ℕ := (x ν).val + 1
            have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
            have hval : (x ν + 1).val = s % Nc ν := by
              rcases eq_or_ne (Nc ν) 1 with h1 | hne1
              · have hx0 : (x ν + 1).val = 0 := by have := ZMod.val_lt (x ν + 1); omega
                rw [hx0, h1, Nat.mod_one]
              · have : Fact (1 < Nc ν) := ⟨by omega⟩
                rw [ZMod.val_add, ZMod.val_one]
            rw [hval]
            have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
              rw [hNf ν]
              have hdiv := Nat.mod_add_div s (Nc ν)
              have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) =
                2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
              rw [h2, hdiv]; dsimp only [s]; ring
            have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
            push_cast at hcast ⊢
            rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
            linear_combination -hcast
          · simp [shiftSite4D, hν, dblSite4D]
        unfold blockSite4D
        rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add, hsh_gen ℓ.1 ℓ.2]
      rw [hsh]
      have hsum : (∑ i : Fin 4, Pi.single (σ' i) (boolStep (η' (σ' i)) : ZMod (Nf (σ' i)))) =
          fineOffset (Nf := Nf) η' := by
        rw [Equiv.sum_comp σ' (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η' ν) : ZMod (Nf ν)))]
        funext ρ; simp only [Finset.sum_apply, fineOffset]
        rw [Finset.sum_eq_single ρ]
        · simp
        · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
        · intro h; exact absurd (Finset.mem_univ ρ) h
      have hc : ∀ (y : Site4D Nf) (α : Fin 4) (b : Bool),
          condStepSite y α b = y + Pi.single α (boolStep b : ZMod (Nf α)) := fun y α b ↦ by
        cases b
        · funext ρ; simp [condStepSite, boolStep]
        · funext ρ; by_cases hρ : ρ = α
          · subst hρ; simp [condStepSite, shiftSite4D, boolStep]
          · simp [condStepSite, shiftSite4D, hρ]
      simp only [hc, blockSite4D]
      rw [← hsum, Fin.sum_univ_four]; abel
    unfold covStapledPathCurl stapledPathSteps
    dsimp only
    -- Apply `hstep_fwd` / `hstep_bwd` cleanly step-by-step on the 10-element list.
    set y0 := dblSite4D (Nf := Nf) ℓ.1
    set y1 := condStepSite y0 (σ' 0) (η' (σ' 0))
    set y2 := condStepSite y1 (σ' 1) (η' (σ' 1))
    set y3 := condStepSite y2 (σ' 2) (η' (σ' 2))
    set b0 := blockSite4D (Nf := Nf) ℓ.1 η'
    set b1 := shiftSite4D b0 ℓ.2
    set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
    set z1 := condStepSite z0 (σ' 0) (η' (σ' 0))
    set z2 := condStepSite z1 (σ' 1) (η' (σ' 1))
    set z3 := condStepSite z2 (σ' 2) (η' (σ' 2))
    have hW0 : (1 : G) = g root * 1 * (g y0)⁻¹ := by simp [root, y0]
    -- Use a helper lemma for one step of `signedStepsTransportList` with `bool = true/false`.
    have htr_f : ∀ (W : G) (s : Site4D Nf) (α : Fin 4) (b : Bool) (r1 r2 : List (G × F.lieAlg ×
      Bool)),
        let dst := condStepSite s α b
        let W' := g root * W * (g s)⁻¹
        let s1 := if b then (U_bg (s, α), X (s, α), true) else (1, (0 : F.lieAlg), true)
        let s2 := if b then (U_bg' (s, α), X' (s, α), true) else (1, (0 : F.lieAlg), true)
        ((signedStepsTransportList F (g root * (W * s1.1) * (g dst)⁻¹) r2).sum =
          faithfulAdjointConj F (g root) ((signedStepsTransportList F (W * s1.1) r1).sum)) →
        (signedStepsTransportList F W' (s2 :: r2)).sum =
          faithfulAdjointConj F (g root) ((signedStepsTransportList F W (s1 :: r1)).sum) := by
      intro W s α b r1 r2
      dsimp only
      intro hrest
      obtain ⟨hW, hZ⟩ := hstep_fwd W s α b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, signedStepsTransportList, List.sum_cons,
          mul_one, condStepSite, Bool.cond_false] at hZ hrest ⊢
        rw [hZ, hrest, had_add]
      · simp only [↓reduceIte, signedStepsTransportList, List.sum_cons] at hW hZ hrest ⊢
        rw [hZ, hW, hrest, had_add]
    have htr_b : ∀ (W : G) (s : Site4D Nf) (α : Fin 4) (b : Bool) (r1 r2 : List (G × F.lieAlg ×
      Bool)),
        let dst := condStepSite s α b
        let W' := g root * W * (g dst)⁻¹
        let s1 := if b then (U_bg (s, α), X (s, α), false) else (1, (0 : F.lieAlg), false)
        let s2 := if b then (U_bg' (s, α), X' (s, α), false) else (1, (0 : F.lieAlg), false)
        ((signedStepsTransportList F (g root * (W * (s1.1)⁻¹) * (g s)⁻¹) r2).sum =
          faithfulAdjointConj F (g root) ((signedStepsTransportList F (W * (s1.1)⁻¹) r1).sum)) →
        (signedStepsTransportList F W' (s2 :: r2)).sum =
          faithfulAdjointConj F (g root) ((signedStepsTransportList F W (s1 :: r1)).sum) := by
      intro W s α b r1 r2
      dsimp only
      intro hrest
      obtain ⟨hW, hZ⟩ := hstep_bwd W s α b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, signedStepsTransportList, List.sum_cons,
          inv_one, mul_one, condStepSite, Bool.cond_false] at hZ hrest ⊢
        rw [hZ, hrest, had_add]
      · simp only [↓reduceIte, signedStepsTransportList, List.sum_cons] at hW hZ hrest ⊢
        rw [hZ, hW, hrest, had_add]
    have htr_long : ∀ (W : G) (s : Site4D Nf) (α : Fin 4) (r1 r2 : List (G × F.lieAlg × Bool)),
        ((signedStepsTransportList F (g root * (W * U_bg (s, α)) *
          (g (shiftSite4D s α))⁻¹) r2).sum =
          faithfulAdjointConj F (g root) ((signedStepsTransportList F (W * U_bg (s, α)) r1).sum)) →
        (signedStepsTransportList F (g root * W *
          (g s)⁻¹) ((U_bg' (s, α), X' (s, α), true) :: r2)).sum =
          faithfulAdjointConj F (g root)
            ((signedStepsTransportList F W ((U_bg (s, α), X (s, α), true) :: r1)).sum) := by
      intro W s α r1 r2 hrest
      obtain ⟨hW, hZ⟩ := hstep_fwd W s α true
      simp only [↓reduceIte, condStepSite, Bool.cond_true] at hW hZ
      simp only [signedStepsTransportList, List.sum_cons]
      rw [hZ, hW, hrest, had_add]
    conv_lhs => arg 1; arg 2; rw [hW0]
    refine htr_f 1 y0 (σ' 0) (η' (σ' 0)) _ _ ?_
    refine htr_f _ y1 (σ' 1) (η' (σ' 1)) _ _ ?_
    refine htr_f _ y2 (σ' 2) (η' (σ' 2)) _ _ ?_
    refine htr_f _ y3 (σ' 3) (η' (σ' 3)) _ _ ?_
    have hy4' : condStepSite y3 (σ' 3) (η' (σ' 3)) = b0 := hy4
    rw [hy4']
    refine htr_long _ b0 ℓ.2 _ _ ?_
    refine htr_long _ b1 ℓ.2 _ _ ?_
    have hz4' : shiftSite4D b1 ℓ.2 = condStepSite z3 (σ' 3) (η' (σ' 3)) := hz4.symm
    rw [hz4']
    refine htr_b _ z3 (σ' 3) (η' (σ' 3)) _ _ ?_
    refine htr_b _ z2 (σ' 2) (η' (σ' 2)) _ _ ?_
    refine htr_b _ z1 (σ' 1) (η' (σ' 1)) _ _ ?_
    refine htr_b _ z0 (σ' 0) (η' (σ' 0)) _ _ ?_
    simp [signedStepsTransportList, had_zero]
  have hmean_cov : covStapledMeanCurl F U_bg' X' ℓ =
      faithfulAdjointConj F (g (dblSite4D (Nf := Nf) ℓ.1))
        (covStapledMeanCurl F U_bg X ℓ) := by
    unfold covStapledMeanCurl
    rw [had_smul, had_sum]
    congr 1; refine Finset.sum_congr rfl fun η' _ ↦ ?_
    rw [had_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ hpath_cov η' σ'
  refine ⟨hpath_cov η σ, hmean_cov, ?_⟩
  rw [hmean_cov]
  dsimp only [faithfulAdjointConj]
  rw [← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk]

/-- **`CSGK3d` (`stapledPathHolonomy_fluctuation_secondOrder_noAbg`):**
    Exact zero-`A_bg` 2nd-order unitary-transport expansion of
    `stapledPathHolonomy (rightExpPerturb F U_bg X) ℓ η σ * (V ℓ)⁻¹` around
    `H₀ := stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹` for arbitrary `U_bg`, `V`, and `X`
    with `∀ e, frobNorm (X e).1 ≤ M₀` and `20 * M₀ ≤ 1`:
    1. `frobNorm (covStapledPathCurl F U_bg X ℓ η σ).1 ≤ 10 * M₀`;
    2. `frobNorm (C₂) ≤ 50 * M₀ ^ 2` with `C₂ᴴ = -C₂`;
    3. `frobNorm (ρ(H(U_bg e^X) V⁻¹) - (1 + Z + (1/2) Z² + C₂) * ρ(H₀)) ≤ 4000 * M₀ ^ 3`. -/
theorem stapledPathHolonomy_fluctuation_secondOrder_noAbg
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U_bg : Link4D Nf → G) (V : Link4D Nc → G) (X : Link4D Nf → F.lieAlg)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₀ : 20 * M₀ ≤ 1)
    (hX : ∀ e : Link4D Nf, frobNorm (X e).1 ≤ M₀)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    let Z : Matrix (Fin d) (Fin d) ℂ := (covStapledPathCurl F U_bg X ℓ η σ).1
    let L_mat : List (Matrix (Fin d) (Fin d) ℂ) :=
      (signedStepsTransportList F 1 (stapledPathSteps F U_bg X ℓ η σ)).map Subtype.val
    let C₂ : Matrix (Fin d) (Fin d) ℂ := listOrderedComm2 L_mat
    let H₀ : G := stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹
    frobNorm Z ≤ 10 * M₀ ∧
    C₂ᴴ = -C₂ ∧
    frobNorm C₂ ≤ 50 * M₀ ^ 2 ∧
    frobNorm (F.rep.ρ (stapledPathHolonomy (rightExpPerturbLie F U_bg X) ℓ η σ * (V ℓ)⁻¹) -
      (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) * F.rep.ρ H₀) ≤ 4000 * M₀ ^ 3 := by
  intro Z L_mat C₂ H₀
  have htr_exact := signedSteps_transport_exact_csgk F (stapledPathSteps F U_bg X ℓ η σ) 1
  rw [one_mul, one_mul, (stapledPathSteps_prod_and_bg_csgk F U_bg X ℓ η σ).1,
    (stapledPathSteps_prod_and_bg_csgk F U_bg X ℓ η σ).2] at htr_exact
  -- Every element of `L_mat` is skew-Hermitian with norm `≤ M₀`, and `L_mat.length = 10`.
  have hL_len : L_mat.length = 10 := by
    have hlen_tr : ∀ (W : G) (steps : List (G × F.lieAlg × Bool)),
        (signedStepsTransportList F W steps).length = steps.length := by
      intro W steps; induction steps generalizing W with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨g, Y, b⟩; cases b <;> simp [signedStepsTransportList, ih]
    dsimp only [L_mat]
    rw [List.length_map, hlen_tr]
    rfl
  have hL_mem : ∀ A ∈ L_mat, Aᴴ = -A ∧ frobNorm A ≤ M₀ := by
    have hgen : ∀ (W : G) (steps : List (G × F.lieAlg × Bool)),
        (∀ s ∈ steps, frobNorm s.2.1.1 ≤ M₀) →
        ∀ Y ∈ signedStepsTransportList F W steps, Y.1ᴴ = -Y.1 ∧ frobNorm Y.1 ≤ M₀ := by
      intro W steps hsteps; induction steps generalizing W with
      | nil => intro Y hY; simp [signedStepsTransportList] at hY
      | cons hd tl ih =>
          rcases hd with ⟨g, Y₀, b⟩
          have hhd := hsteps (g, Y₀, b) List.mem_cons_self
          have htl := fun s hs ↦ hsteps s (List.mem_cons_of_mem _ hs)
          cases b <;> intro Y hY
          · simp only [signedStepsTransportList, List.mem_cons] at hY
            rcases hY with rfl | hY
            · refine ⟨F.hLie_skew _ (faithfulAdjointConj F W (-Y₀)).2, ?_⟩
              dsimp only [faithfulAdjointConj]
              rw [← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk,
                Submodule.coe_neg, frobNorm_neg]
              exact hhd
            · exact ih (W * g⁻¹) htl Y hY
          · simp only [signedStepsTransportList, List.mem_cons] at hY
            rcases hY with rfl | hY
            · refine ⟨F.hLie_skew _ (faithfulAdjointConj F (W * g) Y₀).2, ?_⟩
              dsimp only [faithfulAdjointConj]
              rw [← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk]
              exact hhd
            · exact ih (W * g) htl Y hY
    have hsteps_bd : ∀ s ∈ stapledPathSteps F U_bg X ℓ η σ, frobNorm s.2.1.1 ≤ M₀ := by
      have hf : ∀ (y : Site4D Nf) (α : Fin 4) (b dir : Bool),
          frobNorm ((if b then (U_bg (y, α), X (y, α), dir)
            else ((1 : G), (0 : F.lieAlg), dir) : G × F.lieAlg × Bool)).2.1.1 ≤ M₀ := by
        intro y α b dir
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, ZeroMemClass.coe_zero, frobNorm_zero]
          exact hM₀_nn
        · simp only [↓reduceIte]
          exact hX _
      intro s hs
      unfold stapledPathSteps at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hf _ _ _ true
      · exact hf _ _ _ true
      · exact hf _ _ _ true
      · exact hf _ _ _ true
      · exact hX _
      · exact hX _
      · exact hf _ _ _ false
      · exact hf _ _ _ false
      · exact hf _ _ _ false
      · exact hf _ _ _ false
    intro A hA
    rcases List.mem_map.mp hA with ⟨Y, hY, rfl⟩
    exact hgen 1 _ hsteps_bd Y hY
  have hsum_norm : (L_mat.map frobNorm).sum ≤ 10 * M₀ := by
    have hle : ∀ x ∈ L_mat.map frobNorm, x ≤ M₀ := fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨A, hA, rfl⟩; exact (hL_mem A hA).2
    have hbd : ∀ (L : List ℝ), (∀ x ∈ L, x ≤ M₀) → L.sum ≤ (L.length : ℝ) * M₀ := by
      intro L; induction L with
      | nil => intro _; simp
      | cons x tl ih =>
          intro h; simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := h x List.mem_cons_self
          have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
          linarith
    have h1 := hbd (L_mat.map frobNorm) hle
    rw [List.length_map, hL_len] at h1
    simpa using h1
  have hZ_eq : Z = L_mat.sum := by
    dsimp only [Z, covStapledPathCurl, L_mat]
    generalize signedStepsTransportList F 1 (stapledPathSteps F U_bg X ℓ η σ) = tr
    induction tr with
    | nil => rfl
    | cons Y tl ih => simp [List.sum_cons, ih]
  have hZ_bd : frobNorm Z ≤ 10 * M₀ := by
    rw [hZ_eq]
    have h1 : ∀ (L : List (Matrix (Fin d) (Fin d) ℂ)), frobNorm L.sum ≤ (L.map frobNorm).sum := by
      intro L; induction L with
      | nil => simp [frobNorm_zero]
      | cons A tl ih =>
          simp only [List.sum_cons, List.map_cons]
          exact (frobNorm_add_le A tl.sum).trans (by linarith)
    exact (h1 L_mat).trans hsum_norm
  have hC_skew : C₂ᴴ = -C₂ := listOrderedComm2_skew_csgk L_mat fun A hA ↦ (hL_mem A hA).1
  have hC_bd : frobNorm C₂ ≤ 50 * M₀ ^ 2 := by
    have h1 := listOrderedComm2_norm_le_csgk L_mat
    have hnn : 0 ≤ (L_mat.map frobNorm).sum := List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨A, _, rfl⟩; exact frobNorm_nonneg A
    have hsq : (L_mat.map frobNorm).sum ^ 2 ≤ (10 * M₀) ^ 2 :=
      pow_le_pow_left₀ hnn hsum_norm 2
    nlinarith
  refine ⟨hZ_bd, hC_skew, hC_bd, ?_⟩
  have hprod_eq : F.rep.ρ (stapledPathHolonomy (rightExpPerturbLie F U_bg X) ℓ η σ * (V ℓ)⁻¹) =
      (L_mat.map NormedSpace.exp).prod * F.rep.ρ H₀ := by
    dsimp only [H₀, L_mat]
    rw [F.rep.ρ_mul, F.rep.ρ_mul, htr_exact, Matrix.mul_assoc, List.map_map]
    rfl
  rw [hprod_eq, ← Matrix.sub_mul, frobNorm_rep_mul_right_csgk, hZ_eq]
  have h2 := list_exp_prod_secondOrder_csgk L_mat (fun A hA ↦ (hL_mem A hA).1) (by linarith)
  have hnn : 0 ≤ (L_mat.map frobNorm).sum := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨A, _, rfl⟩; exact frobNorm_nonneg A
  have hp3 : (L_mat.map frobNorm).sum ^ 3 ≤ (10 * M₀) ^ 3 :=
    pow_le_pow_left₀ hnn hsum_norm 3
  nlinarith

private lemma frobInner_skew_cube_eq_zero_csgk {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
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

private lemma skew_exp_frobNorm_sq_taylor_csgk {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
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
      frobInner_skew_cube_eq_zero_csgk hskew, mul_zero, zero_add]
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

set_option maxHeartbeats 3200000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CSGK3e` (`stapledLinkKer_fluctuation_gaussian_mean_sandwich_noAbg`):**
    Zero-`A_bg` two-sided Gaussian-block-fixing sandwich on `stapledLinkKer` at
    `U = rightExpPerturb F U_bg X` with **exact `O(a)` cancellation of the intra-bundle variance**
    and optional background PSD/skew split `1 - stapledRelMeanMat F U_bg V ℓ = H_bg - K_bg - R_bg`
    (take `H_bg = 0, K_bg = 0` for a general background, or pass `CSGK2d`'s split on `U_nt`!):
    leaves `-(a / 2) * frobNorm (covStapledMeanCurl F U_bg X ℓ).1 ^ 2 - Real.log (Z_free a)` up
    to pure `O(L_free * (ε_bg + M₀² + a * (‖K_bg‖² + M₀⁴)) + a * (r_bg + M₀ * h₀ + M₀³))` error! -/
theorem stapledLinkKer_fluctuation_gaussian_mean_sandwich_noAbg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    {a h₀ M₀ ε_bg k_bg r_bg : ℝ}
    (ha : 1 ≤ a) (hh₀ : 0 ≤ h₀) (hM₀_nn : 0 ≤ M₀) (hM₀ : 32 * M₀ ≤ 1)
    (hε_bg_nn : 0 ≤ ε_bg) (hk_bg_nn : 0 ≤ k_bg) (hr_bg_nn : 0 ≤ r_bg)
    (U_bg : Link4D Nf → G) (V : Link4D Nc → G) (X : Link4D Nf → F.lieAlg) (ℓ : Link4D Nc)
    (hbg_pt : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (F.rep.ρ (stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹) - 1) ≤ h₀)
    (hX : ∀ e : Link4D Nf, frobNorm (X e).1 ≤ M₀)
    (H_bg K_bg R_bg : Matrix (Fin d) (Fin d) ℂ)
    (hbg_split : 1 - stapledRelMeanMat F U_bg V ℓ = H_bg - K_bg - R_bg)
    (hH_bg : ∀ u : G, 0 ≤ (H_bgᴴ * (1 - F.rep.ρ u)).trace.re ∧
      (H_bgᴴ * (1 - F.rep.ρ u)).trace.re ≤ ε_bg * ((d : ℝ) - F.wilsonPlaq u))
    (hK_bg_skew : K_bgᴴ = -K_bg) (hK_bg_bd : frobNorm K_bg ≤ k_bg)
    (hR_bg_bd : frobNorm R_bg ≤ r_bg)
    (hsmall : ε_bg + 200 * M₀ ^ 2 + (r_bg + 30 * M₀ * h₀ + 12000 * M₀ ^ 3) +
      a * (k_bg + 100 * M₀ ^ 2) ^ 2 ≤ 1 / 2) :
    let U := rightExpPerturbLie F U_bg X
    let Z_bar : Matrix (Fin d) (Fin d) ℂ := (covStapledMeanCurl F U_bg X ℓ).1
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let r_rem : ℝ := r_bg + 30 * M₀ * h₀ + 12000 * M₀ ^ 3
    let ε_tot : ℝ := ε_bg + 200 * M₀ ^ 2 + r_rem + a * (k_bg + 100 * M₀ ^ 2) ^ 2
    |Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (V ℓ)) +
        Real.log (freeLinkPartition G F a) +
        (a / 2 : ℝ) * frobNorm Z_bar ^ 2| ≤
      2 * ε_tot * L_free +
      a * (r_rem / 2 + 10 * M₀ * r_rem + 10 * M₀ * (k_bg + 100 * M₀ ^ 2) +
        50 * M₀ ^ 2 * (ε_bg + 200 * M₀ ^ 2) + 6000 * M₀ ^ 4) := by
  intro U Z_bar L_free r_rem ε_tot
  have ha_pos : 0 < a := by linarith
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZh_pos : 0 < freeLinkPartition G F (a / 2) := (freeLinkPartition_pos G F (a / 2)).1
  have hL_nn : 0 ≤ L_free :=
    Real.log_nonneg ((one_le_div hZa_pos).mpr (freeLinkPartition_anti_csgk G F (by linarith)))
  have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hZbar_skew : Z_barᴴ = -Z_bar := F.hLie_skew _ (covStapledMeanCurl F U_bg X ℓ).2
  -- Bound `‖Z_bar‖_F ≤ 10 * M₀` and shift `CSGK1b` by `g_ℓ := expElemFaithful F Z_bar`.
  have hZ_each : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (covStapledPathCurl F U_bg X ℓ η σ).1 ≤ 10 * M₀ := fun η _ σ ↦
    (stapledPathHolonomy_fluctuation_secondOrder_noAbg F U_bg V X hM₀_nn (by linarith) hX ℓ η σ).1
  have hM32 : M₀ ≤ 1 / 32 := by linarith
  have hMsq : M₀ ^ 2 ≤ (1 / 32) * M₀ := by
    have h := mul_le_mul_of_nonneg_left hM32 hM₀_nn
    nlinarith
  have hMcu : M₀ ^ 3 ≤ (1 / 1024) * M₀ := by
    have h := mul_le_mul_of_nonneg_left hMsq hM₀_nn
    nlinarith
  have hZbar_coe : Z_bar = (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2,
      ∑ σ : Equiv.Perm (Fin 4), (covStapledPathCurl F U_bg X ℓ η σ).1 := by
    dsimp only [Z_bar]; unfold covStapledMeanCurl
    simp only [Submodule.coe_smul, Submodule.coe_sum]
  have hZbar_bd : frobNorm Z_bar ≤ 10 * M₀ := by
    rw [hZbar_coe, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
    calc (1 / 192 : ℝ) * frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            (covStapledPathCurl F U_bg X ℓ η σ).1)
        ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), (10 * M₀) :=
          mul_le_mul_of_nonneg_left
            ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦
              (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hZ_each η hη σ)))
            (by norm_num)
      _ = 10 * M₀ := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]; ring
  let g_ℓ : G := expElemFaithful F Z_bar (covStapledMeanCurl F U_bg X ℓ).2
  have hg_rep : F.rep.ρ g_ℓ = NormedSpace.exp Z_bar := rep_expElemFaithful F _ _
  have hginv_rep : (F.rep.ρ g_ℓ)ᴴ = NormedSpace.exp (-Z_bar) := by
    rw [hg_rep, ← Matrix.exp_conjTranspose, hZbar_skew]
  -- Numerator quadratic defect bound: `|(d - F.wilsonPlaq g_ℓ) - (1/2) ‖Z_bar‖²| ≤ 6000 M₀⁴`.
  have hg_def_bd : |((d : ℝ) - F.wilsonPlaq g_ℓ) - (1 / 2 : ℝ) * frobNorm Z_bar ^ 2| ≤
      6000 * M₀ ^ 4 := by
    rw [wilsonDefect_eq_half_frobNorm_sq_csgk F g_ℓ, hg_rep]
    have h4 := skew_exp_frobNorm_sq_taylor_csgk hZbar_skew
    have hp4 : frobNorm Z_bar ^ 4 ≤ (10 * M₀) ^ 4 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) hZbar_bd 4
    have h1 : (1 / 2 : ℝ) * frobNorm (NormedSpace.exp Z_bar - 1) ^ 2 -
        (1 / 2 : ℝ) * frobNorm Z_bar ^ 2 =
        (1 / 2 : ℝ) * (frobNorm (NormedSpace.exp Z_bar - 1) ^ 2 - frobNorm Z_bar ^ 2) := by ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  have hg_def_le : (d : ℝ) - F.wilsonPlaq g_ℓ ≤ 50 * M₀ ^ 2 := by
    rw [wilsonDefect_eq_half_frobNorm_sq_csgk F g_ℓ, hg_rep]
    have h1 := (skew_exp_sub_one_frobNorm_le_csgk hZbar_skew).trans hZbar_bd
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
    nlinarith
  have hg_sub_le : frobNorm (1 - (F.rep.ρ g_ℓ)ᴴ) ≤ 10 * M₀ := by
    rw [frobNorm_sub_rev, ← frobNorm_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hg_rep]
    exact (skew_exp_sub_one_frobNorm_le_csgk hZbar_skew).trans hZbar_bd
  -- Decompose `E_g := 1 - (F.rep.ρ g_ℓ)ᴴ * stapledRelMeanMat F U V ℓ = H_tot - K_tot - R_tot`.
  let Z_of : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun η σ ↦
    (covStapledPathCurl F U_bg X ℓ η σ).1
  let L_of : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → List (Matrix (Fin d) (Fin d) ℂ) := fun η σ ↦
    (signedStepsTransportList F 1 (stapledPathSteps F U_bg X ℓ η σ)).map Subtype.val
  let C₂_of : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun η σ ↦
    listOrderedComm2 (L_of η σ)
  let H_var : Matrix (Fin d) (Fin d) ℂ :=
    ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      ((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar))
  let K_fluct : Matrix (Fin d) (Fin d) ℂ :=
    ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      (C₂_of η σ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_of η σ - Z_of η σ * Z_bar))
  let E_g : Matrix (Fin d) (Fin d) ℂ := 1 - (F.rep.ρ g_ℓ)ᴴ * stapledRelMeanMat F U V ℓ
  let H_tot : Matrix (Fin d) (Fin d) ℂ := H_bg + H_var
  let K_tot : Matrix (Fin d) (Fin d) ℂ := K_bg + K_fluct
  let R_tot : Matrix (Fin d) (Fin d) ℂ := H_tot - K_tot - E_g
  have hEg_split : E_g = H_tot - K_tot - R_tot := by dsimp only [R_tot]; abel
  -- Bound `H_tot`, `K_tot`, and `R_tot`.
  have hH_tot : ∀ u : G, 0 ≤ (H_totᴴ * (1 - F.rep.ρ u)).trace.re ∧
      (H_totᴴ * (1 - F.rep.ρ u)).trace.re ≤ (ε_bg + 200 * M₀ ^ 2) * ((d : ℝ) - F.wilsonPlaq u) := by
    intro u
    have hH_var_herm : H_varᴴ = H_var := by
      dsimp only [H_var]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_sum]
      congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hHv : 0 ≤ (H_varᴴ * (1 - F.rep.ρ u)).trace.re ∧
        (H_varᴴ * (1 - F.rep.ρ u)).trace.re ≤ (200 * M₀ ^ 2) * ((d : ℝ) - F.wilsonPlaq u) := by
      rw [hH_var_herm]; dsimp only [H_var]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          0 ≤ ((((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar))) *
                (1 - F.rep.ρ u)).trace.re ∧
          ((((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar))) *
                (1 - F.rep.ρ u)).trace.re ≤ (200 * M₀ ^ 2) * ((d : ℝ) - F.wilsonPlaq u) := by
        intro η hη σ
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hb := hermitian_psd_re_trace_one_sub_unitary_bounds F (Z_of η σ - Z_bar) u
        have hdiff : frobNorm (Z_of η σ - Z_bar) ≤ 20 * M₀ :=
          (frobNorm_sub_le _ _).trans (by linarith [hZ_each η hη σ, hZbar_bd])
        have hsq : frobNorm (Z_of η σ - Z_bar) ^ 2 ≤ 400 * M₀ ^ 2 := by
          have := pow_le_pow_left₀ (frobNorm_nonneg _) hdiff 2; nlinarith
        refine ⟨mul_nonneg (by norm_num) hb.1, ?_⟩
        have hdef := wilsonDefect_nonneg_csgk F u
        nlinarith [hb.2]
      simp_rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun η hη ↦
          Finset.sum_nonneg fun σ _ ↦ (hterm η hη σ).1), ?_⟩
      calc (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), _
          ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              ((200 * M₀ ^ 2) * ((d : ℝ) - F.wilsonPlaq u)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ (hterm η hη σ).2)
              (by norm_num)
        _ = (200 * M₀ ^ 2) * ((d : ℝ) - F.wilsonPlaq u) := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D ℓ.2,
              nsmul_eq_mul]; ring
    dsimp only [H_tot]
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    exact ⟨by linarith [(hH_bg u).1, hHv.1], by linarith [(hH_bg u).2, hHv.2]⟩
  have hK_tot_skew : K_totᴴ = -K_tot := by
    have hKf_skew : K_fluctᴴ = -K_fluct := by
      dsimp only [K_fluct]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_sum, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun η hη ↦ ?_
      rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hC_sk := (stapledPathHolonomy_fluctuation_secondOrder_noAbg F U_bg V X hM₀_nn
        (by linarith) hX ℓ η σ).2.1
      have hZ_sk : (Z_of η σ)ᴴ = -(Z_of η σ) := F.hLie_skew _ (covStapledPathCurl F U_bg X ℓ η σ).2
      rw [Matrix.conjTranspose_sub, hC_sk, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hZbar_skew, hZ_sk]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub, smul_sub]
      abel
    dsimp only [K_tot]; rw [Matrix.conjTranspose_add, hK_bg_skew, hKf_skew]; abel
  have hK_tot_bd : frobNorm K_tot ≤ k_bg + 100 * M₀ ^ 2 := by
    have hKf_bd : frobNorm K_fluct ≤ 100 * M₀ ^ 2 := by
      -- Note `∑ (Z_bar * Z - Z * Z_bar) = 0` since `avg(Z) = Z_bar` and `Z_bar * Z_bar - Z_bar *
      -- Z_bar = 0`!
      -- Even simpler: direct triangle bound `‖C₂‖ ≤ 50 M₀²` and `‖(1/2)[Z_bar, Z]‖` has `avg = 0`!
      have hcomm_avg0 : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_of η σ - Z_of η σ * Z_bar)) = 0 := by
        simp_rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul]
        have hsum_Z : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), Z_of η σ) =
            (192 : ℂ) • Z_bar := by
          have hreal : ∀ B : Matrix (Fin d) (Fin d) ℂ,
              (192 : ℂ) • ((1 / 192 : ℝ) • B) = B := fun B ↦ by
            ext i j
            simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
            push_cast; ring
          rw [hZbar_coe, hreal]
        rw [hsum_Z, Matrix.mul_smul, Matrix.smul_mul, sub_self, smul_zero]
      have hKf_eq : K_fluct = ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2,
          ∑ σ : Equiv.Perm (Fin 4), C₂_of η σ := by
        dsimp only [K_fluct]
        congr 1
        simp only [Finset.sum_sub_distrib, hcomm_avg0, sub_zero]
      rw [hKf_eq]
      change frobNorm ((1 / 192 : ℝ) • _) ≤ _
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
      calc (1 / 192 : ℝ) * frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), C₂_of η σ)
          ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (50 * M₀ ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦
                (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦
                  (stapledPathHolonomy_fluctuation_secondOrder_noAbg F U_bg V X hM₀_nn
                    (by linarith) hX ℓ η σ).2.2.1)))
              (by norm_num)
        _ = 50 * M₀ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D ℓ.2,
              nsmul_eq_mul]; ring
        _ ≤ 100 * M₀ ^ 2 := by nlinarith [sq_nonneg M₀]
    exact (frobNorm_add_le K_bg K_fluct).trans (by linarith)
  have hR_tot_bd : frobNorm R_tot ≤ r_rem := by
    -- Express `R_tot = R_bg + ((F.rep.ρ g_ℓ)ᴴ - 1) * (1 - M_rel_bg) + avg(path_err)`.
    -- Actually `E_g = (1 - M_rel_bg) + (1 - (F.rep.ρ g_ℓ)ᴴ * M_rel_U) - (1 - M_rel_bg)`
    -- `= (H_bg - K_bg - R_bg) + ((1 - (F.rep.ρ g_ℓ)ᴴ) * (1 - M_rel_bg)) + (F.rep.ρ g_ℓ)ᴴ *
    -- (M_rel_bg - M_rel_U)`?
    -- Check exact identity:
    -- `E_g = 1 - ρ(g)ᴴ M_U = (1 - M_bg) + (1 - ρ(g)ᴴ) * (M_bg - 1) + (1 - ρ(g)ᴴ) + ρ(g)ᴴ * (M_bg -
    -- M_U)`
    --      `= (1 - M_bg) + (1 - ρ(g)ᴴ) * (M_bg - 1) + avg((1 - ρ(g)ᴴ * (∏ exp Z_j)) * ρ(H₀) +
    -- (ρ(g)ᴴ - 1) * (1 - ρ(H₀)))`
    -- Cleanest exact algebra:
    -- `1 - ρ(g)ᴴ M_U = (1 - M_bg) + (1 / 192) ∑ (1 - ρ(g)ᴴ * P_path) * ρ(H₀)`!
    -- Wait: `(1 - M_bg) + avg((1 - ρ(g)ᴴ P_path) ρ(H₀)) = 1 - avg(ρ(H₀)) + avg(ρ(H₀)) - avg(ρ(g)ᴴ
    -- P_path ρ(H₀)) = 1 - ρ(g)ᴴ M_U`!!
    -- OH!! THAT IS IDENTICALLY TRUE WITH ZERO EXTRA TERMS!!
    have hR_id : R_tot = R_bg + ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2,
        ∑ σ : Equiv.Perm (Fin 4),
          (((F.rep.ρ g_ℓ)ᴴ * F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) -
              F.rep.ρ (stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹)) -
            ((Z_of η σ - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar)) +
              (C₂_of η σ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_of η σ - Z_of η σ * Z_bar)))) := by
      have havg_Zdiff : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (Z_of η σ - Z_bar)) = 0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_p,
          card_faceOffsets4D ℓ.2]
        have hsum_Z : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), Z_of η σ) =
            (192 : ℂ) • Z_bar := by
          have hreal : ∀ B : Matrix (Fin d) (Fin d) ℂ,
              (192 : ℂ) • ((1 / 192 : ℝ) • B) = B := fun B ↦ by
            ext i j
            simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
            push_cast; ring
          rw [hZbar_coe, hreal]
        rw [hsum_Z]
        have h824 : (8 : ℕ) • ((24 : ℕ) • Z_bar) = (192 : ℂ) • Z_bar := by
          rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]; norm_num
        rw [h824, sub_self]
      have hM_avg : ∀ U' : Link4D Nf → G, stapledRelMeanMat F U' V ℓ =
          ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            F.rep.ρ (stapledPathHolonomy U' ℓ η σ * (V ℓ)⁻¹) := fun U' ↦ by
        unfold stapledRelMeanMat stapledMeanMat
        rw [Matrix.smul_mul, Matrix.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [F.rep.ρ_mul, F.rep.ρ_inv]
      dsimp only [R_tot, H_tot, K_tot, E_g]
      have hE_rew : 1 - (F.rep.ρ g_ℓ)ᴴ * stapledRelMeanMat F U V ℓ =
          (H_bg - K_bg - R_bg) -
            ((F.rep.ρ g_ℓ)ᴴ * stapledRelMeanMat F U V ℓ - stapledRelMeanMat F U_bg V ℓ) := by
        rw [← hbg_split]; abel
      rw [hE_rew]
      have hsimp : H_bg + H_var - (K_bg + K_fluct) -
          (H_bg - K_bg - R_bg - ((F.rep.ρ g_ℓ)ᴴ * stapledRelMeanMat F U V ℓ -
            stapledRelMeanMat F U_bg V ℓ)) =
          R_bg + (((F.rep.ρ g_ℓ)ᴴ * stapledRelMeanMat F U V ℓ - stapledRelMeanMat F U_bg V ℓ) +
            H_var - K_fluct) := by abel
      rw [hsimp]; congr 1
      rw [hM_avg U, hM_avg U_bg, Matrix.mul_smul, Matrix.mul_sum]
      simp_rw [Matrix.mul_sum]
      dsimp only [H_var, K_fluct]
      rw [← smul_sub, ← smul_add, ← smul_sub]
      congr 1
      have hsplit_sum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (((F.rep.ρ g_ℓ)ᴴ * F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) -
              F.rep.ρ (stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹)) -
            ((Z_of η σ - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar)) +
              (C₂_of η σ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_of η σ - Z_of η σ * Z_bar))))) =
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              (F.rep.ρ g_ℓ)ᴴ * F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹)) -
            (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              F.rep.ρ (stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹)) -
            ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), (Z_of η σ - Z_bar)) -
              (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                ((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar))) +
              (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                (C₂_of η σ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_of η σ - Z_of η σ * Z_bar)))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplit_sum, havg_Zdiff]
      abel
    -- Bound each `(η, σ)` summand in `hR_id` by `30 * M₀ * h₀ + 12000 * M₀ ^ 3`.
    have hpt_err : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm (((F.rep.ρ g_ℓ)ᴴ * F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) -
            F.rep.ρ (stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹)) -
          ((Z_of η σ - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar)) +
            (C₂_of η σ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_of η σ - Z_of η σ * Z_bar)))) ≤
          30 * M₀ * h₀ + 12000 * M₀ ^ 3 := by
      intro η hη σ
      set Z := Z_of η σ
      set C₂ := C₂_of η σ
      set H₀ := stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹
      set P := F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) * (F.rep.ρ H₀)ᴴ
      have hZ_sk : Zᴴ = -Z := F.hLie_skew _ (covStapledPathCurl F U_bg X ℓ η σ).2
      have hZd_sk : (Z - Z_bar)ᴴ = -(Z - Z_bar) := by
        rw [Matrix.conjTranspose_sub, hZ_sk, hZbar_skew]; abel
      have hP_unit : F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) = P * F.rep.ρ H₀ := by
        dsimp only [P]
        rw [Matrix.mul_assoc, ← F.rep.ρ_inv, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one,
          Matrix.mul_one]
      have hP_sub : frobNorm (P - (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) ≤ 4000 * M₀ ^ 3 := by
        have h2 := (stapledPathHolonomy_fluctuation_secondOrder_noAbg F U_bg V X hM₀_nn
          (by linarith) hX ℓ η σ).2.2.2
        have heq : (P - (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) * F.rep.ρ H₀ =
            F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) -
              (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) * F.rep.ρ H₀ := by
          rw [Matrix.sub_mul, ← hP_unit]
        rw [← frobNorm_rep_mul_right_csgk F _ H₀, heq]; exact h2
      have hZ_bd := hZ_each η hη σ
      have hC_bd := (stapledPathHolonomy_fluctuation_secondOrder_noAbg F U_bg V X hM₀_nn
        (by linarith) hX ℓ η σ).2.2.1
      have hP_1 : frobNorm (P - 1) ≤ 18 * M₀ := by
        have hsp : P - 1 = (P - (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) +
            Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂ := by abel
        rw [hsp]
        have hzz : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * Z)) ≤ 50 * M₀ ^ 2 := by
          change frobNorm ((1 / 2 : ℝ) • _) ≤ _
          rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hm :=
            (frobNorm_mul_le Z Z).trans (by nlinarith [frobNorm_nonneg Z] : frobNorm Z *
          frobNorm Z ≤ (10 * M₀) ^ 2)
          nlinarith
        have t1 := frobNorm_add_le ((P - (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) +
          Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z)) C₂
        have t2 := frobNorm_add_le ((P - (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) + Z)
          (((1 / 2 : ℝ) : ℂ) • (Z * Z))
        have t3 := frobNorm_add_le (P - (1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) Z
        linarith
      have hgP_1 : frobNorm ((F.rep.ρ g_ℓ)ᴴ * P - 1) ≤ 30 * M₀ := by
        have hsp : (F.rep.ρ g_ℓ)ᴴ * P - 1 = (F.rep.ρ g_ℓ)ᴴ * (P - 1) + ((F.rep.ρ g_ℓ)ᴴ - 1) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hsp]
        have ht := frobNorm_add_le ((F.rep.ρ g_ℓ)ᴴ * (P - 1)) ((F.rep.ρ g_ℓ)ᴴ - 1)
        have hu : frobNorm ((F.rep.ρ g_ℓ)ᴴ * (P - 1)) = frobNorm (P - 1) := by
          rw [← F.rep.ρ_inv, frobNorm_rep_mul_left_csgk]
        have hrev : frobNorm ((F.rep.ρ g_ℓ)ᴴ - 1) = frobNorm (1 - (F.rep.ρ g_ℓ)ᴴ) :=
          frobNorm_sub_rev _ _
        linarith
      -- Split `(ρ(g)ᴴ P - 1) * ρ(H₀) = (ρ(g)ᴴ P - 1) + (ρ(g)ᴴ P - 1) * (ρ(H₀) - 1)`.
      have hsplit_H0 : (F.rep.ρ g_ℓ)ᴴ * F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) -
          F.rep.ρ H₀ =
          ((F.rep.ρ g_ℓ)ᴴ * P - 1) + ((F.rep.ρ g_ℓ)ᴴ * P - 1) * (F.rep.ρ H₀ - 1) := by
        rw [hP_unit]
        have hx : ((F.rep.ρ g_ℓ)ᴴ * P - 1) * (F.rep.ρ H₀ - 1) =
            (F.rep.ρ g_ℓ)ᴴ * (P * F.rep.ρ H₀) - F.rep.ρ H₀ - ((F.rep.ρ g_ℓ)ᴴ * P - 1) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        rw [hx]; abel
      have hcross_H0 : frobNorm (((F.rep.ρ g_ℓ)ᴴ * P - 1) * (F.rep.ρ H₀ - 1)) ≤ 30 * M₀ * h₀ :=
        (frobNorm_mul_le _ _).trans (mul_le_mul hgP_1 (hbg_pt η hη σ) (frobNorm_nonneg _)
          (by positivity))
      -- Bound `‖ρ(g)ᴴ P - 1 - ((Z - Z_bar) + (1/2)(Z - Z_bar)² + C₂ - (1/2)[Z_bar, Z])‖_F ≤ 12000
      -- M₀³`.
      let T_g : Matrix (Fin d) (Fin d) ℂ := 1 - Z_bar + ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar)
      let R_g : Matrix (Fin d) (Fin d) ℂ := (F.rep.ρ g_ℓ)ᴴ - T_g
      let T_P : Matrix (Fin d) (Fin d) ℂ := 1 + Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂
      let R_P : Matrix (Fin d) (Fin d) ℂ := P - T_P
      have hR_g : frobNorm R_g ≤ 1000 * M₀ ^ 3 := by
        dsimp only [R_g, T_g]; rw [hginv_rep]
        have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) (-Z_bar)
        have ht3 : expTaylorPoly 3 (-Z_bar) = 1 - Z_bar + ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar) := by
          have hhalf : (1 / 2 : ℝ) • (Z_bar * Z_bar) = ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar) := by
            ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [expTaylorPoly_three, pow_two, neg_mul_neg, hhalf]; abel
        rw [ht3, frobNorm_neg] at hrem
        have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
        rw [hf3] at hrem
        have hexp : Real.exp (frobNorm Z_bar) ≤ 4 :=
          (Real.exp_le_exp.mpr (hZbar_bd.trans (by linarith : 10 * M₀ ≤ 1))).trans
            (by linarith [Real.exp_one_lt_d9])
        have hp3 : frobNorm Z_bar ^ 3 ≤ (10 * M₀) ^ 3 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hZbar_bd 3
        have hfz : 0 ≤ frobNorm Z_bar ^ 3 := pow_nonneg (frobNorm_nonneg _) 3
        have hstep : (1 / 6 : ℝ) * frobNorm Z_bar ^ 3 * Real.exp (frobNorm Z_bar) ≤
            (1 / 6 : ℝ) * frobNorm Z_bar ^ 3 * 4 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num) hfz)
        have hcube : (10 * M₀) ^ 3 = 1000 * M₀ ^ 3 := by ring
        linarith [pow_nonneg hM₀_nn 3]
      have hcore : frobNorm (((F.rep.ρ g_ℓ)ᴴ * P - 1) -
          ((Z - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar)ᴴ * (Z - Z_bar)) +
            (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar)))) ≤ 12000 * M₀ ^ 3 := by
        have hsq_id : -(((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar)ᴴ * (Z - Z_bar))) =
            ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar) * (Z - Z_bar)) := by
          rw [hZd_sk, Matrix.neg_mul, smul_neg, neg_neg]
        have halg : ((F.rep.ρ g_ℓ)ᴴ * P - 1) -
            ((Z - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar)ᴴ * (Z - Z_bar)) +
              (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar))) =
            (F.rep.ρ g_ℓ)ᴴ * R_P + R_g + R_g * (P - 1) - R_g * R_P -
              Z_bar * (((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) +
              ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar) * (Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) := by
          have hP1 : P = T_P + R_P := by dsimp only [R_P]; abel
          have hg1 : (F.rep.ρ g_ℓ)ᴴ = T_g + R_g := by dsimp only [R_g]; abel
          have hTprod : T_g * T_P - 1 =
              ((Z - Z_bar) + ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar) * (Z - Z_bar)) +
                (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar))) -
              Z_bar * (((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) +
              ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar) * (Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) := by
            dsimp only [T_g, T_P]
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
              Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
              smul_sub, Matrix.mul_assoc]
            push_cast
            module
          have hTP_eq : T_P = 1 + (P - 1) - R_P := by dsimp only [R_P]; abel
          calc ((F.rep.ρ g_ℓ)ᴴ * P - 1) -
                ((Z - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar)ᴴ * (Z - Z_bar)) +
                  (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar)))
              = ((F.rep.ρ g_ℓ)ᴴ * (T_P + R_P) - 1) -
                ((Z - Z_bar) + ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar) * (Z - Z_bar)) +
                  (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar))) := by
                    rw [← hP1, sub_eq_add_neg (Z - Z_bar), hsq_id]
            _ = (T_g * T_P - 1) + R_g * (1 + (P - 1) - R_P) + (F.rep.ρ g_ℓ)ᴴ * R_P -
                ((Z - Z_bar) + ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar) * (Z - Z_bar)) +
                  (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar))) := by
                    rw [Matrix.mul_add, hg1, Matrix.add_mul, ← hTP_eq]; abel
            _ = _ := by
                    have hRg : R_g * (1 + (P - 1) - R_P) =
                        R_g + R_g * (P - 1) - R_g * R_P := by
                      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one]
                    rw [hTprod, hRg]; abel
        rw [halg]
        have b1 : frobNorm ((F.rep.ρ g_ℓ)ᴴ * R_P) ≤ 4000 * M₀ ^ 3 := by
          rw [← F.rep.ρ_inv, frobNorm_rep_mul_left_csgk]; exact hP_sub
        have b2 : frobNorm (R_g * (P - 1)) ≤ 1000 * M₀ ^ 3 := by
          have h := (frobNorm_mul_le _ _).trans (mul_le_mul hR_g hP_1 (frobNorm_nonneg _) (by
            positivity))
          nlinarith [pow_nonneg hM₀_nn 3]
        have b3 : frobNorm (R_g * R_P) ≤ 1000 * M₀ ^ 3 := by
          have h := (frobNorm_mul_le _ _).trans (mul_le_mul hR_g hP_sub (frobNorm_nonneg _) (by
            positivity))
          have hm3 : M₀ ^ 3 ≤ 1 / 4000 := by
            have h1 : M₀ ≤ 1 / 32 := by linarith
            have h2 := pow_le_pow_left₀ hM₀_nn h1 3
            nlinarith
          nlinarith [pow_nonneg hM₀_nn 3]
        have b4 : frobNorm (Z_bar * (((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) ≤ 1000 * M₀ ^ 3 := by
          have hzz : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * Z)) ≤ 50 * M₀ ^ 2 := by
            change frobNorm ((1 / 2 : ℝ) • _) ≤ _
            rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hm :=
              (frobNorm_mul_le Z Z).trans (by nlinarith [frobNorm_nonneg Z] : frobNorm Z *
            frobNorm Z ≤ (10 * M₀) ^ 2)
            nlinarith
          have hm : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) ≤ 100 * M₀ ^ 2 :=
            (frobNorm_add_le _ _).trans (by linarith)
          have hprod : frobNorm Z_bar * frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) ≤
              (10 * M₀) * (100 * M₀ ^ 2) :=
            mul_le_mul hZbar_bd hm (frobNorm_nonneg _) (mul_nonneg (by norm_num) hM₀_nn)
          have hfin : (10 * M₀) * (100 * M₀ ^ 2) = 1000 * M₀ ^ 3 := by ring
          exact (frobNorm_mul_le _ _).trans (hprod.trans_eq hfin)
        have b5 : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar) *
            (Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂)) ≤ 1000 * M₀ ^ 3 := by
          have hzzb : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar)) ≤ 50 * M₀ ^ 2 := by
            change frobNorm ((1 / 2 : ℝ) • _) ≤ _
            rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hm := (frobNorm_mul_le Z_bar Z_bar).trans
              (by nlinarith [frobNorm_nonneg Z_bar] : frobNorm Z_bar * frobNorm Z_bar ≤
                (10 * M₀) ^ 2)
            nlinarith
          have hzz : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z * Z)) ≤ 50 * M₀ ^ 2 := by
            change frobNorm ((1 / 2 : ℝ) • _) ≤ _
            rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hm :=
              (frobNorm_mul_le Z Z).trans (by nlinarith [frobNorm_nonneg Z] : frobNorm Z *
            frobNorm Z ≤ (10 * M₀) ^ 2)
            nlinarith
          have hmid : frobNorm (Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) ≤ 20 * M₀ := by
            have t1 := frobNorm_add_le (Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z)) C₂
            have t2 := frobNorm_add_le Z (((1 / 2 : ℝ) : ℂ) • (Z * Z))
            linarith
          have hprod : frobNorm (((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar)) *
              frobNorm (Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂) ≤ (50 * M₀ ^ 2) * (20 * M₀) :=
            mul_le_mul hzzb hmid (frobNorm_nonneg _) (by positivity)
          have hfin : (50 * M₀ ^ 2) * (20 * M₀) = 1000 * M₀ ^ 3 := by ring
          exact (frobNorm_mul_le _ _).trans (hprod.trans_eq hfin)
        have t1 := frobNorm_add_le ((F.rep.ρ g_ℓ)ᴴ * R_P + R_g + R_g * (P - 1) - R_g * R_P -
          Z_bar * (((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂))
          (((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_bar) * (Z + ((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂))
        have t2 := frobNorm_sub_le ((F.rep.ρ g_ℓ)ᴴ * R_P + R_g + R_g * (P - 1) - R_g * R_P)
          (Z_bar * (((1 / 2 : ℝ) : ℂ) • (Z * Z) + C₂))
        have t3 := frobNorm_sub_le ((F.rep.ρ g_ℓ)ᴴ * R_P + R_g + R_g * (P - 1)) (R_g * R_P)
        have t4 := frobNorm_add_le ((F.rep.ρ g_ℓ)ᴴ * R_P + R_g) (R_g * (P - 1))
        have t5 := frobNorm_add_le ((F.rep.ρ g_ℓ)ᴴ * R_P) R_g
        linarith [pow_nonneg hM₀_nn 3]
      rw [hsplit_H0]
      have hre : ((F.rep.ρ g_ℓ)ᴴ * P - 1) + ((F.rep.ρ g_ℓ)ᴴ * P - 1) * (F.rep.ρ H₀ - 1) -
          ((Z - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar)ᴴ * (Z - Z_bar)) +
            (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar))) =
          (((F.rep.ρ g_ℓ)ᴴ * P - 1) -
            ((Z - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z - Z_bar)ᴴ * (Z - Z_bar)) +
              (C₂ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z - Z * Z_bar)))) +
          ((F.rep.ρ g_ℓ)ᴴ * P - 1) * (F.rep.ρ H₀ - 1) := by abel
      rw [hre]
      exact (frobNorm_add_le _ _).trans (by linarith)
    rw [hR_id]
    have havg_bd : frobNorm (((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2,
        ∑ σ : Equiv.Perm (Fin 4),
          (((F.rep.ρ g_ℓ)ᴴ * F.rep.ρ (stapledPathHolonomy U ℓ η σ * (V ℓ)⁻¹) -
              F.rep.ρ (stapledPathHolonomy U_bg ℓ η σ * (V ℓ)⁻¹)) -
            ((Z_of η σ - Z_bar) - ((1 / 2 : ℝ) : ℂ) • ((Z_of η σ - Z_bar)ᴴ * (Z_of η σ - Z_bar)) +
              (C₂_of η σ - ((1 / 2 : ℝ) : ℂ) • (Z_bar * Z_of η σ - Z_of η σ * Z_bar))))) ≤
        30 * M₀ * h₀ + 12000 * M₀ ^ 3 := by
      change frobNorm ((1 / 192 : ℝ) • _) ≤ _
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
      calc (1 / 192 : ℝ) * frobNorm _
          ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              (30 * M₀ * h₀ + 12000 * M₀ ^ 3) :=
            mul_le_mul_of_nonneg_left
              ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦
                (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hpt_err η hη σ)))
              (by norm_num)
        _ = 30 * M₀ * h₀ + 12000 * M₀ ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D ℓ.2,
              nsmul_eq_mul]; ring
    exact (frobNorm_add_le _ _).trans (by dsimp only [r_rem]; linarith)
  -- Apply `CSGK1b` at `g = g_ℓ`, bound numerator tilt + denominator tilt.
  have hfac := stapledLinkKer_shifted_exact_factorization G F a U V ℓ g_ℓ
  dsimp only at hfac
  let D_int : ℝ := ∫ u : G, Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u) +
    a * (E_gᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)
  have hker_eq : stapledLinkKer G F.wilsonPlaq a U ℓ (V ℓ) =
      Real.exp (-a * ((d : ℝ) - F.wilsonPlaq g_ℓ) +
        a * (E_gᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re) / D_int := hfac
  have hD_pos : 0 < D_int := by
    have hk_pos := stapledLinkKer_pos G F.continuous_wilsonPlaq a U ℓ (V ℓ)
    rw [hker_eq] at hk_pos
    exact (div_pos_iff_of_pos_left (Real.exp_pos _)).mp hk_pos
  have hlog_ker : Real.log (stapledLinkKer G F.wilsonPlaq a U ℓ (V ℓ)) +
      Real.log (freeLinkPartition G F a) + (a / 2 : ℝ) * frobNorm Z_bar ^ 2 =
      -a * (((d : ℝ) - F.wilsonPlaq g_ℓ) - (1 / 2 : ℝ) * frobNorm Z_bar ^ 2) +
      a * (E_gᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re -
      Real.log (D_int / freeLinkPartition G F a) := by
    rw [hker_eq, Real.log_div (Real.exp_pos _).ne' hD_pos.ne', Real.log_exp,
      Real.log_div hD_pos.ne' hZa_pos.ne']
    ring
  rw [hlog_ker]
  -- Bound the numerator tilt `|a * (E_gᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re|`.
  have hnum_tilt : |a * (E_gᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re| ≤
      a * (50 * M₀ ^ 2 * (ε_bg + 200 * M₀ ^ 2) + 10 * M₀ * (k_bg + 100 * M₀ ^ 2) +
        10 * M₀ * r_rem) := by
    have hsp : (E_gᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re =
        (H_totᴴ * (1 - F.rep.ρ g_ℓ⁻¹)).trace.re -
        (K_totᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re -
        (R_totᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re := by
      rw [hEg_split, F.rep.ρ_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
        Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
        Complex.sub_re, Complex.sub_re]
    have hH_n : |(H_totᴴ * (1 - F.rep.ρ g_ℓ⁻¹)).trace.re| ≤
        50 * M₀ ^ 2 * (ε_bg + 200 * M₀ ^ 2) := by
      have hb := hH_tot g_ℓ⁻¹
      rw [wilsonPlaq_inv_eq_csgk F g_ℓ] at hb
      rw [abs_of_nonneg hb.1]
      exact hb.2.trans ((mul_le_mul_of_nonneg_left hg_def_le (by positivity)).trans_eq (by ring))
    have hK_n : |(K_totᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re| ≤ 10 * M₀ * (k_bg + 100 * M₀ ^ 2) :=
      (re_trace_le_frobNorm_mul_csgk K_tot (1 - (F.rep.ρ g_ℓ)ᴴ)).trans
        ((mul_le_mul hK_tot_bd hg_sub_le (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
    have hR_n : |(R_totᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re| ≤ 10 * M₀ * r_rem :=
      (re_trace_le_frobNorm_mul_csgk R_tot (1 - (F.rep.ρ g_ℓ)ᴴ)).trans
        ((mul_le_mul hR_tot_bd hg_sub_le (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
    rw [abs_mul, abs_of_pos ha_pos, hsp]
    refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
    have t1 := abs_sub ((H_totᴴ * (1 - F.rep.ρ g_ℓ⁻¹)).trace.re -
      (K_totᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re) ((R_totᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re)
    have t2 := abs_sub ((H_totᴴ * (1 - F.rep.ρ g_ℓ⁻¹)).trace.re)
      ((K_totᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re)
    linarith
  -- Bound the denominator log-ratio `|Real.log (D_int / Z_free a)| ≤ (a / 2) * r_rem + 2 * ε_tot *
  -- L_free`.
  have hden_log : |Real.log (D_int / freeLinkPartition G F a)| ≤
      (a / 2) * r_rem + 2 * ε_tot * L_free := by
    have hR_pt : ∀ u : G, |(R_totᴴ * (1 - F.rep.ρ u)).trace.re| ≤
        r_rem * ((1 / 2 : ℝ) + ((d : ℝ) - F.wilsonPlaq u)) := fun u ↦ by
      have h1 := (re_trace_le_frobNorm_mul_csgk R_tot (1 - F.rep.ρ u)).trans
        (mul_le_mul_of_nonneg_right hR_tot_bd (frobNorm_nonneg _))
      have hdef := wilsonDefect_eq_half_frobNorm_sq_csgk F u
      have hfn_rev : frobNorm (1 - F.rep.ρ u) = frobNorm (F.rep.ρ u - 1) := frobNorm_sub_rev _ _
      have ham : frobNorm (1 - F.rep.ρ u) ≤ (1 / 2 : ℝ) + ((d : ℝ) - F.wilsonPlaq u) := by
        rw [hdef, ← hfn_rev]; nlinarith [sq_nonneg (frobNorm (1 - F.rep.ρ u) - 1)]
      exact h1.trans (mul_le_mul_of_nonneg_left ham (by dsimp only [r_rem]; positivity))
    have hexp_sp : ∀ u : G, (E_gᴴ * (1 - F.rep.ρ u)).trace.re =
        (H_totᴴ * (1 - F.rep.ρ u)).trace.re +
        ((-K_tot)ᴴ * (1 - F.rep.ρ u)).trace.re -
        (R_totᴴ * (1 - F.rep.ρ u)).trace.re := fun u ↦ by
      rw [hEg_split, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.sub_mul,
        Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re,
        Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
      ring
    have hD_int_int : Integrable (fun u : G ↦ Real.exp (-a * ((d : ℝ) - F.wilsonPlaq u) +
        a * (E_gᴴ * (1 - F.rep.ρ u)).trace.re)) (probHaar G) :=
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub F.continuous_wilsonPlaq)).add
          (continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_trace
            (continuous_const.matrix_mul (continuous_const.sub
              (continuous_matrix fun i j ↦ F.rep.ρ_cont i j)))))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hskew_int : ∀ c : ℝ, Integrable (fun u : G ↦
        Real.exp (-c * ((d : ℝ) - F.wilsonPlaq u) +
          a * ((-K_tot)ᴴ * (1 - F.rep.ρ u)).trace.re)) (probHaar G) := fun c ↦
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub F.continuous_wilsonPlaq)).add
          (continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_trace
            (continuous_const.matrix_mul (continuous_const.sub
              (continuous_matrix fun i j ↦ F.rep.ρ_cont i j)))))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnegK_sk : (-K_tot)ᴴ = -(-K_tot) := by rw [Matrix.conjTranspose_neg, hK_tot_skew]
    have hr_nn : 0 ≤ r_rem := by dsimp only [r_rem]; positivity
    have hε_nn : 0 ≤ ε_tot := by dsimp only [ε_tot]; positivity
    have hD_lo : Real.exp (-(a / 2) * r_rem) * freeLinkPartition G F (a * (1 + r_rem)) ≤ D_int := by
      have h1 := (freeHaar_skew_tilt_odd_parity_bounds G F (a * (1 + r_rem)) a hnegK_sk).1
      have h2 : Real.exp (-(a / 2) * r_rem) *
          (∫ u : G, Real.exp (-(a * (1 + r_rem)) * ((d : ℝ) - F.wilsonPlaq u) +
            a * ((-K_tot)ᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)) ≤ D_int := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono ((hskew_int (a * (1 + r_rem))).const_mul _)
          hD_int_int fun u ↦ ?_
        rw [← Real.exp_add, hexp_sp u]
        exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hR_pt u)).2, (hH_tot u).1])
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2
    have hD_hi : D_int ≤ Real.exp ((a / 2) * r_rem) * freeLinkPartition G F (a * (1 - ε_tot)) := by
      have h1 := (freeHaar_skew_tilt_odd_parity_bounds G F
        (a * (1 - (ε_bg + 200 * M₀ ^ 2) - r_rem)) a hnegK_sk).2
      have h2 : D_int ≤ Real.exp ((a / 2) * r_rem) *
          (∫ u : G, Real.exp (-(a * (1 - (ε_bg + 200 * M₀ ^ 2) - r_rem)) *
              ((d : ℝ) - F.wilsonPlaq u) +
            a * ((-K_tot)ᴴ * (1 - F.rep.ρ u)).trace.re) ∂(probHaar G)) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono hD_int_int
          ((hskew_int (a * (1 - (ε_bg + 200 * M₀ ^ 2) - r_rem))).const_mul _) fun u ↦ ?_
        rw [← Real.exp_add, hexp_sp u]
        exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hR_pt u)).1, (hH_tot u).2])
      have hKsq : a ^ 2 * frobNorm (-K_tot) ^ 2 ≤ a ^ 2 * (k_bg + 100 * M₀ ^ 2) ^ 2 := by
        rw [frobNorm_neg]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg _) hK_tot_bd 2)
          (sq_nonneg a)
      have hanti := freeLinkPartition_anti_csgk G F
        (a₁ := a * (1 - ε_tot))
        (a₂ := a * (1 - (ε_bg + 200 * M₀ ^ 2) - r_rem) - a ^ 2 * frobNorm (-K_tot) ^ 2)
        (by dsimp only [ε_tot]; linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left (h1.trans hanti) (Real.exp_pos _).le)
    have hlog_hi : Real.log (D_int / freeLinkPartition G F a) ≤
        (a / 2) * r_rem + 2 * ε_tot * L_free := by
      have hdiv_hi : D_int / freeLinkPartition G F a ≤
          Real.exp ((a / 2) * r_rem) *
            (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * ε_tot) := by
        rw [div_le_iff₀ hZa_pos]
        have hi := ((freeLinkPartition_sub_le_rpow G F ha_pos).1 hε_nn hsmall).2
        exact hD_hi.trans ((mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans_eq (by ring))
      have hlog1 := Real.log_le_log (div_pos hD_pos hZa_pos) hdiv_hi
      rw [Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (div_pos hZh_pos hZa_pos) _).ne',
        Real.log_exp, Real.log_rpow (div_pos hZh_pos hZa_pos)] at hlog1
      exact hlog1
    have hlog_lo : -((a / 2) * r_rem + 2 * r_rem * L_free) ≤
        Real.log (D_int / freeLinkPartition G F a) := by
      have hinv := (freeLinkPartition_sub_le_rpow G F ha_pos).2 hr_nn
      have hZp_pos : 0 < freeLinkPartition G F (a * (1 + r_rem)) := (freeLinkPartition_pos G F _).1
      have hdiv_inv : freeLinkPartition G F a / D_int ≤
          Real.exp ((a / 2) * r_rem) *
            (freeLinkPartition G F (a / 2) / freeLinkPartition G F a) ^ (2 * r_rem) := by
        have hstep1 := div_le_div_of_nonneg_left hZa_pos.le (mul_pos (Real.exp_pos _) hZp_pos) hD_lo
        have hrew : freeLinkPartition G F a /
              (Real.exp (-(a / 2) * r_rem) * freeLinkPartition G F (a * (1 + r_rem))) =
            Real.exp ((a / 2) * r_rem) *
              (freeLinkPartition G F a / freeLinkPartition G F (a * (1 + r_rem))) := by
          have he : Real.exp ((a / 2) * r_rem) = (Real.exp (-(a / 2) * r_rem))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [he]; ring
        rw [hrew] at hstep1
        exact hstep1.trans (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le)
      have hlog1 := Real.log_le_log (div_pos hZa_pos hD_pos) hdiv_inv
      rw [Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (div_pos hZh_pos hZa_pos) _).ne',
        Real.log_exp, Real.log_rpow (div_pos hZh_pos hZa_pos),
        Real.log_div hZa_pos.ne' hD_pos.ne'] at hlog1
      rw [Real.log_div hD_pos.ne' hZa_pos.ne']; linarith
    refine abs_le.mpr ⟨?_, hlog_hi⟩
    have hr_le : r_rem ≤ ε_tot := by
      dsimp only [ε_tot]
      nlinarith [sq_nonneg M₀, sq_nonneg (k_bg + 100 * M₀ ^ 2)]
    nlinarith [hL_nn]
  -- Combine numerator defect error, numerator tilt, and denominator log-ratio.
  have h1 := abs_sub (-a * (((d : ℝ) - F.wilsonPlaq g_ℓ) - (1 / 2 : ℝ) * frobNorm Z_bar ^ 2) +
    a * (E_gᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re) (Real.log (D_int / freeLinkPartition G F a))
  have h2 := abs_add_le (-a * (((d : ℝ) - F.wilsonPlaq g_ℓ) - (1 / 2 : ℝ) * frobNorm Z_bar ^ 2))
    (a * (E_gᴴ * (1 - (F.rep.ρ g_ℓ)ᴴ)).trace.re)
  have h3 : |-a * (((d : ℝ) - F.wilsonPlaq g_ℓ) - (1 / 2 : ℝ) * frobNorm Z_bar ^ 2)| ≤
      6000 * a * M₀ ^ 4 := by
    rw [abs_mul, abs_neg, abs_of_pos ha_pos]
    exact (mul_le_mul_of_nonneg_left hg_def_bd ha_pos.le).trans_eq (by ring)
  linarith

end CSGK3

/-! ## Section 4 (`CSGK4`): Full Normalized Shifted-Ball Pullback & `PosDef` 1-Loop `log det` -/

section CSGK4

set_option maxHeartbeats 3200000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CSGK4a` (`covSmoothQuarter_normalized_stapledSaddle_pullback`):**
    Complete zero-`A_bg` shifted-ball pullback of the **full normalized** blocking integral
    `∫ W in S_cov, stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
      Real.exp (-β * wilsonDeficit4D F (extendTreeOne W)) ∂(nonTreeHaar4D G Nc Nf)`
    at `W_cov = covSmoothQuarterNonTree F hNf V` (zero global gauge fixing, arbitrarily large
    `V(x, μ) ∈ G`, zero `+(a / 8) * S_W(V)` bare shift!), two-sidedly sandwiched against the pure
    Euclidean curved Gaussian fluctuation integral
    `(freeLinkPartition G F a) ^ (-|Link4D Nc|) * (haarChartConst H hCl) ^ |NonTree| *
      Real.exp (-β * S_W(V) ± E_tot) *
      ∫ ξ in B_fluct, Real.exp (-(β / 2) ∑_p ‖covPlaqCurl‖² - (a / 2) ∑_ℓ ‖covStapledMeanCurl‖² -
        (F.c_R / 24) ∑_i ‖ξ i‖²) ∂volume`. -/
theorem covSmoothQuarter_normalized_stapledSaddle_pullback
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a δ_V r_f r_J C_J : ℝ}
    (hβ : 0 < β) (ha : 1 ≤ a) (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hrf_pos : 0 < r_f) (hrf_32 : 32 * r_f ≤ 1)
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hrf_J : r_f ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F) (isClosed_faithfulRange F),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V z α p q = 0)
    (hsmall_tot : 200 * r_f ^ 2 +
      (48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    let I := Site4D Nc × CellNonTreeIdx
    let W_cov := covSmoothQuarterNonTree F hNf V
    let U_nt := extendTreeOne W_cov
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let r_rem : ℝ := 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3
    let ε_link : ℝ := 200 * r_f ^ 2 + r_rem + a * (100 * r_f ^ 2) ^ 2
    let E_link : ℝ := 2 * ε_link * L_free +
      a * (r_rem / 2 + 10 * r_f * r_rem + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_wilson : ℝ := β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
      2450 * δ_V * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * δ_V) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
    let E_tot : ℝ := E_wilson + (Fintype.card (Link4D Nc) : ℝ) * E_link +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let S_cov : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf, faithfulOnto F ((W_cov w)⁻¹ * W w) ∈ expBall H hCl r_f }
    let B_fluct : Set (I → E) := { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_f }
    let Q_tot : (I → E) → ℝ := fun ξ ↦
      let X_e : Link4D Nf → E := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
      let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
      (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) +
      (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2) +
      (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)
    let I_gauss : ℝ := ∫ ξ in B_fluct, Real.exp (-Q_tot ξ) ∂volume
    let Z_pref : ℝ := ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))
    Z_pref * Real.exp (-β * S_W - E_tot) * I_gauss ≤
      (∫ W in S_cov,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ∧
    (∫ W in S_cov,
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ≤
      Z_pref * Real.exp (-β * S_W + E_tot) * I_gauss := by
  intro H hCl E I W_cov U_nt S_W L_free r_rem ε_link E_link E_wilson E_tot S_cov B_fluct Q_tot
    I_gauss Z_pref
  have ha_pos : 0 < a := by linarith
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZh_pos : 0 < freeLinkPartition G F (a / 2) := (freeLinkPartition_pos G F (a / 2)).1
  have hL_nn : 0 ≤ L_free :=
    Real.log_nonneg ((one_le_div hZa_pos).mpr (freeLinkPartition_anti_csgk G F (by linarith)))
  -- Reuse `CQSF4`'s pullback identity (`faithfulNonTreeSaddlePullback`) on the full integrand.
  let F_int : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
    stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
      Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
  have hF_cont : Continuous F_int := by
    dsimp only [F_int]
    have hext : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦ extendTreeOne W) :=
      continuous_pi fun e ↦ by
        unfold extendTreeOne
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp only [dite_eq_left he]
          exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
        · simp only [he, ↓reduceDIte]; exact continuous_const
    have hker : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V) :=
      (continuous_stapledBlockKer_left G F.continuous_wilsonPlaq a V).comp hext
    have hact : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦
        ∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p))) :=
      continuous_finsetSum _ fun p _ ↦ continuous_const.sub
        (F.continuous_wilsonPlaq.comp
          ((continuous_plaquetteHolonomy4D G p).comp hext))
    exact hker.mul (Real.continuous_exp.comp (continuous_const.mul hact))
  have hpull := faithfulNonTreeSaddlePullback F hNf W_cov hF_cont hrf_pos hrf_chart
  -- Link-level perturbation match for both `rightExpPerturb` (`E`) and `rightExpPerturbLie`
  -- (`F.lieAlg`).
  have hcfg_eq_e : ∀ ξ : I → E,
      extendTreeOne (fun w : NonTreeLink4D Nc Nf ↦
        W_cov w * (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) =
      rightExpPerturb F U_nt (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))) := by
    intro ξ; funext e
    unfold rightExpPerturb extendTreeOne extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hU : U_nt e = W_cov ⟨e, he⟩ := by
        dsimp only [U_nt]; unfold extendTreeOne; rw [dite_eq_left he]
      rw [hU, dite_eq_left he, dite_eq_left he]
    · simp only [he, ↓reduceDIte, U_nt, extendTreeOne]
      have h1 : (faithfulHomeomorph F).symm (expEucl H hCl (0 : E)) = 1 := by
        apply F.faithful
        have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (0 : E))
        have hmat : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (0 : E))) =
            ((expEucl H hCl (0 : E)).1 : Matrix (Fin d) (Fin d) ℂ) :=
          congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        rw [hmat, expEucl_zero_mat H hCl, F.rep.ρ_one]
      rw [h1, mul_one]
  have hcfg_eq_lie : ∀ ξ : I → E,
      rightExpPerturb F U_nt (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))) =
      rightExpPerturbLie F U_nt (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) := by
    intro ξ; funext e
    unfold rightExpPerturb rightExpPerturbLie treeZeroLieEmbed extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, not_false_eq_true, ↓reduceDIte, Function.comp_apply]
      refine congrArg (fun g ↦ U_nt e * g) ?_
      apply F.faithful; rw [rep_expElemFaithful]
      have happ := (faithfulHomeomorph F).apply_symm_apply
        (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)))
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    · simp only [he, ↓reduceDIte]
      congr 1; apply F.faithful; rw [rep_expElemFaithful]
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (0 : E))
      have hmat : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (0 : E))) =
          ((expEucl H hCl (0 : E)).1 : Matrix (Fin d) (Fin d) ℂ) :=
        congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
      rw [hmat, expEucl_zero_mat H hCl]; exact NormedSpace.exp_zero.symm
  -- Extract background plaquette bound `3 * √(2 δ_V)` and stapled holonomy bound `12 * √(2 δ_V)`.
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 8 * δ_V := by
    dsimp only [M]; have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V); nlinarith
  have hU_nt_bg : ∀ p : Plaquette4D Nf,
      frobNorm (F.rep.ρ (plaquetteHolonomy4D U_nt p) - 1) ≤ 3 * Real.sqrt (2 * δ_V) := by
    intro ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hnt_eq : U_nt = gaugeTransform4D (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V))
        (covSmoothQuarterConfig F hNf V) := by
      funext e; dsimp only [U_nt, W_cov]; unfold extendTreeOne
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he]; rfl
      · simp only [he, ↓reduceDIte]
        rcases Finset.mem_image.mp (not_not.mp he) with ⟨t, _, rfl⟩
        exact (intraBlockTreeGauge_fixes_tree hNf (covSmoothQuarterConfig F hNf V) t).symm
    have hconj_fn : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_nt (y, ⟨(μ, ν), hlt⟩)) - 1) =
        frobNorm (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (y, ⟨(μ, ν), hlt⟩)) - 1) := by
      set g_tr := intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
      rw [hnt_eq, plaquetteHolonomy4D_gaugeTransform]
      have hsub : F.rep.ρ (g_tr y * plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
            (y, ⟨(μ, ν), hlt⟩) * (g_tr y)⁻¹) - 1 =
          F.rep.ρ (g_tr y) * (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
            (y, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (g_tr y)⁻¹ := by
        have hgg : F.rep.ρ (g_tr y) * F.rep.ρ (g_tr y)⁻¹ = 1 := by
          rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one]
        rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgg]
      rw [hsub, frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk]
    rw [hconj_fn]
    set x := ((blockSiteEquiv hNf).symm y).1
    set η := ((blockSiteEquiv hNf).symm y).2
    have hy_eq : blockSite4D (Nf := Nf) x η = y := (blockSiteEquiv hNf).right_inv y
    rw [← hy_eq]
    have happ := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10 hV x η hlt
    simp_rw [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero, zero_add] at happ
    have hcurv_M : frobNorm (coarseCurvMat F V x μ ν) ≤ M := by
      unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      simp only [hlt, ↓reduceDIte]
      have hid := wilsonDefect_eq_half_frobNorm_sq_csgk F
        (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
      have hfn : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (x, ⟨(μ, ν), hlt⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      exact (logVec_spec_of_frobNorm_lt_half_csgk F (by linarith)).1.trans
        (by dsimp only [M]; linarith)
    have hq_bd : frobNorm (((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν) ≤
        (1 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
      change frobNorm ((1 / 4 : ℝ) • _) ≤ _
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      dsimp only [M] at hcurv_M; linarith
    have hsp : F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 =
        (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν) +
        ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν := by abel
    rw [hsp]
    have h400 : 400 * δ_V ≤ 2 * Real.sqrt (2 * δ_V) := by
      have hsq : Real.sqrt (2 * δ_V) * Real.sqrt (2 * δ_V) = 2 * δ_V :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 * δ_V)]
    exact (frobNorm_add_le _ _).trans (by linarith)
  have hst_bg : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm (F.rep.ρ (stapledPathHolonomy U_nt ℓ η σ * (V ℓ)⁻¹) - 1) ≤
          12 * Real.sqrt (2 * δ_V) := by
    intro ℓ η hη σ
    have hred := (covSmoothQuarter_stapledPath_exact_reduction F hNf V hcov_const ℓ.1 ℓ.2 η hη σ).2
    have hd1 := wilsonDefect_eq_half_frobNorm_sq_csgk F (stapledPathHolonomy U_nt ℓ η σ * (V ℓ)⁻¹)
    have hinv_eq : F.wilsonPlaq (stapledPathHolonomy U_nt ℓ η σ * (V ℓ)⁻¹) =
        F.wilsonPlaq ((stapledPathHolonomy U_nt ℓ η σ)⁻¹ * V ℓ) := by
      have hcomm : ∀ a b : G, F.wilsonPlaq (a * b) = F.wilsonPlaq (b * a) := fun a b ↦ by
        change (F.rep.ρ (a * b)).trace.re = (F.rep.ρ (b * a)).trace.re
        rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_comm]
      rw [← wilsonPlaq_inv_eq_csgk F (stapledPathHolonomy U_nt ℓ η σ * (V ℓ)⁻¹),
        _root_.mul_inv_rev, inv_inv, hcomm]
    rw [hinv_eq, hred] at hd1
    -- Bound `‖E x η μ * E x (update η μ true) μ - 1‖_F ≤ 3 * M = 6 * √(2 δ_V) ≤ 12 * √(2 δ_V)`.
    have hE_bd : ∀ (ζ : Fin 4 → Bool),
        frobNorm (F.rep.ρ ((faithfulHomeomorph F).symm
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 ζ ℓ.2))) - 1) ≤
          (3 / 4 : ℝ) * M := fun ζ ↦ by
      have happ := (faithfulHomeomorph F).apply_symm_apply
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 ζ ℓ.2))
      have hρ : F.rep.ρ ((faithfulHomeomorph F).symm
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 ζ ℓ.2))) =
          NormedSpace.exp (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 ζ
            ℓ.2)).1 :=
        congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
      rw [hρ]
      refine (skew_exp_sub_one_frobNorm_le_csgk (lieTangent_skew
        (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 ζ ℓ.2)).2)).trans ?_
      rw [frobNorm_chartToLie]
      unfold smoothQuarterLinShift
      have hcurv_le : ∀ ρ : Fin 4, ‖coarseCurvVec F V ℓ.1 ℓ.2 ρ‖ ≤ M := fun ρ ↦ by
        unfold coarseCurvVec
        have hfn_sp : ∀ (p q : Fin 4) (h : p < q),
            ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (ℓ.1, ⟨(p, q), h⟩)))‖ ≤ M :=
          fun p q h ↦ by
            have hid := wilsonDefect_eq_half_frobNorm_sq_csgk F
              (plaquetteHolonomy4D V (ℓ.1, ⟨(p, q), h⟩))
            have hfn : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (ℓ.1, ⟨(p, q), h⟩)) - 1) ≤
                Real.sqrt (2 * δ_V) := by
              have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (ℓ.1, ⟨(p, q), h⟩)) - 1) ^ 2 ≤
                  2 * δ_V := by linarith [hV (ℓ.1, ⟨(p, q), h⟩)]
              have hrt := Real.sqrt_le_sqrt hsq
              rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
            have hsp := logVec_spec_of_frobNorm_lt_half_csgk F
              (g := plaquetteHolonomy4D V (ℓ.1, ⟨(p, q), h⟩)) (by linarith)
            exact hsp.1.trans (by dsimp only [M]; linarith)
        by_cases h1 : ℓ.2 < ρ
        · simp only [h1, ↓reduceDIte]; exact hfn_sp ℓ.2 ρ h1
        · by_cases h2 : ρ < ℓ.2
          · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact hfn_sp ρ ℓ.2 h2
          · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
      have hdiag : quarterCoeff (ζ ℓ.2) (ζ ℓ.2) • coarseCurvVec F V ℓ.1 ℓ.2 ℓ.2 = 0 := by
        unfold coarseCurvVec; simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ.2), hdiag, zero_add]
      calc ‖∑ ρ ∈ Finset.univ.erase ℓ.2, quarterCoeff (ζ ℓ.2) (ζ ρ) • coarseCurvVec F V ℓ.1 ℓ.2 ρ‖
          ≤ ∑ ρ ∈ Finset.univ.erase ℓ.2,
            ‖quarterCoeff (ζ ℓ.2) (ζ ρ) • coarseCurvVec F V ℓ.1 ℓ.2 ρ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ρ ∈ Finset.univ.erase ℓ.2, ((1 / 4 : ℝ) * M) := by
            refine Finset.sum_le_sum fun ρ _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hq : |quarterCoeff (ζ ℓ.2) (ζ ρ)| ≤ 1 / 4 := by
              cases ζ ℓ.2 <;> cases ζ ρ <;> norm_num [quarterCoeff]
            exact mul_le_mul hq (hcurv_le ρ) (norm_nonneg _) (by norm_num)
        _ = (3 / 4 : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ℓ.2),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hd2 := wilsonDefect_eq_half_frobNorm_sq_csgk F
      ((faithfulHomeomorph F).symm (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 η
        ℓ.2)) *
        (faithfulHomeomorph F).symm
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 (Function.update η ℓ.2
            true) ℓ.2)))
    have hmul_bd : frobNorm (F.rep.ρ ((faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 η ℓ.2)) *
        (faithfulHomeomorph F).symm
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 (Function.update η ℓ.2
            true) ℓ.2))) - 1) ≤
        (3 / 2 : ℝ) * M := by
      set g₁ := (faithfulHomeomorph F).symm (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F
        V) ℓ.1 η ℓ.2))
      set g₂ := (faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) ℓ.1 (Function.update η ℓ.2 true)
          ℓ.2))
      have hsp : F.rep.ρ (g₁ * g₂) - 1 = (F.rep.ρ g₁ - 1) * F.rep.ρ g₂ + (F.rep.ρ g₂ - 1) := by
        rw [F.rep.ρ_mul, Matrix.sub_mul, Matrix.one_mul]; abel
      rw [hsp]
      have ht := frobNorm_add_le ((F.rep.ρ g₁ - 1) * F.rep.ρ g₂) (F.rep.ρ g₂ - 1)
      rw [frobNorm_rep_mul_right_csgk] at ht
      linarith [hE_bd η, hE_bd (Function.update η ℓ.2 true)]
    have hsq_eq : frobNorm (F.rep.ρ (stapledPathHolonomy U_nt ℓ η σ * (V ℓ)⁻¹) - 1) ^ 2 ≤
        ((3 / 2 : ℝ) * M) ^ 2 := by
      have h1 := pow_le_pow_left₀ (frobNorm_nonneg _) hmul_bd 2
      linarith [hd1, hd2]
    have hrt := Real.sqrt_le_sqrt hsq_eq
    rw [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    dsimp only [M] at hrt; linarith
  -- Bound `frobNorm (1 - stapledRelMeanMat F U_nt V ℓ) ≤ 48 * δ_V` via `CSGK2d`-style averaging.
  have hMrel_bd : ∀ ℓ : Link4D Nc,
      frobNorm (1 - stapledRelMeanMat F U_nt V ℓ) ≤ 48 * δ_V := by
    intro ⟨x, μ⟩
    have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have h1_avg : (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((1 / 192 : ℝ) : ℂ) • ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h192 : (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
          (1 : Matrix (Fin d) (Fin d) ℂ)) = (192 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [Finset.sum_const, card_faceOffsets4D μ, Finset.sum_const, Finset.card_univ, hcard_p,
          ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        norm_num
      rw [h192, smul_smul]
      norm_num
    -- Reuse the exact `CSGK2d` decomposition: `‖H_psd‖ ≤ 3 δ_V`, `‖K_skew‖ ≤ 32 δ_V`, `‖R_cub‖ ≤ 5
    -- δ_V`.
    have hM_60 : M ≤ 1 / 60 := by dsimp only [M]; linarith
    let A_mat : (Fin 4 → Bool) → Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun ζ α ↦
      (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1
    have hA_eq : ∀ (ζ : Fin 4 → Bool) (α : Fin 4),
        A_mat ζ α = ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V x α ρ :=
      fun ζ α ↦ by
        dsimp only [A_mat]; unfold smoothQuarterLinShift coarseCurvMat
        rw [map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul]; rfl
    have hcurv_le : ∀ α β : Fin 4, frobNorm (coarseCurvMat F V x α β) ≤ M := fun α β ↦ by
      unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      have hfn_sp : ∀ (p q : Fin 4) (h : p < q),
          ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)))‖ ≤ M :=
        fun p q h ↦ by
          have hid := wilsonDefect_eq_half_frobNorm_sq_csgk F
            (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩))
          have hfn : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)) - 1) ≤
              Real.sqrt (2 * δ_V) := by
            have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(p, q), h⟩)) - 1) ^ 2 ≤
                2 * δ_V := by linarith [hV (x, ⟨(p, q), h⟩)]
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
          exact (logVec_spec_of_frobNorm_lt_half_csgk F (by linarith)).1.trans
            (by dsimp only [M]; linarith)
      by_cases h1 : α < β
      · simp only [h1, ↓reduceDIte]; exact hfn_sp α β h1
      · by_cases h2 : β < α
        · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact hfn_sp β α h2
        · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
    have hA_norm : ∀ ζ α, frobNorm (A_mat ζ α) ≤ (3 / 4 : ℝ) * M := fun ζ α ↦ by
      rw [hA_eq]
      have hdiag : ((quarterCoeff (ζ α) (ζ α) : ℂ) • coarseCurvMat F V x α α) = 0 := by
        unfold coarseCurvMat coarseCurvVec; simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), hdiag, zero_add]
      calc frobNorm (∑ ρ ∈ Finset.univ.erase α, _)
          ≤ ∑ ρ ∈ Finset.univ.erase α,
              frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V x α ρ) :=
            frobNorm_sum_le _ _
        _ ≤ ∑ _ρ ∈ Finset.univ.erase α, ((1 / 4 : ℝ) * M) := by
            refine Finset.sum_le_sum fun ρ _ ↦ ?_
            change frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℝ) • _) ≤ _
            rw [frobNorm_smul]
            have hq : |quarterCoeff (ζ α) (ζ ρ)| ≤ 1 / 4 := by
              cases ζ α <;> cases ζ ρ <;> norm_num [quarterCoeff]
            exact mul_le_mul hq (hcurv_le α ρ) (frobNorm_nonneg _) (by norm_num)
        _ = (3 / 4 : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ α),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hA_skew : ∀ (ζ : Fin 4 → Bool) (α : Fin 4), (A_mat ζ α)ᴴ = -(A_mat ζ α) := fun ζ α ↦
      lieTangent_skew (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).2
    let E_el : (Fin 4 → Bool) → Fin 4 → G := fun ζ α ↦
      (faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α))
    have hE_rep : ∀ ζ α, F.rep.ρ (E_el ζ α) = NormedSpace.exp (A_mat ζ α) := fun ζ α ↦ by
      have happ := (faithfulHomeomorph F).apply_symm_apply
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α))
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    let U_cov := covSmoothQuarterConfig F hNf V
    let Fwd : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → G := fun η σ ↦
      fwdTransPath U_cov (dblSite4D x) η σ
    let B_mat : (Fin 4 → Bool) → Matrix (Fin d) (Fin d) ℂ := fun η ↦
      A_mat η μ + A_mat (Function.update η μ true) μ
    have hB_expr : ∀ η ∈ faceOffsets4D μ,
        B_mat η = ∑ ν ∈ Finset.univ.erase μ,
          ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) • coarseCurvMat F V x μ ν :=
      fun η hη ↦ by
        have hημ : η μ = false := (Finset.mem_filter.mp hη).2
        dsimp only [B_mat]; rw [hA_eq, hA_eq, ← Finset.sum_add_distrib]
        have hdiag : ((quarterCoeff (η μ) (η μ) : ℂ) • coarseCurvMat F V x μ μ +
            (quarterCoeff (Function.update η μ true μ) (Function.update η μ true μ) : ℂ) •
              coarseCurvMat F V x μ μ) = 0 := by
          unfold coarseCurvMat coarseCurvVec; simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), hdiag, zero_add]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
        rw [hημ, Function.update_self, Function.update_of_ne hne, ← add_smul]
        congr 1; cases η ν <;> norm_num [quarterCoeff]
    have hB_sum0 : (∑ η ∈ faceOffsets4D μ, B_mat η) = 0 := by
      rw [Finset.sum_congr rfl hB_expr, Finset.sum_comm]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      rw [← Finset.sum_smul]
      have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
      let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
        { toFun := fun η ↦ Function.update η ν (!η ν)
          invFun := fun η ↦ Function.update η ν (!η ν)
          left_inv := fun η ↦ by funext α; by_cases h : α = ν <;> simp [h]
          right_inv := fun η ↦ by funext α; by_cases h : α = ν <;> simp [h] }
      have hmem : ∀ η, η ∈ faceOffsets4D μ ↔ flip η ∈ faceOffsets4D μ := fun η ↦ by
        simp [faceOffsets4D, flip, Function.update_of_ne hne.symm]
      have hreidx : (∑ η ∈ faceOffsets4D μ,
            ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) =
          ∑ η ∈ faceOffsets4D μ, ((if flip η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) :=
        (Finset.sum_equiv flip (fun η ↦ hmem η) (fun η _ ↦ rfl)).symm
      have hneg : (∑ η ∈ faceOffsets4D μ,
            ((if flip η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) =
          -(∑ η ∈ faceOffsets4D μ, ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        have h1 : flip η ν = !η ν := by simp [flip]
        rw [h1]; cases η ν <;> norm_num
      have h2z : (2 : ℂ) * (∑ η ∈ faceOffsets4D μ,
          ((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) = 0 := by
        linear_combination hreidx.trans hneg
      rw [(mul_eq_zero.mp h2z).resolve_left (by norm_num), zero_smul]
    -- Subtract `avg(B_mat) = 0` from `1 - stapledRelMeanMat` and bound each `(η, σ)` term by `6
    -- M²`.
    have hsub_eq : 1 - stapledRelMeanMat F U_nt V (x, μ) =
        ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (1 + B_mat η - F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹)) := by
      have hrel_avg : stapledRelMeanMat F U_nt V (x, μ) =
          ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) := by
        unfold stapledRelMeanMat stapledMeanMat
        rw [Matrix.smul_mul, Matrix.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [F.rep.ρ_mul, F.rep.ρ_inv]
      have hsum_split : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (1 + B_mat η - F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹))) =
          (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (1 : Matrix (Fin d) (Fin d) ℂ)) +
            (∑ η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), B_mat η) -
            ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hB0 : (∑ η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), B_mat η) = 0 := by
        simp only [Finset.sum_const, ← Finset.smul_sum, hB_sum0, smul_zero]
      rw [hsum_split, hB0, add_zero, smul_sub, ← h1_avg, ← hrel_avg]
    rw [hsub_eq]
    change frobNorm ((1 / 192 : ℝ) • _) ≤ _
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
    have hpt : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm (1 + B_mat η - F.rep.ρ (stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹)) ≤
          6 * M ^ 2 := by
      intro η hη σ
      have hfwd_conj :=
        (covSmoothQuarter_stapledPath_exact_reduction F hNf V hcov_const x μ η hη σ).1
      have hpath : stapledPathHolonomy U_nt (x, μ) η σ * (V (x, μ))⁻¹ =
          Fwd η σ * (E_el η μ * E_el (Function.update η μ true) μ) * (Fwd η σ)⁻¹ := by
        have hgauge : U_nt = gaugeTransform4D (intraBlockTreeGauge hNf U_cov) U_cov := by
          funext e; dsimp only [U_nt, W_cov]; unfold extendTreeOne
          by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · rw [dite_eq_left he]; rfl
          · simp only [he, ↓reduceDIte]
            rcases Finset.mem_image.mp (not_not.mp he) with ⟨t, _, rfl⟩
            exact (intraBlockTreeGauge_fixes_tree hNf U_cov t).symm
        have hgt := stapledPathHolonomy_gaugeTransform hNf (intraBlockTreeGauge hNf U_cov) U_cov
          (x, μ) η σ
        have hg1 : ∀ z : Site4D Nc, intraBlockTreeGauge hNf U_cov (dblSite4D z) = 1 := fun z ↦ by
          unfold intraBlockTreeGauge
          have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
            (blockSite4D_zeroParity z).symm
          have hbs0 : (blockSiteEquiv hNf).symm
              (blockSite4D (Nf := Nf) z (fun _ ↦ false)) = (z, fun _ ↦ false) :=
            (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)
          rw [h0, hbs0]; simp [fwdTransPath, condStepHol]
        have hcg : ∀ z : Site4D Nc, coarseGaugeOf (intraBlockTreeGauge hNf U_cov) z = 1 :=
          fun z ↦ hg1 z
        rw [hgauge, hgt, hcg, hcg, inv_one, one_mul, mul_one]
        have hημ : η μ = false := (Finset.mem_filter.mp hη).2
        have hlong : longTwoStep U_cov (blockSite4D x η) μ =
            E_el η μ * E_el (Function.update η μ true) μ * V (x, μ) := by
          unfold longTwoStep
          have hsh : shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
              blockSite4D (Nf := Nf) x (Function.update η μ true) := by
            funext ρ; by_cases hρ : ρ = μ
            · subst hρ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hημ]
            · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
          rw [hsh]; dsimp only [U_cov, covSmoothQuarterConfig, E_el]
          have hbs3 : (blockSiteEquiv hNf).symm
              (blockSite4D (Nf := Nf) x η) = (x, η) :=
            (blockSiteEquiv hNf).symm_apply_apply (x, η)
          have hbs4 : (blockSiteEquiv hNf).symm
              (blockSite4D (Nf := Nf) x (Function.update η μ true)) =
                (x, Function.update η μ true) :=
            (blockSiteEquiv hNf).symm_apply_apply (x, Function.update η μ true)
          simp only [extendTreeOne_coarseBlockBg_apply_csgk, hbs3, hbs4, hημ, Function.update_self,
            Bool.false_eq_true, ↓reduceIte, mul_one]
          simp [mul_assoc]
          rfl
        unfold stapledPathHolonomy; dsimp only; rw [hlong]
        have hinv : V (x, μ) * (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ *
            (V (x, μ))⁻¹ = (Fwd η σ)⁻¹ := by
          dsimp only [Fwd]; rw [← hfwd_conj]; group
          rfl
        calc Fwd η σ * (E_el η μ * E_el (Function.update η μ true) μ * V (x, μ)) *
              (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ * (V (x, μ))⁻¹
            = Fwd η σ * (E_el η μ * E_el (Function.update η μ true) μ) *
              (V (x, μ) * (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ *
                (V (x, μ))⁻¹) := by group
          _ = _ := by rw [hinv]
      have hFwd_3M : frobNorm (F.rep.ρ (Fwd η σ) - 1) ≤ 3 * M := by
        have h2 : ∀ g h : G, frobNorm (F.rep.ρ (g * h) - 1) ≤
            frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1) := fun g h ↦ by
          have hs : F.rep.ρ (g * h) - 1 = (F.rep.ρ g - 1) * F.rep.ρ h + (F.rep.ρ h - 1) := by
            rw [F.rep.ρ_mul, Matrix.sub_mul, Matrix.one_mul]; abel
          rw [hs]
          have ht := frobNorm_add_le ((F.rep.ρ g - 1) * F.rep.ρ h) (F.rep.ρ h - 1)
          rw [frobNorm_rep_mul_right_csgk] at ht; exact ht
        have hstep_bd : ∀ (y : Site4D Nf) (α : Fin 4) (b : Bool),
            ((blockSiteEquiv hNf).symm y).1 = x → ((blockSiteEquiv hNf).symm y).2 α = false →
            frobNorm (F.rep.ρ (condStepHol U_cov y α b) - 1) ≤ (3 / 4 : ℝ) * M :=
              fun y α b hx hb ↦ by
          cases b
          · simp only [condStepHol, Bool.cond_false, F.rep.ρ_one, sub_self, frobNorm_zero]
            exact mul_nonneg (by norm_num) hM_nn
          · simp only [condStepHol, Bool.cond_true]
            have hUc : U_cov (y, α) = E_el ((blockSiteEquiv hNf).symm y).2 α := by
              dsimp only [U_cov, covSmoothQuarterConfig, E_el]
              rw [extendTreeOne_coarseBlockBg_apply_csgk, hx, hb]
              simp
              rfl
            rw [hUc, hE_rep]
            exact (skew_exp_sub_one_frobNorm_le_csgk (hA_skew _ _)).trans (hA_norm _ _)
        dsimp only [Fwd, fwdTransPath]
        let ζ0 : Fin 4 → Bool := fun _ ↦ false
        let ζ1 := Function.update ζ0 (σ 0) (η (σ 0))
        let ζ2 := Function.update ζ1 (σ 1) (η (σ 1))
        let ζ3 := Function.update ζ2 (σ 2) (η (σ 2))
        have hcs : ∀ (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool), ζ α = false →
            condStepSite (blockSite4D (Nf := Nf) x ζ) α b =
              blockSite4D (Nf := Nf) x (Function.update ζ α b) := fun ζ α b hζ ↦ by
          cases b
          · have h1 : condStepSite (blockSite4D (Nf := Nf) x ζ) α false =
                blockSite4D (Nf := Nf) x ζ := rfl
            rw [h1, ← hζ, Function.update_eq_self]
          · simp only [condStepSite, Bool.cond_true]; funext ρ; by_cases hρ : ρ = α
            · subst hρ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hζ]
            · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
        have hz0 : ζ0 (σ 0) = false := rfl
        have hz1 : ζ1 (σ 1) = false := by
          have : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ1, ζ0, this]
        have hz2 : ζ2 (σ 2) = false := by
          have h0 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          have h1 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ2, ζ1, ζ0, h0, h1]
        have hz3 : ζ3 (σ 3) = false := by
          have h0 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          have h1 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          have h2 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ3, ζ2, ζ1, ζ0, h0, h1, h2]
        rw [(blockSite4D_zeroParity x).symm, hcs ζ0 (σ 0) _ hz0, hcs ζ1 (σ 1) _ hz1,
          hcs ζ2 (σ 2) _ hz2]
        have hbs : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
            (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ) = (z, ζ) := fun z ζ ↦
          (blockSiteEquiv hNf).symm_apply_apply (z, ζ)
        have s0 := hstep_bd (blockSite4D x ζ0) (σ 0) (η (σ 0)) (by rw [hbs])
          (by rw [hbs])
        have s1 := hstep_bd (blockSite4D x ζ1) (σ 1) (η (σ 1)) (by rw [hbs])
          (by rw [hbs]; exact hz1)
        have s2 := hstep_bd (blockSite4D x ζ2) (σ 2) (η (σ 2)) (by rw [hbs])
          (by rw [hbs]; exact hz2)
        have s3 := hstep_bd (blockSite4D x ζ3) (σ 3) (η (σ 3)) (by rw [hbs])
          (by rw [hbs]; exact hz3)
        linarith [h2 (condStepHol U_cov (blockSite4D x ζ0) (σ 0) (η (σ 0)) *
          condStepHol U_cov (blockSite4D x ζ1) (σ 1) (η (σ 1)) *
          condStepHol U_cov (blockSite4D x ζ2) (σ 2) (η (σ 2)))
          (condStepHol U_cov (blockSite4D x ζ3) (σ 3) (η (σ 3))),
          h2 (condStepHol U_cov (blockSite4D x ζ0) (σ 0) (η (σ 0)) *
          condStepHol U_cov (blockSite4D x ζ1) (σ 1) (η (σ 1)))
          (condStepHol U_cov (blockSite4D x ζ2) (σ 2) (η (σ 2))),
          h2 (condStepHol U_cov (blockSite4D x ζ0) (σ 0) (η (σ 0)))
          (condStepHol U_cov (blockSite4D x ζ1) (σ 1) (η (σ 1)))]
      rw [hpath, F.rep.ρ_mul, F.rep.ρ_mul, F.rep.ρ_inv, F.rep.ρ_mul, hE_rep, hE_rep]
      have hunit : F.rep.ρ (Fwd η σ) * (F.rep.ρ (Fwd η σ))ᴴ = 1 := by
        rw [← F.rep.ρ_inv, ← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one]
      have hB_34 : frobNorm (B_mat η) ≤ (3 / 4 : ℝ) * M := by
        rw [hB_expr η hη]
        calc frobNorm (∑ ν ∈ Finset.univ.erase μ, _)
            ≤ ∑ ν ∈ Finset.univ.erase μ,
                frobNorm (((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ) •
                  coarseCurvMat F V x μ ν) := frobNorm_sum_le _ _
          _ ≤ ∑ _ν ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * M) := by
              refine Finset.sum_le_sum fun ν _ ↦ ?_
              cases η ν
              · simp only [Bool.false_eq_true, ↓reduceIte]
                change frobNorm ((1 / 4 : ℝ) • coarseCurvMat F V x μ ν) ≤ _
                rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
                exact mul_le_mul_of_nonneg_left (hcurv_le μ ν) (by norm_num)
              · simp only [↓reduceIte]
                change frobNorm ((-1 / 4 : ℝ) • coarseCurvMat F V x μ ν) ≤ _
                have hq : |(-1 / 4 : ℝ)| = 1 / 4 := by
                  rw [abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]; norm_num
                rw [frobNorm_smul, hq]
                exact mul_le_mul_of_nonneg_left (hcurv_le μ ν) (by norm_num)
          _ = (3 / 4 : ℝ) * M := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hE_lin : frobNorm (NormedSpace.exp (A_mat η μ) *
          NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) ≤
            (3 / 2 : ℝ) * M ^ 2 := by
        have h2 : frobNorm (NormedSpace.exp (A_mat η μ) *
              NormedSpace.exp (A_mat (Function.update η μ true) μ) -
              (1 + B_mat η + ((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η) +
                ((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
                  A_mat (Function.update η μ true) μ * A_mat η μ))) ≤
            4 * ((3 / 4 : ℝ) * M + (3 / 4 : ℝ) * M) ^ 3 :=
          two_exp_second_order_err_csgk (r₁ := (3 / 4 : ℝ) * M) (r₂ := (3 / 4 : ℝ) * M)
            (mul_nonneg (by norm_num) hM_nn) (mul_nonneg (by norm_num) hM_nn) (by linarith)
            (hA_norm η μ) (hA_norm (Function.update η μ true) μ)
        have hsp : NormedSpace.exp (A_mat η μ) *
            NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η) =
            (NormedSpace.exp (A_mat η μ) *
              NormedSpace.exp (A_mat (Function.update η μ true) μ) -
              (1 + B_mat η + ((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η) +
                ((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
                  A_mat (Function.update η μ true) μ * A_mat η μ))) +
            ((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η) +
            ((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
              A_mat (Function.update η μ true) μ * A_mat η μ) := by abel
        rw [hsp]
        have bc : frobNorm (((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
            A_mat (Function.update η μ true) μ * A_mat η μ)) ≤ (9 / 16 : ℝ) * M ^ 2 := by
          change frobNorm ((1 / 2 : ℝ) • _) ≤ _
          rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hs := frobNorm_sub_le (A_mat η μ * A_mat (Function.update η μ true) μ)
            (A_mat (Function.update η μ true) μ * A_mat η μ)
          have m1 := (frobNorm_mul_le (A_mat η μ) (A_mat (Function.update η μ true) μ)).trans
            (mul_le_mul (hA_norm _ _) (hA_norm _ _) (frobNorm_nonneg _) (by positivity))
          have m2 := (frobNorm_mul_le (A_mat (Function.update η μ true) μ) (A_mat η μ)).trans
            (mul_le_mul (hA_norm _ _) (hA_norm _ _) (frobNorm_nonneg _) (by positivity))
          nlinarith
        have bq' : frobNorm (((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η)) ≤ (9 / 32 : ℝ) * M ^ 2 := by
          change frobNorm ((1 / 2 : ℝ) • _) ≤ _
          rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have := (frobNorm_mul_le (B_mat η) (B_mat η)).trans
            (by nlinarith [frobNorm_nonneg (B_mat η)] : frobNorm (B_mat η) * frobNorm (B_mat η) ≤
              ((3 / 4 : ℝ) * M) ^ 2)
          nlinarith
        have t1 := frobNorm_add_le
          ((NormedSpace.exp (A_mat η μ) *
              NormedSpace.exp (A_mat (Function.update η μ true) μ) -
              (1 + B_mat η + ((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η) +
                ((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
                  A_mat (Function.update η μ true) μ * A_mat η μ))) +
            ((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η))
          (((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
            A_mat (Function.update η μ true) μ * A_mat η μ))
        have t2 := frobNorm_add_le
          (NormedSpace.exp (A_mat η μ) *
              NormedSpace.exp (A_mat (Function.update η μ true) μ) -
              (1 + B_mat η + ((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η) +
                ((1 / 2 : ℝ) : ℂ) • (A_mat η μ * A_mat (Function.update η μ true) μ -
                  A_mat (Function.update η μ true) μ * A_mat η μ)))
          (((1 / 2 : ℝ) : ℂ) • (B_mat η * B_mat η))
        have hc3 : 4 * ((3 / 4 : ℝ) * M + (3 / 4 : ℝ) * M) ^ 3 ≤ (1 / 2 : ℝ) * M ^ 2 := by
          have : 4 * ((3 / 4 : ℝ) * M + (3 / 4 : ℝ) * M) ^ 3 = (27 / 2 : ℝ) * M * M ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg M]
        linarith
      have hsp : 1 + B_mat η - F.rep.ρ (Fwd η σ) *
          (NormedSpace.exp (A_mat η μ) * NormedSpace.exp (A_mat (Function.update η μ true) μ)) *
          (F.rep.ρ (Fwd η σ))ᴴ =
          -(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
              NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
            (F.rep.ρ (Fwd η σ))ᴴ) -
          (F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ -
          B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, hunit]; abel
      rw [hsp]
      have b1 : frobNorm (-(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
          NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
          (F.rep.ρ (Fwd η σ))ᴴ)) ≤ (3 / 2 : ℝ) * M ^ 2 := by
        rw [frobNorm_neg, ← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk, frobNorm_rep_mul_left_csgk]
        exact hE_lin
      have b2 : frobNorm ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ) ≤
          (9 / 4 : ℝ) * M ^ 2 := by
        rw [← F.rep.ρ_inv, frobNorm_rep_mul_right_csgk]
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hFwd_3M hB_34 (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
      have b3 : frobNorm (B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1)) ≤ (9 / 4 : ℝ) * M ^ 2 := by
        have hhc : frobNorm ((F.rep.ρ (Fwd η σ))ᴴ - 1) = frobNorm (F.rep.ρ (Fwd η σ) - 1) := by
          rw [← frobNorm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_conjTranspose]
        exact (frobNorm_mul_le _ _).trans (by
          rw [hhc]
          exact (mul_le_mul hB_34 hFwd_3M (frobNorm_nonneg _) (by positivity)).trans_eq (by ring))
      have t1 := frobNorm_sub_le (-(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
        NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
        (F.rep.ρ (Fwd η σ))ᴴ) - (F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ)
        (B_mat η * ((F.rep.ρ (Fwd η σ))ᴴ - 1))
      have t2 := frobNorm_sub_le (-(F.rep.ρ (Fwd η σ) * (NormedSpace.exp (A_mat η μ) *
        NormedSpace.exp (A_mat (Function.update η μ true) μ) - (1 + B_mat η)) *
        (F.rep.ρ (Fwd η σ))ᴴ)) ((F.rep.ρ (Fwd η σ) - 1) * B_mat η * (F.rep.ρ (Fwd η σ))ᴴ)
      linarith
    calc (1 / 192 : ℝ) * frobNorm _
        ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (6 * M ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦
              (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hpt η hη σ)))
            (by norm_num)
      _ = 6 * M ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_p, card_faceOffsets4D μ,
            nsmul_eq_mul]; ring
      _ = 48 * δ_V := by rw [hM_sq]; ring
  -- Pointwise two-sided envelope on `ξ ∈ B_fluct`!
  have hrel_W := (covSmoothQuarterNonTree_wilsonDeficit_relaxation_le F hNf hδ_nn le_rfl hrad
    hδ_10 hV (fun z α p q ↦ by rw [hcov_const z α p q, frobNorm_zero])).2 rfl
  have hpt_sand : ∀ ξ ∈ B_fluct,
      ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
          Real.exp (-β * S_W - E_tot) * Real.exp (-Q_tot ξ) ≤
        F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
            (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
          (∏ i : I, jacEucl H hCl (ξ i)) ∧
      F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
            (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
          (∏ i : I, jacEucl H hCl (ξ i)) ≤
        ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
          Real.exp (-β * S_W + E_tot) * Real.exp (-Q_tot ξ) := by
    intro ξ hξ
    let X_e : Link4D Nf → E := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
    let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
    have hXe_bd : ∀ e : Link4D Nf, ‖X_e e‖ ≤ r_f := fun e ↦ by
      dsimp only [X_e]; unfold extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he]; exact (hξ _).le
      · simp only [he, ↓reduceDIte, norm_zero]; exact hrf_pos.le
    have hX_bd : ∀ e : Link4D Nf, frobNorm (X e).1 ≤ r_f := fun e ↦ by
      dsimp only [X]; unfold treeZeroLieEmbed extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he, Function.comp_apply]
        change frobNorm (chartToLie H hCl (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))).1 ≤ r_f
        rw [frobNorm_chartToLie]; exact (hξ _).le
      · simp only [he, ↓reduceDIte]; simp [frobNorm_zero, hrf_pos.le]
    have hW_fluct := wilsonDeficit_fluctuation_twoSided_expansion_noAbg F U_nt X_e
      (by positivity : 0 ≤ 3 * Real.sqrt (2 * δ_V)) (by linarith) hrf_pos.le (by linarith)
      hU_nt_bg hXe_bd
    have htad := (covSmoothQuarter_wilsonCovTadpole_cancel_le F hNf hδ_nn le_rfl hrad hδ_10 hV
      (fun z α p q ↦ by rw [hcov_const z α p q, frobNorm_zero]) X_e).2
    have hsumX_le : (∑ e : Link4D Nf, ‖X_e e‖) ≤ (Fintype.card (Link4D Nf) : ℝ) * r_f :=
      (Finset.sum_le_sum fun e _ ↦ hXe_bd e).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsumX2_le : (∑ e : Link4D Nf, ‖X_e e‖ ^ 2) ≤
        (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2 :=
      (Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hXe_bd e) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hW_diff : |β * (∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
        (β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)| ≤
        E_wilson := by
      have h1 : |(∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
          (S_W + (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)| ≤
          192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
          2450 * δ_V * (Fintype.card (Link4D Nf) : ℝ) * r_f +
          240 * (3 * Real.sqrt (2 * δ_V) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2 := by
        have ht1 := abs_add_le
          ((∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) -
            (wilsonCovTadpole F U_nt X_e +
              (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2))
          ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) - S_W +
            wilsonCovTadpole F U_nt X_e)
        have ht2 := abs_add_le
          ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) - S_W)
          (wilsonCovTadpole F U_nt X_e)
        have hrew : ((∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) -
            (wilsonCovTadpole F U_nt X_e +
              (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)) +
            ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) - S_W +
              wilsonCovTadpole F U_nt X_e) =
            (∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (S_W + (1 / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) :=
              by
          ring
        rw [hrew] at ht1
        have htad' : |wilsonCovTadpole F U_nt X_e| ≤
          2450 * δ_V * ((Fintype.card (Link4D Nf) : ℝ) * r_f) := by
          have h0 : (15 * (0 : ℝ) + 2450 * δ_V) * ∑ e : Link4D Nf, ‖X_e e‖ =
              2450 * δ_V * ∑ e : Link4D Nf, ‖X_e e‖ := by ring
          rw [h0] at htad
          exact htad.trans (mul_le_mul_of_nonneg_left hsumX_le (by positivity))
        have hw_sq : 240 * (3 * Real.sqrt (2 * δ_V) + r_f) * ∑ e : Link4D Nf, ‖X_e e‖ ^ 2 ≤
            240 * (3 * Real.sqrt (2 * δ_V) + r_f) * ((Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) :=
          mul_le_mul_of_nonneg_left hsumX2_le (by positivity)
        have hrel' : |(∑ p : Plaquette4D Nf, ((d : ℝ) -
          F.wilsonPlaq (plaquetteHolonomy4D U_nt p))) - S_W| ≤
            192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) := hrel_W
        linarith
      have hmul : β * (∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
          (β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) =
          β * ((∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) -
            (S_W + (1 / 2 : ℝ) *
              ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2)) := by
        ring
      rw [hmul, abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left h1 hβ.le
    -- Apply `CSGK3e` on every coarse link `ℓ : Link4D Nc` with `H_bg = 0, K_bg = 0, R_bg = -(1 -
    -- M_rel)`.
    have hker_log : |Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
        (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) +
        (a / 2 : ℝ) * ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2| ≤
        (Fintype.card (Link4D Nc) : ℝ) * E_link := by
      rw [hcfg_eq_lie ξ]
      have hlog_prod : Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturbLie F U_nt X) V) =
          ∑ ℓ : Link4D Nc,
            Real.log (stapledLinkKer G F.wilsonPlaq a (rightExpPerturbLie F U_nt X) ℓ (V ℓ)) := by
        unfold stapledBlockKer
        exact Real.log_prod fun ℓ _ ↦
          (stapledLinkKer_pos G F.continuous_wilsonPlaq a _ ℓ (V ℓ)).ne'
      have hcard_log : (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a) =
          ∑ _ℓ : Link4D Nc, Real.log (freeLinkPartition G F a) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hlog_prod, hcard_log, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ℓ : Link4D Nc,
        |Real.log (stapledLinkKer G F.wilsonPlaq a (rightExpPerturbLie F U_nt X) ℓ (V ℓ)) +
              Real.log (freeLinkPartition G F a) +
              (a / 2 : ℝ) * frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2|
          ≤ ∑ _ℓ : Link4D Nc, E_link := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            have hk := stapledLinkKer_fluctuation_gaussian_mean_sandwich_noAbg G F
              (a := a) (h₀ := 12 * Real.sqrt (2 * δ_V)) (M₀ := r_f)
              (ε_bg := 0) (k_bg := 0) (r_bg := 48 * δ_V)
              ha (by positivity) hrf_pos.le hrf_32 le_rfl le_rfl (by positivity)
              U_nt V X ℓ (hst_bg ℓ) hX_bd
              0 0 (-(1 - stapledRelMeanMat F U_nt V ℓ))
              (by abel)
              (fun _ ↦ by simp) (by simp) (by simp [frobNorm_zero])
              (by rw [frobNorm_neg]; exact hMrel_bd ℓ)
              (by linarith)
            exact hk.trans (by dsimp only [E_link, ε_link, r_rem]; nlinarith [hL_nn, sq_nonneg r_f])
        _ = (Fintype.card (Link4D Nc) : ℝ) * E_link := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    obtain ⟨hj_lo, hj_hi⟩ := haarJacobian_prod_fourth_order_sandwich F hrf_pos.le hrf_J hrJ_10 hCJ
      hlog_J ξ (fun i ↦ (hξ i).le)
    -- Combine all three multiplicative factors on `F_int (...) * ∏ jacEucl`.
    have hF_eq : F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
          (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) =
        stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) := by
      dsimp only [F_int]; rw [hcfg_eq_e ξ]
    rw [hF_eq]
    have hk_pos : 0 < stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V := by
      unfold stapledBlockKer
      exact Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G F.continuous_wilsonPlaq a _ ℓ (V ℓ)
    have hker_exp : stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V =
        ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
          Real.exp (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
            (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) := by
      rw [Real.exp_add, Real.exp_log hk_pos, ← Real.log_pow, Real.exp_log (pow_pos hZa_pos _),
        mul_comm (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V),
        inv_mul_cancel_left₀ (pow_pos hZa_pos _).ne']
    rw [hker_exp]
    obtain ⟨hkl_lo, hkl_hi⟩ := abs_le.mp hker_log
    obtain ⟨hw_lo, hw_hi⟩ := abs_le.mp hW_diff
    have hZ_inv_nn : 0 ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ := by positivity
    refine ⟨?_, ?_⟩
    · calc ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            Real.exp (-β * S_W - E_tot) * Real.exp (-Q_tot ξ)
          = ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (Real.exp (-(a / 2 : ℝ) *
              ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2 -
                (Fintype.card (Link4D Nc) : ℝ) * E_link) *
              Real.exp (-(β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf,
                  frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) - E_wilson) *
              (Real.exp (-(C_J * (Fintype.card I : ℝ) * r_f ^ 4)) *
                Real.exp (-(F.c_R / 24 : ℝ) * ∑ i : I, ‖ξ i‖ ^ 2))) := by
              rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; congr 1; dsimp only [E_tot, Q_tot, X, X_e]; ring
        _ ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (Real.exp (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
                (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) *
              Real.exp (-β * ∑ p : Plaquette4D Nf,
                ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) *
              (∏ i : I, jacEucl H hCl (ξ i))) := by
              refine mul_le_mul_of_nonneg_left ?_ hZ_inv_nn
              refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (by linarith))
                (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le)
                hj_lo (by positivity) (by positivity)
        _ = _ := by ring
    · calc ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            Real.exp (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
              (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) *
            Real.exp (-β * ∑ p : Plaquette4D Nf,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) *
            (∏ i : I, jacEucl H hCl (ξ i))
          = ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (Real.exp (Real.log (stapledBlockKer G F.wilsonPlaq a (rightExpPerturb F U_nt X_e) V) +
                (Fintype.card (Link4D Nc) : ℝ) * Real.log (freeLinkPartition G F a)) *
              Real.exp (-β * ∑ p : Plaquette4D Nf,
                ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_e) p))) *
              (∏ i : I, jacEucl H hCl (ξ i))) := by ring
        _ ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            (Real.exp (-(a / 2 : ℝ) *
              ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2 +
                (Fintype.card (Link4D Nc) : ℝ) * E_link) *
              Real.exp (-(β * S_W + (β / 2 : ℝ) * ∑ p : Plaquette4D Nf,
                  frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) + E_wilson) *
              (Real.exp (C_J * (Fintype.card I : ℝ) * r_f ^ 4) *
                Real.exp (-(F.c_R / 24 : ℝ) * ∑ i : I, ‖ξ i‖ ^ 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ hZ_inv_nn
              have hj_pos : 0 ≤ ∏ i : I, jacEucl H hCl (ξ i) := Finset.prod_nonneg fun i _ ↦ by
                unfold jacEucl
                exact (haarExpJacobian_pos (by
                  rw [frobNorm_chartToLie];
                    exact (hξ i).le.trans (hrf_J.trans (hrJ_10.trans (by norm_num))))).le
              refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (by linarith))
                (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le)
                hj_hi hj_pos (by positivity)
        _ = ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
            Real.exp (-β * S_W + E_tot) * Real.exp (-Q_tot ξ) := by
              rw [mul_assoc (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹),
                ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; congr 1; dsimp only [E_tot, Q_tot, X, X_e]; ring
  -- Integrate `hpt_sand` over `B_fluct` using compactness of `B_cl`.
  have hBf_meas : MeasurableSet B_fluct := by
    have heq : B_fluct = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r_f) := by
      ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  let B_cl : Set (I → E) := Set.univ.pi (fun _ : I ↦ Metric.closedBall (0 : E) r_f)
  have hcomp_cl : IsCompact B_cl := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 r_f
  have hsub_cl : B_fluct ⊆ B_cl := fun ξ hξ i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hξ i).le
  have hF_pull_cont : Continuous (fun ξ : I → E ↦
      F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
          (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
        (∏ i : I, jacEucl H hCl (ξ i))) := by
    have hW_cont : Continuous (fun ξ : I → E ↦
        fun w : NonTreeLink4D Nc Nf ↦ W_cov w * (faithfulHomeomorph F).symm
          (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) :=
      continuous_pi fun w ↦ continuous_const.mul
        ((faithfulHomeomorph F).symm.continuous.comp
          ((continuous_expEucl H hCl).comp (continuous_apply ((nonTreeCellEquiv hNf).symm w))))
    exact (hF_cont.comp hW_cont).mul (continuous_finsetProd _ fun i _ ↦
      (continuous_jacEucl H hCl).comp (continuous_apply i))
  have hQ_cont : Continuous Q_tot := by
    have hchart : Continuous (fun v : E ↦ (chartToFaithfulLie F v).1) :=
      (continuous_subtype_val : Continuous fun x : lieTangent H hCl ↦ x.1).comp
        (chartToLie H hCl).continuous
    have hX_cont : ∀ e : Link4D Nf, Continuous (fun ξ : I → E ↦
        (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1) := fun e ↦ by
      unfold treeZeroLieEmbed extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he, Function.comp_apply]
        exact hchart.comp (continuous_apply ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))
      · simp only [he, ↓reduceDIte]; exact continuous_const
    have hXe_cont : ∀ e : Link4D Nf, Continuous (fun ξ : I → E ↦
        (chartToLie H hCl (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) e)).1) :=
      fun e ↦ by
        unfold extendTreeZero
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp only [he]
          exact hchart.comp (continuous_apply ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))
        · simp only [he, ↓reduceDIte]; exact continuous_const
    have hcurl_cont : ∀ p : Plaquette4D Nf, Continuous (fun ξ : I → E ↦
        covPlaqCurl F U_nt (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))) p) :=
      fun p ↦ by
        unfold covPlaqCurl
        have htr : ∀ (g : G) (e : Link4D Nf), Continuous (fun ξ : I → E ↦
            F.rep.ρ g * (chartToLie H hCl
              (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) e)).1 * F.rep.ρ g⁻¹) :=
          fun g e ↦ (continuous_const.mul (hXe_cont e)).mul continuous_const
        exact (((htr _ _).add (htr _ _)).sub (htr _ _)).sub (htr _ _)
    -- Direct continuity of `covStapledPathCurl` via `signedStepsTransportList` on the 10 explicit
    -- steps.
    have hst_path_cont : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        Continuous (fun ξ : I → E ↦
          (covStapledPathCurl F U_nt
            (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) ℓ η σ).1) :=
              fun ℓ η σ ↦ by
      unfold covStapledPathCurl stapledPathSteps
      dsimp only
      have had_c : ∀ (g : G) (f : (I → E) → F.lieAlg),
          Continuous (fun ξ ↦ (f ξ).1) → Continuous (fun ξ ↦ (faithfulAdjointConj F g (f ξ)).1) :=
        fun g f hf ↦ (continuous_const.mul hf).mul continuous_const
      have hneg_c : ∀ (f : (I → E) → F.lieAlg),
          Continuous (fun ξ ↦ (f ξ).1) → Continuous (fun ξ ↦ (-f ξ).1) := fun f hf ↦ hf.neg
      have hite_f : ∀ (W : G) (s : Site4D Nf) (α : Fin 4) (b : Bool)
          (r : (I → E) → List (G × F.lieAlg × Bool)),
          (∀ W' : G, Continuous (fun ξ ↦ (signedStepsTransportList F W' (r ξ)).sum.1)) →
          Continuous (fun ξ ↦ (signedStepsTransportList F W
            ((if b then (U_nt (s, α), treeZeroLieEmbed F hNf (fun i ↦
              chartToFaithfulLie F (ξ i)) (s, α), true)
              else (1, 0, true)) :: r ξ)).sum.1) := fun W s α b r hr ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, signedStepsTransportList, List.sum_cons,
            Submodule.coe_add]
          exact (had_c _ (fun _ ↦ 0) continuous_const).add (hr _)
        · simp only [↓reduceIte, signedStepsTransportList, List.sum_cons, Submodule.coe_add]
          exact (had_c _ _ (hX_cont (s, α))).add (hr _)
      have hite_b : ∀ (W : G) (s : Site4D Nf) (α : Fin 4) (b : Bool)
          (r : (I → E) → List (G × F.lieAlg × Bool)),
          (∀ W' : G, Continuous (fun ξ ↦ (signedStepsTransportList F W' (r ξ)).sum.1)) →
          Continuous (fun ξ ↦ (signedStepsTransportList F W
            ((if b then (U_nt (s, α), treeZeroLieEmbed F hNf (fun i ↦
              chartToFaithfulLie F (ξ i)) (s, α), false)
              else (1, 0, false)) :: r ξ)).sum.1) := fun W s α b r hr ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, signedStepsTransportList, List.sum_cons,
            Submodule.coe_add]
          exact (had_c _ (fun _ ↦ -0) continuous_const).add (hr _)
        · simp only [↓reduceIte, signedStepsTransportList, List.sum_cons, Submodule.coe_add]
          exact (had_c _ _ (hneg_c _ (hX_cont (s, α)))).add (hr _)
      have hlong_c : ∀ (W : G) (s : Site4D Nf) (α : Fin 4)
          (r : (I → E) → List (G × F.lieAlg × Bool)),
          (∀ W' : G, Continuous (fun ξ ↦ (signedStepsTransportList F W' (r ξ)).sum.1)) →
          Continuous (fun ξ ↦ (signedStepsTransportList F W
            ((U_nt (s, α), treeZeroLieEmbed F hNf (fun i ↦
              chartToFaithfulLie F (ξ i)) (s, α), true) :: r ξ)).sum.1) :=
        fun W s α r hr ↦ by
          simp only [signedStepsTransportList, List.sum_cons, Submodule.coe_add]
          exact (had_c _ _ (hX_cont (s, α))).add (hr _)
      refine hite_f _ _ _ _ _ fun _ ↦ hite_f _ _ _ _ _ fun _ ↦ hite_f _ _ _ _ _ fun _ ↦
        hite_f _ _ _ _ _ fun _ ↦ hlong_c _ _ _ _ fun _ ↦ hlong_c _ _ _ _ fun _ ↦
        hite_b _ _ _ _ _ fun _ ↦ hite_b _ _ _ _ _ fun _ ↦ hite_b _ _ _ _ _ fun _ ↦
        hite_b _ _ _ _ _ fun _ ↦ by
          simp only [signedStepsTransportList, List.sum_nil, ZeroMemClass.coe_zero]
          exact continuous_const
    have hmean_cont : ∀ ℓ : Link4D Nc, Continuous (fun ξ : I → E ↦
        (covStapledMeanCurl F U_nt
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) ℓ).1) := fun ℓ ↦ by
      unfold covStapledMeanCurl
      have hcoe : ∀ ξ : I → E,
          ((1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            covStapledPathCurl F U_nt
              (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) ℓ η σ).1 =
          ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            (covStapledPathCurl F U_nt
              (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) ℓ η σ).1 := by
        intro ξ
        simp only [Submodule.coe_smul, Submodule.coe_sum]
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      simp_rw [hcoe]
      exact (continuous_const (y := (((1 / 192 : ℝ) : ℂ)))).smul
        (continuous_finsetSum _ fun η _ ↦
          continuous_finsetSum _ fun σ _ ↦ hst_path_cont ℓ η σ)
    dsimp only [Q_tot]
    exact ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_frobNorm.comp (hcurl_cont p)).pow 2)).add
      (continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦
        (continuous_frobNorm.comp (hmean_cont ℓ)).pow 2))).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        ((continuous_norm : Continuous (norm : E → ℝ)).comp (continuous_apply i)).pow 2))
  have hint_F : IntegrableOn (fun ξ : I → E ↦
      F_int (fun w ↦ W_cov w * (faithfulHomeomorph F).symm
          (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) *
        (∏ i : I, jacEucl H hCl (ξ i))) B_fluct volume :=
    (hF_pull_cont.continuousOn.integrableOn_compact hcomp_cl).mono_set hsub_cl
  have hint_G : IntegrableOn (fun ξ : I → E ↦ Real.exp (-Q_tot ξ)) B_fluct volume :=
    ((Real.continuous_exp.comp hQ_cont.neg).continuousOn.integrableOn_compact hcomp_cl).mono_set
      hsub_cl
  have hc_nn : 0 ≤ (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    pow_nonneg (haarChartConst_pos H hCl).le _
  change _ ≤ (∫ W in S_cov, F_int W ∂(nonTreeHaar4D G Nc Nf)) ∧
    (∫ W in S_cov, F_int W ∂(nonTreeHaar4D G Nc Nf)) ≤ _
  rw [hpull]
  refine ⟨?_, ?_⟩
  · have hm := setIntegral_mono_on (hint_G.const_mul _) hint_F hBf_meas fun ξ hξ ↦ (hpt_sand ξ hξ).1
    rw [MeasureTheory.integral_const_mul] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm hc_nn
    refine (le_of_eq ?_).trans hm2
    dsimp only [Z_pref, I_gauss]; ring
  · have hm := setIntegral_mono_on hint_F (hint_G.const_mul _) hBf_meas fun ξ hξ ↦ (hpt_sand ξ hξ).2
    rw [MeasureTheory.integral_const_mul] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm hc_nn
    exact hm2.trans (le_of_eq (by dsimp only [Z_pref, I_gauss]; ring))

/-- **`CSGK4b` (`posDef_logDet_concave_and_quadratic_sandwich`):**
    Exact finite-dimensional real symmetric positive definite `log det` concavity & 1-loop
    spectral sandwich (matching `Pass 31` `#252`): for every `n : ℕ` and symmetric coercive
    `H₀, H : Matrix (Fin n) (Fin n) ℝ` (`H₀.IsSymm`, `H.IsSymm`, `c₀ > 0`, `c₁ > 0`):
    1. `0 < H₀.det ∧ 0 < H.det`;
    2. Global two-sided concavity (zero small-perturbation radius!):
       `(1 / 2) * (H⁻¹ * (H - H₀)).trace ≤ (1 / 2) * (Real.log H.det - Real.log H₀.det) ∧
        (1 / 2) * (Real.log H.det - Real.log H₀.det) ≤ (1 / 2) * (H₀⁻¹ * (H - H₀)).trace`;
    3. Whenever `(1 / 2) * xᵀ H₀ x ≤ xᵀ H x` for all `x`, the exact 2nd-order spectral lower bound
       `(1 / 2) * (H₀⁻¹ * (H - H₀)).trace - ((H₀⁻¹ * (H - H₀)) ^ 2).trace ≤
         (1 / 2) * (Real.log H.det - Real.log H₀.det)`. -/
theorem posDef_logDet_concave_and_quadratic_sandwich
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    (hrel_half : ∀ x : Fin n → ℝ,
      (1 / 2 : ℝ) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x)) :
    0 < H₀.det ∧ 0 < H.det ∧
    (1 / 2 : ℝ) * (H⁻¹ * (H - H₀)).trace ≤ (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ∧
    (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤ (1 / 2 : ℝ) * (H₀⁻¹ * (H - H₀)).trace ∧
    (1 / 2 : ℝ) * (H₀⁻¹ * (H - H₀)).trace - ((H₀⁻¹ * (H - H₀)) ^ 2).trace ≤
      (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) := by
  -- Helper: symmetric coercive matrix has strictly positive eigenvalues, `det > 0`, and explicit
  -- symmetric inverse square root `S` with `S * S = A⁻¹`, `S.det^2 = A.det⁻¹`.
  have hspec_pos : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hSymm : A.IsSymm) {c : ℝ}, 0 < c →
      (∀ x : Fin n → ℝ, c * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (A.mulVec x)) →
      ∃ S : Matrix (Fin n) (Fin n) ℝ,
        0 < A.det ∧ S.IsSymm ∧ S * S = A⁻¹ ∧ S * A * S = 1 ∧ S.det ^ 2 = A.det⁻¹ := by
    intro A hSymm c hc hco
    have hAh : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm
    obtain ⟨U, hUtU, hUUt, hspec⟩ := Aperanton.ClusterTrace.spectral_data A hAh
    have hUtU' : Uᵀ * U = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUtU
    have hUUt' : U * Uᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUUt
    have hspec' : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    have hev_pos : ∀ k : Fin n, c ≤ hAh.eigenvalues k := fun k ↦ by
      let ek : Fin n → ℝ := Pi.single k 1
      have hnorm : (∑ i : Fin n, (U.mulVec ek i) ^ 2) = 1 := by
        have hdp : (∑ i : Fin n, (U.mulVec ek i) ^ 2) = dotProduct (U.mulVec ek) (U.mulVec ek) :=
          Finset.sum_congr rfl fun _ _ ↦ sq _
        rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hUtU', Matrix.one_mulVec]
        unfold dotProduct; rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hq : dotProduct (U.mulVec ek) (A.mulVec (U.mulVec ek)) = hAh.eigenvalues k := by
        have hAU : A * U = U * Matrix.diagonal hAh.eigenvalues := by
          calc A * U = U * Matrix.diagonal hAh.eigenvalues * Uᵀ * U := congrArg (· * U) hspec'
            _ = U * Matrix.diagonal hAh.eigenvalues * (Uᵀ * U) := by rw [Matrix.mul_assoc]
            _ = U * Matrix.diagonal hAh.eigenvalues := by rw [hUtU', Matrix.mul_one]
        have hAv : A.mulVec (U.mulVec ek) =
            U.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec ek) := by
          calc A.mulVec (U.mulVec ek) = (A * U).mulVec ek := Matrix.mulVec_mulVec _ _ _
            _ = (U * Matrix.diagonal hAh.eigenvalues).mulVec ek := by rw [hAU]
            _ = U.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec ek) :=
                (Matrix.mulVec_mulVec _ _ _).symm
        rw [hAv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hUtU', Matrix.one_mulVec]
        unfold dotProduct; rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 := hco (U.mulVec ek)
      rw [hnorm, mul_one, hq] at h1; exact h1
    have hdet_pos : 0 < A.det := by
      rw [hAh.det_eq_prod_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact Finset.prod_pos fun k _ ↦ lt_of_lt_of_le hc (hev_pos k)
    let S : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ
    have hS_symm : S.IsSymm := by
      dsimp only [S]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hSS : S * S = U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ := by
      dsimp only [S]
      calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ)
          = U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ := by
                simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
              Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹)) * Uᵀ := by
                rw [hUtU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ := by
              have hdiag : Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
                  Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) =
                  Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 1; funext k
                rw [← mul_inv, Real.mul_self_sqrt (lt_of_lt_of_le hc (hev_pos k)).le]
              rw [hdiag]
    have hASS : A * (S * S) = 1 := by
      rw [hspec', hSS]
      calc (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ)
          = U * (Matrix.diagonal hAh.eigenvalues *
              Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun k ↦ hAh.eigenvalues k * (hAh.eigenvalues k)⁻¹) = 1 :=
                by
                rw [← Matrix.diagonal_one]; congr 1; ext k
                exact mul_inv_cancel₀ (lt_of_lt_of_le hc (hev_pos k)).ne'
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hUUt']
    have hSS_inv : S * S = A⁻¹ := (Matrix.inv_eq_right_inv hASS).symm
    have hSAS : S * A * S = 1 := by
      have hA' : S * A * S = S * (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) * S :=
        congrArg (fun B ↦ S * B * S) hspec'
      rw [hA']
      dsimp only [S]
      calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ) *
            (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ)
          = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
              Matrix.diagonal hAh.eigenvalues *
              Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹ *
                  hAh.eigenvalues k * (Real.sqrt (hAh.eigenvalues k))⁻¹) = 1 := by
                rw [← Matrix.diagonal_one]; congr 1; ext k
                have hk : 0 < hAh.eigenvalues k := lt_of_lt_of_le hc (hev_pos k)
                have hrt : Real.sqrt (hAh.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
                have hss : Real.sqrt (hAh.eigenvalues k) * Real.sqrt (hAh.eigenvalues k) =
                    hAh.eigenvalues k := Real.mul_self_sqrt hk.le
                calc (Real.sqrt (hAh.eigenvalues k))⁻¹ * hAh.eigenvalues k *
                      (Real.sqrt (hAh.eigenvalues k))⁻¹
                    = (Real.sqrt (hAh.eigenvalues k))⁻¹ *
                        (Real.sqrt (hAh.eigenvalues k) * Real.sqrt (hAh.eigenvalues k)) *
                        (Real.sqrt (hAh.eigenvalues k))⁻¹ := by rw [hss]
                  _ = 1 := by
                      rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul, mul_inv_cancel₀ hrt]
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hUUt']
    have hSdet : S.det ^ 2 = A.det⁻¹ := by
      have h1 : S.det ^ 2 * A.det = 1 := by
        calc S.det ^ 2 * A.det = (S.det * A.det) * S.det := by ring
          _ = (S * A * S).det := by rw [Matrix.det_mul (S * A) S, Matrix.det_mul S A]
          _ = 1 := by rw [hSAS, Matrix.det_one]
      exact (eq_inv_of_mul_eq_one_left h1)
    exact ⟨S, hdet_pos, hS_symm, hSS_inv, hSAS, hSdet⟩
  -- Core concavity helper: for ANY symmetric coercive `(A, B)`,
  -- `(1/2) (log B.det - log A.det) ≤ (1/2) Tr(A⁻¹ (B - A))`, and if `(1/2) A ≤ B`,
  -- `(1/2) Tr(A⁻¹ (B - A)) - Tr((A⁻¹ (B - A))²) ≤ (1/2) (log B.det - log A.det)`.
  have hcore : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (hAs : A.IsSymm) (hBs : B.IsSymm)
      {ca cb : ℝ}, 0 < ca → 0 < cb →
      (∀ x : Fin n → ℝ, ca * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (A.mulVec x)) →
      (∀ x : Fin n → ℝ, cb * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (B.mulVec x)) →
      0 < A.det ∧ 0 < B.det ∧
      (1 / 2 : ℝ) * (Real.log B.det - Real.log A.det) ≤ (1 / 2 : ℝ) * (A⁻¹ * (B - A)).trace ∧
      ((∀ x : Fin n → ℝ, (1 / 2 : ℝ) * dotProduct x (A.mulVec x) ≤ dotProduct x (B.mulVec x)) →
        (1 / 2 : ℝ) * (A⁻¹ * (B - A)).trace - ((A⁻¹ * (B - A)) ^ 2).trace ≤
          (1 / 2 : ℝ) * (Real.log B.det - Real.log A.det)) := by
    intro A B hAs hBs ca cb hca hcb hAco hBco
    obtain ⟨S, hAdet, hSs, hSS, hSAS, hSdet⟩ := hspec_pos A hAs hca hAco
    obtain ⟨_, hBdet, _, _, _, _⟩ := hspec_pos B hBs hcb hBco
    let M : Matrix (Fin n) (Fin n) ℝ := S * B * S
    have hMs : M.IsSymm := by
      dsimp only [M]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSs, hBs,
        Matrix.mul_assoc]
    have hMh : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hMs
    obtain ⟨Q, hQtQ, hQQt, hMspec⟩ := Aperanton.ClusterTrace.spectral_data M hMh
    have hQtQ' : Qᵀ * Q = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQtQ
    have hQQt' : Q * Qᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQQt
    have hMspec' : M = Q * Matrix.diagonal hMh.eigenvalues * Qᵀ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMspec
    have hM_ev_quad : ∀ k : Fin n,
        hMh.eigenvalues k = dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
          (B.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) ∧
        dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
          (A.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) = 1 := fun k ↦ by
      let ek : Fin n → ℝ := Pi.single k 1
      let u := Q.mulVec ek
      have hu_norm : dotProduct u u = 1 := by
        dsimp only [u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hQtQ', Matrix.one_mulVec]
        unfold dotProduct; rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hMu : dotProduct u (M.mulVec u) = hMh.eigenvalues k := by
        dsimp only [u]
        have hMQ : M * Q = Q * Matrix.diagonal hMh.eigenvalues := by
          calc M * Q = Q * Matrix.diagonal hMh.eigenvalues * Qᵀ * Q := congrArg (· * Q) hMspec'
            _ = Q * Matrix.diagonal hMh.eigenvalues * (Qᵀ * Q) := by rw [Matrix.mul_assoc]
            _ = Q * Matrix.diagonal hMh.eigenvalues := by rw [hQtQ', Matrix.mul_one]
        have hMv : M.mulVec (Q.mulVec ek) =
            Q.mulVec ((Matrix.diagonal hMh.eigenvalues).mulVec ek) := by
          calc M.mulVec (Q.mulVec ek) = (M * Q).mulVec ek := Matrix.mulVec_mulVec _ _ _
            _ = (Q * Matrix.diagonal hMh.eigenvalues).mulVec ek := by rw [hMQ]
            _ = Q.mulVec ((Matrix.diagonal hMh.eigenvalues).mulVec ek) :=
                (Matrix.mulVec_mulVec _ _ _).symm
        rw [hMv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hQtQ', Matrix.one_mulVec]
        unfold dotProduct; rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hSt : ∀ C : Matrix (Fin n) (Fin n) ℝ,
          dotProduct (S.mulVec u) (C.mulVec (S.mulVec u)) =
            dotProduct u ((S * C * S).mulVec u) := fun C ↦ by
        have hSt' : Sᵀ = S := hSs
        calc dotProduct (S.mulVec u) (C.mulVec (S.mulVec u))
            = dotProduct (Sᵀ.mulVec u) (C.mulVec (S.mulVec u)) := by rw [hSt']
          _ = dotProduct (Matrix.vecMul u S) (C.mulVec (S.mulVec u)) := by
                rw [Matrix.mulVec_transpose]
          _ = dotProduct u (S.mulVec (C.mulVec (S.mulVec u))) :=
                (Matrix.dotProduct_mulVec u S _).symm
          _ = dotProduct u ((S * C * S).mulVec u) := by
                rw [Matrix.mulVec_mulVec (S.mulVec u) S C, Matrix.mulVec_mulVec u (S * C) S]
      refine ⟨?_, ?_⟩
      · rw [hSt B]; exact hMu.symm
      · rw [hSt A, hSAS, Matrix.one_mulVec]; exact hu_norm
    have hM_ev_pos : ∀ k : Fin n, 0 < hMh.eigenvalues k := fun k ↦ by
      rw [(hM_ev_quad k).1]
      set v := S.mulVec (Q.mulVec (Pi.single k 1))
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hq := (hM_ev_quad k).2
        change dotProduct v (A.mulVec v) = 1 at hq
        rw [hv0, Matrix.mulVec_zero, dotProduct_zero] at hq
        norm_num at hq
      have hsum_pos : 0 < ∑ i : Fin n, v i ^ 2 := by
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
        exact Finset.sum_pos' (fun j _ ↦
          sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      exact lt_of_lt_of_le (mul_pos hcb hsum_pos) (hBco v)
    have hM_det : M.det = B.det / A.det := by
      dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, show S.det * B.det * S.det = S.det ^ 2 * B.det by ring,
        hSdet, inv_mul_eq_div]
    have hlog_eq : Real.log B.det - Real.log A.det = ∑ k : Fin n, Real.log (hMh.eigenvalues k) := by
      rw [← Real.log_div hBdet.ne' hAdet.ne', ← hM_det, hMh.det_eq_prod_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact Real.log_prod fun k _ ↦ (hM_ev_pos k).ne'
    have htr1 : (A⁻¹ * (B - A)).trace = ∑ k : Fin n, (hMh.eigenvalues k - 1) := by
      have h1 : (A⁻¹ * (B - A)).trace = (M - 1).trace := by
        have hAinvA : A⁻¹ * A = 1 :=
          Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet.ne')
        rw [Matrix.mul_sub, hAinvA, ← hSS, Matrix.trace_sub, Matrix.trace_sub]
        congr 1
        dsimp only [M]
        calc (S * S * B).trace = (S * (S * B)).trace := by rw [Matrix.mul_assoc]
          _ = ((S * B) * S).trace := Matrix.trace_mul_comm _ _
      rw [h1, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have htr_ev : M.trace = ∑ k : Fin n, hMh.eigenvalues k := by
        simpa using hMh.trace_eq_sum_eigenvalues
      rw [htr_ev]
    have htr2 : ((A⁻¹ * (B - A)) ^ 2).trace = ∑ k : Fin n, (hMh.eigenvalues k - 1) ^ 2 := by
      have h1 : ((A⁻¹ * (B - A)) ^ 2).trace = ((M - 1) ^ 2).trace := by
        have hM1 : M - 1 = S * (B - A) * S := by
          dsimp only [M]; rw [Matrix.mul_sub, Matrix.sub_mul, hSAS]
        rw [sq, sq, hM1, ← hSS]
        calc (S * S * (B - A) * (S * S * (B - A))).trace
            = (S * (S * (B - A) * S * S * (B - A))).trace := by simp only [Matrix.mul_assoc]
          _ = ((S * (B - A) * S * S * (B - A)) * S).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      have hM1_spec : M - 1 = Q * Matrix.diagonal (fun k ↦ hMh.eigenvalues k - 1) * Qᵀ := by
        have hd : Matrix.diagonal hMh.eigenvalues - 1 =
            Matrix.diagonal (fun k ↦ hMh.eigenvalues k - 1) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        calc M - 1 = Q * Matrix.diagonal hMh.eigenvalues * Qᵀ - Q * Qᵀ := by
              rw [hQQt']; exact congrArg (· - 1) hMspec'
          _ = Q * (Matrix.diagonal hMh.eigenvalues - 1) * Qᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          _ = _ := by rw [hd]
      have hsq_spec : (M - 1) ^ 2 = Q * Matrix.diagonal (fun k ↦
        (hMh.eigenvalues k - 1) ^ 2) * Qᵀ := by
        rw [sq, hM1_spec]
        calc (Q * Matrix.diagonal (fun k ↦ hMh.eigenvalues k - 1) * Qᵀ) *
              (Q * Matrix.diagonal (fun k ↦ hMh.eigenvalues k - 1) * Qᵀ)
            = Q * (Matrix.diagonal (fun k ↦ hMh.eigenvalues k - 1) *
                Matrix.diagonal (fun k ↦ hMh.eigenvalues k - 1)) * Qᵀ := by
                  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQtQ', Matrix.one_mul]
          _ = _ := by
                rw [Matrix.diagonal_mul_diagonal]; congr 2
                exact congrArg Matrix.diagonal (funext fun k ↦ by ring)
      rw [h1, hsq_spec]
      calc (Q * Matrix.diagonal (fun k ↦ (hMh.eigenvalues k - 1) ^ 2) * Qᵀ).trace
          = (Qᵀ * (Q * Matrix.diagonal (fun k ↦ (hMh.eigenvalues k - 1) ^ 2))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun k ↦ (hMh.eigenvalues k - 1) ^ 2)).trace := by
              rw [← Matrix.mul_assoc, hQtQ', Matrix.one_mul]
        _ = ∑ k : Fin n, (hMh.eigenvalues k - 1) ^ 2 := by simp [Matrix.trace]
    refine ⟨hAdet, hBdet, ?_, fun hhalf ↦ ?_⟩
    · rw [hlog_eq, htr1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
      exact Real.log_le_sub_one_of_pos (hM_ev_pos k)
    · rw [hlog_eq, htr1, htr2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hlam_ge : (1 / 2 : ℝ) ≤ hMh.eigenvalues k := by
        have h1 := hhalf (S.mulVec (Q.mulVec (Pi.single k 1)))
        rw [(hM_ev_quad k).2, mul_one, ← (hM_ev_quad k).1] at h1
        exact h1
      have hlam_pos : 0 < hMh.eigenvalues k := hM_ev_pos k
      have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr hlam_pos)
      rw [Real.log_inv] at hinv_le
      -- `log λ ≥ 1 - 1/λ = (λ - 1)/λ = (λ - 1) - (λ - 1)²/λ ≥ (λ - 1) - 2 (λ - 1)²` since `λ ≥
      -- 1/2`.
      have hquad : (hMh.eigenvalues k - 1) - 2 * (hMh.eigenvalues k - 1) ^ 2 ≤
          1 - (hMh.eigenvalues k)⁻¹ := by
        have hdiff : (1 - (hMh.eigenvalues k)⁻¹) -
            ((hMh.eigenvalues k - 1) - 2 * (hMh.eigenvalues k - 1) ^ 2) =
            (hMh.eigenvalues k - 1) ^ 2 * (2 * hMh.eigenvalues k - 1) / hMh.eigenvalues k := by
          field_simp [hlam_pos.ne']; ring
        have hnn : 0 ≤ (hMh.eigenvalues k - 1) ^ 2 * (2 * hMh.eigenvalues k - 1) /
            hMh.eigenvalues k :=
          div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hlam_pos.le
        linarith
      linarith
  obtain ⟨hH₀_det, hH_det, hup, hquad_lo⟩ := hcore H₀ H hH₀_symm hH_symm hc₀ hc₁ hH₀_co hH_co
  obtain ⟨_, _, hrev, _⟩ := hcore H H₀ hH_symm hH₀_symm hc₁ hc₀ hH_co hH₀_co
  have hrev' : (1 / 2 : ℝ) * (H⁻¹ * (H - H₀)).trace ≤
      (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) := by
    have hneg : H⁻¹ * (H₀ - H) = -(H⁻¹ * (H - H₀)) := by
      rw [← Matrix.mul_neg, neg_sub]
    rw [hneg, Matrix.trace_neg] at hrev
    linarith
  exact ⟨hH₀_det, hH_det, hrev', hup, hquad_lo hrel_half⟩

end CSGK4

end Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
